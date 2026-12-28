package io.leans3;

import java.io.IOException;
import java.io.InterruptedIOException;
import java.util.Map;
import java.util.concurrent.Callable;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.ThreadLocalRandom;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.TimeoutException;

/**
 * Runs native requests with a time limit and retries them.
 *
 * A native call cannot be stopped from Java. After a timeout or an interrupt it goes on in
 * its thread until curl gives up, which it does if nothing moves for 30 seconds. Until then
 * the memory it uses must not be used for anything else, so each attempt at a read needs a
 * buffer of its own.
 *
 * An abandoned upload may still reach S3 after its retry. That does no harm if the key is
 * written once, as Iceberg does. Otherwise it can undo a later write or delete of the key.
 */
final class LeanS3Requests {
    static final String ATTEMPTS = "leans3.attempts";
    static final String TIMEOUT_MS = "leans3.timeout-ms";
    static final String RETRY_WAIT_MS = "leans3.retry-wait-ms";
    private static final long MAX_WAIT_MS = 10_000;

    // The native code keeps its connections per thread. This pool gives work to the thread
    // that became idle last, so connections are reused.
    private static final ExecutorService THREADS = Executors.newCachedThreadPool(task -> {
        Thread t = new Thread(task, "lean-s3-request");
        t.setDaemon(true);
        t.setContextClassLoader(null);
        return t;
    });

    private LeanS3Requests() {}

    /** Runs {@code request}, named {@code what} ("GET key"), which moves {@code bytes} bytes. */
    static <T> T run(String what, long bytes, Map<String, String> props, Callable<T> request)
            throws IOException {
        long attempts = number(props, ATTEMPTS, 5);
        // At least 1 MiB/s on top of the fixed part.
        long timeout = number(props, TIMEOUT_MS, 60_000) + (bytes >> 20) * 1000;
        long wait = number(props, RETRY_WAIT_MS, 200);
        for (int attempt = 1; ; attempt++) {
            IOException error;
            Future<T> running = THREADS.submit(request);
            try {
                return running.get(timeout, TimeUnit.MILLISECONDS);
            } catch (TimeoutException e) {
                error = new IOException(what + ": no answer in " + timeout + " ms");
            } catch (InterruptedException e) {
                throw interrupted(what);
            } catch (ExecutionException e) {
                if (!(e.getCause() instanceof IOException)) {
                    throw new IllegalStateException(what + " failed", e.getCause());
                }
                error = new IOException(e.getCause().getMessage(), e.getCause());
            }
            if (attempt >= attempts || !mayPass(what, String.valueOf(error.getMessage()))) throw error;
            try {
                Thread.sleep(ThreadLocalRandom.current().nextLong(wait / 2, wait + 1));
            } catch (InterruptedException e) {
                throw interrupted(what);
            }
            wait = Math.min(wait * 2, MAX_WAIT_MS);
        }
    }

    /**
     * Whether another attempt can help: not after a 4xx other than 408 and 429, nor after a
     * local error. The native code gives the status only in its message, which it cuts at 127
     * bytes for GET, PUT and DELETE. With a longer key the status is unknown, and we retry.
     */
    private static boolean mayPass(String what, String message) {
        if (message.startsWith("lean-s3: ")) return false;
        String http = what + ": HTTP ";
        if (!message.startsWith(http + "4")) return true;
        return message.startsWith("408", http.length()) || message.startsWith("429", http.length());
    }

    private static InterruptedIOException interrupted(String what) {
        Thread.currentThread().interrupt();
        return new InterruptedIOException(what + ": interrupted");
    }

    private static long number(Map<String, String> props, String name, long otherwise) {
        String s = props.get(name);
        if (s == null) return otherwise;
        long n = Long.parseLong(s);
        if (n < 1) throw new IllegalArgumentException(name + " must be at least 1, not " + s);
        return n;
    }
}
