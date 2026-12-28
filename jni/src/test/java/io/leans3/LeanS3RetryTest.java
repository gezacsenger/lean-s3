package io.leans3;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import com.sun.net.httpserver.HttpExchange;
import com.sun.net.httpserver.HttpServer;
import java.io.IOException;
import java.io.InterruptedIOException;
import java.io.UncheckedIOException;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.nio.ByteBuffer;
import java.util.Arrays;
import java.util.HashMap;
import java.util.Map;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

/** Retries and time limits, through the native library, against a server that misbehaves. */
class LeanS3RetryTest {
    private static final byte[] DATA = "0123456789".getBytes();
    private static final String PATH = "s3://bkt/k";

    interface Reply { void to(HttpExchange e) throws Exception; }

    private final AtomicInteger requests = new AtomicInteger();
    private final CountDownLatch release = new CountDownLatch(1);
    private final Map<String, String> props = new HashMap<>();
    private volatile Reply bad;
    private volatile int badReplies;
    private volatile byte[] stored;
    private ExecutorService threads;
    private HttpServer server;

    @BeforeEach
    void start() throws Exception {
        assumeTrue(getClass().getResource("/native/liblean_s3.so") != null
            || getClass().getResource("/native/liblean_s3.dylib") != null,
            "no native library, run kraken/build.sh");
        LeanS3NativeBridge.ensureLoaded();
        threads = Executors.newCachedThreadPool();
        server = HttpServer.create(new InetSocketAddress(InetAddress.getLoopbackAddress(), 0), 0);
        server.setExecutor(threads);
        server.createContext("/", e -> {
            try (e) {
                byte[] body = e.getRequestBody().readAllBytes();
                if (requests.incrementAndGet() <= badReplies) { bad.to(e); return; }
                switch (e.getRequestMethod()) {
                    case "GET" -> { e.sendResponseHeaders(206, DATA.length); e.getResponseBody().write(DATA); }
                    case "PUT" -> { stored = body; e.sendResponseHeaders(200, -1); }
                    case "HEAD" -> { e.getResponseHeaders().set("Content-Length", "10"); e.sendResponseHeaders(200, -1); }
                    default -> e.sendResponseHeaders(204, -1);
                }
            } catch (IOException ex) {
                throw ex;
            } catch (Exception ex) {
                throw new IOException(ex);
            }
        });
        server.start();
        props.put("s3.endpoint", "http://127.0.0.1:" + server.getAddress().getPort());
        props.put(LeanS3Requests.RETRY_WAIT_MS, "1");
    }

    @AfterEach
    void stop() {
        release.countDown();
        if (server != null) server.stop(0);
        if (threads != null) threads.shutdownNow();
    }

    private void misbehave(int times, Reply reply) {
        requests.set(0);
        badReplies = times;
        bad = reply;
    }

    private static Reply status(int code) { return e -> e.sendResponseHeaders(code, -1); }

    private byte[] read() throws IOException {
        ByteBuffer b = LeanS3Transport.readRange(PATH, 0, DATA.length, props);
        byte[] got = new byte[b.remaining()];
        b.get(got);
        return got;
    }

    private void write() throws IOException {
        LeanS3Transport.write(PATH, ByteBuffer.allocateDirect(DATA.length).put(DATA).flip(), props);
    }

    @ParameterizedTest
    @ValueSource(ints = {500, 503, 429, 408})
    void passingErrorsAreRetried(int code) throws Exception {
        misbehave(4, status(code));
        assertArrayEquals(DATA, read());
        assertEquals(5, requests.get());
        misbehave(4, status(code));
        write();
        assertArrayEquals(DATA, stored);
        misbehave(4, status(code));
        assertEquals(10, LeanS3Transport.head(PATH, props));
        misbehave(4, status(code));
        LeanS3Transport.delete(PATH, props);
        assertEquals(5, requests.get());
    }

    @Test
    void givesUpAfterTheLastAttempt() {
        misbehave(100, status(503));
        IOException e = assertThrows(IOException.class, this::read);
        assertEquals("GET k: HTTP 503", e.getMessage());
        assertEquals(5, requests.get());
        props.put(LeanS3Requests.ATTEMPTS, "2");
        misbehave(100, status(503));
        assertThrows(IOException.class, this::write);
        assertEquals(2, requests.get());
    }

    @ParameterizedTest
    @ValueSource(ints = {400, 403, 404, 412})
    void lastingErrorsAreNotRetried(int code) {
        misbehave(100, status(code));
        assertThrows(IOException.class, this::read);
        assertThrows(IOException.class, this::write);
        assertThrows(RuntimeException.class, () -> LeanS3Transport.head(PATH, props));
        assertThrows(UncheckedIOException.class, () -> LeanS3Transport.delete(PATH, props));
        assertEquals(4, requests.get());
    }

    /** The message is cut before the status, so it might be an error that passes. */
    @Test
    void unknownStatusIsRetried() {
        misbehave(100, status(503));
        assertThrows(IOException.class,
            () -> LeanS3Transport.readRange("s3://bkt/" + "x".repeat(200), 0, 10, props));
        assertEquals(5, requests.get());
    }

    @Test
    void brokenBodyIsRetried() throws Exception {
        misbehave(1, e -> {
            e.sendResponseHeaders(206, DATA.length);
            e.getResponseBody().write("xxxx".getBytes());
            e.getResponseBody().flush();
        });
        assertArrayEquals(DATA, read());
        assertEquals(2, requests.get());
    }

    /** The first reply stalls halfway and ends after the retry has returned. */
    @Test
    void lateReplyDoesNotTouchTheRetrysBytes() throws Exception {
        props.put(LeanS3Requests.TIMEOUT_MS, "500");
        CountDownLatch sent = new CountDownLatch(1);
        misbehave(1, e -> {
            e.sendResponseHeaders(206, DATA.length);
            e.getResponseBody().write("xxxx".getBytes());
            e.getResponseBody().flush();
            release.await();
            e.getResponseBody().write("xxxxxx".getBytes());
            e.getResponseBody().close();
            sent.countDown();
        });
        ByteBuffer b = LeanS3Transport.readRange(PATH, 0, DATA.length, props);
        assertEquals(2, requests.get());
        release.countDown();
        assertTrue(sent.await(5, TimeUnit.SECONDS));
        Thread.sleep(200);
        byte[] got = new byte[b.remaining()];
        b.get(got);
        assertArrayEquals(DATA, got);
    }

    @Test
    void stalledRequestsTimeOut() {
        props.put(LeanS3Requests.TIMEOUT_MS, "200");
        props.put(LeanS3Requests.ATTEMPTS, "2");
        misbehave(100, e -> release.await());
        long start = System.nanoTime();
        IOException e = assertThrows(IOException.class, this::read);
        assertEquals("GET k: no answer in 200 ms", e.getMessage());
        assertThrows(IOException.class, this::write);
        assertThrows(UncheckedIOException.class, () -> LeanS3Transport.head(PATH, props));
        assertThrows(UncheckedIOException.class, () -> LeanS3Transport.delete(PATH, props));
        assertTrue(TimeUnit.NANOSECONDS.toSeconds(System.nanoTime() - start) < 10);
    }

    @Test
    void interruptEndsTheWait() throws Exception {
        misbehave(100, e -> release.await());
        Throwable[] thrown = new Throwable[1];
        boolean[] flag = new boolean[1];
        Thread t = new Thread(() -> {
            try { read(); } catch (Throwable e) { thrown[0] = e; }
            flag[0] = Thread.currentThread().isInterrupted();
        });
        t.start();
        while (requests.get() == 0) Thread.sleep(10);
        t.interrupt();
        t.join(5000);
        assertTrue(thrown[0] instanceof InterruptedIOException, "" + thrown[0]);
        assertTrue(flag[0]);
        assertEquals(1, requests.get());
    }

    @Test
    void connectionsAreReused() throws Exception {
        java.util.Set<InetSocketAddress> clients = java.util.concurrent.ConcurrentHashMap.newKeySet();
        misbehave(20, e -> {
            clients.add(e.getRemoteAddress());
            e.sendResponseHeaders(206, DATA.length);
            e.getResponseBody().write(DATA);
        });
        for (int i = 0; i < 20; i++) assertArrayEquals(DATA, read());
        assertTrue(clients.size() <= 2, clients.size() + " connections for 20 reads");
    }

    @Test
    void settingsAreChecked() {
        props.put(LeanS3Requests.ATTEMPTS, "0");
        assertThrows(IllegalArgumentException.class, this::read);
    }
}
