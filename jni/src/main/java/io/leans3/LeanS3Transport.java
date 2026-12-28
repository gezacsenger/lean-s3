package io.leans3;

import org.apache.iceberg.exceptions.NotFoundException;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.net.URI;
import java.nio.ByteBuffer;
import java.util.Map;

/**
 * The S3 requests: ranged GET, HEAD, single-part PUT and DELETE. The native code in
 * csrc/ signs each request and sends it with libcurl.
 */
final class LeanS3Transport {

    private LeanS3Transport() {}

    /** Split a location into bucket and key.
     *
     *  `s3://` locations are not URLs: the key is everything after the bucket,
     *  taken literally. `%41`, `#` and `?` are ordinary key characters.
     *  Iceberg's S3FileIO agrees on `%` but cuts the key at `#` or `?`.
     *
     *  `http(s)://endpoint/bucket/key` is a URL and is decoded as one. */
    static Target parse(String url) {
        for (String scheme : new String[] {"s3://", "s3a://"}) {
            if (url.startsWith(scheme)) {
                String rest = url.substring(scheme.length());
                int slash = rest.indexOf('/');
                if (slash <= 0 || slash == rest.length() - 1) {
                    throw new IllegalArgumentException("location needs a bucket and a key: " + url);
                }
                return new Target(rest.substring(0, slash), rest.substring(slash + 1));
            }
        }
        URI u = URI.create(url);
        if ("https".equals(u.getScheme()) || "http".equals(u.getScheme())) {
            // bucket is the first path segment under a path-style endpoint.
            String[] parts = u.getPath().substring(1).split("/", 2);
            return new Target(parts[0], parts.length > 1 ? parts[1] : "");
        }
        throw new IllegalArgumentException("unsupported scheme: " + url);
    }

    static long head(String path, Map<String, String> props) {
        Target t = parse(path);
        try {
            return LeanS3Requests.run("HEAD " + t.key, 0, props, () ->
                headNative(t.bucket, t.key, props.getOrDefault("s3.region", "us-east-1"),
                           props.get("s3.endpoint")));
        } catch (IOException e) {
            // The native code gives the status only in its message, which it cuts at
            // 511 bytes. With a longer key a 404 is reported as any other error.
            if (String.valueOf(e.getMessage()).startsWith("HEAD " + t.key + ": HTTP 404 ")) {
                throw new NotFoundException(e, "Location does not exist: %s", path);
            }
            throw new UncheckedIOException(e);
        }
    }

    /** Up to {@code length} bytes from {@code position}, fewer only at the end of the object. */
    static ByteBuffer readRange(String path, long position, int length, Map<String, String> props)
            throws IOException {
        Target t = parse(path);
        return LeanS3Requests.run("GET " + t.key, length, props, () -> {
            // Not shared between attempts: one that timed out may still write to its buffer.
            ByteBuffer dst = ByteBuffer.allocateDirect(length);
            int got = readRangeNative(t.bucket, t.key, position, dst,
                props.getOrDefault("s3.region", "us-east-1"),
                props.get("s3.endpoint"));
            // The native code writes to the memory and leaves position and limit alone.
            return dst.limit(got);
        });
    }

    static void write(String path, ByteBuffer src, Map<String, String> props) throws IOException {
        Target t = parse(path);
        // The native code sends the whole capacity; a slice has only what is left to read.
        ByteBuffer body = src.slice();
        LeanS3Requests.run("PUT " + t.key, body.capacity(), props, () -> {
            writeNative(t.bucket, t.key, body,
                props.getOrDefault("s3.region", "us-east-1"),
                props.get("s3.endpoint"));
            return null;
        });
    }

    static void delete(String path, Map<String, String> props) {
        Target t = parse(path);
        try {
            LeanS3Requests.run("DELETE " + t.key, 0, props, () -> {
                deleteNative(t.bucket, t.key,
                    props.getOrDefault("s3.region", "us-east-1"),
                    props.get("s3.endpoint"));
                return null;
            });
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
    }

    // ------------------------------------------------------------------
    // Native entry points — implemented in csrc/transport.c on top of
    // libcurl. headNative returns the object's length and readRangeNative the
    // number of bytes read. Errors throw an IOException.
    // ------------------------------------------------------------------
    private static native long headNative(String bucket, String key,
                                          String region, String endpoint) throws IOException;
    private static native int readRangeNative(String bucket, String key, long position,
                                              ByteBuffer dst, String region, String endpoint)
        throws IOException;
    private static native void writeNative(String bucket, String key, ByteBuffer src,
                                           String region, String endpoint) throws IOException;
    private static native void deleteNative(String bucket, String key,
                                            String region, String endpoint) throws IOException;

    static final class Target {
        final String bucket;
        final String key;
        Target(String b, String k) { this.bucket = b; this.key = k; }
    }
}
