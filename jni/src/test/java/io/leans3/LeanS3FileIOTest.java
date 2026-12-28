package io.leans3;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import com.sun.net.httpserver.HttpServer;
import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.ObjectInputStream;
import java.io.ObjectOutputStream;
import java.io.UncheckedIOException;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.util.Map;
import java.util.concurrent.ConcurrentHashMap;
import org.apache.iceberg.exceptions.AlreadyExistsException;
import org.apache.iceberg.exceptions.NotFoundException;
import org.apache.iceberg.io.PositionOutputStream;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

/** What Iceberg expects of a FileIO, through the native library in the jar's resources. */
class LeanS3FileIOTest {
    private final Map<String, byte[]> stored = new ConcurrentHashMap<>();
    private volatile int failWith = 0;
    private HttpServer server;
    private LeanS3FileIO io;

    @BeforeEach
    void start() throws Exception {
        assumeTrue(getClass().getResource("/native/liblean_s3.so") != null
            || getClass().getResource("/native/liblean_s3.dylib") != null,
            "no native library, run kraken/build.sh");
        server = HttpServer.create(new InetSocketAddress(InetAddress.getLoopbackAddress(), 0), 0);
        server.createContext("/", exchange -> {
            String key = exchange.getRequestURI().getRawPath();
            byte[] body = exchange.getRequestBody().readAllBytes();
            int status = 200;
            if (failWith != 0) {
                status = failWith;
            } else if (exchange.getRequestMethod().equals("PUT")) {
                stored.put(key, body);
            } else if (!stored.containsKey(key)) {
                status = 404;
            } else {
                exchange.getResponseHeaders().set("Content-Length", "" + stored.get(key).length);
            }
            exchange.sendResponseHeaders(status, -1);
            exchange.close();
        });
        server.start();
        io = new LeanS3FileIO();
        io.initialize(Map.of("s3.endpoint", "http://127.0.0.1:" + server.getAddress().getPort(),
            "leans3.retry-wait-ms", "1"));
    }

    @AfterEach
    void stop() {
        if (server != null) server.stop(0);
    }

    @Test
    void existsIsFalseOnlyForAMissingFile() {
        assertFalse(io.newInputFile("s3://bkt/k").exists());
        assertFalse(io.newInputFile("s3://bkt/k", 3).exists());
        assertThrows(NotFoundException.class, () -> io.newInputFile("s3://bkt/k").getLength());
        stored.put("/bkt/k", new byte[3]);
        assertTrue(io.newInputFile("s3://bkt/k").exists());
        assertEquals(3, io.newInputFile("s3://bkt/k").getLength());
    }

    @ParameterizedTest
    @ValueSource(ints = {403, 500, 503})
    void existsReportsOtherErrors(int status) {
        failWith = status;
        // The key itself says 404, which must not be taken for the status.
        assertThrows(UncheckedIOException.class, () -> io.newInputFile("s3://bkt/k: HTTP 404 ").exists());
        assertThrows(UncheckedIOException.class, () -> io.newOutputFile("s3://bkt/k").create());
        assertThrows(UncheckedIOException.class, () -> io.deleteFile("s3://bkt/k"));
    }

    @Test
    void existsReportsAFailedConnection() {
        server.stop(0);
        assertThrows(UncheckedIOException.class, () -> io.newInputFile("s3://bkt/k").exists());
    }

    @Test
    void createRefusesToOverwrite() throws Exception {
        try (PositionOutputStream out = io.newOutputFile("s3://bkt/k").create()) { out.write(1); }
        assertThrows(AlreadyExistsException.class, () -> io.newOutputFile("s3://bkt/k").create());
        assertArrayEquals(new byte[] {1}, stored.get("/bkt/k"));
        try (PositionOutputStream out = io.newOutputFile("s3://bkt/k").createOrOverwrite()) { out.write(2); }
        assertArrayEquals(new byte[] {2}, stored.get("/bkt/k"));
    }

    @Test
    void worksAfterSerialization() throws Exception {
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try (ObjectOutputStream out = new ObjectOutputStream(bytes)) { out.writeObject(io); }
        LeanS3FileIO copy;
        try (ObjectInputStream in = new ObjectInputStream(new ByteArrayInputStream(bytes.toByteArray()))) {
            copy = (LeanS3FileIO) in.readObject();
        }
        assertEquals(io.properties(), copy.properties());
        try (PositionOutputStream out = copy.newOutputFile("s3://bkt/k").create()) { out.write(7); }
        assertArrayEquals(new byte[] {7}, stored.get("/bkt/k"));
    }

    @Test
    void needsInitialize() {
        assertThrows(IllegalStateException.class, () -> new LeanS3FileIO().newInputFile("s3://bkt/k"));
    }
}
