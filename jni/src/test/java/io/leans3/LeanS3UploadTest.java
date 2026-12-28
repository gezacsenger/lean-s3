package io.leans3;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import com.sun.net.httpserver.HttpServer;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.nio.ByteBuffer;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.util.Arrays;
import java.util.HexFormat;
import java.util.Map;
import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

/**
 * Uploads through the native library to a local server and compares what arrives.
 * Needs the library at the path in {@code leans3.lib} and AWS credentials, which can be
 * made up, in the environment. {@code build.gradle.kts} sets both.
 */
class LeanS3UploadTest {
    private static HttpServer server;
    private static Map<String, String> props;
    private static volatile byte[] body;
    private static volatile String hash;

    @BeforeAll
    static void start() throws Exception {
        Path lib = Path.of(System.getProperty("leans3.lib", "liblean_s3.so")).toAbsolutePath();
        assumeTrue(Files.exists(lib), "no native library at " + lib + ", run kraken/build.sh");
        System.load(lib.toString());
        server = HttpServer.create(new InetSocketAddress(InetAddress.getLoopbackAddress(), 0), 0);
        server.createContext("/", exchange -> {
            hash = exchange.getRequestHeaders().getFirst("x-amz-content-sha256");
            body = exchange.getRequestBody().readAllBytes();
            exchange.sendResponseHeaders(200, -1);
            exchange.close();
        });
        server.start();
        props = Map.of("s3.endpoint", "http://127.0.0.1:" + server.getAddress().getPort());
    }

    @AfterAll
    static void stop() {
        if (server != null) server.stop(0);
    }

    /** The stream's buffer starts at 1 MiB. Its unused rest must not be uploaded. */
    @ParameterizedTest
    @ValueSource(ints = {0, 11, 1 << 20, (1 << 20) + 5})
    void streamUploadsOnlyWhatWasWritten(int size) throws Exception {
        byte[] data = bytes(size);
        body = null;
        try (LeanS3PositionOutputStream out = new LeanS3PositionOutputStream("s3://bkt/key", props)) {
            out.write(data, 0, size);
        }
        assertStored(data);
    }

    @Test
    void writeUploadsFromPositionToLimit() throws Exception {
        ByteBuffer buf = ByteBuffer.allocateDirect(100);
        buf.put(bytes(100)).position(10).limit(30);
        body = null;
        LeanS3Transport.write("s3://bkt/key", buf, props);
        assertStored(Arrays.copyOfRange(bytes(100), 10, 30));
    }

    private static void assertStored(byte[] want) throws Exception {
        assertArrayEquals(want, body);
        assertEquals(HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(want)), hash);
    }

    private static byte[] bytes(int n) {
        byte[] b = new byte[n];
        for (int i = 0; i < n; i++) b[i] = (byte) (i % 251 + 1);
        return b;
    }
}
