package io.leans3;

import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.concurrent.atomic.AtomicBoolean;

/**
 * JNI loader for {@code liblean_s3}. Extracts the native library from the
 * fat jar's {@code /native/} classpath resource into a per-process tmp
 * dir on first call, then {@link System#load}s it. The S3 I/O methods
 * themselves are declared on {@link LeanS3Transport}.
 */
public final class LeanS3NativeBridge {
    private static final AtomicBoolean LOADED = new AtomicBoolean(false);

    private LeanS3NativeBridge() {}

    public static void ensureLoaded() {
        if (LOADED.get()) return;
        synchronized (LeanS3NativeBridge.class) {
            if (LOADED.get()) return;
            try {
                String resource = "/native/" + nativeLibName();
                try (InputStream in = LeanS3NativeBridge.class.getResourceAsStream(resource)) {
                    if (in == null) {
                        throw new UnsatisfiedLinkError("native lib not in jar: " + resource);
                    }
                    Path tmp = Files.createTempFile("liblean_s3-", suffix());
                    try (FileOutputStream out = new FileOutputStream(tmp.toFile())) {
                        in.transferTo(out);
                    }
                    System.load(tmp.toAbsolutePath().toString());
                }
                LOADED.set(true);
            } catch (IOException e) {
                throw new UnsatisfiedLinkError("failed to extract native lib: " + e.getMessage());
            }
        }
    }

    private static String nativeLibName() {
        String os = System.getProperty("os.name", "").toLowerCase();
        return os.contains("mac") ? "liblean_s3.dylib" : "liblean_s3.so";
    }

    private static String suffix() {
        return System.getProperty("os.name", "").toLowerCase().contains("mac") ? ".dylib" : ".so";
    }
}
