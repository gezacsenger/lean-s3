package io.leans3;

import org.apache.iceberg.io.FileIO;
import org.apache.iceberg.io.InputFile;
import org.apache.iceberg.io.OutputFile;

import java.util.Collections;
import java.util.HashMap;
import java.util.Map;

/**
 * Iceberg {@link FileIO} backed by {@code lean-s3}. Configured via Iceberg's
 * catalog properties (passed through {@link #initialize}):
 * <ul>
 *   <li>{@code s3.region}            — e.g. "eu-west-2"</li>
 *   <li>{@code s3.endpoint}          — optional override</li>
 *   <li>{@code leans3.attempts}      — how often to try a request, default 5</li>
 *   <li>{@code leans3.timeout-ms}    — time limit for one attempt, default 60000,
 *       plus one second for each MiB of the request</li>
 *   <li>{@code leans3.retry-wait-ms} — wait before the second attempt, default 200;
 *       doubles each time, up to 10 seconds</li>
 * </ul>
 *
 * Iceberg serializes this class to send it to Spark executors and does not call
 * {@link #initialize} there, so the properties travel with it.
 */
public class LeanS3FileIO implements FileIO {
    private static final long serialVersionUID = 1L;

    // A plain HashMap, which both Java serialization and Kryo can handle.
    private HashMap<String, String> properties;

    public LeanS3FileIO() {
        // Iceberg instantiates via reflection; initialize() follows.
    }

    @Override
    public void initialize(Map<String, String> properties) {
        LeanS3NativeBridge.ensureLoaded();
        this.properties = new HashMap<>(properties);
    }

    @Override
    public InputFile newInputFile(String path) {
        checkInit();
        return new LeanS3InputFile(path, properties);
    }

    @Override
    public InputFile newInputFile(String path, long length) {
        checkInit();
        return new LeanS3InputFile(path, length, properties);
    }

    @Override
    public OutputFile newOutputFile(String path) {
        checkInit();
        return new LeanS3OutputFile(path, properties);
    }

    @Override
    public void deleteFile(String path) {
        checkInit();
        LeanS3Transport.delete(path, properties);
    }

    @Override
    public Map<String, String> properties() {
        return properties == null ? Map.of() : Collections.unmodifiableMap(properties);
    }

    @Override
    public void close() {
        // Pool is held in native code; we do not tear down because the
        // same JVM may create many FileIO instances.
    }

    private void checkInit() {
        if (properties == null) {
            throw new IllegalStateException("LeanS3FileIO.initialize was not called");
        }
        LeanS3NativeBridge.ensureLoaded();
    }
}
