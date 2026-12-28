package s3test;

import io.leans3.LeanS3FileIO;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import org.apache.iceberg.io.OutputFile;

/** LeanS3FileIO that remembers what it wrote, so the test can remove it. */
public class TrackingIO extends LeanS3FileIO {
    static final Set<String> WRITTEN = ConcurrentHashMap.newKeySet();

    @Override
    public OutputFile newOutputFile(String path) {
        WRITTEN.add(path);
        return super.newOutputFile(path);
    }

    @Override
    public void deleteFile(String path) {
        super.deleteFile(path);
        WRITTEN.remove(path);
    }
}
