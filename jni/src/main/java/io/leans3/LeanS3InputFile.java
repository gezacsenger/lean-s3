package io.leans3;

import org.apache.iceberg.exceptions.NotFoundException;
import org.apache.iceberg.io.InputFile;
import org.apache.iceberg.io.SeekableInputStream;

import java.util.Map;

final class LeanS3InputFile implements InputFile {
    private final String location;
    private final Map<String, String> props;
    private volatile long length = -1;

    LeanS3InputFile(String location, Map<String, String> props) {
        this.location = location;
        this.props = props;
    }

    LeanS3InputFile(String location, long length, Map<String, String> props) {
        this.location = location;
        this.length = length;
        this.props = props;
    }

    @Override
    public long getLength() {
        if (length < 0) {
            length = LeanS3Transport.head(location, props);
        }
        return length;
    }

    @Override
    public SeekableInputStream newStream() {
        return new LeanS3SeekableInputStream(location, getLength(), props);
    }

    @Override
    public String location() { return location; }

    /** False only if S3 says there is no such object; any other failure is thrown. */
    @Override
    public boolean exists() {
        try {
            length = LeanS3Transport.head(location, props);
            return true;
        } catch (NotFoundException e) {
            return false;
        }
    }
}
