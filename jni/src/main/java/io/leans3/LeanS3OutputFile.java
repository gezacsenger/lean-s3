package io.leans3;

import org.apache.iceberg.exceptions.AlreadyExistsException;
import org.apache.iceberg.io.OutputFile;
import org.apache.iceberg.io.PositionOutputStream;
import org.apache.iceberg.io.InputFile;

import java.util.Map;

final class LeanS3OutputFile implements OutputFile {
    private final String location;
    private final Map<String, String> props;

    LeanS3OutputFile(String location, Map<String, String> props) {
        this.location = location;
        this.props = props;
    }

    /** The check and the later upload are separate requests, so two writers can still race. */
    @Override
    public PositionOutputStream create() {
        if (toInputFile().exists()) {
            throw new AlreadyExistsException("Location already exists: %s", location);
        }
        return createOrOverwrite();
    }

    @Override
    public PositionOutputStream createOrOverwrite() {
        return new LeanS3PositionOutputStream(location, props);
    }

    @Override
    public String location() { return location; }

    @Override
    public InputFile toInputFile() {
        return new LeanS3InputFile(location, props);
    }
}
