package io.leans3;

import org.apache.iceberg.io.PositionOutputStream;

import java.io.IOException;
import java.nio.ByteBuffer;
import java.util.Map;

/**
 * Buffers the write into a resizable direct {@link ByteBuffer} and flushes
 * via a single PUT at close, so a file must be smaller than 2 GiB.
 */
final class LeanS3PositionOutputStream extends PositionOutputStream {
    private static final int INITIAL = 1 << 20;   // 1 MiB

    private final String location;
    private final Map<String, String> props;

    private ByteBuffer buf = ByteBuffer.allocateDirect(INITIAL);
    private long written = 0;
    private boolean closed = false;

    LeanS3PositionOutputStream(String location, Map<String, String> props) {
        this.location = location;
        this.props = props;
    }

    @Override
    public long getPos() { return written; }

    @Override
    public void write(int b) throws IOException {
        ensureSpace(1);
        buf.put((byte) b);
        written += 1;
    }

    @Override
    public void write(byte[] b, int off, int len) throws IOException {
        ensureSpace(len);
        buf.put(b, off, len);
        written += len;
    }

    private void ensureSpace(int n) {
        if (buf.remaining() >= n) return;
        int needed = buf.position() + n;
        int cap = Math.max(buf.capacity() * 2, needed);
        ByteBuffer bigger = ByteBuffer.allocateDirect(cap);
        buf.flip();
        bigger.put(buf);
        buf = bigger;
    }

    @Override
    public void close() throws IOException {
        if (closed) return;
        closed = true;
        buf.flip();
        LeanS3Transport.write(location, buf, props);
    }
}
