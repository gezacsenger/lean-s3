package io.leans3;

import org.apache.iceberg.io.SeekableInputStream;

import java.io.EOFException;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.util.Map;

/**
 * SeekableInputStream over a single S3 object. A read is one ranged GET, or comes
 * from the bytes the previous one fetched ahead.
 */
final class LeanS3SeekableInputStream extends SeekableInputStream {
    /* Reading Parquet metadata takes many small reads close together, so a small read
     * fetches CHUNK_SIZE bytes. Reads from DIRECT_READ_THRESHOLD on get just their own. */
    private static final int CHUNK_SIZE = 1 << 20;             // 1 MiB
    private static final int DIRECT_READ_THRESHOLD = 64 * 1024; // 64 KiB

    private final String location;
    private final long length;
    private final Map<String, String> props;

    private long position = 0;
    private boolean closed = false;

    private byte[] cacheBuf = null;
    private long cacheStart = -1;
    private long cacheEnd   = -1;

    LeanS3SeekableInputStream(String location, long length, Map<String, String> props) {
        this.location = location;
        this.length = length;
        this.props = props;
    }

    @Override
    public long getPos() { return position; }

    @Override
    public void seek(long newPos) throws IOException {
        if (closed) throw new IOException("closed");
        if (newPos < 0 || newPos > length) {
            throw new EOFException("seek " + newPos + " out of [0, " + length + "]");
        }
        this.position = newPos;
    }

    @Override
    public int read() throws IOException {
        byte[] b = new byte[1];
        int n = read(b, 0, 1);
        return n == 1 ? (b[0] & 0xFF) : -1;
    }

    @Override
    public int read(byte[] b, int off, int len) throws IOException {
        if (closed) throw new IOException("closed");
        if (position >= length) return -1;
        int toRead = (int) Math.min(len, length - position);

        /* Large reads: the cost is in body bytes, not TTFB — a direct
         * GET is the right call. */
        if (toRead >= DIRECT_READ_THRESHOLD) {
            return readDirect(b, off, toRead);
        }

        /* Cache hit path. */
        if (cacheBuf != null && position >= cacheStart && position < cacheEnd) {
            int offInCache = (int) (position - cacheStart);
            int available  = (int) Math.min(cacheEnd - position, toRead);
            System.arraycopy(cacheBuf, offInCache, b, off, available);
            position += available;
            return available;
        }

        /* Cache miss: fetch a chunk starting at the current position,
         * forward-only. Near EOF the chunk is clamped to [position,
         * length) and ends up smaller than CHUNK_SIZE; that is fine. */
        long chunkEnd = Math.min(length, position + CHUNK_SIZE);
        int chunkLen = (int) (chunkEnd - position);
        ByteBuffer direct = LeanS3Transport.readRange(location, position, chunkLen, props);
        int got = direct.remaining();
        if (got <= 0) return -1;
        if (cacheBuf == null || cacheBuf.length < CHUNK_SIZE) {
            cacheBuf = new byte[CHUNK_SIZE];
        }
        direct.get(cacheBuf, 0, got);
        cacheStart = position;
        cacheEnd   = position + got;

        int available = Math.min(got, toRead);
        System.arraycopy(cacheBuf, 0, b, off, available);
        position += available;
        return available;
    }

    private int readDirect(byte[] b, int off, int toRead) throws IOException {
        ByteBuffer direct = LeanS3Transport.readRange(location, position, toRead, props);
        int got = direct.remaining();
        if (got <= 0) return -1;
        direct.get(b, off, got);
        position += got;
        return got;
    }

    @Override
    public void close() {
        closed = true;
        cacheBuf = null;
    }
}
