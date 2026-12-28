package s3test;

import com.sun.net.httpserver.HttpServer;
import java.net.InetSocketAddress;
import java.nio.file.Files;
import java.util.*;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.Executors;
import org.apache.iceberg.*;
import org.apache.iceberg.catalog.*;
import org.apache.iceberg.data.*;
import org.apache.iceberg.data.Record;
import org.apache.iceberg.data.parquet.GenericParquetWriter;
import org.apache.iceberg.io.*;
import org.apache.iceberg.jdbc.JdbcCatalog;
import org.apache.iceberg.parquet.Parquet;
import org.apache.iceberg.types.Types;

/**
 * Writes and reads files and an Iceberg table through LeanS3FileIO on real S3, then removes
 * what it wrote. Run by run.sh; with "fake" it uses a server of its own instead of S3.
 */
public class S3Test {
    static final Schema SCHEMA = new Schema(
        Types.NestedField.required(1, "id", Types.LongType.get()),
        Types.NestedField.optional(2, "name", Types.StringType.get()),
        Types.NestedField.required(3, "x", Types.DoubleType.get()));

    static void check(boolean ok, String what) {
        if (!ok) throw new AssertionError(what);
    }

    static void files(FileIO io, String root) throws Exception {
        Random rnd = new Random(1);
        String[] names = {"empty", "one", "a b+c%41.bin", "é=x&y.bin", "big"};
        int[] sizes = {0, 1, 65535, 65537, 5 * 1024 * 1024 + 3};
        for (int i = 0; i < names.length; i++) {
            String path = root + "/files/" + names[i];
            byte[] want = new byte[sizes[i]];
            rnd.nextBytes(want);
            try (PositionOutputStream out = io.newOutputFile(path).create()) { out.write(want); }
            InputFile in = io.newInputFile(path);
            check(in.exists(), "exists " + path);
            try {
                io.newOutputFile(path).create();
                throw new AssertionError("create() did not refuse " + path);
            } catch (org.apache.iceberg.exceptions.AlreadyExistsException e) {
                // expected
            }
            check(in.getLength() == want.length, "length of " + path);
            try (SeekableInputStream s = in.newStream()) {
                check(Arrays.equals(s.readAllBytes(), want), "contents of " + path);
                for (int k = 0; k < 8 && want.length > 0; k++) {
                    int from = rnd.nextInt(want.length), n = 1 + rnd.nextInt(Math.min(200000, want.length - from));
                    s.seek(from);
                    check(Arrays.equals(s.readNBytes(n), Arrays.copyOfRange(want, from, from + n)),
                        "bytes " + from + "+" + n + " of " + path);
                }
            }
            io.deleteFile(path);
            check(!io.newInputFile(path).exists(), "still there after delete: " + path);
            System.out.println("ok  file " + names[i] + " (" + want.length + " bytes): write, exists, create refused, length, read, ranges, delete");
        }
    }

    static DataFile dataFile(Table t, String name, List<Record> rows) throws Exception {
        DataWriter<Record> w = Parquet.writeData(t.io().newOutputFile(t.location() + "/data/" + name))
            .schema(SCHEMA).createWriterFunc(GenericParquetWriter::buildWriter)
            .withSpec(PartitionSpec.unpartitioned()).build();
        try (w) { w.write(rows); }
        return w.toDataFile();
    }

    static JdbcCatalog catalog(Map<String, String> props) {
        JdbcCatalog c = new JdbcCatalog();
        c.setConf(new org.apache.hadoop.conf.Configuration());
        c.initialize("test", props);
        return c;
    }

    static void table(Map<String, String> props) throws Exception {
        TableIdentifier id = TableIdentifier.of("db", "t");
        Map<Long, Record> want = new HashMap<>();
        Random rnd = new Random(2);
        try (JdbcCatalog c = catalog(props)) {
            c.createNamespace(id.namespace());
            Table t = c.createTable(id, SCHEMA);
            long next = 0;
            for (int f = 0; f < 3; f++) {
                List<Record> rows = new ArrayList<>();
                for (int i = 0; i < 50000; i++) {
                    Record r = GenericRecord.create(SCHEMA);
                    r.setField("id", next);
                    r.setField("name", next % 7 == 0 ? null : "row " + rnd.nextInt());
                    r.setField("x", rnd.nextDouble());
                    rows.add(r);
                    want.put(next++, r);
                }
                DataFile d = dataFile(t, "f" + f + ".parquet", rows);
                t.newAppend().appendFile(d).commit();
                System.out.println("ok  commit " + (f + 1) + ": " + rows.size() + " rows, " + d.fileSizeInBytes() + " bytes of Parquet");
            }
        }
        // A new catalog, so everything is read back from S3.
        try (JdbcCatalog c = catalog(props)) {
            Table t = c.loadTable(id);
            check(TrackingIO.class == t.io().getClass(), "table does not use LeanS3FileIO");
            int n = 0;
            try (CloseableIterable<Record> rows = IcebergGenerics.read(t).build()) {
                for (Record r : rows) { check(r.equals(want.get(r.getField("id"))), "row " + r); n++; }
            }
            check(n == want.size(), "row count " + n);
            System.out.println("ok  read back " + n + " rows, all equal");
            n = 0;
            try (CloseableIterable<Record> rows = IcebergGenerics.read(t)
                    .where(org.apache.iceberg.expressions.Expressions.equal("id", 123456L)).build()) {
                for (Record r : rows) { check(r.equals(want.get(123456L)), "filtered row"); n++; }
            }
            check(n == 1, "filtered row count " + n);
            System.out.println("ok  filtered read finds the one row");
        }
    }

    static HttpServer fake() throws Exception {
        Map<String, byte[]> store = new ConcurrentHashMap<>();
        HttpServer h = HttpServer.create(new InetSocketAddress("127.0.0.1", 0), 0);
        h.setExecutor(Executors.newCachedThreadPool());
        h.createContext("/", e -> {
            try (e) {
                String key = e.getRequestURI().getRawPath();
                byte[] body = e.getRequestBody().readAllBytes(), o = store.get(key);
                switch (e.getRequestMethod()) {
                    case "PUT" -> { store.put(key, body); e.sendResponseHeaders(200, -1); }
                    case "DELETE" -> { store.remove(key); e.sendResponseHeaders(204, -1); }
                    case "HEAD" -> {
                        if (o != null) e.getResponseHeaders().set("Content-Length", "" + o.length);
                        e.sendResponseHeaders(o == null ? 404 : 200, -1);
                    }
                    default -> {
                        if (o == null) { e.sendResponseHeaders(404, -1); return; }
                        String[] r = e.getRequestHeaders().getFirst("Range").substring(6).split("-");
                        int a = Integer.parseInt(r[0]), b = Math.min(o.length, Integer.parseInt(r[1]) + 1);
                        e.sendResponseHeaders(206, b - a);
                        e.getResponseBody().write(o, a, b - a);
                    }
                }
            }
        });
        h.start();
        return h;
    }

    public static void main(String[] args) throws Exception {
        String bucket = args[0], region = args[1];
        String root = "s3://" + bucket + "/lean-s3-test-" + UUID.randomUUID();
        Map<String, String> props = new HashMap<>(Map.of(
            "warehouse", root + "/warehouse", "s3.region", region, "io-impl", TrackingIO.class.getName(),
            "uri", "jdbc:sqlite:" + Files.createTempDirectory("cat").resolve("cat.db"),
            "jdbc.schema-version", "V1"));
        HttpServer h = null;
        if (args.length > 2 && args[2].equals("fake")) {
            h = fake();
            props.put("s3.endpoint", "http://127.0.0.1:" + h.getAddress().getPort());
        }
        System.out.println((h == null ? "real S3, " : "FAKE server, ") + region + ", everything under " + root);
        TrackingIO io = new TrackingIO();
        io.initialize(props);
        int rc = 0;
        try {
            files(io, root);
            table(props);
        } catch (Throwable t) {
            t.printStackTrace(System.out);
            rc = 1;
        }
        int n = 0;
        for (String p : List.copyOf(TrackingIO.WRITTEN)) {
            try { io.deleteFile(p); n++; } catch (Exception e) { System.out.println("NOT DELETED " + p + ": " + e.getMessage()); rc = 1; }
        }
        System.out.println("removed " + n + " remaining test objects");
        System.out.println(rc == 0 ? "PASS" : "FAIL");
        System.exit(rc);
    }
}
