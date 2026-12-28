"""Writes, changes and reads an Iceberg table on S3 from Spark, with executors in
processes of their own. Usage: spark_test.py LOCATION REGION. Leaves files under LOCATION."""
import sys

from pyspark.sql import SparkSession, functions as F

root, region = sys.argv[1:]
conf = {
    "spark.sql.extensions": "org.apache.iceberg.spark.extensions.IcebergSparkSessionExtensions",
    "spark.sql.catalog.c": "org.apache.iceberg.spark.SparkCatalog",
    "spark.sql.catalog.c.type": "jdbc",
    "spark.sql.catalog.c.uri": "jdbc:sqlite:/tmp/catalog.db",
    "spark.sql.catalog.c.jdbc.schema-version": "V1",
    "spark.sql.catalog.c.warehouse": root,
    "spark.sql.catalog.c.io-impl": "io.leans3.LeanS3FileIO",
    "spark.sql.catalog.c.s3.region": region,
    "spark.sql.catalog.c.cache-enabled": "false",
    "spark.sql.shuffle.partitions": "8",
    "spark.ui.enabled": "false",
}
builder = SparkSession.builder
for k, v in conf.items():
    builder = builder.config(k, v)
spark = builder.getOrCreate()
spark.sparkContext.setLogLevel("WARN")  # shows failed tasks that Spark retries

ROWS = 1_000_000


def check(ok, what):
    if not ok:
        raise AssertionError(what)
    print("ok ", what, flush=True)


def same(want, what):
    got = spark.table("c.db.t").select("id", "part", "name", "x")
    want = want.select("id", "part", "name", "x")
    n = got.count()
    # With equal counts, one direction of exceptAll is enough.
    check(n == want.count() and got.exceptAll(want).isEmpty(),
          f"{what}: all {n} rows are as expected")


rows = spark.range(0, ROWS, numPartitions=8).select(
    "id", (F.col("id") % 4).alias("part"),
    F.when(F.col("id") % 7 != 0, F.sha2(F.col("id").cast("string"), 256)).alias("name"),
    (F.col("id") / 3).alias("x"))

executors = spark.sparkContext.parallelize(range(64), 16).map(
    lambda _: __import__("os").environ["SPARK_EXECUTOR_DIRS"]).distinct().count()
check(executors >= 2, f"{executors} executor processes run tasks")

spark.sql("CREATE TABLE c.db.t (id bigint, part bigint, name string, x double) "
          "USING iceberg PARTITIONED BY (part)")
rows.writeTo("c.db.t").append()
same(rows, "after INSERT")
files, size = spark.sql("SELECT count(*), sum(file_size_in_bytes) FROM c.db.t.files").first()
check(files >= 4, f"{files} data files, {size} bytes")
first = spark.sql("SELECT snapshot_id FROM c.db.t.snapshots ORDER BY committed_at").first()[0]

spark.sql("DELETE FROM c.db.t WHERE id % 10 = 3")
want = rows.where("id % 10 <> 3")
same(want, "after DELETE")

spark.sql("UPDATE c.db.t SET x = -1 WHERE part = 2")
want = want.withColumn("x", F.when(F.col("part") == 2, F.lit(-1.0)).otherwise(F.col("x")))
same(want, "after UPDATE")

check(spark.table("c.db.t").where("id = 123456").count() == 1, "a filtered read finds the one row")
check(spark.sql(f"SELECT * FROM c.db.t VERSION AS OF {first}").count() == ROWS,
      "the first snapshot still has every row")
spark.sql("DROP TABLE c.db.t PURGE")
check(True, "DROP TABLE PURGE")
spark.stop()
print("PASS")
