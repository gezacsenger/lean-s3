#!/usr/bin/env bash
# Tries lean-s3 with Iceberg on real S3.
#
#   jni/s3test/run.sh files BUCKET REGION [fake]   Iceberg without Spark
#   jni/s3test/run.sh spark BUCKET REGION          Spark with two executor processes
#
# Needs Docker, target/release/liblean_s3.so and `gradle shadowJar` run in jni/. AWS
# credentials come from the environment. Everything goes under a new prefix
# lean-s3-test-*. `files` removes what it wrote; for `spark` remove the prefix it prints,
# since a failed run or a replaced file can leave objects behind.
set -euo pipefail
cd "$(dirname "$0")/.."
what=$1 bucket=$2 region=$3
run=(docker run --rm --platform linux/amd64
     -e AWS_ACCESS_KEY_ID -e AWS_SECRET_ACCESS_KEY -e AWS_SESSION_TOKEN)

case $what in
  files)
    docker run --rm --platform linux/amd64 -e GRADLE_USER_HOME=/w/s3test/build/gradle \
      -v "$PWD:/w" -w /w/s3test gradle:8.10-jdk21 gradle --no-daemon -q installDist
    "${run[@]}" -v "$PWD:/w:ro" gradle:8.10-jdk21 \
      timeout 300 /w/s3test/build/install/s3test/bin/s3test "$bucket" "$region" "${@:4}"
    ;;
  spark)
    docker build -q --platform linux/amd64 -t lean-s3-spark - < s3test/spark.Dockerfile >/dev/null
    root="s3://$bucket/lean-s3-test-$(uuidgen | tr 'A-Z' 'a-z')"
    echo "everything under $root"
    jars=/opt/test/iceberg-spark-runtime-4.0_2.13-1.10.0.jar:/opt/test/sqlite-jdbc-3.46.0.0.jar:/w/build/libs/lean-s3-0.1.0-all.jar
    "${run[@]}" -v "$PWD:/w:ro" -w /tmp lean-s3-spark timeout 540 /opt/spark/bin/spark-submit \
      --master "local-cluster[2,2,1536]" --conf spark.executor.memory=1536m \
      --conf spark.driver.extraClassPath=$jars --conf spark.executor.extraClassPath=$jars \
      /w/s3test/spark_test.py "$root" "$region"
    ;;
  *) echo "first argument must be files or spark" >&2; exit 2;;
esac
