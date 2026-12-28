plugins { application }
repositories { mavenCentral() }
dependencies {
    implementation(files("../build/libs/lean-s3-0.1.0-all.jar"))
    for (m in listOf("api", "core", "data", "parquet")) implementation("org.apache.iceberg:iceberg-$m:1.7.1")
    implementation("org.apache.hadoop:hadoop-client-api:3.3.6")
    runtimeOnly("org.apache.hadoop:hadoop-client-runtime:3.3.6")
    implementation("org.apache.parquet:parquet-column:1.13.1")
    runtimeOnly("org.xerial:sqlite-jdbc:3.46.0.0")
    runtimeOnly("org.slf4j:slf4j-simple:2.0.13")
}
application {
    mainClass.set("s3test.S3Test")
    applicationDefaultJvmArgs = listOf("--enable-native-access=ALL-UNNAMED", "-Dorg.slf4j.simpleLogger.defaultLogLevel=warn")
}
