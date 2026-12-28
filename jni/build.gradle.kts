// Fat jar for the lean-s3 Iceberg FileIO + JNI bridge.
//
// Produces jni/build/libs/lean-s3-0.1.0-all.jar containing the Java
// classes and the Kraken-built liblean_s3.{so,dylib} as a classpath resource
// that LeanS3NativeBridge extracts to a tmp path and dlopens at init.

plugins {
    java
    `java-library`
    id("com.github.johnrengelman.shadow") version "8.1.1"
}

group = "io.leans3"
version = "0.1.0"

base {
    archivesName.set("lean-s3")
}

java {
    toolchain {
        languageVersion.set(JavaLanguageVersion.of(21))
    }
}

repositories {
    mavenCentral()
}

dependencies {
    // Iceberg API (FileIO lives here). The runtime at Spark's classpath
    // provides the actual Iceberg jar; we need the API for compilation.
    compileOnly("org.apache.iceberg:iceberg-core:1.7.1")
    compileOnly("org.apache.iceberg:iceberg-api:1.7.1")
    compileOnly("org.slf4j:slf4j-api:2.0.13")

    testImplementation("org.junit.jupiter:junit-jupiter:5.10.2")
    testImplementation("org.apache.iceberg:iceberg-core:1.7.1")
    testImplementation("org.apache.iceberg:iceberg-api:1.7.1")
    // MinIO for a local S3 target in tests.
    testImplementation("org.testcontainers:minio:1.20.1")
    testImplementation("org.testcontainers:junit-jupiter:1.20.1")
}

// Pack the library kraken/build.sh made into both jars, where LeanS3NativeBridge
// looks for it: `native/liblean_s3.<ext>`.
tasks.processResources {
    from("../target/release") {
        include("liblean_s3.so", "liblean_s3.dylib")
        into("native")
    }
}

tasks.test {
    useJUnitPlatform()
    jvmArgs("--enable-native-access=ALL-UNNAMED")
    // Tests that need the library are skipped if kraken/build.sh has not made the library.
    val lib = if (System.getProperty("os.name").startsWith("Mac")) "liblean_s3.dylib" else "liblean_s3.so"
    systemProperty("leans3.lib", projectDir.resolve("../target/release/$lib").path)
    environment("AWS_ACCESS_KEY_ID", "AKIDEXAMPLE")
    environment("AWS_SECRET_ACCESS_KEY", "dummy")
}

tasks.named<com.github.jengelman.gradle.plugins.shadow.tasks.ShadowJar>("shadowJar") {
    archiveClassifier.set("all")
    mergeServiceFiles()
}
