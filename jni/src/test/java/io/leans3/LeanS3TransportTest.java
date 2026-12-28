package io.leans3;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

class LeanS3TransportTest {

    @ParameterizedTest
    @ValueSource(strings = {
        "a", "dir/file.parquet", "x%41", "ts=10%3A00/f", "100%", "a#b", "a?b", "a?b#c",
        "sp ace", "a+b", "/leading", "a//b", "d/../a", "dir/", "s3://nested/x", "k\u00e9y"
    })
    void s3KeyIsTakenLiterally(String key) {
        for (String scheme : new String[] {"s3", "s3a"}) {
            LeanS3Transport.Target t = LeanS3Transport.parse(scheme + "://bkt/" + key);
            assertEquals("bkt", t.bucket);
            assertEquals(key, t.key);
        }
    }

    @Test
    void bucketMayContainUnderscore() {
        assertEquals("my_bkt", LeanS3Transport.parse("s3://my_bkt/k").bucket);
    }

    @ParameterizedTest
    @ValueSource(strings = {"s3://bkt", "s3://bkt/", "s3:///key", "gs://bkt/key", "/bkt/key"})
    void rejects(String location) {
        assertThrows(IllegalArgumentException.class, () -> LeanS3Transport.parse(location));
    }

    @Test
    void httpUrlIsDecoded() {
        LeanS3Transport.Target t = LeanS3Transport.parse("https://host/bkt/a%20b");
        assertEquals("bkt", t.bucket);
        assertEquals("a b", t.key);
    }
}
