/*
 * lean-s3 transport — libcurl backing for HEAD, ranged GET, single-part
 * PUT, and DELETE. The signed-request bytes are built elsewhere; this
 * file owns the HTTP transport and the JNI glue.
 */
#define _GNU_SOURCE
#include <jni.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <time.h>
#include <curl/curl.h>
#include "Hacl_Hash_SHA2.h"
#include "sign_pure.h"

/* ---- Per-thread CURL handle pool: one handle per bucket host, at most
 *      LEAN_S3_POOL_MAX per thread. curl_easy_reset() clears a handle's options
 *      but keeps its connection, so requests on a thread reuse it. */
#define LEAN_S3_POOL_MAX 8

struct curl_pool_entry {
    char host[256];
    CURL *curl;
};

struct curl_pool {
    struct curl_pool_entry entries[LEAN_S3_POOL_MAX];
    int count;
};

static pthread_key_t g_pool_key;
static int g_pool_key_ok;
static pthread_once_t g_pool_once = PTHREAD_ONCE_INIT;

static void curl_pool_destroy(void *p) {
    struct curl_pool *pool = (struct curl_pool *)p;
    if (!pool) return;
    for (int i = 0; i < pool->count; i++) {
        if (pool->entries[i].curl) curl_easy_cleanup(pool->entries[i].curl);
    }
    free(pool);
}

static PLACE(17) void curl_pool_key_init(void) {
    g_pool_key_ok = pthread_key_create(&g_pool_key, curl_pool_destroy) == 0;
}

/* Ends a transfer that cannot connect in 10 s or moves nothing for 30 s. */
static PLACE(16) __attribute__((noinline)) CURL *with_limits(CURL *c) {
    curl_easy_setopt(c, CURLOPT_NOSIGNAL, 1L);
    curl_easy_setopt(c, CURLOPT_CONNECTTIMEOUT, 10L);
    curl_easy_setopt(c, CURLOPT_LOW_SPEED_LIMIT, 1L);
    curl_easy_setopt(c, CURLOPT_LOW_SPEED_TIME, 30L);
    return c;
}

/* NULL if there is no memory or no thread key. Every libcurl call then reports an error, so
 * callers find out from curl_easy_perform. */
static PLACE(15) CURL *curl_pool_acquire(const char *host) {
    pthread_once(&g_pool_once, curl_pool_key_init);
    if (!g_pool_key_ok) return NULL;
    struct curl_pool *pool = (struct curl_pool *)pthread_getspecific(g_pool_key);
    if (!pool) {
        pool = (struct curl_pool *)calloc(1, sizeof *pool);
        if (!pool) return with_limits(curl_easy_init());
        pthread_setspecific(g_pool_key, pool);
    }
    for (int i = 0; i < pool->count; i++) {
        if (strcmp(pool->entries[i].host, host) == 0) {
            CURL *c = pool->entries[i].curl;
            curl_easy_reset(c);
            return with_limits(c);
        }
    }
    CURL *c = curl_easy_init();
    if (!c) return NULL;
    if (pool->count < LEAN_S3_POOL_MAX) {
        strncpy(pool->entries[pool->count].host, host,
                sizeof pool->entries[0].host - 1);
        pool->entries[pool->count].host[sizeof pool->entries[0].host - 1] = 0;
        pool->entries[pool->count].curl = c;
        pool->count++;
        return with_limits(c);
    }
    /* Pool full: evict oldest (slot 0), shift, insert at the back. */
    curl_easy_cleanup(pool->entries[0].curl);
    memmove(&pool->entries[0], &pool->entries[1],
            (LEAN_S3_POOL_MAX - 1) * sizeof pool->entries[0]);
    strncpy(pool->entries[LEAN_S3_POOL_MAX - 1].host, host,
            sizeof pool->entries[0].host - 1);
    pool->entries[LEAN_S3_POOL_MAX - 1].host[sizeof pool->entries[0].host - 1] = 0;
    pool->entries[LEAN_S3_POOL_MAX - 1].curl = c;
    return with_limits(c);
}

static PLACE(12) void build_host(char *host, size_t cap,
                       const char *bucket, const char *region,
                       const char *endpoint) {
    if (endpoint && *endpoint) {
        const char *p = strstr(endpoint, "://");
        p = p ? p + 3 : endpoint;
        snprintf(host, cap, "%s", p);
    } else {
        snprintf(host, cap, "%s.s3.%s.amazonaws.com",
                 bucket, region ? region : "us-east-1");
    }
    host[cap - 1] = 0; /* snprintf may fail and leave no terminator */
}

/* ---- Small helpers ---------------------------------------------------- */

static PLACE(09) void jthrow(JNIEnv *env, const char *msg) {
    jclass cls = (*env)->FindClass(env, "java/io/IOException");
    if (cls) (*env)->ThrowNew(env, cls, msg);
}

#define NO_MEMORY "lean-s3: out of memory"

/* A copy of `s`, or NULL if `s` is null. Leaves an exception pending if there
 * is no memory, and does nothing if one already is. */
static PLACE(10) char *jstr(JNIEnv *env, jstring s) {
    if (!s || (*env)->ExceptionCheck(env)) return NULL;
    const char *u = (*env)->GetStringUTFChars(env, s, NULL);
    if (!u) {
        /* The JVM need not have thrown anything. */
        if (!(*env)->ExceptionCheck(env)) jthrow(env, NO_MEMORY);
        return NULL;
    }
    char *d = strdup(u);
    (*env)->ReleaseStringUTFChars(env, s, u);
    if (!d) jthrow(env, NO_MEMORY);
    return d;
}

/* The same for an argument that must not be null. */
static PLACE(11) char *jarg(JNIEnv *env, jstring s) {
    if (!s && !(*env)->ExceptionCheck(env)) jthrow(env, "lean-s3: missing argument");
    return jstr(env, s);
}

/* ISO 8601 basic "YYYYMMDDTHHMMSSZ" and date-stamp "YYYYMMDD". */
static void iso8601(char *ts, size_t tn, char *ds, size_t dn) {
    time_t now = time(NULL);
    struct tm tm; gmtime_r(&now, &tm);
    strftime(ts, tn, "%Y%m%dT%H%M%SZ", &tm);
    strftime(ds, dn, "%Y%m%d", &tm);
}

/* ---- Receive sinks ---------------------------------------------------- */

struct mem_sink {
    uint8_t *buf;   /* the direct ByteBuffer's memory */
    size_t cap;
    size_t len;
};

static size_t sink_write(char *ptr, size_t sz, size_t n, void *userp) {
    struct mem_sink *s = (struct mem_sink *)userp;
    size_t total = sz * n;
    size_t room = (s->cap > s->len) ? (s->cap - s->len) : 0;
    size_t take = total < room ? total : room;
    memcpy(s->buf + s->len, ptr, take);
    s->len += take;
    return total; /* always ack: a truncation at the dst is the caller's problem */
}

struct mem_src {
    const uint8_t *buf;
    size_t len;
    size_t off;
};

static PLACE(14) size_t src_read(char *dst, size_t sz, size_t n, void *userp) {
    struct mem_src *s = (struct mem_src *)userp;
    size_t room = sz * n;
    size_t left = s->len - s->off;
    size_t take = room < left ? room : left;
    memcpy(dst, s->buf + s->off, take);
    s->off += take;
    return take;
}

/* parses just the headers we need for HEAD: Content-Length. */
struct head_capture {
    long long content_length;
    char error_code[128];
    char error_msg[256];
};

static size_t head_hdr(char *b, size_t sz, size_t n, void *userp) {
    size_t total = sz * n;
    struct head_capture *h = (struct head_capture *)userp;
    static const char CL[] = "Content-Length:";
    static const char AEC[] = "x-amz-error-code:";
    static const char AEM[] = "x-amz-error-message:";
    if (total > sizeof(CL) - 1 && strncasecmp(b, CL, sizeof(CL) - 1) == 0) {
        const char *v = b + sizeof(CL) - 1;
        while (*v == ' ' || *v == '\t') v++;
        h->content_length = strtoll(v, NULL, 10);
    } else if (total > sizeof(AEC) - 1 && strncasecmp(b, AEC, sizeof(AEC) - 1) == 0) {
        const char *v = b + sizeof(AEC) - 1;
        while (*v == ' ' || *v == '\t') v++;
        size_t j = 0;
        while (*v && *v != '\r' && *v != '\n' && j + 1 < sizeof(h->error_code))
            h->error_code[j++] = *v++;
        h->error_code[j] = 0;
    } else if (total > sizeof(AEM) - 1 && strncasecmp(b, AEM, sizeof(AEM) - 1) == 0) {
        const char *v = b + sizeof(AEM) - 1;
        while (*v == ' ' || *v == '\t') v++;
        size_t j = 0;
        while (*v && *v != '\r' && *v != '\n' && j + 1 < sizeof(h->error_msg))
            h->error_msg[j++] = *v++;
        h->error_msg[j] = 0;
    }
    return total;
}

/* ---- URL building. Virtual-hosted style unless endpoint is given. The key
 *      is percent-encoded exactly as it is for signing, so '?', '#' and '%'
 *      in a key cannot change which object the URL names. Returns NULL if
 *      the encoded key does not fit; curl rejects a NULL URL. ----------- */
#define ENC_KEY_MAX 8191

static PLACE(02) char *build_url(const char *bucket, const char *key,
                       const char *region, const char *endpoint) {
    char *url = NULL;
    char enc_key[ENC_KEY_MAX];
    size_t enc_len = 0;
    if (pure_uri_encode_path((const uint8_t *)key, strlen(key),
                             enc_key, sizeof enc_key, &enc_len) != 0)
        return NULL;
    if (endpoint && *endpoint) {
        asprintf(&url, "%s/%s/%s", endpoint, bucket, enc_key);
    } else {
        asprintf(&url, "https://%s.s3.%s.amazonaws.com/%s",
                 bucket, region ? region : "us-east-1", enc_key);
    }
    return url;
}

/* ---- Credentials from the environment --------------------------------- */

static const char NO_CREDS[] = "AWS credentials not found in the environment";

struct creds {
    char akid[128];
    char secret[128];
    char token[5120];     /* AWS allows 4096 bytes today, and may allow more */
    int  have_token;
};

/* Copies the variable, or "" if it is not set. Returns -1 if it does not fit. */
static PLACE(18) __attribute__((noinline)) int copy_env(char *out, size_t cap, const char *name) {
    const char *v = getenv(name);
    if (!v) v = "";
    size_t n = strlen(v);
    if (n >= cap) return -1;
    memcpy(out, v, n + 1);
    return 0;
}

/* Returns NULL, or what went wrong. */
static PLACE(19) __attribute__((noinline)) const char *load_creds(struct creds *c) {
    if (copy_env(c->akid, sizeof c->akid, "AWS_ACCESS_KEY_ID") != 0 ||
        copy_env(c->secret, sizeof c->secret, "AWS_SECRET_ACCESS_KEY") != 0 ||
        copy_env(c->token, sizeof c->token, "AWS_SESSION_TOKEN") != 0)
        return "AWS credentials in the environment are too long";
    c->have_token = *c->token != 0;
    return *c->akid && *c->secret ? NULL : NO_CREDS;
}

/* ---- Sign + issue ---------------------------------------------------- */

/* Appends a header line. If there is no memory, throws and returns -1; the
 * list is unchanged and still the caller's to free. */
static int add_header(JNIEnv *env, struct curl_slist **hdrs, const char *line) {
    struct curl_slist *h = curl_slist_append(*hdrs, line);
    if (!h) { jthrow(env, NO_MEMORY); return -1; }
    *hdrs = h;
    return 0;
}

/* Appends "NAME: VALUE". Throws and returns -1 if it cannot. */
static PLACE(06) __attribute__((noinline)) int add_field(
    JNIEnv *env, struct curl_slist **hdrs, const char *name, const char *value)
{
    char line[6144];   /* fits a session token */
    int n = snprintf(line, sizeof line, "%s: %s", name, value);
    if (n < 0 || (size_t)n >= sizeof line) {
        jthrow(env, "lean-s3: header too long");
        return -1;
    }
    return add_header(env, hdrs, line);
}

static PLACE(08) int sign_and_apply_headers(
    JNIEnv *env, CURL *curl, struct curl_slist **hdrs,
    const char *method, const char *bucket, const char *key,
    const char *region, const char *body_sha256_hex)
{
    /* Send the path as signed: curl otherwise collapses "." and ".." segments. */
    curl_easy_setopt(curl, CURLOPT_PATH_AS_IS, 1L);
    struct creds cr;
    const char *creds_err = load_creds(&cr);
    if (creds_err) {
        jthrow(env, creds_err);
        return -1;
    }

    char ts[32], ds[16];
    iso8601(ts, sizeof ts, ds, sizeof ds);

    char enc_path[1 + ENC_KEY_MAX];
    size_t enc_len = 0;
    enc_path[0] = '/';
    if (pure_uri_encode_path((const uint8_t *)key, strlen(key),
                             enc_path + 1, sizeof enc_path - 1, &enc_len) != 0) {
        jthrow(env, "URI encode overflow");
        return -1;
    }

    char host[256];
    int host_n = snprintf(host, sizeof host, "%s.s3.%s.amazonaws.com", bucket, region);
    if (host_n < 0 || (size_t)host_n >= sizeof host) {
        jthrow(env, "lean-s3: host name too long");
        return -1;
    }

    pure_sign_request_t sreq = {
        .method = method,
        .host = host,
        .path = enc_path,
        .query = "",
        .amz_date = ts,
        .date_stamp = ds,
        .region = region,
        .service = "s3",
        .access_key_id = cr.akid,
        .secret_access_key = cr.secret,
        .session_token = cr.have_token ? cr.token : NULL,
        .payload_sha256_hex = body_sha256_hex
    };
    pure_sign_result_t sres = {0};
    if (pure_sign_request(&sreq, &sres) != 0) {
        jthrow(env, "pure_sign_request failed");
        return -1;
    }

    /* curl adds the Host header itself, from the URL. */
    int rc = -1;
    if (add_field(env, hdrs, "x-amz-date", ts) == 0 &&
        add_field(env, hdrs, "x-amz-content-sha256", body_sha256_hex) == 0 &&
        (!cr.have_token || add_field(env, hdrs, "x-amz-security-token", cr.token) == 0) &&
        add_field(env, hdrs, "Authorization", sres.authorization) == 0)
        rc = 0;
    pure_sign_result_free(&sres);
    return rc;
}

/* ---- JNI entry points ------------------------------------------------- */

static const char EMPTY_SHA256[] =
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";

JNIEXPORT jlong JNICALL
Java_io_leans3_LeanS3Transport_headNative(
    JNIEnv *env, jclass cls,
    jstring jbucket, jstring jkey, jstring jregion, jstring jendpoint)
{
    (void)cls;
    char *bucket = jarg(env, jbucket);
    char *key = jarg(env, jkey);
    char *region = jarg(env, jregion);
    char *endpoint = jstr(env, jendpoint);
    char *url = NULL;
    long rc = -1;
    if ((*env)->ExceptionCheck(env)) goto done;
    url = build_url(bucket, key, region, endpoint);
    char host[256]; build_host(host, sizeof host, bucket, region, endpoint);
    CURL *curl = curl_pool_acquire(host);
    struct curl_slist *hdrs = NULL;
    struct head_capture hc = {-1};
    if (sign_and_apply_headers(env, curl, &hdrs, "HEAD",
                               bucket, key, region, EMPTY_SHA256) == 0) {
        curl_easy_setopt(curl, CURLOPT_URL, url);
        curl_easy_setopt(curl, CURLOPT_NOBODY, 1L);
        curl_easy_setopt(curl, CURLOPT_HTTPHEADER, hdrs);
        curl_easy_setopt(curl, CURLOPT_HEADERFUNCTION, head_hdr);
        curl_easy_setopt(curl, CURLOPT_HEADERDATA, &hc);
        if (getenv("LEAN_S3_VERBOSE")) {
            fprintf(stderr, "lean-s3: HEAD %s\n", url);
            curl_easy_setopt(curl, CURLOPT_VERBOSE, 1L);
        }
        CURLcode r = curl_easy_perform(curl);
        if (r == CURLE_OK) {
            long status = 0;
            curl_easy_getinfo(curl, CURLINFO_RESPONSE_CODE, &status);
            if (status == 200 || status == 204) rc = (long)hc.content_length;
            else {
                char msg[512];
                snprintf(msg, sizeof msg, "HEAD %s: HTTP %ld [%s] %s",
                    key, status, hc.error_code, hc.error_msg);
                jthrow(env, msg);
            }
        } else {
            jthrow(env, curl_easy_strerror(r));
        }
    }
    curl_slist_free_all(hdrs);
done:
    free(url); free(bucket); free(key); free(region); free(endpoint);
    return rc;
}

JNIEXPORT PLACE(01) jint JNICALL
Java_io_leans3_LeanS3Transport_readRangeNative(
    JNIEnv *env, jclass cls,
    jstring jbucket, jstring jkey, jlong position, jobject dst,
    jstring jregion, jstring jendpoint)
{
    (void)cls;
    char *bucket = jarg(env, jbucket);
    char *key = jarg(env, jkey);
    char *region = jarg(env, jregion);
    char *endpoint = jstr(env, jendpoint);
    char *url = NULL;
    struct mem_sink sink = { NULL, 0, 0 };
    if ((*env)->ExceptionCheck(env)) goto done;
    url = build_url(bucket, key, region, endpoint);
    uint8_t *buf = (*env)->GetDirectBufferAddress(env, dst);
    jlong cap = (*env)->GetDirectBufferCapacity(env, dst);
    sink.buf = buf;
    if (!buf || cap <= 0) {
        jthrow(env, "readRange: ByteBuffer must be direct and non-empty");
        goto done;
    }
    sink.cap = (size_t)cap;
    char host[256]; build_host(host, sizeof host, bucket, region, endpoint);
    CURL *curl = curl_pool_acquire(host);
    struct curl_slist *hdrs = NULL;
    char range[64];
    snprintf(range, sizeof range, "Range: bytes=%lld-%lld",
             (long long)position, (long long)(position + cap - 1));
    if (sign_and_apply_headers(env, curl, &hdrs, "GET",
                               bucket, key, region, EMPTY_SHA256) == 0) {
        struct curl_slist *all = curl_slist_append(hdrs, range);
        if (!all) { jthrow(env, NO_MEMORY); goto free_hdrs; }
        hdrs = all;
        curl_easy_setopt(curl, CURLOPT_URL, url);
        curl_easy_setopt(curl, CURLOPT_HTTPHEADER, hdrs);
        curl_easy_setopt(curl, CURLOPT_WRITEFUNCTION, sink_write);
        curl_easy_setopt(curl, CURLOPT_WRITEDATA, &sink);
        CURLcode r = curl_easy_perform(curl);
        if (r != CURLE_OK) {
            jthrow(env, curl_easy_strerror(r));
        } else {
            long status = 0;
            curl_easy_getinfo(curl, CURLINFO_RESPONSE_CODE, &status);
            /* A 200 means Range was ignored: the body starts at byte 0, not
             * at `position`. */
            if (status != 206) {
                char msg[128];
                snprintf(msg, sizeof msg, "GET %s: HTTP %ld", key, status);
                jthrow(env, msg);
            }
        }
    }
free_hdrs:
    curl_slist_free_all(hdrs);
done:
    free(url); free(bucket); free(key); free(region); free(endpoint);
    return (jint)sink.len;
}

JNIEXPORT PLACE(13) void JNICALL
Java_io_leans3_LeanS3Transport_writeNative(
    JNIEnv *env, jclass cls,
    jstring jbucket, jstring jkey, jobject src,
    jstring jregion, jstring jendpoint)
{
    (void)cls;
    char *bucket = jarg(env, jbucket);
    char *key = jarg(env, jkey);
    char *region = jarg(env, jregion);
    char *endpoint = jstr(env, jendpoint);
    char *url = NULL;
    if ((*env)->ExceptionCheck(env)) goto done;
    url = build_url(bucket, key, region, endpoint);
    uint8_t *buf = (*env)->GetDirectBufferAddress(env, src);
    jlong cap = (*env)->GetDirectBufferCapacity(env, src);
    if (!buf) { jthrow(env, "writeNative: direct ByteBuffer required"); goto done; }

    char sha256_hex[65] = {0};
    {
        uint8_t h[32];
        Hacl_Hash_SHA2_hash_256(h, buf, (uint32_t)cap);
        static const char H[] = "0123456789abcdef";
        for (int i = 0; i < 32; i++) {
            sha256_hex[2*i]   = H[h[i] >> 4];
            sha256_hex[2*i+1] = H[h[i] & 0xF];
        }
    }

    struct mem_src ms = { buf, (size_t)cap, 0 };
    char host[256]; build_host(host, sizeof host, bucket, region, endpoint);
    CURL *curl = curl_pool_acquire(host);
    struct curl_slist *hdrs = NULL;
    if (sign_and_apply_headers(env, curl, &hdrs, "PUT",
                               bucket, key, region, sha256_hex) == 0) {
        curl_easy_setopt(curl, CURLOPT_URL, url);
        curl_easy_setopt(curl, CURLOPT_UPLOAD, 1L);
        curl_easy_setopt(curl, CURLOPT_HTTPHEADER, hdrs);
        curl_easy_setopt(curl, CURLOPT_READFUNCTION, src_read);
        curl_easy_setopt(curl, CURLOPT_READDATA, &ms);
        curl_easy_setopt(curl, CURLOPT_INFILESIZE_LARGE, (curl_off_t)cap);
        CURLcode r = curl_easy_perform(curl);
        if (r != CURLE_OK) {
            jthrow(env, curl_easy_strerror(r));
        } else {
            long status = 0;
            curl_easy_getinfo(curl, CURLINFO_RESPONSE_CODE, &status);
            if (status != 200 && status != 204) {
                char msg[128];
                snprintf(msg, sizeof msg, "PUT %s: HTTP %ld", key, status);
                jthrow(env, msg);
            }
        }
    }
    curl_slist_free_all(hdrs);
done:
    free(url); free(bucket); free(key); free(region); free(endpoint);
}

JNIEXPORT void JNICALL
Java_io_leans3_LeanS3Transport_deleteNative(
    JNIEnv *env, jclass cls,
    jstring jbucket, jstring jkey, jstring jregion, jstring jendpoint)
{
    (void)cls;
    char *bucket = jarg(env, jbucket);
    char *key = jarg(env, jkey);
    char *region = jarg(env, jregion);
    char *endpoint = jstr(env, jendpoint);
    char *url = NULL;
    if ((*env)->ExceptionCheck(env)) goto done;
    url = build_url(bucket, key, region, endpoint);
    char host[256]; build_host(host, sizeof host, bucket, region, endpoint);
    CURL *curl = curl_pool_acquire(host);
    struct curl_slist *hdrs = NULL;
    if (sign_and_apply_headers(env, curl, &hdrs, "DELETE",
                               bucket, key, region, EMPTY_SHA256) == 0) {
        curl_easy_setopt(curl, CURLOPT_URL, url);
        curl_easy_setopt(curl, CURLOPT_CUSTOMREQUEST, "DELETE");
        curl_easy_setopt(curl, CURLOPT_HTTPHEADER, hdrs);
        CURLcode r = curl_easy_perform(curl);
        if (r != CURLE_OK) {
            jthrow(env, curl_easy_strerror(r));
        } else {
            long status = 0;
            curl_easy_getinfo(curl, CURLINFO_RESPONSE_CODE, &status);
            if (status != 204 && status != 200) {
                char msg[128];
                snprintf(msg, sizeof msg, "DELETE %s: HTTP %ld", key, status);
                jthrow(env, msg);
            }
        }
    }
    curl_slist_free_all(hdrs);
done:
    free(url); free(bucket); free(key); free(region); free(endpoint);
}

