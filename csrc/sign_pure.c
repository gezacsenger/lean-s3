/*
 * sign_pure.c — byte-level SigV4 signer + URI encoder. Mirrors the spec
 * in properties/LeanS3Kraken/Spec/SignRequest.lean (canonical request +
 * signing-key chain). SHA-256 and HMAC-SHA-256 are delegated to HACL*
 * (third_party/hacl/), whose implementations are verified in F* and
 * extracted to C by KaRaMeL; this file contains none of its own crypto.
 */
#include "sign_pure.h"
#include "Hacl_HMAC.h"
#include "Hacl_Hash_SHA2.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- URI encode per RFC 3986: keep unreserved (A-Za-z0-9-_.~), keep '/',
 * percent-encode every other byte. ----------------------------------- */

static int is_unreserved(uint8_t c) {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') ||
           (c >= '0' && c <= '9') ||
           c == '-' || c == '_' || c == '.' || c == '~';
}

PLACE(03) int pure_uri_encode_path(const uint8_t *key, size_t key_len,
                         char *out, size_t cap, size_t *out_len) {
    static const char H[] = "0123456789ABCDEF";
    size_t o = 0;
    for (size_t i = 0; i < key_len; i++) {
        uint8_t c = key[i];
        if (is_unreserved(c) || c == '/') {
            if (o + 1 >= cap) return -1;
            out[o++] = (char)c;
        } else {
            if (o + 3 >= cap) return -1;
            out[o++] = '%';
            out[o++] = H[c >> 4];
            out[o++] = H[c & 0xF];
        }
    }
    if (o + 1 > cap) return -1;
    out[o] = 0;
    *out_len = o;
    return 0;
}

/* ---- Sign ---------------------------------------------------------- */

static PLACE(04) void hex_encode(const uint8_t *in, size_t n, char *out) {
    static const char H[] = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) {
        out[2*i]   = H[in[i] >> 4];
        out[2*i+1] = H[in[i] & 0xF];
    }
    out[2*n] = 0;
}

static void sha256_hex(const uint8_t *buf, size_t len, char *out_hex) {
    uint8_t h[32];
    Hacl_Hash_SHA2_hash_256(h, (uint8_t *)buf, (uint32_t)len);
    hex_encode(h, 32, out_hex);
}

PLACE(05) int pure_sign_request(const pure_sign_request_t *req, pure_sign_result_t *res) {
    char cheaders[8192];
    char signed_hdr[256];
    int ch_n;
    if (req->session_token && *req->session_token) {
        ch_n = snprintf(cheaders, sizeof cheaders,
            "host:%s\nx-amz-content-sha256:%s\nx-amz-date:%s\nx-amz-security-token:%s\n",
            req->host, req->payload_sha256_hex, req->amz_date, req->session_token);
        snprintf(signed_hdr, sizeof signed_hdr,
            "host;x-amz-content-sha256;x-amz-date;x-amz-security-token");
    } else {
        ch_n = snprintf(cheaders, sizeof cheaders,
            "host:%s\nx-amz-content-sha256:%s\nx-amz-date:%s\n",
            req->host, req->payload_sha256_hex, req->amz_date);
        snprintf(signed_hdr, sizeof signed_hdr,
            "host;x-amz-content-sha256;x-amz-date");
    }
    if (ch_n < 0 || (size_t)ch_n >= sizeof cheaders) return -1;

    char creq[32768];
    int cr_n = snprintf(creq, sizeof creq,
        "%s\n%s\n%s\n%s\n%s\n%s",
        req->method, req->path, req->query,
        cheaders, signed_hdr, req->payload_sha256_hex);
    if (cr_n < 0 || (size_t)cr_n >= sizeof creq) return -1;

    char creq_hash[65];
    sha256_hex((const uint8_t *)creq, (size_t)cr_n, creq_hash);

    char sts[512];
    int st_n = snprintf(sts, sizeof sts,
        "AWS4-HMAC-SHA256\n%s\n%s/%s/%s/aws4_request\n%s",
        req->amz_date, req->date_stamp, req->region, req->service, creq_hash);
    if (st_n < 0 || (size_t)st_n >= sizeof sts) return -1;

    /* Signing key chain */
    uint8_t secret_with_prefix[256];
    size_t sk_len = strlen(req->secret_access_key);
    if (sk_len > sizeof(secret_with_prefix) - 4) return -1;
    memcpy(secret_with_prefix, "AWS4", 4);
    memcpy(secret_with_prefix + 4, req->secret_access_key, sk_len);

    /* Two buffers in turn: HACL* requires the key and the output not to overlap. */
    uint8_t k1[32], k2[32];
    Hacl_HMAC_compute_sha2_256(k1, secret_with_prefix, (uint32_t)(4 + sk_len),
        (uint8_t *)req->date_stamp, (uint32_t)strlen(req->date_stamp));
    Hacl_HMAC_compute_sha2_256(k2, k1, 32,
        (uint8_t *)req->region, (uint32_t)strlen(req->region));
    Hacl_HMAC_compute_sha2_256(k1, k2, 32,
        (uint8_t *)req->service, (uint32_t)strlen(req->service));
    Hacl_HMAC_compute_sha2_256(k2, k1, 32, (uint8_t *)"aws4_request", 12);
    uint8_t sig[32];
    Hacl_HMAC_compute_sha2_256(sig, k2, 32, (uint8_t *)sts, (uint32_t)st_n);
    char sig_hex[65];
    hex_encode(sig, 32, sig_hex);

    char *out = (char *)malloc(1024);
    if (!out) return -1;
    int on = snprintf(out, 1024,
        "AWS4-HMAC-SHA256 Credential=%s/%s/%s/%s/aws4_request, "
        "SignedHeaders=%s, Signature=%s",
        req->access_key_id, req->date_stamp, req->region, req->service,
        signed_hdr, sig_hex);
    if (on < 0 || on >= 1024) { free(out); return -1; }
    res->authorization = out;
    return 0;
}

PLACE(07) void pure_sign_result_free(pure_sign_result_t *r) {
    if (!r) return;
    free(r->authorization);
    r->authorization = NULL;
}
