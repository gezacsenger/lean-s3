/*
 * sign_pure.h — SigV4 signer and URI encoder.
 */
#ifndef SIGN_PURE_H
#define SIGN_PURE_H

#include <stddef.h>
#include <stdint.h>

/* Where a function goes in the library. The proofs take our functions to be in this
 * order in memory, and GNU ld sorts sections with these names. */
#ifdef __ELF__
#define PLACE(n) __attribute__((section(".text.sorted." #n)))
#else
#define PLACE(n)
#endif

#ifdef __cplusplus
extern "C" {
#endif

/** URI-encode key per RFC 3986 (unreserved chars + '/' pass through), writing
 *  the result into out (cap bytes). On success, writes a terminating NUL to
 *  out[*out_len]. Returns 0 on success, -1 if out is too small. */
int pure_uri_encode_path(const uint8_t *key, size_t key_len,
                         char *out, size_t cap, size_t *out_len);

typedef struct {
    const char *method;             /* "GET" / "PUT" / "HEAD" / "DELETE" */
    const char *host;               /* e.g. "my-bucket.s3.eu-west-2.amazonaws.com" */
    const char *path;               /* already percent-encoded wire path, starting with '/' */
    const char *query;              /* "" if none */
    const char *amz_date;           /* "YYYYMMDDTHHMMSSZ" */
    const char *date_stamp;         /* "YYYYMMDD" */
    const char *region;
    const char *service;            /* "s3" */
    const char *access_key_id;
    const char *secret_access_key;
    const char *session_token;      /* NULL or "" if none */
    const char *payload_sha256_hex; /* 64 lowercase hex chars */
} pure_sign_request_t;

typedef struct {
    char *authorization;            /* malloc'd, NUL-terminated */
} pure_sign_result_t;

int pure_sign_request(const pure_sign_request_t *req, pure_sign_result_t *res);
void pure_sign_result_free(pure_sign_result_t *res);

#ifdef __cplusplus
}
#endif

#endif
