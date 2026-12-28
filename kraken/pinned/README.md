# `kraken/pinned/`

The compiled code that the refinement proofs are about, in
`properties/LeanS3Kraken/Refinement/`. Produced by `kraken/pin.sh`.

## Files

| File | What it is |
|---|---|
| `liblean_s3.sha256` | SHA-256 of the exact `liblean_s3.{so,dylib}` the `.S` files were extracted from. |
| `toolchain.lock` | The toolchain, kernel, and flags the pin was taken on. Re-pinning on a different one changes the `.S` bytes and every refinement proof re-checks. |
| `pure_uri_encode_path.S` | RFC 3986 URI encoder — proved in `Refinement/ReadRange/UriEncode.lean`. |
| `pure_sign_request.S` | SigV4 signer — proved in `Refinement/SignRequest.lean`. |
| `sign_and_apply_headers.S` | Signs the request and sets the headers — proved in `Refinement/Headers/SignHeaders.lean`. |
| `add_field.S`, `pure_sign_result_free.S` | Called by it — proved in `Refinement/Headers/AddField.lean`. |
| `hex_encode.S` | Lowercase hex, used by the signer — proved in `Refinement/Sign/HexEncode.lean`. |
| `lean_s3_put.S` | PUT operation (JNI entry `Java_io_leans3_LeanS3Transport_writeNative`) — proved in `Refinement/Put/WriteNative.lean`. |
| `lean_s3_get.S` | GET operation (JNI entry `Java_io_leans3_LeanS3Transport_readRangeNative`) — proved in `Refinement/ReadRange.lean`. |
| `build_url.S` | Builds the URL given to libcurl — proved in `Refinement/ReadRange/BuildUrl.lean`. |
| `jthrow.S`, `jstr.S`, `jarg.S`, `build_host.S` | Small helpers of GET and PUT — proved in `Refinement/Helpers/`. |
| `curl_pool_acquire.S`, `with_limits.S`, `curl_pool_key_init.S` | Lends a call one of the thread's curl handles — proved in `Refinement/Pool/Acquire.lean`. |
| `copy_env.S`, `load_creds.S` | Reads the credentials from the environment — proved in `Refinement/Creds/Load.lean`. |
| `rodata.txt` | The library's string constants. `check_literals.py` compares them with the ones the proofs assume. |
| `sink_write.S` | GET write callback — proved in `Refinement/SinkWrite.lean`. |
| `src_read.S` | PUT read callback — proved in `Refinement/SrcRead.lean`. |

## Workflow

Any change to the C sources that the shipped `liblean_s3` depends on:

1. Re-run `kraken/pin.sh`. The `.S` files and `liblean_s3.sha256` are
   regenerated from the new build.
2. Run `kraken/check_literals.py`. It lists every instruction in the Lean
   files that no longer matches the pin. If only addresses moved,
   `kraken/update_offsets.py` replaces them. Then rebuild
   (`cd properties && lake build`).

`kraken/build.sh` uses the same flags as `pin.sh` and warns on Linux if its output is not
the pinned binary. Keep the two sets of flags identical.

## Platform note

The proofs are about x86-64 Linux. Run `pin.sh` in the image of
`kraken/pin.Dockerfile`: another platform or toolchain gives different code.
