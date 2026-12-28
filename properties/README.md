# properties/

The proofs about `lean-s3`, on top of [Kraken](https://github.com/AeneasVerif/kraken)'s
model of x86-64. The code they are about is in `kraken/pinned/`.

```
LeanS3Kraken/
├── Spec/
│   ├── HttpBytes.lean         shared byte-level HttpRequest / HttpResponse
│   ├── UriEncode.lean         RFC 3986 encoder (spec)
│   ├── SignRequest.lean       AWS Signature Version 4
│   ├── SignRequestTest.lean   published examples, checked by the kernel
│   └── Sha256.lean            SHA-256 spec
├── Assumptions/
│   ├── AwsS3Contract.lean     what is assumed about S3, with a service that meets it
│   └── Transport.lean         what is assumed about libcurl
├── Implementation/
│   └── GetRequest.lean        the ranged GET: its request, and what is done with the response
├── Properties/
│   ├── TargetAuthenticity.lean a ranged GET names the requested key and no other
│   └── GetExactness.lean      GET exactness: returned bytes are the object's bytes
├── Refinement/
│   ├── SinkWrite.lean         the code of the GET write callback
│   ├── ReadRange.lean         x86-64 of readRange, entry to return: the GET theorem
│   ├── ReadRange/
│   │   ├── Contracts.lean     the code, and what is assumed of the functions it calls
│   │   ├── BeforeTransfer.lean  entry to curl_easy_perform
│   │   ├── AfterTransfer.lean   curl_easy_perform to return
│   │   ├── BuildUrl.lean      x86-64 of build_url
│   │   ├── UriEncode.lean     x86-64 of the key encoder
│   │   └── Satisfiable.lean   the assumptions can all hold at once: the theorem applied to a call
│   ├── SignRequest.lean       x86-64 of the signer, entry to return
│   ├── Sign/
│   │   ├── Contracts.lean     the code, and what is assumed of the functions it calls
│   │   ├── HexEncode.lean     x86-64 of hex_encode
│   │   ├── StepsBefore.lean, StepsAfter.lean  one lemma per stretch of code
│   │   └── Stages.lean        the stretches joined, stage by stage
│   ├── Headers/
│   │   ├── Contracts.lean     sign_and_apply_headers, and what is assumed of the functions it calls
│   │   ├── StepsBefore.lean, StepsAfter.lean  one lemma per stretch of code
│   │   ├── AddField.lean      x86-64 of add_field and pure_sign_result_free
│   │   ├── Lend.lean, Frame.lean  lemmas about memory and the stack frame
│   │   ├── Stages.lean, Core.lean  the stretches joined
│   │   └── SignHeaders.lean   x86-64 of sign_and_apply_headers, entry to return
│   ├── SignedRead.lean        the GET theorem with the compiled signing code
│   ├── Helpers/               jthrow, jstr, jarg and build_host
│   ├── HelpedRead.lean        the GET theorem with those too
│   ├── Pool/                  the connection pool: its setup, and taking a handle from it
│   ├── Creds/                 the credentials from the environment
│   ├── Callbacks/             the two callbacks, and what is assumed of libcurl, which calls them
│   ├── Pooled.lean            the GET and PUT theorems with these too: the final ones
│   ├── SrcRead.lean           the code of the PUT read callback
│   └── Put/
│       ├── Contracts.lean     writeNative, and what is assumed of the functions it calls
│       ├── Steps.lean         one lemma per stretch of code
│       ├── Finish.lean, Upload.lean, Sign.lean  the stretches joined
│       └── WriteNative.lean   x86-64 of writeNative, entry to return: the PUT theorem
└── Bugs/
    └── ByteShuffleGetRange.lean   demo: a byte-shuffled Range header
                                    is proved to violate buildRange_header
```

There is no `sorry` in this project. `check_axioms.sh` checks that the theorems use only
Lean's own axioms.

## Build

```
cd properties
lake update
lake build
```
