<p align="center">
  <img src="./logo.svg" alt="lean-s3 logo: a bucket with a slim waist" width="220"/>
</p>

# lean-s3

[![build](https://github.com/gezacsenger/lean-s3/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/gezacsenger/lean-s3/actions/workflows/build.yml?query=branch%3Amain)

**S3 clients can corrupt your data without an error. This one comes with a proof about every
GET and PUT: if the call succeeds, the bytes are right.**

lean-s3 is a small S3 client written in C. The proof is about its compiled x86-64 code, and is
checked by [Lean 4](https://lean-lang.org). About 750 lines of C, 29,000 lines of Lean. *Lean* as
in the prover, and as in slim.

<p align="center">
  <img src="./assets/diagram.svg" alt="Your app calls lean-s3, whose compiled GET and PUT code is proved in Lean 4. Below it, libcurl, libc, the JVM, HACL* and Amazon S3 are trusted." width="600"/>
</p>

The proof covers one GET or PUT at a time, and rests on written assumptions about the trusted
parts. HEAD, DELETE, custom endpoints and the Java code are not proved.

## Why

A storage client that fails with an error is a nuisance. One that reports success and gives you
the wrong bytes is much worse, because you may not find out until the original is gone. It
has happened in widely used clients:

- [aws-c-s3 #656](https://github.com/awslabs/aws-c-s3/issues/656): uploads that succeeded, with
  parts of the object in the wrong order. The reporter counted 1,530 corrupted objects out of 7,088.
- [aws-sdk-go-v2 #3526](https://github.com/aws/aws-sdk-go-v2/issues/3526): downloads that
  succeeded, with parts written at the wrong offsets.

Both issues are closed, and both have to do with multipart transfers, which lean-s3 does not do.
They are here to show that "no error" does not always mean "the right bytes". lean-s3 proves that
it does, for each GET and PUT.

## What is proved

For one GET or PUT, all of our own compiled code is proved. If the call returns without an
exception, the bytes are right:

- **GET:** the buffer holds the requested bytes of the requested object, and the call returns
  how many there are. Theorem `readRange_pooled_exact`.
- **PUT:** S3 has stored exactly the bytes in the buffer, under the requested key. Theorem
  `writeNative_pooled_correct`.

If the call throws, it is for one of these reasons:

- **Something outside our code failed:** no memory, no connection, or an error from libcurl,
  libc or the JVM.
- **S3 refused:** it answered the signed request with a status other than 206 for a GET, or
  other than 200 and 204 for a PUT.
- **The credentials are missing or too long:** the access key and the secret can have up to 127
  bytes, and the session token up to 5,119.
- **The name is too long:** the host name `BUCKET.s3.REGION.amazonaws.com` can have up to 255
  bytes, and the URL-encoded key up to 8,190.
- **The buffer cannot be used:** it is not a direct buffer or, for a GET, it is empty.

A PUT that throws may still have stored the object, for example if the connection broke before
the answer arrived.

The theorems are about calls with a bucket, key and region that are not null. The bucket and
region may contain only lowercase letters, digits, `.` and `-`, and the key no zero byte.

Both theorems are in [`Pooled.lean`](./properties/LeanS3Kraken/Refinement/Pooled.lean).

## What is trusted

- **Code that is not ours:** S3, libcurl, libc, the JVM and the
  [HACL\*](./third_party/hacl/README.md) hash functions. What we expect of each is written down
  as a hypothesis of the theorems, in
  [`Assumptions/`](./properties/LeanS3Kraken/Assumptions) and the `Contracts.lean` files in
  [`Refinement/`](./properties/LeanS3Kraken/Refinement).
- **The tools:** Lean, the [Kraken](https://github.com/AeneasVerif/kraken) model of x86-64, and
  [`check_literals.py`](./kraken/check_literals.py), which checks that the code in the proofs is
  the code in the library.

## What is not proved

- **Calls in parallel.** The theorems are about one call at a time. What CI does check is that
  calls on different threads share none of the library's variables, except the few that
  `pthread_once` sets up for the connection pool.
- **That the hypotheses fit together.** This is shown only for a simpler version of the GET
  theorem, [by example](./properties/LeanS3Kraken/Refinement/ReadRange/Satisfiable.lean).
- **Everything else in this repository:** HEAD, DELETE, custom endpoints, closing a thread's
  connections when it ends, and the Java code.

## Check it yourself

The proofs, with [elan](https://github.com/leanprover/elan) installed. The first two builds need
about 4 GB of memory each, so run them one after the other:

```
cd properties
lake build LeanS3Kraken.Spec.UriEncode
lake build LeanS3Kraken.Spec.SignRequestTest
lake build
./check_axioms.sh                    # the proofs add no axioms to Lean's own
python3 ../kraken/check_literals.py  # the proofs are about the code in kraken/pinned/
```

The library, with Docker. If `git diff kraken/pinned` then shows no change except in
`toolchain.lock`, you have built the code that is proved:

```
docker build --platform linux/amd64 -t lean-s3-pin -f kraken/pin.Dockerfile kraken
docker run --rm --platform linux/amd64 -v "$PWD:/w" -w /w lean-s3-pin kraken/pin.sh
```

The result is `target/pin/liblean_s3.so`. CI runs all of these checks.

## Use it

Today you call the library from Java, and a `FileIO` for Apache Iceberg is included. It needs
Linux on x86-64, libcurl and Java 21. To build the jar with Gradle 8.10:

```
mkdir -p target/release && cp target/pin/liblean_s3.so target/release/
(cd jni && gradle test shadowJar)    # jni/build/libs/lean-s3-0.1.0-all.jar
```

For Spark, put the jar on the classpath of the driver and the executors, and set:

```
spark.sql.catalog.NAME.io-impl    io.leans3.LeanS3FileIO
spark.sql.catalog.NAME.s3.region  eu-west-2
```

Credentials come from the environment only: set `AWS_ACCESS_KEY_ID` and
`AWS_SECRET_ACCESS_KEY`, and `AWS_SESSION_TOKEN` if you have one.
A file is written with a single PUT from memory, so it must be smaller than 2 GiB.

## Where things are

| | |
|---|---|
| [`csrc/`](./csrc) | the C code |
| [`properties/`](./properties) | the proofs |
| [`kraken/`](./kraken) | the pinned build of the library, and its checks |
| [`jni/`](./jni) | the Java code and its tests |
| [`third_party/hacl/`](./third_party/hacl) | SHA-256 and HMAC from HACL\* |

[MIT license](./LICENSE)
