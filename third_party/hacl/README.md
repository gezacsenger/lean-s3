# HACL\* (vendored)

SHA-256 and HMAC-SHA-256 primitives for `csrc/sign_pure.c`'s SigV4 signer.
Vendored verbatim from the upstream
[hacl-star/hacl-star](https://github.com/hacl-star/hacl-star) repository's
pre-extracted C distribution — F\* specifications and proofs are not
vendored, only the output of KaRaMeL's extraction.

## Upstream

- repository: `https://github.com/hacl-star/hacl-star`
- commit:     `f557259007db9933442dde10aa995c1b00bd3446`
- subtree:    `dist/gcc-compatible/` + `dist/karamel/`

## Trust basis

SHA-256 and HMAC-SHA-256 enter `lean-s3`'s trust base at HACL\*'s F\* proofs
(the artifacts upstream produces). This project trusts:

- HACL\*'s F\* specifications for `SHA2.hash_256` and
  `HMAC.compute_sha2_256` match the FIPS 180-4 / RFC 2104 standards.
- KaRaMeL's extraction preserves semantics from F\* down to the C in
  `src/`.
- The C compiler + linker preserve semantics from the C in `src/` down to
  the asm.

The `properties/` Lake project assumes the first two:
`OutsideSign` in `properties/LeanS3Kraken/Refinement/Sign/Contracts.lean` states what the
signer's proof assumes of the two functions.

## File set

Minimal subset needed for `Hacl_Hash_SHA2_hash_256` +
`Hacl_HMAC_compute_sha2_256`. The HMAC implementation shares a translation
unit with HMAC-MD5, HMAC-SHA1, HMAC-SHA3 and HMAC-Blake2\* — unused siblings
are discarded at link time via `-ffunction-sections -fdata-sections
-Wl,--gc-sections` (Linux) / `-Wl,-dead_strip` (macOS), so their headers
are present but their `.c` bodies are not pulled in.

```
include/
  Hacl_HMAC.h, Hacl_Hash_SHA2.h
  Hacl_Krmllib.h, Hacl_Streaming_Types.h
  Hacl_Hash_SHA3.h, Hacl_Hash_MD5.h, Hacl_Hash_SHA1.h
  Hacl_Hash_Blake2s.h, Hacl_Hash_Blake2b.h, krmllib.h
  internal/
    Hacl_HMAC.h, Hacl_Hash_SHA2.h
    Hacl_Krmllib.h, Hacl_Streaming_Types.h, Hacl_SHA2_Types.h
    Hacl_Hash_SHA3.h, Hacl_Hash_MD5.h, Hacl_Hash_SHA1.h
    Hacl_Hash_Blake2s.h, Hacl_Hash_Blake2b.h
  krml/
    fstar_int.h, c_endianness.h, lowstar_endianness.h
    internal/
      types.h, target.h, builtin.h, callconv.h
      compat.h, debug.h, wasmsupport.h
  krml/minimal/
    FStar_UInt128.h, FStar_UInt128_Verified.h
    FStar_UInt_8_16_32_64.h
    fstar_uint128_gcc64.h, fstar_uint128_msvc.h
    fstar_uint128_struct_endianness.h
    LowStar_Endianness.h
src/
  Hacl_Hash_SHA2.c, Hacl_HMAC.c
```

## Refreshing

```sh
git clone --depth=1 https://github.com/hacl-star/hacl-star.git
# Then re-run the copy script in the project history for this commit.
```

## License

HACL\* is MIT-licensed; see `LICENSE`.
