#!/usr/bin/env bash
# Pin the shipped liblean_s3 to disassemblable byte sequences for the
# Kraken refinement proofs.
#
# Rebuilds liblean_s3 deterministically at -O1 -fno-inline-functions-
# called-once (keeps the symbol boundaries intact), records its
# SHA-256, and dumps objdump for the C functions the
# `properties/LeanS3Kraken/Refinement/` proofs refer to:
#
#     pure_uri_encode_path   (csrc/sign_pure.c)
#     pure_sign_request      (csrc/sign_pure.c)
#     hex_encode             (csrc/sign_pure.c)
#     pure_sign_result_free  (csrc/sign_pure.c)
#     add_field              (csrc/transport.c)
#     sign_and_apply_headers (csrc/transport.c)
#     Java_io_leans3_LeanS3Transport_writeNative      (csrc/transport.c; in lean_s3_put.S)
#     Java_io_leans3_LeanS3Transport_readRangeNative  (csrc/transport.c; in lean_s3_get.S)
#     sink_write             (csrc/transport.c; libcurl body callback)
#     src_read               (csrc/transport.c; libcurl upload callback)
#     build_url              (csrc/transport.c; the URL given to libcurl)
#     jthrow, jstr, jarg     (csrc/transport.c; exceptions and Java strings)
#     build_host             (csrc/transport.c; picks the pooled handle)
#     curl_pool_acquire      (csrc/transport.c; the pooled handle)
#     with_limits            (csrc/transport.c; its time limits)
#     curl_pool_key_init     (csrc/transport.c; its one-time setup)
#     copy_env, load_creds   (csrc/transport.c; credentials from the environment)
#
# and the string constants, as rodata.txt, and the variables that the library can write to,
# as variables.txt.
#
# Every refinement proof cites the files under `kraken/pinned/` by name.
# Change the .so -> re-run pin.sh -> either the .S is byte-identical and
# the proofs still check, or the .S changed and the proofs must be updated.
#
# Portable on macOS (Apple clang + Apple objdump, Mach-O) and Linux
# (clang/gcc + GNU objdump, ELF). The proofs are about x86-64 Linux: to change
# the pin, run this in the image of pin.Dockerfile.
#
# Usage:  kraken/pin.sh
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
PIN_DIR="$ROOT/kraken/pinned"
PIN_BUILD="$ROOT/target/pin"

CC="${CC:-$(command -v clang || command -v gcc)}"
OBJDUMP="${OBJDUMP:-$(command -v objdump || command -v llvm-objdump)}"
: "${JAVA_HOME:?JAVA_HOME must be set}"

mkdir -p "$PIN_DIR" "$PIN_BUILD/obj"

# Reproducible flags: -O1 keeps a readable call graph (at -O1 clang does
# not fold the small csrc/ helpers into their callers); -g0 and -fno-
# asynchronous-unwind-tables drop frame info we don't need for the lift.
PIN_OPT="-O1 -fno-asynchronous-unwind-tables -g0 -fvisibility=hidden -DNDEBUG"

# _DEFAULT_SOURCE: under -std=c11 glibc hides be32toh & co., which HACL* needs;
# without it the .so links but fails at the first hash.
CFLAGS="-std=c11 -D_DEFAULT_SOURCE -fPIC $PIN_OPT -pthread -ffunction-sections -fdata-sections \
  -I$ROOT/csrc \
  -I$ROOT/third_party/hacl/include \
  -I$ROOT/third_party/hacl/include/krml/minimal"

JNI_INC="-I$JAVA_HOME/include"
case "$(uname)" in
  Darwin) JNI_INC="$JNI_INC -I$JAVA_HOME/include/darwin";;
  *)      JNI_INC="$JNI_INC -I$JAVA_HOME/include/linux";;
esac

echo "[pin] step 1/4 — rebuild liblean_s3 with the pinned flags"
SRCS=(
  "$ROOT/csrc/transport.c"
  "$ROOT/csrc/sign_pure.c"
  "$ROOT/third_party/hacl/src/Hacl_Hash_SHA2.c"
  "$ROOT/third_party/hacl/src/Hacl_HMAC.c"
)
OBJS=()
for src in "${SRCS[@]}"; do
  obj="$PIN_BUILD/obj/$(basename "${src%.c}").o"
  "$CC" $CFLAGS $JNI_INC -c "$src" -o "$obj"
  OBJS+=("$obj")
done

case "$(uname)" in
  Darwin) SOEXT=dylib; SOFLAGS="-dynamiclib"; GCFLAGS="-Wl,-dead_strip";;
  *)      SOEXT=so;    SOFLAGS="-shared -Wl,-soname,liblean_s3.so"; GCFLAGS="-Wl,--gc-sections";;
esac
SO="$PIN_BUILD/liblean_s3.$SOEXT"
"$CC" $SOFLAGS $GCFLAGS -o "$SO" "${OBJS[@]}" -lcurl -lpthread -lm

echo "[pin] step 2/4 — record SHA-256 of the binary"
case "$(uname)" in
  Darwin) sha=$(shasum -a 256 "$SO" | awk '{print $1}');;
  *)      sha=$(sha256sum "$SO" | awk '{print $1}');;
esac
echo "$sha  $(basename "$SO")" > "$PIN_DIR/liblean_s3.sha256"
echo "         $sha"

echo "[pin] step 3/4 — disassemble the refined symbols"
# Symbol names as they land in the shared library. JNI entry points are
# produced by the compiler from the Java native declarations; the inner
# C functions keep their original names. Mach-O prepends an underscore,
# ELF does not — we handle both.
SYMS=(
  "pure_uri_encode_path"
  "pure_sign_request"
  "hex_encode"
  "add_field"
  "pure_sign_result_free"
  "sign_and_apply_headers"
  "Java_io_leans3_LeanS3Transport_writeNative:lean_s3_put"
  "Java_io_leans3_LeanS3Transport_readRangeNative:lean_s3_get"
  "sink_write"
  "src_read"
  "build_url"
  "jthrow"
  "jstr"
  "jarg"
  "build_host"
  "curl_pool_acquire"
  "with_limits"
  "curl_pool_key_init"
  "copy_env"
  "load_creds"
)

# Try GNU-style --disassemble=<sym> first; fall back to Apple's
# --disassemble-symbols=<sym>; finally extract from a full dump by
# the matching "<sym>:" header line.
disassemble_one() {
  local sym="$1" out="$2" tmp="$out.tmp"
  for candidate in "$sym" "_$sym"; do
    if "$OBJDUMP" "--disassemble=$candidate" "$SO" > "$tmp" 2>/dev/null \
        && grep -qE "^[0-9a-f]+ <${candidate}>:" "$tmp"; then
      mv "$tmp" "$out"; return 0
    fi
    if "$OBJDUMP" "--disassemble-symbols=$candidate" "$SO" > "$tmp" 2>/dev/null \
        && grep -qE "^[0-9a-f]+ <${candidate}>:" "$tmp"; then
      mv "$tmp" "$out"; return 0
    fi
  done
  # Fallback: scan full dump and keep the one function.
  "$OBJDUMP" -d "$SO" > "$tmp" 2>/dev/null
  for candidate in "$sym" "_$sym"; do
    if grep -qE "^[0-9a-f]+ <${candidate}>:" "$tmp"; then
      awk -v s="<${candidate}>:" '
        $0 ~ s        {keep=1; print; next}
        keep && /^$/  {keep=0}
        keep          {print}
      ' "$tmp" > "$out"
      rm -f "$tmp"; return 0
    fi
  done
  rm -f "$tmp"; return 1
}

for pair in "${SYMS[@]}"; do
  sym="${pair%%:*}"
  alias="${pair##*:}"
  [ "$alias" = "$pair" ] && alias="$sym"
  out="$PIN_DIR/${alias}.S"
  if disassemble_one "$sym" "$out"; then
    lines=$(grep -cE "^[[:space:]]*[0-9a-f]+:" "$out" || true)
    echo "         $alias: $lines instructions"
  else
    echo "         !! missing: $sym — got inlined or was renamed" >&2
    exit 2
  fi
done

# The string constants those functions point to. ELF only: the proofs are about
# the x86-64 Linux build.
if [ "$(uname)" != "Darwin" ]; then
  "$OBJDUMP" -s -j .rodata "$SO" | sed 1,3d > "$PIN_DIR/rodata.txt"
  "$OBJDUMP" -t "$SO" | grep -E ' O \.t?(data|bss)[[:space:]]' | sort > "$PIN_DIR/variables.txt"
fi

echo "[pin] step 4/4 — record toolchain"
{
  echo "# kraken/pin.sh toolchain lock — re-pinning on a different one"
  echo "# changes the .S bytes and every refinement proof is re-checked."
  echo "uname:     $(uname -smr)"
  echo "cc:        $CC"
  echo "cc_ver:    $("$CC" --version | head -1)"
  echo "objdump:   $OBJDUMP"
  echo "objdump_v: $("$OBJDUMP" --version 2>/dev/null | head -1 || echo 'unknown')"
  echo "cflags:    $PIN_OPT"
} > "$PIN_DIR/toolchain.lock"

echo "[pin] done → $PIN_DIR"
ls -lh "$PIN_DIR" | awk 'NR>1 {printf "         %s  %s\n",$5,$NF}'
