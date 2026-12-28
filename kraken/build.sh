#!/usr/bin/env bash
# Build the shipped liblean_s3.{so,dylib} — the JVM-side native library
# Iceberg's LeanS3FileIO loads at startup.
#
# Links only:
#   - csrc/transport.c   (libcurl S3 I/O: HEAD/GET/PUT/DELETE)
#   - csrc/sign_pure.c   (byte-level SigV4 canonical request + signing-key chain)
#   - third_party/hacl/* (HACL* SHA-256 + HMAC-SHA-256, F*-verified)
#   - -lcurl -lpthread -lm
#
# Usage:  kraken/build.sh [debug|release]   (default: release)
set -euo pipefail

MODE="${1:-release}"
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
OUT="${ROOT}/target/${MODE}"

CC="${CC:-$(command -v clang || command -v gcc)}"

# Release flags are PIN_OPT from pin.sh: the proofs are about that build, so
# with the toolchain in kraken/pinned/toolchain.lock this is the same binary.
case "$MODE" in
  release) OPT="-O1 -fno-asynchronous-unwind-tables -g0 -fvisibility=hidden -DNDEBUG";;
  debug)   OPT="-O0 -g3 -fno-omit-frame-pointer";;
  *) echo "mode must be debug or release" >&2; exit 2;;
esac

mkdir -p "$OUT/obj"

# _DEFAULT_SOURCE: under -std=c11 glibc hides be32toh & co., which HACL* needs;
# without it the .so links but fails at the first hash.
CFLAGS="-std=c11 -D_DEFAULT_SOURCE -fPIC $OPT -pthread -ffunction-sections -fdata-sections \
  -I$ROOT/csrc \
  -I$ROOT/third_party/hacl/include \
  -I$ROOT/third_party/hacl/include/krml/minimal"

JNI_INC="-I${JAVA_HOME:?JAVA_HOME must be set}/include"
case "$(uname)" in
  Darwin) JNI_INC="$JNI_INC -I${JAVA_HOME}/include/darwin";;
  *)      JNI_INC="$JNI_INC -I${JAVA_HOME}/include/linux";;
esac

SRCS=(
  "$ROOT/csrc/transport.c"
  "$ROOT/csrc/sign_pure.c"
  "$ROOT/third_party/hacl/src/Hacl_Hash_SHA2.c"
  "$ROOT/third_party/hacl/src/Hacl_HMAC.c"
)

echo "[build] step 1/3 — compile"
OBJS=()
for src in "${SRCS[@]}"; do
  obj="$OUT/obj/$(basename "${src%.c}").o"
  echo "         cc  $(basename "$src")"
  "$CC" $CFLAGS $JNI_INC -c "$src" -o "$obj"
  OBJS+=("$obj")
done

case "$(uname)" in
  Darwin) SOEXT=dylib; SOFLAGS="-dynamiclib"; GCFLAGS="-Wl,-dead_strip";;
  *)      SOEXT=so;    SOFLAGS="-shared -Wl,-soname,liblean_s3.so"; GCFLAGS="-Wl,--gc-sections";;
esac

echo "[build] step 2/3 — link liblean_s3.$SOEXT"
"$CC" $SOFLAGS $GCFLAGS -o "$OUT/liblean_s3.$SOEXT" "${OBJS[@]}" -lcurl -lpthread -lm

echo "[build] step 3/3 — sanity"
if [ "$MODE" = release ] && [ "$SOEXT" = so ]; then
  if ( cd "$OUT" && sha256sum --status -c "$ROOT/kraken/pinned/liblean_s3.sha256" ); then
    echo "         matches the pinned binary the proofs are about"
  else
    echo "         !! WARNING: differs from the pinned binary; the proofs do not cover it" >&2
  fi
fi
echo "         $OUT/liblean_s3.$SOEXT"
ls -lh "$OUT/liblean_s3.$SOEXT" | awk '{printf "         %s  %s\n",$5,$NF}'
