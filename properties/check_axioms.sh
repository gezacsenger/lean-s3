#!/usr/bin/env bash
# Fails unless each theorem below rests on Lean's own axioms only.
# Run after `lake build`.
set -euo pipefail
cd "$(dirname "$0")"

theorems=(
  Properties.readRange_exact
  Refinement.sink_write_correct
  Refinement.src_read_correct
  Refinement.encodes_correct
  Refinement.build_url_correct
  Refinement.readRange_compiled_exact
  Refinement.standins_callees
  Refinement.readRange_applies
  Refinement.hex_encode_correct
  Refinement.pure_sign_request_correct
  Refinement.sign_and_apply_headers_correct
  Refinement.readRange_signed_exact
  Refinement.jthrow_correct
  Refinement.jstr_correct
  Refinement.jarg_correct
  Refinement.build_host_correct
  Refinement.readRange_helped_exact
  Refinement.writeNative_correct
  Refinement.curl_pool_key_init_correct
  Refinement.curl_pool_acquire_correct
  Refinement.copy_env_correct
  Refinement.load_creds_correct
  Refinement.lent_back
  Refinement.readRange_pooled_exact
  Refinement.writeNative_pooled_correct
  Assumptions.refServe_contract
  Bugs.buildRange_header_swapped_wrong
)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
{ echo "import LeanS3Kraken"; printf '#print axioms LeanS3Kraken.%s\n' "${theorems[@]}"; } > "$work/axioms.lean"
lake env lean "$work/axioms.lean" | tee "$work/out"

python3 - "$work/out" "${#theorems[@]}" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
lists = re.findall(r"depends on axioms: \[(.*?)\]", text, re.S)
count = len(lists) + text.count("does not depend on any axioms")
extra = {a.strip() for l in lists for a in l.split(",")} - {"propext", "Classical.choice", "Quot.sound"}
if extra or count != int(sys.argv[2]):
    sys.exit(f"axioms: FAILED, {count} of {sys.argv[2]} theorems found, unexpected: {sorted(extra)}")
print("axioms: ok")
PY
