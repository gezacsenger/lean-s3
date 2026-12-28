#!/usr/bin/env python3
"""Check that each `⸨prog| …⸩` literal in properties/ is the pinned function.

Instructions must match one for one. Jumps inside the function must land on the
same instruction. Calls out of the function must use one label per symbol.

Also check the assumptions `Literals` in ReadRange.lean, `SignLiterals` in
Sign/Contracts.lean, `HeaderLiterals` in Headers/Contracts.lean, `HelperLiterals` in
Helpers/Contracts.lean and `PutLiterals` in Put/Contracts.lean: each constant the code
points to must be at that address in the pinned library. `PoolLiterals` in
Pool/Contracts.lean is the same for the variables of the connection pool.

Also check that the functions are in the library in the order the proofs put them in.

Also check that calls on different threads share no variables of the library but those that
`pthread_once` sets up. The theorems are about one call at a time and do not say this.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REFINEMENT = ROOT / "properties/LeanS3Kraken/Refinement"
PAIRS = [
    ("SinkWrite.lean", "sink_write.S"),
    ("ReadRange/Contracts.lean", "lean_s3_get.S"),
    ("ReadRange/BuildUrl.lean", "build_url.S"),
    ("ReadRange/UriEncode.lean", "pure_uri_encode_path.S"),
    ("Sign/HexEncode.lean", "hex_encode.S"),
    ("Sign/Contracts.lean", "pure_sign_request.S"),
    ("Headers/Contracts.lean:addFieldAsm", "add_field.S"),
    ("Headers/Contracts.lean:signResultFreeAsm", "pure_sign_result_free.S"),
    ("Headers/Contracts.lean:signAndApplyAsm", "sign_and_apply_headers.S"),
    ("Helpers/Contracts.lean:jthrowAsm", "jthrow.S"),
    ("Helpers/Contracts.lean:jstrAsm", "jstr.S"),
    ("Helpers/Contracts.lean:jargAsm", "jarg.S"),
    ("Helpers/Contracts.lean:buildHostAsm", "build_host.S"),
    ("Put/Contracts.lean:writeNativeAsm", "lean_s3_put.S"),
    ("SrcRead.lean", "src_read.S"),
    ("Pool/Contracts.lean:poolAcquireAsm", "curl_pool_acquire.S"),
    ("Pool/Contracts.lean:withLimitsAsm", "with_limits.S"),
    ("Pool/Contracts.lean:keyInitAsm", "curl_pool_key_init.S"),
    ("Creds/Contracts.lean:copyEnvAsm", "copy_env.S"),
    ("Creds/Contracts.lean:loadCredsAsm", "load_creds.S"),
]
# The fields of `PoolLiterals`: what they say, and the symbol it stands for.
POOL_SYMBOLS = {
    "init": ('(entry (Headers (Helpers (Put (Pooled ext)))) "curl_pool_key_init").toBitVec', "curl_pool_key_init"),
    "once": ("T.onceVar", "g_pool_once"),
    "ok": ("T.okVar", "g_pool_key_ok"),
    "key": ("T.keyVar", "g_pool_key"),
    "key_again": ("T.keyVar", "g_pool_key"),
    "destroy": ("T.destroy", "curl_pool_destroy"),
    "key_made": ("T.keyVar", "g_pool_key"),
    "ok_set": ("T.okVar", "g_pool_key_ok"),
}
# All that the library can write to. `completed.0` is the compiler's, for unloading the library.
VARIABLES = {"g_pool_once", "g_pool_key_ok", "g_pool_key", "completed.0"}
# All that the proved code does with them. The only writes are in `curl_pool_key_init`, which
# `pthread_once` runs once, before any of the reads.
SHARED = {
    ("curl_pool_acquire.S", "lea VAR,%rdi", "g_pool_once"),
    ("curl_pool_acquire.S", "cmpl $0x0,VAR", "g_pool_key_ok"),
    ("curl_pool_acquire.S", "mov VAR,%edi", "g_pool_key"),
    ("curl_pool_key_init.S", "lea VAR,%rdi", "g_pool_key"),
    ("curl_pool_key_init.S", "mov %eax,VAR", "g_pool_key_ok"),
}
BRANCH = re.compile(r"(call|j[a-z]+)\s+(?!\*)(\S+)$")


def norm(insn):
    insn = re.sub(r"\s*(#|--).*", "", insn).strip()
    return re.sub(r"\s*,\s*", ",", re.sub(r"\s+", " ", insn))


def pinned(path):
    rows = []
    for line in path.read_text().splitlines():
        cols = line.split("\t")
        m = re.match(r"\s+([0-9a-f]+):$", cols[0])
        if m and len(cols) >= 3:
            rows.append((int(m[1], 16), cols[2]))
    index = {addr: i for i, (addr, _) in enumerate(rows)}
    out = []
    for _, text in rows:
        m = re.match(r"(call|j[a-z]+)\s+([0-9a-f]+) <([^>]+)>", text)
        if m:
            addr = int(m[2], 16)
            out.append((m[1], index[addr] if addr in index else m[3]))
        else:
            out.append(norm(text))
    return out


def program(lean):
    """The text of a literal. `FILE:NAME` is the one called NAME in a file with several."""
    path, _, name = lean.partition(":")
    head = rf"def {name} : Program " if name else ""
    return re.search(head + r":= ⸨prog\|(.*?)⸩", (REFINEMENT / path).read_text(), re.S)[1]


def literal(lean):
    body = program(lean)
    insns, labels = [], {}
    for line in body.splitlines():
        line = norm(line)
        if line.endswith(":"):
            labels[line[:-1]] = len(insns)
        elif line:
            insns.append(line)
    out = []
    for text in insns:
        m = BRANCH.match(text)
        out.append((m[1], labels.get(m[2], m[2])) if m else text)
    return out


def check(lean, asm):
    want, got = pinned(asm), literal(lean)
    errors = []
    if len(want) != len(got):
        errors.append(f"{len(got)} instructions in Lean, {len(want)} pinned")
    names = {}
    for i, (w, g) in enumerate(zip(want, got)):
        if isinstance(w, tuple) and isinstance(g, tuple) and isinstance(w[1], str) and isinstance(g[1], str):
            same = w[0] == g[0] and names.setdefault(w[1], g[1]) == g[1]
        else:
            same = w == g
        if not same:
            errors.append(f"instruction {i}: Lean {g!r}, pinned {w!r}")
    if len(set(names.values())) != len(names):
        errors.append("one label stands for two symbols")
    return len(want), errors


def directives(lean):
    """The lines of a literal, labels included: what `pcAt` counts."""
    return [line for line in map(norm, program(lean).splitlines()) if line]


def addresses(asm):
    """The address of each instruction and, last, of the end of the function."""
    rows = [line.split("\t") for line in asm.read_text().splitlines() if re.match(r"\s+[0-9a-f]+:\t", line)]
    starts = [int(cols[0].strip(" :"), 16) for cols in rows if len(cols) >= 3]
    last = rows[-1]
    return starts + [int(last[0].strip(" :"), 16) + len(last[1].split())]


def rodata(path):
    data = {}
    for line in path.read_text().splitlines():
        m = re.match(r" ([0-9a-f]+) ((?:[0-9a-f]+ ){1,4})", line)
        if m:
            for i, b in enumerate(bytes.fromhex(m[2].replace(" ", ""))):
                data[int(m[1], 16) + i] = b
    return data


def check_constants(pins):
    linked = [pair for pair in PAIRS if pair[0] != "SinkWrite.lean"]
    lines, after = [], []
    for lean, asm in linked:
        at = addresses(pins / asm)
        n = 0
        for line in directives(lean):
            n += not line.endswith(":")
            lines.append(line)
            after.append(at[n])
    data = rodata(pins / "rodata.txt")
    body = ""
    for lean, name in (("ReadRange.lean", "Literals"), ("Sign/Contracts.lean", "SignLiterals"),
                       ("Headers/Contracts.lean", "HeaderLiterals"),
                       ("Helpers/Contracts.lean", "HelperLiterals"),
                       ("Put/Contracts.lean", "PutLiterals"),
                       ("Creds/Contracts.lean", "CredsLiterals")):
        text = (REFINEMENT / lean).read_text()
        body += re.search(rf"structure {name} .*?where\n(.*?)(?:\nend)?\n\n", text, re.S)[1] + "\n"
    sha = re.search(r'def emptySha .*ascii "([^"]*)"', (REFINEMENT / linked[0][0]).read_text())[1]
    errors = []
    digits = {name: re.search(rf'def {name} .*ascii "([^"]*)"', (REFINEMENT / linked[k][0]).read_text())[1]
              for name, k in (("hexDigits", 2), ("hexLowers", 3))}
    fields = [line for line in body.splitlines() if not line.strip().startswith("/--")]
    for field in fields:
        m = re.match(r"  (\w+) : .*?pcAt \((?:Link|Signer|Headers) (?:ext|\(Helpers (?:ext|\(Put (?:ext|\(Pooled \(Keys ext\)\))\))\))\) (\d+)\)\.toBitVec ([+-]) 0x([0-9a-f]+)#64(.*)", field)
        if not m:
            errors.append(f"cannot read {field.strip()!r}")
            continue
        name, k, off, claim = m[1], int(m[2]), int(m[3] + m[4], 16), m[5]
        # `pcAt k` is the address after the `lea`, which is directive k - 1.
        lea = re.match(r"lea (-?0x[0-9a-f]+)\(%rip\)", lines[k - 1])
        if not lea or int(lea[1], 16) != off:
            errors.append(f"{name}: directive {k - 1} is {lines[k - 1]!r}")
            continue
        target = after[k - 1] + off
        callback = {"sink": ("w.sinkWrite", "sink_write"), "source": ("w.srcRead", "src_read")}.get(name)
        if callback:
            field_name, function = callback
            if f"= {field_name}" not in claim or target != addresses(pins / f"{function}.S")[0]:
                errors.append(f"{name}: {target:#x} is not {function}")
            continue
        table = re.search(r"\((hexDigits|hexLowers)\.At", field)
        if table:
            want = digits[table[1]].encode()
        else:
            empty = claim.endswith(") []")
            text = "" if empty else sha if "emptySha" in claim else re.search(r'ascii "([^"]*)"', claim)[1]
            want = text.replace("\\n", "\n").encode() + b"\0"
        if "≠" in claim and not claim.endswith(f" ∧ {field.partition('w.Lit (')[2].partition(') (ascii')[0]} ≠ 0#64"):
            errors.append(f"{name}: the address that is not null is another one")
        got = bytes(data.get(target + i, 1) for i in range(len(want)))
        if want != got:
            errors.append(f"{name}: at {target:#x} the library has {got!r}, not {want!r}")
    return len(fields), errors


def check_pool(pins):
    """Each field of `PoolLiterals`, against the symbol that the pinned instruction names."""
    lines, rows = [], []
    for lean, asm in PAIRS:
        if lean == "SinkWrite.lean":
            continue
        code = [line.split("\t")[2] for line in (pins / asm).read_text().splitlines() if len(line.split("\t")) >= 3]
        n = 0
        for line in directives(lean):
            lines.append(line)
            rows.append(None if line.endswith(":") else code[n])
            n += not line.endswith(":")
    text = (REFINEMENT / "Pool/Contracts.lean").read_text()
    body = re.search(r"structure PoolLiterals .*?where\n(.*?)(?:\nend)?\n\n", text, re.S)[1]
    fields = [line for line in body.splitlines() if not line.strip().startswith("/--")]
    errors, seen = [], []
    for field in fields:
        m = re.match(r"  (\w+) : \(pcAt \(Headers \(Helpers \(Put \(Pooled ext\)\)\)\) (\d+)\)\.toBitVec \+ (0x[0-9a-f]+)#64 = (.*)$", field)
        if not m or m[1] not in POOL_SYMBOLS:
            errors.append(f"cannot read {field.strip()!r}")
            continue
        name, k, off = m[1], int(m[2]), m[3]
        part, symbol = POOL_SYMBOLS[name]
        seen.append(name)
        row = rows[k - 1] or ""
        if not re.search(rf"[ ,]{off}\(%rip\)", row) or not row.endswith(f"<{symbol}>"):
            errors.append(f"{name}: directive {k - 1} is {row or lines[k - 1]!r}")
        if m[4] != part:
            errors.append(f"{name}: is {m[4]}, not {part}")
    if sorted(seen) != sorted(POOL_SYMBOLS):
        errors.append(f"fields {seen}")
    return len(fields), errors


def check_order(pins):
    """`Headers (Helpers (Put (Pooled (Keys ext))))`, after `readRangeAsm`, against the library."""
    text = "\n".join((REFINEMENT / lean).read_text() for lean in sorted({lean.partition(":")[0] for lean, _ in PAIRS}))
    parts = dict(re.findall(r"^abbrev (\w+) \(ext : Program\) : Program := (.*)$", text, re.M))
    order = "readRangeAsm " + parts["Headers"].replace("ext", parts["Helpers"].replace("ext", parts["Put"].replace("ext", parts["Pooled"].replace("ext", parts["Keys"]))))
    while any(re.search(rf"\b{name}\b", order) for name in parts):
        for name, body in parts.items():
            order = re.sub(rf"\b{name}\b", body.replace("ext", ""), order)
    names = re.findall(r"\w+Asm\b", order)
    asm = {re.search(r"def (\w+) : Program := ⸨prog\|", (REFINEMENT / lean).read_text())[1] if ":" not in lean
           else lean.partition(":")[2]: pinned_file for lean, pinned_file in PAIRS}
    missing = set(asm) - set(names) - {"sinkWriteAsm"}
    errors = [f"{name} is not in the order" for name in sorted(missing)]
    for a, b in zip(names, names[1:]):
        if addresses(pins / asm[a])[-1] > addresses(pins / asm[b])[0]:
            errors.append(f"{asm[a]} comes after {asm[b]} in the library")
    # `WithSink`: `sink_write` comes after `load_creds`, with other code between them.
    if addresses(pins / "load_creds.S")[-1] > addresses(pins / "sink_write.S")[0]:
        errors.append("load_creds.S comes after sink_write.S in the library")
    return len(names) + 1, errors


def check_shared(pins):
    """What the proved code refers to, other than constants and code."""
    found = {line.split()[-1] for line in (pins / "variables.txt").read_text().splitlines()}
    errors = [f"the library has the variable {name}" for name in sorted(found - VARIABLES)]
    data = rodata(pins / "rodata.txt")
    uses = set()
    for _, asm in PAIRS:
        for line in (pins / asm).read_text().splitlines():
            m = re.search(r"\t([^\t]*?)-?0x[0-9a-f]+\(%rip\)(\S*)\s+# ([0-9a-f]+) <(.*)>$", line)
            if not m:
                if "%rip" in line:
                    errors.append(f"cannot read {line!r}")
                continue
            # Code comes before the constants, variables after them.
            if int(m[3], 16) > max(data):
                uses.add((asm, norm(f"{m[1]}VAR{m[2]}"), m[4]))
    errors += [f"{asm}: {insn}, with {name} for VAR" for asm, insn, name in sorted(uses - SHARED)]
    errors += [f"gone, so remove it from SHARED: {use}" for use in sorted(SHARED - uses)]
    return len(found), errors


def main():
    pins = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "kraken/pinned"
    failed = False
    for lean, asm in PAIRS:
        n, errors = check(lean, pins / asm)
        print(f"{lean} vs {asm}: " + ("ok" if not errors else "MISMATCH") + f" ({n} instructions)")
        for e in errors:
            print("  " + e)
        failed |= bool(errors)
    n, errors = check_constants(pins)
    print("constants vs rodata.txt: " + ("ok" if not errors else "MISMATCH") + f" ({n} constants)")
    for e in errors:
        print("  " + e)
    failed |= bool(errors)
    n, errors = check_pool(pins)
    print("variables of the pool: " + ("ok" if not errors else "MISMATCH") + f" ({n} addresses)")
    for e in errors:
        print("  " + e)
    failed |= bool(errors)
    n, errors = check_order(pins)
    print("order of the functions: " + ("ok" if not errors else "MISMATCH") + f" ({n} functions)")
    for e in errors:
        print("  " + e)
    failed |= bool(errors)
    n, errors = check_shared(pins)
    print("variables shared by threads: " + ("ok" if not errors else "MISMATCH") + f" ({n} variables)")
    for e in errors:
        print("  " + e)
    return failed or bool(errors)


if __name__ == "__main__":
    sys.exit(main())
