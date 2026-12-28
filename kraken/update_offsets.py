#!/usr/bin/env python3
"""After a C change and `pin.sh`: replaces the addresses that moved in the Lean proofs.

Only works if the instructions are otherwise the same, and says so if not. Run
`check_literals.py` and `lake build` afterwards. If the example in
`ReadRange/Satisfiable.lean` fails, move `start` in `exLayout` by as many bytes as the
offset in `hx` went down.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
report = subprocess.run([sys.executable, "-B", ROOT / "kraken/check_literals.py"],
                        capture_output=True, text=True).stdout
moved = {}
for line in report.splitlines():
    if not line.lstrip().startswith("instruction "):
        continue
    m = re.search(r"Lean '(.*)', pinned '(.*)'", line)
    old, new = m.groups()
    rip = re.compile(r"-?0x[0-9a-f]+(?=\(%rip\))")
    if rip.sub("", old) != rip.sub("", new) or not rip.search(old):
        sys.exit(f"more than an address changed:\n{line}")
    a, b = rip.search(old)[0], rip.search(new)[0]
    if moved.setdefault(a, b) != b:
        sys.exit(f"{a} moved to both {moved[a]} and {b}; update by hand")

count = 0
for path in (ROOT / "properties/LeanS3Kraken/Refinement").rglob("*.lean"):
    text = path.read_text()
    new, n = re.subn(r"-?\b0x[0-9a-f]+\b", lambda m: moved.get(m[0], m[0]), text)
    if new != text:
        path.write_text(new)
        count += 1
print(f"{len(moved)} addresses moved, {count} files updated")
