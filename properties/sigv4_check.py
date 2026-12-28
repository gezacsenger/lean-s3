#!/usr/bin/env python3
"""Compare `pureSignRequest` in LeanS3Kraken/Spec/SignRequest.lean with botocore, AWS's
own signer, on random requests. Needs `pip install botocore` and a finished `lake build`.

Usage, from properties/:  python3 sigv4_check.py [number of requests] [file for the cases]
"""
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from urllib.parse import quote

from botocore.auth import S3SigV4Auth
from botocore.awsrequest import AWSRequest
from botocore.credentials import Credentials

FIELDS = "method host path query amzDate dateStamp region service accessKey secretKey sessionToken payloadHash".split()
LEAN = """import LeanS3Kraken.Spec.SignRequest
open LeanS3Kraken.Spec
def main (args : List String) : IO Unit := do
  for line in (← IO.FS.lines args[0]!) do
    let f := (line.splitOn "\\t").toArray.map fun s => s.toUTF8.toList
    let out := pureSignRequest ⟨%s⟩
    IO.println (String.fromUTF8! ⟨out.authorization.toArray⟩)
""" % ", ".join(f"f[{i}]!" for i in range(len(FIELDS)))


def case(rng):
    text = lambda chars, lo, hi: "".join(rng.choice(chars) for _ in range(rng.randint(lo, hi)))
    low = "abcdefghijklmnopqrstuvwxyz0123456789"
    b64 = low + low.upper() + "+/="
    token = text(b64, 1, 1500) if rng.random() < 0.5 else None
    creds = Credentials(text(low.upper(), 16, 20), text(b64, 40, 100), token)
    region = rng.choice(["us-east-1", "eu-west-2", "ap-southeast-2", text(low + "-", 3, 20)])
    host = f"{text(low + '-', 3, 40).strip('-') or 'bkt'}.s3.{region}.amazonaws.com"
    key = text(low + " /+%#?=&~._-é漢", 1, 80)
    path = "/" + quote(key, safe="/~")
    body = rng.randbytes(rng.choice([0, 0, 10, 200]))
    req = AWSRequest(rng.choice(["GET", "PUT", "HEAD", "DELETE"]), f"https://{host}{path}", data=body)
    req.context["client_config"] = None
    req.context["payload_signing_enabled"] = True
    S3SigV4Auth(creds, "s3", region).add_auth(req)
    h = req.headers
    date = h["X-Amz-Date"]
    return ([req.method, host, path, "", date, date[:8], region, "s3", creds.access_key, creds.secret_key,
             token or "", h["X-Amz-Content-SHA256"]], h["Authorization"])


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    rng = random.Random(1)
    cases = [case(rng) for _ in range(n)]
    with tempfile.TemporaryDirectory() as tmp:
        data = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(tmp, "cases")
        data.write_text("".join("\t".join(f) + "\n" for f, _ in cases))
        Path(tmp, "Main.lean").write_text(LEAN)
        out = subprocess.run(["lake", "env", "lean", "--run", f"{tmp}/Main.lean", str(data)],
                             cwd=Path(__file__).parent, capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(out) == n, (len(out), n)
    bad = [i for i, (_, want) in enumerate(cases) if re.sub(r",\s*", ", ", want) != out[i]]
    for i in bad[:3]:
        print("request", cases[i][0], "\n  botocore", cases[i][1], "\n  Lean    ", out[i])
    print(f"{n} requests, {sum(1 for f, _ in cases if f[10])} with a session token, {len(bad)} differences")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
