module

/-
AWS Signature Version 4, as `pure_sign_request` in `csrc/sign_pure.c` computes it: SHA-256
and HMAC-SHA-256 over a fixed set of headers. `sigv4_check.py` compares this file with
botocore, AWS's own signer, and `SignRequestTest.lean` checks published examples.
-/
public import LeanS3Kraken.Spec.Sha256

@[expose] public section

namespace LeanS3Kraken.Spec

/-- The bytes of a string constant. -/
def ascii (s : String) : List UInt8 := s.toList.map (fun c => c.toUInt8)

/-- The lowercase hex digit for 0 to 15. -/
def hexLower (n : UInt8) : UInt8 :=
  if n < 10 then n + 0x30 else n + 0x57

/-- Two lowercase hex digits per byte. -/
def bytesToHexLower (bs : List UInt8) : List UInt8 :=
  bs.flatMap (fun b =>
    [hexLower (UInt8.ofNat (b.toNat / 16)),
     hexLower (UInt8.ofNat (b.toNat % 16))])

/-- HMAC-SHA-256 (RFC 2104). -/
def hmac_sha256 (key msg : List UInt8) : List UInt8 :=
  let k := if key.length ≤ 64 then key else sha256 key
  let k := k ++ List.replicate (64 - k.length) 0
  sha256 (k.map (· ^^^ 0x5c) ++ sha256 (k.map (· ^^^ 0x36) ++ msg))

/-- What is signed, and with which credentials. -/
structure SignInput where
  method : List UInt8
  host : List UInt8
  /-- The path as sent, percent-encoded and starting with `/`. -/
  path : List UInt8
  query : List UInt8
  /-- `YYYYMMDDTHHMMSSZ` -/
  amzDate : List UInt8
  /-- `YYYYMMDD` -/
  dateStamp : List UInt8
  region : List UInt8
  service : List UInt8
  accessKey : List UInt8
  secretKey : List UInt8
  /-- Empty if there is none. -/
  sessionToken : List UInt8
  /-- The SHA-256 of the body in hex. -/
  payloadHash : List UInt8
deriving Repr

structure SignOutput where
  /-- The value of the `Authorization` header. -/
  authorization : List UInt8
deriving Repr

def canonicalHeaders (i : SignInput) : List UInt8 :=
  ascii "host:" ++ i.host ++ ascii "\nx-amz-content-sha256:" ++ i.payloadHash ++
    ascii "\nx-amz-date:" ++ i.amzDate ++
    (if i.sessionToken = [] then [] else ascii "\nx-amz-security-token:" ++ i.sessionToken) ++ ascii "\n"

def signedHeaders (i : SignInput) : List UInt8 :=
  if i.sessionToken = [] then ascii "host;x-amz-content-sha256;x-amz-date"
  else ascii "host;x-amz-content-sha256;x-amz-date;x-amz-security-token"

def canonicalRequest (i : SignInput) : List UInt8 :=
  i.method ++ ascii "\n" ++ i.path ++ ascii "\n" ++ i.query ++ ascii "\n" ++
    canonicalHeaders i ++ ascii "\n" ++ signedHeaders i ++ ascii "\n" ++ i.payloadHash

def credentialScope (i : SignInput) : List UInt8 :=
  i.dateStamp ++ ascii "/" ++ i.region ++ ascii "/" ++ i.service ++ ascii "/aws4_request"

def stringToSign (i : SignInput) : List UInt8 :=
  ascii "AWS4-HMAC-SHA256\n" ++ i.amzDate ++ ascii "\n" ++ credentialScope i ++ ascii "\n" ++
    bytesToHexLower (sha256 (canonicalRequest i))

def signingKey (i : SignInput) : List UInt8 :=
  hmac_sha256 (hmac_sha256 (hmac_sha256 (hmac_sha256 (ascii "AWS4" ++ i.secretKey) i.dateStamp) i.region) i.service)
    (ascii "aws4_request")

def signature (i : SignInput) : List UInt8 :=
  bytesToHexLower (hmac_sha256 (signingKey i) (stringToSign i))

def pureSignRequest (i : SignInput) : SignOutput where
  authorization := ascii "AWS4-HMAC-SHA256 Credential=" ++ i.accessKey ++ ascii "/" ++ credentialScope i ++
    ascii ", SignedHeaders=" ++ signedHeaders i ++ ascii ", Signature=" ++ signature i

end LeanS3Kraken.Spec
