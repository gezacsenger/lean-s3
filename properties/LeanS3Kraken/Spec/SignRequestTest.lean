module

/-
Published examples for `Spec/Sha256.lean` and `Spec/SignRequest.lean`, checked by Lean's
kernel.
-/
public import LeanS3Kraken.Spec.SignRequest

namespace LeanS3Kraken.Spec

-- FIPS 180-2, appendix B
example : bytesToHexLower (sha256 []) = ascii "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by decide +kernel
example : bytesToHexLower (sha256 (ascii "abc")) = ascii "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by decide +kernel
example : bytesToHexLower (sha256 (ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) =
  ascii "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" := by decide +kernel
-- RFC 4231, cases 2 and 6
example : bytesToHexLower (hmac_sha256 (ascii "Jefe") (ascii "what do ya want for nothing?")) =
  ascii "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843" := by decide +kernel
example : bytesToHexLower (hmac_sha256 (List.replicate 131 0xaa) (ascii "Test Using Larger Than Block-Size Key - Hash Key First")) =
  ascii "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54" := by decide +kernel
-- AWS's example of a signing key
example : bytesToHexLower (signingKey {
    method := [], host := [], path := [], query := [], amzDate := [], sessionToken := [], payloadHash := [], accessKey := []
    dateStamp := ascii "20150830", region := ascii "us-east-1", service := ascii "iam"
    secretKey := ascii "wJalrXUtnFEMI/K7MDENG+bPxRfiCYEXAMPLEKEY" }) =
  ascii "c4afb1cc5771d871763a393e44b703571b55cc28424d1a5e86da6ed3c154a4b9" := by decide +kernel

end LeanS3Kraken.Spec
