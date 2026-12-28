module

/-
What we assume about libcurl, as hypotheses of the theorems that use it.

`curlRequest` is the request it sends. When `curl_easy_perform` returns `CURLE_OK`, it has called the write callback
with the response body cut into chunks, in order, nothing missing or repeated.
-/
public import LeanS3Kraken.Spec.HttpBytes

@[expose] public section

namespace LeanS3Kraken.Assumptions

open LeanS3Kraken.Spec

/-- `chunks` are the write-callback calls libcurl made for `resp`. -/
def CurlDelivers (resp : HttpResponse) (chunks : List (List UInt8)) : Prop :=
  chunks.flatten = resp.body

/-- Bytes of S3 bucket and region names. -/
def hostByte (b : UInt8) : Bool :=
  (0x61 ≤ b && b ≤ 0x7A) || (0x30 ≤ b && b ≤ 0x39) || b == 0x2D || b == 0x2E

def lower (b : UInt8) : UInt8 := if 0x41 ≤ b ∧ b ≤ 0x5A then b + 0x20 else b

/-- A header line `Name: value`. Names are case-insensitive, so they are lowered. -/
def parseHeader (line : List UInt8) : List UInt8 × List UInt8 :=
  ((line.takeWhile (· != 0x3A)).map lower,
   ((line.dropWhile (· != 0x3A)).drop 1).dropWhile (· == 0x20))

/-- The GET libcurl sends for an `https://` URL and a list of header lines, when told
    to take the path as it is. The headers libcurl adds itself are left out. Nothing is
    said (`none`) about other URLs, for example with a port or a user name. -/
def curlRequest (url : List UInt8) (lines : List (List UInt8)) : Option HttpRequest :=
  let rest := url.drop 8
  let host := rest.takeWhile (· != 0x2F)
  let target := rest.dropWhile (· != 0x2F)
  if (ascii "https://").isPrefixOf url && host.all hostByte then
    some { method := ascii "GET", host
           path := target.takeWhile (fun b => b != 0x3F && b != 0x23)
           query := match target.dropWhile (fun b => b != 0x3F && b != 0x23) with
             | 0x3F :: q => q.takeWhile (· != 0x23)
             | _ => []
           headers := lines.map parseHeader, body := [] }
  else none

/-- The PUT libcurl sends for an upload of `body`. It adds a `Content-Length` header itself. -/
def curlUpload (url : List UInt8) (lines : List (List UInt8)) (body : List UInt8) : Option HttpRequest :=
  (curlRequest url lines).map ({ · with method := ascii "PUT", body })

end LeanS3Kraken.Assumptions
