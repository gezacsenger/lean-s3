module

/-
What we assume about S3, as a hypothesis of the theorems that use it.

S3 is closed source, so its behaviour has to be assumed. `S3Contract` is a
predicate on an arbitrary service rather than a set of global axioms, so a
mistake here can only weaken the theorems that mention it. `refServe_contract`
shows that a service meeting it exists, so it is not contradictory.
-/
public import LeanS3Kraken.Spec.HttpBytes

@[expose] public section

namespace LeanS3Kraken.Assumptions

open LeanS3Kraken.Spec

/-- One exchange with a region's endpoint: the response and the state after it. -/
abbrev Service := S3State → HttpRequest → HttpResponse × S3State

/-- `req` addresses `key` in `bucket`, virtual-hosted style:
    host `BUCKET.s3.REGION.amazonaws.com`, path `/ENCODED-KEY`. -/
def AddressedTo (region : List UInt8) (req : HttpRequest) (bucket key : List UInt8) : Prop :=
  req.host = bucket ++ (ascii ".s3." ++ region ++ ascii ".amazonaws.com") ∧
  req.path = 0x2F :: encodeBytes key

/-- A request addresses at most one object. -/
theorem AddressedTo.unique {region : List UInt8} {req : HttpRequest} {b k b' k' : List UInt8}
    (h : AddressedTo region req b k) (h' : AddressedTo region req b' k') : b = b' ∧ k = k' :=
  ⟨List.append_cancel_right (h.1.symm.trans h'.1),
   encodeBytes_injective (List.cons.inj (h.2.symm.trans h'.2)).2⟩

/-- What S3 documents for GetObject with `Range`, and for PutObject. -/
structure S3Contract (region : List UInt8) (serve : Service) : Prop where
  /-- A 206 answer to a GET for bytes `first-last` carries exactly those bytes of
      the addressed object (fewer if the object ends sooner). -/
  partial_content : ∀ (st : S3State) (req : HttpRequest) (bucket key : List UInt8) (first last : Nat),
    req.method = ascii "GET" →
    AddressedTo region req bucket key →
    headerLookup req.headers hdrRange = some (rangeHeaderBytes first last) →
    (serve st req).1.status = 206 →
    ∃ bs, st.objects bucket key = some bs ∧ (serve st req).1.body = sliceBytes bs first last
  /-- A success answer to a PUT means the addressed object now holds the request body. -/
  stores_body : ∀ (st : S3State) (req : HttpRequest) (bucket key : List UInt8),
    req.method = ascii "PUT" →
    AddressedTo region req bucket key →
    (serve st req).1.status = 200 ∨ (serve st req).1.status = 204 →
    (serve st req).2.objects bucket key = some req.body

/-! ### The contract can be met -/

open Classical in
/-- A small S3: GET, ranged GET and PUT on an object map. -/
noncomputable def refServe (region : List UInt8) : Service := fun st req =>
  if h : ∃ t : List UInt8 × List UInt8, AddressedTo region req t.1 t.2 then
    if req.method = ascii "PUT" then
      (⟨200, [], []⟩, ⟨fun b k => if (b, k) = h.choose then some req.body else st.objects b k⟩)
    else match st.objects h.choose.1 h.choose.2 with
      | none => (⟨404, [], []⟩, st)
      | some bs =>
        if hr : ∃ r : Nat × Nat, headerLookup req.headers hdrRange = some (rangeHeaderBytes r.1 r.2) then
          (⟨206, [], sliceBytes bs hr.choose.1 hr.choose.2⟩, st)
        else (⟨200, [], bs⟩, st)
  else (⟨400, [], []⟩, st)

private theorem get_ne_put : ascii "GET" ≠ ascii "PUT" := by decide

/-- The reference service answers a ranged GET for a stored object with 206 and its bytes. -/
theorem refServe_get {region : List UInt8} {st : S3State} {req : HttpRequest}
    {bucket key : List UInt8} {first last : Nat}
    (hm : req.method = ascii "GET") (ha : AddressedTo region req bucket key)
    (hr : headerLookup req.headers hdrRange = some (rangeHeaderBytes first last)) :
    refServe region st req = match st.objects bucket key with
      | none => (⟨404, [], []⟩, st)
      | some bs => (⟨206, [], sliceBytes bs first last⟩, st) := by
  have h : ∃ t : List UInt8 × List UInt8, AddressedTo region req t.1 t.2 := ⟨(bucket, key), ha⟩
  have hr' : ∃ r : Nat × Nat, headerLookup req.headers hdrRange = some (rangeHeaderBytes r.1 r.2) :=
    ⟨(first, last), hr⟩
  obtain ⟨e1, e2⟩ := h.choose_spec.unique ha
  obtain ⟨e3, e4⟩ := rangeHeaderBytes_injective (Option.some.inj (hr'.choose_spec.symm.trans hr))
  rw [refServe, dite_eq_left h, ite_eq_right (by rw [hm]; exact get_ne_put), e1, e2]
  cases st.objects bucket key with
  | none => rfl
  | some bs => simp only [dite_eq_left hr', e3, e4]

theorem refServe_contract (region : List UInt8) : S3Contract region (refServe region) where
  partial_content st req bucket key first last hm ha hr hs := by
    rw [refServe_get hm ha hr] at hs ⊢
    cases h : st.objects bucket key with
    | none => simp [h] at hs
    | some bs => exact ⟨bs, rfl, by simp⟩
  stores_body st req bucket key hm ha _ := by
    have h : ∃ t : List UInt8 × List UInt8, AddressedTo region req t.1 t.2 := ⟨(bucket, key), ha⟩
    obtain ⟨e1, e2⟩ := h.choose_spec.unique ha
    have e : (bucket, key) = h.choose := by rw [← e1, ← e2]
    rw [refServe, dite_eq_left h, ite_eq_left hm]
    simp [e]

end LeanS3Kraken.Assumptions
