import GmpRules.Core

/-!
# 21 CFR 11.100: General requirements for electronic signatures

* (a) Each electronic signature belongs to one person only. Once a signature (or any element of
  it, such as a user ID) has been issued to someone, it is never reused by, or reassigned to,
  anyone else, even after that person leaves or the signature is withdrawn.
* (b) The organization verifies a person's identity before it establishes, assigns, certifies, or
  otherwise sanctions that person's electronic signature or any element of it.
* (c) Before first use, or at the moment of it, the firm certifies to FDA that its electronic
  signatures are meant to be the legally binding equivalent of handwritten signatures. Both
  timings are allowed (the regulation names both, D9); certifying after use never is. The
  certification itself is signed by hand and submitted on paper or electronically ((c)(1)). When
  FDA asks, the firm provides more certification or testimony about a specific signature, and
  closes the request only once it has ((c)(2)).

The register of issued signatures is a history: nothing is ever deleted from it. Withdrawing a
signature marks it withdrawn but keeps who it belonged to, which is what stops it being handed to
someone else.
-/

namespace GmpRules.Part11.S11_100

/-! ## (a) and (b): issuing signatures -/

/-- The signature register. `issued` lists every (signature ID, person) pair ever issued and is
never shortened; `verified` lists the people whose identity the organization has verified;
`withdrawn` lists signature IDs that may no longer be used. -/
structure Register where
  issued    : List (Nat × Nat)
  verified  : List Nat
  withdrawn : List Nat

/-- What can happen to the register. -/
inductive Event where
  /-- The organization verifies a person's identity. -/
  | verify (person : Nat)
  /-- The organization issues signature (or signature element) `sig` to `person`. -/
  | issue (sig person : Nat)
  /-- A signature is withdrawn (the person left, or the signature was compromised). -/
  | withdraw (sig : Nat)

/-- Nobody other than `person` has ever held signature `sig`. -/
def freeFor (r : Register) (sig person : Nat) : Bool :=
  r.issued.all (fun x => x.1 != sig || x.2 == person)

/-- The person's identity has been verified. -/
def verifiedB (r : Register) (person : Nat) : Bool :=
  r.verified.any (fun p => p == person)

/-- The organization may issue `sig` to `person` only when the person's identity is verified and
nobody else has ever held `sig`. -/
def mayIssue (r : Register) (sig person : Nat) : Bool :=
  verifiedB r person && freeFor r sig person

/-- The register's rules: issue only when allowed; withdrawing keeps the history. -/
def step (r : Register) : Event → Register
  | .verify p => { r with verified := p :: r.verified }
  | .issue g p => if mayIssue r g p then { r with issued := (g, p) :: r.issued } else r
  | .withdraw g => { r with withdrawn := g :: r.withdrawn }

/-- `sig` has been issued to `person`. -/
def Holds (sig person : Nat) (r : Register) : Prop := (sig, person) ∈ r.issued

theorem issue_needs_mayIssue {r : Register} {e : Event} {sig person : Nat}
    (hnot : ¬ Holds sig person r) (hnow : Holds sig person (step r e)) :
    mayIssue r sig person = true := by
  cases e with
  | verify p => exact absurd hnow hnot
  | withdraw g => exact absurd hnow hnot
  | issue g p =>
    by_cases hmay : mayIssue r g p = true
    · have hs : step r (.issue g p) = { r with issued := (g, p) :: r.issued } := by
        simp [step, hmay]
      rw [hs] at hnow
      unfold Holds at hnow hnot
      rcases List.mem_cons.mp hnow with h | h
      · cases h
        exact hmay
      · exact absurd h hnot
    · have hs : step r (.issue g p) = r := by
        simp [step, hmay]
      rw [hs] at hnow
      exact absurd hnow hnot

/-- (a) Must not: a signature is never issued to a person if anyone else has ever held it
(no reuse, no reassignment). -/
theorem r11_100_a_mustNot (sig person : Nat) :
    NeverWithout step (Holds sig person) (fun r => freeFor r sig person = true) := by
  intro r e hnot hnow
  have h := issue_needs_mayIssue hnot hnow
  unfold mayIssue at h
  simp [Bool.and_eq_true] at h
  exact h.2

/-- (b) Must not: no signature is ever issued to a person whose identity was not verified first. -/
theorem r11_100_b_mustNot (sig person : Nat) :
    NeverWithout step (Holds sig person) (fun r => verifiedB r person = true) := by
  intro r e hnot hnow
  have h := issue_needs_mayIssue hnot hnow
  unfold mayIssue at h
  simp [Bool.and_eq_true] at h
  exact h.1

/-- (a) and (b) Must: a verified person can be issued a signature nobody else has held. -/
theorem r11_100_must (sig person : Nat) :
    DoesWhenAllowed step (.issue sig person) (Holds sig person)
      (fun r => mayIssue r sig person = true) := by
  intro r h _
  simp [step, h, Holds]

/-- A register with one verified person and nothing issued. -/
def fresh (person : Nat) : Register := { issued := [], verified := [person], withdrawn := [] }

/-- The do-nothing system fails the must: a verified person never gets a signature. -/
theorem r11_100_doNothingFails (sig person : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (Event.issue sig person) (Holds sig person)
      (fun r => mayIssue r sig person = true) :=
  doNothing_fails_must (Event.issue sig person) (Holds sig person)
    (fun r => mayIssue r sig person = true) (fresh person)
    (by simp [mayIssue, verifiedB, freeFor, fresh]) (by simp [Holds, fresh])

/-- Worked example: signature 7 was issued to person 1 and then withdrawn when person 1 left.
Person 2, verified, still cannot be given signature 7. -/
example :
    (7, 2) ∉ (run step (fresh 1) [.issue 7 1, .withdraw 7, .verify 2, .issue 7 2]).issued := by
  decide

/-! ## (c): certification to FDA before use -/

/-- The firm's certification to FDA, as (c) and (c)(1) require it. -/
structure Certification where
  /-- States that the signatures in the system are intended to be the legally binding
  equivalent of handwritten signatures. -/
  statesBindingEquivalent : Bool
  /-- Signed with a traditional handwritten signature ((c)(1)). -/
  handSigned              : Bool
  /-- Submitted to FDA, on paper or electronically ((c)(1)). -/
  submitted               : Bool

/-- The certification counts only when all three hold. -/
def Certification.complete (c : Certification) : Bool :=
  c.statesBindingEquivalent && c.handSigned && c.submitted

/-- The firm's standing with FDA: whether a complete certification is on file with the agency, and
whether the system's electronic signatures have been used. -/
structure SigningState where
  certified : Bool
  used      : Bool
  deriving Repr, DecidableEq

/-- What can happen. The regulation names two timings ("prior to or at the time of such use"), so
both are events (D9). -/
inductive CertEvent where
  /-- The firm submits a certification ahead of use. -/
  | certify (c : Certification)
  /-- An electronic signature is used. -/
  | use
  /-- The firm submits a certification at the time of first use, together with it. -/
  | certifyAndUse (c : Certification)

/-- A certification counts only when complete. A signature is used only when a complete
certification is already on file, or is submitted in the same step as the use. -/
def certStep (s : SigningState) : CertEvent → SigningState
  | .certify c => if c.complete then { s with certified := true } else s
  | .use => if s.certified then { s with used := true } else s
  | .certifyAndUse c => if c.complete then { certified := true, used := true } else s

/-- The bad state: signatures have been used, and no complete certification is on file. -/
def UsedUncertified (s : SigningState) : Prop := s.used = true ∧ s.certified = false

/-- (c) Must not: an electronic signature is never used without a complete certification that
went to FDA before the use or at the time of it. Certifying after use is never possible: a use
without a certification on file, or submitted with it, is refused. -/
theorem r11_100_c_mustNot : NeverBecomes certStep UsedUncertified := by
  intro s e h
  obtain ⟨c, u⟩ := s
  unfold UsedUncertified at *
  cases e with
  | certify x =>
    simp only [certStep]
    split <;> simp_all
  | use =>
    simp only [certStep]
    split <;> simp_all
  | certifyAndUse x =>
    simp only [certStep]
    split <;> simp_all

/-- Signatures have been used. -/
def Used (s : SigningState) : Prop := s.used = true

/-- (c) Must, both timings the regulation allows: once a complete certification is on file,
signatures can be used; and a complete certification submitted at the time of first use lets that
use go ahead. -/
theorem r11_100_c_must (c : Certification) :
    DoesWhenAllowed certStep .use Used (fun s => s.certified = true) ∧
      DoesWhenAllowed certStep (.certifyAndUse c) Used (fun _ => c.complete = true) := by
  constructor
  · intro s h _
    simp [certStep, h, Used]
  · intro s h _
    simp [certStep, h, Used]

/-- (c) The do-nothing system fails the must, on both timings: it never lets anyone sign. -/
theorem r11_100_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := CertEvent)) .use Used (fun s => s.certified = true) ∧
      ¬ DoesWhenAllowed (doNothing (E := CertEvent)) (.certifyAndUse ⟨true, true, true⟩) Used
        (fun _ => Certification.complete ⟨true, true, true⟩ = true) :=
  ⟨doNothing_fails_must _ _ _ ⟨true, false⟩ rfl (by simp [Used]),
   doNothing_fails_must _ _ _ ⟨false, false⟩ rfl (by simp [Used])⟩

/-- Worked example: a certification signed only electronically does not count ((c)(1)). -/
example : Certification.complete ⟨true, false, true⟩ = false := by decide

/-! ## (c)(1): only a hand-signed, submitted certification counts -/

/-- An event carries a complete certification: it is a certification (ahead of use, or with the
first use) that states legal equivalence, is signed by hand, and is submitted. A bare use carries
none. -/
def CarriesComplete : CertEvent → Prop
  | .certify c => c.complete = true
  | .use => False
  | .certifyAndUse c => c.complete = true

/-- The firm has a certification on file with FDA. -/
def Certified (s : SigningState) : Prop := s.certified = true

/-- (c)(1) Must not: the firm's certification never comes to count unless the event that brought
it carried a complete certification: one signed with a traditional handwritten signature, submitted
on paper or electronically, and stating legal equivalence. A certification that is not signed by
hand, or not submitted, never counts. -/
theorem r11_100_c1_mustNot (s : SigningState) (e : CertEvent)
    (before : ¬ Certified s) (after : Certified (certStep s e)) : CarriesComplete e := by
  obtain ⟨c, u⟩ := s
  unfold Certified at *
  cases e with
  | certify x =>
    simp only [CarriesComplete]
    simp only [certStep] at after
    split at after <;> simp_all
  | use =>
    simp only [certStep] at after
    split at after <;> simp_all
  | certifyAndUse x =>
    simp only [CarriesComplete]
    simp only [certStep] at after
    split at after <;> simp_all

/-- (c)(1) Must, the "prior to" timing: a complete certification submitted ahead of use counts. -/
theorem r11_100_c1_must (c : Certification) :
    DoesWhenAllowed certStep (.certify c) Certified (fun _ => c.complete = true) := by
  intro s h _
  simp [certStep, h, Certified]

/-- (c)(1) The do-nothing system fails the must: a complete certification never counts in it. -/
theorem r11_100_c1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := CertEvent)) (.certify ⟨true, true, true⟩) Certified
      (fun _ => Certification.complete ⟨true, true, true⟩ = true) :=
  doNothing_fails_must _ _ _ ⟨false, false⟩ rfl (by simp [Certified])

/-- Worked example: a certification signed by hand but never submitted leaves the firm
uncertified, so its signatures stay unusable. -/
example :
    (run certStep ⟨false, false⟩ [.certify ⟨true, true, false⟩, .use]) = ⟨false, false⟩ := by decide

/-- Worked example: signing first and certifying later is refused; the signature is never used
before the certification. -/
example :
    (run certStep ⟨false, false⟩ [.use, .certify ⟨true, true, true⟩]) = ⟨true, false⟩ := by decide

/-- Worked example: a complete certification sent with the first signed record lets it be used. -/
example :
    (run certStep ⟨false, false⟩ [.certifyAndUse ⟨true, true, true⟩]) = ⟨true, true⟩ := by decide

/-! ## (c)(2): more certification when FDA asks -/

/-- One FDA request about a specific signature, and the firm's answer to it. -/
structure AgencyRequest where
  /-- FDA has asked about the specific signature. -/
  asked    : Bool
  /-- The firm provided additional certification or testimony that the specific signature is the
  legally binding equivalent of the signer's handwritten signature. -/
  provided : Bool
  /-- The request is closed as answered. -/
  closed   : Bool
  deriving Repr, DecidableEq

inductive RequestEvent where
  /-- FDA asks about a specific signature. -/
  | ask
  /-- The firm provides the additional certification or testimony. -/
  | provide
  /-- The firm closes the request. -/
  | close

/-- The firm answers a request FDA has made, and closes it only once answered. -/
def requestStep (q : AgencyRequest) : RequestEvent → AgencyRequest
  | .ask => { q with asked := true }
  | .provide => if q.asked then { q with provided := true } else q
  | .close => if q.provided then { q with closed := true } else q

/-- FDA has asked. -/
def Asked (q : AgencyRequest) : Prop := q.asked = true

/-- The certification or testimony has been provided. -/
def Provided (q : AgencyRequest) : Prop := q.provided = true

/-- The request is closed. -/
def Closed (q : AgencyRequest) : Prop := q.closed = true

/-- (c)(2) Must: once FDA has asked, the firm provides the additional certification or testimony. -/
theorem r11_100_c2_must : DoesWhenAllowed requestStep .provide Provided Asked := by
  intro q h _
  unfold Asked at h
  simp [requestStep, h, Provided]

/-- (c)(2) Must not: no FDA request is ever closed without the certification or testimony having
been provided. -/
theorem r11_100_c2_mustNot : NeverWithout requestStep Closed Provided := by
  intro q e hno hyes
  unfold Closed at hno hyes
  unfold Provided
  cases e with
  | ask => simp [requestStep] at hyes; exact absurd hyes hno
  | provide =>
    simp only [requestStep] at hyes
    split at hyes
    · exact absurd hyes hno
    · exact absurd hyes hno
  | close =>
    simp only [requestStep] at hyes
    split at hyes
    · next h => exact h
    · exact absurd hyes hno

/-- (c)(2) Once provided, the request can be closed as answered. -/
theorem r11_100_c2_close_must : DoesWhenAllowed requestStep .close Closed Provided := by
  intro q h _
  unfold Provided at h
  simp [requestStep, h, Closed]

/-- (c)(2) The do-nothing firm fails the must: FDA asks, and no certification or testimony ever
comes. -/
theorem r11_100_c2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := RequestEvent)) .provide Provided Asked :=
  doNothing_fails_must _ _ _ ⟨true, false, false⟩ rfl (by simp [Provided])

end GmpRules.Part11.S11_100
