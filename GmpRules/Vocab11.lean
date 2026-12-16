import GmpRules.Core

/-!
# Part 11 vocabulary (21 CFR 11.3): electronic records and electronic signatures

Part 11 applies across every industry in this rule set (drugs, supplements, cosmetics where a
regulation requires a record), whenever a record or a signature that a regulation requires is kept
or given electronically. Its duties attach to *computer systems* and *signatures*, not to a product
or a lot, so this vocabulary models a system, its records, and the people who sign.

Differences from 21 CFR 210.3 (the drug definitions): 210.3 defines none of these words. Part 11's
"agency" is FDA; its "closed" and "open" systems turn on WHO controls access, not on whether the
system is connected to the internet; and its "handwritten signature" includes a name written with a
stylus on a screen.
-/

namespace GmpRules.Vocab11

/-- A person, identified by a number. -/
abbrev Person := Nat

/-! ## Closed system and open system (11.3(b)(4) and (b)(9)) -/

/-- A computer system: who controls access to it, and who is responsible for the content of the
electronic records on it. -/
structure System where
  accessControllers  : List Person   -- the people who decide who gets in
  contentResponsible : List Person   -- the people responsible for the records' content
  deriving Repr

/-- **Closed system** (11.3(b)(4)): access is controlled by persons who are responsible for the
content of the records on it. Strict reading: EVERY person who controls access is one of the people
responsible for the content (an outside party that also controls access makes the system open). -/
def System.Closed (s : System) : Prop :=
  s.accessControllers ≠ [] ∧ ∀ p ∈ s.accessControllers, p ∈ s.contentResponsible

/-- **Open system** (11.3(b)(9)): access is NOT controlled by persons responsible for the content. -/
def System.Open (s : System) : Prop := ¬ s.Closed

/-- Every system is exactly one of the two: closed or open. There is no third kind, so every system
falls under 11.10 (closed) or 11.30 (open). -/
theorem closed_or_open (s : System) : s.Closed ∨ s.Open := by
  by_cases h : s.Closed
  · exact Or.inl h
  · exact Or.inr h

theorem not_both (s : System) : ¬ (s.Closed ∧ s.Open) := fun ⟨c, o⟩ => o c

/-- An outside party (say, a hosting company) that controls access but is not responsible for the
content makes the system open. -/
theorem outside_controller_makes_open (s : System) (p : Person)
    (hp : p ∈ s.accessControllers) (hnot : p ∉ s.contentResponsible) : s.Open := by
  intro ⟨_, all⟩
  exact hnot (all p hp)

example : System.Closed { accessControllers := [1], contentResponsible := [1, 2] } := by
  refine ⟨by simp, ?_⟩
  intro p hp
  simp at hp
  simp [hp]

/-! ## Electronic record (11.3(b)(6)) -/

/-- Information and how it exists. -/
structure Info where
  digital          : Bool   -- represented in digital form
  byComputerSystem : Bool   -- created, modified, maintained, archived, retrieved or distributed by a computer system
  deriving Repr

/-- **Electronic record** (11.3(b)(6)): any information in digital form handled by a computer
system: text, graphics, data, audio, pictures or any other representation. -/
def Info.IsElectronicRecord (i : Info) : Prop := i.digital = true ∧ i.byComputerSystem = true

/-- Information on paper alone is not an electronic record. -/
theorem paper_is_not_electronic (i : Info) (h : i.digital = false) : ¬ i.IsElectronicRecord := by
  intro ⟨d, _⟩
  simp_all

/-! ## Signatures (11.3(b)(3), (5), (7), (8)) -/

/-- An electronic signature as the system holds it. -/
structure ESignature where
  owner               : Person
  executedByOwner     : Bool   -- executed, adopted, or authorized by that individual
  legallyBindingIntent : Bool  -- meant as the legally binding equivalent of a handwritten signature
  deriving Repr

/-- **Electronic signature** (11.3(b)(7)): symbols in computer data, executed, adopted or authorized
by an individual to be the legally binding equivalent of their handwritten signature. -/
def ESignature.Valid (e : ESignature) : Prop :=
  e.executedByOwner = true ∧ e.legallyBindingIntent = true

/-- A **digital signature** (11.3(b)(5)) is an electronic signature based on cryptography, computed
so that both the signer's identity and the data's integrity can be verified. -/
structure DigitalSignature extends ESignature where
  cryptographic       : Bool
  identityVerifiable  : Bool
  integrityVerifiable : Bool
  deriving Repr

def DigitalSignature.Valid (d : DigitalSignature) : Prop :=
  d.toESignature.Valid ∧ d.cryptographic = true ∧ d.identityVerifiable = true ∧ d.integrityVerifiable = true

/-- Every digital signature is an electronic signature, so every electronic-signature rule in Part 11
also binds digital signatures. -/
theorem digital_is_electronic (d : DigitalSignature) (h : d.Valid) : d.toESignature.Valid := h.1

/-- A signature whose data integrity cannot be verified is not a digital signature. -/
theorem no_integrity_not_digital (d : DigitalSignature) (h : d.integrityVerifiable = false) :
    ¬ d.Valid := by
  intro ⟨_, _, _, hi⟩
  simp_all

/-- A feature used to verify identity. -/
structure Feature where
  physicalOrRepeatableAction : Bool
  uniqueToIndividual         : Bool
  measurable                 : Bool
  deriving Repr

/-- **Biometrics** (11.3(b)(3)): verifying identity by measuring a physical feature or repeatable
action that is BOTH unique to the individual AND measurable. -/
def Feature.IsBiometric (f : Feature) : Prop :=
  f.physicalOrRepeatableAction = true ∧ f.uniqueToIndividual = true ∧ f.measurable = true

/-- A feature that two people can share is not biometrics. -/
theorem shared_feature_not_biometric (f : Feature) (h : f.uniqueToIndividual = false) :
    ¬ f.IsBiometric := by
  intro ⟨_, hu, _⟩
  simp_all

/-- A handwritten mark. -/
structure HandMark where
  byThatIndividual : Bool   -- handwritten by the individual whose name or mark it is
  presentIntent    : Bool   -- executed or adopted with the present intention to authenticate
  permanentForm    : Bool   -- authenticates a writing in a permanent form
  onPaper          : Bool   -- false when written with a stylus on a device that captures it
  deriving Repr

/-- **Handwritten signature** (11.3(b)(8)): the individual's own scripted name or legal mark,
handwritten by them with the present intention to authenticate a writing in permanent form. Where it
is written does not matter: paper or a device that captures it. -/
def HandMark.IsHandwrittenSignature (h : HandMark) : Prop :=
  h.byThatIndividual = true ∧ h.presentIntent = true ∧ h.permanentForm = true

/-- A name written with a stylus on a signature pad is still a handwritten signature. -/
theorem stylus_on_device_counts :
    HandMark.IsHandwrittenSignature
      { byThatIndividual := true, presentIntent := true, permanentForm := true, onPaper := false } := by
  simp [HandMark.IsHandwrittenSignature]

/-- A name written by someone else is never the individual's handwritten signature. -/
theorem written_by_another_is_not (h : HandMark) (hb : h.byThatIndividual = false) :
    ¬ h.IsHandwrittenSignature := by
  intro ⟨b, _, _⟩
  simp_all

/-! ## Agency (11.3(b)(2)) -/

/-- Who a record is submitted to or inspected by. In Part 11, "agency" means FDA. -/
inductive Party where
  | fda
  | otherRegulator
  | customer
  | other
  deriving Repr, DecidableEq

def IsAgency (p : Party) : Prop := p = .fda

end GmpRules.Vocab11
