import GmpRules.Core

/-!
# 21 CFR 11.70: Signature/record linking

Electronic signatures, and handwritten signatures executed to electronic records, are linked to
their own records so that they cannot be cut out, copied, or otherwise moved onto another record
to falsify it.

The model keeps two lists:

* `executed`: the signatures people actually made, each to one record (who signed, which record,
  and whether the signature was electronic or handwritten);
* `shown`: the signatures the system shows on records.

A record is falsified when it shows a signature its signer never executed to it (a copied or
transferred signature), and a signature has been excised when it was executed but no longer shows
on its record. The linked system offers copy, transfer and excise operations to its users, and
refuses every one of them: a signature only ever appears on a record when someone signs that record.
-/

namespace GmpRules.Part11.S11_70

/-- Electronic signature, or a handwritten signature executed to an electronic record. -/
inductive SigKind where
  | electronic
  | handwritten
  deriving DecidableEq, Repr

/-- One signature: who signed, the one record it was executed to, and its kind. -/
structure Signature where
  signer : Nat
  record : Nat
  kind   : SigKind
  deriving DecidableEq, Repr

/-- What the signers actually executed, and what the system shows on its records. -/
structure State where
  executed : List Signature
  shown    : List Signature

/-- What a user can try to do. -/
inductive Event where
  /-- A signer signs a record (electronically or by hand on the electronic record). -/
  | sign (g : Signature)
  /-- Try to copy signature `g` onto another record `target`. -/
  | copy (g : Signature) (target : Nat)
  /-- Try to move signature `g` from its record to another record `target`. -/
  | transfer (g : Signature) (target : Nat)
  /-- Try to cut signature `g` out of its record. -/
  | excise (g : Signature)

/-- The linked system: signing places the signature on its own record; every attempt to copy,
transfer, or excise a signature is refused. -/
def step (s : State) : Event → State
  | .sign g => { executed := g :: s.executed, shown := g :: s.shown }
  | .copy _ _ => s
  | .transfer _ _ => s
  | .excise _ => s

/-- A record shows a signature its signer never executed to that record. -/
def Falsified (s : State) : Prop := ∃ g, g ∈ s.shown ∧ g ∉ s.executed

/-- A signature that was executed no longer shows on its record. -/
def Excised (s : State) : Prop := ∃ g, g ∈ s.executed ∧ g ∉ s.shown

/-- Must not: no operation ever makes a record show a signature that was not executed to it
(no copied or transferred signature). -/
theorem r11_70_mustNot : NeverBecomes step Falsified := by
  intro s e hs hbad
  apply hs
  cases e with
  | sign g0 =>
    obtain ⟨g, hshown, hnot⟩ := hbad
    simp [step] at hshown hnot
    rcases hshown with h | h
    · exact absurd h hnot.1
    · exact ⟨g, h, hnot.2⟩
  | copy _ _ => exact hbad
  | transfer _ _ => exact hbad
  | excise _ => exact hbad

/-- Must not: no operation ever cuts an executed signature out of its record. -/
theorem r11_70_excise_mustNot : NeverBecomes step Excised := by
  intro s e hs hbad
  apply hs
  cases e with
  | sign g0 =>
    obtain ⟨g, hexec, hnot⟩ := hbad
    simp [step] at hexec hnot
    rcases hexec with h | h
    · exact absurd h hnot.1
    · exact ⟨g, h, hnot.2⟩
  | copy _ _ => exact hbad
  | transfer _ _ => exact hbad
  | excise _ => exact hbad

/-- The signature `g` shows on its record. -/
def Shown (g : Signature) (s : State) : Prop := g ∈ s.shown

/-- Must: when a signer signs a record, the signature shows on that record. -/
theorem r11_70_must (g : Signature) :
    DoesWhenAllowed step (.sign g) (Shown g) (fun _ => True) := by
  intro s _ _
  simp [Shown, step]

/-- A system with no records and no signatures. -/
def empty : State := { executed := [], shown := [] }

/-- The do-nothing system fails the must: a record that was signed never shows the signature. -/
theorem r11_70_doNothingFails (g : Signature) :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.sign g) (Shown g) (fun _ => True) :=
  doNothing_fails_must (Event.sign g) (Shown g) (fun _ => True) empty trivial (by simp [Shown, empty])

/-- A system without the link, where "copy" places a copy of the signature on another record. -/
def unlinkedStep (s : State) : Event → State
  | .copy g t => { s with shown := { g with record := t } :: s.shown }
  | e => step s e

/-- Worked example: without the link, copying signer 1's signature from record 1 onto record 2
falsifies record 2. This is what 11.70 forbids. -/
theorem unlinked_copy_falsifies : ¬ NeverBecomes unlinkedStep Falsified := by
  intro h
  apply h ⟨[⟨1, 1, .electronic⟩], [⟨1, 1, .electronic⟩]⟩ (Event.copy ⟨1, 1, .electronic⟩ 2)
  · intro ⟨x, hx, hn⟩
    simp at hx
    subst hx
    simp at hn
  · refine ⟨⟨1, 2, .electronic⟩, ?_, ?_⟩
    · simp [unlinkedStep]
    · simp [unlinkedStep]

/-- The link holds after any sequence of operations, starting from a clean system. -/
theorem r11_70_always (es : List Event) : ¬ Falsified (run step empty es) :=
  neverBecomes_run step Falsified r11_70_mustNot empty es (by intro ⟨_, h, _⟩; simp [empty] at h)

end GmpRules.Part11.S11_70
