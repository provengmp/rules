import GmpRules.Core

/-!
# 21 CFR 11.200: electronic signature components and controls

Part 11 duties attach to a system and its signatures, not to a product. This module models
three things:

* a **signature scheme** (how many distinct components a non-biometric signature has),
* a **signing attempt** (who is at the keyboard, whose signature it is, which components were
  entered, and whether it falls inside one continuous period of controlled system access), and
* **who holds each component** (an identification code is not secret; a password is known only
  to its owner), so that nobody but the owner can sign alone.

The components are an identification code and a password. The password is the component "only
executable by, and designed to be used only by, the individual".
-/

namespace GmpRules.Part11.S11_200

open GmpRules

/-! ## 11.200(a)(1): at least two distinct components -/

/-- A non-biometric signature scheme, described by the number of distinct identification
components it uses (for example an identification code and a password: two). -/
structure Scheme where
  distinctComponents : Nat
  deriving Repr, DecidableEq

/-- A scheme may be put into use only with at least two distinct components. -/
def Scheme.ok (c : Scheme) : Bool := decide (2 ≤ c.distinctComponents)

/-- Putting a scheme into use, gated on `Scheme.ok`. -/
def schemeStep : Gated Scheme → Unit → Gated Scheme := gatedStep Scheme.ok

/-- Must not: no non-biometric signature scheme goes into use with fewer than two distinct
components. -/
theorem r11_200_a1_mustNot :
    NeverWithout schemeStep Gated.Done (Gated.Complete Scheme.ok) :=
  gated_mustNot Scheme.ok

/-- Must: a scheme with two or more distinct components can be put into use. -/
theorem r11_200_a1_must :
    DoesWhenAllowed schemeStep () Gated.Done (Gated.Complete Scheme.ok) :=
  gated_must Scheme.ok

/-- A system that never puts any signature scheme into use fails the must. -/
theorem r11_200_a1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () (Gated.Done (C := Scheme))
      (Gated.Complete Scheme.ok) :=
  gated_doNothingFails Scheme.ok ⟨2⟩ (by decide)

/-- Worked example: a password alone (one component) is refused. -/
example : Scheme.ok ⟨1⟩ = false := by decide
/-- Worked example: an identification code plus a password is accepted. -/
example : Scheme.ok ⟨2⟩ = true := by decide

/-! ## 11.200(a)(1)(i), (a)(1)(ii) and (a)(2): each signing -/

/-- One attempt to execute a signing. `signer` is the person actually signing; `owner` is the
person whose signature it is. `inSession` says the signing falls inside a single, continuous
period of controlled system access; `firstInSession` says it is the first signing of that
period. -/
structure Attempt where
  signer         : Nat
  owner          : Nat
  idCode         : Bool
  password       : Bool
  inSession      : Bool
  firstInSession : Bool
  deriving Repr, DecidableEq

/-- The components a signing needs: a later signing in the same continuous session needs at
least the private component (the password); every other signing (the first in a session, or
any signing outside a continuous session) needs all components. -/
def Attempt.componentsOk (a : Attempt) : Bool :=
  if a.inSession && !a.firstInSession then a.password else (a.idCode && a.password)

/-- A signing is accepted only when its owner executes it with the components it needs. -/
def Attempt.ok (a : Attempt) : Bool := (a.signer == a.owner) && a.componentsOk

/-- Executing a signing, gated on `Attempt.ok`. -/
def signStep : Gated Attempt → Unit → Gated Attempt := gatedStep Attempt.ok

/-- (a)(1)(i), first half: the first signing in a continuous session uses all components. -/
def Attempt.firstUsesAll (a : Attempt) : Prop :=
  a.inSession = true → a.firstInSession = true → a.idCode = true ∧ a.password = true

/-- (a)(1)(i), second half: every signing in a continuous session uses at least the private
component. -/
def Attempt.sessionUsesPrivate (a : Attempt) : Prop :=
  a.inSession = true → a.password = true

/-- (a)(1)(ii): a signing outside a continuous session uses all components. -/
def Attempt.outsideUsesAll (a : Attempt) : Prop :=
  a.inSession = false → a.idCode = true ∧ a.password = true

/-- (a)(2): only the genuine owner signs. -/
def Attempt.byOwner (a : Attempt) : Prop := a.signer = a.owner

theorem ok_firstUsesAll (a : Attempt) (h : a.ok = true) : a.firstUsesAll := by
  obtain ⟨signer, owner, i, p, s, f⟩ := a
  cases i <;> cases p <;> cases s <;> cases f <;>
    simp_all [Attempt.ok, Attempt.componentsOk, Attempt.firstUsesAll]

theorem ok_sessionUsesPrivate (a : Attempt) (h : a.ok = true) : a.sessionUsesPrivate := by
  obtain ⟨signer, owner, i, p, s, f⟩ := a
  cases i <;> cases p <;> cases s <;> cases f <;>
    simp_all [Attempt.ok, Attempt.componentsOk, Attempt.sessionUsesPrivate]

theorem ok_outsideUsesAll (a : Attempt) (h : a.ok = true) : a.outsideUsesAll := by
  obtain ⟨signer, owner, i, p, s, f⟩ := a
  cases i <;> cases p <;> cases s <;> cases f <;>
    simp_all [Attempt.ok, Attempt.componentsOk, Attempt.outsideUsesAll]

theorem ok_byOwner (a : Attempt) (h : a.ok = true) : a.byOwner := by
  obtain ⟨signer, owner, i, p, s, f⟩ := a
  simp_all [Attempt.ok, Attempt.byOwner]

/-- Must not, (a)(1)(i): no signing in a continuous session is ever executed without at least
the private component, and the first one never without all components. -/
theorem r11_200_a1i_mustNot :
    NeverWithout signStep Gated.Done
      (fun g => g.checklist.firstUsesAll ∧ g.checklist.sessionUsesPrivate) := by
  intro g e nd d
  have h := gated_mustNot Attempt.ok g e nd d
  exact ⟨ok_firstUsesAll g.checklist h, ok_sessionUsesPrivate g.checklist h⟩

/-- Must not, (a)(1)(ii): no signing outside a continuous session is ever executed without all
components. -/
theorem r11_200_a1ii_mustNot :
    NeverWithout signStep Gated.Done (fun g => g.checklist.outsideUsesAll) := by
  intro g e nd d
  exact ok_outsideUsesAll g.checklist (gated_mustNot Attempt.ok g e nd d)

/-- Must not, (a)(2): no signing is ever executed by anyone but the signature's owner. -/
theorem r11_200_a2_mustNot :
    NeverWithout signStep Gated.Done (fun g => g.checklist.byOwner) := by
  intro g e nd d
  exact ok_byOwner g.checklist (gated_mustNot Attempt.ok g e nd d)

/-- Must: the owner, entering the components the signing needs, does sign. -/
theorem r11_200_sign_must :
    DoesWhenAllowed signStep () Gated.Done (Gated.Complete Attempt.ok) :=
  gated_must Attempt.ok

/-- A system that never executes any signing fails the must. -/
theorem r11_200_sign_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () (Gated.Done (C := Attempt))
      (Gated.Complete Attempt.ok) :=
  gated_doNothingFails Attempt.ok ⟨1, 1, true, true, false, false⟩ (by decide)

/-- Worked example: a later signing in the same session by the owner, with the password only,
is accepted. -/
example : Attempt.ok ⟨1, 1, false, true, true, false⟩ = true := by decide
/-- Worked example: the first signing of a session with the password only is refused. -/
example : Attempt.ok ⟨1, 1, false, true, true, true⟩ = false := by decide
/-- Worked example: a signing outside a session with the password only is refused. -/
example : Attempt.ok ⟨1, 1, false, true, false, false⟩ = false := by decide
/-- Worked example: someone else entering the owner's full credentials is refused. -/
example : Attempt.ok ⟨2, 1, true, true, false, false⟩ = false := by decide

/-! ## 11.200(a)(3): using someone else's signature takes two or more people

The identification code is not secret: an administrator, a colleague or a directory may know
it. The password is the private component. If only the owner ever knows the password, then
nobody else can sign alone: anyone else would need the owner (or someone holding the password,
of whom there is none) to collaborate. -/

/-- Who holds each component of one person's signature. -/
structure Holders where
  owner           : Nat
  idCodeHolders   : List Nat
  passwordHolders : List Nat
  deriving Repr

/-- What can happen to the components. -/
inductive HoldEvent where
  /-- The identification code becomes known to person `p` (it is not secret). -/
  | discloseId (p : Nat)
  /-- Someone tries to give the password to person `p`. -/
  | givePassword (p : Nat)
  /-- The password is reset: a new one is generated and delivered to the owner only. -/
  | reset
  deriving Repr

/-- The controls: the password is handed only to its owner; a reset leaves only the owner
holding it. -/
def holdStep (h : Holders) : HoldEvent → Holders
  | .discloseId p   => { h with idCodeHolders := p :: h.idCodeHolders }
  | .givePassword p => if p = h.owner then { h with passwordHolders := p :: h.passwordHolders } else h
  | .reset          => { h with passwordHolders := [h.owner] }

/-- The bad state: someone other than the owner holds the password. -/
def PasswordLeaked (h : Holders) : Prop := ∃ p, p ∈ h.passwordHolders ∧ p ≠ h.owner

/-- Someone other than the owner holds every component, so could sign alone. -/
def LoneImpostorPossible (h : Holders) : Prop :=
  ∃ p, p ≠ h.owner ∧ p ∈ h.idCodeHolders ∧ p ∈ h.passwordHolders

/-- Must not: the password never becomes known to anyone but its owner, whatever happens. -/
theorem r11_200_a3_mustNot : NeverBecomes holdStep PasswordLeaked := by
  intro h e hs hbad
  apply hs
  obtain ⟨p, hp, hne⟩ := hbad
  cases e with
  | discloseId q => exact ⟨p, hp, hne⟩
  | givePassword q =>
    by_cases hq : q = h.owner
    · simp only [holdStep, hq, if_true, List.mem_cons] at hp hne
      rcases hp with hp | hp
      · exact absurd hp hne
      · exact ⟨p, hp, hne⟩
    · simp only [holdStep, hq, if_false] at hp hne
      exact ⟨p, hp, hne⟩
  | reset =>
    simp only [holdStep, List.mem_cons, List.mem_nil_iff, or_false] at hp hne
    exact absurd hp hne

/-- So nobody but the owner can ever sign alone: a would-be impostor needs a second person. -/
theorem r11_200_a3_noLoneImpostor (h : Holders) (hs : ¬ PasswordLeaked h) :
    ¬ LoneImpostorPossible h := by
  intro ⟨p, hne, _, hp⟩
  exact hs ⟨p, hp, hne⟩

/-- Must: the owner can be given their password (the signature stays usable). -/
theorem r11_200_a3_must :
    DoesWhenAllowed holdStep .reset (fun h => h.owner ∈ h.passwordHolders) (fun _ => True) := by
  intro h _ _
  simp [holdStep]

/-- A system that never issues the owner a password fails the must. -/
theorem r11_200_a3_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (S := Holders) (E := HoldEvent)) HoldEvent.reset
      (fun h : Holders => h.owner ∈ h.passwordHolders) (fun _ => True) :=
  doNothing_fails_must HoldEvent.reset (fun h : Holders => h.owner ∈ h.passwordHolders)
    (fun _ => True)
    ⟨1, [], []⟩ trivial (by simp)

/-! ## 11.200(b): biometric signatures -/

/-- A biometric signing attempt: who presented the biometric, and whose signature it is. -/
structure BioAttempt where
  presenter : Nat
  owner     : Nat
  deriving Repr, DecidableEq

/-- A biometric signing is accepted only when the person presenting is its owner. -/
def BioAttempt.ok (a : BioAttempt) : Bool := a.presenter == a.owner

def bioStep : Gated BioAttempt → Unit → Gated BioAttempt := gatedStep BioAttempt.ok

/-- Must not: a biometric signature is never executed by anyone but its owner. -/
theorem r11_200_b_mustNot :
    NeverWithout bioStep Gated.Done (Gated.Complete BioAttempt.ok) :=
  gated_mustNot BioAttempt.ok

/-- Must: the owner presenting their own biometric does sign. -/
theorem r11_200_b_must :
    DoesWhenAllowed bioStep () Gated.Done (Gated.Complete BioAttempt.ok) :=
  gated_must BioAttempt.ok

/-- A biometric system that never signs anything fails the must. -/
theorem r11_200_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () (Gated.Done (C := BioAttempt))
      (Gated.Complete BioAttempt.ok) :=
  gated_doNothingFails BioAttempt.ok ⟨1, 1⟩ (by decide)

/-- Worked example: another person's fingerprint never signs as the owner. -/
example : BioAttempt.ok ⟨2, 1⟩ = false := by decide

end GmpRules.Part11.S11_200
