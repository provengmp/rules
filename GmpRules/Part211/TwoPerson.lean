import GmpRules.Core

/-!
# One person does it, another person checks it

Several sections of Part 211 ask for the same thing in nearly the same words: one person performs a
step and a **second** person verifies it, or automated equipment under 211.68 performs it and one
person verifies it. (211.101(c) and (d), 211.103, 211.182, 211.188(b)(11); 211.68(c) says when the
equipment may stand in.)

This file defines that once. People are numbered, so "a second person" means a different number.
-/

namespace GmpRules.Part211.TwoPerson
open GmpRules

/-- Who performed the step. -/
inductive Performer where
  | person (id : Nat)
  | machine (meets211_68 : Bool)   -- automated equipment, and whether it meets 211.68
  deriving Repr, DecidableEq

/-- One step and its check. -/
structure Step where
  performer : Performer
  verifier  : Option Nat   -- the person who checked it, if anyone did
  deriving Repr, DecidableEq

/-- Properly done: checked by a person who did not do it, or done by conforming equipment and
checked by a person. -/
def Step.verified (s : Step) : Bool :=
  match s.performer, s.verifier with
  | _,          none   => false
  | .person p,  some v => p != v
  | .machine m, some _ => m

/-- Must not: a step is never accepted without a proper check. -/
theorem twoPerson_mustNot :
    NeverWithout (gatedStep Step.verified) Gated.Done (Gated.Complete Step.verified) :=
  gated_mustNot _

/-- Must: a properly checked step is accepted. -/
theorem twoPerson_must :
    DoesWhenAllowed (gatedStep Step.verified) () Gated.Done (Gated.Complete Step.verified) :=
  gated_must _

theorem twoPerson_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Step.verified) :=
  gated_doNothingFails _ { performer := .person 1, verifier := some 2 } rfl

/-- Nobody verifies their own work. -/
theorem no_self_check (p : Nat) : Step.verified { performer := .person p, verifier := some p } = false := by
  simp [Step.verified]

/-- A machine's work is not accepted unless the machine meets 211.68, and never without a person. -/
theorem machine_needs_211_68 (v : Option Nat) :
    Step.verified { performer := .machine false, verifier := v } = false := by
  cases v <;> rfl
theorem machine_needs_a_person (m : Bool) :
    Step.verified { performer := .machine m, verifier := none } = false := rfl

/-! ## Two people, no machine

Where the regulation says "one person ... and independently verified by a second person" and
211.68(c) does not list the section among those where equipment may stand in (for example the
visual 100-percent check of cut labels, 211.122(g)(3)), only two different people count. -/

/-- Performed by a person and checked by a different person. A machine never counts here. -/
def Step.byTwoPeople (s : Step) : Bool :=
  match s.performer, s.verifier with
  | .person p, some v => p != v
  | _,         _      => false

/-- Must not: a two-person step is never accepted unless one person did it and a different person
verified it. -/
theorem twoPeople_mustNot :
    NeverWithout (gatedStep Step.byTwoPeople) Gated.Done (Gated.Complete Step.byTwoPeople) :=
  gated_mustNot _

/-- Must: a step done by one person and verified by another is accepted. -/
theorem twoPeople_must :
    DoesWhenAllowed (gatedStep Step.byTwoPeople) () Gated.Done (Gated.Complete Step.byTwoPeople) :=
  gated_must _

theorem twoPeople_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Step.byTwoPeople) :=
  gated_doNothingFails _ { performer := .person 1, verifier := some 2 } rfl

/-- A conforming machine with one person checking is NOT two people. -/
theorem machine_is_not_a_second_person (v : Nat) :
    Step.byTwoPeople { performer := .machine true, verifier := some v } = false := rfl

/-! ## A signed and dated log entry (211.182)

"The persons performing and double-checking the cleaning and maintenance (or, if the cleaning and
maintenance is performed using automated equipment under § 211.68, just the person verifying the
cleaning and maintenance done by the automated equipment) shall date and sign or initial the log".
The entry counts only when the work was properly checked AND the person who checked it dated and
signed (or initialed) it, AND, when a person did the work, that person dated and signed (or
initialed) it too. When automated equipment under 211.68 did the work, only the verifier signs. -/

/-- One entry in an equipment cleaning and use log. -/
structure LogEntry where
  step            : Step
  performerSigned : Bool   -- signed or initialed by the person who did the work
  performerDated  : Bool
  checkerSigned   : Bool   -- signed or initialed by the person who double-checked it
  checkerDated    : Bool
  deriving Repr, DecidableEq

/-- The performer's part of the entry is complete: a person who did the work dated and signed (or
initialed) it; automated equipment has no signature to give (finding F66). -/
def LogEntry.performerDone (l : LogEntry) : Bool :=
  match l.step.performer with
  | .person _  => l.performerSigned && l.performerDated
  | .machine _ => true

def LogEntry.ok (l : LogEntry) : Bool :=
  l.step.verified && l.performerDone && l.checkerSigned && l.checkerDated

/-- 211.182 must not: cleaning or maintenance is never accepted as done when nobody checked it, the
same person checked it, the person who checked it did not date and sign (or initial) the log, or a
person did the work and did not date and sign (or initial) it. -/
theorem r211_182_log_mustNot :
    NeverWithout (gatedStep LogEntry.ok) Gated.Done (Gated.Complete LogEntry.ok) :=
  gated_mustNot _

/-- 211.182 must: a checked entry is accepted once the verifier, and the performer when a person did
the work, dated and signed it. -/
theorem r211_182_log_must :
    DoesWhenAllowed (gatedStep LogEntry.ok) () Gated.Done (Gated.Complete LogEntry.ok) :=
  gated_must _

theorem r211_182_log_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LogEntry.ok) :=
  gated_doNothingFails _
    { step := { performer := .person 1, verifier := some 2 }, performerSigned := true,
      performerDated := true, checkerSigned := true, checkerDated := true } rfl

/-- A properly checked entry that the checker did not date is not accepted. -/
theorem undated_entry_fails (s : Step) :
    LogEntry.ok { step := s, performerSigned := true, performerDated := true,
                  checkerSigned := true, checkerDated := false } = false := by
  simp [LogEntry.ok]

/-- Automated equipment under 211.68 did the cleaning: the entry the regulation prescribes, with only
the verifier's date and signature, is accepted. -/
theorem automated_entry_needs_only_verifier (v : Nat) :
    LogEntry.ok { step := { performer := .machine true, verifier := some v },
                  performerSigned := false, performerDated := false,
                  checkerSigned := true, checkerDated := true } = true := rfl

/-- A person did the cleaning and did not sign or did not date the log: not accepted. -/
theorem person_performer_must_sign (p v : Nat) (s d : Bool) (h : s = false ∨ d = false) :
    LogEntry.ok { step := { performer := .person p, verifier := some v },
                  performerSigned := s, performerDated := d,
                  checkerSigned := true, checkerDated := true } = false := by
  rcases h with h | h <;> subst h <;> simp [LogEntry.ok, LogEntry.performerDone]

end GmpRules.Part211.TwoPerson
