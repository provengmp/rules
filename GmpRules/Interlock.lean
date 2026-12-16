import GmpRules.Core

/-!
# Interlock: work runs only while its conditions hold

`Core.lean` has the checklist gate: an action happens only when a record is complete. Buildings,
air, water and equipment need one thing more, because their conditions can be lost **after** work
has started. A filter fails, a pest is found, a calibration runs out.

An interlock says both halves:

* work never **starts** unless the condition holds, and
* if the condition is lost, the work **stops**.

So at no moment is work running without its condition. As everywhere in this rule set, the other
half of the pair is that work can start when the condition does hold, and a do-nothing site fails
that half.
-/

namespace GmpRules

/-- Some work, and the condition it depends on. -/
structure Interlocked (C : Type) where
  condition : C
  running   : Bool

/-- What can happen: the condition changes (for better or worse), work starts, work stops. -/
inductive InterlockEvent (C : Type) where
  | conditionBecomes (c : C)
  | start
  | stop

/-- The reference model: work starts only when the condition is met, and stops when it is lost. -/
def interlockStep {C : Type} (ok : C → Bool) (s : Interlocked C) : InterlockEvent C → Interlocked C
  | .conditionBecomes c => { condition := c, running := s.running && ok c }
  | .start              => if ok s.condition then { s with running := true } else s
  | .stop               => { s with running := false }

/-- Work is running. -/
def Interlocked.Running {C : Type} (s : Interlocked C) : Prop := s.running = true

/-- The condition is met. -/
def Interlocked.Ready {C : Type} (ok : C → Bool) (s : Interlocked C) : Prop := ok s.condition = true

/-- Work is running although its condition is not met: the thing the rule forbids. -/
def Interlocked.RunningUnmet {C : Type} (ok : C → Bool) (s : Interlocked C) : Prop :=
  s.running = true ∧ ok s.condition = false

/-- Must not: work is never running while its condition is not met. -/
theorem interlock_mustNot {C : Type} (ok : C → Bool) :
    NeverBecomes (interlockStep ok) (Interlocked.RunningUnmet ok) := by
  intro s e good bad
  unfold Interlocked.RunningUnmet at good bad
  cases e with
  | conditionBecomes c =>
      simp only [interlockStep, Bool.and_eq_true] at bad
      exact absurd bad.1.2 (by simp [bad.2])
  | start =>
      simp only [interlockStep] at bad
      split at bad
      · next h => exact absurd h (by simp [bad.2])
      · exact good bad
  | stop => simp [interlockStep] at bad

/-- Must: when the condition is met, work can start. -/
theorem interlock_must {C : Type} (ok : C → Bool) :
    DoesWhenAllowed (interlockStep ok) .start Interlocked.Running (Interlocked.Ready ok) := by
  intro s h _
  unfold Interlocked.Ready at h
  simp [interlockStep, h, Interlocked.Running]

/-- The trap: if the condition can be met at all, a site that does nothing fails the "must". -/
theorem interlock_doNothingFails {C : Type} (ok : C → Bool) (c : C) (h : ok c = true) :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent C)) .start Interlocked.Running (Interlocked.Ready ok) :=
  doNothing_fails_must _ _ _ { condition := c, running := false } h (by simp [Interlocked.Running])

/-- Losing the condition stops the work at once. -/
theorem interlock_loss_stops {C : Type} (ok : C → Bool) (s : Interlocked C) (c : C) (h : ok c = false) :
    (interlockStep ok s (.conditionBecomes c)).running = false := by
  simp [interlockStep, h]

/-- Starting from idle, no sequence of events ever leads to work running without its condition. -/
theorem interlock_always {C : Type} (ok : C → Bool) (c : C) (es : List (InterlockEvent C)) :
    ¬ (run (interlockStep ok) { condition := c, running := false } es).RunningUnmet ok :=
  neverBecomes_run _ _ (interlock_mustNot ok) _ es (by simp [Interlocked.RunningUnmet])

end GmpRules
