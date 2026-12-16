import GmpRules.Core
import GmpRules.Part211.FeedbackLoop
import GmpRules.Part117.Management

/-!
# The food plant's part of the quality feedback loop (ProvenGMP baseline)

Food plants need a quality function too, and Part 117 has a substantial equivalent. It gives food its
deciding role: the preventive controls qualified
individual (PCQI) does or oversees the food safety plan, its validation, the review of records and
reanalysis (117.180(a), 117.165(a)(4)); responsibility for anything else is assigned to supervisory
personnel (117.4(c)).

This file runs 117.150 (corrective actions), 117.165 (records review) and 117.170 (reanalysis) on the
shared loop model (`Part211/FeedbackLoop.lean`) with that food decider:

* a matter the food safety plan covers is decided by the PCQI; anything else by the supervisor
  assigned under 117.4(c);
* every captured corrective action record has an owner and a due date, closes only with the food
  decider's written decision, is escalated when late, and reaches the next review;
* where Part 117 asks for less than Part 211, the food rule follows Part 117: a correction under
  117.150(c) carries no investigation duty, and affected food may enter commerce once it is evaluated
  and shown safe (117.150(a)(2)(iv)), without waiting for the whole record to close. The drug hold
  (D1) is not imported.

Due dates and the review period stay the firm's own choices, and every theorem holds for ANY values.
The periodic review here comes on top of the regulation's own time limit, which is not the firm's
choice: every monitoring and corrective action record, open or closed, is reviewed within 7 working
days of its creation, or the longer time a PCQI justified in writing (117.165(a)(4)(i); `ReviewClock`
in `Part117/Verification.lean`).
-/

namespace GmpRules.Part117.QualityLoop
open GmpRules
open GmpRules.Part211.FeedbackLoop

/-- Who may make a written decision in a food plant. -/
inductive FoodDecider where
  | pcqi         -- the preventive controls qualified individual (117.180(a), 117.165(a)(4))
  | supervisor   -- supervisory personnel assigned responsibility under 117.4(c)
  | other        -- anyone else, for example the line operator who found the problem
  deriving Repr, DecidableEq

/-- The food decider (D12): the PCQI for anything the food safety plan covers, otherwise the
supervisor assigned under 117.4(c). -/
def foodDecider : Bool → FoodDecider
  | true  => .pcqi
  | false => .supervisor

/-- A food plant's loop policy: its own due dates and review period, with the food decider. -/
def foodPolicy (due : Source → Nat) (every : Nat) : Policy FoodDecider :=
  { decider := foodDecider, dueDays := due, reviewEvery := every }

/-! ## Capture and assign (117.150(a)(1), 117.150(d)) -/

/-- Capture must: a corrective action signal that is not yet captured is captured, with an owner and
a due date. -/
theorem r117_loop_capture_must (due : Source → Nat) (every o : Nat) :
    DoesWhenAllowed (step (foodPolicy due every)) (.capture o) Captured Signalled :=
  capture_must _ o

/-- Assign must not: no captured food record is ever without an owner or a due date. -/
theorem r117_loop_assign_mustNot (due : Source → Nat) (every : Nat) :
    NeverBecomes (step (foodPolicy due every)) Unowned :=
  assign_mustNot _

/-- A food plant that never captures anything fails the capture rule. -/
theorem r117_loop_capture_doNothingFails (o : Nat) :
    ¬ DoesWhenAllowed (doNothing (S := Rec FoodDecider) (E := Event FoodDecider)) (.capture o) Captured Signalled :=
  capture_doNothingFails o

/-! ## Investigate and decide (117.150(a)(2), 117.150(b)(2), 117.170(b)) -/

/-- Close must not: no food record closes without the food decider's written decision, nor, where the
signal needs investigating, without the investigation, root cause and corrective action. -/
theorem r117_loop_close_mustNot (due : Source → Nat) (every : Nat) :
    NeverWithout (step (foodPolicy due every)) Closed (ReadyToClose (foodPolicy due every)) :=
  close_mustNot _

theorem r117_loop_close_must (due : Source → Nat) (every : Nat) :
    DoesWhenAllowed (step (foodPolicy due every)) .close Closed (ReadyToClose (foodPolicy due every)) :=
  close_must _

theorem r117_loop_close_doNothingFails (due : Source → Nat) (every : Nat) :
    ¬ DoesWhenAllowed (doNothing (S := Rec FoodDecider) (E := Event FoodDecider)) .close Closed
      (ReadyToClose (foodPolicy due every)) :=
  close_doNothingFails _

/-- A matter the food safety plan covers is closed only on the PCQI's decision. -/
theorem pcqi_decides_planned (due : Source → Nat) (every : Nat) (r : Rec FoodDecider)
    (hc : r.covered = true) (h : ReadyToClose (foodPolicy due every) r) :
    r.decidedBy = some .pcqi := by
  obtain ⟨_, hd, _⟩ := h
  simp [foodPolicy, foodDecider, hc] at hd
  exact hd

/-- A matter outside the food safety plan is closed only on the 117.4(c) supervisor's decision. -/
theorem supervisor_decides_unplanned (due : Source → Nat) (every : Nat) (r : Rec FoodDecider)
    (hc : r.covered = false) (h : ReadyToClose (foodPolicy due every) r) :
    r.decidedBy = some .supervisor := by
  obtain ⟨_, hd, _⟩ := h
  simp [foodPolicy, foodDecider, hc] at hd
  exact hd

/-- A supervisor's decision does not close a matter the food safety plan covers. -/
theorem supervisor_cannot_close_planned (due : Source → Nat) (every : Nat) :
    ∃ r : Rec FoodDecider,
      (run (step (foodPolicy due every)) r [.decide .supervisor, .close]).closed = false ∧
      r.covered = true :=
  ⟨_, wrong_decider_does_not_close (foodPolicy due every) .supervisor
        (by simp [foodPolicy, foodDecider]), rfl⟩

/-- Part 117 asks less than Part 211 here, and the food rule follows Part 117: a correction under
117.150(c) needs no investigation, only capture and the food decider's written decision. -/
theorem correction_needs_no_investigation (due : Source → Nat) (every : Nat) (r : Rec FoodDecider)
    (hc : r.captured = true) (hd : r.decidedBy = some (foodDecider r.covered))
    (hn : r.needsInvestigation = false) :
    ReadyToClose (foodPolicy due every) r :=
  ⟨hc, by simpa [foodPolicy] using hd, Or.inl hn⟩

/-! ## Escalate when late (117.150(b)(2), 117.165(a)(4)(i)) -/

theorem r117_loop_escalate_mustNot (due : Source → Nat) (every : Nat) :
    NeverBecomes (step (foodPolicy due every)) LateUnescalated :=
  escalate_mustNot _

theorem r117_loop_escalate_must (due : Source → Nat) (every : Nat) :
    DoesWhenAllowed (step (foodPolicy due every)) .tick Escalated DueNow :=
  escalate_must _

theorem r117_loop_escalate_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (S := Rec FoodDecider) (E := Event FoodDecider)) .tick Escalated DueNow :=
  escalate_doNothingFails

/-! ## Review (117.150(d), 117.165(a)(4), 117.170(a)) -/

theorem r117_loop_review_mustNot (due : Source → Nat) (every : Nat) (hp : 0 < every) :
    NeverBecomes (step (foodPolicy due every)) ReviewSkipped :=
  review_mustNot _ hp

theorem r117_loop_review_must (due : Source → Nat) (every : Nat) :
    DoesWhenAllowed (step (foodPolicy due every)) .tick InReview ClosedAndReviewDue :=
  review_must _

theorem r117_loop_review_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (S := Rec FoodDecider) (E := Event FoodDecider)) .tick InReview ClosedAndReviewDue :=
  review_doNothingFails

/-! ## 117.150(b)(2): an unanticipated problem closes on the shared loop AND its own five steps -/

/-- The record of an unanticipated food safety problem, about to close: its shared loop record and the
117.150(b)(2) steps (identify and correct, reduce recurrence, evaluate affected food, keep unsafe food
out of commerce, and a written decision on reanalysis). -/
structure UnanticipatedClose where
  loop  : Rec FoodDecider
  steps : GmpRules.Part117.Management.Unanticipated
  deriving Repr, DecidableEq

/-- Ready to close: the loop record is ready under the food decider, its investigation, root cause and
corrective action are recorded (always, for an unanticipated problem, whatever the signal said about
investigating), and all five steps are done. -/
def UnanticipatedClose.ok (due : Source → Nat) (every : Nat) (u : UnanticipatedClose) : Bool :=
  decide (ReadyToClose (foodPolicy due every) u.loop) &&
    u.loop.investigated && u.loop.rootCause && u.loop.corrective && u.steps.ok

/-- Must not: no unanticipated food safety problem is ever closed without the food decider's written
decision (the PCQI, for a problem the food safety plan covers), the investigation, root cause and
corrective action, and all five 117.150(b)(2) steps. -/
theorem r117_150_b2_loop_mustNot (due : Source → Nat) (every : Nat) :
    NeverWithout (gatedStep (UnanticipatedClose.ok due every)) Gated.Done
      (Gated.Complete (UnanticipatedClose.ok due every)) :=
  gated_mustNot _

theorem r117_150_b2_loop_must (due : Source → Nat) (every : Nat) :
    DoesWhenAllowed (gatedStep (UnanticipatedClose.ok due every)) () Gated.Done
      (Gated.Complete (UnanticipatedClose.ok due every)) :=
  gated_must _

private def readyProblem : UnanticipatedClose :=
  { loop := { source := .deviation, covered := true, signalled := true, needsInvestigation := true,
              captured := true, owner := some 1, due := some 7, investigated := true,
              rootCause := true, corrective := true, decidedBy := some .pcqi, closed := false,
              escalated := false, inReview := false, lotReleased := false, today := 0,
              nextReview := 1 },
    steps := ⟨true, true, true, true, true⟩ }

theorem r117_150_b2_loop_doNothingFails (due : Source → Nat) (every : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done
      (Gated.Complete (UnanticipatedClose.ok due every)) :=
  gated_doNothingFails _ readyProblem (by
    simp [UnanticipatedClose.ok, readyProblem, ReadyToClose, foodPolicy, foodDecider,
      GmpRules.Part117.Management.Unanticipated.ok])

/-- Decided by the line operator instead of the PCQI: the problem stays open, whatever steps are done. -/
example : UnanticipatedClose.ok (fun _ => 7) 30
    { readyProblem with loop := { readyProblem.loop with decidedBy := some .other } } = false := by
  decide

/-- The ready problem's loop record, but raised as "no investigation needed", with nothing investigated
and no root cause recorded. -/
private def noInvestigation : Rec FoodDecider :=
  { readyProblem.loop with needsInvestigation := false, investigated := false, rootCause := false }

/-- Raised as "no investigation needed", with nothing investigated and no root cause: an unanticipated
problem still does not close. -/
theorem unanticipated_needs_investigation (due : Source → Nat) (every : Nat) :
    UnanticipatedClose.ok due every { readyProblem with loop := noInvestigation } = false := by
  simp [UnanticipatedClose.ok, noInvestigation, readyProblem]

end GmpRules.Part117.QualityLoop
