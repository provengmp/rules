import GmpRules.Core

/-!
# The quality feedback loop: no record is ever in limbo

The regulation's feedback duties are scattered across sections: deviations (211.100(b)), laboratory
departures (211.160(a)), discrepancies and failures (211.192), complaints (211.198), returns (211.204),
reserve-sample deterioration (211.170(b)), and the yearly product review (211.180(e)-(f)); in Part 111,
material reviews (111.113), their records (111.135), and complaints (subpart O); in Part 117, corrective
actions (117.150), records review (117.165(a)(4)) and reanalysis (117.170). Read together they form
ONE loop. This file proves that loop once, for every kind of signal and for every industry:

1. **Capture and assign.** A signal is captured, and the same act gives it an owner and a due date.
   No captured record is ever without an owner or a due date.
2. **Investigate and decide.** A record closes only with a written decision made by the industry's
   deciding role, and, when the regulation requires an investigation, also with a recorded
   investigation, a root cause and a corrective action. The decision is made on the finished record:
   it can be recorded only once that evidence is complete, and any evidence recorded later cancels it.
3. **Hold.** While a record about a lot is open, the lot is not released (the ProvenGMP baseline, for
   drugs and supplements).
4. **Escalate.** A record still open after its due date is escalated to the deciding role.
5. **Review.** Every closed record reaches the next periodic review (211.180(e)).

**Who decides is a parameter (ProvenGMP baseline).** Each industry names its own
deciding role: drugs, the quality control unit (211.22); supplements, quality control personnel
(111.12(b), 111.105); food, the preventive controls qualified individual (PCQI) for anything the food
safety plan covers and otherwise the supervisory personnel assigned under 117.4(c)
(`Part117/QualityLoop.lean`). The role may depend on whether the matter falls under the firm's
written plan (`Rec.covered`). Every theorem below holds for ANY deciding role.

Due dates and the review period are the firm's own choices (`Policy`). Every theorem holds for ANY
values the firm picks (the review period only has to be at least one day).

Each record runs this same model on its own, so a statement about "the record" holds for every record.
-/

namespace GmpRules.Part211.FeedbackLoop
open GmpRules

/-- What started the record. -/
inductive Source where
  | deviation              -- 211.100(b), 211.160(a), 117.150
  | outOfSpecification     -- 211.192, 211.165
  | complaint              -- 211.198, Part 111 subpart O
  | returned               -- 211.204, 111.503-111.530
  | reserveDeterioration   -- 211.170(b)
  | trend                  -- 211.180(e), found in a review
  | other
  deriving Repr, DecidableEq

/-- The firm's own choices, written in its SOP: how many days each kind of record has before it is
due, and how many days lie between reviews. `decider` is the industry's deciding role, which the
regulation fixes (D12): given whether the matter falls under the firm's written plan, it names who
makes the written decision. `D` is the industry's list of roles. -/
structure Policy (D : Type) where
  decider     : Bool → D
  dueDays     : Source → Nat
  reviewEvery : Nat

/-- One record of the loop, from the signal to the review. -/
structure Rec (D : Type) where
  source             : Source
  covered            : Bool          -- the matter falls under the firm's written plan (food: its food safety plan)
  signalled          : Bool          -- the signal happened (a departure, a failure, a complaint ...)
  needsInvestigation : Bool          -- the regulation requires an investigation for this signal
  captured           : Bool          -- written down as a record
  owner              : Option Nat    -- the person responsible for it
  due                : Option Nat    -- the day it is due
  investigated       : Bool          -- the investigation is written up
  rootCause          : Bool          -- the root cause is recorded
  corrective         : Bool          -- the corrective action is recorded
  decidedBy          : Option D      -- who made the written decision
  closed             : Bool
  escalated          : Bool          -- escalated to the deciding role
  inReview           : Bool          -- included in a periodic review
  lotReleased        : Bool          -- the lot the record is about has been released
  today              : Nat
  nextReview         : Nat           -- the day of the next review
  deriving Repr, DecidableEq

inductive Event (D : Type) where
  | signal (needsInvestigation : Bool)
  | capture (owner : Nat)
  | investigate
  | recordRootCause
  | recordCorrectiveAction
  | decide (by_ : D)
  | close
  | releaseLot
  | tick                       -- one day passes; late records escalate; a review runs on its day
  deriving Repr, DecidableEq

variable {D : Type} [DecidableEq D]
set_option linter.unusedSectionVars false

/-- Everything needed to close: captured, a written decision by the industry's deciding role, and,
when an investigation is required, the investigation, its root cause and its corrective action. -/
def ReadyToClose (p : Policy D) (r : Rec D) : Prop :=
  r.captured = true ∧ r.decidedBy = some (p.decider r.covered) ∧
  (r.needsInvestigation = false ∨ (r.investigated = true ∧ r.rootCause = true ∧ r.corrective = true))

instance (p : Policy D) (r : Rec D) : Decidable (ReadyToClose p r) := by
  unfold ReadyToClose; infer_instance

/-- The record is open: a signal happened and the record is not closed. -/
def IsOpen (r : Rec D) : Bool := r.signalled && !r.closed

/-- The record holds everything a written decision must rest on: when the regulation requires an
investigation, the investigation, its root cause and its corrective action are all recorded. -/
def EvidenceComplete (r : Rec D) : Bool :=
  !r.needsInvestigation || (r.investigated && r.rootCause && r.corrective)

/-- One step of the loop under the firm's policy `p`.

A written decision is made on the record as it stands. So a decision can be recorded only once the
evidence it must rest on is complete, and any new investigation finding, root cause or corrective
action recorded afterwards cancels the earlier decision: the deciding role must decide again on the
new evidence (finding F62). -/
def step (p : Policy D) (r : Rec D) : Event D → Rec D
  | .signal n =>
      -- a new signal starts its record with no decision on it
      if r.signalled then r else { r with signalled := true, needsInvestigation := n, decidedBy := none }
  | .capture o =>
      if r.signalled && !r.captured then
        { r with captured := true, owner := some o, due := some (r.today + p.dueDays r.source) }
      else r
  | .investigate            =>
      if r.captured then { r with investigated := true, decidedBy := none } else r
  | .recordRootCause        =>
      if r.captured then { r with rootCause := true, decidedBy := none } else r
  | .recordCorrectiveAction =>
      if r.captured then { r with corrective := true, decidedBy := none } else r
  | .decide who             =>
      if r.captured && EvidenceComplete r then { r with decidedBy := some who } else r
  | .close                  => if ReadyToClose p r then { r with closed := true } else r
  | .releaseLot             => if IsOpen r then r else { r with lotReleased := true }
  | .tick =>
      let t := r.today + 1
      let late := match r.due with
        | some d => r.captured && !r.closed && decide (d < t)
        | none   => false
      if r.nextReview ≤ t then
        { r with today := t, escalated := r.escalated || late,
                 inReview := r.inReview || r.closed, nextReview := t + p.reviewEvery }
      else
        { r with today := t, escalated := r.escalated || late }

/-- A sample record used by the do-nothing proofs: captured on day 0, due on day `d`, with an
investigation, root cause and corrective action recorded. -/
private def mk (dec : Option D) (cl : Bool) (d : Nat) : Rec D :=
  { source := .deviation, covered := true, signalled := true, needsInvestigation := true,
    captured := true, owner := some 1, due := some d, investigated := true, rootCause := true,
    corrective := true, decidedBy := dec, closed := cl, escalated := false, inReview := false,
    lotReleased := false, today := 0, nextReview := 1 }

/-! ## 1. Capture and assign -/

def Signalled (r : Rec D) : Prop := r.signalled = true
def Captured (r : Rec D) : Prop := r.captured = true

/-- A captured record without an owner or without a due date: a record in limbo. -/
def Unowned (r : Rec D) : Prop := r.captured = true ∧ (r.owner = none ∨ r.due = none)

/-- Capture must: a signal that is not yet captured is captured (with an owner and a due date). -/
theorem capture_must (p : Policy D) (o : Nat) :
    DoesWhenAllowed (step p) (.capture o) Captured Signalled := by
  intro r h nc
  unfold Signalled at h; unfold Captured at nc ⊢
  simp [step, h, nc]

/-- Assign must not: no captured record is ever without an owner or a due date, whatever the firm's
due dates are. -/
theorem assign_mustNot (p : Policy D) : NeverBecomes (step p) Unowned := by
  intro r e good bad
  unfold Unowned at good bad
  cases e <;> simp only [step] at bad <;> (try split at bad) <;> simp_all

/-- A system that never captures anything fails the capture rule. -/
theorem capture_doNothingFails (o : Nat) :
    ¬ DoesWhenAllowed (doNothing (S := Rec D) (E := Event D)) (.capture o) Captured Signalled :=
  doNothing_fails_must _ _ _
    ({ source := .deviation, covered := true, signalled := true, needsInvestigation := true,
       captured := false, owner := none, due := none, investigated := false, rootCause := false,
       corrective := false, decidedBy := none, closed := false, escalated := false,
       inReview := false, lotReleased := false, today := 0, nextReview := 1 } : Rec D)
    rfl (by simp [Captured])

/-- The due date is the capture day plus the firm's own number of days, for any number it picks. -/
theorem due_is_firms_choice (p : Policy D) (r : Rec D) (o : Nat) (h : r.signalled = true)
    (nc : r.captured = false) :
    (step p r (.capture o)).due = some (r.today + p.dueDays r.source) := by
  simp [step, h, nc]

/-! ## 2. Investigate and decide -/

def Closed (r : Rec D) : Prop := r.closed = true

/-- Close must not: a record never closes without a written decision by the industry's deciding role,
nor, where an investigation is required, without the investigation, root cause and corrective action. -/
theorem close_mustNot (p : Policy D) : NeverWithout (step p) Closed (ReadyToClose p) := by
  intro r e notC nowC
  unfold Closed at notC nowC
  cases e <;> simp only [step] at nowC <;> (try split at nowC) <;> simp_all

/-- Close must: a record with everything it needs can be closed. -/
theorem close_must (p : Policy D) : DoesWhenAllowed (step p) .close Closed (ReadyToClose p) := by
  intro r h _
  simp [step, h, Closed]

/-- A system that never closes anything fails: records pile up open forever. -/
theorem close_doNothingFails (p : Policy D) :
    ¬ DoesWhenAllowed (doNothing (S := Rec D) (E := Event D)) .close Closed (ReadyToClose p) :=
  doNothing_fails_must _ _ _ (mk (some (p.decider true)) false 30)
    (by simp [ReadyToClose, mk]) (by simp [Closed, mk])

/-- A decision by anyone other than the deciding role does not close a record. -/
theorem wrong_decider_does_not_close (p : Policy D) (w : D) (hw : w ≠ p.decider true) :
    (run (step p) (mk (some (p.decider true)) false 30) [.decide w, .close]).closed = false := by
  simp [run, step, mk, ReadyToClose, EvidenceComplete, hw]

/-- Where an investigation is required, a decision alone does not close the record: the root cause
and the corrective action must be on it. -/
theorem no_root_cause_no_close (p : Policy D) :
    (step p { mk (some (p.decider true)) false 30 with rootCause := false } .close).closed = false ∧
    (step p { mk (some (p.decider true)) false 30 with corrective := false } .close).closed = false := by
  simp [step, mk, ReadyToClose]

/-- A decision is on the record although the evidence it must rest on is not complete. -/
def DecidedWithoutEvidence (r : Rec D) : Prop := r.decidedBy ≠ none ∧ EvidenceComplete r = false

/-- Decide must not (finding F62): a written decision is never on the record while the investigation,
root cause or corrective action it must rest on is missing. -/
theorem decide_mustNot (p : Policy D) : NeverBecomes (step p) DecidedWithoutEvidence := by
  intro r e good bad
  unfold DecidedWithoutEvidence at good bad
  cases e <;> simp only [step] at bad <;> (try split at bad) <;>
    simp_all [EvidenceComplete]

/-- Decide must not, in short: where the evidence is not complete, a decision changes nothing. -/
theorem no_decision_before_evidence (p : Policy D) (r : Rec D) (who : D)
    (h : EvidenceComplete r = false) : step p r (.decide who) = r := by
  simp [step, h]

/-- Every new investigation finding, root cause or corrective action cancels the decision already on
the record, so a record never closes on a decision made before its latest evidence. -/
theorem new_evidence_needs_new_decision (p : Policy D) (r : Rec D) (h : r.captured = true) :
    (step p r .investigate).decidedBy = none ∧
    (step p r .recordRootCause).decidedBy = none ∧
    (step p r .recordCorrectiveAction).decidedBy = none := by
  simp [step, h]

/-- Recorded once the evidence is complete. -/
def Decided (p : Policy D) (r : Rec D) : Prop := r.decidedBy = some (p.decider r.covered)

/-- Captured, with the evidence complete. -/
def ReadyToDecide (r : Rec D) : Prop := r.captured = true ∧ EvidenceComplete r = true

/-- Decide must: once the evidence is complete, the deciding role's written decision is recorded. -/
theorem decide_must (p : Policy D) (c : Bool) :
    DoesWhenAllowed (step p) (.decide (p.decider c))
      (fun r => r.covered = c → Decided p r) ReadyToDecide := by
  intro r h _
  obtain ⟨hc, he⟩ := h
  have hs : step p r (.decide (p.decider c)) = { r with decidedBy := some (p.decider c) } := by
    simp [step, hc, he]
  rw [hs]
  intro hcov
  simp at hcov
  simp [Decided, hcov]

theorem decide_doNothingFails (p : Policy D) :
    ¬ DoesWhenAllowed (doNothing (S := Rec D) (E := Event D)) (.decide (p.decider true))
      (fun r => r.covered = true → Decided p r) ReadyToDecide :=
  doNothing_fails_must _ _ _ (mk none false 30)
    (by simp [ReadyToDecide, EvidenceComplete, mk]) (by simp [Decided, mk])

/-! ## Drugs and supplements: the quality control unit decides -/

/-- The drug and supplement policy: the quality control unit (211.22; for supplements, quality control
personnel, 111.12(b) and 111.105) makes every written decision, for any due dates and review period. -/
def qcuPolicy (due : Source → Nat) (every : Nat) : Policy Role :=
  { decider := fun _ => .qualityControlUnit, dueDays := due, reviewEvery := every }

/-- A decision by production does not close a drug or supplement record. -/
theorem production_decision_does_not_close (due : Source → Nat) (every : Nat) :
    (run (step (qcuPolicy due every)) (mk (some Role.qualityControlUnit) false 30)
      [.decide .production, .close]).closed = false :=
  wrong_decider_does_not_close (qcuPolicy due every) .production (by simp [qcuPolicy])

/-! ## 3. Hold: an open record holds its lot (D1) -/

def LotReleased (r : Rec D) : Prop := r.lotReleased = true
def NotOpen (r : Rec D) : Prop := IsOpen r = false

/-- Hold must not: the lot is never released while a record about it is open, captured or not. -/
theorem hold_mustNot (p : Policy D) : NeverWithout (step p) LotReleased NotOpen := by
  intro r e notR nowR
  unfold LotReleased at notR nowR; unfold NotOpen
  cases e <;> simp only [step] at nowR <;> (try split at nowR) <;> simp_all

/-- Hold must: once the record is closed (or there is none), the lot can be released. -/
theorem hold_must (p : Policy D) : DoesWhenAllowed (step p) .releaseLot LotReleased NotOpen := by
  intro r h _
  unfold NotOpen at h
  simp [step, h, LotReleased]

theorem hold_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (S := Rec D) (E := Event D)) .releaseLot LotReleased NotOpen :=
  doNothing_fails_must _ _ _ (mk (D := D) none true 30) (by simp [NotOpen, IsOpen, mk])
    (by simp [LotReleased, mk])

/-! ## 4. Escalate when late -/

/-- An open captured record past its due date that was not escalated. -/
def LateUnescalated (r : Rec D) : Prop :=
  r.captured = true ∧ r.closed = false ∧ r.escalated = false ∧
  ∃ d, r.due = some d ∧ d < r.today

/-- Escalate must not: an open record never sits past its due date without being escalated to the
deciding role, for any due dates the firm picks. -/
theorem escalate_mustNot (p : Policy D) : NeverBecomes (step p) LateUnescalated := by
  intro r e good bad
  unfold LateUnescalated at good bad
  cases e with
  | tick =>
      simp only [step] at bad
      split at bad
      · obtain ⟨hc, hcl, he, d, hd, hlt⟩ := bad
        simp_all
      · obtain ⟨hc, hcl, he, d, hd, hlt⟩ := bad
        simp_all
  | capture o =>
      simp only [step] at bad
      split at bad
      · obtain ⟨_, _, _, d, hd, hlt⟩ := bad
        simp at hd hlt; omega
      · exact good bad
  | _ =>
      simp only [step] at bad
      (try split at bad) <;> simp_all

def Escalated (r : Rec D) : Prop := r.escalated = true

/-- Due today or earlier, captured and still open. -/
def DueNow (r : Rec D) : Prop :=
  r.captured = true ∧ r.closed = false ∧ ∃ d, r.due = some d ∧ d ≤ r.today

/-- Escalate must: when the next day comes and an open record is due, it is escalated. -/
theorem escalate_must (p : Policy D) : DoesWhenAllowed (step p) .tick Escalated DueNow := by
  intro r h _
  obtain ⟨hc, hcl, d, hd, hle⟩ := h
  unfold Escalated
  have : d < r.today + 1 := by omega
  simp only [step, hd, hc, hcl]
  split <;> simp [this]

theorem escalate_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (S := Rec D) (E := Event D)) .tick Escalated DueNow :=
  doNothing_fails_must _ _ _ (mk (D := D) none false 0)
    (by simp [DueNow, mk]) (by simp [Escalated, mk])

/-! ## 5. Every closed record reaches the next review -/

/-- A review day has gone by without the review: the loop's review is overdue. -/
def ReviewSkipped (r : Rec D) : Prop := r.nextReview ≤ r.today

/-- Review must not: a review day never passes without the review, provided the firm's review period
is at least one day (any length it picks). -/
theorem review_mustNot (p : Policy D) (hp : 0 < p.reviewEvery) :
    NeverBecomes (step p) ReviewSkipped := by
  intro r e good bad
  unfold ReviewSkipped at good bad
  cases e with
  | tick =>
      simp only [step] at bad
      split at bad
      · simp at bad; omega
      · next h => simp at bad; omega
  | _ =>
      simp only [step] at bad
      (try split at bad) <;> simp_all

def InReview (r : Rec D) : Prop := r.inReview = true

/-- Closed, and the review falls due on the next day. -/
def ClosedAndReviewDue (r : Rec D) : Prop := r.closed = true ∧ r.nextReview ≤ r.today + 1

/-- Review must: on the review day, every closed record is included in the review. -/
theorem review_must (p : Policy D) : DoesWhenAllowed (step p) .tick InReview ClosedAndReviewDue := by
  intro r h _
  obtain ⟨hc, hn⟩ := h
  simp [step, hn, hc, InReview]

theorem review_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (S := Rec D) (E := Event D)) .tick InReview ClosedAndReviewDue :=
  doNothing_fails_must _ _ _ (mk (D := D) none true 30)
    (by simp [ClosedAndReviewDue, mk]) (by simp [InReview, mk])

/-- Once in a review, a record stays in the review history. -/
theorem in_review_stays (p : Policy D) (r : Rec D) (e : Event D) (h : r.inReview = true) :
    (step p r e).inReview = true := by
  cases e <;> simp only [step] <;> (try split) <;> (try split) <;> simp_all

/-- One system obeys every rule of the loop at once, for ANY deciding role, ANY due dates and ANY
review period of at least one day the firm picks: the loop's rules never contradict each other. -/
theorem feedback_loop_consistent (p : Policy D) (hp : 0 < p.reviewEvery) (o : Nat) :
    DoesWhenAllowed (step p) (.capture o) Captured Signalled ∧
    NeverBecomes (step p) Unowned ∧
    NeverWithout (step p) Closed (ReadyToClose p) ∧
    DoesWhenAllowed (step p) .close Closed (ReadyToClose p) ∧
    NeverWithout (step p) LotReleased NotOpen ∧
    DoesWhenAllowed (step p) .releaseLot LotReleased NotOpen ∧
    NeverBecomes (step p) LateUnescalated ∧
    DoesWhenAllowed (step p) .tick Escalated DueNow ∧
    NeverBecomes (step p) ReviewSkipped ∧
    DoesWhenAllowed (step p) .tick InReview ClosedAndReviewDue :=
  ⟨capture_must p o, assign_mustNot p, close_mustNot p, close_must p, hold_mustNot p, hold_must p,
   escalate_mustNot p, escalate_must p, review_mustNot p hp, review_must p⟩

/-- No record in limbo, after ANY sequence of events: a captured record always has an owner and a due
date, and an open record past its due date has always been escalated. -/
theorem no_record_in_limbo (p : Policy D) (r : Rec D) (es : List (Event D))
    (h1 : ¬ Unowned r) (h2 : ¬ LateUnescalated r) :
    ¬ Unowned (run (step p) r es) ∧ ¬ LateUnescalated (run (step p) r es) :=
  ⟨neverBecomes_run _ _ (assign_mustNot p) r es h1, neverBecomes_run _ _ (escalate_mustNot p) r es h2⟩

/-! ## The whole loop, end to end

A drug deviation is captured, investigated, decided by the quality control unit and closed; the lot is
then released, and the next product review includes the record. Shown for a firm that gives
deviations 30 days and reviews every 365 days. -/

private def firm : Policy Role := qcuPolicy (fun _ => 30) 365

private def fresh : Rec Role :=
  { source := .deviation, covered := true, signalled := false, needsInvestigation := false,
    captured := false, owner := none, due := none, investigated := false, rootCause := false,
    corrective := false, decidedBy := none, closed := false, escalated := false, inReview := false,
    lotReleased := false, today := 0, nextReview := 1 }

example :
    let r := run (step firm) fresh
      [.signal true, .capture 7, .investigate, .recordRootCause, .recordCorrectiveAction,
       .decide .qualityControlUnit, .close, .releaseLot, .tick]
    r.closed = true ∧ r.lotReleased = true ∧ r.inReview = true ∧ r.owner = some 7 := by
  decide

/-- Released before closing: refused. -/
example :
    (run (step firm) fresh [.signal true, .capture 7, .releaseLot]).lotReleased = false := by
  decide

/-- Finding F62, closed: the quality control unit signs on the day of capture, and the investigation,
root cause and corrective action come afterwards. The early decision does not stand, so the record
does not close until the unit decides again on the finished record. -/
example :
    (run (step firm) fresh
      [.signal true, .capture 7, .decide .qualityControlUnit, .investigate, .recordRootCause,
       .recordCorrectiveAction, .close]).closed = false := by
  decide

/-- A decision recorded before the corrective action is cancelled when the corrective action is
recorded; the unit's new decision then closes the record. -/
example :
    (run (step firm) fresh
      [.signal true, .capture 7, .investigate, .recordRootCause, .recordCorrectiveAction,
       .decide .qualityControlUnit, .recordCorrectiveAction, .close]).closed = false ∧
    (run (step firm) fresh
      [.signal true, .capture 7, .investigate, .recordRootCause, .recordCorrectiveAction,
       .decide .qualityControlUnit, .recordCorrectiveAction, .decide .qualityControlUnit,
       .close]).closed = true := by
  decide

end GmpRules.Part211.FeedbackLoop
