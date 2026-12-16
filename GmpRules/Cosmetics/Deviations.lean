import GmpRules.Core

/-!
# Cosmetics topic baseline: deviations from procedures

FDA has written no cosmetics GMP rule yet, so this is ProvenGMP's baseline (labels `expected` and
`practice`, D11). It carries the strict readings of the drug and supplement deviation rules
(211.100(b), 211.160(a), 211.192, 111.113) over to cosmetics, and it is the cosmetics heart of the
quality feedback loop. `Part211/FeedbackLoop.lean` proves the same loop for drugs and supplements; this
file proves it in cosmetics words, with the firm's **quality function** in place of a quality control
unit.

There is no "quality control unit" in cosmetics law. The firm designates a quality function in writing
(`q`, a list of people). The people who made or supervised the work the deviation is about are
`makers`. An **independent member** is in `q` and not in `makers` (ProvenGMP baseline, adapted).

One record follows one deviation, from the moment it happens to the trend review. The firm's own
choices are parameters (`Policy`): how many days a deviation has before it is due, and how many days
lie between trend reviews. Every theorem holds for ANY values the firm picks (the review period only
has to be at least one day).

What is proved:

* a departure from a written procedure is recorded as a deviation in the same act, with an owner and a
  due date: a departure is never left unrecorded, and a record never lacks an owner or a due date;
* a deviation closes only with a written assessment of its effect on the product, made by a member of
  the quality function, and with a written investigation, a root cause and a corrective action. This
  is the strict reading (D0): every deviation is investigated, including one judged to have no effect
  on quality; closing a minor deviation on its assessment alone is a variation point, not the rule;
* once an assessment finds that a deviation may affect quality, no later assessment takes that back;
* it closes only on a written decision by an independent member of the quality function;
* the batch it concerns is never released while it is open (D1, adapted);
* a deviation still open after its due date is escalated to the head of the quality function;
* every closed deviation reaches the next trend review, and a review day never passes without one;
* a planned deviation happens only after the quality function approved it in writing beforehand.
-/

namespace GmpRules.Cosmetics.Deviations
open GmpRules

/-- The firm's own choices, written in its SOP. -/
structure Policy where
  q           : List Nat   -- the quality function, designated in writing
  makers      : List Nat   -- the people who did or supervised the work the deviation is about
  dueDays     : Nat        -- days a deviation has before it is due
  reviewEvery : Nat        -- days between trend reviews

/-- An independent decider: a member of the quality function who did not do or supervise the work. -/
def independent (p : Policy) (who : Nat) : Bool := p.q.contains who && !p.makers.contains who

/-- One deviation record, from the departure to the trend review. -/
structure Rec where
  signalled      : Bool         -- a departure from a written procedure happened
  captured       : Bool         -- it is written down as a deviation
  owner          : Option Nat   -- the person responsible for it
  due            : Option Nat   -- the day it is due
  impactAssessed : Bool         -- its effect on the product is assessed in writing
  assessedBy     : Option Nat   -- the member of the quality function who wrote the assessment
  mayAffect      : Bool         -- an assessment found it may affect the product's quality
  investigated   : Bool         -- the investigation is written up
  rootCause      : Bool         -- the root cause is recorded
  corrective     : Bool         -- the corrective action is recorded
  decidedBy      : Option Nat   -- who made the written decision
  closed         : Bool
  escalated      : Bool         -- escalated to the head of the quality function
  inReview       : Bool         -- included in a trend review
  batchReleased  : Bool         -- the batch the deviation concerns has been released
  today          : Nat
  nextReview     : Nat          -- the day of the next trend review
  deriving Repr, DecidableEq

inductive Event where
  | depart (owner : Nat)                 -- the procedure is not followed as written
  | assess (who : Nat) (mayAffect : Bool) -- the written impact assessment, and who made it
  | investigate
  | recordRootCause
  | recordCorrectiveAction
  | decide (who : Nat) (written : Bool)  -- the decision that closes it
  | close
  | releaseBatch
  | tick                                 -- one day passes; late records escalate; a review runs on its day
  deriving Repr, DecidableEq

/-- Everything needed to close: recorded, the impact assessed in writing, a written investigation
with its root cause and its corrective action (for every deviation, whatever the assessment found),
and a written decision by an independent member of the quality function. -/
def ReadyToClose (p : Policy) (r : Rec) : Prop :=
  r.captured = true ∧ r.impactAssessed = true ∧
  r.investigated = true ∧ r.rootCause = true ∧ r.corrective = true ∧
  r.decidedBy.any (independent p) = true

instance (p : Policy) (r : Rec) : Decidable (ReadyToClose p r) := by unfold ReadyToClose; infer_instance

/-- The deviation is open: it happened and is not closed. -/
def IsOpen (r : Rec) : Bool := r.signalled && !r.closed

/-- The evidence the closing decision rests on is all on the record: the written impact assessment, the
written investigation, the root cause and the corrective action (the drug loop's guard, finding F62,
carried over to cosmetics by D11). -/
def EvidenceComplete (r : Rec) : Bool :=
  r.impactAssessed && r.investigated && r.rootCause && r.corrective

/-- The reference site: one way of handling deviations that obeys every rule of this topic. A decision
can be signed only once the evidence is complete, and every new piece of evidence (an assessment, an
investigation finding, a root cause, a corrective action) cancels any decision already signed. -/
def step (p : Policy) (r : Rec) : Event → Rec
  | .depart o =>
      if r.signalled then r
      else { r with signalled := true, captured := true, owner := some o,
                    due := some (r.today + p.dueDays) }
  | .assess who m =>
      if r.captured && !r.closed && p.q.contains who then
        { r with impactAssessed := true, assessedBy := some who, mayAffect := r.mayAffect || m,
                 decidedBy := none }
      else r
  | .investigate            => if r.captured then { r with investigated := true, decidedBy := none } else r
  | .recordRootCause        => if r.captured then { r with rootCause := true, decidedBy := none } else r
  | .recordCorrectiveAction => if r.captured then { r with corrective := true, decidedBy := none } else r
  | .decide who w =>
      if r.captured && !r.closed && w && independent p who && EvidenceComplete r then
        { r with decidedBy := some who } else r
  | .close => if ReadyToClose p r then { r with closed := true } else r
  | .releaseBatch => if IsOpen r then r else { r with batchReleased := true }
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

/-- A day with no deviation yet. -/
def fresh : Rec :=
  { signalled := false, captured := false, owner := none, due := none, impactAssessed := false,
    assessedBy := none, mayAffect := false, investigated := false, rootCause := false, corrective := false,
    decidedBy := none, closed := false, escalated := false, inReview := false,
    batchReleased := false, today := 0, nextReview := 1 }

/-- A firm used in the worked examples: person 2 is in the quality function, person 1 made the batch,
deviations are due in 30 days, and trends are reviewed every 90 days. -/
def firm : Policy := { q := [2], makers := [1], dueDays := 30, reviewEvery := 90 }

/-! ## cosmetics.deviations-1: every departure is recorded at the time -/

/-- A departure that was never written down as a deviation. -/
def Unrecorded (r : Rec) : Prop := r.signalled = true ∧ r.captured = false
def Captured (r : Rec) : Prop := r.captured = true

/-- Must not: a departure is never left unrecorded, for any firm. -/
theorem record_mustNot (p : Policy) : NeverBecomes (step p) Unrecorded := by
  intro r e good bad
  unfold Unrecorded at good bad
  cases e <;> simp only [step] at bad <;> (try split at bad) <;> simp_all

/-- Must: a departure is recorded as a deviation in the same act. -/
theorem record_must (p : Policy) (o : Nat) :
    DoesWhenAllowed (step p) (.depart o) Captured (fun r => r.signalled = false) := by
  intro r h _
  simp [step, h, Captured]

/-- A site that never records anything fails the must. -/
theorem record_doNothingFails (o : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.depart o) Captured (fun r => r.signalled = false) :=
  doNothing_fails_must _ _ _ fresh rfl (by simp [Captured, fresh])

/-! ## cosmetics.deviations-2: an owner and a due date from the start -/

/-- A recorded deviation without an owner or without a due date: a record in limbo. -/
def Unowned (r : Rec) : Prop := r.captured = true ∧ (r.owner = none ∨ r.due = none)
def Assigned (r : Rec) : Prop := r.owner.isSome = true ∧ r.due.isSome = true

/-- Must not: no recorded deviation is ever without an owner or a due date, whatever the due period. -/
theorem assign_mustNot (p : Policy) : NeverBecomes (step p) Unowned := by
  intro r e good bad
  unfold Unowned at good bad
  cases e <;> simp only [step] at bad <;> (try split at bad) <;> simp_all

/-- Must: recording a departure gives it an owner and a due date. -/
theorem assign_must (p : Policy) (o : Nat) :
    DoesWhenAllowed (step p) (.depart o) Assigned (fun r => r.signalled = false) := by
  intro r h _
  simp [step, h, Assigned]

theorem assign_doNothingFails (o : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.depart o) Assigned (fun r => r.signalled = false) :=
  doNothing_fails_must _ _ _ fresh rfl (by simp [Assigned, fresh])

/-- The due date is the day of the departure plus the firm's own number of days, for any number. -/
theorem due_is_firms_choice (p : Policy) (r : Rec) (o : Nat) (h : r.signalled = false) :
    (step p r (.depart o)).due = some (r.today + p.dueDays) := by
  simp [step, h]

/-! ## cosmetics.deviations-3 and -4: assessed, and every deviation investigated -/

def Assessed (r : Rec) : Prop := r.impactAssessed = true

/-- Must: a member of the quality function can give an open recorded deviation its written impact
assessment. -/
theorem assess_must (p : Policy) (who : Nat) (m : Bool) :
    DoesWhenAllowed (step p) (.assess who m) Assessed
      (fun r => r.captured = true ∧ r.closed = false ∧ p.q.contains who = true) := by
  intro r h _
  have hq : who ∈ p.q := by simpa using h.2.2
  simp [step, h.1, h.2.1, hq, Assessed]

theorem assess_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.assess 2 true) Assessed
      (fun r => r.captured = true ∧ r.closed = false ∧ firm.q.contains 2 = true) :=
  doNothing_fails_must _ _ _ { fresh with signalled := true, captured := true }
    (by decide) (by simp [Assessed, fresh])

/-- An assessment by someone outside the quality function is ignored. -/
theorem outsider_assessment_ignored (p : Policy) (r : Rec) (who : Nat) (m : Bool)
    (h : p.q.contains who = false) : step p r (.assess who m) = r := by
  have h' : who ∉ p.q := by simpa using h
  simp [step, h']

/-- Once an assessment finds that a deviation may affect quality, no later assessment, by anyone,
takes that back: the finding stays on the record. -/
theorem may_affect_stays (p : Policy) (r : Rec) (e : Event) (h : r.mayAffect = true) :
    (step p r e).mayAffect = true := by
  cases e <;> simp only [step] <;> (try split) <;> (try split) <;> simp_all

def Closed (r : Rec) : Prop := r.closed = true

/-- Must not: a deviation never closes without everything in `ReadyToClose`. -/
theorem close_mustNot (p : Policy) : NeverWithout (step p) Closed (ReadyToClose p) := by
  intro r e notC nowC
  unfold Closed at notC nowC
  cases e <;> simp only [step] at nowC <;> (try split at nowC) <;> simp_all

/-- Must: a deviation with everything it needs can be closed. -/
theorem close_must (p : Policy) : DoesWhenAllowed (step p) .close Closed (ReadyToClose p) := by
  intro r h _
  simp [step, h, Closed]

/-- A deviation that is ready to close, for the example firm. -/
def readyRec : Rec :=
  { fresh with signalled := true, captured := true, owner := some 7, due := some 30,
               impactAssessed := true, assessedBy := some 2, mayAffect := true, investigated := true, rootCause := true,
               corrective := true, decidedBy := some 2 }

/-- A site that never closes anything fails: deviations pile up open forever. -/
theorem close_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .close Closed (ReadyToClose firm) :=
  doNothing_fails_must _ _ _ readyRec (by decide) (by simp [Closed, readyRec, fresh])

/-- Without the impact assessment, nothing closes. -/
theorem no_assessment_no_close (p : Policy) (r : Rec) (h : r.impactAssessed = false) :
    (step p r .close).closed = r.closed := by
  have hn : ¬ ReadyToClose p r := by unfold ReadyToClose; simp [h]
  simp [step, hn]

/-- A deviation without its written investigation, its root cause, or its corrective action does not
close, whatever its impact assessment found: "no impact" is not a shortcut (strict reading, D0). -/
theorem no_root_cause_no_close (p : Policy) (r : Rec)
    (h2 : r.investigated = false ∨ r.rootCause = false ∨ r.corrective = false) :
    (step p r .close).closed = r.closed := by
  have hn : ¬ ReadyToClose p r := by
    unfold ReadyToClose
    rcases h2 with h2 | h2 | h2 <;> simp [h2]
  simp [step, hn]

/-- A deviation assessed as having no impact, decided by an independent member, but never
investigated: it does not close. -/
example :
    (run (step firm) fresh [.depart 7, .assess 2 false, .decide 2 true, .close]).closed = false := by
  decide

/-- The downgrade the review found: assessed as possibly affecting quality, then re-assessed as no
impact. The first finding stays, and without an investigation the deviation does not close. -/
example :
    let r := run (step firm) fresh [.depart 7, .assess 2 true, .assess 2 false, .decide 2 true, .close]
    r.mayAffect = true ∧ r.closed = false := by
  decide

/-! ## cosmetics.deviations-5: decided by an independent member of the quality function -/

/-- A decision by someone who is not an independent member of the quality function is ignored. -/
theorem non_independent_decision_ignored (p : Policy) (r : Rec) (who : Nat) (w : Bool)
    (h : independent p who = false) : step p r (.decide who w) = r := by
  simp [step, h]

/-- An unwritten decision is ignored. -/
theorem unwritten_decision_ignored (p : Policy) (r : Rec) (who : Nat) :
    step p r (.decide who false) = r := by
  simp [step]

def Decided (r : Rec) : Prop := r.decidedBy.isSome = true

/-- A decision on the record while the evidence it must rest on is missing. -/
def DecidedWithoutEvidence (r : Rec) : Prop := r.decidedBy ≠ none ∧ EvidenceComplete r = false

/-- Decide must not (finding F3 of 2026-12-15, the drug loop's F62 carried over): a written decision is
never on the record while the impact assessment, investigation, root cause or corrective action it must
rest on is missing. -/
theorem decide_mustNot (p : Policy) : NeverBecomes (step p) DecidedWithoutEvidence := by
  intro r e good bad
  unfold DecidedWithoutEvidence at good bad
  cases e <;> simp only [step] at bad <;> (try split at bad) <;> simp_all [EvidenceComplete]

/-- Every new piece of evidence cancels the decision already on the record, so a deviation never closes
on a decision made before its latest evidence. -/
theorem new_evidence_needs_new_decision (p : Policy) (r : Rec) (h : r.captured = true) :
    (step p r .investigate).decidedBy = none ∧
    (step p r .recordRootCause).decidedBy = none ∧
    (step p r .recordCorrectiveAction).decidedBy = none := by
  simp [step, h]

/-- Must: once the evidence is complete, an independent member can record the written decision on an
open deviation. -/
theorem decide_must (p : Policy) (who : Nat) :
    DoesWhenAllowed (step p) (.decide who true) Decided
      (fun r => r.captured = true ∧ r.closed = false ∧ independent p who = true ∧
        EvidenceComplete r = true) := by
  intro r h _
  simp [step, h.1, h.2.1, h.2.2.1, h.2.2.2, Decided]

theorem decide_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.decide 2 true) Decided
      (fun r => r.captured = true ∧ r.closed = false ∧ independent firm 2 = true ∧
        EvidenceComplete r = true) :=
  doNothing_fails_must _ _ _ { readyRec with decidedBy := none }
    (by decide) (by simp [Decided, readyRec, fresh])

/-- The review's trace: the quality function signs the deviation on the day it is recorded, before any
investigation. The early signature is refused, the deviation does not close. -/
example :
    (run (step firm) fresh [.depart 7, .decide 2 true, .assess 2 true, .investigate,
      .recordRootCause, .recordCorrectiveAction, .close]).closed = false := by
  decide

/-- A decision signed and then followed by a new corrective action no longer counts. -/
example :
    (run (step firm) readyRec [.recordCorrectiveAction, .close]).closed = false := by
  decide

/-- The person who made the batch cannot close its deviation, even when everything else is ready. -/
theorem maker_cannot_close :
    (run (step firm) { readyRec with decidedBy := none } [.decide 1 true, .close]).closed = false := by
  decide

/-! ## cosmetics.deviations-6: an open deviation holds its batch (D1) -/

def BatchReleased (r : Rec) : Prop := r.batchReleased = true
def NotOpen (r : Rec) : Prop := IsOpen r = false

/-- Must not: the batch is never released while a deviation on it is open. -/
theorem hold_mustNot (p : Policy) : NeverWithout (step p) BatchReleased NotOpen := by
  intro r e notR nowR
  unfold BatchReleased at notR nowR; unfold NotOpen
  cases e <;> simp only [step] at nowR <;> (try split at nowR) <;> simp_all

/-- Must: once the deviation is closed (or there is none), the batch can be released. -/
theorem hold_must (p : Policy) : DoesWhenAllowed (step p) .releaseBatch BatchReleased NotOpen := by
  intro r h _
  unfold NotOpen at h
  simp [step, h, BatchReleased]

theorem hold_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .releaseBatch BatchReleased NotOpen :=
  doNothing_fails_must _ _ _ { readyRec with closed := true }
    (by simp [NotOpen, IsOpen, readyRec, fresh]) (by simp [BatchReleased, readyRec, fresh])

/-! ## cosmetics.deviations-7: escalated when late -/

/-- An open recorded deviation past its due date that was not escalated. -/
def LateUnescalated (r : Rec) : Prop :=
  r.captured = true ∧ r.closed = false ∧ r.escalated = false ∧
  ∃ d, r.due = some d ∧ d < r.today

/-- Must not: an open deviation never sits past its due date without escalation, for any due period. -/
theorem escalate_mustNot (p : Policy) : NeverBecomes (step p) LateUnescalated := by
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
  | depart o =>
      simp only [step] at bad
      split at bad
      · exact good bad
      · obtain ⟨_, _, _, d, hd, hlt⟩ := bad
        simp at hd hlt; omega
  | _ =>
      simp only [step] at bad
      (try split at bad) <;> simp_all

def Escalated (r : Rec) : Prop := r.escalated = true

/-- Due today or earlier, recorded and still open. -/
def DueNow (r : Rec) : Prop :=
  r.captured = true ∧ r.closed = false ∧ ∃ d, r.due = some d ∧ d ≤ r.today

/-- Must: when the next day comes and an open deviation is due, it is escalated. -/
theorem escalate_must (p : Policy) : DoesWhenAllowed (step p) .tick Escalated DueNow := by
  intro r h _
  obtain ⟨hc, hcl, d, hd, hle⟩ := h
  unfold Escalated
  have : d < r.today + 1 := by omega
  simp only [step, hd, hc, hcl]
  split <;> simp [this]

theorem escalate_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .tick Escalated DueNow :=
  doNothing_fails_must _ _ _ { readyRec with due := some 0 }
    (by simp [DueNow, readyRec, fresh]) (by simp [Escalated, readyRec, fresh])

/-! ## cosmetics.deviations-8: every closed deviation reaches the trend review -/

/-- A review day has gone by without the review. -/
def ReviewSkipped (r : Rec) : Prop := r.nextReview ≤ r.today

/-- Must not: a trend review day never passes without the review, for any period of at least a day. -/
theorem review_mustNot (p : Policy) (hp : 0 < p.reviewEvery) :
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

def InReview (r : Rec) : Prop := r.inReview = true

/-- Closed, and the review falls due on the next day. -/
def ClosedAndReviewDue (r : Rec) : Prop := r.closed = true ∧ r.nextReview ≤ r.today + 1

/-- Must: on the review day, every closed deviation is included in the review. -/
theorem review_must (p : Policy) : DoesWhenAllowed (step p) .tick InReview ClosedAndReviewDue := by
  intro r h _
  obtain ⟨hc, hn⟩ := h
  simp [step, hn, hc, InReview]

theorem review_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .tick InReview ClosedAndReviewDue :=
  doNothing_fails_must _ _ _ { readyRec with closed := true, nextReview := 1 }
    (by simp [ClosedAndReviewDue, readyRec, fresh]) (by simp [InReview, readyRec, fresh])

/-! ## cosmetics.deviations-10: a planned deviation is approved in writing beforehand -/

/-- What must be true before a planned departure from a written procedure starts. -/
structure Planned where
  written            : Bool  -- the planned change is written: what, why, and the procedure it departs from
  scopeNamed         : Bool  -- the batches, products or period it covers are named
  impactAssessed     : Bool  -- its effect on the product is assessed in writing
  approvedByQuality  : Bool  -- an independent member of the quality function approved it
  approvedBeforeStart : Bool -- the approval is dated before the work starts
  deriving Repr, DecidableEq

def Planned.complete (c : Planned) : Bool :=
  c.written && c.scopeNamed && c.impactAssessed && c.approvedByQuality && c.approvedBeforeStart

/-- Must not: no planned deviation starts without its written, prior approval. -/
theorem planned_mustNot :
    NeverWithout (gatedStep Planned.complete) Gated.Done (Gated.Complete Planned.complete) :=
  gated_mustNot Planned.complete

/-- Must: an approved planned deviation can go ahead. -/
theorem planned_must :
    DoesWhenAllowed (gatedStep Planned.complete) () Gated.Done (Gated.Complete Planned.complete) :=
  gated_must Planned.complete

theorem planned_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Planned.complete) :=
  gated_doNothingFails Planned.complete ⟨true, true, true, true, true⟩ rfl

/-- Approval given after the work started does not count. -/
example : Planned.complete ⟨true, true, true, true, false⟩ = false := by decide

/-! ## The whole topic at once -/

/-- One site obeys every rule of this topic at once, for ANY due period and ANY review period of at
least one day the firm picks: the rules never contradict each other. -/
theorem deviations_topic_consistent (p : Policy) (hp : 0 < p.reviewEvery) (o : Nat) :
    NeverBecomes (step p) Unrecorded ∧
    DoesWhenAllowed (step p) (.depart o) Captured (fun r => r.signalled = false) ∧
    NeverBecomes (step p) Unowned ∧
    NeverWithout (step p) Closed (ReadyToClose p) ∧
    DoesWhenAllowed (step p) .close Closed (ReadyToClose p) ∧
    NeverWithout (step p) BatchReleased NotOpen ∧
    DoesWhenAllowed (step p) .releaseBatch BatchReleased NotOpen ∧
    NeverBecomes (step p) LateUnescalated ∧
    DoesWhenAllowed (step p) .tick Escalated DueNow ∧
    NeverBecomes (step p) ReviewSkipped ∧
    DoesWhenAllowed (step p) .tick InReview ClosedAndReviewDue :=
  ⟨record_mustNot p, record_must p o, assign_mustNot p, close_mustNot p, close_must p, hold_mustNot p,
   hold_must p, escalate_mustNot p, escalate_must p, review_mustNot p hp, review_must p⟩

/-- No deviation in limbo, after ANY sequence of events: every departure is recorded, every record
has an owner and a due date, and an open record past its due date has been escalated. -/
theorem no_deviation_in_limbo (p : Policy) (r : Rec) (es : List Event)
    (h0 : ¬ Unrecorded r) (h1 : ¬ Unowned r) (h2 : ¬ LateUnescalated r) :
    ¬ Unrecorded (run (step p) r es) ∧ ¬ Unowned (run (step p) r es) ∧
    ¬ LateUnescalated (run (step p) r es) :=
  ⟨neverBecomes_run _ _ (record_mustNot p) r es h0, neverBecomes_run _ _ (assign_mustNot p) r es h1,
   neverBecomes_run _ _ (escalate_mustNot p) r es h2⟩

/-- End to end: a departure is recorded, assessed as possibly affecting quality, investigated, decided
by person 2 and closed; the batch is then released, and the next trend review includes the record. -/
example :
    let r := run (step firm) fresh
      [.depart 7, .assess 2 true, .investigate, .recordRootCause, .recordCorrectiveAction,
       .decide 2 true, .close, .releaseBatch, .tick]
    r.closed = true ∧ r.batchReleased = true ∧ r.inReview = true ∧ r.owner = some 7 := by
  decide

/-- Released before the deviation closed: refused. -/
example : (run (step firm) fresh [.depart 7, .releaseBatch]).batchReleased = false := by
  decide

/-- Possibly affecting quality, decided but never investigated: it does not close. -/
example : (run (step firm) fresh [.depart 7, .assess 2 true, .decide 2 true, .close]).closed = false := by
  decide

end GmpRules.Cosmetics.Deviations
