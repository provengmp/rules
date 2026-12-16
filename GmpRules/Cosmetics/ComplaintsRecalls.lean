import GmpRules.Core
import GmpRules.Retention

/-!
# Cosmetics topic baseline: complaints, returns, and recalls

FDA has written no cosmetics GMP rule yet, so this is ProvenGMP's baseline (labels `expected` and
`practice`, D11). It carries the strict readings of the drug and supplement complaint, return and recall
rules (211.150, 211.180(e)-(f), 211.198, 211.204, 111.130, 111.503 to 111.570) over to cosmetics, and it
is the cosmetics part of the quality feedback loop (`Part211/FeedbackLoop.lean` proves the same loop for
drugs and supplements).

There is no "quality control unit" in cosmetics law. The firm designates a **quality function** (`q`,
a list of people) in writing. The batch a complaint is about carries the people who made or supervised
it (`makers`). An **independent member** is in `q` and not in `makers` (ProvenGMP baseline, adapted).

One complaint record follows one complaint from the moment it is received to the periodic review. The
firm's own choices, how many days a complaint has before it is due (`dueDays`) and how many days lie
between trend reviews (`reviewEvery`), are parameters: every theorem holds for ANY values the firm picks
(the review period only has to be at least one day).

What is proved:

* capture: a received complaint is captured, and the same act gives it an owner and a due date; no
  captured complaint is ever without either;
* review and decide: a complaint closes only after a member of the quality function reviewed it, the
  reply to the complainant is recorded, and an independent member made the written decision;
* investigate: a complaint that may involve a failure to meet a specification or a serious adverse
  event is always investigated (root cause, corrective action, other batches) before it closes, and
  the review that found it can never be downgraded; any other complaint closes without an
  investigation only with a written reason and the name of the member who decided;
* escalate: a complaint still open after its due date is escalated, whatever the due date;
* review: every closed complaint reaches the next trend review;
* returns: a returned batch goes back to stock only after quarantine and an independent evaluation;
* retention: a complaint that reports an adverse event is kept at least 6 years after it was
  received (21 U.S.C. 364a(e)(1)), on top of the shelf-life dates every complaint record keeps;
* recalls: a recall closes only when every consignee on the distribution records was notified, the
  recovered product is segregated and reconciled, the recall's effectiveness was checked, and, where
  FDA ordered it under 21 U.S.C. 364g, every notification the order requires was sent.
-/

namespace GmpRules.Cosmetics.ComplaintsRecalls
open GmpRules

/-- The firm's own choices, written in its complaint procedure. -/
structure Policy where
  dueDays     : Nat   -- days from capture until a complaint is due
  reviewEvery : Nat   -- days between trend reviews

/-- One complaint record, from receipt to the trend review. -/
structure Rec where
  received           : Bool          -- someone at the firm received the complaint
  captured           : Bool          -- written down as a complaint record
  owner              : Option Nat    -- the person responsible for it
  due                : Option Nat    -- the day it is due
  reviewedBy         : Option Nat    -- the member of the quality function who reviewed it
  needsInvestigation : Bool          -- the review found a possible failure or serious adverse event
  investigated       : Bool          -- the investigation is written up
  rootCause          : Bool          -- the root cause is recorded
  corrective         : Bool          -- the corrective action is recorded
  otherBatches       : Bool          -- other batches that may be affected are named and assessed
  noInvReason        : Bool          -- a written reason (and the name) for not investigating
  replied            : Bool          -- the reply to the complainant is recorded
  decidedBy          : Option Nat    -- who made the written decision that closes it
  closed             : Bool
  escalated          : Bool          -- escalated to the head of the quality function
  inReview           : Bool          -- included in a trend review
  today              : Nat
  nextReview         : Nat           -- the day of the next trend review
  deriving Repr, DecidableEq

inductive Event where
  | receive
  | capture (owner : Nat)
  | review (who : Nat) (possibleFailure : Bool)
  | investigate
  | recordRootCause
  | recordCorrectiveAction
  | assessOtherBatches
  | noInvestigation (who : Nat) (reasonWritten : Bool)
  | reply
  | decide (who : Nat)
  | close
  | tick                       -- one day passes; late complaints escalate; a trend review runs on its day
  deriving Repr, DecidableEq

/-- An independent decider: a member of the quality function who did not make or supervise the batch. -/
def independent (q makers : List Nat) (who : Nat) : Bool := q.contains who && !makers.contains who

/-- Everything needed to close a complaint. -/
def ReadyToClose (r : Rec) : Prop :=
  r.captured = true ∧ r.reviewedBy.isSome = true ∧ r.replied = true ∧ r.decidedBy.isSome = true ∧
  ((r.needsInvestigation = true ∧ r.investigated = true ∧ r.rootCause = true ∧ r.corrective = true ∧
      r.otherBatches = true) ∨
   (r.needsInvestigation = false ∧ r.noInvReason = true))

instance (r : Rec) : Decidable (ReadyToClose r) := by unfold ReadyToClose; infer_instance

/-- The evidence the closing decision must rest on (finding F3 of 2026-12-15, the drug loop's F62
carried over by D11): the review by the quality function and, where the review found a possible
failure, the written investigation, root cause, corrective action and assessment of other batches;
otherwise the written reason for not investigating. -/
def EvidenceComplete (r : Rec) : Bool :=
  r.reviewedBy.isSome &&
  ((r.needsInvestigation && r.investigated && r.rootCause && r.corrective && r.otherBatches) ||
   (!r.needsInvestigation && r.noInvReason))

/-- The reference site: one way of handling complaints that obeys every rule of this topic. A decision
can be signed only once the evidence is complete, and every new piece of evidence on an open complaint
cancels a decision already signed. -/
def step (q makers : List Nat) (p : Policy) (r : Rec) : Event → Rec
  | .receive => if r.received then r else { r with received := true }
  | .capture o =>
      if r.received && !r.captured then
        { r with captured := true, owner := some o, due := some (r.today + p.dueDays) }
      else r
  | .review who pf =>
      if r.captured && !r.closed && q.contains who then
        { r with reviewedBy := some who, needsInvestigation := r.needsInvestigation || pf,
                 decidedBy := none }
      else r
  | .investigate            =>
      if r.captured && !r.closed then { r with investigated := true, decidedBy := none } else r
  | .recordRootCause        =>
      if r.captured && !r.closed then { r with rootCause := true, decidedBy := none } else r
  | .recordCorrectiveAction =>
      if r.captured && !r.closed then { r with corrective := true, decidedBy := none } else r
  | .assessOtherBatches     =>
      if r.captured && !r.closed then { r with otherBatches := true, decidedBy := none } else r
  | .noInvestigation who w =>
      if r.captured && !r.closed && !r.needsInvestigation && q.contains who && w then
        { r with noInvReason := true, decidedBy := none }
      else r
  | .reply => if r.captured then { r with replied := true } else r
  | .decide who =>
      if r.captured && !r.closed && independent q makers who && EvidenceComplete r then
        { r with decidedBy := some who }
      else r
  | .close => if ReadyToClose r then { r with closed := true } else r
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

/-- A complaint nobody has received yet. -/
def fresh : Rec :=
  { received := false, captured := false, owner := none, due := none, reviewedBy := none,
    needsInvestigation := false, investigated := false, rootCause := false, corrective := false,
    otherBatches := false, noInvReason := false, replied := false, decidedBy := none, closed := false,
    escalated := false, inReview := false, today := 0, nextReview := 1 }

/-! ## cosmetics.complaints-recalls-1: captured on receipt, with an owner and a due date -/

def Received (r : Rec) : Prop := r.received = true
def Captured (r : Rec) : Prop := r.captured = true

/-- A captured complaint without an owner or without a due date: a complaint in limbo. -/
def Unowned (r : Rec) : Prop := r.captured = true ∧ (r.owner = none ∨ r.due = none)

/-- Must: a received complaint is captured (with an owner and a due date). -/
theorem capture_must (q makers : List Nat) (p : Policy) (o : Nat) :
    DoesWhenAllowed (step q makers p) (.capture o) Captured Received := by
  intro r h nc
  unfold Received at h; unfold Captured at nc ⊢
  simp [step, h, nc]

/-- Must not: no captured complaint is ever without an owner or a due date, for any due date. -/
theorem assign_mustNot (q makers : List Nat) (p : Policy) : NeverBecomes (step q makers p) Unowned := by
  intro r e good bad
  unfold Unowned at good bad
  cases e <;> simp only [step] at bad <;> (try split at bad) <;> simp_all

/-- A site that never writes a complaint down fails the must. -/
theorem capture_doNothingFails (o : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.capture o) Captured Received :=
  doNothing_fails_must _ _ _ { fresh with received := true } rfl (by simp [Captured, fresh])

/-- The due date is the capture day plus the firm's own number of days, for any number it picks. -/
theorem due_is_firms_choice (q makers : List Nat) (p : Policy) (r : Rec) (o : Nat)
    (h : r.received = true) (nc : r.captured = false) :
    (step q makers p r (.capture o)).due = some (r.today + p.dueDays) := by
  simp [step, h, nc]

/-! ## cosmetics.complaints-recalls-2 to -4: reviewed, investigated where needed, decided, closed -/

def Closed (r : Rec) : Prop := r.closed = true

/-- Must not: a complaint never closes without everything `ReadyToClose` lists. -/
theorem close_mustNot (q makers : List Nat) (p : Policy) :
    NeverWithout (step q makers p) Closed ReadyToClose := by
  intro r e notC nowC
  unfold Closed at notC nowC
  cases e <;> simp only [step] at nowC <;> (try split at nowC) <;> simp_all

/-- Must: a complaint with everything it needs can be closed. -/
theorem close_must (q makers : List Nat) (p : Policy) :
    DoesWhenAllowed (step q makers p) .close Closed ReadyToClose := by
  intro r h _
  simp [step, h, Closed]

/-- A complaint that was reviewed, found to be a possible failure, investigated and decided. -/
def readyRec : Rec :=
  { fresh with received := true, captured := true, owner := some 1, due := some 30,
               reviewedBy := some 2, needsInvestigation := true, investigated := true,
               rootCause := true, corrective := true, otherBatches := true, replied := true,
               decidedBy := some 2 }

/-- A site that never closes a complaint fails the must: complaints pile up open forever. -/
theorem close_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .close Closed ReadyToClose :=
  doNothing_fails_must _ _ _ readyRec (by decide) (by simp [Closed, readyRec, fresh])

/-- Once a review finds a possible failure, no later review can take the investigation back. -/
theorem possible_failure_stays (q makers : List Nat) (p : Policy) (r : Rec) (e : Event)
    (h : r.needsInvestigation = true) : (step q makers p r e).needsInvestigation = true := by
  cases e <;> simp only [step] <;> (try split) <;> (try split) <;> simp_all

/-- A possible failure can never be closed with a "no investigation needed" reason. -/
theorem failure_needs_inv (q makers : List Nat) (p : Policy) (r : Rec)
    (who : Nat) (w : Bool) (h : r.needsInvestigation = true) :
    step q makers p r (.noInvestigation who w) = r := by
  simp [step, h]

/-- Without the root cause, the corrective action, or the assessment of other batches, an
investigated complaint does not close. -/
theorem no_root_cause_no_close (q makers : List Nat) (p : Policy) :
    (step q makers p { readyRec with rootCause := false } .close).closed = false ∧
    (step q makers p { readyRec with corrective := false } .close).closed = false ∧
    (step q makers p { readyRec with otherBatches := false } .close).closed = false := by
  simp [step, readyRec, fresh, ReadyToClose]

/-- A complaint that was not investigated and has no written reason does not close. -/
theorem no_reason_no_close (q makers : List Nat) (p : Policy) :
    (step q makers p { readyRec with needsInvestigation := false, noInvReason := false } .close).closed
      = false := by
  simp [step, readyRec, fresh, ReadyToClose]

/-- The decision on record was made by an independent member. -/
def decidedOk (q makers : List Nat) (r : Rec) : Bool :=
  match r.decidedBy with
  | none => true
  | some w => independent q makers w

/-- Must not: no complaint decision is ever made by someone who made or supervised the batch, or by
someone outside the quality function (D8, adapted). -/
theorem independence_mustNot (q makers : List Nat) (p : Policy) :
    NeverBecomes (step q makers p) (fun r => decidedOk q makers r = false) := by
  intro r e good bad
  cases e <;> simp only [step] at bad <;> (try split at bad) <;> simp_all [decidedOk]

/-- The person who made the batch cannot decide the complaint about it. -/
example : (step [1, 2] [1] { dueDays := 30, reviewEvery := 90 }
    { readyRec with decidedBy := none } (.decide 1)).decidedBy = none := by decide

/-- A decision on an open complaint while the evidence it must rest on is missing. -/
def DecidedWithoutEvidence (r : Rec) : Prop :=
  r.closed = false ∧ r.decidedBy ≠ none ∧ EvidenceComplete r = false

/-- Decide must not (finding F3 of 2026-12-15, the drug loop's F62 carried over): a written decision is
never on an open complaint while its review, its investigation (root cause, corrective action and other
batches), or its written reason for not investigating is missing. -/
theorem decide_mustNot (q makers : List Nat) (p : Policy) :
    NeverBecomes (step q makers p) DecidedWithoutEvidence := by
  intro r e good bad
  unfold DecidedWithoutEvidence at good bad
  cases e
  case decide who =>
      simp only [step] at bad
      split at bad
      · next h =>
          have hf : EvidenceComplete r = false := bad.2.2
          simp [hf] at h
      · exact good bad
  all_goals (simp only [step] at bad; (try split at bad) <;> simp_all [EvidenceComplete])

/-- Every new piece of evidence on an open complaint cancels the decision already signed. -/
theorem new_evidence_needs_new_decision (q makers : List Nat) (p : Policy) (r : Rec)
    (h : r.captured = true) (hc : r.closed = false) :
    (step q makers p r .investigate).decidedBy = none ∧
    (step q makers p r .recordRootCause).decidedBy = none ∧
    (step q makers p r .recordCorrectiveAction).decidedBy = none ∧
    (step q makers p r .assessOtherBatches).decidedBy = none := by
  simp [step, h, hc]

def Decided (r : Rec) : Prop := r.decidedBy.isSome = true

/-- Ready for the decision: an open captured complaint with its evidence complete. -/
def ReadyToDecide (q makers : List Nat) (who : Nat) (r : Rec) : Prop :=
  r.captured = true ∧ r.closed = false ∧ independent q makers who = true ∧ EvidenceComplete r = true

/-- Decide must: once the evidence is complete, an independent member records the decision. -/
theorem decide_must (q makers : List Nat) (p : Policy) (who : Nat) :
    DoesWhenAllowed (step q makers p) (.decide who) Decided (ReadyToDecide q makers who) := by
  intro r h _
  simp [step, h.1, h.2.1, h.2.2.1, h.2.2.2, Decided]

theorem decide_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.decide 2) Decided (ReadyToDecide [2] [1] 2) :=
  doNothing_fails_must _ _ _ { readyRec with decidedBy := none }
    (by simp [ReadyToDecide, independent, EvidenceComplete, readyRec, fresh]) (by simp [Decided])

/-- The review's trace: the decision signed on the day the complaint is captured, before the review or
the investigation, is refused, and the complaint does not close. -/
example :
    (run (step [2] [1] { dueDays := 30, reviewEvery := 90 }) fresh
      [.receive, .capture 7, .decide 2, .review 2 true, .investigate, .recordRootCause,
       .recordCorrectiveAction, .assessOtherBatches, .reply, .close]).closed = false := by
  decide

/-! ## cosmetics.complaints-recalls-5: escalated when late -/

/-- An open captured complaint past its due date that was not escalated. -/
def LateUnescalated (r : Rec) : Prop :=
  r.captured = true ∧ r.closed = false ∧ r.escalated = false ∧
  ∃ d, r.due = some d ∧ d < r.today

/-- Must not: an open complaint never sits past its due date without being escalated, for any due
date the firm picks. -/
theorem escalate_mustNot (q makers : List Nat) (p : Policy) :
    NeverBecomes (step q makers p) LateUnescalated := by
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

def Escalated (r : Rec) : Prop := r.escalated = true

/-- Due today or earlier, captured and still open. -/
def DueNow (r : Rec) : Prop :=
  r.captured = true ∧ r.closed = false ∧ ∃ d, r.due = some d ∧ d ≤ r.today

/-- Must: when the next day comes and an open complaint is due, it is escalated. -/
theorem escalate_must (q makers : List Nat) (p : Policy) :
    DoesWhenAllowed (step q makers p) .tick Escalated DueNow := by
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

/-! ## cosmetics.complaints-recalls-7: every closed complaint reaches the next trend review -/

/-- A trend review day has gone by without the review. -/
def ReviewSkipped (r : Rec) : Prop := r.nextReview ≤ r.today

/-- Must not: a trend review day never passes without the review, for any period of at least a day. -/
theorem review_mustNot (q makers : List Nat) (p : Policy) (hp : 0 < p.reviewEvery) :
    NeverBecomes (step q makers p) ReviewSkipped := by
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

/-- Closed, and the trend review falls due on the next day. -/
def ClosedAndReviewDue (r : Rec) : Prop := r.closed = true ∧ r.nextReview ≤ r.today + 1

/-- Must: on the review day, every closed complaint is included in the trend review. -/
theorem review_must (q makers : List Nat) (p : Policy) :
    DoesWhenAllowed (step q makers p) .tick InReview ClosedAndReviewDue := by
  intro r h _
  obtain ⟨hc, hn⟩ := h
  simp [step, hn, hc, InReview]

theorem review_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .tick InReview ClosedAndReviewDue :=
  doNothing_fails_must _ _ _ { readyRec with closed := true, nextReview := 1 }
    (by simp [ClosedAndReviewDue, readyRec, fresh]) (by simp [InReview, readyRec, fresh])

/-- One complaint handling obeys every rule of this loop at once, for ANY due date and ANY review
period of at least one day the firm picks. -/
theorem loop_consistent (q makers : List Nat) (p : Policy) (hp : 0 < p.reviewEvery) :
    NeverBecomes (step q makers p) Unowned ∧
    NeverWithout (step q makers p) Closed ReadyToClose ∧
    NeverBecomes (step q makers p) (fun r => decidedOk q makers r = false) ∧
    NeverBecomes (step q makers p) LateUnescalated ∧
    NeverBecomes (step q makers p) ReviewSkipped :=
  ⟨assign_mustNot q makers p, close_mustNot q makers p, independence_mustNot q makers p,
   escalate_mustNot q makers p, review_mustNot q makers p hp⟩

/-- End to end: a complaint about a possible failure is received, captured, reviewed, investigated,
decided by an independent member, replied to and closed, and the next trend review includes it. -/
example :
    let r := run (step [2] [1] { dueDays := 30, reviewEvery := 90 }) fresh
      [.receive, .capture 7, .review 2 true, .investigate, .recordRootCause, .recordCorrectiveAction,
       .assessOtherBatches, .reply, .decide 2, .close, .tick]
    r.closed = true ∧ r.inReview = true ∧ r.owner = some 7 := by
  decide

/-- A possible failure "closed" with a no-investigation reason: refused. -/
example :
    (run (step [2] [1] { dueDays := 30, reviewEvery := 90 }) fresh
      [.receive, .capture 7, .review 2 true, .noInvestigation 2 true, .reply, .decide 2, .close]).closed
      = false := by
  decide

/-! ## cosmetics.complaints-recalls-8: returned product goes back to stock only after evaluation -/

/-- What must be true before a returned batch goes back into saleable stock. -/
structure Restock where
  quarantinedOnReceipt   : Bool  -- held apart from saleable stock from the moment it came back
  evaluatorIndependent   : Bool  -- evaluated by an independent member of the quality function
  conditionsKnownSafe    : Bool  -- how it was stored and shipped while away is known and acceptable
  withinSpecification    : Bool  -- examined or tested and found within its specification
  containerIntact        : Bool  -- containers, closures and labels undamaged and untampered
  recorded               : Bool  -- the evaluation and the decision are on the record
  deriving Repr, DecidableEq

def Restock.complete (c : Restock) : Bool :=
  c.quarantinedOnReceipt && c.evaluatorIndependent && c.conditionsKnownSafe &&
  c.withinSpecification && c.containerIntact && c.recorded

theorem restock_mustNot :
    NeverWithout (gatedStep Restock.complete) Gated.Done (Gated.Complete Restock.complete) :=
  gated_mustNot _
theorem restock_must :
    DoesWhenAllowed (gatedStep Restock.complete) () Gated.Done (Gated.Complete Restock.complete) :=
  gated_must _
theorem restock_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Restock.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true⟩ rfl

/-- A return whose storage while away is unknown does not go back to stock. -/
example : Restock.complete ⟨true, true, false, true, true, true⟩ = false := by decide

/-! ## cosmetics.complaints-recalls-9: an adverse event complaint is kept at least 6 years -/

/-- The last month a complaint record must still be kept. `base` is the last month the shelf-life
dates give (cosmetics.complaints-recalls-9, for example `RetentionBasis.complaint`). A complaint that
reports an adverse event is also an adverse event report under 21 U.S.C. 364a(e)(1), so it is kept
at least 72 months (6 years) after the month it was received, whichever is later. The statute's own
exception stays in the rule (ProvenGMP baseline): a responsible person that is a small business under
364h and makes or processes none of the 364h(b) products (`smallBusinessExempt`) keeps it at least 36
months (3 years) instead; the shelf-life dates still apply in full. -/
def complaintKeepUntil (base received : Nat) (adverseEvent : Bool)
    (smallBusinessExempt : Bool := false) : Nat :=
  if adverseEvent then max base (received + (if smallBusinessExempt then 36 else 72)) else base

/-- D14: a qualifying small business keeps an adverse event complaint at least 3 years after it was
received, and never less than its shelf-life dates give, with no change control. -/
theorem small_business_three_years (base received : Nat) :
    received + 36 ≤ complaintKeepUntil base received true true ∧
    base ≤ complaintKeepUntil base received true true := by
  unfold complaintKeepUntil
  simp only [if_true]
  exact ⟨Nat.le_max_right _ _, Nat.le_max_left _ _⟩

/-- An adverse event complaint is kept at least 6 years after it was received, whatever the shelf
life. -/
theorem adverse_event_six_years (base received : Nat) :
    received + 72 ≤ complaintKeepUntil base received true := by
  unfold complaintKeepUntil
  exact Nat.le_max_right _ _

/-- The 6-year period only ever adds time: no complaint record is kept for less than its shelf-life
dates give. -/
theorem adverse_event_never_shorter (base received : Nat) (ae : Bool) :
    base ≤ complaintKeepUntil base received ae := by
  cases ae
  · simp [complaintKeepUntil]
  · unfold complaintKeepUntil
    exact Nat.le_max_left _ _

/-- An adverse event complaint record in retention cannot be discarded in any month up to 6 years
after it was received, even when its shelf-life dates ran out long before. -/
theorem adverse_event_discard_refused (base received now : Nat) (h : now ≤ received + 72) :
    retentionStep { keepUntil := complaintKeepUntil base received true, now := now, kept := true }
      .discard =
    { keepUntil := complaintKeepUntil base received true, now := now, kept := true } :=
  early_discard_refused _ (Nat.le_trans h (adverse_event_six_years base received))

/-- An adverse event complaint received in month 10 about a product whose shelf-life dates end in
month 30: the record is still kept in month 82 and may go in month 83. Without the adverse event it
could have gone in month 31. -/
example :
    (retentionStep ⟨complaintKeepUntil 30 10 true, 82, true⟩ .discard).kept = true ∧
    (retentionStep ⟨complaintKeepUntil 30 10 true, 83, true⟩ .discard).kept = false ∧
    (retentionStep ⟨complaintKeepUntil 30 10 false, 31, true⟩ .discard).kept = false := by
  decide

/-! ## cosmetics.complaints-recalls-12: a recall closes only when it is complete -/

/-- What must be true before a recall is closed. -/
structure RecallClose where
  writtenProcedure       : Bool  -- carried out under the firm's written recall procedure
  decisionByQuality      : Bool  -- the recall decision is recorded by the quality function
  consigneesOnRecord     : Nat   -- consignees the distribution records show for the recalled batches
  consigneesNotified     : Nat   -- consignees notified and confirmed
  recoveredSegregated    : Bool  -- recovered product is held apart under control
  reconciled             : Bool  -- quantity made, shipped, recovered and remaining is reconciled
  effectivenessChecked   : Bool  -- the check that the recall reached everyone is done and recorded
  causeInvestigated      : Bool  -- the complaint or failure record behind the recall is closed
  fdaOrdered             : Bool  -- FDA ordered the stop of distribution or the recall (21 U.S.C. 364g)
  orderNotificationsSent : Bool  -- every notification and update the FDA order requires was sent
  deriving Repr, DecidableEq

def RecallClose.complete (c : RecallClose) : Bool :=
  c.writtenProcedure && c.decisionByQuality && decide (c.consigneesOnRecord ≤ c.consigneesNotified) &&
  c.recoveredSegregated && c.reconciled && c.effectivenessChecked && c.causeInvestigated &&
  (!c.fdaOrdered || c.orderNotificationsSent)

theorem recall_mustNot :
    NeverWithout (gatedStep RecallClose.complete) Gated.Done (Gated.Complete RecallClose.complete) :=
  gated_mustNot _
theorem recall_must :
    DoesWhenAllowed (gatedStep RecallClose.complete) () Gated.Done (Gated.Complete RecallClose.complete) :=
  gated_must _
theorem recall_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RecallClose.complete) :=
  gated_doNothingFails _ ⟨true, true, 5, 5, true, true, true, true, false, false⟩ rfl

/-- One consignee on the distribution records not reached: the recall stays open. -/
example : RecallClose.complete ⟨true, true, 5, 4, true, true, true, true, false, false⟩ = false := by
  decide

/-- A recall FDA ordered under 21 U.S.C. 364g does not close until every notification the order
requires was sent, even when everything else on the list is done. -/
theorem ordered_recall_needs_order_notifications :
    RecallClose.complete ⟨true, true, 5, 5, true, true, true, true, true, false⟩ = false ∧
    RecallClose.complete ⟨true, true, 5, 5, true, true, true, true, true, true⟩ = true := by
  decide

end GmpRules.Cosmetics.ComplaintsRecalls
