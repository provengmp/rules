import GmpRules.Core

/-!
# Cosmetics topic baseline: results and products that fail a specification

FDA has written no cosmetics GMP rule yet, so this is ProvenGMP's baseline (labels `expected` and
`practice`, D11). It carries the strict readings of the drug and supplement rules on failures
(211.115, 211.192, 111.77, 111.87, 111.90, 111.113) over to cosmetics, and it is the cosmetics part of
the quality feedback loop (`Part211/FeedbackLoop.lean` proves the same loop for drugs and supplements).

There is no "quality control unit" in cosmetics law. The firm designates a **quality function** (`q`,
a list of people) in writing. The batch carries the people who made or supervised it (`makers`).
An **independent member** is in `q` and not in `makers` (ProvenGMP baseline, adapted).

One record follows one failure (a failing result, a nonconforming batch or material) from the moment
it is seen to its close. The firm's own choice, how many days a record has before it is due
(`dueDays`), is a parameter: every theorem holds for ANY number the firm picks.

What is proved:

* capture puts the batch on hold at once, with an owner and a due date;
* a record closes only with a written investigation, root cause, corrective action, an assessment of
  the other batches that may be affected, and a written decision by an independent member;
* the decision is signed only after the investigation, root cause, corrective action and assessment
  of other batches are on the record, and any new evidence cancels a decision already signed;
* "release" as a decision is possible only after the failure was invalidated on a documented
  assignable cause (D3, adapted) and, for a batch that was ever reprocessed, after a passing full
  retest;
* the batch is never released while the record is open (D1, adapted), and after reprocessing only
  when the reprocessed batch passed a full retest, whatever the route; a failing retest that is
  invalidated on a documented cause may be repeated once;
* reprocessing happens only after the record closed with that decision and an independent member
  approved the written reprocessing procedure for this batch; each approval is used up by one
  reprocessing, so a second reprocessing needs a new approval;
* only the first full retest after a reprocessing counts (a repeat retest changes nothing), and a
  failing retest is a new failure: it stays on the record and reopens the record, which must again
  be investigated, decided and closed before anything else happens to the batch (D3, adapted);
* material found contaminated (microorganisms or a foreign substance that reprocessing cannot
  reliably remove) is never decided "reprocess" and never reprocessed;
* a "reject" decision is final: a rejected batch is never reprocessed or released;
* a record still open after its due date is escalated, whatever the due date.
-/

namespace GmpRules.Cosmetics.OutOfSpecification
open GmpRules

/-- What the quality function decided to do with the failing batch or material. -/
inductive Disposition where
  | reject      -- destroy or otherwise remove it (see cosmetics.waste)
  | reprocess   -- rework it under an approved written procedure, then retest it in full
  | release     -- release it: only after the failing result was invalidated on a documented cause
  deriving Repr, DecidableEq

/-- One out-of-specification record, from the failure to its close. -/
structure Rec where
  signalled      : Bool          -- a failure was seen
  captured       : Bool          -- written down as a record
  owner          : Option Nat    -- the person responsible for it
  due            : Option Nat    -- the day it is due
  held           : Bool          -- the batch or material is on hold
  investigated   : Bool          -- the investigation is written up
  rootCause      : Bool          -- the root cause is recorded
  corrective     : Bool          -- the corrective action is recorded
  otherBatches   : Bool          -- the other batches that may be affected are named and assessed
  invalidated    : Bool          -- the failing result was invalidated on a documented assignable cause
  disposition    : Option Disposition
  decidedBy      : Option Nat    -- who made the written decision
  closed         : Bool
  procApproved   : Bool          -- the reprocessing procedure was approved for this batch
  reprocessed    : Bool
  retestPassed   : Bool          -- the full retest after reprocessing passed
  released       : Bool
  rejected       : Bool
  escalated      : Bool          -- escalated to the head of the quality function
  today          : Nat
  contaminated   : Bool          -- the investigation found microorganisms or a foreign substance
                                 -- that reprocessing cannot reliably remove
  retested       : Bool          -- the full retest after the latest reprocessing has been done
  retestFailures : Nat           -- failing retests after reprocessing; they stay on the record
  reprocessCount : Nat           -- how many times the batch was reprocessed
  repeatRetest   : Bool          -- a failing retest was invalidated on a documented cause, so one
                                 -- repeat full retest may be done
  deriving Repr, DecidableEq

inductive Event where
  | signal
  | capture (owner : Nat)
  | investigate
  | recordRootCause
  | recordCorrectiveAction
  | assessOtherBatches
  | invalidate (who : Nat) (documentedCause : Bool)
  | decide (who : Nat) (d : Disposition)
  | close
  | approveReprocess (who : Nat)
  | reprocess
  | retest (pass : Bool)
  | release
  | reject
  | tick                       -- one day passes; a late record escalates
  | findContamination          -- the investigation finds contamination reprocessing cannot remove
  deriving Repr, DecidableEq

/-- An independent decider: a member of the quality function who did not make or supervise the batch. -/
def independent (q makers : List Nat) (who : Nat) : Bool := q.contains who && !makers.contains who

/-- A reprocessed batch has a passing full retest on record (trivially true for a batch never
reprocessed). Finding F2 of 2026-12-15: this holds on EVERY release route, not only the "reprocess"
one, so invalidating a failed retest never stands in for a passing one. -/
def RetestOk (r : Rec) : Bool := decide (r.reprocessCount = 0) || r.retestPassed

/-- A decision of "release" needs the failure invalidated first and, for a reprocessed batch, a
passing full retest on record; "reprocess" is never open for contaminated material; "reject" is always
open. -/
def allowedDisposition (r : Rec) : Disposition → Bool
  | .release   => r.invalidated && RetestOk r
  | .reprocess => !r.contaminated
  | .reject    => true

/-- The evidence the closing decision must rest on (finding F3 of 2026-12-15, the drug loop's F62
carried over by D11): the written investigation, the root cause, the corrective action and the
assessment of the other batches. -/
def EvidenceComplete (r : Rec) : Bool :=
  r.investigated && r.rootCause && r.corrective && r.otherBatches

/-- Everything needed to close the record. A "reprocess" decision made before contamination was found
no longer stands: it must be decided again. -/
def ReadyToClose (r : Rec) : Prop :=
  r.captured = true ∧ r.investigated = true ∧ r.rootCause = true ∧ r.corrective = true ∧
  r.otherBatches = true ∧ r.disposition.isSome = true ∧ r.decidedBy.isSome = true ∧
  (r.disposition ≠ some .reprocess ∨ r.contaminated = false)

instance (r : Rec) : Decidable (ReadyToClose r) := by unfold ReadyToClose; infer_instance

/-- When the batch may be released, as far as this record goes: no failure at all, or the record is
closed with "release" after an invalidation (and, if the batch was ever reprocessed, a passing full
retest), or with "reprocess" after a passing full retest. -/
def CanRelease (r : Rec) : Prop :=
  r.released = false ∧ r.rejected = false ∧
  (r.signalled = false ∨
   (r.closed = true ∧
    ((r.disposition = some .release ∧ r.invalidated = true ∧ RetestOk r = true) ∨
     (r.disposition = some .reprocess ∧ r.reprocessed = true ∧ r.retestPassed = true))))

instance (r : Rec) : Decidable (CanRelease r) := by unfold CanRelease; infer_instance

/-- A full retest may be recorded: the first one after a reprocessing, or the one repeat allowed after
a failing retest was invalidated on a documented cause. -/
def CanRetest (r : Rec) : Bool := !r.rejected && ((r.reprocessed && !r.retested) || r.repeatRetest)

/-- The reference site: one way of handling failures that obeys every rule of this topic. A decision
can be signed only once the evidence is complete, and every new piece of evidence cancels a decision
already signed on an open record. -/
def step (q makers : List Nat) (dueDays : Nat) (r : Rec) : Event → Rec
  | .signal => if r.signalled then r else { r with signalled := true }
  | .capture o =>
      if r.signalled && !r.captured then
        { r with captured := true, owner := some o, due := some (r.today + dueDays), held := true }
      else r
  | .investigate            =>
      if r.captured && !r.closed then { r with investigated := true, decidedBy := none } else r
  | .recordRootCause        =>
      if r.captured && !r.closed then { r with rootCause := true, decidedBy := none } else r
  | .recordCorrectiveAction =>
      if r.captured && !r.closed then { r with corrective := true, decidedBy := none } else r
  | .assessOtherBatches     =>
      if r.captured && !r.closed then { r with otherBatches := true, decidedBy := none } else r
  | .invalidate who cause =>
      if r.captured && !r.closed && independent q makers who && cause
      then { r with invalidated := true, decidedBy := none,
                    -- an invalidated failing retest may be repeated once
                    repeatRetest := r.repeatRetest ||
                      (decide (0 < r.reprocessCount) && r.retested && !r.retestPassed) } else r
  | .decide who d =>
      if r.captured && !r.closed && independent q makers who && allowedDisposition r d &&
         EvidenceComplete r
      then { r with disposition := some d, decidedBy := some who } else r
  | .close => if ReadyToClose r then { r with closed := true } else r
  | .approveReprocess who =>
      if r.closed && decide (r.disposition = some .reprocess) && independent q makers who &&
         !r.contaminated && !r.reprocessed
      then { r with procApproved := true } else r
  | .reprocess =>
      -- the approval is used up: a second reprocessing needs a new approval
      if r.procApproved && !r.released && !r.rejected && !r.contaminated
      then { r with reprocessed := true, retested := false, retestPassed := false,
                    procApproved := false, reprocessCount := r.reprocessCount + 1 } else r
  | .retest pass =>
      -- only the first full retest after a reprocessing counts, plus one repeat after a documented
      -- invalidation; any other repeat retest changes nothing
      if CanRetest r then
        if pass then { r with retested := true, retestPassed := true, repeatRetest := false }
        else
          -- a failing retest is a new failure: it stays on the record, and the record reopens,
          -- with a new due date, to be investigated, decided and closed again
          { r with retested := true, retestPassed := false, retestFailures := r.retestFailures + 1,
                   closed := false, disposition := none, decidedBy := none, invalidated := false,
                   investigated := false, rootCause := false, corrective := false,
                   otherBatches := false, reprocessed := false, procApproved := false,
                   held := true, due := some (r.today + dueDays), repeatRetest := false }
      else r
  | .release => if CanRelease r then { r with released := true, held := false } else r
  | .reject =>
      if r.closed && decide (r.disposition = some .reject) && !r.released
      then { r with rejected := true } else r
  | .tick =>
      let t := r.today + 1
      let late := match r.due with
        | some d => r.captured && !r.closed && decide (d < t)
        | none   => false
      { r with today := t, escalated := r.escalated || late }
  | .findContamination =>
      if r.captured && !r.closed then { r with contaminated := true, decidedBy := none } else r

/-- A batch with no failure on it yet. -/
def fresh : Rec :=
  { signalled := false, captured := false, owner := none, due := none, held := false,
    investigated := false, rootCause := false, corrective := false, otherBatches := false,
    invalidated := false, disposition := none, decidedBy := none, closed := false,
    procApproved := false, reprocessed := false, retestPassed := false, released := false,
    rejected := false, escalated := false, today := 0, contaminated := false, retested := false,
    retestFailures := 0, reprocessCount := 0, repeatRetest := false }

/-! ## cosmetics.out-of-specification-1: capture puts the batch on hold at once -/

def Signalled (r : Rec) : Prop := r.signalled = true ∧ r.captured = false
def Captured (r : Rec) : Prop := r.captured = true

/-- A captured failure whose batch is neither on hold, nor released through this record. -/
def CapturedNotHeld (r : Rec) : Prop := r.captured = true ∧ r.held = false ∧ r.released = false

/-- Must: a failure that was seen can be captured. -/
theorem capture_must (q makers : List Nat) (dueDays o : Nat) :
    DoesWhenAllowed (step q makers dueDays) (.capture o) Captured Signalled := by
  intro r h _
  simp [step, h.1, h.2, Captured]

/-- Must not: a captured failure never leaves its batch off hold, unless the batch was released under
this topic's release rule. -/
theorem hold_mustNot (q makers : List Nat) (dueDays : Nat) :
    NeverBecomes (step q makers dueDays) CapturedNotHeld := by
  intro r e good bad
  unfold CapturedNotHeld at good bad
  cases e <;> simp only [step] at bad <;> (repeat' split at bad) <;> simp_all

/-- A site that never captures anything fails the capture rule. -/
theorem capture_doNothingFails (o : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.capture o) Captured Signalled :=
  doNothing_fails_must _ _ _ { fresh with signalled := true } (by simp [Signalled, fresh])
    (by simp [Captured, fresh])

/-! ## cosmetics.out-of-specification-2: an owner and a due date, for any due date -/

def Owned (r : Rec) : Prop := r.owner.isSome = true ∧ r.due.isSome = true

/-- A captured record without an owner or a due date: a record in limbo. -/
def Unowned (r : Rec) : Prop := r.captured = true ∧ (r.owner = none ∨ r.due = none)

theorem assign_must (q makers : List Nat) (dueDays o : Nat) :
    DoesWhenAllowed (step q makers dueDays) (.capture o) Owned Signalled := by
  intro r h _
  simp [step, h.1, h.2, Owned]

theorem assign_mustNot (q makers : List Nat) (dueDays : Nat) :
    NeverBecomes (step q makers dueDays) Unowned := by
  intro r e good bad
  unfold Unowned at good bad
  cases e <;> simp only [step] at bad <;> (repeat' split at bad) <;> simp_all

theorem assign_doNothingFails (o : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.capture o) Owned Signalled :=
  doNothing_fails_must _ _ _ { fresh with signalled := true } (by simp [Signalled, fresh])
    (by simp [Owned, fresh])

/-- The due date is the capture day plus the firm's own number of days, for any number it picks. -/
theorem due_is_firms_choice (q makers : List Nat) (dueDays o : Nat) (r : Rec)
    (h : r.signalled = true) (nc : r.captured = false) :
    (step q makers dueDays r (.capture o)).due = some (r.today + dueDays) := by
  simp [step, h, nc]

/-! ## cosmetics.out-of-specification-3 and -4: nothing closes without the written investigation -/

def Closed (r : Rec) : Prop := r.closed = true

theorem close_mustNot (q makers : List Nat) (dueDays : Nat) :
    NeverWithout (step q makers dueDays) Closed ReadyToClose := by
  intro r e notC nowC
  unfold Closed at notC nowC
  cases e <;> simp only [step] at nowC <;> (repeat' split at nowC) <;> simp_all

theorem close_must (q makers : List Nat) (dueDays : Nat) :
    DoesWhenAllowed (step q makers dueDays) .close Closed ReadyToClose := by
  intro r h _
  simp [step, h, Closed]

private def readyRec : Rec :=
  { fresh with
    signalled := true
    captured := true
    owner := some 1
    due := some 30
    held := true
    investigated := true
    rootCause := true
    corrective := true
    otherBatches := true
    disposition := some .reject
    decidedBy := some 2 }

/-- A site that never closes anything fails: records pile up open forever. -/
theorem close_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .close Closed ReadyToClose :=
  doNothing_fails_must _ _ _ readyRec (by decide) (by simp [Closed, readyRec, fresh])

/-- Must not (-4): no record closes before the other batches that may be affected were assessed. -/
theorem otherBatches_mustNot (q makers : List Nat) (dueDays : Nat) :
    NeverWithout (step q makers dueDays) Closed (fun r => r.otherBatches = true) := by
  intro r e notC nowC
  exact (close_mustNot q makers dueDays r e notC nowC).2.2.2.2.1

/-- Without a root cause, the record does not close. -/
theorem no_root_cause_no_close (q makers : List Nat) (dueDays : Nat) :
    (step q makers dueDays { readyRec with rootCause := false } .close).closed = false ∧
    (step q makers dueDays { readyRec with corrective := false } .close).closed = false := by
  simp [step, readyRec, fresh, ReadyToClose]

/-! ## cosmetics.out-of-specification-5: the decision, by an independent member, in writing -/

/-- The decision on record was made by someone independent. -/
def decidedOk (q makers : List Nat) (r : Rec) : Bool :=
  match r.decidedBy with
  | none => true
  | some w => independent q makers w

/-- A "release" decision on record without an invalidated failure. -/
def ReleaseWithoutInvalidation (r : Rec) : Prop :=
  r.disposition = some .release ∧ r.invalidated = false

def Decided (r : Rec) : Prop := r.disposition.isSome = true

def CanDecide (q makers : List Nat) (who : Nat) (r : Rec) : Prop :=
  r.captured = true ∧ r.closed = false ∧ independent q makers who = true ∧ EvidenceComplete r = true

theorem decide_mustNot (q makers : List Nat) (dueDays : Nat) :
    NeverBecomes (step q makers dueDays) (fun r => decidedOk q makers r = false) := by
  intro r e good bad
  cases e <;> simp only [step] at bad <;> (repeat' split at bad) <;> simp_all [decidedOk]

/-- A decision on an open record while the evidence it must rest on is missing. -/
def DecidedWithoutEvidence (r : Rec) : Prop :=
  r.closed = false ∧ r.decidedBy ≠ none ∧ EvidenceComplete r = false

/-- Decide must not (finding F3 of 2026-12-15): a written decision is never on an open record while the
investigation, root cause, corrective action or assessment of other batches is missing. -/
theorem decide_needs_evidence (q makers : List Nat) (dueDays : Nat) :
    NeverBecomes (step q makers dueDays) DecidedWithoutEvidence := by
  intro r e good bad
  unfold DecidedWithoutEvidence at good bad
  cases e
  case retest pass =>
      simp only [step] at bad
      split at bad
      · cases pass <;> simp_all [EvidenceComplete]
      · exact good bad
  case close =>
      simp only [step] at bad
      split at bad
      · simp at bad
      · exact good bad
  all_goals (simp only [step] at bad; (repeat' split at bad) <;> simp_all [EvidenceComplete])

/-- Every new piece of evidence on an open record cancels the decision already signed. -/
theorem new_evidence_needs_new_decision (q makers : List Nat) (dueDays : Nat) (r : Rec)
    (h : r.captured = true) (hc : r.closed = false) :
    (step q makers dueDays r .investigate).decidedBy = none ∧
    (step q makers dueDays r .recordRootCause).decidedBy = none ∧
    (step q makers dueDays r .recordCorrectiveAction).decidedBy = none ∧
    (step q makers dueDays r .assessOtherBatches).decidedBy = none := by
  simp [step, h, hc]

/-- A decision to release is never on the record unless the failure was invalidated first (D3). -/
theorem release_decision_needs_invalidation (q makers : List Nat) (dueDays : Nat) :
    NeverBecomes (step q makers dueDays) ReleaseWithoutInvalidation := by
  intro r e good bad
  unfold ReleaseWithoutInvalidation at good bad
  cases e
  case decide who d =>
      simp only [step] at bad
      split at bad
      · next h =>
          cases d <;> simp_all [allowedDisposition]
      · exact good bad
  all_goals (simp only [step] at bad; (repeat' split at bad) <;> simp_all)

theorem decide_must (q makers : List Nat) (dueDays who : Nat) :
    DoesWhenAllowed (step q makers dueDays) (.decide who .reject) Decided (CanDecide q makers who) := by
  intro r h _
  simp [step, h.1, h.2.1, h.2.2.1, h.2.2.2, allowedDisposition, Decided]

theorem decide_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.decide 2 .reject) Decided (CanDecide [2] [1] 2) :=
  doNothing_fails_must _ _ _ { readyRec with disposition := none, decidedBy := none }
    (by simp [CanDecide, independent, EvidenceComplete, readyRec, fresh]) (by simp [Decided])

/-- The review's trace: a decision signed the day the failure is captured, before any investigation,
is refused, and the record does not close. -/
example : (run (step [2] [1] 30) fresh
    [.signal, .capture 3, .decide 2 .reject, .investigate, .recordRootCause,
     .recordCorrectiveAction, .assessOtherBatches, .close]).closed = false := by decide

/-- The person who made the batch cannot decide on it, even as a member of the quality function. -/
example : (step [1, 2] [1] 30 { fresh with signalled := true, captured := true }
    (.decide 1 .reject)).disposition = none := by decide

/-- A failing result that was not invalidated cannot be decided "release". -/
example : (step [2] [1] 30 { fresh with signalled := true, captured := true }
    (.decide 2 .release)).disposition = none := by decide

/-! ## cosmetics.out-of-specification-6: an open record holds the batch (D1) -/

def Released (r : Rec) : Prop := r.released = true

theorem release_mustNot (q makers : List Nat) (dueDays : Nat) :
    NeverWithout (step q makers dueDays) Released CanRelease := by
  intro r e notR nowR
  unfold Released at notR nowR
  cases e <;> simp only [step] at nowR <;> (repeat' split at nowR) <;> simp_all

/-- While a record is open, the batch is never released. -/
theorem open_record_blocks_release (q makers : List Nat) (dueDays : Nat) :
    NeverWithout (step q makers dueDays) Released (fun r => r.signalled = false ∨ r.closed = true) := by
  intro r e notR nowR
  have h := (release_mustNot q makers dueDays r e notR nowR).2.2
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr h.1

theorem release_must (q makers : List Nat) (dueDays : Nat) :
    DoesWhenAllowed (step q makers dueDays) .release Released CanRelease := by
  intro r h _
  simp [step, h, Released]

theorem release_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .release Released CanRelease :=
  doNothing_fails_must _ _ _
    { readyRec with closed := true, disposition := some .release, invalidated := true }
    (by decide) (by simp [Released, readyRec, fresh])

/-! ## cosmetics.out-of-specification-7: reprocessing under an approved procedure, then a full retest -/

def Reprocessed (r : Rec) : Prop := r.reprocessed = true
def ProcApproved (r : Rec) : Prop :=
  r.procApproved = true ∧ r.released = false ∧ r.rejected = false ∧ r.contaminated = false

/-- Must not: no batch is reprocessed without an approved procedure, and never contaminated material. -/
theorem reprocess_mustNot (q makers : List Nat) (dueDays : Nat) :
    NeverWithout (step q makers dueDays) Reprocessed
      (fun r => r.procApproved = true ∧ r.contaminated = false) := by
  intro r e notR nowR
  unfold Reprocessed at notR nowR
  cases e
  case retest pass =>
      simp only [step] at nowR
      split at nowR
      · cases pass <;> simp_all
      · simp_all
  all_goals (simp only [step] at nowR; (repeat' split at nowR) <;> simp_all)

/-- Every reprocessing, the first or a later one, needs its own approval: the approval is used up. -/
theorem reprocess_needs_new_approval (q makers : List Nat) (dueDays : Nat) (r : Rec) (e : Event)
    (h : (step q makers dueDays r e).reprocessCount ≠ r.reprocessCount) :
    e = .reprocess ∧ r.procApproved = true ∧ r.contaminated = false ∧
    (step q makers dueDays r e).procApproved = false := by
  cases e
  case reprocess =>
      simp only [step] at h ⊢
      split at h
      · next hc => simp_all
      · exact absurd rfl h
  case retest pass =>
      simp only [step] at h
      split at h
      · cases pass <;> simp_all
      · simp_all
  all_goals (simp only [step] at h; (repeat' split at h) <;> simp_all)

/-- Contaminated material is never reprocessed (F60). -/
theorem contaminated_never_reprocessed (q makers : List Nat) (dueDays : Nat) :
    NeverWithout (step q makers dueDays) Reprocessed (fun r => r.contaminated = false) := by
  intro r e notR nowR
  exact (reprocess_mustNot q makers dueDays r e notR nowR).2

/-- Contaminated material cannot be decided "reprocess". -/
theorem contaminated_not_decided_reprocess (q makers : List Nat) (dueDays who : Nat) (r : Rec)
    (h : r.contaminated = true) :
    step q makers dueDays r (.decide who .reprocess) = r := by
  simp [step, allowedDisposition, h]

/-- A failing retest after reprocessing is a new failure: it stays on the record and reopens the
record, which must be investigated, decided and closed again. -/
theorem failing_retest_reopens (q makers : List Nat) (dueDays : Nat) (r : Rec)
    (h1 : r.reprocessed = true) (h2 : r.retested = false) (h3 : r.rejected = false) :
    let s := step q makers dueDays r (.retest false)
    s.retestFailures = r.retestFailures + 1 ∧ s.closed = false ∧ s.disposition = none ∧
    s.investigated = false ∧ s.held = true := by
  simp [step, CanRetest, h1, h2, h3]

/-- Only the first retest after a reprocessing counts: a repeat retest changes nothing, unless the
failing retest before it was invalidated on a documented cause (which allows one repeat). -/
theorem repeat_retest_ignored (q makers : List Nat) (dueDays : Nat) (r : Rec) (pass : Bool)
    (h : r.retested = true) (h2 : r.repeatRetest = false) : step q makers dueDays r (.retest pass) = r := by
  simp [step, CanRetest, h, h2]

/-- Must not (finding F2 of 2026-12-15): a batch with a failure on record that was ever reprocessed is
never released, on any route, without a passing full retest on record. Invalidating a failed retest
does not replace it. -/
theorem reprocessed_release_needs_passing_retest (q makers : List Nat) (dueDays : Nat) :
    NeverWithout (step q makers dueDays) Released
      (fun r => r.signalled = false ∨ r.reprocessCount = 0 ∨ r.retestPassed = true) := by
  intro r e notR nowR
  obtain ⟨_, _, h⟩ := release_mustNot q makers dueDays r e notR nowR
  rcases h with h | ⟨_, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
  · exact Or.inl h
  · simp [RetestOk] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr h)

/-- A "reject" decision is final: a rejected batch stays rejected, is never reprocessed again, and is
never released. -/
theorem reject_is_final (q makers : List Nat) (dueDays : Nat) (r : Rec) (e : Event)
    (h : r.rejected = true) :
    (step q makers dueDays r e).rejected = true ∧
    (step q makers dueDays r e).reprocessCount = r.reprocessCount ∧
    (step q makers dueDays r e).released = r.released := by
  cases e
  case retest pass =>
      simp only [step]
      split
      · simp_all [CanRetest]
      · simp_all
  case release =>
      simp only [step]
      split
      · next hc => simp_all [CanRelease]
      · simp_all
  all_goals (simp only [step]; (repeat' split) <;> simp_all)

/-- Approval of the reprocessing procedure happens only after the record closed with "reprocess". -/
theorem approval_mustNot (q makers : List Nat) (dueDays : Nat) :
    NeverWithout (step q makers dueDays) (fun r => r.procApproved = true)
      (fun r => r.closed = true ∧ r.disposition = some .reprocess) := by
  intro r e notA nowA
  cases e <;> simp only [step] at nowA <;> (repeat' split at nowA) <;> simp_all

theorem reprocess_must (q makers : List Nat) (dueDays : Nat) :
    DoesWhenAllowed (step q makers dueDays) .reprocess Reprocessed ProcApproved := by
  intro r h _
  simp [step, h.1, h.2.1, h.2.2.1, h.2.2.2, Reprocessed]

theorem reprocess_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .reprocess Reprocessed ProcApproved :=
  doNothing_fails_must _ _ _ { readyRec with procApproved := true }
    (by simp [ProcApproved, readyRec, fresh]) (by simp [Reprocessed, readyRec, fresh])

/-- Reprocessed but not yet retested: no release. -/
example : (run (step [2] [1] 30) fresh
    [.signal, .capture 3, .investigate, .recordRootCause, .recordCorrectiveAction,
     .assessOtherBatches, .decide 2 .reprocess, .close, .approveReprocess 2, .reprocess,
     .release]).released = false := by decide

/-- Reprocessed and passing a full retest: released. -/
example : (run (step [2] [1] 30) fresh
    [.signal, .capture 3, .investigate, .recordRootCause, .recordCorrectiveAction,
     .assessOtherBatches, .decide 2 .reprocess, .close, .approveReprocess 2, .reprocess,
     .retest true, .release]).released = true := by decide

/-- Retesting into compliance after reprocessing is refused: a failing retest reopens the record, a
passing repeat retest changes nothing, and the batch is not released. -/
example : (run (step [2] [1] 30) fresh
    [.signal, .capture 3, .investigate, .recordRootCause, .recordCorrectiveAction,
     .assessOtherBatches, .decide 2 .reprocess, .close, .approveReprocess 2, .reprocess,
     .retest false, .retest true, .release]).released = false := by decide

/-- A second reprocessing needs a new approval after the reopened record closes again. -/
example :
    let r := run (step [2] [1] 30) fresh
      [.signal, .capture 3, .investigate, .recordRootCause, .recordCorrectiveAction,
       .assessOtherBatches, .decide 2 .reprocess, .close, .approveReprocess 2, .reprocess,
       .retest false, .reprocess]
    r.reprocessCount = 1 ∧ r.retestFailures = 1 ∧ r.closed = false := by decide

/-- The review's trace (finding F2): reprocessed, the full retest fails, the record reopens and is
investigated, the failed retest is invalidated, and "release" is decided. The decision is refused,
because the reprocessed batch has no passing full retest, and the batch is not released. -/
example : (run (step [2] [1] 30) fresh
    [.signal, .capture 3, .investigate, .recordRootCause, .recordCorrectiveAction,
     .assessOtherBatches, .decide 2 .reprocess, .close, .approveReprocess 2, .reprocess,
     .retest false, .investigate, .recordRootCause, .recordCorrectiveAction,
     .assessOtherBatches, .invalidate 2 true, .decide 2 .release, .close,
     .release]).released = false := by decide

/-- The same record, with the one repeat full retest the invalidation allows, passing: now "release"
can be decided and the batch released, with the failed retest still on the record. -/
example :
    let r := run (step [2] [1] 30) fresh
      [.signal, .capture 3, .investigate, .recordRootCause, .recordCorrectiveAction,
       .assessOtherBatches, .decide 2 .reprocess, .close, .approveReprocess 2, .reprocess,
       .retest false, .investigate, .recordRootCause, .recordCorrectiveAction,
       .assessOtherBatches, .invalidate 2 true, .retest true, .decide 2 .release, .close,
       .release]
    r.released = true ∧ r.retestFailures = 1 := by decide

/-- The invalidation allows one repeat, not two: after the repeat, a further retest changes nothing. -/
example :
    let r := run (step [2] [1] 30) fresh
      [.signal, .capture 3, .investigate, .recordRootCause, .recordCorrectiveAction,
       .assessOtherBatches, .decide 2 .reprocess, .close, .approveReprocess 2, .reprocess,
       .retest false, .investigate, .recordRootCause, .recordCorrectiveAction,
       .assessOtherBatches, .invalidate 2 true, .retest true, .retest false]
    r.retestFailures = 1 ∧ r.retestPassed = true := by decide

/-- Contaminated material is not reprocessed: the "reprocess" decision is refused. -/
example : (run (step [2] [1] 30) fresh
    [.signal, .capture 3, .investigate, .findContamination, .recordRootCause,
     .recordCorrectiveAction, .assessOtherBatches, .decide 2 .reprocess, .close,
     .approveReprocess 2, .reprocess]).reprocessed = false := by decide

/-! ## cosmetics.out-of-specification-8: a late record is escalated, for any due date -/

def LateUnescalated (r : Rec) : Prop :=
  r.captured = true ∧ r.closed = false ∧ r.escalated = false ∧ ∃ d, r.due = some d ∧ d < r.today

theorem escalate_mustNot (q makers : List Nat) (dueDays : Nat) :
    NeverBecomes (step q makers dueDays) LateUnescalated := by
  intro r e good bad
  unfold LateUnescalated at good bad
  cases e with
  | tick =>
      simp only [step] at bad
      obtain ⟨hc, hcl, he, d, hd, hlt⟩ := bad
      simp_all
  | capture o =>
      simp only [step] at bad
      split at bad
      · obtain ⟨_, _, _, d, hd, hlt⟩ := bad
        simp at hd hlt; omega
      · exact good bad
  | retest pass =>
      simp only [step] at bad
      split at bad
      · cases pass
        · obtain ⟨_, _, _, d, hd, hlt⟩ := bad
          simp at hd hlt; omega
        · simp only [if_true] at bad
          exact good bad
      · exact good bad
  | _ =>
      simp only [step] at bad
      (repeat' split at bad) <;> simp_all

def Escalated (r : Rec) : Prop := r.escalated = true

def DueNow (r : Rec) : Prop := r.captured = true ∧ r.closed = false ∧ ∃ d, r.due = some d ∧ d ≤ r.today

theorem escalate_must (q makers : List Nat) (dueDays : Nat) :
    DoesWhenAllowed (step q makers dueDays) .tick Escalated DueNow := by
  intro r h _
  obtain ⟨hc, hcl, d, hd, hle⟩ := h
  unfold Escalated
  have : d < r.today + 1 := by omega
  simp [step, hd, hc, hcl, this]

theorem escalate_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .tick Escalated DueNow :=
  doNothing_fails_must _ _ _ { readyRec with due := some 0 }
    (by simp [DueNow, readyRec, fresh]) (by simp [Escalated, readyRec, fresh])

/-! ## The whole topic at once -/

/-- One site obeys every rule of this topic at once, for ANY due date the firm picks. -/
theorem oos_topic_consistent (q makers : List Nat) (dueDays : Nat) :
    NeverBecomes (step q makers dueDays) CapturedNotHeld ∧
    NeverBecomes (step q makers dueDays) Unowned ∧
    NeverWithout (step q makers dueDays) Closed ReadyToClose ∧
    NeverBecomes (step q makers dueDays) (fun r => decidedOk q makers r = false) ∧
    NeverBecomes (step q makers dueDays) ReleaseWithoutInvalidation ∧
    NeverWithout (step q makers dueDays) Released CanRelease ∧
    NeverWithout (step q makers dueDays) Reprocessed
      (fun r => r.procApproved = true ∧ r.contaminated = false) ∧
    NeverBecomes (step q makers dueDays) LateUnescalated :=
  ⟨hold_mustNot q makers dueDays, assign_mustNot q makers dueDays, close_mustNot q makers dueDays,
   decide_mustNot q makers dueDays, release_decision_needs_invalidation q makers dueDays,
   release_mustNot q makers dueDays, reprocess_mustNot q makers dueDays,
   escalate_mustNot q makers dueDays⟩

/-- Rejection end to end: seen, held, investigated, decided by an independent member, closed, rejected;
never released. -/
example :
    let r := run (step [2] [1] 30) fresh
      [.signal, .capture 3, .investigate, .recordRootCause, .recordCorrectiveAction,
       .assessOtherBatches, .decide 2 .reject, .close, .reject, .release]
    r.rejected = true ∧ r.released = false ∧ r.held = true := by decide

end GmpRules.Cosmetics.OutOfSpecification
