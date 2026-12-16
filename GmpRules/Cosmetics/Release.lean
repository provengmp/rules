import GmpRules.Core

/-!
# Cosmetics topic baseline: finished product, release, storage and shipping

FDA has written no cosmetics GMP rule yet, so this is ProvenGMP's baseline (labels `expected` and
`practice`, D11). It carries over the strict readings of the drug and supplement release rules
(211.142, 211.165, 211.192, 111.123, 111.127, 111.453) in cosmetics words. There is no "quality
control unit" here: the firm designates a **quality function** (`q`, a list of people), the person or
group who approves or rejects finished batches. A batch also carries the people who made or
supervised it (`makers`).

The baseline proved here:

* a finished batch leaves quarantine only when it meets its finished-product specification, its batch
  record has been reviewed, nothing on it is under investigation, and no failing result stands;
* only an independent member of the quality function (not someone who made or supervised the batch)
  releases or rejects it (ProvenGMP baseline, adapted);
* any open investigation blocks release and shipping (D1, adapted);
* nothing ships until it is released, and it ships only with a distribution record (D2, adapted);
* a failing result stands until an independent member invalidates it on a documented cause, one result
  at a time (D3, adapted); a failing result on a released batch sends it back to quarantine, and no
  batch ships while a failing result on it stands;
* no batch ships unless the product's safety substantiation (the product and each ingredient) is
  confirmed in writing with its records on file (21 U.S.C. 364d(a), the ProvenGMP baseline); a formula
  or ingredient change, or new safety information, reopens it;
* a batch that failed goes forward only one other way: reprocessing, approved batch by batch by an
  independent member once nothing on it is open. Reprocessing never erases a failure: the earlier
  failures stay on the record, and the batch is judged on new results. A failing result after
  reprocessing is a new failure, and a second reprocessing needs a new approval;
* a rejection is final: a rejected batch never leaves the rejected state here (its only ways out are
  in the waste topic: destruction or return to the supplier).
-/

namespace GmpRules.Cosmetics.Release
open GmpRules

/-- Where a finished batch is. -/
inductive Status where
  | quarantine
  | released
  | rejected
  | shipped
  deriving Repr, DecidableEq

/-- One finished cosmetic batch. -/
structure Batch where
  status             : Status
  specMet            : Bool    -- the latest result meets the finished-product specification
  recordReviewed     : Bool    -- the batch record was reviewed by an independent member
  openInvestigations : Nat     -- deviations, failing results, complaints ... still open
  standingFailures   : Nat     -- failing results not invalidated
  decidedBy          : Option Nat
  distributionRecord : Bool    -- the shipment is recorded (lot, consignee, date, quantity)
  safetySubstantiated : Bool   -- the product's and each ingredient's safety substantiation is
                               -- confirmed in writing, with its records on file (364d(a))
  failuresBeforeReprocess : Nat -- failing results from before a reprocessing; they stay on the record
  reprocessCount     : Nat     -- how many times the batch was reprocessed, each on its own approval
  deriving Repr, DecidableEq

inductive Event where
  | testResult (pass : Bool)
  | reviewRecord (who : Nat)
  | openInvestigation
  | closeInvestigation (writtenAndComplete : Bool)
  | invalidate (who : Nat) (documentedCause : Bool)
  | release (who : Nat)
  | reject (who : Nat)
  | ship (withRecord : Bool)
  | confirmSubstantiation (signedInWriting : Bool)  -- the qualified safety assessor signs it
  | reopenSubstantiation   -- a formula or ingredient change, new safety data, a serious adverse event
  | reprocess (who : Nat) (approvedProcedure : Bool)
  deriving Repr, DecidableEq

/-- An independent decider: a member of the quality function who did not make or supervise the batch. -/
def independent (q makers : List Nat) (who : Nat) : Bool := q.contains who && !makers.contains who

/-- Everything that must be true before release. -/
def Ready (b : Batch) : Prop :=
  b.status = .quarantine ∧ b.specMet = true ∧ b.recordReviewed = true ∧
  b.openInvestigations = 0 ∧ b.standingFailures = 0

instance (b : Batch) : Decidable (Ready b) := by unfold Ready; infer_instance

/-- Everything that must be true before a reprocessing: the batch is held in quarantine with a failure
on it, nothing on it is still open (its failure record closed, with the decision "reprocess", in
cosmetics.out-of-specification), and the written procedure is approved for this batch. -/
def MayReprocess (b : Batch) : Prop :=
  b.status = .quarantine ∧ b.openInvestigations = 0 ∧ b.standingFailures > 0

instance (b : Batch) : Decidable (MayReprocess b) := by unfold MayReprocess; infer_instance

/-- The reference site: one way of running release and shipping that obeys every rule of this topic. -/
def step (q makers : List Nat) (b : Batch) : Event → Batch
  | .testResult pass =>
      { b with specMet := pass,
               standingFailures := if pass then b.standingFailures else b.standingFailures + 1,
               openInvestigations := if pass then b.openInvestigations else b.openInvestigations + 1,
               -- a failing result on a released batch sends it back to quarantine
               status := if pass then b.status
                         else if b.status = .released then .quarantine else b.status }
  | .reviewRecord who =>
      if independent q makers who = true then { b with recordReviewed := true } else b
  | .openInvestigation => { b with openInvestigations := b.openInvestigations + 1 }
  | .closeInvestigation complete =>
      if complete = true ∧ b.openInvestigations > 0
      then { b with openInvestigations := b.openInvestigations - 1 } else b
  | .invalidate who cause =>
      if independent q makers who = true ∧ cause = true ∧ b.standingFailures > 0
      then { b with standingFailures := b.standingFailures - 1 } else b
  | .release who =>
      if independent q makers who = true ∧ Ready b
      then { b with status := .released, decidedBy := some who } else b
  | .reject who =>
      if independent q makers who = true ∧ (b.status = .quarantine ∨ b.status = .released)
      then { b with status := .rejected, decidedBy := some who } else b
  | .ship rec =>
      if b.status = .released ∧ b.openInvestigations = 0 ∧ b.standingFailures = 0 ∧
         b.safetySubstantiated = true ∧ rec = true
      then { b with status := .shipped, distributionRecord := true } else b
  | .confirmSubstantiation signed =>
      if signed = true then { b with safetySubstantiated := true } else b
  | .reopenSubstantiation => { b with safetySubstantiated := false }
  | .reprocess who approved =>
      if independent q makers who = true ∧ approved = true ∧ MayReprocess b
      then { b with specMet := false, recordReviewed := false,
                    failuresBeforeReprocess := b.failuresBeforeReprocess + b.standingFailures,
                    standingFailures := 0, reprocessCount := b.reprocessCount + 1 }
      else b

/-- A batch just made. -/
def fresh : Batch :=
  { status := .quarantine, specMet := false, recordReviewed := false, openInvestigations := 0,
    standingFailures := 0, decidedBy := none, distributionRecord := false,
    safetySubstantiated := false, failuresBeforeReprocess := 0, reprocessCount := 0 }

def Released (b : Batch) : Prop := b.status = .released ∨ b.status = .shipped
def Shipped (b : Batch) : Prop := b.status = .shipped
def Rejected (b : Batch) : Prop := b.status = .rejected

/-! ## cosmetics.release-1: release only when ready, by an independent member -/

/-- Must not: no batch is released unless it was ready. -/
theorem release_mustNot (q makers : List Nat) : NeverWithout (step q makers) Released Ready := by
  intro b e notR nowR
  unfold Released at notR nowR
  cases e
  case release who =>
      simp only [step] at nowR
      split at nowR
      · next h => exact h.2
      · exact absurd nowR notR
  case ship r =>
      simp only [step] at nowR
      split at nowR
      · next h => exact absurd (Or.inl h.1) notR
      · exact absurd nowR notR
  case testResult pass =>
      simp only [step] at nowR
      cases pass <;> simp at nowR
      · split at nowR <;> simp_all
      · exact absurd nowR notR
  all_goals (simp only [step] at nowR; (try split at nowR) <;> simp_all)

/-- Must: an independent member's release releases a ready batch. -/
theorem release_must (q makers : List Nat) (who : Nat) :
    DoesWhenAllowed (step q makers) (.release who) Released
      (fun b => Ready b ∧ independent q makers who = true) := by
  intro b h _
  simp [step, h.1, h.2, Released]

/-- A site that never releases anything fails the must. -/
theorem release_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.release 2) Released
      (fun b => Ready b ∧ independent [2] [1] 2 = true) :=
  doNothing_fails_must _ _ _ { fresh with specMet := true, recordReviewed := true }
    (by decide) (by simp [Released, fresh])

/-! ## cosmetics.release-2: any open investigation blocks release (D1) -/

theorem openInvestigation_mustNot (q makers : List Nat) :
    NeverWithout (step q makers) Released (fun b => b.openInvestigations = 0) := by
  intro b e notR nowR
  exact (release_mustNot q makers b e notR nowR).2.2.2.1

def NoneOpen (b : Batch) : Prop := b.openInvestigations = 0

/-- Must: an open investigation closes with a complete written record. -/
theorem closeInvestigation_must (q makers : List Nat) :
    DoesWhenAllowed (step q makers) (.closeInvestigation true) NoneOpen
      (fun b => b.openInvestigations = 1) := by
  intro b h _
  simp [step, h, NoneOpen]

theorem closeInvestigation_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.closeInvestigation true) NoneOpen
      (fun b => b.openInvestigations = 1) :=
  doNothing_fails_must _ _ _ { fresh with openInvestigations := 1 } rfl (by simp [NoneOpen])

/-- A record that is not complete closes nothing. -/
theorem incomplete_record_closes_nothing (q makers : List Nat) (b : Batch) :
    step q makers b (.closeInvestigation false) = b := by
  simp [step]

/-! ## cosmetics.release-3 and -9: nothing ships before release, while something is open, while a
failing result stands, or without confirmed safety substantiation (D2, D1, D3, D13) -/

/-- Everything that must be true before a batch ships. -/
def ReadyToShip (b : Batch) : Prop :=
  b.status = .released ∧ b.openInvestigations = 0 ∧ b.standingFailures = 0 ∧
  b.safetySubstantiated = true

theorem ship_mustNot (q makers : List Nat) : NeverWithout (step q makers) Shipped ReadyToShip := by
  intro b e notS nowS
  unfold Shipped at notS nowS
  cases e
  case ship r =>
      simp only [step] at nowS
      split at nowS
      · next h => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      · exact absurd nowS notS
  case testResult pass =>
      simp only [step] at nowS
      cases pass <;> simp at nowS
      · split at nowS <;> simp_all
      · exact absurd nowS notS
  all_goals (simp only [step] at nowS; (try split at nowS) <;> simp_all)

theorem ship_must (q makers : List Nat) :
    DoesWhenAllowed (step q makers) (.ship true) Shipped ReadyToShip := by
  intro b h _
  simp [step, h.1, h.2.1, h.2.2.1, h.2.2.2, Shipped]

theorem ship_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.ship true) Shipped ReadyToShip :=
  doNothing_fails_must _ _ _ { fresh with status := .released, safetySubstantiated := true }
    (by simp [ReadyToShip, fresh]) (by simp [Shipped])

/-- No batch ships while a failing result on it stands (D3). -/
theorem standing_failure_blocks_shipping (q makers : List Nat) :
    NeverWithout (step q makers) Shipped (fun b => b.standingFailures = 0) := by
  intro b e notS nowS
  exact (ship_mustNot q makers b e notS nowS).2.2.1

/-- A failing result on a released batch sends it back to quarantine: it must be released again. -/
theorem failure_after_release_returns_to_quarantine (q makers : List Nat) (b : Batch)
    (h : b.status = .released) : (step q makers b (.testResult false)).status = .quarantine := by
  simp [step, h]

/-- A released batch that then fails a test does not ship, even after the investigation is closed:
the failing result still stands, and the batch is back in quarantine. -/
example : (run (step [2] [1]) fresh
    [.confirmSubstantiation true, .testResult true, .reviewRecord 2, .release 2, .testResult false,
     .closeInvestigation true, .ship true]).status = .quarantine := by
  decide

/-- Must not (D13): no batch ships unless the product's safety substantiation is confirmed in writing. -/
theorem substantiation_mustNot (q makers : List Nat) :
    NeverWithout (step q makers) Shipped (fun b => b.safetySubstantiated = true) := by
  intro b e notS nowS
  exact (ship_mustNot q makers b e notS nowS).2.2.2

/-- An unsigned confirmation confirms nothing. -/
theorem unsigned_substantiation_confirms_nothing (q makers : List Nat) (b : Batch) :
    step q makers b (.confirmSubstantiation false) = b := by
  simp [step]

/-- A reopened substantiation (after a formula or ingredient change, or new safety information) stops
shipping until it is confirmed again. -/
theorem reopened_substantiation_blocks_shipping (q makers : List Nat) (b : Batch) :
    (step q makers (step q makers b .reopenSubstantiation) (.ship true)).status ≠ .shipped ∨
    b.status = .shipped := by
  by_cases hs : b.status = .shipped
  · exact Or.inr hs
  · left; simp [step, hs]

/-- A released batch with no confirmed substantiation does not ship, even with nothing open. -/
example : (run (step [2] [1]) fresh
    [.testResult true, .reviewRecord 2, .release 2, .ship true]).status = .released := by
  decide

/-! ## cosmetics.release-4: a failing result stands (D3) -/

theorem failure_mustNot (q makers : List Nat) :
    NeverWithout (step q makers) Released (fun b => b.standingFailures = 0) := by
  intro b e notR nowR
  exact (release_mustNot q makers b e notR nowR).2.2.2.2

def NoFailureStands (b : Batch) : Prop := b.standingFailures = 0

theorem invalidate_must (q makers : List Nat) (who : Nat) :
    DoesWhenAllowed (step q makers) (.invalidate who true) NoFailureStands
      (fun b => b.standingFailures = 1 ∧ independent q makers who = true) := by
  intro b h _
  simp [step, h.1, h.2, NoFailureStands]

theorem invalidate_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.invalidate 2 true) NoFailureStands
      (fun b => b.standingFailures = 1 ∧ independent [2] [1] 2 = true) :=
  doNothing_fails_must _ _ _ { fresh with standingFailures := 1 } (by decide) (by simp [NoFailureStands])

/-- A passing retest never clears a standing failure. -/
theorem passing_retest_keeps_failure (q makers : List Nat) (b : Batch) :
    (step q makers b (.testResult true)).standingFailures = b.standingFailures := by
  simp [step]

/-- Testing into compliance is refused: fail, pass, investigation closed, and still no release. -/
example : (run (step [2] [1]) fresh
    [.testResult false, .testResult true, .reviewRecord 2, .closeInvestigation true,
     .release 2]).status = .quarantine := by
  decide

/-! ## Reprocessing (cosmetics.release-4 with cosmetics.out-of-specification-7 and production-19) -/

def Reprocessed (n : Nat) (b : Batch) : Prop := b.reprocessCount = n + 1

/-- Must not: every reprocessing needs its own approval, by an independent member, of a written
procedure for this batch, with the batch in quarantine and nothing on it still open. -/
theorem reprocess_mustNot (q makers : List Nat) (b : Batch) (e : Event)
    (h : (step q makers b e).reprocessCount ≠ b.reprocessCount) :
    ∃ who, e = .reprocess who true ∧ independent q makers who = true ∧ MayReprocess b := by
  cases e
  case reprocess who ok =>
      simp only [step] at h
      split at h
      · next hc => exact ⟨who, by rw [hc.2.1], hc.1, hc.2.2⟩
      · exact absurd rfl h
  all_goals (simp only [step] at h; (try split at h) <;> simp_all)

/-- Must: an approved reprocessing of a failed batch with nothing open on it takes place. -/
theorem reprocess_must (q makers : List Nat) (who n : Nat) :
    DoesWhenAllowed (step q makers) (.reprocess who true) (Reprocessed n)
      (fun b => MayReprocess b ∧ independent q makers who = true ∧ b.reprocessCount = n) := by
  intro b h _
  simp [step, h.1, h.2.1, h.2.2, Reprocessed]

theorem reprocess_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.reprocess 2 true) (Reprocessed 0)
      (fun b => MayReprocess b ∧ independent [2] [1] 2 = true ∧ b.reprocessCount = 0) :=
  doNothing_fails_must _ _ _ { fresh with standingFailures := 1 } (by decide)
    (by simp [Reprocessed, fresh])

/-- Reprocessing never erases a failure: the failures before and after it add up to the same number. -/
theorem reprocess_keeps_failures (q makers : List Nat) (b : Batch) (who : Nat) (ok : Bool) :
    (step q makers b (.reprocess who ok)).failuresBeforeReprocess +
      (step q makers b (.reprocess who ok)).standingFailures =
    b.failuresBeforeReprocess + b.standingFailures := by
  simp only [step]
  split <;> simp <;> omega

/-- A rejection is final: a rejected batch stays rejected, whatever happens next. -/
theorem reject_is_final (q makers : List Nat) (b : Batch) (e : Event) (h : b.status = .rejected) :
    (step q makers b e).status = .rejected := by
  cases e <;> simp only [step] <;> (try split) <;> simp_all [Ready]

/-- The reprocessing path end to end: failed, investigation closed, reprocessed on an independent
approval, passing new result, record reviewed, released, shipped; the old failure stays on record. -/
example :
    let b := run (step [2] [1]) fresh
      [.confirmSubstantiation true, .testResult false, .closeInvestigation true, .reprocess 2 true,
       .testResult true, .reviewRecord 2, .release 2, .ship true]
    b.status = .shipped ∧ b.failuresBeforeReprocess = 1 := by
  decide

/-- A failing result after reprocessing is a new failure: retesting into compliance is refused, and
a second reprocessing waits until the new investigation is closed. -/
example : (run (step [2] [1]) fresh
    [.testResult false, .closeInvestigation true, .reprocess 2 true, .testResult false,
     .testResult true, .reprocess 2 true, .reviewRecord 2, .release 2]).status = .quarantine := by
  decide

/-- A rejected batch is never reprocessed or released here. -/
example : (run (step [2] [1]) fresh
    [.testResult false, .reject 2, .closeInvestigation true, .reprocess 2 true, .testResult true,
     .reviewRecord 2, .release 2]).status = .rejected := by
  decide

/-! ## cosmetics.release-5: independence (D8) -/

/-- The decision on record was made by someone who is independent. -/
def decidedOk (q makers : List Nat) (b : Batch) : Bool :=
  match b.decidedBy with
  | none => true
  | some w => independent q makers w

/-- Must not: no release or rejection is ever made by someone who made or supervised the batch, or by
someone outside the quality function. -/
theorem independence_mustNot (q makers : List Nat) :
    NeverBecomes (step q makers) (fun b => decidedOk q makers b = false) := by
  intro b e good bad
  cases e <;> simp only [step] at bad <;> (try split at bad) <;> simp_all [decidedOk]

/-- Must: an independent member can reject a batch in quarantine. -/
theorem reject_must (q makers : List Nat) (who : Nat) :
    DoesWhenAllowed (step q makers) (.reject who) Rejected
      (fun b => b.status = .quarantine ∧ independent q makers who = true) := by
  intro b h _
  simp [step, h.1, h.2, Rejected]

theorem reject_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.reject 2) Rejected
      (fun b => b.status = .quarantine ∧ independent [2] [1] 2 = true) :=
  doNothing_fails_must _ _ _ fresh (by decide) (by simp [Rejected, fresh])

/-- The person who made the batch cannot release it, even as a member of the quality function. -/
example : (run (step [1, 2] [1]) fresh
    [.testResult true, .reviewRecord 2, .release 1]).status = .quarantine := by
  decide

/-! ## cosmetics.release-8: every shipment is recorded -/

def ShippedNoRecord (b : Batch) : Prop := b.status = .shipped ∧ b.distributionRecord = false

theorem record_mustNot (q makers : List Nat) : NeverBecomes (step q makers) ShippedNoRecord := by
  intro b e good bad
  unfold ShippedNoRecord at good bad
  cases e
  case testResult pass =>
      simp only [step] at bad
      cases pass <;> simp at bad
      · split at bad <;> simp_all
      · exact good bad
  all_goals (simp only [step] at bad; (try split at bad) <;> simp_all)

/-- Everything at once: one site obeys every rule of this topic. -/
theorem release_topic_consistent (q makers : List Nat) :
    NeverWithout (step q makers) Released Ready ∧
    NeverWithout (step q makers) Shipped ReadyToShip ∧
    NeverBecomes (step q makers) (fun b => decidedOk q makers b = false) ∧
    NeverBecomes (step q makers) ShippedNoRecord :=
  ⟨release_mustNot q makers, ship_mustNot q makers, independence_mustNot q makers, record_mustNot q makers⟩

end GmpRules.Cosmetics.Release
