import GmpRules.Core
import GmpRules.Part111.SubpartE

/-!
# 21 CFR Part 111, Subpart F: requirements for quality control

What quality control personnel do in a supplement firm. Most sections here are lists of things that only
they may approve. The center is 111.123(b): four things that no approval can overcome, so a batch with
any one of them is never released.

`Role.qualityControlUnit` stands here for the quality control personnel of Part 111.
-/

namespace GmpRules.Part111.SubpartF
open GmpRules
open GmpRules.Part111.SubpartE (TestResult resultsMeetSpec noStandingFailure Lab)

/-! ## 111.105, 111.120, 111.127, 111.130, 111.135: things only quality control may approve -/

/-- One thing that needs a decision by quality control personnel: a process, a specification, a deviation,
a lot of components, a repackaging, a salvage, or a decision about a complaint. -/
structure QcItem where
  reviewed          : Bool          -- its records, results, or reasons were reviewed
  conforms          : Bool          -- the review found that it meets what applies to it
  approvedBy        : Option Role
  approverMadeIt    : Bool          -- the approver performed or supervised the work (D8)
  investigationOpen : Bool          -- an investigation or material review on it is still open (D1)
  deriving Repr, DecidableEq

def QcItem.ok (q : QcItem) : Bool :=
  q.reviewed && q.conforms && decide (q.approvedBy = some .qualityControlUnit) && !q.approverMadeIt &&
  !q.investigationOpen

/-- Must not: none of these is ever used or put into effect without the review and the approval of
quality control personnel, by someone who did not perform or supervise the work (D8), and never while
an investigation on it is open (D1). -/
theorem qcItem_mustNot :
    NeverWithout (gatedStep QcItem.ok) Gated.Done (Gated.Complete QcItem.ok) := gated_mustNot _
theorem qcItem_must :
    DoesWhenAllowed (gatedStep QcItem.ok) () Gated.Done (Gated.Complete QcItem.ok) := gated_must _
theorem qcItem_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete QcItem.ok) :=
  gated_doNothingFails _ ⟨true, true, some .qualityControlUnit, false, false⟩ (by decide)

/-- Approval by production does not count, however good the review was. -/
theorem production_approval_fails : QcItem.ok ⟨true, true, some .production, false, false⟩ = false := by
  decide
/-- An approval without a review does not count either. -/
theorem unreviewed_approval_fails :
    QcItem.ok ⟨false, true, some .qualityControlUnit, false, false⟩ = false := by decide
/-- D8: a quality control person who performed or supervised the work cannot approve it. -/
theorem self_approval_fails :
    QcItem.ok ⟨true, true, some .qualityControlUnit, true, false⟩ = false := by decide
/-- D1: while any investigation on the item is open, it is not approved or released. -/
theorem open_investigation_blocks (q : QcItem) (h : q.investigationOpen = true) : q.ok = false := by
  simp [QcItem.ok, h]

/-! ## 111.110: laboratory operations -/

structure LabOversight where
  processesApproved : Bool   -- (a)
  testsConducted    : Bool   -- (b) all the tests 111.75 requires
  resultsApproved   : Bool   -- (c) reviewed and approved
  lab               : Lab    -- the lab that did them; an outside lab only with D7's three safeguards
  deriving Repr, DecidableEq

def LabOversight.ok (l : LabOversight) : Bool :=
  l.processesApproved && l.testsConducted && l.resultsApproved && l.lab.counts

/-- D7: results from an outside lab with no written quality agreement are never used. -/
theorem outside_lab_without_agreement_fails :
    LabOversight.ok ⟨true, true, true, ⟨false, true, false, true⟩⟩ = false := rfl

theorem r111_110_mustNot :
    NeverWithout (gatedStep LabOversight.ok) Gated.Done (Gated.Complete LabOversight.ok) := gated_mustNot _
theorem r111_110_must :
    DoesWhenAllowed (gatedStep LabOversight.ok) () Gated.Done (Gated.Complete LabOversight.ok) := gated_must _
theorem r111_110_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LabOversight.ok) :=
  gated_doNothingFails _ ⟨true, true, true, ⟨true, true, true, true⟩⟩ rfl

/-! ## 111.113: material review -/

/-- The five events that call for a material review, 111.113(a)(1) to (5). -/
inductive Trigger where
  | specificationNotMet | batchDeviation | unanticipatedOccurrence | calibrationProblem | returned
  deriving Repr, DecidableEq

/-- A component or supplement, and the review that an event may have made necessary. -/
structure ReviewCase where
  trigger    : Option Trigger
  reviewedBy : Option Role
  decided    : Bool          -- a disposition decision was made (111.113(a))
  documented : Bool          -- written down at the time, by the person who did it
  deriving Repr, DecidableEq

/-- With no event, nothing is needed. With one, quality control personnel do the material review AND
make a disposition decision, documented at the time. -/
def ReviewCase.ok (c : ReviewCase) : Bool :=
  c.trigger.isNone || (decide (c.reviewedBy = some .qualityControlUnit) && c.decided && c.documented)

/-- A review with no disposition decision does not let the material move on. -/
theorem review_without_decision_fails (t : Trigger) :
    ReviewCase.ok ⟨some t, some .qualityControlUnit, false, true⟩ = false := by simp [ReviewCase.ok]

/-- 111.113(a), (c) must not: material never moves on after one of the five events without a
documented review by quality control personnel. -/
theorem r111_113_mustNot :
    NeverWithout (gatedStep ReviewCase.ok) Gated.Done (Gated.Complete ReviewCase.ok) := gated_mustNot _
theorem r111_113_must :
    DoesWhenAllowed (gatedStep ReviewCase.ok) () Gated.Done (Gated.Complete ReviewCase.ok) := gated_must _
theorem r111_113_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReviewCase.ok) :=
  gated_doNothingFails _ ⟨some .returned, some .qualityControlUnit, true, true⟩ (by decide)

/-- Each of the five events, with no review, stops the material. -/
theorem every_trigger_stops (t : Trigger) (x d : Bool) : ReviewCase.ok ⟨some t, none, x, d⟩ = false := by
  simp [ReviewCase.ok]

/-! ## 111.117: equipment, instruments, and controls -/

structure EquipmentOversight where
  calibrationApproved   : Bool   -- (a)
  calibrationReviewed   : Bool   -- (b) the periodic review is not overdue
  checksReviewed        : Bool   -- (c) the same, for automated, mechanical, or electronic equipment
  controlsApproved      : Bool   -- (d)
  deriving Repr, DecidableEq

def EquipmentOversight.ok (e : EquipmentOversight) : Bool :=
  e.calibrationApproved && e.calibrationReviewed && e.checksReviewed && e.controlsApproved

theorem r111_117_mustNot :
    NeverWithout (gatedStep EquipmentOversight.ok) Gated.Done (Gated.Complete EquipmentOversight.ok) :=
  gated_mustNot _
theorem r111_117_must :
    DoesWhenAllowed (gatedStep EquipmentOversight.ok) () Gated.Done (Gated.Complete EquipmentOversight.ok) :=
  gated_must _
theorem r111_117_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete EquipmentOversight.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-! ## 111.123: release of a batch -/

structure Batch where
  recordsApproved    : Bool   -- (a)(1), (2) master and batch records reviewed and approved
  monitoringReviewed : Bool   -- (a)(3), (6) monitoring reviewed, in-process specifications met
  reviewsClosed      : Bool   -- (a)(4) no material review, OOS or other investigation is still open (D1)
  reprocessDecided   : Bool   -- (a)(5) any reprocessing was approved or rejected by quality control
  identityMet        : Bool   -- (b)(1) every component in it meets its identity specification
  mustTest           : Bool   -- 111.75(c): every batch is tested, or the sampling plan selected this one
  samplingPlanOk     : Bool   -- 111.75(c): a sound statistical sampling plan, with its basis approved
                              -- by quality control personnel, covers this product
  productResults     : List TestResult   -- (a)(7), (b)(2) every product result, kept (D3)
  soundConditions    : Bool   -- (b)(3) made, packaged, labeled, and held so as to prevent adulteration
  fromSupplier       : Bool   -- received for packaging or labeling
  supplierAssured    : Bool   -- (b)(4) adequately identified and consistent with the purchase order
  released           : Bool
  deriving Repr, DecidableEq

/-- (b)(2): the product specifications count as met through one of the two routes of 111.75(c)
(D9). A batch that must be tested (every batch is, or the plan selected it) needs a passing record
of its own (D3). A batch outside the sampled subset goes forward on the sound statistical sampling
plan with no result of its own, but any result it does have still counts: a failure on its record
stands until quality control personnel invalidate it on a documented cause (D3). -/
def Batch.productSpecsMet (b : Batch) : Bool :=
  if b.mustTest then resultsMeetSpec b.productResults
  else b.samplingPlanOk && noStandingFailure b.productResults

def Batch.ok (b : Batch) : Bool :=
  b.recordsApproved && b.monitoringReviewed && b.reviewsClosed && b.reprocessDecided && b.identityMet &&
  b.productSpecsMet && b.soundConditions && (!b.fromSupplier || b.supplierAssured)

/-- Someone asks for the batch to be released. Only quality control personnel can do it, and only
someone who did not perform or supervise the batch's production (D8). -/
structure ReleaseRequest where
  who    : Role
  madeIt : Bool   -- the person performed or supervised this batch's production
  deriving Repr

def releaseStep (b : Batch) (r : ReleaseRequest) : Batch :=
  if r.who = .qualityControlUnit ∧ r.madeIt = false ∧ b.ok = true then { b with released := true } else b

def Released (b : Batch) : Prop := b.released = true
def Releasable (b : Batch) : Prop := b.ok = true

/-- 111.123 must not: no batch is ever released unless everything in (a) was done and none of the four
bars in (b) applies. -/
theorem r111_123_mustNot : NeverWithout releaseStep Released Releasable := by
  intro b r notReleased nowReleased
  unfold Released at notReleased nowReleased
  simp only [releaseStep] at nowReleased
  split at nowReleased
  · next h => exact h.2.2
  · exact absurd nowReleased notReleased

theorem r111_123_must : DoesWhenAllowed releaseStep ⟨.qualityControlUnit, false⟩ Released Releasable := by
  intro b h _
  unfold Releasable at h
  simp [releaseStep, h, Released]

theorem r111_123_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := ReleaseRequest)) ⟨.qualityControlUnit, false⟩ Released Releasable :=
  doNothing_fails_must _ _ _
    ⟨true, true, true, true, true, true, false, [⟨true, none, false⟩], true, false, false, false⟩
    (by unfold Releasable; decide) (by simp [Released])

/-- D9 and 111.75(c): a batch the sound statistical sampling plan did not select can be released
with no product result of its own. -/
theorem unsampled_batch_releasable :
    Releasable ⟨true, true, true, true, true, false, true, [], true, false, false, false⟩ := by
  unfold Releasable; decide
/-- But not without a sound plan behind it. -/
theorem unsampled_batch_needs_plan :
    ¬ Releasable ⟨true, true, true, true, true, false, false, [], true, false, false, false⟩ := by
  unfold Releasable; decide
/-- A batch the plan selected needs a passing product result of its own. -/
theorem sampled_batch_needs_own_result :
    ¬ Releasable ⟨true, true, true, true, true, true, true, [], true, false, false, false⟩ := by
  unfold Releasable; decide

/-- A request from anyone else changes nothing. -/
theorem only_qc_releases (b : Batch) (r : ReleaseRequest) (h : r.who ≠ .qualityControlUnit) :
    releaseStep b r = b := by simp [releaseStep, h]
/-- D8: a quality control person who made or supervised the batch cannot release it. -/
theorem no_self_release (b : Batch) (who : Role) : releaseStep b ⟨who, true⟩ = b := by
  simp [releaseStep]
/-- One component with the wrong identity bars the batch, whoever asks and however good the rest is. -/
theorem wrong_identity_bars_batch (b : Batch) (r : ReleaseRequest) (h : b.identityMet = false) :
    releaseStep b r = b := by simp [releaseStep, Batch.ok, h]
/-- So does one product specification that is not met. -/
theorem failed_spec_bars_batch (b : Batch) (r : ReleaseRequest) (h : b.productSpecsMet = false) :
    releaseStep b r = b := by simp [releaseStep, Batch.ok, h]
/-- D3: a failing product result that quality control personnel did not invalidate on a documented
cause bars the batch, whatever passing retests are also on the record, and whether or not the
batch was one the sampling plan selected. -/
theorem failing_result_bars_batch (b : Batch) (r : ReleaseRequest) (before after : List TestResult)
    (t : TestResult) (hb : b.productResults = before ++ t :: after) (hf : t.passed = false)
    (hs : t.invalidated = false) : releaseStep b r = b := by
  apply failed_spec_bars_batch
  have h1 := GmpRules.Part111.SubpartE.failing_result_stands before after t hf hs
  have h2 := GmpRules.Part111.SubpartE.failing_result_stands_untested before after t hf hs
  rw [← hb] at h1 h2
  unfold Batch.productSpecsMet
  cases b.mustTest <;> simp [h1, h2]
/-- And a material review or other investigation that is still open (D1). -/
theorem open_review_bars_batch (b : Batch) (r : ReleaseRequest) (h : b.reviewsClosed = false) :
    releaseStep b r = b := by simp [releaseStep, Batch.ok, h]
/-- And reprocessing that nobody in quality control approved or rejected (111.123(a)(5)). -/
theorem undecided_reprocessing_bars_batch (b : Batch) (r : ReleaseRequest) (h : b.reprocessDecided = false) :
    releaseStep b r = b := by simp [releaseStep, Batch.ok, h]

/-! ## 111.140: what the records show -/

/-- The entry for one review, approval, or rejection, 111.140(b)(2). -/
structure QcEntry where
  atTheTime : Bool
  date      : Bool
  signature : Bool
  deriving Repr, DecidableEq

def QcEntry.ok (e : QcEntry) : Bool := e.atTheTime && e.date && e.signature

theorem r111_140_b2_mustNot :
    NeverWithout (gatedStep QcEntry.ok) Gated.Done (Gated.Complete QcEntry.ok) := gated_mustNot _
theorem r111_140_b2_must :
    DoesWhenAllowed (gatedStep QcEntry.ok) () Gated.Done (Gated.Complete QcEntry.ok) := gated_must _
theorem r111_140_b2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete QcEntry.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- The file of one material review, 111.140(b)(3)(i) to (vii). -/
structure ReviewFile where
  inBatchRecord    : Bool
  whatHappened     : Bool   -- (i)
  investigation    : Bool   -- (ii) into the cause
  evaluation       : Bool   -- (iii) what it did or could do to quality
  correctPrevent   : Bool   -- (iv)
  whatWasDone      : Bool   -- (v) with the material
  wasCorrected     : Bool   -- rejected material was reprocessed, treated, or adjusted
  scientificReason : Bool   -- (vi)
  signatures       : Bool   -- (vii) the reviewer and each qualified person who gave information
  deriving Repr, DecidableEq

def ReviewFile.ok (f : ReviewFile) : Bool :=
  f.inBatchRecord && f.whatHappened && f.investigation && f.evaluation && f.correctPrevent &&
  f.whatWasDone && (!f.wasCorrected || f.scientificReason) && f.signatures

theorem r111_140_b3_mustNot :
    NeverWithout (gatedStep ReviewFile.ok) Gated.Done (Gated.Complete ReviewFile.ok) := gated_mustNot _
theorem r111_140_b3_must :
    DoesWhenAllowed (gatedStep ReviewFile.ok) () Gated.Done (Gated.Complete ReviewFile.ok) := gated_must _
theorem r111_140_b3_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReviewFile.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, false, false, true⟩ rfl

end GmpRules.Part111.SubpartF
