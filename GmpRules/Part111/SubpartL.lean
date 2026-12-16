import GmpRules.Core

/-!
# 21 CFR Part 111, Subparts L and M: packaging, labeling, holding, and distributing

Every label is counted (D0), except where the regulation itself waives the count: cut or rolled labels
whose every label is examined for correctness by appropriate electronic or electromechanical equipment
during or after finishing (111.410(b)). That waiver is the regulation's own, so it is part of the rule,
with no change control (ProvenGMP baseline).
-/

namespace GmpRules.Part111.SubpartL
open GmpRules

/-! ## 111.410: packaging and labels for one batch -/

structure LabelRun where
  packagingMeetsSpecs : Bool   -- (a)
  issuanceControlled  : Bool   -- (b)
  issued              : Nat    -- (b) labels issued
  accountedFor        : Nat    -- (b) labels used, returned, or destroyed, and explained differences
  matchesMaster       : Bool   -- (c) examined before the operation, and conforms to the master record
  /-- (b) the waiver: cut or rolled labels, every one examined by electronic or electromechanical
  equipment during or after finishing. -/
  fullMachineCheck    : Bool := false
  deriving Repr, DecidableEq

def LabelRun.ok (l : LabelRun) : Bool :=
  l.packagingMeetsSpecs && l.issuanceControlled &&
    (l.fullMachineCheck || decide (l.accountedFor = l.issued)) && l.matchesMaster

theorem r111_410_mustNot :
    NeverWithout (gatedStep LabelRun.ok) Gated.Done (Gated.Complete LabelRun.ok) := gated_mustNot _
theorem r111_410_must :
    DoesWhenAllowed (gatedStep LabelRun.ok) () Gated.Done (Gated.Complete LabelRun.ok) := gated_must _
theorem r111_410_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LabelRun.ok) :=
  gated_doNothingFails _ ⟨true, true, 5000, 5000, true, false⟩ (by decide)

/-- One label that nobody can account for holds the batch. -/
theorem one_missing_label_holds : LabelRun.ok ⟨true, true, 5000, 4999, true, false⟩ = false := by decide

/-- D14: rolled labels with every label examined by equipment go forward without the count, with no
change control; issuance is still controlled and the labels still match the master record. -/
theorem full_machine_check_waives_count :
    LabelRun.ok ⟨true, true, 5000, 0, true, true⟩ = true ∧
    LabelRun.ok ⟨true, false, 5000, 0, true, true⟩ = false := by decide

/-- The history of a finished lot (111.410(d)): every link from component to customer. -/
structure LotHistory where
  componentsKnown    : Bool
  batchRecordKnown   : Bool
  packagingKnown     : Bool
  distributionKnown  : Bool
  deriving Repr, DecidableEq

def LotHistory.ok (h : LotHistory) : Bool :=
  h.componentsKnown && h.batchRecordKnown && h.packagingKnown && h.distributionKnown

theorem r111_410_d_mustNot :
    NeverWithout (gatedStep LotHistory.ok) Gated.Done (Gated.Complete LotHistory.ok) := gated_mustNot _
theorem r111_410_d_must :
    DoesWhenAllowed (gatedStep LotHistory.ok) () Gated.Done (Gated.Complete LotHistory.ok) := gated_must _
theorem r111_410_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LotHistory.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-! ## 111.415: the packaging operation -/

structure PackagingOperation where
  cleaned            : Bool   -- (a)
  protectedFromAir   : Bool   -- (b) and from other contamination
  sanitaryHandling   : Bool   -- (c)
  separated          : Bool   -- (d) from other operations
  holdsUnlabeled     : Bool   -- filled containers wait without labels
  unlabeledMarked    : Bool   -- (e)
  lotNumberAssigned  : Bool   -- (f)
  sampleExamined     : Bool   -- (g)
  oldLabelsDisposed  : Bool   -- (h)
  deriving Repr, DecidableEq

def PackagingOperation.ok (p : PackagingOperation) : Bool :=
  p.cleaned && p.protectedFromAir && p.sanitaryHandling && p.separated &&
  (!p.holdsUnlabeled || p.unlabeledMarked) && p.lotNumberAssigned && p.sampleExamined && p.oldLabelsDisposed

theorem r111_415_mustNot :
    NeverWithout (gatedStep PackagingOperation.ok) Gated.Done (Gated.Complete PackagingOperation.ok) :=
  gated_mustNot _
theorem r111_415_must :
    DoesWhenAllowed (gatedStep PackagingOperation.ok) () Gated.Done (Gated.Complete PackagingOperation.ok) :=
  gated_must _
theorem r111_415_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PackagingOperation.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, false, false, true, true, true⟩ rfl

/-! ## 111.420: repackaging and relabeling -/

structure Relabeling where
  approvedBefore     : Option Role   -- (a) who approved doing it at all
  sampleExamined     : Bool          -- (b) and meets the specifications of 111.70(g)
  batchApprovedBy    : Option Role   -- (c) who approved the result
  openInvestigations : Nat           -- ProvenGMP baseline: any open investigation holds the batch
  deriving Repr, DecidableEq

/-- Release of a repackaged or relabeled batch: both approvals, the sample, no open investigation. -/
def Relabeling.ok (r : Relabeling) : Bool :=
  decide (r.approvedBefore = some .qualityControlUnit) && r.sampleExamined &&
  decide (r.batchApprovedBy = some .qualityControlUnit) && decide (r.openInvestigations = 0)

theorem r111_420_mustNot :
    NeverWithout (gatedStep Relabeling.ok) Gated.Done (Gated.Complete Relabeling.ok) := gated_mustNot _
theorem r111_420_must :
    DoesWhenAllowed (gatedStep Relabeling.ok) () Gated.Done (Gated.Complete Relabeling.ok) := gated_must _
theorem r111_420_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Relabeling.ok) :=
  gated_doNothingFails _ ⟨some .qualityControlUnit, true, some .qualityControlUnit, 0⟩ (by decide)

/-- Approval before the work does not replace approval after it. -/
theorem one_approval_is_not_two : Relabeling.ok ⟨some .qualityControlUnit, true, none, 0⟩ = false := by decide
/-- ProvenGMP baseline: an open investigation holds a repackaged or relabeled batch. -/
theorem relabel_open_investigation_holds :
    Relabeling.ok ⟨some .qualityControlUnit, true, some .qualityControlUnit, 1⟩ = false := by decide

/-- 111.420(a): the repackaging or relabeling WORK starts only after quality control personnel approved
it. The gate here is the start of the work, not the release of the result. -/
def RelabelStart.ok (approvedBy : Option Role) : Bool := decide (approvedBy = some .qualityControlUnit)

theorem r111_420_start_mustNot :
    NeverWithout (gatedStep RelabelStart.ok) Gated.Done (Gated.Complete RelabelStart.ok) := gated_mustNot _
theorem r111_420_start_must :
    DoesWhenAllowed (gatedStep RelabelStart.ok) () Gated.Done (Gated.Complete RelabelStart.ok) := gated_must _
theorem r111_420_start_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RelabelStart.ok) :=
  gated_doNothingFails _ (some .qualityControlUnit) (by decide)

/-- Production's own approval does not let the work start. -/
theorem production_cannot_start_relabeling : RelabelStart.ok (some .production) = false := by decide

/-! ## 111.455 to 111.470: storage and shipping -/

structure Storage where
  temperature : Bool   -- each one is right for what is stored or shipped
  humidity    : Bool
  light       : Bool
  identified  : Bool   -- and kept from mixups
  clean       : Bool   -- protected from contamination
  deriving Repr, DecidableEq

def Storage.ok (s : Storage) : Bool := s.temperature && s.humidity && s.light && s.identified && s.clean

theorem storage_mustNot :
    NeverWithout (gatedStep Storage.ok) Gated.Done (Gated.Complete Storage.ok) := gated_mustNot _
theorem storage_must :
    DoesWhenAllowed (gatedStep Storage.ok) () Gated.Done (Gated.Complete Storage.ok) := gated_must _
theorem storage_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Storage.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-! ## 111.460: in-process material -/

/-- Holding in-process material. The hold-time limit is ProvenGMP's strict reading (D0), beyond the
regulation's words: each stage has a written, data-backed time limit, and material past it is not used
until quality control personnel review it. -/
structure InProcessHold where
  identified     : Bool   -- (a) marked
  conditions     : Storage  -- (a) and (b): temperature, humidity, light, no mixups, clean
  withinHoldTime : Bool   -- within the written hold-time limit for its stage
  deriving Repr, DecidableEq

def InProcessHold.ok (h : InProcessHold) : Bool := h.identified && h.conditions.ok && h.withinHoldTime

theorem r111_460_mustNot :
    NeverWithout (gatedStep InProcessHold.ok) Gated.Done (Gated.Complete InProcessHold.ok) := gated_mustNot _
theorem r111_460_must :
    DoesWhenAllowed (gatedStep InProcessHold.ok) () Gated.Done (Gated.Complete InProcessHold.ok) :=
  gated_must _
theorem r111_460_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete InProcessHold.ok) :=
  gated_doNothingFails _ ⟨true, ⟨true, true, true, true, true⟩, true⟩ rfl

/-! ## 111.470: distribution (ProvenGMP baseline) -/

/-- One shipment of finished product. -/
structure Shipment where
  releasedByQc : Bool     -- D2: quality control personnel released the lot for distribution (111.123(b))
  conditions   : Storage  -- 111.470: protected against contamination and deterioration on the way
  deriving Repr, DecidableEq

def Shipment.ok (s : Shipment) : Bool := s.releasedByQc && s.conditions.ok

theorem r111_470_mustNot :
    NeverWithout (gatedStep Shipment.ok) Gated.Done (Gated.Complete Shipment.ok) := gated_mustNot _
theorem r111_470_must :
    DoesWhenAllowed (gatedStep Shipment.ok) () Gated.Done (Gated.Complete Shipment.ok) := gated_must _
theorem r111_470_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Shipment.ok) :=
  gated_doNothingFails _ ⟨true, ⟨true, true, true, true, true⟩⟩ rfl

/-- ProvenGMP baseline: a lot that quality control personnel have not released never ships, however
good the truck is. -/
theorem unreleased_lot_never_ships (c : Storage) : Shipment.ok ⟨false, c⟩ = false := rfl

/-! ## 111.475: the records of holding and distributing -/

/-- 111.475(b): the two records the subpart requires. -/
structure HoldingRecords where
  writtenProcedures   : Bool   -- (b)(1) written procedures for holding and distributing operations
  distributionRecords : Bool   -- (b)(2) records of product distribution
  deriving Repr, DecidableEq

def HoldingRecords.ok (r : HoldingRecords) : Bool := r.writtenProcedures && r.distributionRecords

theorem r111_475_mustNot :
    NeverWithout (gatedStep HoldingRecords.ok) Gated.Done (Gated.Complete HoldingRecords.ok) := gated_mustNot _
theorem r111_475_must :
    DoesWhenAllowed (gatedStep HoldingRecords.ok) () Gated.Done (Gated.Complete HoldingRecords.ok) :=
  gated_must _
theorem r111_475_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete HoldingRecords.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-- Procedures without the distribution records are not a complete file. -/
theorem procedures_alone_are_not_enough : HoldingRecords.ok ⟨true, false⟩ = false := rfl

end GmpRules.Part111.SubpartL
