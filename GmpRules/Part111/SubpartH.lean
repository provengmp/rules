import GmpRules.Core

/-!
# 21 CFR Part 111, Subparts H and I: the master manufacturing record and the batch production record

The master record is the recipe: one for each formula and each batch size. The batch record is the proof
that this batch followed it. The second-person check on weighing and adding uses
`GmpRules.Part211.TwoPerson`.
-/

namespace GmpRules.Part111.SubpartH
open GmpRules

/-! ## 111.205: a master record for each formula and each batch size -/

/-- A batch somebody wants to start. Formulas and sizes are numbered. -/
structure PlannedBatch where
  masters     : List (Nat × Nat)   -- the approved master records: (formula, batch size)
  formula     : Nat
  size        : Nat
  deriving Repr, DecidableEq

def PlannedBatch.ok (b : PlannedBatch) : Bool := b.masters.contains (b.formula, b.size)

/-- 111.205(a) must not: no batch ever starts without a master record for its formula and its size. -/
theorem r111_205_a_mustNot :
    NeverWithout (gatedStep PlannedBatch.ok) Gated.Done (Gated.Complete PlannedBatch.ok) := gated_mustNot _
theorem r111_205_a_must :
    DoesWhenAllowed (gatedStep PlannedBatch.ok) () Gated.Done (Gated.Complete PlannedBatch.ok) := gated_must _
theorem r111_205_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PlannedBatch.ok) :=
  gated_doNothingFails _ ⟨[(1, 100)], 1, 100⟩ (by decide)

/-- Doubling the recipe needs its own master record. -/
theorem double_batch_needs_its_own : PlannedBatch.ok ⟨[(1, 100)], 1, 200⟩ = false := by decide

/-! ## 111.205(b) and 111.210: what the master record contains -/

structure MasterRecord where
  nameAndStrength   : Bool   -- (a)
  componentList     : Bool   -- (b)
  componentAmounts  : Bool   -- (c)
  labelIngredients  : Bool   -- (d)
  hasOverage        : Bool   -- the formula has an intentional overage
  overageStated     : Bool   -- (e)
  yieldAndLimits    : Bool   -- (f) expected yield, with a maximum and a minimum percentage
  packagingAndLabel : Bool   -- (g)
  specifications    : Bool   -- (h)(1) and 111.205(b)(1)
  samplingAndTests  : Bool   -- (h)(2)
  weighAndAddChecks : Bool   -- (h)(3) the actions, with the checks on weighing and adding
  precautions       : Bool   -- (h)(4)
  correctivePlans   : Bool   -- (h)(5)
  controls          : Bool   -- 111.205(b)(2) controls and procedures to meet the specifications
  deriving Repr, DecidableEq

def MasterRecord.ok (m : MasterRecord) : Bool :=
  m.nameAndStrength && m.componentList && m.componentAmounts && m.labelIngredients &&
  (!m.hasOverage || m.overageStated) && m.yieldAndLimits && m.packagingAndLabel && m.specifications &&
  m.samplingAndTests && m.weighAndAddChecks && m.precautions && m.correctivePlans && m.controls

theorem r111_210_mustNot :
    NeverWithout (gatedStep MasterRecord.ok) Gated.Done (Gated.Complete MasterRecord.ok) := gated_mustNot _
theorem r111_210_must :
    DoesWhenAllowed (gatedStep MasterRecord.ok) () Gated.Done (Gated.Complete MasterRecord.ok) := gated_must _
theorem r111_210_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete MasterRecord.ok) :=
  gated_doNothingFails _
    ⟨true, true, true, true, false, false, true, true, true, true, true, true, true, true⟩ rfl

/-- An overage that nobody wrote down stops the master record from being approved. -/
theorem hidden_overage_fails (m : MasterRecord) (h : m.hasOverage = true) (s : m.overageStated = false) :
    m.ok = false := by simp [MasterRecord.ok, h, s]

/-! ## 111.255: the batch follows the master record -/

structure BatchRun where
  recordPrepared  : Bool   -- (a) a batch record for this batch
  recordComplete  : Bool   -- (b)
  followsMaster   : Bool   -- (c) accurately
  stepsInMaster   : Nat
  stepsPerformed  : Nat    -- (c) how many of them were performed
  deriving Repr, DecidableEq

def BatchRun.ok (b : BatchRun) : Bool :=
  b.recordPrepared && b.recordComplete && b.followsMaster && decide (b.stepsPerformed = b.stepsInMaster)

theorem r111_255_mustNot :
    NeverWithout (gatedStep BatchRun.ok) Gated.Done (Gated.Complete BatchRun.ok) := gated_mustNot _
theorem r111_255_must :
    DoesWhenAllowed (gatedStep BatchRun.ok) () Gated.Done (Gated.Complete BatchRun.ok) := gated_must _
theorem r111_255_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete BatchRun.ok) :=
  gated_doNothingFails _ ⟨true, true, true, 12, 12⟩ (by decide)

/-- Eleven steps out of twelve is not the batch in the master record. -/
theorem one_skipped_step_fails : BatchRun.ok ⟨true, true, true, 12, 11⟩ = false := by decide

/-! ## 111.260: what the batch record contains -/

structure BatchRecord where
  lotNumbers        : Bool   -- (a)
  equipment         : Bool   -- (b)
  equipmentCleaning : Bool   -- (c) or a cross-reference to the log
  identifiers       : Bool   -- (d) of each component, package, and label used
  componentAmounts  : Bool   -- (e)
  yields            : Bool   -- (f) actual, and as a percentage of theoretical
  monitoringResults : Bool   -- (g)
  testResults       : Bool   -- (h)
  meetsSpecs        : Bool   -- (i)
  datesAndInitials  : Bool   -- (j) at the time, including who weighed, checked, added, and checked
  packagingRecord   : Bool   -- (k) at the time, with label reconciliation where it is required
  qcRecord          : Bool   -- (l) at the time
  reviewNeeded      : Bool
  reviewIncluded    : Bool   -- (m)
  reprocessed       : Bool
  reprocessIncluded : Bool   -- (n)
  deriving Repr, DecidableEq

def BatchRecord.ok (b : BatchRecord) : Bool :=
  b.lotNumbers && b.equipment && b.equipmentCleaning && b.identifiers && b.componentAmounts && b.yields &&
  b.monitoringResults && b.testResults && b.meetsSpecs && b.datesAndInitials && b.packagingRecord &&
  b.qcRecord && (!b.reviewNeeded || b.reviewIncluded) && (!b.reprocessed || b.reprocessIncluded)

theorem r111_260_mustNot :
    NeverWithout (gatedStep BatchRecord.ok) Gated.Done (Gated.Complete BatchRecord.ok) := gated_mustNot _
theorem r111_260_must :
    DoesWhenAllowed (gatedStep BatchRecord.ok) () Gated.Done (Gated.Complete BatchRecord.ok) := gated_must _
theorem r111_260_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete BatchRecord.ok) :=
  gated_doNothingFails _
    ⟨true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false⟩ rfl

/-- A batch that was reprocessed says so in its record. -/
theorem hidden_reprocessing_fails (b : BatchRecord) (h : b.reprocessed = true)
    (n : b.reprocessIncluded = false) : b.ok = false := by simp [BatchRecord.ok, h, n]

end GmpRules.Part111.SubpartH
