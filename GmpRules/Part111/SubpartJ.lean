import GmpRules.Core

/-!
# 21 CFR Part 111, Subparts J and K: the laboratory, and manufacturing operations

The laboratory works by approved processes and with methods that were shown to be right for their use.
Manufacturing takes the eleven precautions in 111.365 against contamination. Whether a laboratory is
"adequate", or a process is well designed, stays a judgment and is not modeled here.
-/

namespace GmpRules.Part111.SubpartJ
open GmpRules

/-! ## 111.315: laboratory control processes -/

structure LabProcesses where
  specCriteria      : Bool   -- (a) criteria for establishing specifications
  samplingPlans     : Bool   -- (b) for each of the five kinds of sample
  methodCriteria    : Bool   -- (c) criteria for choosing methods
  referenceCriteria : Bool   -- (d) criteria for choosing reference materials
  methodsAsWritten  : Bool   -- (e) methods are used in accordance with the criteria
  qcApproved        : Bool   -- reviewed and approved by quality control personnel
  deriving Repr, DecidableEq

def LabProcesses.ok (l : LabProcesses) : Bool :=
  l.specCriteria && l.samplingPlans && l.methodCriteria && l.referenceCriteria && l.methodsAsWritten &&
  l.qcApproved

theorem r111_315_mustNot :
    NeverWithout (gatedStep LabProcesses.ok) Gated.Done (Gated.Complete LabProcesses.ok) := gated_mustNot _
theorem r111_315_must :
    DoesWhenAllowed (gatedStep LabProcesses.ok) () Gated.Done (Gated.Complete LabProcesses.ok) := gated_must _
theorem r111_315_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LabProcesses.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true⟩ rfl

/-! ## 111.320: the right method for each specification -/

/-- A test about to be used to decide whether one specification is met. -/
structure MethodUse where
  identified     : Bool   -- (b) a method is named for this specification
  valid          : Bool   -- (b) it is appropriate and scientifically valid
  verifiedForUse : Bool   -- (a) the firm verified that it fits this intended use
  deriving Repr, DecidableEq

def MethodUse.ok (m : MethodUse) : Bool := m.identified && m.valid && m.verifiedForUse

theorem r111_320_mustNot :
    NeverWithout (gatedStep MethodUse.ok) Gated.Done (Gated.Complete MethodUse.ok) := gated_mustNot _
theorem r111_320_must :
    DoesWhenAllowed (gatedStep MethodUse.ok) () Gated.Done (Gated.Complete MethodUse.ok) := gated_must _
theorem r111_320_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete MethodUse.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- A valid method that nobody verified for this use does not count. -/
theorem valid_but_unverified_fails : MethodUse.ok ⟨true, true, false⟩ = false := rfl

/-! ## 111.325: the laboratory record -/

structure LabEntry where
  byTheTester     : Bool   -- (b)(2)(i) written by the person who did the test
  atTheTime       : Bool
  methodFollowed  : Bool   -- it says that the established method was followed
  results         : Bool   -- (b)(2)(ii)
  everyResultKept : Bool   -- D3: every result, passing and failing, first tests and retests, is in the record
  invalidated     : Bool   -- a result in the entry was set aside
  causeDocumented : Bool   -- D3: a documented assignable cause for setting it aside
  invalidatedByQc : Bool   -- D3: quality control personnel set it aside
  deriving Repr, DecidableEq

def LabEntry.ok (e : LabEntry) : Bool :=
  e.byTheTester && e.atTheTime && e.methodFollowed && e.results && e.everyResultKept &&
  (!e.invalidated || (e.causeDocumented && e.invalidatedByQc))

theorem r111_325_mustNot :
    NeverWithout (gatedStep LabEntry.ok) Gated.Done (Gated.Complete LabEntry.ok) := gated_mustNot _
theorem r111_325_must :
    DoesWhenAllowed (gatedStep LabEntry.ok) () Gated.Done (Gated.Complete LabEntry.ok) := gated_must _
theorem r111_325_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LabEntry.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, false, false, false⟩ rfl

/-- ProvenGMP baseline: an entry that leaves out a result (for example the failing first test before
a passing retest) is never accepted. -/
theorem dropped_result_fails (e : LabEntry) (h : e.everyResultKept = false) : e.ok = false := by
  simp [LabEntry.ok, h]
/-- ProvenGMP baseline: a result is set aside only on a documented assignable cause, by quality
control personnel. -/
theorem invalidation_needs_cause_and_qc (e : LabEntry) (i : e.invalidated = true)
    (h : e.causeDocumented = false ∨ e.invalidatedByQc = false) : e.ok = false := by
  rcases h with h | h <;> simp [LabEntry.ok, i, h]

/-! ## 111.365: precautions against contamination -/

structure Precautions where
  protectedConditions : Bool   -- (a)
  componentsCleaned   : Bool   -- (b) those that carry soil or other contaminants
  waterSuitable       : Bool   -- (c)
  tested              : Bool   -- (d) as necessary
  microbesControlled  : Bool   -- (e)
  growthFoodsHeld     : Bool   -- (f) what can support rapid growth is held safely
  underReviewApart    : Bool   -- (g) material under review is identified and kept apart
  mechanicalSafe      : Bool   -- (h)
  foreignMatter       : Bool   -- (i) metal and other foreign material
  containersLabeled   : Bool   -- (j)
  equipmentLabeled    : Bool   -- (k) lines and major equipment
  deriving Repr, DecidableEq

def Precautions.ok (p : Precautions) : Bool :=
  p.protectedConditions && p.componentsCleaned && p.waterSuitable && p.tested && p.microbesControlled &&
  p.growthFoodsHeld && p.underReviewApart && p.mechanicalSafe && p.foreignMatter && p.containersLabeled &&
  p.equipmentLabeled

theorem r111_365_mustNot :
    NeverWithout (gatedStep Precautions.ok) Gated.Done (Gated.Complete Precautions.ok) := gated_mustNot _
theorem r111_365_must :
    DoesWhenAllowed (gatedStep Precautions.ok) () Gated.Done (Gated.Complete Precautions.ok) := gated_must _
theorem r111_365_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Precautions.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true, true, true, true, true⟩ rfl

end GmpRules.Part111.SubpartJ
