import GmpRules.Core

/-!
# 21 CFR 211.165: the testing rules that are hard rules

Release ((a), (f)) is proved in `LotRelease.lean`. This file covers:

* (c) sampling and testing plans are written and state the method of sampling and the number
  of units per batch to be tested;
* (d) the statistical quality control criteria state an acceptance level and/or a rejection level;
* (e) a test method is used only once its accuracy, sensitivity, specificity and
  reproducibility are established and documented.
-/

namespace GmpRules.Part211.S211_165
open GmpRules

/-! ## (c) Written sampling and testing plans -/

structure TestPlan where
  written          : Bool
  samplingMethod   : Bool          -- states the method of sampling
  unitsPerBatch    : Option Nat    -- states the number of units per batch to be tested
  deriving Repr

def TestPlan.complete (p : TestPlan) : Bool := p.written && p.samplingMethod && p.unitsPerBatch.isSome

/-- 211.165(c) must not: no batch is sampled and tested under a plan that is not written or
does not state the sampling method and the number of units. -/
theorem r211_165_c_mustNot :
    NeverWithout (gatedStep TestPlan.complete) Gated.Done (Gated.Complete TestPlan.complete) :=
  gated_mustNot _

/-- 211.165(c) must: a complete written plan can be used. -/
theorem r211_165_c_must :
    DoesWhenAllowed (gatedStep TestPlan.complete) () Gated.Done (Gated.Complete TestPlan.complete) :=
  gated_must _

theorem r211_165_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete TestPlan.complete) :=
  gated_doNothingFails _ { written := true, samplingMethod := true, unitsPerBatch := some 20 } rfl

/-- A plan that leaves out the number of units is incomplete. -/
theorem r211_165_c_missing_units :
    TestPlan.complete { written := true, samplingMethod := true, unitsPerBatch := none } = false := rfl

/-! ## (d) Acceptance and/or rejection levels -/

/-- The statistical criteria as written, e.g. an acceptance quality level and an unacceptable
quality level. "And/or": at least one must be stated. -/
structure QcCriteria where
  acceptanceLevel : Option Nat
  rejectionLevel  : Option Nat
  deriving Repr

def QcCriteria.complete (c : QcCriteria) : Bool := c.acceptanceLevel.isSome || c.rejectionLevel.isSome

/-- 211.165(d) must not: criteria are never approved with neither an acceptance nor a rejection level. -/
theorem r211_165_d_mustNot :
    NeverWithout (gatedStep QcCriteria.complete) Gated.Done (Gated.Complete QcCriteria.complete) :=
  gated_mustNot _

/-- 211.165(d) must: criteria with at least one level can be approved. -/
theorem r211_165_d_must :
    DoesWhenAllowed (gatedStep QcCriteria.complete) () Gated.Done (Gated.Complete QcCriteria.complete) :=
  gated_must _

theorem r211_165_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete QcCriteria.complete) :=
  gated_doNothingFails _ { acceptanceLevel := some 1, rejectionLevel := none } rfl

/-! ## (e) Validated test methods -/

structure MethodValidation where
  accuracy        : Bool
  sensitivity     : Bool
  specificity     : Bool
  reproducibility : Bool
  documented      : Bool
  deriving Repr

def MethodValidation.complete (m : MethodValidation) : Bool :=
  m.accuracy && m.sensitivity && m.specificity && m.reproducibility && m.documented

/-- 211.165(e) must not: a method is never used for release testing before all four
characteristics are established and documented. -/
theorem r211_165_e_mustNot :
    NeverWithout (gatedStep MethodValidation.complete) Gated.Done (Gated.Complete MethodValidation.complete) :=
  gated_mustNot _

/-- 211.165(e) must: a validated, documented method can be used. -/
theorem r211_165_e_must :
    DoesWhenAllowed (gatedStep MethodValidation.complete) () Gated.Done (Gated.Complete MethodValidation.complete) :=
  gated_must _

theorem r211_165_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete MethodValidation.complete) :=
  gated_doNothingFails _
    { accuracy := true, sensitivity := true, specificity := true, reproducibility := true, documented := true } rfl

end GmpRules.Part211.S211_165
