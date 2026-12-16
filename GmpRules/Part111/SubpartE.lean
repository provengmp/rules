import GmpRules.Core

/-!
# 21 CFR Part 111, Subpart E: the production and process control system

The center of Part 111. The firm writes specifications, finds out whether they are met, and has quality
control personnel decide what happens when they are not. Two rules have no way around them: a dietary
ingredient is tested for identity before it is used, and a component that fails its identity
specification is rejected. Other failures may be corrected, if quality control personnel approve.

`Role.qualityControlUnit` stands here for the quality control personnel of Part 111.
-/

namespace GmpRules.Part111.SubpartE
open GmpRules

/-! ## Shared: test results (ProvenGMP baseline) and outside laboratories (D7) -/

/-- One test result on the record. A failing result stands unless quality control personnel
invalidated it on a documented assignable cause (D3, following FDA's OOS guidance). -/
structure TestResult where
  passed          : Bool
  invalidatedBy   : Option Role   -- who invalidated it, if anyone
  causeDocumented : Bool          -- the assignable cause that invalidates it is documented
  deriving Repr, DecidableEq

/-- A result is invalidated only by quality control personnel, and only on a documented cause. -/
def TestResult.invalidated (r : TestResult) : Bool :=
  decide (r.invalidatedBy = some .qualityControlUnit) && r.causeDocumented

/-- The whole record of results for one specification, every result kept, passing or failing. The
specification counts as met only when at least one standing result passed and EVERY standing result
passed: a failure that was not invalidated stands, whatever passing retests follow it. -/
def resultsMeetSpec (rs : List TestResult) : Bool :=
  rs.any (fun r => r.passed && !r.invalidated) && rs.all (fun r => r.passed || r.invalidated)

/-- D3: a failing result that was not invalidated stands, wherever it is on the record and however
many passing results come before or after it. -/
theorem failing_result_stands (before after : List TestResult) (r : TestResult)
    (hf : r.passed = false) (hs : r.invalidated = false) :
    resultsMeetSpec (before ++ r :: after) = false := by
  simp [resultsMeetSpec, List.all_append, List.all_cons, hf, hs]

/-- D3: a passing retest does not clear a failure that nobody invalidated. -/
theorem passing_retest_keeps_failure :
    resultsMeetSpec [⟨false, none, false⟩, ⟨true, none, false⟩] = false := by decide
/-- D3: production cannot invalidate a failure, even with a documented cause. -/
theorem only_qc_invalidates :
    resultsMeetSpec [⟨false, some .production, true⟩, ⟨true, none, false⟩] = false := by decide
/-- D3: quality control personnel cannot invalidate a failure without a documented cause. -/
theorem no_cause_no_invalidation :
    resultsMeetSpec [⟨false, some .qualityControlUnit, false⟩, ⟨true, none, false⟩] = false := by decide
/-- D3: once quality control personnel invalidate the failure on a documented cause, a passing
retest can support the decision, and the failure stays on the record. -/
theorem invalidated_failure_then_pass :
    resultsMeetSpec [⟨false, some .qualityControlUnit, true⟩, ⟨true, none, false⟩] = true := by decide
/-- No result at all is not a pass. -/
theorem no_results_no_pass : resultsMeetSpec [] = false := rfl

/-- No failing result stands on the record: every result passed or was invalidated by quality
control personnel on a documented cause (D3). Unlike `resultsMeetSpec`, an empty record passes this
check; it is used where the regulation lets something go forward without a test of its own, so that
a test that WAS run and failed still counts. -/
def noStandingFailure (rs : List TestResult) : Bool := rs.all (fun r => r.passed || r.invalidated)

/-- D3: a failing result that was not invalidated stands here too, wherever it is on the record. -/
theorem failing_result_stands_untested (before after : List TestResult) (r : TestResult)
    (hf : r.passed = false) (hs : r.invalidated = false) :
    noStandingFailure (before ++ r :: after) = false := by
  simp [noStandingFailure, List.all_append, List.all_cons, hf, hs]

/-- Passing the specification includes having no standing failure. -/
theorem meets_spec_no_standing_failure (rs : List TestResult) (h : resultsMeetSpec rs = true) :
    noStandingFailure rs = true := by
  simp only [resultsMeetSpec, Bool.and_eq_true] at h
  exact h.2

/-- Who ran a test. An outside laboratory counts only when the firm has qualified it, has a written
quality agreement with it, and quality control personnel can see its raw data and records (ProvenGMP baseline). Responsibility for the result stays with the firm. -/
structure Lab where
  inHouse          : Bool
  qualified        : Bool
  qualityAgreement : Bool
  rawDataAccess    : Bool
  deriving Repr, DecidableEq

def Lab.counts (l : Lab) : Bool := l.inHouse || (l.qualified && l.qualityAgreement && l.rawDataAccess)

/-- D7: an outside lab with no written quality agreement does not count. -/
theorem outside_lab_needs_agreement : Lab.counts ⟨false, true, false, true⟩ = false := rfl
/-- D7: an outside lab whose raw data the quality control personnel cannot see does not count. -/
theorem outside_lab_needs_raw_data : Lab.counts ⟨false, true, true, false⟩ = false := rfl
/-- D7: an outside lab the firm never qualified does not count. -/
theorem outside_lab_needs_qualification : Lab.counts ⟨false, false, true, true⟩ = false := rfl

/-! ## 111.55 to 111.65: the system itself -/

structure ControlSystem where
  manufacturing : Bool
  packaging     : Bool
  labeling      : Bool
  holding       : Bool
  subpartsEtoL  : Bool   -- includes all requirements of Subparts E through L
  qcApproved    : Bool   -- reviewed and approved by quality control personnel
  deriving Repr, DecidableEq

def ControlSystem.ok (c : ControlSystem) : Bool :=
  c.manufacturing && c.packaging && c.labeling && c.holding && c.subpartsEtoL && c.qcApproved

theorem r111_60_mustNot :
    NeverWithout (gatedStep ControlSystem.ok) Gated.Done (Gated.Complete ControlSystem.ok) := gated_mustNot _
theorem r111_60_must :
    DoesWhenAllowed (gatedStep ControlSystem.ok) () Gated.Done (Gated.Complete ControlSystem.ok) := gated_must _
theorem r111_60_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ControlSystem.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true⟩ rfl

/-- 111.65: quality control operations in each of the four kinds of operation, each one separately. -/
structure QcCoverage where
  inManufacturing : Bool
  inPackaging     : Bool
  inLabeling      : Bool
  inHolding       : Bool
  deriving Repr, DecidableEq

def QcCoverage.ok (q : QcCoverage) : Bool :=
  q.inManufacturing && q.inPackaging && q.inLabeling && q.inHolding

/-- 111.65 must not: no operation runs while quality control operations are missing from any one of
manufacturing, packaging, labeling, or holding. -/
theorem r111_65_mustNot :
    NeverWithout (gatedStep QcCoverage.ok) Gated.Done (Gated.Complete QcCoverage.ok) := gated_mustNot _
theorem r111_65_must :
    DoesWhenAllowed (gatedStep QcCoverage.ok) () Gated.Done (Gated.Complete QcCoverage.ok) := gated_must _
theorem r111_65_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete QcCoverage.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl
/-- Quality control in manufacturing does not cover holding. -/
theorem holding_needs_its_own_qc : QcCoverage.ok ⟨true, true, true, false⟩ = false := rfl

/-! ## 111.70: the specifications -/

structure SpecSet where
  controlPoints     : Bool   -- (a) every point, step, or stage where control is necessary
  componentIdentity : Bool   -- (b)(1)
  componentOther    : Bool   -- (b)(2) purity, strength, and composition
  componentLimits   : Bool   -- (b)(3) limits on contamination
  inProcess         : Bool   -- (c)(1)
  inProcessBasis    : Bool   -- (c)(2) why meeting them helps ensure the result
  basisApprovedByQc : Bool   -- (c)(3)
  labels            : Bool   -- (d)
  packaging         : Bool   -- (d)
  product           : Bool   -- (e) identity, purity, strength, composition, and limits
  receivesProduct   : Bool   -- the firm packages or labels product made by someone else
  receivedProduct   : Bool   -- (f)
  packagedLabeled   : Bool   -- (g)
  correctivePlans   : Bool   -- 111.75(i) what to do when one is not met
  deriving Repr, DecidableEq

def SpecSet.ok (s : SpecSet) : Bool :=
  s.controlPoints && s.componentIdentity && s.componentOther && s.componentLimits && s.inProcess &&
  s.inProcessBasis && s.basisApprovedByQc && s.labels && s.packaging && s.product &&
  (!s.receivesProduct || s.receivedProduct) && s.packagedLabeled && s.correctivePlans

/-- 111.70 must not: production of a supplement never begins while one of its specifications, or the
plan for a failure, is missing. -/
theorem r111_70_mustNot :
    NeverWithout (gatedStep SpecSet.ok) Gated.Done (Gated.Complete SpecSet.ok) := gated_mustNot _
theorem r111_70_must :
    DoesWhenAllowed (gatedStep SpecSet.ok) () Gated.Done (Gated.Complete SpecSet.ok) := gated_must _
theorem r111_70_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SpecSet.ok) :=
  gated_doNothingFails _
    ⟨true, true, true, true, true, true, true, true, true, true, false, false, true, true⟩ rfl

theorem no_identity_spec_no_start (s : SpecSet) (h : s.componentIdentity = false) : s.ok = false := by
  simp [SpecSet.ok, h]

/-- Packaging that may touch the supplement (111.70(d)). -/
structure ContactPackaging where
  safeAndSuitable : Bool
  reactive        : Bool   -- reactive or absorptive, or otherwise affects the safety or quality
                           -- of the dietary supplement
  deriving Repr, DecidableEq

def ContactPackaging.ok (p : ContactPackaging) : Bool := p.safeAndSuitable && !p.reactive

theorem r111_70_d_mustNot :
    NeverWithout (gatedStep ContactPackaging.ok) Gated.Done (Gated.Complete ContactPackaging.ok) := gated_mustNot _
theorem r111_70_d_must :
    DoesWhenAllowed (gatedStep ContactPackaging.ok) () Gated.Done (Gated.Complete ContactPackaging.ok) :=
  gated_must _
theorem r111_70_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ContactPackaging.ok) :=
  gated_doNothingFails _ ⟨true, false⟩ rfl

/-! ## 111.75(a): before a component is used -/

/-- What stands behind a supplier's certificate of analysis, 111.75(a)(2)(ii)(A) to (E). -/
structure Certificate where
  supplierQualified   : Bool   -- (A) the supplier's results were confirmed first
  methodLimitsResults : Bool   -- (B) the certificate gives methods, limits, and actual results
  qualificationOnFile : Bool   -- (C)
  reconfirmed         : Bool   -- (D) periodically, and not overdue
  qcApproved          : Bool   -- (E)
  deriving Repr, DecidableEq

def Certificate.reliable (c : Certificate) : Bool :=
  c.supplierQualified && c.methodLimitsResults && c.qualificationOnFile && c.reconfirmed && c.qcApproved

structure ComponentLot where
  dietaryIngredient : Bool
  identityResults   : List TestResult   -- every identity result from the firm's own testing (D3)
  otherResults      : List TestResult   -- every result for the other specifications (D3)
  lab               : Lab               -- who ran the firm's tests (D7)
  certificate       : Option Certificate
  fdaExemption      : Bool   -- FDA granted this firm a petition for this ingredient and its suppliers
  fdaTermsMet       : Bool   -- the tests and examinations FDA's terms require were done and met
  deriving Repr, DecidableEq

def ComponentLot.certified (c : ComponentLot) : Bool :=
  match c.certificate with
  | some cert => cert.reliable
  | none      => false

/-- The firm's own tests show the identity: the results meet the specification (D3) and the lab
counts (D7). -/
def ComponentLot.identityShown (c : ComponentLot) : Bool := resultsMeetSpec c.identityResults && c.lab.counts
def ComponentLot.otherShown (c : ComponentLot) : Bool := resultsMeetSpec c.otherResults && c.lab.counts

/-- The routes the regulation names, each with its conditions (ProvenGMP baseline). A dietary
ingredient: the firm's own identity test, or FDA's exemption with FDA's terms met. Everything else:
the firm's own tests, or a certificate that meets all five conditions. Whichever route is claimed,
a failing result from the firm's own testing that quality control personnel did not invalidate on
a documented cause stands and bars the lot (D3): switching to the certificate or the exemption is
not a way around it. -/
def ComponentLot.ok (c : ComponentLot) : Bool :=
  noStandingFailure c.identityResults && noStandingFailure c.otherResults &&
  (if c.dietaryIngredient then c.identityShown || (c.fdaExemption && c.fdaTermsMet)
   else c.identityShown || c.certified) &&
  (c.otherShown || c.certified)

/-- D3: a standing failure in the firm's own identity results bars the lot, whatever certificate
or exemption is claimed. -/
theorem identity_failure_bars_every_route (c : ComponentLot) (before after : List TestResult)
    (r : TestResult) (hb : c.identityResults = before ++ r :: after) (hf : r.passed = false)
    (hs : r.invalidated = false) : c.ok = false := by
  have h := failing_result_stands_untested before after r hf hs
  rw [← hb] at h
  simp [ComponentLot.ok, h]

/-- D3: the same for a standing failure in the firm's own results for the other specifications. -/
theorem other_failure_bars_every_route (c : ComponentLot) (before after : List TestResult)
    (r : TestResult) (hb : c.otherResults = before ++ r :: after) (hf : r.passed = false)
    (hs : r.invalidated = false) : c.ok = false := by
  have h := failing_result_stands_untested before after r hf hs
  rw [← hb] at h
  simp [ComponentLot.ok, h]

/-- A component that is not a dietary ingredient, whose own test failed, cannot be used on a fully
reliable certificate. -/
theorem failing_test_not_cured_by_certificate :
    ComponentLot.ok ⟨false, [⟨false, none, false⟩], [], ⟨true, true, true, true⟩,
      some ⟨true, true, true, true, true⟩, false, false⟩ = false := by decide

/-- With no test of its own on record, the certificate route still works as the regulation says. -/
theorem certificate_route_without_own_test :
    ComponentLot.ok ⟨false, [], [], ⟨true, true, true, true⟩,
      some ⟨true, true, true, true, true⟩, false, false⟩ = true := by decide

/-- 111.75(a) must not: a component is never used before its identity is verified and its other
specifications are determined to be met. -/
theorem r111_75_a_mustNot :
    NeverWithout (gatedStep ComponentLot.ok) Gated.Done (Gated.Complete ComponentLot.ok) := gated_mustNot _
theorem r111_75_a_must :
    DoesWhenAllowed (gatedStep ComponentLot.ok) () Gated.Done (Gated.Complete ComponentLot.ok) := gated_must _
theorem r111_75_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ComponentLot.ok) :=
  gated_doNothingFails _
    ⟨true, [⟨true, none, false⟩], [⟨true, none, false⟩], ⟨true, true, true, true⟩, none, false, false⟩
    (by decide)

/-- The best certificate in the world does not replace the identity test of a dietary ingredient. -/
theorem certificate_is_not_identity (c : ComponentLot) (d : c.dietaryIngredient = true)
    (n : c.identityShown = false) (x : c.fdaExemption = false) : c.ok = false := by
  simp [ComponentLot.ok, d, n, x]
/-- A certificate from a supplier nobody qualified counts for nothing. -/
theorem unqualified_supplier_fails :
    ComponentLot.ok ⟨false, [], [], ⟨true, true, true, true⟩, some ⟨false, true, true, true, true⟩,
      false, false⟩ = false := by decide
/-- An identity test run by an outside lab with no quality agreement does not count (D7). -/
theorem unagreed_lab_identity_fails :
    ComponentLot.ok ⟨true, [⟨true, none, false⟩], [⟨true, none, false⟩], ⟨false, true, false, true⟩,
      none, false, false⟩ = false := by decide
/-- A failed identity result followed by a passing retest does not release the ingredient (D3). -/
theorem identity_retest_does_not_clear :
    ComponentLot.ok ⟨true, [⟨false, none, false⟩, ⟨true, none, false⟩], [⟨true, none, false⟩],
      ⟨true, true, true, true⟩, none, false, false⟩ = false := by decide
/-- 111.75(a)(1)(ii): an FDA exemption works only with FDA's terms met. -/
theorem exemption_needs_fda_terms (c : ComponentLot) (d : c.dietaryIngredient = true)
    (n : c.identityShown = false) (t : c.fdaTermsMet = false) : c.ok = false := by
  simp [ComponentLot.ok, d, n, t]

/-- 111.75(a)(1)(ii) after FDA grants the petition: the ingredient is used only after the tests FDA's
terms require. -/
structure ExemptUse where
  exemptionGranted : Bool
  fdaTermsTestsDone : Bool
  deriving Repr, DecidableEq

def ExemptUse.ok (u : ExemptUse) : Bool := u.exemptionGranted && u.fdaTermsTestsDone

theorem r111_75_exempt_mustNot :
    NeverWithout (gatedStep ExemptUse.ok) Gated.Done (Gated.Complete ExemptUse.ok) := gated_mustNot _
theorem r111_75_exempt_must :
    DoesWhenAllowed (gatedStep ExemptUse.ok) () Gated.Done (Gated.Complete ExemptUse.ok) := gated_must _
theorem r111_75_exempt_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ExemptUse.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-- A petition to FDA for an exemption from identity testing (111.75(a)(1)(ii)). -/
structure IdentityPetition where
  scientificRationale : Bool
  supportingData      : Bool
  deriving Repr, DecidableEq

def IdentityPetition.ok (p : IdentityPetition) : Bool := p.scientificRationale && p.supportingData

theorem r111_75_petition_mustNot :
    NeverWithout (gatedStep IdentityPetition.ok) Gated.Done (Gated.Complete IdentityPetition.ok) := gated_mustNot _
theorem r111_75_petition_must :
    DoesWhenAllowed (gatedStep IdentityPetition.ok) () Gated.Done (Gated.Complete IdentityPetition.ok) :=
  gated_must _
theorem r111_75_petition_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete IdentityPetition.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-! ## 111.75(b) to (h): during and after production -/

/-- One stage of production where control is necessary (111.75(b)). -/
structure StageWatch where
  specsDetermined   : Bool   -- it is known whether the in-process specifications are met
  deviationsWatched : Bool   -- someone looked for deviations and unexpected events
  deriving Repr, DecidableEq

def StageWatch.ok (s : StageWatch) : Bool := s.specsDetermined && s.deviationsWatched

theorem r111_75_b_mustNot :
    NeverWithout (gatedStep StageWatch.ok) Gated.Done (Gated.Complete StageWatch.ok) := gated_mustNot _
theorem r111_75_b_must :
    DoesWhenAllowed (gatedStep StageWatch.ok) () Gated.Done (Gated.Complete StageWatch.ok) := gated_must _
theorem r111_75_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete StageWatch.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-- Whether one finished batch's own results are good enough, given whether it must be tested.
A batch that must be tested (every batch is, or the statistical sampling plan selected it) needs a
passing record (`resultsMeetSpec`). A batch outside the sampled subset needs no result of its own,
but if it was tested anyway, every failure on its record still stands until quality control
personnel invalidate it on a documented cause (D3). -/
def finishedResultsOk (mustTest : Bool) (rs : List TestResult) : Bool :=
  if mustTest then resultsMeetSpec rs else noStandingFailure rs

/-- How finished batches are verified (111.75(c)), seen from one batch. The regulation names two
routes, and both are in the rule (D9): every finished batch, or a subset chosen by a sound
statistical sampling plan. -/
structure FinishedCheck where
  everyBatch      : Bool              -- route 1: every finished batch is verified
  statisticalPlan : Bool              -- route 2: a sound statistical sampling plan picks the subset
  inSubset        : Bool              -- route 2: the plan selected this batch for testing
  specsSelected   : Bool              -- (1)
  results         : List TestResult   -- (2) every result for the selected specifications (D3)
  lab             : Lab               -- who tested (D7)
  basisDocumented : Bool              -- (3) why these tests show that all the specifications are met
  basisApproved   : Bool              -- (4) by quality control personnel
  deriving Repr, DecidableEq

/-- This batch must carry results of its own: every batch is tested, or the plan picked it. -/
def FinishedCheck.mustTest (f : FinishedCheck) : Bool := f.everyBatch || f.inSubset

def FinishedCheck.ok (f : FinishedCheck) : Bool :=
  (f.everyBatch || f.statisticalPlan) && f.specsSelected &&
  finishedResultsOk f.mustTest f.results && (f.results.isEmpty || f.lab.counts) &&
  f.basisDocumented && f.basisApproved

/-- A subset with no sound statistical plan behind it is neither route. -/
theorem subset_needs_a_plan (f : FinishedCheck) (e : f.everyBatch = false) (s : f.statisticalPlan = false) :
    f.ok = false := by simp [FinishedCheck.ok, e, s]
/-- A failing finished-batch result that nobody invalidated stands (D3). -/
theorem finished_retest_does_not_clear :
    FinishedCheck.ok ⟨true, false, false, true, [⟨false, none, false⟩, ⟨true, none, false⟩],
      ⟨true, true, true, true⟩, true, true⟩ = false := by decide
/-- D9: under a sound statistical plan, a batch the plan did not select goes forward with no result
of its own. -/
theorem unsampled_batch_goes_forward :
    FinishedCheck.ok ⟨false, true, false, true, [], ⟨true, true, true, true⟩, true, true⟩ = true := by
  decide
/-- A batch the plan selected still needs a passing result of its own. -/
theorem sampled_batch_needs_results :
    FinishedCheck.ok ⟨false, true, true, true, [], ⟨true, true, true, true⟩, true, true⟩ = false := by
  decide
/-- D3: a batch outside the subset that was tested anyway and failed does not go forward. -/
theorem unsampled_failure_stands :
    FinishedCheck.ok ⟨false, true, false, true, [⟨false, none, false⟩], ⟨true, true, true, true⟩,
      true, true⟩ = false := by decide

theorem r111_75_c_mustNot :
    NeverWithout (gatedStep FinishedCheck.ok) Gated.Done (Gated.Complete FinishedCheck.ok) := gated_mustNot _
theorem r111_75_c_must :
    DoesWhenAllowed (gatedStep FinishedCheck.ok) () Gated.Done (Gated.Complete FinishedCheck.ok) := gated_must _
theorem r111_75_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete FinishedCheck.ok) :=
  gated_doNothingFails _ ⟨true, false, false, true, [⟨true, none, false⟩], ⟨true, true, true, true⟩, true, true⟩
    (by decide)

/-- Leaving one product specification out of finished batch testing (111.75(d)). -/
structure SpecExemption where
  selectedCannotShowIt : Bool   -- the selected tests cannot verify this specification
  noValidMethod        : Bool   -- and no scientifically valid method exists at the finished stage
  otherAssurance       : Bool   -- documented: what else ensures that it is met
  qcApproved           : Bool
  deriving Repr, DecidableEq

def SpecExemption.ok (x : SpecExemption) : Bool :=
  x.selectedCannotShowIt && x.noValidMethod && x.otherAssurance && x.qcApproved

theorem r111_75_d_mustNot :
    NeverWithout (gatedStep SpecExemption.ok) Gated.Done (Gated.Complete SpecExemption.ok) := gated_mustNot _
theorem r111_75_d_must :
    DoesWhenAllowed (gatedStep SpecExemption.ok) () Gated.Done (Gated.Complete SpecExemption.ok) := gated_must _
theorem r111_75_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SpecExemption.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- "The test is expensive" is not a reason: if a valid method exists, there is no exemption. -/
theorem valid_method_no_exemption (x : SpecExemption) (h : x.noValidMethod = false) : x.ok = false := by
  simp [SpecExemption.ok, h]

/-- The check of received product, packaging, or labels before use (111.75(e), (f)(1), (f)(2)). Each
of the three always needs BOTH a look and the papers; neither can be switched off. Where a look cannot
tell the item apart from others (one white capsule from another), the papers must show its identity
for this lot (the strict reading, D0, beyond the regulation's words). -/
structure VisualCheck where
  lookedAt           : Bool   -- visual examination or identification of what arrived
  papersReviewed     : Bool   -- the documentation, or the supplier's invoice, guarantee, or certification
  recognizableByEye  : Bool   -- a look can tell this item apart from others
  identityOnPapers   : Bool   -- the papers show the identity of this lot
  specsMet           : Bool
  deriving Repr, DecidableEq

def VisualCheck.ok (v : VisualCheck) : Bool :=
  v.lookedAt && v.papersReviewed && (v.recognizableByEye || v.identityOnPapers) && v.specsMet

theorem r111_75_visual_mustNot :
    NeverWithout (gatedStep VisualCheck.ok) Gated.Done (Gated.Complete VisualCheck.ok) := gated_mustNot _
theorem r111_75_visual_must :
    DoesWhenAllowed (gatedStep VisualCheck.ok) () Gated.Done (Gated.Complete VisualCheck.ok) := gated_must _
theorem r111_75_visual_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete VisualCheck.ok) :=
  gated_doNothingFails _ ⟨true, true, true, false, true⟩ rfl

/-- The supplier's papers alone are not enough: somebody has to look. -/
theorem papers_alone_fail (v : VisualCheck) (h : v.lookedAt = false) : v.ok = false := by
  simp [VisualCheck.ok, h]
/-- A look alone is not enough either: the papers are always reviewed. -/
theorem look_alone_fails (v : VisualCheck) (h : v.papersReviewed = false) : v.ok = false := by
  simp [VisualCheck.ok, h]
/-- A product nobody can recognize by eye needs its identity on the papers. -/
theorem unrecognizable_needs_identity : VisualCheck.ok ⟨true, true, false, false, true⟩ = false := rfl

/-- The look at finished packaged and labeled supplements (111.75(g)). -/
structure PackageCheck where
  lookedAt          : Bool
  specifiedPackaging : Bool   -- the specified packaging was used
  specifiedLabel    : Bool    -- the specified label was applied
  deriving Repr, DecidableEq

def PackageCheck.ok (p : PackageCheck) : Bool := p.lookedAt && p.specifiedPackaging && p.specifiedLabel

theorem r111_75_g_mustNot :
    NeverWithout (gatedStep PackageCheck.ok) Gated.Done (Gated.Complete PackageCheck.ok) := gated_mustNot _
theorem r111_75_g_must :
    DoesWhenAllowed (gatedStep PackageCheck.ok) () Gated.Done (Gated.Complete PackageCheck.ok) := gated_must _
theorem r111_75_g_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PackageCheck.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- The five kinds of test in 111.75(h)(2). -/
inductive TestKind where
  | organoleptic | macroscopic | microscopic | chemical | otherValid
  deriving Repr, DecidableEq

structure TestMethod where
  valid : Bool              -- appropriate and scientifically valid
  kinds : List TestKind
  deriving Repr, DecidableEq

def TestMethod.ok (t : TestMethod) : Bool := t.valid && !t.kinds.isEmpty

theorem r111_75_h_mustNot :
    NeverWithout (gatedStep TestMethod.ok) Gated.Done (Gated.Complete TestMethod.ok) := gated_mustNot _
theorem r111_75_h_must :
    DoesWhenAllowed (gatedStep TestMethod.ok) () Gated.Done (Gated.Complete TestMethod.ok) := gated_must _
theorem r111_75_h_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete TestMethod.ok) :=
  gated_doNothingFails _ ⟨true, [.chemical]⟩ rfl

/-! ## 111.77 and 111.87: when a specification is not met -/

/-- A component, supplement, package, or label, and what has been decided about it. -/
structure Material where
  identityMet    : Bool   -- the component identity specification, 111.70(b)(1)
  receivedMet    : Bool   -- for product received for packaging or labeling, 111.70(f)
  otherMet       : Bool   -- all its other specifications
  fixApproved    : Bool   -- quality control approved a treatment, adjustment, or reprocessing that
                          -- will ensure quality
  used           : Bool
  rejected       : Bool
  deriving Repr, DecidableEq

/-- A decision event names who decides and whether that person performed or supervised the work the
decision is about (`madeIt`). Under the ProvenGMP baseline, nobody approves or rejects their own work. -/
inductive MaterialEvent where
  | approveFix (who : Role) (madeIt : Bool)
  | use
  | reject (who : Role) (madeIt : Bool)
  deriving Repr

/-- A failed identity, or failed received product, has no way back. Another failure has one way back:
a correction that quality control personnel approved after a material review, which may come before
or after a rejection (111.90(a) lets rejected material be reprocessed on their approval). -/
def materialStep (m : Material) : MaterialEvent → Material
  | .approveFix who madeIt =>
      if who = .qualityControlUnit ∧ madeIt = false ∧ m.identityMet = true ∧ m.receivedMet = true ∧
          m.used = false then
        { m with fixApproved := true, rejected := false } else m
  | .use =>
      if m.identityMet && m.receivedMet && (m.otherMet || m.fixApproved) && !m.rejected then
        { m with used := true } else m
  | .reject who madeIt =>
      if who = .qualityControlUnit ∧ madeIt = false ∧ m.used = false then { m with rejected := true } else m

def Used (m : Material) : Prop := m.used = true
def MayBeUsed (m : Material) : Prop :=
  m.identityMet = true ∧ m.receivedMet = true ∧ (m.otherMet = true ∨ m.fixApproved = true) ∧ m.rejected = false

/-- 111.77 must not: material is never used when its identity or its received-product specification
failed, when another specification failed with no approved correction, or after it was rejected. -/
theorem r111_77_mustNot : NeverWithout materialStep Used MayBeUsed := by
  intro m e notUsed nowUsed
  unfold Used at notUsed nowUsed
  cases e with
  | approveFix who madeIt =>
      simp only [materialStep] at nowUsed
      split at nowUsed <;> simp_all
  | use =>
      simp only [materialStep] at nowUsed
      split at nowUsed
      · next h =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
          exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
      · exact absurd nowUsed notUsed
  | reject who madeIt =>
      simp only [materialStep] at nowUsed
      split at nowUsed <;> simp_all

def Rejected (m : Material) : Prop := m.rejected = true
/-- A specification failed, nothing approved corrects it, and the material has not been used. -/
def FailedUncorrected (m : Material) : Prop :=
  (m.identityMet = false ∨ m.receivedMet = false ∨ (m.otherMet = false ∧ m.fixApproved = false)) ∧ m.used = false

/-- 111.77 must: quality control personnel reject what failed. -/
theorem r111_77_must :
    DoesWhenAllowed materialStep (.reject .qualityControlUnit false) Rejected FailedUncorrected := by
  intro m h _
  simp [materialStep, h.2, Rejected]

theorem r111_77_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := MaterialEvent)) (.reject .qualityControlUnit false) Rejected
      FailedUncorrected :=
  doNothing_fails_must _ _ _ ⟨false, true, true, false, false, false⟩ (by simp [FailedUncorrected])
    (by simp [Rejected])

/-- A wrong identity cannot be corrected: no approval changes anything. -/
theorem wrong_identity_has_no_fix (m : Material) (who : Role) (madeIt : Bool) (h : m.identityMet = false) :
    materialStep m (.approveFix who madeIt) = m := by simp [materialStep, h]

/-- 111.87: a disposition by anyone but quality control personnel changes nothing. -/
theorem only_qc_rejects (m : Material) (who : Role) (madeIt : Bool) (h : who ≠ .qualityControlUnit) :
    materialStep m (.reject who madeIt) = m := by simp [materialStep, h]
theorem only_qc_approves_fix (m : Material) (who : Role) (madeIt : Bool) (h : who ≠ .qualityControlUnit) :
    materialStep m (.approveFix who madeIt) = m := by simp [materialStep, h]

/-- D8: nobody approves a correction to, or rejects, work they performed or supervised, even when
they are quality control personnel. -/
theorem no_self_approved_fix (m : Material) (who : Role) :
    materialStep m (.approveFix who true) = m := by simp [materialStep]
theorem no_self_rejection (m : Material) (who : Role) :
    materialStep m (.reject who true) = m := by simp [materialStep]

/-- 111.90(a): rejected material that quality control personnel approve for reprocessing can come
back, and is then usable only under the approved correction. -/
theorem rejected_can_be_reprocessed :
    (materialStep ⟨true, true, false, false, false, true⟩ (.approveFix .qualityControlUnit false)).rejected
      = false := rfl

/-! ## 111.80 and 111.83: representative samples and reserve samples -/

/-- The samples collected for one supplement, 111.80(a) to (e). -/
structure SampleSet where
  incomingLots     : Bool   -- (a) each unique lot in each unique shipment
  inProcess        : Bool   -- (b)
  finishedBatch    : Bool   -- (c)
  receivesProduct  : Bool
  receivedProduct  : Bool   -- (d)
  packagedLabeled  : Bool   -- (e)
  deriving Repr, DecidableEq

def SampleSet.ok (s : SampleSet) : Bool :=
  s.incomingLots && s.inProcess && s.finishedBatch && (!s.receivesProduct || s.receivedProduct) &&
  s.packagedLabeled

theorem r111_80_mustNot :
    NeverWithout (gatedStep SampleSet.ok) Gated.Done (Gated.Complete SampleSet.ok) := gated_mustNot _
theorem r111_80_must :
    DoesWhenAllowed (gatedStep SampleSet.ok) () Gated.Done (Gated.Complete SampleSet.ok) := gated_must _
theorem r111_80_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SampleSet.ok) :=
  gated_doNothingFails _ ⟨true, true, true, false, false, true⟩ rfl

/-- The metric in 111.83(b)(4): at least twice the quantity for all the tests. -/
def TwiceNeeded (kept needed : Nat) : Prop := 2 * needed ≤ kept

instance (k n : Nat) : Decidable (TwiceNeeded k n) := by unfold TwiceNeeded; infer_instance

theorem one_short_of_twice : ¬ TwiceNeeded 59 30 := by decide

/-- A reserve sample of a packaged and labeled lot (111.83(b)). -/
structure Reserve where
  sameContainer : Bool   -- (1)
  lotNumber     : Bool   -- (2)
  unitsKept     : Nat    -- (4)
  unitsNeeded   : Nat
  deriving Repr, DecidableEq

def Reserve.ok (r : Reserve) : Bool :=
  r.sameContainer && r.lotNumber && decide (TwiceNeeded r.unitsKept r.unitsNeeded)

theorem r111_83_mustNot :
    NeverWithout (gatedStep Reserve.ok) Gated.Done (Gated.Complete Reserve.ok) := gated_mustNot _
theorem r111_83_must :
    DoesWhenAllowed (gatedStep Reserve.ok) () Gated.Done (Gated.Complete Reserve.ok) := gated_must _
theorem r111_83_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Reserve.ok) :=
  gated_doNothingFails _ ⟨true, true, 60, 30⟩ (by decide)

/-- What the retention time in 111.83(b)(3) is counted from, in months. -/
inductive SupplementBasis where
  | shelfLife (date : Nat)            -- a shelf life date is used: 1 year past it
  | lastDistribution (month : Nat)    -- none is used: 2 years from the last batch's distribution
  deriving Repr

def SupplementBasis.keepUntil : SupplementBasis → Nat
  | .shelfLife d        => d + 12
  | .lastDistribution m => m + 24

/-- The metric: something kept through month `m` was kept long enough. -/
def KeptLongEnough (b : SupplementBasis) (m : Nat) : Prop := b.keepUntil ≤ m

instance (b : SupplementBasis) (m : Nat) : Decidable (KeptLongEnough b m) := by
  unfold KeptLongEnough; infer_instance

/-- With no shelf life date, one year after distribution is not enough. -/
theorem one_year_after_shipping_is_short : ¬ KeptLongEnough (.lastDistribution 10) 22 := by decide

/-! ## 111.90: reprocessing, treatment, and in-process adjustment -/

structure Correction where
  decidedBy       : Option Role   -- who did the material review and made the decision
  deciderMadeIt   : Bool          -- the decider performed or supervised the work (D8)
  materialReview  : Bool
  scientificBasis : Bool
  permittedBy77   : Bool          -- 111.77 allows a correction for this failure
  deriving Repr, DecidableEq

def Correction.ok (c : Correction) : Bool :=
  decide (c.decidedBy = some .qualityControlUnit) && !c.deciderMadeIt && c.materialReview &&
  c.scientificBasis && c.permittedBy77

theorem r111_90_mustNot :
    NeverWithout (gatedStep Correction.ok) Gated.Done (Gated.Complete Correction.ok) := gated_mustNot _
theorem r111_90_must :
    DoesWhenAllowed (gatedStep Correction.ok) () Gated.Done (Gated.Complete Correction.ok) := gated_must _
theorem r111_90_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Correction.ok) :=
  gated_doNothingFails _ ⟨some .qualityControlUnit, false, true, true, true⟩ (by decide)

/-- Production cannot decide to rework its own batch. -/
theorem production_cannot_decide : Correction.ok ⟨some .production, false, true, true, true⟩ = false := by
  decide
/-- D8: neither can a quality control person who made or supervised the batch. -/
theorem self_review_cannot_decide :
    Correction.ok ⟨some .qualityControlUnit, true, true, true, true⟩ = false := by decide

/-- A batch that was reprocessed, or made with treated or adjusted material (111.90(c)). -/
structure CorrectedBatch where
  approvedByQc   : Bool
  meets111_123b  : Bool
  deriving Repr, DecidableEq

def CorrectedBatch.ok (b : CorrectedBatch) : Bool := b.approvedByQc && b.meets111_123b

theorem r111_90_c_mustNot :
    NeverWithout (gatedStep CorrectedBatch.ok) Gated.Done (Gated.Complete CorrectedBatch.ok) := gated_mustNot _
theorem r111_90_c_must :
    DoesWhenAllowed (gatedStep CorrectedBatch.ok) () Gated.Done (Gated.Complete CorrectedBatch.ok) := gated_must _
theorem r111_90_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CorrectedBatch.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-! ## 111.95(b): the records this subpart requires -/

/-- The six records of 111.95(b)(1) to (6). Records (2), (5) and (6) exist only when what they
document happened: the firm relies on a certificate, exempted a specification, or petitioned FDA. -/
structure SubpartERecords where
  specifications        : Bool   -- (1)
  reliesOnCertificate   : Bool
  supplierQualification : Bool   -- (2) qualification of a supplier whose certificate is relied on
  inProcessBasis        : Bool   -- (3) why the in-process specifications help ensure the result
  finishedTestBasis     : Bool   -- (4) why the selected finished batch tests are enough
  exemptedSpec          : Bool
  exemptionBasis        : Bool   -- (5) why an exempted product specification is still met
  petitioned            : Bool
  fdaResponse           : Bool   -- (6) FDA's response to the petition
  deriving Repr, DecidableEq

def SubpartERecords.ok (r : SubpartERecords) : Bool :=
  r.specifications && (!r.reliesOnCertificate || r.supplierQualification) && r.inProcessBasis &&
  r.finishedTestBasis && (!r.exemptedSpec || r.exemptionBasis) && (!r.petitioned || r.fdaResponse)

/-- 111.95(b) must not: the control system's record set is never treated as complete while one of
the six records is missing. -/
theorem r111_95_b_mustNot :
    NeverWithout (gatedStep SubpartERecords.ok) Gated.Done (Gated.Complete SubpartERecords.ok) :=
  gated_mustNot _
theorem r111_95_b_must :
    DoesWhenAllowed (gatedStep SubpartERecords.ok) () Gated.Done (Gated.Complete SubpartERecords.ok) :=
  gated_must _
theorem r111_95_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SubpartERecords.ok) :=
  gated_doNothingFails _ ⟨true, false, false, true, true, false, false, false, false⟩ rfl
/-- A firm that petitioned FDA keeps FDA's answer. -/
theorem petition_answer_kept :
    SubpartERecords.ok ⟨true, false, false, true, true, false, false, true, false⟩ = false := rfl
/-- A firm that relies on a certificate keeps the supplier's qualification. -/
theorem certificate_needs_qualification_record :
    SubpartERecords.ok ⟨true, true, false, true, true, false, false, false, false⟩ = false := rfl

end GmpRules.Part111.SubpartE
