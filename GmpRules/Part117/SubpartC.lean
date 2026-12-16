import GmpRules.Core

/-!
# 21 CFR 117.126 to 117.139: the food safety plan, hazard analysis, preventive controls, and recall plan

Part 117, Subpart C applies only to the facilities that 117.1 to 117.7 bring in (a registered food
facility that no exemption in 117.5 covers). These sections interact, so they share one model:

* **117.126** a written food safety plan, prepared or overseen by a preventive controls qualified
  individual (PCQI), implemented, and holding seven named parts.
* **117.130** a written hazard analysis for each type of food, identifying every kind of hazard and
  every way it can get in, and evaluating each hazard's severity and probability.
* **117.135** a written, implemented preventive control for every hazard that requires one; allergen
  controls that cover both cross-contact and labeling.
* **117.136 / 117.137** the only circumstances in which a manufacturer may leave an identified hazard
  to someone later in the chain, each with all its conditions, and the duty of a firm that gives a
  written assurance to keep it.
* **117.139** a written recall plan for every food with a hazard requiring a preventive control, with
  steps and a responsible person for each of the four recall actions.

Each hard rule is a checklist gate (`Gated` in `Core.lean`): the action happens only when the
checklist is complete, a complete checklist lets it happen, and a facility that never acts fails.
-/

namespace GmpRules.Part117.SubpartC
open GmpRules

/-! ## 117.126(a)(1): a written food safety plan, prepared and implemented -/

/-- The facility's state when it is about to make, process, pack, or hold a food covered by
Subpart C. -/
structure PlanInForce where
  planWritten     : Bool  -- a written food safety plan exists for the food
  planImplemented : Bool  -- and the facility is carrying it out
  deriving Repr, DecidableEq

def PlanInForce.ok (p : PlanInForce) : Bool := p.planWritten && p.planImplemented

/-- Must not: no covered food is made, processed, packed, or held without a written food safety plan
that is being implemented. -/
theorem r117_126_a1_mustNot :
    NeverWithout (gatedStep PlanInForce.ok) Gated.Done (Gated.Complete PlanInForce.ok) :=
  gated_mustNot PlanInForce.ok

theorem r117_126_a1_must :
    DoesWhenAllowed (gatedStep PlanInForce.ok) () Gated.Done (Gated.Complete PlanInForce.ok) :=
  gated_must PlanInForce.ok

theorem r117_126_a1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PlanInForce.ok) :=
  gated_doNothingFails PlanInForce.ok ⟨true, true⟩ rfl

/-- A plan that sits in a binder and is not carried out does not count. -/
example : PlanInForce.ok ⟨true, false⟩ = false := by decide

/-! ## 117.126(a)(2): prepared, or its preparation overseen, by a PCQI -/

/-- Who prepared the plan. -/
structure PlanAuthorship where
  pcqiPreparedOrOversaw : Bool  -- one or more PCQIs prepared the plan or oversaw its preparation
  pcqiNamed             : Bool  -- the plan names that person or those people
  qualificationOnFile   : Bool  -- the record shows how each one is qualified (117.3, 117.180)
  deriving Repr, DecidableEq

def PlanAuthorship.ok (a : PlanAuthorship) : Bool :=
  a.pcqiPreparedOrOversaw && a.pcqiNamed && a.qualificationOnFile

/-- Must not: no food safety plan is adopted unless a named, qualified PCQI prepared it or oversaw
its preparation. -/
theorem r117_126_a2_mustNot :
    NeverWithout (gatedStep PlanAuthorship.ok) Gated.Done (Gated.Complete PlanAuthorship.ok) :=
  gated_mustNot PlanAuthorship.ok

theorem r117_126_a2_must :
    DoesWhenAllowed (gatedStep PlanAuthorship.ok) () Gated.Done (Gated.Complete PlanAuthorship.ok) :=
  gated_must PlanAuthorship.ok

theorem r117_126_a2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PlanAuthorship.ok) :=
  gated_doNothingFails PlanAuthorship.ok ⟨true, true, true⟩ rfl

/-- A plan bought as a template and signed by someone with no PCQI qualification is refused. -/
example : PlanAuthorship.ok ⟨false, true, false⟩ = false := by decide

/-! ## 117.126(b): the seven parts of the plan -/

/-- One part of the plan: included, recorded as not required (with or without a written reason,
for example 117.140 or 117.405 lifting the duty), or missing. -/
inductive Part where
  | included
  | notRequired (reasonWritten : Bool)
  | missing
  deriving Repr, DecidableEq

def Part.ok : Part → Bool
  | .included => true
  | .notRequired r => r
  | .missing => false

/-- The contents of the written food safety plan. The hazard analysis is always required (117.130(a)(2)
says it is written whatever its outcome), so it is a plain yes or no. -/
structure PlanContents where
  hazardAnalysis     : Bool  -- (1) 117.130(a)(2)
  preventiveControls : Part  -- (2) 117.135(b)
  supplyChainProgram : Part  -- (3) subpart G
  recallPlan         : Part  -- (4) 117.139(a)
  monitoring         : Part  -- (5) 117.145(a)
  correctiveActions  : Part  -- (6) 117.150(a)(1)
  verification       : Part  -- (7) 117.165(b)
  deriving Repr, DecidableEq

def PlanContents.ok (c : PlanContents) : Bool :=
  c.hazardAnalysis && c.preventiveControls.ok && c.supplyChainProgram.ok && c.recallPlan.ok &&
  c.monitoring.ok && c.correctiveActions.ok && c.verification.ok

/-- Must not: no food safety plan is adopted with a part missing, or with a part left out and no
written reason why it is not required. -/
theorem r117_126_b_mustNot :
    NeverWithout (gatedStep PlanContents.ok) Gated.Done (Gated.Complete PlanContents.ok) :=
  gated_mustNot PlanContents.ok

theorem r117_126_b_must :
    DoesWhenAllowed (gatedStep PlanContents.ok) () Gated.Done (Gated.Complete PlanContents.ok) :=
  gated_must PlanContents.ok

theorem r117_126_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PlanContents.ok) :=
  gated_doNothingFails PlanContents.ok
    ⟨true, .included, .included, .included, .included, .included, .included⟩ rfl

/-- A plan without its hazard analysis is never complete, whatever else it holds. -/
theorem no_hazard_analysis_no_plan (p s r m c v : Part) :
    PlanContents.ok ⟨false, p, s, r, m, c, v⟩ = false := by
  simp [PlanContents.ok]

/-- Leaving out the supply-chain program with no written reason fails. -/
example : PlanContents.ok
    ⟨true, .included, .notRequired false, .included, .included, .included, .included⟩ = false := by
  decide

/-! ## 117.130: the hazard analysis -/

/-- 117.130(a)(2): the hazard analysis is written, whatever it found. -/
structure WrittenAnalysis where
  written                 : Bool
  foundHazardsRequiringPC : Bool  -- the outcome: did it find any hazard requiring a preventive control?
  deriving Repr, DecidableEq

def WrittenAnalysis.ok (w : WrittenAnalysis) : Bool := w.written

theorem r117_130_a2_mustNot :
    NeverWithout (gatedStep WrittenAnalysis.ok) Gated.Done (Gated.Complete WrittenAnalysis.ok) :=
  gated_mustNot WrittenAnalysis.ok

theorem r117_130_a2_must :
    DoesWhenAllowed (gatedStep WrittenAnalysis.ok) () Gated.Done (Gated.Complete WrittenAnalysis.ok) :=
  gated_must WrittenAnalysis.ok

theorem r117_130_a2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete WrittenAnalysis.ok) :=
  gated_doNothingFails WrittenAnalysis.ok ⟨true, false⟩ rfl

/-- An analysis that found nothing still has to be written: an unwritten "no hazards" never counts. -/
theorem written_regardless_of_outcome (outcome : Bool) :
    WrittenAnalysis.ok ⟨false, outcome⟩ = false := rfl

/-- 117.130(b): the hazard identification considers every kind of hazard and every way in. -/
structure Identification where
  biological    : Bool  -- (b)(1)(i), including parasites and environmental and other pathogens
  chemical      : Bool  -- (b)(1)(ii), including radiological, residues, toxins, allergens, additives
  physical      : Bool  -- (b)(1)(iii), such as stones, glass, and metal
  natural       : Bool  -- (b)(2)(i) hazards that occur naturally
  unintentional : Bool  -- (b)(2)(ii) hazards introduced unintentionally
  economicGain  : Bool  -- (b)(2)(iii) hazards introduced on purpose for economic gain
  deriving Repr, DecidableEq

def Identification.ok (i : Identification) : Bool :=
  i.biological && i.chemical && i.physical && i.natural && i.unintentional && i.economicGain

theorem r117_130_b_mustNot :
    NeverWithout (gatedStep Identification.ok) Gated.Done (Gated.Complete Identification.ok) :=
  gated_mustNot Identification.ok

theorem r117_130_b_must :
    DoesWhenAllowed (gatedStep Identification.ok) () Gated.Done (Gated.Complete Identification.ok) :=
  gated_must Identification.ok

theorem r117_130_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Identification.ok) :=
  gated_doNothingFails Identification.ok ⟨true, true, true, true, true, true⟩ rfl

/-- An identification that never asked about economically motivated adulteration is incomplete. -/
example : Identification.ok ⟨true, true, true, true, true, false⟩ = false := by decide

/-- 117.130(c)(1)(i): each identified hazard is evaluated for severity and for probability without
preventive controls. -/
structure Evaluation where
  severityAssessed    : Bool
  probabilityAssessed : Bool  -- the probability it occurs in the absence of preventive controls
  deriving Repr, DecidableEq

def Evaluation.ok (e : Evaluation) : Bool := e.severityAssessed && e.probabilityAssessed

theorem r117_130_c1i_mustNot :
    NeverWithout (gatedStep Evaluation.ok) Gated.Done (Gated.Complete Evaluation.ok) :=
  gated_mustNot Evaluation.ok

theorem r117_130_c1i_must :
    DoesWhenAllowed (gatedStep Evaluation.ok) () Gated.Done (Gated.Complete Evaluation.ok) :=
  gated_must Evaluation.ok

theorem r117_130_c1i_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Evaluation.ok) :=
  gated_doNothingFails Evaluation.ok ⟨true, true⟩ rfl

/-- 117.130(c)(1)(ii): environmental pathogens are evaluated whenever a ready-to-eat food is exposed
before packaging and gets no step that significantly minimizes the pathogen afterwards. -/
structure EnvPathogens where
  readyToEatExposed : Bool  -- a ready-to-eat food is exposed to the environment before packaging
  noLethalControl   : Bool  -- the packaged food gets no treatment or control that significantly minimizes the pathogen
  evaluated         : Bool  -- environmental pathogens are evaluated in the hazard evaluation
  deriving Repr, DecidableEq

def EnvPathogens.ok (e : EnvPathogens) : Bool :=
  !(e.readyToEatExposed && e.noLethalControl) || e.evaluated

theorem r117_130_c1ii_mustNot :
    NeverWithout (gatedStep EnvPathogens.ok) Gated.Done (Gated.Complete EnvPathogens.ok) :=
  gated_mustNot EnvPathogens.ok

theorem r117_130_c1ii_must :
    DoesWhenAllowed (gatedStep EnvPathogens.ok) () Gated.Done (Gated.Complete EnvPathogens.ok) :=
  gated_must EnvPathogens.ok

theorem r117_130_c1ii_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete EnvPathogens.ok) :=
  gated_doNothingFails EnvPathogens.ok ⟨true, true, true⟩ rfl

/-- Sliced deli meat exposed after cooking and packed with no later kill step: the evaluation must
cover environmental pathogens such as Listeria. -/
example : EnvPathogens.ok ⟨true, true, false⟩ = false := by decide

/-- 117.130(c)(2): the ten factors the evaluation considers. -/
structure Factors where
  formulation      : Bool
  facilityEquipment : Bool
  rawMaterials     : Bool
  transportation   : Bool
  processing       : Bool
  packagingLabeling : Bool
  storageDistribution : Bool
  intendedUse      : Bool
  sanitationHygiene : Bool
  otherFactors     : Bool  -- the firm asked whether other factors (such as weather) matter, and recorded the answer
  deriving Repr, DecidableEq

def Factors.ok (f : Factors) : Bool :=
  f.formulation && f.facilityEquipment && f.rawMaterials && f.transportation && f.processing &&
  f.packagingLabeling && f.storageDistribution && f.intendedUse && f.sanitationHygiene && f.otherFactors

theorem r117_130_c2_mustNot :
    NeverWithout (gatedStep Factors.ok) Gated.Done (Gated.Complete Factors.ok) :=
  gated_mustNot Factors.ok

theorem r117_130_c2_must :
    DoesWhenAllowed (gatedStep Factors.ok) () Gated.Done (Gated.Complete Factors.ok) :=
  gated_must Factors.ok

theorem r117_130_c2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Factors.ok) :=
  gated_doNothingFails Factors.ok ⟨true, true, true, true, true, true, true, true, true, true⟩ rfl

/-- The whole hazard analysis for one type of food. -/
structure HazardAnalysis where
  writing        : WrittenAnalysis
  identification : Identification
  evaluation     : Evaluation
  envPathogens   : EnvPathogens
  factors        : Factors
  deriving Repr, DecidableEq

def HazardAnalysis.complete (h : HazardAnalysis) : Bool :=
  h.writing.ok && h.identification.ok && h.evaluation.ok && h.envPathogens.ok && h.factors.ok

/-- 117.130(a)(1): a type of food is made, processed, packed, or held only when a complete hazard
analysis covers that type. -/
structure FoodTypeCovered where
  coversThisType : Bool
  analysis       : HazardAnalysis
  deriving Repr, DecidableEq

def FoodTypeCovered.ok (f : FoodTypeCovered) : Bool := f.coversThisType && f.analysis.complete

theorem r117_130_a1_mustNot :
    NeverWithout (gatedStep FoodTypeCovered.ok) Gated.Done (Gated.Complete FoodTypeCovered.ok) :=
  gated_mustNot FoodTypeCovered.ok

theorem r117_130_a1_must :
    DoesWhenAllowed (gatedStep FoodTypeCovered.ok) () Gated.Done (Gated.Complete FoodTypeCovered.ok) :=
  gated_must FoodTypeCovered.ok

theorem r117_130_a1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete FoodTypeCovered.ok) :=
  gated_doNothingFails FoodTypeCovered.ok
    ⟨true, ⟨⟨true, false⟩, ⟨true, true, true, true, true, true⟩, ⟨true, true⟩, ⟨false, false, false⟩,
      ⟨true, true, true, true, true, true, true, true, true, true⟩⟩⟩ rfl

/-- A new product line added to the plant and not yet in the hazard analysis does not start, however
good the analysis of the other products is. -/
theorem uncovered_type_does_not_start (h : HazardAnalysis) :
    FoodTypeCovered.ok ⟨false, h⟩ = false := rfl

/-! ## 117.135 and 117.136: a control for every hazard that requires one, or a 117.136 circumstance -/

/-- The circumstances of 117.136(a) in which a manufacturer/processor may leave an identified hazard
to a later step, each with every condition the regulation attaches to it. `assuranceAgeDays` is the
age of the customer's latest written assurance; "annually" is read strictly as at most 365 days. -/
inductive Reliance where
  | none
  /-- (a)(1): the food could not be consumed without an appropriate control. -/
  | cannotBeConsumedWithoutControl (determinedAndDocumented : Bool)
  /-- (a)(2): a customer subject to Subpart C controls the hazard. -/
  | customerSubject (disclosed : Bool) (assuranceAgeDays : Nat) (assuranceNamesProcedures : Bool)
  /-- (a)(3): a customer not subject to Subpart C follows applicable food safety requirements. -/
  | customerNotSubject (disclosed : Bool) (assuranceAgeDays : Nat)
  /-- (a)(4): a later entity in the chain controls the hazard; the customer passes the disclosure on
  and sells only to an entity that agrees in writing. -/
  | laterEntity (disclosed : Bool) (assuranceAgeDays : Nat) (customerWillDisclose : Bool)
      (customerSellsOnlyToAgreeingEntity : Bool)
  /-- (a)(5): the firm's own system ensures control at a later distribution step. -/
  | ownSystem (established : Bool) (documented : Bool) (implemented : Bool) (implementationDocumented : Bool)
  deriving Repr, DecidableEq

def Reliance.ok : Reliance → Bool
  | .none => false
  | .cannotBeConsumedWithoutControl d => d
  | .customerSubject d age named => d && decide (age ≤ 365) && named
  | .customerNotSubject d age => d && decide (age ≤ 365)
  | .laterEntity d age passOn onlyAgreeing => d && decide (age ≤ 365) && passOn && onlyAgreeing
  | .ownSystem e doc i iDoc => e && doc && i && iDoc

/-- One hazard in one food, as the facility is about to make, process, pack, or hold the food. -/
structure HazardDecision where
  requiresPC   : Bool  -- the hazard analysis found it requires a preventive control
  identified   : Bool  -- a preventive control for it is identified
  written      : Bool  -- the control is written (117.135(b))
  implemented  : Bool  -- the control is in operation
  reliance     : Reliance  -- or a 117.136 circumstance, with all its conditions
  manufacturer : Bool  -- the facility manufactures or processes this food (not one that only packs or holds it)
  deriving Repr, DecidableEq

/-- The 117.136 circumstances are open only to a manufacturer/processor. A facility that only packs
or holds the food needs its own control for every hazard that requires one. -/
def HazardDecision.ok (h : HazardDecision) : Bool :=
  !h.requiresPC || (h.identified && h.written && h.implemented) || (h.manufacturer && h.reliance.ok)

/-- Must not (117.135(a)(1)): no food is made, processed, packed, or held while a hazard requiring a
preventive control has no identified, written, and implemented control, unless the facility is a
manufacturer/processor and a 117.136 circumstance applies with all its conditions. -/
theorem r117_135_a1_mustNot :
    NeverWithout (gatedStep HazardDecision.ok) Gated.Done (Gated.Complete HazardDecision.ok) :=
  gated_mustNot HazardDecision.ok

theorem r117_135_a1_must :
    DoesWhenAllowed (gatedStep HazardDecision.ok) () Gated.Done (Gated.Complete HazardDecision.ok) :=
  gated_must HazardDecision.ok

theorem r117_135_a1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete HazardDecision.ok) :=
  gated_doNothingFails HazardDecision.ok ⟨true, true, true, true, .none, false⟩ rfl

/-- A control that exists only in someone's head (identified and run, never written) does not count. -/
theorem unwritten_control_fails (i impl m : Bool) :
    HazardDecision.ok ⟨true, i, false, impl, .none, m⟩ = false := by
  cases i <;> cases impl <;> cases m <;> rfl

/-- 117.136(a): with no control in place, the hazard may be left to a later step only by a
manufacturer/processor, through one of the five circumstances, with all its conditions. The theorems
are the same gate, read from the 117.136 side. -/
theorem r117_136_a_mustNot :
    NeverWithout (gatedStep HazardDecision.ok) Gated.Done (Gated.Complete HazardDecision.ok) :=
  r117_135_a1_mustNot

theorem r117_136_a_must :
    DoesWhenAllowed (gatedStep HazardDecision.ok) () Gated.Done (Gated.Complete HazardDecision.ok) :=
  r117_135_a1_must

theorem r117_136_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete HazardDecision.ok) :=
  gated_doNothingFails HazardDecision.ok ⟨true, false, false, false, .customerNotSubject true 30, true⟩ rfl

/-- A facility that only packs or holds the food can never leave a hazard uncontrolled on a
customer's assurance or any other 117.136 circumstance, however complete its paperwork. -/
theorem packer_or_holder_cannot_rely (r : Reliance) :
    HazardDecision.ok ⟨true, false, false, false, r, false⟩ = false := by
  simp [HazardDecision.ok]

/-- An assurance more than a year old covers nothing, whatever else is in order. -/
theorem stale_assurance_fails (age : Nat) (h : 365 < age) (named m : Bool) :
    HazardDecision.ok ⟨true, false, false, false, .customerSubject true age named, m⟩ = false := by
  have : decide (age ≤ 365) = false := by simp; omega
  simp [HazardDecision.ok, Reliance.ok, this]

/-- Shipping without the "not processed to control [hazard]" disclosure breaks every customer route. -/
theorem no_disclosure_fails (age : Nat) (m : Bool) :
    HazardDecision.ok ⟨true, false, false, false, .customerNotSubject false age, m⟩ = false := by
  simp [HazardDecision.ok, Reliance.ok]

/-- 117.136(b): a circumstance that is not documented is not a circumstance. Each route's record is
one of its conditions, so an undocumented route fails. -/
theorem undocumented_determination_fails (m : Bool) :
    HazardDecision.ok ⟨true, false, false, false, .cannotBeConsumedWithoutControl false, m⟩ = false := by
  cases m <;> rfl

theorem undocumented_system_fails (e i m : Bool) :
    HazardDecision.ok ⟨true, false, false, false, .ownSystem e false i false, m⟩ = false := by
  cases e <;> cases i <;> cases m <;> rfl

/-! ## 117.135(b): preventive controls are written -/

/-- A preventive control about to be entered in the food safety plan as in force. -/
structure ControlRecord where
  written : Bool
  inPlan  : Bool  -- the written control is part of the food safety plan (117.126(b)(2))
  deriving Repr, DecidableEq

def ControlRecord.ok (c : ControlRecord) : Bool := c.written && c.inPlan

theorem r117_135_b_mustNot :
    NeverWithout (gatedStep ControlRecord.ok) Gated.Done (Gated.Complete ControlRecord.ok) :=
  gated_mustNot ControlRecord.ok

theorem r117_135_b_must :
    DoesWhenAllowed (gatedStep ControlRecord.ok) () Gated.Done (Gated.Complete ControlRecord.ok) :=
  gated_must ControlRecord.ok

theorem r117_135_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ControlRecord.ok) :=
  gated_doNothingFails ControlRecord.ok ⟨true, true⟩ rfl

/-! ## 117.135(c)(1): process controls name their parameters and their limits -/

/-- What a process control (for example a cook, acidification, irradiation, or refrigeration step)
holds when it is put in the plan. A process control always names the parameters that control the
hazard. Its maximum or minimum values are included, or recorded as not fitting that control, and
only the PCQI's written reason makes that acceptable. -/
structure ProcessControlContents where
  parameters : Bool  -- (i) the parameters associated with the control of the hazard
  limits     : Part  -- (ii) the maximum or minimum value, or combination of values, for each parameter
  deriving Repr, DecidableEq

def ProcessControlContents.ok (c : ProcessControlContents) : Bool := c.parameters && c.limits.ok

/-- Must not: no process control is put in the plan without its parameters, and without its limits
or the PCQI's written reason why a limit does not fit it. -/
theorem r117_135_c1_mustNot :
    NeverWithout (gatedStep ProcessControlContents.ok) Gated.Done
      (Gated.Complete ProcessControlContents.ok) :=
  gated_mustNot ProcessControlContents.ok

theorem r117_135_c1_must :
    DoesWhenAllowed (gatedStep ProcessControlContents.ok) () Gated.Done
      (Gated.Complete ProcessControlContents.ok) :=
  gated_must ProcessControlContents.ok

theorem r117_135_c1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done
      (Gated.Complete ProcessControlContents.ok) :=
  gated_doNothingFails ProcessControlContents.ok ⟨true, .included⟩ rfl

/-- A cook step that names time and temperature but sets no critical limit, and gives no written
reason, is refused. -/
theorem cook_step_without_limit_fails :
    ProcessControlContents.ok ⟨true, .notRequired false⟩ = false := rfl

/-! ## 117.135(c)(3): sanitation controls cover both of their parts -/

/-- The sanitation controls, where the hazard analysis calls for them. Each part is included, or
recorded as not fitting the facility and the food with a written reason. -/
structure SanitationContents where
  foodContactSurfaces : Part  -- (i) cleanliness of food-contact surfaces, including utensils and equipment
  crossContact        : Part  -- (ii) prevention of allergen cross-contact and of cross-contamination
  deriving Repr, DecidableEq

def SanitationContents.ok (s : SanitationContents) : Bool :=
  s.foodContactSurfaces.ok && s.crossContact.ok

theorem r117_135_c3_mustNot :
    NeverWithout (gatedStep SanitationContents.ok) Gated.Done (Gated.Complete SanitationContents.ok) :=
  gated_mustNot SanitationContents.ok

theorem r117_135_c3_must :
    DoesWhenAllowed (gatedStep SanitationContents.ok) () Gated.Done
      (Gated.Complete SanitationContents.ok) :=
  gated_must SanitationContents.ok

theorem r117_135_c3_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SanitationContents.ok) :=
  gated_doNothingFails SanitationContents.ok ⟨.included, .included⟩ rfl

/-- Cleaning the surfaces while saying nothing about cross-contact, with no written reason, fails. -/
example : SanitationContents.ok ⟨.included, .missing⟩ = false := by decide

/-! ## 117.140(a): the management components of each preventive control -/

/-- The management components of one preventive control (other than the supply-chain program, which
117.140(b) covers, and the recall plan, which 117.140(c) leaves out). Each is included, or recorded
as not fitting that control with a written reason. -/
structure ManagementComponents where
  monitoring        : Part  -- (1) 117.145
  correctiveActions : Part  -- (2) 117.150
  verification      : Part  -- (3) 117.155
  deriving Repr, DecidableEq

def ManagementComponents.ok (m : ManagementComponents) : Bool :=
  m.monitoring.ok && m.correctiveActions.ok && m.verification.ok

theorem r117_140_a_mustNot :
    NeverWithout (gatedStep ManagementComponents.ok) Gated.Done
      (Gated.Complete ManagementComponents.ok) :=
  gated_mustNot ManagementComponents.ok

theorem r117_140_a_must :
    DoesWhenAllowed (gatedStep ManagementComponents.ok) () Gated.Done
      (Gated.Complete ManagementComponents.ok) :=
  gated_must ManagementComponents.ok

theorem r117_140_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done
      (Gated.Complete ManagementComponents.ok) :=
  gated_doNothingFails ManagementComponents.ok ⟨.included, .included, .included⟩ rfl

/-- A control with no monitoring and no written reason for leaving it out is refused. -/
example : ManagementComponents.ok ⟨.missing, .included, .included⟩ = false := by decide

/-! ## 117.140(b): the management components of the supply-chain program -/

/-- The management components of the supply-chain program. Each is included, or recorded as not
fitting the hazard the supplier controls, with a written reason. -/
structure SupplyChainComponents where
  correctiveActions : Part  -- (1) 117.150, taking into account the nature of any supplier non-conformance
  recordsReview     : Part  -- (2) 117.165(a)(4)
  reanalysis        : Part  -- (3) 117.170
  deriving Repr, DecidableEq

def SupplyChainComponents.ok (s : SupplyChainComponents) : Bool :=
  s.correctiveActions.ok && s.recordsReview.ok && s.reanalysis.ok

theorem r117_140_b_mustNot :
    NeverWithout (gatedStep SupplyChainComponents.ok) Gated.Done
      (Gated.Complete SupplyChainComponents.ok) :=
  gated_mustNot SupplyChainComponents.ok

theorem r117_140_b_must :
    DoesWhenAllowed (gatedStep SupplyChainComponents.ok) () Gated.Done
      (Gated.Complete SupplyChainComponents.ok) :=
  gated_must SupplyChainComponents.ok

theorem r117_140_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done
      (Gated.Complete SupplyChainComponents.ok) :=
  gated_doNothingFails SupplyChainComponents.ok ⟨.included, .included, .included⟩ rfl

/-! ## 117.135(c)(2): food allergen controls -/

/-- The facility's allergen controls, when an allergen is a hazard requiring a preventive control. -/
structure AllergenControls where
  allergenHazard     : Bool  -- the hazard analysis found an allergen hazard requiring a control
  crossContact       : Bool  -- procedures protect food from allergen cross-contact
  storageHandlingUse : Bool  -- and they cover storage, handling, and use
  labeling           : Bool  -- procedures for labeling the finished food
  notMisbranded403w  : Bool  -- and they make sure the label declares the allergens (FD&C Act 403(w))
  deriving Repr, DecidableEq

def AllergenControls.ok (a : AllergenControls) : Bool :=
  !a.allergenHazard || (a.crossContact && a.storageHandlingUse && a.labeling && a.notMisbranded403w)

theorem r117_135_c2_mustNot :
    NeverWithout (gatedStep AllergenControls.ok) Gated.Done (Gated.Complete AllergenControls.ok) :=
  gated_mustNot AllergenControls.ok

theorem r117_135_c2_must :
    DoesWhenAllowed (gatedStep AllergenControls.ok) () Gated.Done (Gated.Complete AllergenControls.ok) :=
  gated_must AllergenControls.ok

theorem r117_135_c2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AllergenControls.ok) :=
  gated_doNothingFails AllergenControls.ok ⟨true, true, true, true, true⟩ rfl

/-- A plant that keeps peanuts apart perfectly but never checks the label still fails. -/
example : AllergenControls.ok ⟨true, true, true, false, false⟩ = false := by decide

/-! ## 117.137: a firm that gives a written assurance keeps it -/

/-- A lot the facility received under a written assurance it gave under 117.136(a)(2), (3) or (4),
about to leave the facility's control (sold, shipped, or used). -/
structure AssuredLot where
  underAssurance     : Bool  -- the facility gave a written assurance covering this food
  actedConsistently  : Bool  -- it did what the assurance says (the identified procedures, the disclosure, the onward agreement)
  actionsDocumented  : Bool  -- and documented those actions
  deriving Repr, DecidableEq

def AssuredLot.ok (a : AssuredLot) : Bool :=
  !a.underAssurance || (a.actedConsistently && a.actionsDocumented)

theorem r117_137_mustNot :
    NeverWithout (gatedStep AssuredLot.ok) Gated.Done (Gated.Complete AssuredLot.ok) :=
  gated_mustNot AssuredLot.ok

theorem r117_137_must :
    DoesWhenAllowed (gatedStep AssuredLot.ok) () Gated.Done (Gated.Complete AssuredLot.ok) :=
  gated_must AssuredLot.ok

theorem r117_137_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AssuredLot.ok) :=
  gated_doNothingFails AssuredLot.ok ⟨true, true, true⟩ rfl

/-- Doing the kill step but keeping no record of it does not satisfy 117.137. -/
example : AssuredLot.ok ⟨true, true, false⟩ = false := by decide

/-! ## 117.139: the recall plan -/

/-- 117.139(a): a food with a hazard requiring a preventive control is distributed only when a written
recall plan for it exists. -/
structure RecallCover where
  hazardRequiringPC : Bool
  writtenRecallPlan : Bool  -- a written recall plan covers this food
  deriving Repr, DecidableEq

def RecallCover.ok (r : RecallCover) : Bool := !r.hazardRequiringPC || r.writtenRecallPlan

theorem r117_139_a_mustNot :
    NeverWithout (gatedStep RecallCover.ok) Gated.Done (Gated.Complete RecallCover.ok) :=
  gated_mustNot RecallCover.ok

theorem r117_139_a_must :
    DoesWhenAllowed (gatedStep RecallCover.ok) () Gated.Done (Gated.Complete RecallCover.ok) :=
  gated_must RecallCover.ok

theorem r117_139_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RecallCover.ok) :=
  gated_doNothingFails RecallCover.ok ⟨true, true⟩ rfl

/-- One recall procedure: the steps, and who takes them. -/
structure Procedure where
  stepsDescribed         : Bool
  responsibilityAssigned : Bool
  deriving Repr, DecidableEq

def Procedure.ok (p : Procedure) : Bool := p.stepsDescribed && p.responsibilityAssigned

/-- 117.139(b): the four procedures of the recall plan. -/
structure RecallPlan where
  notifyConsignees     : Procedure
  returnOrDisposalInfo : Bool  -- the notice tells consignees how to return or dispose of the food
  notifyPublic         : Procedure
  effectivenessChecks  : Procedure
  disposal             : Procedure
  deriving Repr, DecidableEq

def RecallPlan.ok (r : RecallPlan) : Bool :=
  r.notifyConsignees.ok && r.returnOrDisposalInfo && r.notifyPublic.ok && r.effectivenessChecks.ok &&
  r.disposal.ok

theorem r117_139_b_mustNot :
    NeverWithout (gatedStep RecallPlan.ok) Gated.Done (Gated.Complete RecallPlan.ok) :=
  gated_mustNot RecallPlan.ok

theorem r117_139_b_must :
    DoesWhenAllowed (gatedStep RecallPlan.ok) () Gated.Done (Gated.Complete RecallPlan.ok) :=
  gated_must RecallPlan.ok

theorem r117_139_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RecallPlan.ok) :=
  gated_doNothingFails RecallPlan.ok ⟨⟨true, true⟩, true, ⟨true, true⟩, ⟨true, true⟩, ⟨true, true⟩⟩ rfl

/-- A plan that describes the steps but never says who takes them is refused. -/
example : RecallPlan.ok ⟨⟨true, false⟩, true, ⟨true, true⟩, ⟨true, true⟩, ⟨true, true⟩⟩ = false := by
  decide

end GmpRules.Part117.SubpartC
