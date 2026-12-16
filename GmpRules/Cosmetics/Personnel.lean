import GmpRules.Core

/-!
# Cosmetics baseline: people (topic `cosmetics.personnel`)

FDA has not yet written its cosmetics GMP rule. These rules carry the strict readings of the drug
and supplement personnel rules (21 CFR 211.22, 211.25, 211.28, 211.34; 111.10 to 111.14) over to a
cosmetics plant, in ProvenGMP's own words. Each is a checklist gate (`Core.lean`): the action
(assigning work, approving a product, entering the production area) happens only when every item
on its checklist holds, and a complete checklist really lets it happen, so a plant that does
nothing does not pass.
-/

namespace GmpRules.Cosmetics.Personnel
open GmpRules

/-! ## Responsibilities in writing -/

/-- A responsibility given to a person or a role. -/
structure Responsibility where
  writtenInJobDescription : Bool
  personNamed             : Bool  -- a named person (or a named deputy) holds it
  deriving Repr, DecidableEq

def Responsibility.ok (r : Responsibility) : Bool := r.writtenInJobDescription && r.personNamed

theorem responsibility_mustNot :
    NeverWithout (gatedStep Responsibility.ok) Gated.Done (Gated.Complete Responsibility.ok) := gated_mustNot _
theorem responsibility_must :
    DoesWhenAllowed (gatedStep Responsibility.ok) () Gated.Done (Gated.Complete Responsibility.ok) := gated_must _
theorem responsibility_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Responsibility.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-! ## The quality decision maker is independent of the work (D8) -/

/-- One approve-or-reject decision on a raw material, a batch, or a finished product. -/
structure QualityDecision where
  byQualityRole               : Bool  -- the person is a member of the firm's designated quality function
  deciderPerformedOrSupervised : Bool -- the person made, packed or supervised that work
  deriving Repr, DecidableEq

def QualityDecision.ok (d : QualityDecision) : Bool := d.byQualityRole && !d.deciderPerformedOrSupervised

theorem independence_mustNot :
    NeverWithout (gatedStep QualityDecision.ok) Gated.Done (Gated.Complete QualityDecision.ok) := gated_mustNot _
theorem independence_must :
    DoesWhenAllowed (gatedStep QualityDecision.ok) () Gated.Done (Gated.Complete QualityDecision.ok) := gated_must _
theorem independence_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete QualityDecision.ok) :=
  gated_doNothingFails _ ⟨true, false⟩ rfl

/-- Approving your own batch never counts, even as a member of the quality function. -/
theorem own_work_never_approved : QualityDecision.ok ⟨true, true⟩ = false := by decide

/-! ## Qualified and trained before the work -/

/-- What must be true before a person is assigned an operation. -/
structure Assignment where
  qualifiedBasisOnFile : Bool  -- education, training or experience, decided and recorded
  trainedInOperation   : Bool
  trainedInGmp         : Bool  -- GMP and the written procedures for that work
  hygieneTrained       : Bool
  healthReportBriefed  : Bool  -- told to report health conditions (before ANY work)
  trainingRecorded     : Bool  -- date, subject, trainee and trainer on record
  gmpRefresherCurrent  : Bool  -- the firm's refresher interval has not run out
  deriving Repr, DecidableEq

def Assignment.ok (a : Assignment) : Bool :=
  a.qualifiedBasisOnFile && a.trainedInOperation && a.trainedInGmp && a.hygieneTrained &&
    a.healthReportBriefed && a.trainingRecorded && a.gmpRefresherCurrent

theorem assignment_mustNot :
    NeverWithout (gatedStep Assignment.ok) Gated.Done (Gated.Complete Assignment.ok) := gated_mustNot _
theorem assignment_must :
    DoesWhenAllowed (gatedStep Assignment.ok) () Gated.Done (Gated.Complete Assignment.ok) := gated_must _
theorem assignment_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Assignment.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true⟩ rfl

/-- Training in the operation without GMP training is not enough, and training with no record
does not count. -/
theorem half_training_fails :
    Assignment.ok ⟨true, true, false, true, true, true, true⟩ = false ∧
    Assignment.ok ⟨true, true, true, true, true, false, true⟩ = false := by decide

/-- GMP refresher training: due when the days since the last session exceed the firm's own
interval, for ANY interval the firm writes in its SOP. -/
def RefresherCurrent (interval daysSince : Nat) : Bool := decide (daysSince ≤ interval)

/-- Whatever interval the firm picks, one day past it the person is no longer current. -/
theorem refresher_lapses (interval : Nat) : RefresherCurrent interval (interval + 1) = false := by
  simp [RefresherCurrent]

/-- Supervisors: a person supervises only when qualified to supervise (not only to do the work). -/
structure SupervisorAssignment where
  qualifiedForWork        : Bool
  qualifiedToSupervise    : Bool
  deriving Repr, DecidableEq

def SupervisorAssignment.ok (s : SupervisorAssignment) : Bool := s.qualifiedForWork && s.qualifiedToSupervise

/-- An operation about to run (or go on running): it has a supervisor only when a person who passed
the supervisor gate above is assigned to it and on duty. -/
structure OperationStart where
  qualifiedSupervisorOnDuty : Bool  -- a qualified supervisor is assigned to this operation and present
  deriving Repr, DecidableEq

def OperationStart.ok (o : OperationStart) : Bool := o.qualifiedSupervisorOnDuty

/-- Must not: nobody is made supervisor who is not qualified both for the work and to supervise,
and no operation runs without a qualified supervisor on duty. -/
theorem supervisor_mustNot :
    NeverWithout (gatedStep SupervisorAssignment.ok) Gated.Done (Gated.Complete SupervisorAssignment.ok) ∧
    NeverWithout (gatedStep OperationStart.ok) Gated.Done (Gated.Complete OperationStart.ok) :=
  ⟨gated_mustNot _, gated_mustNot _⟩

/-- Must: a person qualified for the work and to supervise can be made supervisor, and an operation
with a qualified supervisor on duty can run. -/
theorem supervisor_must :
    DoesWhenAllowed (gatedStep SupervisorAssignment.ok) () Gated.Done (Gated.Complete SupervisorAssignment.ok) ∧
    DoesWhenAllowed (gatedStep OperationStart.ok) () Gated.Done (Gated.Complete OperationStart.ok) :=
  ⟨gated_must _, gated_must _⟩

/-- A plant that never appoints a supervisor, or never runs a supervised operation, fails the must. -/
theorem supervisor_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SupervisorAssignment.ok) ∧
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete OperationStart.ok) :=
  ⟨gated_doNothingFails _ ⟨true, true⟩ rfl, gated_doNothingFails _ ⟨true⟩ rfl⟩

/-- An operation whose supervisor is away, with no qualified supervisor assigned in their place,
does not run. -/
theorem unsupervised_operation_blocked : OperationStart.ok ⟨false⟩ = false := by decide

/-! ## Health -/

/-- A person's health, for work where product, raw materials or contact surfaces are exposed. -/
structure Health where
  conditionPresent : Bool  -- illness, infection, open lesion or other condition that could contaminate
  medicallyCleared : Bool  -- competent medical personnel judged it no risk to the product
  deriving Repr, DecidableEq

/-- Back on exposed-product work only when the condition is gone, or a medical clearance says it
puts the product at no risk: the two routes of 211.28(d) (D9). -/
def Health.ok (h : Health) : Bool := !h.conditionPresent || h.medicallyCleared

theorem health_mustNot :
    NeverWithout (gatedStep Health.ok) Gated.Done (Gated.Complete Health.ok) := gated_mustNot _
theorem health_must :
    DoesWhenAllowed (gatedStep Health.ok) () Gated.Done (Gated.Complete Health.ok) := gated_must _
theorem health_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Health.ok) :=
  gated_doNothingFails _ ⟨false, false⟩ rfl

/-- A supervisor's say-so is not a medical clearance. -/
theorem condition_without_clearance_blocks : Health.ok ⟨true, false⟩ = false := by decide

/-! ## Hygiene and dress at the door of the production area -/

/-- What must hold before someone enters an area where product is exposed. -/
structure Entry where
  cleanSuitableClothing   : Bool
  hairAndBeardCovered     : Bool
  handsWashedAndSanitized : Bool
  jewelryOffOrCovered     : Bool
  noFoodDrinkTobacco      : Bool  -- carries none in; eats, drinks and smokes only in set areas
  glovesWholeAndClean     : Bool  -- any gloves used with the product are whole and clean
  assignedEmployee        : Bool  -- an employee assigned to this area
  visitorAuthorized       : Bool  -- a visitor or untrained person authorized to enter
  visitorBriefed          : Bool  -- told the hygiene and dress rules beforehand
  visitorEscorted         : Bool  -- escorted while inside
  deriving Repr, DecidableEq

/-- An assigned employee may enter; anyone else needs all three: authorization, a briefing
beforehand, and an escort. -/
def Entry.admitted (e : Entry) : Bool :=
  e.assignedEmployee || (e.visitorAuthorized && e.visitorBriefed && e.visitorEscorted)

def Entry.ok (e : Entry) : Bool :=
  e.cleanSuitableClothing && e.hairAndBeardCovered && e.handsWashedAndSanitized &&
    e.jewelryOffOrCovered && e.noFoodDrinkTobacco && e.glovesWholeAndClean && e.admitted

theorem entry_mustNot :
    NeverWithout (gatedStep Entry.ok) Gated.Done (Gated.Complete Entry.ok) := gated_mustNot _
theorem entry_must :
    DoesWhenAllowed (gatedStep Entry.ok) () Gated.Done (Gated.Complete Entry.ok) := gated_must _
theorem entry_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Entry.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true, false, false, false⟩ rfl

/-- A visitor who is dressed correctly does not enter without each of authorization, a briefing and
an escort: missing any one of the three blocks entry. -/
theorem unescorted_visitor_blocked :
    Entry.ok ⟨true, true, true, true, true, true, false, true, true, false⟩ = false ∧
    Entry.ok ⟨true, true, true, true, true, true, false, true, false, true⟩ = false ∧
    Entry.ok ⟨true, true, true, true, true, true, false, false, true, true⟩ = false := by decide

/-- An authorized, briefed and escorted visitor who meets the rest of the checklist may enter. -/
example : Entry.ok ⟨true, true, true, true, true, true, false, true, true, true⟩ = true := by decide

/-- Torn or soiled gloves block entry, however well the rest of the checklist is met. -/
theorem damaged_gloves_blocked :
    Entry.ok ⟨true, true, true, true, true, false, true, false, false, false⟩ = false := by decide

/-! ## Consultants -/

/-- A consultant who advises on making, packing, testing or storing cosmetics. -/
structure ConsultantRecord where
  name           : Bool
  address        : Bool
  qualifications : Bool
  typeOfService  : Bool
  deriving Repr, DecidableEq

def ConsultantRecord.ok (c : ConsultantRecord) : Bool :=
  c.name && c.address && c.qualifications && c.typeOfService

theorem consultant_mustNot :
    NeverWithout (gatedStep ConsultantRecord.ok) Gated.Done (Gated.Complete ConsultantRecord.ok) := gated_mustNot _
theorem consultant_must :
    DoesWhenAllowed (gatedStep ConsultantRecord.ok) () Gated.Done (Gated.Complete ConsultantRecord.ok) := gated_must _
theorem consultant_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ConsultantRecord.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

end GmpRules.Cosmetics.Personnel
