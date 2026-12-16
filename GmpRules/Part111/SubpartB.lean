import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR Part 111, Subpart B: personnel

Part 111's own personnel rules: keeping a person who may contaminate the product away from it
(111.10(a)), the hygiene list (111.10(b)), the separate and independent role of quality control
personnel (111.12(b), with the ProvenGMP baseline), supervisors, and the training record.
-/

namespace GmpRules.Part111.SubpartB
open GmpRules

/-- What is known about one person's health, 111.10(a)(1). Part 111 names three ways a condition comes
to light (a medical examination, the person's own acknowledgement, a supervisor's observation) and
two strengths of finding ("is shown to have, or appears to have"). Any one of them is enough to
exclude the person. -/
structure HealthSigns where
  shownByMedicalExam   : Bool   -- a medical examination shows or suggests the condition
  acknowledgedByPerson : Bool   -- the person says they have it, or may have it
  observedBySupervisor : Bool   -- a supervisor sees that the person has, or appears to have, it
  conditionExists      : Bool   -- the illness, infection, open lesion, or other source is still there
  deriving Repr, DecidableEq

/-- The person may work in operations where contamination may occur only when no sign is present and
the condition no longer exists. There is no "cleared while still ill" route: Part 111 says "until the
health condition no longer exists". -/
def HealthSigns.ok (h : HealthSigns) : Bool :=
  !h.shownByMedicalExam && !h.acknowledgedByPerson && !h.observedBySupervisor && !h.conditionExists

/-- 111.10(a) must not: nobody who is shown to have, or appears to have, a condition that could
contaminate the product is ever working in an operation where contamination may occur. If a sign
appears while the person is working, the work stops at once. -/
theorem r111_10_a_mustNot :
    NeverBecomes (interlockStep HealthSigns.ok) (Interlocked.RunningUnmet HealthSigns.ok) :=
  interlock_mustNot _
/-- 111.10(a) must: a person with no sign of such a condition can work. -/
theorem r111_10_a_must :
    DoesWhenAllowed (interlockStep HealthSigns.ok) .start Interlocked.Running
      (Interlocked.Ready HealthSigns.ok) := interlock_must _
/-- A firm that never lets anyone work fails the must. -/
theorem r111_10_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent HealthSigns)) .start Interlocked.Running
      (Interlocked.Ready HealthSigns.ok) :=
  interlock_doNothingFails _ ⟨false, false, false, false⟩ rfl

/-- The person's own word is enough: an acknowledged condition excludes them, with no exam needed. -/
theorem acknowledgement_alone_excludes (h : HealthSigns) (a : h.acknowledgedByPerson = true) :
    h.ok = false := by simp [HealthSigns.ok, a]
/-- "Appears to have" is enough: a supervisor's observation excludes the person. -/
theorem appearance_alone_excludes (h : HealthSigns) (o : h.observedBySupervisor = true) :
    h.ok = false := by simp [HealthSigns.ok, o]
/-- No clearance brings back a person whose condition still exists. -/
theorem condition_still_there_excludes (h : HealthSigns) (c : h.conditionExists = true) :
    h.ok = false := by simp [HealthSigns.ok, c]

/-- The hygienic practices of one person at work, 111.10(b)(1) to (9). -/
structure Hygiene where
  outerGarments      : Bool   -- (1) worn so that they protect the product
  personallyClean    : Bool   -- (2)
  handsWashed        : Bool   -- (3) before starting, and whenever they may have become soiled
  looseItemsRemoved  : Bool   -- (4) unsecured jewelry and other objects that might fall in
  wearsHandJewelry   : Bool   -- (4) hand jewelry worn while product is handled by hand
  jewelryRemovable   : Bool   -- (4) whether that hand jewelry can be removed
  jewelrySanitized   : Bool   -- (4) removable hand jewelry still worn is adequately sanitized
  jewelryCovered     : Bool   -- (4) hand jewelry that cannot be removed has an intact, clean cover
  wearsGloves        : Bool
  glovesSound        : Bool   -- (5) intact, clean, sanitary, and impermeable
  hairRestrained     : Bool   -- (6)
  belongingsElsewhere : Bool  -- (7)
  noFoodOrTobacco    : Bool   -- (8)
  otherPrecautions   : Bool   -- (9)
  deriving Repr, DecidableEq

/-- Hand jewelry: none worn; or removable and adequately sanitized (otherwise it comes off); or not
removable and covered. -/
def Hygiene.jewelryOk (h : Hygiene) : Bool :=
  !h.wearsHandJewelry || (if h.jewelryRemovable then h.jewelrySanitized else h.jewelryCovered)

def Hygiene.ok (h : Hygiene) : Bool :=
  h.outerGarments && h.personallyClean && h.handsWashed && h.looseItemsRemoved &&
  h.jewelryOk && (!h.wearsGloves || h.glovesSound) &&
  h.hairRestrained && h.belongingsElsewhere && h.noFoodOrTobacco && h.otherPrecautions

/-- 111.10(b) must not: nobody is at work around exposed product while one of the practices is not
being kept. A torn glove stops that person's work. -/
theorem r111_10_b_mustNot :
    NeverBecomes (interlockStep Hygiene.ok) (Interlocked.RunningUnmet Hygiene.ok) := interlock_mustNot _
theorem r111_10_b_must :
    DoesWhenAllowed (interlockStep Hygiene.ok) .start Interlocked.Running (Interlocked.Ready Hygiene.ok) :=
  interlock_must _
theorem r111_10_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Hygiene)) .start Interlocked.Running
      (Interlocked.Ready Hygiene.ok) :=
  interlock_doNothingFails _
    ⟨true, true, true, true, false, false, false, false, false, false, true, true, true, true⟩ rfl

/-- A ring that will not come off has to be covered. -/
theorem uncovered_ring_stops_work (h : Hygiene) (w : h.wearsHandJewelry = true)
    (r : h.jewelryRemovable = false) (c : h.jewelryCovered = false) :
    h.ok = false := by simp [Hygiene.ok, Hygiene.jewelryOk, w, r, c]
/-- A ring that can come off but cannot be (or was not) adequately sanitized has to come off. -/
theorem unsanitized_removable_ring_stops_work (h : Hygiene) (w : h.wearsHandJewelry = true)
    (r : h.jewelryRemovable = true) (s : h.jewelrySanitized = false) :
    h.ok = false := by simp [Hygiene.ok, Hygiene.jewelryOk, w, r, s]
/-- A torn, dirty, or permeable glove is worse than it looks: work stops. -/
theorem torn_glove_stops_work (h : Hygiene) (w : h.wearsGloves = true) (g : h.glovesSound = false) :
    h.ok = false := by simp [Hygiene.ok, w, g]

/-- One person about to perform a quality control operation, such as approving or rejecting (111.12(b),
with the ProvenGMP baseline: the quality control decision maker is independent of
production). -/
structure QcRole where
  identified       : Bool   -- named as responsible for quality control operations
  qualified        : Bool
  separateDuties   : Bool   -- these duties are distinct from the person's other duties
  productionDuties : Bool   -- the person also has production duties (D8 baseline: never)
  ownWork          : Bool   -- the person performed or supervised the work being approved or rejected
  deriving Repr, DecidableEq

def QcRole.ok (q : QcRole) : Bool :=
  q.identified && q.qualified && q.separateDuties && !q.productionDuties && !q.ownWork

/-- 111.12(b) must not: nobody performs a quality control operation without being named for it, qualified
for it, and holding separate duties; and (D8) nobody with production duties performs one, and nobody
approves or rejects work they performed or supervised. -/
theorem r111_12_b_mustNot :
    NeverWithout (gatedStep QcRole.ok) Gated.Done (Gated.Complete QcRole.ok) := gated_mustNot _
/-- 111.12(b) must: a named, qualified, independent person can perform the operation. -/
theorem r111_12_b_must :
    DoesWhenAllowed (gatedStep QcRole.ok) () Gated.Done (Gated.Complete QcRole.ok) := gated_must _
/-- A firm where no quality control operation ever happens fails the must. -/
theorem r111_12_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete QcRole.ok) :=
  gated_doNothingFails _ ⟨true, true, true, false, false⟩ rfl

/-- D8: nobody approves or rejects work they performed or supervised. -/
theorem own_work_never_approved (q : QcRole) (h : q.ownWork = true) : q.ok = false := by
  simp [QcRole.ok, h]
/-- D8 baseline: a person with production duties does not perform quality control operations. -/
theorem production_duties_exclude_qc (q : QcRole) (h : q.productionDuties = true) : q.ok = false := by
  simp [QcRole.ok, h]

/-- Who supervises an operation now (111.13; also sanitation, 111.15(k)). -/
structure Supervision where
  assigned  : Bool
  qualified : Bool   -- by education, training, or experience, to supervise this
  deriving Repr, DecidableEq

def Supervision.ok (s : Supervision) : Bool := s.assigned && s.qualified

/-- 111.13 must not: work never goes on without a qualified supervisor assigned to it. -/
theorem supervised_mustNot :
    NeverBecomes (interlockStep Supervision.ok) (Interlocked.RunningUnmet Supervision.ok) := interlock_mustNot _
theorem supervised_must :
    DoesWhenAllowed (interlockStep Supervision.ok) .start Interlocked.Running (Interlocked.Ready Supervision.ok) :=
  interlock_must _
theorem supervised_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Supervision)) .start Interlocked.Running
      (Interlocked.Ready Supervision.ok) := interlock_doNothingFails _ ⟨true, true⟩ rfl

/-- The record of one training (111.14(b)(2)). -/
structure TrainingRecord where
  date    : Bool
  type    : Bool
  persons : Bool   -- the person or persons trained
  deriving Repr, DecidableEq

def TrainingRecord.ok (t : TrainingRecord) : Bool := t.date && t.type && t.persons

/-- 111.14(b) must not: training never counts without a record of its date, its type, and who was
trained. -/
theorem r111_14_b_mustNot :
    NeverWithout (gatedStep TrainingRecord.ok) Gated.Done (Gated.Complete TrainingRecord.ok) := gated_mustNot _
theorem r111_14_b_must :
    DoesWhenAllowed (gatedStep TrainingRecord.ok) () Gated.Done (Gated.Complete TrainingRecord.ok) := gated_must _
theorem r111_14_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete TrainingRecord.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

end GmpRules.Part111.SubpartB
