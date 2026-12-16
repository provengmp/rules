import GmpRules.Core

/-!
# 21 CFR Part 117, Subpart A: who must be qualified, and which subparts apply to whom

Two kinds of content live here.

**Qualification (117.4, 117.9).** Nobody manufactures, processes, packs, or holds food, or supervises
that work, until four things are on record: they are qualified for the duty assigned (education,
training, or experience), they are trained in food hygiene and food safety (including employee health
and personal hygiene), that training is documented, and responsibility for their compliance is
clearly assigned to a named supervisor who is qualified to supervise. The model is a checklist gate
(`Gated` in `Core.lean`): the duty starts only when every item is true. Temporary and seasonal
workers get no shortcut: the checklist has no field that could exempt them.

**Applicability (117.5, 117.7, 117.8).** Small decision functions say whether Subpart B (the food
GMP) applies to an establishment, and whether Subparts C and G (preventive controls and supply chain)
apply to a facility. They are read strictly: "solely" means solely, and any activity outside an
exemption's list loses the exemption.
-/

namespace GmpRules.Part117.SubpartA
open GmpRules

/-! ## 117.4 and 117.9: qualified, trained, recorded, supervised -/

/-- What must be true before an individual starts a food duty (or supervises one). -/
structure DutyStart where
  qualifiedForDuty     : Bool  -- education, training, or experience for this duty is on record (117.4(b)(1))
  hygieneTrained       : Bool  -- trained in the principles of food hygiene (117.4(b)(2))
  foodSafetyTrained    : Bool  -- trained in the principles of food safety (117.4(b)(2))
  healthHygieneCovered : Bool  -- the training covered employee health and personal hygiene (117.4(b)(2))
  trainingRecorded     : Bool  -- a record documents that training (117.4(d), 117.9(a))
  supervisorAssigned   : Bool  -- responsibility for this person's compliance is clearly assigned (117.4(c))
  supervisorQualified  : Bool  -- that supervisor is qualified to supervise clean and safe food (117.4(c))
  deriving Repr, DecidableEq

/-- The checklist is complete. -/
def DutyStart.ok (d : DutyStart) : Bool :=
  d.qualifiedForDuty && d.hygieneTrained && d.foodSafetyTrained && d.healthHygieneCovered &&
  d.trainingRecorded && d.supervisorAssigned && d.supervisorQualified

/-- Must not: no one starts a food duty with any item missing. -/
theorem r117_4_mustNot :
    NeverWithout (gatedStep DutyStart.ok) Gated.Done (Gated.Complete DutyStart.ok) :=
  gated_mustNot DutyStart.ok

/-- Must: a person with every item on record can start the duty. -/
theorem r117_4_must :
    DoesWhenAllowed (gatedStep DutyStart.ok) () Gated.Done (Gated.Complete DutyStart.ok) :=
  gated_must DutyStart.ok

/-- A complete checklist, used as the witness below. -/
def ready : DutyStart :=
  { qualifiedForDuty := true, hygieneTrained := true, foodSafetyTrained := true,
    healthHygieneCovered := true, trainingRecorded := true, supervisorAssigned := true,
    supervisorQualified := true }

/-- An establishment that never lets anyone start work fails the must. -/
theorem r117_4_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete DutyStart.ok) :=
  gated_doNothingFails DutyStart.ok ready rfl

/-- Not qualified for the duty: blocked. -/
theorem unqualified_blocked (d : DutyStart) (h : d.qualifiedForDuty = false) : d.ok = false := by
  simp [DutyStart.ok, h]

/-- Training that left out food hygiene, food safety, or employee health and personal hygiene: blocked. -/
theorem untrained_blocked (d : DutyStart)
    (h : d.hygieneTrained = false ∨ d.foodSafetyTrained = false ∨ d.healthHygieneCovered = false) :
    d.ok = false := by
  rcases h with h | h | h <;> simp [DutyStart.ok, h]

/-- Training with no record of it does not count: blocked. -/
theorem unrecorded_training_blocked (d : DutyStart) (h : d.trainingRecorded = false) : d.ok = false := by
  simp [DutyStart.ok, h]

/-- No supervisor clearly responsible, or one not qualified to supervise: blocked. -/
theorem unsupervised_blocked (d : DutyStart)
    (h : d.supervisorAssigned = false ∨ d.supervisorQualified = false) : d.ok = false := by
  rcases h with h | h <;> simp [DutyStart.ok, h]

/-- A seasonal worker trained on the job but with no record of it does not start. -/
example : DutyStart.ok { ready with trainingRecorded := false } = false := by decide

/-! ## 117.5(k) and 117.8: does Subpart B (the food GMP) apply? -/

/-- The kinds of establishment 117.5(k)(1) and 117.8 name. -/
inductive Establishment where
  | farm                    -- a "farm" as defined in 21 CFR 1.227
  | unregisteredFishingVessel
  | racHoldingTransportOnly -- solely holding and/or transporting raw agricultural commodities
  | farmMixedFarmActivity   -- activities of a farm mixed-type facility within the "farm" definition
  | nutHullingOnly          -- solely hulling, shelling, drying, packing, and/or holding nuts
  | offFarmRacPacker        -- off-farm packaging, packing, or holding of raw agricultural commodities
  | other                   -- anyone else who manufactures, processes, packs, or holds food
  deriving Repr, DecidableEq

/-- Subpart B applies unless the establishment is one 117.5(k)(1) lists. A farm or farm mixed-type
facility that dries produce into a distinct commodity is brought back in for packaging, packing and
holding the dried commodity (117.5(k)(2)). Off-farm RAC packing and holding is in (117.8). -/
def subpartBApplies (e : Establishment) (driesProduce : Bool) : Bool :=
  match e with
  | .farm => driesProduce
  | .farmMixedFarmActivity => driesProduce
  | .unregisteredFishingVessel => false
  | .racHoldingTransportOnly => false
  | .nutHullingOnly => false
  | .offFarmRacPacker => true
  | .other => true

/-- 117.8: off-farm packing and holding of raw agricultural commodities is under Subpart B. -/
theorem offFarm_rac_under_subpartB (d : Bool) : subpartBApplies .offFarmRacPacker d = true := rfl

/-- 117.5(k)(2): a farm that dries produce into a distinct commodity is under Subpart B for it. -/
theorem farm_drying_under_subpartB : subpartBApplies .farm true = true := rfl

/-- A nut huller that also roasts is no longer "solely" hulling: it is `other`, and Subpart B applies. -/
example : subpartBApplies .other false = true := rfl

/-! ## 117.5(i) and 117.7: do Subparts C and G apply? Two worked tests. -/

/-- 117.5(i)(2): non-alcoholic food at an alcoholic-beverage facility is exempt from Subparts C and G
only when it is prepackaged so that no one touches it AND it is no more than 5 percent of overall
sales. -/
def alcoholSiteFoodExempt (prepackagedNoContact : Bool) (salesPercent : Nat) : Bool :=
  prepackagedNoContact && decide (salesPercent ≤ 5)

theorem over_five_percent_not_exempt (p : Bool) (s : Nat) (h : 5 < s) :
    alcoholSiteFoodExempt p s = false := by
  have : decide (s ≤ 5) = false := by simp only [decide_eq_false_iff_not, Nat.not_le]; exact h
  simp [alcoholSiteFoodExempt, this]

example : alcoholSiteFoodExempt false 2 = false := by decide

/-- What a storage facility handles, for 117.7. -/
structure Storage where
  solelyUnexposedPackaged : Bool  -- it does nothing but store food that is packaged and not exposed
  hasTcsFood              : Bool  -- some of that food needs time/temperature control for safety

/-- 117.7(a): Subparts C and G do not apply only to a facility solely storing unexposed packaged food. -/
def subpartsCGApply (s : Storage) : Bool := !s.solelyUnexposedPackaged

/-- 117.7(b): such a facility is under the modified requirements of 117.206 for its TCS food. -/
def modified117_206Applies (s : Storage) : Bool := s.solelyUnexposedPackaged && s.hasTcsFood

/-- A storage site that also repacks is not "solely" storing: Subparts C and G apply. -/
example : subpartsCGApply { solelyUnexposedPackaged := false, hasTcsFood := false } = true := rfl

/-- A cold store of sealed packaged TCS food: no C and G, but 117.206 applies. -/
example : subpartsCGApply { solelyUnexposedPackaged := true, hasTcsFood := true } = false ∧
    modified117_206Applies { solelyUnexposedPackaged := true, hasTcsFood := true } = true := ⟨rfl, rfl⟩

end GmpRules.Part117.SubpartA
