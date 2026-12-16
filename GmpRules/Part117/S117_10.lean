import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 117.10: personnel (food)

Two interlocks: work runs only while its condition holds, and it stops the moment the condition is
lost (`Interlock.lean`).

* **Disease control (117.10(a)).** A person who is shown, by a medical examination or a supervisor's
  observation, to have (or who appears to have) an illness, an open lesion, or another abnormal source
  of microbial contamination that could reach food, food-contact surfaces or food-packaging materials is
  kept out of every operation where that could happen. The way back the regulation gives is that the
  condition is corrected. The one exception is a lesion-type condition (open lesion, boil, sore,
  infected wound) that is adequately covered, for example by an impermeable cover. An illness cannot be
  covered, so a person who appears ill stays out until the illness is gone. Unlike the drug rule
  (211.28(d)), there is no route back through medical clearance.
* **Cleanliness (117.10(b)).** A person in direct contact with food, food-contact surfaces or
  food-packaging materials works only while every hygienic practice the paragraph lists is being kept.
  Losing one (hands soiled, a glove torn, a ring uncovered) stops that person's work until it is put
  right.
-/

namespace GmpRules.Part117.S117_10
open GmpRules

/-! ## 117.10(a): disease control -/

/-- A person's health, as it bears on food operations. -/
structure Health where
  /-- Shown by a medical examination or a supervisor's observation to have, or appearing to have, an
  illness, open lesion, or other abnormal source of microbial contamination that could reach food,
  food-contact surfaces or food-packaging materials, and not yet corrected. -/
  condition      : Bool
  /-- The condition is a lesion-type one (open lesion, boil, sore, infected wound) that can be covered. -/
  lesionType     : Bool
  /-- It is adequately covered, for example by an impermeable cover. -/
  adequatelyCovered : Bool
  deriving Repr, DecidableEq

/-- The person may work where contamination could occur: no condition, or a lesion-type condition
that is adequately covered. -/
def Health.ok (h : Health) : Bool := !h.condition || (h.lesionType && h.adequatelyCovered)

/-- Must not: nobody with such a condition is ever working in an operation where it could
contaminate food, unless it is a covered lesion-type condition. -/
theorem r117_10_a_mustNot : NeverBecomes (interlockStep Health.ok) (Interlocked.RunningUnmet Health.ok) :=
  interlock_mustNot Health.ok

/-- Must: a person with no such condition can work. -/
theorem r117_10_a_must :
    DoesWhenAllowed (interlockStep Health.ok) .start Interlocked.Running (Interlocked.Ready Health.ok) :=
  interlock_must Health.ok

/-- A plant that never lets anyone work fails the must. -/
theorem r117_10_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Health)) .start Interlocked.Running
      (Interlocked.Ready Health.ok) :=
  interlock_doNothingFails Health.ok ⟨false, false, false⟩ rfl

/-- An illness cannot be covered: a person who appears ill is out, cover or no cover. -/
theorem illness_excludes (c : Bool) : Health.ok ⟨true, false, c⟩ = false := by
  cases c <;> rfl

/-- An uncovered boil stops the person's work at once. -/
theorem uncovered_lesion_stops (s : Interlocked Health) :
    (interlockStep Health.ok s (.conditionBecomes ⟨true, true, false⟩)).running = false :=
  interlock_loss_stops Health.ok s _ rfl

/-- A covered boil does not stop the work. -/
example : Health.ok ⟨true, true, true⟩ = true := by decide

/-! ## 117.10(b): hygienic practices for people in direct contact with food -/

/-- The practices 117.10(b)(1)-(9) list, as they stand for one person at one moment. -/
structure Hygiene where
  garmentsProtective : Bool  -- (1) outer garments suitable to the operation, worn so they protect
  personallyClean    : Bool  -- (2) adequate personal cleanliness
  handsWashed        : Bool  -- (3) washed (and sanitized if needed) since starting, the last absence, or the last soiling
  noLooseObjects     : Bool  -- (4) no unsecured jewelry or other objects that might fall into food
  wearingHandJewelry : Bool  -- (4) hand jewelry on during hand manipulation of food
  jewelrySanitizable : Bool  -- (4) that jewelry can be, and is, adequately sanitized
  jewelryCannotBeRemoved : Bool  -- (4) that jewelry cannot be removed (only then may it be covered instead)
  jewelryCovered     : Bool  -- (4) it is covered by intact, clean, sanitary, protective material
  glovesUsed         : Bool  -- (5) gloves are used in food handling
  glovesSound        : Bool  -- (5) and they are intact, clean and sanitary
  hairRestrained     : Bool  -- (6) effective hair restraint
  noBelongings       : Bool  -- (7) no clothing or personal belongings where food is exposed or utensils washed
  noEatingInArea     : Bool  -- (8) no eating, gum, drinking or tobacco where food is exposed or utensils washed
  otherPrecautions   : Bool  -- (9) any other precaution the work needs (perspiration, cosmetics, medicines ...)
  deriving Repr, DecidableEq

/-- Every practice is being kept. Hand jewelry worn while food is handled by hand is either
adequately sanitized, or it cannot be removed and is covered. A ring that cannot be sanitized but can
come off is taken off; a cover is not a choice for it. -/
def Hygiene.ok (h : Hygiene) : Bool :=
  h.garmentsProtective && h.personallyClean && h.handsWashed && h.noLooseObjects &&
  (!h.wearingHandJewelry || h.jewelrySanitizable || (h.jewelryCannotBeRemoved && h.jewelryCovered)) &&
  (!h.glovesUsed || h.glovesSound) &&
  h.hairRestrained && h.noBelongings && h.noEatingInArea && h.otherPrecautions

/-- A person keeping every practice, wearing no hand jewelry and no gloves. -/
def clean : Hygiene :=
  { garmentsProtective := true, personallyClean := true, handsWashed := true, noLooseObjects := true,
    wearingHandJewelry := false, jewelrySanitizable := false, jewelryCannotBeRemoved := false,
    jewelryCovered := false,
    glovesUsed := false, glovesSound := false, hairRestrained := true, noBelongings := true,
    noEatingInArea := true, otherPrecautions := true }

/-- Must not: nobody is in direct contact with food while a practice is not being kept. -/
theorem r117_10_b_mustNot : NeverBecomes (interlockStep Hygiene.ok) (Interlocked.RunningUnmet Hygiene.ok) :=
  interlock_mustNot Hygiene.ok

/-- Must: a person keeping every practice can work. -/
theorem r117_10_b_must :
    DoesWhenAllowed (interlockStep Hygiene.ok) .start Interlocked.Running (Interlocked.Ready Hygiene.ok) :=
  interlock_must Hygiene.ok

theorem r117_10_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Hygiene)) .start Interlocked.Running
      (Interlocked.Ready Hygiene.ok) :=
  interlock_doNothingFails Hygiene.ok clean rfl

/-- (3) Soiled or unwashed hands stop the work until they are washed. -/
theorem unwashed_hands_stop (s : Interlocked Hygiene) (h : Hygiene) (hw : h.handsWashed = false) :
    (interlockStep Hygiene.ok s (.conditionBecomes h)).running = false :=
  interlock_loss_stops Hygiene.ok s h (by simp [Hygiene.ok, hw])

/-- (4) Hand jewelry that is neither sanitized nor covered stops the work. -/
theorem uncovered_jewelry_stops (s : Interlocked Hygiene) (h : Hygiene)
    (hw : h.wearingHandJewelry = true) (hs : h.jewelrySanitizable = false) (hc : h.jewelryCovered = false) :
    (interlockStep Hygiene.ok s (.conditionBecomes h)).running = false :=
  interlock_loss_stops Hygiene.ok s h (by simp [Hygiene.ok, hw, hs, hc])

/-- (5) A torn or dirty glove stops the work. -/
theorem torn_glove_stops (s : Interlocked Hygiene) (h : Hygiene)
    (hu : h.glovesUsed = true) (hg : h.glovesSound = false) :
    (interlockStep Hygiene.ok s (.conditionBecomes h)).running = false :=
  interlock_loss_stops Hygiene.ok s h (by simp [Hygiene.ok, hu, hg])

/-- (7), (8) Belongings, eating, drinking, gum or tobacco where food is exposed stop the work. -/
theorem eating_or_belongings_stop (s : Interlocked Hygiene) (h : Hygiene)
    (hx : h.noBelongings = false ∨ h.noEatingInArea = false) :
    (interlockStep Hygiene.ok s (.conditionBecomes h)).running = false := by
  apply interlock_loss_stops Hygiene.ok s h
  rcases hx with hx | hx <;> simp [Hygiene.ok, hx]

/-- (4) A removable ring that cannot be adequately sanitized stops the work even under a cover:
the regulation allows the cover only for hand jewelry that cannot be removed. -/
theorem removable_jewelry_covered_stops (s : Interlocked Hygiene) (h : Hygiene)
    (hw : h.wearingHandJewelry = true) (hs : h.jewelrySanitizable = false)
    (hr : h.jewelryCannotBeRemoved = false) :
    (interlockStep Hygiene.ok s (.conditionBecomes h)).running = false :=
  interlock_loss_stops Hygiene.ok s h (by simp [Hygiene.ok, hw, hs, hr])

/-- A covered ring that cannot be removed is allowed. -/
example :
    Hygiene.ok { clean with wearingHandJewelry := true, jewelryCannotBeRemoved := true, jewelryCovered := true }
      = true := by decide

/-- A covered ring that could have been taken off is not. -/
example : Hygiene.ok { clean with wearingHandJewelry := true, jewelryCovered := true } = false := by decide

end GmpRules.Part117.S117_10
