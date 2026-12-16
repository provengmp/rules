import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 117.80: processes and controls (food)

Most of 117.80 is written in judgment words ("adequate", "appropriate", "as necessary"), and those
are judgments in the YAML with the firm-defined rule each one settles into. The hard yes/no rules are
proved here. Each is either a checklist gate (`Gated` in `Core.lean`: the step happens only when
every item is true) or an interlock (`Interlock.lean`: the work runs only while its condition holds,
and stops the moment it is lost).

* **Adulterated food (117.80(a)(6), (c)(9)).** Adulterated food never goes into other food unless it
  was reconditioned AND either the method is proven effective or it was reexamined and found not
  adulterated, AND food's decider (D12: the PCQI for anything a food safety plan covers, otherwise the
  117.4(c) supervisor) cleared it. Otherwise it is disposed of so that it cannot contaminate other food.
* **Raw materials (117.80(b)(1)-(4)).** A raw material or other ingredient goes into food only when it
  was inspected and found clean and suitable, its microorganism level is safe or it will be treated to a
  safe level, and it complies with FDA's natural-toxin and natural-defect rules.
* **Rework and allergens (117.80(b)(5), (b)(8)).** Material for rework is identified as rework, and an
  allergen ingredient or allergen-containing rework is identified, before it is held.
* **Frozen stays frozen (117.80(b)(6)).** Frozen raw materials are held only while frozen.
* **Water (117.80(b)(1)).** Water used to wash, rinse or convey food is safe and sanitary; reused water
  only when it adds no allergen and no contamination.
* **Unprotected materials in shared areas (117.80(c)(6)).** Unprotected raw materials, ingredients or
  refuse are never handled in a receiving, loading or shipping area at the same time as food, where
  that could cause cross-contact or contamination.
* **Sanitation supervision (117.80(a)(3)).** Plant sanitation runs only under a named, competent
  individual.
* **Heat blanching (117.80(c)(11)).** A blanch counts only when the food reached the required
  temperature for the required time and was then cooled rapidly or passed on without delay. The
  required temperature and time are the firm's process values: parameters, so the proofs hold for any.
* **pH 4.6 (117.80(c)(15)).** Food that relies on pH is held only while its monitored pH is 4.6 or
  below. pH is in hundredths (4.6 = 460), so the line is exact.
* **Ice (117.80(c)(16)).** Ice touches food only when it is made from safe, sanitary water and was
  made under current good manufacturing practice.
-/

namespace GmpRules.Part117.S117_80
open GmpRules

/-! ## 117.80(a)(6) and (c)(9): adulterated food -/

/-- A lot of food, raw material or ingredient, at the moment someone would put it into other food. -/
structure UseCheck where
  adulterated      : Bool  -- it has become contaminated to the extent that it is adulterated
  reconditioned    : Bool  -- it was reconditioned (treated or processed to eliminate the contamination)
  provenMethod     : Bool  -- by a method that has been proven to be effective
  reexaminedClean  : Bool  -- or it was reexamined afterwards and found not to be adulterated
  clearedByDecider : Bool  -- food's decider (D12: the PCQI for anything a food safety plan covers,
                           -- otherwise the 117.4(c) supervisor) cleared the reconditioned food in writing
  deriving Repr, DecidableEq

/-- It may go into food: it was never adulterated, or it was reconditioned, the reconditioning is
shown to work (a proven method, or a reexamination that found it not adulterated), and food's decider
cleared it. -/
def UseCheck.ok (u : UseCheck) : Bool :=
  !u.adulterated ||
    (u.reconditioned && (u.provenMethod || u.reexaminedClean) && u.clearedByDecider)

theorem adulterated_mustNot :
    NeverWithout (gatedStep UseCheck.ok) Gated.Done (Gated.Complete UseCheck.ok) :=
  gated_mustNot UseCheck.ok

theorem adulterated_must :
    DoesWhenAllowed (gatedStep UseCheck.ok) () Gated.Done (Gated.Complete UseCheck.ok) :=
  gated_must UseCheck.ok

theorem adulterated_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete UseCheck.ok) :=
  gated_doNothingFails UseCheck.ok ⟨false, false, false, false, false⟩ rfl

/-- Reconditioning alone, by an unproven method with no reexamination, does not clear adulterated food. -/
theorem unproven_reconditioning_blocked (u : UseCheck) (ha : u.adulterated = true)
    (hp : u.provenMethod = false) (hr : u.reexaminedClean = false) : u.ok = false := by
  simp [UseCheck.ok, ha, hp, hr]

/-- Reconditioned food shown clear still waits until food's decider (D12) clears it. -/
theorem uncleared_reconditioning_blocked (u : UseCheck) (ha : u.adulterated = true)
    (hc : u.clearedByDecider = false) : u.ok = false := by
  simp [UseCheck.ok, ha, hc]

/-- Adulterated food that was not reconditioned never goes into food. -/
example : UseCheck.ok ⟨true, false, true, true, true⟩ = false := by decide

/-! ## 117.80(b)(1)-(4): raw materials and other ingredients -/

structure RawMaterial where
  inspectedCleanSuitable : Bool  -- (b)(1) inspected (and segregated or otherwise handled) and found clean and suitable
  microbesSafe           : Bool  -- (b)(2) no levels of microorganisms that may make the food injurious
  willBeTreated          : Bool  -- (b)(2) or it is pasteurized or otherwise treated during manufacture to a safe level
  toxinsComply           : Bool  -- (b)(3) if susceptible to aflatoxin or other natural toxins, it complies with FDA's rules
  defectsComply          : Bool  -- (b)(4) if susceptible to pests, microorganisms or extraneous material, it complies
  deriving Repr, DecidableEq

def RawMaterial.ok (r : RawMaterial) : Bool :=
  r.inspectedCleanSuitable && (r.microbesSafe || r.willBeTreated) && r.toxinsComply && r.defectsComply

theorem raw_mustNot :
    NeverWithout (gatedStep RawMaterial.ok) Gated.Done (Gated.Complete RawMaterial.ok) :=
  gated_mustNot RawMaterial.ok

theorem raw_must :
    DoesWhenAllowed (gatedStep RawMaterial.ok) () Gated.Done (Gated.Complete RawMaterial.ok) :=
  gated_must RawMaterial.ok

theorem raw_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RawMaterial.ok) :=
  gated_doNothingFails RawMaterial.ok ⟨true, true, false, true, true⟩ rfl

/-- Raw milk with a pathogen load is used only because it will be pasteurized. -/
example : RawMaterial.ok ⟨true, false, true, true, true⟩ = true := by decide

/-- Peanuts over the aflatoxin limit never go in, whatever else is true. -/
example : RawMaterial.ok ⟨true, true, false, false, true⟩ = false := by decide

/-! ## 117.80(b)(5), (b)(8): rework and allergens are identified before they are held -/

structure HeldMaterial where
  isRework            : Bool  -- scheduled for rework
  identifiedAsRework  : Bool
  containsAllergen    : Bool  -- a food allergen, or rework that contains one
  identifiedAllergen  : Bool  -- identified as containing that allergen
  heldAgainstCrossContact : Bool  -- held in a manner that prevents allergen cross-contact
  deriving Repr, DecidableEq

def HeldMaterial.ok (h : HeldMaterial) : Bool :=
  (!h.isRework || h.identifiedAsRework) &&
  (!h.containsAllergen || (h.identifiedAllergen && h.heldAgainstCrossContact))

theorem held_mustNot :
    NeverWithout (gatedStep HeldMaterial.ok) Gated.Done (Gated.Complete HeldMaterial.ok) :=
  gated_mustNot HeldMaterial.ok

theorem held_must :
    DoesWhenAllowed (gatedStep HeldMaterial.ok) () Gated.Done (Gated.Complete HeldMaterial.ok) :=
  gated_must HeldMaterial.ok

theorem held_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete HeldMaterial.ok) :=
  gated_doNothingFails HeldMaterial.ok ⟨true, true, true, true, true⟩ rfl

/-- Unlabeled peanut-containing rework is never put into storage. -/
example : HeldMaterial.ok ⟨true, true, true, false, true⟩ = false := by decide

/-! ## 117.80(b)(6): frozen raw materials stay frozen -/

structure FrozenHold where
  frozen : Bool  -- the material is frozen now
  deriving Repr, DecidableEq

def FrozenHold.ok (f : FrozenHold) : Bool := f.frozen

theorem frozen_mustNot :
    NeverBecomes (interlockStep FrozenHold.ok) (Interlocked.RunningUnmet FrozenHold.ok) :=
  interlock_mustNot FrozenHold.ok

theorem frozen_must :
    DoesWhenAllowed (interlockStep FrozenHold.ok) .start Interlocked.Running
      (Interlocked.Ready FrozenHold.ok) :=
  interlock_must FrozenHold.ok

theorem frozen_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent FrozenHold)) .start Interlocked.Running
      (Interlocked.Ready FrozenHold.ok) :=
  interlock_doNothingFails FrozenHold.ok ⟨true⟩ rfl

/-! ## 117.80(b)(1): water for washing, rinsing or conveying food -/

structure ProcessWater where
  safeSanitary          : Bool  -- safe and of adequate sanitary quality
  reused                : Bool  -- the water was used before
  reuseNoCrossContact   : Bool  -- reuse does not cause allergen cross-contact
  reuseNoMoreContamination : Bool -- reuse does not increase the level of contamination of the food
  deriving Repr, DecidableEq

def ProcessWater.ok (w : ProcessWater) : Bool :=
  w.safeSanitary && (!w.reused || (w.reuseNoCrossContact && w.reuseNoMoreContamination))

theorem water_mustNot :
    NeverWithout (gatedStep ProcessWater.ok) Gated.Done (Gated.Complete ProcessWater.ok) :=
  gated_mustNot ProcessWater.ok

theorem water_must :
    DoesWhenAllowed (gatedStep ProcessWater.ok) () Gated.Done (Gated.Complete ProcessWater.ok) :=
  gated_must ProcessWater.ok

theorem water_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ProcessWater.ok) :=
  gated_doNothingFails ProcessWater.ok ⟨true, false, false, false⟩ rfl

/-- Flume water reused from a peanut line onto an allergen-free line is refused. -/
example : ProcessWater.ok ⟨true, true, false, true⟩ = false := by decide

/-! ## 117.80(c)(6): unprotected materials in receiving, loading or shipping areas -/

structure SharedArea where
  unprotectedMaterialPresent : Bool  -- unprotected raw materials, ingredients or refuse are being handled
  couldCrossContactOrContaminate : Bool  -- handling them now could cause cross-contact or contaminated food
  deriving Repr, DecidableEq

/-- Food may be handled in the area unless unprotected material is handled at the same time in a way
that could cross-contact or contaminate it. -/
def SharedArea.ok (a : SharedArea) : Bool :=
  !(a.unprotectedMaterialPresent && a.couldCrossContactOrContaminate)

theorem simultaneous_mustNot :
    NeverBecomes (interlockStep SharedArea.ok) (Interlocked.RunningUnmet SharedArea.ok) :=
  interlock_mustNot SharedArea.ok

theorem simultaneous_must :
    DoesWhenAllowed (interlockStep SharedArea.ok) .start Interlocked.Running
      (Interlocked.Ready SharedArea.ok) :=
  interlock_must SharedArea.ok

theorem simultaneous_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent SharedArea)) .start Interlocked.Running
      (Interlocked.Ready SharedArea.ok) :=
  interlock_doNothingFails SharedArea.ok ⟨false, false⟩ rfl

/-! ## 117.80(a)(3): sanitation under a competent, assigned individual -/

structure SanitationOversight where
  individualAssigned : Bool  -- one or more individuals are assigned responsibility for plant sanitation
  competent          : Bool  -- each is competent for it, on the firm's written criteria
  deriving Repr, DecidableEq

def SanitationOversight.ok (s : SanitationOversight) : Bool := s.individualAssigned && s.competent

theorem supervision_mustNot :
    NeverBecomes (interlockStep SanitationOversight.ok) (Interlocked.RunningUnmet SanitationOversight.ok) :=
  interlock_mustNot SanitationOversight.ok

theorem supervision_must :
    DoesWhenAllowed (interlockStep SanitationOversight.ok) .start Interlocked.Running
      (Interlocked.Ready SanitationOversight.ok) :=
  interlock_must SanitationOversight.ok

theorem supervision_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent SanitationOversight)) .start Interlocked.Running
      (Interlocked.Ready SanitationOversight.ok) :=
  interlock_doNothingFails SanitationOversight.ok ⟨true, true⟩ rfl

/-! ## 117.80(c)(11): heat blanching -/

/-- One blanch, as recorded. Temperatures in tenths of a degree, times in seconds. -/
structure Blanch where
  tempReached   : Nat
  secondsHeld   : Nat
  rapidlyCooled : Bool
  passedOnWithoutDelay : Bool
  deriving Repr, DecidableEq

/-- The blanch counts only when the food reached the firm's required temperature, was held for the
required time, and then was cooled rapidly or passed on without delay. -/
def Blanch.ok (reqTemp reqSeconds : Nat) (b : Blanch) : Bool :=
  decide (reqTemp ≤ b.tempReached) && decide (reqSeconds ≤ b.secondsHeld) &&
  (b.rapidlyCooled || b.passedOnWithoutDelay)

theorem blanch_mustNot (reqTemp reqSeconds : Nat) :
    NeverWithout (gatedStep (Blanch.ok reqTemp reqSeconds)) Gated.Done
      (Gated.Complete (Blanch.ok reqTemp reqSeconds)) :=
  gated_mustNot _

theorem blanch_must (reqTemp reqSeconds : Nat) :
    DoesWhenAllowed (gatedStep (Blanch.ok reqTemp reqSeconds)) () Gated.Done
      (Gated.Complete (Blanch.ok reqTemp reqSeconds)) :=
  gated_must _

/-- For ANY required temperature and time, a plant that never completes a blanch fails the must. -/
theorem blanch_doNothingFails (reqTemp reqSeconds : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done
      (Gated.Complete (Blanch.ok reqTemp reqSeconds)) :=
  gated_doNothingFails _ ⟨reqTemp, reqSeconds, true, false⟩ (by simp [Blanch.ok])

/-- For any required time, a blanch held one second short does not count. -/
theorem short_blanch_fails (reqTemp reqSeconds : Nat) (b : Blanch) (h : b.secondsHeld < reqSeconds) :
    Blanch.ok reqTemp reqSeconds b = false := by
  have : decide (reqSeconds ≤ b.secondsHeld) = false := by
    simp only [decide_eq_false_iff_not, Nat.not_le]; exact h
  simp [Blanch.ok, this]

/-! ## 117.80(c)(15): pH 4.6 or below -/

/-- The monitored pH, in hundredths, is at or below 4.6. -/
def pHOk (pHHundredths : Nat) : Bool := decide (pHHundredths ≤ 460)

/-- The pH-controlled food and its latest monitored reading. -/
structure AcidHold where
  monitored    : Bool  -- the pH is being monitored
  pHHundredths : Nat
  deriving Repr, DecidableEq

def AcidHold.ok (a : AcidHold) : Bool := a.monitored && pHOk a.pHHundredths

theorem acid_mustNot :
    NeverBecomes (interlockStep AcidHold.ok) (Interlocked.RunningUnmet AcidHold.ok) :=
  interlock_mustNot AcidHold.ok

theorem acid_must :
    DoesWhenAllowed (interlockStep AcidHold.ok) .start Interlocked.Running (Interlocked.Ready AcidHold.ok) :=
  interlock_must AcidHold.ok

theorem acid_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent AcidHold)) .start Interlocked.Running
      (Interlocked.Ready AcidHold.ok) :=
  interlock_doNothingFails AcidHold.ok ⟨true, 420⟩ rfl

/-- pH 4.60 is within the line; 4.61 is not. -/
example : pHOk 460 = true ∧ pHOk 461 = false := by decide

/-- A reading above 4.6 stops the work at once. -/
theorem high_pH_stops (s : Interlocked AcidHold) :
    (interlockStep AcidHold.ok s (.conditionBecomes ⟨true, 470⟩)).running = false :=
  interlock_loss_stops AcidHold.ok s _ rfl

/-! ## 117.80(c)(16): ice in contact with food -/

structure Ice where
  safeSanitaryWater : Bool  -- made from water that is safe and of adequate sanitary quality (117.37(a))
  madeUnderCgmp     : Bool  -- manufactured under current good manufacturing practice (Part 117)
  deriving Repr, DecidableEq

def Ice.ok (i : Ice) : Bool := i.safeSanitaryWater && i.madeUnderCgmp

theorem ice_mustNot :
    NeverWithout (gatedStep Ice.ok) Gated.Done (Gated.Complete Ice.ok) :=
  gated_mustNot Ice.ok

theorem ice_must :
    DoesWhenAllowed (gatedStep Ice.ok) () Gated.Done (Gated.Complete Ice.ok) :=
  gated_must Ice.ok

theorem ice_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Ice.ok) :=
  gated_doNothingFails Ice.ok ⟨true, true⟩ rfl

end GmpRules.Part117.S117_80
