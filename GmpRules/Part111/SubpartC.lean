import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR Part 111, Subpart C: physical plant and grounds

Much of this subpart asks for "adequate" things, and those are judgments. The hard rules are here: the
plant is clean, in repair, and free of animals while product is exposed; toxic materials are there only
for a reason; waste water never meets clean water; and glass over open product is the safe kind.
-/

namespace GmpRules.Part111.SubpartC
open GmpRules

/-! ## 111.15(b), (d), (h): the state of the plant while work goes on -/

/-- The state of the plant. 111.15(d)(1) allows guard or guide dogs in some areas if their presence
will not result in contamination: that route is the regulation's own, so it is part of the rule
(ProvenGMP baseline). `dogsSafe` is true when no dog is present, or every guard or guide dog present
is in an area the firm has named in writing where it cannot contaminate components, dietary
supplements, or contact surfaces. -/
structure Plant where
  clean            : Bool   -- (b)(1) clean and sanitary
  inRepair         : Bool   -- (b)(2) nothing broken that could contaminate
  noAnimalsOrPests : Bool   -- (d)(1) no pests, and no animal other than a guard or guide dog
  dogsSafe         : Bool   -- (d)(1) any guard or guide dog is where it cannot contaminate
  bathroomsClean   : Bool   -- (h)
  deriving Repr, DecidableEq

def Plant.ok (p : Plant) : Bool :=
  p.clean && p.inRepair && p.noAnimalsOrPests && p.dogsSafe && p.bathroomsClean

/-- 111.15(b), (d)(1), (h) must not: work with exposed product never goes on in a plant that is dirty,
in disrepair, has pests or animals in it, or has a guard or guide dog where it could contaminate. -/
theorem plant_mustNot :
    NeverBecomes (interlockStep Plant.ok) (Interlocked.RunningUnmet Plant.ok) := interlock_mustNot _
theorem plant_must :
    DoesWhenAllowed (interlockStep Plant.ok) .start Interlocked.Running (Interlocked.Ready Plant.ok) :=
  interlock_must _
theorem plant_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Plant)) .start Interlocked.Running
      (Interlocked.Ready Plant.ok) := interlock_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-- One pest found stops the work, however clean everything else is. -/
theorem pest_stops_work (s : Interlocked Plant) :
    (interlockStep Plant.ok s (.conditionBecomes ⟨true, true, false, true, true⟩)).running = false :=
  interlock_loss_stops _ _ _ rfl

/-- A guide dog where it could contaminate stops the work too; a guide dog in a named area where it
cannot contaminate does not (D14: no change control). -/
theorem dog_where_it_cannot_contaminate (s : Interlocked Plant) :
    (interlockStep Plant.ok s (.conditionBecomes ⟨true, true, true, false, true⟩)).running = false ∧
    Plant.ok ⟨true, true, true, true, true⟩ = true :=
  ⟨interlock_loss_stops _ _ _ rfl, rfl⟩

/-! ## 111.15(c), (d)(3): cleaners, pesticides, and other toxic materials -/

/-- A cleaning compound or sanitizing agent. -/
structure Cleaner where
  freeOfPathogens : Bool
  safeInUse       : Bool
  adequateInUse   : Bool
  deriving Repr, DecidableEq

def Cleaner.ok (c : Cleaner) : Bool := c.freeOfPathogens && c.safeInUse && c.adequateInUse

theorem r111_15_c1_mustNot :
    NeverWithout (gatedStep Cleaner.ok) Gated.Done (Gated.Complete Cleaner.ok) := gated_mustNot _
theorem r111_15_c1_must :
    DoesWhenAllowed (gatedStep Cleaner.ok) () Gated.Done (Gated.Complete Cleaner.ok) := gated_must _
theorem r111_15_c1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Cleaner.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- The only four reasons a toxic material may be in the plant, 111.15(c)(2)(i) to (iv). -/
inductive ToxicPurpose where
  | sanitation
  | laboratoryTesting
  | plantOrEquipment
  | plantOperations
  deriving Repr, DecidableEq

structure ToxicMaterial where
  necessaryFor : Option ToxicPurpose
  identified   : Bool
  heldSafely   : Bool   -- held so that it cannot contaminate
  precautions  : Bool   -- for use, such as covering product before spraying
  deriving Repr, DecidableEq

def ToxicMaterial.ok (t : ToxicMaterial) : Bool :=
  t.necessaryFor.isSome && t.identified && t.heldSafely && t.precautions

/-- 111.15(c)(2), (c)(3), (d)(3) must not: a toxic material is never held or used in the plant without
one of the four reasons, a label, safe storage, and precautions. -/
theorem r111_15_toxic_mustNot :
    NeverWithout (gatedStep ToxicMaterial.ok) Gated.Done (Gated.Complete ToxicMaterial.ok) := gated_mustNot _
theorem r111_15_toxic_must :
    DoesWhenAllowed (gatedStep ToxicMaterial.ok) () Gated.Done (Gated.Complete ToxicMaterial.ok) := gated_must _
theorem r111_15_toxic_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ToxicMaterial.ok) :=
  gated_doNothingFails _ ⟨some .sanitation, true, true, true⟩ rfl

/-- With no reason to be there, it does not belong in the plant, however well it is stored. -/
theorem no_reason_no_toxic : ToxicMaterial.ok ⟨none, true, true, true⟩ = false := rfl

/-! ## 111.15(e), (f): water and plumbing -/

structure Water where
  safeAndSanitary     : Bool   -- (e)(1), with suitable temperature and pressure
  mayBecomeComponent  : Bool   -- (e)(2) it touches components, supplements, or contact surfaces
  meetsWaterLaw       : Bool   -- Federal, State, and local requirements
  doesNotContaminate  : Bool
  recordsShowIt       : Bool   -- 111.23(c)
  deriving Repr, DecidableEq

def Water.ok (w : Water) : Bool :=
  w.safeAndSanitary && (!w.mayBecomeComponent || (w.meetsWaterLaw && w.doesNotContaminate && w.recordsShowIt))

/-- 111.15(e), 111.23(c) must not: water is never in use when it is not safe, or, where it may become part
of the product, when it does not meet the water rules or no record shows that it does. -/
theorem r111_15_e_mustNot :
    NeverBecomes (interlockStep Water.ok) (Interlocked.RunningUnmet Water.ok) := interlock_mustNot _
theorem r111_15_e_must :
    DoesWhenAllowed (interlockStep Water.ok) .start Interlocked.Running (Interlocked.Ready Water.ok) :=
  interlock_must _
theorem r111_15_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Water)) .start Interlocked.Running
      (Interlocked.Ready Water.ok) := interlock_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-- Good water with no record is treated as water nobody has checked. -/
theorem unrecorded_water_not_used : Water.ok ⟨true, true, true, true, false⟩ = false := rfl

/-- Plumbing, where waste water and clean water could meet (111.15(f)(5)). -/
structure Plumbing where
  noBackflow        : Bool
  noCrossConnection : Bool
  deriving Repr, DecidableEq

def Plumbing.ok (p : Plumbing) : Bool := p.noBackflow && p.noCrossConnection

theorem r111_15_f_mustNot :
    NeverBecomes (interlockStep Plumbing.ok) (Interlocked.RunningUnmet Plumbing.ok) := interlock_mustNot _
theorem r111_15_f_must :
    DoesWhenAllowed (interlockStep Plumbing.ok) .start Interlocked.Running (Interlocked.Ready Plumbing.ok) :=
  interlock_must _
theorem r111_15_f_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Plumbing)) .start Interlocked.Running
      (Interlocked.Ready Plumbing.ok) := interlock_doNothingFails _ ⟨true, true⟩ rfl

/-! ## 111.20: design and construction -/

/-- For each operation in 111.20(c)(1) to (7): it has a separate or defined area, or another control
system that keeps things apart. -/
structure Areas where
  receivingAndHolding   : Bool   -- (1)
  awaitingDecision      : Bool   -- (2) kept apart from material that can be used
  productTypes          : Bool   -- (3) different supplements, foods, cosmetics, and drugs
  laboratory            : Bool   -- (4)
  cleaningSurfaces      : Bool   -- (5)
  packagingAndLabeling  : Bool   -- (6)
  holdingProduct        : Bool   -- (7)
  usesOtherSystem       : Bool   -- at least one operation relies on another control system rather
                                 --   than a separate or defined area
  systemPrevents        : Bool   -- that system actually prevents contamination and mixups (it stops
                                 --   someone using held or other material), not only records a status
  deriving Repr, DecidableEq

/-- 111.20(c): the two routes the regulation names, each with its condition (D9). A separate or
defined area; or another control system, which counts only when it actually prevents contamination
and mixups. -/
def Areas.ok (a : Areas) : Bool :=
  a.receivingAndHolding && a.awaitingDecision && a.productTypes && a.laboratory && a.cleaningSurfaces &&
  a.packagingAndLabeling && a.holdingProduct && (!a.usesOtherSystem || a.systemPrevents)

/-- A control system that only records a status, while nothing stops someone taking held material,
does not count. -/
theorem status_only_system_fails :
    Areas.ok ⟨true, true, true, true, true, true, true, true, false⟩ = false := rfl

/-- 111.20(c) must not: the plant is never in use while one of the seven operations has no area and no
system that keeps it apart. -/
theorem r111_20_c_mustNot :
    NeverBecomes (interlockStep Areas.ok) (Interlocked.RunningUnmet Areas.ok) := interlock_mustNot _
theorem r111_20_c_must :
    DoesWhenAllowed (interlockStep Areas.ok) .start Interlocked.Running (Interlocked.Ready Areas.ok) :=
  interlock_must _
theorem r111_20_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Areas)) .start Interlocked.Running
      (Interlocked.Ready Areas.ok) :=
  interlock_doNothingFails _ ⟨true, true, true, true, true, true, true, false, false⟩ rfl

/-- The design features in 111.20(d)(1)(i) to (v). -/
structure DesignFeatures where
  cleanableSurfaces  : Bool   -- (i) floors, walls, and ceilings
  noDripping         : Bool   -- (ii) fixtures, ducts, and pipes
  ventilation        : Bool   -- (iii)
  climateNeeded      : Bool   -- (iv) temperature and humidity control is necessary for quality
  climateControlled  : Bool   -- (iv)
  clearAisles        : Bool   -- (v)
  deriving Repr, DecidableEq

def DesignFeatures.ok (d : DesignFeatures) : Bool :=
  d.cleanableSurfaces && d.noDripping && d.ventilation && (!d.climateNeeded || d.climateControlled) && d.clearAisles

theorem r111_20_d1_mustNot :
    NeverWithout (gatedStep DesignFeatures.ok) Gated.Done (Gated.Complete DesignFeatures.ok) := gated_mustNot _
theorem r111_20_d1_must :
    DoesWhenAllowed (gatedStep DesignFeatures.ok) () Gated.Done (Gated.Complete DesignFeatures.ok) := gated_must _
theorem r111_20_d1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete DesignFeatures.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true⟩ rfl

/-- Glass, or something that breaks like glass, hanging over a work area (111.20(f)). -/
structure OverheadGlass where
  overExposedProduct : Bool
  safetyType         : Bool
  otherProtection    : Bool   -- the plant is built so that breakage cannot contaminate
  deriving Repr, DecidableEq

def OverheadGlass.ok (g : OverheadGlass) : Bool := !g.overExposedProduct || g.safetyType || g.otherProtection

theorem r111_20_f_mustNot :
    NeverBecomes (interlockStep OverheadGlass.ok) (Interlocked.RunningUnmet OverheadGlass.ok) := interlock_mustNot _
theorem r111_20_f_must :
    DoesWhenAllowed (interlockStep OverheadGlass.ok) .start Interlocked.Running
      (Interlocked.Ready OverheadGlass.ok) := interlock_must _
theorem r111_20_f_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent OverheadGlass)) .start Interlocked.Running
      (Interlocked.Ready OverheadGlass.ok) := interlock_doNothingFails _ ⟨true, true, false⟩ rfl

/-- An ordinary light bulb over an open tank stops the work. -/
theorem plain_bulb_stops_work : OverheadGlass.ok ⟨true, false, false⟩ = false := rfl

end GmpRules.Part111.SubpartC
