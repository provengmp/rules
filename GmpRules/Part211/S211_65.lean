import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 211.65: equipment construction

* (a) Surfaces that touch components, in-process materials or drug product do not react with them,
  add to them, or absorb them beyond the established requirements.
* (b) Substances the equipment needs to run, such as lubricants and coolants, do not get into the
  materials or the product.

Surfaces wear and seals leak, so both rules are interlocks: equipment found wanting stops.
-/

namespace GmpRules.Part211.S211_65
open GmpRules

/-! ## (a) Product-contact surfaces -/

/-- What has been shown about a piece of equipment's product-contact surfaces. Each of the three
effects must be shown to stay within the official or other established requirements. -/
structure ContactSurface where
  limitsEstablished   : Bool   -- the requirements it is judged against are written down
  reactionWithin      : Bool   -- does not react with the material beyond them
  additionWithin      : Bool   -- does not shed or leach into the material beyond them
  absorptionWithin    : Bool   -- does not take up the material beyond them
  deriving Repr, DecidableEq

def ContactSurface.ok (c : ContactSurface) : Bool :=
  c.limitsEstablished && c.reactionWithin && c.additionWithin && c.absorptionWithin

def soundSurface : ContactSurface :=
  { limitsEstablished := true, reactionWithin := true, additionWithin := true, absorptionWithin := true }

/-- 211.65(a) must not: equipment is never in use while a product-contact surface is reactive,
additive or absorptive beyond the established requirements, or has not been shown to be within
them. -/
theorem r211_65_a_mustNot :
    NeverBecomes (interlockStep ContactSurface.ok) (Interlocked.RunningUnmet ContactSurface.ok) :=
  interlock_mustNot _

/-- 211.65(a) must: equipment with sound surfaces can be used. -/
theorem r211_65_a_must :
    DoesWhenAllowed (interlockStep ContactSurface.ok) .start Interlocked.Running
      (Interlocked.Ready ContactSurface.ok) :=
  interlock_must _

theorem r211_65_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent ContactSurface)) .start Interlocked.Running
      (Interlocked.Ready ContactSurface.ok) :=
  interlock_doNothingFails _ soundSurface rfl

/-- A surface that starts to shed (a worn gasket, a corroded blade) takes the equipment out of use. -/
theorem shedding_surface_stops_use (s : Interlocked ContactSurface) :
    (interlockStep ContactSurface.ok s
      (.conditionBecomes { soundSurface with additionWithin := false })).running = false :=
  interlock_loss_stops _ _ _ rfl

/-! ## (b) Lubricants, coolants and other operating substances -/

/-- Can a lubricant, coolant or other operating substance reach the material or the product? -/
structure OperatingSubstance where
  reachesMaterial : Bool
  deriving Repr, DecidableEq

def OperatingSubstance.keptApart (o : OperatingSubstance) : Bool := !o.reachesMaterial

/-- 211.65(b) must not: equipment is never in use while an operating substance is reaching the
material or the product. (The strict baseline: no contact at all.) -/
theorem r211_65_b_mustNot :
    NeverBecomes (interlockStep OperatingSubstance.keptApart)
      (Interlocked.RunningUnmet OperatingSubstance.keptApart) :=
  interlock_mustNot _

/-- 211.65(b) must: equipment whose operating substances are kept apart can be used. -/
theorem r211_65_b_must :
    DoesWhenAllowed (interlockStep OperatingSubstance.keptApart) .start Interlocked.Running
      (Interlocked.Ready OperatingSubstance.keptApart) :=
  interlock_must _

theorem r211_65_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent OperatingSubstance)) .start Interlocked.Running
      (Interlocked.Ready OperatingSubstance.keptApart) :=
  interlock_doNothingFails _ { reachesMaterial := false } rfl

/-- A leak takes the equipment out of use at once. -/
theorem leak_stops_use (s : Interlocked OperatingSubstance) :
    (interlockStep OperatingSubstance.keptApart s (.conditionBecomes { reachesMaterial := true })).running
      = false :=
  interlock_loss_stops _ _ _ rfl

end GmpRules.Part211.S211_65
