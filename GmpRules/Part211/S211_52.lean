import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 211.52: washing and toilet facilities

The section lists what washing facilities include. The list is a hard rule; whether the facilities
are "adequate" and "easily accessible" is a judgment, named in the YAML.
-/

namespace GmpRules.Part211.S211_52
open GmpRules

/-- What the section says must be there for the people in a working area. -/
structure WashFacilities where
  hotWater      : Bool
  coldWater     : Bool
  soap          : Bool   -- soap or detergent
  drying        : Bool   -- air driers or single-service towels
  cleanToilets  : Bool
  deriving Repr, DecidableEq

def WashFacilities.complete (w : WashFacilities) : Bool :=
  w.hotWater && w.coldWater && w.soap && w.drying && w.cleanToilets

def stocked : WashFacilities :=
  { hotWater := true, coldWater := true, soap := true, drying := true, cleanToilets := true }

/-- 211.52 must not: people are never working in an area whose washing facilities lack any listed
item. If one runs out, it is restored before work goes on. -/
theorem r211_52_mustNot :
    NeverBecomes (interlockStep WashFacilities.complete) (Interlocked.RunningUnmet WashFacilities.complete) :=
  interlock_mustNot _

/-- 211.52 must: with every item in place, work can go on. -/
theorem r211_52_must :
    DoesWhenAllowed (interlockStep WashFacilities.complete) .start Interlocked.Running
      (Interlocked.Ready WashFacilities.complete) :=
  interlock_must _

theorem r211_52_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent WashFacilities)) .start Interlocked.Running
      (Interlocked.Ready WashFacilities.complete) :=
  interlock_doNothingFails _ stocked rfl

/-- No hot water: not complete. -/
example : WashFacilities.complete { stocked with hotWater := false } = false := rfl

end GmpRules.Part211.S211_52
