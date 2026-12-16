import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 211.46: ventilation, air filtration, air heating and cooling

Most of this section is judgment ("adequate ventilation", "when appropriate"). One sentence in (c)
is a hard rule: if air is recirculated to production areas, measures are taken to control the dust
it would carry back. Paragraph (d), penicillin air handling, is in `Penicillin.lean`, where it
shares a model with 211.42(d).
-/

namespace GmpRules.Part211.S211_46
open GmpRules

/-- The air supplied to a production area. -/
structure AirSupply where
  recirculated        : Bool   -- some of the air comes back from inside the plant
  dustControlWorking  : Bool   -- the dust-control measure is in place and working
  deriving Repr, DecidableEq

/-- Air may be supplied when none of it is recirculated, or when the dust control is working. -/
def AirSupply.ok (a : AirSupply) : Bool := !a.recirculated || a.dustControlWorking

/-- 211.46(c) must not: recirculated air never reaches a production area while the dust-control
measure is missing or not working. If the measure fails, recirculation stops. -/
theorem r211_46_c_recirculation_mustNot :
    NeverBecomes (interlockStep AirSupply.ok) (Interlocked.RunningUnmet AirSupply.ok) :=
  interlock_mustNot _

/-- 211.46(c) must: recirculated air can be supplied while the dust control is working. -/
theorem r211_46_c_recirculation_must :
    DoesWhenAllowed (interlockStep AirSupply.ok) .start Interlocked.Running
      (Interlocked.Ready AirSupply.ok) :=
  interlock_must _

theorem r211_46_c_recirculation_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent AirSupply)) .start Interlocked.Running
      (Interlocked.Ready AirSupply.ok) :=
  interlock_doNothingFails _ { recirculated := true, dustControlWorking := true } rfl

/-- Recirculated air with no working dust control does not meet the rule; fresh air alone does. -/
example : AirSupply.ok { recirculated := true, dustControlWorking := false } = false := rfl
example : AirSupply.ok { recirculated := false, dustControlWorking := false } = true := rfl

end GmpRules.Part211.S211_46
