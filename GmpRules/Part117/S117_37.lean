import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 117.37: sanitary facilities and controls (human food)

Three hard rules sit among this section's "adequate" and "suitable" judgments. The water rules are
checklist gates (`Gated` in `Core.lean`): the step happens only when every item on its list is true.
The hand-washing rule is an interlock (`Interlock.lean`), because a sink can fail after work has
started: food work starts only while a working facility serves the area, and stops when it fails.

* water that contacts food, food-contact surfaces or food-packaging materials is used only when it is
  safe and of sanitary quality, and verified to be (117.37(a));
* water for food or food manufacturing is drawn only from a system with no backflow from, and no
  cross-connection with, waste-water or sewage piping (117.37(b)(5));
* food work in an area runs only while a hand-washing facility serving it works: running water at a
  suitable temperature, convenient to the area (117.37(e)).
-/

namespace GmpRules.Part117.S117_37
open GmpRules

/-! ## 117.37(a): water that contacts food is safe and sanitary -/

/-- The water at a point of use where it contacts food, food-contact surfaces or packaging. -/
structure ContactWater where
  safe              : Bool  -- safe: meets the drinking-water standard the firm adopted
  sanitaryQuality   : Bool  -- of adequate sanitary quality for this use
  verified          : Bool  -- the two above are shown by current test results or the supplier's report
  deriving Repr, DecidableEq

def ContactWater.ok (w : ContactWater) : Bool := w.safe && w.sanitaryQuality && w.verified

theorem water_mustNot :
    NeverWithout (gatedStep ContactWater.ok) Gated.Done (Gated.Complete ContactWater.ok) :=
  gated_mustNot ContactWater.ok

theorem water_must :
    DoesWhenAllowed (gatedStep ContactWater.ok) () Gated.Done (Gated.Complete ContactWater.ok) :=
  gated_must ContactWater.ok

theorem water_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ContactWater.ok) :=
  gated_doNothingFails ContactWater.ok ⟨true, true, true⟩ rfl

/-- Well water that has never been tested is not used on food, however clear it looks. -/
example : ContactWater.ok ⟨true, true, false⟩ = false := by decide

/-! ## 117.37(b)(5): no backflow or cross-connection -/

/-- The piping that would supply water for food or food manufacturing. -/
structure Supply where
  noCrossConnection : Bool  -- no connection between it and waste-water or sewage piping
  noBackflowPossible : Bool -- no path for backflow from waste-water or sewage piping (air gap or working preventer)
  deriving Repr, DecidableEq

def Supply.ok (s : Supply) : Bool := s.noCrossConnection && s.noBackflowPossible

theorem backflow_mustNot :
    NeverWithout (gatedStep Supply.ok) Gated.Done (Gated.Complete Supply.ok) :=
  gated_mustNot Supply.ok

theorem backflow_must :
    DoesWhenAllowed (gatedStep Supply.ok) () Gated.Done (Gated.Complete Supply.ok) :=
  gated_must Supply.ok

theorem backflow_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Supply.ok) :=
  gated_doNothingFails Supply.ok ⟨true, true⟩ rfl

/-- A hose left submerged in a floor drain is a cross-connection: the supply is not used. -/
example : Supply.ok ⟨false, false⟩ = false := by decide

/-! ## 117.37(e): hand-washing facilities -/

/-- The hand-washing facility serving an area where food, food-contact surfaces or packaging are handled. -/
structure HandWash where
  provided          : Bool  -- a hand-washing facility serves the area
  runningWater      : Bool  -- it furnishes running water now
  suitableTemp      : Bool  -- at the temperature the firm's written criteria set
  convenient        : Bool  -- convenient to the area, by the firm's written criteria
  adequate          : Bool  -- stocked and working as the firm's written criteria set (for example soap, drying)
  deriving Repr, DecidableEq

def HandWash.ok (h : HandWash) : Bool :=
  h.provided && h.runningWater && h.suitableTemp && h.convenient && h.adequate

/-- Must not: food work is never running in an area that no working hand-washing facility serves,
whether the facility was out before work started or failed while it ran. -/
theorem handwash_mustNot :
    NeverBecomes (interlockStep HandWash.ok) (Interlocked.RunningUnmet HandWash.ok) :=
  interlock_mustNot HandWash.ok

/-- Must: food work can start in an area a working hand-washing facility serves. -/
theorem handwash_must :
    DoesWhenAllowed (interlockStep HandWash.ok) .start Interlocked.Running
      (Interlocked.Ready HandWash.ok) :=
  interlock_must HandWash.ok

/-- A plant that never runs food work, even beside a working sink, fails the must. -/
theorem handwash_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent HandWash)) .start Interlocked.Running
      (Interlocked.Ready HandWash.ok) :=
  interlock_doNothingFails HandWash.ok ⟨true, true, true, true, true⟩ rfl

/-- The water to the area's only sink is shut off during a shift: food work there stops at once. -/
theorem handwash_loss_stops (s : Interlocked HandWash) (h : HandWash) (hw : h.ok = false) :
    (interlockStep HandWash.ok s (.conditionBecomes h)).running = false :=
  interlock_loss_stops HandWash.ok s h hw

/-- A sink with its water shut off does not count: food work in the area does not start. -/
example : HandWash.ok ⟨true, false, true, true, true⟩ = false := by decide

end GmpRules.Part117.S117_37
