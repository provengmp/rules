import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 211.48: plumbing

* (a) Potable water is supplied under continuous positive pressure, in a system free of defects
  that could contaminate a drug product, and only when it meets EPA's drinking water standards
  (40 CFR part 141).
* (b) A drain connected directly to a sewer has an air break or another mechanical device against
  back-siphonage.

Why pressure matters: when a pipe loses pressure, dirty water can be drawn in through a leak or an
open connection. So the strict reading here is that after any loss of pressure, or any repair, the
water is an unknown. It is not supplied again until a new test shows it meets the standard.
-/

namespace GmpRules.Part211.S211_48
open GmpRules

/-! ## (a) Potable water -/

/-- The potable water system. -/
structure Water where
  pressurePositive : Bool   -- positive pressure right now
  openDefect       : Bool   -- a known defect that could contaminate product, not yet repaired
  meetsStandard    : Bool   -- the latest test, taken since the last interruption, meets 40 CFR 141
  supplied         : Bool   -- water is being supplied for use
  deriving Repr, DecidableEq

inductive WaterEvent where
  | pressureLost
  | pressureRestored
  | defectFound
  | defectRepaired
  | testResult (pass : Bool)
  | supply
  | shutOff
  deriving Repr

/-- Everything needed before water is supplied. -/
def Water.ReadyToSupply (w : Water) : Prop :=
  w.pressurePositive = true ∧ w.openDefect = false ∧ w.meetsStandard = true

instance (w : Water) : Decidable w.ReadyToSupply := by unfold Water.ReadyToSupply; infer_instance

/-- The reference system: supply stops at once when pressure is lost, a defect is found, or a test
fails, and an interruption or a repair makes the old test result worthless. -/
def waterStep (w : Water) : WaterEvent → Water
  | .pressureLost     => { w with pressurePositive := false, meetsStandard := false, supplied := false }
  | .pressureRestored => { w with pressurePositive := true }
  | .defectFound      => { w with openDefect := true, supplied := false }
  | .defectRepaired   => if w.openDefect then { w with openDefect := false, meetsStandard := false, supplied := false } else w
  | .testResult pass  =>
      -- a sample taken while the system is without pressure, or with an open defect, does not
      -- show what the restored system delivers, so it never counts as a passing result
      { w with meetsStandard := pass && w.pressurePositive && !w.openDefect,
               supplied := w.supplied && pass }
  | .supply           => if w.ReadyToSupply then { w with supplied := true } else w
  | .shutOff          => { w with supplied := false }

/-- Water is supplied without positive pressure, or through a system with an open defect. -/
def SuppliedWithoutIntegrity (w : Water) : Prop :=
  w.supplied = true ∧ (w.pressurePositive = false ∨ w.openDefect = true)

/-- Water that does not meet (or is not known to meet) the standard is supplied. -/
def SuppliedBelowStandard (w : Water) : Prop := w.supplied = true ∧ w.meetsStandard = false

/-- Any of the things 211.48(a) forbids. -/
def BadSupply (w : Water) : Prop := w.supplied = true ∧ ¬ w.ReadyToSupply

/-- All of 211.48(a) at once: water is never supplied unless the pressure is positive, no defect is
open, and the latest test meets the standard. -/
theorem r211_48_a_mustNot : NeverBecomes waterStep BadSupply := by
  intro w e good bad
  unfold BadSupply Water.ReadyToSupply at good bad
  cases e <;> simp only [waterStep] at bad <;> (try split at bad) <;> simp_all [Water.ReadyToSupply]

/-- Water is being supplied. -/
def Supplied (w : Water) : Prop := w.supplied = true

/-- 211.48(a) must: when pressure is positive, the system is free of defects and the water meets
the standard, water is supplied. -/
theorem r211_48_a_must : DoesWhenAllowed waterStep .supply Supplied Water.ReadyToSupply := by
  intro w h _
  simp [waterStep, h, Supplied]

theorem r211_48_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := WaterEvent)) .supply Supplied Water.ReadyToSupply :=
  doNothing_fails_must _ _ _
    { pressurePositive := true, openDefect := false, meetsStandard := true, supplied := false }
    (by decide) (by simp [Supplied])

/-- A sound state never has water supplied below standard, or without pressure, or with a defect. -/
theorem good_supply_is_sound (w : Water) (h : ¬ BadSupply w) :
    ¬ SuppliedBelowStandard w ∧ ¬ SuppliedWithoutIntegrity w := by
  unfold BadSupply Water.ReadyToSupply at h
  unfold SuppliedBelowStandard SuppliedWithoutIntegrity
  cases w with
  | mk p d m s => cases p <;> cases d <;> cases m <;> cases s <;> simp_all

/-- Failing water is cut off at once, and cannot be supplied again on the failing result. -/
theorem failing_water_is_cut_off (w : Water) :
    (waterStep w (.testResult false)).supplied = false ∧
    (waterStep (waterStep w (.testResult false)) .supply).supplied = false := by
  simp [waterStep, Water.ReadyToSupply]

/-- After a loss of pressure, getting the pressure back is not enough: water stays off until a new
test result. -/
theorem pressure_loss_needs_new_test (w : Water) :
    (run waterStep w [.pressureLost, .pressureRestored, .supply]).supplied = false := by
  simp [run, waterStep, Water.ReadyToSupply]

/-- A test taken while the pressure was still lost does not count, even after the pressure returns:
the water stays off. -/
theorem test_without_pressure_does_not_count (w : Water) :
    (run waterStep w [.pressureLost, .testResult true, .pressureRestored, .supply]).supplied = false := by
  simp [run, waterStep, Water.ReadyToSupply]

/-- With a new passing result, supply resumes. -/
example : (run waterStep
    { pressurePositive := true, openDefect := false, meetsStandard := true, supplied := true }
    [.pressureLost, .pressureRestored, .testResult true, .supply]).supplied = true := by decide

/-! ## (a) The standard itself: a metric

40 CFR part 141 sets a limit for each contaminant. Water meets the maximum limits only when
**every** limited contaminant has a result, and every result is at or below its limit. A contaminant
nobody tested for counts as not met. -/

/-- One contaminant's number (`contaminant` is an index into the firm's table of 40 CFR part 141
limits) with an amount in micrograms per liter. -/
structure Amount where
  contaminant : Nat
  microgPerL  : Nat
  deriving Repr, DecidableEq

/-- Every limit has at least one result, and no result for it is above the limit. -/
def MeetsLimits (limits results : List Amount) : Bool :=
  limits.all fun l =>
    results.any (fun r => r.contaminant == l.contaminant) &&
    results.all (fun r => r.contaminant != l.contaminant || decide (r.microgPerL ≤ l.microgPerL))

/-- Two limits from 40 CFR 141.62, for the worked examples: arsenic (number 1) 10 micrograms per
liter, and nitrate as nitrogen (number 2) 10 milligrams, that is 10,000 micrograms, per liter. -/
def exampleLimits : List Amount := [⟨1, 10⟩, ⟨2, 10000⟩]

/-- Both at or below the limit: met. -/
example : MeetsLimits exampleLimits [⟨1, 3⟩, ⟨2, 4200⟩] = true := by decide
/-- Arsenic over the limit: not met. -/
example : MeetsLimits exampleLimits [⟨1, 12⟩, ⟨2, 4200⟩] = false := by decide
/-- A later good result does not cancel a bad one in the same set: not met. -/
example : MeetsLimits exampleLimits [⟨1, 12⟩, ⟨1, 3⟩, ⟨2, 4200⟩] = false := by decide

/-- A contaminant with a limit but no result means the standard is not shown to be met. -/
theorem untested_is_not_met (l : Amount) (limits : List Amount) : MeetsLimits (l :: limits) [] = false := by
  simp [MeetsLimits]

/-! ## (b) Drains -/

/-- A floor or process drain. -/
structure Drain where
  directToSewer   : Bool
  backflowDevice  : Bool   -- an air break or another mechanical device to prevent back-siphonage
  deriving Repr, DecidableEq

def Drain.ok (d : Drain) : Bool := !d.directToSewer || d.backflowDevice

/-- 211.48(b) must not: a drain connected directly to a sewer is never in use without an air break
or other mechanical device. If the device is removed or fails, the drain goes out of use. -/
theorem r211_48_b_mustNot :
    NeverBecomes (interlockStep Drain.ok) (Interlocked.RunningUnmet Drain.ok) :=
  interlock_mustNot _

/-- 211.48(b) must: a drain with its air break can be used. -/
theorem r211_48_b_must :
    DoesWhenAllowed (interlockStep Drain.ok) .start Interlocked.Running (Interlocked.Ready Drain.ok) :=
  interlock_must _

theorem r211_48_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Drain)) .start Interlocked.Running
      (Interlocked.Ready Drain.ok) :=
  interlock_doNothingFails _ { directToSewer := true, backflowDevice := true } rfl

/-- A drain straight to the sewer with no device does not pass. -/
example : Drain.ok { directToSewer := true, backflowDevice := false } = false := rfl

end GmpRules.Part211.S211_48
