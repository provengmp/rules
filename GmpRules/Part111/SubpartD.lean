import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR Part 111, Subpart D: equipment and utensils

Equipment is built so that it can be cleaned, is calibrated before its first use and on time after that,
is clean (and, for dry products, dry) whenever it is in use, and is changed only with the approval of
quality control personnel.
-/

namespace GmpRules.Part111.SubpartD
open GmpRules

/-- What the written procedures for this subpart cover, 111.25(a) to (c). -/
structure EquipmentProcedures where
  calibratingInstruments : Bool   -- (a)
  checkingAutomated      : Bool   -- (b) automated, mechanical, and electronic equipment
  cleaning               : Bool   -- (c) maintaining, cleaning, and sanitizing
  deriving Repr, DecidableEq

def EquipmentProcedures.ok (p : EquipmentProcedures) : Bool :=
  p.calibratingInstruments && p.checkingAutomated && p.cleaning

theorem r111_25_mustNot :
    NeverWithout (gatedStep EquipmentProcedures.ok) Gated.Done (Gated.Complete EquipmentProcedures.ok) :=
  gated_mustNot _
theorem r111_25_must :
    DoesWhenAllowed (gatedStep EquipmentProcedures.ok) () Gated.Done (Gated.Complete EquipmentProcedures.ok) :=
  gated_must _
theorem r111_25_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete EquipmentProcedures.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- How a piece of equipment is built and installed, 111.27(a)(3) and (4). -/
structure Build where
  easyToClean        : Bool   -- (3)(i) the equipment and the spaces next to it
  touchesProduct     : Bool
  corrosionResistant : Bool   -- (3)(ii) needed if it touches components or supplements
  nontoxic           : Bool   -- (3)(iii)
  withstandsUse      : Bool   -- (3)(iv) the environment, the product, and the cleaners
  keptProtective     : Bool   -- (3)(v) maintained so that it contaminates nothing
  smoothSeams        : Bool   -- (4)
  deriving Repr, DecidableEq

def Build.ok (b : Build) : Bool :=
  b.easyToClean && (!b.touchesProduct || b.corrosionResistant) && b.nontoxic && b.withstandsUse &&
  b.keptProtective && b.smoothSeams

/-- 111.27(a)(3), (4) must not: equipment without one of these properties is never in use. Rust that
appears later takes it out of use. -/
theorem r111_27_a3_mustNot :
    NeverBecomes (interlockStep Build.ok) (Interlocked.RunningUnmet Build.ok) := interlock_mustNot _
theorem r111_27_a3_must :
    DoesWhenAllowed (interlockStep Build.ok) .start Interlocked.Running (Interlocked.Ready Build.ok) :=
  interlock_must _
theorem r111_27_a3_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Build)) .start Interlocked.Running
      (Interlocked.Ready Build.ok) := interlock_doNothingFails _ ⟨true, true, true, true, true, true, true⟩ rfl

/-- A freezer, refrigerator, or other cold storage compartment (111.27(a)(5)). -/
structure ColdStorage where
  accurateDevice    : Bool   -- (i) indicates the temperature accurately
  temperatureRecorded : Bool -- (i) by the device, or by hand
  automaticRegulator : Bool  -- (ii)
  automaticAlarm    : Bool   -- (ii) or an alarm, when the temperature is set by hand
  alarmReachesPerson : Bool  -- the alarm reaches a responsible person at any hour (strict reading, D0)
  deriving Repr, DecidableEq

/-- Both routes of (ii) stay (ProvenGMP baseline): an automatic regulator, or an automated alarm; the alarm
counts only when it reaches a responsible person at any hour. -/
def ColdStorage.ok (c : ColdStorage) : Bool :=
  c.accurateDevice && c.temperatureRecorded &&
  (c.automaticRegulator || (c.automaticAlarm && c.alarmReachesPerson))

theorem r111_27_a5_mustNot :
    NeverBecomes (interlockStep ColdStorage.ok) (Interlocked.RunningUnmet ColdStorage.ok) := interlock_mustNot _
theorem r111_27_a5_must :
    DoesWhenAllowed (interlockStep ColdStorage.ok) .start Interlocked.Running (Interlocked.Ready ColdStorage.ok) :=
  interlock_must _
theorem r111_27_a5_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent ColdStorage)) .start Interlocked.Running
      (Interlocked.Ready ColdStorage.ok) := interlock_doNothingFails _ ⟨true, true, true, false, false⟩ rfl

/-- A refrigerator set by hand, with no alarm, cannot hold product. -/
theorem manual_cold_needs_alarm : ColdStorage.ok ⟨true, true, false, false, false⟩ = false := rfl
/-- An alarm that rings where nobody hears it does not count. -/
theorem unheard_alarm_fails : ColdStorage.ok ⟨true, true, false, true, false⟩ = false := rfl

/-- An instrument or control (111.27(a)(6), (b), and (c)). -/
structure Instrument where
  calibratedBeforeFirstUse : Bool
  daysSinceCalibration     : Nat
  intervalDays             : Nat    -- from the manufacturer, or the firm's own routine interval
  agreesWithStandard       : Bool   -- (a)(6)(i) accurate and precise against the reference standard
  maintained               : Bool   -- (a)(6)(ii) adequately maintained
  enoughForUses            : Bool   -- (a)(6)(iii) instruments of this kind are adequate in number for
                                    --   their designated uses (no use goes without one, none is shared
                                    --   beyond what the uses allow)
  manufacturerInterval     : Bool   -- (b)(2) the interval is the frequency the manufacturer specifies
                                    --   in writing
  ownIntervalSupported     : Bool   -- (b)(3) otherwise: the firm's own interval is written and its
                                    --   calibration history shows it keeps the instrument accurate
                                    --   and precise
  deriving Repr, DecidableEq

/-- 111.27(b): the interval counts only by one of the regulation's two routes, each with its
condition (D9): the manufacturer's written frequency, or the firm's own interval that is shown to
ensure accuracy and precision. -/
def Instrument.intervalOk (i : Instrument) : Bool := i.manufacturerInterval || i.ownIntervalSupported

def Instrument.ok (i : Instrument) : Bool :=
  i.calibratedBeforeFirstUse && i.intervalOk && decide (i.daysSinceCalibration ≤ i.intervalDays) &&
  i.agreesWithStandard && i.maintained && i.enoughForUses

/-- 111.27(a)(6), (b), (c) must not: an instrument is never in use before its first calibration,
after its due date, on an interval that is neither the manufacturer's nor a supported one of the
firm's, when it does not agree with the reference standard, when it is not maintained, or when there
are not enough instruments for their designated uses. -/
theorem r111_27_b_mustNot :
    NeverBecomes (interlockStep Instrument.ok) (Interlocked.RunningUnmet Instrument.ok) := interlock_mustNot _
theorem r111_27_b_must :
    DoesWhenAllowed (interlockStep Instrument.ok) .start Interlocked.Running (Interlocked.Ready Instrument.ok) :=
  interlock_must _
theorem r111_27_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Instrument)) .start Interlocked.Running
      (Interlocked.Ready Instrument.ok) :=
  interlock_doNothingFails _ ⟨true, 10, 180, true, true, true, true, false⟩ rfl

/-- A brand-new instrument that nobody has calibrated here is not used. -/
theorem new_instrument_waits : Instrument.ok ⟨false, 0, 180, true, true, true, true, false⟩ = false := rfl
/-- A firm's own ten-year interval that nobody can show keeps the instrument accurate does not
count, even when the instrument is inside it. -/
theorem unsupported_interval_fails :
    Instrument.ok ⟨true, 10, 3650, true, true, true, false, false⟩ = false := rfl
/-- A firm's own interval that its calibration history supports counts (D9). -/
theorem supported_own_interval_ok :
    Instrument.ok ⟨true, 10, 90, true, true, true, false, true⟩ = true := rfl
/-- Too few instruments for their designated uses: none of them is fit for use. -/
theorem too_few_instruments_fail :
    Instrument.ok ⟨true, 10, 180, true, true, false, true, false⟩ = false := rfl

/-- The metric: the days since the last calibration are within the interval. -/
def CalibrationCurrent (daysSince interval : Nat) : Prop := daysSince ≤ interval

instance (d i : Nat) : Decidable (CalibrationCurrent d i) := by unfold CalibrationCurrent; infer_instance

theorem one_day_late_is_late : ¬ CalibrationCurrent 181 180 := by decide

/-- Compressed air or another gas blown onto product or a contact surface (111.27(a)(7)). -/
structure BlownGas where
  treated     : Bool
  shownClean  : Bool   -- the treatment leaves nothing in it that would contaminate
  deriving Repr, DecidableEq

def BlownGas.ok (g : BlownGas) : Bool := g.treated && g.shownClean

theorem r111_27_a7_mustNot :
    NeverBecomes (interlockStep BlownGas.ok) (Interlocked.RunningUnmet BlownGas.ok) := interlock_mustNot _
theorem r111_27_a7_must :
    DoesWhenAllowed (interlockStep BlownGas.ok) .start Interlocked.Running (Interlocked.Ready BlownGas.ok) :=
  interlock_must _
theorem r111_27_a7_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent BlownGas)) .start Interlocked.Running
      (Interlocked.Ready BlownGas.ok) := interlock_doNothingFails _ ⟨true, true⟩ rfl

/-- A contact surface that is about to be used, or is in use (111.27(d)). -/
structure Contact where
  maintained       : Bool   -- (d) kept in repair
  clean            : Bool
  sanitized        : Bool
  lowMoistureUse   : Bool   -- used for low-moisture components or supplements
  dry              : Bool
  storedProtected  : Bool   -- (7) kept safe from contamination since it was cleaned
  deriving Repr, DecidableEq

def Contact.ok (c : Contact) : Bool :=
  c.maintained && c.clean && c.sanitized && (!c.lowMoistureUse || c.dry) && c.storedProtected

/-- 111.27(d) must not: a contact surface is never in use while it is not maintained, dirty, not
sanitized, wet when it must be dry, or may have been contaminated since cleaning. An interruption that
may have contaminated it stops the work until it is cleaned again. -/
theorem r111_27_d_mustNot :
    NeverBecomes (interlockStep Contact.ok) (Interlocked.RunningUnmet Contact.ok) := interlock_mustNot _
theorem r111_27_d_must :
    DoesWhenAllowed (interlockStep Contact.ok) .start Interlocked.Running (Interlocked.Ready Contact.ok) :=
  interlock_must _
theorem r111_27_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Contact)) .start Interlocked.Running
      (Interlocked.Ready Contact.ok) := interlock_doNothingFails _ ⟨true, true, true, true, true, true⟩ rfl

/-- Clean but still wet is not ready for a dry powder. -/
theorem wet_surface_waits : Contact.ok ⟨true, true, true, true, false, true⟩ = false := rfl
/-- An interruption that may have contaminated the surface stops the work. -/
theorem interruption_stops_work (s : Interlocked Contact) :
    (interlockStep Contact.ok s (.conditionBecomes ⟨true, false, false, false, true, true⟩)).running = false :=
  interlock_loss_stops _ _ _ rfl
/-- A clean, sanitized surface that is in poor repair is not used. -/
theorem unmaintained_surface_waits : Contact.ok ⟨false, true, true, false, true, true⟩ = false := rfl

/-- An article meant to be used once (111.27(d)(5)). -/
structure SingleUse where
  storedInContainer : Bool
  handledSafely     : Bool
  alreadyUsed       : Bool
  deriving Repr, DecidableEq

def SingleUse.ok (a : SingleUse) : Bool := a.storedInContainer && a.handledSafely && !a.alreadyUsed

theorem r111_27_d5_mustNot :
    NeverWithout (gatedStep SingleUse.ok) Gated.Done (Gated.Complete SingleUse.ok) := gated_mustNot _
theorem r111_27_d5_must :
    DoesWhenAllowed (gatedStep SingleUse.ok) () Gated.Done (Gated.Complete SingleUse.ok) := gated_must _
theorem r111_27_d5_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SingleUse.ok) :=
  gated_doNothingFails _ ⟨true, true, false⟩ rfl

/-- Automated, mechanical, or electronic equipment, including software (111.30). -/
structure Automated where
  suitable           : Bool   -- (b) works within the limits the process needs
  checksCurrent      : Bool   -- (c) calibrated, inspected, or checked on schedule
  checksReviewedByQc : Bool   -- (c)
  controlsApproved   : Bool   -- (e) by quality control personnel
  deriving Repr, DecidableEq

def Automated.ok (a : Automated) : Bool :=
  a.suitable && a.checksCurrent && a.checksReviewedByQc && a.controlsApproved

theorem r111_30_mustNot :
    NeverBecomes (interlockStep Automated.ok) (Interlocked.RunningUnmet Automated.ok) := interlock_mustNot _
theorem r111_30_must :
    DoesWhenAllowed (interlockStep Automated.ok) .start Interlocked.Running (Interlocked.Ready Automated.ok) :=
  interlock_must _
theorem r111_30_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Automated)) .start Interlocked.Running
      (Interlocked.Ready Automated.ok) := interlock_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- A change to an automated operation (111.30(d)). -/
structure AutomatedChange where
  approvedBy   : Option Role   -- `.qualityControlUnit` stands for quality control personnel
  byAuthorized : Bool          -- made only by authorized personnel
  deriving Repr, DecidableEq

def AutomatedChange.ok (c : AutomatedChange) : Bool :=
  decide (c.approvedBy = some .qualityControlUnit) && c.byAuthorized

theorem r111_30_d_mustNot :
    NeverWithout (gatedStep AutomatedChange.ok) Gated.Done (Gated.Complete AutomatedChange.ok) := gated_mustNot _
theorem r111_30_d_must :
    DoesWhenAllowed (gatedStep AutomatedChange.ok) () Gated.Done (Gated.Complete AutomatedChange.ok) :=
  gated_must _
theorem r111_30_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AutomatedChange.ok) :=
  gated_doNothingFails _ ⟨some .qualityControlUnit, true⟩ (by decide)

/-- Production cannot approve its own software change. -/
theorem production_cannot_approve : AutomatedChange.ok ⟨some .production, true⟩ = false := by decide

/-- The record of one calibration, 111.35(b)(3)(i) to (vii). -/
structure CalibrationRecord where
  instrument        : Bool   -- (i)
  date              : Bool   -- (ii)
  referenceStandard : Bool   -- (iii) with its certification and recertification history
  methodAndLimits   : Bool   -- (iv)
  readings          : Bool   -- (v)
  limitsMet         : Bool
  recalibration     : Bool   -- (vi) method and readings, if a limit was not met
  initials          : Bool   -- (vii)
  deriving Repr, DecidableEq

def CalibrationRecord.ok (r : CalibrationRecord) : Bool :=
  r.instrument && r.date && r.referenceStandard && r.methodAndLimits && r.readings &&
  (r.limitsMet || r.recalibration) && r.initials

theorem r111_35_b3_mustNot :
    NeverWithout (gatedStep CalibrationRecord.ok) Gated.Done (Gated.Complete CalibrationRecord.ok) :=
  gated_mustNot _
theorem r111_35_b3_must :
    DoesWhenAllowed (gatedStep CalibrationRecord.ok) () Gated.Done (Gated.Complete CalibrationRecord.ok) :=
  gated_must _
theorem r111_35_b3_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CalibrationRecord.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, false, true⟩ rfl

/-- "Failed, then adjusted" with no second reading is not a finished calibration. -/
theorem failed_calibration_needs_second_reading :
    CalibrationRecord.ok ⟨true, true, true, true, true, false, false, true⟩ = false := rfl

end GmpRules.Part111.SubpartD
