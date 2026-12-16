import GmpRules.Core

/-!
# Cosmetics baseline: equipment (topic `cosmetics.equipment`)

FDA has not yet written a cosmetics GMP rule. These rules are ProvenGMP's baseline for equipment,
carried over from the strict readings of the drug and supplement rules (21 CFR 211.63 to 211.72 and
211.182; 111.25 to 111.35 and 111.117) and adapted to cosmetics. Each requirement in the YAML says
whether it is expected in FDA's future rule or good industry practice.

Most rules are checklist gates (`Core.lean`'s `Gated`): equipment is used, a procedure takes effect,
or a log entry is accepted only when every listed item is true. Each item that matters on its own has
its own small theorem, so no item can drop out of the list unnoticed.
-/

namespace GmpRules.Cosmetics.Equipment
open GmpRules

/-! ## Before a batch: is this equipment ready? -/

/-- Everything that must be true before a piece of equipment is used for a batch. -/
structure Ready where
  fitForUse              : Bool   -- design, size and place were assessed and documented for this use
  contactSurfacesShown   : Bool   -- product-contact surfaces shown not to react, shed or absorb
  noLubricantContact     : Bool   -- no lubricant or coolant can reach the product
  cleanedSinceLastBatch  : Bool   -- cleaned (and sanitized where the firm's rule says so) after the last batch
  maintenanceCurrent     : Bool   -- no maintenance overdue
  previousIdRemoved      : Bool   -- the last batch's labels and markings are removed
  protectedSinceCleaning : Bool   -- kept protected since it was cleaned
  inspectedJustBefore    : Bool   -- inspected for cleanliness immediately before this batch
  calibrationCurrent     : Bool   -- every measuring device on it is within its calibration interval and passed
  workLogged             : Bool   -- the cleaning and maintenance that make it ready are in its log
  deriving Repr, DecidableEq

def Ready.ok (r : Ready) : Bool :=
  r.fitForUse && r.contactSurfacesShown && r.noLubricantContact && r.cleanedSinceLastBatch &&
  r.maintenanceCurrent && r.previousIdRemoved && r.protectedSinceCleaning && r.inspectedJustBefore &&
  r.calibrationCurrent && r.workLogged

/-- Must not: equipment is never used for a batch while any item on the list is false. -/
theorem use_mustNot : NeverWithout (gatedStep Ready.ok) Gated.Done (Gated.Complete Ready.ok) :=
  gated_mustNot _
/-- Must: equipment that is ready can be used. -/
theorem use_must : DoesWhenAllowed (gatedStep Ready.ok) () Gated.Done (Gated.Complete Ready.ok) :=
  gated_must _
/-- A plant that never uses its equipment fails the must. -/
theorem use_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Ready.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true, true, true, true⟩ rfl

theorem unassessed_design_blocks (r : Ready) (h : r.fitForUse = false) : r.ok = false := by
  simp [Ready.ok, h]
theorem unproven_surface_blocks (r : Ready) (h : r.contactSurfacesShown = false) : r.ok = false := by
  simp [Ready.ok, h]
theorem lubricant_contact_blocks (r : Ready) (h : r.noLubricantContact = false) : r.ok = false := by
  simp [Ready.ok, h]
theorem dirty_blocks (r : Ready) (h : r.cleanedSinceLastBatch = false) : r.ok = false := by
  simp [Ready.ok, h]
theorem overdue_maintenance_blocks (r : Ready) (h : r.maintenanceCurrent = false) : r.ok = false := by
  simp [Ready.ok, h]
theorem old_label_blocks (r : Ready) (h : r.previousIdRemoved = false) : r.ok = false := by
  simp [Ready.ok, h]
theorem unprotected_blocks (r : Ready) (h : r.protectedSinceCleaning = false) : r.ok = false := by
  simp [Ready.ok, h]
theorem stale_inspection_blocks (r : Ready) (h : r.inspectedJustBefore = false) : r.ok = false := by
  simp [Ready.ok, h]
theorem calibration_lapse_blocks (r : Ready) (h : r.calibrationCurrent = false) : r.ok = false := by
  simp [Ready.ok, h]
theorem unlogged_work_blocks (r : Ready) (h : r.workLogged = false) : r.ok = false := by
  simp [Ready.ok, h]

/-! ## Calibration: the firm's own interval, for ANY interval it picks -/

/-- One measuring device. `intervalDays` is the firm's own choice, written in its program. -/
structure Instrument where
  intervalDays : Nat
  daysSince    : Nat    -- days since the last calibration or check
  lastPassed   : Bool
  recorded     : Bool   -- the last check is written down
  deriving Repr, DecidableEq

/-- The metric: the device is current when the days since its last check do not exceed the firm's
interval, the last check passed, and it is on record. -/
def Instrument.current (i : Instrument) : Bool :=
  decide (i.daysSince ≤ i.intervalDays) && i.lastPassed && i.recorded

theorem calibration_mustNot :
    NeverWithout (gatedStep Instrument.current) Gated.Done (Gated.Complete Instrument.current) :=
  gated_mustNot _
theorem calibration_must :
    DoesWhenAllowed (gatedStep Instrument.current) () Gated.Done (Gated.Complete Instrument.current) :=
  gated_must _
theorem calibration_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Instrument.current) :=
  gated_doNothingFails _ ⟨30, 0, true, true⟩ rfl

/-- Whatever interval the firm picks, one day past it takes the device out of use. -/
theorem overdue_for_any_interval (n : Nat) (p r : Bool) :
    Instrument.current ⟨n, n + 1, p, r⟩ = false := by
  have h : ¬ (n + 1 ≤ n) := by omega
  simp [Instrument.current, h]
/-- A check that failed, or that nobody wrote down, does not make the device current. -/
theorem failed_check_not_current (n d : Nat) (r : Bool) : Instrument.current ⟨n, d, false, r⟩ = false := by
  simp [Instrument.current]
theorem unrecorded_check_not_current (n d : Nat) (p : Bool) :
    Instrument.current ⟨n, d, p, false⟩ = false := by
  simp [Instrument.current]

/-- After a device fails its check: it returns to use, and the batches it measured since its last good
check are released, only when it is repaired, passes again, and those batches were assessed. -/
structure FailedDevice where
  repaired         : Bool
  passedAgain      : Bool
  batchesAssessed  : Bool   -- every batch measured since the last good check was assessed in writing
  deriving Repr, DecidableEq

def FailedDevice.ok (f : FailedDevice) : Bool := f.repaired && f.passedAgain && f.batchesAssessed

theorem failedDevice_mustNot :
    NeverWithout (gatedStep FailedDevice.ok) Gated.Done (Gated.Complete FailedDevice.ok) := gated_mustNot _
theorem failedDevice_must :
    DoesWhenAllowed (gatedStep FailedDevice.ok) () Gated.Done (Gated.Complete FailedDevice.ok) := gated_must _
theorem failedDevice_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete FailedDevice.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl
theorem unassessed_batches_block : FailedDevice.ok ⟨true, true, false⟩ = false := rfl

/-! ## Written cleaning and maintenance procedures -/

/-- What the written procedure covers before it takes effect. -/
structure CleaningProcedure where
  responsible   : Bool   -- who does it
  schedule      : Bool   -- when, at the firm's set frequency
  methods       : Bool   -- methods, materials, and how to take apart and reassemble
  removeOldId   : Bool   -- removing the last batch's identification
  protectClean  : Bool   -- protecting clean equipment until use
  inspectBefore : Bool   -- inspecting it immediately before use
  approved      : Bool   -- approved by the quality function
  deriving Repr, DecidableEq

def CleaningProcedure.ok (c : CleaningProcedure) : Bool :=
  c.responsible && c.schedule && c.methods && c.removeOldId && c.protectClean && c.inspectBefore && c.approved

theorem procedure_mustNot :
    NeverWithout (gatedStep CleaningProcedure.ok) Gated.Done (Gated.Complete CleaningProcedure.ok) :=
  gated_mustNot _
theorem procedure_must :
    DoesWhenAllowed (gatedStep CleaningProcedure.ok) () Gated.Done (Gated.Complete CleaningProcedure.ok) :=
  gated_must _
theorem procedure_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CleaningProcedure.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true⟩ rfl

/-- One run of the procedure. It is either followed as written or departed from; a departure is not
"followed" and is recorded as a deviation (ProvenGMP baseline). -/
structure Run where
  asWritten          : Bool
  deviationRecorded  : Bool
  deriving Repr, DecidableEq

/-- The run counts as followed only when it went as written and no deviation was recorded. -/
def Run.followed (r : Run) : Bool := r.asWritten && !r.deviationRecorded
/-- A run is acceptable when it was followed, or when the departure was recorded as a deviation. -/
def Run.accounted (r : Run) : Bool := r.asWritten || r.deviationRecorded

theorem run_mustNot : NeverWithout (gatedStep Run.accounted) Gated.Done (Gated.Complete Run.accounted) :=
  gated_mustNot _
theorem run_must : DoesWhenAllowed (gatedStep Run.accounted) () Gated.Done (Gated.Complete Run.accounted) :=
  gated_must _
theorem run_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Run.accounted) :=
  gated_doNothingFails _ ⟨true, false⟩ rfl

/-- D6: a run with a deviation is never "followed". -/
theorem deviation_is_not_followed (r : Run) (h : r.deviationRecorded = true) : r.followed = false := by
  simp [Run.followed, h]
/-- D6: a departure nobody recorded is never accounted for. -/
theorem unrecorded_departure_fails : Run.accounted ⟨false, false⟩ = false := rfl

/-! ## The equipment log -/

/-- One entry in a major piece of equipment's log: cleaning, maintenance, sanitizing, or use. -/
structure LogEntry where
  date            : Bool
  product         : Bool
  lot             : Bool
  performer       : Nat
  checker         : Nat
  performerSigned : Bool   -- dated and signed or initialed by the person who did it
  checkerSigned   : Bool   -- dated and signed or initialed by the person who checked it
  inTimeOrder     : Bool   -- written in order; a late entry is marked late with the day it was written
  deriving Repr, DecidableEq

def LogEntry.ok (e : LogEntry) : Bool :=
  e.date && e.product && e.lot && decide (e.performer ≠ e.checker) && e.performerSigned &&
  e.checkerSigned && e.inTimeOrder

theorem log_mustNot : NeverWithout (gatedStep LogEntry.ok) Gated.Done (Gated.Complete LogEntry.ok) :=
  gated_mustNot _
theorem log_must : DoesWhenAllowed (gatedStep LogEntry.ok) () Gated.Done (Gated.Complete LogEntry.ok) :=
  gated_must _
theorem log_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LogEntry.ok) :=
  gated_doNothingFails _ ⟨true, true, true, 1, 2, true, true, true⟩ (by decide)

/-- Nobody checks their own work. -/
theorem self_check_fails (n : Nat) : LogEntry.ok ⟨true, true, true, n, n, true, true, true⟩ = false := by
  simp [LogEntry.ok]
/-- An entry the checker did not date and sign is not accepted. -/
theorem unsigned_check_fails : LogEntry.ok ⟨true, true, true, 1, 2, true, false, true⟩ = false := by decide

/-! ## Computerized systems -/

/-- One attempt to change a master formula, a record, or data in a computer system. -/
structure ChangeAttempt where
  authorizedNow : Bool   -- the person is authorized at this moment
  logged        : Bool   -- the audit trail records who, what and when
  deriving Repr, DecidableEq

def ChangeAttempt.ok (c : ChangeAttempt) : Bool := c.authorizedNow && c.logged

theorem change_mustNot :
    NeverWithout (gatedStep ChangeAttempt.ok) Gated.Done (Gated.Complete ChangeAttempt.ok) := gated_mustNot _
theorem change_must :
    DoesWhenAllowed (gatedStep ChangeAttempt.ok) () Gated.Done (Gated.Complete ChangeAttempt.ok) := gated_must _
theorem change_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ChangeAttempt.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl
theorem unauthorized_change_fails (l : Bool) : ChangeAttempt.ok ⟨false, l⟩ = false := rfl

/-- The backup of a computer system's records. -/
structure Backup where
  complete          : Bool   -- an exact and complete copy of every record entered
  restoreProven     : Bool   -- a restore has been done and gave back everything
  protectedFromEdit : Bool   -- nobody can alter or erase it
  deriving Repr, DecidableEq

def Backup.ok (b : Backup) : Bool := b.complete && b.restoreProven && b.protectedFromEdit

theorem backup_mustNot : NeverWithout (gatedStep Backup.ok) Gated.Done (Gated.Complete Backup.ok) :=
  gated_mustNot _
theorem backup_must : DoesWhenAllowed (gatedStep Backup.ok) () Gated.Done (Gated.Complete Backup.ok) :=
  gated_must _
theorem backup_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Backup.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl
theorem unrestorable_backup_fails : Backup.ok ⟨true, false, true⟩ = false := rfl

end GmpRules.Cosmetics.Equipment
