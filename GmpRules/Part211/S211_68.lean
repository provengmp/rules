import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 211.68: automatic, mechanical and electronic equipment

The section that covers computers. The hard rules:

* (a) the equipment is used only while its routine calibration, inspection or check is current under
  a written program, and on record;
* (b) only authorized people change master records or other records;
* (b) what goes into and comes out of the system is checked for accuracy before it is relied on;
* (b) a backup of entered data is kept, exact and complete, and safe from alteration, erasure and
  loss; calculated data may be left out only with a written record of the program and its validation;
* (c) automated equipment can stand in for one of two people only when the equipment meets this
  section and one person checks that it did the job properly.
-/

namespace GmpRules.Part211.S211_68
open GmpRules

/-! ## (a) Routine calibration, inspection or checking -/

/-- The state of one piece of equipment that 211.68(a) covers: automatic, mechanical or electronic
equipment, other types of equipment, and computers or related systems. Days are counted from any
fixed start. -/
structure EquipmentCheck where
  writtenProgram : Bool   -- a written program covers it
  lastCheckDay   : Nat
  today          : Nat
  intervalDays   : Nat    -- the interval the firm's program sets
  passed         : Bool   -- the last check met its limits
  recorded       : Bool   -- the last check is in the written records
  deriving Repr, DecidableEq

/-- The metric: days since the last check are within the interval the firm's program sets. -/
def CheckCurrent (lastCheckDay today intervalDays : Nat) : Prop := today - lastCheckDay ≤ intervalDays

instance (a b c : Nat) : Decidable (CheckCurrent a b c) := by unfold CheckCurrent; infer_instance

def EquipmentCheck.ok (c : EquipmentCheck) : Bool :=
  c.writtenProgram && c.passed && c.recorded && decide (CheckCurrent c.lastCheckDay c.today c.intervalDays)

/-- 211.68(a) must not: automatic equipment is never in use without a written program and a recorded,
passing, current check. -/
theorem r211_68_a_mustNot :
    NeverBecomes (interlockStep EquipmentCheck.ok) (Interlocked.RunningUnmet EquipmentCheck.ok) :=
  interlock_mustNot _

/-- 211.68(a) must: equipment with a current, recorded, passing check can be used. -/
theorem r211_68_a_must :
    DoesWhenAllowed (interlockStep EquipmentCheck.ok) .start Interlocked.Running
      (Interlocked.Ready EquipmentCheck.ok) :=
  interlock_must _

/-- Checked on day 100 on a 30-day interval; today is day 120. -/
def currentCheck : EquipmentCheck :=
  { writtenProgram := true, lastCheckDay := 100, today := 120, intervalDays := 30, passed := true, recorded := true }

theorem r211_68_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent EquipmentCheck)) .start Interlocked.Running
      (Interlocked.Ready EquipmentCheck.ok) :=
  interlock_doNothingFails _ currentCheck (by decide)

/-- An overdue check takes the equipment out of use. -/
theorem overdue_check_stops_use (s : Interlocked EquipmentCheck) (c : EquipmentCheck)
    (late : ¬ CheckCurrent c.lastCheckDay c.today c.intervalDays) :
    (interlockStep EquipmentCheck.ok s (.conditionBecomes c)).running = false :=
  interlock_loss_stops _ _ _ (by simp [EquipmentCheck.ok, late])

/-- A check that was done but not written down does not count. -/
theorem unrecorded_check_does_not_count (c : EquipmentCheck) (h : c.recorded = false) : c.ok = false := by
  simp [EquipmentCheck.ok, h]

example : CheckCurrent 100 130 30 := by decide       -- exactly 30 days: still current
example : ¬ CheckCurrent 100 131 30 := by decide     -- 31 days: overdue

/-! ## (b) Only authorized people change records -/

/-- One change to a record: who made it, and whether they were authorized at that moment. -/
structure Change where
  user          : Nat
  wasAuthorized : Bool
  deriving Repr, DecidableEq

/-- The master records in a computer system, with their authorized users and their change history. -/
structure Records where
  authorized : List Nat
  history    : List Change
  deriving Repr

inductive RecordsEvent where
  | change (user : Nat)
  | authorize (who : Role) (user : Nat)
  | withdraw (user : Nat)
  deriving Repr

/-- A change is made only if the user is authorized at that moment. Only the quality control unit
authorizes a user in this model. -/
def recordsStep (r : Records) : RecordsEvent → Records
  | .change u        => if u ∈ r.authorized then { r with history := ⟨u, true⟩ :: r.history } else r
  | .authorize who u => if who = .qualityControlUnit then { r with authorized := u :: r.authorized } else r
  | .withdraw u      => { r with authorized := r.authorized.filter (· != u) }

/-- 211.68(b) must not: no change to a record is ever made by someone who is not authorized at that
moment. Whatever event happens, the record history either stays exactly as it was, or gains exactly
one change, made by a user who was on the authorized list at the moment of the change. A system that
let anyone change records would fail this. -/
theorem r211_68_b_change_mustNot (r : Records) (e : RecordsEvent) :
    (recordsStep r e).history = r.history ∨
    ∃ u, u ∈ r.authorized ∧ (recordsStep r e).history = ⟨u, true⟩ :: r.history := by
  cases e with
  | change u =>
      by_cases h : u ∈ r.authorized
      · exact Or.inr ⟨u, h, by simp [recordsStep, h]⟩
      · exact Or.inl (by simp [recordsStep, h])
  | authorize who u =>
      left
      simp only [recordsStep]
      split <;> rfl
  | withdraw u => exact Or.inl rfl

/-- An unauthorized person's change does nothing at all. -/
theorem unauthorized_change_does_nothing (r : Records) (u : Nat) (h : u ∉ r.authorized) :
    recordsStep r (.change u) = r := by
  simp [recordsStep, h]

/-- Once access is withdrawn, the person can no longer change records. -/
theorem withdrawn_user_cannot_change (r : Records) (u : Nat) :
    (run recordsStep r [.withdraw u, .change u]).history = r.history := by
  simp [run, recordsStep]

def ChangedBy (u : Nat) (r : Records) : Prop := (⟨u, true⟩ : Change) ∈ r.history
def AuthorizedUser (u : Nat) (r : Records) : Prop := u ∈ r.authorized

/-- 211.68(b) must: an authorized person can change a record, and the change is in the history. -/
theorem r211_68_b_change_must (u : Nat) :
    DoesWhenAllowed recordsStep (.change u) (ChangedBy u) (AuthorizedUser u) := by
  intro r h _
  simp [recordsStep, show u ∈ r.authorized from h, ChangedBy]

theorem r211_68_b_change_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := RecordsEvent)) (.change 7) (ChangedBy 7) (AuthorizedUser 7) :=
  doNothing_fails_must _ _ _ { authorized := [7], history := [] }
    (by simp [AuthorizedUser]) (by simp [ChangedBy])

/-! ## (b) Input and output checked for accuracy -/

/-- A value going into, or coming out of, the system. -/
structure DataCheck where
  source  : Nat            -- the value on the source document (or in the system, for an output)
  shown   : Nat            -- the value entered (or printed, for an output)
  checked : Bool           -- someone, or a validated control, compared the two
  deriving Repr, DecidableEq

/-- Accurate: compared, and the same. -/
def DataCheck.accurate (d : DataCheck) : Bool := d.checked && d.source == d.shown

/-- 211.68(b) must not: a value is never relied on before it has been checked and found accurate. -/
theorem r211_68_b_io_mustNot :
    NeverWithout (gatedStep DataCheck.accurate) Gated.Done (Gated.Complete DataCheck.accurate) :=
  gated_mustNot _

/-- 211.68(b) must: a value that has been checked and is accurate can be relied on. -/
theorem r211_68_b_io_must :
    DoesWhenAllowed (gatedStep DataCheck.accurate) () Gated.Done (Gated.Complete DataCheck.accurate) :=
  gated_must _

theorem r211_68_b_io_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete DataCheck.accurate) :=
  gated_doNothingFails _ { source := 250, shown := 250, checked := true } rfl

/-- A checked value that does not match is not accurate: 250 typed as 520. -/
example : DataCheck.accurate { source := 250, shown := 520, checked := true } = false := rfl

/-! ## (b) The backup -/

/-- Entered data in the working system, everything ever entered, and the backup. -/
structure DataStore where
  entered : List Nat   -- everything ever entered
  working : List Nat   -- what the working system holds now
  backup  : List Nat
  deriving Repr, DecidableEq

inductive StoreEvent where
  | enter (d : Nat)
  | workingDataLost
  | restore
  | eraseBackup            -- someone tries to erase the backup
  | overwriteBackup (d : List Nat)   -- someone tries to change it
  deriving Repr

/-- Entering data writes it to the backup at the same time. The backup cannot be erased or
overwritten. -/
def storeStep (s : DataStore) : StoreEvent → DataStore
  | .enter d           => { entered := d :: s.entered, working := d :: s.working, backup := d :: s.backup }
  | .workingDataLost   => { s with working := [] }
  | .restore           => { s with working := s.backup }
  | .eraseBackup       => s
  | .overwriteBackup _ => s

/-- The backup differs from what was entered: something is missing, extra or changed. -/
def BackupNotExact (s : DataStore) : Prop := s.backup ≠ s.entered

/-- 211.68(b) must not: the backup is never missing an entry and never altered, even after the
working data is lost or someone tries to erase or overwrite the backup. -/
theorem r211_68_b_backup_mustNot : NeverBecomes storeStep BackupNotExact := by
  intro s e good bad
  apply good
  intro same
  cases e <;> simp_all [storeStep, BackupNotExact]

/-- The working system holds everything that was entered. -/
def AllDataPresent (s : DataStore) : Prop := s.working = s.entered
/-- The backup is exact and complete. -/
def BackupExact (s : DataStore) : Prop := s.backup = s.entered

/-- 211.68(b) must: lost data comes back from the backup, all of it. A backup nobody can restore
from would fail here. -/
theorem r211_68_b_backup_must : DoesWhenAllowed storeStep .restore AllDataPresent BackupExact := by
  intro s h _
  exact h

theorem r211_68_b_backup_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := StoreEvent)) .restore AllDataPresent BackupExact :=
  doNothing_fails_must _ _ _ { entered := [1], working := [], backup := [1] }
    (by simp [BackupExact]) (by simp [AllDataPresent])

/-- Data entered, lost, and restored: nothing is missing. -/
example : (run storeStep { entered := [], working := [], backup := [] }
    [.enter 11, .enter 12, .workingDataLost, .eraseBackup, .restore]).working = [12, 11] := by decide

/-! ## (b) The exception: data eliminated by computerization -/

/-- What must be on file before calculated data is left out of the backup. -/
structure LeftOut where
  programRecord  : Bool   -- a written record of the program that does the calculation
  validationData : Bool   -- appropriate validation data for it
  deriving Repr, DecidableEq

def LeftOut.ok (x : LeftOut) : Bool := x.programRecord && x.validationData

/-- 211.68(b) must not: calculated data is never left out of the backup without a written record of
the program and its validation data. -/
theorem r211_68_b_leftOut_mustNot :
    NeverWithout (gatedStep LeftOut.ok) Gated.Done (Gated.Complete LeftOut.ok) :=
  gated_mustNot _

/-- 211.68(b) must: with both on file, it can be left out. -/
theorem r211_68_b_leftOut_must :
    DoesWhenAllowed (gatedStep LeftOut.ok) () Gated.Done (Gated.Complete LeftOut.ok) :=
  gated_must _

theorem r211_68_b_leftOut_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LeftOut.ok) :=
  gated_doNothingFails _ { programRecord := true, validationData := true } rfl

/-! ## (c) When a machine can stand in for a second person -/

/-- How one step that calls for a person and a checker was done. -/
structure CheckedStep where
  performers        : Nat    -- people who performed it (0 when a machine did)
  byMachine         : Bool   -- automated equipment performed it
  machineConforms   : Bool   -- the equipment meets 211.68
  independentChecks : Nat    -- people, other than the performer, who checked it
  deriving Repr, DecidableEq

/-- Done properly: by one person and checked by another, or by conforming automated equipment and
checked by one person. -/
def CheckedStep.ok (s : CheckedStep) : Bool :=
  decide (s.independentChecks ≥ 1) &&
  (decide (s.performers ≥ 1) || (s.byMachine && s.machineConforms))

/-- 211.68(c) must not: a machine never replaces a person unless it meets 211.68 and a person checks
that it did the job properly. -/
theorem r211_68_c_mustNot :
    NeverWithout (gatedStep CheckedStep.ok) Gated.Done (Gated.Complete CheckedStep.ok) :=
  gated_mustNot _

/-- 211.68(c) must: a conforming machine plus one person checking is accepted. -/
theorem r211_68_c_must :
    DoesWhenAllowed (gatedStep CheckedStep.ok) () Gated.Done (Gated.Complete CheckedStep.ok) :=
  gated_must _

theorem r211_68_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CheckedStep.ok) :=
  gated_doNothingFails _
    { performers := 0, byMachine := true, machineConforms := true, independentChecks := 1 } rfl

/-- No step passes without a person checking it, however good the machine is. -/
theorem no_step_without_a_person_checking (s : CheckedStep) (h : s.independentChecks = 0) : s.ok = false := by
  simp [CheckedStep.ok, h]

end GmpRules.Part211.S211_68
