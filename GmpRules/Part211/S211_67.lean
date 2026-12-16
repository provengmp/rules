import GmpRules.Core

/-!
# 21 CFR 211.67: equipment cleaning and maintenance

One small model follows a piece of equipment from batch to batch:

* (a) it is cleaned and maintained before it is used;
* (b)(4) the previous batch's identification is removed or obliterated;
* (b)(5) clean equipment is protected until it is used;
* (b)(6) it is inspected for cleanliness **immediately** before use;
* (c) the cleaning, maintenance and inspection are on record.

Using the equipment makes it dirty again, so every batch has to earn its start afresh. The strict
baseline cleans between every two batches, even batches of the same product.
-/

namespace GmpRules.Part211.S211_67
open GmpRules

/-- A piece of equipment, or a utensil. -/
structure Equipment where
  cleaned            : Bool
  maintained         : Bool   -- maintenance is up to date
  priorIdRemoved     : Bool   -- nothing on it still names the previous batch
  inspectedJustNow   : Bool   -- inspected for cleanliness, and nothing has happened since
  recorded           : Bool   -- the work above (cleaning, maintenance, sanitizing, inspection) is on record
  inUse              : Bool
  sanitizeNeeded     : Bool   -- the firm's procedure calls for sanitizing for this product (211.67(a))
  sanitized          : Bool   -- sanitized since the last batch
  deriving Repr, DecidableEq

inductive EquipmentEvent where
  | sanitize
  | clean
  | maintain
  | maintenanceFallsDue
  | removePriorId
  | inspect (foundClean : Bool)
  | timePasses                      -- any gap between the inspection and the start of use
  | leftUnprotected                 -- clean equipment is exposed to dirt before use
  | record
  | startBatch
  | endBatch
  deriving Repr, DecidableEq

/-- Everything that must be true before a batch starts on the equipment. -/
def Equipment.Ready (q : Equipment) : Prop :=
  q.cleaned = true ∧ q.maintained = true ∧ q.priorIdRemoved = true ∧
  q.inspectedJustNow = true ∧ q.recorded = true ∧ q.inUse = false ∧
  (q.sanitizeNeeded = false ∨ q.sanitized = true)

instance (q : Equipment) : Decidable q.Ready := by unfold Equipment.Ready; infer_instance

/-- The reference model. Cleaning, maintaining or removing the old label is new work, so it has to be
recorded and inspected again. An inspection that finds dirt sends the equipment back for cleaning. -/
def equipmentStep (q : Equipment) : EquipmentEvent → Equipment
  | .sanitize            => if q.inUse then q else { q with sanitized := true, inspectedJustNow := false, recorded := false }
  | .clean             => if q.inUse then q else { q with cleaned := true, inspectedJustNow := false, recorded := false }
  | .maintain            => if q.inUse then q else { q with maintained := true, cleaned := false, inspectedJustNow := false, recorded := false }
  | .maintenanceFallsDue => { q with maintained := false }
  | .removePriorId       => if q.inUse then q else { q with priorIdRemoved := true, inspectedJustNow := false, recorded := false }
  | .inspect ok          => if q.inUse then q else { q with inspectedJustNow := ok && q.cleaned, cleaned := q.cleaned && ok, recorded := false }
  | .timePasses          => { q with inspectedJustNow := false }
  | .leftUnprotected     => { q with cleaned := false, inspectedJustNow := false }
  | .record              => { q with recorded := true }
  | .startBatch          =>
      if q.Ready
      then { q with inUse := true, cleaned := false, priorIdRemoved := false, inspectedJustNow := false,
                    recorded := false, sanitized := false }
      else q
  | .endBatch            => { q with inUse := false }

/-- The equipment is in use for a batch. -/
def InUse (q : Equipment) : Prop := q.inUse = true

/-- The master "must not": equipment is never put into use unless it was ready. -/
theorem never_used_unless_ready : NeverWithout equipmentStep InUse Equipment.Ready := by
  intro q e notUsed nowUsed
  unfold InUse at notUsed nowUsed
  cases e
  case startBatch =>
      simp only [equipmentStep] at nowUsed
      split at nowUsed
      · next h => exact h
      · exact absurd nowUsed notUsed
  all_goals (simp only [equipmentStep] at nowUsed; (try split at nowUsed) <;> simp_all)

/-- Any part of "ready" is itself a "must not". -/
theorem never_used_unless {P : Equipment → Prop} (h : ∀ q, q.Ready → P q) :
    NeverWithout equipmentStep InUse P := by
  intro q e notUsed nowUsed
  exact h q (never_used_unless_ready q e notUsed nowUsed)

/-- The "must" for the whole section: ready equipment can be used. -/
theorem ready_equipment_must : DoesWhenAllowed equipmentStep .startBatch InUse Equipment.Ready := by
  intro q h _
  simp [equipmentStep, h, InUse]

def readyEquipment : Equipment :=
  { cleaned := true, maintained := true, priorIdRemoved := true, inspectedJustNow := true,
    recorded := true, inUse := false, sanitizeNeeded := true, sanitized := true }

theorem ready_equipment_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := EquipmentEvent)) .startBatch InUse Equipment.Ready :=
  doNothing_fails_must _ _ _ readyEquipment (by decide) (by simp [InUse, readyEquipment])

/-! ## (a) Cleaned and maintained -/

/-- 211.67(a) must not: equipment is never used dirty or with maintenance overdue. -/
theorem r211_67_a_mustNot :
    NeverWithout equipmentStep InUse (fun q => q.cleaned = true ∧ q.maintained = true) :=
  never_used_unless (fun _ h => ⟨h.1, h.2.1⟩)

/-- Every use makes the equipment dirty: a second batch cannot start straight after the first. -/
theorem no_second_batch_without_cleaning (q : Equipment) (h : q.Ready) :
    (run equipmentStep q [.startBatch, .endBatch, .startBatch]).inUse = false := by
  obtain ⟨clean, maint, label, insp, rec, idle, san⟩ := h
  simp [run, equipmentStep, Equipment.Ready, clean, maint, label, insp, rec, idle, san]

/-! ## (b)(4), (b)(5), (b)(6) Old labels, protection, and inspection just before use -/

/-- 211.67(b)(4) must not: equipment is never used while it still carries the previous batch's
identification. -/
theorem r211_67_b4_mustNot : NeverWithout equipmentStep InUse (fun q => q.priorIdRemoved = true) :=
  never_used_unless (fun _ h => h.2.2.1)

/-- 211.67(b)(6) must not: equipment is never used unless it was inspected immediately before. -/
theorem r211_67_b6_mustNot : NeverWithout equipmentStep InUse (fun q => q.inspectedJustNow = true) :=
  never_used_unless (fun _ h => h.2.2.2.1)

/-- An inspection does not keep: if time passes after it, the batch does not start. -/
theorem stale_inspection_blocks_use (q : Equipment) (idle : q.inUse = false) :
    (run equipmentStep q [.timePasses, .startBatch]).inUse = false := by
  simp [run, equipmentStep, Equipment.Ready, idle]

/-- 211.67(b)(5): clean equipment left unprotected is not clean any more, and cannot be used until
it is cleaned again. -/
theorem unprotected_equipment_blocked (q : Equipment) (idle : q.inUse = false) :
    (run equipmentStep q [.leftUnprotected, .startBatch]).inUse = false := by
  simp [run, equipmentStep, Equipment.Ready, idle]

/-- An inspection that finds dirt sends the equipment back for cleaning. -/
theorem failed_inspection_blocks_use (q : Equipment) (idle : q.inUse = false) :
    (run equipmentStep q [.inspect false, .record, .startBatch]).inUse = false := by
  simp [run, equipmentStep, Equipment.Ready, idle]

/-! ## (c) Records -/

/-- 211.67(c) must not: equipment is never used while its cleaning, maintenance, sanitizing or
inspection is not on record. Each of those acts clears the "recorded" mark, so the last one done is
always the one that has to be recorded. -/
theorem r211_67_c_mustNot : NeverWithout equipmentStep InUse (fun q => q.recorded = true) :=
  never_used_unless (fun _ h => h.2.2.2.2.1)

/-- 211.67(a) and (c): equipment whose procedure calls for sanitizing is never used unsanitized. -/
theorem r211_67_sanitize_mustNot :
    NeverWithout equipmentStep InUse (fun q => q.sanitizeNeeded = false ∨ q.sanitized = true) :=
  never_used_unless (fun _ h => h.2.2.2.2.2.2)

/-- Sanitizing is new work: it has to be recorded (and inspected) again before use. -/
theorem sanitizing_needs_its_record (q : Equipment) (idle : q.inUse = false) :
    (equipmentStep q .sanitize).recorded = false := by
  simp [equipmentStep, idle]

/-- The whole cycle, done properly: clean, sanitize, remove the old label, inspect, record, start. -/
example : (run equipmentStep
    { cleaned := false, maintained := true, priorIdRemoved := false, inspectedJustNow := false,
      recorded := false, inUse := false, sanitizeNeeded := true, sanitized := false }
    [.clean, .sanitize, .removePriorId, .inspect true, .record, .startBatch]).inUse = true := by decide

/-- The same cycle without the inspection: the batch does not start. -/
example : (run equipmentStep
    { cleaned := false, maintained := true, priorIdRemoved := false, inspectedJustNow := false,
      recorded := false, inUse := false, sanitizeNeeded := false, sanitized := false }
    [.clean, .removePriorId, .record, .startBatch]).inUse = false := by decide

/-- Without the sanitizing its procedure calls for: the batch does not start. -/
example : (run equipmentStep
    { cleaned := false, maintained := true, priorIdRemoved := false, inspectedJustNow := false,
      recorded := false, inUse := false, sanitizeNeeded := true, sanitized := false }
    [.clean, .removePriorId, .inspect true, .record, .startBatch]).inUse = false := by decide

/-! ## (b) What the written procedure contains -/

/-- The six things 211.67(b)(1) to (6) say the written procedure includes. -/
structure CleaningProcedure where
  responsibility     : Bool   -- (1) who cleans and maintains
  schedules          : Bool   -- (2) maintenance, cleaning and (where appropriate) sanitizing schedules
  methodsDescribed   : Bool   -- (3) methods, equipment, materials; taking apart and reassembling
  priorIdRemoval     : Bool   -- (4) removing or obliterating the previous batch identification
  protectsCleanItems : Bool   -- (5) protecting clean equipment before use
  inspectionBefore   : Bool   -- (6) inspecting for cleanliness immediately before use
  deriving Repr, DecidableEq

def CleaningProcedure.complete (p : CleaningProcedure) : Bool :=
  p.responsibility && p.schedules && p.methodsDescribed && p.priorIdRemoval &&
  p.protectsCleanItems && p.inspectionBefore

def fullProcedure : CleaningProcedure :=
  { responsibility := true, schedules := true, methodsDescribed := true, priorIdRemoval := true,
    protectsCleanItems := true, inspectionBefore := true }

/-- 211.67(b) must not: a cleaning and maintenance procedure never takes effect with one of the six
parts missing. -/
theorem r211_67_b_mustNot :
    NeverWithout (gatedStep CleaningProcedure.complete) Gated.Done (Gated.Complete CleaningProcedure.complete) :=
  gated_mustNot _

/-- 211.67(b) must: a procedure with all six parts can take effect. -/
theorem r211_67_b_must :
    DoesWhenAllowed (gatedStep CleaningProcedure.complete) () Gated.Done
      (Gated.Complete CleaningProcedure.complete) :=
  gated_must _

theorem r211_67_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CleaningProcedure.complete) :=
  gated_doNothingFails _ fullProcedure rfl

end GmpRules.Part211.S211_67
