import GmpRules.Core

/-!
# Cosmetics topic baseline: making and packing the product

FDA has written no cosmetics GMP rule yet, so this is ProvenGMP's baseline (labels `expected` and
`practice`, D11). It carries over the strict readings of the drug and supplement production rules
(211.100 to 211.130, 211.186, 211.188; 111.205 to 111.420) in cosmetics words. There is no "quality
control unit": the firm designates a **quality function**, the person or group who approves master
formulas, rework and release.

Most rules here are checklist gates (Core's `Gated` pattern): a step happens only when its checklist is
complete, so each rule is a checklist plus three one-line proofs. Three other shapes appear:

* **Triggers** (`Trigger`): a signal (a departure from the instructions, a yield or label count outside
  its limit) opens an investigation in the same act; a signal is never left without one.
* **Batch numbers** (`Registry`): a number is given out only once, so two batches never share one.
* **Two different people** wherever one does and another checks (the master formula, adding a raw
  material), as in Part 211's two-person rules.
-/

namespace GmpRules.Cosmetics.Production
open GmpRules

/-! ## cosmetics.production-1: the master formula is checked and approved before use -/

/-- The written master formula and manufacturing instructions for one product and batch size, as it
stands when a batch would be made from it. People and versions are numbers. -/
structure MasterFormula where
  written           : Bool   -- formula, materials and amounts, equipment, steps, in-process checks, yield limits
  preparedBy        : Nat
  checkedBy         : Nat    -- a second person who checks it, never the one who prepared it
  approverInQ       : Bool   -- the approver is a member of the quality function
  approvedBy        : Nat    -- who approved it in writing
  approvedVersion   : Nat    -- the version the approval was given for
  currentVersion    : Nat    -- the version batches would be made from
  deriving Repr, DecidableEq

/-- Complete: written, checked by a second person, approved in writing by a member of the quality
function who neither prepared nor checked it (D8), and the approval is for this very version (a changed
formula needs the same again). -/
def MasterFormula.ok (m : MasterFormula) : Bool :=
  m.written && (m.preparedBy != m.checkedBy) && m.approverInQ &&
  (m.approvedBy != m.preparedBy) && (m.approvedBy != m.checkedBy) &&
  (m.approvedVersion == m.currentVersion)

/-- Must not: no batch is made from a master formula that is not written, checked by a second person,
and approved by an independent member of the quality function in the version used. -/
theorem master_mustNot :
    NeverWithout (gatedStep MasterFormula.ok) Gated.Done (Gated.Complete MasterFormula.ok) :=
  gated_mustNot _
/-- Must: a complete, checked and approved master formula can be used. -/
theorem master_must :
    DoesWhenAllowed (gatedStep MasterFormula.ok) () Gated.Done (Gated.Complete MasterFormula.ok) :=
  gated_must _
theorem master_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete MasterFormula.ok) :=
  gated_doNothingFails _ ⟨true, 1, 2, true, 3, 5, 5⟩ rfl

/-- The person who wrote the formula cannot also be its checker. -/
example : MasterFormula.ok ⟨true, 1, 1, true, 3, 5, 5⟩ = false := by decide

/-- The author cannot approve their own formula, even as a member of the quality function (D8). -/
example : MasterFormula.ok ⟨true, 1, 2, true, 1, 5, 5⟩ = false := by decide

/-- A changed formula (version 6) is not used on the approval given to version 5. -/
example : MasterFormula.ok ⟨true, 1, 2, true, 3, 5, 6⟩ = false := by decide

/-- No one approves a formula they wrote or checked, and an approval covers only its own version. -/
theorem master_approval_independent (m : MasterFormula) (h : m.ok = true) :
    m.approvedBy ≠ m.preparedBy ∧ m.approvedBy ≠ m.checkedBy ∧ m.approvedVersion = m.currentVersion := by
  unfold MasterFormula.ok at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-! ## cosmetics.production-3: each step starts only after the last one is recorded -/

/-- What must be true before the next production step starts. -/
structure StepStart where
  recordFromCurrentMaster : Bool  -- the batch record is a checked copy of the current approved master
  batchNumberAssigned     : Bool
  previousStepRecorded    : Bool  -- the last step is written in the batch record, with who did it and when
  deriving Repr, DecidableEq

def StepStart.ok (s : StepStart) : Bool :=
  s.recordFromCurrentMaster && s.batchNumberAssigned && s.previousStepRecorded

theorem step_mustNot :
    NeverWithout (gatedStep StepStart.ok) Gated.Done (Gated.Complete StepStart.ok) := gated_mustNot _
theorem step_must :
    DoesWhenAllowed (gatedStep StepStart.ok) () Gated.Done (Gated.Complete StepStart.ok) := gated_must _
theorem step_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete StepStart.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-! ## Triggers: a signal always opens an investigation (deviations, yield, label counts) -/

/-- A signal (a departure, a result outside a limit) and whether an investigation was opened for it. -/
structure Trigger where
  signal : Bool
  opened : Bool
  deriving Repr, DecidableEq

inductive TriggerEvent where
  | observe (outside : Bool)   -- a step done, a count or yield worked out: outside its instruction or limit?
  deriving Repr, DecidableEq

/-- The reference site: a signal and its investigation are recorded in the same act. -/
def triggerStep (t : Trigger) : TriggerEvent → Trigger
  | .observe o => if o then { signal := true, opened := true } else t

/-- A signal left without an investigation. -/
def Unanswered (t : Trigger) : Prop := t.signal = true ∧ t.opened = false
def Opened (t : Trigger) : Prop := t.opened = true

/-- Must not: a signal is never left without an investigation opened for it. -/
theorem trigger_mustNot : NeverBecomes triggerStep Unanswered := by
  intro t e good bad
  unfold Unanswered at good bad
  cases e with
  | observe o =>
      cases o <;> simp_all [triggerStep]

/-- Must: a signal opens an investigation. -/
theorem trigger_must : DoesWhenAllowed triggerStep (.observe true) Opened (fun _ => True) := by
  intro t _ _
  simp [triggerStep, Opened]

/-- A site that records nothing fails the must. -/
theorem trigger_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := TriggerEvent)) (.observe true) Opened (fun _ => True) :=
  doNothing_fails_must _ _ _ ⟨false, false⟩ trivial (by simp [Opened])

/-- The work counts as "followed" only when no departure was seen (ProvenGMP baseline): a departure,
even one recorded as a deviation, is never following the procedure. -/
def Trigger.followed (t : Trigger) : Bool := !t.signal

/-- D6: a departure is never counted as following the procedure, and nothing afterwards (not even a
recorded, investigated deviation) turns it back into "followed". -/
theorem departure_is_not_followed (t : Trigger) (e : TriggerEvent) (h : t.signal = true ∨ e = .observe true) :
    (triggerStep t e).followed = false := by
  cases e with
  | observe o =>
      cases o
      · rcases h with h | h
        · simp [triggerStep, Trigger.followed, h]
        · cases h
      · simp [triggerStep, Trigger.followed]

/-- Must not (D6 with the trigger): no departure is ever left without a deviation opened for it, and no
work with a departure in it is ever counted as followed. -/
theorem departure_mustNot :
    NeverBecomes triggerStep Unanswered ∧
    ∀ t e, (t.signal = true ∨ e = TriggerEvent.observe true) → (triggerStep t e).followed = false :=
  ⟨trigger_mustNot, departure_is_not_followed⟩

/-! ## cosmetics.production-12: a second person checks the yield and label-count arithmetic -/

/-- A yield or label reconciliation at the end of a run. -/
structure CountCheck where
  calculatedBy        : Nat
  checkedBy           : Nat   -- a second person who checks the arithmetic, never the one who did it
  withinLimits        : Bool  -- the yield or count is within its limits
  investigationOpened : Bool  -- a result outside its limits has its investigation opened
  deriving Repr, DecidableEq

/-- The count is accepted only when a second person checked it, and a result outside its limits has its
investigation opened. -/
def CountCheck.ok (c : CountCheck) : Bool :=
  (c.calculatedBy != c.checkedBy) && (c.withinLimits || c.investigationOpened)

theorem count_mustNot :
    NeverWithout (gatedStep CountCheck.ok) Gated.Done (Gated.Complete CountCheck.ok) := gated_mustNot _
theorem count_must :
    DoesWhenAllowed (gatedStep CountCheck.ok) () Gated.Done (Gated.Complete CountCheck.ok) := gated_must _
theorem count_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CountCheck.ok) :=
  gated_doNothingFails _ ⟨1, 2, true, false⟩ rfl

/-- The person who worked out the yield cannot check their own arithmetic. -/
example : CountCheck.ok ⟨1, 1, true, false⟩ = false := by decide

/-! ## cosmetics.production-5: line clearance before every run -/

structure LineClearance where
  previousProductRemoved   : Bool  -- bulk, filled units and materials of the last run are gone
  previousLabelsDocsRemoved : Bool -- its labels, cartons, printed packaging and documents are gone
  noOtherProductInArea     : Bool  -- no other product is being made, filled or packed in the same area
  equipmentClean           : Bool  -- equipment is clean and shows its cleaned status
  inspectionRecorded       : Bool  -- the check is recorded in the batch record, with who did it
  deriving Repr, DecidableEq

def LineClearance.ok (l : LineClearance) : Bool :=
  l.previousProductRemoved && l.previousLabelsDocsRemoved && l.noOtherProductInArea &&
  l.equipmentClean && l.inspectionRecorded

theorem clearance_mustNot :
    NeverWithout (gatedStep LineClearance.ok) Gated.Done (Gated.Complete LineClearance.ok) := gated_mustNot _
theorem clearance_must :
    DoesWhenAllowed (gatedStep LineClearance.ok) () Gated.Done (Gated.Complete LineClearance.ok) := gated_must _
theorem clearance_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LineClearance.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-! ## cosmetics.production-6: raw materials added only after a second person verifies them -/

structure Addition where
  materialReleased    : Bool  -- the raw material lot was released by the quality function
  identityMatches     : Bool  -- it is the material the master formula names
  quantityMatches     : Bool  -- the weighed or measured amount is the formula's amount, within its tolerance
  containerLabeled    : Bool  -- the dispensed container shows the material, its lot, the amount and the batch
  dispensedBy         : Nat
  verifiedBy          : Nat   -- a second person, never the one who dispensed it
  deriving Repr, DecidableEq

def Addition.ok (a : Addition) : Bool :=
  a.materialReleased && a.identityMatches && a.quantityMatches && a.containerLabeled &&
  (a.dispensedBy != a.verifiedBy)

theorem addition_mustNot :
    NeverWithout (gatedStep Addition.ok) Gated.Done (Gated.Complete Addition.ok) := gated_mustNot _
theorem addition_must :
    DoesWhenAllowed (gatedStep Addition.ok) () Gated.Done (Gated.Complete Addition.ok) := gated_must _
theorem addition_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Addition.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, 1, 2⟩ rfl

/-- The person who weighed a material cannot verify it themselves. -/
example : Addition.ok ⟨true, true, true, true, 1, 1⟩ = false := by decide

/-! ## cosmetics.production-7: material moves on only when its in-process checks pass -/

/-- One in-process result, kept on the record in the order it was obtained. -/
structure InResult where
  withinLimit : Bool   -- the result is within its written limit
  invalidated : Bool   -- an independent member of the quality function invalidated this failing
                       -- result on a documented assignable cause (D3, adapted)
  deriving Repr, DecidableEq

/-- A failing result that nobody invalidated still stands. -/
def InResult.stands (r : InResult) : Bool := !r.withinLimit && !r.invalidated

structure InProcess where
  checksDone          : Bool  -- every in-process check the master formula lists for this step
  results             : List InResult  -- every result obtained, retests included; none is deleted
  noOpenInvestigation : Bool  -- no failing result or deviation on this material is still open
  deriving Repr, DecidableEq

/-- The latest result on the record is a pass: within its limit and not invalidated. An invalidated
failure is not a pass (finding F4 of 2026-12-15, D3): it only clears the way for a new test, which must
itself pass. -/
def InProcess.latestPasses (i : InProcess) : Bool :=
  match i.results.getLast? with
  | some r => r.withinLimit && !r.invalidated
  | none   => false

/-- Material moves on only when every listed check is done, the latest result is a pass, no failing
result stands (each one within its limit, or invalidated on a documented cause), and nothing on it is
under investigation. A later passing retest does not remove an earlier failure from the list. -/
def InProcess.ok (i : InProcess) : Bool :=
  i.checksDone && !i.results.isEmpty && i.latestPasses && i.results.all (fun r => !r.stands) &&
  i.noOpenInvestigation

theorem inprocess_mustNot :
    NeverWithout (gatedStep InProcess.ok) Gated.Done (Gated.Complete InProcess.ok) := gated_mustNot _
theorem inprocess_must :
    DoesWhenAllowed (gatedStep InProcess.ok) () Gated.Done (Gated.Complete InProcess.ok) := gated_must _
theorem inprocess_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete InProcess.ok) :=
  gated_doNothingFails _ ⟨true, [⟨true, false⟩], true⟩ rfl

/-- D3: a passing retest never clears a failing result that stands. Whatever results are added after
it, the material does not move on until that failure is invalidated. -/
theorem retest_keeps_failure (i : InProcess) (r : InResult) (hr : r ∈ i.results)
    (hs : r.stands = true) (later : List InResult) :
    ({ i with results := i.results ++ later } : InProcess).ok = false := by
  unfold InProcess.ok
  have : (i.results ++ later).all (fun r => !r.stands) = false := by
    rw [List.all_eq_false]
    exact ⟨r, List.mem_append_left _ hr, by simp [hs]⟩
  simp [this]

/-- Fail, then pass on retest: the material still does not move on. -/
example : InProcess.ok ⟨true, [⟨false, false⟩, ⟨true, false⟩], true⟩ = false := by decide

/-- The failure invalidated on a documented cause, then a passing result: it moves on. -/
example : InProcess.ok ⟨true, [⟨false, true⟩, ⟨true, false⟩], true⟩ = true := by decide

/-- Finding F4 of 2026-12-15: the only result is a failure that was invalidated, with no new passing
result. The material does not move on: invalidation is not a pass. -/
example : InProcess.ok ⟨true, [⟨false, true⟩], true⟩ = false := by decide

/-- A pass, then a later failure that was invalidated: the latest result is not a pass, so the
material waits for a new passing test. -/
example : InProcess.ok ⟨true, [⟨true, false⟩, ⟨false, true⟩], true⟩ = false := by decide

/-- Must not, in short: material never moves on unless its latest result is a pass. -/
theorem inprocess_needs_latest_pass (i : InProcess) (h : i.ok = true) : i.latestPasses = true := by
  unfold InProcess.ok at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

/-- A failing in-process result opens an investigation in the same act (the trigger model): it is a
signal, and a signal is never left without one. -/
theorem inprocess_failure_opens_investigation (t : Trigger) :
    (triggerStep t (.observe true)).opened = true := by
  simp [triggerStep]

/-! ## cosmetics.production-10: a step over its time limit stops until the quality function decides -/

structure TimeCheck where
  withinLimit        : Bool  -- the step (or the bulk hold) finished within its written limit
  deviationRecorded  : Bool  -- an overrun is recorded as a deviation with its evaluation
  qualityApproved    : Bool  -- the quality function approved going on, in writing
  deriving Repr, DecidableEq

def TimeCheck.ok (t : TimeCheck) : Bool :=
  t.withinLimit || (t.deviationRecorded && t.qualityApproved)

theorem time_mustNot :
    NeverWithout (gatedStep TimeCheck.ok) Gated.Done (Gated.Complete TimeCheck.ok) := gated_mustNot _
theorem time_must :
    DoesWhenAllowed (gatedStep TimeCheck.ok) () Gated.Done (Gated.Complete TimeCheck.ok) := gated_must _
theorem time_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete TimeCheck.ok) :=
  gated_doNothingFails _ ⟨true, false, false⟩ rfl

/-- An overrun recorded as a deviation but not yet approved by the quality function does not go on. -/
example : TimeCheck.ok ⟨false, true, false⟩ = false := by decide

/-! ## cosmetics.production-11: the yield metric -/

/-- A yield, in tenths of a percent of the theoretical amount, is within the master formula's limits. -/
def YieldWithin (low high actual : Nat) : Bool := low ≤ actual && actual ≤ high

/-- 97.0 percent is outside limits of 98.0 to 101.0 percent, so it opens an investigation (production-12). -/
example : YieldWithin 980 1010 970 = false := by decide

/-! ## cosmetics.production-13: a packaging run starts only with the right, examined labels -/

structure PackagingStart where
  labelsExamined    : Bool  -- the issued labels and printed packaging were examined before the run
  matchBatchRecord  : Bool  -- they are the ones the batch record calls for, with the right batch number
  countIssued       : Bool  -- the number issued is recorded, for the count at the end
  lineCleared       : Bool  -- line clearance (production-5) is done and recorded
  deriving Repr, DecidableEq

def PackagingStart.ok (p : PackagingStart) : Bool :=
  p.labelsExamined && p.matchBatchRecord && p.countIssued && p.lineCleared

theorem packaging_mustNot :
    NeverWithout (gatedStep PackagingStart.ok) Gated.Done (Gated.Complete PackagingStart.ok) := gated_mustNot _
theorem packaging_must :
    DoesWhenAllowed (gatedStep PackagingStart.ok) () Gated.Done (Gated.Complete PackagingStart.ok) := gated_must _
theorem packaging_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PackagingStart.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-! ## cosmetics.production-15: left-over batch-coded labels are destroyed -/

/-- Left-over printed packaging after a run. -/
structure Leftover where
  batchCoded : Bool   -- it carries this batch's number
  destroyed  : Bool
  reused     : Bool   -- put back in stock or used on something else
  deriving Repr, DecidableEq

inductive LeftoverEvent where
  | destroy
  | reuse
  deriving Repr, DecidableEq

def leftoverStep (l : Leftover) : LeftoverEvent → Leftover
  | .destroy => { l with destroyed := true }
  | .reuse => if l.batchCoded = true ∨ l.destroyed = true then l else { l with reused := true }

def CodedReused (l : Leftover) : Prop := l.batchCoded = true ∧ l.reused = true
def Destroyed (l : Leftover) : Prop := l.destroyed = true

theorem leftover_mustNot : NeverBecomes leftoverStep CodedReused := by
  intro l e good bad
  unfold CodedReused at good bad
  cases e <;> simp only [leftoverStep] at bad <;> (try split at bad) <;> simp_all

theorem leftover_must : DoesWhenAllowed leftoverStep .destroy Destroyed (fun l => l.batchCoded = true) := by
  intro l _ _
  simp [leftoverStep, Destroyed]

theorem leftover_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := LeftoverEvent)) .destroy Destroyed (fun l => l.batchCoded = true) :=
  doNothing_fails_must _ _ _ ⟨true, false, false⟩ rfl (by simp [Destroyed])

/-! ## cosmetics.production-16: every batch number is given out once -/

/-- The batch numbers already given out. -/
structure Registry where
  used : List Nat

inductive RegistryEvent where
  | assign (n : Nat)

/-- The reference site: a number already in use is refused. -/
def registryStep (r : Registry) : RegistryEvent → Registry
  | .assign n => if n ∈ r.used then r else { used := n :: r.used }

def Unique (r : Registry) : Prop := r.used.Nodup
def Duplicated (r : Registry) : Prop := ¬ Unique r

/-- Must not: two batches never share a number. -/
theorem numbering_mustNot : NeverBecomes registryStep Duplicated := by
  intro r e good bad
  apply bad
  have hu : r.used.Nodup := Classical.byContradiction (fun h => good h)
  cases e with
  | assign n =>
      simp only [registryStep]
      split
      · exact hu
      · next h => exact List.nodup_cons.mpr ⟨h, hu⟩

def Assigned (n : Nat) (r : Registry) : Prop := n ∈ r.used

/-- Must: a new batch gets a number that is not yet in use. -/
theorem numbering_must (n : Nat) :
    DoesWhenAllowed registryStep (.assign n) (Assigned n) (fun _ => True) := by
  intro r _ h
  unfold Assigned at h ⊢
  simp [registryStep, h]

theorem numbering_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := RegistryEvent)) (.assign 1) (Assigned 1) (fun _ => True) :=
  doNothing_fails_must _ _ _ ⟨[]⟩ trivial (by simp [Assigned])

/-! ## cosmetics.production-17: vessels and lines show what is in them -/

structure VesselLabel where
  productName : Bool
  batchNumber : Bool
  status      : Bool   -- e.g. in process, awaiting test, approved, rejected, cleaned
  deriving Repr, DecidableEq

def VesselLabel.ok (v : VesselLabel) : Bool := v.productName && v.batchNumber && v.status

theorem vessel_mustNot :
    NeverWithout (gatedStep VesselLabel.ok) Gated.Done (Gated.Complete VesselLabel.ok) := gated_mustNot _
theorem vessel_must :
    DoesWhenAllowed (gatedStep VesselLabel.ok) () Gated.Done (Gated.Complete VesselLabel.ok) := gated_must _
theorem vessel_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete VesselLabel.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-! ## cosmetics.production-19: rework only with the quality function's approval -/

structure Rework where
  writtenProcedure       : Bool  -- a written rework procedure for this kind of failure
  investigationClosed    : Bool  -- the reason the batch failed is investigated and closed in writing
  qualityApprovedBatch   : Bool  -- the quality function approved reworking this batch, in writing
  approverIndependent    : Bool  -- the approver did not make or supervise the batch (D8, adapted)
  deriving Repr, DecidableEq

def Rework.ok (r : Rework) : Bool :=
  r.writtenProcedure && r.investigationClosed && r.qualityApprovedBatch && r.approverIndependent

theorem rework_mustNot :
    NeverWithout (gatedStep Rework.ok) Gated.Done (Gated.Complete Rework.ok) := gated_mustNot _
theorem rework_must :
    DoesWhenAllowed (gatedStep Rework.ok) () Gated.Done (Gated.Complete Rework.ok) := gated_must _
theorem rework_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Rework.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

end GmpRules.Cosmetics.Production
