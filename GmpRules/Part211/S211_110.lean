import GmpRules.Core

/-!
# 21 CFR 211.110, 211.111, 211.113 and 211.115: the rest of Subpart F

* 211.110: in-process controls, and the quality control unit's approval of in-process material
  before it moves on.
* 211.111: time limits for each phase, and what happens when one is missed.
* 211.113: validation of aseptic and sterilization processes.
* 211.115: reprocessing only with the quality control unit's review and approval.

Rejected in-process material (211.110(d)) follows the same model as rejected components, in
`S211_86.lean`. That the written procedures are followed is proved in `S211_22.lean`.
-/

namespace GmpRules.Part211.S211_110
open GmpRules

/-! ## 211.110(a) The six listed controls -/

/-- How the firm's procedure deals with one listed control. -/
inductive Handling where
  | controlled         -- it is monitored and tested
  | ruledOutInWriting  -- the procedure says why it does not apply to this product
  | notAddressed
  deriving Repr, DecidableEq

def Handling.settled : Handling → Bool
  | .notAddressed => false
  | _             => true

/-- The controls listed in 211.110(a)(1) to (6). -/
structure InProcessControls where
  weightVariation   : Handling
  disintegration    : Handling
  mixing            : Handling
  dissolution       : Handling
  clarityOrPh       : Handling
  bioburden         : Handling
  deriving Repr, DecidableEq

def InProcessControls.complete (c : InProcessControls) : Bool :=
  c.weightVariation.settled && c.disintegration.settled && c.mixing.settled &&
  c.dissolution.settled && c.clarityOrPh.settled && c.bioburden.settled

/-- A worked example: an oral solution has no tablet weight, disintegration or dissolution to
control, and its procedure says so. -/
def oralSolution : InProcessControls :=
  { weightVariation := .ruledOutInWriting, disintegration := .ruledOutInWriting, mixing := .controlled,
    dissolution := .ruledOutInWriting, clarityOrPh := .controlled, bioburden := .controlled }

/-- 211.110(a) must not: a product's in-process control procedure never takes effect while silent on
any of the six. -/
theorem r211_110_a_mustNot :
    NeverWithout (gatedStep InProcessControls.complete) Gated.Done (Gated.Complete InProcessControls.complete) :=
  gated_mustNot _

/-- 211.110(a) must: a procedure that settles all six can take effect. -/
theorem r211_110_a_must :
    DoesWhenAllowed (gatedStep InProcessControls.complete) () Gated.Done
      (Gated.Complete InProcessControls.complete) :=
  gated_must _

theorem r211_110_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete InProcessControls.complete) :=
  gated_doNothingFails _ oralSolution rfl

/-- Silence is not a reason: leaving out bioburden without saying why is incomplete. -/
example : InProcessControls.complete { oralSolution with bioburden := .notAddressed } = false := rfl

/-! ## 211.110(b), (c) Tested, then approved or rejected by the quality control unit -/

/-- In-process material at the end of one significant phase. -/
structure InProcess where
  tested            : Bool
  conforms          : Bool   -- the latest result meets the in-process specification
  failureStands     : Bool   -- a failing result that has not been invalidated
  investigationOpen : Bool
  approved          : Bool   -- by the quality control unit
  rejected          : Bool   -- by the quality control unit
  movedOn           : Bool   -- went into the next phase
  deriving Repr, DecidableEq

inductive InProcessEvent where
  | test (pass : Bool)
  | invalidateFailure (who : Role) (assignableCause : Bool)
  | closeInvestigation
  | approve (who : Role)
  | reject (who : Role)
  | moveOn
  deriving Repr

/-- Ready for approval: tested, conforming, no standing failure, no open investigation. -/
def InProcess.Approvable (m : InProcess) : Prop :=
  m.tested = true ∧ m.conforms = true ∧ m.failureStands = false ∧ m.investigationOpen = false ∧
  m.rejected = false

instance (m : InProcess) : Decidable m.Approvable := by unfold InProcess.Approvable; infer_instance

/-- A failing result stands and opens an investigation (decisions D1 and D3). Every new result takes
away an earlier approval. -/
def inProcessStep (m : InProcess) : InProcessEvent → InProcess
  | .test pass => { m with tested := true, conforms := pass, failureStands := m.failureStands || !pass,
                           investigationOpen := m.investigationOpen || !pass, approved := false }
  | .invalidateFailure who cause =>
      if who = .qualityControlUnit ∧ cause = true then { m with failureStands := false } else m
  | .closeInvestigation => { m with investigationOpen := false }
  | .approve who => if who = .qualityControlUnit ∧ m.Approvable then { m with approved := true } else m
  | .reject who  => if who = .qualityControlUnit then { m with rejected := true, approved := false } else m
  | .moveOn      => if m.approved then { m with movedOn := true } else m

def MovedOn (m : InProcess) : Prop := m.movedOn = true
def ApprovedByQCU (m : InProcess) : Prop := m.approved = true

/-- 211.110(c) must not: in-process material never moves into the next phase without the quality
control unit's approval. -/
theorem r211_110_c_mustNot : NeverWithout inProcessStep MovedOn ApprovedByQCU := by
  intro m e notM nowM
  unfold MovedOn at notM nowM
  cases e <;> simp only [inProcessStep] at nowM <;> (try split at nowM) <;> simp_all [ApprovedByQCU]

/-- 211.110(c) must: approved material moves on. -/
theorem r211_110_c_must : DoesWhenAllowed inProcessStep .moveOn MovedOn ApprovedByQCU := by
  intro m h _
  simp [inProcessStep, show m.approved = true from h, MovedOn]

theorem r211_110_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InProcessEvent)) .moveOn MovedOn ApprovedByQCU :=
  doNothing_fails_must _ _ _ ⟨true, true, false, false, true, false, false⟩
    (by simp [ApprovedByQCU]) (by simp [MovedOn])

/-- 211.110(b) must not: in-process material is never approved unless its tests show it conforms,
with no standing failure and no open investigation. -/
theorem r211_110_b_mustNot : NeverWithout inProcessStep ApprovedByQCU InProcess.Approvable := by
  intro m e notA nowA
  unfold ApprovedByQCU at notA nowA
  cases e <;> simp only [inProcessStep] at nowA <;> (try split at nowA) <;> simp_all

/-- 211.110(b) must: conforming material is approved by the quality control unit. -/
theorem r211_110_b_must :
    DoesWhenAllowed inProcessStep (.approve .qualityControlUnit) ApprovedByQCU InProcess.Approvable := by
  intro m h _
  simp [inProcessStep, h, ApprovedByQCU]

theorem r211_110_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InProcessEvent)) (.approve .qualityControlUnit) ApprovedByQCU
      InProcess.Approvable :=
  doNothing_fails_must _ _ _ ⟨true, true, false, false, false, false, false⟩
    (by decide) (by simp [ApprovedByQCU])

/-- Production cannot approve its own in-process material. -/
theorem production_cannot_approve (m : InProcess) : inProcessStep m (.approve .production) = m := by
  simp [inProcessStep]

/-! ## 211.111 Time limits -/

/-- One phase of production, timed in minutes. -/
structure TimedPhase where
  limitMinutes       : Nat
  takenMinutes       : Nat
  deviationRecorded  : Bool   -- the overrun is documented
  deviationJustified : Bool   -- and shown not to compromise quality
  deriving Repr, DecidableEq

/-- The metric: the phase finished within its limit. -/
def WithinLimit (takenMinutes limitMinutes : Nat) : Prop := takenMinutes ≤ limitMinutes

instance (t l : Nat) : Decidable (WithinLimit t l) := by unfold WithinLimit; infer_instance

def TimedPhase.ok (p : TimedPhase) : Bool :=
  decide (WithinLimit p.takenMinutes p.limitMinutes) || (p.deviationRecorded && p.deviationJustified)

/-- 211.111 must not: a batch that ran over a time limit never moves on until the overrun is
documented and justified. -/
theorem r211_111_mustNot :
    NeverWithout (gatedStep TimedPhase.ok) Gated.Done (Gated.Complete TimedPhase.ok) :=
  gated_mustNot _

/-- 211.111 must: a batch within its limit, or with its overrun justified, moves on. -/
theorem r211_111_must :
    DoesWhenAllowed (gatedStep TimedPhase.ok) () Gated.Done (Gated.Complete TimedPhase.ok) :=
  gated_must _

theorem r211_111_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete TimedPhase.ok) :=
  gated_doNothingFails _ ⟨480, 450, false, false⟩ (by decide)

/-- An eight-hour limit, missed by ten minutes, with nothing written: the batch waits. -/
theorem overrun_without_record_waits : TimedPhase.ok ⟨480, 490, false, false⟩ = false := by decide
/-- Recorded but not justified is still not enough. -/
theorem recorded_is_not_justified : TimedPhase.ok ⟨480, 490, true, false⟩ = false := by decide

/-! ## 211.113(b) Validation of aseptic and sterilization processes -/

/-- A process used to make a product that purports to be sterile. -/
structure SterileProcess where
  everyAsepticStepValidated       : Bool
  everySterilizationStepValidated : Bool
  deriving Repr, DecidableEq

def SterileProcess.ok (p : SterileProcess) : Bool :=
  p.everyAsepticStepValidated && p.everySterilizationStepValidated

/-- 211.113(b) must not: a sterile product is never made by a process with an aseptic or
sterilization step that has not been validated. -/
theorem r211_113_b_mustNot :
    NeverWithout (gatedStep SterileProcess.ok) Gated.Done (Gated.Complete SterileProcess.ok) :=
  gated_mustNot _

/-- 211.113(b) must: a fully validated process can be used. -/
theorem r211_113_b_must :
    DoesWhenAllowed (gatedStep SterileProcess.ok) () Gated.Done (Gated.Complete SterileProcess.ok) :=
  gated_must _

theorem r211_113_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SterileProcess.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-! ## 211.115 Reprocessing -/

/-- What is in place before one batch is reprocessed. -/
structure ReprocessingRequest where
  writtenSystem  : Bool   -- a written procedure prescribes the system for reprocessing
  stepsToConform : Bool   -- and the steps that make the reprocessed batch conform
  qcuReviewed    : Bool
  qcuApproved    : Bool
  deriving Repr, DecidableEq

def ReprocessingRequest.ok (r : ReprocessingRequest) : Bool :=
  r.writtenSystem && r.stepsToConform && r.qcuReviewed && r.qcuApproved

/-- 211.115 must not: no batch is ever reprocessed without a written procedure for it and the quality
control unit's review and approval. -/
theorem r211_115_mustNot :
    NeverWithout (gatedStep ReprocessingRequest.ok) Gated.Done (Gated.Complete ReprocessingRequest.ok) :=
  gated_mustNot _

/-- 211.115 must: an approved reprocessing can go ahead. -/
theorem r211_115_must :
    DoesWhenAllowed (gatedStep ReprocessingRequest.ok) () Gated.Done (Gated.Complete ReprocessingRequest.ok) :=
  gated_must _

theorem r211_115_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReprocessingRequest.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- Review without approval is not enough. -/
example : ReprocessingRequest.ok ⟨true, true, true, false⟩ = false := rfl

end GmpRules.Part211.S211_110
