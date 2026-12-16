import GmpRules.Core
import GmpRules.Part211.S211_22

/-!
# 21 CFR 211.100: written procedures and deviations

* (a) Production and process control procedures, **including any changes**, are drafted, reviewed and
  approved by the organizational units that own them, and then reviewed and approved by the quality
  control unit. They include all the requirements of Subpart F.
* (b) They are followed, and each step is documented **at the time of performance**. Any deviation is
  recorded and justified.

The meaning of "followed" is the ProvenGMP baseline, proved in `S211_22.lean`: an
execution is followed or it departed, never both.
-/

namespace GmpRules.Part211.S211_100
open GmpRules GmpRules.Part211.S211_22

/-! ## (a) Drafted, reviewed, approved, and approved again after every change -/

/-- The version of a procedure now being worked on. -/
structure Procedure where
  drafted      : Bool
  unitApproved : Bool   -- reviewed and approved by the appropriate organizational unit
  qcuApproved  : Bool   -- reviewed and approved by the quality control unit
  effective    : Bool
  deriving Repr, DecidableEq

inductive ProcedureEvent where
  | draft
  | approveByUnit
  | approveByQCU
  | makeEffective
  | change               -- any change starts a new version
  deriving Repr

/-- Each act waits for the one before it. A change starts again from a new draft, with no approval
carried over. -/
def procedureStep (p : Procedure) : ProcedureEvent → Procedure
  | .draft         => { p with drafted := true }
  | .approveByUnit => if p.drafted then { p with unitApproved := true } else p
  | .approveByQCU  => if p.drafted && p.unitApproved then { p with qcuApproved := true } else p
  | .makeEffective => if p.drafted && p.unitApproved && p.qcuApproved then { p with effective := true } else p
  | .change        => { drafted := true, unitApproved := false, qcuApproved := false, effective := false }

def Effective (p : Procedure) : Prop := p.effective = true
def FullyApproved (p : Procedure) : Prop :=
  p.drafted = true ∧ p.unitApproved = true ∧ p.qcuApproved = true

/-- 211.100(a) must not: no version of a procedure takes effect without the approval of its
organizational unit and of the quality control unit. -/
theorem r211_100_a_mustNot : NeverWithout procedureStep Effective FullyApproved := by
  intro p e notE nowE
  unfold Effective at notE nowE
  cases e <;> simp only [procedureStep] at nowE <;> (try split at nowE) <;> simp_all [FullyApproved]

/-- 211.100(a) must: a fully approved version can take effect. -/
theorem r211_100_a_must : DoesWhenAllowed procedureStep .makeEffective Effective FullyApproved := by
  intro p h _
  simp [procedureStep, h.1, h.2.1, h.2.2, Effective]

theorem r211_100_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := ProcedureEvent)) .makeEffective Effective FullyApproved :=
  doNothing_fails_must _ _ _ { drafted := true, unitApproved := true, qcuApproved := true, effective := false }
    (by simp [FullyApproved]) (by simp [Effective])

/-- A change never rides on the old approval: the changed version is not effective until both
approvals are given again. -/
theorem change_needs_new_approval (p : Procedure) :
    (run procedureStep p [.change, .makeEffective]).effective = false ∧
    (run procedureStep p [.change, .approveByUnit, .makeEffective]).effective = false := by
  simp [run, procedureStep]

/-- With both approvals given again, the changed version takes effect. -/
theorem change_takes_effect_when_approved (p : Procedure) :
    (run procedureStep p [.change, .approveByUnit, .approveByQCU, .makeEffective]).effective = true := by
  simp [run, procedureStep]

/-! ## (a) "Such procedures shall include all requirements in this subpart" -/

/-- The subjects of Subpart F, one for each of its sections after 211.100. -/
structure SubpartF where
  chargeIn          : Bool   -- 211.101
  yieldCalculation  : Bool   -- 211.103
  equipmentIdentity : Bool   -- 211.105
  inProcessTesting  : Bool   -- 211.110
  timeLimits        : Bool   -- 211.111
  microbialControl  : Bool   -- 211.113
  reprocessing      : Bool   -- 211.115
  deriving Repr, DecidableEq

def SubpartF.covered (f : SubpartF) : Bool :=
  f.chargeIn && f.yieldCalculation && f.equipmentIdentity && f.inProcessTesting && f.timeLimits &&
  f.microbialControl && f.reprocessing

/-- 211.100(a) must not: the firm's set of production procedures never goes into use with a Subpart F
subject missing. -/
theorem r211_100_a_subpart_mustNot :
    NeverWithout (gatedStep SubpartF.covered) Gated.Done (Gated.Complete SubpartF.covered) :=
  gated_mustNot _

/-- 211.100(a) must: a complete set can go into use. -/
theorem r211_100_a_subpart_must :
    DoesWhenAllowed (gatedStep SubpartF.covered) () Gated.Done (Gated.Complete SubpartF.covered) :=
  gated_must _

theorem r211_100_a_subpart_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SubpartF.covered) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true⟩ rfl

/-! ## (b) Documented at the time of performance -/

/-- A batch being made. `undocumented` is true between doing a step and writing it down. For each step
started, the log keeps whether the step before it was still undocumented. -/
structure BatchWork where
  undocumented : Bool
  startedLate  : List Bool
  deriving Repr, DecidableEq

inductive WorkEvent where
  | performStep
  | documentStep
  deriving Repr

/-- The next step does not start until the last one is written down. -/
def workStep (b : BatchWork) : WorkEvent → BatchWork
  | .performStep  =>
      if b.undocumented then b
      else { undocumented := true, startedLate := b.undocumented :: b.startedLate }
  | .documentStep => if b.undocumented then { b with undocumented := false } else b

/-- Never filled in ahead of time: when no performed step is waiting to be written down, writing
an entry changes nothing. An entry can only record a step that was already done. -/
theorem no_entry_ahead_of_work (b : BatchWork) (h : b.undocumented = false) :
    workStep b .documentStep = b := by
  simp [workStep, h]

/-- Some step was started while the step before it was still not written down. -/
def WorkedAheadOfRecord (b : BatchWork) : Prop := true ∈ b.startedLate

/-- 211.100(b) must not: nobody goes on to the next step while the last one is undocumented, so a
record is never filled in from memory at the end of the day. -/
theorem r211_100_b_document_mustNot : NeverBecomes workStep WorkedAheadOfRecord := by
  intro b e good bad
  cases e with
  | performStep =>
      simp only [workStep] at bad
      split at bad
      · exact good bad
      · next h =>
          unfold WorkedAheadOfRecord at good bad
          simp only [List.mem_cons] at bad
          rcases bad with bad | bad
          · exact h bad.symm
          · exact good bad
  | documentStep =>
      simp only [workStep] at bad
      split at bad <;> exact good bad

def Documented (b : BatchWork) : Prop := b.undocumented = false

/-- 211.100(b) must: the step just performed is documented. -/
theorem r211_100_b_document_must :
    DoesWhenAllowed workStep .documentStep Documented (fun _ => True) := by
  intro b _ h
  unfold Documented at h
  simp [workStep, Documented, h]

theorem r211_100_b_document_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := WorkEvent)) .documentStep Documented (fun _ => True) :=
  doNothing_fails_must _ _ _ { undocumented := true, startedLate := [] } trivial (by simp [Documented])

/-! ## (b) Any deviation is recorded and justified

The must-not (`departure_starts_deviation`) and the two musts (`departure_recorded_must`,
`deviation_justified_must`) are proved in `S211_22.lean`. Here is the do-nothing half for each. -/

/-- A log that ignores departures fails: the deviation is never recorded. -/
theorem departure_recorded_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := LogEvent)) (.perform departedEx)
      (fun q : QcuLog => (⟨departedEx, true⟩ : Logged) ∈ q.done ∧ q.openDeviations > 0) (fun _ => True) :=
  doNothing_fails_must _ _ _ { done := [] } trivial (by simp)

/-- A log that never justifies a deviation fails too. -/
theorem deviation_justified_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := LogEvent)) .justifyDeviation
      (fun q : QcuLog => q.openDeviations = 0) (fun q : QcuLog => q.openDeviations = 1) :=
  doNothing_fails_must _ _ _ { done := [], openDeviations := 1 } rfl (by simp)

end GmpRules.Part211.S211_100
