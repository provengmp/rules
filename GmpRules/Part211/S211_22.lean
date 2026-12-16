import GmpRules.Core
import GmpRules.Vocab

/-!
# 21 CFR 211.22: Responsibilities of the quality control unit

211.22(a)'s authority to approve or reject lots is proved in `LotRelease.lean`, together with the
release chain it controls. This file covers the rest of the section:

* (a) there **is** a quality control unit (QCU);
* (a) the QCU approves or rejects product made under contract by another company;
* (c) procedures and specifications that affect identity, strength, quality and purity take
  effect only with the QCU's approval;
* (d) the QCU's responsibilities and procedures are in writing, and are followed.

211.22(b) ("adequate laboratory facilities") is a judgment and has no proof; see the YAML.
-/

namespace GmpRules.Part211.S211_22
open GmpRules GmpRules.Vocab

/-! ## (a) There shall be a quality control unit -/

/-- The firm has designated at least one person or group as its QCU. -/
def HasQCU (f : Firm) : Prop := f.qualityControlUnit ≠ []

instance (f : Firm) : Decidable (HasQCU f) := by unfold HasQCU; infer_instance

/-- 211.22(a) must: a firm that designates even one person has a QCU (210.3(b)(15) allows a
single designated person; a department is not required). -/
theorem r211_22_a_exists_must : HasQCU { qualityControlUnit := ["J. Rivera, QA Manager"] } := by decide

/-- 211.22(a): a firm with nobody designated fails. -/
theorem r211_22_a_exists_emptyFails : ¬ HasQCU { qualityControlUnit := [] } := by decide

/-! ## (a) Independence of the quality control unit (ProvenGMP baseline)

"No one approves or rejects work they performed or supervised." Each lot or record carries the
people who performed or supervised its work. An approve or reject decision counts only when the
person deciding is a member of the QCU and is not one of them. -/

/-- One lot or record awaiting the QCU's decision. People are named by number. -/
structure WorkItem where
  performedOrSupervised : List Nat      -- everyone who performed or supervised the work
  decision              : Option Bool   -- some true = approved, some false = rejected
  decidedBy             : Option Nat    -- who made the decision
  deriving Repr, DecidableEq

/-- The firm's quality control unit, by person. -/
structure QcuMembers where
  members : List Nat
  deriving Repr, DecidableEq

inductive DecideEvent where
  | decide (who : Nat) (approve : Bool)
  deriving Repr, DecidableEq

/-- An independent decider: a QCU member who did not perform or supervise this work. -/
def Independent (q : QcuMembers) (w : WorkItem) (who : Nat) : Bool :=
  q.members.contains who && !w.performedOrSupervised.contains who

/-- The reference QCU: only an independent member's approve or reject is recorded. -/
def decideStep (q : QcuMembers) (w : WorkItem) : DecideEvent → WorkItem
  | .decide who a =>
      if w.decision = none ∧ Independent q w who = true
      then { w with decision := some a, decidedBy := some who } else w

/-- A decision made by someone who performed or supervised the work (or by a non-member). -/
def DecidedByInvolved (q : QcuMembers) (w : WorkItem) : Prop :=
  ∃ who, w.decidedBy = some who ∧ Independent q w who = false

/-- 211.22(a) with D8, must not: no approve or reject decision is ever made by someone who
performed or supervised that work, or by anyone outside the QCU. -/
theorem r211_22_a_independent_mustNot (q : QcuMembers) : NeverBecomes (decideStep q) (DecidedByInvolved q) := by
  intro w e good bad
  cases e with
  | decide who a =>
      simp only [decideStep] at bad
      split at bad
      · next h =>
          obtain ⟨x, hx, hi⟩ := bad
          simp only at hx
          cases hx
          simp_all [Independent]
      · exact good bad

/-- Decided. -/
def Decided (w : WorkItem) : Prop := w.decision ≠ none

/-- 211.22(a) with D8, must: an independent QCU member can approve or reject the work. -/
theorem r211_22_a_independent_must (q : QcuMembers) (who : Nat) (a : Bool) :
    DoesWhenAllowed (decideStep q) (.decide who a) Decided
      (fun w => w.decision = none ∧ Independent q w who = true) := by
  intro w h _
  simp [decideStep, h, Decided]

/-- A system that never records any decision fails the must. -/
theorem r211_22_a_independent_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := DecideEvent)) (.decide 2 true) Decided
      (fun w => w.decision = none ∧ Independent ⟨[2]⟩ w 2 = true) :=
  doNothing_fails_must _ _ _ { performedOrSupervised := [1], decision := none, decidedBy := none }
    (by decide) (by simp [Decided])

/-- The person who made the batch cannot approve it, even as a QCU member. -/
theorem maker_cannot_approve_own_work :
    decideStep ⟨[1, 2]⟩ { performedOrSupervised := [1], decision := none, decidedBy := none } (.decide 1 true)
      = { performedOrSupervised := [1], decision := none, decidedBy := none } := by decide

/-! ## (a) Contract manufacturing: the QCU still decides -/

/-- A product lot made in-house or by a contract manufacturer. -/
structure ProductLot where
  madeUnderContract : Bool
  approvedByQCU     : Bool
  accepted          : Bool
  deriving Repr

inductive ContractEvent where
  | qcuApproves
  | accept
  deriving Repr

def contractStep (l : ProductLot) : ContractEvent → ProductLot
  | .qcuApproves => { l with approvedByQCU := true }
  | .accept      => if l.approvedByQCU then { l with accepted := true } else l

def Accepted (l : ProductLot) : Prop := l.accepted = true
def QCUApproved (l : ProductLot) : Prop := l.approvedByQCU = true

/-- 211.22(a) must not: contract-made product is never accepted without the QCU's approval.
(The model does not even look at `madeUnderContract`: contract product gets no shortcut.) -/
theorem r211_22_a_contract_mustNot : NeverWithout contractStep Accepted QCUApproved := by
  intro l e notA nowA
  unfold Accepted at notA nowA
  cases e <;> simp only [contractStep] at nowA <;> (try split at nowA) <;> simp_all [QCUApproved]

/-- 211.22(a) must: once the QCU approves, the lot can be accepted. -/
theorem r211_22_a_contract_must : DoesWhenAllowed contractStep .accept Accepted QCUApproved := by
  intro l h _
  simp [contractStep, show l.approvedByQCU = true from h, Accepted]

theorem r211_22_a_contract_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := ContractEvent)) .accept Accepted QCUApproved :=
  doNothing_fails_must _ _ _ { madeUnderContract := true, approvedByQCU := true, accepted := false }
    (by simp [QCUApproved]) (by simp [Accepted])

/-! ## (c) Procedures and specifications take effect only with QCU approval -/

structure ControlledDoc where
  affectsISQP   : Bool   -- impacts identity, strength, quality or purity
  approvedByQCU : Bool
  effective     : Bool
  deriving Repr

inductive DocEvent where
  | approve (who : Role)
  | makeEffective
  deriving Repr

def docStep (d : ControlledDoc) : DocEvent → ControlledDoc
  | .approve who   => if who = .qualityControlUnit then { d with approvedByQCU := true } else d
  | .makeEffective => if (!d.affectsISQP || d.approvedByQCU) = true
                      then { d with effective := true } else d

def Effective (d : ControlledDoc) : Prop := d.effective = true
/-- Either the document does not affect identity, strength, quality or purity, or the QCU
approved it. -/
def ApprovedIfISQP (d : ControlledDoc) : Prop := (!d.affectsISQP || d.approvedByQCU) = true

/-- 211.22(c) must not: a procedure or specification affecting identity, strength, quality or
purity never takes effect without the QCU's approval. -/
theorem r211_22_c_mustNot : NeverWithout docStep Effective ApprovedIfISQP := by
  intro d e notE nowE
  unfold Effective at notE nowE
  cases e with
  | approve who => simp only [docStep] at nowE; split at nowE <;> simp_all
  | makeEffective =>
      simp only [docStep] at nowE
      split at nowE
      · next h => exact h
      · simp_all

/-- 211.22(c) must: an approved procedure can be made effective. -/
theorem r211_22_c_must : DoesWhenAllowed docStep .makeEffective Effective ApprovedIfISQP := by
  intro d h _
  simp [docStep, show (!d.affectsISQP || d.approvedByQCU) = true from h, Effective]

theorem r211_22_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := DocEvent)) .makeEffective Effective ApprovedIfISQP :=
  doNothing_fails_must _ _ _ { affectsISQP := true, approvedByQCU := true, effective := false }
    (by simp [ApprovedIfISQP]) (by simp [Effective])

/-- Approval by production does not count. -/
theorem r211_22_c_only_qcu_approves (d : ControlledDoc) : docStep d (.approve .production) = d := by
  simp [docStep]

/-! ## (d) In writing, and followed

ProvenGMP baseline: a procedure is followed only when it is carried out as written, in its original
intent, rule, and interpretation. A departure from it goes to a separate procedure, the deviation
procedure, so "followed" does not include a deviation.

So an execution either **followed** its written procedure as written, or it **departed** from it.
A departure is a failure to follow. It is never relabeled as "followed"; it starts the separate
deviation procedure, under which the departure is recorded and then justified (211.100(b): "Any
deviation from the written procedures shall be recorded and justified."). -/

/-- How one execution of a procedure went. -/
inductive Outcome where
  | followed   -- carried out as written, in its original intent
  | departed   -- something was done differently
  deriving Repr, DecidableEq

/-- One execution of a QCU activity. -/
structure Execution where
  hasWrittenProcedure : Bool
  outcome             : Outcome
  deriving Repr, DecidableEq

/-- An execution as the log keeps it: did it start the deviation procedure? -/
structure Logged where
  exec              : Execution
  deviationRecorded : Bool
  deriving Repr, DecidableEq

/-- The QCU's log, and the deviations recorded but not yet justified (211.100(b)). -/
structure QcuLog where
  done           : List Logged
  openDeviations : Nat := 0
  deriving Repr

inductive LogEvent where
  | perform (x : Execution)
  | justifyDeviation
  deriving Repr

/-- The reference QCU: it performs only activities that have a written procedure. A followed
execution is logged as followed, with no deviation. A departure is logged as NOT followed and
starts the deviation procedure: a deviation is recorded and stays open until justified. -/
def logStep (q : QcuLog) : LogEvent → QcuLog
  | .perform x =>
      if x.hasWrittenProcedure = true then
        if x.outcome = .followed
        then { q with done := ⟨x, false⟩ :: q.done }
        else { q with done := ⟨x, true⟩ :: q.done, openDeviations := q.openDeviations + 1 }
      else q
  | .justifyDeviation =>
      if q.openDeviations > 0 then { q with openDeviations := q.openDeviations - 1 } else q

/-- Followed: carried out as written. -/
def Followed (e : Logged) : Prop := e.exec.outcome = .followed

/-! ### (d)-1: the unit's responsibilities are in writing

A written statement of the QCU's responsibilities. A responsibility can be assigned to the unit
only after it is written into that statement, so no responsibility the unit carries is ever
unwritten. -/

/-- The QCU's charter: the responsibilities written down, and those it actually carries. -/
structure Charter where
  written  : List Nat
  assigned : List Nat
  deriving Repr, DecidableEq

inductive CharterEvent where
  | writeDown (d : Nat)
  | assign (d : Nat)
  deriving Repr, DecidableEq

def charterStep (c : Charter) : CharterEvent → Charter
  | .writeDown d => { c with written := d :: c.written }
  | .assign d    => if d ∈ c.written then { c with assigned := d :: c.assigned } else c

/-- Some responsibility the unit carries is not written down. -/
def UnwrittenDuty (c : Charter) : Prop := ∃ d ∈ c.assigned, d ∉ c.written

/-- Carries responsibility `d`. -/
def Carries (d : Nat) (c : Charter) : Prop := d ∈ c.assigned

/-- 211.22(d)-1 must: a responsibility that is written down can be given to the unit. -/
theorem r211_22_d1_must (d : Nat) :
    DoesWhenAllowed charterStep (.assign d) (Carries d) (fun c => d ∈ c.written) := by
  intro c h _
  simp [charterStep, h, Carries]

theorem r211_22_d1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := CharterEvent)) (.assign 1) (Carries 1) (fun c => 1 ∈ c.written) :=
  doNothing_fails_must _ _ _ { written := [1], assigned := [] } (by decide) (by simp [Carries])

/-- Some logged activity had no written procedure. -/
def HasUnwritten (q : QcuLog) : Prop := ∃ e ∈ q.done, e.exec.hasWrittenProcedure = false

/-- 211.22(d) must not: no QCU activity is carried out without a written procedure. -/
theorem r211_22_d_mustNot : NeverBecomes logStep HasUnwritten := by
  intro q e good bad
  cases e with
  | perform x =>
      simp only [logStep] at bad
      split at bad
      · next hw =>
          split at bad
          all_goals
            obtain ⟨y, hy, hbad⟩ := bad
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · simp_all
            · exact good ⟨y, hy, hbad⟩
      · exact good bad
  | justifyDeviation =>
      simp only [logStep] at bad
      split at bad
      · exact good bad
      · exact good bad

/-- Some execution is logged both as followed AND with a deviation. -/
def FollowedAndDeviated (q : QcuLog) : Prop := ∃ e ∈ q.done, Followed e ∧ e.deviationRecorded = true

/-- **Followed and deviated can never both be true of the same execution.** A deviation means the
procedure was not followed. -/
theorem followed_excludes_deviation : NeverBecomes logStep FollowedAndDeviated := by
  intro q e good bad
  cases e with
  | perform x =>
      simp only [logStep] at bad
      split at bad
      · next hw =>
          split at bad
          all_goals
            obtain ⟨y, hy, hbad⟩ := bad
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · simp_all [Followed]
            · exact good ⟨y, hy, hbad⟩
      · exact good bad
  | justifyDeviation =>
      simp only [logStep] at bad
      split at bad
      · exact good bad
      · exact good bad

/-- Some departure is logged without starting the deviation procedure. -/
def DepartedUnrecorded (q : QcuLog) : Prop :=
  ∃ e ∈ q.done, e.exec.outcome = .departed ∧ e.deviationRecorded = false

/-- 211.22(d) with 211.100(b): every departure starts the deviation procedure (it is recorded). -/
theorem departure_starts_deviation : NeverBecomes logStep DepartedUnrecorded := by
  intro q e good bad
  cases e with
  | perform x =>
      simp only [logStep] at bad
      split at bad
      · next hw =>
          split at bad
          all_goals
            obtain ⟨y, hy, hbad⟩ := bad
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · simp_all
            · exact good ⟨y, hy, hbad⟩
      · exact good bad
  | justifyDeviation =>
      simp only [logStep] at bad
      split at bad
      · exact good bad
      · exact good bad

/-- Every execution in the log followed its procedure. -/
def AllFollowed (q : QcuLog) : Prop := ∀ e ∈ q.done, Followed e

/-- A departure leaves the log NOT "followed", even though its deviation was recorded. -/
theorem departure_is_not_followed (q : QcuLog) (x : Execution)
    (hw : x.hasWrittenProcedure = true) (hd : x.outcome = .departed) :
    ¬ AllFollowed (logStep q (.perform x)) := by
  intro h
  have hx := h ⟨x, true⟩ (by simp [logStep, hw, hd])
  simp [Followed, hd] at hx

/-- An execution done as written. -/
def proper : Execution := { hasWrittenProcedure := true, outcome := .followed }
/-- Logged as followed, with no deviation. -/
def LoggedFollowed (x : Execution) (q : QcuLog) : Prop := (⟨x, false⟩ : Logged) ∈ q.done

/-- 211.22(d) must: an activity done by its written procedure is carried out and logged as followed. -/
theorem r211_22_d_must :
    DoesWhenAllowed logStep (.perform proper) (LoggedFollowed proper) (fun _ => True) := by
  intro q _ _
  simp [logStep, LoggedFollowed, proper]

theorem r211_22_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := LogEvent)) (.perform proper) (LoggedFollowed proper) (fun _ => True) :=
  doNothing_fails_must _ _ _ { done := [] } trivial (by simp [LoggedFollowed])

/-- An execution that departed from its written procedure. -/
def departedEx : Execution := { hasWrittenProcedure := true, outcome := .departed }

/-- 211.100(b) must: a departure is recorded as a deviation (and stays open until justified). -/
theorem departure_recorded_must :
    DoesWhenAllowed logStep (.perform departedEx)
      (fun q => (⟨departedEx, true⟩ : Logged) ∈ q.done ∧ q.openDeviations > 0) (fun _ => True) := by
  intro q _ _
  simp [logStep, departedEx]

/-- 211.100(b) must: an open deviation can be justified (closed). -/
theorem deviation_justified_must :
    DoesWhenAllowed logStep .justifyDeviation (fun q => q.openDeviations = 0)
      (fun q => q.openDeviations = 1) := by
  intro q h _
  simp [logStep, h]

/-- The charter never carries an unwritten responsibility. -/
theorem charter_never_unwritten : NeverBecomes charterStep UnwrittenDuty := by
  intro c e good bad
  cases e with
  | writeDown d =>
      simp only [charterStep] at bad
      obtain ⟨x, hx, hn⟩ := bad
      exact good ⟨x, hx, fun h => hn (List.mem_cons_of_mem _ h)⟩
  | assign d =>
      simp only [charterStep] at bad
      split at bad
      · next hd =>
          obtain ⟨x, hx, hn⟩ := bad
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hn hd
          · exact good ⟨x, hx, hn⟩
      · exact good bad

/-- 211.22(d)-1 must not: no QCU responsibility goes unwritten AND no QCU activity is carried out
without a written procedure. -/
theorem r211_22_d1_mustNot : NeverBecomes charterStep UnwrittenDuty ∧ NeverBecomes logStep HasUnwritten :=
  ⟨charter_never_unwritten, r211_22_d_mustNot⟩

/-- 211.22(d)-2 must not (with D6): no execution is ever both "followed" and a deviation, and
every departure starts the deviation procedure. -/
theorem r211_22_d2_mustNot :
    NeverBecomes logStep FollowedAndDeviated ∧ NeverBecomes logStep DepartedUnrecorded :=
  ⟨followed_excludes_deviation, departure_starts_deviation⟩

end GmpRules.Part211.S211_22
