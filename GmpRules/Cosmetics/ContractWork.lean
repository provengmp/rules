import GmpRules.Core

/-!
# Cosmetics topic baseline: work done by contract manufacturers and outside labs

FDA has written no cosmetics GMP rule yet, so this is ProvenGMP's baseline (labels `expected` and
`practice`, D11). It carries over the strict readings of the drug and supplement rules on contract work
(211.22(a), 211.34, 211.56(d), 111.310) in cosmetics words.

Two parties: the **contract giver** (the firm whose product it is) and the **contract acceptor** (the
contract manufacturer, packer, warehouse or laboratory doing the work). There is no "quality control
unit" in cosmetics law: the giver designates its own **quality function** (`q`, a list of people), and
the people who made or supervised the batch at the acceptor are `makers`.

The baseline proved here:

* no contract work starts before a written agreement, signed by both, covers every item below;
* work goes only to an acceptor whose approval by the giver is current;
* a contract-made batch is released only by an independent member of the giver's own quality function;
  the acceptor's own release does not count (211.22(a), and the ProvenGMP baseline, adapted);
* every deviation, failing result or change at the acceptor that touches the giver's product is
  captured in the giver's own records, with an owner, the moment it is reported (the feedback loop);
* a change by the acceptor takes effect only after the giver's quality function approves it in writing;
* work is subcontracted only with the giver's written consent;
* an outside laboratory's result is used only under the conditions of the ProvenGMP baseline, adapted.

Most rules are checklist gates (`Gated` in `Core.lean`): the step happens only when every item on its
list is true, so the proof is only as good as the list. Each list names every item the requirement's
plain English names.
-/

namespace GmpRules.Cosmetics.ContractWork
open GmpRules

/-! ## cosmetics.contract-work-1: a written agreement before any contract work starts -/

/-- The written agreement between the contract giver and the contract acceptor. -/
structure Agreement where
  written                  : Bool  -- the agreement is in writing
  signedByBoth             : Bool  -- signed by the giver and the acceptor
  responsibilitiesAssigned : Bool  -- says which party does each step of the work
  giverReleases            : Bool  -- says the giver's quality function releases the product
  changesNotified          : Bool  -- the acceptor tells the giver of any change before making it
  deviationsNotified       : Bool  -- the acceptor reports every deviation and failing result at once
  noSubcontracting         : Bool  -- no part of the work goes to a third party without written consent
  auditAndRecordsAccess    : Bool  -- the giver may audit the acceptor and see every record of the work
  deriving Repr, DecidableEq

def Agreement.complete (a : Agreement) : Bool :=
  a.written && a.signedByBoth && a.responsibilitiesAssigned && a.giverReleases &&
  a.changesNotified && a.deviationsNotified && a.noSubcontracting && a.auditAndRecordsAccess

/-- Must not: no contract work starts without a complete, signed written agreement. -/
theorem agreement_mustNot :
    NeverWithout (gatedStep Agreement.complete) Gated.Done (Gated.Complete Agreement.complete) :=
  gated_mustNot _

/-- Must: with a complete, signed agreement, the work can start. -/
theorem agreement_must :
    DoesWhenAllowed (gatedStep Agreement.complete) () Gated.Done (Gated.Complete Agreement.complete) :=
  gated_must _

/-- A giver that never starts any contract work fails the must. -/
theorem agreement_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Agreement.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true, true⟩ rfl

/-- An agreement that is silent on who releases the product does not let work start. -/
example : Agreement.complete ⟨true, true, true, false, true, true, true, true⟩ = false := by decide

/-! ## cosmetics.contract-work-3: work goes only to an acceptor whose approval is current -/

/-- The giver's record of one acceptor, at the moment work would be placed. Days are numbers. -/
structure AcceptorStatus where
  assessed         : Bool  -- the giver assessed the acceptor's competence for this work
  qualityApproved  : Bool  -- the giver's quality function approved it in writing
  recordOnFile     : Bool  -- name, address, the work it is approved for, and the basis of approval
  scopeCovers      : Bool  -- the work being placed is within the scope it was approved for
  today            : Nat
  reassessDue      : Nat   -- the date the next assessment falls due
  deriving Repr, DecidableEq

def AcceptorStatus.current (a : AcceptorStatus) : Bool :=
  a.assessed && a.qualityApproved && a.recordOnFile && a.scopeCovers && decide (a.today ≤ a.reassessDue)

theorem acceptor_mustNot :
    NeverWithout (gatedStep AcceptorStatus.current) Gated.Done (Gated.Complete AcceptorStatus.current) :=
  gated_mustNot _

theorem acceptor_must :
    DoesWhenAllowed (gatedStep AcceptorStatus.current) () Gated.Done (Gated.Complete AcceptorStatus.current) :=
  gated_must _

theorem acceptor_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AcceptorStatus.current) :=
  gated_doNothingFails _ ⟨true, true, true, true, 10, 30⟩ rfl

/-- An approval past its reassessment date places no work, whatever the firm's interval. -/
theorem overdue_acceptor_gets_no_work (a : AcceptorStatus) (h : a.reassessDue < a.today) :
    AcceptorStatus.current a = false := by
  have : decide (a.today ≤ a.reassessDue) = false := by
    simp only [decide_eq_false_iff_not, Nat.not_le]; exact h
  unfold AcceptorStatus.current
  rw [this]
  simp

/-! ## cosmetics.contract-work-4: the giver's own quality function releases contract-made product -/

inductive Status where
  | quarantine
  | released
  | rejected
  deriving Repr, DecidableEq

/-- One contract-made batch, as the giver sees it. -/
structure Batch where
  status           : Status
  specMet          : Bool          -- results meet the giver's finished-product specification
  recordReviewed   : Bool          -- the giver's quality function reviewed the acceptor's batch record
  openIssues       : Nat           -- deviations, failing results, complaints on it still open
  acceptorReleased : Bool          -- the acceptor's own release (kept on file; it decides nothing)
  decidedBy        : Option Nat
  deriving Repr, DecidableEq

inductive Event where
  | result (pass : Bool)
  | acceptorRelease
  | reviewRecord (who : Nat)
  | release (who : Nat)
  | reject (who : Nat)
  deriving Repr, DecidableEq

/-- An independent decider: a member of the giver's quality function who did not make or supervise
the batch. -/
def independent (q makers : List Nat) (who : Nat) : Bool := q.contains who && !makers.contains who

def Ready (b : Batch) : Prop :=
  b.status = .quarantine ∧ b.specMet = true ∧ b.recordReviewed = true ∧ b.openIssues = 0

instance (b : Batch) : Decidable (Ready b) := by unfold Ready; infer_instance

/-- The reference giver: one way of handling contract-made batches that obeys every rule here. -/
def step (q makers : List Nat) (b : Batch) : Event → Batch
  | .result pass =>
      { b with specMet := pass, openIssues := if pass then b.openIssues else b.openIssues + 1 }
  | .acceptorRelease => { b with acceptorReleased := true }
  | .reviewRecord who =>
      if independent q makers who = true then { b with recordReviewed := true } else b
  | .release who =>
      if independent q makers who = true ∧ Ready b
      then { b with status := .released, decidedBy := some who } else b
  | .reject who =>
      if independent q makers who = true ∧ b.status = .quarantine
      then { b with status := .rejected, decidedBy := some who } else b

def fresh : Batch :=
  { status := .quarantine, specMet := false, recordReviewed := false, openIssues := 0,
    acceptorReleased := false, decidedBy := none }

def Released (b : Batch) : Prop := b.status = .released

/-- Must not: no contract-made batch is released unless it was ready (specification met, record
reviewed by the giver, nothing open). -/
theorem release_mustNot (q makers : List Nat) : NeverWithout (step q makers) Released Ready := by
  intro b e notR nowR
  unfold Released at notR nowR
  cases e
  case release who =>
      simp only [step] at nowR
      split at nowR
      · next h => exact h.2
      · exact absurd nowR notR
  all_goals (simp only [step] at nowR; (try split at nowR) <;> simp_all)

/-- Must: an independent member of the giver's quality function releases a ready batch. -/
theorem release_must (q makers : List Nat) (who : Nat) :
    DoesWhenAllowed (step q makers) (.release who) Released
      (fun b => Ready b ∧ independent q makers who = true) := by
  intro b h _
  simp [step, h.1, h.2, Released]

/-- A giver that never releases anything fails the must. -/
theorem release_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.release 2) Released
      (fun b => Ready b ∧ independent [2] [1] 2 = true) :=
  doNothing_fails_must _ _ _ { fresh with specMet := true, recordReviewed := true }
    (by decide) (by simp [Released, fresh])

/-- The acceptor's own release changes nothing about the batch's status. -/
theorem acceptor_release_decides_nothing (q makers : List Nat) (b : Batch) :
    (step q makers b .acceptorRelease).status = b.status := by
  simp [step]

/-- The decision on record was made by an independent member of the giver's quality function. -/
def decidedOk (q makers : List Nat) (b : Batch) : Bool :=
  match b.decidedBy with
  | none => true
  | some w => independent q makers w

/-- No release or rejection is ever made by someone outside the giver's quality function, or by
someone who made or supervised the batch (D8, adapted). -/
theorem independence_mustNot (q makers : List Nat) :
    NeverBecomes (step q makers) (fun b => decidedOk q makers b = false) := by
  intro b e good bad
  cases e <;> simp only [step] at bad <;> (try split at bad) <;> simp_all [decidedOk]

/-- The acceptor releases, but the giver has not reviewed the record: the batch stays in quarantine. -/
example : (run (step [2] [1]) fresh [.result true, .acceptorRelease, .release 2]).status = .quarantine := by
  decide

/-- The acceptor's own staff member (also listed in the giver's quality function) cannot release it. -/
example : (run (step [1, 2] [1]) fresh [.result true, .reviewRecord 2, .release 1]).status = .quarantine := by
  decide

/-! ## cosmetics.contract-work-5: what the acceptor reports is captured, with an owner -/

/-- The giver's intake of issues reported by the acceptor. -/
structure Intake where
  reported : Nat  -- deviations, failing results and changes the acceptor reported on the giver's product
  captured : Nat  -- of those, recorded in the giver's own investigation system
  owned    : Nat  -- of those, given an owner and a due date
  deriving Repr, DecidableEq

inductive IntakeEvent where
  | report   -- the acceptor reports an issue; the giver records it and names an owner in the same act
  deriving Repr, DecidableEq

def intakeStep (s : Intake) : IntakeEvent → Intake
  | .report => { reported := s.reported + 1, captured := s.captured + 1, owned := s.owned + 1 }

/-- An issue reported but not captured, or captured without an owner. -/
def Lost (s : Intake) : Prop := s.captured < s.reported ∨ s.owned < s.captured

/-- Must not: no reported issue is ever left uncaptured or without an owner. -/
theorem intake_mustNot : NeverBecomes intakeStep Lost := by
  intro s e good bad
  cases e
  simp only [intakeStep, Lost, not_or, Nat.not_lt] at good bad
  omega

def Owned (s : Intake) : Prop := s.owned ≥ 1

/-- Must: a report opens a record with an owner. -/
theorem intake_must : DoesWhenAllowed intakeStep .report Owned (fun s => s.owned = 0) := by
  intro s _ _
  show s.owned + 1 ≥ 1
  omega

/-- A giver that records nothing fails the must. -/
theorem intake_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := IntakeEvent)) .report Owned (fun s => s.owned = 0) :=
  doNothing_fails_must _ _ _ ⟨0, 0, 0⟩ rfl (by simp [Owned])

/-! ## cosmetics.contract-work-6: an acceptor's change takes effect only with the giver's written approval -/

structure ChangeRequest where
  notifiedInWriting : Bool  -- the acceptor described the change to the giver in writing, before making it
  giverAssessed     : Bool  -- the giver assessed its effect on the product
  qualityApproved   : Bool  -- the giver's quality function approved it in writing
  deriving Repr, DecidableEq

def ChangeRequest.complete (c : ChangeRequest) : Bool :=
  c.notifiedInWriting && c.giverAssessed && c.qualityApproved

theorem change_mustNot :
    NeverWithout (gatedStep ChangeRequest.complete) Gated.Done (Gated.Complete ChangeRequest.complete) :=
  gated_mustNot _

theorem change_must :
    DoesWhenAllowed (gatedStep ChangeRequest.complete) () Gated.Done (Gated.Complete ChangeRequest.complete) :=
  gated_must _

theorem change_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ChangeRequest.complete) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-! ## cosmetics.contract-work-7: subcontracting only with written consent -/

structure Subcontract where
  writtenConsent   : Bool  -- the giver consented in writing to this subcontractor for this work
  subApproved      : Bool  -- the subcontractor was assessed and approved like any acceptor
  termsFlowDown    : Bool  -- the subcontractor is bound by the same agreement terms
  deriving Repr, DecidableEq

def Subcontract.complete (s : Subcontract) : Bool :=
  s.writtenConsent && s.subApproved && s.termsFlowDown

theorem subcontract_mustNot :
    NeverWithout (gatedStep Subcontract.complete) Gated.Done (Gated.Complete Subcontract.complete) :=
  gated_mustNot _

theorem subcontract_must :
    DoesWhenAllowed (gatedStep Subcontract.complete) () Gated.Done (Gated.Complete Subcontract.complete) :=
  gated_must _

theorem subcontract_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Subcontract.complete) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-! ## cosmetics.contract-work-8: an outside laboratory's result is used only under D7's conditions -/

structure LabResult where
  labApproved       : Bool  -- the laboratory is on the giver's approved list for this test
  agreementInForce  : Bool  -- a signed agreement with the laboratory is in force
  rawDataAccess     : Bool  -- the giver's quality function can see the raw data and records
  giverMethod       : Bool  -- the test used the method the giver's specification names
  deriving Repr, DecidableEq

def LabResult.usable (r : LabResult) : Bool :=
  r.labApproved && r.agreementInForce && r.rawDataAccess && r.giverMethod

theorem labResult_mustNot :
    NeverWithout (gatedStep LabResult.usable) Gated.Done (Gated.Complete LabResult.usable) :=
  gated_mustNot _

theorem labResult_must :
    DoesWhenAllowed (gatedStep LabResult.usable) () Gated.Done (Gated.Complete LabResult.usable) :=
  gated_must _

theorem labResult_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LabResult.usable) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- A certificate alone, with no access to the raw data, decides nothing. -/
example : LabResult.usable ⟨true, true, false, true⟩ = false := by decide

/-! ## cosmetics.contract-work-9: contractors on the giver's site work under the giver's procedures -/

structure OnSiteContractor where
  trainedOnProcedures : Bool  -- trained in the hygiene, sanitation and area procedures that apply
  authorized          : Bool  -- authorized for the area and the task by the area's responsible person
  deriving Repr, DecidableEq

def OnSiteContractor.ready (c : OnSiteContractor) : Bool := c.trainedOnProcedures && c.authorized

theorem onsite_mustNot :
    NeverWithout (gatedStep OnSiteContractor.ready) Gated.Done (Gated.Complete OnSiteContractor.ready) :=
  gated_mustNot _

theorem onsite_must :
    DoesWhenAllowed (gatedStep OnSiteContractor.ready) () Gated.Done (Gated.Complete OnSiteContractor.ready) :=
  gated_must _

theorem onsite_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete OnSiteContractor.ready) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-- Everything at once: the release model obeys both of its must-nots, and intake loses nothing. -/
theorem contract_topic_consistent (q makers : List Nat) :
    NeverWithout (step q makers) Released Ready ∧
    NeverBecomes (step q makers) (fun b => decidedOk q makers b = false) ∧
    NeverBecomes intakeStep Lost :=
  ⟨release_mustNot q makers, independence_mustNot q makers, intake_mustNot⟩

end GmpRules.Cosmetics.ContractWork
