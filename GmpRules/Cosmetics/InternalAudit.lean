import GmpRules.Core

/-!
# Cosmetics topic baseline: checking the system from inside (internal audit)

FDA has written no cosmetics GMP rule yet, so this is ProvenGMP's baseline (labels `expected` and
`practice`, D11). Parts 211 and 111 have no internal-audit section, so the rules here come from good
practice, with the drug periodic review (211.180(e)) and the drug investigation rules (211.192) as the
nearest ideas. There is no "quality control unit" in cosmetics law: the firm designates a **quality
function** in writing.

Two models:

* **An audit** counts as done only when its checklist is complete: the area is in the written audit
  programme, the auditor is trained in auditing, the auditor does not work in the audited area
  (independence, ProvenGMP baseline, adapted), a written report exists, and every finding in it is
  recorded as a finding item.
* **A finding item** follows one audit finding from the report to its close. It is part of the
  quality feedback loop: when it is raised it gets an owner and a due date; its follow-up is done by
  someone other than its owner; it closes only on a written decision by an independent member of the
  quality function (in the quality function `q`, and not the finding's owner, D8), made after its
  corrective action is done and the follow-up has verified it; and an item still open after its due
  date is escalated. The quality function and the number of days a finding has (`dueDays`) are the
  firm's own choices: every theorem holds for ANY values the firm picks.

A third checklist gates the sign-off of the management review: it is signed only when every audit
report and the status of every finding since the last review are in it.
-/

namespace GmpRules.Cosmetics.InternalAudit
open GmpRules

/-! ## cosmetics.internal-audit-2 and -3: an audit counts only when independent and reported -/

/-- One internal audit, as it stands. People are numbers. -/
structure Audit where
  inProgramme      : Bool        -- the audited area is in the written audit programme
  auditor          : Nat
  auditorTrained   : Bool        -- the auditor is trained in auditing, with the training on record
  areaStaff        : List Nat    -- the people who work in, or are responsible for, the audited area
  reportWritten    : Bool        -- a written report: scope, date, auditor, what was seen, findings
  findingsRecorded : Bool        -- every finding in the report is recorded as a finding item
  deriving Repr, DecidableEq

/-- The auditor does not audit their own work: not on the audited area's staff. -/
def Audit.independent (a : Audit) : Bool := !a.areaStaff.contains a.auditor

/-- Everything that must be true before an audit counts as done. -/
def Audit.complete (a : Audit) : Bool :=
  a.inProgramme && a.auditorTrained && a.independent && a.reportWritten && a.findingsRecorded

/-- Must not: no audit counts as done unless the area is in the programme, the auditor is trained
in auditing and independent of the area, the report is written, and every finding is recorded. -/
theorem audit_mustNot :
    NeverWithout (gatedStep Audit.complete) Gated.Done (Gated.Complete Audit.complete) :=
  gated_mustNot _

/-- Must: an audit by a trained, independent auditor, with its written report and recorded
findings, counts as done. -/
theorem audit_must :
    DoesWhenAllowed (gatedStep Audit.complete) () Gated.Done (Gated.Complete Audit.complete) :=
  gated_must _

/-- A firm that never completes an audit fails the must. -/
theorem audit_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Audit.complete) :=
  gated_doNothingFails _ ⟨true, 7, true, [1, 2], true, true⟩ rfl

/-- Someone who works in the area cannot audit it, however good the report. -/
example : Audit.complete ⟨true, 1, true, [1, 2], true, true⟩ = false := by decide

/-- An auditor not trained in auditing does not make the audit count, even from outside the area. -/
theorem untrained_auditor_does_not_count :
    Audit.complete ⟨true, 7, false, [1, 2], true, true⟩ = false := by
  decide

/-- An audit with no written report does not count. -/
example : Audit.complete ⟨true, 7, true, [1, 2], false, true⟩ = false := by decide

/-! ## The finding item: capture, follow-up, close, escalation -/

/-- One audit finding, from the report to its close. People and days are numbers. -/
structure Finding where
  raised     : Bool
  owner      : Option Nat    -- the person who owns the corrective action
  due        : Option Nat
  actionDone : Bool          -- the corrective action is done and recorded
  verified   : Bool          -- a follow-up has verified the action worked
  verifiedBy : Option Nat    -- who did the follow-up (never the owner)
  decidedBy  : Option Nat    -- who made the written close-out decision
  closed     : Bool
  escalated  : Bool          -- escalated to the head of the quality function and management
  today      : Nat
  deriving Repr, DecidableEq

inductive Event where
  | raise (owner : Nat)
  | recordAction
  | followUp (who : Nat) (effective : Bool)
  | decide (who : Nat) (written : Bool)   -- the written close-out decision
  | close
  | tick                                 -- one day passes; a late finding escalates
  deriving Repr, DecidableEq

/-- An independent decider for a finding: a member of the quality function who is not the finding's
owner (D8: no one closes their own work). -/
def independent (q : List Nat) (f : Finding) (who : Nat) : Bool :=
  q.contains who && !(f.owner == some who)

/-- Ready to close: raised and open, action done, verified by a follow-up, and a written close-out
decision by an independent member of the quality function on record. -/
def ReadyToClose (q : List Nat) (f : Finding) : Prop :=
  f.raised = true ∧ f.closed = false ∧ f.actionDone = true ∧ f.verified = true ∧
  f.decidedBy.any (independent q f) = true

instance (q : List Nat) (f : Finding) : Decidable (ReadyToClose q f) := by
  unfold ReadyToClose; infer_instance

/-- Late: raised, still open, and past its due date. -/
def lateAt (f : Finding) (t : Nat) : Bool :=
  match f.due with
  | some d => f.raised && !f.closed && decide (d < t)
  | none   => false

/-- The reference firm: one way of handling audit findings that obeys every rule of this topic.
`q` is the firm's quality function. -/
def step (q : List Nat) (dueDays : Nat) (f : Finding) : Event → Finding
  | .raise o =>
      if f.raised then f else { f with raised := true, owner := some o, due := some (f.today + dueDays) }
  | .recordAction => if f.raised && !f.closed then { f with actionDone := true } else f
  | .followUp who eff =>
      if f.raised && !f.closed && f.actionDone && eff && !(f.owner == some who) then
        { f with verified := true, verifiedBy := some who }
      else f
  | .decide who w =>
      if f.raised && !f.closed && f.actionDone && f.verified && w && independent q f who then
        { f with decidedBy := some who }
      else f
  | .close => if ReadyToClose q f then { f with closed := true } else f
  | .tick =>
      { f with today := f.today + 1, escalated := f.escalated || lateAt f (f.today + 1) }

/-- No finding yet. -/
def fresh : Finding :=
  { raised := false, owner := none, due := none, actionDone := false, verified := false,
    verifiedBy := none, decidedBy := none, closed := false, escalated := false, today := 0 }

/-! ## cosmetics.internal-audit-4: every finding has an owner and a due date -/

/-- A finding that is raised but has no owner or no due date: in limbo. -/
def Limbo (f : Finding) : Prop := f.raised = true ∧ (f.owner = none ∨ f.due = none)

def Assigned (f : Finding) : Prop := f.raised = true ∧ f.owner.isSome = true ∧ f.due.isSome = true

/-- Must not: no finding is ever raised without an owner and a due date, for any number of days and
any quality function. -/
theorem capture_mustNot (q : List Nat) (dueDays : Nat) : NeverBecomes (step q dueDays) Limbo := by
  intro f e good bad
  unfold Limbo at good bad
  cases e with
  | raise o => simp only [step] at bad; split at bad <;> simp_all
  | recordAction => simp only [step] at bad; split at bad <;> simp_all
  | followUp who eff => simp only [step] at bad; split at bad <;> simp_all
  | decide who w => simp only [step] at bad; split at bad <;> simp_all
  | close => simp only [step] at bad; split at bad <;> simp_all
  | tick => simp_all [step]

/-- Must: raising a finding gives it an owner and a due date. -/
theorem capture_must (q : List Nat) (dueDays o : Nat) :
    DoesWhenAllowed (step q dueDays) (.raise o) Assigned (fun f => f.raised = false) := by
  intro f h _
  simp [step, h, Assigned]

/-- A firm that never records a finding fails the must. -/
theorem capture_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.raise 1) Assigned (fun f => f.raised = false) :=
  doNothing_fails_must _ _ _ fresh rfl (by simp [Assigned, fresh])

/-! ## cosmetics.internal-audit-5: closed by an independent member, in writing, after a verified
action -/

def Closed (f : Finding) : Prop := f.closed = true

/-- Must not: no finding is closed unless its corrective action is done, a follow-up verified it,
and an independent member of the quality function recorded the written close-out decision. -/
theorem close_mustNot (q : List Nat) (dueDays : Nat) :
    NeverWithout (step q dueDays) Closed (ReadyToClose q) := by
  intro f e notC nowC
  unfold Closed at notC nowC
  cases e <;> simp only [step] at nowC <;> (try split at nowC) <;> simp_all

/-- Must: a finding with everything `ReadyToClose` lists can be closed. -/
theorem close_must (q : List Nat) (dueDays : Nat) :
    DoesWhenAllowed (step q dueDays) .close Closed (ReadyToClose q) := by
  intro f h _
  simp [step, h, Closed]

/-- A finding ready to close: owned by person 4, verified by person 9, decided by person 2 of the
quality function. -/
def readyFinding : Finding :=
  { fresh with raised := true, owner := some 4, due := some 30, actionDone := true, verified := true,
               verifiedBy := some 9, decidedBy := some 2 }

/-- A firm that never closes a finding fails the must: findings pile up open forever. -/
theorem close_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .close Closed (ReadyToClose [2]) :=
  doNothing_fails_must _ _ _ readyFinding (by decide) (by simp [Closed, readyFinding, fresh])

def Decided (f : Finding) : Prop := f.decidedBy.isSome = true

/-- Must: once the action is done and verified, an independent member of the quality function can
record the written close-out decision. -/
theorem decide_must (q : List Nat) (dueDays who : Nat) :
    DoesWhenAllowed (step q dueDays) (.decide who true) Decided
      (fun f => f.raised = true ∧ f.closed = false ∧ f.actionDone = true ∧ f.verified = true ∧
        independent q f who = true) := by
  intro f h _
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp [step, h1, h2, h3, h4, h5, Decided]

theorem decide_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.decide 2 true) Decided
      (fun f => f.raised = true ∧ f.closed = false ∧ f.actionDone = true ∧ f.verified = true ∧
        independent [2] f 2 = true) :=
  doNothing_fails_must _ _ _ { readyFinding with decidedBy := none } (by decide)
    (by simp [Decided, readyFinding, fresh])

/-- The finding's owner cannot record its close-out decision, even as a member of the quality
function (D8). -/
theorem owner_cannot_close (q : List Nat) (dueDays : Nat) (f : Finding) (o : Nat) (w : Bool)
    (h : f.owner = some o) : step q dueDays f (.decide o w) = f := by
  simp [step, independent, h]

/-- The finding's owner cannot do the follow-up that verifies their own action. -/
theorem owner_cannot_verify (q : List Nat) (dueDays : Nat) (f : Finding) (o : Nat) (eff : Bool)
    (h : f.owner = some o) : step q dueDays f (.followUp o eff) = f := by
  simp [step, h]

/-- A close-out decision by someone outside the quality function is ignored. -/
theorem outsider_decision_ignored (q : List Nat) (dueDays : Nat) (f : Finding) (who : Nat) (w : Bool)
    (h : q.contains who = false) : step q dueDays f (.decide who w) = f := by
  have h' : who ∉ q := by simpa using h
  simp [step, independent, h']

/-- A close-out decision that is not written closes nothing. -/
theorem unwritten_decision_ignored (q : List Nat) (dueDays : Nat) (f : Finding) (who : Nat) :
    step q dueDays f (.decide who false) = f := by
  simp [step]

/-- End to end: owner 4 does the action, person 9 verifies it, person 2 of the quality function
decides in writing, and the finding closes. -/
example : (run (step [2] 30) fresh
    [.raise 4, .recordAction, .followUp 9 true, .decide 2 true, .close]).closed = true := by
  decide

/-- The owner verifies and closes their own finding, even as a member of the quality function:
refused. -/
example : (run (step [2, 4] 30) fresh
    [.raise 4, .recordAction, .followUp 4 true, .decide 4 true, .close]).closed = false := by
  decide

/-- An action that the follow-up found not to work leaves the finding open. -/
example : (run (step [2] 30) fresh
    [.raise 4, .recordAction, .followUp 9 false, .decide 2 true, .close]).closed = false := by
  decide

/-! ## cosmetics.internal-audit-6: a late finding is escalated, for any due date -/

/-- A finding past its due date, still open, and not escalated. -/
def LateUnescalated (f : Finding) : Prop := lateAt f f.today = true ∧ f.escalated = false

/-- Must not: no open finding is ever past its due date without being escalated. -/
theorem escalate_mustNot (q : List Nat) (dueDays : Nat) :
    NeverBecomes (step q dueDays) LateUnescalated := by
  intro f e good bad
  unfold LateUnescalated at good bad
  cases e with
  | raise o =>
      simp only [step] at bad
      split at bad
      · simp_all
      · simp [lateAt] at bad; omega
  | recordAction =>
      simp only [step] at bad
      split at bad
      · exact good bad
      · exact good bad
  | followUp who eff =>
      simp only [step] at bad
      split at bad
      · exact good bad
      · exact good bad
  | decide who w =>
      simp only [step] at bad
      split at bad
      · exact good bad
      · exact good bad
  | close =>
      simp only [step] at bad
      split at bad
      · have h := bad.1
        cases hd : f.due with
        | none => simp [lateAt, hd] at h
        | some d => simp [lateAt, hd] at h
      · exact good bad
  | tick =>
      have h1 : lateAt f (f.today + 1) = true := bad.1
      have h2 : (f.escalated || lateAt f (f.today + 1)) = false := bad.2
      simp [h1] at h2

def Escalated (f : Finding) : Prop := f.escalated = true

/-- Must: when a day passes and an open finding is then past due, it is escalated. -/
theorem escalate_must (q : List Nat) (dueDays : Nat) :
    DoesWhenAllowed (step q dueDays) .tick Escalated (fun f => lateAt f (f.today + 1) = true) := by
  intro f h _
  simp [step, h, Escalated]

theorem escalate_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .tick Escalated
      (fun f => lateAt f (f.today + 1) = true) :=
  doNothing_fails_must _ _ _ { fresh with raised := true, owner := some 4, due := some 0 }
    (by decide) (by simp [Escalated, fresh])

/-- A finding given 2 days and left alone is escalated on day 3. -/
example : (run (step [2] 2) fresh [.raise 4, .tick, .tick, .tick]).escalated = true := by decide

/-- One firm obeys the finding rules together, whatever its quality function and due date. -/
theorem findings_consistent (q : List Nat) (dueDays : Nat) :
    NeverBecomes (step q dueDays) Limbo ∧
    NeverWithout (step q dueDays) Closed (ReadyToClose q) ∧
    NeverBecomes (step q dueDays) LateUnescalated :=
  ⟨capture_mustNot q dueDays, close_mustNot q dueDays, escalate_mustNot q dueDays⟩

/-! ## cosmetics.internal-audit-7: the management review sees every audit and finding -/

/-- What must be in the management review before it is signed off. -/
structure ManagementReview where
  everyReportSinceLast   : Bool   -- every audit report issued since the last review
  everyFindingStatus     : Bool   -- every finding raised since then, or still open, with its status
  lateFindingsNamed      : Bool   -- every escalated finding, by name
  actionsDecided         : Bool   -- the decisions taken, with owners and dates
  deriving Repr, DecidableEq

def ManagementReview.complete (m : ManagementReview) : Bool :=
  m.everyReportSinceLast && m.everyFindingStatus && m.lateFindingsNamed && m.actionsDecided

theorem review_mustNot :
    NeverWithout (gatedStep ManagementReview.complete) Gated.Done
      (Gated.Complete ManagementReview.complete) :=
  gated_mustNot _

theorem review_must :
    DoesWhenAllowed (gatedStep ManagementReview.complete) () Gated.Done
      (Gated.Complete ManagementReview.complete) :=
  gated_must _

theorem review_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ManagementReview.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

end GmpRules.Cosmetics.InternalAudit
