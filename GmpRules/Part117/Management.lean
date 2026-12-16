import GmpRules.Core
import GmpRules.Part117.SubpartC

/-!
# 21 CFR 117.140 to 117.160: monitoring, corrective actions, verification, and validation

The "preventive control management components" of Part 117, Subpart C. Each hard rule is a checklist
gate (`Gated` in `Core.lean`).

* **117.145** written monitoring procedures with a frequency; every monitoring result is recorded,
  except that refrigerated storage may use exception records (117.145(c)(2)(i)).
* **117.150** written corrective action procedures with four steps; affected food stays out of
  commerce until it is evaluated and shown safe; an unanticipated problem gets the same four steps;
  every corrective action is recorded.
* **117.155** verification has five activities, each done or excused in writing, and every activity
  is recorded.
* **117.160** every preventive control is validated by a PCQI on scientific evidence, before use or
  inside the window the regulation allows, and again after a change that could affect it (inside
  the same window, `inWindow`, which 117.170 uses too).

117.150 is the food plant's part of the quality feedback loop (capture, investigate, decide, hold).
The checklists here hold Part 117's own content (the named cases, the four steps, the hold). The
loop itself (owner and due date, the food decider's written decision, escalation, review) runs on the
shared model `Part211/FeedbackLoop.lean` with the food decider, in `Part117/QualityLoop.lean`
(ProvenGMP baseline).
-/

namespace GmpRules.Part117.Management
open GmpRules
open GmpRules.Part117.SubpartC (Part Part.ok)

/-! ## 117.145(a): written monitoring procedures, with their frequency -/

structure MonitoringProcedure where
  written         : Bool
  frequencyStated : Bool  -- how often the monitoring is done
  implemented     : Bool  -- it is being carried out
  deriving Repr, DecidableEq

def MonitoringProcedure.ok (m : MonitoringProcedure) : Bool :=
  m.written && m.frequencyStated && m.implemented

/-- Must not: no preventive control that is subject to monitoring is relied on without a written,
implemented monitoring procedure that states its frequency. -/
theorem r117_145_a_mustNot :
    NeverWithout (gatedStep MonitoringProcedure.ok) Gated.Done (Gated.Complete MonitoringProcedure.ok) :=
  gated_mustNot MonitoringProcedure.ok

theorem r117_145_a_must :
    DoesWhenAllowed (gatedStep MonitoringProcedure.ok) () Gated.Done
      (Gated.Complete MonitoringProcedure.ok) :=
  gated_must MonitoringProcedure.ok

theorem r117_145_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete MonitoringProcedure.ok) :=
  gated_doNothingFails MonitoringProcedure.ok ⟨true, true, true⟩ rfl

/-- "Check the cooler regularly" with no frequency is not a monitoring procedure. -/
example : MonitoringProcedure.ok ⟨true, false, true⟩ = false := by decide

/-! ## 117.145(c)(1): monitoring is documented -/

/-- One monitoring check, about to be counted as done. The baseline is an affirmative record of every
check. The regulation's own second route for refrigerated storage (117.145(c)(2)(i)) stays in the rule
(ProvenGMP baseline): where food that needs time and temperature control for safety is held under
refrigeration, and the facility keeps exception records (a system that records every loss of
temperature control), a check that found the temperature in control counts as done without an entry
of its own. A check that found a loss of control is always recorded, dated and signed.
117.145(c)(2)(ii) adds that exception records may be adequate for other monitoring; that route is the
regulation's own too, so it is part of the rule (ProvenGMP baseline), on the strict reading (D0) that
the food safety plan, prepared or overseen by the preventive controls qualified individual, shows in
writing why exception records are adequate for that monitoring. -/
structure MonitoringRecord where
  recorded        : Bool  -- the result is written in a record
  dated           : Bool  -- with the date and time (117.305)
  signed          : Bool  -- and the signature or initials of the person who did it (117.305)
  refrigExceptions : Bool -- refrigerated storage of time/temperature-control food, under exception records
  inControl       : Bool  -- the check found the control working (no loss of control)
  otherExceptionsAdequate : Bool := false -- other monitoring, exception records shown adequate in writing
  deriving Repr, DecidableEq

def MonitoringRecord.ok (m : MonitoringRecord) : Bool :=
  (m.recorded && m.dated && m.signed) ||
    ((m.refrigExceptions || m.otherExceptionsAdequate) && m.inControl)

theorem r117_145_c1_mustNot :
    NeverWithout (gatedStep MonitoringRecord.ok) Gated.Done (Gated.Complete MonitoringRecord.ok) :=
  gated_mustNot MonitoringRecord.ok

theorem r117_145_c1_must :
    DoesWhenAllowed (gatedStep MonitoringRecord.ok) () Gated.Done (Gated.Complete MonitoringRecord.ok) :=
  gated_must MonitoringRecord.ok

theorem r117_145_c1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete MonitoringRecord.ok) :=
  gated_doNothingFails MonitoringRecord.ok ⟨true, true, true, false, false, false⟩ rfl

/-- Refrigerated storage under exception records: a check that found the temperature in control
counts as done with no entry of its own (117.145(c)(2)(i)). -/
theorem refrigeration_exception_route_counts (r d s o : Bool) :
    MonitoringRecord.ok ⟨r, d, s, true, true, o⟩ = true := by
  simp [MonitoringRecord.ok]

/-- Under exception records, a loss of temperature control that was not recorded does not count. -/
example : MonitoringRecord.ok ⟨false, false, false, true, false, false⟩ = false := by decide

/-- Other monitoring whose exception records the food safety plan shows in writing to be adequate
(117.145(c)(2)(ii)): an in-control check counts with no entry of its own, with no change control
(D14); a loss of control that was not recorded still never counts. -/
theorem other_exception_route_counts (r d s : Bool) :
    MonitoringRecord.ok ⟨r, d, s, false, true, true⟩ = true ∧
    MonitoringRecord.ok ⟨false, false, false, false, false, true⟩ = false := by
  simp [MonitoringRecord.ok]

/-- Without either exception route, an unrecorded check never counts, even one that found the
control working. -/
theorem no_exception_route_elsewhere (i : Bool) :
    MonitoringRecord.ok ⟨false, false, false, false, i, false⟩ = false := by
  simp [MonitoringRecord.ok]

/-! ## 117.150(a)(1): written corrective action procedures -/

/-- The facility's corrective action procedures for a preventive control. The two named cases (a
pathogen found by product testing of a ready-to-eat food, and an environmental pathogen found by
environmental monitoring) are covered, or recorded as not applying with a written reason. -/
structure CAProcedures where
  written          : Bool
  implemented      : Bool
  productTestCase  : Part  -- (a)(1)(i)
  envMonitorCase   : Part  -- (a)(1)(ii)
  deriving Repr, DecidableEq

def CAProcedures.ok (c : CAProcedures) : Bool :=
  c.written && c.implemented && c.productTestCase.ok && c.envMonitorCase.ok

theorem r117_150_a1_mustNot :
    NeverWithout (gatedStep CAProcedures.ok) Gated.Done (Gated.Complete CAProcedures.ok) :=
  gated_mustNot CAProcedures.ok

theorem r117_150_a1_must :
    DoesWhenAllowed (gatedStep CAProcedures.ok) () Gated.Done (Gated.Complete CAProcedures.ok) :=
  gated_must CAProcedures.ok

theorem r117_150_a1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CAProcedures.ok) :=
  gated_doNothingFails CAProcedures.ok ⟨true, true, .included, .included⟩ rfl

/-! ## 117.150(a)(2): what the procedures make sure of -/

/-- The four things every corrective action procedure describes steps for. -/
structure CASteps where
  identifyAndCorrect : Bool  -- (i)
  reduceRecurrence   : Bool  -- (ii) when necessary; the strict reading always asks the question
  evaluateFood       : Bool  -- (iii) all affected food is evaluated for safety
  keepOutOfCommerce  : Bool  -- (iv) affected food not shown safe stays out of commerce
  deriving Repr, DecidableEq

def CASteps.ok (c : CASteps) : Bool :=
  c.identifyAndCorrect && c.reduceRecurrence && c.evaluateFood && c.keepOutOfCommerce

theorem r117_150_a2_mustNot :
    NeverWithout (gatedStep CASteps.ok) Gated.Done (Gated.Complete CASteps.ok) :=
  gated_mustNot CASteps.ok

theorem r117_150_a2_must :
    DoesWhenAllowed (gatedStep CASteps.ok) () Gated.Done (Gated.Complete CASteps.ok) :=
  gated_must CASteps.ok

theorem r117_150_a2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CASteps.ok) :=
  gated_doNothingFails CASteps.ok ⟨true, true, true, true⟩ rfl

/-- Affected food after a preventive control failed, about to enter commerce. -/
structure AffectedFood where
  evaluated    : Bool  -- evaluated for safety
  shownSafe    : Bool  -- the evaluation shows it is not adulterated (402) or misbranded (403(w))
  deriving Repr, DecidableEq

def AffectedFood.ok (a : AffectedFood) : Bool := a.evaluated && a.shownSafe

/-- Must not: no food affected by a preventive control failure enters commerce unless it was
evaluated and the evaluation shows it is not adulterated or misbranded. -/
theorem r117_150_hold_mustNot :
    NeverWithout (gatedStep AffectedFood.ok) Gated.Done (Gated.Complete AffectedFood.ok) :=
  gated_mustNot AffectedFood.ok

theorem r117_150_hold_must :
    DoesWhenAllowed (gatedStep AffectedFood.ok) () Gated.Done (Gated.Complete AffectedFood.ok) :=
  gated_must AffectedFood.ok

theorem r117_150_hold_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AffectedFood.ok) :=
  gated_doNothingFails AffectedFood.ok ⟨true, true⟩ rfl

/-- Food from an under-cooked run that nobody evaluated never ships, even if it looks fine. -/
example : AffectedFood.ok ⟨false, true⟩ = false := by decide

/-! ## 117.150(b)(2): an unanticipated food safety problem -/

/-- The record of a problem with no corrective action procedure, an ineffective control or plan, or
a records review that found gaps. It closes only when all of this is done. -/
structure Unanticipated where
  identifiedAndCorrected : Bool
  recurrenceReduced      : Bool
  foodEvaluated          : Bool
  foodHeldAsNecessary    : Bool  -- affected food kept out of commerce unless shown safe
  reanalysisDecided      : Bool  -- a written decision whether reanalysis (117.170) is needed, and it is done if so
  deriving Repr, DecidableEq

def Unanticipated.ok (u : Unanticipated) : Bool :=
  u.identifiedAndCorrected && u.recurrenceReduced && u.foodEvaluated && u.foodHeldAsNecessary &&
  u.reanalysisDecided

theorem r117_150_b2_mustNot :
    NeverWithout (gatedStep Unanticipated.ok) Gated.Done (Gated.Complete Unanticipated.ok) :=
  gated_mustNot Unanticipated.ok

theorem r117_150_b2_must :
    DoesWhenAllowed (gatedStep Unanticipated.ok) () Gated.Done (Gated.Complete Unanticipated.ok) :=
  gated_must Unanticipated.ok

theorem r117_150_b2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Unanticipated.ok) :=
  gated_doNothingFails Unanticipated.ok ⟨true, true, true, true, true⟩ rfl

/-! ## 117.150(d): corrective actions are documented -/

structure CARecord where
  documented : Bool
  deriving Repr, DecidableEq

def CARecord.ok (c : CARecord) : Bool := c.documented

/-- Must not: no corrective action (or correction) is ever counted as taken unless it is documented. -/
theorem r117_150_d_mustNot :
    NeverWithout (gatedStep CARecord.ok) Gated.Done (Gated.Complete CARecord.ok) :=
  gated_mustNot CARecord.ok

theorem r117_150_d_must :
    DoesWhenAllowed (gatedStep CARecord.ok) () Gated.Done (Gated.Complete CARecord.ok) :=
  gated_must CARecord.ok

theorem r117_150_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CARecord.ok) :=
  gated_doNothingFails CARecord.ok ⟨true⟩ rfl

/-! ## 117.155(a): the five verification activities -/

/-- Verification for one preventive control: each activity is included, or recorded as not
required with a written reason (for example 117.160(c) for validation). -/
structure Verification where
  validation             : Part  -- (1) 117.160
  monitoringVerified     : Part  -- (2) monitoring is being done as required
  correctiveDecisions    : Part  -- (3) corrective action decisions are appropriate
  implementationAndEffect : Part -- (4) 117.165
  reanalysis             : Part  -- (5) 117.170
  deriving Repr, DecidableEq

def Verification.ok (v : Verification) : Bool :=
  v.validation.ok && v.monitoringVerified.ok && v.correctiveDecisions.ok &&
  v.implementationAndEffect.ok && v.reanalysis.ok

theorem r117_155_a_mustNot :
    NeverWithout (gatedStep Verification.ok) Gated.Done (Gated.Complete Verification.ok) :=
  gated_mustNot Verification.ok

theorem r117_155_a_must :
    DoesWhenAllowed (gatedStep Verification.ok) () Gated.Done (Gated.Complete Verification.ok) :=
  gated_must Verification.ok

theorem r117_155_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Verification.ok) :=
  gated_doNothingFails Verification.ok ⟨.included, .included, .included, .included, .included⟩ rfl

/-! ## 117.155(b): verification is documented -/

structure VerificationRecord where
  documented : Bool
  dated      : Bool
  signed     : Bool
  deriving Repr, DecidableEq

def VerificationRecord.ok (v : VerificationRecord) : Bool := v.documented && v.dated && v.signed

theorem r117_155_b_mustNot :
    NeverWithout (gatedStep VerificationRecord.ok) Gated.Done (Gated.Complete VerificationRecord.ok) :=
  gated_mustNot VerificationRecord.ok

theorem r117_155_b_must :
    DoesWhenAllowed (gatedStep VerificationRecord.ok) () Gated.Done
      (Gated.Complete VerificationRecord.ok) :=
  gated_must VerificationRecord.ok

theorem r117_155_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete VerificationRecord.ok) :=
  gated_doNothingFails VerificationRecord.ok ⟨true, true, true⟩ rfl

/-! ## 117.160: validation -/

/-- Whether a preventive control is excused from validation under 117.160(c). -/
inductive Excuse where
  | none
  | allergenControl            -- (c)(1)
  | sanitationControl          -- (c)(2)
  | recallPlan                 -- (c)(3)
  | supplyChainProgram         -- (c)(4)
  | pcqiJustified (written : Bool)  -- (c)(5): a PCQI's written justification
  deriving Repr, DecidableEq

def Excuse.ok : Excuse → Bool
  | .none => false
  | .pcqiJustified w => w
  | _ => true

/-- The regulation's own time window, in the same words in 117.160(b)(1)(i)(B) and 117.170(c)(2): only
where the control has to run in production to show it can be implemented as designed, the work may
finish within 90 calendar days after production of the food first begins, or within a longer time a
PCQI justified in writing, and then only up to the end of that time. Validation (117.160), revalidation
after a change (117.160(b)(1)(ii)-(iii)), the reanalysis triggers (117.170(b)) and a change becoming
operative (117.170(c)) all use this one window, so they never disagree. -/
def inWindow (designDemoNeeded : Bool) (day : Nat) (justifiedDays : Option Nat) : Bool :=
  designDemoNeeded &&
    (decide (day ≤ 90) ||
      match justifiedDays with
      | some j => decide (day ≤ j)
      | none => false)

/-- Day 91 with no written justification is outside the window. -/
theorem day_91_outside_window : inWindow true 91 none = false := by decide

/-- A control that does not need to run in production to be shown to work gets no window at all. -/
theorem no_window_without_demo (d : Nat) (j : Option Nat) : inWindow false d j = false := rfl

/-- A preventive control relied on to make food on day `day` after production of that food began.
The regulation's own routes all stay (ProvenGMP baseline): validated before the plan is in force;
or, where needed to show the control can be implemented as designed, within 90 calendar days of the
start of production, or within a longer time the PCQI justified in writing. -/
structure ValidationGate where
  validated           : Bool
  excuse              : Excuse
  designDemoNeeded    : Bool  -- validation needs the control running to show it works as designed
  day                 : Nat   -- calendar days since production of this food began
  justifiedDays       : Option Nat  -- a longer window the PCQI justified in writing
  deriving Repr, DecidableEq

def ValidationGate.ok (v : ValidationGate) : Bool :=
  v.validated || v.excuse.ok || inWindow v.designDemoNeeded v.day v.justifiedDays

/-- Must not: no preventive control is relied on unless it is validated, excused under 117.160(c),
or still inside the window 117.160(b)(1)(i)(B) allows. -/
theorem r117_160_a_mustNot :
    NeverWithout (gatedStep ValidationGate.ok) Gated.Done (Gated.Complete ValidationGate.ok) :=
  gated_mustNot ValidationGate.ok

theorem r117_160_a_must :
    DoesWhenAllowed (gatedStep ValidationGate.ok) () Gated.Done (Gated.Complete ValidationGate.ok) :=
  gated_must ValidationGate.ok

theorem r117_160_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ValidationGate.ok) :=
  gated_doNothingFails ValidationGate.ok ⟨true, .none, false, 0, none⟩ rfl

/-- Day 91 with no written justification: the unvalidated control may no longer be relied on. -/
example : ValidationGate.ok ⟨false, .none, true, 91, none⟩ = false := by decide

/-- A control that needs no on-line demonstration gets no grace period at all. -/
theorem no_window_without_design_demo (d : Nat) (j : Option Nat) :
    ValidationGate.ok ⟨false, .none, false, d, j⟩ = false := by
  simp [ValidationGate.ok, Excuse.ok, inWindow]

/-- What a validation is made of: done or overseen by a PCQI, on scientific and technical evidence
that is adequate, or on studies where such evidence is missing or inadequate. -/
structure ValidationRecord where
  byPCQI           : Bool
  evidence         : Bool  -- scientific and technical evidence obtained and evaluated
  evidenceAdequate : Bool
  studies          : Bool  -- studies conducted because evidence was missing or inadequate
  deriving Repr, DecidableEq

def ValidationRecord.ok (v : ValidationRecord) : Bool :=
  v.byPCQI && ((v.evidence && v.evidenceAdequate) || v.studies)

theorem r117_160_b_mustNot :
    NeverWithout (gatedStep ValidationRecord.ok) Gated.Done (Gated.Complete ValidationRecord.ok) :=
  gated_mustNot ValidationRecord.ok

theorem r117_160_b_must :
    DoesWhenAllowed (gatedStep ValidationRecord.ok) () Gated.Done (Gated.Complete ValidationRecord.ok) :=
  gated_must ValidationRecord.ok

theorem r117_160_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ValidationRecord.ok) :=
  gated_doNothingFails ValidationRecord.ok ⟨true, true, true, false⟩ rfl

/-- A validation done by someone who is not a PCQI does not count, whatever the evidence. -/
theorem not_pcqi_not_validated (e a s : Bool) : ValidationRecord.ok ⟨false, e, a, s⟩ = false := rfl

/-- 117.160(b)(1)(ii)-(iii): after a change that could affect the control, or a reanalysis that calls
for it, the control is validated again before it is relied on. The regulation's own window for a
change (117.170(c)(2)) stays in the rule (ProvenGMP baseline): where the changed control has to run in
production to show it works as designed, it may be relied on while it is still inside `inWindow`
(counted from the first production of the food under the change), and not after. -/
structure Revalidation where
  changeCouldAffect : Bool
  reanalysisCalls   : Bool
  revalidated       : Bool
  designDemoNeeded  : Bool        -- the changed control has to run in production to be shown to work
  day               : Nat         -- calendar days since production of the food under the change began
  justifiedDays     : Option Nat  -- a longer window the PCQI justified in writing
  deriving Repr, DecidableEq

def Revalidation.ok (r : Revalidation) : Bool :=
  !(r.changeCouldAffect || r.reanalysisCalls) || r.revalidated ||
    inWindow r.designDemoNeeded r.day r.justifiedDays

theorem r117_160_b1_reval_mustNot :
    NeverWithout (gatedStep Revalidation.ok) Gated.Done (Gated.Complete Revalidation.ok) :=
  gated_mustNot Revalidation.ok

theorem r117_160_b1_reval_must :
    DoesWhenAllowed (gatedStep Revalidation.ok) () Gated.Done (Gated.Complete Revalidation.ok) :=
  gated_must Revalidation.ok

theorem r117_160_b1_reval_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Revalidation.ok) :=
  gated_doNothingFails Revalidation.ok ⟨true, false, true, false, 0, none⟩ rfl

/-- A changed control that needs no production run to be shown to work is not relied on until it is
validated again, on any day. -/
theorem reval_no_window_without_demo (d : Nat) (j : Option Nat) :
    Revalidation.ok ⟨true, false, false, false, d, j⟩ = false := by
  simp [Revalidation.ok, inWindow]

/-- Day 91 after the change with no written justification: the changed control may no longer be
relied on until it is validated again. -/
example : Revalidation.ok ⟨true, false, false, true, 91, none⟩ = false := by decide

end GmpRules.Part117.Management
