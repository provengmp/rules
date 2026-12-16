import GmpRules.Core
import GmpRules.Part117.SubpartC
import GmpRules.Part117.Management

/-!
# 21 CFR 117.165 to 117.190: verification, reanalysis, qualified people, and implementation records

* **117.165** the verification activities (calibration, product testing, environmental monitoring,
  records review), the 7-working-day records review of every monitoring and corrective action record
  whether open or closed (`ReviewClock`), and what written testing procedures contain.
* **117.170** reanalysis at least every 3 years and on every trigger, finished before a change is
  operative (or inside the regulation's window, the same `inWindow` that 117.160 uses), with the plan
  revised or the reason recorded.
* **117.180** what only a PCQI may do, who is a PCQI, the qualified auditor, and training records.
* **117.190** the implementation records.

Each hard rule is a checklist gate (`Gated` in `Core.lean`). Time limits are plain numbers, and the
theorems that use a firm's own justified limit hold for ANY limit it writes.
-/

namespace GmpRules.Part117.Verification
open GmpRules
open GmpRules.Part117.SubpartC (Part Part.ok)

/-! ## 117.165(a): the verification activities -/

/-- The verification activities for one preventive control. Each is included, or recorded as not
required with a written reason. Environmental monitoring is required without exception when
contamination of a ready-to-eat food with an environmental pathogen is a hazard requiring a
preventive control. Records review is always included. -/
structure Activities where
  calibration    : Part
  productTesting : Part
  rteEnvHazard   : Bool   -- environmental contamination of a ready-to-eat food is a hazard requiring a control
  envMonitoring  : Part
  recordsReview  : Bool
  other          : Part
  deriving Repr, DecidableEq

def Activities.ok (a : Activities) : Bool :=
  a.calibration.ok && a.productTesting.ok &&
  (if a.rteEnvHazard then a.envMonitoring == .included else a.envMonitoring.ok) &&
  a.recordsReview && a.other.ok

theorem r117_165_a_mustNot :
    NeverWithout (gatedStep Activities.ok) Gated.Done (Gated.Complete Activities.ok) :=
  gated_mustNot Activities.ok

theorem r117_165_a_must :
    DoesWhenAllowed (gatedStep Activities.ok) () Gated.Done (Gated.Complete Activities.ok) :=
  gated_must Activities.ok

theorem r117_165_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Activities.ok) :=
  gated_doNothingFails Activities.ok ⟨.included, .included, true, .included, true, .included⟩ rfl

/-- Where environmental pathogens on ready-to-eat food are a hazard, no written reason excuses
environmental monitoring. -/
theorem env_monitoring_not_excusable (c p o : Part) (r : Bool) :
    Activities.ok ⟨c, p, true, .notRequired r, true, o⟩ = false := by
  simp [Activities.ok]

/-! ## 117.165(a)(4): records review -/

/-- One records review. -/
structure RecordsReview where
  byPCQI           : Bool  -- done by, or under the oversight of, a PCQI
  complete         : Bool  -- checked the records are complete
  perPlan          : Bool  -- checked the activities followed the food safety plan
  effective        : Bool  -- checked the preventive controls are effective
  decisionsChecked : Bool  -- checked that corrective action decisions were appropriate
  deriving Repr, DecidableEq

def RecordsReview.ok (r : RecordsReview) : Bool :=
  r.byPCQI && r.complete && r.perPlan && r.effective && r.decisionsChecked

theorem r117_165_a4_mustNot :
    NeverWithout (gatedStep RecordsReview.ok) Gated.Done (Gated.Complete RecordsReview.ok) :=
  gated_mustNot RecordsReview.ok

theorem r117_165_a4_must :
    DoesWhenAllowed (gatedStep RecordsReview.ok) () Gated.Done (Gated.Complete RecordsReview.ok) :=
  gated_must RecordsReview.ok

theorem r117_165_a4_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RecordsReview.ok) :=
  gated_doNothingFails RecordsReview.ok ⟨true, true, true, true, true⟩ rfl

/-- 117.165(a)(4)(i): monitoring and corrective action records are reviewed within 7 working days of
being created, or within a longer time a PCQI justified in writing. -/
def ReviewOnTime (workingDays : Nat) (justified : Option Nat) : Bool :=
  decide (workingDays ≤ 7) ||
    match justified with
    | some j => decide (workingDays ≤ j)
    | none => false

/-- Day 8 with no written justification is late. -/
theorem eighth_working_day_is_late : ReviewOnTime 8 none = false := by decide

/-- A justified limit counts only up to its own end, for ANY limit the PCQI writes. -/
theorem justified_limit_binds (j d : Nat) (h1 : 7 < d) (h2 : j < d) : ReviewOnTime d (some j) = false := by
  have a : decide (d ≤ 7) = false := by simp; omega
  have b : decide (d ≤ j) = false := by simp; omega
  simp [ReviewOnTime, a, b]

/-- A review that is on time on one working day was also on time the day before. -/
theorem reviewOnTime_earlier (d : Nat) (j : Option Nat) (h : ReviewOnTime (d + 1) j = true) :
    ReviewOnTime d j = true := by
  cases j with
  | none => simp [ReviewOnTime] at h ⊢; omega
  | some k =>
      simp [ReviewOnTime] at h ⊢
      omega

/-! ### The review clock: every monitoring and corrective action record, open or closed

117.165(a)(4)(i) counts from the day a record is created, not from the day it closes. So the clock
below runs for every monitoring and corrective action record whether it is still open or already
closed, and the record is reviewed (by, or under the oversight of, a PCQI) no later than its 7th
working day, or the last day of the longer time a PCQI justified in writing. -/

/-- One monitoring or corrective action record, and its review. -/
structure ReviewClock where
  isOpen    : Bool        -- the record itself is still open (for example a corrective action not finished)
  age       : Nat         -- working days since the record was created
  justified : Option Nat  -- a longer time, in working days, that a PCQI justified in writing
  reviewed  : Bool        -- reviewed by, or under the oversight of, a PCQI
  deriving Repr, DecidableEq

inductive ClockEvent where
  | workingDay   -- one working day passes
  | review       -- the PCQI reviews the record
  | close        -- the record itself is closed
  deriving Repr, DecidableEq

/-- One step. When a working day ends and the next one would already be late, the review is done on
this day, the last one on time, whether the record is open or closed. -/
def clockStep (c : ReviewClock) : ClockEvent → ReviewClock
  | .workingDay =>
      let a := c.age + 1
      { c with age := a, reviewed := c.reviewed || !ReviewOnTime (a + 1) c.justified }
  | .review => { c with reviewed := true }
  | .close  => { c with isOpen := false }

/-- A record past its time limit and still not reviewed. -/
def ReviewOverdue (c : ReviewClock) : Prop :=
  c.reviewed = false ∧ ReviewOnTime c.age c.justified = false

/-- Must not: no monitoring or corrective action record, open or closed, ever passes 7 working days
after its creation (or the longer time a PCQI justified in writing) without its review. -/
theorem r117_165_a4i_mustNot : NeverBecomes clockStep ReviewOverdue := by
  intro c e good bad
  unfold ReviewOverdue at good bad
  cases e with
  | workingDay =>
      simp only [clockStep] at bad
      obtain ⟨hr, hl⟩ := bad
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hr
      have := reviewOnTime_earlier (c.age + 1) c.justified hr.2
      rw [this] at hl
      exact Bool.noConfusion hl
  | review => simp [clockStep] at bad
  | close => exact good (by simpa [clockStep] using bad)

def ClockReviewed (c : ReviewClock) : Prop := c.reviewed = true

/-- The working day about to end is the last one on time: the next would be late. -/
def LastDayOnTime (c : ReviewClock) : Prop := ReviewOnTime (c.age + 2) c.justified = false

/-- Must: on the last working day on time, the record is reviewed, open or closed. -/
theorem r117_165_a4i_must : DoesWhenAllowed clockStep .workingDay ClockReviewed LastDayOnTime := by
  intro c h _
  unfold LastDayOnTime at h
  simp [clockStep, ClockReviewed, h]

/-- A plant that never reviews its records fails: an open corrective action record reaches its 7th
working day unreviewed. -/
theorem r117_165_a4i_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := ClockEvent)) .workingDay ClockReviewed LastDayOnTime :=
  doNothing_fails_must _ _ _ ⟨true, 6, none, false⟩ (by unfold LastDayOnTime; decide)
    (by simp [ClockReviewed])

/-- Whether the record is open or closed makes no difference to when it is reviewed. -/
theorem review_clock_ignores_open (c : ReviewClock) (b : Bool) (e : ClockEvent) :
    (clockStep { c with isOpen := b } e).reviewed = (clockStep c e).reviewed := by
  cases e <;> rfl

/-- A record created and left open is reviewed by the end of its 7th working day. -/
example : (run clockStep ⟨true, 0, none, false⟩
    [.workingDay, .workingDay, .workingDay, .workingDay, .workingDay, .workingDay, .workingDay]).reviewed
    = true := by decide

/-! ### A records review that also keeps its time limit (117.165(a)(4)(i)-(ii), 117.475(b)) -/

/-- One records review of one record. A monitoring or corrective action record, including the
documentation of action taken on a supplier non-conformance (117.475(c)(16), which 117.410(e) sends
through 117.150), is reviewed within 7 working days or the PCQI's justified longer time. Any other
verification record, including the rest of the supply-chain records, is reviewed within the reasonable
time the firm set for it (117.165(a)(4)(ii)). -/
structure TimedReview where
  review                 : RecordsReview
  monitoringOrCorrective : Bool        -- a 117.165(a)(4)(i) record
  workingDays            : Nat         -- working days from the record's creation to this review
  justified              : Option Nat  -- a longer time a PCQI justified in writing
  withinFirmTime         : Bool        -- any other record: inside the reasonable time the firm set
  deriving Repr, DecidableEq

def TimedReview.ok (t : TimedReview) : Bool :=
  t.review.ok &&
    (if t.monitoringOrCorrective then ReviewOnTime t.workingDays t.justified else t.withinFirmTime)

theorem r117_165_a4_timed_mustNot :
    NeverWithout (gatedStep TimedReview.ok) Gated.Done (Gated.Complete TimedReview.ok) :=
  gated_mustNot TimedReview.ok

theorem r117_165_a4_timed_must :
    DoesWhenAllowed (gatedStep TimedReview.ok) () Gated.Done (Gated.Complete TimedReview.ok) :=
  gated_must TimedReview.ok

theorem r117_165_a4_timed_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete TimedReview.ok) :=
  gated_doNothingFails TimedReview.ok ⟨⟨true, true, true, true, true⟩, true, 3, none, false⟩ (by decide)

/-- A record of action on a supplier non-conformance, reviewed on working day 10 with no written
justification, is a late review, however thorough. -/
theorem supplier_nonconformance_review_day_10_late (f : Bool) :
    TimedReview.ok ⟨⟨true, true, true, true, true⟩, true, 10, none, f⟩ = false := by
  simp [TimedReview.ok, ReviewOnTime, RecordsReview.ok]

/-! ## 117.165(b): written procedures -/

/-- 117.165(b)(1): the calibration procedure. -/
structure CalibrationProcedure where
  written     : Bool
  implemented : Bool
  method      : Bool
  frequency   : Bool
  deriving Repr, DecidableEq

def CalibrationProcedure.ok (c : CalibrationProcedure) : Bool :=
  c.written && c.implemented && c.method && c.frequency

theorem r117_165_b1_mustNot :
    NeverWithout (gatedStep CalibrationProcedure.ok) Gated.Done (Gated.Complete CalibrationProcedure.ok) :=
  gated_mustNot CalibrationProcedure.ok

theorem r117_165_b1_must :
    DoesWhenAllowed (gatedStep CalibrationProcedure.ok) () Gated.Done
      (Gated.Complete CalibrationProcedure.ok) :=
  gated_must CalibrationProcedure.ok

theorem r117_165_b1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CalibrationProcedure.ok) :=
  gated_doNothingFails CalibrationProcedure.ok ⟨true, true, true, true⟩ rfl

/-- 117.165(b)(2) and (b)(3): a product testing or environmental monitoring procedure. It is written
and implemented (117.165(b)), and has all seven items. Items (i), (ii), (v), (vi) and (vii) are the
same in both lists. Items (iii) and (iv) differ: for product testing, (iii) how samples are identified
and how they relate to specific lots, and (iv) the sampling procedure with the number of samples and
the sampling frequency; for environmental monitoring, (iii) the sampling locations and the number of
sites, and (iv) the timing and frequency of collecting and testing samples. -/
structure TestingProcedure where
  written             : Bool  -- the procedure is written
  implemented         : Bool  -- and the facility carries it out
  scientificallyValid : Bool  -- (i)
  analyte             : Bool  -- (ii) the microorganism(s) or other analyte(s)
  item3               : Bool  -- (iii) samples and their lots; or sampling locations and number of sites
  item4               : Bool  -- (iv) sampling, number and frequency; or timing and frequency
  method              : Bool  -- (v) the tests and analytical methods
  laboratory          : Bool  -- (vi) the laboratory that tests
  correctiveActions   : Bool  -- (vii) the 117.150(a)(1) corrective action procedures
  deriving Repr, DecidableEq

def TestingProcedure.ok (t : TestingProcedure) : Bool :=
  t.written && t.implemented &&
  t.scientificallyValid && t.analyte && t.item3 && t.item4 && t.method && t.laboratory &&
  t.correctiveActions

theorem r117_165_b_testing_mustNot :
    NeverWithout (gatedStep TestingProcedure.ok) Gated.Done (Gated.Complete TestingProcedure.ok) :=
  gated_mustNot TestingProcedure.ok

theorem r117_165_b_testing_must :
    DoesWhenAllowed (gatedStep TestingProcedure.ok) () Gated.Done (Gated.Complete TestingProcedure.ok) :=
  gated_must TestingProcedure.ok

theorem r117_165_b_testing_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete TestingProcedure.ok) :=
  gated_doNothingFails TestingProcedure.ok ⟨true, true, true, true, true, true, true, true, true⟩ rfl

/-- A testing procedure that never says what happens on a positive result is refused. -/
example : TestingProcedure.ok ⟨true, true, true, true, true, true, true, true, false⟩ = false := by decide

/-- Testing done with no written procedure is refused, however complete the practice is. -/
theorem no_written_testing_procedure (i v a b c d e f g : Bool) :
    TestingProcedure.ok ⟨false, i, v, a, b, c, d, e, f⟩ = false ∧
    TestingProcedure.ok ⟨true, false, v, a, b, c, d, e, g⟩ = false := by
  simp [TestingProcedure.ok]

/-- A sampling plan that names how many samples and how often, but not how they relate to lots (or,
for environmental monitoring, the sites), is refused. -/
example : TestingProcedure.ok ⟨true, true, true, true, false, true, true, true, true⟩ = false := by decide

/-! ## 117.170: reanalysis -/

/-- 117.170(a): the whole plan is reanalyzed at least every 3 years (36 months). -/
def ReanalysisCurrent (monthsSinceLast : Nat) : Bool := decide (monthsSinceLast ≤ 36)

theorem month_37_is_overdue : ReanalysisCurrent 37 = false := by decide

/-- 117.170(b) and (f): the plan is relied on only when no reanalysis trigger is open. The regulation's
own window (117.170(c)(2)) stays in the rule (ProvenGMP baseline): where a control has to run in
production to show it works as designed, a reanalysis under 117.170(b) may finish inside `inWindow`
(the same window 117.160 and 117.170(c) use). A reanalysis FDA has determined is necessary (117.170(f))
is outside 117.170(c), so it gets no window. -/
structure Triggers where
  significantChange  : Bool  -- (b)(1) a change creating a reasonable potential for a new or bigger hazard
  newInformation     : Bool  -- (b)(2) new information about potential hazards in the food
  unanticipated      : Bool  -- (b)(3) a 117.150(b) problem whose record calls for reanalysis
  ineffective        : Bool  -- (b)(4) a control, combination, or the plan found ineffective
  fdaDetermined      : Bool  -- (f) FDA has determined a reanalysis is necessary
  reanalysisDone     : Bool
  designDemoNeeded   : Bool        -- a control has to run in production to be shown to work
  day                : Nat         -- calendar days since production of the food under the change began
  justifiedDays      : Option Nat  -- a longer window the PCQI justified in writing
  deriving Repr, DecidableEq

def Triggers.ok (t : Triggers) : Bool :=
  !(t.significantChange || t.newInformation || t.unanticipated || t.ineffective || t.fdaDetermined) ||
    t.reanalysisDone ||
    (!t.fdaDetermined && GmpRules.Part117.Management.inWindow t.designDemoNeeded t.day t.justifiedDays)

theorem r117_170_b_mustNot :
    NeverWithout (gatedStep Triggers.ok) Gated.Done (Gated.Complete Triggers.ok) :=
  gated_mustNot Triggers.ok

theorem r117_170_b_must :
    DoesWhenAllowed (gatedStep Triggers.ok) () Gated.Done (Gated.Complete Triggers.ok) :=
  gated_must Triggers.ok

theorem r117_170_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Triggers.ok) :=
  gated_doNothingFails Triggers.ok ⟨true, false, false, false, false, true, false, 0, none⟩ rfl

/-- FDA's determination gets no window: the plan is not relied on until the reanalysis is done. -/
theorem fda_determined_no_window (s n u i dd : Bool) (d : Nat) (j : Option Nat) :
    Triggers.ok ⟨s, n, u, i, true, false, dd, d, j⟩ = false := by
  simp [Triggers.ok]

/-- 117.170(c): a change in activities becomes operative only once the reanalysis is complete and any
new control is validated; or, where the control has to run to show it works as designed, within 90
calendar days of the start of production, or within a longer time a PCQI justified in writing. -/
structure ChangeTiming where
  reanalysisAndValidationDone : Bool
  designDemoNeeded            : Bool
  day                         : Nat
  justifiedDays               : Option Nat
  deriving Repr, DecidableEq

def ChangeTiming.ok (c : ChangeTiming) : Bool :=
  c.reanalysisAndValidationDone ||
    GmpRules.Part117.Management.inWindow c.designDemoNeeded c.day c.justifiedDays

theorem r117_170_c_mustNot :
    NeverWithout (gatedStep ChangeTiming.ok) Gated.Done (Gated.Complete ChangeTiming.ok) :=
  gated_mustNot ChangeTiming.ok

theorem r117_170_c_must :
    DoesWhenAllowed (gatedStep ChangeTiming.ok) () Gated.Done (Gated.Complete ChangeTiming.ok) :=
  gated_must ChangeTiming.ok

theorem r117_170_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ChangeTiming.ok) :=
  gated_doNothingFails ChangeTiming.ok ⟨true, false, 0, none⟩ rfl

example : ChangeTiming.ok ⟨false, true, 91, none⟩ = false := by decide

/-- The three rules about a change agree on every day, for every window: a significant change that
could affect a control, not yet reanalyzed or validated again, may become operative (117.170(c)), may
leave the plan relied on (117.170(b)), and may leave the changed control relied on (117.160(b)(1)(ii)),
on exactly the same days, namely inside the regulation's window. -/
theorem change_rules_agree (dd : Bool) (d : Nat) (j : Option Nat) :
    ChangeTiming.ok ⟨false, dd, d, j⟩ = Triggers.ok ⟨true, false, false, false, false, false, dd, d, j⟩ ∧
    ChangeTiming.ok ⟨false, dd, d, j⟩ =
      GmpRules.Part117.Management.Revalidation.ok ⟨true, false, false, dd, d, j⟩ := by
  simp [ChangeTiming.ok, Triggers.ok, GmpRules.Part117.Management.Revalidation.ok]

/-- Day 30 after a change whose control has to run to be shown to work: all three rules let the
facility go on; day 91 with no written justification, none does. -/
example : ChangeTiming.ok ⟨false, true, 30, none⟩ = true ∧
    Triggers.ok ⟨true, false, false, false, false, false, true, 30, none⟩ = true ∧
    GmpRules.Part117.Management.Revalidation.ok ⟨true, false, false, true, 30, none⟩ = true ∧
    Triggers.ok ⟨true, false, false, false, false, false, true, 91, none⟩ = false := by decide

/-- 117.170(d): after a significant change, the plan is revised or the reason no revision is needed
is documented. -/
structure RevisionDecision where
  significantChange : Bool
  planRevised       : Bool
  noRevisionBasis   : Bool  -- the documented basis for concluding no revision is needed
  deriving Repr, DecidableEq

def RevisionDecision.ok (r : RevisionDecision) : Bool :=
  !r.significantChange || r.planRevised || r.noRevisionBasis

theorem r117_170_d_mustNot :
    NeverWithout (gatedStep RevisionDecision.ok) Gated.Done (Gated.Complete RevisionDecision.ok) :=
  gated_mustNot RevisionDecision.ok

theorem r117_170_d_must :
    DoesWhenAllowed (gatedStep RevisionDecision.ok) () Gated.Done (Gated.Complete RevisionDecision.ok) :=
  gated_must RevisionDecision.ok

theorem r117_170_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RevisionDecision.ok) :=
  gated_doNothingFails RevisionDecision.ok ⟨true, true, false⟩ rfl

/-! ## 117.170(e) and 117.180(a): what a PCQI does or oversees -/

/-- One of the functions reserved to a PCQI (preparing the plan, validation and its justifications,
records review and its justification, reanalysis and its timing determination). -/
structure PcqiFunction where
  byOrOverseenByPCQI : Bool
  pcqiQualified      : Bool  -- the person meets 117.180(c)(1) and the record shows it (117.180(d))
  deriving Repr, DecidableEq

def PcqiFunction.ok (p : PcqiFunction) : Bool := p.byOrOverseenByPCQI && p.pcqiQualified

theorem r117_180_a_mustNot :
    NeverWithout (gatedStep PcqiFunction.ok) Gated.Done (Gated.Complete PcqiFunction.ok) :=
  gated_mustNot PcqiFunction.ok

theorem r117_180_a_must :
    DoesWhenAllowed (gatedStep PcqiFunction.ok) () Gated.Done (Gated.Complete PcqiFunction.ok) :=
  gated_must PcqiFunction.ok

theorem r117_180_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PcqiFunction.ok) :=
  gated_doNothingFails PcqiFunction.ok ⟨true, true⟩ rfl

/-! ## 117.180(b): the onsite audit is done by a qualified auditor -/

structure OnsiteAudit where
  byQualifiedAuditor : Bool
  onsite             : Bool
  deriving Repr, DecidableEq

def OnsiteAudit.ok (o : OnsiteAudit) : Bool := o.byQualifiedAuditor && o.onsite

theorem r117_180_b_mustNot :
    NeverWithout (gatedStep OnsiteAudit.ok) Gated.Done (Gated.Complete OnsiteAudit.ok) :=
  gated_mustNot OnsiteAudit.ok

theorem r117_180_b_must :
    DoesWhenAllowed (gatedStep OnsiteAudit.ok) () Gated.Done (Gated.Complete OnsiteAudit.ok) :=
  gated_must OnsiteAudit.ok

theorem r117_180_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete OnsiteAudit.ok) :=
  gated_doNothingFails OnsiteAudit.ok ⟨true, true⟩ rfl

/-! ## 117.180(c)(1): who is a PCQI -/

/-- A person about to act as PCQI. Both routes are the regulation's own (ProvenGMP baseline). -/
structure PcqiCandidate where
  curriculumEquivalentTraining : Bool  -- training at least equivalent to the FDA-recognized standardized curriculum
  equivalentJobExperience      : Bool  -- job experience giving knowledge at least equivalent to it
  deriving Repr, DecidableEq

def PcqiCandidate.ok (p : PcqiCandidate) : Bool :=
  p.curriculumEquivalentTraining || p.equivalentJobExperience

theorem r117_180_c1_mustNot :
    NeverWithout (gatedStep PcqiCandidate.ok) Gated.Done (Gated.Complete PcqiCandidate.ok) :=
  gated_mustNot PcqiCandidate.ok

theorem r117_180_c1_must :
    DoesWhenAllowed (gatedStep PcqiCandidate.ok) () Gated.Done (Gated.Complete PcqiCandidate.ok) :=
  gated_must PcqiCandidate.ok

theorem r117_180_c1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PcqiCandidate.ok) :=
  gated_doNothingFails PcqiCandidate.ok ⟨true, false⟩ rfl

/-! ## 117.180(d): training records -/

structure TrainingRecord where
  documented : Bool
  date       : Bool
  kind       : Bool  -- the type of training
  persons    : Bool  -- the person(s) trained
  deriving Repr, DecidableEq

def TrainingRecord.ok (t : TrainingRecord) : Bool := t.documented && t.date && t.kind && t.persons

theorem r117_180_d_mustNot :
    NeverWithout (gatedStep TrainingRecord.ok) Gated.Done (Gated.Complete TrainingRecord.ok) :=
  gated_mustNot TrainingRecord.ok

theorem r117_180_d_must :
    DoesWhenAllowed (gatedStep TrainingRecord.ok) () Gated.Done (Gated.Complete TrainingRecord.ok) :=
  gated_must TrainingRecord.ok

theorem r117_180_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete TrainingRecord.ok) :=
  gated_doNothingFails TrainingRecord.ok ⟨true, true, true, true⟩ rfl

/-! ## 117.190(a): implementation records -/

/-- The records that document implementation of the plan. Each kind is kept, or recorded as not
applying (for example, no 117.136 circumstance is relied on). For (6), the training records of the
PCQI and of the qualified auditor are kept wherever there is applicable training, or recorded as not
applying with the reason (a PCQI qualified by job experience under 117.180(c)(1), or no qualified
auditor used). How each PCQI is qualified is always on record, whichever route qualified them. -/
structure ImplementationRecords where
  basis136        : Part  -- (1)
  monitoring      : Part  -- (2)
  corrective      : Part  -- (3)
  verification    : Part  -- (4)
  supplyChain     : Part  -- (5)
  pcqiTraining    : Part  -- (6) the PCQI's applicable training
  auditorTraining : Part  -- (6) the qualified auditor's applicable training
  pcqiBasis       : Bool  -- how each PCQI is qualified (training, or job experience), always on record
  deriving Repr, DecidableEq

def ImplementationRecords.ok (r : ImplementationRecords) : Bool :=
  r.basis136.ok && r.monitoring.ok && r.corrective.ok && r.verification.ok && r.supplyChain.ok &&
  r.pcqiTraining.ok && r.auditorTraining.ok && r.pcqiBasis

theorem r117_190_a_mustNot :
    NeverWithout (gatedStep ImplementationRecords.ok) Gated.Done
      (Gated.Complete ImplementationRecords.ok) :=
  gated_mustNot ImplementationRecords.ok

theorem r117_190_a_must :
    DoesWhenAllowed (gatedStep ImplementationRecords.ok) () Gated.Done
      (Gated.Complete ImplementationRecords.ok) :=
  gated_must ImplementationRecords.ok

theorem r117_190_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ImplementationRecords.ok) :=
  gated_doNothingFails ImplementationRecords.ok
    ⟨.included, .included, .included, .included, .included, .included, .included, true⟩ rfl

/-- A facility whose PCQI is qualified by job experience, and that uses no qualified auditor, can
count its plan as implemented, with the reasons written and the PCQI's experience on record. -/
example : ImplementationRecords.ok
    ⟨.included, .included, .included, .included, .included, .notRequired true, .notRequired true, true⟩
    = true := by decide

/-- Without a record of how the PCQI is qualified, the plan never counts as implemented. -/
theorem pcqi_basis_always_needed (a b c d e f g : Part) :
    ImplementationRecords.ok ⟨a, b, c, d, e, f, g, false⟩ = false := by
  simp [ImplementationRecords.ok]

end GmpRules.Part117.Verification
