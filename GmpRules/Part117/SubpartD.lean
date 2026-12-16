import GmpRules.Core

/-!
# 21 CFR 117.201 and 117.206: modified requirements (Part 117, Subpart D)

* **117.201** a qualified facility (a very small business, or a small one selling mostly to
  qualified end users, 117.3) does not follow Subparts C and G. Instead it attests to FDA, on time
  and in the right form, determines its status every year by July 1, tells consumers where the food
  was made when it does not attest to preventive controls, keeps the records behind its attestations,
  and, if it stops qualifying, tells FDA and meets Subparts C and G by December 31.
* **117.206** a warehouse that only stores unexposed packaged food, when some of it is refrigerated
  food that needs temperature control for safety: temperature controls, monitoring, corrective
  action, verification, and records.

Each hard rule is a checklist gate (`Gated` in `Core.lean`). Calendar deadlines are modeled as
yes/no facts ("filed by July 31"), so the theorems do not depend on the calendar of any year.
-/

namespace GmpRules.Part117.SubpartD
open GmpRules

/-! ## 117.201(a): the attestations -/

/-- A facility about to operate under the qualified facility modified requirements instead of
Subparts C and G. Both (a)(2) routes are the regulation's own (ProvenGMP baseline). -/
structure Attestations where
  statusAttested      : Bool  -- (a)(1) it is a qualified facility
  pcAttested          : Bool  -- (a)(2)(i) hazards identified, preventive controls implemented and monitored
  nonFederalAttested  : Bool  -- (a)(2)(ii) compliance with State, local, tribal, foreign or other food safety law
  deriving Repr, DecidableEq

def Attestations.ok (a : Attestations) : Bool :=
  a.statusAttested && (a.pcAttested || a.nonFederalAttested)

theorem r117_201_a_mustNot :
    NeverWithout (gatedStep Attestations.ok) Gated.Done (Gated.Complete Attestations.ok) :=
  gated_mustNot Attestations.ok

theorem r117_201_a_must :
    DoesWhenAllowed (gatedStep Attestations.ok) () Gated.Done (Gated.Complete Attestations.ok) :=
  gated_must Attestations.ok

theorem r117_201_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Attestations.ok) :=
  gated_doNothingFails Attestations.ok ⟨true, true, false⟩ rfl

/-- Attesting to qualified status alone is not enough: one of the (a)(2) attestations must go with it. -/
example : Attestations.ok ⟨true, false, false⟩ = false := by decide

/-! ## 117.201(b): how the attestations are submitted -/

structure Submission where
  electronic : Bool  -- through FDA's electronic system
  byMail     : Bool
  form3942a  : Bool  -- on Form FDA 3942a
  deriving Repr, DecidableEq

def Submission.ok (s : Submission) : Bool := s.electronic || (s.byMail && s.form3942a)

theorem r117_201_b_mustNot :
    NeverWithout (gatedStep Submission.ok) Gated.Done (Gated.Complete Submission.ok) :=
  gated_mustNot Submission.ok

theorem r117_201_b_must :
    DoesWhenAllowed (gatedStep Submission.ok) () Gated.Done (Gated.Complete Submission.ok) :=
  gated_must Submission.ok

theorem r117_201_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Submission.ok) :=
  gated_doNothingFails Submission.ok ⟨true, false, false⟩ rfl

/-- A letter on the firm's own paper is not a submission by mail. -/
example : Submission.ok ⟨false, true, false⟩ = false := by decide

/-! ## 117.201(c)(1): the yearly status determination -/

structure StatusDetermination where
  determined     : Bool
  documented     : Bool
  byJuly1        : Bool  -- no later than July 1 of the calendar year
  deriving Repr, DecidableEq

def StatusDetermination.ok (s : StatusDetermination) : Bool := s.determined && s.documented && s.byJuly1

theorem r117_201_c1_mustNot :
    NeverWithout (gatedStep StatusDetermination.ok) Gated.Done (Gated.Complete StatusDetermination.ok) :=
  gated_mustNot StatusDetermination.ok

theorem r117_201_c1_must :
    DoesWhenAllowed (gatedStep StatusDetermination.ok) () Gated.Done
      (Gated.Complete StatusDetermination.ok) :=
  gated_must StatusDetermination.ok

theorem r117_201_c1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete StatusDetermination.ok) :=
  gated_doNothingFails StatusDetermination.ok ⟨true, true, true⟩ rfl

/-! ## 117.201(c)(2): when the attestations are filed -/

/-- Whether the facility's attestations are on time: the initial filing (before operations begin
for a new facility, or by July 31 of the year its status changes to qualified), and the filing every
2 years in the October 1 to December 31 window. -/
structure AttestationTiming where
  initialOnTime  : Bool
  biennialOnTime : Bool  -- the latest 2-year filing window has been met (or none has opened yet)
  deriving Repr, DecidableEq

def AttestationTiming.ok (a : AttestationTiming) : Bool := a.initialOnTime && a.biennialOnTime

theorem r117_201_c2_mustNot :
    NeverWithout (gatedStep AttestationTiming.ok) Gated.Done (Gated.Complete AttestationTiming.ok) :=
  gated_mustNot AttestationTiming.ok

theorem r117_201_c2_must :
    DoesWhenAllowed (gatedStep AttestationTiming.ok) () Gated.Done (Gated.Complete AttestationTiming.ok) :=
  gated_must AttestationTiming.ok

theorem r117_201_c2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AttestationTiming.ok) :=
  gated_doNothingFails AttestationTiming.ok ⟨true, true⟩ rfl

/-! ## 117.201(c)(3) and (d): losing qualified status -/

/-- A facility whose yearly determination found it is no longer a qualified facility. -/
structure StatusLoss where
  statusLost        : Bool
  notifiedOnForm    : Bool  -- notified FDA on Form 3942a
  byJuly31          : Bool
  deriving Repr, DecidableEq

def StatusLoss.ok (s : StatusLoss) : Bool := !s.statusLost || (s.notifiedOnForm && s.byJuly31)

theorem r117_201_c3_mustNot :
    NeverWithout (gatedStep StatusLoss.ok) Gated.Done (Gated.Complete StatusLoss.ok) :=
  gated_mustNot StatusLoss.ok

theorem r117_201_c3_must :
    DoesWhenAllowed (gatedStep StatusLoss.ok) () Gated.Done (Gated.Complete StatusLoss.ok) :=
  gated_must StatusLoss.ok

theorem r117_201_c3_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete StatusLoss.ok) :=
  gated_doNothingFails StatusLoss.ok ⟨true, true, true⟩ rfl

/-- 117.201(d): a facility that lost qualified status operates on a given day only if it complies
with Subparts C and G, or that day is still on or before its deadline. The deadline is December 31
of the year its status changed, or the date FDA and the facility agreed instead. An agreed date
moves the deadline; it never removes it. Days are counted as day numbers. -/
structure Transition where
  statusLost : Bool
  compliant  : Bool        -- the facility complies with Subparts C and G
  today      : Nat         -- the day it is about to operate
  dec31      : Nat         -- December 31 of the year its status changed
  agreedDate : Option Nat  -- the date FDA and the facility agreed instead, if any
  deriving Repr, DecidableEq

/-- The date by which the facility must comply. -/
def Transition.deadline (t : Transition) : Nat := t.agreedDate.getD t.dec31

def Transition.ok (t : Transition) : Bool :=
  !t.statusLost || t.compliant || decide (t.today ≤ t.deadline)

theorem r117_201_d_mustNot :
    NeverWithout (gatedStep Transition.ok) Gated.Done (Gated.Complete Transition.ok) :=
  gated_mustNot Transition.ok

theorem r117_201_d_must :
    DoesWhenAllowed (gatedStep Transition.ok) () Gated.Done (Gated.Complete Transition.ok) :=
  gated_must Transition.ok

theorem r117_201_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Transition.ok) :=
  gated_doNothingFails Transition.ok ⟨true, true, 400, 365, none⟩ rfl

/-- An agreed date binds: once it has passed, a facility that still does not comply with Subparts
C and G does not operate, whatever date was agreed. -/
theorem agreed_date_binds (today dec31 agreed : Nat) (h : agreed < today) :
    Transition.ok ⟨true, false, today, dec31, some agreed⟩ = false := by
  have : decide (today ≤ agreed) = false := by simp; omega
  simp [Transition.ok, Transition.deadline]
  exact this

/-- With no agreed date, December 31 is the deadline. -/
theorem dec31_binds (today dec31 : Nat) (h : dec31 < today) :
    Transition.ok ⟨true, false, today, dec31, none⟩ = false := by
  have : decide (today ≤ dec31) = false := by simp; omega
  simp [Transition.ok, Transition.deadline]
  exact this

/-! ## 117.201(e): telling consumers where the food was made -/

/-- Food from a qualified facility, about to be sold. -/
structure ConsumerNotice where
  attestedPC         : Bool  -- the facility attested under (a)(2)(i); then no notice is required
  labelRequired      : Bool  -- the food needs a packaging label
  onLabel            : Bool  -- the notice is on the label
  atPointOfPurchase  : Bool  -- on a label, sign, placard, document with the food, or online notice
  nameAndFullAddress : Bool  -- the facility's name and complete business address
  prominent          : Bool  -- prominent and conspicuous
  deriving Repr, DecidableEq

def ConsumerNotice.ok (c : ConsumerNotice) : Bool :=
  c.attestedPC ||
  (c.nameAndFullAddress && c.prominent && (if c.labelRequired then c.onLabel else c.atPointOfPurchase))

theorem r117_201_e_mustNot :
    NeverWithout (gatedStep ConsumerNotice.ok) Gated.Done (Gated.Complete ConsumerNotice.ok) :=
  gated_mustNot ConsumerNotice.ok

theorem r117_201_e_must :
    DoesWhenAllowed (gatedStep ConsumerNotice.ok) () Gated.Done (Gated.Complete ConsumerNotice.ok) :=
  gated_must ConsumerNotice.ok

theorem r117_201_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ConsumerNotice.ok) :=
  gated_doNothingFails ConsumerNotice.ok ⟨false, true, true, false, true, true⟩ rfl

/-- A labeled food with the address only on a sign by the register does not meet (e)(1). -/
theorem labeled_food_needs_label_notice (p : Bool) :
    ConsumerNotice.ok ⟨false, true, false, p, true, true⟩ = false := by
  cases p <;> rfl

/-- A notice with the city but not the street address does not count. -/
example : ConsumerNotice.ok ⟨false, false, false, true, false, true⟩ = false := by decide

/-! ## 117.201(f)(1): records behind the attestations -/

structure AttestationRecords where
  kept : Bool  -- the records relied on for the attestations are kept
  deriving Repr, DecidableEq

def AttestationRecords.ok (a : AttestationRecords) : Bool := a.kept

theorem r117_201_f1_mustNot :
    NeverWithout (gatedStep AttestationRecords.ok) Gated.Done (Gated.Complete AttestationRecords.ok) :=
  gated_mustNot AttestationRecords.ok

theorem r117_201_f1_must :
    DoesWhenAllowed (gatedStep AttestationRecords.ok) () Gated.Done (Gated.Complete AttestationRecords.ok) :=
  gated_must AttestationRecords.ok

theorem r117_201_f1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AttestationRecords.ok) :=
  gated_doNothingFails AttestationRecords.ok ⟨true⟩ rfl

/-! ## 117.206: storage of unexposed packaged food needing temperature control -/

/-- 117.206(a): the five activities, for a warehouse holding refrigerated packaged food that needs
time/temperature control for safety. -/
structure ColdStorage where
  tcsFoodStored : Bool  -- it stores such refrigerated packaged food
  controls      : Bool  -- (1) temperature controls established and implemented
  monitoring    : Bool  -- (2) the controls are monitored
  correctiveProcedure : Bool  -- (3) ready to take corrective action on a loss of control
  verification  : Bool  -- (4) calibration and record reviews
  records       : Bool  -- (5) monitoring, corrective action and verification records
  deriving Repr, DecidableEq

def ColdStorage.ok (c : ColdStorage) : Bool :=
  !c.tcsFoodStored ||
    (c.controls && c.monitoring && c.correctiveProcedure && c.verification && c.records)

theorem r117_206_a_mustNot :
    NeverWithout (gatedStep ColdStorage.ok) Gated.Done (Gated.Complete ColdStorage.ok) :=
  gated_mustNot ColdStorage.ok

theorem r117_206_a_must :
    DoesWhenAllowed (gatedStep ColdStorage.ok) () Gated.Done (Gated.Complete ColdStorage.ok) :=
  gated_must ColdStorage.ok

theorem r117_206_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ColdStorage.ok) :=
  gated_doNothingFails ColdStorage.ok ⟨true, true, true, true, true, true⟩ rfl

/-- 117.206(a)(3): food from a loss of temperature control that may affect its safety. -/
structure TempLoss where
  lossMayImpactSafety : Bool
  corrected           : Bool  -- the problem is corrected
  recurrenceReduced   : Bool  -- and made less likely to recur
  evaluated           : Bool  -- all affected food evaluated for safety
  shownNotAdulterated : Bool  -- the evaluation shows it is not adulterated
  deriving Repr, DecidableEq

def TempLoss.ok (t : TempLoss) : Bool :=
  !t.lossMayImpactSafety ||
    (t.corrected && t.recurrenceReduced && t.evaluated && t.shownNotAdulterated)

/-- Must not: no food from a loss of temperature control that may affect its safety enters commerce
until the problem is corrected and made less likely to recur, and the food is evaluated and shown
not adulterated. -/
theorem r117_206_a3_mustNot :
    NeverWithout (gatedStep TempLoss.ok) Gated.Done (Gated.Complete TempLoss.ok) :=
  gated_mustNot TempLoss.ok

theorem r117_206_a3_must :
    DoesWhenAllowed (gatedStep TempLoss.ok) () Gated.Done (Gated.Complete TempLoss.ok) :=
  gated_must TempLoss.ok

theorem r117_206_a3_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete TempLoss.ok) :=
  gated_doNothingFails TempLoss.ok ⟨true, true, true, true, true⟩ rfl

/-- A cooler that failed overnight: the pallets inside stay out of commerce until evaluated. -/
example : TempLoss.ok ⟨true, true, true, false, false⟩ = false := by decide

/-- 117.206(a)(4): verification of the temperature controls. -/
structure ColdVerification where
  devicesCalibrated             : Bool  -- (i) monitoring and recording devices calibrated or checked
  calibrationRecordsReviewed    : Bool  -- (ii) within a reasonable time
  monitoringRecordsReviewedOnTime : Bool  -- (iii) within 7 working days, or the justified longer time
  deriving Repr, DecidableEq

def ColdVerification.ok (c : ColdVerification) : Bool :=
  c.devicesCalibrated && c.calibrationRecordsReviewed && c.monitoringRecordsReviewedOnTime

theorem r117_206_a4_mustNot :
    NeverWithout (gatedStep ColdVerification.ok) Gated.Done (Gated.Complete ColdVerification.ok) :=
  gated_mustNot ColdVerification.ok

theorem r117_206_a4_must :
    DoesWhenAllowed (gatedStep ColdVerification.ok) () Gated.Done (Gated.Complete ColdVerification.ok) :=
  gated_must ColdVerification.ok

theorem r117_206_a4_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ColdVerification.ok) :=
  gated_doNothingFails ColdVerification.ok ⟨true, true, true⟩ rfl

/-- 117.206(a)(5): the records. Monitoring may be shown by affirmative or exception records; both
are the regulation's own routes (D9). -/
structure ColdRecords where
  affirmativeMonitoring : Bool
  exceptionMonitoring   : Bool
  correctiveActions     : Bool
  verification          : Bool
  deriving Repr, DecidableEq

def ColdRecords.ok (c : ColdRecords) : Bool :=
  (c.affirmativeMonitoring || c.exceptionMonitoring) && c.correctiveActions && c.verification

theorem r117_206_a5_mustNot :
    NeverWithout (gatedStep ColdRecords.ok) Gated.Done (Gated.Complete ColdRecords.ok) :=
  gated_mustNot ColdRecords.ok

theorem r117_206_a5_must :
    DoesWhenAllowed (gatedStep ColdRecords.ok) () Gated.Done (Gated.Complete ColdRecords.ok) :=
  gated_must ColdRecords.ok

theorem r117_206_a5_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ColdRecords.ok) :=
  gated_doNothingFails ColdRecords.ok ⟨true, false, true, true⟩ rfl

end GmpRules.Part117.SubpartD
