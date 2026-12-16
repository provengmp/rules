import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 211.160, 211.166, 211.167, 211.170, 211.173 and 211.176: the laboratory

Testing and release (211.165) has its own file. How long reserve samples are kept is proved in
`Retention.lean`. This file covers specifications, calibration, stability testing, the special tests,
what a reserve sample is, laboratory animals, and penicillin contamination.
-/

namespace GmpRules.Part211.Laboratory
open GmpRules

/-! ## 211.160: specifications, samples, and calibrated instruments -/

/-- The four parts of laboratory control in 211.160(b)(1) to (4). -/
structure LabProgram where
  incomingLots : Bool   -- (1) components, containers, closures, and labeling
  inProcess    : Bool   -- (2) in-process materials
  drugProducts : Bool   -- (3) drug products
  calibration  : Bool   -- (4) instruments
  deriving Repr, DecidableEq

def LabProgram.ok (p : LabProgram) : Bool := p.incomingLots && p.inProcess && p.drugProducts && p.calibration

theorem r211_160_b_mustNot :
    NeverWithout (gatedStep LabProgram.ok) Gated.Done (Gated.Complete LabProgram.ok) := gated_mustNot _
theorem r211_160_b_must :
    DoesWhenAllowed (gatedStep LabProgram.ok) () Gated.Done (Gated.Complete LabProgram.ok) := gated_must _
theorem r211_160_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LabProgram.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- What a written specification says besides its limits. -/
structure Specification where
  limits            : Bool
  samplingDescribed : Bool
  testingDescribed  : Bool
  deriving Repr, DecidableEq

def Specification.ok (s : Specification) : Bool := s.limits && s.samplingDescribed && s.testingDescribed

theorem r211_160_spec_mustNot :
    NeverWithout (gatedStep Specification.ok) Gated.Done (Gated.Complete Specification.ok) := gated_mustNot _
theorem r211_160_spec_must :
    DoesWhenAllowed (gatedStep Specification.ok) () Gated.Done (Gated.Complete Specification.ok) := gated_must _
theorem r211_160_spec_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Specification.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- A laboratory sample. -/
structure LabSample where
  representative : Bool   -- taken by the approved sampling plan
  identified     : Bool
  deriving Repr, DecidableEq

def LabSample.ok (s : LabSample) : Bool := s.representative && s.identified

/-- Must not: a result is never accepted from a sample that is unidentified or was not taken by the plan. -/
theorem r211_160_sample_mustNot :
    NeverWithout (gatedStep LabSample.ok) Gated.Done (Gated.Complete LabSample.ok) := gated_mustNot _
theorem r211_160_sample_must :
    DoesWhenAllowed (gatedStep LabSample.ok) () Gated.Done (Gated.Complete LabSample.ok) := gated_must _
theorem r211_160_sample_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LabSample.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-- The written calibration program for an instrument (211.160(b)(4)). -/
structure CalibrationProgram where
  directions     : Bool
  schedule       : Bool
  limits         : Bool   -- for accuracy and precision
  remedialAction : Bool   -- what happens when a limit is not met
  deriving Repr, DecidableEq

def CalibrationProgram.ok (p : CalibrationProgram) : Bool :=
  p.directions && p.schedule && p.limits && p.remedialAction

theorem r211_160_b4_program_mustNot :
    NeverWithout (gatedStep CalibrationProgram.ok) Gated.Done (Gated.Complete CalibrationProgram.ok) :=
  gated_mustNot _
theorem r211_160_b4_program_must :
    DoesWhenAllowed (gatedStep CalibrationProgram.ok) () Gated.Done (Gated.Complete CalibrationProgram.ok) :=
  gated_must _
theorem r211_160_b4_program_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CalibrationProgram.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- An instrument today. -/
structure Instrument where
  meetsSpec    : Bool   -- it met its accuracy and precision limits when last calibrated
  daysSinceCal : Nat
  intervalDays : Nat    -- the interval the program sets
  deriving Repr, DecidableEq

def Instrument.ok (i : Instrument) : Bool := i.meetsSpec && decide (i.daysSinceCal ≤ i.intervalDays)

/-- 211.160(b)(4) must not: an instrument is never in use while it is out of limits or overdue. -/
theorem r211_160_b4_mustNot :
    NeverBecomes (interlockStep Instrument.ok) (Interlocked.RunningUnmet Instrument.ok) := interlock_mustNot _
theorem r211_160_b4_must :
    DoesWhenAllowed (interlockStep Instrument.ok) .start Interlocked.Running (Interlocked.Ready Instrument.ok) :=
  interlock_must _
theorem r211_160_b4_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Instrument)) .start Interlocked.Running
      (Interlocked.Ready Instrument.ok) := interlock_doNothingFails _ ⟨true, 10, 180⟩ rfl

/-- One day overdue takes the instrument out of use, even in the middle of a run. -/
theorem overdue_instrument_stops (s : Interlocked Instrument) :
    (interlockStep Instrument.ok s (.conditionBecomes ⟨true, 181, 180⟩)).running = false :=
  interlock_loss_stops _ _ _ rfl

/-! ## 211.166: stability testing -/

/-- What the written stability program includes, 211.166(a)(1) to (5). -/
structure StabilityProgram where
  sampleSizeAndIntervals : Bool   -- (1) based on statistical criteria, for each attribute
  storageConditions      : Bool   -- (2)
  testMethods            : Bool   -- (3) reliable, meaningful, and specific
  marketedContainer      : Bool   -- (4) the same container-closure system as the product sold
  reconstituted          : Bool   -- (5) tested at dispensing and after, or the product is not reconstituted
  deriving Repr, DecidableEq

def StabilityProgram.ok (p : StabilityProgram) : Bool :=
  p.sampleSizeAndIntervals && p.storageConditions && p.testMethods && p.marketedContainer && p.reconstituted

theorem r211_166_a_mustNot :
    NeverWithout (gatedStep StabilityProgram.ok) Gated.Done (Gated.Complete StabilityProgram.ok) := gated_mustNot _
theorem r211_166_a_must :
    DoesWhenAllowed (gatedStep StabilityProgram.ok) () Gated.Done (Gated.Complete StabilityProgram.ok) :=
  gated_must _
theorem r211_166_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete StabilityProgram.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-- An expiration period and the data behind it (211.166(a) and (b)). -/
structure DatingBasis where
  claimedMonths     : Nat    -- the period on the label
  realTimeMonths    : Nat    -- how long actual shelf-life studies have run with passing results
  acceleratedData   : Bool   -- accelerated studies support the longer period
  studiesContinuing : Bool   -- full shelf-life studies are running and will run to the claimed date
  deriving Repr, DecidableEq

def DatingBasis.ok (d : DatingBasis) : Bool :=
  decide (d.claimedMonths ≤ d.realTimeMonths) || (d.acceleratedData && d.studiesContinuing)

/-- 211.166(b) must not: a date is never used beyond the actual shelf-life data unless accelerated data
support it and real-time studies are running to verify it. If the studies stop, so does the date. -/
theorem r211_166_b_mustNot :
    NeverBecomes (interlockStep DatingBasis.ok) (Interlocked.RunningUnmet DatingBasis.ok) := interlock_mustNot _
theorem r211_166_b_must :
    DoesWhenAllowed (interlockStep DatingBasis.ok) .start Interlocked.Running (Interlocked.Ready DatingBasis.ok) :=
  interlock_must _
theorem r211_166_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent DatingBasis)) .start Interlocked.Running
      (Interlocked.Ready DatingBasis.ok) := interlock_doNothingFails _ ⟨24, 24, false, false⟩ rfl

/-- 24 months claimed on 6 months of data, with nobody still testing: the date cannot be used. -/
theorem abandoned_study_ends_the_date : DatingBasis.ok ⟨24, 6, true, false⟩ = false := rfl

/-- The stability assessment for a homeopathic drug (211.166(c)). -/
structure HomeopathicAssessment where
  written             : Bool
  compatibility       : Bool   -- testing or examination for compatibility of the ingredients
  marketingExperience : Bool   -- shows no degradation for the normal or expected period of use
  marketedContainer   : Bool   -- (2) the same container-closure system as the product sold
  deriving Repr, DecidableEq

def HomeopathicAssessment.ok (h : HomeopathicAssessment) : Bool :=
  h.written && h.compatibility && h.marketingExperience && h.marketedContainer

theorem r211_166_c_mustNot :
    NeverWithout (gatedStep HomeopathicAssessment.ok) Gated.Done (Gated.Complete HomeopathicAssessment.ok) :=
  gated_mustNot _
theorem r211_166_c_must :
    DoesWhenAllowed (gatedStep HomeopathicAssessment.ok) () Gated.Done (Gated.Complete HomeopathicAssessment.ok) :=
  gated_must _
theorem r211_166_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete HomeopathicAssessment.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-! ## 211.167: special tests -/

/-- For each kind of special product: is this batch one of them, and did it pass its test? -/
structure SpecialTests where
  saysSterile         : Bool
  sterilityPassed     : Bool
  saysPyrogenFree     : Bool
  pyrogenPassed       : Bool
  ophthalmicOintment  : Bool
  particlesPassed     : Bool   -- foreign particles, and harsh or abrasive substances
  controlledRelease   : Bool
  releaseRatePassed   : Bool   -- for each active ingredient
  deriving Repr, DecidableEq

def SpecialTests.ok (t : SpecialTests) : Bool :=
  (!t.saysSterile || t.sterilityPassed) && (!t.saysPyrogenFree || t.pyrogenPassed) &&
  (!t.ophthalmicOintment || t.particlesPassed) && (!t.controlledRelease || t.releaseRatePassed)

/-- 211.167 must not: a batch never goes forward to release without passing each special test that
applies to it. -/
theorem r211_167_mustNot :
    NeverWithout (gatedStep SpecialTests.ok) Gated.Done (Gated.Complete SpecialTests.ok) := gated_mustNot _
theorem r211_167_must :
    DoesWhenAllowed (gatedStep SpecialTests.ok) () Gated.Done (Gated.Complete SpecialTests.ok) := gated_must _
theorem r211_167_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SpecialTests.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, false, false, false, false⟩ rfl

theorem sterile_claim_needs_test (t : SpecialTests) (c : t.saysSterile = true) (n : t.sterilityPassed = false) :
    t.ok = false := by simp [SpecialTests.ok, c, n]
theorem ointment_needs_particle_test (t : SpecialTests) (c : t.ophthalmicOintment = true)
    (n : t.particlesPassed = false) : t.ok = false := by simp [SpecialTests.ok, c, n]
theorem controlled_release_needs_rate (t : SpecialTests) (c : t.controlledRelease = true)
    (n : t.releaseRatePassed = false) : t.ok = false := by simp [SpecialTests.ok, c, n]

/-! ## 211.170: reserve samples -/

/-- The metric: at least twice the quantity needed for all the required tests (sterility and pyrogen
tests are not counted). -/
def TwiceNeeded (kept needed : Nat) : Prop := 2 * needed ≤ kept

instance (k n : Nat) : Decidable (TwiceNeeded k n) := by unfold TwiceNeeded; infer_instance

/-- 59 tablets, when one full set of tests takes 30, is one short. -/
theorem one_short_of_twice : ¬ TwiceNeeded 59 30 := by decide

/-- A reserve sample as it goes into storage. -/
structure ReserveSample where
  identified     : Bool
  representative : Bool
  unitsKept      : Nat
  unitsNeeded    : Nat    -- for one full set of the required tests
  sameContainer  : Bool   -- the marketed container-closure, or one with essentially the same characteristics
  labeledStorage : Bool   -- stored as the product's label says
  deriving Repr, DecidableEq

/-- For a drug product, 211.170(b). -/
def ReserveSample.productOk (r : ReserveSample) : Bool :=
  r.identified && r.representative && decide (TwiceNeeded r.unitsKept r.unitsNeeded) &&
  r.sameContainer && r.labeledStorage

/-- For an active ingredient, 211.170(a): the text sets no container or storage condition. -/
def ReserveSample.ingredientOk (r : ReserveSample) : Bool :=
  r.identified && r.representative && decide (TwiceNeeded r.unitsKept r.unitsNeeded)

theorem r211_170_a_mustNot :
    NeverWithout (gatedStep ReserveSample.ingredientOk) Gated.Done (Gated.Complete ReserveSample.ingredientOk) :=
  gated_mustNot _
theorem r211_170_a_must :
    DoesWhenAllowed (gatedStep ReserveSample.ingredientOk) () Gated.Done
      (Gated.Complete ReserveSample.ingredientOk) := gated_must _
theorem r211_170_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReserveSample.ingredientOk) :=
  gated_doNothingFails _ ⟨true, true, 60, 30, false, false⟩ (by decide)

theorem r211_170_b_mustNot :
    NeverWithout (gatedStep ReserveSample.productOk) Gated.Done (Gated.Complete ReserveSample.productOk) :=
  gated_mustNot _
theorem r211_170_b_must :
    DoesWhenAllowed (gatedStep ReserveSample.productOk) () Gated.Done (Gated.Complete ReserveSample.productOk) :=
  gated_must _
theorem r211_170_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReserveSample.productOk) :=
  gated_doNothingFails _ ⟨true, true, 60, 30, true, true⟩ (by decide)

/-- The yearly look at the reserve samples (211.170(b)). -/
structure YearlyLook where
  monthsSinceLast : Nat
  lookedAt        : Bool
  recorded        : Bool   -- and kept with the product's other stability data
  deriving Repr, DecidableEq

def YearlyLook.ok (y : YearlyLook) : Bool := decide (y.monthsSinceLast ≤ 12) && y.lookedAt && y.recorded

/-- Must not: the yearly examination is never signed off when it was late, not done, or not recorded. -/
theorem r211_170_b_yearly_mustNot :
    NeverWithout (gatedStep YearlyLook.ok) Gated.Done (Gated.Complete YearlyLook.ok) := gated_mustNot _
theorem r211_170_b_yearly_must :
    DoesWhenAllowed (gatedStep YearlyLook.ok) () Gated.Done (Gated.Complete YearlyLook.ok) := gated_must _
theorem r211_170_b_yearly_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete YearlyLook.ok) :=
  gated_doNothingFails _ ⟨12, true, true⟩ rfl

/-! ## 211.173: laboratory animals -/

structure LabAnimal where
  identified   : Bool
  historyKept  : Bool   -- records show the history of its use
  deriving Repr, DecidableEq

def LabAnimal.ok (a : LabAnimal) : Bool := a.identified && a.historyKept

theorem r211_173_mustNot :
    NeverWithout (gatedStep LabAnimal.ok) Gated.Done (Gated.Complete LabAnimal.ok) := gated_mustNot _
theorem r211_173_must :
    DoesWhenAllowed (gatedStep LabAnimal.ok) () Gated.Done (Gated.Complete LabAnimal.ok) := gated_must _
theorem r211_173_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LabAnimal.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-! ## 211.176: penicillin contamination -/

/-- A lot of a product that is not penicillin. -/
structure ExposedLot where
  possibleExposure : Bool   -- a reasonable possibility of cross-contamination exists
  tested           : Bool   -- by the procedures the regulation names
  detected         : Bool   -- penicillin was found at a detectable level
  deriving Repr, DecidableEq

/-- It can be marketed if there was no reasonable possibility of exposure, or it was tested and nothing
was found. A lot in which penicillin was found is blocked either way. -/
def ExposedLot.ok (l : ExposedLot) : Bool := !l.detected && (!l.possibleExposure || l.tested)

theorem r211_176_mustNot :
    NeverWithout (gatedStep ExposedLot.ok) Gated.Done (Gated.Complete ExposedLot.ok) := gated_mustNot _
theorem r211_176_must :
    DoesWhenAllowed (gatedStep ExposedLot.ok) () Gated.Done (Gated.Complete ExposedLot.ok) := gated_must _
theorem r211_176_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ExposedLot.ok) :=
  gated_doNothingFails _ ⟨true, true, false⟩ rfl

/-- Any detectable penicillin keeps the lot off the market. -/
theorem detected_is_never_marketed (l : ExposedLot) (h : l.detected = true) : l.ok = false := by
  simp [ExposedLot.ok, h]
/-- An exposed lot that nobody tested waits. -/
theorem untested_exposure_waits : ExposedLot.ok ⟨true, false, false⟩ = false := rfl

end GmpRules.Part211.Laboratory
