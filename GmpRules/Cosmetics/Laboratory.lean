import GmpRules.Core

/-!
# Cosmetics topic baseline: the testing laboratory

FDA has written no cosmetics GMP rule yet, so this is ProvenGMP's baseline (labels `expected` and
`practice`, D11). It carries over the strict readings of the drug and supplement laboratory rules
(211.160, 211.166, 211.170, 211.194, 111.75, 111.83, 111.303 to 111.325) in cosmetics words. There is
no "quality control unit" in cosmetics law: the firm designates a **quality function**, the person or
group who approves laboratory documents and reviews results.

Most rules here are checklist gates (`Gated` in `Core.lean`): a step happens only when every item on
its list is true. The proof is only as good as the list, so each list below names every item the
requirement's plain English names. Two rules need their own small models: laboratory departures
(every departure is recorded as a deviation, and only a written justification closes it) and retained
samples (a sample is never destroyed before its keep-until date, for any shelf life).
-/

namespace GmpRules.Cosmetics.Laboratory
open GmpRules

/-! ## cosmetics.laboratory-1: laboratory documents take effect only when the quality function approves them -/

/-- A specification, sampling plan or test method (or a change to one), as it stands. -/
structure DocApproval where
  written          : Bool   -- the document is written down
  approverInQ      : Bool   -- the approver is a member of the quality function
  drafter          : Nat
  approver         : Nat
  approvedVersion  : Nat    -- the version the approval was given for
  currentVersion   : Nat    -- the version that would take effect
  deriving Repr, DecidableEq

/-- Complete: written, approved by a member of the quality function who did not draft it, and the
approval is for this very version (a change never rides on the old approval). -/
def docComplete (c : DocApproval) : Bool :=
  c.written && c.approverInQ && (c.approver != c.drafter) && (c.approvedVersion == c.currentVersion)

/-- Must not: no laboratory document or change takes effect without the approval above. -/
theorem doc_mustNot :
    NeverWithout (gatedStep docComplete) Gated.Done (Gated.Complete docComplete) :=
  gated_mustNot docComplete

/-- Must: an approved document takes effect. -/
theorem doc_must :
    DoesWhenAllowed (gatedStep docComplete) () Gated.Done (Gated.Complete docComplete) :=
  gated_must docComplete

/-- A laboratory that never puts any method into effect fails the must. -/
theorem doc_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete docComplete) :=
  gated_doNothingFails docComplete
    { written := true, approverInQ := true, drafter := 1, approver := 2, approvedVersion := 3,
      currentVersion := 3 } rfl

/-- A changed method (version 4) does not take effect on the approval given to version 3. -/
example : docComplete ⟨true, true, 1, 2, 3, 4⟩ = false := by decide

/-- The person who drafted the method cannot approve it. -/
example : docComplete ⟨true, true, 2, 2, 3, 3⟩ = false := by decide

/-! ## cosmetics.laboratory-3: every laboratory departure is recorded as a deviation and justified -/

/-- The deviation record of a laboratory. -/
structure DevLog where
  departures          : Nat   -- times the written method was not followed
  deviationsRecorded  : Nat   -- deviations written up
  openDeviations      : Nat   -- deviations not yet justified in writing
  deriving Repr, DecidableEq

inductive DevEvent where
  | perform (followedAsWritten : Bool)
  | justify (writtenJustification : Bool)
  deriving Repr, DecidableEq

/-- The reference laboratory: a departure is recorded as a deviation the moment it happens, and only a
written justification closes one. -/
def devStep (s : DevLog) : DevEvent → DevLog
  | .perform true  => s
  | .perform false =>
      { departures := s.departures + 1, deviationsRecorded := s.deviationsRecorded + 1,
        openDeviations := s.openDeviations + 1 }
  | .justify w =>
      if w = true ∧ s.openDeviations > 0 then { s with openDeviations := s.openDeviations - 1 } else s

/-- A departure that was never written up. -/
def Unrecorded (s : DevLog) : Prop := s.deviationsRecorded < s.departures

/-- Must not: no departure ever goes unrecorded. -/
theorem departure_mustNot : NeverBecomes devStep Unrecorded := by
  intro s e good bad
  unfold Unrecorded at good bad
  cases e with
  | perform f => cases f <;> simp [devStep] at bad <;> omega
  | justify w => simp only [devStep] at bad; split at bad <;> simp_all

/-- Every departure adds a recorded deviation, and it stays open until justified. -/
theorem departure_is_recorded (s : DevLog) :
    (devStep s (.perform false)).deviationsRecorded = s.deviationsRecorded + 1 ∧
    (devStep s (.perform false)).openDeviations = s.openDeviations + 1 := by
  simp [devStep]

def NoneOpen (s : DevLog) : Prop := s.openDeviations = 0

/-- Must: a written justification closes an open deviation. -/
theorem justify_must :
    DoesWhenAllowed devStep (.justify true) NoneOpen (fun s => s.openDeviations = 1) := by
  intro s h _
  simp [devStep, h, NoneOpen]

/-- A laboratory that never closes a deviation fails the must. -/
theorem justify_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := DevEvent)) (.justify true) NoneOpen
      (fun s => s.openDeviations = 1) :=
  doNothing_fails_must _ _ _ { departures := 1, deviationsRecorded := 1, openDeviations := 1 }
    rfl (by simp [NoneOpen])

/-- A justification that is not written closes nothing. -/
theorem unwritten_justification_closes_nothing (s : DevLog) :
    devStep s (.justify false) = s := by
  simp [devStep]

/-- The work counts as "followed" only while no departure from the written method was ever made
(ProvenGMP baseline): a recorded, justified deviation is still not following the method. -/
def DevLog.followed (s : DevLog) : Bool := s.departures == 0

/-- D6: once a departure happens, nothing afterwards (not a written justification, not another run
done as written) turns the work back into "followed". -/
theorem departure_is_not_followed (s : DevLog) (e : DevEvent)
    (h : s.departures > 0 ∨ e = .perform false) : (devStep s e).followed = false := by
  cases e with
  | perform f =>
      cases f
      · simp [devStep, DevLog.followed]
      · rcases h with h | h
        · simp [devStep, DevLog.followed]; omega
        · cases h
  | justify w =>
      rcases h with h | h
      · simp only [devStep]
        split <;> simp [DevLog.followed] <;> omega
      · cases h

/-- Must not (D6 with the record): no departure ever goes unrecorded, and none is ever counted as
following the method. -/
theorem lab_departure_mustNot :
    NeverBecomes devStep Unrecorded ∧
    ∀ s e, (s.departures > 0 ∨ e = DevEvent.perform false) → (devStep s e).followed = false :=
  ⟨departure_mustNot, departure_is_not_followed⟩

/-! ## cosmetics.laboratory-4: a sample is tested only when it was taken by the written plan and is identified -/

structure SampleLabel where
  byWrittenPlan       : Bool   -- taken as the written sampling plan says (where, how many, how)
  productNamed        : Bool
  batchNumber         : Bool
  containerIdentified : Bool
  dateTaken           : Bool
  takenBy             : Bool
  deriving Repr, DecidableEq

def sampleComplete (c : SampleLabel) : Bool :=
  c.byWrittenPlan && c.productNamed && c.batchNumber && c.containerIdentified && c.dateTaken && c.takenBy

theorem sample_mustNot :
    NeverWithout (gatedStep sampleComplete) Gated.Done (Gated.Complete sampleComplete) :=
  gated_mustNot sampleComplete

theorem sample_must :
    DoesWhenAllowed (gatedStep sampleComplete) () Gated.Done (Gated.Complete sampleComplete) :=
  gated_must sampleComplete

theorem sample_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete sampleComplete) :=
  gated_doNothingFails sampleComplete ⟨true, true, true, true, true, true⟩ rfl

/-! ## cosmetics.laboratory-5: only an instrument in calibration gives a result -/

/-- An instrument at the moment it would be used. Days are counted as numbers. -/
structure InstrumentUse where
  calibrationPassed : Bool   -- its last calibration met its limits
  today             : Nat
  calibrationDue    : Nat    -- the date its next calibration falls due
  deriving Repr, DecidableEq

def instrumentComplete (c : InstrumentUse) : Bool :=
  c.calibrationPassed && decide (c.today ≤ c.calibrationDue)

theorem instrument_mustNot :
    NeverWithout (gatedStep instrumentComplete) Gated.Done (Gated.Complete instrumentComplete) :=
  gated_mustNot instrumentComplete

theorem instrument_must :
    DoesWhenAllowed (gatedStep instrumentComplete) () Gated.Done (Gated.Complete instrumentComplete) :=
  gated_must instrumentComplete

theorem instrument_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete instrumentComplete) :=
  gated_doNothingFails instrumentComplete ⟨true, 10, 20⟩ rfl

/-- One day past its calibration due date, the instrument gives no result. -/
example : instrumentComplete ⟨true, 21, 20⟩ = false := by decide

/-! ## cosmetics.laboratory-6: a result counts only with a complete record reviewed by a second person -/

structure LabRecord where
  sampleDescribed     : Bool   -- product, batch, where and when sampled, date received
  methodNamed         : Bool   -- the approved method and its version
  rawDataKept         : Bool   -- weights, readings, chromatograms, plate counts, instrument printouts
  calculationsShown   : Bool
  comparedToSpec      : Bool   -- result stated against the specification limit
  analystSignedDated  : Bool
  reviewerInQ         : Bool   -- reviewer is a member of the quality function
  analyst             : Nat
  reviewer            : Nat
  deriving Repr, DecidableEq

def recordComplete (c : LabRecord) : Bool :=
  c.sampleDescribed && c.methodNamed && c.rawDataKept && c.calculationsShown && c.comparedToSpec &&
  c.analystSignedDated && c.reviewerInQ && (c.reviewer != c.analyst)

theorem record_mustNot :
    NeverWithout (gatedStep recordComplete) Gated.Done (Gated.Complete recordComplete) :=
  gated_mustNot recordComplete

theorem record_must :
    DoesWhenAllowed (gatedStep recordComplete) () Gated.Done (Gated.Complete recordComplete) :=
  gated_must recordComplete

theorem record_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete recordComplete) :=
  gated_doNothingFails recordComplete ⟨true, true, true, true, true, true, true, 1, 2⟩ rfl

/-- The analyst cannot be the second-person reviewer of their own result (D8, adapted). -/
example : recordComplete ⟨true, true, true, true, true, true, true, 1, 1⟩ = false := by decide

/-! ## cosmetics.laboratory-7: a reference standard is used only when it is traceable, in date and recorded -/

structure RefStandard where
  sourcedOrCharacterized : Bool   -- from a recognized source, or characterized by the firm in writing
  withinExpiry           : Bool
  storedAsSpecified      : Bool
  receiptAndUseRecorded  : Bool
  deriving Repr, DecidableEq

def standardComplete (c : RefStandard) : Bool :=
  c.sourcedOrCharacterized && c.withinExpiry && c.storedAsSpecified && c.receiptAndUseRecorded

theorem standard_mustNot :
    NeverWithout (gatedStep standardComplete) Gated.Done (Gated.Complete standardComplete) :=
  gated_mustNot standardComplete

theorem standard_must :
    DoesWhenAllowed (gatedStep standardComplete) () Gated.Done (Gated.Complete standardComplete) :=
  gated_must standardComplete

theorem standard_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete standardComplete) :=
  gated_doNothingFails standardComplete ⟨true, true, true, true⟩ rfl

/-! ## cosmetics.laboratory-8: a retained sample of every batch, kept a year past the end of shelf life -/

/-- The retained sample of one finished batch. -/
structure Retained where
  taken     : Bool   -- a retained sample was set aside
  destroyed : Bool
  today     : Nat
  deriving Repr, DecidableEq

inductive RetainEvent where
  -- the second flag: identified with its batch number, in the sale container (or one as protective),
  -- and stored as the label says
  | retain (enoughForTwoFullTests : Bool) (identifiedAndStoredAsLabeled : Bool)
  | nextDay
  | destroy
  deriving Repr, DecidableEq

/-- The keep-until date: one year (365 days) after the end of the batch's shelf life. -/
def keepUntil (shelfLifeEnd : Nat) : Nat := shelfLifeEnd + 365

/-- The reference site, for a batch whose shelf life ends on day `shelfLifeEnd`. -/
def retainStep (shelfLifeEnd : Nat) (s : Retained) : RetainEvent → Retained
  | .retain enough ident => if enough = true ∧ ident = true then { s with taken := true } else s
  | .nextDay => { s with today := s.today + 1 }
  | .destroy =>
      if s.taken = true ∧ keepUntil shelfLifeEnd ≤ s.today then { s with destroyed := true } else s

def Destroyed (s : Retained) : Prop := s.destroyed = true
def Taken (s : Retained) : Prop := s.taken = true

/-- Must not: a retained sample is never destroyed before its keep-until date, for any shelf life. -/
theorem retain_mustNot (shelfLifeEnd : Nat) :
    NeverWithout (retainStep shelfLifeEnd) Destroyed
      (fun s => keepUntil shelfLifeEnd ≤ s.today) := by
  intro s e notD nowD
  unfold Destroyed at notD nowD
  cases e with
  | destroy =>
      simp only [retainStep] at nowD
      split at nowD
      · next h => exact h.2
      · exact absurd nowD notD
  | retain a b => simp only [retainStep] at nowD; split at nowD <;> simp_all
  | nextDay => simp_all [retainStep]

/-- Must: a retained sample of sufficient quantity, identified and stored as labeled, is taken. -/
theorem retain_must (shelfLifeEnd : Nat) :
    DoesWhenAllowed (retainStep shelfLifeEnd) (.retain true true) Taken (fun _ => True) := by
  intro s _ _
  simp [retainStep, Taken]

/-- A site that never keeps a retained sample fails the must. -/
theorem retain_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := RetainEvent)) (.retain true true) Taken (fun _ => True) :=
  doNothing_fails_must _ _ _ { taken := false, destroyed := false, today := 0 } trivial
    (by simp [Taken])

/-- A sample too small for two full tests does not count as retained. -/
theorem too_small_is_not_retained (shelfLifeEnd : Nat) (s : Retained) (ident : Bool) :
    retainStep shelfLifeEnd s (.retain false ident) = s := by
  simp [retainStep]

/-! ## cosmetics.laboratory-10: microbiological release testing -/

/-- The microbiological clearance of one batch of a product on the firm's list of products that can
support microbial growth. -/
structure MicroClearance where
  tested              : Bool   -- tested by the approved method
  methodSuitable      : Bool   -- the method was shown to recover organisms from this product
  withinLimits        : Bool   -- every count is within its limit and no listed organism is found
  recordComplete      : Bool
  deriving Repr, DecidableEq

def microComplete (c : MicroClearance) : Bool :=
  c.tested && c.methodSuitable && c.withinLimits && c.recordComplete

theorem micro_mustNot :
    NeverWithout (gatedStep microComplete) Gated.Done (Gated.Complete microComplete) :=
  gated_mustNot microComplete

theorem micro_must :
    DoesWhenAllowed (gatedStep microComplete) () Gated.Done (Gated.Complete microComplete) :=
  gated_must microComplete

theorem micro_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete microComplete) :=
  gated_doNothingFails microComplete ⟨true, true, true, true⟩ rfl

/-! ## cosmetics.laboratory-12: an outside laboratory's result counts only with the safeguards (D7) -/

structure OutsideLab where
  qualified          : Bool   -- the firm qualified the lab in writing
  qualityAgreement   : Bool   -- a written quality agreement is in force
  rawDataAccess      : Bool   -- the quality function can see its raw data and records
  approvedMethodUsed : Bool   -- the lab used the firm's approved method
  deriving Repr, DecidableEq

def outsideComplete (c : OutsideLab) : Bool :=
  c.qualified && c.qualityAgreement && c.rawDataAccess && c.approvedMethodUsed

theorem outside_mustNot :
    NeverWithout (gatedStep outsideComplete) Gated.Done (Gated.Complete outsideComplete) :=
  gated_mustNot outsideComplete

theorem outside_must :
    DoesWhenAllowed (gatedStep outsideComplete) () Gated.Done (Gated.Complete outsideComplete) :=
  gated_must outsideComplete

theorem outside_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete outsideComplete) :=
  gated_doNothingFails outsideComplete ⟨true, true, true, true⟩ rfl

end GmpRules.Cosmetics.Laboratory
