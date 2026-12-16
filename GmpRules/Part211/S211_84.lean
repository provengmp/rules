import GmpRules.Core

/-!
# 21 CFR 211.84: the sampling and testing rules that are hard rules

The release side of 211.84 ((a), (d)(1), (e)) is proved in `LotRelease.lean`. This file covers
the sampling and testing details that are rules rather than judgments:

* (c)(4) top, middle and bottom subdivisions are never composited for testing;
* (c)(5) every sample container is identified: material, lot number, container, date, collector;
* (c)(6) every sampled container is marked as sampled before it goes back;
* (d)(2) and (d)(3) a supplier's report of analysis or certificate of testing is accepted in
  place of full testing only with the manufacturer's own identity check and a validated supplier;
* (d)(5) and (d)(6) a lot flagged as at risk (filth, insects, or objectionable microbes) is
  examined or tested before use.

Most of these are checklists gating an action, so they use `Gated` from `Core.lean`.
-/

namespace GmpRules.Part211.S211_84
open GmpRules

/-! ## (c)(4) No compositing of stratified subdivisions -/

/-- A sample drawn from a container. -/
structure Sample where
  stratified : Bool    -- drawn as top, middle and bottom subdivisions
  composited : Bool    -- the subdivisions were mixed into one test portion
  testedSeparately : Bool := false   -- each subdivision was tested on its own
  deriving Repr

inductive SampleEvent where
  | composite
  | testSeparately
  deriving Repr

def sampleStep (s : Sample) : SampleEvent → Sample
  | .composite => if s.stratified then s else { s with composited := true }
  | .testSeparately => { s with testedSeparately := true }

/-- A stratified sample that was composited: the thing (c)(4) forbids. -/
def CompositedStratified (s : Sample) : Prop := s.stratified = true ∧ s.composited = true

/-- 211.84(c)(4) must not: subdivisions of a stratified sample are never composited. -/
theorem r211_84_c4_mustNot : NeverBecomes sampleStep CompositedStratified := by
  intro s e good bad
  unfold CompositedStratified at good bad
  cases e
  · simp only [sampleStep] at bad
    split at bad <;> simp_all
  · simp only [sampleStep] at bad
    simp_all

def TestedSeparately (s : Sample) : Prop := s.testedSeparately = true
def Stratified (s : Sample) : Prop := s.stratified = true

/-- 211.84(c)(4) must: the subdivisions of a stratified sample are tested, each on its own (the
duty the text states; a lab that tests nothing fails it). -/
theorem r211_84_c4_must : DoesWhenAllowed sampleStep .testSeparately TestedSeparately Stratified := by
  intro s _ _
  simp [sampleStep, TestedSeparately]

theorem r211_84_c4_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := SampleEvent)) .testSeparately TestedSeparately Stratified :=
  doNothing_fails_must _ _ _ { stratified := true, composited := false }
    (by simp [Stratified]) (by simp [TestedSeparately])

/-! ## (c)(5) Sample containers identified -/

structure SampleLabel where
  materialName : Bool
  lotNumber    : Bool
  container    : Bool
  dateSampled  : Bool
  collector    : Bool
  deriving Repr

def SampleLabel.complete (l : SampleLabel) : Bool :=
  l.materialName && l.lotNumber && l.container && l.dateSampled && l.collector

def fullLabel : SampleLabel :=
  { materialName := true, lotNumber := true, container := true, dateSampled := true, collector := true }

/-- 211.84(c)(5) must not: a sample is never accepted for testing without a complete label. -/
theorem r211_84_c5_mustNot :
    NeverWithout (gatedStep SampleLabel.complete) Gated.Done (Gated.Complete SampleLabel.complete) :=
  gated_mustNot _

/-- 211.84(c)(5) must: a fully labelled sample is accepted for testing. -/
theorem r211_84_c5_must :
    DoesWhenAllowed (gatedStep SampleLabel.complete) () Gated.Done (Gated.Complete SampleLabel.complete) :=
  gated_must _

theorem r211_84_c5_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SampleLabel.complete) :=
  gated_doNothingFails _ fullLabel rfl

/-- A label missing the collector's name is not complete. -/
theorem r211_84_c5_missing_collector : SampleLabel.complete { fullLabel with collector := false } = false := rfl

/-! ## (c)(6) Sampled containers marked -/

structure ContainerMark where
  sampled         : Bool
  markedAsSampled : Bool
  deriving Repr

/-- Ready to go back to stock: unsampled, or sampled and marked. -/
def ContainerMark.okToReturn (c : ContainerMark) : Bool := !c.sampled || c.markedAsSampled

/-- 211.84(c)(6) must not: a sampled container never goes back without its "sampled" mark. -/
theorem r211_84_c6_mustNot :
    NeverWithout (gatedStep ContainerMark.okToReturn) Gated.Done (Gated.Complete ContainerMark.okToReturn) :=
  gated_mustNot _

/-- 211.84(c)(6) must: a marked container goes back. -/
theorem r211_84_c6_must :
    DoesWhenAllowed (gatedStep ContainerMark.okToReturn) () Gated.Done (Gated.Complete ContainerMark.okToReturn) :=
  gated_must _

theorem r211_84_c6_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ContainerMark.okToReturn) :=
  gated_doNothingFails _ { sampled := true, markedAsSampled := true } rfl

/-! ## (d)(2), (d)(3) Accepting a supplier's results in lieu of testing -/

/-- What the manufacturer has done before relying on the supplier's report or certificate. -/
structure InLieu where
  ownIdentityCheck  : Bool   -- (d)(2) a specific identity test; (d)(3) a visual identification
  supplierValidated : Bool   -- reliability established by validating the supplier's results
  validationCurrent : Bool   -- ... "at appropriate intervals" (the interval is the firm's to set)
  deriving Repr

def InLieu.ok (x : InLieu) : Bool := x.ownIdentityCheck && x.supplierValidated && x.validationCurrent

/-- 211.84(d)(2)/(d)(3) must not: a supplier's report is never accepted in lieu of testing unless
the manufacturer did its own identity check and the supplier's results are validated and current. -/
theorem r211_84_d2_mustNot :
    NeverWithout (gatedStep InLieu.ok) Gated.Done (Gated.Complete InLieu.ok) :=
  gated_mustNot _

/-- 211.84(d)(2)/(d)(3) must: with those in place, the report can be accepted. -/
theorem r211_84_d2_must :
    DoesWhenAllowed (gatedStep InLieu.ok) () Gated.Done (Gated.Complete InLieu.ok) :=
  gated_must _

theorem r211_84_d2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete InLieu.ok) :=
  gated_doNothingFails _ { ownIdentityCheck := true, supplierValidated := true, validationCurrent := true } rfl

/-! ## (d)(5), (d)(6) Lots at risk are examined before use -/

/-- A lot that someone has judged at risk (of filth or insects for (d)(5); of objectionable
microbes for (d)(6)) and whether the extra examination or test has been done. Deciding *whether*
a lot is at risk is a judgment; once it is flagged, the rule is hard. -/
structure AtRisk where
  atRisk   : Bool
  examined : Bool
  deriving Repr

def AtRisk.okToUse (x : AtRisk) : Bool := !x.atRisk || x.examined

/-- 211.84(d)(5)/(d)(6) must not: a lot flagged at risk is never used before it is examined. -/
theorem r211_84_d5_mustNot :
    NeverWithout (gatedStep AtRisk.okToUse) Gated.Done (Gated.Complete AtRisk.okToUse) :=
  gated_mustNot _

/-- 211.84(d)(5)/(d)(6) must: once examined, the lot can be used. -/
theorem r211_84_d5_must :
    DoesWhenAllowed (gatedStep AtRisk.okToUse) () Gated.Done (Gated.Complete AtRisk.okToUse) :=
  gated_must _

theorem r211_84_d5_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AtRisk.okToUse) :=
  gated_doNothingFails _ { atRisk := true, examined := true } rfl

end GmpRules.Part211.S211_84
