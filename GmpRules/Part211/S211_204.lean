import GmpRules.Core

/-!
# 21 CFR 211.204 and 211.208: returned and salvaged drug products

A product that has left the firm's control comes back with an unknown history. A product that went
through a fire or a flood has a history that is known to be bad. The default for the first is to destroy
it unless it is proved good. For the second there is no way back to the market at all.
-/

namespace GmpRules.Part211.S211_204
open GmpRules

/-! ## 211.204: returned products -/

/-- One returned lot or part of a lot. -/
structure Returned where
  identifiedAndHeld : Bool   -- marked as returned, and held
  conditionsGood    : Bool   -- how it was held, stored and shipped is known, and casts no doubt
  provedGood        : Bool   -- examination, testing or other investigation proves it meets standards
  destroyed         : Bool
  restocked         : Bool
  deriving Repr, DecidableEq

inductive ReturnEvent where
  | markAndHold
  | restock
  | destroy
  deriving Repr

/-- It goes back to stock only when there is no doubt about it, or the doubt was answered by proof. -/
def returnStep (r : Returned) : ReturnEvent → Returned
  | .markAndHold => { r with identifiedAndHeld := true }
  | .restock =>
      if r.identifiedAndHeld && (r.conditionsGood || r.provedGood) && !r.destroyed then
        { r with restocked := true } else r
  | .destroy => if r.restocked then r else { r with destroyed := true }

def Restocked (r : Returned) : Prop := r.restocked = true
def NoDoubtLeft (r : Returned) : Prop :=
  r.identifiedAndHeld = true ∧ (r.conditionsGood = true ∨ r.provedGood = true)

/-- 211.204 must not: a returned product never goes back to stock unless it was identified and held, and
either nothing casts doubt on it or it was proved good. -/
theorem r211_204_mustNot : NeverWithout returnStep Restocked NoDoubtLeft := by
  intro r e notDone nowDone
  unfold Restocked at notDone nowDone
  cases e with
  | markAndHold => exact absurd nowDone notDone
  | restock =>
      simp only [returnStep] at nowDone
      split at nowDone
      · next h =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          exact ⟨h.1.1, h.1.2⟩
      · exact absurd nowDone notDone
  | destroy =>
      simp only [returnStep] at nowDone
      split at nowDone
      · exact absurd nowDone notDone
      · exact absurd nowDone notDone

def Destroyed (r : Returned) : Prop := r.destroyed = true
/-- There is doubt, and nothing has proved the product good. -/
def DoubtStands (r : Returned) : Prop :=
  r.conditionsGood = false ∧ r.provedGood = false ∧ r.restocked = false

/-- 211.204 must: a returned product whose doubt was not answered is destroyed. -/
theorem r211_204_must : DoesWhenAllowed returnStep .destroy Destroyed DoubtStands := by
  intro r h _
  simp [returnStep, h.2.2, Destroyed]

theorem r211_204_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := ReturnEvent)) .destroy Destroyed DoubtStands :=
  doNothing_fails_must _ _ _ ⟨true, false, false, false, false⟩ (by simp [DoubtStands]) (by simp [Destroyed])

def Held (r : Returned) : Prop := r.identifiedAndHeld = true

/-- 211.204 must: a returned product is marked as returned, and held. -/
theorem r211_204_hold_must : DoesWhenAllowed returnStep .markAndHold Held (fun _ => True) := by
  intro r _ _
  simp [returnStep, Held]

theorem r211_204_hold_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := ReturnEvent)) .markAndHold Held (fun _ => True) :=
  doNothing_fails_must _ _ _ ⟨false, false, false, false, false⟩ trivial (by simp [Held])

/-- Nobody knows how the customer stored it, and nobody tested it: it does not go back to stock. -/
theorem unknown_history_is_doubt :
    (returnStep ⟨true, false, false, false, false⟩ .restock).restocked = false := rfl

/-- The record of a returned product. -/
structure ReturnRecord where
  nameAndPotency  : Bool
  lotNumber       : Bool
  reason          : Bool
  quantity        : Bool
  dispositionDate : Bool
  disposition     : Bool
  deriving Repr, DecidableEq

def ReturnRecord.ok (r : ReturnRecord) : Bool :=
  r.nameAndPotency && r.lotNumber && r.reason && r.quantity && r.dispositionDate && r.disposition

theorem r211_204_record_mustNot :
    NeverWithout (gatedStep ReturnRecord.ok) Gated.Done (Gated.Complete ReturnRecord.ok) := gated_mustNot _
theorem r211_204_record_must :
    DoesWhenAllowed (gatedStep ReturnRecord.ok) () Gated.Done (Gated.Complete ReturnRecord.ok) := gated_must _
theorem r211_204_record_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReturnRecord.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true⟩ rfl

/-! ## 211.204: a return whose reason implicates other batches opens an investigation

"If the reason for a drug product being returned implicates associated batches, an appropriate
investigation shall be conducted in accordance with the requirements of § 211.192." The return case
records whether its reason implicates other batches. If it does, the case cannot be closed until an
investigation has been opened that names those batches; the investigation itself then runs through
the quality feedback loop (`FeedbackLoop.lean`): owner, due date, root cause, corrective action, and a
written decision by the quality control unit. -/

structure ReturnCase where
  assessed           : Bool   -- the reason for the return was assessed for other batches
  implicatesOthers   : Bool   -- the reason could also affect associated batches
  investigationOpen  : Bool   -- an investigation under 211.192 was opened
  coversAssociated   : Bool   -- the investigation names the associated batches
  closed             : Bool
  deriving Repr, DecidableEq

inductive CaseEvent where
  | assess (implicates : Bool)
  | openInvestigation
  | closeCase
  deriving Repr

/-- Nothing is closed before the reason is assessed, and a reason that implicates other batches
blocks closing until an investigation covering them is open. -/
def CaseOk (c : ReturnCase) : Bool :=
  c.assessed && (!c.implicatesOthers || (c.investigationOpen && c.coversAssociated))

def caseStep (c : ReturnCase) : CaseEvent → ReturnCase
  | .assess i         => if c.assessed then c else { c with assessed := true, implicatesOthers := i }
  | .openInvestigation =>
      if c.implicatesOthers then { c with investigationOpen := true, coversAssociated := true } else c
  | .closeCase        => if CaseOk c then { c with closed := true } else c

def CaseClosed (c : ReturnCase) : Prop := c.closed = true
def CaseReady (c : ReturnCase) : Prop := CaseOk c = true
def Implicated (c : ReturnCase) : Prop := c.implicatesOthers = true
def InvestigationOpened (c : ReturnCase) : Prop :=
  c.investigationOpen = true ∧ c.coversAssociated = true

/-- 211.204 must not: a return case is never closed before its reason is assessed, nor, when the
reason implicates associated batches, before an investigation covering those batches is open. -/
theorem r211_204_investigate_mustNot : NeverWithout caseStep CaseClosed CaseReady := by
  intro c e notC nowC
  unfold CaseClosed at notC nowC; unfold CaseReady
  cases e <;> simp only [caseStep] at nowC <;> (try split at nowC) <;> simp_all

/-- 211.204 must: when the reason implicates associated batches, the investigation is opened and
names them. -/
theorem r211_204_investigate_must :
    DoesWhenAllowed caseStep .openInvestigation InvestigationOpened Implicated := by
  intro c h _
  unfold Implicated at h
  simp [caseStep, h, InvestigationOpened]

/-- A system that never opens an investigation fails, however clear the trigger. -/
theorem r211_204_investigate_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := CaseEvent)) .openInvestigation InvestigationOpened Implicated :=
  doNothing_fails_must _ _ _ ⟨true, true, false, false, false⟩ rfl (by simp [InvestigationOpened])

/-- Seeing the trigger and opening nothing: the case stays open. -/
theorem trigger_ignored_stays_open :
    (run caseStep ⟨false, false, false, false, false⟩ [.assess true, .closeCase]).closed = false := by
  decide

/-! ## 211.208: salvaging after a disaster or accident -/

/-- A lot that was near a fire, flood, accident or equipment failure. -/
structure SalvageLot where
  improperStorage  : Bool   -- it was subjected to improper storage conditions
  inQuestion       : Bool   -- there is a question whether it was
  labEvidence      : Bool   -- (a) tests and assays show it meets all applicable standards
  premisesEvidence : Bool   -- (b) inspection shows that it and its packaging were not subjected to them
  looksAndSmells   : Bool   -- it looks, smells and tastes normal; supplemental evidence only
  recordKept       : Bool   -- name, lot number and disposition
  deriving Repr, DecidableEq

def SalvageLot.ok (l : SalvageLot) : Bool :=
  !l.improperStorage && (!l.inQuestion || (l.labEvidence && l.premisesEvidence)) && l.recordKept

/-- 211.208 must not: a lot never goes back to the market if it was subjected to improper conditions, or
while the question is open and either kind of evidence is missing. -/
theorem r211_208_mustNot :
    NeverWithout (gatedStep SalvageLot.ok) Gated.Done (Gated.Complete SalvageLot.ok) := gated_mustNot _
theorem r211_208_must :
    DoesWhenAllowed (gatedStep SalvageLot.ok) () Gated.Done (Gated.Complete SalvageLot.ok) := gated_must _
theorem r211_208_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SalvageLot.ok) :=
  gated_doNothingFails _ ⟨false, true, true, true, false, true⟩ rfl

/-- 211.208 records: for EVERY lot the section touches, whatever is done with it (back to market,
destroyed, or anything else), the record holds the product name, the lot number and the disposition.
Closing the lot's salvage case is the gated act, so a destroyed lot needs its record as much as a
salvaged one. -/
structure SalvageRecord where
  name        : Bool
  lotNumber   : Bool
  disposition : Bool
  deriving Repr, DecidableEq

def SalvageRecord.ok (r : SalvageRecord) : Bool := r.name && r.lotNumber && r.disposition

/-- 211.208 must not: no lot subject to the section has its disposition closed (salvaged, destroyed or
otherwise) without a record of its name, lot number and disposition. -/
theorem r211_208_record_mustNot :
    NeverWithout (gatedStep SalvageRecord.ok) Gated.Done (Gated.Complete SalvageRecord.ok) := gated_mustNot _
theorem r211_208_record_must :
    DoesWhenAllowed (gatedStep SalvageRecord.ok) () Gated.Done (Gated.Complete SalvageRecord.ok) := gated_must _
theorem r211_208_record_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SalvageRecord.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- No test result brings back a lot that went through improper conditions. -/
theorem abused_lot_never_returns (l : SalvageLot) (h : l.improperStorage = true) : l.ok = false := by
  simp [SalvageLot.ok, h]
/-- Passing the laboratory tests alone is not enough. -/
theorem lab_tests_alone_fail : SalvageLot.ok ⟨false, true, true, false, true, true⟩ = false := rfl
/-- Looking and smelling normal replaces neither kind of evidence. -/
theorem normal_look_is_not_evidence : SalvageLot.ok ⟨false, true, false, false, true, true⟩ = false := rfl

end GmpRules.Part211.S211_204
