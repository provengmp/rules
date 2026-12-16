import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 210.2(c): when a phase 1 study drug has to follow Part 211

A drug made for a first, small (phase 1) study does not have to follow Part 211. The exemption ends for
good once that drug has been made available for a phase 2 or phase 3 study, or has been lawfully marketed.
The exemption can be lost while production is going on, so the model is an interlock.
-/

namespace GmpRules.S210_2
open GmpRules

/-- What is true about an investigational drug now. -/
structure StudyDrug where
  forPhase1        : Bool   -- this production is for a phase 1 study
  availablePhase23 : Bool   -- it has been made available for a phase 2 or phase 3 study
  marketed         : Bool   -- it has been lawfully marketed
  follows211       : Bool   -- production complies with Part 211
  deriving Repr, DecidableEq

/-- The exemption from Part 211. -/
def StudyDrug.exempt (d : StudyDrug) : Bool := d.forPhase1 && !d.availablePhase23 && !d.marketed

def StudyDrug.ok (d : StudyDrug) : Bool := d.follows211 || d.exempt

/-- 210.2(c) must not: the drug is never produced outside Part 211 without the exemption. -/
theorem r210_2_c_mustNot :
    NeverBecomes (interlockStep StudyDrug.ok) (Interlocked.RunningUnmet StudyDrug.ok) := interlock_mustNot _

/-- 210.2(c) must: a drug that follows Part 211, or is exempt, can be produced. -/
theorem r210_2_c_must :
    DoesWhenAllowed (interlockStep StudyDrug.ok) .start Interlocked.Running (Interlocked.Ready StudyDrug.ok) :=
  interlock_must _

theorem r210_2_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent StudyDrug)) .start Interlocked.Running
      (Interlocked.Ready StudyDrug.ok) := interlock_doNothingFails _ ⟨true, false, false, false⟩ rfl

/-- The day the drug is made available for phase 2, production outside Part 211 stops, even when it is
production for another phase 1 study. -/
theorem phase2_ends_exemption (s : Interlocked StudyDrug) :
    (interlockStep StudyDrug.ok s (.conditionBecomes ⟨true, true, false, false⟩)).running = false :=
  interlock_loss_stops _ _ _ rfl

/-! ## The exemption, once lost, is lost for good

The drug's history only grows: being made available for a phase 2 or 3 study, or being lawfully
marketed, can never be undone, and starting a new phase 1 study does not reset it. -/

/-- What has ever happened to the drug. -/
structure StudyHistory where
  availablePhase23 : Bool
  marketed         : Bool
  deriving Repr, DecidableEq

inductive HistEvent where
  | makeAvailablePhase23
  | market
  | startNewPhase1
  deriving Repr, DecidableEq

def histStep (h : StudyHistory) : HistEvent → StudyHistory
  | .makeAvailablePhase23 => { h with availablePhase23 := true }
  | .market               => { h with marketed := true }
  | .startNewPhase1       => h

/-- The phase 1 exemption is still available. -/
def StudyHistory.exemptionOpen (h : StudyHistory) : Bool := !h.availablePhase23 && !h.marketed

/-- 210.2(c) permanence: once the exemption is lost, no sequence of events (including a new phase 1
study) ever brings it back. -/
theorem exemption_lost_for_good :
    ∀ (h : StudyHistory) (es : List HistEvent), h.exemptionOpen = false →
      (run histStep h es).exemptionOpen = false
  | _, [], hh => hh
  | h, e :: es, hh => by
      apply exemption_lost_for_good (histStep h e) es
      cases e <;> simp_all [histStep, StudyHistory.exemptionOpen]

end GmpRules.S210_2
