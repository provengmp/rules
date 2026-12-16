import GmpRules.Core
import GmpRules.Part211.Labeling

/-!
# A finding OPENS an investigation

Several sections say that something "shall be investigated" when a check finds trouble:

* 211.125(c): a label count outside its limit, "in accordance with § 211.192";
* 211.170(b): "Any evidence of reserve sample deterioration shall be investigated in accordance with
  § 211.192."

The closing side (an investigation closes only with a complete written record) is proved in
`LotRelease.lean` (211.192). This file proves the OPENING side: the moment a check finds trouble, an
investigation is opened in the same act. A firm that sees the trouble and opens nothing fails here.
-/

namespace GmpRules.Part211.Trigger
open GmpRules

/-- One check (a label count, a yearly look at reserve samples) and what followed it. -/
structure Check where
  done              : Bool   -- the check was carried out
  troubleFound      : Bool   -- it found trouble (out of limit, deterioration)
  investigationOpen : Bool   -- an investigation has been opened for it
  deriving Repr, DecidableEq

/-- Carrying out the check. The event carries what the check found. Trouble opens an investigation
in the same act. -/
def checkStep (c : Check) (found : Bool) : Check :=
  { done := true, troubleFound := c.troubleFound || found,
    investigationOpen := c.investigationOpen || found }

/-- Trouble found and no investigation opened: the case the regulation forbids. -/
def Uninvestigated (c : Check) : Prop := c.troubleFound = true ∧ c.investigationOpen = false

/-- Must not: trouble is never found without an investigation opened for it. -/
theorem trigger_mustNot : NeverBecomes checkStep Uninvestigated := by
  intro c found good bad
  unfold Uninvestigated at good bad
  simp only [checkStep, Bool.or_eq_true, Bool.or_eq_false_iff] at bad
  obtain ⟨h1, h2, h3⟩ := bad
  rcases h1 with h1 | h1
  · exact good ⟨h1, h2⟩
  · simp_all

def Opened (c : Check) : Prop := c.investigationOpen = true

/-- Must: a check that finds trouble opens an investigation. -/
theorem trigger_must : DoesWhenAllowed checkStep true Opened (fun _ => True) := by
  intro c _ _
  simp [checkStep, Opened]

/-- A system that never opens anything fails the must. -/
theorem trigger_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Bool)) true Opened (fun _ => True) :=
  doNothing_fails_must _ _ _ ⟨false, false, false⟩ trivial (by simp [Opened])

/-! ## 211.125(c): a label count outside its limit -/

/-- What the label count finds: trouble when the count is outside the limit. -/
def labelCountFinding (r : Labeling.Reconciliation) : Bool := !decide (Labeling.WithinLabelLimit r)

/-- 211.125(c): counting labels that are outside the limit opens an investigation. -/
theorem r211_125_c_count_opens (c : Check) (r : Labeling.Reconciliation)
    (out : ¬ Labeling.WithinLabelLimit r) :
    (checkStep c (labelCountFinding r)).investigationOpen = true := by
  simp [checkStep, labelCountFinding, out]

/-- 1,000 labels issued, 990 accounted for, limit 2: the count opens an investigation. -/
example : (checkStep ⟨false, false, false⟩ (labelCountFinding ⟨1000, 970, 15, 5, 2, false, false⟩)).investigationOpen
    = true := by decide

/-! ## 211.170(b): reserve-sample deterioration -/

/-- 211.170(b): a yearly look that sees deterioration opens an investigation. -/
theorem r211_170_b_deterioration_opens (c : Check) :
    (checkStep c true).investigationOpen = true := by
  simp [checkStep]

end GmpRules.Part211.Trigger
