import GmpRules.Core
import GmpRules.Vocab11

/-!
# 21 CFR 11.2: when an electronic record or signature may replace paper

* (a) A record kept but not submitted: an electronic record (or electronic signature) replaces the
  paper one only when every requirement of Part 11 is met.
* (b) A record submitted to FDA: the same, AND the document type is one FDA's public docket
  No. 92S-0251 lists as accepted electronically, to a receiving unit the docket names.
* (b)(2) A document sent electronically to a receiving unit the docket does not name is not
  official, so the paper form must go with it.
-/

namespace GmpRules.Part11.S11_2
open GmpRules

/-! ## (a) Records kept, not submitted -/

/-- What must hold before an electronic record counts in place of the paper record. -/
structure KeptRecord where
  part11Met : Bool   -- every applicable Part 11 control is in place for this record's system
  deriving Repr

def KeptRecord.complete (k : KeptRecord) : Bool := k.part11Met

/-- 11.2(a) must not: an electronic record never counts in place of paper unless Part 11 is met. -/
theorem r11_2_a_mustNot :
    NeverWithout (gatedStep KeptRecord.complete) Gated.Done (Gated.Complete KeptRecord.complete) :=
  gated_mustNot _

/-- 11.2(a) must: once Part 11 is met, the electronic record counts in place of paper. -/
theorem r11_2_a_must :
    DoesWhenAllowed (gatedStep KeptRecord.complete) () Gated.Done (Gated.Complete KeptRecord.complete) :=
  gated_must _

theorem r11_2_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete KeptRecord.complete) :=
  gated_doNothingFails _ { part11Met := true } rfl

/-! ## (b) Records submitted to FDA -/

/-- An electronic submission. -/
structure Submission where
  part11Met        : Bool  -- (b)(1)
  typeInDocket     : Bool  -- (b)(2) the document type is listed in docket 92S-0251 as accepted electronically
  unitInDocket     : Bool  -- (b)(2) the receiving unit it goes to is named in the docket
  paperAccompanies : Bool  -- the paper form goes with the electronic record
  deriving Repr

/-- The electronic form counts as the official submission (paper not needed). -/
def Submission.electronicOfficial (s : Submission) : Bool :=
  s.part11Met && s.typeInDocket && s.unitInDocket

/-- 11.2(b) must not: an electronic submission never stands in place of paper unless Part 11 is met
and the docket lists both the document type and the receiving unit. -/
theorem r11_2_b_mustNot :
    NeverWithout (gatedStep Submission.electronicOfficial) Gated.Done
      (Gated.Complete Submission.electronicOfficial) :=
  gated_mustNot _

/-- 11.2(b) must: when all three hold, the electronic submission stands in place of paper. -/
theorem r11_2_b_must :
    DoesWhenAllowed (gatedStep Submission.electronicOfficial) () Gated.Done
      (Gated.Complete Submission.electronicOfficial) :=
  gated_must _

theorem r11_2_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done
      (Gated.Complete Submission.electronicOfficial) :=
  gated_doNothingFails _
    { part11Met := true, typeInDocket := true, unitInDocket := true, paperAccompanies := false } rfl

/-! ## (b)(2) Paper must accompany an electronic record sent to a unit the docket does not name -/

/-- The submission may be sent: either it is officially electronic, or its paper form goes with it. -/
def Submission.maySend (s : Submission) : Bool :=
  s.electronicOfficial || s.paperAccompanies

/-- 11.2(b)(2) must not: nothing goes to a receiving unit the docket does not name as electronic
only; the paper form always goes with it. -/
theorem r11_2_b2_mustNot :
    NeverWithout (gatedStep Submission.maySend) Gated.Done (Gated.Complete Submission.maySend) :=
  gated_mustNot _

/-- 11.2(b)(2) must: with the paper form attached, the submission goes. -/
theorem r11_2_b2_must :
    DoesWhenAllowed (gatedStep Submission.maySend) () Gated.Done (Gated.Complete Submission.maySend) :=
  gated_must _

theorem r11_2_b2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Submission.maySend) :=
  gated_doNothingFails _
    { part11Met := true, typeInDocket := true, unitInDocket := false, paperAccompanies := true } rfl

/-- Worked example: electronic only, to a unit the docket does not name, cannot be sent. -/
example : Submission.maySend
    { part11Met := true, typeInDocket := true, unitInDocket := false, paperAccompanies := false } = false := by
  decide

end GmpRules.Part11.S11_2
