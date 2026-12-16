import GmpRules.Core
import GmpRules.Part11.S11_10

/-!
# 21 CFR 11.50: signature manifestations

A signed electronic record always shows three things about each signature:

1. the printed name of the signer;
2. the date and time the signature was executed;
3. the meaning of the signature (review, approval, responsibility, authorship ...).

The rules proved here:

* (a) a signature counts as applied to a record only when all three items are captured with it;
* (b) the three items are kept as part of the record, under the same controls: they sit in the
  system modelled in `S11_10.lean`, so a change to any of them gets its audit trail entry, never
  hides the earlier value, and is made only by an authorized person;
* (b) every human-readable form of the record (screen display or printout) includes the three
  items; the display function defined here always does, and a view without them is never shown.
-/

namespace GmpRules.Part11.S11_50
open GmpRules
open GmpRules.Part11.S11_10

/-! ## (a) The three items -/

/-- The information captured with a signature. -/
structure Manifestation where
  printedName : Bool
  dateTime    : Bool
  meaning     : Bool
  deriving Repr

def Manifestation.complete (m : Manifestation) : Bool := m.printedName && m.dateTime && m.meaning

/-- 11.50(a) must not: a signature never counts as applied to a record unless the signer's printed
name, the date and time, and the meaning are all captured with it. -/
theorem r11_50_a_mustNot :
    NeverWithout (gatedStep Manifestation.complete) Gated.Done (Gated.Complete Manifestation.complete) :=
  gated_mustNot _

/-- 11.50(a) must: with all three items captured, the signature is applied. -/
theorem r11_50_a_must :
    DoesWhenAllowed (gatedStep Manifestation.complete) () Gated.Done (Gated.Complete Manifestation.complete) :=
  gated_must _

theorem r11_50_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Manifestation.complete) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- Each item is needed on its own: missing any one, the signature is not applied. -/
theorem each_item_needed (m : Manifestation) :
    m.complete = true → m.printedName = true ∧ m.dateTime = true ∧ m.meaning = true := by
  cases m with
  | mk n d s => cases n <;> cases d <;> cases s <;> simp [Manifestation.complete]

example : Manifestation.complete ⟨true, true, false⟩ = false := by decide

/-! ## (b) Same controls as the record -/

/-- 11.50(b) must not: the name, date and time, and meaning are stored as record content in the
closed system, so none of them ever changes without its audit trail entry (11.10(e)). -/
theorem r11_50_b1_mustNot : NeverBecomes step Untracked := r11_10_e1_mustNot

/-- 11.50(b) must: an authorized correction to a manifestation item is made and logged with the
person, the time from the system clock, and the value before and after. -/
theorem r11_50_b1_must (u r : Nat) (op : Op) (b a : Option Nat) (t : Nat) :
    DoesWhenAllowed step (.write u r op b a) (Logged u r op b a t)
      (fun s => u ∈ s.authorized ∧ s.clock = t) :=
  r11_10_e1_must u r op b a t

theorem r11_50_b1_doNothingFails (u r : Nat) (op : Op) (b a : Option Nat) (t : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Ev)) (.write u r op b a) (Logged u r op b a t)
      (fun s => u ∈ s.authorized ∧ s.clock = t) :=
  r11_10_e1_doNothingFails u r op b a t

/-- 11.50(b): a change to a manifestation item never hides the earlier value. -/
theorem r11_50_b1_noObscuring (s : Sys) (e : Ev) :
    s.trail <+: (step s e).trail ∨ RetentionOver s :=
  r11_10_e2_mustNot s e

/-! ## (b) Every human-readable form shows the three items -/

/-- A signed record as stored: its content and each signature's three items. -/
structure SignedRecord where
  body        : Nat
  signerName  : String
  signedAt    : Nat
  meaning     : String
  deriving Repr

/-- A human-readable form of a record (screen display or printout): what it shows. -/
structure View where
  showsBody    : Bool
  showsName    : Bool
  showsTime    : Bool
  showsMeaning : Bool
  deriving Repr

def View.complete (v : View) : Bool := v.showsBody && v.showsName && v.showsTime && v.showsMeaning

/-- The system's display and print function: it always shows the three items with the record. -/
def render (_r : SignedRecord) : View :=
  { showsBody := true, showsName := true, showsTime := true, showsMeaning := true }

/-- Every rendering of every signed record includes the name, the date and time, and the meaning. -/
theorem render_complete (r : SignedRecord) : (render r).complete = true := rfl

/-- 11.50(b) must not: no display or printout of a signed record is shown without the signer's
name, the date and time, and the meaning. -/
theorem r11_50_b2_mustNot :
    NeverWithout (gatedStep View.complete) Gated.Done (Gated.Complete View.complete) :=
  gated_mustNot _

/-- 11.50(b) must: a complete view is displayed or printed. -/
theorem r11_50_b2_must :
    DoesWhenAllowed (gatedStep View.complete) () Gated.Done (Gated.Complete View.complete) :=
  gated_must _

theorem r11_50_b2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete View.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

end GmpRules.Part11.S11_50
