import GmpRules.Core

/-!
# 21 CFR 701.20: body cleansers that are not soap

FDA treats a product as "soap" only when three things are all true: most of its nonvolatile matter
is an alkali salt of fatty acids, its cleaning power comes from those compounds, and it is labeled,
sold and represented only as soap. A body cleanser that misses even one of the three is a cosmetic,
and every cosmetic rule applies to it. One example the regulation names: a cleansing bar that is a
cosmetic carries an accurate statement of the bar's weight in avoirdupois pounds and ounces, shown
prominently and conspicuously.

The model has two parts:

* `classify`: the soap test, with every condition required (the word "only" in 701.20(a));
* a checklist gate for shipping a cleansing bar that is a cosmetic.
-/

namespace GmpRules.Part701.S701_20
open GmpRules

/-- The facts about a body-cleansing product that decide whether it is soap. -/
structure Cleanser where
  alkaliFattyAcidBulk  : Bool  -- the bulk of the nonvolatile matter is an alkali salt of fatty acids
  detergencyFromSalts  : Bool  -- its detergent properties come from those alkali-fatty acid compounds
  representedOnlyAsSoap : Bool -- labeled, sold, and represented only as soap
  deriving Repr, DecidableEq

inductive Kind where
  | soap
  | cosmetic
  deriving Repr, DecidableEq

/-- 701.20(a)-(b): soap only when all three conditions hold; otherwise a cosmetic. -/
def classify (c : Cleanser) : Kind :=
  if c.alkaliFattyAcidBulk && c.detergencyFromSalts && c.representedOnlyAsSoap then .soap else .cosmetic

/-- Missing any one condition makes the product a cosmetic. -/
theorem not_soap_is_cosmetic (c : Cleanser)
    (h : c.alkaliFattyAcidBulk = false ∨ c.detergencyFromSalts = false ∨ c.representedOnlyAsSoap = false) :
    classify c = .cosmetic := by
  unfold classify
  rcases h with h | h | h <;> simp [h]

/-- A true soap sold with cosmetic claims (for example "moisturizing") is not represented only as
soap, so it is a cosmetic. -/
example : classify { alkaliFattyAcidBulk := true, detergencyFromSalts := true,
                     representedOnlyAsSoap := false } = .cosmetic := by decide

/-- A synthetic-detergent bar is a cosmetic, however it is labeled. -/
example : classify { alkaliFattyAcidBulk := false, detergencyFromSalts := false,
                     representedOnlyAsSoap := true } = .cosmetic := by decide

/-- What the label of a cosmetic cleansing bar must carry before it ships (701.20(b)). -/
structure BarLabel where
  weightStated   : Bool  -- the label states the weight of the bar
  accurate       : Bool  -- the stated weight is accurate
  avoirdupois    : Bool  -- in avoirdupois pounds and ounces
  prominent      : Bool  -- prominently and conspicuously displayed, likely to be read at purchase
  deriving Repr, DecidableEq

def BarLabel.complete (l : BarLabel) : Bool :=
  l.weightStated && l.accurate && l.avoirdupois && l.prominent

/-- The shipping gate for a cosmetic cleansing bar. -/
abbrev BarShip := Gated BarLabel

/-- Must not: a cosmetic cleansing bar never ships without an accurate, prominent avoirdupois weight. -/
theorem r701_20_b_mustNot :
    NeverWithout (gatedStep BarLabel.complete) Gated.Done (Gated.Complete BarLabel.complete) :=
  gated_mustNot BarLabel.complete

/-- Must: a bar whose label carries that weight statement can ship. -/
theorem r701_20_b_must :
    DoesWhenAllowed (gatedStep BarLabel.complete) () Gated.Done (Gated.Complete BarLabel.complete) :=
  gated_must BarLabel.complete

/-- A site that never ships anything fails the must. -/
theorem r701_20_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete BarLabel.complete) :=
  gated_doNothingFails BarLabel.complete
    { weightStated := true, accurate := true, avoirdupois := true, prominent := true } rfl

/-- A bar whose weight is stated only in grams does not ship. -/
example : (gatedStep BarLabel.complete
    { checklist := { weightStated := true, accurate := true, avoirdupois := false, prominent := true },
      done := false } ()).done = false := by decide

end GmpRules.Part701.S701_20
