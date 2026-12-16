import GmpRules.Core

/-!
# 21 CFR 117.93, 117.95 and 117.110: holding, by-products for animal food, and defect action levels

Three short sections at the end of the food GMP (Part 117, Subpart B).

* **117.93** (storage and transportation) is a judgment: the conditions must protect the food, and the
  firm sets them. Nothing is proved here for it.
* **117.95** covers human food by-products held for distribution as animal food. Three hard rules are
  proved as checklist gates (`Gated` in `Core.lean`): a by-product is placed in holding only when it is
  accurately identified; it is distributed only with labeling that names it by its common or usual
  name; and, when the facility transports it or arranges the transport, it is loaded only into a
  shipping container or bulk vehicle that was examined before use.
* **117.110(b)** forbids blending a lot whose defects make it adulterated with another lot, and says the
  blend is adulterated whatever its final defect level. The gate refuses such a blend, and
  `blend_adulterated_regardless` proves that a blend with an adulterated input is adulterated for ANY
  final defect level.
-/

namespace GmpRules.Part117.Holding
open GmpRules

/-! ## 117.95(a)(3): accurately identified during holding -/

/-- A by-product lot about to be placed in holding for distribution as animal food. -/
structure HoldPlacement where
  identified       : Bool  -- the container or area shows what the by-product is
  identityAccurate : Bool  -- and that identification matches what is actually in it
  deriving Repr, DecidableEq

def HoldPlacement.ok (h : HoldPlacement) : Bool := h.identified && h.identityAccurate

/-- Must not: no by-product is placed in holding without an accurate identification. -/
theorem r117_95_a3_mustNot :
    NeverWithout (gatedStep HoldPlacement.ok) Gated.Done (Gated.Complete HoldPlacement.ok) :=
  gated_mustNot HoldPlacement.ok

/-- Must: an accurately identified by-product can be placed in holding. -/
theorem r117_95_a3_must :
    DoesWhenAllowed (gatedStep HoldPlacement.ok) () Gated.Done (Gated.Complete HoldPlacement.ok) :=
  gated_must HoldPlacement.ok

/-- A plant that never holds any by-product fails the must. -/
theorem r117_95_a3_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete HoldPlacement.ok) :=
  gated_doNothingFails HoldPlacement.ok ⟨true, true⟩ rfl

/-- A tote labeled "okara" that actually holds bakery waste is not accurately identified. -/
example : HoldPlacement.ok ⟨true, false⟩ = false := by decide

/-! ## 117.95(b): labeling with the common or usual name when distributed -/

/-- The labeling on, or travelling with, a by-product shipment. -/
structure ByProductLabel where
  present          : Bool  -- labeling is affixed to the by-product or accompanies it
  commonOrUsualName : Bool -- it identifies the by-product by its common or usual name
  deriving Repr, DecidableEq

def ByProductLabel.ok (l : ByProductLabel) : Bool := l.present && l.commonOrUsualName

/-- Must not: no by-product is distributed without labeling that names it by its common or usual name. -/
theorem r117_95_b_mustNot :
    NeverWithout (gatedStep ByProductLabel.ok) Gated.Done (Gated.Complete ByProductLabel.ok) :=
  gated_mustNot ByProductLabel.ok

theorem r117_95_b_must :
    DoesWhenAllowed (gatedStep ByProductLabel.ok) () Gated.Done (Gated.Complete ByProductLabel.ok) :=
  gated_must ByProductLabel.ok

theorem r117_95_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ByProductLabel.ok) :=
  gated_doNothingFails ByProductLabel.ok ⟨true, true⟩ rfl

/-- A shipment labeled only "feed" does not name the by-product, so it does not leave. -/
example : ByProductLabel.ok ⟨true, false⟩ = false := by decide

/-! ## 117.95(c): containers and bulk vehicles examined before use -/

/-- A shipping container (tote, drum, tub) or bulk vehicle about to be loaded with by-product. -/
structure Conveyance where
  facilityResponsible : Bool  -- the facility transports the by-product itself or arranges the transport
  examined            : Bool  -- the container or vehicle was examined before this use
  notASource          : Bool  -- the examination found it would not contaminate the by-product
  deriving Repr, DecidableEq

/-- Loading may go ahead: the facility is not responsible for transport (the buyer collects with its
own vehicle), or the conveyance was examined and found fit. -/
def Conveyance.ok (c : Conveyance) : Bool := !c.facilityResponsible || (c.examined && c.notASource)

/-- Must not: when the facility transports or arranges transport, nothing is loaded into a container
or vehicle that was not examined before use and found fit. -/
theorem r117_95_c_mustNot :
    NeverWithout (gatedStep Conveyance.ok) Gated.Done (Gated.Complete Conveyance.ok) :=
  gated_mustNot Conveyance.ok

theorem r117_95_c_must :
    DoesWhenAllowed (gatedStep Conveyance.ok) () Gated.Done (Gated.Complete Conveyance.ok) :=
  gated_must Conveyance.ok

theorem r117_95_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Conveyance.ok) :=
  gated_doNothingFails Conveyance.ok ⟨true, true, true⟩ rfl

/-- A hired tanker that nobody looked into before loading is refused. -/
example : Conveyance.ok ⟨true, false, true⟩ = false := by decide

/-- An examined tanker with residue of a cleaning chemical is refused too. -/
example : Conveyance.ok ⟨true, true, false⟩ = false := by decide

/-! ## 117.110(b): no blending away a defect -/

/-- A lot of food, as far as defect action levels go. -/
structure Lot where
  adulterated : Bool  -- its defects are at a level that renders it adulterated
  defectLevel : Nat   -- its measured defect level, in whatever unit the commodity uses
  deriving Repr, DecidableEq

/-- What a blend of two lots IS, under 117.110(b): adulterated if either input was, whatever the final
defect level turns out to be. -/
def blendResult (a b : Lot) (finalLevel : Nat) : Lot :=
  { adulterated := a.adulterated || b.adulterated, defectLevel := finalLevel }

/-- A blend with an adulterated input is adulterated, for ANY final defect level. -/
theorem blend_adulterated_regardless (a b : Lot) (finalLevel : Nat) (h : a.adulterated = true) :
    (blendResult a b finalLevel).adulterated = true := by
  simp [blendResult, h]

/-- The two lots someone proposes to blend. -/
structure BlendPair where
  first  : Lot
  second : Lot
  deriving Repr, DecidableEq

/-- A blend may go ahead only when neither lot is adulterated by its defects. -/
def BlendPair.ok (p : BlendPair) : Bool := !p.first.adulterated && !p.second.adulterated

/-- Must not: no lot adulterated by its defects is ever blended with another lot. -/
theorem r117_110_b_mustNot :
    NeverWithout (gatedStep BlendPair.ok) Gated.Done (Gated.Complete BlendPair.ok) :=
  gated_mustNot BlendPair.ok

/-- Must: two lots that are not adulterated can be blended. -/
theorem r117_110_b_must :
    DoesWhenAllowed (gatedStep BlendPair.ok) () Gated.Done (Gated.Complete BlendPair.ok) :=
  gated_must BlendPair.ok

theorem r117_110_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete BlendPair.ok) :=
  gated_doNothingFails BlendPair.ok ⟨⟨false, 2⟩, ⟨false, 3⟩⟩ rfl

/-- Diluting a lot over the action level into nine clean lots, to a final level of zero, still gives
adulterated food. -/
example : (blendResult ⟨true, 40⟩ ⟨false, 0⟩ 0).adulterated = true := by decide

end GmpRules.Part117.Holding
