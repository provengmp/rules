import GmpRules.Core

/-!
# 21 CFR 211.132, 211.137, 211.150 and 211.196: the package, its date, and where it went

* 211.132: over-the-counter products are sold in tamper-evident packages that say so.
* 211.137: a product carries an expiration date that its stability testing supports.
* 211.150: the oldest approved stock ships first.
* 211.196: every shipment leaves a record that can find the lot again.
-/

namespace GmpRules.Part211.S211_132
open GmpRules

/-! ## 211.132: tamper-evident packages -/

/-- One retail package of an OTC drug product. `accessibleToPublic` is the regulation's own limit
on the duty (ProvenGMP baseline): the product is accessible to the public while held for sale. -/
structure OtcPackage where
  exemptKind         : Bool   -- dermatological, dentifrice, insulin, or lozenge
  accessibleToPublic : Bool   -- accessible to the public while held for sale (211.132(b)(1))
  tamperEvident      : Bool   -- an indicator or barrier that shows if it was opened
  distinctive        : Bool   -- by design, or by an identifying characteristic such as a logo
  hardCapsule        : Bool   -- a two-piece, hard gelatin capsule
  capsuleSealed      : Bool   -- sealed with an acceptable tamper-evident technology
  deriving Repr, DecidableEq

/-- 211.132(b): a covered product the public can reach while it is held for sale goes to retail only
in a tamper-evident, distinctive package (b)(1). A product the public cannot reach while it is held
for sale is outside (b)(1) (D14), because (b)(1)'s own words carry that limit. (b)(2) carries no such
limit: every covered two-piece hard gelatin capsule is sealed, wherever the product is held (D0). -/
def OtcPackage.ok (p : OtcPackage) : Bool :=
  p.exemptKind ||
    ((!p.accessibleToPublic || (p.tamperEvident && p.distinctive)) &&
     (!p.hardCapsule || p.capsuleSealed))

/-- 211.132(b) must not: a covered OTC product the public can reach while it is held for sale never
goes to retail without a tamper-evident, distinctive package, and a covered two-piece hard capsule
never goes to retail unsealed, accessible to the public or not. -/
theorem r211_132_b_mustNot :
    NeverWithout (gatedStep OtcPackage.ok) Gated.Done (Gated.Complete OtcPackage.ok) := gated_mustNot _
theorem r211_132_b_must :
    DoesWhenAllowed (gatedStep OtcPackage.ok) () Gated.Done (Gated.Complete OtcPackage.ok) := gated_must _
theorem r211_132_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete OtcPackage.ok) :=
  gated_doNothingFails _ ⟨false, true, true, true, false, false⟩ rfl

/-- A sealed bottle is not enough for a hard capsule: the capsule itself must be sealed too. -/
theorem capsule_needs_its_own_seal : OtcPackage.ok ⟨false, true, true, true, true, false⟩ = false := rfl

/-- D14: a product held for sale only behind a pharmacy counter passes without a tamper-evident
package, with no change control; the same product on an open shelf fails. -/
theorem behind_the_counter_outside_b :
    OtcPackage.ok ⟨false, false, false, false, false, false⟩ = true ∧
    OtcPackage.ok ⟨false, true, false, false, false, false⟩ = false := by decide

/-- (b)(2) has no accessibility limit: an unsealed two-piece hard capsule fails even behind the
counter, and passes there once the capsule is sealed. -/
theorem capsule_seal_applies_behind_the_counter :
    OtcPackage.ok ⟨false, false, false, false, true, false⟩ = false ∧
    OtcPackage.ok ⟨false, false, false, false, true, true⟩ = true := by decide

/-- The statement on the package about its tamper-evident features (211.132(c)). -/
structure TamperStatement where
  exemptKind          : Bool   -- crushable ammonia ampules or pressurized aerosols ((c)'s own exception)
  accessibleToPublic  : Bool   -- accessible to the public while held for sale
  carriesFeature      : Bool   -- the package carries any tamper-evident feature, including a capsule seal
  namesAllFeatures    : Bool   -- every feature, and any capsule seal
  prominent           : Bool
  survivesBreach      : Bool   -- still readable when the feature is broken or gone
  usesCharacteristic  : Bool   -- the feature uses a pattern, name, logo, or picture
  namesCharacteristic : Bool   -- and the statement refers to it
  deriving Repr, DecidableEq

/-- 211.132(c): every covered package carries a complete statement, except ammonia ampules and
pressurized aerosols, and except a package the public cannot reach while it is held for sale that
carries no tamper-evident feature at all, which has nothing to announce (D14). A package that
carries any feature, including a sealed capsule behind the counter, carries the statement. -/
def TamperStatement.ok (t : TamperStatement) : Bool :=
  t.exemptKind || (!t.accessibleToPublic && !t.carriesFeature) ||
    (t.namesAllFeatures && t.prominent && t.survivesBreach &&
      (!t.usesCharacteristic || t.namesCharacteristic))

/-- Behind the counter with no feature: nothing to announce. Behind the counter with sealed
capsules and no statement: fails. -/
theorem statement_follows_the_feature :
    TamperStatement.ok ⟨false, false, false, false, false, false, false, false⟩ = true ∧
    TamperStatement.ok ⟨false, false, true, false, false, false, false, false⟩ = false := by decide

theorem r211_132_c_mustNot :
    NeverWithout (gatedStep TamperStatement.ok) Gated.Done (Gated.Complete TamperStatement.ok) := gated_mustNot _
theorem r211_132_c_must :
    DoesWhenAllowed (gatedStep TamperStatement.ok) () Gated.Done (Gated.Complete TamperStatement.ok) := gated_must _
theorem r211_132_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete TamperStatement.ok) :=
  gated_doNothingFails _ ⟨false, true, true, true, true, true, true, true⟩ rfl

/-- A statement printed on the shrink band is lost with the band, so it does not count. -/
theorem statement_on_the_seal_fails :
    TamperStatement.ok ⟨false, true, true, true, true, false, true, true⟩ = false := rfl

/-- A petition for an exemption (211.132(d)). -/
structure Petition where
  citizenPetition  : Bool   -- in the form of 21 CFR 10.30
  productNamed     : Bool   -- (1) the drug, or the class and a list of its products
  reasons          : Bool   -- (2) the reasons the product cannot or need not comply
  alternativeSteps : Bool   -- (3) the alternative steps that protect the public
  otherJustifying  : Bool   -- (4) other information justifying an exemption
  deriving Repr, DecidableEq

def Petition.ok (p : Petition) : Bool :=
  p.citizenPetition && p.productNamed && p.reasons && p.alternativeSteps && p.otherJustifying

theorem r211_132_d_mustNot :
    NeverWithout (gatedStep Petition.ok) Gated.Done (Gated.Complete Petition.ok) := gated_mustNot _
theorem r211_132_d_must :
    DoesWhenAllowed (gatedStep Petition.ok) () Gated.Done (Gated.Complete Petition.ok) := gated_must _
theorem r211_132_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Petition.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-- A manufacturing change by which capsules are to be sealed (211.132(e)). -/
structure SealingChange where
  approvedNda : Bool   -- the product is sold under an approved new drug application
  fdaApproved : Bool   -- FDA has approved this change
  deriving Repr, DecidableEq

def SealingChange.ok (c : SealingChange) : Bool := !c.approvedNda || c.fdaApproved

theorem r211_132_e_mustNot :
    NeverWithout (gatedStep SealingChange.ok) Gated.Done (Gated.Complete SealingChange.ok) := gated_mustNot _
theorem r211_132_e_must :
    DoesWhenAllowed (gatedStep SealingChange.ok) () Gated.Done (Gated.Complete SealingChange.ok) := gated_must _
theorem r211_132_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SealingChange.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-! ## 211.137: expiration dating -/

/-- The classes of product that 211.137 treats differently. -/
inductive DatingClass where
  | ordinary
  | homeopathic             -- (e) exempt
  | allergenicNoPotency     -- (f) exempt: labeled "No U.S. Standard of Potency"
  | investigational         -- (g) exempt only while stability studies support it
  deriving Repr, DecidableEq

structure ExpiryLabel where
  cls                  : DatingClass
  supportedByStability : Bool   -- (a) the date, or the investigational product's use, rests on stability studies
  matchesStorage       : Bool   -- (b) the date holds for the storage conditions on the label
  reconstituted        : Bool   -- (c) to be reconstituted when dispensed
  dateBefore           : Bool   -- the date for the unreconstituted product
  dateAfter            : Bool   -- the date or period for the reconstituted product
  placedPer201_17      : Bool   -- (d)
  deriving Repr, DecidableEq

def ExpiryLabel.ok (l : ExpiryLabel) : Bool :=
  match l.cls with
  | .homeopathic | .allergenicNoPotency => true
  | .investigational => l.supportedByStability && (!l.reconstituted || l.dateAfter)
  | .ordinary =>
      l.dateBefore && l.supportedByStability && l.matchesStorage && l.placedPer201_17 &&
      (!l.reconstituted || l.dateAfter)

/-- 211.137 must not: a product is never labeled for sale without the expiration dating its class
requires. -/
theorem r211_137_mustNot :
    NeverWithout (gatedStep ExpiryLabel.ok) Gated.Done (Gated.Complete ExpiryLabel.ok) := gated_mustNot _
theorem r211_137_must :
    DoesWhenAllowed (gatedStep ExpiryLabel.ok) () Gated.Done (Gated.Complete ExpiryLabel.ok) := gated_must _
theorem r211_137_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ExpiryLabel.ok) :=
  gated_doNothingFails _ ⟨.ordinary, true, true, true, true, true, true⟩ rfl

/-- A date with no stability study behind it does not count as a date. -/
theorem unsupported_date_fails : ExpiryLabel.ok ⟨.ordinary, false, true, false, true, false, true⟩ = false := rfl
/-- A powder to be mixed with water needs a date for the mixed product too. -/
theorem mixed_product_needs_its_date : ExpiryLabel.ok ⟨.ordinary, true, true, true, true, false, true⟩ = false := rfl
/-- An investigational product gets its exemption only with stability studies behind it. -/
theorem investigational_needs_studies :
    ExpiryLabel.ok ⟨.investigational, false, false, false, false, false, false⟩ = false := rfl

/-! ## 211.150(a): oldest approved stock first -/

/-- Approved stock of one product, each lot by its age rank (a smaller number is older). -/
structure Stock where
  onHand     : List Nat
  shipped    : List Nat
  outOfOrder : Bool       -- a lot once shipped while an older approved lot stayed behind
  deriving Repr, DecidableEq

inductive StockEvent where
  | receive (lot : Nat)
  | ship (lot : Nat)
  deriving Repr

/-- A lot ships only if no older approved lot is on hand. -/
def stockStep (s : Stock) : StockEvent → Stock
  | .receive l => { s with onHand := l :: s.onHand }
  | .ship l =>
      if l ∈ s.onHand ∧ ∀ x ∈ s.onHand, l ≤ x then
        { onHand := s.onHand.erase l, shipped := l :: s.shipped,
          outOfOrder := s.outOfOrder || s.onHand.any (fun x => decide (x < l)) }
      else s

def OutOfOrder (s : Stock) : Prop := s.outOfOrder = true

/-- 211.150(a) must not: a lot never ships while an older approved lot is still on hand. -/
theorem r211_150_a_mustNot : NeverBecomes stockStep OutOfOrder := by
  intro s e good bad
  unfold OutOfOrder at good bad
  cases e with
  | receive l => exact good bad
  | ship l =>
      simp only [stockStep] at bad
      split at bad
      · next h =>
          simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at bad
          rcases bad with bad | ⟨x, hx, lt⟩
          · exact good bad
          · exact absurd (h.2 x hx) (by omega)
      · exact good bad

def Shipped (l : Nat) (s : Stock) : Prop := l ∈ s.shipped
def OldestOnHand (l : Nat) (s : Stock) : Prop := l ∈ s.onHand ∧ ∀ x ∈ s.onHand, l ≤ x

/-- 211.150(a) must: the oldest approved lot can ship. -/
theorem r211_150_a_must (l : Nat) : DoesWhenAllowed stockStep (.ship l) (Shipped l) (OldestOnHand l) := by
  intro s h _
  have ok : l ∈ s.onHand ∧ ∀ x ∈ s.onHand, l ≤ x := h
  simp only [stockStep, if_pos ok, Shipped, List.mem_cons, true_or]

theorem r211_150_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := StockEvent)) (.ship 1) (Shipped 1) (OldestOnHand 1) :=
  doNothing_fails_must _ _ _ ⟨[1], [], false⟩ (by simp [OldestOnHand]) (by simp [Shipped])

/-- With lots 1 and 2 on hand, lot 2 waits. -/
example : (stockStep ⟨[1, 2], [], false⟩ (.ship 2)).shipped = [] := by decide

/-! ## 211.196 and 211.150(b): the record that finds the lot again -/

/-- The record for one shipment. -/
structure DistributionRecord where
  nameAndStrength  : Bool
  dosageForm       : Bool
  consigneeName    : Bool
  consigneeAddress : Bool
  dateShipped      : Bool
  quantityShipped  : Bool
  lotNumber        : Bool   -- lot or control number
  qcuReleased      : Bool   -- the quality control unit released the lot (ProvenGMP baseline)
  deriving Repr, DecidableEq

/-- A shipment may go: its record is complete AND the lot was released by the quality control unit
(D2: no lot ships until the quality unit releases it; the same rule as 211.142(a)-ship). -/
def DistributionRecord.complete (r : DistributionRecord) : Bool :=
  r.nameAndStrength && r.dosageForm && r.consigneeName && r.consigneeAddress && r.dateShipped &&
  r.quantityShipped && r.lotNumber && r.qcuReleased

/-- 211.196 must not: nothing ships with any part of its distribution record missing, and nothing
ships that the quality control unit has not released. -/
theorem r211_196_mustNot :
    NeverWithout (gatedStep DistributionRecord.complete) Gated.Done (Gated.Complete DistributionRecord.complete) :=
  gated_mustNot _
theorem r211_196_must :
    DoesWhenAllowed (gatedStep DistributionRecord.complete) () Gated.Done
      (Gated.Complete DistributionRecord.complete) := gated_must _
theorem r211_196_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete DistributionRecord.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true, true⟩ rfl

/-- Without the lot number a recall cannot find the product, so the shipment waits. -/
theorem no_lot_number_no_shipment (r : DistributionRecord) (h : r.lotNumber = false) : r.complete = false := by
  simp [DistributionRecord.complete, h]

/-- A perfect record does not ship a lot the quality control unit has not released (D2). -/
theorem unreleased_lot_no_shipment (r : DistributionRecord) (h : r.qcuReleased = false) :
    r.complete = false := by
  simp [DistributionRecord.complete, h]

end GmpRules.Part211.S211_132
