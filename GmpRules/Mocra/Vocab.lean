import GmpRules.Core

/-!
# MoCRA vocabulary: the cosmetics statute's own words (21 U.S.C. 364, 364h, 364i)

The Modernization of Cosmetics Regulation Act of 2022 (MoCRA) added its own definitions to the
Federal Food, Drug, and Cosmetic Act. They sit beside the regulation's words in `Vocab700` and
differ from them in ways that matter:

* **Cosmetic product.** 700.3(b) means a *finished* cosmetic. 21 U.S.C. 364(2) means "a preparation
  of cosmetic ingredients with a qualitatively and quantitatively set composition for use in a
  finished product": one fixed formula. Two shades of one lipstick with different colors are two
  cosmetic products under MoCRA (364c(c)(4)(B) lets one listing cover both).
* **Facility.** Not defined in 700.3. MoCRA's facility manufactures or processes cosmetic products
  distributed in the United States, and eight kinds of establishment are left out (salons,
  retailers, hospitals, and others), each with its own "unless".
* **Responsible person.** Not in 700.3. The manufacturer, packer or distributor named on the label.
  Most MoCRA duties fall on this person, not on the facility.
* **Adverse event / serious adverse event.** Not in 700.3 at all; Part 211 has no equivalent
  either (drug adverse events are governed by other parts).
* **Small business** (364h). Exempt from FDA's cosmetic GMP rule (364b) and from registration and
  listing (364c), and from nothing else.
* **Drug-cosmetics** (364i). A product that is also a drug is outside MoCRA's cosmetic duties.

Nothing here borrows the drug ideas of Part 211 (no quality control unit, no batch release).
-/

namespace GmpRules.Mocra

/-! ## Adverse events (364(1), 364(5)) -/

/-- The outcomes listed in 364(5)(A). -/
inductive Outcome where
  | death | lifeThreatening | hospitalization | disability | birthDefect | infection | disfigurement
  deriving Repr, DecidableEq

/-- An event reported to the responsible person. Every field defaults to "no". -/
structure Event where
  /-- health-related, adverse, and associated with use of a cosmetic product (364(1)) -/
  healthRelated         : Bool := false
  outcomes              : List Outcome := []
  /-- the change in appearance is what the product is meant to do (364(5)(A)(vii) "other than as intended") -/
  disfigurementIntended : Bool := false
  /-- reasonable medical judgment says an intervention was needed to prevent an outcome (364(5)(B)) -/
  interventionNeeded    : Bool := false
  deriving Repr, DecidableEq

/-- An adverse event (364(1)). -/
def Event.adverse (e : Event) : Bool := e.healthRelated

/-- Whether one outcome makes the event serious. Disfigurement counts unless it is the intended effect. -/
def seriousOutcome (e : Event) : Outcome → Bool
  | .disfigurement => !e.disfigurementIntended
  | _ => true

/-- A serious adverse event (364(5)): an adverse event with any listed outcome, or one that needed
a medical or surgical intervention to prevent such an outcome. -/
def Event.serious (e : Event) : Bool :=
  e.healthRelated && (e.outcomes.any (seriousOutcome e) || e.interventionNeeded)

/-- An infection is serious: MoCRA lists it outright. -/
theorem infection_is_serious :
    ({ healthRelated := true, outcomes := [.infection] } : Event).serious = true := by decide

/-- A hair color that changes the hair as intended is not "disfigurement". -/
theorem intended_change_is_not_disfigurement :
    ({ healthRelated := true, outcomes := [.disfigurement], disfigurementIntended := true } : Event).serious
      = false := by decide

/-- An event that needed a doctor's intervention to prevent a listed outcome is serious, even if
the outcome never happened. -/
theorem prevented_outcome_is_serious :
    ({ healthRelated := true, interventionNeeded := true } : Event).serious = true := by decide

/-- Every serious adverse event is an adverse event. -/
theorem serious_is_adverse (e : Event) (h : e.serious = true) : e.adverse = true := by
  unfold Event.serious at h
  unfold Event.adverse
  cases hh : e.healthRelated
  · rw [hh, Bool.false_and] at h
    exact absurd h (by decide)
  · rfl

/-! ## Facility (364(3)) -/

/-- The kinds of establishment 364(3)(B) names, and everything else. -/
inductive Kind where
  | salon | retailer | healthCare | publicHealthNonprofit | complimentary | tradeShow
  | researchOnly | labelPackHoldOnly | other
  deriving Repr, DecidableEq

/-- An establishment. -/
structure Establishment where
  kind                    : Kind := .other
  /-- manufactures or processes cosmetic products distributed in the United States -/
  manufacturesOrProcesses : Bool := false
  /-- salon: manufactures or processes cosmetic products at that location -/
  makesOnSite             : Bool := false
  /-- retailer: manufactures or processes cosmetic products that are not sold directly to consumers there -/
  makesNotSoldOnSite      : Bool := false
  /-- fills product containers with a cosmetic product (never mere "packaging", 364(3)(C)) -/
  fillsContainers         : Bool := false
  deriving Repr, DecidableEq

/-- Whether an establishment is a MoCRA facility. -/
def Establishment.isFacility (x : Establishment) : Bool :=
  match x.kind with
  | .salon             => x.manufacturesOrProcesses && x.makesOnSite
  | .retailer          => x.manufacturesOrProcesses && x.makesNotSoldOnSite
  | .healthCare | .publicHealthNonprofit | .complimentary | .tradeShow | .researchOnly => false
  | .labelPackHoldOnly => x.fillsContainers
  | .other             => x.manufacturesOrProcesses

/-- A packager that fills containers with a cosmetic is a facility: filling is not "packaging". -/
theorem filler_is_facility :
    ({ kind := .labelPackHoldOnly, fillsContainers := true } : Establishment).isFacility = true := by decide

/-- A salon that mixes its own product on site is a facility. -/
theorem salon_that_makes_is_facility :
    ({ kind := .salon, manufacturesOrProcesses := true, makesOnSite := true } : Establishment).isFacility
      = true := by decide

/-! ## Small business (364h) and drug-cosmetics (364i) -/

/-- A responsible person or facility, as 364h sees it. `avgUsSales` is the average gross annual
U.S. cosmetic sales over the previous 3 years, in dollars. -/
structure Firm where
  avgUsSales        : Nat := 0
  /-- makes or processes a 364h(b) product: eye-area, injected, for internal use, or altering
  appearance for more than 24 hours without consumer removal -/
  highRiskProducts  : Bool := false
  deriving Repr, DecidableEq

/-- 364h(a): a small business. `limit` is $1,000,000 adjusted for inflation, a parameter because
the adjustment changes. -/
def Firm.small (limit : Nat) (f : Firm) : Bool := decide (f.avgUsSales < limit) && !f.highRiskProducts

/-- MoCRA's duties on a responsible person or facility. -/
inductive Duty where
  | adverseEvents        -- 364a
  | gmp                  -- 364b (once FDA writes the rule)
  | registrationListing  -- 364c
  | substantiation       -- 364d
  | contactLabel         -- 364e(a)
  | recordsAccess        -- 364f
  | recall               -- 364g
  deriving Repr, DecidableEq

/-- 364h: a small business is exempt from 364b and 364c, and from nothing else. -/
def smallExempt : Duty → Bool
  | .gmp => true
  | .registrationListing => true
  | _ => false

/-- Whether a duty binds, for a product that is or is not also a drug (364i(a) exempts drug-cosmetics
from every duty listed here; 364i(b) keeps the duties for a facility's other, non-drug cosmetics,
which is why this is decided product by product). -/
def binds (limit : Nat) (f : Firm) (alsoDrug : Bool) (d : Duty) : Bool :=
  !alsoDrug && !(f.small limit && smallExempt d)

/-- A small business still reports serious adverse events (364a), for any inflation limit. -/
theorem small_business_reports_adverse_events (limit : Nat) (f : Firm) :
    binds limit f false .adverseEvents = true := by simp [binds, smallExempt]

/-- A small business still substantiates safety (364d), for any inflation limit. -/
theorem small_business_substantiates (limit : Nat) (f : Firm) :
    binds limit f false .substantiation = true := by simp [binds, smallExempt]

/-- A firm that makes any 364h(b) product is never a small business, however small its sales. -/
theorem high_risk_never_small (limit : Nat) (f : Firm) (h : f.highRiskProducts = true) :
    f.small limit = false := by simp [Firm.small, h]

/-- A product that is also a drug is outside every MoCRA duty listed here (364i(a)). -/
theorem drug_cosmetic_outside (limit : Nat) (f : Firm) (d : Duty) : binds limit f true d = false := by
  simp [binds]

/-- 364a(e)(1): years an adverse event record is kept: 6, or 3 for a small business (whose
definition already excludes the 364h(b) products). -/
def aeRetentionYears (limit : Nat) (f : Firm) : Nat := if f.small limit then 3 else 6

/-- An eye-area product maker keeps adverse event records 6 years, whatever its sales. -/
theorem high_risk_keeps_six (limit : Nat) (f : Firm) (h : f.highRiskProducts = true) :
    aeRetentionYears limit f = 6 := by simp [aeRetentionYears, high_risk_never_small limit f h]

end GmpRules.Mocra
