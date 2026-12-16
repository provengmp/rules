import GmpRules.Core

/-!
# Food vocabulary, 21 CFR 117.3

The words of 117.3 serve Part 117 (human food). Several differ from the drug vocabulary of 210.3
in ways that change what a rule covers, so food rules are written in these words:

* **Food** includes raw materials and ingredients (210.3 has "component" and "drug product"
  instead).
* **Lot** is only "the food produced during a period of time and identified by an establishment's
  specific code"; there is no "batch" at all, and no "uniform character and quality" condition.
* **Quality control operation** is a planned and systematic *procedure*, not a unit of people:
  there is no "quality control unit" in Part 117.
* **Qualified individual** is a person, employee or not, with the education, training or
  experience for their duties; a **preventive controls qualified individual** adds training in
  risk-based preventive controls or equivalent job experience.
* The size tests that bring a facility into, or out of, the preventive-controls subparts are
  numbers, so they are written here as tests: **small business**, **very small business**,
  **qualified end-user** and **qualified facility**. The dollar lines are "adjusted for inflation",
  so they are parameters: every theorem holds for whatever adjusted figure applies in a given year.
-/

namespace GmpRules.Vocab117

/-! ## Acid foods -/

/-- 117.3: acid or acidified foods have an equilibrium pH of 4.6 or below. pH is given in
hundredths (4.6 = 460) so the line is exact. -/
def AcidFood (pHHundredths : Nat) : Bool := decide (pHHundredths ≤ 460)

/-- A pH of exactly 4.6 is acid; 4.61 is not. -/
example : AcidFood 460 = true ∧ AcidFood 461 = false := by decide

/-! ## Full-time equivalent employees and small business -/

/-- 117.3: full-time equivalent employees are the hours of salary or wages paid to employees of the
business and all its affiliates and subsidiaries, divided by 2,080, rounded DOWN. -/
def fte (paidHours : Nat) : Nat := paidHours / 2080

/-- 117.3: a small business employs fewer than 500 full-time equivalent employees, counting its
subsidiaries and affiliates. -/
def SmallBusiness (paidHoursAllAffiliates : Nat) : Bool := decide (fte paidHoursAllAffiliates < 500)

/-- Rounding is down: 499.99 full-time equivalents is 499, so the business is small. -/
example : fte (500 * 2080 - 1) = 499 ∧ SmallBusiness (500 * 2080 - 1) = true := by decide

/-- Exactly 500 full-time equivalents is not small. -/
example : SmallBusiness (500 * 2080) = false := by decide

/-! ## Very small business -/

/-- 117.3: a very small business averages LESS than the threshold ($1,000,000, adjusted for
inflation) per year over the 3 years before the applicable calendar year, in sales of human food
plus the market value of human food made, packed or held without sale (for example, held for a
fee), counting subsidiaries and affiliates. Amounts are whole dollars; the three yearly totals are
summed and compared with three times the threshold, which is the same as comparing the average. -/
structure FoodYear where
  sales          : Nat   -- sales of human food, all subsidiaries and affiliates
  heldWithoutSale : Nat  -- market value of human food made, packed or held without sale
  deriving Repr, DecidableEq

def FoodYear.total (y : FoodYear) : Nat := y.sales + y.heldWithoutSale

def VerySmallBusiness (threshold : Nat) (y1 y2 y3 : FoodYear) : Bool :=
  decide (y1.total + y2.total + y3.total < 3 * threshold)

/-- Food held for a fee counts toward the line, not only food sold: a business whose sales alone are
under the line can still be over it, for ANY threshold, once the value it holds for a fee is added. -/
theorem held_for_fee_counts (threshold sales held : Nat)
    (hSales : sales < threshold) (hTotal : sales + held ≥ threshold) :
    VerySmallBusiness threshold ⟨sales, 0⟩ ⟨sales, 0⟩ ⟨sales, 0⟩ = true ∧
    VerySmallBusiness threshold ⟨sales, held⟩ ⟨sales, held⟩ ⟨sales, held⟩ = false := by
  have h1 : sales + 0 + (sales + 0) + (sales + 0) < 3 * threshold := by omega
  have h2 : ¬ (sales + held + (sales + held) + (sales + held) < 3 * threshold) := by omega
  exact ⟨decide_eq_true h1, decide_eq_false h2⟩

/-- An average of exactly the threshold is not "less than" it. -/
example : VerySmallBusiness 1000000 ⟨1000000, 0⟩ ⟨1000000, 0⟩ ⟨1000000, 0⟩ = false := by decide

/-- $600,000 of sales plus $500,000 held for a fee, each year, is over $1,000,000. -/
example : VerySmallBusiness 1000000 ⟨600000, 500000⟩ ⟨600000, 500000⟩ ⟨600000, 500000⟩ = false := by
  decide

/-! ## Qualified end-user -/

/-- Who bought the food. -/
inductive Buyer where
  | consumer            -- a consumer; a business is never a consumer here
  | restaurantOrRetail  -- a restaurant or retail food establishment (as 1.227 defines them)
  | otherBusiness
  deriving Repr, DecidableEq

/-- 117.3: a qualified end-user is a consumer, or a restaurant or retail food establishment that
is (1) in the same State or Indian reservation as the selling facility, or not more than 275 miles
from it, AND (2) buying the food to sell directly to consumers there. Both parts are needed. -/
def QualifiedEndUser (b : Buyer) (sameStateOrReservation : Bool) (miles : Nat)
    (buysForDirectSale : Bool) : Bool :=
  match b with
  | .consumer => true
  | .restaurantOrRetail => (sameStateOrReservation || decide (miles ≤ 275)) && buysForDirectSale
  | .otherBusiness => false

/-- A restaurant 275 miles away in another State qualifies; at 276 miles it does not. -/
example : QualifiedEndUser .restaurantOrRetail false 275 true = true ∧
          QualifiedEndUser .restaurantOrRetail false 276 true = false := by decide

/-- A nearby store that resells to another business is not a qualified end-user. -/
example : QualifiedEndUser .restaurantOrRetail true 10 false = false := by decide

/-! ## Qualified facility -/

/-- The three-year averages that decide whether a facility is a qualified facility, counting the
sales of every subsidiary and affiliate. Whole dollars, summed over the 3 years before the
applicable calendar year. -/
structure ThreeYearSales where
  toQualifiedEndUsers : Nat   -- food made, packed or held there and sold to qualified end-users
  toAllOthers         : Nat   -- food sold by the facility to all other purchasers
  allFoodSold         : Nat   -- all food sold
  deriving Repr, DecidableEq

/-- 117.3: a qualified facility is a very small business, OR a facility for which BOTH hold:
(1) its sales to qualified end-users exceeded its sales to everyone else, and (2) all food sold
averaged less than the threshold ($500,000, adjusted for inflation). `isVerySmall` is the result of
`VerySmallBusiness`; `threshold` is the adjusted $500,000 line, so the 3-year sum is compared with
three times it. -/
def QualifiedFacility (isVerySmall : Bool) (threshold : Nat) (s : ThreeYearSales) : Bool :=
  isVerySmall ||
    (decide (s.toQualifiedEndUsers > s.toAllOthers) && decide (s.allFoodSold < 3 * threshold))

/-- Selling mostly to qualified end-users is not enough on its own: total sales must also be under
the line, for ANY threshold. -/
theorem direct_sales_alone_not_enough (threshold : Nat) (s : ThreeYearSales)
    (h : s.allFoodSold ≥ 3 * threshold) : QualifiedFacility false threshold s = false := by
  simp only [QualifiedFacility, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

/-- A very small business is always a qualified facility, whatever its sales pattern. -/
theorem very_small_is_qualified (threshold : Nat) (s : ThreeYearSales) :
    QualifiedFacility true threshold s = true := by
  simp [QualifiedFacility]

/-! ## Correction and corrective action -/

/-- 117.3 separates a **correction** (identify and fix a problem during production) from the fuller
**corrective action** procedure, which also reduces the chance it recurs, evaluates all affected
food for safety, and keeps affected food out of commerce. -/
structure Response where
  problemFixed            : Bool
  recurrenceReduced       : Bool
  affectedFoodEvaluated   : Bool
  affectedFoodHeldBack    : Bool
  deriving Repr, DecidableEq

def Response.isCorrection (r : Response) : Bool := r.problemFixed

def Response.isCorrectiveAction (r : Response) : Bool :=
  r.problemFixed && r.recurrenceReduced && r.affectedFoodEvaluated && r.affectedFoodHeldBack

/-- Every corrective action includes a correction, but a correction alone is not a corrective
action. -/
theorem correctiveAction_includes_correction (r : Response) (h : r.isCorrectiveAction = true) :
    r.isCorrection = true := by
  simp only [Response.isCorrectiveAction, Bool.and_eq_true] at h
  exact h.1.1.1

example : Response.isCorrectiveAction ⟨true, false, true, true⟩ = false := by decide

end GmpRules.Vocab117
