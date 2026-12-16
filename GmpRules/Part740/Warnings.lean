import GmpRules.Core
import GmpRules.Vocab700

/-!
# 21 CFR Part 740: cosmetic product warning statements

Part 740 says when a cosmetic's label must carry a warning, what the warning says, and how it is
printed. For a firm, every section becomes one hard rule at the shipping door: **a cosmetic ships
only when its label carries every warning Part 740 requires of it, printed as 740.2 requires**.
Each pair's "must" side says a correctly labeled product can actually ship, so a firm that ships
nothing does not pass by doing nothing.

One shared model, `Product`, holds what Part 740 asks about a cosmetic and its label. Each section
defines what "allowed to ship" means; the gate is the generic checklist gate of `Core.lean`.
`all_sections_consistent` shows that one gate can obey every section at once.

The words are those of 700.3 (`Vocab700`): a cosmetic product is a finished cosmetic. Nothing here
borrows the drug ideas of Part 211 (no quality control unit, no batch release).
-/

namespace GmpRules.Part740.Warnings
open GmpRules

/-- A cosmetic and its label, as far as Part 740 cares. Every field defaults to "no", so an example
names only what matters to it. Sizes are whole numbers in exact units: letter height in 1/64 inch,
net contents in 1/100 ounce, propellant share in tenths of a percent. -/
structure Product where
  -- 740.1(a): the firm's own decision that a warning is necessary or appropriate
  hazardWarningNeeded   : Bool := false
  hazardWarningOnLabel  : Bool := false
  -- 740.2: how every warning statement on the label is printed
  hasWarning            : Bool := false   -- the label carries at least one warning statement
  boldOnContrast        : Bool := false   -- bold type on a contrasting background
  smallestLetter64ths   : Nat  := 0       -- the smallest letter or number in any warning, in 1/64 inch
  fdaSmallLabelMethod   : Bool := false   -- FDA established an alternative by regulation (740.2(b)) and the label follows it
  -- 740.10: safety substantiation
  safetySubstantiated   : Bool := false   -- every ingredient and the finished product, before marketing
  safetyWarningOnPDP    : Bool := false   -- "Warning—The safety of this product has not been determined." on the principal display panel
  historyOfUse          : Bool := false
  substantiatedBeforeNewInfo : Bool := false
  newInfoShowsHazard    : Bool := false
  adequateStudiesUnderway : Bool := false
  -- 740.11: self-pressurized containers
  pressurized           : Bool := false   -- self-pressurized container, expelled under pressure
  pressureWarning       : Bool := false   -- the (a)(1) warning, changed only as (a)(2)-(4) allow
  hydrocarbonPropellant : Bool := false   -- propellant is wholly or partly a halocarbon or a hydrocarbon
  inhalationWarning     : Bool := false   -- the (b)(1) warning
  foamOrCream           : Bool := false
  propellantPermille    : Nat  := 0       -- propellant share of the container, in tenths of a percent
  propellantBarrier     : Bool := false   -- a physical barrier stops the propellant escaping in use
  meteredValve          : Bool := false   -- releases a measured amount with each actuation
  netHundredthsOz       : Nat  := 0       -- net quantity of contents, in 1/100 oz
  -- 740.12: feminine deodorant sprays
  feminineSpray         : Bool := false   -- labeling represents or suggests use in the female genital area or all over the body
  feminineCaution       : Bool := false   -- the 740.12(b) caution, every sentence except possibly the 8-inch one
  eightInchSentence     : Bool := false   -- "Spray at least 8 inches from skin."
  liquefiedGasPropellant : Bool := false  -- expelled contents contain a liquefied gas propellant
  hygieneOrMedicalWords : Bool := false   -- "hygiene", "hygienic", similar words, or words suggesting medical usefulness
  -- 740.17: foaming detergent bath products
  foamingBath           : Bool := false
  adultsOnlyLabel       : Bool := false   -- labeled as intended for use exclusively by adults
  bathCaution           : Bool := false   -- the 740.17(b) caution
  safeUseDirections     : Bool := false   -- directions for safe use the firm judged adequate
  -- 740.18: hair dyes with 2,4-diaminoanisole or its sulfate
  hairDye               : Bool := false
  diaminoanisole        : Bool := false   -- 4-methoxy-m-phenylenediamine or its sulfate
  cancerWarningPDP      : Bool := false   -- the 740.18(a) warning on the principal display panel
  cancerWarningLabeling : Bool := false   -- and on any labeling accompanying the product
  -- 740.19: suntanning preparations
  suntanning            : Bool := false
  containsSunscreen     : Bool := false
  sunWarning            : Bool := false   -- the 740.19 warning, in the labeling
  deriving Repr, DecidableEq

/-- A plain cosmetic to which no warning section applies: the witness that every gate can open. -/
def plain : Product := {}

/-! ## 740.1(a): a warning whenever the firm finds one necessary or appropriate -/

/-- Once the firm has decided a warning is needed, the label carries it. -/
def ok740_1 (p : Product) : Bool := !p.hazardWarningNeeded || p.hazardWarningOnLabel

/-- The firm-defined rule, for ANY decision the firm makes: a product the firm judged to need a
warning never ships without it. -/
theorem r740_1_settled (p : Product) (h : p.hazardWarningNeeded = true) (n : p.hazardWarningOnLabel = false) :
    ok740_1 p = false := by simp [ok740_1, h, n]

/-! ## 740.2: how warnings are printed -/

/-- The metric: no letter or number in a warning is under 1/16 inch (4/64 inch). -/
def TallEnough (smallest64ths : Nat) : Prop := 4 ≤ smallest64ths

instance (n : Nat) : Decidable (TallEnough n) := by unfold TallEnough; infer_instance

/-- 3/64 inch is under 1/16 inch. -/
theorem three_64ths_too_small : ¬ TallEnough 3 := by decide

/-- Every warning on the label is in bold type on a contrasting background, and at least 1/16 inch
high unless FDA has set an alternative for small labels by regulation and the label follows it. -/
def ok740_2 (p : Product) : Bool :=
  !p.hasWarning || (p.boldOnContrast && (decide (TallEnough p.smallestLetter64ths) || p.fdaSmallLabelMethod))

/-- A small label does not excuse small type on the firm's own say-so: only an FDA regulation does. -/
theorem small_type_needs_fda_method :
    ok740_2 { hasWarning := true, boldOnContrast := true, smallestLetter64ths := 3 } = false := by decide

/-- A petition to FDA under 740.2(b) (or 740.1(b)). -/
structure Petition where
  toDocketsManagement : Bool   -- submitted to the Dockets Management Staff
  part10Form          : Bool   -- in the form established in 21 CFR part 10
  deriving Repr, DecidableEq

def Petition.ok (p : Petition) : Bool := p.toDocketsManagement && p.part10Form

theorem r740_2_b_mustNot :
    NeverWithout (gatedStep Petition.ok) Gated.Done (Gated.Complete Petition.ok) := gated_mustNot _
theorem r740_2_b_must :
    DoesWhenAllowed (gatedStep Petition.ok) () Gated.Done (Gated.Complete Petition.ok) := gated_must _
theorem r740_2_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Petition.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-! ## 740.10: safety substantiated before shipping; the warning is a labeling rule only (D13) -/

/-- 740.10(b): the exemption for a product with a history of use whose safety new, inconclusive
information has questioned. All three conditions are needed. -/
def newInfoExemption (p : Product) : Bool :=
  p.historyOfUse && p.substantiatedBeforeNewInfo && !p.newInfoShowsHazard && p.adequateStudiesUnderway

/-- 740.10(a), the labeling rule: a product that is not substantiated carries the warning on its
principal display panel, unless the 740.10(b) exemption applies. This rule only decides whether
the label is misbranded; it never decides whether the product may ship. -/
def ok740_10_label (p : Product) : Bool :=
  p.safetySubstantiated || p.safetyWarningOnPDP || newInfoExemption p

/-- What lets a product ship (ProvenGMP baseline): its safety, and each ingredient's,
is substantiated. Nothing else. Since MoCRA an unsubstantiated cosmetic is adulterated whatever its
label says (21 U.S.C. 361(g)). The 740.10(b) conditions only excuse the warning statement, and
740.10(c) says they are no exemption from the adulteration provisions, so they are not on this
list either. -/
def ok740_10_ship (p : Product) : Bool := p.safetySubstantiated

/-- The 740.10 shipping gate: the product may ship AND its label obeys the labeling rule. -/
def ok740_10 (p : Product) : Bool := ok740_10_ship p && ok740_10_label p

/-- 740.10(a), the firm-defined rule (D0 baseline): nothing is marketed before its safety is
substantiated. -/
def ok740_10_substantiated (p : Product) : Bool := p.safetySubstantiated

/-- Ongoing studies alone do not excuse the warning (740.10(b)(2)): when the new information shows a
hazard, an unsubstantiated product with no warning fails the labeling rule, even with a history of
use, earlier substantiation and adequate studies under way. -/
theorem hazard_ends_exemption :
    ok740_10_label
      { historyOfUse := true, substantiatedBeforeNewInfo := true, newInfoShowsHazard := true,
        adequateStudiesUnderway := true } = false := by decide

/-- The same product without the hazard flag is excused from the warning, so it is the hazard alone
that ends the exemption above. -/
example :
    ok740_10_label
      { historyOfUse := true, substantiatedBeforeNewInfo := true, newInfoShowsHazard := false,
        adequateStudiesUnderway := true } = true := by decide

/-- D13: the warning is never permission to ship. An unsubstantiated product that carries the
warning, with no 740.10(b) exemption, stays at the door. -/
theorem warning_is_not_permission :
    ok740_10 { safetyWarningOnPDP := true, hasWarning := true, boldOnContrast := true,
               smallestLetter64ths := 4 } = false := by decide

/-- Every product that passes the shipping gate also obeys the labeling rule. -/
theorem ship_obeys_label (p : Product) (h : ok740_10 p = true) : ok740_10_label p = true := by
  simp only [ok740_10, Bool.and_eq_true] at h
  exact h.2

/-! ## 740.11: self-pressurized containers -/

def ok740_11_a (p : Product) : Bool := !p.pressurized || p.pressureWarning

/-- 740.11(b)(2): the four products that do not need the inhalation warning. -/
def inhalationExempt (p : Product) : Bool :=
  (p.foamOrCream && decide (p.propellantPermille < 100)) || p.propellantBarrier ||
  (p.meteredValve && decide (p.netHundredthsOz < 200)) || decide (p.netHundredthsOz < 50)

def ok740_11_b (p : Product) : Bool :=
  !(p.pressurized && p.hydrocarbonPropellant) || p.inhalationWarning || inhalationExempt p

/-- A foam with exactly 10 percent propellant is not exempt: the limit is "less than 10 percent". -/
theorem ten_percent_foam_needs_warning :
    ok740_11_b { pressurized := true, hydrocarbonPropellant := true, foamOrCream := true,
                 propellantPermille := 100, netHundredthsOz := 500 } = false := by decide

/-- A half-ounce can is not under half an ounce. -/
theorem half_ounce_is_not_exempt :
    ok740_11_b { pressurized := true, hydrocarbonPropellant := true, netHundredthsOz := 50 } = false := by
  decide

/-! ## 740.12: feminine deodorant sprays -/

/-- The full caution; the 8-inch sentence may be left out only when the expelled contents hold no
liquefied gas propellant. -/
def ok740_12_b (p : Product) : Bool :=
  !p.feminineSpray || (p.feminineCaution && (p.eightInchSentence || !p.liquefiedGasPropellant))

/-- No "hygiene" words and no words suggesting medical usefulness. -/
def ok740_12_c (p : Product) : Bool := !p.feminineSpray || !p.hygieneOrMedicalWords

theorem eight_inch_sentence_needed_with_propellant :
    ok740_12_b { feminineSpray := true, feminineCaution := true, liquefiedGasPropellant := true } = false := by
  decide

/-! ## 740.17: foaming detergent bath products -/

def ok740_17 (p : Product) : Bool :=
  !p.foamingBath || p.adultsOnlyLabel || (p.bathCaution && p.safeUseDirections)

/-- The caution without directions for safe use does not ship. -/
theorem caution_without_directions_fails :
    ok740_17 { foamingBath := true, bathCaution := true } = false := by decide

/-! ## 740.18: hair dyes with 2,4-diaminoanisole -/

/-- Any hair dye containing either ingredient (740.18(b)) carries the warning on the principal
display panel AND on any accompanying labeling, printed as 740.2 requires. -/
def ok740_18 (p : Product) : Bool :=
  !(p.hairDye && p.diaminoanisole) || (p.cancerWarningPDP && p.cancerWarningLabeling && ok740_2 p)

theorem panel_alone_is_not_enough :
    ok740_18 { hairDye := true, diaminoanisole := true, cancerWarningPDP := true, hasWarning := true,
               boldOnContrast := true, smallestLetter64ths := 4 } = false := by decide

/-! ## 740.19: suntanning preparations -/

def ok740_19 (p : Product) : Bool := !(p.suntanning && !p.containsSunscreen) || p.sunWarning

/-! ## The shipping gates: must, must not, do nothing -/

theorem r740_1_mustNot : NeverWithout (gatedStep ok740_1) Gated.Done (Gated.Complete ok740_1) := gated_mustNot _
theorem r740_1_must : DoesWhenAllowed (gatedStep ok740_1) () Gated.Done (Gated.Complete ok740_1) := gated_must _
theorem r740_1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok740_1) :=
  gated_doNothingFails _ plain rfl

theorem r740_2_mustNot : NeverWithout (gatedStep ok740_2) Gated.Done (Gated.Complete ok740_2) := gated_mustNot _
theorem r740_2_must : DoesWhenAllowed (gatedStep ok740_2) () Gated.Done (Gated.Complete ok740_2) := gated_must _
theorem r740_2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok740_2) :=
  gated_doNothingFails _ { hasWarning := true, boldOnContrast := true, smallestLetter64ths := 4 } rfl

/-- 740.10(a)-2 must not: nothing ships unless the labeling rule holds (substantiated, warning on
the principal display panel, or all three 740.10(b) conditions). The shipping gate is stricter
still: see `r740_10_ship_mustNot`. -/
theorem r740_10_mustNot :
    NeverWithout (gatedStep ok740_10) Gated.Done (Gated.Complete ok740_10_label) := by
  intro g e nd d
  have h := gated_mustNot ok740_10 g e nd d
  unfold Gated.Complete at h ⊢
  exact ship_obeys_label _ h

/-- D13 must not: nothing ships unless its safety is substantiated. Neither the warning nor the
740.10(b) conditions ever open the gate. -/
theorem r740_10_ship_mustNot :
    NeverWithout (gatedStep ok740_10) Gated.Done (Gated.Complete ok740_10_ship) := by
  intro g e nd d
  have h := gated_mustNot ok740_10 g e nd d
  unfold Gated.Complete at h ⊢
  simp only [ok740_10, Bool.and_eq_true] at h
  exact h.1

/-- 740.10(a)-2 must: a substantiated product with a lawful label ships. -/
theorem r740_10_must : DoesWhenAllowed (gatedStep ok740_10) () Gated.Done (Gated.Complete ok740_10) := gated_must _
theorem r740_10_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok740_10) :=
  gated_doNothingFails _ { safetySubstantiated := true } rfl

theorem r740_10_substantiated_mustNot :
    NeverWithout (gatedStep ok740_10_substantiated) Gated.Done (Gated.Complete ok740_10_substantiated) :=
  gated_mustNot _
theorem r740_10_substantiated_must :
    DoesWhenAllowed (gatedStep ok740_10_substantiated) () Gated.Done (Gated.Complete ok740_10_substantiated) :=
  gated_must _
theorem r740_10_substantiated_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok740_10_substantiated) :=
  gated_doNothingFails _ { safetySubstantiated := true } rfl

theorem r740_11_a_mustNot : NeverWithout (gatedStep ok740_11_a) Gated.Done (Gated.Complete ok740_11_a) := gated_mustNot _
theorem r740_11_a_must : DoesWhenAllowed (gatedStep ok740_11_a) () Gated.Done (Gated.Complete ok740_11_a) := gated_must _
theorem r740_11_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok740_11_a) :=
  gated_doNothingFails _ { pressurized := true, pressureWarning := true } rfl

theorem r740_11_b_mustNot : NeverWithout (gatedStep ok740_11_b) Gated.Done (Gated.Complete ok740_11_b) := gated_mustNot _
theorem r740_11_b_must : DoesWhenAllowed (gatedStep ok740_11_b) () Gated.Done (Gated.Complete ok740_11_b) := gated_must _
theorem r740_11_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok740_11_b) :=
  gated_doNothingFails _ { pressurized := true, hydrocarbonPropellant := true, inhalationWarning := true } rfl

theorem r740_12_b_mustNot : NeverWithout (gatedStep ok740_12_b) Gated.Done (Gated.Complete ok740_12_b) := gated_mustNot _
theorem r740_12_b_must : DoesWhenAllowed (gatedStep ok740_12_b) () Gated.Done (Gated.Complete ok740_12_b) := gated_must _
theorem r740_12_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok740_12_b) :=
  gated_doNothingFails _ { feminineSpray := true, feminineCaution := true, eightInchSentence := true } rfl

theorem r740_12_c_mustNot : NeverWithout (gatedStep ok740_12_c) Gated.Done (Gated.Complete ok740_12_c) := gated_mustNot _
theorem r740_12_c_must : DoesWhenAllowed (gatedStep ok740_12_c) () Gated.Done (Gated.Complete ok740_12_c) := gated_must _
theorem r740_12_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok740_12_c) :=
  gated_doNothingFails _ { feminineSpray := true } rfl

theorem r740_17_mustNot : NeverWithout (gatedStep ok740_17) Gated.Done (Gated.Complete ok740_17) := gated_mustNot _
theorem r740_17_must : DoesWhenAllowed (gatedStep ok740_17) () Gated.Done (Gated.Complete ok740_17) := gated_must _
theorem r740_17_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok740_17) :=
  gated_doNothingFails _ { foamingBath := true, bathCaution := true, safeUseDirections := true } rfl

theorem r740_18_mustNot : NeverWithout (gatedStep ok740_18) Gated.Done (Gated.Complete ok740_18) := gated_mustNot _
theorem r740_18_must : DoesWhenAllowed (gatedStep ok740_18) () Gated.Done (Gated.Complete ok740_18) := gated_must _
theorem r740_18_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok740_18) :=
  gated_doNothingFails _ { hairDye := true, diaminoanisole := true, cancerWarningPDP := true,
                           cancerWarningLabeling := true, hasWarning := true, boldOnContrast := true,
                           smallestLetter64ths := 4 } rfl

theorem r740_19_mustNot : NeverWithout (gatedStep ok740_19) Gated.Done (Gated.Complete ok740_19) := gated_mustNot _
theorem r740_19_must : DoesWhenAllowed (gatedStep ok740_19) () Gated.Done (Gated.Complete ok740_19) := gated_must _
theorem r740_19_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok740_19) :=
  gated_doNothingFails _ { suntanning := true, sunWarning := true } rfl

/-- A product meeting all three 740.10(b) conditions has a lawful label without the warning: the
exemption excuses the warning statement, which is all 740.10(b) does. -/
example : ok740_10_label { historyOfUse := true, substantiatedBeforeNewInfo := true,
                           adequateStudiesUnderway := true } = true := by decide

/-- D13 and 740.10(c): the 740.10(b) conditions are never permission to ship. A product that meets
all three but whose safety is not now substantiated stays at the door. -/
theorem exemption_is_not_permission :
    ok740_10 { historyOfUse := true, substantiatedBeforeNewInfo := true,
               adequateStudiesUnderway := true } = false := by decide

/-- Every Part 740 check at once. -/
def allOk (p : Product) : Bool :=
  ok740_1 p && ok740_2 p && ok740_10_substantiated p && ok740_10 p && ok740_11_a p && ok740_11_b p &&
  ok740_12_b p && ok740_12_c p && ok740_17 p && ok740_18 p && ok740_19 p

/-- One label can satisfy every section at once, even for a product several sections reach (a
pressurized suntanning foam with a hydrocarbon propellant): the sections never contradict each other. -/
theorem all_sections_consistent :
    allOk { hasWarning := true, boldOnContrast := true, smallestLetter64ths := 4,
            safetySubstantiated := true, pressurized := true, pressureWarning := true,
            hydrocarbonPropellant := true, inhalationWarning := true, suntanning := true,
            sunWarning := true } = true := by decide

end GmpRules.Part740.Warnings
