import GmpRules.Core

/-!
# Cosmetics vocabulary, 21 CFR 700.3

The words of 700.3 serve Parts 700, 701 and 740. Each differs from the drug vocabulary of 210.3
in a way that changes what a rule covers, so cosmetics rules are written in these words and never
in the drug words (there is no quality control unit, batch release or "component" in the drug
sense here).

* A **cosmetic product** is a *finished* cosmetic (210.3 has no matching term; its "drug product"
  is a finished dosage form).
* An **ingredient** is any single chemical or mixture used as a component in manufacture
  (210.3 splits "component" into active and inactive ingredients; 700.3 does not).
* **Commercial distribution** of a product means more than $1,000 a year in gross sales.
* **Packaging** includes changing the immediate container or the label, but not other labeling.
* A **reportable experience** is an alleged injury reported to the firm, unless a *filed* screening
  procedure found it unfounded or spurious.
-/

namespace GmpRules.Vocab700

/-- 700.3(i): a product is in commercial distribution when its annual gross sales are MORE than
$1,000. Amounts are in cents so the line is exact. -/
def InCommercialDistribution (annualGrossSalesCents : Nat) : Bool :=
  decide (annualGrossSalesCents > 100000)

/-- Exactly $1,000 a year is not commercial distribution; one cent more is. -/
theorem thousand_dollars_is_not_commercial :
    InCommercialDistribution 100000 = false ∧ InCommercialDistribution 100001 = true := by
  decide

/-- 700.3(o): distribution outside the making establishment (sales, free samples, or market
tests) counts once it exceeds $1,000 in cost of goods. Free samples count. -/
structure OutsideDistribution where
  forSale        : Nat   -- cost of goods, in cents
  freeSamples    : Nat
  marketTesting  : Nat

/-- 700.3(o): the total that is compared with $1,000. -/
def OutsideDistribution.total (d : OutsideDistribution) : Nat :=
  d.forSale + d.freeSamples + d.marketTesting

/-- 700.3(o): a system of commercial distribution exists above $1,000 in cost of goods. -/
def OutsideDistribution.isSystem (d : OutsideDistribution) : Bool :=
  decide (d.total > 100000)

/-- Free samples alone can make a system of commercial distribution. -/
theorem free_samples_count : (OutsideDistribution.isSystem ⟨0, 100001, 0⟩) = true := by decide

/-- 700.3(l): what was changed at a point in distribution. -/
inductive Change where
  | fillContainer
  | labelContainer
  | changeImmediateContainer
  | changeLabel
  | changeOtherLabeling
  deriving Repr, DecidableEq

/-- 700.3(l): packaging is filling or labeling the container, including changing the immediate
container or the label, but not changing other labeling. -/
def IsPackaging : Change → Bool
  | .changeOtherLabeling => false
  | _ => true

/-- Changing only other labeling (for example an insert) is not packaging; relabeling is. -/
theorem other_labeling_is_not_packaging :
    IsPackaging .changeOtherLabeling = false ∧ IsPackaging .changeLabel = true := by decide

/-- 700.3(c)-(d): a flavor or fragrance is used SOLELY to impart a taste or an odor. A substance
that also does something else (preserves, colors, treats) is not "fragrance" under this
definition. -/
def IsFragrance (impartsOdor otherFunction : Bool) : Bool := impartsOdor && !otherFunction

/-- A substance that both scents and preserves is not a fragrance. -/
theorem dual_use_is_not_fragrance : IsFragrance true true = false := by decide

/-- 700.3(p): a screening procedure counts only when it is on file with FDA and open to public
inspection, designed to find a reasonable basis that the injury did not occur with the product,
and open to FDA audit (an audit, if done, showing it is applied consistently and does not
disregard reportable information). -/
structure ScreeningProcedure where
  onFileWithFda        : Bool
  designedForBasis     : Bool
  auditable            : Bool
  auditFindingsClean   : Bool  -- true when no audit was done, or the audit was clean
  deriving Repr, DecidableEq

/-- 700.3(p): a filed screening procedure. -/
def ScreeningProcedure.filed (p : ScreeningProcedure) : Bool :=
  p.onFileWithFda && p.designedForBasis && p.auditable && p.auditFindingsClean

/-- 700.3(q): one experience reported to the firm. -/
structure Experience where
  allergicOrInjury     : Bool
  allegedFromUse       : Bool  -- use as labeled, customary or foreseeable, or misuse
  reportedToFirm       : Bool  -- by the affected person or anyone with factual knowledge
  foundUnfounded       : Bool  -- someone concluded it was unfounded or spurious
  procedure            : ScreeningProcedure

/-- 700.3(q): a reportable experience. Only a FILED screening procedure can take an experience out;
an informal dismissal cannot. -/
def Experience.reportable (x : Experience) : Bool :=
  x.allergicOrInjury && x.allegedFromUse && x.reportedToFirm &&
    !(x.foundUnfounded && x.procedure.filed)

/-- An injury dismissed as unfounded by a procedure that is NOT on file with FDA stays
reportable. -/
theorem informal_dismissal_stays_reportable (p : ScreeningProcedure)
    (hp : p.onFileWithFda = false) :
    Experience.reportable ⟨true, true, true, true, p⟩ = true := by
  simp [Experience.reportable, ScreeningProcedure.filed, hp]

/-- 700.3(g): a chemical description. Where the composition cannot be described chemically, the
substance is described by its source and processing. -/
structure ChemicalDescription where
  describableChemically : Bool
  chemicalNameGiven     : Bool
  sourceGiven           : Bool
  processingGiven       : Bool
  deriving Repr, DecidableEq

/-- 700.3(g): the description is complete. -/
def ChemicalDescription.complete (d : ChemicalDescription) : Bool :=
  if d.describableChemically then d.chemicalNameGiven
  else d.sourceGiven && d.processingGiven

/-- A substance that cannot be described chemically needs BOTH source and processing. -/
theorem source_alone_is_not_enough :
    ChemicalDescription.complete ⟨false, false, true, false⟩ = false := by decide

/-- 700.3(g) must not: a description is never accepted while incomplete. -/
theorem r700_3_g_mustNot :
    NeverWithout (gatedStep ChemicalDescription.complete) Gated.Done
      (Gated.Complete ChemicalDescription.complete) :=
  gated_mustNot _

/-- 700.3(g) must: a complete description is accepted. -/
theorem r700_3_g_must :
    DoesWhenAllowed (gatedStep ChemicalDescription.complete) () Gated.Done
      (Gated.Complete ChemicalDescription.complete) :=
  gated_must _

/-- 700.3(g) do-nothing: a system that never accepts any description fails the must. -/
theorem r700_3_g_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done
      (Gated.Complete ChemicalDescription.complete) :=
  gated_doNothingFails _ ⟨false, false, true, true⟩ (by decide)

end GmpRules.Vocab700
