import GmpRules.Part700.General

/-!
# Part 700 Subpart B: propellants, tamper-resistant packages, cattle materials, sunscreen words

The rest of Subpart B, after the prohibited substances in `General.lean`:

* 700.23: no chlorofluorocarbon propellant in a self-pressurized cosmetic.
* 700.25: liquid oral hygiene and vaginal cosmetics for retail sale come in a tamper-resistant
  package, with a label statement about the feature (or an exemption FDA granted on a complete
  petition).
* 700.27: no cosmetic is made from, processed with, or contains prohibited cattle materials, and
  the firm keeps records that show it.
* 700.35: a cosmetic that says "sunscreen" says, next to the word, what the sunscreen ingredient
  does for the product.

Each rule is a checklist gate (`Core.lean`): the action (shipping, filing, discarding a record)
happens only when the checklist is complete, and a complete checklist really lets it happen.
-/

namespace GmpRules.Part700
open GmpRules

/-! ## 700.23 Chlorofluorocarbon propellants -/

/-- 700.23: what matters about a self-pressurized product's propellant. -/
structure Propellant where
  selfPressurized : Bool
  usesCfc         : Bool
  deriving Repr, DecidableEq

/-- 700.23: a self-pressurized cosmetic ships only without a chlorofluorocarbon propellant. -/
def ok700_23 (p : Propellant) : Bool := !(p.selfPressurized && p.usesCfc)

theorem r700_23_mustNot : NeverWithout (gatedStep ok700_23) Gated.Done (Gated.Complete ok700_23) :=
  gated_mustNot _
theorem r700_23_must : DoesWhenAllowed (gatedStep ok700_23) () Gated.Done (Gated.Complete ok700_23) :=
  gated_must _
theorem r700_23_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok700_23) :=
  gated_doNothingFails _ ⟨true, false⟩ rfl

/-! ## 700.25 Tamper-resistant packaging -/

/-- 700.25: one retail package. `covered` means a cosmetic liquid oral hygiene product or a
vaginal product, packaged for retail sale. `accessibleToPublic` is the regulation's own limit on
the duty (ProvenGMP baseline): the product is accessible to the public while held for sale. -/
structure RetailPackage where
  covered                 : Bool
  accessibleToPublic      : Bool  -- accessible to the public while held for sale (700.25(b))
  exemptionGranted        : Bool  -- FDA granted an exemption on a petition (700.25(d))
  indicatorOrBarrier      : Bool
  visibleIfBreached       : Bool  -- breach or absence gives consumers visible evidence
  distinctiveByDesign     : Bool  -- cannot be duplicated with common materials or processes
  identifyingMark         : Bool  -- a pattern, name, trademark, logo or picture
  aerosol                 : Bool
  statementOnLabel        : Bool  -- prominent statement alerting consumers to the feature
  statementSurvivesBreach : Bool  -- unaffected if the feature is breached or missing
  statementNamesMark      : Bool  -- refers to the identifying mark, when one is used
  deriving Repr, DecidableEq

/-- 700.25(b): a covered product that is accessible to the public while held for sale ships only
in a package that is tamper-resistant and whose feature is distinctive. A covered product the
public cannot reach while it is held for sale is outside the duty (D14). -/
def ok700_25_b (p : RetailPackage) : Bool :=
  !p.covered || !p.accessibleToPublic || p.exemptionGranted ||
    (p.indicatorOrBarrier && p.visibleIfBreached && (p.distinctiveByDesign || p.identifyingMark))

/-- 700.25(c): the label statement (not needed on an aerosol). It applies to every covered package
that the section requires to be tamper-resistant, and to any covered package that carries a
tamper-resistant feature anyway: a feature on the package is always announced to consumers. -/
def ok700_25_c (p : RetailPackage) : Bool :=
  !p.covered || !(p.accessibleToPublic || p.indicatorOrBarrier) || p.exemptionGranted || p.aerosol ||
    (p.statementOnLabel && p.statementSurvivesBreach && (!p.identifyingMark || p.statementNamesMark))

/-- A compliant covered package on open shelves: the witness that both gates can open. -/
def goodPackage : RetailPackage :=
  ⟨true, true, false, true, true, false, true, false, true, true, true⟩

/-- D14: a covered product held for sale only where the public cannot reach it (for example,
behind a pharmacy counter) passes 700.25(b) without a tamper-resistant feature, and without any
change control: the regulation itself limits the duty. -/
theorem behind_the_counter_outside_b :
    ok700_25_b { goodPackage with
      accessibleToPublic := false, indicatorOrBarrier := false, identifyingMark := false } = true := by
  decide

/-- The same package on an open shelf fails 700.25(b). -/
theorem open_shelf_needs_feature :
    ok700_25_b { goodPackage with indicatorOrBarrier := false } = false := by decide

theorem r700_25_b_mustNot : NeverWithout (gatedStep ok700_25_b) Gated.Done (Gated.Complete ok700_25_b) :=
  gated_mustNot _
theorem r700_25_b_must : DoesWhenAllowed (gatedStep ok700_25_b) () Gated.Done (Gated.Complete ok700_25_b) :=
  gated_must _
theorem r700_25_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok700_25_b) :=
  gated_doNothingFails _ goodPackage rfl

theorem r700_25_c_mustNot : NeverWithout (gatedStep ok700_25_c) Gated.Done (Gated.Complete ok700_25_c) :=
  gated_mustNot _
theorem r700_25_c_must : DoesWhenAllowed (gatedStep ok700_25_c) () Gated.Done (Gated.Complete ok700_25_c) :=
  gated_must _
theorem r700_25_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok700_25_c) :=
  gated_doNothingFails _ goodPackage rfl

/-- A plain shrink band with no distinctive design and no identifying mark is not enough. -/
theorem plain_band_fails :
    ok700_25_b { goodPackage with identifyingMark := false } = false := by decide

/-- A statement that would be torn away with the seal does not count. -/
theorem statement_on_the_seal_fails :
    ok700_25_c { goodPackage with statementSurvivesBreach := false } = false := by decide

/-- 700.25(c) under D14: a covered package the public cannot reach while it is held for sale, with
no tamper-resistant feature, has nothing to announce and needs no statement. -/
theorem behind_the_counter_no_feature_no_statement :
    ok700_25_c { goodPackage with accessibleToPublic := false, indicatorOrBarrier := false,
                                  statementOnLabel := false } = true := by decide

/-- 700.25(c): a behind-the-counter package that does carry a feature still needs the statement. -/
theorem feature_needs_statement_behind_counter :
    ok700_25_c { goodPackage with accessibleToPublic := false, statementOnLabel := false } = false := by
  decide

/-- 700.25(d): an exemption petition, which must contain all four items. -/
structure ExemptionPetition where
  citizenPetition    : Bool  -- filed as a citizen petition under 10.30
  productName        : Bool  -- (1)
  reasons            : Bool  -- (2)
  alternativeSteps   : Bool  -- (3)
  otherJustification : Bool  -- (4)
  deriving Repr, DecidableEq

/-- 700.25(d): the petition is complete. -/
def ExemptionPetition.complete (p : ExemptionPetition) : Bool :=
  p.citizenPetition && p.productName && p.reasons && p.alternativeSteps && p.otherJustification

theorem r700_25_d_mustNot :
    NeverWithout (gatedStep ExemptionPetition.complete) Gated.Done (Gated.Complete ExemptionPetition.complete) :=
  gated_mustNot _
theorem r700_25_d_must :
    DoesWhenAllowed (gatedStep ExemptionPetition.complete) () Gated.Done (Gated.Complete ExemptionPetition.complete) :=
  gated_must _
theorem r700_25_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ExemptionPetition.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-- Leaving out item (4), other information justifying the exemption, makes it incomplete. -/
theorem petition_needs_all_four :
    ExemptionPetition.complete ⟨true, true, true, true, false⟩ = false := by decide

/-! ## 700.27 Prohibited cattle materials -/

/-- 700.27(a): kinds of cattle material. Tallow impurities are in hundredths of a percent, so the
0.15 percent line is the whole number 15. -/
inductive CattleKind where
  | specifiedRisk
  | smallIntestine (distalIleumRemoved : Bool)
  | nonambulatory
  | notInspectedAndPassed
  | msBeef
  | tallow (impuritiesHundredthsPct : Nat) (fromNonProhibitedTissue : Bool)
  | tallowDerivative
  | gelatin
  | hideProduct
  | milkProduct
  deriving Repr, DecidableEq

/-- One cattle material in the cosmetic, or used to make or process it. -/
structure CattleMaterial where
  kind : CattleKind
  inspectedFromDesignatedCountry : Bool  -- 700.27(a)(1)(ii)
  deriving Repr, DecidableEq

/-- 700.27(a)(1): is this material prohibited? Tallow is outside the definition when its insoluble
impurities are at most 0.15 percent, or when it was produced only from tissues that are not
prohibited (700.27(a)(6)). -/
def CattleMaterial.prohibited (m : CattleMaterial) : Bool :=
  if m.inspectedFromDesignatedCountry then false else
  match m.kind with
  | .specifiedRisk => true
  | .smallIntestine removed => !removed
  | .nonambulatory => true
  | .notInspectedAndPassed => true
  | .msBeef => true
  | .tallow imp clean => !(decide (imp ≤ 15) || clean)
  | _ => false

/-- 700.27(b)(1): a cosmetic ships only when no material it is made from, processed with, or
contains is prohibited. -/
def ok700_27_b (ms : List CattleMaterial) : Bool := !(ms.any CattleMaterial.prohibited)

theorem r700_27_b_mustNot : NeverWithout (gatedStep ok700_27_b) Gated.Done (Gated.Complete ok700_27_b) :=
  gated_mustNot _
theorem r700_27_b_must : DoesWhenAllowed (gatedStep ok700_27_b) () Gated.Done (Gated.Complete ok700_27_b) :=
  gated_must _
theorem r700_27_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok700_27_b) :=
  gated_doNothingFails _ [⟨.gelatin, false⟩] rfl

/-- Tallow at 0.15 percent is outside the definition; at 0.16 percent from prohibited tissue it is
prohibited. -/
theorem tallow_line :
    CattleMaterial.prohibited ⟨.tallow 15 false, false⟩ = false ∧
    CattleMaterial.prohibited ⟨.tallow 16 false, false⟩ = true := by decide

/-- Small intestine is prohibited unless the distal ileum was removed. -/
theorem intestine_needs_ileum_removed :
    CattleMaterial.prohibited ⟨.smallIntestine false, false⟩ = true ∧
    CattleMaterial.prohibited ⟨.smallIntestine true, false⟩ = false := by decide

/-- 700.27(b)(2): the removal length, in inches, at least 80. -/
def AtLeast80Inches (inches : Nat) : Bool := decide (80 ≤ inches)

theorem seventy_nine_inches_short : AtLeast80Inches 79 = false ∧ AtLeast80Inches 80 = true := by decide

/-- 700.27(c)(1): a cosmetic with cattle material is released only when the records that show it
is free of prohibited material exist and are kept. -/
structure CattleRecords where
  containsCattle  : Bool
  recordsMade     : Bool
  recordsKept     : Bool
  deriving Repr, DecidableEq

def CattleRecords.ok (r : CattleRecords) : Bool := !r.containsCattle || (r.recordsMade && r.recordsKept)

theorem r700_27_c1_mustNot :
    NeverWithout (gatedStep CattleRecords.ok) Gated.Done (Gated.Complete CattleRecords.ok) := gated_mustNot _
theorem r700_27_c1_must :
    DoesWhenAllowed (gatedStep CattleRecords.ok) () Gated.Done (Gated.Complete CattleRecords.ok) := gated_must _
theorem r700_27_c1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CattleRecords.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- 700.27(c)(2): a record may be discarded only 2 years (24 months) after it was created.
Months are counted from a fixed start. -/
structure RecordAge where
  createdMonth : Nat
  nowMonth     : Nat
  deriving Repr, DecidableEq

def RecordAge.mayDiscard (r : RecordAge) : Bool := decide (r.createdMonth + 24 ≤ r.nowMonth)

theorem r700_27_c2_mustNot :
    NeverWithout (gatedStep RecordAge.mayDiscard) Gated.Done (Gated.Complete RecordAge.mayDiscard) := gated_mustNot _
theorem r700_27_c2_must :
    DoesWhenAllowed (gatedStep RecordAge.mayDiscard) () Gated.Done (Gated.Complete RecordAge.mayDiscard) := gated_must _
theorem r700_27_c2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RecordAge.mayDiscard) :=
  gated_doNothingFails _ ⟨0, 24⟩ rfl

/-- 23 months is too early. -/
theorem twenty_three_months_too_early : RecordAge.mayDiscard ⟨0, 23⟩ = false := by decide

/-- 700.27(c)(3)-(4): where the records are. The regulation names two places, and both stay in
the rule (ProvenGMP baseline): the manufacturing or processing establishment, or a reasonably
accessible location. Electronic records reachable from an onsite location count as reasonably
accessible (700.27(c)(4)); any other location counts when the firm has named it in writing as a
place from which the records can be produced for FDA during an inspection. -/
structure RecordPlace where
  atEstablishment      : Bool
  electronicFromOnsite : Bool  -- 700.27(c)(4): deemed reasonably accessible
  otherAccessibleNamed : Bool  -- another location, named in writing, from which records reach FDA
  deriving Repr, DecidableEq

def RecordPlace.ok (p : RecordPlace) : Bool :=
  p.atEstablishment || p.electronicFromOnsite || p.otherAccessibleNamed

/-- D14: paper records in an off-site archive the firm has named as reasonably accessible are kept
properly, with no change control. -/
theorem offsite_archive_counts : RecordPlace.ok ⟨false, false, true⟩ = true := by decide

/-- Records kept nowhere the firm can produce them from do not count. -/
theorem nowhere_fails : RecordPlace.ok ⟨false, false, false⟩ = false := by decide

theorem r700_27_c3_mustNot :
    NeverWithout (gatedStep RecordPlace.ok) Gated.Done (Gated.Complete RecordPlace.ok) := gated_mustNot _
theorem r700_27_c3_must :
    DoesWhenAllowed (gatedStep RecordPlace.ok) () Gated.Done (Gated.Complete RecordPlace.ok) := gated_must _
theorem r700_27_c3_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RecordPlace.ok) :=
  gated_doNothingFails _ ⟨false, true, false⟩ rfl

/-- 700.27(c)(5): an FDA request is closed only when FDA could both inspect and copy the records,
including existing records relevant to compliance. -/
structure FdaAccess where
  requiredRecordsShown : Bool
  relevantRecordsShown : Bool
  copyingAllowed       : Bool
  deriving Repr, DecidableEq

def FdaAccess.ok (a : FdaAccess) : Bool := a.requiredRecordsShown && a.relevantRecordsShown && a.copyingAllowed

theorem r700_27_c5_mustNot :
    NeverWithout (gatedStep FdaAccess.ok) Gated.Done (Gated.Complete FdaAccess.ok) := gated_mustNot _
theorem r700_27_c5_must :
    DoesWhenAllowed (gatedStep FdaAccess.ok) () Gated.Done (Gated.Complete FdaAccess.ok) := gated_must _
theorem r700_27_c5_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete FdaAccess.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- 700.27(c)(6): an import entry of a cosmetic with cattle material is filed only with both
affirmations. -/
structure ImportEntry where
  containsCattle         : Bool
  affirmsContainsCattle  : Bool
  affirmsMadePer700_27   : Bool
  deriving Repr, DecidableEq

def ImportEntry.ok (e : ImportEntry) : Bool :=
  !e.containsCattle || (e.affirmsContainsCattle && e.affirmsMadePer700_27)

theorem r700_27_c6_mustNot :
    NeverWithout (gatedStep ImportEntry.ok) Gated.Done (Gated.Complete ImportEntry.ok) := gated_mustNot _
theorem r700_27_c6_must :
    DoesWhenAllowed (gatedStep ImportEntry.ok) () Gated.Done (Gated.Complete ImportEntry.ok) := gated_must _
theorem r700_27_c6_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ImportEntry.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- 700.27(c)(6): records requested from the importer are provided within 5 days. -/
def WithinFiveDays (requestDay providedDay : Nat) : Bool := decide (providedDay ≤ requestDay + 5)

theorem six_days_is_late : WithinFiveDays 10 16 = false ∧ WithinFiveDays 10 15 = true := by decide

/-! ## 700.35 Sunscreen words on a cosmetic -/

/-- 700.35: the labeling of a cosmetic with a sunscreen ingredient. -/
structure SunscreenLabel where
  containsSunscreenIngredient : Bool
  usesSunscreenTerm           : Bool  -- "sunscreen" or similar sun protection words, anywhere
  cosmeticBenefitStated       : Bool  -- (a) the term is qualified by the cosmetic benefit
  qualifierNextToTerm         : Bool  -- (b) at least once, in conjunction with the term
  deriving Repr, DecidableEq

def SunscreenLabel.ok (l : SunscreenLabel) : Bool :=
  !(l.containsSunscreenIngredient && l.usesSunscreenTerm) ||
    (l.cosmeticBenefitStated && l.qualifierNextToTerm)

theorem r700_35_mustNot :
    NeverWithout (gatedStep SunscreenLabel.ok) Gated.Done (Gated.Complete SunscreenLabel.ok) := gated_mustNot _
theorem r700_35_must :
    DoesWhenAllowed (gatedStep SunscreenLabel.ok) () Gated.Done (Gated.Complete SunscreenLabel.ok) := gated_must _
theorem r700_35_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SunscreenLabel.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- A benefit stated only on the back panel, away from the word "sunscreen", is not enough. -/
theorem qualifier_far_away_fails : SunscreenLabel.ok ⟨true, true, true, false⟩ = false := by decide

end GmpRules.Part700
