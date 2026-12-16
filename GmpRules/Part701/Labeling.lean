import GmpRules.Core
import GmpRules.Vocab700

/-!
# 21 CFR Part 701: cosmetic labeling

Part 701 says what a cosmetic's label and labeling must carry and how. For a firm, each duty becomes
one hard rule at the shipping door: **a cosmetic in package form ships only when its label (and
labeling) meets the section's checklist**. Each rule is the generic checklist gate of `Core.lean`,
so the pair's "must" side says a correctly labeled product can actually ship, and a firm that ships
nothing does not pass by doing nothing.

The words are those of 700.3 (`Vocab700`), not the drug words of 210.3: there is no quality control
unit or batch release in Part 701.

Where the regulation itself names two or more ways to meet a duty (English, or the predominant
language of Puerto Rico or a territory; a street address, or a listing in a current directory), every
way it names is part of the rule, each with its own conditions (ProvenGMP baseline).
-/

namespace GmpRules.Part701
open GmpRules

/-! ## 701.2(b): language -/

/-- What languages the required words appear in, on the label and in the labeling. -/
structure Language where
  requiredInEnglish          : Bool  -- every required word, statement, and item of information
  soleTerritoryDistribution  : Bool  -- distributed solely in Puerto Rico or a territory whose
                                     -- predominant language is not English
  requiredInPredominant      : Bool  -- then: every required item in that predominant language
  labelHasForeign            : Bool  -- the label has any representation in a foreign language
  labelRequiredInForeign     : Bool  -- then: every item required on the label, on the label, in it
  labelingHasForeign         : Bool  -- the labeling has any representation in a foreign language
  labelingRequiredInForeign  : Bool  -- then: every item required on label or labeling, on the
                                     -- labeling, in it
  deriving Repr, DecidableEq

/-- 701.2(b)(1): in English, or (sole distribution in Puerto Rico or such a territory) in the
predominant language. -/
def Language.ok_b1 (l : Language) : Bool :=
  l.requiredInEnglish || (l.soleTerritoryDistribution && l.requiredInPredominant)
/-- 701.2(b)(2): a foreign-language representation on the label brings every required label item
in that language. -/
def Language.ok_b2 (l : Language) : Bool := !l.labelHasForeign || l.labelRequiredInForeign
/-- 701.2(b)(3): the same for the labeling. -/
def Language.ok_b3 (l : Language) : Bool := !l.labelingHasForeign || l.labelingRequiredInForeign

/-- An all-English label with no foreign words: the witness that each gate can open. -/
def englishOnly : Language := ⟨true, false, false, false, false, false, false⟩

theorem r701_2_b1_mustNot :
    NeverWithout (gatedStep Language.ok_b1) Gated.Done (Gated.Complete Language.ok_b1) := gated_mustNot _
theorem r701_2_b1_must :
    DoesWhenAllowed (gatedStep Language.ok_b1) () Gated.Done (Gated.Complete Language.ok_b1) := gated_must _
theorem r701_2_b1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Language.ok_b1) :=
  gated_doNothingFails _ englishOnly rfl

theorem r701_2_b2_mustNot :
    NeverWithout (gatedStep Language.ok_b2) Gated.Done (Gated.Complete Language.ok_b2) := gated_mustNot _
theorem r701_2_b2_must :
    DoesWhenAllowed (gatedStep Language.ok_b2) () Gated.Done (Gated.Complete Language.ok_b2) := gated_must _
theorem r701_2_b2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Language.ok_b2) :=
  gated_doNothingFails _ englishOnly rfl

theorem r701_2_b3_mustNot :
    NeverWithout (gatedStep Language.ok_b3) Gated.Done (Gated.Complete Language.ok_b3) := gated_mustNot _
theorem r701_2_b3_must :
    DoesWhenAllowed (gatedStep Language.ok_b3) () Gated.Done (Gated.Complete Language.ok_b3) := gated_must _
theorem r701_2_b3_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Language.ok_b3) :=
  gated_doNothingFails _ englishOnly rfl

/-- A label in Spanish only, shipped to the mainland, fails (b)(1). -/
theorem spanish_only_mainland_fails : Language.ok_b1 ⟨false, false, true, true, true, false, false⟩ = false :=
  rfl
/-- A label with a foreign-language slogan but the warnings in English only fails (b)(2). -/
theorem foreign_slogan_needs_foreign_warnings :
    Language.ok_b2 ⟨true, false, false, true, false, false, false⟩ = false := rfl

/-! ## 701.3: the declaration of ingredients -/

/-- The ingredient declaration on one package's label. -/
structure Declaration where
  everyIngredientNamed : Bool  -- (a) every ingredient that must be declared is named
                               --     ((l) incidental ingredients need not be)
  descendingOrder      : Bool  -- (a) in descending order of predominance
  groupedPerF          : Bool  -- (f) or grouped: over 1 percent in order, then 1 percent or less,
                               --     then color additives
  fragranceTermsTrue   : Bool  -- (a) "fragrance" or "flavor" used only for what consumers understand
                               --     by those words (`Vocab700.IsFragrance`)
  dualNamedOrBoth      : Bool  -- (a) an ingredient that is both fragrance and flavor is named, or
                               --     designated by both functions
  deriving Repr, DecidableEq

/-- 701.3(a), (f): every ingredient named, in one of the regulation's two orders (D9), with
"fragrance" and "flavor" used only in their ordinary meaning. -/
def Declaration.ok_a (d : Declaration) : Bool :=
  d.everyIngredientNamed && (d.descendingOrder || d.groupedPerF) && d.fragranceTermsTrue
/-- 701.3(a): an ingredient that is both fragrance and flavor is shown with both functions or by name. -/
def Declaration.ok_dual (d : Declaration) : Bool := d.dualNamedOrBoth

def goodDeclaration : Declaration := ⟨true, true, false, true, true⟩

theorem r701_3_a_mustNot :
    NeverWithout (gatedStep Declaration.ok_a) Gated.Done (Gated.Complete Declaration.ok_a) := gated_mustNot _
theorem r701_3_a_must :
    DoesWhenAllowed (gatedStep Declaration.ok_a) () Gated.Done (Gated.Complete Declaration.ok_a) := gated_must _
theorem r701_3_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Declaration.ok_a) :=
  gated_doNothingFails _ goodDeclaration rfl

theorem r701_3_dual_mustNot :
    NeverWithout (gatedStep Declaration.ok_dual) Gated.Done (Gated.Complete Declaration.ok_dual) := gated_mustNot _
theorem r701_3_dual_must :
    DoesWhenAllowed (gatedStep Declaration.ok_dual) () Gated.Done (Gated.Complete Declaration.ok_dual) :=
  gated_must _
theorem r701_3_dual_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Declaration.ok_dual) :=
  gated_doNothingFails _ goodDeclaration rfl

/-- A substance that scents AND preserves is not "fragrance" (700.3), so it must be named. -/
theorem preservative_scent_is_not_fragrance : GmpRules.Vocab700.IsFragrance true true = false := by decide

/-- 701.3(b), (i), (p): the ingredient letters are at least 1/16 inch high, or 1/32 inch on a package
with less than 12 square inches available for labeling. Heights are in 64ths of an inch. -/
def LettersOk (heightIn64ths : Nat) (under12SqIn : Bool) : Bool :=
  if under12SqIn then decide (2 ≤ heightIn64ths) else decide (4 ≤ heightIn64ths)

theorem sixteenth_inch_ok : LettersOk 4 false = true := by decide
theorem thirty_second_too_small_on_big_package : LettersOk 2 false = false := by decide
theorem thirty_second_ok_on_small_package : LettersOk 2 true = true := by decide

/-- 701.3(c): where an ingredient's label name may come from, in the regulation's order. -/
inductive NameSource where
  | named701_30   -- (c)(1) the name established in 701.30
  | compendium    -- (c)(2) the listed compendia, in the order listed
  | consumerName  -- (c)(3) the name generally recognized by consumers
  | technical     -- (c)(4) the chemical or other technical name or description
  deriving Repr, DecidableEq

structure IngredientName where
  has701_30   : Bool
  inCompendia : Bool
  hasConsumer : Bool
  used        : NameSource
  deriving Repr, DecidableEq

/-- The first source that has a name for this ingredient. -/
def IngredientName.required (n : IngredientName) : NameSource :=
  if n.has701_30 then .named701_30 else if n.inCompendia then .compendium
  else if n.hasConsumer then .consumerName else .technical

def IngredientName.ok (n : IngredientName) : Bool := decide (n.used = n.required)

theorem r701_3_c_mustNot :
    NeverWithout (gatedStep IngredientName.ok) Gated.Done (Gated.Complete IngredientName.ok) := gated_mustNot _
theorem r701_3_c_must :
    DoesWhenAllowed (gatedStep IngredientName.ok) () Gated.Done (Gated.Complete IngredientName.ok) :=
  gated_must _
theorem r701_3_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete IngredientName.ok) :=
  gated_doNothingFails _ ⟨true, true, true, .named701_30⟩ (by decide)

/-- A consumer-friendly name is not used when 701.30 or a listed compendium has a name. -/
theorem consumer_name_loses_to_compendium :
    IngredientName.ok ⟨false, true, true, .consumerName⟩ = false := by decide

/-- 701.3(d): a cosmetic that is also an over-the-counter drug. -/
structure OtcDeclaration where
  alsoOtcDrug      : Bool
  activesPer201_66 : Bool   -- active drug ingredients as in 201.66(c)(2) and (d)
  cosmeticPer201_66 : Bool  -- cosmetic ingredients as in 201.66(c)(8) and (d)
  deriving Repr, DecidableEq

def OtcDeclaration.ok (o : OtcDeclaration) : Bool :=
  !o.alsoOtcDrug || (o.activesPer201_66 && o.cosmeticPer201_66)

theorem r701_3_d_mustNot :
    NeverWithout (gatedStep OtcDeclaration.ok) Gated.Done (Gated.Complete OtcDeclaration.ok) := gated_mustNot _
theorem r701_3_d_must :
    DoesWhenAllowed (gatedStep OtcDeclaration.ok) () Gated.Done (Gated.Complete OtcDeclaration.ok) :=
  gated_must _
theorem r701_3_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete OtcDeclaration.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- 701.3(i) to (k): the declaration on a display unit or chart instead of the package. -/
structure DisplayRoute where
  packageUnder12      : Bool  -- (i) the total surface area of the package is less than 12 sq in
  noOuterContainer    : Bool  -- (i) the package is not enclosed in an outer container (a folding carton)
  compartmentedTrays  : Bool  -- (i)(1), (2) held for sale in tightly compartmented trays or racks
  letters16th         : Bool  -- (i) the declaration is in letters not less than 1/16 inch high
  holderAttached      : Bool  -- (i), (j) the holder is attached to the unit or chart
  shadeChart          : Bool  -- (i)(2) the route for shaded products uses a display chart
  chartForShades      : Bool  -- (i)(2) built for continuous display, mainly to show the shades
  visible             : Bool  -- (j) one of the three placement-and-notice conditions holds
  identicalAndComplete : Bool -- (k)(1) every copy identical, declaring every product sold there
  shippedTogether     : Bool  -- (k)(2) unit or chart shipped with its labeling
  lawNotice           : Bool  -- (k)(3) "Federal law requires ingredient lists to be displayed here"
  changeDatedBoth     : Bool  -- (k)(4) formulation-change labeling dated, old and new both declared
  copiesAndInstructions : Bool -- (k)(5) enough copies, retailer instructions, refill copies attached
  mailsOnRequest      : Bool  -- (k)(6) the firm named under 701.12 mails a copy promptly
  accessible          : Bool  -- (k)(7) easily reached by a purchaser facing the display
  deriving Repr, DecidableEq

/-- 701.3(i): the route opens only for a package under 12 square inches, not in an outer container,
held in tightly compartmented trays or racks, with the declaration in letters at least 1/16 inch
high, and with the holder attached to the display unit (or, for shaded products, to a shade chart
built for continuous display of the shades). -/
def DisplayRoute.ok_i (r : DisplayRoute) : Bool :=
  r.packageUnder12 && r.noOuterContainer && r.compartmentedTrays && r.letters16th &&
  r.holderAttached && (!r.shadeChart || r.chartForShades)
def DisplayRoute.ok_j (r : DisplayRoute) : Bool := r.holderAttached && r.visible
def DisplayRoute.ok_k (r : DisplayRoute) : Bool :=
  r.identicalAndComplete && r.shippedTogether && r.lawNotice && r.changeDatedBoth &&
  r.copiesAndInstructions && r.mailsOnRequest && r.accessible

def goodDisplay : DisplayRoute :=
  ⟨true, true, true, true, true, false, false, true, true, true, true, true, true, true, true⟩

/-- A large package cannot use the display route, however good the display. -/
theorem large_package_no_display_route :
    DisplayRoute.ok_i { goodDisplay with packageUnder12 := false } = false := rfl
/-- Nor can a small package that sits in a folding carton. -/
theorem boxed_package_no_display_route :
    DisplayRoute.ok_i { goodDisplay with noOuterContainer := false } = false := rfl
/-- Nor can products that are not held in tightly compartmented trays or racks. -/
theorem loose_shelf_no_display_route :
    DisplayRoute.ok_i { goodDisplay with compartmentedTrays := false } = false := rfl

theorem r701_3_i_mustNot :
    NeverWithout (gatedStep DisplayRoute.ok_i) Gated.Done (Gated.Complete DisplayRoute.ok_i) := gated_mustNot _
theorem r701_3_i_must :
    DoesWhenAllowed (gatedStep DisplayRoute.ok_i) () Gated.Done (Gated.Complete DisplayRoute.ok_i) :=
  gated_must _
theorem r701_3_i_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete DisplayRoute.ok_i) :=
  gated_doNothingFails _ goodDisplay rfl

theorem r701_3_j_mustNot :
    NeverWithout (gatedStep DisplayRoute.ok_j) Gated.Done (Gated.Complete DisplayRoute.ok_j) := gated_mustNot _
theorem r701_3_j_must :
    DoesWhenAllowed (gatedStep DisplayRoute.ok_j) () Gated.Done (Gated.Complete DisplayRoute.ok_j) :=
  gated_must _
theorem r701_3_j_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete DisplayRoute.ok_j) :=
  gated_doNothingFails _ goodDisplay rfl

theorem r701_3_k_mustNot :
    NeverWithout (gatedStep DisplayRoute.ok_k) Gated.Done (Gated.Complete DisplayRoute.ok_k) := gated_mustNot _
theorem r701_3_k_must :
    DoesWhenAllowed (gatedStep DisplayRoute.ok_k) () Gated.Done (Gated.Complete DisplayRoute.ok_k) :=
  gated_must _
theorem r701_3_k_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete DisplayRoute.ok_k) :=
  gated_doNothingFails _ goodDisplay rfl

/-- A display with no "Federal law requires ingredient lists" notice is not used. -/
theorem display_needs_law_notice :
    DisplayRoute.ok_k { goodDisplay with lawNotice := false } = false := rfl

/-- 701.3(m), (o)(3)-(4): alternative ingredients and shared-label color additives. -/
structure AltDeclaration where
  usesAlternatives : Bool
  shortage         : Bool   -- (m) a current or anticipated shortage of the ingredient
  orAfterNormal    : Bool   -- (m)(1) right after the normal ingredient, joined by "or"
  mayAlsoContain   : Bool   -- (m)(2) after all normal ingredients, in order, as "may also contain"
  sharedLabel      : Bool   -- (o)(3)-(4) a label shared under (g)(2)
  colorsPerG       : Bool   -- then: color additives declared as (g) says
  deriving Repr, DecidableEq

/-- 701.3(m): alternatives are declared only when a shortage is current or anticipated, and then
only in one of the two ways the regulation gives. -/
def AltDeclaration.ok_m (a : AltDeclaration) : Bool :=
  !a.usesAlternatives || (a.shortage && (a.orAfterNormal || a.mayAlsoContain))
def AltDeclaration.ok_o (a : AltDeclaration) : Bool := !a.sharedLabel || a.colorsPerG

def goodAlt : AltDeclaration := ⟨true, true, true, false, true, true⟩

/-- Alternatives with no current or anticipated shortage are not allowed, however well declared. -/
theorem alternatives_need_shortage :
    AltDeclaration.ok_m { goodAlt with shortage := false } = false := rfl

theorem r701_3_m_mustNot :
    NeverWithout (gatedStep AltDeclaration.ok_m) Gated.Done (Gated.Complete AltDeclaration.ok_m) := gated_mustNot _
theorem r701_3_m_must :
    DoesWhenAllowed (gatedStep AltDeclaration.ok_m) () Gated.Done (Gated.Complete AltDeclaration.ok_m) :=
  gated_must _
theorem r701_3_m_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AltDeclaration.ok_m) :=
  gated_doNothingFails _ goodAlt rfl

theorem r701_3_o_mustNot :
    NeverWithout (gatedStep AltDeclaration.ok_o) Gated.Done (Gated.Complete AltDeclaration.ok_o) := gated_mustNot _
theorem r701_3_o_must :
    DoesWhenAllowed (gatedStep AltDeclaration.ok_o) () Gated.Done (Gated.Complete AltDeclaration.ok_o) :=
  gated_must _
theorem r701_3_o_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AltDeclaration.ok_o) :=
  gated_doNothingFails _ goodAlt rfl

/-! ## 701.3(g), (h), (n), (o)(1)-(2), (q), (r): the other routes the regulation gives (D9) -/

/-- 701.3(g): an ingredient that is NOT in the product appears in the declaration only under
"may contain", and only on one of the two grounds the regulation names. -/
structure MayContain where
  listsAbsentIngredient : Bool  -- the declaration names an ingredient not in this product
  mayContainPhrase      : Bool  -- it is identified by the phrase "may contain"
  colorMatching         : Bool  -- (g)(1) a color additive added to some batches for color matching
  sharedSimilar         : Bool  -- (g)(2)(i) same declaration used for similar products, same use
  shaded                : Bool  -- (g)(2)(ii) "shaded" products in 720.4(c)(3), (7), (8)(v)
  commonBrand           : Bool  -- (g)(2)(iii) one common trade name or brand, no other on any of them
  isColorAdditive       : Bool  -- (g)(2)(iv) the ingredient is a color additive
  /-- (m) the absent ingredient is an alternative ingredient declared as 701.3(m) allows: a
  shortage is current or anticipated, and it is joined by "or" or listed under "may also contain".
  That is the regulation's own second route for naming an ingredient a unit may lack (D9). -/
  alternativeUnderM     : Bool := false
  deriving Repr, DecidableEq

/-- 701.3(g) together with 701.3(m): an absent ingredient is named only under "may contain" on
one of (g)'s two grounds, or as an alternative ingredient declared the way (m) allows. -/
def MayContain.ok (m : MayContain) : Bool :=
  !m.listsAbsentIngredient || m.alternativeUnderM ||
    (m.mayContainPhrase &&
      (m.colorMatching || (m.sharedSimilar && m.shaded && m.commonBrand && m.isColorAdditive)))

/-- 701.3(m) route: an alternative ingredient absent from this unit, declared as (m) allows, does
not break (g). -/
theorem alternative_under_m_allowed :
    MayContain.ok { listsAbsentIngredient := true, mayContainPhrase := false, colorMatching := false,
                    sharedSimilar := false, shaded := false, commonBrand := false,
                    isColorAdditive := false, alternativeUnderM := true } = true := by decide

/-- Without the (m) route or a (g) ground, the absent ingredient is never named. -/
example :
    MayContain.ok { listsAbsentIngredient := true, mayContainPhrase := true, colorMatching := false,
                    sharedSimilar := false, shaded := false, commonBrand := false,
                    isColorAdditive := false } = false := by decide

theorem r701_3_g_mustNot :
    NeverWithout (gatedStep MayContain.ok) Gated.Done (Gated.Complete MayContain.ok) := gated_mustNot _
theorem r701_3_g_must :
    DoesWhenAllowed (gatedStep MayContain.ok) () Gated.Done (Gated.Complete MayContain.ok) := gated_must _
theorem r701_3_g_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete MayContain.ok) :=
  gated_doNothingFails _ ⟨true, true, true, false, false, false, true, false⟩ rfl

/-- "May contain" for an ingredient that is not a color additive is never allowed under (g)(2). -/
theorem may_contain_only_colors :
    MayContain.ok ⟨true, true, false, true, true, true, false, false⟩ = false := rfl

/-- 701.3(h), (o)(1), (o)(2): an assortment of products sold together in the same package. -/
structure Assortment where
  soldTogether        : Bool  -- the products are sold together in the same package
  similarSameUse      : Bool  -- (o) similar in composition and intended for the same use
  compositeColors     : Bool  -- (h) the color additives are declared in one composite list
  notMisleadingForAll : Bool  -- (h) not misleading, and the list says it covers all the products
  commonList          : Bool  -- (o)(1) common ingredients in one list
  otherStatement      : Bool  -- (o)(1) with a statement declaring the others and naming the products
  singleCumulative    : Bool  -- (o)(2) one list in cumulative order of predominance
  availableUnder12    : Bool  -- (o)(2) less than 12 sq in of surface available to bear labeling
  /-- (o)(3)-(4) the product (one lipstick in a line) or the assortment (one compact in a line)
  bears a label shared with other similar, same-use products under 701.3(g)(2). -/
  sharedLabelLine     : Bool := false
  deriving Repr, DecidableEq

def Assortment.ok_h (a : Assortment) : Bool :=
  !a.compositeColors || (a.soldTogether && a.notMisleadingForAll)
/-- 701.3(o)(1), (3) and (4): a common-ingredient list is used only for similar, same-use products
sold together in one package ((o)(1)), or for a product or assortment whose label is shared with a
line under (g)(2) ((o)(3)-(4)); on every route, always with the statement declaring the other
ingredients and naming the products they are in. -/
def Assortment.ok_o1 (a : Assortment) : Bool :=
  !a.commonList || (((a.soldTogether && a.similarSameUse) || a.sharedLabelLine) && a.otherStatement)
def Assortment.ok_o2 (a : Assortment) : Bool :=
  !a.singleCumulative || (a.soldTogether && a.similarSameUse && a.availableUnder12)

def goodAssortment : Assortment := ⟨true, true, true, true, true, true, false, false, false⟩

/-- 701.3(o)(3): one lipstick in a line, individually packaged with a shared label, may use the
common list with the statement, though it is not sold together with the others. -/
theorem shared_label_line_common_list :
    Assortment.ok_o1 { goodAssortment with soldTogether := false, similarSameUse := false,
                                           sharedLabelLine := true } = true := by decide

/-- On every route the statement declaring the other ingredients is required. -/
theorem common_list_needs_statement :
    Assortment.ok_o1 { goodAssortment with sharedLabelLine := true, otherStatement := false } = false := by
  decide

theorem r701_3_h_mustNot :
    NeverWithout (gatedStep Assortment.ok_h) Gated.Done (Gated.Complete Assortment.ok_h) := gated_mustNot _
theorem r701_3_h_must :
    DoesWhenAllowed (gatedStep Assortment.ok_h) () Gated.Done (Gated.Complete Assortment.ok_h) := gated_must _
theorem r701_3_h_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Assortment.ok_h) :=
  gated_doNothingFails _ goodAssortment rfl

theorem r701_3_o1_mustNot :
    NeverWithout (gatedStep Assortment.ok_o1) Gated.Done (Gated.Complete Assortment.ok_o1) := gated_mustNot _
theorem r701_3_o1_must :
    DoesWhenAllowed (gatedStep Assortment.ok_o1) () Gated.Done (Gated.Complete Assortment.ok_o1) := gated_must _
theorem r701_3_o1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Assortment.ok_o1) :=
  gated_doNothingFails _ goodAssortment rfl

theorem r701_3_o2_mustNot :
    NeverWithout (gatedStep Assortment.ok_o2) Gated.Done (Gated.Complete Assortment.ok_o2) := gated_mustNot _
theorem r701_3_o2_must :
    DoesWhenAllowed (gatedStep Assortment.ok_o2) () Gated.Done (Gated.Complete Assortment.ok_o2) := gated_must _
theorem r701_3_o2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Assortment.ok_o2) :=
  gated_doNothingFails _ { goodAssortment with singleCumulative := true, availableUnder12 := true } rfl

/-- One cumulative list for a large assortment package is not allowed. -/
theorem large_assortment_no_single_list :
    Assortment.ok_o2 { goodAssortment with singleCumulative := true } = false := rfl

/-- 701.3(n): old labels used after a shortage forced a formulation change. -/
structure Overlabel where
  oldLabel          : Bool  -- the package's label declares the old formulation
  shortageChange    : Bool  -- the change was necessitated by an ingredient shortage
  affixedNewList    : Bool  -- (1) firmly affixed tag, tape, card, or sticker with the revised list,
                            --     bearing "new ingredient list" in letters at least 1/16 inch
  insideWithSticker : Bool  -- (2) revised list inside an unsealed package, sticker saying
                            --     "new ingredient list inside" in letters at least 1/16 inch
  deriving Repr, DecidableEq

def Overlabel.ok (o : Overlabel) : Bool :=
  !o.oldLabel || (o.shortageChange && (o.affixedNewList || o.insideWithSticker))

theorem r701_3_n_mustNot :
    NeverWithout (gatedStep Overlabel.ok) Gated.Done (Gated.Complete Overlabel.ok) := gated_mustNot _
theorem r701_3_n_must :
    DoesWhenAllowed (gatedStep Overlabel.ok) () Gated.Done (Gated.Complete Overlabel.ok) := gated_must _
theorem r701_3_n_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Overlabel.ok) :=
  gated_doNothingFails _ ⟨true, true, true, false⟩ rfl

/-- An old label with no overlabel never ships. -/
theorem old_label_needs_overlabel : Overlabel.ok ⟨true, true, false, false⟩ = false := rfl

/-- 701.3(q): an inside container of a multiunit or multicomponent retail package. -/
structure InsideContainer where
  ownDeclaration   : Bool  -- the inside container bears its own declaration
  outerComplies    : Bool  -- the retail package's labeling meets all of 701.3
  notSeparated     : Bool  -- not intended to be, and not customarily, separated for retail sale
  deriving Repr, DecidableEq

def InsideContainer.ok (c : InsideContainer) : Bool :=
  c.ownDeclaration || (c.outerComplies && c.notSeparated)

theorem r701_3_q_mustNot :
    NeverWithout (gatedStep InsideContainer.ok) Gated.Done (Gated.Complete InsideContainer.ok) := gated_mustNot _
theorem r701_3_q_must :
    DoesWhenAllowed (gatedStep InsideContainer.ok) () Gated.Done (Gated.Complete InsideContainer.ok) :=
  gated_must _
theorem r701_3_q_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete InsideContainer.ok) :=
  gated_doNothingFails _ ⟨false, true, true⟩ rfl

/-- An inside container sold separately at retail carries its own declaration. -/
theorem separable_inside_needs_own_list : InsideContainer.ok ⟨false, true, false⟩ = false := rfl

/-- 701.3(r): a cosmetic sold to consumers by direct mail. -/
structure DirectMail where
  onInfoPanel       : Bool  -- the ordinary route: the declaration is on an information panel
  directMail        : Bool  -- distributed to the consumer by direct mail
  inMailLabeling    : Bool  -- in labeling that accompanies the cosmetic, or the catalog or brochure
  letters16th       : Bool  -- in letters not less than 1/16 inch high
  conspicuousEach   : Bool  -- (r)(1) conspicuous, and the consumer can tell which list is which
  noticeOnPackage   : Bool  -- (r)(2) notice on top of or in the package, visible on opening,
                            --     in letters not less than 3/16 inch
  noticeSaysWhere   : Bool  -- (r)(2)(i) where the declarations are
  noticeMailCopy    : Bool  -- (r)(2)(ii) a copy will be mailed promptly on request
  noticeNameAddress : Bool  -- (r)(2)(iii) name and place of business of the mail order distributor
  mailsPromptly     : Bool  -- (r)(3) the distributor promptly mails a copy on request
  deriving Repr, DecidableEq

def DirectMail.ok (d : DirectMail) : Bool :=
  d.onInfoPanel ||
    (d.directMail && d.inMailLabeling && d.letters16th && d.conspicuousEach && d.noticeOnPackage &&
      d.noticeSaysWhere && d.noticeMailCopy && d.noticeNameAddress && d.mailsPromptly)

theorem r701_3_r_mustNot :
    NeverWithout (gatedStep DirectMail.ok) Gated.Done (Gated.Complete DirectMail.ok) := gated_mustNot _
theorem r701_3_r_must :
    DoesWhenAllowed (gatedStep DirectMail.ok) () Gated.Done (Gated.Complete DirectMail.ok) := gated_must _
theorem r701_3_r_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete DirectMail.ok) :=
  gated_doNothingFails _ ⟨false, true, true, true, true, true, true, true, true, true⟩ rfl

/-- A catalog declaration with no notice in the package does not count. -/
theorem catalog_needs_notice :
    DirectMail.ok ⟨false, true, true, true, true, false, true, true, true, true⟩ = false := rfl

/-! ## 701.9(a): moving an unlabeled cosmetic for processing elsewhere -/

/-- An unlabeled shipment sent to another establishment for processing, labeling, or repacking. -/
structure Shipment where
  introducerIsOperator : Bool  -- (a)(1) the sender operates the receiving establishment
  writtenAgreement     : Bool  -- (a)(2) otherwise: a written agreement
  signedByBoth         : Bool  --   signed by the sender and the operator
  addressesOfBoth      : Bool  --   with both post office addresses
  specsEnsureCompliance : Bool --   with specifications that, if followed, keep the cosmetic from
                               --   being adulterated or misbranded
  forProcessingElsewhere : Bool -- (a) in accordance with the practice of the trade, it is to be
                               --   processed, labeled, or repacked in substantial quantity at an
                               --   establishment other than where originally processed or packed
  deriving Repr, DecidableEq

/-- 701.9(a): the shipment may move without the label only when it is going to be processed,
labeled, or repacked in substantial quantity at another establishment, as the trade does, and then
only under one of the regulation's two routes. -/
def Shipment.ok (s : Shipment) : Bool :=
  s.forProcessingElsewhere &&
  (s.introducerIsOperator ||
    (s.writtenAgreement && s.signedByBoth && s.addressesOfBoth && s.specsEnsureCompliance))

theorem r701_9_a_mustNot :
    NeverWithout (gatedStep Shipment.ok) Gated.Done (Gated.Complete Shipment.ok) := gated_mustNot _
theorem r701_9_a_must :
    DoesWhenAllowed (gatedStep Shipment.ok) () Gated.Done (Gated.Complete Shipment.ok) := gated_must _
theorem r701_9_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Shipment.ok) :=
  gated_doNothingFails _ ⟨false, true, true, true, true, true⟩ rfl

/-- An agreement nobody signed does not support the exemption. -/
theorem unsigned_agreement_fails : Shipment.ok ⟨false, true, false, true, true, true⟩ = false := rfl
/-- Operating the receiving site is not enough on its own: the shipment must be going there to be
processed, labeled, or repacked in substantial quantity. -/
theorem own_site_needs_purpose : Shipment.ok ⟨true, false, false, false, false, false⟩ = false := rfl

/-- 701.9(a)(2): an officer or employee of the Department asks to see a party's copy of the
agreement. -/
structure AgreementRequest where
  requested            : Bool  -- an officer or employee of the Department asked
  reasonableHour       : Bool  -- at a reasonable hour
  madeAvailable        : Bool  -- the copy was made available for inspection
  deriving Repr, DecidableEq

/-- The copy is shown to any such officer or employee who asks at a reasonable hour. -/
def AgreementRequest.ok (r : AgreementRequest) : Bool :=
  !(r.requested && r.reasonableHour) || r.madeAvailable

theorem r701_9_a2_show_mustNot :
    NeverWithout (gatedStep AgreementRequest.ok) Gated.Done (Gated.Complete AgreementRequest.ok) :=
  gated_mustNot _
theorem r701_9_a2_show_must :
    DoesWhenAllowed (gatedStep AgreementRequest.ok) () Gated.Done (Gated.Complete AgreementRequest.ok) :=
  gated_must _
theorem r701_9_a2_show_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AgreementRequest.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- Refusing an inspector who asks at a reasonable hour fails. -/
theorem refusing_to_show_agreement_fails : AgreementRequest.ok ⟨true, true, false⟩ = false := rfl

/-- 701.9(a)(2): a copy of the agreement may be discarded only 24 months (2 years) or more after the
final shipment or delivery from the establishment. -/
def CopyDiscard.ok (monthsSinceFinalShipment : Nat) : Bool := decide (24 ≤ monthsSinceFinalShipment)

theorem r701_9_a2_mustNot :
    NeverWithout (gatedStep CopyDiscard.ok) Gated.Done (Gated.Complete CopyDiscard.ok) := gated_mustNot _
theorem r701_9_a2_must :
    DoesWhenAllowed (gatedStep CopyDiscard.ok) () Gated.Done (Gated.Complete CopyDiscard.ok) := gated_must _
theorem r701_9_a2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CopyDiscard.ok) :=
  gated_doNothingFails _ 24 rfl

/-- 23 months after the final shipment is too early. -/
theorem twenty_three_months_too_early : CopyDiscard.ok 23 = false := rfl

/-! ## 701.10: the principal display panel -/

/-- Where the mandatory information sits. -/
structure Panel where
  requiredOnPdp      : Bool  -- the information required on the principal display panel is there
  alternatePanels    : Bool  -- the package bears alternate principal display panels
  duplicatedOnEach   : Bool  -- then: it is duplicated on each of them
  cylindrical        : Bool  -- a cylindrical or nearly cylindrical container
  withinDisplayed40  : Bool  -- then: it lies within the 40 percent most likely to be displayed
  deriving Repr, DecidableEq

def Panel.ok_dup (p : Panel) : Bool := p.requiredOnPdp && (!p.alternatePanels || p.duplicatedOnEach)
def Panel.ok_40 (p : Panel) : Bool := !p.cylindrical || p.withinDisplayed40

theorem r701_10_dup_mustNot :
    NeverWithout (gatedStep Panel.ok_dup) Gated.Done (Gated.Complete Panel.ok_dup) := gated_mustNot _
theorem r701_10_dup_must :
    DoesWhenAllowed (gatedStep Panel.ok_dup) () Gated.Done (Gated.Complete Panel.ok_dup) := gated_must _
theorem r701_10_dup_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Panel.ok_dup) :=
  gated_doNothingFails _ ⟨true, true, true, false, false⟩ rfl

theorem r701_10_40_mustNot :
    NeverWithout (gatedStep Panel.ok_40) Gated.Done (Gated.Complete Panel.ok_40) := gated_mustNot _
theorem r701_10_40_must :
    DoesWhenAllowed (gatedStep Panel.ok_40) () Gated.Done (Gated.Complete Panel.ok_40) := gated_must _
theorem r701_10_40_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Panel.ok_40) :=
  gated_doNothingFails _ ⟨true, false, false, true, true⟩ rfl

/-- The shape of the side that bears the principal display panel (tops, bottoms, flanges, shoulders
and necks already left out of the measurements). -/
inductive Shape where
  | rectangle (height width : Nat)          -- 701.10(a)
  | cylinder (height circumference : Nat)   -- 701.10(b)
  | other (totalSurface : Nat)              -- 701.10(c)
  | obviousTop (topSurface : Nat)           -- 701.10(c) proviso: an obvious panel such as a top
  deriving Repr, DecidableEq

/-- 701.10: the area of the principal display panel, in hundredths of a square unit, so that
"40 percent" is exact in whole numbers. -/
def pdpAreaHundredths : Shape → Nat
  | .rectangle h w   => h * w * 100
  | .cylinder h c    => h * c * 40
  | .other t         => t * 40
  | .obviousTop t    => t * 100

/-- A cylinder 4 inches high and 10 inches around has a panel area of 16 square inches. -/
theorem cylinder_example : pdpAreaHundredths (.cylinder 4 10) = 1600 := by decide
/-- A 3 by 5 inch carton side has a panel area of 15 square inches. -/
theorem rectangle_example : pdpAreaHundredths (.rectangle 3 5) = 1500 := by decide

/-! ## 701.11: statement of identity -/

structure Identity where
  onPdp             : Bool  -- (a) on the principal display panel
  principalFeature  : Bool  -- (a) as one of its principal features
  commonName        : Bool  -- (b)(1)
  descriptiveName   : Bool  -- (b)(2) an appropriately descriptive name
  fancifulName      : Bool  -- (b)(2) a fanciful name understood by the public
  natureObvious     : Bool  -- (b)(2) allowed for a fanciful name only when the nature is obvious
  illustration      : Bool  -- (b)(3) an appropriate illustration or vignette
  bold              : Bool  -- (c)
  parallelToBase    : Bool  -- (c)
  deriving Repr, DecidableEq

def Identity.ok_a (i : Identity) : Bool := i.onPdp && i.principalFeature
/-- (b): one of the regulation's routes, each with its condition (D9). -/
def Identity.ok_b (i : Identity) : Bool :=
  i.commonName || i.descriptiveName || (i.fancifulName && i.natureObvious) || i.illustration
def Identity.ok_c_bold (i : Identity) : Bool := i.onPdp && i.bold
def Identity.ok_c_parallel (i : Identity) : Bool := i.parallelToBase

def goodIdentity : Identity := ⟨true, true, true, false, false, false, false, true, true⟩

theorem r701_11_a_mustNot :
    NeverWithout (gatedStep Identity.ok_a) Gated.Done (Gated.Complete Identity.ok_a) := gated_mustNot _
theorem r701_11_a_must :
    DoesWhenAllowed (gatedStep Identity.ok_a) () Gated.Done (Gated.Complete Identity.ok_a) := gated_must _
theorem r701_11_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Identity.ok_a) :=
  gated_doNothingFails _ goodIdentity rfl

theorem r701_11_b_mustNot :
    NeverWithout (gatedStep Identity.ok_b) Gated.Done (Gated.Complete Identity.ok_b) := gated_mustNot _
theorem r701_11_b_must :
    DoesWhenAllowed (gatedStep Identity.ok_b) () Gated.Done (Gated.Complete Identity.ok_b) := gated_must _
theorem r701_11_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Identity.ok_b) :=
  gated_doNothingFails _ goodIdentity rfl

/-- A fanciful name alone, for a product whose nature is not obvious, is not a statement of
identity. -/
theorem fanciful_needs_obvious_nature :
    Identity.ok_b ⟨true, true, false, false, true, false, false, true, true⟩ = false := rfl

theorem r701_11_c_bold_mustNot :
    NeverWithout (gatedStep Identity.ok_c_bold) Gated.Done (Gated.Complete Identity.ok_c_bold) :=
  gated_mustNot _
theorem r701_11_c_bold_must :
    DoesWhenAllowed (gatedStep Identity.ok_c_bold) () Gated.Done (Gated.Complete Identity.ok_c_bold) :=
  gated_must _
theorem r701_11_c_bold_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Identity.ok_c_bold) :=
  gated_doNothingFails _ goodIdentity rfl

theorem r701_11_c_parallel_mustNot :
    NeverWithout (gatedStep Identity.ok_c_parallel) Gated.Done (Gated.Complete Identity.ok_c_parallel) :=
  gated_mustNot _
theorem r701_11_c_parallel_must :
    DoesWhenAllowed (gatedStep Identity.ok_c_parallel) () Gated.Done
      (Gated.Complete Identity.ok_c_parallel) := gated_must _
theorem r701_11_c_parallel_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Identity.ok_c_parallel) :=
  gated_doNothingFails _ goodIdentity rfl

/-! ## 701.12: name and place of business -/

structure NameStatement where
  conspicuous         : Bool  -- (a) name and place of business stated conspicuously on the label
  correctName         : Bool  -- (b) the actual corporate name, or the name the business is conducted under
  madeByNamedPerson   : Bool  -- (c) the named person manufactured the cosmetic
  connectionPhrase    : Bool  -- (c) otherwise: "Manufactured for", "Distributed by", or similar
  streetOrDirectory   : Bool  -- (d) street address, or listed in a current city or telephone directory
  cityStateZip        : Bool  -- (d) city, State, and ZIP Code
  deriving Repr, DecidableEq

def NameStatement.ok_a (n : NameStatement) : Bool := n.conspicuous
def NameStatement.ok_b (n : NameStatement) : Bool := n.correctName
def NameStatement.ok_c (n : NameStatement) : Bool := n.madeByNamedPerson || n.connectionPhrase
def NameStatement.ok_d (n : NameStatement) : Bool := n.streetOrDirectory && n.cityStateZip

def goodName : NameStatement := ⟨true, true, true, false, true, true⟩

theorem r701_12_a_mustNot :
    NeverWithout (gatedStep NameStatement.ok_a) Gated.Done (Gated.Complete NameStatement.ok_a) := gated_mustNot _
theorem r701_12_a_must :
    DoesWhenAllowed (gatedStep NameStatement.ok_a) () Gated.Done (Gated.Complete NameStatement.ok_a) :=
  gated_must _
theorem r701_12_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete NameStatement.ok_a) :=
  gated_doNothingFails _ goodName rfl

theorem r701_12_b_mustNot :
    NeverWithout (gatedStep NameStatement.ok_b) Gated.Done (Gated.Complete NameStatement.ok_b) := gated_mustNot _
theorem r701_12_b_must :
    DoesWhenAllowed (gatedStep NameStatement.ok_b) () Gated.Done (Gated.Complete NameStatement.ok_b) :=
  gated_must _
theorem r701_12_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete NameStatement.ok_b) :=
  gated_doNothingFails _ goodName rfl

theorem r701_12_c_mustNot :
    NeverWithout (gatedStep NameStatement.ok_c) Gated.Done (Gated.Complete NameStatement.ok_c) := gated_mustNot _
theorem r701_12_c_must :
    DoesWhenAllowed (gatedStep NameStatement.ok_c) () Gated.Done (Gated.Complete NameStatement.ok_c) :=
  gated_must _
theorem r701_12_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete NameStatement.ok_c) :=
  gated_doNothingFails _ goodName rfl

/-- A distributor's name with no "Distributed by", on a product someone else made, fails. -/
theorem distributor_needs_phrase : NameStatement.ok_c ⟨true, true, false, false, true, true⟩ = false := rfl

theorem r701_12_d_mustNot :
    NeverWithout (gatedStep NameStatement.ok_d) Gated.Done (Gated.Complete NameStatement.ok_d) := gated_mustNot _
theorem r701_12_d_must :
    DoesWhenAllowed (gatedStep NameStatement.ok_d) () Gated.Done (Gated.Complete NameStatement.ok_d) :=
  gated_must _
theorem r701_12_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete NameStatement.ok_d) :=
  gated_doNothingFails _ goodName rfl

/-! ## 701.13: net quantity of contents -/

/-- 701.13(i) and the closing paragraph: the smallest letter height for the net quantity, in 64ths
of an inch, from the area of the principal display panel in hundredths of a square inch (the unit of
`pdpAreaHundredths`). Blown, embossed, or molded lettering adds 1/16 inch (4/64). -/
def minNetQtyHeight64 (areaHundredths : Nat) (molded : Bool) : Nat :=
  let base :=
    if areaHundredths ≤ 500 then 4            -- 5 sq in or less: 1/16 inch
    else if areaHundredths ≤ 2500 then 8      -- over 5 to 25: 1/8 inch
    else if areaHundredths ≤ 10000 then 12    -- over 25 to 100: 3/16 inch
    else if areaHundredths ≤ 40000 then 16    -- over 100 (to 400): 1/4 inch
    else 32                                   -- over 400: 1/2 inch
  if molded then base + 4 else base

/-- A 16 square inch cylinder panel needs letters at least 1/8 inch high. -/
theorem sixteen_sq_in_needs_eighth : minNetQtyHeight64 (pdpAreaHundredths (.cylinder 4 10)) false = 8 := by
  decide
/-- Exactly 5 square inches is still the smallest class; molded lettering adds 1/16 inch. -/
theorem five_sq_in_molded : minNetQtyHeight64 500 false = 4 ∧ minNetQtyHeight64 500 true = 8 := by decide

/-- The net quantity declaration on one package. -/
structure NetQty where
  present          : Bool  -- (a) a declaration is on the label
  rightKindOfUnit  : Bool  -- (a) fluid measure for liquids, weight for solids, semisolids, viscous
                           --     products and mixtures, unless an established custom allows another
  usUnits          : Bool  -- (b) avoirdupois pound and ounce; U.S. gallon and its parts, at 68 °F
  fractionsOk      : Bool  -- (d) halves to thirty-seconds, lowest terms; decimals at most 2 places
  unitFormatOk     : Bool  -- (j), (k), (o), (p) the required units, order, parentheses, "net weight"
  augmented        : Bool  -- (c) count, length or area augmented when it alone does not inform
  accurate         : Bool  -- (g), (s) accurate, without wrappers; aerosols: what will be expelled
  onEachPdp        : Bool  -- (e) on the principal display panel, duplicated on each alternate one
  distinct         : Bool  -- (f) a distinct item, separated by the required spaces
  noExaggeration   : Bool  -- (f), (q) no "giant pint", "full quart" or similar, anywhere
  bottom30         : Bool  -- (f) within the bottom 30 percent of the area of the label panel
  bottom30Waived   : Bool  -- (f)(1)-(2) panel of 5 sq in or less, or a non-separable inner container
  boldContrast     : Bool  -- (h) conspicuous, legible boldface in distinct contrast
  ratioOk          : Bool  -- (h)(1) letters no more than 3 times as high as wide
  heightOk         : Bool  -- (h)(2)-(3), (i): letters (lower-case "o" if lower case is used) and
                           --     half-height fraction numerals meet `minNetQtyHeight64`
  parallelToBase   : Bool  -- (f) in line generally parallel to the base on which the package rests
                           --     as designed to be displayed; never waived by (f)(1)
  abbreviationsOk  : Bool  -- (n) only the abbreviations 701.13(n) lists, and none other
  deriving Repr, DecidableEq

def NetQty.ok_content (n : NetQty) : Bool :=
  n.present && n.rightKindOfUnit && n.usUnits && n.fractionsOk && n.unitFormatOk && n.augmented &&
  n.accurate && n.abbreviationsOk
/-- (f): the small-panel waiver of (f)(1) (and the inner-container waiver of (f)(2)) lifts only the
bottom-30-percent placement; the statement still runs parallel to the base. -/
def NetQty.ok_place (n : NetQty) : Bool :=
  n.onEachPdp && n.distinct && n.noExaggeration && n.parallelToBase && (n.bottom30 || n.bottom30Waived)
def NetQty.ok_type (n : NetQty) : Bool := n.boldContrast && n.ratioOk && n.heightOk

def goodNetQty : NetQty :=
  ⟨true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true⟩

/-- A small panel's statement running up the side, not parallel to the base, fails even though
the bottom-30-percent placement is waived. -/
theorem small_panel_still_parallel :
    NetQty.ok_place { goodNetQty with bottom30 := false, bottom30Waived := true, parallelToBase := false }
      = false := rfl
/-- (n): an abbreviation the regulation does not list fails the content check. -/
theorem unlisted_abbreviation_fails :
    NetQty.ok_content { goodNetQty with abbreviationsOk := false } = false := rfl

theorem r701_13_content_mustNot :
    NeverWithout (gatedStep NetQty.ok_content) Gated.Done (Gated.Complete NetQty.ok_content) := gated_mustNot _
theorem r701_13_content_must :
    DoesWhenAllowed (gatedStep NetQty.ok_content) () Gated.Done (Gated.Complete NetQty.ok_content) :=
  gated_must _
theorem r701_13_content_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete NetQty.ok_content) :=
  gated_doNothingFails _ goodNetQty rfl

theorem r701_13_place_mustNot :
    NeverWithout (gatedStep NetQty.ok_place) Gated.Done (Gated.Complete NetQty.ok_place) := gated_mustNot _
theorem r701_13_place_must :
    DoesWhenAllowed (gatedStep NetQty.ok_place) () Gated.Done (Gated.Complete NetQty.ok_place) :=
  gated_must _
theorem r701_13_place_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete NetQty.ok_place) :=
  gated_doNothingFails _ goodNetQty rfl

theorem r701_13_type_mustNot :
    NeverWithout (gatedStep NetQty.ok_type) Gated.Done (Gated.Complete NetQty.ok_type) := gated_mustNot _
theorem r701_13_type_must :
    DoesWhenAllowed (gatedStep NetQty.ok_type) () Gated.Done (Gated.Complete NetQty.ok_type) :=
  gated_must _
theorem r701_13_type_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete NetQty.ok_type) :=
  gated_doNothingFails _ goodNetQty rfl

/-- "Giant pint" blocks the label, wherever it appears. -/
theorem exaggeration_blocks : NetQty.ok_place { goodNetQty with noExaggeration := false } = false := rfl

end GmpRules.Part701
