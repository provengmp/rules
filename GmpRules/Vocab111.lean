import GmpRules.Core
import GmpRules.Vocab

/-!
# 21 CFR 111.3: the vocabulary of the dietary supplement rules

Part 111 uses many of the same words as Part 211, and some of them mean something slightly different.
A rule written with the drug words does not carry over by itself. This file defines the Part 111 words
again, and says where each one differs from 21 CFR 210.3.
-/

namespace GmpRules.Vocab111
open GmpRules

/-- 111.3 **Batch**: a specific, uniform quantity, produced during a specified time period according to a
single manufacturing **record** during the same cycle of manufacture.
Different from 210.3: "record" in place of "order", and a stated time period. -/
structure Batch where
  id                  : Nat
  quantity            : Nat
  manufacturingRecord : Nat
  periodStart         : Nat
  periodEnd           : Nat
  cycle               : Nat
  deriving Repr, DecidableEq

/-- Two quantities made from two manufacturing records are never one batch. -/
theorem two_records_two_batches (a b : Batch) (h : a.manufacturingRecord ≠ b.manufacturingRecord) : a ≠ b := by
  intro same
  exact h (by rw [same])

/-- 111.3 **Lot**: a batch, an identified portion of a batch, or an identified amount from a continuous
process. The same three forms as 210.3, tied here to specifications for identity, purity, strength, and
composition. -/
inductive Lot where
  | wholeBatch (b : Batch)
  | portion    (b : Batch) (portionId : Nat)
  | continuous (runId : Nat) (unitAmount : Nat)
  deriving Repr, DecidableEq

/-- 111.3 **Component**: any substance intended for use in manufacture, even one that does not appear in
the finished batch. -/
structure Component where
  name              : String
  dietaryIngredient : Bool   -- as described in section 201(ff) of the act
  inFinishedBatch   : Bool   -- intended to be present in the finished batch
  deriving Repr

/-- 111.3 **Ingredient**: a component that is intended to be present in the finished batch. Part 211 has
no such narrower word. -/
def Component.isIngredient (c : Component) : Bool := c.inFinishedBatch

/-- A solvent that is dried off is a component and not an ingredient, so the component rules apply to it
and the ingredient rules do not. -/
theorem solvent_is_not_ingredient :
    (Component.mk "extraction solvent" false false).isIngredient = false := rfl

/-- 111.3 **Contact surface**: a surface that touches a component or supplement, or one that drains onto
it or onto such a surface in normal operations. 210.3 has no definition. -/
structure Surface where
  touchesProduct        : Bool
  drainsOntoProduct     : Bool
  drainsOntoContactArea : Bool
  deriving Repr, DecidableEq

def Surface.isContact (s : Surface) : Bool :=
  s.touchesProduct || s.drainsOntoProduct || s.drainsOntoContactArea

/-- A pipe that drips into an open tank is a contact surface, although it never touches the product. -/
theorem dripping_pipe_is_contact : Surface.isContact ⟨false, true, false⟩ = true := rfl

/-- 111.3 **Quality**: the supplement consistently meets its specifications **and** its limits on
contaminants **and** was made and held under conditions that prevent adulteration. -/
structure QualityFacts where
  identity          : Bool
  purity            : Bool
  strength          : Bool
  composition       : Bool
  contaminantLimits : Bool
  properConditions  : Bool   -- manufactured, packaged, labeled, and held to prevent adulteration
  deriving Repr, DecidableEq

def QualityFacts.hasQuality (q : QualityFacts) : Bool :=
  q.identity && q.purity && q.strength && q.composition && q.contaminantLimits && q.properConditions

/-- Passing every test is not enough: a supplement made under bad conditions does not have quality. -/
theorem passing_tests_is_not_quality : QualityFacts.hasQuality ⟨true, true, true, true, true, false⟩ = false := rfl

/-- 111.3 **Quality control personnel**: any person, persons, or group, **within or outside** the
organization, whom the firm designates. 210.3 says "quality control unit" and is silent on "outside".
The same staffing type is used for both parts (a ProvenGMP baseline assumption). -/
structure QualityControlPersonnel where
  firm       : String
  designated : List (String × Vocab.QcuStaffing)
  deriving Repr

/-- Someone has been designated. -/
def QualityControlPersonnel.filled (q : QualityControlPersonnel) : Bool := !q.designated.isEmpty

/-- An outside person alone can fill the role. -/
theorem outside_person_can_fill :
    (QualityControlPersonnel.mk "Example Supplements LLC" [("Contract QC", .outside)]).filled = true := rfl

/-- How a complaint reached the firm. -/
inductive Channel where
  | written | electronic | oral
  deriving Repr, DecidableEq

/-- 111.3 **Product complaint**: any allegation of concern with quality that could be related to good
manufacturing practice. Part 211 does not define the word. -/
structure Communication where
  channel           : Channel
  concernsQuality   : Bool
  couldRelateToCgmp : Bool
  deriving Repr, DecidableEq

def Communication.isComplaint (c : Communication) : Bool := c.concernsQuality && c.couldRelateToCgmp

/-- The channel makes no difference: a telephone call is as much a complaint as a letter. -/
theorem channel_does_not_matter (a b : Channel) (q r : Bool) :
    (Communication.mk a q r).isComplaint = (Communication.mk b q r).isComplaint := rfl

/-- 111.3 **Reprocessing**: using again components or supplements that were removed from manufacturing,
are clean and uncontaminated, and have been made suitable. Part 211 uses the word without defining it. -/
structure Removed where
  uncontaminated : Bool   -- clean and uncontaminated
  madeSuitable   : Bool
  deriving Repr, DecidableEq

def Removed.canReprocess (m : Removed) : Bool := m.uncontaminated && m.madeSuitable

/-- Contaminated material is outside the definition, so it can never be "reprocessed". -/
theorem contaminated_is_not_reprocessing (m : Removed) (h : m.uncontaminated = false) :
    m.canReprocess = false := by simp [Removed.canReprocess, h]

/-- 111.3 **Sanitize**: an effective treatment of an already **cleaned** surface. -/
structure Treatment where
  surfaceCleaned     : Bool
  destroysPathogens  : Bool   -- vegetative cells of microorganisms of public health significance
  reducesOthers      : Bool
  safeForProduct     : Bool   -- does not adversely affect the product or its safety
  deriving Repr, DecidableEq

def Treatment.sanitizes (t : Treatment) : Bool :=
  t.surfaceCleaned && t.destroysPathogens && t.reducesOthers && t.safeForProduct

/-- Spraying sanitizer on a dirty surface is not sanitizing it. -/
theorem dirty_surface_is_not_sanitized : Treatment.sanitizes ⟨false, true, true, true⟩ = false := rfl

/-- 111.3 **Water activity**: the vapor pressure of water in the material, divided by that of pure water
at the same temperature. "At most `limit` thousandths" is written without division. -/
def WaterActivityAtMost (material pure limit : Nat) : Prop := 1000 * material ≤ limit * pure

instance (m p l : Nat) : Decidable (WaterActivityAtMost m p l) := by unfold WaterActivityAtMost; infer_instance

/-- A material at 1,900 pascals, where pure water is at 3,169, has a water activity just under 0.600. -/
theorem water_activity_example : WaterActivityAtMost 1900 3169 600 := by decide

end GmpRules.Vocab111
