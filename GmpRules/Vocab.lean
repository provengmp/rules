import GmpRules.Core

/-!
# 21 CFR 210.3: the shared vocabulary

Before any rule can be checked, everyone has to agree what the words mean. In most businesses
that is the hard part ("what is an order?"). For drug GMP, FDA already wrote the answer down in
21 CFR 210.3, and Parts 211, 225 and 226 use these meanings. This file turns those definitions
into Lean types so every rule in the rule set speaks the same language.

Where a definition leaves a real choice open, the choice is named in the section's YAML under
`open_questions`, and where two readings are possible, both are written here so they can be
compared.
-/

namespace GmpRules.Vocab

/-- 210.3(b)(2) **Batch**: a specific quantity, meant to be uniform within limits, made under
**one** manufacturing order during **one** cycle of manufacture. A structure field holds exactly
one value, so "single order, same cycle" is built into the type. -/
structure Batch where
  id                 : Nat
  quantity           : Nat
  manufacturingOrder : Nat
  cycle              : Nat
  deriving Repr, DecidableEq

/-- Two units belong to the same batch only if they share the order and the cycle. -/
def SameOrderAndCycle (a b : Batch) : Prop :=
  a.manufacturingOrder = b.manufacturingOrder ∧ a.cycle = b.cycle

/-- 210.3(b)(10) **Lot**: one of three things. A whole batch; an identified portion of a batch;
or, for a continuous process, an identified amount made in a unit of time or quantity. -/
inductive Lot where
  | wholeBatch (b : Batch)
  | portion    (b : Batch) (portionId : Nat)
  | continuous (runId : Nat) (unitAmount : Nat)
  deriving Repr, DecidableEq

/-- The batch a lot came from, when it came from one. A continuous-process lot has none. -/
def Lot.batch? : Lot → Option Batch
  | .wholeBatch b => some b
  | .portion b _  => some b
  | .continuous _ _ => none

/-- Every batch is a lot (the first form). -/
theorem every_batch_is_a_lot (b : Batch) : ∃ l : Lot, l.batch? = some b :=
  ⟨.wholeBatch b, rfl⟩

/-- 210.3(b)(11) **Lot number**: a code "from which the complete history ... can be determined".
A code shared by two different lots cannot determine one history, so at the least the
numbering must give different lots different numbers. (Whether numbers may be reused over
time or across products is a company decision; see `open_questions`.) -/
def Traceable {L N : Type} (number : L → N) : Prop :=
  Function.Injective number

/-- A numbering that gives two different lots the same code is not traceable. -/
theorem shared_number_not_traceable {L N : Type} (number : L → N) (a b : L)
    (different : a ≠ b) (same : number a = number b) : ¬ Traceable number := by
  intro t
  exact different (t same)

/-- 210.3(b)(7)–(8) Every component is either an **active** ingredient or an **inactive** one:
"inactive ingredient means any component other than an active ingredient". -/
inductive IngredientKind where
  | active
  | inactive
  deriving Repr, DecidableEq

/-- 210.3(b)(3) **Component**: any ingredient intended for use in manufacture, *including those
that may not appear in the drug product* (a processing solvent is still a component). -/
structure Component where
  name             : String
  kind             : IngredientKind
  appearsInProduct : Bool
  deriving Repr

/-- A component that never appears in the finished product is still a component, so every
component rule applies to it. -/
def processingSolvent : Component :=
  { name := "processing solvent", kind := .inactive, appearsInProduct := false }

/-- 210.3(b)(8) "Inactive ingredient means any component other than an active ingredient":
the two kinds cover every component, with nothing left over. -/
theorem inactive_iff_not_active (c : Component) : c.kind = .inactive ↔ c.kind ≠ .active := by
  cases h : c.kind <;> simp

/-- 210.3(b)(15) **Quality control unit**: any person or organizational element the firm
designates. The definition allows one person; it does not require a department. -/
structure Firm where
  qualityControlUnit : List String   -- the people or groups designated
  deriving Repr

/-- ProvenGMP baseline assumption, for Parts 211 and 111: the quality control unit
may be staffed inside the firm or from outside it. 111.3 says so for dietary supplements ("within
or outside of your organization"); 210.3 is silent. Either way the designating firm stays
responsible: FDA's 2016 Quality Agreements guidance says no party "may delegate any of its
responsibilities to comply with CGMP through the quality agreement or any other means." -/
inductive QcuStaffing where
  | inHouse
  | outside   -- a consultant, a contract quality unit, a parent or sister company
  deriving Repr, DecidableEq

/-- One designation of the quality control unit: which firm designated whom, and how it is staffed. -/
structure QcuDesignation where
  firm     : String
  member   : String
  staffing : QcuStaffing
  deriving Repr

/-- Who answers for CGMP compliance: always the designating firm. -/
def QcuDesignation.responsibleFirm (d : QcuDesignation) : String := d.firm

/-- Staffing the unit from outside never moves responsibility away from the designating firm. -/
theorem responsibility_stays_with_firm (d : QcuDesignation) (s : QcuStaffing) :
    ({ d with staffing := s } : QcuDesignation).responsibleFirm = d.responsibleFirm := rfl

/-- An outside-staffed quality control unit is a valid designation under the working assumption. -/
theorem outside_qcu_allowed : ∃ d : QcuDesignation, d.staffing = .outside :=
  ⟨{ firm := "Example Pharma LLC", member := "Contract QA, Inc.", staffing := .outside }, rfl⟩

/-- 210.3(b)(16) **Strength**: concentration *and/or* potency. At least one must be stated. -/
structure Strength where
  concentration : Option (Nat × Nat)   -- amount per amount, e.g. mg per mL
  potency       : Option Nat           -- units against a reference standard
  statedOne     : concentration.isSome ∨ potency.isSome

/-- 210.3(b)(17)–(19) **Percentage of theoretical yield**: actual yield divided by theoretical
yield at the same phase, as a percentage. To keep the arithmetic exact, "the percentage is at
least `p`" is written without division: `p × theoretical ≤ 100 × actual`. -/
def YieldAtLeast (actual theoretical p : Nat) : Prop := p * theoretical ≤ 100 * actual

/-- "The percentage is at most `p`." -/
def YieldAtMost (actual theoretical p : Nat) : Prop := 100 * actual ≤ p * theoretical

instance (a t p : Nat) : Decidable (YieldAtLeast a t p) := by unfold YieldAtLeast; infer_instance
instance (a t p : Nat) : Decidable (YieldAtMost a t p) := by unfold YieldAtMost; infer_instance

/-- With no loss at all, the yield is exactly 100 percent. -/
theorem full_yield (t : Nat) : YieldAtLeast t t 100 ∧ YieldAtMost t t 100 := by
  unfold YieldAtLeast YieldAtMost; omega

/-- Example: 485 units actual from 500 theoretical is 97 percent, inside a 95–102 percent window. -/
example : YieldAtLeast 485 500 95 ∧ YieldAtMost 485 500 102 := by decide

/-- 210.3(b)(5) **Fiber**: a particle "with a length at least three times greater than its
width". Read literally, "three times greater than" can mean 3× the width or 4× (the width plus
three times more). Both readings are written out, and Lean shows they disagree. -/
def IsFiberTimes3 (length width : Nat) : Prop := length ≥ 3 * width
def IsFiberPlus3x (length width : Nat) : Prop := length ≥ 4 * width

instance (l w : Nat) : Decidable (IsFiberTimes3 l w) := by unfold IsFiberTimes3; infer_instance
instance (l w : Nat) : Decidable (IsFiberPlus3x l w) := by unfold IsFiberPlus3x; infer_instance

/-- A particle 3 µm long and 1 µm wide is a fiber under one reading and not the other. -/
theorem fiber_readings_differ : IsFiberTimes3 3 1 ∧ ¬ IsFiberPlus3x 3 1 := by decide

/-- **ProvenGMP baseline: a fiber is a particle whose length is at least three
times its width** (length ≥ 3 × width). This is also the stricter reading: it counts more particles
as fibers than the 4× reading does. -/
def IsFiber (length width : Nat) : Prop := IsFiberTimes3 length width

instance (l w : Nat) : Decidable (IsFiber l w) := by unfold IsFiber; infer_instance

/-- The decided reading is at least as strict as the other: every 4× fiber is a fiber. -/
theorem fiber_decided_is_stricter (l w : Nat) (h : IsFiberPlus3x l w) : IsFiber l w := by
  unfold IsFiber IsFiberTimes3; unfold IsFiberPlus3x at h; omega

/-- A 3-by-1 particle is a fiber under the decided reading. -/
example : IsFiber 3 1 := by decide

/-- 210.3(b)(22) **Gang-printed labeling**: labeling cut from a sheet that carries more than one
item of labeling. -/
structure LabelSheet where
  items : List String
  deriving Repr

def LabelSheet.gangPrinted (s : LabelSheet) : Bool := s.items.length > 1

example : (LabelSheet.mk ["10 mg label", "20 mg label"]).gangPrinted = true := by decide
example : (LabelSheet.mk ["10 mg label"]).gangPrinted = false := by decide

/-- 210.3(b)(4) **Drug product**: a finished dosage form that contains an active ingredient, OR a
finished dosage form with no active ingredient that is intended to be used as a placebo. -/
structure DosageForm where
  finished            : Bool
  hasActive           : Bool
  intendedAsPlacebo   : Bool
  deriving Repr, DecidableEq

def DosageForm.isDrugProduct (d : DosageForm) : Bool :=
  d.finished && (d.hasActive || d.intendedAsPlacebo)

/-- A placebo is a drug product: every rule about drug products covers it. -/
theorem placebo_is_drug_product :
    DosageForm.isDrugProduct { finished := true, hasActive := false, intendedAsPlacebo := true } = true := rfl

/-- An unfinished form is not a drug product (it is in-process material). -/
theorem unfinished_is_not_drug_product (a p : Bool) :
    DosageForm.isDrugProduct { finished := false, hasActive := a, intendedAsPlacebo := p } = false := rfl

/-- 210.3(b)(9) **In-process material**: any material fabricated, compounded, blended, or derived by
chemical reaction that is produced for, and used in, the preparation of the drug product. Both halves
count: produced FOR the drug product, and USED IN preparing it. -/
structure Material where
  madeHere          : Bool   -- fabricated, compounded, blended, or derived by chemical reaction
  producedForProduct : Bool
  usedInPreparation : Bool
  deriving Repr, DecidableEq

def Material.isInProcess (m : Material) : Bool :=
  m.madeHere && m.producedForProduct && m.usedInPreparation

example : Material.isInProcess ⟨true, true, true⟩ = true := rfl

/-- 210.3(b)(6) **Nonfiber releasing filter**: after appropriate pretreatment (such as washing or
flushing), it releases no fibers into what is filtered. Untreated, or releasing any fiber, it is not. -/
structure Filter where
  pretreated      : Bool   -- the appropriate pretreatment was done
  fibersReleased  : Nat    -- fibers found in the filtrate after that pretreatment
  deriving Repr, DecidableEq

def Filter.nonfiberReleasing (f : Filter) : Bool := f.pretreated && f.fibersReleased == 0

theorem one_fiber_is_releasing : Filter.nonfiberReleasing ⟨true, 1⟩ = false := rfl
theorem untreated_filter_does_not_qualify : Filter.nonfiberReleasing ⟨false, 0⟩ = false := rfl

/-- 210.3(b)(12) **Manufacture, processing, packing, or holding**: includes packaging and labeling
operations, testing, and quality control. A rule that applies to "manufacture, processing, packing,
or holding" applies to every one of these activities. -/
inductive Activity where
  | manufacture | processing | packing | holding
  | packagingAndLabeling | testing | qualityControl
  deriving Repr, DecidableEq

def Activity.isManufacturingProcessingPackingOrHolding : Activity → Bool
  | _ => true

/-- Testing and quality control staff are covered: 211.25(a) applies to them. -/
theorem testing_and_qc_are_covered :
    Activity.isManufacturingProcessingPackingOrHolding .testing = true ∧
    Activity.isManufacturingProcessingPackingOrHolding .qualityControl = true := ⟨rfl, rfl⟩

end GmpRules.Vocab
