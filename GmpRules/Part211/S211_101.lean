import GmpRules.Core
import GmpRules.Interlock
import GmpRules.Part211.TwoPerson

/-!
# 21 CFR 211.101, 211.103 and 211.105: charge-in, yield and equipment identity

* 211.101(a): a batch is formulated to provide at least 100 percent of the labeled amount of active
  ingredient.
* 211.101(b): a component moved to a new container carries its identity with it.
* 211.101(c), (d): a second person checks what was dispensed, and what was added.
* 211.103: yield is worked out at the end of each phase, and checked by a second person.
* 211.105: containers, lines and major equipment always show what they hold; each major item has its
  own code, and the batch record shows which items were used.
-/

namespace GmpRules.Part211.S211_101
open GmpRules GmpRules.Part211.TwoPerson

/-! ## 211.101 What the procedures include -/

/-- The four subjects of 211.101(a) to (d). -/
structure ChargeInProcedure where
  fullAmount       : Bool   -- (a)
  containerId      : Bool   -- (b)
  supervisedCheck  : Bool   -- (c)
  verifiedAddition : Bool   -- (d)
  deriving Repr, DecidableEq

def ChargeInProcedure.complete (p : ChargeInProcedure) : Bool :=
  p.fullAmount && p.containerId && p.supervisedCheck && p.verifiedAddition

theorem r211_101_mustNot :
    NeverWithout (gatedStep ChargeInProcedure.complete) Gated.Done (Gated.Complete ChargeInProcedure.complete) :=
  gated_mustNot _

theorem r211_101_must :
    DoesWhenAllowed (gatedStep ChargeInProcedure.complete) () Gated.Done
      (Gated.Complete ChargeInProcedure.complete) :=
  gated_must _

theorem r211_101_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ChargeInProcedure.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-! ## 211.101(a) Not less than 100 percent -/

/-- A batch formula: the amount of active ingredient per unit the label claims, and the amount the
formula is meant to deliver, in the same units. -/
structure Formula where
  labeled  : Nat
  intended : Nat
  deriving Repr, DecidableEq

/-- The metric: the intended amount is at least 100 percent of the labeled amount. Written without
division, so it is exact. -/
def AtLeastFullLabel (f : Formula) : Prop := 100 * f.labeled ≤ 100 * f.intended

instance (f : Formula) : Decidable (AtLeastFullLabel f) := by unfold AtLeastFullLabel; infer_instance

def Formula.ok (f : Formula) : Bool := decide (AtLeastFullLabel f)

/-- 211.101(a) must not: a batch is never formulated to deliver less than 100 percent of the label. -/
theorem r211_101_a_mustNot :
    NeverWithout (gatedStep Formula.ok) Gated.Done (Gated.Complete Formula.ok) :=
  gated_mustNot _

/-- 211.101(a) must: a formula at or above 100 percent can be used. -/
theorem r211_101_a_must :
    DoesWhenAllowed (gatedStep Formula.ok) () Gated.Done (Gated.Complete Formula.ok) :=
  gated_must _

theorem r211_101_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Formula.ok) :=
  gated_doNothingFails _ { labeled := 500, intended := 500 } rfl

example : AtLeastFullLabel { labeled := 500, intended := 500 } := by decide     -- exactly 100 percent
/-- Aiming for 99.8 percent of the label is not enough, even though a test might pass it. -/
theorem just_under_label_fails : ¬ AtLeastFullLabel { labeled := 500, intended := 499 } := by decide

/-! ## 211.101(b) The new container's label -/

structure NewContainerLabel where
  nameOrItemCode   : Bool   -- (1)
  controlNumber    : Bool   -- (2) the receiving or control number
  weightOrMeasure  : Bool   -- (3)
  batchName        : Bool   -- (4) the batch it was dispensed for: product name,
  batchStrength    : Bool   --     strength,
  batchLotNumber   : Bool   --     and lot number
  deriving Repr, DecidableEq

def NewContainerLabel.complete (l : NewContainerLabel) : Bool :=
  l.nameOrItemCode && l.controlNumber && l.weightOrMeasure && l.batchName && l.batchStrength &&
  l.batchLotNumber

/-- 211.101(b) must not: a dispensed container never goes to manufacturing with an item missing. -/
theorem r211_101_b_mustNot :
    NeverWithout (gatedStep NewContainerLabel.complete) Gated.Done (Gated.Complete NewContainerLabel.complete) :=
  gated_mustNot _

/-- 211.101(b) must: a fully identified container goes to manufacturing. -/
theorem r211_101_b_must :
    DoesWhenAllowed (gatedStep NewContainerLabel.complete) () Gated.Done
      (Gated.Complete NewContainerLabel.complete) :=
  gated_must _

theorem r211_101_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete NewContainerLabel.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true⟩ rfl

/-! ## 211.101(c) The second person's examination -/

/-- A container of component dispensed to manufacturing, and what its examination found. -/
structure Dispensed where
  check              : Step    -- who dispensed it and who examined it
  releasedByQCU      : Bool    -- (1)
  weightCorrect      : Bool    -- (2) as stated in the batch production record
  properlyIdentified : Bool    -- (3)
  deriving Repr, DecidableEq

def Dispensed.ok (d : Dispensed) : Bool :=
  d.check.verified && d.releasedByQCU && d.weightCorrect && d.properlyIdentified

/-- 211.101(c) must not: a dispensed container is never used unless a second person (or one person,
when conforming automated equipment dispensed it) confirmed all three points. -/
theorem r211_101_c_mustNot :
    NeverWithout (gatedStep Dispensed.ok) Gated.Done (Gated.Complete Dispensed.ok) :=
  gated_mustNot _

/-- 211.101(c) must: a container that passes the examination can be used. -/
theorem r211_101_c_must :
    DoesWhenAllowed (gatedStep Dispensed.ok) () Gated.Done (Gated.Complete Dispensed.ok) :=
  gated_must _

theorem r211_101_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Dispensed.ok) :=
  gated_doNothingFails _
    { check := { performer := .person 1, verifier := some 2 }, releasedByQCU := true,
      weightCorrect := true, properlyIdentified := true } rfl

/-- A component the quality control unit has not released fails the examination, whoever signs. -/
theorem unreleased_component_fails (d : Dispensed) (h : d.releasedByQCU = false) : d.ok = false := by
  simp [Dispensed.ok, h]

/-! ## 211.103 Yield at the end of each phase -/

/-- A finished phase of production. -/
structure Phase where
  actualYieldDetermined : Bool
  percentDetermined     : Bool    -- the percentage of theoretical yield
  calculation           : Step    -- who calculated it and who verified it
  deriving Repr, DecidableEq

def Phase.closed (p : Phase) : Bool :=
  p.actualYieldDetermined && p.percentDetermined && p.calculation.verified

/-- 211.103 must not: the batch never moves on from a phase before its yield has been worked out and
independently verified. -/
theorem r211_103_mustNot :
    NeverWithout (gatedStep Phase.closed) Gated.Done (Gated.Complete Phase.closed) :=
  gated_mustNot _

/-- 211.103 must: with the yield worked out and verified, the batch moves on. -/
theorem r211_103_must :
    DoesWhenAllowed (gatedStep Phase.closed) () Gated.Done (Gated.Complete Phase.closed) :=
  gated_must _

theorem r211_103_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Phase.closed) :=
  gated_doNothingFails _
    { actualYieldDetermined := true, percentDetermined := true,
      calculation := { performer := .machine true, verifier := some 2 } } rfl

/-! ## 211.105(a) Always identified -/

/-- What a container, line or piece of major equipment shows while it is used for a batch. -/
structure Placard where
  contents : Bool
  phase    : Bool   -- the phase of processing the batch is in
  deriving Repr, DecidableEq

def Placard.ok (p : Placard) : Bool := p.contents && p.phase

/-- 211.105(a) must not: a container, line or major piece of equipment is never in use for a batch
without showing what it holds and the phase of processing. -/
theorem r211_105_a_mustNot :
    NeverBecomes (interlockStep Placard.ok) (Interlocked.RunningUnmet Placard.ok) :=
  interlock_mustNot _

/-- 211.105(a) must: properly identified, it can be used. -/
theorem r211_105_a_must :
    DoesWhenAllowed (interlockStep Placard.ok) .start Interlocked.Running (Interlocked.Ready Placard.ok) :=
  interlock_must _

theorem r211_105_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Placard)) .start Interlocked.Running
      (Interlocked.Ready Placard.ok) :=
  interlock_doNothingFails _ ⟨true, true⟩ rfl

/-! ## 211.105(b) Each major item has its own code, and the batch record shows it -/

/-- The codes given to major equipment, the equipment used for one batch, and the codes written in
that batch's record. A "code" here is whatever identifies one machine and no other: a number or
code, or, where the facility has only one machine of that type, its name (211.105(b) offers that
route itself, so it is part of the rule; ProvenGMP baseline). The proofs hold either way, because
they rest only on no two machines sharing an identifier. -/
structure EquipmentUse where
  codes    : List Nat
  used     : List Nat
  inRecord : List Nat
  deriving Repr, DecidableEq

inductive EquipmentUseEvent where
  | assignCode (c : Nat)
  | useForBatch (c : Nat)
  deriving Repr

/-- A code is assigned only if no other equipment has it. Equipment is used for a batch only under its
code, and using it writes the code in the batch record. -/
def useStep (s : EquipmentUse) : EquipmentUseEvent → EquipmentUse
  | .assignCode c  => if c ∈ s.codes then s else { s with codes := c :: s.codes }
  | .useForBatch c =>
      if c ∈ s.codes then { s with used := c :: s.used, inRecord := c :: s.inRecord } else s

/-- Two pieces of equipment share a code, or equipment was used that the batch record does not show. -/
def UntraceableEquipment (s : EquipmentUse) : Prop :=
  ¬ s.codes.Nodup ∨ ∃ c ∈ s.used, c ∉ s.inRecord

/-- 211.105(b) must not: no two pieces of major equipment ever share a code, and none is ever used for
a batch without appearing in the batch record. -/
theorem r211_105_b_mustNot : NeverBecomes useStep UntraceableEquipment := by
  intro s e good bad
  have hn : s.codes.Nodup := Classical.byContradiction fun h => good (.inl h)
  have hr : ∀ c ∈ s.used, c ∈ s.inRecord := fun c hc =>
    Classical.byContradiction fun h => good (.inr ⟨c, hc, h⟩)
  cases e with
  | assignCode c =>
      simp only [useStep] at bad
      split at bad
      · exact good bad
      · next fresh =>
          rcases bad with bad | ⟨x, hx, hno⟩
          · exact bad (List.nodup_cons.2 ⟨fresh, hn⟩)
          · exact hno (hr x hx)
  | useForBatch c =>
      simp only [useStep] at bad
      split at bad
      · rcases bad with bad | ⟨x, hx, hno⟩
        · exact bad hn
        · simp only [List.mem_cons, not_or] at hx hno
          rcases hx with rfl | hx
          · exact hno.1 rfl
          · exact hno.2 (hr x hx)
      · exact good bad

def ShownInRecord (c : Nat) (s : EquipmentUse) : Prop := c ∈ s.inRecord
def HasCode (c : Nat) (s : EquipmentUse) : Prop := c ∈ s.codes

/-- 211.105(b) must: equipment with a code can be used, and the batch record then shows it. -/
theorem r211_105_b_must (c : Nat) :
    DoesWhenAllowed useStep (.useForBatch c) (ShownInRecord c) (HasCode c) := by
  intro s h _
  simp [useStep, show c ∈ s.codes from h, ShownInRecord]

theorem r211_105_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := EquipmentUseEvent)) (.useForBatch 12) (ShownInRecord 12) (HasCode 12) :=
  doNothing_fails_must _ _ _ { codes := [12], used := [], inRecord := [] }
    (by simp [HasCode]) (by simp [ShownInRecord])

end GmpRules.Part211.S211_101
