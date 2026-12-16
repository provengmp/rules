import GmpRules.Core
import GmpRules.Vocab

/-!
# 21 CFR 211.72: filters for injectable drug products

Liquid filters for injectable drugs for people must not put fibers into the product. If a process
truly cannot work without a fiber-releasing filter, another filter that does not release fibers, with
pores of 0.2 micron or smaller, comes after it. Asbestos-containing filters are prohibited outright.

What counts as a fiber is the decided reading in `Vocab.lean` (`IsFiber`): a particle at least three
times as long as it is wide. Pore sizes are in hundredths of a micron, so 0.2 micron is 20 and 0.45
micron is 45, and the arithmetic is exact.
-/

namespace GmpRules.Part211.S211_72
open GmpRules GmpRules.Vocab

/-- A particle found downstream of a filter, by length and width. -/
structure Particle where
  length : Nat
  width  : Nat
  deriving Repr, DecidableEq

/-- One filter in the liquid path. -/
structure Filter where
  containsAsbestos : Bool
  poreHundredths   : Nat               -- maximum nominal pore size rating, in hundredths of a micron
  sheds            : List Particle     -- the particles it has been found to release
  deriving Repr, DecidableEq

/-- A fiber-releasing filter sheds at least one particle that is a fiber (210.3(b)(5) and (6)). -/
def Filter.releasesFibers (f : Filter) : Bool := f.sheds.any (fun p => decide (IsFiber p.length p.width))

/-- The metric: a final filter's rating is at most 0.2 micron, or at most 0.45 micron when the
manufacturing conditions so dictate. The 0.45 route is the regulation's own (ProvenGMP baseline),
so it is part of the rule; `conditionsDictate` is true only when the firm has shown in writing,
approved by the quality control unit, the manufacturing condition that rules out 0.2 micron. -/
def FineEnough (conditionsDictate : Bool) (poreHundredths : Nat) : Prop :=
  poreHundredths ≤ 20 ∨ (conditionsDictate = true ∧ poreHundredths ≤ 45)

instance (c : Bool) (n : Nat) : Decidable (FineEnough c n) := by unfold FineEnough; infer_instance

/-- A filter that can stand after a fiber-releasing one: it releases no fibers itself and is fine
enough. -/
def Filter.safeLast (conditionsDictate : Bool) (f : Filter) : Bool :=
  !f.releasesFibers && decide (FineEnough conditionsDictate f.poreHundredths)

/-- The filters a product passes through, first to last, whether the firm has shown in writing
that the product cannot be made without a fiber-releasing filter, and whether it has shown in
writing that the manufacturing conditions dictate a 0.45 micron final filter. -/
structure FilterTrain where
  filters           : List Filter
  necessityShown    : Bool
  conditionsDictate : Bool := false
  deriving Repr

/-- The last filter before the product is filled is safe. -/
def FilterTrain.endsSafe (t : FilterTrain) : Bool :=
  match t.filters.getLast? with
  | some f => f.safeLast t.conditionsDictate
  | none   => false

/-- No asbestos anywhere; and if any filter releases fibers, its necessity is shown and a safe
filter comes last, after it. -/
def FilterTrain.ok (t : FilterTrain) : Bool :=
  t.filters.all (fun f => !f.containsAsbestos) &&
  (t.filters.all (fun f => !f.releasesFibers) || (t.necessityShown && t.endsSafe))

/-- 211.72 must not: an injectable for human use is never filtered through a train that breaks any
part of the rule. -/
theorem r211_72_mustNot :
    NeverWithout (gatedStep FilterTrain.ok) Gated.Done (Gated.Complete FilterTrain.ok) :=
  gated_mustNot _

/-- 211.72 must: a train that meets the rule can be used. -/
theorem r211_72_must :
    DoesWhenAllowed (gatedStep FilterTrain.ok) () Gated.Done (Gated.Complete FilterTrain.ok) :=
  gated_must _

/-- A clean 0.2 micron membrane: no asbestos, no fibers. -/
def membrane : Filter := { containsAsbestos := false, poreHundredths := 20, sheds := [] }
/-- A pad filter that sheds a particle 9 long and 2 wide: a fiber. -/
def fiberPad : Filter := { containsAsbestos := false, poreHundredths := 500, sheds := [⟨9, 2⟩] }

theorem r211_72_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete FilterTrain.ok) :=
  gated_doNothingFails _ { filters := [membrane], necessityShown := false } (by decide)

/-- "The use of an asbestos-containing filter is prohibited": one anywhere in the train is enough to
refuse it, whatever else is true. -/
theorem asbestos_always_refused (t : FilterTrain) (f : Filter) (h : f ∈ t.filters)
    (a : f.containsAsbestos = true) : t.ok = false := by
  have : t.filters.all (fun f => !f.containsAsbestos) = false := by
    simp only [List.all_eq_false]
    exact ⟨f, h, by simp [a]⟩
  simp [FilterTrain.ok, this]

/-- A train with a fiber-releasing filter is accepted only when its necessity is shown and the last
filter releases no fibers and is rated 0.2 micron or finer. -/
theorem fiber_filter_conditions (t : FilterTrain) (f : Filter) (h : f ∈ t.filters)
    (r : f.releasesFibers = true) (ok : t.ok = true) : t.necessityShown = true ∧ t.endsSafe = true := by
  have : t.filters.all (fun f => !f.releasesFibers) = false := by
    simp only [List.all_eq_false]
    exact ⟨f, h, by simp [r]⟩
  simp [FilterTrain.ok, this] at ok
  exact ok.2

/-- The pad is refused alone, refused with a membrane but no shown necessity, and accepted with both. -/
example : FilterTrain.ok { filters := [fiberPad], necessityShown := true } = false := by decide
example : FilterTrain.ok { filters := [fiberPad, membrane], necessityShown := false } = false := by decide
example : FilterTrain.ok { filters := [fiberPad, membrane], necessityShown := true } = true := by decide
/-- The membrane must come after the pad, not before it. -/
example : FilterTrain.ok { filters := [membrane, fiberPad], necessityShown := true } = false := by decide
/-- A 0.45 micron final filter counts only when the manufacturing conditions are shown to dictate
it (D14: the regulation's own route, no change control); 0.5 micron never counts. -/
theorem point_four_five_needs_conditions :
    ¬ FineEnough false 45 ∧ FineEnough true 45 ∧ ¬ FineEnough true 50 := by decide

end GmpRules.Part211.S211_72
