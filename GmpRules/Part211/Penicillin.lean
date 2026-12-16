import GmpRules.Core

/-!
# Keeping penicillin apart: 21 CFR 211.42(d) and 211.46(d)

Two sections say the same thing about two different things:

* **211.42(d)**: penicillin is made, processed and packed in **facilities** separate from those
  used for other drug products for human use.
* **211.46(d)**: the **air-handling systems** for penicillin are completely separate from those
  for other drug products for human use.

One model covers both. A `Resource` is a facility or an air-handling system, together with every
product it has ever served. The rule: no resource ever serves both penicillin and another drug
product for human use.

The strict reading taken here is "ever", not "at the same time": a facility that has been used for
penicillin does not later take in other human drugs. Converting one is a variation point, recorded
in the YAML, because it depends on showing that the penicillin is really gone.
-/

namespace GmpRules.Part211.Penicillin
open GmpRules

/-- What the rule needs to know about a product. -/
structure Product where
  penicillin : Bool
  humanUse   : Bool
  deriving Repr, DecidableEq

/-- Some **other** drug product for human use: not penicillin, and for people. -/
def Product.otherHuman (p : Product) : Bool := !p.penicillin && p.humanUse

/-- A facility, or an air-handling system, and every product it has served. -/
structure Resource where
  served : List Product
  deriving Repr

inductive ResourceEvent where
  | assign (p : Product)
  deriving Repr

/-- May this product join the ones the resource has already served? -/
def Resource.accepts (r : Resource) (p : Product) : Bool :=
  (!p.penicillin || r.served.all (fun q => !q.otherHuman)) &&
  (!p.otherHuman || r.served.all (fun q => !q.penicillin))

/-- The reference model: a product that would mix penicillin with other human drugs is refused. -/
def resourceStep (r : Resource) : ResourceEvent → Resource
  | .assign p => if r.accepts p then { served := p :: r.served } else r

/-- The resource has served both penicillin and another drug product for human use. -/
def Mixed (r : Resource) : Prop :=
  (∃ p ∈ r.served, p.penicillin = true) ∧ (∃ q ∈ r.served, q.otherHuman = true)

/-- A product is never penicillin and "other" at once. -/
theorem penicillin_is_not_other (p : Product) (h : p.penicillin = true) : p.otherHuman = false := by
  simp [Product.otherHuman, h]

/-- Must not (211.42(d), 211.46(d)): no facility and no air-handling system ever serves both
penicillin and another drug product for human use. -/
theorem penicillin_mustNot : NeverBecomes resourceStep Mixed := by
  intro r e good bad
  cases e with
  | assign p =>
    simp only [resourceStep] at bad
    split at bad
    · next ok =>
        simp only [Resource.accepts, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          List.all_eq_true] at ok
        obtain ⟨⟨a, ha, hap⟩, ⟨b, hb, hbo⟩⟩ := bad
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · simp [penicillin_is_not_other _ hap] at hbo
        · rcases ok.1 with h | h
          · simp [h] at hap
          · simp [h b hb] at hbo
        · rcases ok.2 with h | h
          · simp [h] at hbo
          · simp [h a ha] at hap
        · exact good ⟨⟨a, ha, hap⟩, ⟨b, hb, hbo⟩⟩
    · exact good bad

/-- A penicillin product. -/
def penicillinProduct : Product := { penicillin := true, humanUse := true }
/-- An ordinary, non-penicillin product for people. -/
def otherProduct : Product := { penicillin := false, humanUse := true }

/-- The resource serves this product. -/
def Serves (p : Product) (r : Resource) : Prop := p ∈ r.served
/-- The resource has never served another human drug. -/
def FreeOfOtherHuman (r : Resource) : Prop := ∀ q ∈ r.served, q.otherHuman = false

/-- Must: a facility (or air system) kept for penicillin can be used to make penicillin. Without
this half, a firm that makes nothing would satisfy the rule. -/
theorem penicillin_must :
    DoesWhenAllowed resourceStep (.assign penicillinProduct) (Serves penicillinProduct) FreeOfOtherHuman := by
  intro r h _
  have hall : r.served.all (fun q => !q.otherHuman) = true := by
    simp only [List.all_eq_true, Bool.not_eq_true']
    exact h
  have ok : r.accepts penicillinProduct = true := by
    simp only [Resource.accepts, hall, show penicillinProduct.otherHuman = false from rfl,
      Bool.or_true, Bool.not_false, Bool.true_or, Bool.and_true]
  simp [resourceStep, ok, Serves]

theorem penicillin_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := ResourceEvent)) (.assign penicillinProduct)
      (Serves penicillinProduct) FreeOfOtherHuman :=
  doNothing_fails_must _ _ _ { served := [] } (by simp [FreeOfOtherHuman]) (by simp [Serves])

/-- Starting from a new facility, no sequence of assignments ever mixes the two. -/
theorem new_facility_never_mixed (es : List ResourceEvent) :
    ¬ Mixed (run resourceStep { served := [] } es) :=
  neverBecomes_run _ _ penicillin_mustNot _ es (by simp [Mixed])

/-- A facility that has made penicillin refuses another human drug. -/
example : (run resourceStep { served := [] }
    [.assign penicillinProduct, .assign otherProduct]).served = [penicillinProduct] := by decide

/-- And the other way round. -/
example : (run resourceStep { served := [] }
    [.assign otherProduct, .assign penicillinProduct]).served = [otherProduct] := by decide

end GmpRules.Part211.Penicillin
