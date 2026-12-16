import GmpRules.Core
import GmpRules.Cosmetics.ComplaintsRecalls

/-!
# Cosmetics topic baseline: waste and rejected material

FDA has written no cosmetics GMP rule yet, so this is ProvenGMP's baseline (labels `expected` and
`practice`, D11). It carries over the strict readings of the drug and supplement rules on rejected
material and returns (211.89, 211.204, 111.170, 111.370, 111.515) in cosmetics words. There is no
"quality control unit" here: the firm designates a **quality function** (`q`, a list of people), and
the people who made or supervised the material are `makers`.

An **item** is one rejected raw material or packaging lot, one rejected finished batch, or one
returned batch. It starts held. The baseline proved here:

* nothing leaves the held state unless it was first marked and kept apart;
* nothing leaves the held state without a written disposition, decided by an independent member of
  the quality function (ProvenGMP baseline, adapted);
* a rejection is final: a rejected material or batch never goes back into stock and is never
  reprocessed; its only ways out are destruction or return to the supplier (this agrees with the
  out-of-specification topic, where a "reject" decision is final);
* only a returned batch can go back into stock, and only when every item of the returned-product
  evaluation in the complaints topic (`ComplaintsRecalls.Restock`, cosmetics.complaints-recalls-10) is
  complete, including known and acceptable storage while away and intact containers; a returned
  batch can also be handed to the failure path, where it is reprocessed only if its failure record
  closes with the decision "reprocess";
* every disposition that is carried out (destroyed, sent back to the supplier, sent for reprocessing,
  put back in stock) is recorded, and an unrecorded one does not happen.
-/

namespace GmpRules.Cosmetics.Waste
open GmpRules

/-- The returned-product evaluation: the six-item checklist of cosmetics.complaints-recalls-10. -/
abbrev Evaluation := GmpRules.Cosmetics.ComplaintsRecalls.Restock

/-- What the item is. -/
inductive Kind where
  | rejectedMaterial   -- a raw material or packaging lot that failed or was rejected
  | rejectedProduct    -- a finished or bulk batch decided "reject"; the decision is final
  | returnedProduct    -- a batch that came back from the market
  deriving Repr, DecidableEq

/-- What the quality function decides should happen to the item. -/
inductive Disposition where
  | destroy
  | returnToSupplier
  | reprocess          -- a returned batch only: handed to the failure path
                       -- (cosmetics.out-of-specification), reprocessed only on a "reprocess" decision
  | restock            -- back into saleable stock (returned product only)
  deriving Repr, DecidableEq

/-- Which dispositions are open for which kind of item: a rejected material or batch may only be
destroyed or returned to the supplier; a returned batch may also be restocked or reprocessed. -/
def openFor (k : Kind) : Disposition → Bool
  | .destroy          => true
  | .returnToSupplier => true
  | .reprocess        => k == .returnedProduct
  | .restock          => k == .returnedProduct

/-- Where the item is. -/
inductive Status where
  | held
  | destroyed
  | returnedToSupplier
  | reprocessing
  | restocked
  deriving Repr, DecidableEq

/-- One rejected or returned item. -/
structure Item where
  kind       : Kind
  status     : Status
  identified : Bool              -- marked as rejected or returned
  segregated : Bool              -- kept apart from good stock, under control
  decision   : Option Disposition -- the written disposition, if any
  decidedBy  : Option Nat
  evaluation : Option Evaluation -- the returned-product evaluation (complaints-recalls-10), if any
  recorded   : Bool              -- the disposition carried out is on the record
  deriving Repr, DecidableEq

inductive Event where
  | markAndHold
  | decide (who : Nat) (d : Disposition) (written : Bool)
  | evaluate (who : Nat) (result : Evaluation)
  | carryOut (d : Disposition) (record : Bool)
  deriving Repr, DecidableEq

/-- An independent decider: a member of the quality function who did not make or supervise the item. -/
def independent (q makers : List Nat) (who : Nat) : Bool := q.contains who && !makers.contains who

/-- The returned-product evaluation on record passed every one of its six items. -/
def evaluatedOk (i : Item) : Bool :=
  match i.evaluation with
  | some c => c.complete
  | none   => false

/-- Where each disposition sends the item. -/
def statusOf : Disposition → Status
  | .destroy          => .destroyed
  | .returnToSupplier => .returnedToSupplier
  | .reprocess        => .reprocessing
  | .restock          => .restocked

/-- Everything that must be true before disposition `d` is carried out. -/
def MayCarryOut (i : Item) (d : Disposition) : Prop :=
  i.status = .held ∧ i.identified = true ∧ i.segregated = true ∧ i.decision = some d ∧
  (d ≠ .restock ∨ (i.kind = .returnedProduct ∧ evaluatedOk i = true)) ∧
  (d ≠ .reprocess ∨ i.kind = .returnedProduct)

instance (i : Item) (d : Disposition) : Decidable (MayCarryOut i d) := by
  unfold MayCarryOut; infer_instance

/-- The reference site: one way of handling rejected and returned items that obeys every rule here. -/
def step (q makers : List Nat) (i : Item) : Event → Item
  | .markAndHold =>
      if i.status = .held then { i with identified := true, segregated := true } else i
  | .decide who d written =>
      if independent q makers who = true ∧ written = true ∧ i.status = .held ∧
         openFor i.kind d = true
      then { i with decision := some d, decidedBy := some who } else i
  | .evaluate who c =>
      if independent q makers who = true ∧ i.status = .held ∧ i.kind = .returnedProduct
      then { i with evaluation := some c } else i
  | .carryOut d record =>
      if MayCarryOut i d ∧ record = true
      then { i with status := statusOf d, recorded := true } else i

/-- An item just rejected or just returned. -/
def fresh (k : Kind) : Item :=
  { kind := k, status := .held, identified := false, segregated := false, decision := none,
    decidedBy := none, evaluation := none, recorded := false }

/-- A disposition has been carried out: the item is no longer held. -/
def Left (i : Item) : Prop := i.status ≠ .held
/-- The item is marked and kept apart. -/
def Controlled (i : Item) : Prop := i.identified = true ∧ i.segregated = true
def Destroyed (i : Item) : Prop := i.status = .destroyed
def Restocked (i : Item) : Prop := i.status = .restocked

/-- Only carrying out a disposition ever moves an item, and only when it is allowed. -/
theorem only_carryOut_moves (q makers : List Nat) (i : Item) (e : Event)
    (h : (step q makers i e).status ≠ i.status) :
    ∃ d, MayCarryOut i d ∧ step q makers i e = { i with status := statusOf d, recorded := true } := by
  cases e with
  | markAndHold => simp only [step] at h; split at h <;> exact absurd rfl h
  | decide who d w => simp only [step] at h; split at h <;> exact absurd rfl h
  | evaluate who ok => simp only [step] at h; split at h <;> exact absurd rfl h
  | carryOut d r =>
      simp only [step] at h ⊢
      split at h
      · next hc => exact ⟨d, hc.1, by rw [if_pos hc]⟩
      · exact absurd rfl h

/-- Nothing changes what kind of item it is. -/
theorem kind_step (q makers : List Nat) (i : Item) (e : Event) :
    (step q makers i e).kind = i.kind := by
  cases e <;> simp only [step] <;> split <;> rfl

/-- A record, once made, stays made. -/
theorem recorded_mono (q makers : List Nat) (i : Item) (e : Event) (h : i.recorded = true) :
    (step q makers i e).recorded = true := by
  cases e <;> simp only [step] <;> split <;> simp [h]

theorem moved_of_left (q makers : List Nat) (i : Item) (e : Event)
    (notL : ¬ Left i) (nowL : Left (step q makers i e)) : (step q makers i e).status ≠ i.status := by
  intro heq
  unfold Left at notL nowL
  rw [heq] at nowL
  exact notL nowL

/-! ## cosmetics.waste-1: marked and kept apart before anything happens to it -/

/-- Must not: no disposition is carried out on an item that was not marked and kept apart. -/
theorem hold_mustNot (q makers : List Nat) : NeverWithout (step q makers) Left Controlled := by
  intro i e notL nowL
  obtain ⟨d, hm, _⟩ := only_carryOut_moves q makers i e (moved_of_left q makers i e notL nowL)
  exact ⟨hm.2.1, hm.2.2.1⟩

/-- Must: a held item can be marked and kept apart. -/
theorem hold_must (q makers : List Nat) :
    DoesWhenAllowed (step q makers) .markAndHold Controlled (fun i => i.status = .held) := by
  intro i h _
  simp [step, h, Controlled]

/-- A site that never marks or separates anything fails the must. -/
theorem hold_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .markAndHold Controlled (fun i => i.status = .held) :=
  doNothing_fails_must _ _ _ (fresh .rejectedProduct) rfl (by simp [Controlled, fresh])

/-! ## cosmetics.waste-2: a written disposition by an independent member of the quality function -/

/-- Must not: no disposition is carried out without a written decision on record. -/
theorem decision_mustNot (q makers : List Nat) :
    NeverWithout (step q makers) Left (fun i => ∃ d, i.decision = some d) := by
  intro i e notL nowL
  obtain ⟨d, hm, _⟩ := only_carryOut_moves q makers i e (moved_of_left q makers i e notL nowL)
  exact ⟨d, hm.2.2.2.1⟩

/-- The decision on record was made by someone independent. -/
def decidedOk (q makers : List Nat) (i : Item) : Bool :=
  match i.decidedBy with
  | none => true
  | some w => independent q makers w

/-- Must not: no disposition is ever decided by someone outside the quality function, or by someone
who made or supervised the item. -/
theorem decider_mustNot (q makers : List Nat) :
    NeverBecomes (step q makers) (fun i => decidedOk q makers i = false) := by
  intro i e good bad
  cases e <;> simp only [step] at bad <;> (try split at bad) <;> simp_all [decidedOk]

def DecidedDestroy (i : Item) : Prop := i.decision = some .destroy

/-- Must: an independent member of the quality function can decide, in writing, to destroy a held item. -/
theorem decide_must (q makers : List Nat) (who : Nat) :
    DoesWhenAllowed (step q makers) (.decide who .destroy true) DecidedDestroy
      (fun i => i.status = .held ∧ independent q makers who = true) := by
  intro i h _
  simp [step, h.1, h.2, DecidedDestroy, openFor]

theorem decide_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.decide 2 .destroy true) DecidedDestroy
      (fun i => i.status = .held ∧ independent [2] [1] 2 = true) :=
  doNothing_fails_must _ _ _ (fresh .rejectedMaterial) (by decide) (by simp [DecidedDestroy, fresh])

/-- An unwritten decision decides nothing. -/
theorem unwritten_decides_nothing (q makers : List Nat) (i : Item) (who : Nat) (d : Disposition) :
    step q makers i (.decide who d false) = i := by
  simp [step]

/-! ## cosmetics.waste-3 and -5: what is rejected never goes back to stock; a return only after evaluation -/

/-- Must not: an item goes back into stock only if it is a returned batch whose evaluation passed every
item of the complaints topic's returned-product checklist, and the written decision was to restock it. -/
theorem restock_mustNot (q makers : List Nat) :
    NeverWithout (step q makers) Restocked
      (fun i => i.kind = .returnedProduct ∧ evaluatedOk i = true ∧ i.decision = some .restock) := by
  intro i e notR nowR
  have hne : (step q makers i e).status ≠ i.status := by
    intro heq
    unfold Restocked at notR nowR
    rw [heq] at nowR
    exact notR nowR
  obtain ⟨d, hm, hs⟩ := only_carryOut_moves q makers i e hne
  unfold Restocked at nowR
  rw [hs] at nowR
  cases d
  case restock =>
    have hk := hm.2.2.2.2.1.resolve_left (fun h => h rfl)
    exact ⟨hk.1, hk.2, hm.2.2.2.1⟩
  all_goals simp [statusOf] at nowR

/-- The restock gate is the complaints topic's six-item rule (cosmetics.complaints-recalls-10): an
item goes back into stock only with a `ComplaintsRecalls.Restock` checklist on record that is complete. -/
theorem restock_uses_complaints_rule (q makers : List Nat) :
    NeverWithout (step q makers) Restocked
      (fun i => ∃ c, i.evaluation = some c ∧ GmpRules.Cosmetics.ComplaintsRecalls.Restock.complete c = true) := by
  intro i e notR nowR
  have h := (restock_mustNot q makers i e notR nowR).2.1
  unfold evaluatedOk at h
  cases hev : i.evaluation with
  | none => rw [hev] at h; exact absurd h (by decide)
  | some c => rw [hev] at h; exact ⟨c, rfl, h⟩

/-- Must not: only a returned batch is ever sent for reprocessing; a rejection is final. -/
theorem reprocess_only_returned (q makers : List Nat) :
    NeverWithout (step q makers) (fun i => i.status = .reprocessing)
      (fun i => i.kind = .returnedProduct) := by
  intro i e notR nowR
  have hne : (step q makers i e).status ≠ i.status := by
    intro heq
    rw [heq] at nowR
    exact notR nowR
  obtain ⟨d, hm, hs⟩ := only_carryOut_moves q makers i e hne
  rw [hs] at nowR
  cases d
  case reprocess => exact hm.2.2.2.2.2.resolve_left (fun h => h rfl)
  all_goals simp [statusOf] at nowR

/-- A rejected material or batch sent for reprocessing. -/
def RejectedReprocessed (i : Item) : Prop := i.status = .reprocessing ∧ i.kind ≠ .returnedProduct

/-- Must not (agreeing with cosmetics.out-of-specification-6): a rejected material or batch is never
reprocessed. -/
theorem rejected_never_reprocessed (q makers : List Nat) :
    NeverBecomes (step q makers) RejectedReprocessed := by
  intro i e good bad
  unfold RejectedReprocessed at good bad
  rw [kind_step] at bad
  by_cases hr : i.status = .reprocessing
  · exact good ⟨hr, bad.2⟩
  · exact bad.2 (reprocess_only_returned q makers i e hr bad.1)

/-- A rejected material or batch in stock. -/
def RejectedInStock (i : Item) : Prop := i.status = .restocked ∧ i.kind ≠ .returnedProduct

/-- Must not: a rejected material or batch never goes back into stock, so it can never be used in
production or shipped. -/
theorem rejected_never_restocked (q makers : List Nat) :
    NeverBecomes (step q makers) RejectedInStock := by
  intro i e good bad
  unfold RejectedInStock at good bad
  rw [kind_step] at bad
  by_cases hr : i.status = .restocked
  · exact good ⟨hr, bad.2⟩
  · exact bad.2 (restock_mustNot q makers i e hr bad.1).1

/-- Must: a held item with a written decision to destroy it can be destroyed (with its record). -/
theorem destroy_must (q makers : List Nat) :
    DoesWhenAllowed (step q makers) (.carryOut .destroy true) Destroyed
      (fun i => MayCarryOut i .destroy) := by
  intro i h _
  simp [step, h, Destroyed, statusOf]

def readyToDestroy : Item :=
  { kind := .rejectedProduct, status := .held, identified := true, segregated := true,
    decision := some Disposition.destroy, decidedBy := some 2, evaluation := none, recorded := false }

theorem destroy_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.carryOut .destroy true) Destroyed
      (fun i => MayCarryOut i .destroy) :=
  doNothing_fails_must _ _ _ readyToDestroy (by decide) (by simp [Destroyed, readyToDestroy, fresh])

/-- Must: a returned batch that was evaluated and found within specification, with a written decision
to restock it, can go back into stock. -/
theorem restock_must (q makers : List Nat) :
    DoesWhenAllowed (step q makers) (.carryOut .restock true) Restocked
      (fun i => MayCarryOut i .restock) := by
  intro i h _
  simp [step, h, Restocked, statusOf]

/-- A returned-product evaluation that passed all six items. -/
def passedEvaluation : Evaluation :=
  { quarantinedOnReceipt := true, evaluatorIndependent := true, conditionsKnownSafe := true,
    withinSpecification := true, containerIntact := true, recorded := true }

/-- The same evaluation, except that how the batch was stored while away is unknown. -/
def unknownStorage : Evaluation := { passedEvaluation with conditionsKnownSafe := false }

def readyToRestock : Item :=
  { kind := .returnedProduct, status := .held, identified := true, segregated := true,
    decision := some Disposition.restock, decidedBy := some 2, evaluation := some passedEvaluation,
    recorded := false }

theorem restock_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.carryOut .restock true) Restocked
      (fun i => MayCarryOut i .restock) :=
  doNothing_fails_must _ _ _ readyToRestock (by decide) (by simp [Restocked, readyToRestock, fresh])

/-- A rejected batch stays held even with a "restock" decision and a passing evaluation. -/
example : (run (step [2] [1]) (fresh .rejectedProduct)
    [.markAndHold, .decide 2 .restock true, .evaluate 2 passedEvaluation,
     .carryOut .restock true]).status = .held := by
  decide

/-- A rejected batch is never sent for reprocessing: the "reject" decision is final. -/
example : (run (step [2] [1]) (fresh .rejectedProduct)
    [.markAndHold, .decide 2 .reprocess true, .carryOut .reprocess true]).status = .held := by
  decide

/-- A return whose storage while away is unknown does not go back into stock (the complaints topic's
rule, cosmetics.complaints-recalls-10). -/
example : (run (step [2] [1]) (fresh .returnedProduct)
    [.markAndHold, .decide 2 .restock true, .evaluate 2 unknownStorage,
     .carryOut .restock true]).status = .held := by
  decide

/-- A return that passed all six items goes back into stock. -/
example : (run (step [2] [1]) (fresh .returnedProduct)
    [.markAndHold, .decide 2 .restock true, .evaluate 2 passedEvaluation,
     .carryOut .restock true]).status = .restocked := by
  decide

/-- A returned batch that was never evaluated does not go back into stock. -/
example : (run (step [2] [1]) (fresh .returnedProduct)
    [.markAndHold, .decide 2 .restock true, .carryOut .restock true]).status = .held := by
  decide

/-- The person who made the batch cannot decide its fate, even as a member of the quality function. -/
example : (run (step [1, 2] [1]) (fresh .rejectedProduct)
    [.markAndHold, .decide 1 .destroy true, .carryOut .destroy true]).status = .held := by
  decide

/-! ## cosmetics.waste-4: every disposition carried out is recorded -/

def LeftUnrecorded (i : Item) : Prop := i.status ≠ .held ∧ i.recorded = false

/-- Must not: no item is ever shown as destroyed, returned, reprocessed or restocked without a record. -/
theorem record_mustNot (q makers : List Nat) : NeverBecomes (step q makers) LeftUnrecorded := by
  intro i e good bad
  unfold LeftUnrecorded at good bad
  by_cases hs : (step q makers i e).status = i.status
  · rw [hs] at bad
    have hr : i.recorded = true := by
      cases hrec : i.recorded
      · exact absurd ⟨bad.1, hrec⟩ good
      · rfl
    have := recorded_mono q makers i e hr
    rw [this] at bad
    exact Bool.noConfusion bad.2
  · obtain ⟨d, _, hst⟩ := only_carryOut_moves q makers i e hs
    rw [hst] at bad
    exact Bool.noConfusion bad.2

/-- A disposition carried out without a record does not happen. -/
theorem unrecorded_does_nothing (q makers : List Nat) (i : Item) (d : Disposition) :
    step q makers i (.carryOut d false) = i := by
  simp [step]

/-- Everything at once: one site obeys every rule of this topic. -/
theorem waste_topic_consistent (q makers : List Nat) :
    NeverWithout (step q makers) Left Controlled ∧
    NeverWithout (step q makers) Left (fun i => ∃ d, i.decision = some d) ∧
    NeverBecomes (step q makers) (fun i => decidedOk q makers i = false) ∧
    NeverBecomes (step q makers) RejectedInStock ∧
    NeverBecomes (step q makers) RejectedReprocessed ∧
    NeverBecomes (step q makers) LeftUnrecorded :=
  ⟨hold_mustNot q makers, decision_mustNot q makers, decider_mustNot q makers,
   rejected_never_restocked q makers, rejected_never_reprocessed q makers, record_mustNot q makers⟩

end GmpRules.Cosmetics.Waste
