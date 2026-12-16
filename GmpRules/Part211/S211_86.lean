import GmpRules.Core

/-!
# 21 CFR 211.86, 211.87 and 211.89: using, retesting and rejecting stored material

* 211.86: the oldest approved stock is used first.
* 211.87: approved material is tested again when it has been stored too long or exposed to
  conditions that could harm it, and the quality control unit approves or rejects it again.
* 211.89: rejected material is identified and locked away, and never used.
-/

namespace GmpRules.Part211.S211_86
open GmpRules

/-! ## 211.86 Oldest approved stock first -/

/-- One withdrawal from stock: the day that stock was received, and whether older approved stock was
still there when it was taken. -/
structure Withdrawal where
  receivedDay  : Nat
  olderWaiting : Bool
  deriving Repr, DecidableEq

/-- Approved stock of one material, by the day each lot was received, and what has been used. -/
structure Stock where
  approved : List Nat
  used     : List Withdrawal
  deriving Repr, DecidableEq

inductive StockEvent where
  | approve (receivedDay : Nat)
  | use (receivedDay : Nat)
  deriving Repr

/-- Stock is taken only when nothing approved is older. -/
def stockStep (s : Stock) : StockEvent → Stock
  | .approve d => { s with approved := d :: s.approved }
  | .use d =>
      if d ∈ s.approved ∧ ∀ x ∈ s.approved, d ≤ x
      then { approved := s.approved.erase d,
             used := ⟨d, s.approved.any (fun x => decide (x < d))⟩ :: s.used }
      else s

/-- Newer stock was used while older approved stock was waiting. -/
def NewerUsedFirst (s : Stock) : Prop := ∃ w ∈ s.used, w.olderWaiting = true

/-- 211.86 must not: newer stock is never used while older approved stock is waiting. -/
theorem r211_86_mustNot : NeverBecomes stockStep NewerUsedFirst := by
  intro s e good bad
  cases e with
  | approve d => exact good bad
  | use d =>
      simp only [stockStep] at bad
      split at bad
      · next h =>
          obtain ⟨w, hw, hold⟩ := bad
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · simp only [List.any_eq_true, decide_eq_true_eq] at hold
            obtain ⟨x, hx, hlt⟩ := hold
            have := h.2 x hx
            omega
          · exact good ⟨w, hw, hold⟩
      · exact good bad

def UsedLot (d : Nat) (s : Stock) : Prop := (⟨d, false⟩ : Withdrawal) ∈ s.used
def IsOldest (d : Nat) (s : Stock) : Prop := d ∈ s.approved ∧ ∀ x ∈ s.approved, d ≤ x

/-- 211.86 must: the oldest approved stock can be used. -/
theorem r211_86_must (d : Nat) : DoesWhenAllowed stockStep (.use d) (UsedLot d) (IsOldest d) := by
  intro s h _
  have h' : d ∈ s.approved ∧ ∀ x ∈ s.approved, d ≤ x := h
  have none_older : s.approved.any (fun x => decide (x < d)) = false := by
    simp only [List.any_eq_false, decide_eq_true_eq]
    intro x hx
    have := h'.2 x hx
    omega
  simp only [stockStep, if_pos h', UsedLot, none_older, List.mem_cons, true_or]

theorem r211_86_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := StockEvent)) (.use 10) (UsedLot 10) (IsOldest 10) :=
  doNothing_fails_must _ _ _ { approved := [10, 20], used := [] }
    (by simp [IsOldest]) (by simp [UsedLot])

/-- Asking for the day-20 lot while the day-10 lot is waiting does nothing. -/
example : (run stockStep { approved := [], used := [] }
    [.approve 10, .approve 20, .use 20]).used = [] := by decide

/-! ## 211.87 Retesting approved material -/

/-- One approved lot in storage. -/
structure StoredLot where
  approvedForUse : Bool
  retestPassed   : Bool   -- a passing retest since it last came due
  failed         : Bool   -- a retest failed, and the failure has not been invalidated
  rejected       : Bool
  deriving Repr, DecidableEq

inductive StoredEvent where
  | storedTooLong             -- it reaches the firm's retest date
  | exposed                   -- air, heat or another condition that could harm it
  | retest (pass : Bool)
  | approve (who : Role)
  | reject (who : Role)
  deriving Repr

/-- Reaching the retest date, or a harmful exposure, takes the approval away at once. Only the
quality control unit gives it back, and only on a passing retest. A failing retest stands: a later
pass does not clear it. -/
def storedStep (l : StoredLot) : StoredEvent → StoredLot
  | .storedTooLong => { l with approvedForUse := false, retestPassed := false }
  | .exposed       => { l with approvedForUse := false, retestPassed := false }
  | .retest pass   => { l with retestPassed := pass, failed := l.failed || !pass,
                               approvedForUse := l.approvedForUse && pass }
  | .approve who   =>
      if who = .qualityControlUnit ∧ l.retestPassed = true ∧ l.failed = false ∧ l.rejected = false
      then { l with approvedForUse := true } else l
  | .reject who    =>
      if who = .qualityControlUnit then { l with rejected := true, approvedForUse := false } else l

def Approved (l : StoredLot) : Prop := l.approvedForUse = true
def RetestedClean (l : StoredLot) : Prop := l.retestPassed = true ∧ l.failed = false ∧ l.rejected = false

/-- 211.87 must not: material whose approval lapsed is never approved again without a passing retest
and no standing failure. -/
theorem r211_87_mustNot : NeverWithout storedStep Approved RetestedClean := by
  intro l e notA nowA
  unfold Approved at notA nowA
  cases e <;> simp only [storedStep] at nowA <;> (try split at nowA) <;> simp_all [RetestedClean]

/-- 211.87 must: after a passing retest, the quality control unit can approve it again. -/
theorem r211_87_must :
    DoesWhenAllowed storedStep (.approve .qualityControlUnit) Approved RetestedClean := by
  intro l h _
  simp [storedStep, h.1, h.2.1, h.2.2, Approved]

theorem r211_87_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := StoredEvent)) (.approve .qualityControlUnit) Approved RetestedClean :=
  doNothing_fails_must _ _ _ { approvedForUse := false, retestPassed := true, failed := false, rejected := false }
    (by simp [RetestedClean]) (by simp [Approved])

/-- Reaching the retest date, or a harmful exposure, stops use at once. -/
theorem due_material_is_not_approved (l : StoredLot) :
    (storedStep l .storedTooLong).approvedForUse = false ∧ (storedStep l .exposed).approvedForUse = false := by
  simp [storedStep]

/-- Retesting until it passes does not work: after a failure, a pass does not restore approval. -/
theorem failed_retest_stands (l : StoredLot) :
    (run storedStep l [.retest false, .retest true, .approve .qualityControlUnit]).approvedForUse = false := by
  simp [run, storedStep]

/-- Production cannot give the approval back. -/
theorem only_qcu_reapproves (l : StoredLot) : storedStep l (.approve .production) = l := by
  simp [storedStep]

/-! ## 211.89 Rejected material -/

/-- A lot the quality control unit may have rejected. -/
structure Material where
  rejected   : Bool
  identified : Bool   -- marked as rejected
  lockedUp   : Bool   -- in the rejected-material area
  used       : Bool
  disposed   : Bool   -- returned to the supplier or destroyed
  deriving Repr, DecidableEq

inductive MaterialEvent where
  | reject
  | use
  | dispose
  deriving Repr

/-- Rejecting marks the lot and moves it to the locked area in the same act. Rejected material is
never used; it leaves only by being returned or destroyed. -/
def materialStep (m : Material) : MaterialEvent → Material
  | .reject  => if m.used || m.disposed then m else { m with rejected := true, identified := true, lockedUp := true }
  | .use     => if m.rejected || m.disposed then m else { m with used := true }
  | .dispose => if m.rejected && m.identified && m.lockedUp then { m with disposed := true } else m

/-- Rejected material that was used, or that is not both marked and locked up. -/
def RejectedOutOfControl (m : Material) : Prop :=
  m.rejected = true ∧ (m.used = true ∨ m.identified = false ∨ m.lockedUp = false)

/-- 211.89 must not: rejected material is never used, never unmarked, and never outside the locked
area. -/
theorem r211_89_mustNot : NeverBecomes materialStep RejectedOutOfControl := by
  intro m e good bad
  unfold RejectedOutOfControl at good bad
  cases m with
  | mk r i l u d =>
      cases e <;> cases r <;> cases i <;> cases l <;> cases u <;> cases d <;>
        simp_all [materialStep]

def Disposed (m : Material) : Prop := m.disposed = true
def RejectedInControl (m : Material) : Prop :=
  m.rejected = true ∧ m.identified = true ∧ m.lockedUp = true

/-- 211.89 must: rejected material that is marked and locked up can be returned or destroyed, so it
does not pile up in quarantine for ever. -/
theorem r211_89_must : DoesWhenAllowed materialStep .dispose Disposed RejectedInControl := by
  intro m h _
  simp [materialStep, h.1, h.2.1, h.2.2, Disposed]

theorem r211_89_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := MaterialEvent)) .dispose Disposed RejectedInControl :=
  doNothing_fails_must _ _ _
    { rejected := true, identified := true, lockedUp := true, used := false, disposed := false }
    (by simp [RejectedInControl]) (by simp [Disposed])

/-- Trying to use rejected material does nothing. -/
theorem rejected_material_cannot_be_used (m : Material) (h : m.rejected = true) :
    materialStep m .use = m := by
  simp [materialStep, h]

end GmpRules.Part211.S211_86
