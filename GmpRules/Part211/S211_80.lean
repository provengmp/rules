import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 211.80 and 211.82: receiving and storing components, containers and closures

* 211.80(a): the written procedure covers receipt through approval or rejection. (That it is
  followed is proved once, in `S211_22.lean`.)
* 211.80(c): bags and boxes are stored off the floor, with space to clean and inspect.
* 211.80(d): every lot in every shipment gets its own code, the code is used when the lot's
  disposition is recorded, and the status shown on the lot is always its real status.
* 211.82(a): every container is looked at before it is accepted.

Quarantine until tested and released (211.82(b)) is proved in `LotRelease.lean`.
-/

namespace GmpRules.Part211.S211_80
open GmpRules

/-! ## 211.80(a) What the procedure covers -/

structure ReceivingProcedure where
  receipt             : Bool
  identification      : Bool
  storage             : Bool
  handling            : Bool
  sampling            : Bool
  testing             : Bool
  approvalOrRejection : Bool
  deriving Repr, DecidableEq

def ReceivingProcedure.complete (p : ReceivingProcedure) : Bool :=
  p.receipt && p.identification && p.storage && p.handling && p.sampling && p.testing &&
  p.approvalOrRejection

/-- 211.80(a) must not: the procedure never takes effect with one of the seven topics missing. -/
theorem r211_80_a_mustNot :
    NeverWithout (gatedStep ReceivingProcedure.complete) Gated.Done (Gated.Complete ReceivingProcedure.complete) :=
  gated_mustNot _

/-- 211.80(a) must: a procedure covering all seven can take effect. -/
theorem r211_80_a_must :
    DoesWhenAllowed (gatedStep ReceivingProcedure.complete) () Gated.Done
      (Gated.Complete ReceivingProcedure.complete) :=
  gated_must _

theorem r211_80_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReceivingProcedure.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true⟩ rfl

/-! ## 211.80(c) Off the floor, with space around -/

structure StoragePosition where
  offFloor  : Bool
  spacedOut : Bool   -- room to clean and inspect around it
  deriving Repr, DecidableEq

def StoragePosition.ok (p : StoragePosition) : Bool := p.offFloor && p.spacedOut

/-- 211.80(c) must not: bags and boxes are never kept on the floor or packed too tightly to clean
and inspect around. -/
theorem r211_80_c_mustNot :
    NeverBecomes (interlockStep StoragePosition.ok) (Interlocked.RunningUnmet StoragePosition.ok) :=
  interlock_mustNot _

/-- 211.80(c) must: in a proper position, they can be stored. -/
theorem r211_80_c_must :
    DoesWhenAllowed (interlockStep StoragePosition.ok) .start Interlocked.Running
      (Interlocked.Ready StoragePosition.ok) :=
  interlock_must _

theorem r211_80_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent StoragePosition)) .start Interlocked.Running
      (Interlocked.Ready StoragePosition.ok) :=
  interlock_doNothingFails _ { offFloor := true, spacedOut := true } rfl

/-! ## 211.80(d) One code per lot per shipment, and the true status -/

inductive Status where
  | quarantined
  | approved
  | rejected
  deriving Repr, DecidableEq

/-- One lot in one shipment, as the firm's register keeps it. -/
structure Entry where
  code        : Nat
  supplierLot : Nat
  shipment    : Nat
  deriving Repr, DecidableEq

/-- The register of received lots, and the dispositions recorded, each against a code. -/
structure Register where
  entries      : List Entry
  dispositions : List (Nat × Status)
  deriving Repr

inductive RegisterEvent where
  | receive (e : Entry)
  | recordDisposition (code : Nat) (s : Status)
  deriving Repr

/-- A new lot is registered only under a code nobody has used. A disposition is recorded only against
a code that is in the register. -/
def registerStep (r : Register) : RegisterEvent → Register
  | .receive e =>
      if ∃ x ∈ r.entries, x.code = e.code then r else { r with entries := e :: r.entries }
  | .recordDisposition c s =>
      if ∃ x ∈ r.entries, x.code = c then { r with dispositions := (c, s) :: r.dispositions } else r

/-- Two different entries share a code. -/
def SharedCode (r : Register) : Prop := ∃ a ∈ r.entries, ∃ b ∈ r.entries, a.code = b.code ∧ a ≠ b

/-- 211.80(d) must not: no code ever stands for two different lots, or for one lot in two
shipments. -/
theorem r211_80_d_code_mustNot : NeverBecomes registerStep SharedCode := by
  intro r e good bad
  cases e with
  | receive n =>
      simp only [registerStep] at bad
      split at bad
      · exact good bad
      · next fresh =>
          obtain ⟨a, ha, b, hb, same, diff⟩ := bad
          simp only [List.mem_cons] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact diff rfl
          · exact fresh ⟨b, hb, same.symm⟩
          · exact fresh ⟨a, ha, same⟩
          · exact good ⟨a, ha, b, hb, same, diff⟩
  | recordDisposition c s =>
      simp only [registerStep] at bad
      split at bad <;> exact good bad

def Registered (e : Entry) (r : Register) : Prop := e ∈ r.entries
def CodeUnused (c : Nat) (r : Register) : Prop := ¬ ∃ x ∈ r.entries, x.code = c

/-- 211.80(d) must: a lot with an unused code is registered. -/
theorem r211_80_d_code_must (e : Entry) :
    DoesWhenAllowed registerStep (.receive e) (Registered e) (CodeUnused e.code) := by
  intro r h _
  unfold CodeUnused at h
  simp only [registerStep, h, Registered, ↓reduceIte, List.mem_cons, true_or]

theorem r211_80_d_code_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := RegisterEvent)) (.receive ⟨101, 7, 1⟩)
      (Registered ⟨101, 7, 1⟩) (CodeUnused 101) :=
  doNothing_fails_must _ _ _ { entries := [], dispositions := [] }
    (by simp [CodeUnused]) (by simp [Registered])

/-- The same supplier lot arriving in a second shipment needs a second code. -/
example : (run registerStep { entries := [], dispositions := [] }
    [.receive ⟨101, 7, 1⟩, .receive ⟨101, 7, 2⟩]).entries.length = 1 := by decide
example : (run registerStep { entries := [], dispositions := [] }
    [.receive ⟨101, 7, 1⟩, .receive ⟨102, 7, 2⟩]).entries.length = 2 := by decide

/-- A disposition has been recorded under a code that identifies no lot. -/
def UntraceableDisposition (r : Register) : Prop :=
  ∃ d ∈ r.dispositions, ¬ ∃ x ∈ r.entries, x.code = d.1

/-- 211.80(d) must not: no disposition is ever recorded except against a registered code. -/
theorem r211_80_d_disposition_mustNot : NeverBecomes registerStep UntraceableDisposition := by
  intro r e good bad
  cases e with
  | receive n =>
      simp only [registerStep] at bad
      split at bad
      · exact good bad
      · obtain ⟨d, hd, hno⟩ := bad
        exact good ⟨d, hd, fun ⟨x, hx, hc⟩ => hno ⟨x, List.mem_cons_of_mem _ hx, hc⟩⟩
  | recordDisposition c s =>
      simp only [registerStep] at bad
      split at bad
      · next known =>
          obtain ⟨d, hd, hno⟩ := bad
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hd
          · exact hno known
          · exact good ⟨d, hd, hno⟩
      · exact good bad

def DispositionRecorded (c : Nat) (s : Status) (r : Register) : Prop := (c, s) ∈ r.dispositions
def CodeKnown (c : Nat) (r : Register) : Prop := ∃ x ∈ r.entries, x.code = c

/-- 211.80(d) must: a registered lot's disposition can be recorded under its code. -/
theorem r211_80_d_disposition_must (c : Nat) (s : Status) :
    DoesWhenAllowed registerStep (.recordDisposition c s) (DispositionRecorded c s) (CodeKnown c) := by
  intro r h _
  unfold CodeKnown at h
  simp only [registerStep, h, DispositionRecorded, ↓reduceIte, List.mem_cons, true_or]

theorem r211_80_d_disposition_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := RegisterEvent)) (.recordDisposition 101 .approved)
      (DispositionRecorded 101 .approved) (CodeKnown 101) :=
  doNothing_fails_must _ _ _ { entries := [⟨101, 7, 1⟩], dispositions := [] }
    (by simp [CodeKnown]) (by simp [DispositionRecorded])

/-- A lot on the shelf: what it really is, and what its label or record says. -/
structure ShelfLot where
  actual : Status
  shown  : Option Status   -- none: nothing on it says
  deriving Repr, DecidableEq

inductive ShelfEvent where
  | decide (s : Status)    -- the quality control unit changes the status
  | identify               -- the label or record is corrected to the real status
  deriving Repr

/-- The status shown changes in the same act as the status itself. -/
def shelfStep (l : ShelfLot) : ShelfEvent → ShelfLot
  | .decide s => { actual := s, shown := some s }
  | .identify => { l with shown := some l.actual }

/-- The lot shows no status, or the wrong one. -/
def Misidentified (l : ShelfLot) : Prop := l.shown ≠ some l.actual
def ShowsStatus (l : ShelfLot) : Prop := l.shown = some l.actual

/-- 211.80(d) must not: a lot never comes to show the wrong status, or none. -/
theorem r211_80_d_status_mustNot : NeverBecomes shelfStep Misidentified := by
  intro l e good bad
  cases e <;> simp [shelfStep, Misidentified] at bad

/-- 211.80(d) must: a lot with no status, or the wrong one, is identified correctly. -/
theorem r211_80_d_status_must : DoesWhenAllowed shelfStep .identify ShowsStatus (fun _ => True) := by
  intro l _ _
  simp [shelfStep, ShowsStatus]

theorem r211_80_d_status_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := ShelfEvent)) .identify ShowsStatus (fun _ => True) :=
  doNothing_fails_must _ _ _ { actual := .quarantined, shown := none } trivial (by simp [ShowsStatus])

/-! ## 211.82(a) Looked at before acceptance -/

/-- The visual examination on receipt. -/
structure ReceiptExam where
  examined        : Bool
  labelMatches    : Bool   -- labeled for what it should contain
  undamaged       : Bool
  sealsIntact     : Bool
  uncontaminated  : Bool
  deriving Repr, DecidableEq

def ReceiptExam.ok (x : ReceiptExam) : Bool :=
  x.examined && x.labelMatches && x.undamaged && x.sealsIntact && x.uncontaminated

/-- 211.82(a) must not: a container is never accepted before it is examined, or with a wrong label,
damage, a broken seal or contamination. -/
theorem r211_82_a_mustNot :
    NeverWithout (gatedStep ReceiptExam.ok) Gated.Done (Gated.Complete ReceiptExam.ok) :=
  gated_mustNot _

/-- 211.82(a) must: a container that passes the examination is accepted (into quarantine). -/
theorem r211_82_a_must :
    DoesWhenAllowed (gatedStep ReceiptExam.ok) () Gated.Done (Gated.Complete ReceiptExam.ok) :=
  gated_must _

theorem r211_82_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReceiptExam.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-! ## 211.82(b): storage in quarantine conforms to ALL of 211.80

Quarantine is not an exception to good storage: every storage duty of 211.80 applies inside the
quarantine area too. -/

/-- How one container is stored in quarantine. -/
structure QuarantineStorage where
  protected_  : Bool   -- 211.80(b): handled and stored so as to prevent contamination
  offFloor    : Bool   -- 211.80(c): bagged or boxed material off the floor
  spaced      : Bool   -- 211.80(c): spaced to allow cleaning and inspection
  coded       : Bool   -- 211.80(d): its lot carries a distinctive code
  statusShown : Bool   -- 211.80(d): its status (quarantined) is identified
  deriving Repr, DecidableEq

def QuarantineStorage.ok (q : QuarantineStorage) : Bool :=
  q.protected_ && q.offFloor && q.spaced && q.coded && q.statusShown

/-- 211.82(b) must not: material is never held in quarantine unprotected from contamination, on the
floor, crowded, without its lot code, or without its status shown. -/
theorem r211_82_b_storage_mustNot :
    NeverWithout (gatedStep QuarantineStorage.ok) Gated.Done (Gated.Complete QuarantineStorage.ok) :=
  gated_mustNot _

/-- 211.82(b) must: storage that meets every part of 211.80 is accepted. -/
theorem r211_82_b_storage_must :
    DoesWhenAllowed (gatedStep QuarantineStorage.ok) () Gated.Done (Gated.Complete QuarantineStorage.ok) :=
  gated_must _

theorem r211_82_b_storage_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete QuarantineStorage.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-- A container off the floor and spaced, but with no status on it, is not stored as 211.80 asks. -/
theorem quarantine_needs_status : QuarantineStorage.ok ⟨true, true, true, true, false⟩ = false := rfl

end GmpRules.Part211.S211_80
