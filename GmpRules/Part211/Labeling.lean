import GmpRules.Core
import GmpRules.Interlock
import GmpRules.Part211.TwoPerson

/-!
# 21 CFR 211.122, 211.125, 211.130 and 211.134: labeling and packaging control

A wrong label on a right drug is one of the oldest and most dangerous mistakes in the business.
Subpart G stops it at each point where it can happen: when labels arrive, where they are stored, when
they are issued, on the packaging line, and after the run.

The approval and rejection of incoming labeling use the same proofs as other incoming lots, in
`LotRelease.lean`. That written procedures are followed is proved in `S211_22.lean`.
-/

namespace GmpRules.Part211.Labeling
open GmpRules GmpRules.Part211.TwoPerson

/-! ## One kind per place (211.122(d), 211.130(a))

Labels for different products, strengths, dosage forms or quantities are stored apart, and packaging
of different products is kept apart in space. Both say: no place holds two kinds at once. -/

/-- What is where: a place number, and the kind of thing there. For labels, a kind is one product, one
strength, one dosage form and one quantity of contents. For a packaging area, a kind is one product. -/
structure Places where
  held : List (Nat × Nat)   -- (place, kind)
  deriving Repr, DecidableEq

inductive PlaceEvent where
  | put (place kind : Nat)
  | clear (place : Nat)
  deriving Repr

/-- Something is put in a place only if everything already there is of the same kind. -/
def placeStep (s : Places) : PlaceEvent → Places
  | .put p k =>
      if ∀ x ∈ s.held, x.1 = p → x.2 = k then { held := (p, k) :: s.held } else s
  | .clear p => { held := s.held.filter (fun x => x.1 != p) }

/-- Two different kinds in one place. -/
def MixedPlace (s : Places) : Prop := ∃ a ∈ s.held, ∃ b ∈ s.held, a.1 = b.1 ∧ a.2 ≠ b.2

/-- Must not: no place ever holds two different kinds. -/
theorem onePerPlace_mustNot : NeverBecomes placeStep MixedPlace := by
  intro s e good bad
  cases e with
  | put p k =>
      simp only [placeStep] at bad
      split at bad
      · next ok =>
          obtain ⟨a, ha, b, hb, same, diff⟩ := bad
          simp only [List.mem_cons] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact diff rfl
          · exact diff (ok b hb same.symm).symm
          · exact diff (ok a ha same)
          · exact good ⟨a, ha, b, hb, same, diff⟩
      · exact good bad
  | clear p =>
      obtain ⟨a, ha, b, hb, same, diff⟩ := bad
      simp only [placeStep, List.mem_filter] at ha hb
      exact good ⟨a, ha.1, b, hb.1, same, diff⟩

def HeldAt (p k : Nat) (s : Places) : Prop := (p, k) ∈ s.held
def EmptyPlace (p : Nat) (s : Places) : Prop := ∀ x ∈ s.held, x.1 ≠ p

/-- Must: an empty place can take any kind. -/
theorem onePerPlace_must (p k : Nat) :
    DoesWhenAllowed placeStep (.put p k) (HeldAt p k) (EmptyPlace p) := by
  intro s h _
  have ok : ∀ x ∈ s.held, x.1 = p → x.2 = k := fun x hx e => absurd e (h x hx)
  simp only [placeStep, if_pos ok, HeldAt, List.mem_cons, true_or]

theorem onePerPlace_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := PlaceEvent)) (.put 1 1) (HeldAt 1 1) (EmptyPlace 1) :=
  doNothing_fails_must _ _ _ { held := [] } (by simp [EmptyPlace]) (by simp [HeldAt])

/-- The 10 mg label and the 20 mg label do not share a shelf. -/
example : (run placeStep { held := [] } [.put 4 10, .put 4 20]).held = [(4, 10)] := by decide

/-! ## Labeling that must be destroyed (211.122(e), 211.125(d))

Obsolete and outdated labeling, and left-over labeling that already carries a lot number. -/

/-- A stock of labeling. `spent` means obsolete, outdated, or left over with a lot number on it. -/
structure LabelStock where
  spent     : Bool
  destroyed : Bool
  applied   : Nat    -- how many times labels from this stock were put on product
  deriving Repr, DecidableEq

inductive LabelStockEvent where
  | becomesSpent
  | apply
  | destroy
  deriving Repr

/-- Spent labeling cannot be applied. It can only be destroyed. -/
def labelStockStep (l : LabelStock) : LabelStockEvent → LabelStock
  | .becomesSpent => { l with spent := true }
  | .apply        => if l.spent || l.destroyed then l else { l with applied := l.applied + 1 }
  | .destroy      => if l.spent then { l with destroyed := true } else l

/-- Must not: spent labeling is never put on product. An attempt to apply labeling that is obsolete,
outdated or left over with a lot number changes nothing: no label from that stock reaches product.
A system that kept applying spent labels would fail this. -/
theorem destroyLabels_mustNot (l : LabelStock) (h : l.spent = true) :
    labelStockStep l .apply = l := by
  simp [labelStockStep, h]

/-- Once labeling is spent it stays spent, so the refusal holds for every later attempt too. -/
theorem spent_stays_spent (l : LabelStock) (e : LabelStockEvent) (h : l.spent = true) :
    (labelStockStep l e).spent = true := by
  cases e <;> simp only [labelStockStep] <;> (try split) <;> simp_all

def Destroyed (l : LabelStock) : Prop := l.destroyed = true

/-- Must: spent labeling is destroyed. -/
theorem destroyLabels_must :
    DoesWhenAllowed labelStockStep .destroy Destroyed (fun l => l.spent = true) := by
  intro l h _
  simp [labelStockStep, show l.spent = true from h, Destroyed]

theorem destroyLabels_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := LabelStockEvent)) .destroy Destroyed (fun l => l.spent = true) :=
  doNothing_fails_must _ _ _ ⟨true, false, 0⟩ rfl (by simp [Destroyed])

/-! ## 211.122: receiving, and the special controls -/

/-- The subjects of the written procedure in 211.122(a). -/
structure LabelingProcedure where
  receipt        : Bool
  identification : Bool
  storage        : Bool
  handling       : Bool
  sampling       : Bool
  examination    : Bool   -- examination, testing, or both
  deriving Repr, DecidableEq

def LabelingProcedure.complete (p : LabelingProcedure) : Bool :=
  p.receipt && p.identification && p.storage && p.handling && p.sampling && p.examination

theorem r211_122_a_mustNot :
    NeverWithout (gatedStep LabelingProcedure.complete) Gated.Done (Gated.Complete LabelingProcedure.complete) :=
  gated_mustNot _
theorem r211_122_a_must :
    DoesWhenAllowed (gatedStep LabelingProcedure.complete) () Gated.Done
      (Gated.Complete LabelingProcedure.complete) :=
  gated_must _
theorem r211_122_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LabelingProcedure.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true⟩ rfl

/-- The record for one shipment of one labeling or packaging material (211.122(c)). -/
structure ShipmentRecord where
  receipt     : Bool
  examination : Bool   -- examination or testing
  decision    : Bool   -- the decision (accepted or rejected) is on record
  accepted    : Bool   -- and that decision was to accept
  deriving Repr, DecidableEq

/-- Usable: the record is complete AND its decision was to accept. A shipment recorded as rejected
never passes, however complete its record. -/
def ShipmentRecord.complete (r : ShipmentRecord) : Bool :=
  r.receipt && r.examination && r.decision && r.accepted

/-- A fully recorded but rejected shipment is not used. -/
theorem rejected_shipment_not_used :
    ShipmentRecord.complete ⟨true, true, true, false⟩ = false := rfl

/-- 211.122(c) must not: a shipment is never used while its record lacks the receipt, the examination
or the decision. -/
theorem r211_122_c_mustNot :
    NeverWithout (gatedStep ShipmentRecord.complete) Gated.Done (Gated.Complete ShipmentRecord.complete) :=
  gated_mustNot _
theorem r211_122_c_must :
    DoesWhenAllowed (gatedStep ShipmentRecord.complete) () Gated.Done (Gated.Complete ShipmentRecord.complete) :=
  gated_must _
theorem r211_122_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ShipmentRecord.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- Labeling in storage (211.122(d)): kept in its own place AND carrying suitable identification. -/
structure StoredLabeling where
  ownPlace   : Bool   -- stored apart from every other product, strength, dosage form and quantity
  identified : Bool   -- the place and the stock are suitably identified
  deriving Repr, DecidableEq

def StoredLabeling.ok (s : StoredLabeling) : Bool := s.ownPlace && s.identified

/-- 211.122(d) must not: labeling is never issued from storage that is not separate and identified. -/
theorem r211_122_d_ident_mustNot :
    NeverWithout (gatedStep StoredLabeling.ok) Gated.Done (Gated.Complete StoredLabeling.ok) :=
  gated_mustNot _
theorem r211_122_d_ident_must :
    DoesWhenAllowed (gatedStep StoredLabeling.ok) () Gated.Done (Gated.Complete StoredLabeling.ok) :=
  gated_must _
theorem r211_122_d_ident_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete StoredLabeling.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-- A sheet of labeling, by the kinds printed on it. `differentiated` is the regulation's own
exception (ProvenGMP baseline): the labeling from the sheet is adequately differentiated by size,
shape, or color, as the quality control unit has approved against the firm's written criteria. -/
structure PrintedSheet where
  kinds          : List Nat   -- product, strength and net contents, as one number per kind
  differentiated : Bool := false
  deriving Repr, DecidableEq

/-- The sheet may be used: all its items are the same kind, or the kinds on it are adequately
differentiated by size, shape, or color. -/
def PrintedSheet.oneKind (s : PrintedSheet) : Bool :=
  s.differentiated ||
  match s.kinds with
  | []      => true
  | k :: ks => ks.all (· == k)

/-- D14: a sheet of 10 mg and 20 mg labels that differ clearly in color may be used, with no
change control, because the regulation itself allows it. -/
theorem differentiated_sheet_allowed :
    PrintedSheet.oneKind { kinds := [10, 20], differentiated := true } = true := rfl

/-- 211.122(f) must not: a sheet carrying labeling for different products, strengths or net contents
is never used unless that labeling is adequately differentiated by size, shape, or color. -/
theorem r211_122_f_mustNot :
    NeverWithout (gatedStep PrintedSheet.oneKind) Gated.Done (Gated.Complete PrintedSheet.oneKind) :=
  gated_mustNot _
theorem r211_122_f_must :
    DoesWhenAllowed (gatedStep PrintedSheet.oneKind) () Gated.Done (Gated.Complete PrintedSheet.oneKind) :=
  gated_must _
theorem r211_122_f_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PrintedSheet.oneKind) :=
  gated_doNothingFails _ { kinds := [10, 10, 10] } rfl

/-- A sheet with a 10 mg label beside a 20 mg label is refused. -/
example : PrintedSheet.oneKind { kinds := [10, 20] } = false := rfl

/-- The special control used when cut labeling goes on a run (211.122(g)(1) to (4)). -/
inductive CutLabelControl where
  | dedicatedLine (forThisProductAndStrength : Bool)
  | electronicFullCheck (percentExamined : Nat)
  | visualFullCheck (percentExamined : Nat) (byPeople : Step)
  | automatedBlocking (physicallyPreventsWrongLabel : Bool)
  | none
  deriving Repr, DecidableEq

/-- Each control counts only if it is what the rule describes: 100 percent means all of them, and a
visual check is done by one person and verified by another. -/
def CutLabelControl.ok : CutLabelControl → Bool
  | .dedicatedLine d       => d
  | .electronicFullCheck p => p == 100
  | .visualFullCheck p s   => p == 100 && s.byTwoPeople
  | .automatedBlocking b   => b
  | .none                  => false

/-- 211.122(g) must not: cut labeling is never put on product without one of the four special
controls in working order. -/
theorem r211_122_g_mustNot :
    NeverWithout (gatedStep CutLabelControl.ok) Gated.Done (Gated.Complete CutLabelControl.ok) :=
  gated_mustNot _
theorem r211_122_g_must :
    DoesWhenAllowed (gatedStep CutLabelControl.ok) () Gated.Done (Gated.Complete CutLabelControl.ok) :=
  gated_must _
theorem r211_122_g_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CutLabelControl.ok) :=
  gated_doNothingFails _ (.electronicFullCheck 100) rfl

/-- Checking 99 of every 100 labels is not a 100-percent examination. -/
theorem ninety_nine_is_not_all : CutLabelControl.ok (.electronicFullCheck 99) = false := rfl
/-- A visual check by one person alone does not count. -/
theorem visual_check_needs_two : CutLabelControl.ok (.visualFullCheck 100 ⟨.person 1, none⟩) = false := rfl
/-- A machine plus one person is not the visual check by two people that 211.122(g)(3) asks for. -/
theorem visual_check_no_machine :
    CutLabelControl.ok (.visualFullCheck 100 ⟨.machine true, some 2⟩) = false := rfl

/-- A printing device on the line (211.122(h)). -/
structure Printer where
  monitored     : Bool
  printMatches  : Bool   -- the print conforms to the batch production record
  deriving Repr, DecidableEq

def Printer.ok (p : Printer) : Bool := p.monitored && p.printMatches

/-- 211.122(h) must not: a line never runs while its printing device is unmonitored or its print does
not match the batch record. -/
theorem r211_122_h_mustNot :
    NeverBecomes (interlockStep Printer.ok) (Interlocked.RunningUnmet Printer.ok) :=
  interlock_mustNot _
theorem r211_122_h_must :
    DoesWhenAllowed (interlockStep Printer.ok) .start Interlocked.Running (Interlocked.Ready Printer.ok) :=
  interlock_must _
theorem r211_122_h_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Printer)) .start Interlocked.Running
      (Interlocked.Ready Printer.ok) :=
  interlock_doNothingFails _ ⟨true, true⟩ rfl

/-! ## 211.125: issuing labeling, and accounting for all of it -/

/-- Labeling issued for a batch (211.125(b)). -/
structure IssuedLabeling where
  examined           : Bool
  identityCorrect    : Bool
  matchesBatchRecord : Bool   -- conforms to the labeling specified in the master or batch record
  deriving Repr, DecidableEq

def IssuedLabeling.ok (l : IssuedLabeling) : Bool := l.examined && l.identityCorrect && l.matchesBatchRecord

/-- 211.125(b) must not: issued labeling never goes to the line unexamined, or when it is not the
labeling the batch record calls for. -/
theorem r211_125_b_mustNot :
    NeverWithout (gatedStep IssuedLabeling.ok) Gated.Done (Gated.Complete IssuedLabeling.ok) :=
  gated_mustNot _
theorem r211_125_b_must :
    DoesWhenAllowed (gatedStep IssuedLabeling.ok) () Gated.Done (Gated.Complete IssuedLabeling.ok) :=
  gated_must _
theorem r211_125_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete IssuedLabeling.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- The count of labels for one batch (211.125(c)). -/
structure Reconciliation where
  issued              : Nat
  onProduct           : Nat
  returned            : Nat
  destroyed           : Nat
  limit               : Nat    -- the narrow limit set in advance from past data
  investigationClosed : Bool   -- the 211.192 investigation, when one was needed
  /-- The regulation's own waiver (211.125(c); ProvenGMP baseline): cut or roll labeling, with a
  100-percent examination for correct labeling under 211.122(g)(2) actually performed. -/
  waivedByFullCheck   : Bool := false
  deriving Repr, DecidableEq

/-- The metric: how far the count is out, in either direction. Too many labels accounted for is as
suspicious as too few. -/
def Reconciliation.unaccounted (r : Reconciliation) : Nat :=
  (r.issued - (r.onProduct + r.returned + r.destroyed)) +
  ((r.onProduct + r.returned + r.destroyed) - r.issued)

def WithinLabelLimit (r : Reconciliation) : Prop := r.unaccounted ≤ r.limit

instance (r : Reconciliation) : Decidable (WithinLabelLimit r) := by unfold WithinLabelLimit; infer_instance

def Reconciliation.ok (r : Reconciliation) : Bool :=
  r.waivedByFullCheck || decide (WithinLabelLimit r) || r.investigationClosed

/-- 211.125(c) must not: a batch's labeling is never closed out while the count is outside the limit
and its investigation is not finished, unless the regulation's waiver applies (cut or roll labeling
with the 100-percent examination of 211.122(g)(2) performed). -/
theorem r211_125_c_mustNot :
    NeverWithout (gatedStep Reconciliation.ok) Gated.Done (Gated.Complete Reconciliation.ok) :=
  gated_mustNot _
theorem r211_125_c_must :
    DoesWhenAllowed (gatedStep Reconciliation.ok) () Gated.Done (Gated.Complete Reconciliation.ok) :=
  gated_must _
theorem r211_125_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Reconciliation.ok) :=
  gated_doNothingFails _ ⟨1000, 980, 15, 5, 2, false, false⟩ (by decide)

/-- 1,000 labels issued and 990 accounted for, with a limit of 2: ten are missing, so it waits. -/
theorem missing_labels_wait : Reconciliation.ok ⟨1000, 970, 15, 5, 2, false, false⟩ = false := by decide
/-- Ten more accounted for than were issued is just as wrong: labels came from somewhere else. -/
theorem extra_labels_wait : Reconciliation.ok ⟨1000, 990, 15, 5, 2, false, false⟩ = false := by decide
/-- D14: roll labels with every label examined under 211.122(g)(2) close out without the count, with
no change control, because the regulation itself waives it. -/
theorem full_check_waives_count : Reconciliation.ok ⟨1000, 0, 0, 0, 2, false, true⟩ = true := by decide

/-- Labeling returned to storage after a run (211.125(e)). -/
structure ReturnedLabeling where
  identified  : Bool
  ownLocation : Bool   -- kept apart from every other kind
  deriving Repr, DecidableEq

def ReturnedLabeling.ok (r : ReturnedLabeling) : Bool := r.identified && r.ownLocation

/-- 211.125(e) must not: returned labeling never goes back into storage unidentified or beside another
kind. -/
theorem r211_125_e_mustNot :
    NeverWithout (gatedStep ReturnedLabeling.ok) Gated.Done (Gated.Complete ReturnedLabeling.ok) :=
  gated_mustNot _
theorem r211_125_e_must :
    DoesWhenAllowed (gatedStep ReturnedLabeling.ok) () Gated.Done (Gated.Complete ReturnedLabeling.ok) :=
  gated_must _
theorem r211_125_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReturnedLabeling.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-! ## 211.130: the packaging line -/

/-- The five features the procedures incorporate, 211.130(a) to (e). -/
structure PackagingProcedure where
  separation        : Bool   -- (a)
  unlabeledHandling : Bool   -- (b)
  lotNumber         : Bool   -- (c)
  materialsExamined : Bool   -- (d)
  lineInspection    : Bool   -- (e)
  deriving Repr, DecidableEq

def PackagingProcedure.complete (p : PackagingProcedure) : Bool :=
  p.separation && p.unlabeledHandling && p.lotNumber && p.materialsExamined && p.lineInspection

theorem r211_130_mustNot :
    NeverWithout (gatedStep PackagingProcedure.complete) Gated.Done (Gated.Complete PackagingProcedure.complete) :=
  gated_mustNot _
theorem r211_130_must :
    DoesWhenAllowed (gatedStep PackagingProcedure.complete) () Gated.Done
      (Gated.Complete PackagingProcedure.complete) :=
  gated_must _
theorem r211_130_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PackagingProcedure.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-- What can be determined about filled containers set aside without labels (211.130(b)). -/
structure UnlabeledContainers where
  name      : Bool
  strength  : Bool
  quantity  : Bool   -- quantity of contents
  lotNumber : Bool   -- lot or control number
  deriving Repr, DecidableEq

def UnlabeledContainers.ok (u : UnlabeledContainers) : Bool :=
  u.name && u.strength && u.quantity && u.lotNumber

/-- 211.130(b) must not: filled, unlabeled containers are never held while any of the four facts about
them cannot be determined. -/
theorem r211_130_b_mustNot :
    NeverBecomes (interlockStep UnlabeledContainers.ok) (Interlocked.RunningUnmet UnlabeledContainers.ok) :=
  interlock_mustNot _
theorem r211_130_b_must :
    DoesWhenAllowed (interlockStep UnlabeledContainers.ok) .start Interlocked.Running
      (Interlocked.Ready UnlabeledContainers.ok) :=
  interlock_must _
theorem r211_130_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent UnlabeledContainers)) .start Interlocked.Running
      (Interlocked.Ready UnlabeledContainers.ok) :=
  interlock_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- The state of a packaging line before a run (211.130(d) and (e)). -/
structure LineClearance where
  priorProductRemoved    : Bool   -- every drug product from the previous run is gone
  priorMaterialsRemoved  : Bool   -- and the packaging and labeling not suitable for this run
  newMaterialsExamined   : Bool   -- (d) this run's materials are suitable and correct
  immediatelyBeforeUse   : Bool   -- nothing has happened on the line since the inspection
  documented             : Bool   -- in the batch production record
  deriving Repr, DecidableEq

def LineClearance.ok (l : LineClearance) : Bool :=
  l.priorProductRemoved && l.priorMaterialsRemoved && l.newMaterialsExamined &&
  l.immediatelyBeforeUse && l.documented

/-- 211.130(d), (e) must not: a packaging run never starts on a line that has not just been inspected,
cleared, and documented as clear, with this run's materials examined. -/
theorem r211_130_e_mustNot :
    NeverWithout (gatedStep LineClearance.ok) Gated.Done (Gated.Complete LineClearance.ok) :=
  gated_mustNot _
theorem r211_130_e_must :
    DoesWhenAllowed (gatedStep LineClearance.ok) () Gated.Done (Gated.Complete LineClearance.ok) :=
  gated_must _
theorem r211_130_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LineClearance.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-- One bottle left from the last run is enough to stop the next one. -/
theorem leftover_product_stops_run (l : LineClearance) (h : l.priorProductRemoved = false) :
    l.ok = false := by
  simp [LineClearance.ok, h]

/-! ## 211.134: looking at the finished packages -/

/-- The examinations of one packaged lot. -/
structure FinishedExam where
  examinedDuringRun   : Bool   -- (a) during finishing operations
  sampleCollected     : Bool   -- (b) a representative sample, when finishing is complete
  sampleExamined      : Bool   -- (b) each unit looked at for correct labeling
  allCorrect          : Bool   -- no wrong label was found
  recorded            : Bool   -- (c) in the batch record
  deriving Repr, DecidableEq

def FinishedExam.ok (x : FinishedExam) : Bool :=
  x.examinedDuringRun && x.sampleCollected && x.sampleExamined && x.allCorrect && x.recorded

/-- 211.134 must not: a packaged lot never leaves finishing without both examinations, both clean, and
both on record. -/
theorem r211_134_mustNot :
    NeverWithout (gatedStep FinishedExam.ok) Gated.Done (Gated.Complete FinishedExam.ok) :=
  gated_mustNot _
theorem r211_134_must :
    DoesWhenAllowed (gatedStep FinishedExam.ok) () Gated.Done (Gated.Complete FinishedExam.ok) :=
  gated_must _
theorem r211_134_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete FinishedExam.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

end GmpRules.Part211.Labeling
