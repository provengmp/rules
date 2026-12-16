import GmpRules.Core

/-!
# 21 CFR Part 111, Subparts N, O, and P: returns, complaints, and records

Returned product is destroyed unless quality control personnel decide otherwise. Every complaint is
reviewed by a qualified person, and the decision not to investigate needs approval too.
-/

namespace GmpRules.Part111.SubpartN
open GmpRules

/-! ## 111.510 to 111.525: returned product -/

/-- What quality control personnel decided about a return. -/
inductive ReturnDecision where
  | undecided | destroy | salvage | reprocess
  deriving Repr, DecidableEq

structure ReturnedLot where
  identified     : Bool             -- 111.510: marked as a return on receipt
  quarantined    : Bool             -- 111.510: held in quarantine on receipt
  reviewed       : Bool             -- quality control personnel did the material review
  decision       : ReturnDecision
  sealsIntact    : Bool             -- for salvage (ProvenGMP strict reading): seals unbroken
  storageKnown   : Bool             -- for salvage (ProvenGMP strict reading): storage history known
  meetsSpecs     : Bool             -- for reprocessed product: all its product specifications
  releaseByQc    : Bool             -- for reprocessed product: approved for release
  openInvestigations : Nat          -- the ProvenGMP baseline, including the 111.530 investigation
  backInStock    : Bool
  destroyed      : Bool             -- or otherwise suitably disposed of
  deriving Repr, DecidableEq

inductive ReturnEvent where
  | receive                          -- the return arrives: it is identified and quarantined
  | restock | destroy
  | openInvestigation
  | closeInvestigation (who : Role)
  deriving Repr, DecidableEq

/-- A return may go back on sale only when it was identified and quarantined, reviewed, no
investigation on it is open (D1), and either salvage was approved for product with unbroken seals and
a known storage history, or an approved reprocessing meets every specification and was released. -/
def ReturnedLot.mayRestock (r : ReturnedLot) : Bool :=
  r.identified && r.quarantined && r.reviewed && !r.destroyed && decide (r.openInvestigations = 0) &&
  ((decide (r.decision = .salvage) && r.sealsIntact && r.storageKnown) ||
   (decide (r.decision = .reprocess) && r.meetsSpecs && r.releaseByQc))

/-- Nothing leaves quarantine, in either direction, before the review. -/
def returnStep (r : ReturnedLot) : ReturnEvent → ReturnedLot
  | .receive => { r with identified := true, quarantined := true }
  | .restock => if r.mayRestock = true then { r with backInStock := true, quarantined := false } else r
  | .destroy => if r.reviewed = true ∧ r.backInStock = false then { r with destroyed := true } else r
  | .openInvestigation => { r with openInvestigations := r.openInvestigations + 1 }
  | .closeInvestigation who =>
      if who = .qualityControlUnit ∧ 0 < r.openInvestigations then
        { r with openInvestigations := r.openInvestigations - 1 } else r

def BackInStock (r : ReturnedLot) : Prop := r.backInStock = true
def MayRestock (r : ReturnedLot) : Prop := r.mayRestock = true

/-- 111.510, 111.520, 111.525 must not: a return never goes back on sale without being identified and
quarantined, the review, the decision, and with an investigation still open. -/
theorem r111_520_mustNot : NeverWithout returnStep BackInStock MayRestock := by
  intro r e notBack nowBack
  unfold BackInStock at notBack nowBack
  unfold MayRestock
  cases e <;> simp only [returnStep] at nowBack <;> (try split at nowBack) <;> simp_all

/-- And a return that was properly approved can go back on sale. -/
theorem r111_520_must : DoesWhenAllowed returnStep .restock BackInStock MayRestock := by
  intro r h _
  unfold MayRestock at h
  simp [returnStep, h, BackInStock]

theorem r111_520_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := ReturnEvent)) .restock BackInStock MayRestock :=
  doNothing_fails_must _ _ _ ⟨true, true, true, .salvage, true, true, false, false, 0, false, false⟩
    (by simp [MayRestock, ReturnedLot.mayRestock]) (by simp [BackInStock])

/-- 111.510: a return is held: identified and in quarantine. -/
def Held (r : ReturnedLot) : Prop := r.identified = true ∧ r.quarantined = true
/-- A return that is here: not yet back on sale and not destroyed. -/
def OnHand (r : ReturnedLot) : Prop := r.backInStock = false ∧ r.destroyed = false

/-- 111.510 must: every return that arrives is identified and put in quarantine. -/
theorem r111_510_must : DoesWhenAllowed returnStep .receive Held OnHand := by
  intro r _ _
  simp [returnStep, Held]

/-- A system that never marks or quarantines a return fails 111.510. -/
theorem r111_510_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := ReturnEvent)) .receive Held OnHand :=
  doNothing_fails_must _ _ _ ⟨false, false, false, .undecided, false, false, false, false, 0, false, false⟩
    (by simp [OnHand]) (by simp [Held])

/-- 111.510 must not: a return never goes back on sale unless it was identified, quarantined, reviewed
and decided (the guard of r111_520_mustNot includes all of these). -/
theorem unmarked_return_never_restocked (r : ReturnedLot) (h : r.identified = false ∨ r.quarantined = false) :
    returnStep r .restock = r := by
  rcases h with h | h <;> simp [returnStep, ReturnedLot.mayRestock, h]

def Destroyed (r : ReturnedLot) : Prop := r.destroyed = true
/-- Reviewed, and neither salvage nor reprocessing was approved. -/
def NotApproved (r : ReturnedLot) : Prop :=
  r.reviewed = true ∧ r.decision ≠ .salvage ∧ r.decision ≠ .reprocess ∧ r.backInStock = false

/-- 111.515 must: a return that was not approved is destroyed. -/
theorem r111_515_must : DoesWhenAllowed returnStep .destroy Destroyed NotApproved := by
  intro r h _
  simp [returnStep, h.1, h.2.2.2, Destroyed]

theorem r111_515_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := ReturnEvent)) .destroy Destroyed NotApproved :=
  doNothing_fails_must _ _ _ ⟨true, true, true, .destroy, false, false, false, false, 0, false, false⟩
    (by simp [NotApproved]) (by simp [Destroyed])

/-- Before the review a return neither goes back on sale nor is destroyed: it waits in quarantine
(111.510). -/
theorem unreviewed_return_waits (r : ReturnedLot) (e : ReturnEvent) (h : r.reviewed = false) :
    (returnStep r e).backInStock = r.backInStock ∧ (returnStep r e).destroyed = r.destroyed := by
  cases e <;> simp only [returnStep] <;> (try split) <;> simp_all [ReturnedLot.mayRestock]
/-- Reprocessed product that fails one specification does not go back on sale (111.525(a)). -/
theorem reprocessed_must_meet_specs (r : ReturnedLot) (d : r.decision = .reprocess)
    (h : r.meetsSpecs = false) : returnStep r .restock = r := by
  simp [returnStep, ReturnedLot.mayRestock, d, h]
/-- ProvenGMP baseline: while any investigation on the return is open (such as the 111.530
investigation of other batches), it does not go back on sale. -/
theorem open_investigation_blocks_restock (r : ReturnedLot) (h : 0 < r.openInvestigations) :
    returnStep r .restock = r := by
  have : r.openInvestigations ≠ 0 := Nat.pos_iff_ne_zero.mp h
  simp [returnStep, ReturnedLot.mayRestock, this]
/-- Salvage (ProvenGMP's strict reading of 111.520): a return with a broken seal or an unknown storage
history is not salvaged. -/
theorem salvage_needs_seals_and_history (r : ReturnedLot) (d : r.decision = .salvage)
    (h : r.sealsIntact = false ∨ r.storageKnown = false) : returnStep r .restock = r := by
  rcases h with h | h <;> simp [returnStep, ReturnedLot.mayRestock, d, h]

/-- 111.530: when the reason for a return points at other batches. -/
structure ReturnInquiry where
  implicatesOthers     : Bool
  processInvestigated  : Bool
  eachBatchInvestigated : Bool
  deriving Repr, DecidableEq

def ReturnInquiry.ok (q : ReturnInquiry) : Bool :=
  !q.implicatesOthers || (q.processInvestigated && q.eachBatchInvestigated)

theorem r111_530_mustNot :
    NeverWithout (gatedStep ReturnInquiry.ok) Gated.Done (Gated.Complete ReturnInquiry.ok) := gated_mustNot _
theorem r111_530_must :
    DoesWhenAllowed (gatedStep ReturnInquiry.ok) () Gated.Done (Gated.Complete ReturnInquiry.ok) := gated_must _
theorem r111_530_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReturnInquiry.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-! ## 111.560 and 111.570: complaints -/

structure Complaint where
  reviewedByQualified : Bool   -- (a)(1)
  possibleFailure     : Bool   -- it may involve a specification or a requirement that was not met
  reportsIllness      : Bool   -- it reports an illness or injury (ProvenGMP strict reading: always a possible failure)
  investigated        : Bool   -- (a)(2)
  qcApprovedDecision  : Bool   -- (b) to investigate or not
  qcApprovedFindings  : Bool   -- (b)
  allBatchesCovered   : Bool   -- (c) all relevant batches and records
  deriving Repr, DecidableEq

def Complaint.ok (c : Complaint) : Bool :=
  c.reviewedByQualified && c.qcApprovedDecision && c.allBatchesCovered &&
  (!(c.possibleFailure || c.reportsIllness) || c.investigated) && (!c.investigated || c.qcApprovedFindings)

/-- 111.560 must not: a complaint is never closed without the review, the approval, and, when a failure
is possible, the investigation. -/
theorem r111_560_mustNot :
    NeverWithout (gatedStep Complaint.ok) Gated.Done (Gated.Complete Complaint.ok) := gated_mustNot _
theorem r111_560_must :
    DoesWhenAllowed (gatedStep Complaint.ok) () Gated.Done (Gated.Complete Complaint.ok) := gated_must _
theorem r111_560_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Complaint.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true⟩ rfl

/-- Approval cannot replace the investigation of a possible failure. -/
theorem possible_failure_is_investigated (c : Complaint) (p : c.possibleFailure = true)
    (n : c.investigated = false) : c.ok = false := by simp [Complaint.ok, p, n]
/-- ProvenGMP's strict reading of 111.560(a): a complaint that reports an illness or injury is always
investigated, even when nobody yet suspects the product. -/
theorem illness_report_is_investigated (c : Complaint) (p : c.reportsIllness = true)
    (n : c.investigated = false) : c.ok = false := by simp [Complaint.ok, p, n]

/-- The record of one complaint, 111.570(b)(2). Facts the text marks "if available" or "if known" count
as given when the firm wrote down that it could not get them. -/
structure ComplaintRecord where
  byThePerformer : Bool   -- (i) and at the time
  product        : Bool   -- (A)
  lotNumber      : Bool   -- (B)
  dateAndPerson  : Bool   -- (C)
  nature         : Bool   -- (D)
  reply          : Bool   -- (E)
  investigated   : Bool
  findings       : Bool   -- (F)
  deriving Repr, DecidableEq

def ComplaintRecord.ok (c : ComplaintRecord) : Bool :=
  c.byThePerformer && c.product && c.lotNumber && c.dateAndPerson && c.nature && c.reply &&
  (!c.investigated || c.findings)

theorem r111_570_mustNot :
    NeverWithout (gatedStep ComplaintRecord.ok) Gated.Done (Gated.Complete ComplaintRecord.ok) := gated_mustNot _
theorem r111_570_must :
    DoesWhenAllowed (gatedStep ComplaintRecord.ok) () Gated.Done (Gated.Complete ComplaintRecord.ok) :=
  gated_must _
theorem r111_570_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ComplaintRecord.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true, true⟩ rfl

/-! ## 111.605 and 111.610: the form of the records, and FDA's access to them -/

inductive RecordForm where
  | original
  | copy (accurate : Bool) (reduced : Bool) (readerReady : Bool)  -- a copy; reduced like microfilm
  | electronic (part11 : Bool)
  deriving Repr, DecidableEq

structure KeptRecord where
  form             : RecordForm
  readilyAvailable : Bool   -- to FDA, for the whole retention time
  deriving Repr, DecidableEq

def KeptRecord.ok (k : KeptRecord) : Bool :=
  k.readilyAvailable &&
  match k.form with
  | .original                  => true
  | .copy accurate red reader  => accurate && (!red || reader)
  | .electronic part11         => part11

theorem r111_605_mustNot :
    NeverWithout (gatedStep KeptRecord.ok) Gated.Done (Gated.Complete KeptRecord.ok) := gated_mustNot _
theorem r111_605_must :
    DoesWhenAllowed (gatedStep KeptRecord.ok) () Gated.Done (Gated.Complete KeptRecord.ok) := gated_must _
theorem r111_605_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete KeptRecord.ok) :=
  gated_doNothingFails _ ⟨.original, true⟩ rfl

/-- An electronic record outside Part 11 does not count, however available it is. -/
theorem electronic_needs_part11 (a : Bool) : KeptRecord.ok ⟨.electronic false, a⟩ = false := by
  cases a <;> rfl
/-- Microfilm that FDA cannot read does not count. -/
theorem film_needs_a_reader : KeptRecord.ok ⟨.copy true true false, true⟩ = false := rfl

end GmpRules.Part111.SubpartN
