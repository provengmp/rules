import GmpRules.Core

/-!
# 21 CFR Part 111, Subpart G: what arrives at the dock

Components, packaging, labels, and product bought from someone else all go through the same door: look at
the containers, look at the supplier's papers, quarantine, sample, and wait for quality control personnel.
One model covers 111.155, 111.160, and 111.165.

`Role.qualityControlUnit` stands here for the quality control personnel of Part 111.
-/

namespace GmpRules.Part111.SubpartG
open GmpRules

/-- Where a lot is. -/
inductive LotState where
  | arrived | quarantined | released | rejected
  deriving Repr, DecidableEq

/-- What came in: a component (111.155, including a lot of components the firm makes itself), packaging or
labels (111.160), or product received for packaging or labeling (111.165). -/
inductive ReceivedKind where
  | component | packagingOrLabel | receivedProduct
  deriving Repr, DecidableEq

/-- One lot in one shipment (or one lot of components the firm produced). -/
structure ReceivedLot where
  kind                 : ReceivedKind
  state                : LotState
  containersLooked     : Bool   -- (a) labels, damage, and seals
  papersMatchOrder     : Bool   -- (b) invoice, guarantee, or certification, against the purchase order
  sampled              : Bool   -- (c)(1) representative samples collected
  containersIdentified : Bool   -- 111.160(c)(1): visual identification of the immediate containers and closures
  resultsApproved      : Bool   -- (c)(2) by quality control personnel
  treated              : Bool   -- 111.155(c)(3): the component was treated or adjusted to make it suitable
  treatmentApproved    : Bool   -- 111.155(c)(3): quality control personnel approved that treatment
  uniqueIdentifier     : Bool   -- (d) traces the lot from its supplier to the product distributed
  openInvestigations   : Nat    -- ProvenGMP baseline: any open investigation on the lot holds it
  deriving Repr, DecidableEq

/-- Everything that must be true before quality control personnel may release the lot. -/
def ReceivedLot.ok (l : ReceivedLot) : Bool :=
  decide (l.state = .quarantined) && l.containersLooked && l.papersMatchOrder && l.sampled &&
  (!decide (l.kind = .packagingOrLabel) || l.containersIdentified) &&
  l.resultsApproved && (!l.treated || l.treatmentApproved) && l.uniqueIdentifier &&
  decide (l.openInvestigations = 0)

inductive LotEvent where
  | quarantine
  | release (who : Role)
  | reject (who : Role)
  | treat                          -- a treatment or in-process adjustment of the component
  | approveTreatment (who : Role)
  | openInvestigation
  | closeInvestigation (who : Role)
  deriving Repr

/-- A lot goes from arrival to quarantine. Only quality control personnel can release or reject it,
approve a treatment, or close an investigation. A new treatment always needs a new approval. -/
def lotStep (l : ReceivedLot) : LotEvent → ReceivedLot
  | .quarantine  => if l.state = .arrived then { l with state := .quarantined } else l
  | .release who => if who = .qualityControlUnit ∧ l.ok = true then { l with state := .released } else l
  | .reject who  =>
      if who = .qualityControlUnit ∧ l.state = .quarantined then { l with state := .rejected } else l
  | .treat => { l with treated := true, treatmentApproved := false }
  | .approveTreatment who =>
      if who = .qualityControlUnit ∧ l.treated = true then { l with treatmentApproved := true } else l
  | .openInvestigation => { l with openInvestigations := l.openInvestigations + 1 }
  | .closeInvestigation who =>
      if who = .qualityControlUnit ∧ 0 < l.openInvestigations then
        { l with openInvestigations := l.openInvestigations - 1 } else l

def LotReleased (l : ReceivedLot) : Prop := l.state = .released
def LotReady (l : ReceivedLot) : Prop := l.ok = true

/-- Must not: a lot never leaves quarantine for use before it was looked at, its papers were checked, it
was sampled (and, for packaging and labels, its containers and closures were identified by eye), its
results were approved, any treatment was approved, it can be traced, and no investigation on it is open. -/
theorem received_mustNot : NeverWithout lotStep LotReleased LotReady := by
  intro l e notReleased nowReleased
  unfold LotReleased at notReleased nowReleased
  unfold LotReady
  cases e <;> simp only [lotStep] at nowReleased <;> (try split at nowReleased) <;> simp_all

/-- Must: quality control personnel can release a lot that is ready. -/
theorem received_must : DoesWhenAllowed lotStep (.release .qualityControlUnit) LotReleased LotReady := by
  intro l h _
  unfold LotReady at h
  simp [lotStep, h, LotReleased]

theorem received_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := LotEvent)) (.release .qualityControlUnit) LotReleased LotReady :=
  doNothing_fails_must _ _ _
    ⟨.packagingOrLabel, .quarantined, true, true, true, true, true, false, false, true, 0⟩
    (by simp [LotReady, ReceivedLot.ok]) (by simp [LotReleased])

/-- A lot cannot go straight from the truck to production. -/
theorem no_release_from_the_truck (l : ReceivedLot) (who : Role) (h : l.state = .arrived) :
    lotStep l (.release who) = l := by simp [lotStep, ReceivedLot.ok, h]
/-- The warehouse and production cannot release a lot. -/
theorem only_qc_releases_lot (l : ReceivedLot) (who : Role) (h : who ≠ .qualityControlUnit) :
    lotStep l (.release who) = l := by simp [lotStep, h]
/-- A rejected lot stays rejected, whatever happens next (111.170). -/
theorem rejected_stays (l : ReceivedLot) (e : LotEvent) (h : l.state = .rejected) :
    (lotStep l e).state = .rejected := by
  cases e <;> simp only [lotStep] <;> (try split) <;> simp_all [ReceivedLot.ok]

/-- ProvenGMP baseline: while any investigation on the lot is open, nobody can release it. -/
theorem open_investigation_holds_lot (l : ReceivedLot) (who : Role) (h : 0 < l.openInvestigations) :
    lotStep l (.release who) = l := by
  have : l.openInvestigations ≠ 0 := Nat.pos_iff_ne_zero.mp h
  simp [lotStep, ReceivedLot.ok, this]
/-- 111.155(c)(3): a treated component whose treatment was not approved is not released. -/
theorem unapproved_treatment_holds_lot (l : ReceivedLot) (who : Role) (t : l.treated = true)
    (a : l.treatmentApproved = false) : lotStep l (.release who) = l := by
  simp [lotStep, ReceivedLot.ok, t, a]
/-- A new treatment cancels any earlier approval: each treatment needs its own. -/
theorem treating_needs_new_approval (l : ReceivedLot) :
    (lotStep l .treat).treatmentApproved = false := rfl
/-- 111.160(c)(1): packaging or labels whose containers and closures were not identified by eye are
not released. -/
theorem packaging_needs_visual_identification (l : ReceivedLot) (who : Role)
    (k : l.kind = .packagingOrLabel) (v : l.containersIdentified = false) :
    lotStep l (.release who) = l := by
  simp [lotStep, ReceivedLot.ok, k, v]

/-! ## Storage, rejected material, and the record -/

/-- How something is held, (e) of 111.155, 111.160, and 111.165. -/
structure Holding where
  protectedFromContamination : Bool
  protectedFromDeterioration : Bool
  mixupsPrevented            : Bool
  deriving Repr, DecidableEq

def Holding.ok (h : Holding) : Bool :=
  h.protectedFromContamination && h.protectedFromDeterioration && h.mixupsPrevented

theorem holding_mustNot :
    NeverWithout (gatedStep Holding.ok) Gated.Done (Gated.Complete Holding.ok) := gated_mustNot _
theorem holding_must :
    DoesWhenAllowed (gatedStep Holding.ok) () Gated.Done (Gated.Complete Holding.ok) := gated_must _
theorem holding_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Holding.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- The disposition of a rejected lot (111.170): destroyed, sent back, or whatever was decided. -/
structure RejectedLot where
  identified       : Bool   -- clearly marked as rejected
  quarantined      : Bool   -- held and controlled under quarantine until now
  dispositionByQc  : Bool   -- quality control personnel decided what happens to it
  deriving Repr, DecidableEq

def RejectedLot.ok (r : RejectedLot) : Bool := r.identified && r.quarantined && r.dispositionByQc

theorem r111_170_mustNot :
    NeverWithout (gatedStep RejectedLot.ok) Gated.Done (Gated.Complete RejectedLot.ok) := gated_mustNot _
theorem r111_170_must :
    DoesWhenAllowed (gatedStep RejectedLot.ok) () Gated.Done (Gated.Complete RejectedLot.ok) := gated_must _
theorem r111_170_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RejectedLot.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- The receiving entry, 111.180(b)(3). -/
structure ReceivingEntry where
  byThePerformer : Bool   -- written by the person who did the work
  atTheTime      : Bool
  dateReceived   : Bool   -- (A)
  initials       : Bool   -- (B)
  results        : Bool   -- (C)
  reviewNeeded   : Bool   -- a material review was done
  reviewIncluded : Bool   -- (D)
  deriving Repr, DecidableEq

def ReceivingEntry.ok (e : ReceivingEntry) : Bool :=
  e.byThePerformer && e.atTheTime && e.dateReceived && e.initials && e.results &&
  (!e.reviewNeeded || e.reviewIncluded)

theorem r111_180_mustNot :
    NeverWithout (gatedStep ReceivingEntry.ok) Gated.Done (Gated.Complete ReceivingEntry.ok) := gated_mustNot _
theorem r111_180_must :
    DoesWhenAllowed (gatedStep ReceivingEntry.ok) () Gated.Done (Gated.Complete ReceivingEntry.ok) :=
  gated_must _
theorem r111_180_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReceivingEntry.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, false, false⟩ rfl

end GmpRules.Part111.SubpartG
