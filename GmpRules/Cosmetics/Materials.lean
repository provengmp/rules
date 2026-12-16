import GmpRules.Core
import GmpRules.Part111.SubpartE

/-!
# Cosmetics baseline: raw materials and packaging materials (topic `cosmetics.materials`)

FDA has not yet written a cosmetics GMP rule. These rules are ProvenGMP's baseline for the materials
that go into or around a cosmetic, carried over from the strict readings of the drug and supplement
rules (21 CFR 211.80 to 211.94, 211.122, 211.184; 111.153 to 111.180) and the ProvenGMP baseline:
any open investigation holds a lot (D1), a failing result stands until it is invalidated on a
documented cause (D3), an outside laboratory counts only with three safeguards (D7), nobody releases
a lot they handled (D8), both of the regulation's testing routes stay in the rule (D9), and the oldest
approved stock is used first, by receipt date (D10).

The test-result and laboratory models are shared with Part 111 (`Part111.SubpartE`), so a retest or
an outside lab means the same thing here as for a supplement.
-/

namespace GmpRules.Cosmetics.Materials
open GmpRules
open GmpRules.Part111.SubpartE (TestResult resultsMeetSpec Lab)

/-! ## Specifications -/

/-- The written specification of one raw material or packaging material. -/
structure Spec where
  identity           : Bool   -- how to tell it is what it should be
  qualityAttributes  : Bool   -- purity, grade, and the other properties the product needs
  contaminantLimits  : Bool   -- microbes, heavy metals, and other contaminants that may adulterate
  touchesProduct     : Bool   -- packaging that touches the cosmetic
  nonReactive        : Bool   -- shown not to react with, shed into, or absorb the cosmetic
  approved           : Bool   -- approved by the quality function
  deriving Repr, DecidableEq

def Spec.ok (s : Spec) : Bool :=
  s.identity && s.qualityAttributes && s.contaminantLimits && (!s.touchesProduct || s.nonReactive) &&
  s.approved

theorem spec_mustNot : NeverWithout (gatedStep Spec.ok) Gated.Done (Gated.Complete Spec.ok) :=
  gated_mustNot _
theorem spec_must : DoesWhenAllowed (gatedStep Spec.ok) () Gated.Done (Gated.Complete Spec.ok) :=
  gated_must _
theorem spec_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Spec.ok) :=
  gated_doNothingFails _ ⟨true, true, true, false, false, true⟩ rfl
theorem no_identity_spec_fails (s : Spec) (h : s.identity = false) : s.ok = false := by simp [Spec.ok, h]
theorem reactive_packaging_fails : Spec.ok ⟨true, true, true, true, false, true⟩ = false := rfl

/-! ## Suppliers and receiving -/

/-- A supplier from which a material may be bought. -/
structure Supplier where
  qualified        : Bool   -- the firm assessed it and approved it
  qualityAgreement : Bool   -- written agreement: specifications, change notice, complaints
  onApprovedList   : Bool
  deriving Repr, DecidableEq

def Supplier.ok (s : Supplier) : Bool := s.qualified && s.qualityAgreement && s.onApprovedList

theorem supplier_mustNot : NeverWithout (gatedStep Supplier.ok) Gated.Done (Gated.Complete Supplier.ok) :=
  gated_mustNot _
theorem supplier_must : DoesWhenAllowed (gatedStep Supplier.ok) () Gated.Done (Gated.Complete Supplier.ok) :=
  gated_must _
theorem supplier_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Supplier.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- The receiving check of each lot in each shipment. -/
structure Receipt where
  containersExamined : Bool   -- damage, broken seals, contamination
  labelMatchesOrder  : Bool   -- name, supplier, and supplier lot match the order
  receiptCode        : Bool   -- the lot gets its own code, used from here on
  quarantined        : Bool   -- placed in quarantine at once
  recorded           : Bool   -- receipt record written
  deriving Repr, DecidableEq

def Receipt.ok (r : Receipt) : Bool :=
  r.containersExamined && r.labelMatchesOrder && r.receiptCode && r.quarantined && r.recorded

theorem receipt_mustNot : NeverWithout (gatedStep Receipt.ok) Gated.Done (Gated.Complete Receipt.ok) :=
  gated_mustNot _
theorem receipt_must : DoesWhenAllowed (gatedStep Receipt.ok) () Gated.Done (Gated.Complete Receipt.ok) :=
  gated_must _
theorem receipt_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Receipt.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-! ## Release of a lot from quarantine -/

/-- A supplier's certificate of analysis and what stands behind it (one of the two routes, D9). -/
structure Certificate where
  supplierQualified   : Bool   -- the supplier's results were first confirmed by the firm's own tests
  resultsShown        : Bool   -- the certificate gives methods, limits, and actual results for this lot
  periodicallyConfirmed : Bool -- the firm confirms the supplier's results again at its set interval
  deriving Repr, DecidableEq

def Certificate.reliable (c : Certificate) : Bool :=
  c.supplierQualified && c.resultsShown && c.periodicallyConfirmed

/-- One lot of raw material or packaging material waiting in quarantine. -/
structure Lot where
  sampled            : Bool
  identityResults    : List TestResult   -- every identity result, kept (D3)
  otherResults       : List TestResult   -- every result for the other specifications (D3)
  lab                : Lab               -- who tested (D7)
  certificate        : Option Certificate
  openInvestigations : Nat               -- OOS, deviation, complaint or other investigations open (D1)
  releasedBy         : Option Role
  releaserHandledIt  : Bool              -- the releaser received, sampled or tested this lot (D8)
  deriving Repr, DecidableEq

def Lot.certified (l : Lot) : Bool :=
  match l.certificate with
  | some c => c.reliable
  | none   => false

/-- Identity: at least one identity test on every lot, by the firm or a counted lab. A certificate
never replaces it. -/
def Lot.identityShown (l : Lot) : Bool := resultsMeetSpec l.identityResults && l.lab.counts
/-- The other specifications: the firm's own tests or a reliable certificate (both routes, D9). -/
def Lot.otherShown (l : Lot) : Bool := (resultsMeetSpec l.otherResults && l.lab.counts) || l.certified

def Lot.ok (l : Lot) : Bool :=
  l.sampled && l.identityShown && l.otherShown && decide (l.openInvestigations = 0) &&
  decide (l.releasedBy = some .qualityControlUnit) && !l.releaserHandledIt

/-- Must not: a lot never leaves quarantine for use unless every condition holds. -/
theorem release_mustNot : NeverWithout (gatedStep Lot.ok) Gated.Done (Gated.Complete Lot.ok) :=
  gated_mustNot _
theorem release_must : DoesWhenAllowed (gatedStep Lot.ok) () Gated.Done (Gated.Complete Lot.ok) :=
  gated_must _
theorem release_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Lot.ok) :=
  gated_doNothingFails _
    ⟨true, [⟨true, none, false⟩], [⟨true, none, false⟩], ⟨true, true, true, true⟩, none, 0,
      some .qualityControlUnit, false⟩ (by decide)

/-- D1: any open investigation holds the lot. -/
theorem open_investigation_holds (l : Lot) (h : l.openInvestigations ≠ 0) : l.ok = false := by
  simp [Lot.ok, h]
/-- A certificate never replaces the identity test. -/
theorem certificate_is_not_identity (l : Lot) (h : l.identityShown = false) : l.ok = false := by
  simp [Lot.ok, h]
/-- D8: nobody releases a lot they received, sampled or tested. -/
theorem no_self_release (l : Lot) (h : l.releaserHandledIt = true) : l.ok = false := by
  simp [Lot.ok, h]
/-- Only the quality function releases. -/
theorem only_quality_releases (l : Lot) (h : l.releasedBy = some .production) : l.ok = false := by
  simp [Lot.ok, h]
/-- D3: a failed identity result followed by a passing retest does not release the lot. -/
theorem retest_does_not_clear :
    Lot.ok ⟨true, [⟨false, none, false⟩, ⟨true, none, false⟩], [⟨true, none, false⟩],
      ⟨true, true, true, true⟩, none, 0, some .qualityControlUnit, false⟩ = false := by decide
/-- D7: an outside lab with no quality agreement does not count. -/
theorem unagreed_lab_fails :
    Lot.ok ⟨true, [⟨true, none, false⟩], [⟨true, none, false⟩], ⟨false, true, false, true⟩, none, 0,
      some .qualityControlUnit, false⟩ = false := by decide
/-- D9: the certificate route works for the other specifications when it is reliable. -/
theorem certificate_route_works :
    Lot.ok ⟨true, [⟨true, none, false⟩], [], ⟨true, true, true, true⟩, some ⟨true, true, true⟩, 0,
      some .qualityControlUnit, false⟩ = true := by decide

/-- Packaging and labels: always a look AND the supplier's papers; neither alone. -/
structure PackagingCheck where
  examined       : Bool
  papersReviewed : Bool
  specsMet       : Bool
  deriving Repr, DecidableEq

def PackagingCheck.ok (p : PackagingCheck) : Bool := p.examined && p.papersReviewed && p.specsMet

theorem packaging_mustNot :
    NeverWithout (gatedStep PackagingCheck.ok) Gated.Done (Gated.Complete PackagingCheck.ok) := gated_mustNot _
theorem packaging_must :
    DoesWhenAllowed (gatedStep PackagingCheck.ok) () Gated.Done (Gated.Complete PackagingCheck.ok) := gated_must _
theorem packaging_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PackagingCheck.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl
theorem papers_alone_fail (p s : Bool) : PackagingCheck.ok ⟨false, p, s⟩ = false := rfl
theorem look_alone_fails (e s : Bool) : PackagingCheck.ok ⟨e, false, s⟩ = false := by
  simp [PackagingCheck.ok]

/-! ## Storage, status and rotation -/

/-- How one container is stored. -/
structure Stored where
  offFloor          : Bool
  spacedForCleaning : Bool
  protected_        : Bool   -- closed and protected from contamination and harmful conditions
  statusShown       : Bool   -- quarantined, approved, or rejected is shown on the container or system
  codeShown         : Bool   -- the lot's receipt code is on the container
  deriving Repr, DecidableEq

def Stored.ok (s : Stored) : Bool :=
  s.offFloor && s.spacedForCleaning && s.protected_ && s.statusShown && s.codeShown

theorem storage_mustNot : NeverWithout (gatedStep Stored.ok) Gated.Done (Gated.Complete Stored.ok) :=
  gated_mustNot _
theorem storage_must : DoesWhenAllowed (gatedStep Stored.ok) () Gated.Done (Gated.Complete Stored.ok) :=
  gated_must _
theorem storage_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Stored.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl
theorem unmarked_status_fails (a b c d : Bool) : Stored.ok ⟨a, b, c, false, d⟩ = false := by
  simp [Stored.ok]

/-- The lot picked for use, among the approved lots (D10: oldest by receipt date). `receipts` are the
receipt days of every approved lot of the same material; `picked` is the receipt day of the one used. -/
structure Pick where
  picked    : Nat
  receipts  : List Nat
  temporaryDeviationDocumented : Bool   -- the one allowance: a temporary, documented, approved exception
  deriving Repr, DecidableEq

def Pick.oldest (p : Pick) : Bool := p.receipts.all (fun d => decide (p.picked ≤ d))
def Pick.ok (p : Pick) : Bool := p.oldest || p.temporaryDeviationDocumented

theorem rotation_mustNot : NeverWithout (gatedStep Pick.ok) Gated.Done (Gated.Complete Pick.ok) :=
  gated_mustNot _
theorem rotation_must : DoesWhenAllowed (gatedStep Pick.ok) () Gated.Done (Gated.Complete Pick.ok) :=
  gated_must _
theorem rotation_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Pick.ok) :=
  gated_doNothingFails _ ⟨1, [1, 5], false⟩ (by decide)
/-- Using a newer lot while an older approved one waits, with no documented exception, fails. -/
theorem newer_lot_first_fails : Pick.ok ⟨5, [1, 5], false⟩ = false := by decide

/-- A lot stored past its retest date, or exposed to air, heat or other conditions that could harm it,
is retested and approved again before use. The retest date is the firm's choice. -/
structure Aged where
  retestDueDay    : Nat
  today           : Nat
  exposed         : Bool
  retestedApproved : Bool   -- retested, with results meeting the specification, and approved again
  deriving Repr, DecidableEq

def Aged.needsRetest (a : Aged) : Bool := decide (a.retestDueDay < a.today) || a.exposed
def Aged.ok (a : Aged) : Bool := !a.needsRetest || a.retestedApproved

theorem retest_mustNot : NeverWithout (gatedStep Aged.ok) Gated.Done (Gated.Complete Aged.ok) :=
  gated_mustNot _
theorem retest_must : DoesWhenAllowed (gatedStep Aged.ok) () Gated.Done (Gated.Complete Aged.ok) :=
  gated_must _
theorem retest_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Aged.ok) :=
  gated_doNothingFails _ ⟨10, 5, false, false⟩ (by decide)
/-- For ANY retest date the firm sets, a lot one day past it is not used without a retest. -/
theorem past_retest_date_blocks (d : Nat) (x : Bool) : Aged.ok ⟨d, d + 1, x, false⟩ = false := by
  have h : d < d + 1 := by omega
  simp [Aged.ok, Aged.needsRetest, h]

/-! ## Rejected material and records -/

/-- A rejected lot. -/
structure Rejected where
  markedRejected    : Bool   -- identified as rejected on every container
  segregated        : Bool   -- held under a quarantine system that prevents its use
  dispositionRecord : Bool   -- what happened to it (returned, destroyed) is recorded
  deriving Repr, DecidableEq

def Rejected.ok (r : Rejected) : Bool := r.markedRejected && r.segregated && r.dispositionRecord

theorem rejected_mustNot : NeverWithout (gatedStep Rejected.ok) Gated.Done (Gated.Complete Rejected.ok) :=
  gated_mustNot _
theorem rejected_must : DoesWhenAllowed (gatedStep Rejected.ok) () Gated.Done (Gated.Complete Rejected.ok) :=
  gated_must _
theorem rejected_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Rejected.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- The record of one lot. -/
structure LotRecord where
  materialName  : Bool
  supplier      : Bool
  supplierLot   : Bool
  receiptCode   : Bool
  receiptDate   : Bool
  quantity      : Bool
  results       : Bool   -- every test or examination result, and the conclusion
  disposition   : Bool   -- released, rejected, or returned, by whom and when
  deriving Repr, DecidableEq

def LotRecord.ok (r : LotRecord) : Bool :=
  r.materialName && r.supplier && r.supplierLot && r.receiptCode && r.receiptDate && r.quantity &&
  r.results && r.disposition

theorem record_mustNot : NeverWithout (gatedStep LotRecord.ok) Gated.Done (Gated.Complete LotRecord.ok) :=
  gated_mustNot _
theorem record_must : DoesWhenAllowed (gatedStep LotRecord.ok) () Gated.Done (Gated.Complete LotRecord.ok) :=
  gated_must _
theorem record_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LotRecord.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true, true⟩ rfl

/-! ## Labels and printed packaging -/

/-- How labels and printed packaging are held. -/
structure PrintedStock where
  separatePerItem : Bool   -- each label or printed item stored apart from the others
  identified      : Bool   -- each place carries a suitable identification
  accessLimited   : Bool   -- only authorized people can take them
  obsoleteDestroyed : Bool -- obsolete or outdated printed material is destroyed
  deriving Repr, DecidableEq

def PrintedStock.ok (p : PrintedStock) : Bool :=
  p.separatePerItem && p.identified && p.accessLimited && p.obsoleteDestroyed

theorem printed_mustNot :
    NeverWithout (gatedStep PrintedStock.ok) Gated.Done (Gated.Complete PrintedStock.ok) := gated_mustNot _
theorem printed_must :
    DoesWhenAllowed (gatedStep PrintedStock.ok) () Gated.Done (Gated.Complete PrintedStock.ok) := gated_must _
theorem printed_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PrintedStock.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

end GmpRules.Cosmetics.Materials
