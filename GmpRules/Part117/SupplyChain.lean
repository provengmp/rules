import GmpRules.Core
import GmpRules.Part117.SubpartC

/-!
# 21 CFR 117.405 to 117.425: the supply-chain program (Part 117, Subpart G)

A receiving facility that relies on its supplier to control a hazard in a raw material or other
ingredient (a "supply-chain-applied control") runs a written supply-chain program. Proved here as
checklist gates (`Gated` in `Core.lean`):

* **117.405** the program exists, is written and implemented, and covers every such ingredient; a
  control applied by someone other than the supplier is verified or its verification reviewed.
* **117.410** the program's five parts; the factors weighed in approving suppliers and choosing
  verification; prompt, documented action when a supplier is found not controlling a hazard.
* **117.415** who may do what: the receiving facility approves suppliers; a supplier never verifies
  itself (a third-party qualified auditor's audit is the exception).
* **117.420** materials are received only from approved suppliers (or, temporarily, from unapproved
  ones whose material is verified before use), under written, followed, documented procedures.
-/

namespace GmpRules.Part117.SupplyChain
open GmpRules
open GmpRules.Part117.SubpartC (Part Part.ok)

/-! ## 117.405(a)-(b): a written, implemented program -/

/-- 117.405(a)(3): food supplied for research or evaluation is outside Subpart G only when all four
conditions hold. -/
structure ResearchUse where
  notForPublic       : Bool  -- (i) not intended for retail sale, not sold or distributed to the public
  labeled            : Bool  -- (ii) labeled "Food for research or evaluation use"
  smallQuantityOnly  : Bool  -- (iii) a small quantity, used only for that purpose, unused quantity properly disposed of
  documentsWithFood  : Bool  -- (iv) documents with the food say it is for research or evaluation and cannot be sold
  deriving Repr, DecidableEq

def ResearchUse.ok (r : ResearchUse) : Bool :=
  r.notForPublic && r.labeled && r.smallQuantityOnly && r.documentsWithFood

/-- An ingredient about to be used. The importer exception of 117.405(a)(2) does not lift the
program itself; it lifts only supplier verification, so it is one of the verification routes of
117.430 (`SupplierVerification.Route.importerFsvp`). -/
structure ProgramCover where
  supplyChainHazard : Bool  -- the facility identified a hazard in it requiring a supply-chain-applied control
  written           : Bool  -- the supply-chain program is written
  implemented       : Bool  -- and carried out
  coversIngredient  : Bool  -- and covers this ingredient
  research          : ResearchUse  -- or it is research or evaluation food meeting all of 117.405(a)(3)
  deriving Repr, DecidableEq

def ProgramCover.ok (p : ProgramCover) : Bool :=
  !p.supplyChainHazard || (p.written && p.implemented && p.coversIngredient) || p.research.ok

theorem r117_405_a_mustNot :
    NeverWithout (gatedStep ProgramCover.ok) Gated.Done (Gated.Complete ProgramCover.ok) :=
  gated_mustNot ProgramCover.ok

theorem r117_405_a_must :
    DoesWhenAllowed (gatedStep ProgramCover.ok) () Gated.Done (Gated.Complete ProgramCover.ok) :=
  gated_must ProgramCover.ok

theorem r117_405_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ProgramCover.ok) :=
  gated_doNothingFails ProgramCover.ok ⟨true, true, true, true, ⟨false, false, false, false⟩⟩ rfl

/-- A program that is carried out but not written does not cover anything. -/
theorem unwritten_program_fails (i c : Bool) :
    ProgramCover.ok ⟨true, false, i, c, ⟨false, false, false, false⟩⟩ = false := by
  cases i <;> cases c <;> rfl

/-- A research or evaluation sample that meets all four conditions of 117.405(a)(3) may be used
with no supply-chain program. -/
theorem research_sample_exempt :
    ProgramCover.ok ⟨true, false, false, false, ⟨true, true, true, true⟩⟩ = true := rfl

/-- A "research" sample missing its label is not exempt. -/
theorem unlabeled_research_sample_fails :
    ProgramCover.ok ⟨true, false, false, false, ⟨true, false, true, true⟩⟩ = false := rfl

/-! ## 117.405(c): a control applied by someone other than the supplier -/

structure NonSupplierControl where
  byNonSupplier    : Bool  -- the control is applied by an entity other than the supplier
  verifiedItself   : Bool  -- (c)(1) the receiving facility verified the control
  obtainedDocs     : Bool  -- (c)(2) obtained documentation of another entity's verification
  reviewedAssessed : Bool  -- reviewed and assessed that documentation
  documented       : Bool  -- documented the verification, or the review and assessment
  deriving Repr, DecidableEq

def NonSupplierControl.ok (n : NonSupplierControl) : Bool :=
  !n.byNonSupplier ||
    ((n.verifiedItself || (n.obtainedDocs && n.reviewedAssessed)) && n.documented)

theorem r117_405_c_mustNot :
    NeverWithout (gatedStep NonSupplierControl.ok) Gated.Done (Gated.Complete NonSupplierControl.ok) :=
  gated_mustNot NonSupplierControl.ok

theorem r117_405_c_must :
    DoesWhenAllowed (gatedStep NonSupplierControl.ok) () Gated.Done
      (Gated.Complete NonSupplierControl.ok) :=
  gated_must NonSupplierControl.ok

theorem r117_405_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete NonSupplierControl.ok) :=
  gated_doNothingFails NonSupplierControl.ok ⟨true, true, false, false, true⟩ rfl

/-! ## 117.410(a): the five parts of the program -/

structure ProgramParts where
  approvedSuppliers   : Bool  -- (1) 117.420
  determineActivities : Bool  -- (2) 117.425, including frequency
  conductActivities   : Bool  -- (3) 117.430 and 117.435
  documentActivities  : Bool  -- (4) 117.475
  nonSupplierControls : Part  -- (5) when applicable
  deriving Repr, DecidableEq

def ProgramParts.ok (p : ProgramParts) : Bool :=
  p.approvedSuppliers && p.determineActivities && p.conductActivities && p.documentActivities &&
  p.nonSupplierControls.ok

theorem r117_410_a_mustNot :
    NeverWithout (gatedStep ProgramParts.ok) Gated.Done (Gated.Complete ProgramParts.ok) :=
  gated_mustNot ProgramParts.ok

theorem r117_410_a_must :
    DoesWhenAllowed (gatedStep ProgramParts.ok) () Gated.Done (Gated.Complete ProgramParts.ok) :=
  gated_must ProgramParts.ok

theorem r117_410_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ProgramParts.ok) :=
  gated_doNothingFails ProgramParts.ok ⟨true, true, true, true, .notRequired true⟩ rfl

/-! ## 117.410(d) and 117.425: what is weighed in approving suppliers and choosing verification -/

/-- The record of a supplier approval, or of a choice of verification activities and frequency. -/
structure Considered where
  hazardAnalysis      : Bool  -- (i) the hazard analysis, including the nature of the hazard controlled before receipt
  entitiesApplying    : Bool  -- (ii) who will apply the controls
  limitedSupplier     : Bool  -- (d)(2): a qualified facility, a non-covered produce farm, or a small shell egg producer
  complianceHistory   : Bool  -- (iii)(B) FDA compliance information, warning letters, import alerts
  procedures          : Bool  -- (iii)(A) the supplier's food safety procedures, processes, and practices
  safetyHistory       : Bool  -- (iii)(C) test results, audit results, responsiveness
  otherFactors        : Bool  -- (iv) other factors such as storage and transportation, or a record that none apply
  deriving Repr, DecidableEq

def Considered.ok (c : Considered) : Bool :=
  c.hazardAnalysis && c.entitiesApplying && c.complianceHistory &&
  (c.limitedSupplier || (c.procedures && c.safetyHistory)) && c.otherFactors

theorem r117_410_d_mustNot :
    NeverWithout (gatedStep Considered.ok) Gated.Done (Gated.Complete Considered.ok) :=
  gated_mustNot Considered.ok

theorem r117_410_d_must :
    DoesWhenAllowed (gatedStep Considered.ok) () Gated.Done (Gated.Complete Considered.ok) :=
  gated_must Considered.ok

theorem r117_410_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Considered.ok) :=
  gated_doNothingFails Considered.ok ⟨true, true, false, true, true, true, true⟩ rfl

/-- Even for a qualified facility, a farm, or a small egg producer, compliance history is never
skipped. -/
theorem compliance_history_always (p s : Bool) :
    Considered.ok ⟨true, true, true, false, p, s, true⟩ = false := by
  cases p <;> cases s <;> rfl

/-! ## 117.410(e): a supplier found not controlling a hazard -/

/-- Material from a supplier, about to be used, after a finding (by audit, testing, document review,
complaints, or otherwise) that the supplier is not controlling a hazard requiring a supply-chain-
applied control. -/
structure SupplierFailure where
  found         : Bool
  promptAction  : Bool  -- prompt action under 117.150 so the food is not adulterated or misbranded
  documented    : Bool
  deriving Repr, DecidableEq

def SupplierFailure.ok (s : SupplierFailure) : Bool := !s.found || (s.promptAction && s.documented)

theorem r117_410_e_mustNot :
    NeverWithout (gatedStep SupplierFailure.ok) Gated.Done (Gated.Complete SupplierFailure.ok) :=
  gated_mustNot SupplierFailure.ok

theorem r117_410_e_must :
    DoesWhenAllowed (gatedStep SupplierFailure.ok) () Gated.Done (Gated.Complete SupplierFailure.ok) :=
  gated_must SupplierFailure.ok

theorem r117_410_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SupplierFailure.ok) :=
  gated_doNothingFails SupplierFailure.ok ⟨true, true, true⟩ rfl

/-! ## 117.415: who may verify -/

/-- Who carried out a supplier verification activity. -/
inductive Verifier where
  | receivingFacility
  /-- (a)(3): another entity, with the receiving facility's documented review and assessment -/
  | otherEntity (reviewedAndDocumented : Bool)
  /-- (a)(4): the supplier's own lot sampling and testing, with the receiving facility's documented review -/
  | supplierLotTesting (reviewedAndDocumented : Bool)
  /-- (c): an audit provided by the supplier but done by a third-party qualified auditor, with the
  conditions of 117.430(f) (no financial conflict influencing the result, payment not tied to the
  result) and 117.435 (scope of an onsite audit), and with the receiving facility's documented review
  and assessment of the audit (117.475(c)(18)(iv)(B)) -/
  | thirdPartyAuditViaSupplier (qualifiedAuditor : Bool) (noConflict430f : Bool) (scope435 : Bool)
      (reviewedAndDocumented : Bool)
  /-- (b): the supplier deciding, auditing, reviewing, or otherwise verifying itself -/
  | supplierSelf
  deriving Repr, DecidableEq

def Verifier.ok : Verifier → Bool
  | .receivingFacility => true
  | .otherEntity r => r
  | .supplierLotTesting r => r
  | .thirdPartyAuditViaSupplier q nc s r => q && nc && s && r
  | .supplierSelf => false

theorem r117_415_mustNot :
    NeverWithout (gatedStep Verifier.ok) Gated.Done (Gated.Complete Verifier.ok) :=
  gated_mustNot Verifier.ok

theorem r117_415_must :
    DoesWhenAllowed (gatedStep Verifier.ok) () Gated.Done (Gated.Complete Verifier.ok) :=
  gated_must Verifier.ok

theorem r117_415_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Verifier.ok) :=
  gated_doNothingFails Verifier.ok .receivingFacility rfl

/-- A supplier's audit of itself never counts. -/
theorem supplier_self_audit_never_counts : Verifier.ok .supplierSelf = false := rfl

/-- A third-party audit report handed over by the supplier, which the receiving facility never
reviewed and assessed on record, does not count, however good the auditor. -/
theorem unreviewed_third_party_audit_fails (q nc s : Bool) :
    Verifier.ok (.thirdPartyAuditViaSupplier q nc s false) = false := by
  cases q <;> cases nc <;> cases s <;> rfl

/-- A third-party audit influenced by a financial conflict, or paid by result, does not count. -/
theorem conflicted_third_party_audit_fails (q s r : Bool) :
    Verifier.ok (.thirdPartyAuditViaSupplier q false s r) = false := by
  cases q <;> cases s <;> cases r <;> rfl

/-! ## 117.415(a)(1) and 117.420(a): approval before receipt -/

/-- A shipment of raw material or other ingredient, about to be received. The temporary route of
117.420(b)(2) is the regulation's own (ProvenGMP baseline). -/
structure Receipt where
  approvedByReceivingFacility : Bool  -- approved by the receiving facility itself (117.415(a)(1))
  approvalPer410d             : Bool  -- approved after weighing the 117.410(d) factors
  approvalDocumented          : Bool
  approvedBeforeReceipt       : Bool
  temporaryUnapproved         : Bool  -- received temporarily from an unapproved supplier, where necessary and appropriate
  verifiedBeforeUse           : Bool  -- and its material is adequately verified before it is accepted for use
  deriving Repr, DecidableEq

def Receipt.ok (r : Receipt) : Bool :=
  (r.approvedByReceivingFacility && r.approvalPer410d && r.approvalDocumented && r.approvedBeforeReceipt) ||
  (r.temporaryUnapproved && r.verifiedBeforeUse)

theorem r117_420_a_mustNot :
    NeverWithout (gatedStep Receipt.ok) Gated.Done (Gated.Complete Receipt.ok) :=
  gated_mustNot Receipt.ok

theorem r117_420_a_must :
    DoesWhenAllowed (gatedStep Receipt.ok) () Gated.Done (Gated.Complete Receipt.ok) :=
  gated_must Receipt.ok

theorem r117_420_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Receipt.ok) :=
  gated_doNothingFails Receipt.ok ⟨true, true, true, true, false, false⟩ rfl

/-- A supplier approved by a broker, not the receiving facility, is not approved. -/
example : Receipt.ok ⟨false, true, true, true, false, false⟩ = false := by decide

/-- Approval written up after the truck arrived does not count. -/
example : Receipt.ok ⟨true, true, true, false, false, false⟩ = false := by decide

/-! ## 117.420(b): receiving procedures -/

/-- A shipment about to be accepted under the written receiving procedures. Following the
ProvenGMP baseline, "followed" means carried out as written: a deviation from the procedure means it was
not followed, and the departure goes to the separate deviation and corrective-action process
(117.150) instead of counting as a followed receipt. -/
structure ReceivingProcedure where
  written       : Bool
  followed      : Bool  -- carried out as written
  deviation     : Bool  -- any departure from the procedure was recorded for this receipt
  useDocumented : Bool
  deriving Repr, DecidableEq

def ReceivingProcedure.ok (r : ReceivingProcedure) : Bool :=
  r.written && r.followed && !r.deviation && r.useDocumented

/-- D6: a receipt with a deviation is never a followed receipt, whatever else is in order. -/
theorem receiving_deviation_is_not_followed (w f u : Bool) :
    ReceivingProcedure.ok ⟨w, f, true, u⟩ = false := by
  cases w <;> cases f <;> cases u <;> rfl

theorem r117_420_b_mustNot :
    NeverWithout (gatedStep ReceivingProcedure.ok) Gated.Done (Gated.Complete ReceivingProcedure.ok) :=
  gated_mustNot ReceivingProcedure.ok

theorem r117_420_b_must :
    DoesWhenAllowed (gatedStep ReceivingProcedure.ok) () Gated.Done
      (Gated.Complete ReceivingProcedure.ok) :=
  gated_must ReceivingProcedure.ok

theorem r117_420_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReceivingProcedure.ok) :=
  gated_doNothingFails ReceivingProcedure.ok ⟨true, true, false, true⟩ rfl

end GmpRules.Part117.SupplyChain
