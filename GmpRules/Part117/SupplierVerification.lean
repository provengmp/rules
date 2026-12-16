import GmpRules.Core
import GmpRules.Part117.SubpartC

/-!
# 21 CFR 117.430, 117.435 and 117.475: conducting supplier verification, onsite audits, and records

* **117.430** before first use and periodically after, each supplier is verified by the route that
  fits it: the usual activities; an onsite audit before use and at least every 12 months for a
  hazard that can cause serious harm or death (unless a written determination says otherwise); or
  written assurances for a qualified facility, a non-covered produce farm, or a small shell egg
  producer. Verification is free of financial conflicts.
* **117.435** what an onsite audit covers, and when an inspection may stand in for it.
* **117.475** the records of the program, and the contents of audit, testing, and record-review
  documentation.

Each hard rule is a checklist gate (`Gated` in `Core.lean`).
-/

namespace GmpRules.Part117.SupplierVerification
open GmpRules
open GmpRules.Part117.SubpartC (Part Part.ok)

/-! ## 117.430(a)-(e): verifying each supplier -/

/-- The verification route for one supplier and ingredient. All routes are the regulation's own
(ProvenGMP baseline). Ages are in months. -/
inductive Route where
  /-- (a): one or more 117.410(b) activities before first use, and periodically after. -/
  | standard (beforeFirstUse : Bool) (periodicCurrent : Bool)
  /-- (b): a supplier-controlled hazard with a reasonable probability of serious adverse health
  consequences or death: an onsite audit before first use and at least annually, unless a written
  determination says other activities or less frequent audits give adequate assurance, and those are current. -/
  | serious (auditBeforeUse : Bool) (monthsSinceAudit : Nat) (writtenDetermination : Bool)
      (alternativeCurrent : Bool)
  /-- (c), (d), (e): a qualified facility, a non-covered produce farm, or a small shell egg producer:
  the status assurance before first approval and renewed each year by December 31, and the
  compliance assurance at most 24 months old with the content the paragraph requires. -/
  | smallSupplier (statusAssuranceCurrent : Bool) (complianceAssuranceMonths : Nat)
      (assuranceContentOk : Bool)
  /-- 117.405(a)(2): the receiving facility is an importer that complies with the foreign supplier
  verification program (Part 1, Subpart L) and has documentation of its 1.506(e) verification
  activities for this ingredient; it need not repeat supplier verification. -/
  | importerFsvp (fsvpCompliant : Bool) (verification1506eDocumented : Bool)
  deriving Repr, DecidableEq

def Route.ok : Route → Bool
  | .standard b p => b && p
  | .serious a m w alt => (a && decide (m ≤ 12)) || (w && alt)
  | .smallSupplier s m c => s && decide (m ≤ 24) && c
  | .importerFsvp c d => c && d

/-- An importer that complies with its foreign supplier verification program and has documented
its 1.506(e) verification may use the ingredient without repeating supplier verification. -/
theorem importer_fsvp_route_counts : Route.ok (.importerFsvp true true) = true := rfl

/-- Without the 1.506(e) documentation, the importer route is closed. -/
theorem importer_without_1506e_fails (c : Bool) : Route.ok (.importerFsvp c false) = false := by
  cases c <;> rfl

theorem r117_430_mustNot :
    NeverWithout (gatedStep Route.ok) Gated.Done (Gated.Complete Route.ok) :=
  gated_mustNot Route.ok

theorem r117_430_must :
    DoesWhenAllowed (gatedStep Route.ok) () Gated.Done (Gated.Complete Route.ok) :=
  gated_must Route.ok

theorem r117_430_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Route.ok) :=
  gated_doNothingFails Route.ok (.standard true true) rfl

/-- A serious hazard whose last onsite audit is more than 12 months old, with no written
determination, blocks use of the material. -/
theorem serious_hazard_needs_yearly_audit (m : Nat) (h : 12 < m) (alt : Bool) :
    Route.ok (.serious true m false alt) = false := by
  have : decide (m ≤ 12) = false := by simp; omega
  simp [Route.ok, this]

/-- A qualified facility's compliance assurance older than 2 years no longer covers it. -/
theorem stale_compliance_assurance (m : Nat) (h : 24 < m) :
    Route.ok (.smallSupplier true m true) = false := by
  have : decide (m ≤ 24) = false := by simp; omega
  simp [Route.ok, this]

/-! ## 117.430(f): no financial conflicts -/

structure Independence where
  noInfluencingConflict  : Bool  -- no financial conflict of interest influences the results
  paymentNotResultBased  : Bool  -- payment is not related to the results
  deriving Repr, DecidableEq

def Independence.ok (i : Independence) : Bool := i.noInfluencingConflict && i.paymentNotResultBased

theorem r117_430_f_mustNot :
    NeverWithout (gatedStep Independence.ok) Gated.Done (Gated.Complete Independence.ok) :=
  gated_mustNot Independence.ok

theorem r117_430_f_must :
    DoesWhenAllowed (gatedStep Independence.ok) () Gated.Done (Gated.Complete Independence.ok) :=
  gated_must Independence.ok

theorem r117_430_f_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Independence.ok) :=
  gated_doNothingFails Independence.ok ⟨true, true⟩ rfl

/-- An auditor paid a bonus for a clean report does not give a verification. -/
example : Independence.ok ⟨true, false⟩ = false := by decide

/-! ## 117.435: the onsite audit -/

/-- 117.435(a)-(b): who audits and what the audit covers. -/
structure AuditScope where
  byQualifiedAuditor      : Bool
  subjectToFdaRegs        : Bool  -- the ingredient at the supplier is subject to FDA food safety regulations
  regsConsidered          : Bool
  planAndImplementation   : Bool  -- the supplier's written plan (HACCP or food safety plan), if any, and its implementation, for the hazard
  deriving Repr, DecidableEq

def AuditScope.ok (a : AuditScope) : Bool :=
  a.byQualifiedAuditor && (!a.subjectToFdaRegs || (a.regsConsidered && a.planAndImplementation))

theorem r117_435_mustNot :
    NeverWithout (gatedStep AuditScope.ok) Gated.Done (Gated.Complete AuditScope.ok) :=
  gated_mustNot AuditScope.ok

theorem r117_435_must :
    DoesWhenAllowed (gatedStep AuditScope.ok) () Gated.Done (Gated.Complete AuditScope.ok) :=
  gated_must AuditScope.ok

theorem r117_435_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AuditScope.ok) :=
  gated_doNothingFails AuditScope.ok ⟨true, true, true, true⟩ rfl

/-- 117.435(c): an inspection standing in for an onsite audit. -/
structure Substitute where
  writtenResults   : Bool  -- written results of an appropriate inspection
  rightAuthority   : Bool  -- FDA, another Federal agency, a State, local, tribal, or territorial agency, or (foreign) a recognized authority
  withinOneYear    : Bool  -- within 1 year of when the audit would have been due
  foreign          : Bool
  foreignScopeOk   : Bool  -- the food is within the recognition or equivalence, and the supplier is in and overseen by that country
  deriving Repr, DecidableEq

def Substitute.ok (s : Substitute) : Bool :=
  s.writtenResults && s.rightAuthority && s.withinOneYear && (!s.foreign || s.foreignScopeOk)

theorem r117_435_c_mustNot :
    NeverWithout (gatedStep Substitute.ok) Gated.Done (Gated.Complete Substitute.ok) :=
  gated_mustNot Substitute.ok

theorem r117_435_c_must :
    DoesWhenAllowed (gatedStep Substitute.ok) () Gated.Done (Gated.Complete Substitute.ok) :=
  gated_must Substitute.ok

theorem r117_435_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Substitute.ok) :=
  gated_doNothingFails Substitute.ok ⟨true, true, true, false, false⟩ rfl

/-! ## 117.475(c): the supply-chain records -/

/-- The supply-chain records. Four kinds apply to every program and are plain yes or no: the
written program (117.405(b)), supplier approvals (117.415(a)(1) and 117.420(a)), the written
receiving procedures and the documentation of their use (117.420(b)(1) and (b)(3)). The others are
kept, or recorded as not applicable with a written reason. -/
structure ScRecords where
  program              : Bool  -- (1) always
  fsvp                 : Part  -- (2) importer
  approvals            : Bool  -- (3) always
  receivingProcedures  : Bool  -- (4) always
  receivingUse         : Bool  -- (5) always
  determinations       : Part  -- (6)
  audits               : Part  -- (7)
  testing              : Part  -- (8)
  recordReviews        : Part  -- (9)
  otherActivities      : Part  -- (10)
  seriousAlternative   : Part  -- (11)
  smallSupplierAssurances : Part  -- (12)-(14)
  inspectionSubstitutes : Part  -- (15)
  nonConformances      : Part  -- (16)
  nonSupplierControls  : Part  -- (17)
  reviewsOfOthers      : Part  -- (18)
  deriving Repr, DecidableEq

/-- A record kind that is actually kept (not merely excused). -/
def kept (p : Part) : Bool := decide (p = .included)

/-- At least one kind of verification record is kept: the importer's FSVP verification, an audit,
testing, a record review, another activity, small-supplier assurances, an inspection used in place
of an audit, verification of a non-supplier's control, or the review of another entity's or the
supplier's documentation. A program whose every verification record is "not applicable" verifies
nothing. -/
def ScRecords.verificationKept (r : ScRecords) : Bool :=
  kept r.fsvp || kept r.audits || kept r.testing || kept r.recordReviews || kept r.otherActivities ||
  kept r.smallSupplierAssurances || kept r.inspectionSubstitutes || kept r.nonSupplierControls ||
  kept r.reviewsOfOthers

def ScRecords.ok (r : ScRecords) : Bool :=
  r.program && r.fsvp.ok && r.approvals && r.receivingProcedures && r.receivingUse &&
  r.determinations.ok && r.audits.ok && r.testing.ok && r.recordReviews.ok && r.otherActivities.ok &&
  r.seriousAlternative.ok && r.smallSupplierAssurances.ok && r.inspectionSubstitutes.ok &&
  r.nonConformances.ok && r.nonSupplierControls.ok && r.reviewsOfOthers.ok && r.verificationKept

theorem r117_475_c_mustNot :
    NeverWithout (gatedStep ScRecords.ok) Gated.Done (Gated.Complete ScRecords.ok) :=
  gated_mustNot ScRecords.ok

theorem r117_475_c_must :
    DoesWhenAllowed (gatedStep ScRecords.ok) () Gated.Done (Gated.Complete ScRecords.ok) :=
  gated_must ScRecords.ok

theorem r117_475_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ScRecords.ok) :=
  gated_doNothingFails ScRecords.ok
    ⟨true, .included, true, true, true, .included, .included, .included, .included,
      .included, .included, .included, .included, .included, .included, .included⟩ rfl

/-- A program with only its written program on file, every other record kind marked "not
applicable" with a reason, never counts as documented: approvals, receiving procedures and their
use are always required. -/
theorem program_alone_not_documented (rs : Bool) :
    ScRecords.ok
      ⟨true, .notRequired rs, false, false, false, .notRequired rs, .notRequired rs, .notRequired rs,
        .notRequired rs, .notRequired rs, .notRequired rs, .notRequired rs, .notRequired rs,
        .notRequired rs, .notRequired rs, .notRequired rs⟩ = false := by
  simp [ScRecords.ok]

/-- Approvals and receiving records in hand, but no verification record of any kind kept: still
not documented. -/
theorem no_verification_record_not_documented :
    ScRecords.ok
      ⟨true, .notRequired true, true, true, true, .included, .notRequired true, .notRequired true,
        .notRequired true, .notRequired true, .notRequired true, .notRequired true, .notRequired true,
        .notRequired true, .notRequired true, .notRequired true⟩ = false := by
  decide

/-- 117.475(c)(7): onsite audit documentation. -/
structure AuditDoc where
  supplier : Bool
  procedures : Bool
  dates : Bool
  conclusions : Bool
  correctiveActions : Bool  -- for significant deficiencies found
  qualifiedAuditor : Bool
  deriving Repr, DecidableEq

def AuditDoc.ok (a : AuditDoc) : Bool :=
  a.supplier && a.procedures && a.dates && a.conclusions && a.correctiveActions && a.qualifiedAuditor

theorem r117_475_c7_mustNot :
    NeverWithout (gatedStep AuditDoc.ok) Gated.Done (Gated.Complete AuditDoc.ok) :=
  gated_mustNot AuditDoc.ok

theorem r117_475_c7_must :
    DoesWhenAllowed (gatedStep AuditDoc.ok) () Gated.Done (Gated.Complete AuditDoc.ok) :=
  gated_must AuditDoc.ok

theorem r117_475_c7_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AuditDoc.ok) :=
  gated_doNothingFails AuditDoc.ok ⟨true, true, true, true, true, true⟩ rfl

/-- 117.475(c)(8): sampling and testing documentation. -/
structure TestDoc where
  materialLotAndSamples : Bool
  testsAndMethods : Bool
  datesOfTestAndReport : Bool
  results : Bool
  correctiveActions : Bool  -- for hazards detected
  laboratory : Bool
  deriving Repr, DecidableEq

def TestDoc.ok (t : TestDoc) : Bool :=
  t.materialLotAndSamples && t.testsAndMethods && t.datesOfTestAndReport && t.results &&
  t.correctiveActions && t.laboratory

theorem r117_475_c8_mustNot :
    NeverWithout (gatedStep TestDoc.ok) Gated.Done (Gated.Complete TestDoc.ok) :=
  gated_mustNot TestDoc.ok

theorem r117_475_c8_must :
    DoesWhenAllowed (gatedStep TestDoc.ok) () Gated.Done (Gated.Complete TestDoc.ok) :=
  gated_must TestDoc.ok

theorem r117_475_c8_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete TestDoc.ok) :=
  gated_doNothingFails TestDoc.ok ⟨true, true, true, true, true, true⟩ rfl

/-- 117.475(c)(9): documentation of a review of the supplier's food safety records. -/
structure ReviewDoc where
  supplier : Bool
  dates : Bool
  natureOfRecords : Bool
  conclusions : Bool
  correctiveActions : Bool
  deriving Repr, DecidableEq

def ReviewDoc.ok (r : ReviewDoc) : Bool :=
  r.supplier && r.dates && r.natureOfRecords && r.conclusions && r.correctiveActions

theorem r117_475_c9_mustNot :
    NeverWithout (gatedStep ReviewDoc.ok) Gated.Done (Gated.Complete ReviewDoc.ok) :=
  gated_mustNot ReviewDoc.ok

theorem r117_475_c9_must :
    DoesWhenAllowed (gatedStep ReviewDoc.ok) () Gated.Done (Gated.Complete ReviewDoc.ok) :=
  gated_must ReviewDoc.ok

theorem r117_475_c9_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ReviewDoc.ok) :=
  gated_doNothingFails ReviewDoc.ok ⟨true, true, true, true, true⟩ rfl

end GmpRules.Part117.SupplierVerification
