import GmpRules.Core
import GmpRules.Vocab11

/-!
# 21 CFR 11.1: when Part 11 applies, and the inspection duty

Part 11 is not a product rule. It switches on when a record that some regulation requires (a
"predicate rule": Part 211, Part 111, Part 701 and so on) is kept in electronic form, or when an
electronic record is submitted to FDA under the Act or the Public Health Service Act. It does not
apply to a paper record that is merely faxed or e-mailed, or to records required ONLY by the parts
that 11.1(f) to (p) exclude (Part 117 food safety records among them). A record that an excluded
part requires but that another rule also requires stays in Part 11.

The one "shall" in 11.1 is (e): the computer systems, their controls and their documentation are
readily available to FDA inspection. That is modelled as a checklist gating the use of a system for
Part 11 records.
-/

namespace GmpRules.Part11.S11_1
open GmpRules

/-- A record, as far as Part 11's scope cares. -/
structure RecordUse where
  requiredByRegulation    : Bool  -- an FDA regulation requires it to be kept (a predicate rule)
  submittedUnderAct       : Bool  -- submitted to FDA under the FD&C Act or the PHS Act
  electronicForm          : Bool  -- created, modified, maintained, archived, retrieved or transmitted electronically
  paperOnlyTransmitted    : Bool  -- a paper record that was only sent by electronic means (fax, scan-and-send)
  onlyExcludedParts       : Bool  -- required ONLY by a part 11.1(f)-(p) excludes (e.g. Part 117)
  deriving Repr

/-- Part 11 applies to this record (11.1(b), (f)-(p)). Strict reading: any required record that
exists in electronic form is in scope, even when a paper copy is also kept. -/
def RecordUse.InScope (r : RecordUse) : Prop :=
  (r.requiredByRegulation = true ∨ r.submittedUnderAct = true) ∧ r.electronicForm = true ∧
  r.paperOnlyTransmitted = false ∧ r.onlyExcludedParts = false

/-- A required record kept electronically is in scope, even if a paper copy also exists (the model
has no field that takes it out of scope for having a paper copy). -/
theorem required_electronic_in_scope (r : RecordUse) (hr : r.requiredByRegulation = true)
    (he : r.electronicForm = true) (hp : r.paperOnlyTransmitted = false)
    (hx : r.onlyExcludedParts = false) : r.InScope :=
  ⟨Or.inl hr, he, hp, hx⟩

/-- A paper record that was only faxed or e-mailed is outside Part 11 (11.1(b), last sentence). -/
theorem faxed_paper_outside (r : RecordUse) (h : r.paperOnlyTransmitted = true) : ¬ r.InScope := by
  intro ⟨_, _, hp, _⟩
  simp_all

/-- A record required only by an excluded part (for example Part 117) is outside Part 11. -/
theorem excluded_part_outside (r : RecordUse) (h : r.onlyExcludedParts = true) : ¬ r.InScope := by
  intro ⟨_, _, _, hx⟩
  simp_all

/-- A record no regulation requires and nobody submits to FDA is outside Part 11. -/
theorem unrequired_outside (r : RecordUse) (h1 : r.requiredByRegulation = false)
    (h2 : r.submittedUnderAct = false) : ¬ r.InScope := by
  intro ⟨h, _, _, _⟩
  cases h <;> simp_all

/-- An electronic submission to FDA is in scope even when no regulation names the record (11.1(b),
second sentence). -/
def electronicSubmission : RecordUse :=
  { requiredByRegulation := false, submittedUnderAct := true, electronicForm := true, paperOnlyTransmitted := false, onlyExcludedParts := false }

theorem submission_in_scope : electronicSubmission.InScope := by
  simp [RecordUse.InScope, electronicSubmission]

/-! ## 11.1(e) Systems, controls and documentation readily available for FDA inspection -/

/-- What must be on hand, for each system that holds Part 11 records. -/
structure InspectionReadiness where
  systemAccessible    : Bool  -- the hardware and software can be shown to FDA, at the site, on request
  controlsDescribed   : Bool  -- the system's controls (access, audit trail, signatures) are documented
  documentationOnHand : Bool  -- validation, procedures and system documentation are retrievable now
  deriving Repr

def InspectionReadiness.complete (r : InspectionReadiness) : Bool :=
  r.systemAccessible && r.controlsDescribed && r.documentationOnHand

/-- The gated action: putting (or keeping) the system in use for Part 11 records. -/
abbrev SystemUse := Gated InspectionReadiness

/-- 11.1(e) must not: no system holds Part 11 records unless the system, its controls and its
documentation are all readily available for FDA inspection. -/
theorem r11_1_e_mustNot :
    NeverWithout (gatedStep InspectionReadiness.complete) Gated.Done
      (Gated.Complete InspectionReadiness.complete) :=
  gated_mustNot _

/-- 11.1(e) must: a system that is ready for inspection goes into use. -/
theorem r11_1_e_must :
    DoesWhenAllowed (gatedStep InspectionReadiness.complete) () Gated.Done
      (Gated.Complete InspectionReadiness.complete) :=
  gated_must _

/-- 11.1(e) do-nothing: a firm that never puts any system into use fails the must. -/
theorem r11_1_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done
      (Gated.Complete InspectionReadiness.complete) :=
  gated_doNothingFails _ { systemAccessible := true, controlsDescribed := true, documentationOnHand := true } rfl

/-- A system whose documentation is kept by a vendor who cannot produce it on request is not ready. -/
example : InspectionReadiness.complete
    { systemAccessible := true, controlsDescribed := true, documentationOnHand := false } = false := by
  decide

end GmpRules.Part11.S11_1
