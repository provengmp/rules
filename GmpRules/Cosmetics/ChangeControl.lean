import GmpRules.Core

/-!
# Cosmetics topic baseline: controlling changes

FDA has written no cosmetics GMP rule yet, so this is ProvenGMP's baseline (labels `expected` and
`practice`, D11). It carries over the strict readings of the drug and supplement rules on changes
(211.100(a): changes to procedures are drafted, reviewed and approved by the quality unit; 211.160(a):
changes to specifications and methods likewise; 211.68 and 111.30: changes to computers and automated
equipment) in cosmetics words. There is no "quality control unit": the firm designates a **quality
function**, the person or group who approves changes.

This topic is also the firm's own documented change process that every variation point in the rule
set relies on: a firm adopts a looser practice only through it.

Every rule here is a checklist gate (`Gated` in `Core.lean`): a change takes effect only when every
item on its list is true. The proof is only as good as the list, so each list names every item the
requirement's plain English names. The key item is the **version match**: the version that takes
effect is the very version that was approved, so an edit made after approval never rides on it. A
change to the formula or an ingredient also needs the changed product's safety substantiation
confirmed in writing before it takes effect (21 U.S.C. 364d(a), the ProvenGMP baseline).
-/

namespace GmpRules.Cosmetics.ChangeControl
open GmpRules

/-! ## cosmetics.change-control-1: no change takes effect without written, assessed, independent approval -/

/-- A proposed change (to a formula, supplier, process, equipment, specification, method, facility or
label), as it stands when someone would put it into effect. People and versions are numbers. -/
structure ChangeRequest where
  written          : Bool   -- the change is written down: what changes, why, and what it affects
  impactAssessed   : Bool   -- its effect on product quality and safety is assessed in writing
  approverInQ      : Bool   -- the approver is a member of the quality function
  proposer         : Nat
  approver         : Nat
  approvedVersion  : Nat    -- the version of the change the approval was given for
  implementedVersion : Nat  -- the version that would take effect
  touchesFormula   : Bool   -- the change touches the formula or an ingredient (its identity, amount,
                            -- grade or supplier)
  substantiationConfirmed : Bool -- the safety substantiation of the changed product and each of its
                            -- ingredients is confirmed in writing, with its records on file (364d(a))
  deriving Repr, DecidableEq

/-- Complete: written, assessed, approved by a member of the quality function who did not propose it,
the approval is for this very version, and a change to the formula or an ingredient has its safety
substantiation confirmed in writing (D13). -/
def ChangeRequest.ok (c : ChangeRequest) : Bool :=
  c.written && c.impactAssessed && c.approverInQ && (c.approver != c.proposer) &&
  (c.approvedVersion == c.implementedVersion) &&
  (!c.touchesFormula || c.substantiationConfirmed)

/-- Must not: no change takes effect unless it was written, assessed, and independently approved in
the version that takes effect. -/
theorem change_mustNot :
    NeverWithout (gatedStep ChangeRequest.ok) Gated.Done (Gated.Complete ChangeRequest.ok) :=
  gated_mustNot ChangeRequest.ok

/-- Must: an approved change can take effect. -/
theorem change_must :
    DoesWhenAllowed (gatedStep ChangeRequest.ok) () Gated.Done (Gated.Complete ChangeRequest.ok) :=
  gated_must ChangeRequest.ok

/-- A site that never changes anything fails the must. -/
theorem change_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ChangeRequest.ok) :=
  gated_doNothingFails ChangeRequest.ok
    { written := true, impactAssessed := true, approverInQ := true, proposer := 1, approver := 2,
      approvedVersion := 3, implementedVersion := 3, touchesFormula := true,
      substantiationConfirmed := true } rfl

/-- An edit made after approval (version 4 on an approval of version 3) does not take effect. -/
example : ChangeRequest.ok
    { written := true, impactAssessed := true, approverInQ := true,
      proposer := 1, approver := 2, approvedVersion := 3, implementedVersion := 4,
      touchesFormula := false, substantiationConfirmed := false } = false := by
  decide

/-- The person who proposed a change cannot approve it. -/
example : ChangeRequest.ok
    { written := true, impactAssessed := true, approverInQ := true,
      proposer := 2, approver := 2, approvedVersion := 3, implementedVersion := 3,
      touchesFormula := false, substantiationConfirmed := false } = false := by
  decide

/-- D13: a change to the formula or an ingredient takes effect only once the safety substantiation of
the changed product is confirmed in writing. -/
theorem formula_change_needs_substantiation (c : ChangeRequest) (h : c.ok = true)
    (hf : c.touchesFormula = true) : c.substantiationConfirmed = true := by
  unfold ChangeRequest.ok at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h.2 with h' | h'
  · rw [hf] at h'; exact absurd h' (by decide)
  · exact h'

/-- An approved, written, assessed formula change whose substantiation is not yet confirmed does not
take effect. -/
example : ChangeRequest.ok
    { written := true, impactAssessed := true, approverInQ := true,
      proposer := 1, approver := 2, approvedVersion := 3, implementedVersion := 3,
      touchesFormula := true, substantiationConfirmed := false } = false := by
  decide

/-! ## cosmetics.change-control-3: a changed computer system or program is validated before use -/

/-- A change to a computerized system, software, or automated equipment, before it is used. -/
structure SystemChange where
  change            : ChangeRequest
  validated         : Bool   -- tested to show it does what it is meant to do
  validationApproved : Bool  -- the quality function approved the validation record
  validatedVersion  : Nat    -- the software or configuration version that was validated
  deriving Repr, DecidableEq

def SystemChange.ok (s : SystemChange) : Bool :=
  s.change.ok && s.validated && s.validationApproved &&
  (s.validatedVersion == s.change.implementedVersion)

theorem system_mustNot :
    NeverWithout (gatedStep SystemChange.ok) Gated.Done (Gated.Complete SystemChange.ok) :=
  gated_mustNot SystemChange.ok

theorem system_must :
    DoesWhenAllowed (gatedStep SystemChange.ok) () Gated.Done (Gated.Complete SystemChange.ok) :=
  gated_must SystemChange.ok

theorem system_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SystemChange.ok) :=
  gated_doNothingFails SystemChange.ok
    { change := { written := true, impactAssessed := true, approverInQ := true, proposer := 1,
                  approver := 2, approvedVersion := 3, implementedVersion := 3,
                  touchesFormula := false, substantiationConfirmed := false },
      validated := true, validationApproved := true, validatedVersion := 3 } rfl

/-- Software validated in version 3 is not used in version 4. -/
example : SystemChange.ok
    { change := { written := true, impactAssessed := true, approverInQ := true, proposer := 1,
                  approver := 2, approvedVersion := 4, implementedVersion := 4,
                  touchesFormula := false, substantiationConfirmed := false },
      validated := true, validationApproved := true, validatedVersion := 3 } = false := by
  decide

/-! ## cosmetics.change-control-4: documents and training are updated before the change is effective -/

/-- What must be true on the day an approved change becomes the way the work is done. -/
structure Effective where
  change            : ChangeRequest
  documentsUpdated  : Bool  -- every affected procedure, master formula, specification and label file is revised
  oldVersionsWithdrawn : Bool -- superseded copies are out of use
  peopleTrained     : Bool  -- everyone who does the changed work is trained on it, and the training recorded
  deriving Repr, DecidableEq

def Effective.ok (e : Effective) : Bool :=
  e.change.ok && e.documentsUpdated && e.oldVersionsWithdrawn && e.peopleTrained

theorem effective_mustNot :
    NeverWithout (gatedStep Effective.ok) Gated.Done (Gated.Complete Effective.ok) :=
  gated_mustNot Effective.ok

theorem effective_must :
    DoesWhenAllowed (gatedStep Effective.ok) () Gated.Done (Gated.Complete Effective.ok) :=
  gated_must Effective.ok

theorem effective_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Effective.ok) :=
  gated_doNothingFails Effective.ok
    { change := { written := true, impactAssessed := true, approverInQ := true, proposer := 1,
                  approver := 2, approvedVersion := 3, implementedVersion := 3,
                  touchesFormula := true, substantiationConfirmed := true },
      documentsUpdated := true, oldVersionsWithdrawn := true, peopleTrained := true } rfl

/-- An effective change is always an approved one: the effective gate never passes an unapproved change. -/
theorem effective_needs_approval (e : Effective) (h : e.ok = true) : e.change.ok = true := by
  unfold Effective.ok at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

end GmpRules.Cosmetics.ChangeControl
