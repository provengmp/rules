import GmpRules.Core

/-!
# Cosmetics topic baseline: records and documents

FDA has written no cosmetics GMP rule yet, so this is ProvenGMP's baseline (labels `expected` and
`practice`, D11). It carries over the strict readings of the drug and supplement record rules
(211.180, 211.186, 211.188, 211.194, 211.196, 111.605, 111.610) in cosmetics words. There is no
"quality control unit" in cosmetics law: the firm designates a **quality function**, the person or
group who approves documents.

What is proved here:

* a document (procedure, master formula, specification, method, form) takes effect only when it is
  written and approved, in that very version, by a member of the quality function who did not write it;
* a document is used at the point of work only in its current approved version, and only once every
  superseded copy is withdrawn;
* an entry joins a record only when the person who did the work makes it, before the next step
  starts, legibly and in ink or a protected electronic field;
* a correction never removes what was there: the original value stays on the record, and a
  correction without who, when and why is refused.

Retention reuses the shared `Retention` model (kept until a date, for ANY date), and availability
for inspection reuses `Part211.Records` (211.180(c)).
-/

namespace GmpRules.Cosmetics.Records
open GmpRules

/-! ## cosmetics.records-1: a document takes effect only when the quality function approves it -/

/-- A GMP document (or a revision of one), as it stands when it would take effect. People and
versions are numbers. -/
structure DocApproval where
  written         : Bool   -- the document is written down
  approverInQ     : Bool   -- the approver is a member of the quality function
  author          : Nat
  approver        : Nat
  approvalDated   : Bool   -- the approval is signed and dated
  approvedVersion : Nat    -- the version the approval was given for
  effectiveVersion : Nat   -- the version that would take effect
  deriving Repr, DecidableEq

/-- Complete: written, approved (signed and dated) by a member of the quality function who did not
write it, and the approval is for this very version: an edit after approval never rides on it. -/
def DocApproval.ok (d : DocApproval) : Bool :=
  d.written && d.approverInQ && (d.approver != d.author) && d.approvalDated &&
  (d.approvedVersion == d.effectiveVersion)

/-- Must not: no document takes effect without the approval above. -/
theorem doc_mustNot :
    NeverWithout (gatedStep DocApproval.ok) Gated.Done (Gated.Complete DocApproval.ok) :=
  gated_mustNot DocApproval.ok

/-- Must: an approved document takes effect. -/
theorem doc_must :
    DoesWhenAllowed (gatedStep DocApproval.ok) () Gated.Done (Gated.Complete DocApproval.ok) :=
  gated_must DocApproval.ok

/-- A complete approval, used as the witness below. -/
def goodApproval : DocApproval :=
  { written := true, approverInQ := true, author := 1, approver := 2, approvalDated := true,
    approvedVersion := 3, effectiveVersion := 3 }

/-- A site that never puts any document into effect fails the must. -/
theorem doc_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete DocApproval.ok) :=
  gated_doNothingFails DocApproval.ok goodApproval rfl

/-- Version 4 does not take effect on the approval given to version 3. -/
example : DocApproval.ok { goodApproval with effectiveVersion := 4 } = false := by decide

/-- The author cannot approve their own document. -/
example : DocApproval.ok { goodApproval with approver := 1 } = false := by decide

/-! ## cosmetics.records-2: only the current approved version is used at the point of work -/

/-- The document copy someone would work from, and the state of its other copies. -/
structure PointOfUse where
  versionInHand      : Nat    -- the version of the copy at the point of work
  currentVersion     : Nat    -- the version now in effect
  currentApproved    : Bool   -- the version in effect was approved (cosmetics.records-1)
  supersededCopiesOut : Nat   -- copies of older versions still at points of work
  deriving Repr, DecidableEq

def PointOfUse.ok (p : PointOfUse) : Bool :=
  (p.versionInHand == p.currentVersion) && p.currentApproved && (p.supersededCopiesOut == 0)

theorem current_mustNot :
    NeverWithout (gatedStep PointOfUse.ok) Gated.Done (Gated.Complete PointOfUse.ok) :=
  gated_mustNot PointOfUse.ok

theorem current_must :
    DoesWhenAllowed (gatedStep PointOfUse.ok) () Gated.Done (Gated.Complete PointOfUse.ok) :=
  gated_must PointOfUse.ok

def goodUse : PointOfUse :=
  { versionInHand := 3, currentVersion := 3, currentApproved := true, supersededCopiesOut := 0 }

theorem current_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PointOfUse.ok) :=
  gated_doNothingFails PointOfUse.ok goodUse rfl

/-- An old copy left on a line blocks work from the new one until it is withdrawn. -/
example : PointOfUse.ok { goodUse with supersededCopiesOut := 1 } = false := by decide

/-! ## cosmetics.records-3: entries are made at the time, by the person who did the work -/

/-- One entry about to be accepted into a batch, laboratory or other GMP record. -/
structure Entry where
  performedBy        : Nat
  enteredBy          : Nat
  beforeNextStep     : Bool   -- made before the next step started (at the time, not later from memory)
  dated              : Bool   -- the date (and time, where the step needs it) is on the entry
  legible            : Bool
  indelible          : Bool   -- ink, or a protected electronic field; never pencil or erasable
  deriving Repr, DecidableEq

def Entry.ok (e : Entry) : Bool :=
  (e.enteredBy == e.performedBy) && e.beforeNextStep && e.dated && e.legible && e.indelible

theorem entry_mustNot :
    NeverWithout (gatedStep Entry.ok) Gated.Done (Gated.Complete Entry.ok) :=
  gated_mustNot Entry.ok

theorem entry_must :
    DoesWhenAllowed (gatedStep Entry.ok) () Gated.Done (Gated.Complete Entry.ok) :=
  gated_must Entry.ok

def goodEntry : Entry :=
  { performedBy := 1, enteredBy := 1, beforeNextStep := true, dated := true, legible := true,
    indelible := true }

theorem entry_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Entry.ok) :=
  gated_doNothingFails Entry.ok goodEntry rfl

/-- Someone else writing up the work afterwards does not count. -/
example : Entry.ok { goodEntry with enteredBy := 2 } = false := by decide

/-! ## cosmetics.records-4: a correction leaves the original readable, with who, when and why -/

/-- One recorded value and everything it has ever been. -/
structure Field where
  original     : Nat
  current      : Nat
  trail        : List Nat   -- every value the field has held, in order; never shortened
  deriving Repr, DecidableEq

inductive FieldEvent where
  | correct (newValue : Nat) (who whenDone why : Bool)
  | obliterate                -- overwrite, erase, white-out, or delete without a trace
  deriving Repr, DecidableEq

/-- The reference site: a documented correction adds the new value to the trail; an undocumented
correction and an attempt to obliterate are both refused. -/
def fieldStep (f : Field) : FieldEvent → Field
  | .correct v who w why =>
      if who && w && why then { f with current := v, trail := f.trail ++ [v] } else f
  | .obliterate => f

/-- The original is gone from the record. -/
def OriginalLost (f : Field) : Prop := f.original ∉ f.trail

/-- Must not: no event ever takes the original value off the record. -/
theorem correction_mustNot : NeverBecomes fieldStep OriginalLost := by
  intro f e good bad
  unfold OriginalLost at good bad
  apply bad
  have hm : f.original ∈ f.trail := Classical.byContradiction good
  cases e with
  | correct v who w why =>
      simp only [fieldStep]
      split
      · exact List.mem_append_left _ hm
      · exact hm
  | obliterate => exact hm

def Corrected (v : Nat) (f : Field) : Prop := f.current = v

/-- Must: a correction with who, when and why changes the value. -/
theorem correction_must (v : Nat) :
    DoesWhenAllowed fieldStep (.correct v true true true) (Corrected v) (fun _ => True) := by
  intro f _ _
  simp [fieldStep, Corrected]

/-- A site that never lets anything be corrected fails the must. -/
theorem correction_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := FieldEvent)) (.correct 5 true true true) (Corrected 5)
      (fun _ => True) :=
  doNothing_fails_must _ _ _ { original := 4, current := 4, trail := [4] } trivial
    (by simp [Corrected])

/-- A correction without a reason changes nothing. -/
theorem undocumented_correction_refused (f : Field) (v : Nat) :
    fieldStep f (.correct v true true false) = f := by
  simp [fieldStep]

end GmpRules.Cosmetics.Records
