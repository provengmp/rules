import GmpRules.Core
import GmpRules.Vocab11

/-!
# 21 CFR 11.30: controls for open systems

An open system (11.3(b)(9)) is one whose access the people responsible for its records do not
control. 11.30 asks for three things:

* procedures and controls that protect each record's authenticity and integrity (and, as
  appropriate, its confidentiality) from the moment it is created to the moment it is received;
* the closed-system controls of 11.10, "as appropriate";
* added measures, such as document encryption and digital signature standards, "as necessary
  under the circumstances".

The first is a hard rule. The other two leave a judgment to the firm, so they are proved for ANY
plan the firm writes down: once the firm has listed which 11.10 controls apply and which records
need encryption or a digital signature, its own list becomes a hard rule the system obeys.
-/

namespace GmpRules.Part11.S11_30
open GmpRules

/-! ## 11.30 first sentence: authenticity and integrity from creation to receipt -/

/-- What protects one record sent over an open system. -/
structure Transit where
  authenticityProtected : Bool  -- the origin of the record can be shown (who created and sent it)
  integrityProtected    : Bool  -- any change between creation and receipt would be detected
  verifiedOnReceipt     : Bool  -- the receiver checked both before relying on the record
  deriving Repr

def Transit.complete (t : Transit) : Bool :=
  t.authenticityProtected && t.integrityProtected && t.verifiedOnReceipt

/-- 11.30 must not: no record received over an open system is relied on unless its authenticity and
integrity were protected from creation to receipt, and checked on receipt. -/
theorem r11_30_mustNot :
    NeverWithout (gatedStep Transit.complete) Gated.Done (Gated.Complete Transit.complete) :=
  gated_mustNot _

/-- 11.30 must: a record protected end to end and checked on receipt is accepted. -/
theorem r11_30_must :
    DoesWhenAllowed (gatedStep Transit.complete) () Gated.Done (Gated.Complete Transit.complete) :=
  gated_must _

theorem r11_30_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Transit.complete) :=
  gated_doNothingFails _ { authenticityProtected := true, integrityProtected := true, verifiedOnReceipt := true } rfl

/-! ## The 11.10 controls, "as appropriate" -/

/-- The closed-system controls of 11.10, one per paragraph (a) to (k). -/
inductive Control where
  | validation          -- (a)
  | accurateCopies      -- (b)
  | protectedRetrieval  -- (c)
  | limitedAccess       -- (d)
  | auditTrail          -- (e)
  | sequenceChecks      -- (f)
  | authorityChecks     -- (g)
  | deviceChecks        -- (h)
  | trainedPeople       -- (i)
  | signaturePolicy     -- (j)
  | documentationControl -- (k)
  deriving Repr, DecidableEq

def Control.all : List Control :=
  [.validation, .accurateCopies, .protectedRetrieval, .limitedAccess, .auditTrail, .sequenceChecks,
   .authorityChecks, .deviceChecks, .trainedPeople, .signaturePolicy, .documentationControl]

/-- Every one of the eleven controls is on the list, so none can be left out unnoticed. -/
theorem Control.all_complete (c : Control) : c ∈ Control.all := by
  cases c <;> simp [Control.all]

/-- The firm's written plan: which 11.10 controls it judged not appropriate for this open system,
and whether each exclusion has a written rationale. -/
structure Plan where
  excluded  : Control → Bool
  rationale : Control → Bool

/-- The baseline plan (D0): every 11.10 control applies; nothing is excluded. -/
def Plan.baseline : Plan := { excluded := fun _ => false, rationale := fun _ => false }

/-- The system is ready for records under a plan: each control is in place, or the plan excludes it
with a written rationale. -/
def ready (p : Plan) (inPlace : Control → Bool) : Bool :=
  Control.all.all (fun c => inPlace c || (p.excluded c && p.rationale c))

/-- The firm's rule, for ANY plan it writes: no open system holds records until every 11.10 control
is in place or excluded in the plan with a written rationale. -/
theorem r11_30_controls_anyPlan (p : Plan) :
    NeverWithout (gatedStep (ready p)) Gated.Done (Gated.Complete (ready p)) :=
  gated_mustNot _

/-- Under the baseline plan, a ready system has every one of the eleven controls in place. -/
theorem baseline_needs_every_control (inPlace : Control → Bool)
    (h : ready Plan.baseline inPlace = true) (c : Control) : inPlace c = true := by
  unfold ready at h
  have := List.all_eq_true.mp h c (Control.all_complete c)
  simpa [Plan.baseline] using this

/-- An exclusion without a written rationale does not count. -/
theorem exclusion_needs_rationale (p : Plan) (inPlace : Control → Bool) (c : Control)
    (hc : inPlace c = false) (hr : p.rationale c = false) : ready p inPlace = false := by
  cases hh : ready p inPlace with
  | false => rfl
  | true =>
    unfold ready at hh
    have := List.all_eq_true.mp hh c (Control.all_complete c)
    simp_all

/-! ## Added measures: encryption and digital signatures, "as necessary under the circumstances" -/

/-- The firm's list: which kinds of record need encryption, and which need a digital signature, when
they travel over an open system. -/
structure MeasurePlan (K : Type) where
  needsEncryption : K → Bool
  needsDigitalSig : K → Bool

/-- One record of kind `kind`, as sent. -/
structure Sent (K : Type) where
  kind      : K
  encrypted : Bool
  digitallySigned : Bool

/-- The record may be sent: every measure its kind needs under the plan is applied. -/
def MeasurePlan.allows {K : Type} (m : MeasurePlan K) (s : Sent K) : Bool :=
  (!(m.needsEncryption s.kind) || s.encrypted) && (!(m.needsDigitalSig s.kind) || s.digitallySigned)

/-- The firm's rule, for ANY list it writes: no record of a listed kind is sent over an open system
without the measures listed for it. -/
theorem r11_30_measures_anyPlan {K : Type} (m : MeasurePlan K) :
    NeverWithout (gatedStep m.allows) Gated.Done (Gated.Complete m.allows) :=
  gated_mustNot _

/-- Worked example: a kind listed as needing encryption is refused when sent unencrypted. -/
example : (MeasurePlan.allows (K := Unit) { needsEncryption := fun _ => true, needsDigitalSig := fun _ => false } { kind := (), encrypted := false, digitallySigned := true }) = false := by
  decide

end GmpRules.Part11.S11_30
