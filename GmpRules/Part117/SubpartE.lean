import GmpRules.Core

/-!
# 21 CFR 117.251 to 117.287: withdrawal of a qualified facility exemption (Part 117, Subpart E)

Most of Subpart E binds FDA: when it may withdraw the exemption, who approves the order, what the
order says, and how the appeal and hearing run. Those requirements are recorded as scope. The firm's
own duties are proved here:

* **The compliance clock (117.260(a)(1), (b), (c)(1)).** After receiving an order, the facility
  complies with Part 117 (Subparts C and G) within 120 calendar days of receipt, or within a longer
  time FDA agreed to on the facility's written justification. An appeal does not stop the clock;
  only a revocation of the order (117.280) does.
* **The appeal (117.260(a)(2), 117.264, 117.267(a)(2)).** An appeal counts only when it is in
  writing, sent to the right FDA director at an address in the order, filed within 15 calendar days,
  answers the order's facts and issues with particularity, and carries any hearing request with it.
-/

namespace GmpRules.Part117.SubpartE
open GmpRules

/-- The facility's position on day `day` after it received a withdrawal order. -/
structure ComplianceClock where
  day        : Nat         -- calendar days since receipt of the order
  revoked    : Bool        -- the order was revoked (117.280)
  compliant  : Bool        -- the facility complies with the applicable requirements of Part 117
  agreedDays : Option Nat  -- a longer timeframe FDA agreed to on a written justification
  deriving Repr, DecidableEq

/-- The facility may keep operating on this day: the order was revoked, or it complies, or it is
still within 120 days (or the longer agreed time). Whether it appealed plays no part (117.260(b)). -/
def ComplianceClock.ok (c : ComplianceClock) : Bool :=
  c.revoked || c.compliant ||
    (decide (c.day ≤ 120) ||
      match c.agreedDays with
      | some j => decide (c.day ≤ j)
      | none => false)

theorem r117_260_a1_mustNot :
    NeverWithout (gatedStep ComplianceClock.ok) Gated.Done (Gated.Complete ComplianceClock.ok) :=
  gated_mustNot ComplianceClock.ok

theorem r117_260_a1_must :
    DoesWhenAllowed (gatedStep ComplianceClock.ok) () Gated.Done (Gated.Complete ComplianceClock.ok) :=
  gated_must ComplianceClock.ok

theorem r117_260_a1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ComplianceClock.ok) :=
  gated_doNothingFails ComplianceClock.ok ⟨200, false, true, none⟩ rfl

/-- Day 121, not compliant, no agreed extension, order not revoked: the facility may not go on
operating outside Subparts C and G, appeal or no appeal. -/
example : ComplianceClock.ok ⟨121, false, false, none⟩ = false := by decide

/-- An agreed extension binds at its own end, for ANY length FDA agrees to. -/
theorem agreed_extension_binds (d j : Nat) (h1 : 120 < d) (h2 : j < d) :
    ComplianceClock.ok ⟨d, false, false, some j⟩ = false := by
  have a : decide (d ≤ 120) = false := by simp; omega
  have b : decide (d ≤ j) = false := by simp; omega
  simp [ComplianceClock.ok, a, b]

/-- An appeal filed by the facility. -/
structure Appeal where
  written            : Bool
  toRightDirector    : Bool  -- the FDA Division Director (or CFSAN Office of Compliance Director), at an address in the order
  within15Days       : Bool  -- within 15 calendar days of receipt
  particular         : Bool  -- responds with particularity to the facts and issues, with supporting documents
  hearingRequestWith : Bool  -- any informal hearing request is in the same written appeal (or none is wanted)
  deriving Repr, DecidableEq

def Appeal.ok (a : Appeal) : Bool :=
  a.written && a.toRightDirector && a.within15Days && a.particular && a.hearingRequestWith

theorem r117_264_a_mustNot :
    NeverWithout (gatedStep Appeal.ok) Gated.Done (Gated.Complete Appeal.ok) :=
  gated_mustNot Appeal.ok

theorem r117_264_a_must :
    DoesWhenAllowed (gatedStep Appeal.ok) () Gated.Done (Gated.Complete Appeal.ok) :=
  gated_must Appeal.ok

theorem r117_264_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Appeal.ok) :=
  gated_doNothingFails Appeal.ok ⟨true, true, true, true, true⟩ rfl

/-- A hearing request sent a week after the appeal is not part of the appeal. -/
example : Appeal.ok ⟨true, true, true, true, false⟩ = false := by decide

end GmpRules.Part117.SubpartE
