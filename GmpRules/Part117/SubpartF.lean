import GmpRules.Core

/-!
# 21 CFR 117.301 to 117.335: records (Part 117, Subpart F)

* **117.305** what every record is and contains (with the 117.301(c) carve-out for a qualified
  facility's attestation records).
* **117.310** the owner, operator, or agent in charge signs and dates the food safety plan when it is
  first completed and on every change.
* **117.315** how long records are kept (2 years after preparation; adequacy records 2 years after
  their use stops; qualified-status records as long as the status rests on them) and where (the
  plan on site; others retrievable within 24 hours).
* **117.320** records promptly available to FDA.
* **117.335** what a written assurance contains.

Each hard rule is a checklist gate (`Gated` in `Core.lean`).
-/

namespace GmpRules.Part117.SubpartF
open GmpRules

/-! ## 117.305: general requirements for records -/

/-- A record about to be accepted as a Part 117 record. For a qualified facility's 117.201 records,
117.301(c) lifts items (b), (d), (e), and (f). -/
structure RecordForm where
  qualifiedFacilityRecord : Bool  -- a record required by 117.201
  originalCopyOrElectronic : Bool  -- (a) original, true copy, or electronic
  actualValues   : Bool  -- (b) actual values and observations from monitoring and verification
  accurateIndelibleLegible : Bool  -- (c)
  concurrent     : Bool  -- (d) made at the time of the activity
  detailed       : Bool  -- (e) detailed enough to give the history of the work
  facilityId     : Bool  -- (f)(1)
  dated          : Bool  -- (f)(2) date, and time where appropriate
  signed         : Bool  -- (f)(3) signature or initials of the person performing the activity
  productLot     : Bool  -- (f)(4) product identity and lot code, where appropriate
  deriving Repr, DecidableEq

def RecordForm.ok (r : RecordForm) : Bool :=
  r.originalCopyOrElectronic && r.accurateIndelibleLegible &&
  (r.qualifiedFacilityRecord ||
    (r.actualValues && r.concurrent && r.detailed && r.facilityId && r.dated && r.signed && r.productLot))

theorem r117_305_mustNot :
    NeverWithout (gatedStep RecordForm.ok) Gated.Done (Gated.Complete RecordForm.ok) :=
  gated_mustNot RecordForm.ok

theorem r117_305_must :
    DoesWhenAllowed (gatedStep RecordForm.ok) () Gated.Done (Gated.Complete RecordForm.ok) :=
  gated_must RecordForm.ok

theorem r117_305_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RecordForm.ok) :=
  gated_doNothingFails RecordForm.ok ⟨false, true, true, true, true, true, true, true, true, true⟩ rfl

/-- A temperature log filled in at the end of the shift from memory is not concurrent, so it fails. -/
example : RecordForm.ok ⟨false, true, true, true, false, true, true, true, true, true⟩ = false := by
  decide

/-- A check mark in place of the reading ("OK") is not an actual value. -/
example : RecordForm.ok ⟨false, true, false, true, true, true, true, true, true, true⟩ = false := by
  decide

/-! ## 117.310: the plan is signed and dated -/

/-- A version of the food safety plan about to be put in force. -/
structure PlanSignature where
  byOwnerOperatorAgent : Bool  -- signed by the owner, operator, or agent in charge
  signed               : Bool
  dated                : Bool
  deriving Repr, DecidableEq

def PlanSignature.ok (p : PlanSignature) : Bool := p.byOwnerOperatorAgent && p.signed && p.dated

/-- Must not: no version of the plan, first or modified, is put in force unless the owner, operator,
or agent in charge signed and dated it. -/
theorem r117_310_mustNot :
    NeverWithout (gatedStep PlanSignature.ok) Gated.Done (Gated.Complete PlanSignature.ok) :=
  gated_mustNot PlanSignature.ok

theorem r117_310_must :
    DoesWhenAllowed (gatedStep PlanSignature.ok) () Gated.Done (Gated.Complete PlanSignature.ok) :=
  gated_must PlanSignature.ok

theorem r117_310_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete PlanSignature.ok) :=
  gated_doNothingFails PlanSignature.ok ⟨true, true, true⟩ rfl

/-- A plan signed by the PCQI alone is not signed by the owner, operator, or agent in charge. -/
example : PlanSignature.ok ⟨false, true, true⟩ = false := by decide

/-! ## 117.315(a)-(b): how long records are kept -/

/-- A record someone proposes to discard. Months are whole months. -/
structure Discard where
  monthsSincePrepared     : Nat
  adequacyRecord          : Bool  -- relates to the general adequacy of equipment or processes (117.315(b))
  stillInUse              : Bool  -- an adequacy record whose use has not stopped
  monthsSinceDiscontinued : Nat
  supportsQualifiedStatus : Bool  -- relied on for this calendar year's qualified facility status (117.315(a)(2))
  deriving Repr, DecidableEq

def Discard.ok (d : Discard) : Bool :=
  !d.supportsQualifiedStatus && decide (24 ≤ d.monthsSincePrepared) &&
  (!d.adequacyRecord || (!d.stillInUse && decide (24 ≤ d.monthsSinceDiscontinued)))

theorem r117_315_mustNot :
    NeverWithout (gatedStep Discard.ok) Gated.Done (Gated.Complete Discard.ok) :=
  gated_mustNot Discard.ok

theorem r117_315_must :
    DoesWhenAllowed (gatedStep Discard.ok) () Gated.Done (Gated.Complete Discard.ok) :=
  gated_must Discard.ok

theorem r117_315_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Discard.ok) :=
  gated_doNothingFails Discard.ok ⟨24, false, false, 0, false⟩ rfl

/-- 117.315(a)(1): the number the retention rule measures. -/
def KeptLongEnough (monthsSincePrepared : Nat) : Bool := decide (24 ≤ monthsSincePrepared)

theorem month_23_too_soon : KeptLongEnough 23 = false := by decide

/-- A validation study for a cook step still in use is never discarded, however old it is. -/
theorem adequacy_record_in_use_kept (m n : Nat) :
    Discard.ok ⟨m, true, true, n, false⟩ = false := by
  simp [Discard.ok]

/-! ## 117.315(c)-(d): where records are kept -/

structure RecordPlace where
  isPlan                 : Bool  -- the food safety plan
  onsite                 : Bool  -- on site (electronic records count if accessible from on site)
  retrievableWithin24h   : Bool  -- an offsite record can be retrieved and provided on site within 24 hours
  closedProlonged        : Bool  -- the plant is closed for a prolonged period
  deriving Repr, DecidableEq

def RecordPlace.ok (r : RecordPlace) : Bool :=
  r.onsite ||
    (if r.isPlan then r.closedProlonged && r.retrievableWithin24h else r.retrievableWithin24h)

theorem r117_315_c_mustNot :
    NeverWithout (gatedStep RecordPlace.ok) Gated.Done (Gated.Complete RecordPlace.ok) :=
  gated_mustNot RecordPlace.ok

theorem r117_315_c_must :
    DoesWhenAllowed (gatedStep RecordPlace.ok) () Gated.Done (Gated.Complete RecordPlace.ok) :=
  gated_must RecordPlace.ok

theorem r117_315_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RecordPlace.ok) :=
  gated_doNothingFails RecordPlace.ok ⟨true, true, false, false⟩ rfl

/-- While the plant operates, the plan off site fails even if it could be fetched within the hour. -/
theorem plan_offsite_while_open_fails :
    RecordPlace.ok ⟨true, false, true, false⟩ = false := rfl

/-! ## 117.320: official review -/

structure OfficialRequest where
  madeAvailablePromptly : Bool  -- available for review and copying promptly after an oral or written request
  deriving Repr, DecidableEq

def OfficialRequest.ok (o : OfficialRequest) : Bool := o.madeAvailablePromptly

theorem r117_320_mustNot :
    NeverWithout (gatedStep OfficialRequest.ok) Gated.Done (Gated.Complete OfficialRequest.ok) :=
  gated_mustNot OfficialRequest.ok

theorem r117_320_must :
    DoesWhenAllowed (gatedStep OfficialRequest.ok) () Gated.Done (Gated.Complete OfficialRequest.ok) :=
  gated_must OfficialRequest.ok

theorem r117_320_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete OfficialRequest.ok) :=
  gated_doNothingFails OfficialRequest.ok ⟨true⟩ rfl

/-! ## 117.335: contents of a written assurance -/

structure Assurance where
  effectiveDate       : Bool  -- (a)(1)
  namesAndSignatures  : Bool  -- (a)(2) printed names and signatures of authorized officials
  applicableAssurance : Bool  -- (a)(3) the assurance under the section that requires it
  under136            : Bool  -- given under 117.136(a)(2), (3), or (4)
  legalResponsibility : Bool  -- (b)(1) the giver acknowledges legal responsibility to act on it and document it
  terminationReverts  : Bool  -- (b)(2) on written termination, responsibility reverts to the manufacturer/processor
  deriving Repr, DecidableEq

def Assurance.ok (a : Assurance) : Bool :=
  a.effectiveDate && a.namesAndSignatures && a.applicableAssurance &&
  (!a.under136 || (a.legalResponsibility && a.terminationReverts))

theorem r117_335_mustNot :
    NeverWithout (gatedStep Assurance.ok) Gated.Done (Gated.Complete Assurance.ok) :=
  gated_mustNot Assurance.ok

theorem r117_335_must :
    DoesWhenAllowed (gatedStep Assurance.ok) () Gated.Done (Gated.Complete Assurance.ok) :=
  gated_must Assurance.ok

theorem r117_335_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Assurance.ok) :=
  gated_doNothingFails Assurance.ok ⟨true, true, true, true, true, true⟩ rfl

/-- A customer letter for a 117.136 route that never accepts legal responsibility is not an assurance. -/
example : Assurance.ok ⟨true, true, true, true, false, true⟩ = false := by decide

end GmpRules.Part117.SubpartF
