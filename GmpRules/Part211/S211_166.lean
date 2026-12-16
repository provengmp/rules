import GmpRules.Core

/-!
# 21 CFR 211.166(b): the stability data behind an expiration date are on record

"An adequate number of batches of each drug product shall be tested to determine an appropriate
expiration date and a record of such data shall be maintained."

How many batches are adequate is a judgment (the YAML names who decides). Keeping the record is a
hard rule, proved here: an expiration date is never assigned on data that are not on record.
-/

namespace GmpRules.Part211.S211_166
open GmpRules

/-- What stands behind one expiration date. -/
structure ExpiryBasis where
  batchesAsDecided : Bool   -- at least the number of batches the firm's stability program sets
  dataRecorded     : Bool   -- the stability data from those batches are in the firm's records
  deriving Repr, DecidableEq

def ExpiryBasis.ok (b : ExpiryBasis) : Bool := b.batchesAsDecided && b.dataRecorded

/-- 211.166(b) must not: an expiration date is never assigned while its stability data are not on
record, or before the firm's set number of batches has been tested. -/
theorem r211_166_b_record_mustNot :
    NeverWithout (gatedStep ExpiryBasis.ok) Gated.Done (Gated.Complete ExpiryBasis.ok) :=
  gated_mustNot _

/-- 211.166(b) must: a date backed by recorded data from enough batches can be assigned. -/
theorem r211_166_b_record_must :
    DoesWhenAllowed (gatedStep ExpiryBasis.ok) () Gated.Done (Gated.Complete ExpiryBasis.ok) :=
  gated_must _

theorem r211_166_b_record_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ExpiryBasis.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-- Data that were generated but not kept do not support a date. -/
theorem unrecorded_data_fail : ExpiryBasis.ok ⟨true, false⟩ = false := rfl

/-- The firm's number of batches, `n`, is its own choice; the rule holds for ANY `n`: a date is
assigned only when the batches tested reach `n` and the data are on record. -/
def basisFor (n tested : Nat) (recorded : Bool) : ExpiryBasis :=
  { batchesAsDecided := decide (n ≤ tested), dataRecorded := recorded }

theorem too_few_batches_fail (n tested : Nat) (h : tested < n) (r : Bool) :
    (basisFor n tested r).ok = false := by
  simp [basisFor, ExpiryBasis.ok]
  omega

end GmpRules.Part211.S211_166
