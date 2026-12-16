import GmpRules.Core

/-!
# Retention: something is kept, and not thrown away before its time

Reserve samples (211.170), records (211.180) and complaint files (211.198) all follow one shape: put
it away, keep it until a date, and only then may it go. The date can also move **later**. When another
lot is made from the same active ingredient, the sample of that ingredient has to last as long as the
new lot's date requires.

Times are counted in whole months, from any fixed starting month.
-/

namespace GmpRules

/-- One thing that must be kept. -/
structure Retained where
  keepUntil : Nat    -- the last month in which it must still be there
  now       : Nat    -- the current month
  kept      : Bool
  deriving Repr, DecidableEq

inductive RetentionEvent where
  | keep                  -- put it into retention
  | monthBecomes (m : Nat)
  | extendTo (m : Nat)    -- a later lot needs it for longer
  | discard
  deriving Repr

/-- It can be discarded only after its last month is over. Time never runs backward, and the date it
must be kept until never moves earlier. -/
def retentionStep (s : Retained) : RetentionEvent → Retained
  | .keep           => { s with kept := true }
  | .monthBecomes m => { s with now := max s.now m }
  | .extendTo m     => { s with keepUntil := max s.keepUntil m }
  | .discard        =>
      if s.keepUntil < s.now then { s with kept := false } else s

def Kept (s : Retained) : Prop := s.kept = true
/-- It is gone: not (or no longer) in retention. -/
def Gone (s : Retained) : Prop := s.kept = false
/-- Its retention time is over: the current month is past the last month it had to be kept. -/
def TimeOver (s : Retained) : Prop := s.keepUntil < s.now

/-- Must not: something in retention is never gone (thrown away, lost, discarded) unless its
retention time was already over. Whatever event happens, a kept item that disappears proves the
time had run out. A system that let anyone throw things away at any time would fail this. -/
theorem retention_mustNot : NeverWithout retentionStep Gone TimeOver := by
  intro s e notGone nowGone
  unfold Gone at notGone nowGone
  unfold TimeOver
  cases e with
  | keep => simp [retentionStep] at nowGone
  | monthBecomes m => exact absurd (by simpa [retentionStep] using nowGone) notGone
  | extendTo m => exact absurd (by simpa [retentionStep] using nowGone) notGone
  | discard =>
      simp only [retentionStep] at nowGone
      split at nowGone
      · next h => exact h
      · exact absurd nowGone notGone

/-- Must: what has to be kept is put into retention. -/
theorem retention_must : DoesWhenAllowed retentionStep .keep Kept (fun _ => True) := by
  intro s _ _
  simp [retentionStep, Kept]

theorem retention_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := RetentionEvent)) .keep Kept (fun _ => True) :=
  doNothing_fails_must _ _ _ ⟨12, 0, false⟩ trivial (by simp [Kept])

/-- While the time is still running, an attempt to discard does nothing. -/
theorem early_discard_refused (s : Retained) (h : s.now ≤ s.keepUntil) :
    retentionStep s .discard = s := by
  have n : ¬ (s.keepUntil < s.now) := by omega
  simp [retentionStep, n]

/-- Once the time is over, the item may be discarded (the rule does not keep things forever). -/
theorem discard_after_time (s : Retained) (h : s.keepUntil < s.now) :
    (retentionStep s .discard).kept = false := by
  simp [retentionStep, h]

/-! ## How long: the numbers in 211.170, 211.180 and 211.198 -/

/-- What the retention time is counted from. -/
inductive RetentionBasis where
  | dated (expiry : Nat)                             -- the product has an expiration date
  | radioactive (expiry : Nat) (datingDays : Nat)    -- a radioactive drug; its dating period in days
  | undatedOtc (distributed : Nat)                   -- an OTC product exempt from an expiration date
  | complaint (expiry received : Nat)                -- a complaint about a product with a date
  deriving Repr

/-- The last month in which it must still be kept. -/
def RetentionBasis.keepUntil : RetentionBasis → Nat
  | .dated e         => e + 12
  | .radioactive e d => if d ≤ 30 then e + 3 else e + 6
  | .undatedOtc d    => d + 36
  | .complaint e r   => max (e + 12) (r + 12)

/-- The metric: something kept through month `m` was kept long enough. -/
def KeptLongEnough (b : RetentionBasis) (m : Nat) : Prop := b.keepUntil ≤ m

instance (b : RetentionBasis) (m : Nat) : Decidable (KeptLongEnough b m) := by
  unfold KeptLongEnough; infer_instance

/-- One month short of a year after the expiration date is not enough. -/
theorem eleven_months_is_short : ¬ KeptLongEnough (.dated 24) 35 := by decide
/-- A radioactive drug with a 30-day dating period: three months. With 31 days: six. -/
theorem radioactive_thirty_days :
    KeptLongEnough (.radioactive 10 30) 13 ∧ ¬ KeptLongEnough (.radioactive 10 31) 15 := by decide
/-- A complaint that arrives after the expiration date runs a year from the day it arrived. -/
theorem late_complaint_runs_longer : (RetentionBasis.complaint 24 30).keepUntil = 42 := by decide

/-- Putting something into retention under a basis: the last month it must be kept comes from the
basis (the numbers above), so the time in the rule and the time in the model are the same number. -/
def Retained.under (b : RetentionBasis) (now : Nat) : Retained :=
  { keepUntil := b.keepUntil, now := now, kept := true }

/-- Under any basis, a discard attempt up to and including its last month is refused. -/
theorem kept_through_basis (b : RetentionBasis) (now : Nat) (h : now ≤ b.keepUntil) :
    retentionStep (Retained.under b now) .discard = Retained.under b now :=
  early_discard_refused _ h

/-- 211.170(a)(3) and (b)(3): an OTC product with no expiration date, last distributed in month 10.
Three years is 36 months, so the sample cannot be discarded in month 46 and may be in month 47. -/
theorem undated_otc_three_years :
    (retentionStep (Retained.under (.undatedOtc 10) 46) .discard).kept = true ∧
    (retentionStep (Retained.under (.undatedOtc 10) 47) .discard).kept = false := by decide

/-- One month short of three years after distribution is not long enough. -/
theorem undated_otc_35_months_is_short : ¬ KeptLongEnough (.undatedOtc 10) 45 := by decide

end GmpRules
