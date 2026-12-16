import GmpRules.Core
import GmpRules.Mocra.Vocab

/-!
# MoCRA duties: adulteration (21 U.S.C. 361), adverse events (364a), registration and listing
(364c), and safety substantiation (364d)

For a firm, the statute becomes a set of gates, each the checklist gate of `Core.lean`:

* **the shipping door** (361): a cosmetic ships only when none of 361(a)-(g) makes it adulterated.
  Since 2023-12-29, 361(g) adds: only when its safety, and each ingredient's, is adequately
  substantiated (ProvenGMP baseline);
* **the adverse event file** (364a): a serious adverse event case closes only when FDA has the
  report, with a copy of the label, within 15 business days of receipt;
* **registration and listing** (364c): each duty is met only with every required item, on time;
* **substantiation** (364d): a product ships only with a signed safety assessment and its records.

Each "must" says a compliant item really does go through, so a firm that does nothing fails.
Days are counted from a firm's day 0; where the statute says business days, the count is of
business days. The deadlines are the statute's own numbers.
-/

namespace GmpRules.Mocra.Duties
open GmpRules GmpRules.Mocra

/-! ## A dated duty -/

/-- A duty that starts on day `start` and is done on day `doneDay` (if `done`). -/
structure Dated where
  start   : Nat := 0
  done    : Bool := false
  doneDay : Nat := 0
  deriving Repr, DecidableEq

/-- Done no later than `limit` days after the start. -/
def Dated.onTime (limit : Nat) (d : Dated) : Bool := d.done && decide (d.doneDay ≤ d.start + limit)

/-- One day late is late, for any limit. -/
theorem late_fails (limit : Nat) (d : Dated) (h : d.start + limit < d.doneDay) : d.onTime limit = false := by
  unfold Dated.onTime
  have hd : decide (d.doneDay ≤ d.start + limit) = false := decide_eq_false (by omega)
  rw [hd, Bool.and_false]

/-- The last day counts. -/
theorem last_day_counts (limit : Nat) : ({ done := true, doneDay := limit } : Dated).onTime limit = true := by
  simp [Dated.onTime]

/-- A duty that was never done is never on time. -/
theorem undone_fails (limit : Nat) (d : Dated) (h : d.done = false) : d.onTime limit = false := by
  simp [Dated.onTime, h]

/-- The generic gate for any deadline: the duty counts as met only when done in time. -/
theorem dated_mustNot (limit : Nat) :
    NeverWithout (gatedStep (Dated.onTime limit)) Gated.Done (Gated.Complete (Dated.onTime limit)) :=
  gated_mustNot _
theorem dated_must (limit : Nat) :
    DoesWhenAllowed (gatedStep (Dated.onTime limit)) () Gated.Done (Gated.Complete (Dated.onTime limit)) :=
  gated_must _
theorem dated_doNothingFails (limit : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete (Dated.onTime limit)) :=
  gated_doNothingFails _ { done := true, doneDay := limit } (last_day_counts limit)

/-! ## 361: adulterated cosmetics, at the shipping door -/

/-- A cosmetic as 361 sees it. Every field defaults to "no". -/
structure Cosmetic where
  injuriousSubstance  : Bool := false  -- (a) the firm's safety assessor found a poisonous or deleterious substance that may make it injurious in use
  coalTarHairDye      : Bool := false
  eyeAreaDye          : Bool := false  -- an eyelash or eyebrow dye: never a "hair dye" for (a) and (e)
  cautionLegend       : Bool := false  -- the (a) caution legend, conspicuously on the label
  patchTestDirections : Bool := false  -- adequate directions for the preliminary test, in the labeling
  filthy              : Bool := false  -- (b) filthy, putrid, or decomposed substance, in whole or in part
  insanitary          : Bool := false  -- (c) prepared, packed, or held under insanitary conditions (the firm's finding)
  poisonousContainer  : Bool := false  -- (d)
  unsafeColor         : Bool := false  -- (e) a color additive unsafe under 21 U.S.C. 379e(a)
  gmpViolation        : Bool := false  -- (f) made under conditions that fail FDA's 364b rule, once it exists
  substantiated       : Bool := false  -- (g) adequate substantiation of safety, product and each ingredient
  deriving Repr, DecidableEq

/-- A hair dye in the sense of 361(a) and (e): never an eyelash or eyebrow dye. -/
def Cosmetic.hairDye (c : Cosmetic) : Bool := c.coalTarHairDye && !c.eyeAreaDye

/-- 361(a)'s exception: a coal-tar hair dye with the caution legend AND the patch-test directions. -/
def coalTarException (c : Cosmetic) : Bool := c.hairDye && c.cautionLegend && c.patchTestDirections

def ok361_a (c : Cosmetic) : Bool := !c.injuriousSubstance || coalTarException c
def ok361_b (c : Cosmetic) : Bool := !c.filthy
def ok361_c (c : Cosmetic) : Bool := !c.insanitary
def ok361_d (c : Cosmetic) : Bool := !c.poisonousContainer
def ok361_e (c : Cosmetic) : Bool := c.hairDye || !c.unsafeColor
def ok361_f (c : Cosmetic) : Bool := !c.gmpViolation
/-- 361(g) (D13): the coal-tar hair dye is NOT excepted here; 364d(b)'s exception is from 364d(a)
only, and the model takes the strict reading. -/
def ok361_g (c : Cosmetic) : Bool := c.substantiated

/-- Not adulterated under any paragraph of 361. -/
def notAdulterated (c : Cosmetic) : Bool :=
  ok361_a c && ok361_b c && ok361_c c && ok361_d c && ok361_e c && ok361_f c && ok361_g c

/-- A substantiated cosmetic with nothing wrong: the witness that the door can open. -/
def good : Cosmetic := { substantiated := true }

/-- The legend alone is not enough: the patch-test directions are needed too. -/
theorem legend_without_directions_fails :
    ok361_a { injuriousSubstance := true, coalTarHairDye := true, cautionLegend := true } = false := by decide

/-- An eyebrow dye never uses the coal-tar exception, whatever its label says. -/
theorem eyebrow_dye_never_excepted :
    ok361_a { injuriousSubstance := true, coalTarHairDye := true, eyeAreaDye := true,
              cautionLegend := true, patchTestDirections := true } = false := by decide

/-- D13: a perfectly clean product with no substantiation is still adulterated. -/
theorem unsubstantiated_is_adulterated : notAdulterated {} = false := by decide

theorem r361_a_mustNot : NeverWithout (gatedStep ok361_a) Gated.Done (Gated.Complete ok361_a) := gated_mustNot _
theorem r361_a_must : DoesWhenAllowed (gatedStep ok361_a) () Gated.Done (Gated.Complete ok361_a) := gated_must _
theorem r361_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok361_a) := gated_doNothingFails _ good rfl

theorem r361_b_mustNot : NeverWithout (gatedStep ok361_b) Gated.Done (Gated.Complete ok361_b) := gated_mustNot _
theorem r361_b_must : DoesWhenAllowed (gatedStep ok361_b) () Gated.Done (Gated.Complete ok361_b) := gated_must _
theorem r361_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok361_b) := gated_doNothingFails _ good rfl

theorem r361_c_mustNot : NeverWithout (gatedStep ok361_c) Gated.Done (Gated.Complete ok361_c) := gated_mustNot _
theorem r361_c_must : DoesWhenAllowed (gatedStep ok361_c) () Gated.Done (Gated.Complete ok361_c) := gated_must _
theorem r361_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok361_c) := gated_doNothingFails _ good rfl

theorem r361_d_mustNot : NeverWithout (gatedStep ok361_d) Gated.Done (Gated.Complete ok361_d) := gated_mustNot _
theorem r361_d_must : DoesWhenAllowed (gatedStep ok361_d) () Gated.Done (Gated.Complete ok361_d) := gated_must _
theorem r361_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok361_d) := gated_doNothingFails _ good rfl

theorem r361_e_mustNot : NeverWithout (gatedStep ok361_e) Gated.Done (Gated.Complete ok361_e) := gated_mustNot _
theorem r361_e_must : DoesWhenAllowed (gatedStep ok361_e) () Gated.Done (Gated.Complete ok361_e) := gated_must _
theorem r361_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok361_e) := gated_doNothingFails _ good rfl

theorem r361_g_mustNot : NeverWithout (gatedStep ok361_g) Gated.Done (Gated.Complete ok361_g) := gated_mustNot _
theorem r361_g_must : DoesWhenAllowed (gatedStep ok361_g) () Gated.Done (Gated.Complete ok361_g) := gated_must _
theorem r361_g_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok361_g) := gated_doNothingFails _ good rfl

/-- The whole door: nothing ships that any paragraph of 361 makes adulterated. -/
theorem r361_mustNot : NeverWithout (gatedStep notAdulterated) Gated.Done (Gated.Complete notAdulterated) :=
  gated_mustNot _
theorem r361_must : DoesWhenAllowed (gatedStep notAdulterated) () Gated.Done (Gated.Complete notAdulterated) :=
  gated_must _
theorem r361_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete notAdulterated) :=
  gated_doNothingFails _ good rfl

/-! ## 364a: adverse events -/

/-- One serious adverse event case at the responsible person. Days are business days. -/
structure SaeCase where
  report    : Dated := {}     -- start = the day the report was received; done = submitted to FDA
  labelCopy : Bool := false   -- a copy of the label on or within the retail packaging went with it
  deriving Repr, DecidableEq

/-- 364a(a) and (b)(1): submitted, with the label copy, no later than 15 business days after receipt. -/
def saeOk (c : SaeCase) : Bool := c.report.onTime 15 && c.labelCopy

theorem sixteen_business_days_is_late :
    saeOk { report := { done := true, doneDay := 16 }, labelCopy := true } = false := by decide
theorem report_without_label_fails :
    saeOk { report := { done := true, doneDay := 3 } } = false := by decide

theorem r364a_b1_mustNot : NeverWithout (gatedStep saeOk) Gated.Done (Gated.Complete saeOk) := gated_mustNot _
theorem r364a_b1_must : DoesWhenAllowed (gatedStep saeOk) () Gated.Done (Gated.Complete saeOk) := gated_must _
theorem r364a_b1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete saeOk) :=
  gated_doNothingFails _ { report := { done := true, doneDay := 15 }, labelCopy := true } rfl

/-- 364a(a): every serious adverse event report received is captured as a case. `received` is the
reports in; `cases` the cases opened. -/
def allCaptured (received : List Nat) (cases : List Nat) : Bool := received.all (fun r => cases.contains r)

/-- The capture step: every received report opens a case. -/
def capture (received : List Nat) : List Nat := received

theorem r364a_a_must (received : List Nat) : allCaptured received (capture received) = true := by
  simp [allCaptured, capture]

/-- A report that never became a case fails capture. -/
theorem r364a_a_mustNot (received cases : List Nat) (r : Nat) (hr : r ∈ received) (hc : r ∉ cases) :
    allCaptured received cases = false := by
  unfold allCaptured
  apply List.all_eq_false.mpr
  exact ⟨r, hr, by simp [hc]⟩

/-- A system that opens no cases fails as soon as one report comes in. -/
theorem r364a_a_doNothingFails : allCaptured [7] [] = false := by decide

/-- New and material medical information about a reported case. `withinYear`: received within one
year of the initial report to FDA. Days are business days. -/
structure NewInfo where
  withinYear : Bool := false
  material   : Bool := false
  sent       : Dated := {}
  deriving Repr, DecidableEq

/-- 364a(b)(2): new and material information received within the year goes to FDA within 15
business days of receipt. -/
def newInfoOk (n : NewInfo) : Bool := !(n.withinYear && n.material) || n.sent.onTime 15

theorem r364a_b2_mustNot : NeverWithout (gatedStep newInfoOk) Gated.Done (Gated.Complete newInfoOk) := gated_mustNot _
theorem r364a_b2_must : DoesWhenAllowed (gatedStep newInfoOk) () Gated.Done (Gated.Complete newInfoOk) := gated_must _
theorem r364a_b2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete newInfoOk) :=
  gated_doNothingFails _ { withinYear := true, material := true, sent := { done := true, doneDay := 15 } } rfl

/-- 364a(d) and 364e(a): the contact on the label is one through which reports really arrive. -/
structure Contact where
  onLabel    : Bool := false  -- the domestic address, domestic phone number, or electronic contact on the label
  monitored  : Bool := false  -- someone receives what comes in through it, every business day
  routedToAe : Bool := false  -- what comes in reaches the adverse event file
  deriving Repr, DecidableEq

def contactOk (c : Contact) : Bool := c.onLabel && c.monitored && c.routedToAe

theorem unmonitored_contact_fails : contactOk { onLabel := true, routedToAe := true } = false := by decide

theorem r364a_d_mustNot : NeverWithout (gatedStep contactOk) Gated.Done (Gated.Complete contactOk) := gated_mustNot _
theorem r364a_d_must : DoesWhenAllowed (gatedStep contactOk) () Gated.Done (Gated.Complete contactOk) := gated_must _
theorem r364a_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete contactOk) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- An adverse event record, and whether it may be destroyed. `ageYears` counts whole years since
the report was received. -/
structure AeRecord where
  ageYears : Nat := 0
  small    : Bool := false   -- the responsible person is a 364h small business
  deriving Repr, DecidableEq

def retention (r : AeRecord) : Nat := if r.small then 3 else 6

/-- 364a(e)(1): destroyed only once its retention period has run. -/
def mayDestroy (r : AeRecord) : Bool := decide (retention r ≤ r.ageYears)

theorem five_years_is_too_soon : mayDestroy { ageYears := 5 } = false := by decide
theorem small_business_three_years : mayDestroy { ageYears := 3, small := true } = true := by decide

/-- The record and `Vocab`'s rule agree: the period is the one `aeRetentionYears` gives. -/
theorem retention_matches (limit : Nat) (f : Firm) :
    retention { small := f.small limit } = aeRetentionYears limit f := by
  simp [retention, aeRetentionYears]

theorem r364a_e1_mustNot : NeverWithout (gatedStep mayDestroy) Gated.Done (Gated.Complete mayDestroy) := gated_mustNot _
theorem r364a_e1_must : DoesWhenAllowed (gatedStep mayDestroy) () Gated.Done (Gated.Complete mayDestroy) := gated_must _
theorem r364a_e1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete mayDestroy) :=
  gated_doNothingFails _ { ageYears := 6 } rfl

/-- A request to see adverse event records during an inspection under 21 U.S.C. 374. -/
structure Request where
  credentials : Bool := false  -- appropriate credentials, as the Secretary determines
  designated  : Bool := false  -- duly designated to have access to these records
  inspection  : Bool := false  -- during an inspection under 374
  accessGiven : Bool := false  -- the responsible person let the requester see the records
  deriving Repr, DecidableEq

def authorized (r : Request) : Bool := r.credentials && r.designated && r.inspection

/-- 364a(e)(2)(A): the request is handled lawfully when an authorized person, during an
inspection, was given access. What the statute forbids is refusing that person. A request from
someone who is not an authorized person is outside this duty (the firm's own privacy controls
govern it), so it is not a breach either way. -/
def accessOk (r : Request) : Bool := !authorized r || r.accessGiven

/-- Refusing an authorized inspector is never lawful. -/
theorem refusing_authorized_fails :
    accessOk { credentials := true, designated := true, inspection := true } = false := by decide

theorem r364a_e2_mustNot : NeverWithout (gatedStep accessOk) Gated.Done (Gated.Complete accessOk) := gated_mustNot _
theorem r364a_e2_must : DoesWhenAllowed (gatedStep accessOk) () Gated.Done (Gated.Complete accessOk) := gated_must _
theorem r364a_e2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete accessOk) :=
  gated_doNothingFails _ { credentials := true, designated := true, inspection := true, accessGiven := true } rfl

/-- 364a(f): the fragrance or flavor ingredient list reaches FDA within 30 days of its written
request (calendar days). -/
def fragranceOk (d : Dated) : Bool := d.onTime 30

theorem r364a_f_mustNot : NeverWithout (gatedStep fragranceOk) Gated.Done (Gated.Complete fragranceOk) := gated_mustNot _
theorem r364a_f_must : DoesWhenAllowed (gatedStep fragranceOk) () Gated.Done (Gated.Complete fragranceOk) := gated_must _
theorem r364a_f_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete fragranceOk) :=
  gated_doNothingFails _ { done := true, doneDay := 30 } rfl

/-! ## 364c: registration and listing -/

/-- 364c(b)(2): what a facility registration contains. -/
structure Registration where
  nameAddressEmailPhone : Bool := false   -- (A)
  foreign               : Bool := false
  usAgentContact        : Bool := false   -- (B), for a foreign facility
  priorNumberIfAny      : Bool := false   -- (C) the number FDA assigned before, if any (true when there is none)
  allBrandNames         : Bool := false   -- (D)
  categoriesAndRP       : Bool := false   -- (E) categories and responsible person for each product
  deriving Repr, DecidableEq

def registrationComplete (r : Registration) : Bool :=
  r.nameAddressEmailPhone && (!r.foreign || r.usAgentContact) && r.priorNumberIfAny && r.allBrandNames &&
  r.categoriesAndRP

theorem foreign_needs_agent :
    registrationComplete { nameAddressEmailPhone := true, foreign := true, priorNumberIfAny := true,
                           allBrandNames := true, categoriesAndRP := true } = false := by decide

theorem r364c_b2_mustNot :
    NeverWithout (gatedStep registrationComplete) Gated.Done (Gated.Complete registrationComplete) := gated_mustNot _
theorem r364c_b2_must :
    DoesWhenAllowed (gatedStep registrationComplete) () Gated.Done (Gated.Complete registrationComplete) := gated_must _
theorem r364c_b2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete registrationComplete) :=
  gated_doNothingFails _ { nameAddressEmailPhone := true, priorNumberIfAny := true, allBrandNames := true,
                           categoriesAndRP := true } rfl

/-- 364c(c)(4)(A): what a product listing contains. -/
structure Listing where
  facilityNumbers  : Bool := false   -- (i) every facility where it is made or processed
  rpNameContact    : Bool := false   -- (ii) and the product name as on the label
  categories       : Bool := false   -- (iii)
  ingredients      : Bool := false   -- (iv) every ingredient, fragrances, flavors and colors included
  priorNumberIfAny : Bool := false   -- (v)
  deriving Repr, DecidableEq

def listingComplete (l : Listing) : Bool :=
  l.facilityNumbers && l.rpNameContact && l.categories && l.ingredients && l.priorNumberIfAny

theorem r364c_c4_mustNot :
    NeverWithout (gatedStep listingComplete) Gated.Done (Gated.Complete listingComplete) := gated_mustNot _
theorem r364c_c4_must :
    DoesWhenAllowed (gatedStep listingComplete) () Gated.Done (Gated.Complete listingComplete) := gated_must _
theorem r364c_c4_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete listingComplete) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-- The 364c deadlines, as day counts (calendar days): new facility 60, update 60, new product
listing 120, renewal of registration within 2 years (730 days), listing update within a year (365). -/
def newFacilityDays : Nat := 60
def updateDays : Nat := 60
def newListingDays : Nat := 120
def renewalDays : Nat := 730
def listingUpdateDays : Nat := 365

theorem day_61_is_late : ({ done := true, doneDay := 61 } : Dated).onTime newFacilityDays = false := by decide

/-- A deadline duty met only when done in time. -/
def MustNotLate (n : Nat) : Prop :=
  NeverWithout (gatedStep (Dated.onTime n)) Gated.Done (Gated.Complete (Dated.onTime n))
/-- A duty done in time counts as met. -/
def MustInTime (n : Nat) : Prop :=
  DoesWhenAllowed (gatedStep (Dated.onTime n)) () Gated.Done (Gated.Complete (Dated.onTime n))
/-- Doing nothing fails the deadline duty. -/
def NothingFails (n : Nat) : Prop :=
  ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete (Dated.onTime n))

/-- 364c(a)(1)(B): a new facility is registered within 60 days of first manufacturing or processing. -/
theorem r364c_a1B_mustNot : MustNotLate newFacilityDays := dated_mustNot _
theorem r364c_a1B_must : MustInTime newFacilityDays := dated_must _
theorem r364c_a1B_doNothingFails : NothingFails newFacilityDays := dated_doNothingFails _

/-- 364c(a)(2): the registration is renewed within 2 years of the last one. -/
theorem r364c_a2_mustNot : MustNotLate renewalDays := dated_mustNot _
theorem r364c_a2_must : MustInTime renewalDays := dated_must _
theorem r364c_a2_doNothingFails : NothingFails renewalDays := dated_doNothingFails _

/-- 364c(a)(4): FDA is told of a change to registration information within 60 days. -/
theorem r364c_a4_mustNot : MustNotLate updateDays := dated_mustNot _
theorem r364c_a4_must : MustInTime updateDays := dated_must _
theorem r364c_a4_doNothingFails : NothingFails updateDays := dated_doNothingFails _

/-- 364c(c)(2): a newly marketed product is listed within 120 days of marketing. -/
theorem r364c_c2_mustNot : MustNotLate newListingDays := dated_mustNot _
theorem r364c_c2_must : MustInTime newListingDays := dated_must _
theorem r364c_c2_doNothingFails : NothingFails newListingDays := dated_doNothingFails _

/-- 364c(c)(5): each listing is updated within a year of the last submission. -/
theorem r364c_c5_mustNot : MustNotLate listingUpdateDays := dated_mustNot _
theorem r364c_c5_must : MustInTime listingUpdateDays := dated_must _
theorem r364c_c5_doNothingFails : NothingFails listingUpdateDays := dated_doNothingFails _

/-- 364c(a)(1) and (c)(1): every facility is registered and every product is listed. `items` are
the firm's facilities (or products); `done` those registered (or listed). -/
def everyOne (items done : List Nat) : Bool := allCaptured items done

/-- Registering (or listing) every item meets the duty. -/
theorem r364c_every_must (items : List Nat) : everyOne items (capture items) = true := r364a_a_must items

/-- One facility left unregistered (or one product unlisted) fails the duty. -/
theorem r364c_every_mustNot (items done : List Nat) (x : Nat) (hx : x ∈ items) (hn : x ∉ done) :
    everyOne items done = false := r364a_a_mustNot items done x hx hn

/-- A firm that registers nothing fails as soon as it has one facility. -/
theorem r364c_every_doNothingFails : everyOne [1] [] = false := by decide

/-- 364c(f)(6): a cosmetic from a facility whose registration is suspended never enters commerce. -/
structure Shipment where
  facilitySuspended : Bool := false
  deriving Repr, DecidableEq

def notSuspended (s : Shipment) : Bool := !s.facilitySuspended

theorem r364c_f6_mustNot : NeverWithout (gatedStep notSuspended) Gated.Done (Gated.Complete notSuspended) := gated_mustNot _
theorem r364c_f6_must : DoesWhenAllowed (gatedStep notSuspended) () Gated.Done (Gated.Complete notSuspended) := gated_must _
theorem r364c_f6_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete notSuspended) :=
  gated_doNothingFails _ {} rfl

/-! ## 364d: safety substantiation -/

/-- The substantiation behind one cosmetic product. -/
structure Substantiation where
  assessmentSigned  : Bool := false  -- the firm's qualified assessor signed the safety assessment
  everyIngredient   : Bool := false  -- it covers every ingredient
  finishedProduct   : Bool := false  -- and the finished product as formulated
  recordsOnFile     : Bool := false  -- the records supporting it are kept and can be produced
  deriving Repr, DecidableEq

/-- 364d(a), the firm-defined rule: a product ships only with a signed assessment covering the
finished product and every ingredient, for ANY standard of "adequate" the firm writes into it. -/
def substantiated (s : Substantiation) : Bool := s.assessmentSigned && s.everyIngredient && s.finishedProduct

/-- 364d(a): ... and the records supporting it are maintained. -/
def substantiatedWithRecords (s : Substantiation) : Bool := substantiated s && s.recordsOnFile

theorem ingredients_alone_fail :
    substantiated { assessmentSigned := true, everyIngredient := true } = false := by decide
theorem no_records_no_ship :
    substantiatedWithRecords { assessmentSigned := true, everyIngredient := true, finishedProduct := true } = false := by
  decide

theorem r364d_a_settled_mustNot :
    NeverWithout (gatedStep substantiated) Gated.Done (Gated.Complete substantiated) := gated_mustNot _
theorem r364d_a_mustNot :
    NeverWithout (gatedStep substantiatedWithRecords) Gated.Done (Gated.Complete substantiatedWithRecords) :=
  gated_mustNot _
theorem r364d_a_must :
    DoesWhenAllowed (gatedStep substantiatedWithRecords) () Gated.Done (Gated.Complete substantiatedWithRecords) :=
  gated_must _
theorem r364d_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete substantiatedWithRecords) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- 364d(b): a coal-tar hair dye ships only with its safety records on file (and, under D13,
still substantiated for 361(g): `r361_g_mustNot`). -/
structure CoalTar where
  safetyRecords : Bool := false
  deriving Repr, DecidableEq

def coalTarOk (c : CoalTar) : Bool := c.safetyRecords

theorem r364d_b_mustNot : NeverWithout (gatedStep coalTarOk) Gated.Done (Gated.Complete coalTarOk) := gated_mustNot _
theorem r364d_b_must : DoesWhenAllowed (gatedStep coalTarOk) () Gated.Done (Gated.Complete coalTarOk) := gated_must _
theorem r364d_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete coalTarOk) :=
  gated_doNothingFails _ ⟨true⟩ rfl

/-! ## 364e: labeling -/

/-- A cosmetic product's label, as 364e sees it. Allergens are numbered substances. -/
structure Label where
  contact            : Bool := false       -- (a) a domestic address, domestic phone, or electronic contact
  contactReceivesAe  : Bool := false       -- (a) through which the responsible person can receive adverse event reports
  allergensInProduct : List Nat := []      -- (b) substances in the product
  allergensNamed     : List Nat := []      -- (b) substances named on the label as fragrance allergens
  professionalOnly   : Bool := false       -- (c) intended to be used only by a licensed professional
  proStatement       : Bool := false       -- (c)(2)(A) clear and prominent "licensed professionals only" statement
  proConforms        : Bool := false       -- (c)(2)(B) otherwise conforms to cosmetic labeling rules
  deriving Repr, DecidableEq

/-- 364e(a): the label carries a contact through which adverse event reports reach the responsible person. -/
def contactLabelOk (l : Label) : Bool := l.contact && l.contactReceivesAe

theorem r364e_a_mustNot : NeverWithout (gatedStep contactLabelOk) Gated.Done (Gated.Complete contactLabelOk) := gated_mustNot _
theorem r364e_a_must : DoesWhenAllowed (gatedStep contactLabelOk) () Gated.Done (Gated.Complete contactLabelOk) := gated_must _
theorem r364e_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete contactLabelOk) :=
  gated_doNothingFails _ { contact := true, contactReceivesAe := true } rfl

/-- 364e(b): every substance on FDA's fragrance allergen list (`fdaList`, whatever FDA's regulation
sets) that the product contains is named on its label. -/
def allergensOk (fdaList : List Nat) (l : Label) : Bool :=
  l.allergensInProduct.all (fun s => !fdaList.contains s || l.allergensNamed.contains s)

/-- Until FDA's list exists, the duty asks nothing; once it does, a listed allergen left off fails. -/
theorem empty_list_asks_nothing (l : Label) : allergensOk [] l = true := by simp [allergensOk]
theorem unnamed_allergen_fails : allergensOk [5] { allergensInProduct := [5] } = false := by decide

theorem r364e_b_mustNot (fdaList : List Nat) :
    NeverWithout (gatedStep (allergensOk fdaList)) Gated.Done (Gated.Complete (allergensOk fdaList)) := gated_mustNot _
theorem r364e_b_must (fdaList : List Nat) :
    DoesWhenAllowed (gatedStep (allergensOk fdaList)) () Gated.Done (Gated.Complete (allergensOk fdaList)) := gated_must _
theorem r364e_b_doNothingFails (fdaList : List Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete (allergensOk fdaList)) :=
  gated_doNothingFails _ {} (empty_allergens fdaList)
where
  empty_allergens (fdaList : List Nat) : allergensOk fdaList {} = true := by simp [allergensOk]

/-- 364e(c)(2): a professional-only product carries the statement and conforms to labeling rules. -/
def proLabelOk (l : Label) : Bool := !l.professionalOnly || (l.proStatement && l.proConforms)

theorem r364e_c_mustNot : NeverWithout (gatedStep proLabelOk) Gated.Done (Gated.Complete proLabelOk) := gated_mustNot _
theorem r364e_c_must : DoesWhenAllowed (gatedStep proLabelOk) () Gated.Done (Gated.Complete proLabelOk) := gated_must _
theorem r364e_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete proLabelOk) :=
  gated_doNothingFails _ { professionalOnly := true, proStatement := true, proConforms := true } rfl

/-! ## 364f: records access when FDA believes a product threatens serious harm -/

/-- A 364f request. -/
structure RecordsRequest where
  designated    : Bool := false  -- an officer or employee duly designated by the Secretary
  credentials   : Bool := false  -- presented appropriate credentials
  writtenNotice : Bool := false  -- and a written notice
  accessGiven   : Bool := false  -- the firm gave access to, and copies of, the records requested
  deriving Repr, DecidableEq

def recordsRequestValid (r : RecordsRequest) : Bool := r.designated && r.credentials && r.writtenNotice

/-- 364f(a): a valid request is answered with access and copies. Refusing a valid request is what
the statute forbids; a request without the designation, credentials and notice is outside this
duty. -/
def recordsAccessOk (r : RecordsRequest) : Bool := !recordsRequestValid r || r.accessGiven

theorem refusing_valid_request_fails :
    recordsAccessOk { designated := true, credentials := true, writtenNotice := true } = false := by decide

theorem r364f_mustNot : NeverWithout (gatedStep recordsAccessOk) Gated.Done (Gated.Complete recordsAccessOk) :=
  gated_mustNot _
theorem r364f_must : DoesWhenAllowed (gatedStep recordsAccessOk) () Gated.Done (Gated.Complete recordsAccessOk) :=
  gated_must _
theorem r364f_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete recordsAccessOk) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-! ## 364g: a cease-distribution or recall order -/

/-- A unit about to ship, and whether an FDA order covers it. -/
structure Unit364g where
  underOrder : Bool := false   -- covered by an order to cease distribution or to recall
  deriving Repr, DecidableEq

def notUnderOrder (u : Unit364g) : Bool := !u.underOrder

theorem r364g_d_mustNot : NeverWithout (gatedStep notUnderOrder) Gated.Done (Gated.Complete notUnderOrder) := gated_mustNot _
theorem r364g_d_must : DoesWhenAllowed (gatedStep notUnderOrder) () Gated.Done (Gated.Complete notUnderOrder) := gated_must _
theorem r364g_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete notUnderOrder) :=
  gated_doNothingFails _ {} rfl

/-- The firm's response to a continued or amended order (364g(d)). It closes only when distribution
stopped at once (no covered unit shipped after the order arrived), the recall (if the order
requires one) is done within the order's timetable with every update the order's schedule calls
for sent to FDA (364g(c)(3)), and the notifications the order requires were sent. -/
structure OrderResponse where
  recallRequired    : Bool := false  -- the order (as amended under 364g(c)(3)) requires a recall
  stopped           : Bool := false  -- distribution of the covered cosmetic has stopped
  shippedAfterOrder : Bool := false  -- a covered unit shipped after the order was received
  recalled          : Bool := false  -- the ordered recall is done
  onTimetable       : Bool := false  -- each step of the recall was done by the order's timetable
  updatesSent       : Bool := false  -- every update the order's schedule calls for went to FDA on time
  notified          : Bool := false  -- the notifications the order requires were sent
  deriving Repr, DecidableEq

def orderResponseOk (o : OrderResponse) : Bool :=
  o.stopped && !o.shippedAfterOrder &&
    (!o.recallRequired || (o.recalled && o.onTimetable && o.updatesSent)) && o.notified

/-- A recall finished after the order's timetable never closes the response. -/
theorem late_recall_does_not_close :
    orderResponseOk { recallRequired := true, stopped := true, recalled := true, updatesSent := true,
                      notified := true } = false := by decide

/-- A recall with no update sent to FDA on the order's schedule never closes the response. -/
theorem no_updates_no_close :
    orderResponseOk { recallRequired := true, stopped := true, recalled := true, onTimetable := true,
                      notified := true } = false := by decide

/-- 364g(e): when FDA requires it, the person under an order (the first order under 364g(a), or a
continued or amended one) gives notice of the order to the appropriate persons, those who
manufacture, distribute, import or offer the product for sale, and to the public. The strict reading
(D0): both audiences, every time FDA requires notice. -/
structure OrderNotice where
  noticeRequired : Bool := false  -- FDA required notice under 364g(e)
  toTrade        : Bool := false  -- sent to those who manufacture, distribute, import or sell it
  toPublic       : Bool := false  -- given to the public
  deriving Repr, DecidableEq

def orderNoticeOk (n : OrderNotice) : Bool := !n.noticeRequired || (n.toTrade && n.toPublic)

/-- A notice sent to the trade only, when FDA required notice, never closes the order. -/
theorem trade_only_notice_fails :
    orderNoticeOk { noticeRequired := true, toTrade := true } = false := by decide

theorem r364g_e_mustNot :
    NeverWithout (gatedStep orderNoticeOk) Gated.Done (Gated.Complete orderNoticeOk) := gated_mustNot _
theorem r364g_e_must :
    DoesWhenAllowed (gatedStep orderNoticeOk) () Gated.Done (Gated.Complete orderNoticeOk) := gated_must _
theorem r364g_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete orderNoticeOk) :=
  gated_doNothingFails _ { noticeRequired := true, toTrade := true, toPublic := true } rfl

/-- Holding stock without recalling never closes a recall order. -/
theorem stopping_alone_does_not_close_recall :
    orderResponseOk { recallRequired := true, stopped := true, notified := true } = false := by decide

/-- Stopping and recalling without the ordered notifications never closes the order. -/
theorem no_notice_no_close :
    orderResponseOk { recallRequired := true, stopped := true, recalled := true } = false := by decide

/-- "Immediately": a unit shipped after the order arrived keeps the response open, even if
distribution stopped later. -/
theorem late_stop_does_not_close :
    orderResponseOk { stopped := true, shippedAfterOrder := true, notified := true } = false := by decide

/-- 364g(d) must not: the response to an order never closes unless distribution stopped at once,
the ordered recall is done, and the ordered notifications were sent. -/
theorem r364g_d_response_mustNot :
    NeverWithout (gatedStep orderResponseOk) Gated.Done (Gated.Complete orderResponseOk) := gated_mustNot _
/-- 364g(d) must: a response that did all of that closes. -/
theorem r364g_d_response_must :
    DoesWhenAllowed (gatedStep orderResponseOk) () Gated.Done (Gated.Complete orderResponseOk) := gated_must _
/-- 364g(d): doing nothing fails. A firm that took every ordered step still has to close the
response; a firm that does nothing never does. -/
theorem r364g_d_response_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete orderResponseOk) :=
  gated_doNothingFails _ { recallRequired := true, stopped := true, recalled := true, onTimetable := true,
                           updatesSent := true, notified := true } rfl

end GmpRules.Mocra.Duties
