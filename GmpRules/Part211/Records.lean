import GmpRules.Core
import GmpRules.Part211.TwoPerson

/-!
# 21 CFR 211.180 to 211.198: records and reports

If it was not written down, nobody can show that it was done. Each section of Subpart J says what one
kind of record holds. The model is the same for all of them: the next thing that depends on the record
(using the lot, releasing the batch, closing the complaint) waits until the record is complete.

How long records are kept is proved in `Retention.lean`. The quality control unit's review of batch
records (211.192) is proved in `LotRelease.lean`.
-/

namespace GmpRules.Part211.Records
open GmpRules

/-! ## Signed by one person, checked by another -/

/-- Two signatures, by employee number. `none` means nobody signed. -/
structure TwoSignatures where
  first  : Option Nat
  second : Option Nat
  deriving Repr, DecidableEq

/-- Both signed, and they are two different people. -/
def TwoSignatures.ok (s : TwoSignatures) : Bool :=
  match s.first, s.second with
  | some a, some b => a != b
  | _, _           => false

/-- Signing twice with the same name is one signature. -/
theorem same_person_twice_fails (n : Nat) : TwoSignatures.ok ⟨some n, some n⟩ = false := by
  simp [TwoSignatures.ok]

/-! ## 211.180: general requirements -/

/-- How a record can be produced for an inspector (211.180(c) and (d)). -/
structure RecordAccess where
  atEstablishment   : Bool   -- the record or a copy is where the work was done
  immediateRemote   : Bool   -- or it can be retrieved at once by computer from another place
  originalOrTrueCopy : Bool
  canBeCopied       : Bool
  reduced           : Bool   -- kept on microfilm or another reduced form
  readerAvailable   : Bool   -- with a reader and copier at hand
  deriving Repr, DecidableEq

def RecordAccess.ok (r : RecordAccess) : Bool :=
  (r.atEstablishment || r.immediateRemote) && r.originalOrTrueCopy && r.canBeCopied &&
  (!r.reduced || r.readerAvailable)

/-- 211.180(c), (d) must not: a record is never filed in a place or form from which it cannot be
produced and copied at once. -/
theorem r211_180_c_mustNot :
    NeverWithout (gatedStep RecordAccess.ok) Gated.Done (Gated.Complete RecordAccess.ok) := gated_mustNot _
theorem r211_180_c_must :
    DoesWhenAllowed (gatedStep RecordAccess.ok) () Gated.Done (Gated.Complete RecordAccess.ok) := gated_must _
theorem r211_180_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete RecordAccess.ok) :=
  gated_doNothingFails _ ⟨true, false, true, true, false, false⟩ rfl

/-- The metric in 211.180(e): no more than twelve months between evaluations. -/
def WithinTheYear (monthsSinceLast : Nat) : Prop := monthsSinceLast ≤ 12

instance (m : Nat) : Decidable (WithinTheYear m) := by unfold WithinTheYear; infer_instance

theorem thirteen_months_is_late : ¬ WithinTheYear 13 := by decide

/-- The yearly evaluation of one product's quality standards (211.180(e)). -/
structure AnnualReview where
  monthsSinceLast     : Nat
  batchesReviewed     : Bool   -- (1) a representative number
  rejectedIncluded    : Bool   -- (1) rejected batches count too
  complaintsReviewed  : Bool   -- (2)
  recallsReviewed     : Bool
  returnsReviewed     : Bool   -- returned or salvaged products
  investigations      : Bool   -- conducted under 211.192
  changesDecided      : Bool   -- whether specifications or procedures need to change
  deriving Repr, DecidableEq

def AnnualReview.ok (a : AnnualReview) : Bool :=
  decide (WithinTheYear a.monthsSinceLast) && a.batchesReviewed && a.rejectedIncluded &&
  a.complaintsReviewed && a.recallsReviewed && a.returnsReviewed && a.investigations && a.changesDecided

theorem r211_180_e_mustNot :
    NeverWithout (gatedStep AnnualReview.ok) Gated.Done (Gated.Complete AnnualReview.ok) := gated_mustNot _
theorem r211_180_e_must :
    DoesWhenAllowed (gatedStep AnnualReview.ok) () Gated.Done (Gated.Complete AnnualReview.ok) := gated_must _
theorem r211_180_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AnnualReview.ok) :=
  gated_doNothingFails _ ⟨12, true, true, true, true, true, true, true⟩ rfl

/-- Something the responsible officials have to be told about (211.180(f)). -/
structure Notice where
  inWriting     : Bool
  toResponsible : Bool   -- it reached the responsible officials of the firm
  /- The regulation's own second route (D9): no notice is needed for an official who is personally
     involved in or immediately aware of the action, provided the file shows it. -/
  involvedOrAwareShownInFile : Bool
  deriving Repr, DecidableEq

def Notice.ok (n : Notice) : Bool :=
  (n.inWriting && n.toResponsible) || n.involvedOrAwareShownInFile

/-- Both routes of 211.180(f) close the matter; neither the notice nor the file record alone is
optional when the other is missing. -/
theorem notice_routes :
    Notice.ok ⟨true, true, false⟩ = true ∧ Notice.ok ⟨false, false, true⟩ = true ∧
    Notice.ok ⟨false, true, false⟩ = false ∧ Notice.ok ⟨true, false, false⟩ = false := by decide

/-- 211.180(f) must not: an investigation, recall, FDA report or regulatory action is never closed while
the responsible officials have not been told in writing. -/
theorem r211_180_f_mustNot :
    NeverWithout (gatedStep Notice.ok) Gated.Done (Gated.Complete Notice.ok) := gated_mustNot _
theorem r211_180_f_must :
    DoesWhenAllowed (gatedStep Notice.ok) () Gated.Done (Gated.Complete Notice.ok) := gated_must _
theorem r211_180_f_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Notice.ok) :=
  gated_doNothingFails _ ⟨true, true, false⟩ rfl

/-! ## 211.182: the equipment log -/

/-- One entry about the cleaning, maintenance, or use of a piece of major equipment, and where it
is kept. -/
structure LogEntry where
  date            : Bool
  time            : Bool
  product         : Bool
  lotNumber       : Bool
  check           : TwoPerson.Step   -- who (or what) did the cleaning or maintenance, and who checked it
  inEquipmentLog  : Bool             -- written in the equipment's individual log
  dedicated       : Bool             -- the equipment is dedicated to manufacture of one product
  lotsInSequence  : Bool             -- its lots follow in numerical order and are made in numerical sequence
  inBatchRecord   : Bool             -- written in the batch record
  deriving Repr, DecidableEq

/-- Where the entry must be. 211.182's own exception (D9, D14): dedicated equipment whose lots
follow in numerical order and are made in numerical sequence needs no individual log. Any other
equipment, including dedicated equipment once a lot is out of sequence, keeps its individual log.
Dedicated equipment's records are always also part of the batch record. -/
def LogEntry.placed (e : LogEntry) : Bool :=
  (e.inEquipmentLog || (e.dedicated && e.lotsInSequence)) && (!e.dedicated || e.inBatchRecord)

def LogEntry.ok (e : LogEntry) : Bool :=
  e.date && e.time && e.product && e.lotNumber && e.check.verified && e.placed

theorem r211_182_entry_mustNot :
    NeverWithout (gatedStep LogEntry.ok) Gated.Done (Gated.Complete LogEntry.ok) := gated_mustNot _
theorem r211_182_entry_must :
    DoesWhenAllowed (gatedStep LogEntry.ok) () Gated.Done (Gated.Complete LogEntry.ok) := gated_must _
theorem r211_182_entry_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete LogEntry.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, ⟨.person 1, some 2⟩,true, false, false, false⟩ rfl

/-- Cleaning by an automatic system still needs a person who checks it and signs. -/
theorem unchecked_cleaning_fails :
    LogEntry.ok ⟨true, true, true, true, ⟨.machine true, none⟩, true, false, false, false⟩ = false := rfl

/-- The exception and its condition: a complete, checked entry for dedicated equipment, kept only in
the batch record, is accepted while its lots are in numerical sequence, and refused once a lot is
out of sequence (the individual log comes back). Equipment that is not dedicated always needs its
individual log. -/
theorem dedicated_exception_needs_sequence :
    LogEntry.ok ⟨true, true, true, true, ⟨.person 1, some 2⟩,false, true, true, true⟩ = true ∧
    LogEntry.ok ⟨true, true, true, true, ⟨.person 1, some 2⟩,false, true, false, true⟩ = false ∧
    LogEntry.ok ⟨true, true, true, true, ⟨.person 1, some 2⟩,true, true, false, true⟩ = true ∧
    LogEntry.ok ⟨true, true, true, true, ⟨.person 1, some 2⟩,false, false, true, true⟩ = false := by
  decide

/-- Dedicated equipment's records are part of the batch record (211.182-2), even when it also keeps
an individual log. -/
theorem dedicated_needs_batch_record :
    LogEntry.ok ⟨true, true, true, true, ⟨.person 1, some 2⟩,true, true, true, false⟩ = false := by
  decide

/-- The log itself: the times of its entries, the latest first. -/
structure EquipmentLog where
  times      : List Nat
  outOfOrder : Bool      -- an entry was once written in behind a later one
  deriving Repr, DecidableEq

/-- An entry is accepted only if nothing later is already in the log. -/
def logStep (l : EquipmentLog) (t : Nat) : EquipmentLog :=
  if ∀ x ∈ l.times, x ≤ t then
    { times := t :: l.times, outOfOrder := l.outOfOrder || l.times.any (fun x => decide (t < x)) }
  else l

def LogOutOfOrder (l : EquipmentLog) : Prop := l.outOfOrder = true

/-- 211.182 must not: no entry is ever written in behind a later one. -/
theorem r211_182_order_mustNot : NeverBecomes logStep LogOutOfOrder := by
  intro l t good bad
  unfold LogOutOfOrder at good bad
  simp only [logStep] at bad
  split at bad
  · next h =>
      simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at bad
      rcases bad with bad | ⟨x, hx, lt⟩
      · exact good bad
      · exact absurd (h x hx) (by omega)
  · exact good bad

def Entered (t : Nat) (l : EquipmentLog) : Prop := t ∈ l.times
def NothingLater (t : Nat) (l : EquipmentLog) : Prop := ∀ x ∈ l.times, x ≤ t

/-- 211.182 must: the next entry in time is accepted. -/
theorem r211_182_order_must (t : Nat) : DoesWhenAllowed logStep t (Entered t) (NothingLater t) := by
  intro l h _
  have ok : ∀ x ∈ l.times, x ≤ t := h
  simp only [logStep, if_pos ok, Entered, List.mem_cons, true_or]

theorem r211_182_order_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Nat)) 1 (Entered 1) (NothingLater 1) :=
  doNothing_fails_must _ _ _ ⟨[], false⟩ (by simp [NothingLater]) (by simp [Entered])

/-- Monday's cleaning cannot be written in after Tuesday's batch. -/
example : (run logStep ⟨[], false⟩ [1, 3, 2]).times = [3, 1] := by decide

/-! ## 211.184: records of components, containers, closures and labeling -/

/-- The record of one shipment of one lot. Two facts are needed only if they are known. -/
structure IncomingRecord where
  identityAndQuantity  : Bool
  supplierName         : Bool
  supplierLotKnown     : Bool
  supplierLotRecorded  : Bool
  receivingCode        : Bool
  receiptDate          : Bool
  otherMakerKnown      : Bool   -- the prime manufacturer is known and is not the supplier
  makerRecorded        : Bool   -- its name and location
  testResults          : Bool   -- (b)
  conclusions          : Bool   -- (b)
  rejected             : Bool
  dispositionRecorded  : Bool   -- (e) what was done with a rejected lot
  deriving Repr, DecidableEq

def IncomingRecord.ok (r : IncomingRecord) : Bool :=
  r.identityAndQuantity && r.supplierName && (!r.supplierLotKnown || r.supplierLotRecorded) &&
  r.receivingCode && r.receiptDate && (!r.otherMakerKnown || r.makerRecorded) && r.testResults &&
  r.conclusions && (!r.rejected || r.dispositionRecorded)

theorem r211_184_mustNot :
    NeverWithout (gatedStep IncomingRecord.ok) Gated.Done (Gated.Complete IncomingRecord.ok) := gated_mustNot _
theorem r211_184_must :
    DoesWhenAllowed (gatedStep IncomingRecord.ok) () Gated.Done (Gated.Complete IncomingRecord.ok) := gated_must _
theorem r211_184_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete IncomingRecord.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true, true, true, true, false, false⟩ rfl

/-- Using the lot is a separate act from completing its record. A lot goes into use only when its
record is complete AND it was not rejected; a rejected lot's complete record (with its disposition,
211.184(e)) closes the record but never lets the lot be used. -/
def IncomingRecord.usable (r : IncomingRecord) : Bool := r.ok && !r.rejected

theorem r211_184_use_mustNot :
    NeverWithout (gatedStep IncomingRecord.usable) Gated.Done (Gated.Complete IncomingRecord.usable) :=
  gated_mustNot _
theorem r211_184_use_must :
    DoesWhenAllowed (gatedStep IncomingRecord.usable) () Gated.Done (Gated.Complete IncomingRecord.usable) :=
  gated_must _
theorem r211_184_use_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete IncomingRecord.usable) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true, true, true, true, false, false⟩ rfl

/-- A rejected lot never goes into use, however complete its record. -/
theorem rejected_lot_never_used (r : IncomingRecord) (h : r.rejected = true) : r.usable = false := by
  simp [IncomingRecord.usable, h]

/-- If the firm knows who really made the material, the record says so. -/
theorem known_maker_is_recorded (r : IncomingRecord) (k : r.otherMakerKnown = true)
    (n : r.makerRecorded = false) : r.ok = false := by simp [IncomingRecord.ok, k, n]

/-- The inventory of one lot of a component, container or closure (211.184(c)). Quantities are in one
unit, such as grams. -/
structure Inventory where
  received    : Nat
  usedInLots  : Nat    -- the sum over the product lots it went into
  otherwise   : Nat    -- samples, documented waste, destroyed
  onHand      : Nat
  lotsNamed   : Bool   -- every product lot that used it is named
  differenceExplained : Bool
  deriving Repr, DecidableEq

/-- What was received equals what was used, otherwise accounted for, and still on hand. -/
def Inventory.balances (i : Inventory) : Bool := decide (i.received = i.usedInLots + i.otherwise + i.onHand)

def Inventory.ok (i : Inventory) : Bool := i.lotsNamed && (i.balances || i.differenceExplained)

/-- 211.184(c) must not: a lot's inventory record is never closed while it does not name every product
lot that used it, or while a difference has no explanation. -/
theorem r211_184_c_mustNot :
    NeverWithout (gatedStep Inventory.ok) Gated.Done (Gated.Complete Inventory.ok) := gated_mustNot _
theorem r211_184_c_must :
    DoesWhenAllowed (gatedStep Inventory.ok) () Gated.Done (Gated.Complete Inventory.ok) := gated_must _
theorem r211_184_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Inventory.ok) :=
  gated_doNothingFails _ ⟨1000, 900, 20, 80, true, false⟩ (by decide)

/-- 1,000 g received and 950 g accounted for: 50 g are missing, so the record stays open. -/
theorem missing_component_stays_open : Inventory.ok ⟨1000, 900, 20, 30, true, false⟩ = false := by decide

/-! ## 211.186: the master record -/

/-- What the master production and control record includes, 211.186(b)(1) to (9). -/
structure MasterContents where
  nameStrengthForm     : Bool   -- (1)
  activePerDose        : Bool   -- (2) and the total weight or measure of a dosage unit
  componentList        : Bool   -- (3)
  componentAmounts     : Bool   -- (4) one weight system, with any variation justified
  calculatedExcess     : Bool   -- (5)
  theoreticalWeights   : Bool   -- (6)
  theoreticalYield     : Bool   -- (7) with the limits that trigger an investigation
  containersAndLabels  : Bool   -- (8) with signed and dated specimens of the labeling
  fullInstructions     : Bool   -- (9)
  deriving Repr, DecidableEq

def MasterContents.ok (m : MasterContents) : Bool :=
  m.nameStrengthForm && m.activePerDose && m.componentList && m.componentAmounts && m.calculatedExcess &&
  m.theoreticalWeights && m.theoreticalYield && m.containersAndLabels && m.fullInstructions

theorem r211_186_b_mustNot :
    NeverWithout (gatedStep MasterContents.ok) Gated.Done (Gated.Complete MasterContents.ok) := gated_mustNot _
theorem r211_186_b_must :
    DoesWhenAllowed (gatedStep MasterContents.ok) () Gated.Done (Gated.Complete MasterContents.ok) := gated_must _
theorem r211_186_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete MasterContents.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true, true, true⟩ rfl

/-- How the master record was signed (211.186(a)). -/
structure MasterSigning where
  forThisBatchSize : Bool            -- each batch size has its own master record
  signatures       : TwoSignatures   -- who prepared it, and who independently checked it
  dated            : Bool            -- both signatures
  fullHandwritten  : Bool            -- full signatures, by hand
  deriving Repr, DecidableEq

def MasterSigning.ok (m : MasterSigning) : Bool :=
  m.forThisBatchSize && m.signatures.ok && m.dated && m.fullHandwritten

theorem r211_186_a_mustNot :
    NeverWithout (gatedStep MasterSigning.ok) Gated.Done (Gated.Complete MasterSigning.ok) := gated_mustNot _
theorem r211_186_a_must :
    DoesWhenAllowed (gatedStep MasterSigning.ok) () Gated.Done (Gated.Complete MasterSigning.ok) := gated_must _
theorem r211_186_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete MasterSigning.ok) :=
  gated_doNothingFails _ ⟨true, ⟨some 1, some 2⟩, true, true⟩ rfl

/-! ## 211.188: the batch record -/

/-- The copy of the master record that the batch is made from (211.188(a)). -/
structure MasterCopy where
  accurate : Bool
  checked  : Bool
  dated    : Bool
  signed   : Bool
  deriving Repr, DecidableEq

def MasterCopy.ok (c : MasterCopy) : Bool := c.accurate && c.checked && c.dated && c.signed

/-- 211.188(a) must not: a batch is never started from a copy that nobody checked, dated, and signed. -/
theorem r211_188_a_mustNot :
    NeverWithout (gatedStep MasterCopy.ok) Gated.Done (Gated.Complete MasterCopy.ok) := gated_mustNot _
theorem r211_188_a_must :
    DoesWhenAllowed (gatedStep MasterCopy.ok) () Gated.Done (Gated.Complete MasterCopy.ok) := gated_must _
theorem r211_188_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete MasterCopy.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- The thirteen kinds of documentation in 211.188(b). -/
structure BatchRecord where
  dates               : Bool   -- (1)
  equipment           : Bool   -- (2) major equipment and lines
  componentBatches    : Bool   -- (3)
  weights             : Bool   -- (4)
  controlResults      : Bool   -- (5)
  areaInspections     : Bool   -- (6) before and after use
  yields              : Bool   -- (7)
  labelingRecords     : Bool   -- (8) with specimens or copies of all labeling used
  containerDescribed  : Bool   -- (9)
  samplingPerformed   : Bool   -- (10)
  peopleIdentified    : Bool   -- (11) who did and who checked each significant step
  investigations      : Bool   -- (12) any made under 211.192
  packageExaminations : Bool   -- (13) under 211.134
  deriving Repr, DecidableEq

def BatchRecord.ok (b : BatchRecord) : Bool :=
  b.dates && b.equipment && b.componentBatches && b.weights && b.controlResults && b.areaInspections &&
  b.yields && b.labelingRecords && b.containerDescribed && b.samplingPerformed && b.peopleIdentified &&
  b.investigations && b.packageExaminations

/-- 211.188(b) must not: a batch record never goes to the quality control unit for approval with any of
the thirteen missing. -/
theorem r211_188_b_mustNot :
    NeverWithout (gatedStep BatchRecord.ok) Gated.Done (Gated.Complete BatchRecord.ok) := gated_mustNot _
theorem r211_188_b_must :
    DoesWhenAllowed (gatedStep BatchRecord.ok) () Gated.Done (Gated.Complete BatchRecord.ok) := gated_must _
theorem r211_188_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete BatchRecord.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true, true, true, true, true, true, true⟩ rfl

/-! ## 211.194: laboratory records -/

/-- The record of one test, 211.194(a)(1) to (8). -/
structure TestRecord where
  sampleDescribed   : Bool            -- (1) source, quantity, lot, date taken, date received
  methodStated      : Bool            -- (2)
  sampleWeighed     : Bool            -- (3) where appropriate
  allDataKept       : Bool            -- (4) every graph, chart and spectrum, passing or not
  calculations      : Bool            -- (5)
  resultsCompared   : Bool            -- (6)
  testDatesRecorded : Bool            -- (7)
  signatures        : TwoSignatures   -- (7) who tested, (8) who reviewed the original records
  /- ProvenGMP baseline: a result set aside keeps its place in the record, with the basis. -/
  resultInvalidated : Bool            -- an earlier result in this record was invalidated
  invalidationBasis : Bool            -- the documented assignable cause, approved by the quality control unit
  /- ProvenGMP baseline: an outside laboratory counts only with three safeguards. -/
  outsideLab        : Bool            -- the test was done by a third-party laboratory
  labQualified      : Bool            -- the firm has qualified that laboratory
  qualityAgreement  : Bool            -- a written quality agreement is in place with it
  rawDataAccess     : Bool            -- the quality control unit can see its raw data and records
  deriving Repr, DecidableEq

def TestRecord.ok (t : TestRecord) : Bool :=
  t.sampleDescribed && t.methodStated && t.sampleWeighed && t.allDataKept && t.calculations &&
  t.resultsCompared && t.testDatesRecorded && t.signatures.ok &&
  (!t.resultInvalidated || t.invalidationBasis) &&
  (!t.outsideLab || (t.labQualified && t.qualityAgreement && t.rawDataAccess))

/-- 211.194(a) must not: a test result is never reported from an incomplete record, or before a second
person has reviewed the original data. -/
theorem r211_194_a_mustNot :
    NeverWithout (gatedStep TestRecord.ok) Gated.Done (Gated.Complete TestRecord.ok) := gated_mustNot _
theorem r211_194_a_must :
    DoesWhenAllowed (gatedStep TestRecord.ok) () Gated.Done (Gated.Complete TestRecord.ok) := gated_must _

private def goodTest : TestRecord :=
  { sampleDescribed := true, methodStated := true, sampleWeighed := true, allDataKept := true,
    calculations := true, resultsCompared := true, testDatesRecorded := true,
    signatures := ⟨some 1, some 2⟩, resultInvalidated := false, invalidationBasis := false,
    outsideLab := false, labQualified := false, qualityAgreement := false, rawDataAccess := false }

theorem r211_194_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete TestRecord.ok) :=
  gated_doNothingFails _ goodTest rfl

/-- A record that leaves out a run the analyst did not like is not complete. -/
theorem hidden_run_is_incomplete (t : TestRecord) (h : t.allDataKept = false) : t.ok = false := by
  simp [TestRecord.ok, h]

/-- D3: a record in which a result was set aside without a documented, approved basis is not
complete, so no result is reported from it. -/
theorem invalidation_needs_basis (t : TestRecord) (h : t.resultInvalidated = true)
    (n : t.invalidationBasis = false) : t.ok = false := by
  simp [TestRecord.ok, h, n]

/-- D7: a result from an outside laboratory counts only when the firm qualified the laboratory, has a
written quality agreement with it, and its quality control unit can see the raw data. -/
theorem outside_lab_needs_safeguards (t : TestRecord) (h : t.outsideLab = true) :
    t.ok = true → t.labQualified = true ∧ t.qualityAgreement = true ∧ t.rawDataAccess = true := by
  intro ok
  simp [TestRecord.ok, h] at ok
  simp_all

/-- An outside laboratory with all three safeguards is accepted, so the rule does not ban outsourcing. -/
theorem qualified_outside_lab_counts :
    TestRecord.ok { goodTest with outsideLab := true, labQualified := true, qualityAgreement := true,
                                  rawDataAccess := true } = true := rfl

/-- What the record says about the method (211.194(a)(2)). -/
structure MethodStatement where
  validationLocated : Bool   -- where the accuracy and reliability data are
  recognizedSource  : Bool   -- or the method is in the CURRENT revision of the USP or NF, in AOAC's
                             -- Book of Methods, or in an approved application (an old revision does not count)
  modified          : Bool
  verifiedInUse     : Bool   -- shown suitable under actual conditions of use
  deriving Repr, DecidableEq

def MethodStatement.ok (m : MethodStatement) : Bool :=
  (m.validationLocated || (m.recognizedSource && !m.modified)) && m.verifiedInUse

theorem r211_194_a2_mustNot :
    NeverWithout (gatedStep MethodStatement.ok) Gated.Done (Gated.Complete MethodStatement.ok) := gated_mustNot _
theorem r211_194_a2_must :
    DoesWhenAllowed (gatedStep MethodStatement.ok) () Gated.Done (Gated.Complete MethodStatement.ok) := gated_must _
theorem r211_194_a2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete MethodStatement.ok) :=
  gated_doNothingFails _ ⟨false, true, false, true⟩ rfl

/-- A book method is still verified in the laboratory that uses it. -/
theorem book_method_needs_verification : MethodStatement.ok ⟨false, true, false, false⟩ = false := rfl
/-- A book method that was changed needs its own data. -/
theorem modified_book_method_needs_data : MethodStatement.ok ⟨false, true, true, true⟩ = false := rfl

/-- The record of a change to an established method (211.194(b)). -/
structure MethodChange where
  reason        : Bool
  atLeastAsGood : Bool   -- data show results at least as accurate and reliable
  deriving Repr, DecidableEq

def MethodChange.ok (m : MethodChange) : Bool := m.reason && m.atLeastAsGood

theorem r211_194_b_mustNot :
    NeverWithout (gatedStep MethodChange.ok) Gated.Done (Gated.Complete MethodChange.ok) := gated_mustNot _
theorem r211_194_b_must :
    DoesWhenAllowed (gatedStep MethodChange.ok) () Gated.Done (Gated.Complete MethodChange.ok) := gated_must _
theorem r211_194_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete MethodChange.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-- The supporting records a result rests on, 211.194(c) to (e). -/
structure SupportingRecords where
  standardsAndReagents : Bool   -- (c) testing and standardization
  calibration          : Bool   -- (d) periodic calibration of instruments
  stability            : Bool   -- (e) all stability testing
  deriving Repr, DecidableEq

def SupportingRecords.ok (s : SupportingRecords) : Bool := s.standardsAndReagents && s.calibration && s.stability

theorem r211_194_c_mustNot :
    NeverWithout (gatedStep SupportingRecords.ok) Gated.Done (Gated.Complete SupportingRecords.ok) := gated_mustNot _
theorem r211_194_c_must :
    DoesWhenAllowed (gatedStep SupportingRecords.ok) () Gated.Done (Gated.Complete SupportingRecords.ok) :=
  gated_must _
theorem r211_194_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SupportingRecords.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-! ## 211.198: complaints -/

/-- One complaint. It does not matter whether it came in writing or by telephone. -/
structure Complaint where
  recorded           : Bool   -- product, strength, lot, name, nature, and reply, where known
  possibleFailure    : Bool   -- the product may have failed a specification
  qcuReviewed        : Bool   -- reviewed by the quality control unit
  adverseEventCheck  : Bool   -- reviewed for a serious and unexpected adverse drug experience
  investigated       : Bool
  findingsRecorded   : Bool   -- findings and follow-up, when investigated
  reasonAndName      : Bool   -- when not investigated: why not, and who decided
  deriving Repr, DecidableEq

/-- The strict reading (D0): the quality control unit reviews EVERY complaint, so a complaint wrongly
sorted as "no possible failure" still reaches it. -/
def Complaint.ok (c : Complaint) : Bool :=
  c.recorded && c.qcuReviewed && (!c.possibleFailure || c.qcuReviewed) && c.adverseEventCheck &&
  (if c.investigated then c.findingsRecorded else c.reasonAndName)

/-- Even a complaint sorted as "no possible failure" stays open until the quality control unit has
reviewed it. -/
theorem every_complaint_reaches_qcu (c : Complaint) (n : c.qcuReviewed = false) : c.ok = false := by
  simp [Complaint.ok, n]

/-- The designated complaint file (211.198(b)): one file designated for drug product complaints, kept at
the establishment where the product was made, processed or packed, or at another facility where its
written records are readily available for inspection at that other facility. -/
structure ComplaintFile where
  designated          : Bool   -- a file designated for drug product complaints
  atMakingSite        : Bool   -- where the product involved was manufactured, processed or packed
  atOtherFacility     : Bool
  availableThere      : Bool   -- readily available for inspection at that other facility
  deriving Repr, DecidableEq

def ComplaintFile.ok (f : ComplaintFile) : Bool :=
  f.designated && (f.atMakingSite || (f.atOtherFacility && f.availableThere))

/-- 211.198(b) must not: a complaint record is never filed outside the designated file, nor at another
facility where it is not readily available for inspection. -/
theorem r211_198_file_mustNot :
    NeverWithout (gatedStep ComplaintFile.ok) Gated.Done (Gated.Complete ComplaintFile.ok) := gated_mustNot _
theorem r211_198_file_must :
    DoesWhenAllowed (gatedStep ComplaintFile.ok) () Gated.Done (Gated.Complete ComplaintFile.ok) := gated_must _
theorem r211_198_file_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ComplaintFile.ok) :=
  gated_doNothingFails _ ⟨true, false, true, true⟩ rfl

/-- 211.198(b), OTC products without expiration dating, read strictly (D0): a complaint record is kept
until 36 months after distribution or 12 months after the complaint came in, whichever is later
(months counted from a common start). The second date goes beyond the regulation's words. -/
def otcComplaintKeepUntil (distributedMonth receivedMonth : Nat) : Nat :=
  max (distributedMonth + 36) (receivedMonth + 12)

/-- Never earlier than three years after distribution, nor than a year after the complaint. -/
theorem otc_complaint_kept_long_enough (d c : Nat) :
    d + 36 ≤ otcComplaintKeepUntil d c ∧ c + 12 ≤ otcComplaintKeepUntil d c := by
  unfold otcComplaintKeepUntil; omega

/-- A complaint that arrives 35 months after distribution is still kept a full year, to month 47. -/
example : otcComplaintKeepUntil 0 35 = 47 := by decide

/-- A file at another facility counts, but only where an inspector can read it there. -/
theorem other_facility_needs_availability : ComplaintFile.ok ⟨true, false, true, false⟩ = false := rfl

/-- 211.198 must not: a complaint is never closed without its record, its reviews, and either the
findings of an investigation or the reason there was none. -/
theorem r211_198_mustNot :
    NeverWithout (gatedStep Complaint.ok) Gated.Done (Gated.Complete Complaint.ok) := gated_mustNot _
theorem r211_198_must :
    DoesWhenAllowed (gatedStep Complaint.ok) () Gated.Done (Gated.Complete Complaint.ok) := gated_must _
theorem r211_198_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Complaint.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, false⟩ rfl

/-- "No investigation needed" with no reason and no name does not close a complaint. -/
theorem no_reason_no_closing (c : Complaint) (i : c.investigated = false) (n : c.reasonAndName = false) :
    c.ok = false := by simp [Complaint.ok, i, n]
/-- A complaint about a possible failure that the quality control unit has not seen stays open. -/
theorem failure_needs_qcu (c : Complaint) (p : c.possibleFailure = true) (n : c.qcuReviewed = false) :
    c.ok = false := by simp [Complaint.ok, p, n]

end GmpRules.Part211.Records
