import GmpRules.Core

/-!
# The lot-release chain: 21 CFR 211.22(a), 211.84, 211.115(b), 211.142, 211.165 and 211.192 together

Several sections of Part 211 decide when material may move from quarantine to use or to the market:

* **211.84**: incoming lots of components, containers and closures are held until sampled,
  tested (or, for containers and closures only, examined by visual identification with an accepted
  supplier certificate of testing, 211.84(d)(3)), and released by the quality control unit (QCU);
  failures are rejected.
* **211.165**: each batch of drug product needs a lab determination that it conforms to final
  specifications before release; failures are rejected; reprocessed material must meet
  specifications again before use.
* **211.115(b)**: reprocessing happens only with the QCU's review and approval.
* **211.192**: the QCU reviews and approves production and control records before a batch is
  released or distributed; unexplained discrepancies are investigated, in writing, with
  conclusions and follow-up, and the investigation reaches associated batches.
* **211.22(a)**: only the QCU approves or rejects, for every one of the seven kinds of item the
  regulation lists.
* **211.142(a)** with the ProvenGMP baseline: nothing ships until the QCU released it.

This file builds **one** model that obeys all of them at the same time. That is the point: it
proves the sections do not contradict each other, and every requirement is a pair, a
"must not" and a "must", so the do-nothing warehouse cannot pass.
-/

namespace GmpRules.Part211.LotRelease
open GmpRules

/-- Where a lot is in its life. -/
inductive Status where
  | quarantine
  | released
  | rejected
  | distributed
  deriving Repr, DecidableEq

/-- The seven kinds of item 211.22(a) names, one constructor each, so none can be left out.
Labels are part of labeling (FD&C Act 201(m)). Definitions follow 210.3 where it has one:
component (210.3(b)(3)), in-process material (210.3(b)(9)), drug product (210.3(b)(4)). -/
inductive Kind where
  | component
  | container        -- drug product container
  | closure
  | inProcess        -- in-process material
  | packaging        -- packaging material
  | labeling         -- labeling, including labels
  | drugProduct
  deriving Repr, DecidableEq

/-- Every kind, listed once. -/
def Kind.all : List Kind :=
  [.component, .container, .closure, .inProcess, .packaging, .labeling, .drugProduct]

/-- The list really is every kind: dropping a kind from the model, or from the list, fails the build. -/
theorem Kind.all_complete (k : Kind) : k ∈ Kind.all := by cases k <;> decide

theorem Kind.all_seven : Kind.all.length = 7 := by decide

/-- 211.84 covers components, drug product containers and closures. -/
def Kind.isIncoming : Kind → Bool
  | .component | .container | .closure => true
  | _ => false

/-- 211.84(d)(3) lets a supplier's certificate of testing stand in for the manufacturer's own testing
of containers and closures only. Components are tested under 211.84(d)(1)-(2). -/
def Kind.certRouteOpen : Kind → Bool
  | .container | .closure => true
  | _ => false

/-- What an investigation record says (211.192). -/
structure InvRecord where
  conclusions      : Bool   -- the record states conclusions
  followUp         : Bool   -- the record states follow-up
  coversAssociated : Bool   -- it reaches the other batches associated with the failure
  deriving Repr, DecidableEq

/-- A record is complete only when all three are there. -/
def InvRecord.complete (r : InvRecord) : Bool := r.conclusions && r.followUp && r.coversAssociated

/-- The kinds of investigation that can be open on a lot. ProvenGMP baseline:
**any** open investigation blocks release by the quality control unit, not only the 211.192
discrepancy investigation. -/
inductive InvKind where
  | oos          -- an out-of-specification result
  | deviation    -- a departure from a procedure or the master record
  | complaint    -- a complaint that may implicate the lot
  | other
  deriving Repr, DecidableEq

/-- Everything the rules need to know about one lot. -/
structure Lot where
  kind                : Kind
  status              : Status
  sampled             : Bool          -- 211.84(a)-(c): representative samples taken
  tested              : Bool          -- a lab determination exists
  meetsSpec           : Bool          -- the LATEST determination conforms
  identityTested      : Bool          -- 211.84(d)(1): at least one PASSING identity test
  recordsReviewed     : Bool          -- 211.192: QCU reviewed and approved the records
  discrepancy         : Bool          -- 211.192: an unexplained discrepancy or failure was found
  investigationClosed : Bool          -- its investigation is closed
  record              : Option InvRecord
  decidedBy           : Option Role   -- who released or rejected it
  -- Added for the ProvenGMP baseline:
  openInvestigations   : List InvKind := []   -- every investigation still open on this lot
  resultCount          : Nat := 0             -- how many lab determinations exist (211.165)
  resultsOnRecord      : Nat := 0             -- how many of them the release record shows
  basisRecorded        : Bool := false        -- the written basis for deciding on the latest result
  standingFailures     : Nat := 0             -- failing (OOS) results not invalidated, one by one
  invalidatedFailures  : Nat := 0             -- failing results the QCU invalidated on a documented cause
  failuresBeforeReprocess : Nat := 0          -- failures on the material before it was reprocessed (kept)
  reprocessCount       : Nat := 0             -- times reprocessed, each with QCU approval (211.115(b))
  -- 211.84(a) "sampled, tested, or examined, as appropriate", with what is appropriate set by
  -- 211.84(d)(3) (D9: the regulation's own route stays, with the conditions it attaches):
  supplierCertAccepted : Bool := false        -- a supplier's certificate of testing for this lot was accepted
                                              -- under 211.84(d)(3), with the supplier's results validated at
                                              -- appropriate intervals (S211_84.InLieu)
  examined             : Bool := false        -- the manufacturer's visual identification of the lot was done
  deriving Repr

/-- What can happen to a lot. -/
inductive Event where
  | sample
  | testResult (identity : Bool) (pass : Bool)
  | reviewRecords (who : Role)
  | flagDiscrepancy
  | closeInvestigation (r : InvRecord)
  | release (who : Role)
  | reject (who : Role)
  | distribute
  | reprocess (who : Role)                           -- 211.115(b): needs the QCU's review and approval
  | openInvestigation (k : InvKind)                  -- an OOS, deviation, complaint ... is opened
  | closeInvestigationOf (k : InvKind) (r : InvRecord)
  | documentResults (who : Role) (basis : Bool)      -- the release record shows every result + basis
  | invalidateFailure (who : Role) (assignableCause : Bool)  -- ONE OOS invalidated on a documented cause
  | examine (pass : Bool)                            -- 211.84(a): an examination result
  deriving Repr

/-- A discrepancy that is still being investigated. -/
def Lot.openDiscrepancy (l : Lot) : Bool := l.discrepancy && !l.investigationClosed

/-- The examination route of 211.84(a) is open to this lot: it is a container or closure lot, and
a supplier's certificate of testing for it was accepted under 211.84(d)(3). Only then does the
manufacturer's examination (at least a visual identification) stand in for its own testing. -/
def Lot.examinationRoute (l : Lot) : Bool := l.kind.certRouteOpen && l.supplierCertAccepted

/-- A determination exists: a lab test, or, where the examination route is open, an examination
(211.84(a), "tested, or examined, as appropriate", read with 211.84(d)(3)). -/
def Lot.determined (l : Lot) : Bool := l.tested || (l.examinationRoute && l.examined)

/-- Everything that must be true before release. Each line cites the requirement it carries. -/
def ReadyToRelease (l : Lot) : Prop :=
  l.status = .quarantine ∧
  l.determined = true ∧ l.meetsSpec = true ∧                              -- 211.84(a),(e); 211.165(a)
  (l.kind.isIncoming = true → l.sampled = true) ∧                         -- 211.84(a),(b)
  (l.kind = .component → l.identityTested = true) ∧                       -- 211.84(d)(1)
  (l.kind = .drugProduct → l.recordsReviewed = true) ∧                    -- 211.192
  l.openDiscrepancy = false ∧                                             -- 211.192
  l.openInvestigations = [] ∧                    -- D1: ANY open investigation blocks release
  (l.resultCount ≥ 2 →                           -- D3: after a retest, the record
    l.resultsOnRecord = l.resultCount ∧ l.basisRecorded = true) ∧  -- shows every result and the basis
  l.standingFailures = 0                         -- D3: every OOS stands unless invalidated, one by one

instance (l : Lot) : Decidable (ReadyToRelease l) := by unfold ReadyToRelease; infer_instance

/-- Ready to ship (211.142(a) with D1 and D2, 211.165(f) with D3): released, nothing open on it, its
latest result conforms, and no failing result on it stands (finding F6: a lot that fails after
release ships only once the quality control unit invalidated that failure on a documented cause and
a conforming result is the latest; otherwise it is held and rejected). -/
def ReadyToShip (l : Lot) : Prop :=
  l.status = .released ∧ l.openInvestigations = [] ∧ l.openDiscrepancy = false ∧
  l.meetsSpec = true ∧ l.standingFailures = 0

instance (l : Lot) : Decidable (ReadyToShip l) := by unfold ReadyToShip; infer_instance

/-- The reference model: one way of running a warehouse that obeys every rule in this file. -/
def step (l : Lot) : Event → Lot
  | .sample => { l with sampled := true }
  | .testResult identity pass =>
      { l with tested := true, meetsSpec := pass,
               -- only a PASSING identity test counts as the identity test (211.84(d)(1))
               identityTested := l.identityTested || (identity && pass),
               resultCount := l.resultCount + 1, basisRecorded := false,
               -- a failing result stands on the record and opens an OOS investigation (decision D3)
               standingFailures := if pass then l.standingFailures else l.standingFailures + 1,
               openInvestigations := if pass then l.openInvestigations else .oos :: l.openInvestigations,
               -- a failing result on material already released is a discrepancy (211.192)
               discrepancy := l.discrepancy || (!pass && l.status != .quarantine && l.status != .rejected),
               investigationClosed := l.investigationClosed && (pass || l.status == .quarantine || l.status == .rejected) }
  | .reviewRecords who =>
      if who = .qualityControlUnit then { l with recordsReviewed := true } else l
  | .flagDiscrepancy => { l with discrepancy := true, investigationClosed := false }
  | .closeInvestigation r =>
      if l.discrepancy = true ∧ r.complete = true
      then { l with investigationClosed := true, record := some r } else l
  | .release who =>
      if who = .qualityControlUnit ∧ ReadyToRelease l
      then { l with status := .released, decidedBy := some .qualityControlUnit } else l
  | .reject who =>
      -- the QCU may reject a lot in quarantine, or put a released lot that has not shipped back
      -- on hold by rejecting it (a released lot is never beyond the QCU's reach before it ships)
      if who = .qualityControlUnit ∧ (l.status = .quarantine ∨ l.status = .released)
      then { l with status := .rejected, decidedBy := some .qualityControlUnit } else l
  | .distribute =>
      if ReadyToShip l then { l with status := .distributed } else l
  | .reprocess who =>
      -- 211.115(b): QCU approval; and (strict choice, D0) not while an investigation is open,
      -- whether one on the list or the 211.192 discrepancy investigation (finding F63), since
      -- until the cause is known nobody can be sure reprocessing fixes it
      if who = .qualityControlUnit ∧ l.status = .rejected ∧ l.openInvestigations = [] ∧
         l.openDiscrepancy = false
      then { l with status := .quarantine, tested := false, meetsSpec := false, examined := false,
                    recordsReviewed := false, decidedBy := none,
                    -- reprocessed material is judged on new results; the old failures stay on
                    -- the record (resultCount and failuresBeforeReprocess), and every result must
                    -- still appear on the release record (D3)
                    failuresBeforeReprocess := l.failuresBeforeReprocess + l.standingFailures,
                    standingFailures := 0, reprocessCount := l.reprocessCount + 1 }
      else l
  | .openInvestigation k => { l with openInvestigations := k :: l.openInvestigations }
  | .closeInvestigationOf k r =>
      if k ∈ l.openInvestigations ∧ r.complete = true
      then { l with openInvestigations := l.openInvestigations.erase k } else l
  | .documentResults who basis =>
      if who = .qualityControlUnit
      then { l with resultsOnRecord := l.resultCount, basisRecorded := basis } else l
  | .invalidateFailure who cause =>
      if who = .qualityControlUnit ∧ cause = true ∧ l.standingFailures > 0
      then { l with standingFailures := l.standingFailures - 1,
                    invalidatedFailures := l.invalidatedFailures + 1 } else l
  | .examine pass =>
      -- an examination counts only where the examination route is open (211.84(a), D9); a result
      -- from it is handled like a test result: a failure stands and opens an OOS investigation (D3)
      if l.examinationRoute = true
      then { l with examined := true, meetsSpec := pass,
                    resultCount := l.resultCount + 1, basisRecorded := false,
                    standingFailures := if pass then l.standingFailures else l.standingFailures + 1,
                    openInvestigations := if pass then l.openInvestigations else .oos :: l.openInvestigations,
                    discrepancy := l.discrepancy || (!pass && l.status != .quarantine && l.status != .rejected),
                    investigationClosed := l.investigationClosed && (pass || l.status == .quarantine || l.status == .rejected) }
      else l

/-- A fresh lot, just received or just made. -/
def fresh (k : Kind) : Lot :=
  { kind := k, status := .quarantine, sampled := false, tested := false, meetsSpec := false,
    identityTested := false, recordsReviewed := false, discrepancy := false,
    investigationClosed := false, record := none, decidedBy := none }

/-- Released, or already shipped. -/
def Released (l : Lot) : Prop := l.status = .released ∨ l.status = .distributed

/-! ## The master "must not": nothing is released unless it was ready -/

theorem never_released_unless_ready : NeverWithout step Released ReadyToRelease := by
  intro l e notRel nowRel
  unfold Released at notRel nowRel
  cases e
  case release who =>
      simp only [step] at nowRel
      split at nowRel
      · next h => exact h.2
      · exact absurd nowRel notRel
  case distribute =>
      simp only [step] at nowRel
      split at nowRel
      · next h => exact absurd (Or.inl h.1) notRel
      · exact absurd nowRel notRel
  all_goals (simp only [step] at nowRel; (try split at nowRel) <;> simp_all)

/-- Projection helper: any part of "ready" is itself a "must not". -/
theorem never_released_unless {P : Lot → Prop} (h : ∀ l, ReadyToRelease l → P l) :
    NeverWithout step Released P := by
  intro l e notRel nowRel
  exact h l (never_released_unless_ready l e notRel nowRel)

/-! ## 211.84: incoming components, containers and closures -/

/-- 211.84(a) must not: an incoming lot (component, container or closure) is never released
before it is sampled and either tested, or, for a container or closure only, examined (at least a
visual identification) with a supplier's certificate of testing accepted under 211.84(d)(3) (the
regulation's own second route with its conditions, D9). -/
theorem r211_84_a_mustNot :
    NeverWithout step Released (fun l => l.kind.isIncoming = true →
      l.sampled = true ∧ (l.tested = true ∨
        (l.kind.certRouteOpen = true ∧ l.supplierCertAccepted = true ∧ l.examined = true))) :=
  never_released_unless (fun l h k => ⟨h.2.2.2.1 k, by
    have hd := h.2.1
    simp [Lot.determined, Lot.examinationRoute] at hd
    simpa [and_assoc] using hd⟩)

/-- 211.84(a): an examination counts only for a container or closure lot with an accepted supplier
certificate; anywhere else it changes nothing. -/
theorem examination_counts_only_when_named (l : Lot) (p : Bool) (h : l.examinationRoute = false) :
    step l (.examine p) = l := by
  simp [step, h]

/-- A component lot is never released on examination: with or without a supplier certificate, it
needs a test (211.84(d)(1)-(2)). -/
theorem component_never_released_on_examination :
    NeverWithout step Released (fun l => l.kind = .component → l.tested = true) :=
  never_released_unless (fun l h k => by
    have hd := h.2.1
    simp [Lot.determined, Lot.examinationRoute, Kind.certRouteOpen, k] at hd
    exact hd)

/-- 211.84(a) with (d)(3): a container lot with an accepted supplier certificate is sampled, passes
its visual identification, and is released by the QCU. -/
example : (run step { fresh .container with supplierCertAccepted := true }
    [.sample, .examine true, .release .qualityControlUnit]).status = .released := by
  decide

/-- The same container lot with no accepted certificate: an examination alone does not count, and
it stays held until it is tested. -/
example : (run step (fresh .container)
    [.sample, .examine true, .release .qualityControlUnit]).status = .quarantine := by
  decide

/-- A component lot with a certificate still cannot be released on an examination. -/
example : (run step { fresh .component with supplierCertAccepted := true }
    [.sample, .examine true, .release .qualityControlUnit]).status = .quarantine := by
  decide

/-- A failing examination stands like a failing test (D3): the lot stays held. -/
example : (run step { fresh .closure with supplierCertAccepted := true }
    [.sample, .examine false, .examine true, .release .qualityControlUnit]).status = .quarantine := by
  decide

/-- 211.84(a) must: once an incoming lot is ready, the QCU's release actually releases it. -/
theorem r211_84_a_must :
    DoesWhenAllowed step (.release .qualityControlUnit) Released ReadyToRelease := by
  intro l ready _
  simp [step, ready, Released]

/-- 211.84(a) the trap: a warehouse that never releases anything fails the "must". -/
theorem r211_84_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.release .qualityControlUnit) Released ReadyToRelease :=
  doNothing_fails_must _ _ _
    { kind := .component, status := .quarantine, sampled := true, tested := true, meetsSpec := true,
      identityTested := true, recordsReviewed := false, discrepancy := false,
      investigationClosed := false, record := none, decidedBy := none }
    (by decide) (by simp [Released])

/-- 211.84(a) with D1: an incoming lot is never released while any investigation on it is open. -/
theorem r211_84_a_openInvestigation_mustNot :
    NeverWithout step Released (fun l => l.kind.isIncoming = true → l.openInvestigations = []) :=
  never_released_unless (fun _ h _ => h.2.2.2.2.2.2.2.1)

/-- 211.84(d)(1) must not: no component lot is released without at least one passing identity test. -/
theorem r211_84_d1_mustNot :
    NeverWithout step Released (fun l => l.kind = .component → l.identityTested = true) :=
  never_released_unless (fun _ h k => h.2.2.2.2.1 k)

/-- Has had a passing identity test. -/
def IdentityTested (l : Lot) : Prop := l.identityTested = true

/-- 211.84(d)(1) must: a passing identity test result is recorded on the lot. -/
theorem r211_84_d1_must :
    DoesWhenAllowed step (.testResult true true) IdentityTested (fun _ => True) := by
  intro l _ _
  simp [step, IdentityTested]

theorem r211_84_d1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.testResult true true) IdentityTested (fun _ => True) :=
  doNothing_fails_must _ _ _ (fresh .component) trivial (by simp [IdentityTested, fresh])

/-- A failed identity test is not the identity test: it leaves the lot without one. -/
theorem failed_identity_test_does_not_count (l : Lot) (h : l.identityTested = false) :
    (step l (.testResult true false)).identityTested = false := by
  simp [step, h]

/-- 211.84(e) must not: a lot whose latest result fails specification is never released. -/
theorem r211_84_e_mustNot : NeverWithout step Released (fun l => l.meetsSpec = true) :=
  never_released_unless (fun _ h => h.2.2.1)

/-- A lot that is in quarantine, tested, and failing. -/
def FailingInQuarantine (l : Lot) : Prop :=
  l.status = .quarantine ∧ l.tested = true ∧ l.meetsSpec = false

/-- Rejected. -/
def Rejected (l : Lot) : Prop := l.status = .rejected

/-- 211.84(e) must: a failing lot in quarantine is rejected when the QCU rejects it. -/
theorem r211_84_e_must :
    DoesWhenAllowed step (.reject .qualityControlUnit) Rejected FailingInQuarantine := by
  intro l h _
  simp [step, h.1, Rejected]

theorem r211_84_e_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.reject .qualityControlUnit) Rejected FailingInQuarantine :=
  doNothing_fails_must _ _ _
    { kind := .component, status := .quarantine, sampled := true, tested := true, meetsSpec := false,
      identityTested := true, recordsReviewed := false, discrepancy := false,
      investigationClosed := false, record := none, decidedBy := none }
    (by simp [FailingInQuarantine]) (by simp [Rejected])

/-! ## 211.165: drug product testing and release for distribution -/

/-- 211.165(a) must not: no batch of drug product is released without a lab determination (a test;
the examination route of 211.84(a) is never open to drug product) that it conforms. -/
theorem r211_165_a_mustNot :
    NeverWithout step Released (fun l => (l.kind = .drugProduct → l.tested = true) ∧ l.meetsSpec = true) :=
  never_released_unless (fun l h => ⟨fun k => by
    have hd := h.2.1
    simp [Lot.determined, Lot.examinationRoute, Kind.certRouteOpen, k] at hd
    exact hd, h.2.2.1⟩)

/-- 211.165(a) must: a conforming, reviewed batch is released by the QCU. -/
theorem r211_165_a_must :
    DoesWhenAllowed step (.release .qualityControlUnit) Released ReadyToRelease :=
  r211_84_a_must

theorem r211_165_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.release .qualityControlUnit) Released ReadyToRelease :=
  doNothing_fails_must _ _ _
    { kind := .drugProduct, status := .quarantine, sampled := true, tested := true, meetsSpec := true,
      identityTested := true, recordsReviewed := true, discrepancy := false,
      investigationClosed := false, record := none, decidedBy := none }
    (by decide) (by simp [Released])

/-- 211.165(f) must not: a failing batch is never released (same proof as 211.84(e)). -/
theorem r211_165_f_mustNot : NeverWithout step Released (fun l => l.meetsSpec = true) :=
  r211_84_e_mustNot

/-- 211.165(f) must: a failing batch is rejected. -/
theorem r211_165_f_must :
    DoesWhenAllowed step (.reject .qualityControlUnit) Rejected FailingInQuarantine :=
  r211_84_e_must

theorem r211_165_f_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.reject .qualityControlUnit) Rejected FailingInQuarantine :=
  r211_84_e_doNothingFails

/-- 211.165(f) "reprocessed material must meet appropriate standards ... prior to acceptance":
reprocessing (approved by the QCU) sends the lot back to quarantine with no passing result, so it
must be tested again before the master "must not" lets it out. -/
theorem r211_165_f_reprocess_retests (l : Lot) (h : l.status = .rejected) (h2 : l.openInvestigations = [])
    (h3 : l.openDiscrepancy = false) :
    (step l (.reprocess .qualityControlUnit)).status = .quarantine ∧
    (step l (.reprocess .qualityControlUnit)).tested = false ∧
    (step l (.reprocess .qualityControlUnit)).meetsSpec = false := by
  simp [step, h, h2, h3]

/-- Back to quarantine after reprocessing. -/
def InQuarantine (l : Lot) : Prop := l.status = .quarantine

/-- Rejected, and no investigation on it is still open: none on the list, and no open 211.192
discrepancy investigation. -/
def ReadyToReprocess (l : Lot) : Prop :=
  l.status = .rejected ∧ l.openInvestigations = [] ∧ l.openDiscrepancy = false

/-- 211.165(f) with 211.115(b) must (reprocessing is allowed): the QCU can approve reprocessing
of a rejected lot whose investigations are closed, which returns it to quarantine. -/
theorem r211_165_f_reprocess_must :
    DoesWhenAllowed step (.reprocess .qualityControlUnit) InQuarantine ReadyToReprocess := by
  intro l h _
  simp [step, h.1, h.2.1, h.2.2, InQuarantine]

theorem r211_165_f_reprocess_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.reprocess .qualityControlUnit) InQuarantine ReadyToReprocess :=
  doNothing_fails_must _ _ _
    { kind := .drugProduct, status := .rejected, sampled := true, tested := true, meetsSpec := false,
      identityTested := true, recordsReviewed := true, discrepancy := false,
      investigationClosed := false, record := none, decidedBy := some .qualityControlUnit }
    (by simp [ReadyToReprocess, Lot.openDiscrepancy]) (by simp [InQuarantine])

/-- 211.115(b), strict choice (D0): no reprocessing while an investigation on the lot is open. -/
theorem no_reprocess_while_investigation_open (l : Lot) (h : l.openInvestigations ≠ []) :
    step l (.reprocess .qualityControlUnit) = l := by
  simp [step, h]

/-- 211.115(b), strict choice (D0), finding F63: no reprocessing while the 211.192 discrepancy
investigation on the lot is open either. -/
theorem no_reprocess_while_discrepancy_open (l : Lot) (h : l.openDiscrepancy = true) :
    step l (.reprocess .qualityControlUnit) = l := by
  simp [step, h]

/-- Finding F63's path, closed: a discrepancy is flagged, the QCU rejects the lot, and reprocessing
does nothing while the discrepancy investigation is open; once it is closed, the lot is reprocessed. -/
example : (run step (fresh .drugProduct)
    [.flagDiscrepancy, .reject .qualityControlUnit, .reprocess .qualityControlUnit]).status = .rejected := by
  decide

example : (run step (fresh .drugProduct)
    [.flagDiscrepancy, .reject .qualityControlUnit,
     .closeInvestigation { conclusions := true, followUp := true, coversAssociated := true },
     .reprocess .qualityControlUnit]).status = .quarantine := by
  decide

/-! ## 211.115(b): no reprocessing without the QCU's review and approval -/

/-- 211.115(b) must not: reprocessing by anyone other than the QCU changes nothing. -/
theorem r211_115_b_mustNot (l : Lot) (who : Role) (h : who ≠ .qualityControlUnit) :
    step l (.reprocess who) = l := by
  simp [step, h]

/-- Reprocessing keeps the history: the failures before it stay counted and every result stays
in the result count the release record must show (D3). -/
theorem reprocess_keeps_history (l : Lot) :
    (step l (.reprocess .qualityControlUnit)).resultCount = l.resultCount ∧
    (step l (.reprocess .qualityControlUnit)).failuresBeforeReprocess ≥ l.failuresBeforeReprocess := by
  simp only [step]; split <;> simp

/-! ## 211.192: production record review and investigations -/

/-- 211.192 must not: no drug product batch is released before the QCU reviewed and approved its records. -/
theorem r211_192_review_mustNot :
    NeverWithout step Released (fun l => l.kind = .drugProduct → l.recordsReviewed = true) :=
  never_released_unless (fun _ h k => h.2.2.2.2.2.1 k)

/-- Reviewed by the QCU. -/
def Reviewed (l : Lot) : Prop := l.recordsReviewed = true

/-- 211.192 must: the QCU's review is recorded. -/
theorem r211_192_review_must :
    DoesWhenAllowed step (.reviewRecords .qualityControlUnit) Reviewed (fun _ => True) := by
  intro l _ _
  simp [step, Reviewed]

theorem r211_192_review_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.reviewRecords .qualityControlUnit) Reviewed (fun _ => True) :=
  doNothing_fails_must _ _ _
    { kind := .drugProduct, status := .quarantine, sampled := false, tested := false, meetsSpec := false,
      identityTested := false, recordsReviewed := false, discrepancy := false,
      investigationClosed := false, record := none, decidedBy := none }
    trivial (by simp [Reviewed])

/-- Someone other than the QCU "reviewing" changes nothing. -/
theorem r211_192_only_qcu_reviews (l : Lot) (who : Role) (h : who ≠ .qualityControlUnit) :
    step l (.reviewRecords who) = l := by
  simp [step, h]

/-- Distributed. -/
def Distributed (l : Lot) : Prop := l.status = .distributed

/-- 211.192 "before a batch is released or distributed": nothing ships unless it was released. -/
theorem r211_192_distribution_mustNot :
    NeverWithout step Distributed (fun l => l.status = .released) := by
  intro l e notD nowD
  unfold Distributed at notD nowD
  cases e <;> simp only [step] at nowD <;> (try split at nowD) <;> simp_all [ReadyToShip]

/-- 211.192 must not: a batch with an open discrepancy is not released until its investigation is closed. -/
theorem r211_192_openDiscrepancy_mustNot :
    NeverWithout step Released (fun l => l.openDiscrepancy = false) :=
  never_released_unless (fun _ h => h.2.2.2.2.2.2.1)

/-- An open discrepancy. -/
def OpenDiscrepancy (l : Lot) : Prop := l.discrepancy = true ∧ l.investigationClosed = false
/-- Its investigation is closed. -/
def InvestigationClosed (l : Lot) : Prop := l.investigationClosed = true

/-- A complete written record (conclusions, follow-up, associated batches). -/
def fullRecord : InvRecord := { conclusions := true, followUp := true, coversAssociated := true }

/-- 211.192 must: an open discrepancy can be closed with a complete written record, **whether
or not the batch has already been distributed** (the guard says nothing about status). -/
theorem r211_192_investigate_must :
    DoesWhenAllowed step (.closeInvestigation fullRecord) InvestigationClosed OpenDiscrepancy := by
  intro l h _
  simp [step, h.1, InvestigationClosed, InvRecord.complete, fullRecord]

theorem r211_192_investigate_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.closeInvestigation fullRecord) InvestigationClosed OpenDiscrepancy :=
  doNothing_fails_must _ _ _
    { kind := .drugProduct, status := .distributed, sampled := true, tested := true, meetsSpec := false,
      identityTested := true, recordsReviewed := true, discrepancy := true,
      investigationClosed := false, record := none, decidedBy := some .qualityControlUnit }
    (by simp [OpenDiscrepancy]) (by simp [InvestigationClosed])

/-- The lot's investigation record is on file and complete. -/
def Lot.recordComplete (l : Lot) : Bool :=
  match l.record with
  | some r => r.complete
  | none => false

/-- An investigation shown as closed without a complete written record on file. -/
def ClosedWithoutRecord (l : Lot) : Prop :=
  l.investigationClosed = true ∧ l.recordComplete = false

/-- 211.192 must not: an investigation is never closed without a written record on file that
states conclusions and follow-up and reaches the associated batches. -/
theorem r211_192_record_mustNot : NeverBecomes step ClosedWithoutRecord := by
  intro l e good bad
  unfold ClosedWithoutRecord at good bad
  cases e <;> simp only [step] at bad <;> (try split at bad) <;>
    simp_all [Lot.recordComplete, Bool.and_eq_true]

/-- And the record kept when it closes is always complete. -/
theorem r211_192_record_complete (l : Lot) (r : InvRecord)
    (h : (step l (.closeInvestigation r)).investigationClosed = true) (was : l.investigationClosed = false) :
    r.complete = true := by
  simp only [step] at h
  split at h
  · next hh => exact hh.2
  · simp_all

/-! ## 211.22(a): only the quality control unit decides, for every kind of item -/

/-- A decision (release or rejection) recorded as made by someone other than the QCU. -/
def DecidedByOther (l : Lot) : Prop :=
  (l.status = .released ∨ l.status = .rejected ∨ l.status = .distributed) ∧
  l.decidedBy ≠ some .qualityControlUnit

/-- 211.22(a) must not: no lot of any kind ever ends up released or rejected by anyone but the QCU. -/
theorem r211_22_a_mustNot : NeverBecomes step DecidedByOther := by
  intro l e good bad
  unfold DecidedByOther at good bad
  cases e <;> simp only [step] at bad <;> (try split at bad) <;> simp_all [ReadyToShip]

/-- 211.22(a) must: the QCU can reject any lot still in quarantine AND release any lot that meets
every release condition (its authority to approve and to reject). -/
theorem r211_22_a_must :
    DoesWhenAllowed step (.reject .qualityControlUnit) Rejected InQuarantine ∧
    DoesWhenAllowed step (.release .qualityControlUnit) Released ReadyToRelease := by
  refine ⟨?_, r211_84_a_must⟩
  intro l h _
  simp [step, show l.status = .quarantine from h, Rejected]

theorem r211_22_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.reject .qualityControlUnit) Rejected InQuarantine :=
  doNothing_fails_must _ _ _ (fresh .drugProduct) (by simp [InQuarantine, fresh]) (by simp [Rejected, fresh])

/-- 211.22(a), item by item: for EVERY kind the regulation lists, the QCU can reject a lot of
that kind in quarantine. -/
theorem r211_22_a_must_everyKind (k : Kind) :
    DoesWhenAllowed step (.reject .qualityControlUnit) Rejected (fun l => l.kind = k ∧ InQuarantine l) := by
  intro l h _
  simp [step, show l.status = .quarantine from h.2, Rejected]

/-- 211.22(a), item by item: for EVERY kind, a do-nothing system fails (a witness lot of that kind exists). -/
theorem r211_22_a_doNothingFails_everyKind (k : Kind) :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.reject .qualityControlUnit) Rejected
      (fun l => l.kind = k ∧ InQuarantine l) :=
  doNothing_fails_must _ _ _ (fresh k) ⟨rfl, rfl⟩ (by simp [Rejected, fresh])

/-- 211.22(a), item by item: for EVERY kind, no lot of that kind is decided by anyone but the QCU. -/
theorem r211_22_a_mustNot_everyKind (k : Kind) (es : List Event) :
    ¬ DecidedByOther (run step (fresh k) es) :=
  neverBecomes_run step DecidedByOther r211_22_a_mustNot (fresh k) es (by simp [DecidedByOther, fresh])

/-- Production cannot release, however ready the lot is. -/
theorem production_cannot_release (l : Lot) : step l (.release .production) = l := by
  simp [step]

/-! ## The gap the course found, closed -/

/-- A failing retest after earlier passing results blocks release: release looks at the
LATEST result, not at a past approval. -/
theorem failed_retest_blocks_release (l : Lot) (i : Bool) (h : l.status = .quarantine) :
    (step (step l (.testResult i false)) (.release .qualityControlUnit)).status = .quarantine := by
  simp [step, h, ReadyToRelease]

/-! ## ProvenGMP baseline: any open investigation blocks QCU release -/

/-- Must not: the QCU never releases a lot while **any** investigation on it is open (OOS,
deviation, complaint or other), not only the 211.192 discrepancy investigation. -/
theorem r211_192_anyOpenInvestigation_mustNot :
    NeverWithout step Released (fun l => l.openInvestigations = []) :=
  never_released_unless (fun _ h => h.2.2.2.2.2.2.2.1)

/-- Exactly one investigation, of kind `k`, is open. -/
def OnlyOpen (k : InvKind) (l : Lot) : Prop := l.openInvestigations = [k]
/-- No investigation is open. -/
def NoneOpen (l : Lot) : Prop := l.openInvestigations = []

/-- Must: an open investigation is closed by a complete written record (conclusions, follow-up,
associated batches), so release is blocked only for as long as the investigation is open. -/
theorem r211_192_anyInvestigation_close_must (k : InvKind) :
    DoesWhenAllowed step (.closeInvestigationOf k fullRecord) NoneOpen (OnlyOpen k) := by
  intro l h _
  unfold OnlyOpen at h
  simp [step, h, NoneOpen, InvRecord.complete, fullRecord]

theorem r211_192_anyInvestigation_doNothingFails (k : InvKind) :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.closeInvestigationOf k fullRecord) NoneOpen (OnlyOpen k) :=
  doNothing_fails_must _ _ _ { fresh .drugProduct with openInvestigations := [k] }
    (by simp [OnlyOpen]) (by simp [NoneOpen])

/-- An open OOS investigation: the QCU's release does nothing. -/
example : (run step (fresh .drugProduct)
    [.testResult true true, .reviewRecords .qualityControlUnit, .openInvestigation .oos,
     .release .qualityControlUnit]).status = .quarantine := by
  decide

/-- The same lot after the OOS investigation is closed with a complete record: released. -/
example : (run step (fresh .drugProduct)
    [.testResult true true, .reviewRecords .qualityControlUnit, .openInvestigation .oos,
     .closeInvestigationOf .oos fullRecord, .release .qualityControlUnit]).status = .released := by
  decide

/-! ## ProvenGMP baseline: retests, strict (FDA OOS guidance)

The baseline is the strictest clear reading. FDA, *Investigating Out-of-Specification (OOS) Test
Results for Pharmaceutical Production* (guidance, May 2022, Revision 1): "If no laboratory or
calculation errors are identified in the first test, there is no scientific basis for invalidating
initial OOS results in favor of passing retest results. All test results, both passing and
suspect, should be reported and considered in batch release decisions." And: "Invalidation of a
discrete test result may be done only upon the observation and documentation of a test event that
can reasonably be determined to have caused the OOS result."

So: each failing result opens an OOS investigation and **stands** until the quality control unit
invalidates THAT result on a documented assignable cause (one invalidation per failing result).
Only then can a passing retest support release, and the release record shows every result and the
written basis. Retesting into compliance and averaging an OOS result with retests are never a path
to release. (FDA's guidance also describes a rarer path, release despite an OOS that was not
invalidated after a full investigation; the rule set records that as a variation point.) -/

/-- The release record shows every result (none hidden) and the basis for the decision. -/
def HistoryOnRecord (l : Lot) : Prop := l.resultsOnRecord = l.resultCount ∧ l.basisRecorded = true

/-- A failing result that has not been invalidated. -/
def FailureStands (l : Lot) : Prop := l.standingFailures > 0

/-- Must not: a lot with more than one result is never released unless its record shows every
result and the written basis for deciding on the latest one. -/
theorem r211_165_retest_mustNot :
    NeverWithout step Released (fun l => l.resultCount ≥ 2 → HistoryOnRecord l) :=
  never_released_unless (fun _ h => h.2.2.2.2.2.2.2.2.1)

/-- Must not: a lot with a failing result is never released unless the quality control unit
invalidated each failing result on a documented assignable cause, however many passing retests follow. -/
theorem r211_165_oos_mustNot :
    NeverWithout step Released (fun l => l.standingFailures = 0) :=
  never_released_unless (fun _ h => h.2.2.2.2.2.2.2.2.2)

/-- Must: when the QCU documents the results with its basis, the record shows them all. -/
theorem r211_165_retest_must :
    DoesWhenAllowed step (.documentResults .qualityControlUnit true) HistoryOnRecord (fun _ => True) := by
  intro l _ _
  simp [step, HistoryOnRecord]

theorem r211_165_retest_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.documentResults .qualityControlUnit true)
      HistoryOnRecord (fun _ => True) :=
  doNothing_fails_must _ _ _ { fresh .drugProduct with resultCount := 2, resultsOnRecord := 1 }
    trivial (by simp [HistoryOnRecord])

/-- No failing result stands. -/
def FailureInvalidated (l : Lot) : Prop := l.standingFailures = 0

/-- Must: the QCU invalidates a failing result when an assignable cause is documented. -/
theorem r211_165_oos_invalidate_must :
    DoesWhenAllowed step (.invalidateFailure .qualityControlUnit true) FailureInvalidated
      (fun l => l.standingFailures = 1) := by
  intro l h _
  simp [step, show l.standingFailures = 1 from h, FailureInvalidated]

theorem r211_165_oos_invalidate_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) (.invalidateFailure .qualityControlUnit true)
      FailureInvalidated (fun l => l.standingFailures = 1) :=
  doNothing_fails_must _ _ _ { fresh .drugProduct with standingFailures := 1 } (by simp)
    (by simp [FailureInvalidated])

/-- A failing result stands and opens an OOS investigation. -/
theorem failing_result_stands (l : Lot) (i : Bool) :
    FailureStands (step l (.testResult i false)) ∧ .oos ∈ (step l (.testResult i false)).openInvestigations := by
  simp [step, FailureStands]

/-- No testing into compliance: a passing retest never clears a standing failure. Only a
documented assignable cause does. -/
theorem passing_retest_keeps_failure (l : Lot) (i : Bool) :
    (step l (.testResult i true)).standingFailures = l.standingFailures := by
  simp [step]

/-- One invalidation clears ONE failing result (FDA: "a discrete test result"), never all of them. -/
theorem one_invalidation_per_failure (l : Lot) (h : l.standingFailures ≥ 2) :
    (step l (.invalidateFailure .qualityControlUnit true)).standingFailures > 0 := by
  simp only [step]; split <;> simp <;> omega

/-- No assignable cause documented, no invalidation. -/
theorem no_cause_no_invalidation (l : Lot) (who : Role) : step l (.invalidateFailure who false) = l := by
  simp [step]

/-- Only the QCU invalidates a result. -/
theorem only_qcu_invalidates (l : Lot) (who : Role) (b : Bool) (h : who ≠ .qualityControlUnit) :
    step l (.invalidateFailure who b) = l := by
  simp [step, h]

/-- Every new result needs a new basis: the latest result cannot ride on an earlier decision. -/
theorem new_result_needs_new_basis (l : Lot) (i p : Bool) :
    (step l (.testResult i p)).basisRecorded = false ∧
    (step l (.testResult i p)).resultCount = l.resultCount + 1 := by
  simp [step]

/-- The basis is the QCU's to write; anyone else "documenting" changes nothing. -/
theorem only_qcu_documents (l : Lot) (who : Role) (b : Bool) (h : who ≠ .qualityControlUnit) :
    step l (.documentResults who b) = l := by
  simp [step, h]

/-- Testing into compliance is refused: a failing result, two passing retests, the investigation
closed, every result and a basis on the record, and still no release, because no assignable cause
invalidated the failure. -/
example : (run step (fresh .drugProduct)
    [.testResult true false, .testResult true true, .testResult true true,
     .reviewRecords .qualityControlUnit, .closeInvestigationOf .oos fullRecord,
     .documentResults .qualityControlUnit true, .release .qualityControlUnit]).status = .quarantine := by
  decide

/-- Fable's path (finding F1), closed: fail, reject, reprocess by someone other than the QCU,
pass, close, document, release. The unapproved reprocess does nothing, so the lot stays rejected. -/
example : (run step (fresh .drugProduct)
    [.testResult true false, .reject .qualityControlUnit, .reprocess .production,
     .testResult true true, .reviewRecords .qualityControlUnit, .closeInvestigationOf .oos fullRecord,
     .documentResults .qualityControlUnit true, .release .qualityControlUnit]).status = .rejected := by
  decide

/-- The strict path: the QCU invalidates the failure on a documented assignable cause, the retest
passes, the investigation closes, every result and the basis go on the record: released. -/
example : (run step (fresh .drugProduct)
    [.testResult true false, .invalidateFailure .qualityControlUnit true, .testResult true true,
     .reviewRecords .qualityControlUnit, .closeInvestigationOf .oos fullRecord,
     .documentResults .qualityControlUnit true, .release .qualityControlUnit]).status = .released := by
  decide

/-! ## ProvenGMP baseline: no lot ships until the QCU releases it (211.142(a))

The strict baseline. Shipping an unreleased lot "under quarantine" is a **variation point** a firm
may adopt through its own documented change process; the rule set does not build it in. In this
model a lot leaves the site only by distribution, and distribution needs release, with no
investigation and no discrepancy open on the lot (D1, applied to shipping), a conforming latest
result, and no failing result standing (211.165(f) with D3, applied to shipping). -/

/-- Must not: no lot ships (is distributed) unless the QCU released it. -/
theorem r211_142_a_ship_mustNot : NeverWithout step Distributed (fun l => l.status = .released) :=
  r211_192_distribution_mustNot

/-- Must not: no lot ships while any investigation or discrepancy on it is open, while its latest
result fails, or while a failing result on it stands, even after release. -/
theorem r211_142_a_ship_openInvestigation_mustNot : NeverWithout step Distributed ReadyToShip := by
  intro l e notD nowD
  unfold Distributed at notD nowD
  cases e
  case distribute =>
      simp only [step] at nowD
      split at nowD
      · next h => exact h
      · exact absurd nowD notD
  all_goals (simp only [step] at nowD; (try split at nowD) <;> simp_all)

/-- Must: a released, conforming lot with nothing open and no failing result standing on it can ship. -/
theorem r211_142_a_ship_must :
    DoesWhenAllowed step .distribute Distributed ReadyToShip := by
  intro l h _
  simp [step, h, Distributed]

theorem r211_142_a_ship_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Event)) .distribute Distributed ReadyToShip :=
  doNothing_fails_must _ _ _ { fresh .drugProduct with status := .released, meetsSpec := true }
    (by decide) (by simp [Distributed])

/-- 211.165(f) must not, at shipping (finding F6): no lot ships while its latest result fails or
while any failing result on it stands, even after release. A released lot that then fails is held
until the QCU either invalidates the failure on a documented assignable cause (and a conforming
result is the latest) or rejects it. -/
theorem r211_165_f_ship_mustNot :
    NeverWithout step Distributed (fun l => l.meetsSpec = true ∧ l.standingFailures = 0) :=
  fun l e notD nowD =>
    have h := r211_142_a_ship_openInvestigation_mustNot l e notD nowD
    ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Finding F6's path, closed: a released lot fails a test; its OOS investigation and its
discrepancy investigation are both closed with complete records; distribution still does nothing,
because the failing result stands. The QCU can reject it. -/
example : (run step (fresh .drugProduct)
    [.testResult true true, .reviewRecords .qualityControlUnit, .release .qualityControlUnit,
     .testResult true false, .closeInvestigationOf .oos fullRecord, .closeInvestigation fullRecord,
     .distribute]).status = .released := by
  decide

example : (run step (fresh .drugProduct)
    [.testResult true true, .reviewRecords .qualityControlUnit, .release .qualityControlUnit,
     .testResult true false, .closeInvestigationOf .oos fullRecord, .closeInvestigation fullRecord,
     .reject .qualityControlUnit]).status = .rejected := by
  decide

/-- An unreleased lot cannot ship: distribution of a lot still in quarantine does nothing. -/
theorem unreleased_lot_cannot_ship (l : Lot) (h : l.status = .quarantine) :
    step l .distribute = l := by
  simp [step, ReadyToShip, h]

/-- Finding F14, closed: a released lot that then fails a test cannot ship while the OOS
investigation is open, and the QCU can still reject it. -/
example : (run step (fresh .drugProduct)
    [.testResult true true, .reviewRecords .qualityControlUnit, .release .qualityControlUnit,
     .testResult true false, .distribute]).status = .released := by
  decide

example : (run step (fresh .drugProduct)
    [.testResult true true, .reviewRecords .qualityControlUnit, .release .qualityControlUnit,
     .testResult true false, .reject .qualityControlUnit]).status = .rejected := by
  decide

/-- The QCU can put a released lot that has not shipped back on hold (reject it). -/
theorem r211_142_released_can_be_held :
    DoesWhenAllowed step (.reject .qualityControlUnit) Rejected (fun l => l.status = .released) := by
  intro l h _
  simp [step, h, Rejected]

/-! ## All of it at once -/

/-- From a fresh lot, no sequence of events ever leads to a decision by anyone but the QCU. -/
theorem fresh_never_decided_by_other (k : Kind) (es : List Event) :
    ¬ DecidedByOther (run step (fresh k) es) :=
  r211_22_a_mustNot_everyKind k es

/-- **The consistency check.** One warehouse obeys every "must not" and every "must" of
211.22(a), 211.84, 211.115(b), 211.142(a), 211.165 and 211.192, together with the ProvenGMP
baseline choices (any open investigation blocks release and shipping; each OOS result stands
unless invalidated on a documented assignable cause; every result and the basis stay on the record;
nothing ships before release), at the same time. So these sections and baseline choices do not
contradict each other. -/
theorem lot_release_chain_consistent :
    NeverWithout step Released ReadyToRelease ∧
    NeverBecomes step DecidedByOther ∧
    NeverWithout step Distributed ReadyToShip ∧
    NeverBecomes step ClosedWithoutRecord ∧
    (∀ l who, who ≠ .qualityControlUnit → step l (.reprocess who) = l) ∧
    DoesWhenAllowed step (.release .qualityControlUnit) Released ReadyToRelease ∧
    DoesWhenAllowed step (.reject .qualityControlUnit) Rejected FailingInQuarantine ∧
    DoesWhenAllowed step (.closeInvestigation fullRecord) InvestigationClosed OpenDiscrepancy ∧
    DoesWhenAllowed step (.reprocess .qualityControlUnit) InQuarantine ReadyToReprocess ∧
    DoesWhenAllowed step .distribute Distributed ReadyToShip ∧
    DoesWhenAllowed step (.documentResults .qualityControlUnit true) HistoryOnRecord (fun _ => True) ∧
    DoesWhenAllowed step (.invalidateFailure .qualityControlUnit true) FailureInvalidated
      (fun l => l.standingFailures = 1) :=
  ⟨never_released_unless_ready, r211_22_a_mustNot, r211_142_a_ship_openInvestigation_mustNot,
   r211_192_record_mustNot, r211_115_b_mustNot,
   r211_84_a_must, r211_84_e_must, r211_192_investigate_must, r211_165_f_reprocess_must,
   r211_142_a_ship_must, r211_165_retest_must, r211_165_oos_invalidate_must⟩

/-- A worked example: a component lot goes through sampling, an identity test, a passing
result and the QCU's release. -/
example : (run step (fresh .component)
    [.sample, .testResult true true, .release .qualityControlUnit]).status = .released := by
  decide

/-- The same lot, released by production instead: it stays in quarantine. -/
example : (run step (fresh .component)
    [.sample, .testResult true true, .release .production]).status = .quarantine := by
  decide

/-- A component whose only identity test failed is never released, even after the failure is
invalidated and a non-identity retest passes (finding F24). -/
example : (run step (fresh .component)
    [.sample, .testResult true false, .invalidateFailure .qualityControlUnit true,
     .closeInvestigationOf .oos fullRecord, .testResult false true,
     .documentResults .qualityControlUnit true, .release .qualityControlUnit]).status = .quarantine := by
  decide

end GmpRules.Part211.LotRelease
