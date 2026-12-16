import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 211.42: building design and construction

Paragraphs (a) and (b) are judgments ("suitable size", "adequate space", flow "designed to prevent
contamination"); the YAML names who decides and on what evidence. The hard rules are here:

* (c) each operation runs only inside an area defined for it, and one area is never defined for two
  of the listed operations at once; a location in "such other control systems" serves only a holding
  or storage procedure, and only for closed material;
* (c)(10) aseptic processing runs only while all six listed features are in place.

Paragraph (d), penicillin, is in `Penicillin.lean`, where it shares a model with 211.46(d).
-/

namespace GmpRules.Part211.S211_42
open GmpRules

/-! ## (c) Every operation in its own defined area -/

/-- The ten procedures listed in 211.42(c)(1) to (10). -/
inductive Operation where
  | holdIncoming          -- (1) receiving and withholding untested components, containers, labeling
  | holdRejected          -- (2) holding rejected components, containers, closures, labeling
  | storeReleased         -- (3) storing released components, containers, closures, labeling
  | storeInProcess        -- (4) storing in-process materials
  | manufacture           -- (5) manufacturing and processing
  | packageAndLabel       -- (6) packaging and labeling
  | quarantineProduct     -- (7) quarantine storage before release of drug products
  | storeReleasedProduct  -- (8) storing drug products after release
  | laboratory            -- (9) control and laboratory operations
  | asepticProcessing     -- (10) aseptic processing
  deriving Repr, DecidableEq

/-- The kind of an area. 211.42(c) allows "separate or defined areas or such other control
systems ... as are necessary to prevent contamination or mixups" (ProvenGMP baseline: the
regulation's own route is part of the rule). A `physical` area is a room or a marked zone in a room.
A `systemLocation` is a controlled location in another control system, such as a status location in
a validated warehouse system that blocks the use of any lot not released from it. -/
inductive AreaKind where
  | physical
  | systemLocation
  deriving Repr, DecidableEq

/-- Holding and storage procedures, (1) to (4), (7) and (8): the only ones whose material can be
entirely closed (sealed containers). Manufacturing, packaging and labeling, laboratory work and
aseptic processing always handle exposed material. -/
def Operation.canBeClosed : Operation → Bool
  | .holdIncoming | .holdRejected | .storeReleased | .storeInProcess
  | .quarantineProduct | .storeReleasedProduct => true
  | _ => false

/-- The strict reading of "as are necessary to prevent contamination or mixups" (D0): a control
system can prevent mixups but not contamination, so a system location may serve only a holding or
storage procedure, and only for closed material. A physical area may serve any procedure. -/
def AreaKind.allows : AreaKind → Operation → Bool
  | .physical, _ => true
  | .systemLocation, op => op.canBeClosed

/-- A site: what each numbered area is defined for, what kind of area it is, and what is going on
where. An area has at most **one** defined use at a time. Whatever the firm's control boundary is,
two listed operations or two statuses never share one. -/
structure Site where
  definedFor : Nat → Option Operation
  kindOf     : Nat → AreaKind
  running    : List (Operation × Nat)

/-- Events. `start op area closed`: `closed` says whether every material the operation handles is
in sealed containers. -/
inductive SiteEvent where
  | defineArea (area : Nat) (op : Operation) (kind : AreaKind)
  | start (op : Operation) (area : Nat) (closed : Bool)
  | finish (op : Operation) (area : Nat)
  deriving Repr

/-- The reference site. An area's use is changed only when nothing is going on there, and a system
location is defined only for a holding or storage procedure. An operation starts only in an area
defined for it, and in a system location only when all its material is closed. -/
def siteStep (s : Site) : SiteEvent → Site
  | .defineArea area op kind =>
      if (∃ r ∈ s.running, r.2 = area) ∨ kind.allows op = false then s
      else { s with definedFor := fun a => if a = area then some op else s.definedFor a,
                    kindOf := fun a => if a = area then kind else s.kindOf a }
  | .start op area closed =>
      if s.definedFor area = some op ∧ (s.kindOf area = .physical ∨ closed = true) then
        { s with running := (op, area) :: s.running }
      else s
  | .finish op area => { s with running := s.running.erase (op, area) }

/-- Some operation is running in an area not defined for it. -/
def OutsideItsArea (s : Site) : Prop := ∃ r ∈ s.running, s.definedFor r.2 ≠ some r.1

/-- 211.42(c) must not: no operation ever runs outside an area defined for it, even when areas are
later given a new use. -/
theorem r211_42_c_area_mustNot : NeverBecomes siteStep OutsideItsArea := by
  intro s e good bad
  cases e with
  | defineArea area op kind =>
      simp only [siteStep] at bad
      split at bad
      · exact good bad
      · next free =>
          obtain ⟨r, hr, hne⟩ := bad
          have : r.2 ≠ area := fun h => free (Or.inl ⟨r, hr, h⟩)
          simp only [this, ↓reduceIte] at hne
          exact good ⟨r, hr, hne⟩
  | start op area closed =>
      simp only [siteStep] at bad
      split at bad
      · next hdef =>
          obtain ⟨r, hr, hne⟩ := bad
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact hne hdef.1
          · exact good ⟨r, hr, hne⟩
      · exact good bad
  | finish op area =>
      obtain ⟨r, hr, hne⟩ := bad
      exact good ⟨r, List.mem_of_mem_erase hr, hne⟩

/-- Operation `op` is under way in this area. -/
def RunningIn (op : Operation) (area : Nat) (s : Site) : Prop := (op, area) ∈ s.running
/-- This area is defined for operation `op`. -/
def DefinedFor (op : Operation) (area : Nat) (s : Site) : Prop := s.definedFor area = some op

/-- 211.42(c) must: an operation can run in an area defined for it (with closed material, it can
run in a system location defined for it too). -/
theorem r211_42_c_area_must (op : Operation) (area : Nat) :
    DoesWhenAllowed siteStep (.start op area true) (RunningIn op area) (DefinedFor op area) := by
  intro s h _
  simp [siteStep, show s.definedFor area = some op from h, RunningIn]

theorem r211_42_c_area_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := SiteEvent)) (.start .manufacture 1 true)
      (RunningIn .manufacture 1) (DefinedFor .manufacture 1) :=
  doNothing_fails_must _ _ _
    { definedFor := fun _ => some .manufacture, kindOf := fun _ => .physical, running := [] }
    (by simp [DefinedFor]) (by simp [RunningIn])

/-- Two different listed operations are under way in the same area. -/
def TwoOperationsInOneArea (s : Site) : Prop :=
  ∃ a ∈ s.running, ∃ b ∈ s.running, a.2 = b.2 ∧ a.1 ≠ b.1

/-- When every operation is in its defined area, no area is shared by two different ones, because
an area has only one defined use. -/
theorem defined_areas_are_not_shared (s : Site) (h : ¬ OutsideItsArea s) : ¬ TwoOperationsInOneArea s := by
  rintro ⟨a, ha, b, hb, same, diff⟩
  have da : s.definedFor a.2 = some a.1 := Classical.byContradiction fun n => h ⟨a, ha, n⟩
  have db : s.definedFor b.2 = some b.1 := Classical.byContradiction fun n => h ⟨b, hb, n⟩
  rw [same, db] at da
  exact diff (Option.some.inj da).symm

/-- An empty site: nothing defined, nothing running. -/
def newSite : Site := { definedFor := fun _ => none, kindOf := fun _ => .physical, running := [] }

/-- Some system location is defined for a procedure that handles exposed material (manufacturing,
packaging and labeling, laboratory work, or aseptic processing). -/
def SystemLocationMisused (s : Site) : Prop :=
  ∃ a op, s.definedFor a = some op ∧ (s.kindOf a).allows op = false

/-- 211.42(c) condition on the second route: a system location is never defined for a procedure
that handles exposed material. -/
theorem system_location_never_misused : NeverBecomes siteStep SystemLocationMisused := by
  intro s e good bad
  cases e with
  | defineArea area op kind =>
      simp only [siteStep] at bad
      split at bad
      · exact good bad
      · next ok =>
          obtain ⟨a, o, hd, hk⟩ := bad
          by_cases ha : a = area
          · subst ha
            simp only [↓reduceIte, Option.some.injEq] at hd hk
            subst hd
            exact ok (Or.inr hk)
          · simp only [ha, ↓reduceIte] at hd hk
            exact good ⟨a, o, hd, hk⟩
  | start op area closed =>
      simp only [siteStep] at bad
      split at bad <;> exact good bad
  | finish op area => exact good bad

/-- Exposed material never starts in a system location: there the procedure must keep a separate
or defined physical area. -/
theorem exposed_never_starts_in_system_location (s : Site) (op : Operation) (area : Nat)
    (h : s.kindOf area = .systemLocation) : siteStep s (.start op area false) = s := by
  simp [siteStep, h]

/-- 211.42(c) must not: from a new site, whatever happens, two different listed operations are
never under way in the same area, and no system location of another control system is ever
defined for a procedure that handles exposed material. -/
theorem r211_42_c_separate_mustNot (es : List SiteEvent) :
    ¬ TwoOperationsInOneArea (run siteStep newSite es) ∧
    ¬ SystemLocationMisused (run siteStep newSite es) :=
  ⟨defined_areas_are_not_shared _
    (neverBecomes_run _ _ r211_42_c_area_mustNot newSite es (by simp [OutsideItsArea, newSite])),
   neverBecomes_run _ _ system_location_never_misused newSite es
    (by simp [SystemLocationMisused, newSite])⟩

/-- Nothing is going on in this area. -/
def Idle (area : Nat) (s : Site) : Prop := ¬ ∃ r ∈ s.running, r.2 = area

/-- 211.42(c) must: an idle area can be defined for a listed operation when its kind allows it: a
physical area for any operation, a system location for a holding or storage operation. -/
theorem r211_42_c_separate_must (op : Operation) (area : Nat) (kind : AreaKind) :
    DoesWhenAllowed siteStep (.defineArea area op kind) (DefinedFor op area)
      (fun s => Idle area s ∧ kind.allows op = true) := by
  intro s h _
  obtain ⟨hi, hk⟩ := h
  unfold Idle at hi
  simp only [siteStep, hi, hk, DefinedFor, false_or, Bool.true_eq_false, ↓reduceIte]

theorem r211_42_c_separate_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := SiteEvent)) (.defineArea 1 .holdRejected .systemLocation)
      (DefinedFor .holdRejected 1) (fun s => Idle 1 s ∧ AreaKind.systemLocation.allows .holdRejected = true) :=
  doNothing_fails_must _ _ _ newSite (by simp [Idle, newSite, AreaKind.allows, Operation.canBeClosed])
    (by simp [DefinedFor, newSite])

/-! ### Material is kept by status

Holding and storing are among the listed operations, so the same rule keeps material of one status
away from material of another. -/

/-- Material in storage, by what it is and where it stands. -/
inductive Stored where
  | incomingUntested
  | incomingRejected
  | incomingReleased
  | inProcess
  | productAwaitingRelease
  | productReleased
  deriving Repr, DecidableEq

/-- The listed operation that storing it belongs to. -/
def Stored.operation : Stored → Operation
  | .incomingUntested       => .holdIncoming
  | .incomingRejected       => .holdRejected
  | .incomingReleased       => .storeReleased
  | .inProcess              => .storeInProcess
  | .productAwaitingRelease => .quarantineProduct
  | .productReleased        => .storeReleasedProduct

/-- Material of two different statuses is never stored in the same area: rejected stock is never
beside released stock, and unreleased product is never beside released product. -/
theorem statuses_never_share_an_area (es : List SiteEvent) (x y : Stored) (area : Nat)
    (hx : RunningIn x.operation area (run siteStep newSite es))
    (hy : RunningIn y.operation area (run siteStep newSite es)) : x = y := by
  have h := (r211_42_c_separate_mustNot es).1
  have same : x.operation = y.operation :=
    Classical.byContradiction fun n => h ⟨_, hx, _, hy, rfl, n⟩
  cases x <;> cases y <;> simp [Stored.operation] at same ⊢

/-- Worked example: area 4 is defined for released stock, so holding rejected stock there does not
start. -/
example : (run siteStep newSite
    [.defineArea 4 .storeReleased .physical, .start .storeReleased 4 true,
     .start .holdRejected 4 true]).running
    = [(.storeReleased, 4)] := by decide

/-- Worked example: a location in a validated warehouse system can hold released stock in sealed
containers. -/
example : (run siteStep newSite
    [.defineArea 7 .storeReleased .systemLocation, .start .storeReleased 7 true]).running
    = [(.storeReleased, 7)] := by decide

/-- Worked example: the same system location never takes in-process material that is exposed; it
needs a physical area. -/
example : (run siteStep newSite
    [.defineArea 7 .storeInProcess .systemLocation, .start .storeInProcess 7 false]).running
    = [] := by decide

/-- Worked example: manufacturing (exposed material) can never be given a system location, so it
never starts there. -/
example : (run siteStep newSite
    [.defineArea 8 .manufacture .systemLocation, .start .manufacture 8 true]).running
    = [] := by decide

/-- Worked example: aseptic processing in a system location never starts either. -/
example : (run siteStep newSite
    [.defineArea 9 .asepticProcessing .systemLocation, .start .asepticProcessing 9 true]).running
    = [] := by decide

/-! ## (c)(10) Aseptic processing -/

/-- The six features listed in 211.42(c)(10)(i) to (vi). -/
structure AsepticFeatures where
  cleanableSurfaces     : Bool   -- (i) smooth, hard floors, walls, ceilings, easily cleanable
  tempHumidityControl   : Bool   -- (ii) temperature and humidity controls
  hepaPositivePressure  : Bool   -- (iii) HEPA-filtered air under positive pressure
  environmentMonitoring : Bool   -- (iv) a system for monitoring environmental conditions
  cleaningDisinfection  : Bool   -- (v) a system for cleaning and disinfecting room and equipment
  controlMaintenance    : Bool   -- (vi) a system for maintaining the control equipment
  deriving Repr, DecidableEq

/-- All six are in place. The regulation says "as appropriate"; the strict baseline takes all six. -/
def AsepticFeatures.complete (f : AsepticFeatures) : Bool :=
  f.cleanableSurfaces && f.tempHumidityControl && f.hepaPositivePressure &&
  f.environmentMonitoring && f.cleaningDisinfection && f.controlMaintenance

def allSix : AsepticFeatures :=
  { cleanableSurfaces := true, tempHumidityControl := true, hepaPositivePressure := true,
    environmentMonitoring := true, cleaningDisinfection := true, controlMaintenance := true }

/-- 211.42(c)(10) must not: aseptic processing is never running with any of the six missing. If one
is lost during a run, the run stops. -/
theorem r211_42_c10_mustNot :
    NeverBecomes (interlockStep AsepticFeatures.complete)
      (Interlocked.RunningUnmet AsepticFeatures.complete) :=
  interlock_mustNot _

/-- 211.42(c)(10) must: with all six in place, aseptic processing can run. -/
theorem r211_42_c10_must :
    DoesWhenAllowed (interlockStep AsepticFeatures.complete) .start Interlocked.Running
      (Interlocked.Ready AsepticFeatures.complete) :=
  interlock_must _

theorem r211_42_c10_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent AsepticFeatures)) .start Interlocked.Running
      (Interlocked.Ready AsepticFeatures.complete) :=
  interlock_doNothingFails _ allSix rfl

/-- Losing filtered air or positive pressure during a run stops the run. -/
theorem r211_42_c10_air_loss_stops (s : Interlocked AsepticFeatures) :
    (interlockStep AsepticFeatures.complete s
      (.conditionBecomes { allSix with hepaPositivePressure := false })).running = false :=
  interlock_loss_stops _ _ _ rfl

end GmpRules.Part211.S211_42
