import GmpRules.Core

/-!
# 21 CFR 11.10: controls for closed systems

Part 11 attaches to a computer system and the records it keeps, not to a product. This file
models one closed system that holds records a predicate rule (Part 211, 111, ...) requires:

* who is authorized to use it, and who has got in to read, copy or change a record (11.10(d), (g));
* the system clock, which stamps every audit trail entry (11.10(e)): the operator never types the
  time;
* the record changes made (create, modify, delete) and the audit trail, one entry per change, with
  the value before and after (11.10(e));
* the end of the predicate rule's retention period, `keepUntil`, a parameter: the firm's records
  rule sets it, and every theorem holds for any value (11.10(c), (e));
* copies for the agency (11.10(b), (e)).

The hard rules proved here:

* no system holds required records before its validation is approved, and no change to it goes
  live before the change's validation is approved (11.10(a));
* no record change is ever made without its audit trail entry, and every entry carries the system
  clock's time (11.10(e));
* the audit trail only grows: no event rewrites, reorders or removes an earlier entry, so a change
  never obscures what was recorded before (11.10(e));
* nothing is discarded before the retention period ends, and until then the records and the trail
  can always be retrieved and copied by an authorized person (11.10(c), (e));
* nobody who is not authorized gets into the system to read, copy or change a record (11.10(d));
* the checklists for authority checks (g), qualification of people (i), the accountability policy
  (j), accurate and complete copies (b), and changes to systems documentation (k)(2).
-/

namespace GmpRules.Part11.S11_10
open GmpRules

/-- What an operator's action does to an electronic record. -/
inductive Op where
  | create
  | modify
  | delete
  deriving Repr, DecidableEq

/-- One audit trail entry. The system writes it; the time comes from the system clock. -/
structure Entry where
  record : Nat
  user   : Nat
  time   : Nat
  op     : Op
  before : Option Nat
  after  : Option Nat
  deriving Repr, DecidableEq

/-- A closed system holding required electronic records. -/
structure Sys where
  /-- The users granted access. -/
  authorized  : List Nat
  /-- Every user who got into the system and read, copied or changed a record, in order. -/
  accessedBy  : List Nat
  /-- The system clock (operators cannot set it). -/
  clock       : Nat
  /-- The last day of the predicate rule's retention period for these records (a parameter). -/
  keepUntil   : Nat
  /-- Every change made to a record, in order: which record, and its new value. -/
  changes     : List (Nat × Option Nat)
  /-- The audit trail. -/
  trail       : List Entry
  /-- Whether the records and their trail have been discarded. -/
  purged      : Bool
  /-- The last retrieval of the records (for use, review or inspection). -/
  retrieved   : Option (List (Nat × Option Nat))
  /-- The last copy of the audit trail made for the agency. -/
  agencyCopy  : Option (List Entry)
  deriving Repr

/-- What can happen to the system. -/
inductive Ev where
  /-- A user creates, modifies or deletes a record (value before and after). -/
  | write (user record : Nat) (op : Op) (before after : Option Nat)
  /-- Time passes. -/
  | tick
  /-- Someone tries to rewrite audit trail entry number `i`. -/
  | editTrail (i : Nat) (e : Entry)
  /-- Someone tries to discard the records and the trail. -/
  | purge
  /-- A user asks to retrieve (read) the records. -/
  | retrieve (user : Nat)
  /-- A user asks to copy the audit trail for the agency. -/
  | copyTrail (user : Nat)
  deriving Repr

/-- The retention period is over. -/
def RetentionOver (s : Sys) : Prop := s.keepUntil < s.clock

instance (s : Sys) : Decidable (RetentionOver s) := inferInstanceAs (Decidable (s.keepUntil < s.clock))

/-- The audit trail entry the system writes for an action. -/
def entryFor (s : Sys) (u r : Nat) (op : Op) (b a : Option Nat) : Entry :=
  { record := r, user := u, time := s.clock, op := op, before := b, after := a }

/-- How the system responds. A user who is not authorized gets nothing: they cannot read, copy or
change a record. An authorized user's change is made and its audit entry written in the same step;
the trail is never rewritten; nothing is discarded before the retention period ends; an authorized
user can retrieve the records and copy the trail until then. -/
def step (s : Sys) : Ev → Sys
  | .write u r op b a =>
      if u ∈ s.authorized then
        { s with changes := s.changes ++ [(r, a)], trail := s.trail ++ [entryFor s u r op b a],
                 accessedBy := s.accessedBy ++ [u] }
      else s
  | .tick => { s with clock := s.clock + 1 }
  | .editTrail _ _ => s
  | .purge =>
      if s.keepUntil < s.clock then { s with changes := [], trail := [], purged := true } else s
  | .retrieve u =>
      if u ∈ s.authorized then
        if s.purged then s
        else { s with retrieved := some s.changes, accessedBy := s.accessedBy ++ [u] }
      else s
  | .copyTrail u =>
      if u ∈ s.authorized then
        if s.purged then s
        else { s with agencyCopy := some s.trail, accessedBy := s.accessedBy ++ [u] }
      else s

/-- Retrieving the records or copying the trail never changes the records, the trail, or whether
they were discarded. -/
theorem retrieve_keeps (s : Sys) (u : Nat) :
    (step s (.retrieve u)).changes = s.changes ∧ (step s (.retrieve u)).trail = s.trail ∧
      (step s (.retrieve u)).purged = s.purged := by
  simp only [step]
  split
  · split <;> simp
  · simp

theorem copyTrail_keeps (s : Sys) (u : Nat) :
    (step s (.copyTrail u)).changes = s.changes ∧ (step s (.copyTrail u)).trail = s.trail ∧
      (step s (.copyTrail u)).purged = s.purged := by
  simp only [step]
  split
  · split <;> simp
  · simp

/-! ## 11.10(a): validation before use, and before each change goes live

How much validation a system needs is the firm's judgment (11.10(a)-2). The rule proved here is
the order: a system holds required records only after its validation is approved, and a change to
it goes live only after the change's validation is approved. -/

/-- The validation a system needs before it may hold required records. -/
structure SystemValidation where
  /-- The system's intended use is written down. -/
  intendedUseDefined         : Bool
  /-- Tests show it records accurately. -/
  accuracyShown              : Bool
  /-- Tests show it works reliably. -/
  reliabilityShown           : Bool
  /-- Tests show it performs consistently as intended. -/
  consistentPerformanceShown : Bool
  /-- Tests show it can tell when a record is invalid or has been altered. -/
  detectsInvalidOrAltered    : Bool
  /-- The validation report is approved by the quality unit. -/
  reportApproved             : Bool
  deriving Repr

def SystemValidation.complete (v : SystemValidation) : Bool :=
  v.intendedUseDefined && v.accuracyShown && v.reliabilityShown && v.consistentPerformanceShown &&
    v.detectsInvalidOrAltered && v.reportApproved

/-- The validation a change to the system needs before it goes live. -/
structure ChangeValidation where
  /-- The change's impact on the validated state is assessed. -/
  impactAssessed : Bool
  /-- The change is validated, to the extent the impact assessment calls for. -/
  validated      : Bool
  /-- The change's validation is approved by the quality unit. -/
  approved       : Bool
  deriving Repr

def ChangeValidation.complete (c : ChangeValidation) : Bool :=
  c.impactAssessed && c.validated && c.approved

/-- 11.10(a) must not: no system holds required records before its validation is approved, and no
change to it goes live before the change's validation is approved. -/
theorem r11_10_a_mustNot :
    NeverWithout (gatedStep SystemValidation.complete) Gated.Done
        (Gated.Complete SystemValidation.complete) ∧
      NeverWithout (gatedStep ChangeValidation.complete) Gated.Done
        (Gated.Complete ChangeValidation.complete) :=
  ⟨gated_mustNot _, gated_mustNot _⟩

/-- 11.10(a) must: a system whose validation is approved can be put to use for required records,
and a change whose validation is approved can go live. -/
theorem r11_10_a_must :
    DoesWhenAllowed (gatedStep SystemValidation.complete) () Gated.Done
        (Gated.Complete SystemValidation.complete) ∧
      DoesWhenAllowed (gatedStep ChangeValidation.complete) () Gated.Done
        (Gated.Complete ChangeValidation.complete) :=
  ⟨gated_must _, gated_must _⟩

/-- The do-nothing system fails both halves of 11.10(a): a validated system never goes into use,
and a validated change never goes live. -/
theorem r11_10_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done
        (Gated.Complete SystemValidation.complete) ∧
      ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done
        (Gated.Complete ChangeValidation.complete) :=
  ⟨gated_doNothingFails _ ⟨true, true, true, true, true, true⟩ rfl,
   gated_doNothingFails _ ⟨true, true, true⟩ rfl⟩

/-- Worked example: a system whose tests never checked that it catches an altered record is not
validated, so it cannot hold required records. -/
example : SystemValidation.complete ⟨true, true, true, true, false, true⟩ = false := by decide

/-- Worked example: a change validated but not yet approved does not go live. -/
example : ChangeValidation.complete ⟨true, true, false⟩ = false := by decide

/-! ## 11.10(e): audit trail -/

/-- A record change without its audit trail entry: the number of changes and of entries differ. -/
def Untracked (s : Sys) : Prop := s.changes.length ≠ s.trail.length

/-- 11.10(e) must not: a record change never happens without its audit trail entry. -/
theorem r11_10_e1_mustNot : NeverBecomes step Untracked := by
  intro s e h
  unfold Untracked at *
  cases e with
  | write u r op b a =>
    simp only [step]
    split <;> simp_all
  | tick => simpa [step] using h
  | editTrail i x => simpa [step] using h
  | purge =>
    simp only [step]
    split <;> simp_all
  | retrieve v =>
    obtain ⟨hc, ht, _⟩ := retrieve_keeps s v
    rw [hc, ht]
    exact h
  | copyTrail v =>
    obtain ⟨hc, ht, _⟩ := copyTrail_keeps s v
    rw [hc, ht]
    exact h

/-- The trail holds the entry for this action, stamped with time `t`. -/
def Logged (u r : Nat) (op : Op) (b a : Option Nat) (t : Nat) (s : Sys) : Prop :=
  ({ record := r, user := u, time := t, op := op, before := b, after := a } : Entry) ∈ s.trail

/-- 11.10(e) must: an authorized user's create, modify or delete goes through, and the trail gets
an entry naming the user, the record, the operation, the value before and after, and the time the
system clock showed. -/
theorem r11_10_e1_must (u r : Nat) (op : Op) (b a : Option Nat) (t : Nat) :
    DoesWhenAllowed step (.write u r op b a) (Logged u r op b a t)
      (fun s => u ∈ s.authorized ∧ s.clock = t) := by
  intro s ⟨hu, ht⟩ _
  simp [step, hu, Logged, entryFor, ht]

/-- The do-nothing system fails 11.10(e): it logs nothing. -/
theorem r11_10_e1_doNothingFails (u r : Nat) (op : Op) (b a : Option Nat) (t : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Ev)) (.write u r op b a) (Logged u r op b a t)
      (fun s => u ∈ s.authorized ∧ s.clock = t) :=
  doNothing_fails_must _ _ _
    { authorized := [u], accessedBy := [], clock := t, keepUntil := 0, changes := [], trail := [], purged := false, retrieved := none, agencyCopy := none }
    (by simp) (by simp [Logged])

/-- The time on every new entry is the system clock's, never a time the operator supplies. -/
theorem entry_time_from_system_clock (s : Sys) (u r : Nat) (op : Op) (b a : Option Nat)
    (hu : u ∈ s.authorized) :
    (step s (.write u r op b a)).trail = s.trail ++ [entryFor s u r op b a] ∧
      (entryFor s u r op b a).time = s.clock := by
  simp [step, hu, entryFor]

/-- 11.10(e) must not ("Record changes shall not obscure previously recorded information"): every
event leaves the earlier trail intact as the start of the new trail. The only exception is
discarding everything after the retention period has ended. -/
theorem r11_10_e2_mustNot (s : Sys) (e : Ev) :
    s.trail <+: (step s e).trail ∨ RetentionOver s := by
  cases e with
  | write u r op b a =>
    left
    simp only [step]
    split
    · exact ⟨[entryFor s u r op b a], rfl⟩
    · exact ⟨[], List.append_nil _⟩
  | tick => exact Or.inl ⟨[], List.append_nil _⟩
  | editTrail i x => exact Or.inl ⟨[], List.append_nil _⟩
  | purge =>
    simp only [step]
    split
    · next h => exact Or.inr h
    · exact Or.inl ⟨[], List.append_nil _⟩
  | retrieve v =>
    left
    rw [(retrieve_keeps s v).2.1]
    exact ⟨[], List.append_nil _⟩
  | copyTrail v =>
    left
    rw [(copyTrail_keeps s v).2.1]
    exact ⟨[], List.append_nil _⟩

/-- An attempt to rewrite an audit trail entry changes nothing. -/
theorem trail_edit_refused (s : Sys) (i : Nat) (x : Entry) : step s (.editTrail i x) = s := rfl

/-- A modification keeps the value before the change in the trail, next to the new value. -/
theorem modify_keeps_prior_value (s : Sys) (u r : Nat) (b a : Option Nat) (hu : u ∈ s.authorized) :
    Logged u r .modify b a s.clock (step s (.write u r .modify b a)) := by
  simp [step, hu, Logged, entryFor]

/-! ## 11.10(c) and (e): retention, retrieval and copies -/

/-- The records and trail have been discarded. -/
def Purged (s : Sys) : Prop := s.purged = true

/-- 11.10(c) and (e) must not: records and their audit trail are never discarded before the
retention period ends. They are discarded together, so the trail is kept at least as long as the
records. -/
theorem r11_10_c_mustNot : NeverWithout step Purged RetentionOver := by
  intro s e notP nowP
  unfold Purged at notP nowP
  cases e with
  | write u r op b a =>
    simp only [step] at nowP
    split at nowP <;> simp_all
  | tick => simp_all [step]
  | editTrail i x => simp_all [step]
  | purge =>
    simp only [step] at nowP
    split at nowP
    · next h => exact h
    · exact absurd nowP notP
  | retrieve v =>
    rw [(retrieve_keeps s v).2.2] at nowP
    exact absurd nowP notP
  | copyTrail v =>
    rw [(copyTrail_keeps s v).2.2] at nowP
    exact absurd nowP notP

/-- The records have just been retrieved, accurately: the retrieval holds every change made. -/
def Retrieved (s : Sys) : Prop := s.retrieved = some s.changes

/-- 11.10(c) must: while the records are kept, an authorized person's request retrieves them in
full. -/
theorem r11_10_c_must (u : Nat) :
    DoesWhenAllowed step (.retrieve u) Retrieved (fun s => u ∈ s.authorized ∧ s.purged = false) := by
  intro s ⟨hu, hp⟩ _
  simp [step, hu, hp, Retrieved]

theorem r11_10_c_doNothingFails (u : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Ev)) (.retrieve u) Retrieved
      (fun s => u ∈ s.authorized ∧ s.purged = false) :=
  doNothing_fails_must _ _ _
    { authorized := [u], accessedBy := [], clock := 0, keepUntil := 0, changes := [], trail := [], purged := false, retrieved := none, agencyCopy := none }
    (by simp) (by simp [Retrieved])

/-- 11.10(e) must not (retention of the trail): before the retention period ends, no event
shortens or rewrites the audit trail. -/
theorem r11_10_e3_mustNot (s : Sys) (e : Ev) (h : ¬ RetentionOver s) :
    s.trail <+: (step s e).trail := by
  rcases r11_10_e2_mustNot s e with p | p
  · exact p
  · exact absurd p h

/-- The agency has a copy of the full current audit trail. -/
def TrailCopied (s : Sys) : Prop := s.agencyCopy = some s.trail

/-- 11.10(e) must (available for agency review and copying): while kept, an authorized person can
copy the trail in full for the agency. -/
theorem r11_10_e3_must (u : Nat) :
    DoesWhenAllowed step (.copyTrail u) TrailCopied (fun s => u ∈ s.authorized ∧ s.purged = false) := by
  intro s ⟨hu, hp⟩ _
  simp [step, hu, hp, TrailCopied]

theorem r11_10_e3_doNothingFails (u : Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Ev)) (.copyTrail u) TrailCopied
      (fun s => u ∈ s.authorized ∧ s.purged = false) :=
  doNothing_fails_must _ _ _
    { authorized := [u], accessedBy := [], clock := 0, keepUntil := 0, changes := [], trail := [], purged := false, retrieved := none, agencyCopy := none }
    (by simp) (by simp [TrailCopied])

/-! ## 11.10(d): access limited to authorized individuals -/

/-- User `u` has got into the system and read, copied or changed a record. -/
def Accessed (u : Nat) (s : Sys) : Prop := u ∈ s.accessedBy

/-- A name that was not on the access list before is on it after one more name is added only if
it is that name. -/
theorem new_on_list {l : List Nat} {u v : Nat} (hno : u ∉ l) (h : u ∈ l ++ [v]) : u = v := by
  simp only [List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact absurd h hno
  · exact h

/-- 11.10(d) must not: nobody who is not authorized ever gets into the system to read, copy or
change a record. -/
theorem r11_10_d_mustNot (u : Nat) :
    NeverWithout step (Accessed u) (fun s => u ∈ s.authorized) := by
  intro s e hno hyes
  unfold Accessed at hno hyes
  cases e with
  | write v r op b a =>
    simp only [step] at hyes
    split at hyes
    · next hv =>
      have h := new_on_list hno hyes
      subst h
      exact hv
    · exact absurd hyes hno
  | tick => exact absurd hyes hno
  | editTrail i x => exact absurd hyes hno
  | purge =>
    simp only [step] at hyes
    split at hyes
    · exact absurd hyes hno
    · exact absurd hyes hno
  | retrieve v =>
    simp only [step] at hyes
    split at hyes
    · next hv =>
      split at hyes
      · exact absurd hyes hno
      · have h := new_on_list hno hyes
        subst h
        exact hv
    · exact absurd hyes hno
  | copyTrail v =>
    simp only [step] at hyes
    split at hyes
    · next hv =>
      split at hyes
      · exact absurd hyes hno
      · have h := new_on_list hno hyes
        subst h
        exact hv
    · exact absurd hyes hno

/-- A user who is not authorized cannot read the records or copy the trail: the request changes
nothing. -/
theorem unauthorized_read_refused (s : Sys) (u : Nat) (h : u ∉ s.authorized) :
    step s (.retrieve u) = s ∧ step s (.copyTrail u) = s := by
  simp [step, h]

/-- Some audit trail entry names user `u`: `u` has changed a record. -/
def HasEntryBy (u : Nat) (s : Sys) : Prop := ∃ x ∈ s.trail, x.user = u

/-- 11.10(d): an attempt by someone who is not authorized leaves no audit trail entry under their
name, because it changes no record. -/
theorem r11_10_d_noEntryByUnauthorized (u : Nat) :
    NeverWithout step (HasEntryBy u) (fun s => u ∈ s.authorized) := by
  intro s e hno hyes
  unfold HasEntryBy at hno hyes
  cases e with
  | write v r op b a =>
    simp only [step] at hyes
    split at hyes
    · next hv =>
      obtain ⟨x, hx, hxu⟩ := hyes
      simp only [List.mem_append, List.mem_singleton] at hx
      cases hx with
      | inl h => exact absurd ⟨x, h, hxu⟩ hno
      | inr h =>
        subst h
        simp only [entryFor] at hxu
        subst hxu
        exact hv
    · exact absurd hyes hno
  | tick => exact absurd hyes hno
  | editTrail i x => exact absurd hyes hno
  | purge =>
    simp only [step] at hyes
    split at hyes
    · obtain ⟨x, hx, _⟩ := hyes
      simp at hx
    · exact absurd hyes hno
  | retrieve v =>
    rw [(retrieve_keeps s v).2.1] at hyes
    exact absurd hyes hno
  | copyTrail v =>
    rw [(copyTrail_keeps s v).2.1] at hyes
    exact absurd hyes hno

/-- 11.10(d) must: an authorized user can get in and do their work on the records. -/
theorem r11_10_d_must (u r : Nat) (op : Op) (b a : Option Nat) :
    DoesWhenAllowed step (.write u r op b a) (Accessed u) (fun s => u ∈ s.authorized) := by
  intro s hu _
  simp [step, hu, Accessed]

theorem r11_10_d_doNothingFails (u r : Nat) (op : Op) (b a : Option Nat) :
    ¬ DoesWhenAllowed (doNothing (E := Ev)) (.write u r op b a) (Accessed u)
      (fun s => u ∈ s.authorized) :=
  doNothing_fails_must _ _ _
    { authorized := [u], accessedBy := [], clock := 0, keepUntil := 0, changes := [], trail := [], purged := false, retrieved := none, agencyCopy := none }
    (by simp) (by simp [Accessed])

/-- Worked example: user 2 is not authorized, so user 2's attempt changes nothing. -/
example :
    let s : Sys := { authorized := [1], accessedBy := [], clock := 5, keepUntil := 100, changes := [], trail := [], purged := false, retrieved := none, agencyCopy := none }
    (step s (.write 2 7 .modify (some 1) (some 9))).trail = [] := by decide

/-- Worked example: user 2 is not authorized, so user 2 cannot read the records either, and is not
let in. -/
example :
    let s : Sys := { authorized := [1], accessedBy := [], clock := 5, keepUntil := 100, changes := [(7, some 9)], trail := [], purged := false, retrieved := none, agencyCopy := none }
    (step s (.retrieve 2)).retrieved = none ∧ (step s (.retrieve 2)).accessedBy = [] := by decide

/-! ## 11.10(g): authority checks -/

/-- The five things 11.10(g) says only authorized individuals can do. -/
inductive Action where
  | useSystem
  | signRecord
  | accessDevice
  | alterRecord
  | performOperation
  deriving Repr, DecidableEq

/-- All five, so none can be left out. -/
def Action.all : List Action :=
  [.useSystem, .signRecord, .accessDevice, .alterRecord, .performOperation]

theorem Action.all_complete (a : Action) : a ∈ Action.all := by
  cases a <;> simp [Action.all]

/-- The authority check run before a person does one of the five things. -/
structure AuthorityCheck where
  action           : Action
  identityVerified : Bool
  grantedForAction : Bool
  deriving Repr

def AuthorityCheck.complete (c : AuthorityCheck) : Bool := c.identityVerified && c.grantedForAction

/-- 11.10(g) must not: none of the five actions happens unless the person's identity was verified
and they hold authority for that specific action. -/
theorem r11_10_g_mustNot :
    NeverWithout (gatedStep AuthorityCheck.complete) Gated.Done (Gated.Complete AuthorityCheck.complete) :=
  gated_mustNot _

/-- 11.10(g) must: an authorized, verified person can do the action. -/
theorem r11_10_g_must :
    DoesWhenAllowed (gatedStep AuthorityCheck.complete) () Gated.Done (Gated.Complete AuthorityCheck.complete) :=
  gated_must _

theorem r11_10_g_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AuthorityCheck.complete) :=
  gated_doNothingFails _ { action := .useSystem, identityVerified := true, grantedForAction := true } rfl

/-- Authority for one action never stands in for another: without the grant for this action,
the check fails, whichever of the five it is. -/
theorem r11_10_g_everyAction (c : AuthorityCheck) (h : c.grantedForAction = false) :
    c.complete = false := by
  simp [AuthorityCheck.complete, h]

/-! ## 11.10(b): accurate and complete copies for the agency -/

/-- What a copy of a record handed to the agency includes. -/
structure CopySet where
  humanReadable            : Bool
  electronic               : Bool
  /-- The copy has been checked against the record and matches it: every value, date, time and
  unit as recorded (no rounding, shifted time zone or cut-off field). -/
  accurate                 : Bool
  everyField               : Bool
  signatureManifestations  : Bool
  auditTrail               : Bool
  deriving Repr

def CopySet.complete (c : CopySet) : Bool :=
  c.humanReadable && c.electronic && c.accurate && c.everyField && c.signatureManifestations &&
    c.auditTrail

/-- 11.10(b) must not: a copy is never handed over as the record unless it is in both forms,
checked to match the record, and complete: every field, the signature manifestations, and the
record's audit trail. -/
theorem r11_10_b_mustNot :
    NeverWithout (gatedStep CopySet.complete) Gated.Done (Gated.Complete CopySet.complete) :=
  gated_mustNot _

/-- 11.10(b) must: the system can produce such a copy and it is handed over. -/
theorem r11_10_b_must :
    DoesWhenAllowed (gatedStep CopySet.complete) () Gated.Done (Gated.Complete CopySet.complete) :=
  gated_must _

theorem r11_10_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CopySet.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true⟩ rfl

/-- Worked example: an export that carries every field but has rounded a value does not match the
record, so it is not handed over as the record. -/
example : CopySet.complete ⟨true, true, false, true, true, true⟩ = false := by decide

/-! ## 11.10(i): people who develop, maintain or use the system -/

/-- The documented determination for one person and their assigned tasks on the system. -/
structure Qualification where
  education             : Bool
  training              : Bool
  experience            : Bool
  determinationRecorded : Bool
  deriving Repr

def Qualification.complete (q : Qualification) : Bool :=
  q.education && q.training && q.experience && q.determinationRecorded

/-- 11.10(i) must not: no one develops, maintains or uses the system for a task until a recorded
determination shows their education, training and experience for that task. -/
theorem r11_10_i_mustNot :
    NeverWithout (gatedStep Qualification.complete) Gated.Done (Gated.Complete Qualification.complete) :=
  gated_mustNot _

theorem r11_10_i_must :
    DoesWhenAllowed (gatedStep Qualification.complete) () Gated.Done (Gated.Complete Qualification.complete) :=
  gated_must _

theorem r11_10_i_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Qualification.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-! ## 11.10(j): written accountability policy -/

/-- What must be in place before a person may sign electronically. -/
structure SignerAccountability where
  policyWritten  : Bool
  policyApproved : Bool
  acknowledged   : Bool
  deriving Repr

def SignerAccountability.complete (a : SignerAccountability) : Bool :=
  a.policyWritten && a.policyApproved && a.acknowledged

/-- 11.10(j) must not: no one is issued an electronic signature, or signs with one, until the
written accountability policy is approved and they have acknowledged it. -/
theorem r11_10_j_mustNot :
    NeverWithout (gatedStep SignerAccountability.complete) Gated.Done
      (Gated.Complete SignerAccountability.complete) :=
  gated_mustNot _

theorem r11_10_j_must :
    DoesWhenAllowed (gatedStep SignerAccountability.complete) () Gated.Done
      (Gated.Complete SignerAccountability.complete) :=
  gated_must _

theorem r11_10_j_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SignerAccountability.complete) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-! ## 11.10(k)(2): change control for systems documentation -/

/-- The change record a revision of systems documentation needs before it takes effect. -/
structure DocChange where
  changeDescribed  : Bool
  approved         : Bool
  datedInSequence  : Bool
  priorVersionKept : Bool
  deriving Repr

def DocChange.complete (c : DocChange) : Bool :=
  c.changeDescribed && c.approved && c.datedInSequence && c.priorVersionKept

/-- 11.10(k)(2) must not: a revision of systems documentation never takes effect without its
change record: what changed, its approval, its date in sequence, and the prior version kept. -/
theorem r11_10_k2_mustNot :
    NeverWithout (gatedStep DocChange.complete) Gated.Done (Gated.Complete DocChange.complete) :=
  gated_mustNot _

theorem r11_10_k2_must :
    DoesWhenAllowed (gatedStep DocChange.complete) () Gated.Done (Gated.Complete DocChange.complete) :=
  gated_must _

theorem r11_10_k2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete DocChange.complete) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

end GmpRules.Part11.S11_10
