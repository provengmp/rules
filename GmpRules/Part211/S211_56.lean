import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 211.56: sanitation

The hard rules:

* (a) a building used for drug product is free of infestation;
* (b) cleaning runs under a written procedure that assigns responsibility and describes schedules,
  methods, equipment and materials;
* (c) pest-control, fumigating, cleaning and sanitizing agents are used only under a written
  procedure, and a rodenticide, insecticide or fungicide only if it is registered and used in
  accordance with the Federal Insecticide, Fungicide, and Rodenticide Act (FIFRA);
* (d) the sanitation procedures apply to everyone who does the work, contractors and temporary
  employees included.

That the procedures are **followed** is proved once for every section in `S211_22.lean` (a departure
is never "followed"; it starts a deviation). "Clean and sanitary", "timely", "sufficient detail" and
"suitable" are judgments, named in the YAML.
-/

namespace GmpRules.Part211.S211_56
open GmpRules

/-! ## (a) Free of infestation -/

/-- What is known about pests in a building. -/
structure PestStatus where
  infested : Bool   -- rodents, birds, insects or other vermin found, and not yet eliminated
  deriving Repr, DecidableEq

def PestStatus.clear (p : PestStatus) : Bool := !p.infested

/-- 211.56(a) must not: no drug operation runs in an infested building. When an infestation is
found, the operations stop until it is eliminated. -/
theorem r211_56_a_mustNot :
    NeverBecomes (interlockStep PestStatus.clear) (Interlocked.RunningUnmet PestStatus.clear) :=
  interlock_mustNot _

/-- 211.56(a) must: in a building free of infestation, operations can run. -/
theorem r211_56_a_must :
    DoesWhenAllowed (interlockStep PestStatus.clear) .start Interlocked.Running
      (Interlocked.Ready PestStatus.clear) :=
  interlock_must _

theorem r211_56_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent PestStatus)) .start Interlocked.Running
      (Interlocked.Ready PestStatus.clear) :=
  interlock_doNothingFails _ { infested := false } rfl

/-- Finding an infestation stops the work at once. -/
theorem infestation_stops_work (s : Interlocked PestStatus) :
    (interlockStep PestStatus.clear s (.conditionBecomes { infested := true })).running = false :=
  interlock_loss_stops _ _ _ rfl

/-! ## (b) The written cleaning procedure, and (d) who it applies to -/

/-- What the written sanitation procedure covers. -/
structure CleaningProcedure where
  responsibilityAssigned : Bool
  schedules              : Bool
  methods                : Bool
  equipment              : Bool
  materials              : Bool
  deriving Repr, DecidableEq

def CleaningProcedure.complete (p : CleaningProcedure) : Bool :=
  p.responsibilityAssigned && p.schedules && p.methods && p.equipment && p.materials

def fullProcedure : CleaningProcedure :=
  { responsibilityAssigned := true, schedules := true, methods := true, equipment := true, materials := true }

/-- 211.56(b) must not: a sanitation procedure is never put into effect with one of the five parts
missing. -/
theorem r211_56_b_mustNot :
    NeverWithout (gatedStep CleaningProcedure.complete) Gated.Done (Gated.Complete CleaningProcedure.complete) :=
  gated_mustNot _

/-- 211.56(b) must: a complete procedure can be put into effect. -/
theorem r211_56_b_must :
    DoesWhenAllowed (gatedStep CleaningProcedure.complete) () Gated.Done
      (Gated.Complete CleaningProcedure.complete) :=
  gated_must _

theorem r211_56_b_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CleaningProcedure.complete) :=
  gated_doNothingFails _ fullProcedure rfl

/-- A procedure that names nobody as responsible is not complete. -/
theorem no_owner_not_complete :
    CleaningProcedure.complete { fullProcedure with responsibilityAssigned := false } = false := rfl

/-- Who does the sanitation work. -/
inductive Worker where
  | fullTimeEmployee
  | temporaryEmployee
  | contractor
  deriving Repr, DecidableEq

/-- One sanitation job: who did it, and whether it was done under the firm's procedures. -/
structure Job where
  worker         : Worker
  underProcedure : Bool
  deriving Repr, DecidableEq

/-- Jobs accepted as done. -/
structure SanitationLog where
  accepted : List Job
  deriving Repr

inductive SanitationEvent where
  | accept (j : Job)
  deriving Repr

/-- A job is accepted only when it was done under the firm's procedures. Nothing here asks who did
it: that is the rule. -/
def sanitationStep (s : SanitationLog) : SanitationEvent → SanitationLog
  | .accept j => if j.underProcedure then { accepted := j :: s.accepted } else s

/-- Some accepted job, by anyone, was done outside the procedures. -/
def AcceptedOutsideProcedure (s : SanitationLog) : Prop := ∃ j ∈ s.accepted, j.underProcedure = false

/-- 211.56(d) must not: no sanitation work is accepted outside the firm's procedures, whoever did it. -/
theorem r211_56_d_mustNot : NeverBecomes sanitationStep AcceptedOutsideProcedure := by
  intro s e good bad
  cases e with
  | accept j =>
      simp only [sanitationStep] at bad
      split at bad
      · next ok =>
          obtain ⟨x, hx, hout⟩ := bad
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp [ok] at hout
          · exact good ⟨x, hx, hout⟩
      · exact good bad

def Accepted (j : Job) (s : SanitationLog) : Prop := j ∈ s.accepted

/-- 211.56(d) must: work done under the procedures is accepted, for every kind of worker. -/
theorem r211_56_d_must (w : Worker) :
    DoesWhenAllowed sanitationStep (.accept { worker := w, underProcedure := true })
      (Accepted { worker := w, underProcedure := true }) (fun _ => True) := by
  intro s _ _
  simp [sanitationStep, Accepted]

theorem r211_56_d_doNothingFails (w : Worker) :
    ¬ DoesWhenAllowed (doNothing (E := SanitationEvent)) (.accept { worker := w, underProcedure := true })
      (Accepted { worker := w, underProcedure := true }) (fun _ => True) :=
  doNothing_fails_must _ _ _ { accepted := [] } trivial (by simp [Accepted])

/-- A contractor who works outside the procedures gets no exception: nothing is accepted. -/
theorem contractor_gets_no_exception (s : SanitationLog) :
    sanitationStep s (.accept { worker := .contractor, underProcedure := false }) = s := by
  simp [sanitationStep]

/-! ## (c) Pest-control, fumigating, cleaning and sanitizing agents -/

/-- The kinds of agent 211.56(c) names. -/
inductive AgentKind where
  | rodenticide
  | insecticide
  | fungicide
  | fumigating
  | cleaningOrSanitizing
  deriving Repr, DecidableEq

/-- The last sentence of (c) names three of them. -/
def AgentKind.namedInFifraSentence : AgentKind → Bool
  | .rodenticide | .insecticide | .fungicide => true
  | .fumigating | .cleaningOrSanitizing      => false

/-- One planned use of an agent. -/
structure AgentUse where
  kind             : AgentKind
  writtenProcedure : Bool   -- a written procedure covers this agent and this use
  registered       : Bool   -- registered under FIFRA
  usedPerAct       : Bool   -- used in accordance with FIFRA, which means as its label says
  deriving Repr, DecidableEq

def AgentUse.inWriting (u : AgentUse) : Bool := u.writtenProcedure

/-- Allowed: covered by a written procedure and, for the three named kinds, registered and used in
accordance with the Act. -/
def AgentUse.allowed (u : AgentUse) : Bool :=
  u.writtenProcedure && (!u.kind.namedInFifraSentence || (u.registered && u.usedPerAct))

/-- 211.56(c) must not: no agent is used without a written procedure, and no rodenticide,
insecticide or fungicide is used unless registered and used in accordance with FIFRA. -/
theorem r211_56_c_mustNot :
    NeverWithout (gatedStep AgentUse.allowed) Gated.Done (Gated.Complete AgentUse.allowed) :=
  gated_mustNot _

/-- 211.56(c) must: an allowed agent can be used, so pests can actually be controlled. -/
theorem r211_56_c_must :
    DoesWhenAllowed (gatedStep AgentUse.allowed) () Gated.Done (Gated.Complete AgentUse.allowed) :=
  gated_must _

theorem r211_56_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AgentUse.allowed) :=
  gated_doNothingFails _
    { kind := .rodenticide, writtenProcedure := true, registered := true, usedPerAct := true } rfl

/-- What "allowed" guarantees for the three named kinds. -/
theorem allowed_pesticide_is_registered (u : AgentUse) (ok : u.allowed = true)
    (named : u.kind.namedInFifraSentence = true) : u.registered = true ∧ u.usedPerAct = true := by
  simp [AgentUse.allowed, named] at ok
  exact ok.2

/-- An unregistered insecticide is never allowed, even with a written procedure. -/
example : AgentUse.allowed
    { kind := .insecticide, writtenProcedure := true, registered := false, usedPerAct := true } = false := rfl

end GmpRules.Part211.S211_56
