/-!
# Core: the shape every rule in this rule set takes

Most GMP requirements say two things at once:

* a **must not**: "this never happens unless that condition holds"
  (a lot is never released unless the quality control unit approved it), and
* a **must**: "when the condition holds, the thing can and does happen"
  (an approved lot can actually be released).

A rule written only as a "must not" has a trap: a system that does nothing at all obeys it.
A warehouse that never releases anything never releases an unapproved lot. That is why every
rule here is a *pair*, and why every pair comes with a proof that the do-nothing system
**fails** the "must".

A process is modelled as a *state* (what is true now) and *events* (what can happen next).
`step s e` is the state after event `e` happens in state `s`.
-/

namespace GmpRules

/-- Run a list of events, one after another, from a starting state. -/
def run {S E : Type} (step : S → E → S) (s : S) : List E → S
  | []      => s
  | e :: es => run step (step s e) es

/-- The system that ignores every event: the state never changes. -/
def doNothing {S E : Type} (s : S) (_e : E) : S := s

/-- **Must not.** `done` never becomes true unless `guard` held just before.
Example: a lot never becomes released unless the quality control unit had approved it. -/
def NeverWithout {S E : Type} (step : S → E → S) (done guard : S → Prop) : Prop :=
  ∀ s e, ¬ done s → done (step s e) → guard s

/-- **Must.** Whenever `guard` holds and `done` is not yet true, the event `act` makes it true.
Example: when a lot is approved, the release event actually releases it. -/
def DoesWhenAllowed {S E : Type} (step : S → E → S) (act : E) (done guard : S → Prop) : Prop :=
  ∀ s, guard s → ¬ done s → done (step s act)

/-- **Must not, as an invariant.** A bad condition never becomes true, whatever happens. -/
def NeverBecomes {S E : Type} (step : S → E → S) (bad : S → Prop) : Prop :=
  ∀ s e, ¬ bad s → ¬ bad (step s e)

/-- The trap, proved once for every rule: the do-nothing system obeys every "must not". -/
theorem doNothing_obeys_mustNot {S E : Type} (done guard : S → Prop) :
    NeverWithout (doNothing (E := E)) done guard := by
  intro s e notDone nowDone
  exact absurd nowDone notDone

/-- The do-nothing system also obeys every "never becomes" invariant. -/
theorem doNothing_obeys_neverBecomes {S E : Type} (bad : S → Prop) :
    NeverBecomes (doNothing (E := E)) bad := by
  intro s e h
  exact h

/-- The way out of the trap, proved once for every rule: if there is even one state where the
action is allowed but not yet done, the do-nothing system **fails** the "must". -/
theorem doNothing_fails_must {S E : Type} (act : E) (done guard : S → Prop)
    (s : S) (allowed : guard s) (notYet : ¬ done s) :
    ¬ DoesWhenAllowed (doNothing (E := E)) act done guard := by
  intro must
  exact notYet (must s allowed notYet)

/-- A "never becomes" invariant holds after any sequence of events. -/
theorem neverBecomes_run {S E : Type} (step : S → E → S) (bad : S → Prop)
    (h : NeverBecomes step bad) : ∀ (s : S) (es : List E), ¬ bad s → ¬ bad (run step s es)
  | _, [],      hs => hs
  | s, e :: es, hs => neverBecomes_run step bad h (step s e) es (h s e hs)


/-! ## The most common GMP shape: an action allowed only when a checklist is complete

"A sample is tested only when its label shows the material, lot, container, date and collector."
"A method is used only when its accuracy, sensitivity, specificity and reproducibility are
documented." Each section defines its own checklist type `C` and what "complete" means; the
three proofs below then come for free, and each section restates them under its own names. -/

/-- A checklist and whether the gated action has happened. -/
structure Gated (C : Type) where
  checklist : C
  done      : Bool

/-- The gated action happens only when the checklist is complete. -/
def gatedStep {C : Type} (complete : C → Bool) (g : Gated C) (_e : Unit) : Gated C :=
  if complete g.checklist then { g with done := true } else g

/-- The action has happened. -/
def Gated.Done {C : Type} (g : Gated C) : Prop := g.done = true

/-- The checklist is complete. -/
def Gated.Complete {C : Type} (complete : C → Bool) (g : Gated C) : Prop := complete g.checklist = true

/-- Must not: the action never happens with an incomplete checklist. -/
theorem gated_mustNot {C : Type} (complete : C → Bool) :
    NeverWithout (gatedStep complete) Gated.Done (Gated.Complete complete) := by
  intro g e notDone nowDone
  unfold Gated.Done at notDone nowDone
  unfold gatedStep at nowDone
  split at nowDone
  · next h => exact h
  · exact absurd nowDone notDone

/-- Must: with a complete checklist, the action happens. -/
theorem gated_must {C : Type} (complete : C → Bool) :
    DoesWhenAllowed (gatedStep complete) () Gated.Done (Gated.Complete complete) := by
  intro g h _
  unfold Gated.Complete at h
  simp [gatedStep, h, Gated.Done]

/-- The trap: if any complete checklist exists, doing nothing fails the "must". -/
theorem gated_doNothingFails {C : Type} (complete : C → Bool) (c : C) (h : complete c = true) :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete complete) :=
  doNothing_fails_must () Gated.Done (Gated.Complete complete) { checklist := c, done := false }
    h (by simp [Gated.Done])

/-- Who made a decision. GMP rules care a great deal about *who* may decide. -/
inductive Role where
  | qualityControlUnit
  | production
  | supervisor
  | medical
  | other
  deriving Repr, DecidableEq

end GmpRules
