import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 117.35: sanitary operations (human food)

Most hard rules in this section are checklist gates (`Gated` in `Core.lean`): a step happens only when
every item on its list is true. The proof is only as good as the list, so each list below names every
item the requirement's plain English names. Two rules are about conditions that can be lost after work
has started (the plant goes bad, a pest turns up). Those are interlocks (`Interlock.lean`): food work
starts only while the condition holds, and stops the moment it is lost.

* the plant is used for food work only while it is clean, sanitary and in repair (117.35(a));
* a cleaner or sanitizer is used only when it is free from undesirable microorganisms, safe and
  adequate as used, and verified to be so (117.35(b)(1));
* a toxic material is in a plant where food is processed or exposed only for one of the four listed
  purposes (117.35(b)(1)(i)-(iv));
* toxic cleaning compounds, sanitizing agents and pesticide chemicals are identified and held apart
  (117.35(b)(2));
* no animal is in any area of the plant except a guard, guide or pest-detecting dog in an area judged
  unlikely to be contaminated by it, and food work stops where pest activity is found (117.35(c));
* low-moisture food-contact surfaces are used only clean, dry and sanitary (117.35(d)(1));
* in wet processing, food-contact surfaces are cleaned and sanitized before use and after any
  interruption that may have contaminated them (117.35(d)(2)).
-/

namespace GmpRules.Part117.S117_35
open GmpRules

/-! ## 117.35(a): the plant is clean, sanitary and in repair -/

/-- The state of the plant (buildings, fixtures and other physical facilities) where food work would run. -/
structure PlantState where
  clean                : Bool  -- clean
  sanitary             : Bool  -- sanitary
  noAdulteratingDamage : Bool  -- no disrepair that could adulterate food (peeling paint, leaks, broken fixtures)
  deriving Repr, DecidableEq

def PlantState.ok (p : PlantState) : Bool := p.clean && p.sanitary && p.noAdulteratingDamage

/-- Must not: food work is never running in an area that is not clean, sanitary and in repair,
whether the area was bad before work started or went bad while it ran. -/
theorem plant_mustNot :
    NeverBecomes (interlockStep PlantState.ok) (Interlocked.RunningUnmet PlantState.ok) :=
  interlock_mustNot PlantState.ok

/-- Must: food work can start in an area that is clean, sanitary and in repair. -/
theorem plant_must :
    DoesWhenAllowed (interlockStep PlantState.ok) .start Interlocked.Running
      (Interlocked.Ready PlantState.ok) :=
  interlock_must PlantState.ok

/-- A plant that never runs food work fails the must. -/
theorem plant_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent PlantState)) .start Interlocked.Running
      (Interlocked.Ready PlantState.ok) :=
  interlock_doNothingFails PlantState.ok ⟨true, true, true⟩ rfl

/-- The roof starts leaking over the line while food work runs: the work stops at once. -/
theorem plant_damage_stops (s : Interlocked PlantState) (p : PlantState)
    (hp : p.ok = false) :
    (interlockStep PlantState.ok s (.conditionBecomes p)).running = false :=
  interlock_loss_stops PlantState.ok s p hp

/-- A leaking roof stops food work, however clean the floor. -/
example : PlantState.ok ⟨true, true, false⟩ = false := by decide

/-! ## 117.35(b)(1): cleaners and sanitizers -/

/-- One cleaning compound or sanitizing agent, before it is used. -/
structure Cleaner where
  freeOfUndesirableMicrobes : Bool  -- free from undesirable microorganisms
  safeAsUsed                : Bool  -- safe under the conditions of use
  adequateAsUsed            : Bool  -- works at the strength, contact time and temperature used
  verified                  : Bool  -- the three above verified by an effective means (letter of guarantee, certificate, or examination)
  deriving Repr, DecidableEq

def Cleaner.ok (c : Cleaner) : Bool :=
  c.freeOfUndesirableMicrobes && c.safeAsUsed && c.adequateAsUsed && c.verified

theorem cleaner_mustNot :
    NeverWithout (gatedStep Cleaner.ok) Gated.Done (Gated.Complete Cleaner.ok) :=
  gated_mustNot Cleaner.ok

theorem cleaner_must :
    DoesWhenAllowed (gatedStep Cleaner.ok) () Gated.Done (Gated.Complete Cleaner.ok) :=
  gated_must Cleaner.ok

theorem cleaner_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Cleaner.ok) :=
  gated_doNothingFails Cleaner.ok ⟨true, true, true, true⟩ rfl

/-- A sanitizer that is fine but was never verified is not used. -/
example : Cleaner.ok ⟨true, true, true, false⟩ = false := by decide

/-! ## 117.35(b)(1)(i)-(iv): only four reasons let a toxic material into the plant -/

/-- Why a toxic material would be used or stored where food is processed or exposed. -/
inductive Purpose where
  | cleanAndSanitary   -- (i) required to maintain clean and sanitary conditions
  | laboratoryTesting  -- (ii) necessary for laboratory testing procedures
  | maintenance        -- (iii) necessary for plant and equipment maintenance and operation
  | operations         -- (iv) necessary for use in the plant's operations
  | other              -- any other reason
  deriving Repr, DecidableEq

def Purpose.allowed : Purpose → Bool
  | .other => false
  | _      => true

/-- A toxic material about to be brought in or kept. -/
structure ToxicEntry where
  purpose : Option Purpose  -- none: nobody has stated a purpose
  deriving Repr, DecidableEq

def ToxicEntry.ok (t : ToxicEntry) : Bool :=
  match t.purpose with
  | some p => p.allowed
  | none   => false

theorem toxic_mustNot :
    NeverWithout (gatedStep ToxicEntry.ok) Gated.Done (Gated.Complete ToxicEntry.ok) :=
  gated_mustNot ToxicEntry.ok

theorem toxic_must :
    DoesWhenAllowed (gatedStep ToxicEntry.ok) () Gated.Done (Gated.Complete ToxicEntry.ok) :=
  gated_must ToxicEntry.ok

theorem toxic_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ToxicEntry.ok) :=
  gated_doNothingFails ToxicEntry.ok ⟨some .cleanAndSanitary⟩ rfl

/-- No stated purpose, or a purpose outside the four, keeps the material out. -/
theorem no_purpose_no_toxic : ToxicEntry.ok ⟨none⟩ = false ∧ ToxicEntry.ok ⟨some .other⟩ = false := by
  decide

/-! ## 117.35(b)(2): toxic materials identified and held apart -/

/-- A toxic cleaning compound, sanitizing agent or pesticide chemical, as it is held. -/
structure ToxicStorage where
  identified        : Bool  -- labeled with what it is
  heldApart         : Bool  -- held and stored where it cannot reach food, food-contact surfaces or packaging
  deriving Repr, DecidableEq

def ToxicStorage.ok (s : ToxicStorage) : Bool := s.identified && s.heldApart

theorem storage_mustNot :
    NeverWithout (gatedStep ToxicStorage.ok) Gated.Done (Gated.Complete ToxicStorage.ok) :=
  gated_mustNot ToxicStorage.ok

theorem storage_must :
    DoesWhenAllowed (gatedStep ToxicStorage.ok) () Gated.Done (Gated.Complete ToxicStorage.ok) :=
  gated_must ToxicStorage.ok

theorem storage_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ToxicStorage.ok) :=
  gated_doNothingFails ToxicStorage.ok ⟨true, true⟩ rfl

/-! ## 117.35(c): no pests in any area; the dog exception -/

/-- An animal that would be let into, or found in, an area of the plant. -/
structure AnimalEntry where
  permittedDog   : Bool  -- a guard, guide, or pest-detecting dog (anything else is a pest here)
  areaCleared    : Bool  -- the firm judged in writing that a dog in THIS area is unlikely to contaminate
                         -- food, food-contact surfaces or food-packaging materials
  deriving Repr, DecidableEq

def AnimalEntry.ok (a : AnimalEntry) : Bool := a.permittedDog && a.areaCleared

/-- Must not: no animal is ever allowed in an area unless it is a permitted dog in a cleared area. -/
theorem animal_mustNot :
    NeverWithout (gatedStep AnimalEntry.ok) Gated.Done (Gated.Complete AnimalEntry.ok) :=
  gated_mustNot AnimalEntry.ok

/-- Must: a guide dog can enter an area cleared for it. -/
theorem animal_must :
    DoesWhenAllowed (gatedStep AnimalEntry.ok) () Gated.Done (Gated.Complete AnimalEntry.ok) :=
  gated_must AnimalEntry.ok

/-- A plant that turns away even a guide dog in a cleared area fails the must. -/
theorem animal_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AnimalEntry.ok) :=
  gated_doNothingFails AnimalEntry.ok ⟨true, true⟩ rfl

/-- A cat kept "for the mice" is a pest: it is never allowed, in any area. -/
example : AnimalEntry.ok ⟨false, true⟩ = false := by decide

/-- Food work in an area, given what was last found there. -/
structure AreaWork where
  noPestActivity : Bool  -- no pest, and no fresh sign of one, found in the area since it was last cleared
  deriving Repr, DecidableEq

def AreaWork.ok (w : AreaWork) : Bool := w.noPestActivity

/-- Must not: food work is never running in an area where pest activity is found and not yet
cleared, whether it was found before work started or while it ran (D0). -/
theorem pest_area_mustNot :
    NeverBecomes (interlockStep AreaWork.ok) (Interlocked.RunningUnmet AreaWork.ok) :=
  interlock_mustNot AreaWork.ok

/-- Must: food work can start in an area with no pest activity. -/
theorem pest_area_must :
    DoesWhenAllowed (interlockStep AreaWork.ok) .start Interlocked.Running
      (Interlocked.Ready AreaWork.ok) :=
  interlock_must AreaWork.ok

/-- A plant that never runs food work, even in an area free of pests, fails the must. -/
theorem pest_area_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent AreaWork)) .start Interlocked.Running
      (Interlocked.Ready AreaWork.ok) :=
  interlock_doNothingFails AreaWork.ok ⟨true⟩ rfl

/-- A pest found in an area while food work runs there stops the work at once. -/
theorem pest_found_stops (s : Interlocked AreaWork) :
    (interlockStep AreaWork.ok s (.conditionBecomes ⟨false⟩)).running = false :=
  interlock_loss_stops AreaWork.ok s _ rfl

/-! ## 117.35(d)(1): low-moisture food-contact surfaces clean, dry and sanitary before use -/

/-- A food-contact surface used for low-moisture food, before use. -/
structure DrySurface where
  clean             : Bool
  dry               : Bool
  sanitaryCondition : Bool
  wetCleaned        : Bool  -- it was wet-cleaned since last use
  sanitized         : Bool  -- it was sanitized after that wet cleaning
  deriving Repr, DecidableEq

/-- Clean, dry and sanitary; and, after any wet cleaning, sanitized as well (D0: every wet cleaning
is treated as one where sanitizing is necessary). -/
def DrySurface.ok (s : DrySurface) : Bool :=
  s.clean && s.dry && s.sanitaryCondition && (!s.wetCleaned || s.sanitized)

theorem dry_mustNot :
    NeverWithout (gatedStep DrySurface.ok) Gated.Done (Gated.Complete DrySurface.ok) :=
  gated_mustNot DrySurface.ok

theorem dry_must :
    DoesWhenAllowed (gatedStep DrySurface.ok) () Gated.Done (Gated.Complete DrySurface.ok) :=
  gated_must DrySurface.ok

theorem dry_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete DrySurface.ok) :=
  gated_doNothingFails DrySurface.ok ⟨true, true, true, true, true⟩ rfl

/-- A wet-cleaned surface that is still damp is not used, even if it was sanitized. -/
example : DrySurface.ok ⟨true, false, true, true, true⟩ = false := by decide

/-- A wet-cleaned surface that is dry but was not sanitized is not used. A firm that decides some
surfaces need no sanitizing after wet cleaning does so as a variation point, not under this rule. -/
theorem wet_cleaned_unsanitized_blocked : DrySurface.ok ⟨true, true, true, true, false⟩ = false := by
  decide

/-! ## 117.35(d)(2): wet processing: clean and sanitize before use and after an interruption -/

/-- A food-contact surface in wet processing, before use or before work resumes. -/
structure WetSurface where
  cleaned               : Bool  -- cleaned before this use
  sanitized             : Bool  -- sanitized before this use
  sinceLastInterruption : Bool  -- the cleaning and sanitizing came after the last interruption
                                -- during which the surface may have become contaminated
  deriving Repr, DecidableEq

def WetSurface.ok (s : WetSurface) : Bool := s.cleaned && s.sanitized && s.sinceLastInterruption

theorem wet_mustNot :
    NeverWithout (gatedStep WetSurface.ok) Gated.Done (Gated.Complete WetSurface.ok) :=
  gated_mustNot WetSurface.ok

theorem wet_must :
    DoesWhenAllowed (gatedStep WetSurface.ok) () Gated.Done (Gated.Complete WetSurface.ok) :=
  gated_must WetSurface.ok

theorem wet_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete WetSurface.ok) :=
  gated_doNothingFails WetSurface.ok ⟨true, true, true⟩ rfl

/-- After a break in which the line may have been contaminated, the morning's sanitizing no longer counts. -/
example : WetSurface.ok ⟨true, true, false⟩ = false := by decide

end GmpRules.Part117.S117_35
