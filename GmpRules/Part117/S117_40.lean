import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 117.40: equipment and utensils (food)

Most of 117.40 is judgment ("adequately cleanable", "appropriately", "appropriate clean and sanitary
condition"). Five hard rules sit inside it, and each is an interlock (`Interlock.lean`): the work runs
only while its condition holds, and it stops the moment the condition is lost.

* **Food-contact surfaces (117.40(a)(4), (a)(5), (b)).** Food touches a surface only while that
  surface is corrosion-resistant, made of nontoxic material, rated for the environment, the food, and
  any cleaning and sanitizing it gets, and every seam on it is smoothly bonded or kept sealed.
* **Cold storage (117.40(e)).** Food that can support microbial growth is held in a freezer or cold
  storage compartment only while that compartment has a thermometer or temperature device installed so
  it shows the compartment's temperature accurately.
* **Instruments (117.40(f)).** A step whose safety depends on a temperature, pH, acidity, water
  activity or similar reading runs only while each instrument it relies on is within its accuracy and
  precision limits and its maintenance is current.
* **Compressed air and gases (117.40(g)).** Air or gas is introduced into food, or used to clean a
  food-contact surface, only while it is treated so it cannot carry unlawful indirect food additives.
-/

namespace GmpRules.Part117.S117_40
open GmpRules

/-! ## 117.40(a)(4), (a)(5), (b): food-contact surfaces -/

/-- A food-contact surface, as it stands while food is on it. -/
structure Surface where
  corrosionResistant : Bool  -- (a)(4) resists corrosion in contact with the food
  nontoxic           : Bool  -- (a)(5) made of nontoxic material
  ratedForUse        : Bool  -- (a)(5) designed to withstand its environment, the food, and any cleaning and sanitizing
  hasSeams           : Bool  -- the surface has seams
  seamsSealed        : Bool  -- (b) each seam is smoothly bonded or kept sealed so nothing collects in it
  deriving Repr, DecidableEq

def Surface.ok (s : Surface) : Bool :=
  s.corrosionResistant && s.nontoxic && s.ratedForUse && (!s.hasSeams || s.seamsSealed)

/-- Must not: food is never in contact with a surface that fails any of these. -/
theorem surface_mustNot : NeverBecomes (interlockStep Surface.ok) (Interlocked.RunningUnmet Surface.ok) :=
  interlock_mustNot Surface.ok

/-- Must: a surface that meets them all can be used. -/
theorem surface_must :
    DoesWhenAllowed (interlockStep Surface.ok) .start Interlocked.Running (Interlocked.Ready Surface.ok) :=
  interlock_must Surface.ok

/-- A plant that never uses any equipment fails the must. -/
theorem surface_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Surface)) .start Interlocked.Running
      (Interlocked.Ready Surface.ok) :=
  interlock_doNothingFails Surface.ok ⟨true, true, true, false, false⟩ rfl

/-- A seam that opens up (a cracked weld, a lifted gasket) stops food contact at once. -/
theorem open_seam_stops (st : Interlocked Surface) :
    (interlockStep Surface.ok st (.conditionBecomes ⟨true, true, true, true, false⟩)).running = false :=
  interlock_loss_stops Surface.ok st _ rfl

/-- A surface that corrodes in contact with an acid food is refused, whatever else is true. -/
example : Surface.ok ⟨false, true, true, false, false⟩ = false := by decide

/-! ## 117.40(e): a temperature device in every cold compartment -/

/-- One freezer or cold storage compartment holding food that can support microbial growth. -/
structure ColdCompartment where
  deviceFitted        : Bool  -- an indicating thermometer, temperature-measuring or temperature-recording device
  showsCompartmentTemp : Bool -- installed so it shows the temperature within the compartment accurately
  deriving Repr, DecidableEq

def ColdCompartment.ok (c : ColdCompartment) : Bool := c.deviceFitted && c.showsCompartmentTemp

theorem cold_mustNot :
    NeverBecomes (interlockStep ColdCompartment.ok) (Interlocked.RunningUnmet ColdCompartment.ok) :=
  interlock_mustNot ColdCompartment.ok

theorem cold_must :
    DoesWhenAllowed (interlockStep ColdCompartment.ok) .start Interlocked.Running
      (Interlocked.Ready ColdCompartment.ok) :=
  interlock_must ColdCompartment.ok

theorem cold_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent ColdCompartment)) .start Interlocked.Running
      (Interlocked.Ready ColdCompartment.ok) :=
  interlock_doNothingFails ColdCompartment.ok ⟨true, true⟩ rfl

/-- A thermometer by the door that reads the room, not the compartment, does not count. -/
example : ColdCompartment.ok ⟨true, false⟩ = false := by decide

/-! ## 117.40(f): instruments that control microbial growth -/

/-- The instruments a step relies on, at the moment it runs. Days are numbers. -/
structure Instruments where
  withinLimits     : Bool  -- each one's last check showed it accurate and precise within its limits
  today            : Nat
  checkDue         : Nat   -- the date the next accuracy check or maintenance falls due
  enoughForUse     : Bool  -- there is an instrument for every point the step must measure or control
  deriving Repr, DecidableEq

def Instruments.ok (i : Instruments) : Bool :=
  i.withinLimits && decide (i.today ≤ i.checkDue) && i.enoughForUse

theorem instruments_mustNot :
    NeverBecomes (interlockStep Instruments.ok) (Interlocked.RunningUnmet Instruments.ok) :=
  interlock_mustNot Instruments.ok

theorem instruments_must :
    DoesWhenAllowed (interlockStep Instruments.ok) .start Interlocked.Running
      (Interlocked.Ready Instruments.ok) :=
  interlock_must Instruments.ok

theorem instruments_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Instruments)) .start Interlocked.Running
      (Interlocked.Ready Instruments.ok) :=
  interlock_doNothingFails Instruments.ok ⟨true, 10, 30, true⟩ rfl

/-- An instrument past its check date stops the step, whatever interval the firm set. -/
theorem overdue_instrument_blocks (i : Instruments) (h : i.checkDue < i.today) : i.ok = false := by
  have : decide (i.today ≤ i.checkDue) = false := by
    simp only [decide_eq_false_iff_not, Nat.not_le]; exact h
  simp [Instruments.ok, this]

/-! ## 117.40(g): compressed air and gases -/

/-- Air or another gas mechanically introduced into food, or used to clean food-contact surfaces. -/
structure GasSupply where
  treated : Bool  -- treated (for example filtered, oil-free) so it cannot carry unlawful indirect food additives
  deriving Repr, DecidableEq

def GasSupply.ok (g : GasSupply) : Bool := g.treated

theorem gas_mustNot :
    NeverBecomes (interlockStep GasSupply.ok) (Interlocked.RunningUnmet GasSupply.ok) :=
  interlock_mustNot GasSupply.ok

theorem gas_must :
    DoesWhenAllowed (interlockStep GasSupply.ok) .start Interlocked.Running (Interlocked.Ready GasSupply.ok) :=
  interlock_must GasSupply.ok

theorem gas_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent GasSupply)) .start Interlocked.Running
      (Interlocked.Ready GasSupply.ok) :=
  interlock_doNothingFails GasSupply.ok ⟨true⟩ rfl

/-- A failed filter on the air line stops its use at once. -/
theorem failed_filter_stops (s : Interlocked GasSupply) :
    (interlockStep GasSupply.ok s (.conditionBecomes ⟨false⟩)).running = false :=
  interlock_loss_stops GasSupply.ok s _ rfl

end GmpRules.Part117.S117_40
