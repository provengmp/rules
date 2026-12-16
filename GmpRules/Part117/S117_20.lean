import GmpRules.Core
import GmpRules.Interlock

/-!
# 21 CFR 117.20: plant and grounds (food)

Three hard rules sit inside this section of mostly judgment words.

* **Grounds (117.20(a)).** The way the operator keeps its grounds includes all four methods the
  regulation lists: equipment stored and litter, waste, weeds and grass dealt with near the plant;
  roads, yards and parking lots kept from becoming a source of contamination; drainage of areas that
  could contaminate food; and waste treatment and disposal run so they are not a source of
  contamination. Where neighbouring land outside the operator's control is not kept that way, the plant
  itself guards against pests, dirt and filth by inspection, extermination or other means. The model is
  a checklist gate: the grounds programme is in effect only when every item is true. How well each
  method is carried out is a judgment (117.20(a)-1).
* **Drip and condensate (117.20(b)(4)).** Food, food-contact surfaces and food-packaging materials are
  exposed beneath fixtures, ducts and pipes only while no drip or condensate from them can reach them.
* **Glass (117.20(b)(5)).** Exposed food is never under suspended glass (bulbs, fixtures, skylights)
  unless the glass is shatter-resistant or the food is otherwise protected if it breaks.

The last two are interlocks (`Interlock.lean`): the exposure stops the moment the condition is lost.
-/

namespace GmpRules.Part117.S117_20
open GmpRules

/-! ## 117.20(a): the four methods of grounds maintenance, and bordering land -/

structure Grounds where
  storageLitterWeeds    : Bool  -- (a)(1) equipment stored; litter, waste, weeds and grass dealt with near the plant
  roadsYardsParking     : Bool  -- (a)(2) roads, yards and parking lots not a source of contamination
  drainage              : Bool  -- (a)(3) areas that could contaminate food are drained
  wasteSystems          : Bool  -- (a)(4) waste treatment and disposal not a source of contamination
  borderUnmaintained    : Bool  -- (a)(5) bordering land outside the operator's control is not so maintained
  borderGuardedInPlant  : Bool  -- (a)(5) inspection, extermination or other means in the plant exclude pests, dirt, filth
  deriving Repr, DecidableEq

def Grounds.ok (g : Grounds) : Bool :=
  g.storageLitterWeeds && g.roadsYardsParking && g.drainage && g.wasteSystems &&
  (!g.borderUnmaintained || g.borderGuardedInPlant)

/-- Must not: the grounds programme is never in effect with one of the methods missing, or with an
unmaintained border left unguarded. -/
theorem r117_20_a_mustNot :
    NeverWithout (gatedStep Grounds.ok) Gated.Done (Gated.Complete Grounds.ok) :=
  gated_mustNot Grounds.ok

/-- Must: a programme with every method in place takes effect. -/
theorem r117_20_a_must :
    DoesWhenAllowed (gatedStep Grounds.ok) () Gated.Done (Gated.Complete Grounds.ok) :=
  gated_must Grounds.ok

/-- An operator that never puts a grounds programme in effect fails the must. -/
theorem r117_20_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Grounds.ok) :=
  gated_doNothingFails Grounds.ok ⟨true, true, true, true, false, false⟩ rfl

/-- A neglected neighbouring lot with no guard in the plant blocks the programme, however well the
operator's own grounds are kept. -/
theorem unguarded_border_blocks (g : Grounds) (hb : g.borderUnmaintained = true)
    (hg : g.borderGuardedInPlant = false) : g.ok = false := by
  simp [Grounds.ok, hb, hg]

/-! ## 117.20(b)(4): no drip or condensate onto exposed food -/

/-- What hangs above an exposed food, food-contact surface or food-packaging material. -/
structure Overhead where
  dripOrCondensateCanReach : Bool  -- drip or condensate from fixtures, ducts or pipes could reach it
  deriving Repr, DecidableEq

def Overhead.ok (o : Overhead) : Bool := !o.dripOrCondensateCanReach

theorem r117_20_b4_mustNot :
    NeverBecomes (interlockStep Overhead.ok) (Interlocked.RunningUnmet Overhead.ok) :=
  interlock_mustNot Overhead.ok

theorem r117_20_b4_must :
    DoesWhenAllowed (interlockStep Overhead.ok) .start Interlocked.Running (Interlocked.Ready Overhead.ok) :=
  interlock_must Overhead.ok

theorem r117_20_b4_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent Overhead)) .start Interlocked.Running
      (Interlocked.Ready Overhead.ok) :=
  interlock_doNothingFails Overhead.ok ⟨false⟩ rfl

/-- Condensate forming on a pipe over an open kettle stops the exposure at once. -/
theorem condensate_stops (s : Interlocked Overhead) :
    (interlockStep Overhead.ok s (.conditionBecomes ⟨true⟩)).running = false :=
  interlock_loss_stops Overhead.ok s _ rfl

/-! ## 117.20(b)(5): glass over exposed food -/

structure GlassAbove where
  glassSuspended   : Bool  -- bulbs, fixtures, skylights or other glass hang over the exposed food
  shatterResistant : Bool  -- that glass is shatter-resistant
  otherwiseProtected : Bool -- or the food is otherwise protected in case it breaks
  deriving Repr, DecidableEq

def GlassAbove.ok (g : GlassAbove) : Bool :=
  !g.glassSuspended || g.shatterResistant || g.otherwiseProtected

theorem r117_20_b5_mustNot :
    NeverBecomes (interlockStep GlassAbove.ok) (Interlocked.RunningUnmet GlassAbove.ok) :=
  interlock_mustNot GlassAbove.ok

theorem r117_20_b5_must :
    DoesWhenAllowed (interlockStep GlassAbove.ok) .start Interlocked.Running
      (Interlocked.Ready GlassAbove.ok) :=
  interlock_must GlassAbove.ok

theorem r117_20_b5_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := InterlockEvent GlassAbove)) .start Interlocked.Running
      (Interlocked.Ready GlassAbove.ok) :=
  interlock_doNothingFails GlassAbove.ok ⟨false, false, false⟩ rfl

/-- An ordinary glass bulb with no guard over exposed food is refused. -/
example : GlassAbove.ok ⟨true, false, false⟩ = false := by decide

end GmpRules.Part117.S117_20
