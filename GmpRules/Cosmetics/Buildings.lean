import GmpRules.Core

/-!
# Cosmetics baseline: buildings and grounds (topic `cosmetics.buildings`)

The strict readings of the drug and supplement building rules (21 CFR 211.42 to 211.58; 111.15 to
111.23) carried over to a cosmetics plant, in ProvenGMP's own words. Each rule is a checklist gate
(`Core.lean`): the work (running an operation, supplying water, using a drain, using a sanitation
procedure or a pesticide, accepting a cleaning) happens only when every item holds, and a complete
checklist really lets it happen, so a plant that does nothing does not pass.
-/

namespace GmpRules.Cosmetics.Buildings
open GmpRules

/-! ## Operations only in their defined area -/

/-- An operation about to start in an area. -/
structure AreaUse where
  areaDefinedForThisOperation : Bool  -- the area's written use includes this operation
  areaClearOfPreviousWork     : Bool  -- line clearance: nothing left from the last product
  areaCleanStatusCurrent      : Bool  -- the area is labeled clean and within its clean hold time
  noInfestation               : Bool  -- no pest infestation in the building
  deriving Repr, DecidableEq

def AreaUse.ok (a : AreaUse) : Bool :=
  a.areaDefinedForThisOperation && a.areaClearOfPreviousWork && a.areaCleanStatusCurrent && a.noInfestation

theorem area_mustNot : NeverWithout (gatedStep AreaUse.ok) Gated.Done (Gated.Complete AreaUse.ok) := gated_mustNot _
theorem area_must : DoesWhenAllowed (gatedStep AreaUse.ok) () Gated.Done (Gated.Complete AreaUse.ok) := gated_must _
theorem area_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete AreaUse.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- An infestation anywhere in the building stops the work, even in a clean, cleared area. -/
theorem infestation_stops_work : AreaUse.ok ⟨true, true, true, false⟩ = false := by decide

/-! ## The building's features -/

/-- What a building (or a production or storage area in it) has before it is accepted for use. -/
structure Features where
  cleanableSurfaces       : Bool  -- floors, walls, ceilings smooth, cleanable, in repair
  noDripsOverProduct      : Bool  -- pipes, ducts, fixtures do not drip onto exposed product
  ventilation             : Bool
  climateControlIfNeeded  : Bool  -- temperature and humidity control where the product needs it
  clearAisles             : Bool
  lighting                : Bool
  pestScreens             : Bool
  shatterProtection       : Bool  -- no unprotected glass over exposed product
  deriving Repr, DecidableEq

def Features.ok (f : Features) : Bool :=
  f.cleanableSurfaces && f.noDripsOverProduct && f.ventilation && f.climateControlIfNeeded &&
    f.clearAisles && f.lighting && f.pestScreens && f.shatterProtection

theorem features_mustNot : NeverWithout (gatedStep Features.ok) Gated.Done (Gated.Complete Features.ok) := gated_mustNot _
theorem features_must : DoesWhenAllowed (gatedStep Features.ok) () Gated.Done (Gated.Complete Features.ok) := gated_must _
theorem features_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Features.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true, true, true⟩ rfl

/-! ## Water -/

/-- Water at a point of use (in the product, or for cleaning contact surfaces). -/
structure Water where
  latestResultPasses     : Bool  -- the latest test meets the firm's water specification
  testedAtPointOfUse     : Bool  -- sampled where it is used, not only the city's report
  systemIntact           : Bool  -- no loss of pressure or break since that test
  deriving Repr, DecidableEq

def Water.ok (w : Water) : Bool := w.latestResultPasses && w.testedAtPointOfUse && w.systemIntact

theorem water_mustNot : NeverWithout (gatedStep Water.ok) Gated.Done (Gated.Complete Water.ok) := gated_mustNot _
theorem water_must : DoesWhenAllowed (gatedStep Water.ok) () Gated.Done (Gated.Complete Water.ok) := gated_must _
theorem water_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Water.ok) :=
  gated_doNothingFails _ ⟨true, true, true⟩ rfl

/-- A passing result taken before the system lost pressure does not cover the water after it. -/
theorem old_result_after_break_fails : Water.ok ⟨true, true, false⟩ = false := by decide

/-! ## Drains -/

/-- A drain that runs to a sewer is in use only while its air break or backflow device is there. -/
structure Drain where
  toSewer           : Bool
  backflowProtected : Bool
  deriving Repr, DecidableEq

def Drain.ok (d : Drain) : Bool := !d.toSewer || d.backflowProtected

theorem drain_mustNot : NeverWithout (gatedStep Drain.ok) Gated.Done (Gated.Complete Drain.ok) := gated_mustNot _
theorem drain_must : DoesWhenAllowed (gatedStep Drain.ok) () Gated.Done (Gated.Complete Drain.ok) := gated_must _
theorem drain_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Drain.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

/-! ## Washing and toilet facilities -/

structure Washrooms where
  hotWater       : Bool
  coldWater      : Bool
  soap           : Bool
  singleUseDrying : Bool  -- air drier or single-use towels, never a shared towel
  cleanToilets   : Bool
  deriving Repr, DecidableEq

def Washrooms.ok (w : Washrooms) : Bool :=
  w.hotWater && w.coldWater && w.soap && w.singleUseDrying && w.cleanToilets

theorem washrooms_mustNot : NeverWithout (gatedStep Washrooms.ok) Gated.Done (Gated.Complete Washrooms.ok) := gated_mustNot _
theorem washrooms_must : DoesWhenAllowed (gatedStep Washrooms.ok) () Gated.Done (Gated.Complete Washrooms.ok) := gated_must _
theorem washrooms_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Washrooms.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-! ## Sanitation and pest control procedures -/

/-- A written sanitation or pest-control procedure takes effect only with all five parts. -/
structure SanitationProcedure where
  responsibility : Bool
  schedules      : Bool
  methods        : Bool
  equipment      : Bool
  materials      : Bool
  deriving Repr, DecidableEq

def SanitationProcedure.ok (p : SanitationProcedure) : Bool :=
  p.responsibility && p.schedules && p.methods && p.equipment && p.materials

theorem procedure_mustNot :
    NeverWithout (gatedStep SanitationProcedure.ok) Gated.Done (Gated.Complete SanitationProcedure.ok) := gated_mustNot _
theorem procedure_must :
    DoesWhenAllowed (gatedStep SanitationProcedure.ok) () Gated.Done (Gated.Complete SanitationProcedure.ok) := gated_must _
theorem procedure_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete SanitationProcedure.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true⟩ rfl

/-- A cleaning, sanitizing, fumigating or pest-control agent is used only when a procedure covers it,
and a pesticide only when it is registered and used as its label says. -/
structure Agent where
  coveredByProcedure : Bool
  isPesticide        : Bool
  registered         : Bool
  usedPerLabel       : Bool
  deriving Repr, DecidableEq

def Agent.ok (a : Agent) : Bool := a.coveredByProcedure && (!a.isPesticide || (a.registered && a.usedPerLabel))

theorem agent_mustNot : NeverWithout (gatedStep Agent.ok) Gated.Done (Gated.Complete Agent.ok) := gated_mustNot _
theorem agent_must : DoesWhenAllowed (gatedStep Agent.ok) () Gated.Done (Gated.Complete Agent.ok) := gated_must _
theorem agent_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Agent.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-- An unregistered pesticide is never used, even when a procedure covers it. -/
theorem unregistered_pesticide_blocked : Agent.ok ⟨true, true, false, true⟩ = false := by decide

/-- One cleaning, sanitizing or pest-control job. It is accepted as done only when it followed the
procedure as written (a departure is not "followed", D6) and it is recorded, whoever did it. -/
structure CleaningJob where
  followedAsWritten : Bool
  recorded          : Bool
  deriving Repr, DecidableEq

def CleaningJob.ok (c : CleaningJob) : Bool := c.followedAsWritten && c.recorded

theorem cleaning_mustNot : NeverWithout (gatedStep CleaningJob.ok) Gated.Done (Gated.Complete CleaningJob.ok) := gated_mustNot _
theorem cleaning_must : DoesWhenAllowed (gatedStep CleaningJob.ok) () Gated.Done (Gated.Complete CleaningJob.ok) := gated_must _
theorem cleaning_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete CleaningJob.ok) :=
  gated_doNothingFails _ ⟨true, true⟩ rfl

end GmpRules.Cosmetics.Buildings
