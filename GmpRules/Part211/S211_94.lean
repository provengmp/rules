import GmpRules.Core

/-!
# 21 CFR 211.94: drug product containers and closures

* (a) the container does not react with the drug, add to it, or absorb it beyond the established
  requirements;
* (c) it is clean and, where the drug calls for it, sterilized and freed of pyrogens by a validated
  process;
* (d) the standards, test methods and (where called for) cleaning, sterilizing and depyrogenation
  methods are in writing. (That they are followed is proved once, in `S211_22.lean`.)

Paragraph (b), "adequate protection", is a judgment; see the YAML.
-/

namespace GmpRules.Part211.S211_94
open GmpRules

/-! ## (a) The container does not change the drug -/

structure Compatibility where
  limitsEstablished : Bool
  reactionWithin    : Bool
  additionWithin    : Bool   -- extractables and leachables
  absorptionWithin  : Bool
  deriving Repr, DecidableEq

def Compatibility.ok (c : Compatibility) : Bool :=
  c.limitsEstablished && c.reactionWithin && c.additionWithin && c.absorptionWithin

/-- 211.94(a) must not: a container or closure is never chosen for a drug unless it has been shown not
to react with it, add to it or absorb it beyond the established requirements. -/
theorem r211_94_a_mustNot :
    NeverWithout (gatedStep Compatibility.ok) Gated.Done (Gated.Complete Compatibility.ok) :=
  gated_mustNot _

/-- 211.94(a) must: a container shown to be compatible can be chosen. -/
theorem r211_94_a_must :
    DoesWhenAllowed (gatedStep Compatibility.ok) () Gated.Done (Gated.Complete Compatibility.ok) :=
  gated_must _

theorem r211_94_a_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete Compatibility.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

/-! ## (c) Clean, sterile and pyrogen-free where the drug calls for it -/

/-- A lot of containers or closures on its way to the filling line. -/
structure ContainerLot where
  clean                 : Bool
  needsSterile          : Bool   -- the nature of the drug calls for it
  sterilized            : Bool
  needsDepyrogenation   : Bool   -- the nature of the drug calls for it
  depyrogenated         : Bool
  depyroValidated       : Bool   -- the depyrogenation process is validated
  deriving Repr, DecidableEq

def ContainerLot.ok (c : ContainerLot) : Bool :=
  c.clean && (!c.needsSterile || c.sterilized) &&
  (!c.needsDepyrogenation || (c.depyrogenated && c.depyroValidated))

/-- 211.94(c) must not: a container is never filled unless it is clean and, where the drug calls for
it, sterilized and depyrogenated by a validated process. -/
theorem r211_94_c_mustNot :
    NeverWithout (gatedStep ContainerLot.ok) Gated.Done (Gated.Complete ContainerLot.ok) :=
  gated_mustNot _

/-- 211.94(c) must: a container that has what its drug calls for can be filled. -/
theorem r211_94_c_must :
    DoesWhenAllowed (gatedStep ContainerLot.ok) () Gated.Done (Gated.Complete ContainerLot.ok) :=
  gated_must _

theorem r211_94_c_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ContainerLot.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true, true, true⟩ rfl

/-- Depyrogenation by a process that is not validated does not count. -/
theorem unvalidated_depyro_fails (c : ContainerLot) (n : c.needsDepyrogenation = true)
    (v : c.depyroValidated = false) : c.ok = false := by
  simp [ContainerLot.ok, n, v]

/-! ## (d) In writing -/

/-- What is written down for a container or closure. -/
structure ContainerDocs where
  standards          : Bool   -- standards or specifications
  testMethods        : Bool
  needsProcessing    : Bool   -- cleaning, sterilizing or depyrogenation is called for
  processingMethods  : Bool   -- and its methods are written down
  deriving Repr, DecidableEq

def ContainerDocs.ok (d : ContainerDocs) : Bool :=
  d.standards && d.testMethods && (!d.needsProcessing || d.processingMethods)

/-- 211.94(d) must not: a container or closure is never put into use without its written standards,
test methods and (where called for) processing methods. -/
theorem r211_94_d_mustNot :
    NeverWithout (gatedStep ContainerDocs.ok) Gated.Done (Gated.Complete ContainerDocs.ok) :=
  gated_mustNot _

/-- 211.94(d) must: with those written, it can be put into use. -/
theorem r211_94_d_must :
    DoesWhenAllowed (gatedStep ContainerDocs.ok) () Gated.Done (Gated.Complete ContainerDocs.ok) :=
  gated_must _

theorem r211_94_d_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ContainerDocs.ok) :=
  gated_doNothingFails _ ⟨true, true, true, true⟩ rfl

end GmpRules.Part211.S211_94
