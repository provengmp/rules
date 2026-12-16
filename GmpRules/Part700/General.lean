import GmpRules.Vocab700

/-!
# Part 700 Subpart B: substances a cosmetic must not contain

FDA wrote no cosmetic GMP regulation, so Part 700's Subpart B works by naming substances that
make a cosmetic adulterated (FD&C Act 601(a)). An adulterated cosmetic may not be introduced into
interstate commerce (FD&C Act 301(a)). For a firm, each section therefore becomes one hard rule
at the shipping door: **a cosmetic is released for shipment only when its formula is free of the
prohibited substance**, and the pair's "must" side says a clean product can actually ship (so a
firm that ships nothing does not pass by doing nothing).

One shared model serves every section: a cosmetic's formula, whether it is an aerosol, whether it
is for use only around the eye, and what is known about any mercury in it. Each section defines what
"allowed" means; the shipping gate is the generic checklist gate of `Core.lean`.
`all_sections_consistent` shows that one gate can obey every section at once.
-/

namespace GmpRules.Part700
open GmpRules

/-- The substances Part 700 Subpart B names. -/
inductive Substance where
  | bithionol
  | mercury
  | vinylChloride
  | tribromsalan          -- TBS, 3,4',5-tribromosalicylanilide
  | dibromsalan           -- DBS, 4',5-dibromosalicylanilide
  | metabromsalan         -- MBS, 3,5-dibromosalicylanilide
  | tetrachlorosalicylanilide  -- TCSA, 3,3',4,5'-tetrachlorosalicylanilide
  | zirconium
  | chloroform
  | methyleneChloride
  | other (code : Nat)
  deriving Repr, DecidableEq

/-- One substance present in the product. `asIngredient` is false only when the substance is there
solely as a residue of a processing solvent or as a byproduct of making an ingredient (700.18(b)
uses this distinction). -/
structure Presence where
  substance    : Substance
  asIngredient : Bool
  deriving Repr, DecidableEq

/-- What a cosmetic is, as far as Part 700 Subpart B cares. Mercury amounts are in parts per
billion, calculated as the metal, so 700.13's 1 ppm and 65 ppm limits are exact whole numbers. -/
structure Cosmetic where
  present             : List Presence
  aerosol             : Bool
  eyeAreaOnly         : Bool   -- intended for use only in the area of the eye
  mercuryPpb          : Nat    -- total mercury, calculated as the metal
  mercuryAsBleach     : Bool   -- mercury is there as a skin-bleaching agent
  mercuryAsPreservative : Bool -- mercury is there as a preservative
  mercuryUnavoidable  : Bool   -- judgment, 700.13(d)(2)(i): the trace is unavoidable under GMP
  noMercurySubstitute : Bool   -- judgment, 700.13(d)(2)(ii): no effective, safe nonmercurial preservative
  deriving Repr, DecidableEq

/-- The product contains the substance at all (any level, any form). -/
def Cosmetic.has (c : Cosmetic) (s : Substance) : Bool :=
  c.present.any (fun p => decide (p.substance = s))

/-- The product contains the substance as an ingredient. -/
def Cosmetic.hasAsIngredient (c : Cosmetic) (s : Substance) : Bool :=
  c.present.any (fun p => decide (p.substance = s) && p.asIngredient)

/-- The shipping gate for one rule: a cosmetic ships only when `allowed` says so. -/
abbrev Shipping := Gated Cosmetic

/-- A plain cosmetic with nothing Part 700 names: the witness that every gate can open. -/
def clean : Cosmetic :=
  { present := [], aerosol := true, eyeAreaOnly := false, mercuryPpb := 0,
    mercuryAsBleach := false, mercuryAsPreservative := false,
    mercuryUnavoidable := false, noMercurySubstitute := false }

/-! ## 700.11 Bithionol -/

/-- 700.11: no bithionol at any level. -/
def ok700_11 (c : Cosmetic) : Bool := !c.has .bithionol

theorem r700_11_mustNot : NeverWithout (gatedStep ok700_11) Gated.Done (Gated.Complete ok700_11) :=
  gated_mustNot _
theorem r700_11_must : DoesWhenAllowed (gatedStep ok700_11) () Gated.Done (Gated.Complete ok700_11) :=
  gated_must _
theorem r700_11_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok700_11) :=
  gated_doNothingFails _ clean rfl

/-- Even a trace of bithionol, not added as an ingredient, blocks shipment. -/
theorem bithionol_trace_blocks :
    ok700_11 { clean with present := [⟨.bithionol, false⟩] } = false := by decide

/-! ## 700.13 Mercury -/

/-- 700.13(d)(2)(i)'s number: LESS than 1 ppm (1,000 ppb) mercury, calculated as the metal. -/
def BelowOnePpm (ppb : Nat) : Bool := decide (ppb < 1000)

/-- 700.13(d)(2)(ii)'s number: NO MORE than 65 ppm (65,000 ppb) mercury, calculated as the metal. -/
def AtMost65Ppm (ppb : Nat) : Bool := decide (ppb ≤ 65000)

/-- 1 ppm itself is not below 1 ppm; 65 ppm itself is within 65 ppm. -/
theorem mercury_lines_exact :
    BelowOnePpm 1000 = false ∧ BelowOnePpm 999 = true ∧
    AtMost65Ppm 65000 = true ∧ AtMost65Ppm 65001 = false := by decide

/-- 700.13(d)(2)(i): a trace below 1 ppm (1,000 ppb) that is unavoidable under GMP. -/
def traceRoute (c : Cosmetic) : Bool :=
  BelowOnePpm c.mercuryPpb && c.mercuryUnavoidable

/-- 700.13(d)(2)(ii): an eye-area-only cosmetic, at most 65 ppm (65,000 ppb), mercury used as a
preservative, and no effective and safe nonmercurial substitute available. -/
def eyeRoute (c : Cosmetic) : Bool :=
  c.eyeAreaOnly && AtMost65Ppm c.mercuryPpb && c.mercuryAsPreservative && c.noMercurySubstitute

/-- 700.13(d)(2): a cosmetic with mercury ships only by one of the regulation's two routes. A
product with no mercury at all needs neither. -/
def ok700_13_d2 (c : Cosmetic) : Bool :=
  decide (c.mercuryPpb = 0) || traceRoute c || eyeRoute c

/-- 700.13(d)(1): no product with mercury as a skin-bleaching agent ships. -/
def ok700_13_d1 (c : Cosmetic) : Bool := !(decide (c.mercuryPpb > 0) && c.mercuryAsBleach)

theorem r700_13_d2_mustNot :
    NeverWithout (gatedStep ok700_13_d2) Gated.Done (Gated.Complete ok700_13_d2) := gated_mustNot _
theorem r700_13_d2_must :
    DoesWhenAllowed (gatedStep ok700_13_d2) () Gated.Done (Gated.Complete ok700_13_d2) := gated_must _
theorem r700_13_d2_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok700_13_d2) :=
  gated_doNothingFails _ clean rfl

theorem r700_13_d1_mustNot :
    NeverWithout (gatedStep ok700_13_d1) Gated.Done (Gated.Complete ok700_13_d1) := gated_mustNot _
theorem r700_13_d1_must :
    DoesWhenAllowed (gatedStep ok700_13_d1) () Gated.Done (Gated.Complete ok700_13_d1) := gated_must _
theorem r700_13_d1_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok700_13_d1) :=
  gated_doNothingFails _ clean rfl

/-- The 1 ppm line is strict: exactly 1 ppm fails the trace route. -/
theorem one_ppm_is_not_a_trace (c : Cosmetic) (h : c.mercuryPpb = 1000) : traceRoute c = false := by
  simp [traceRoute, BelowOnePpm, h]

/-- 65 ppm itself is allowed in an eye-area preservative; one part per billion more is not. -/
theorem eye_limit_is_65_ppm (c : Cosmetic) (h : c.mercuryPpb = 65001) : eyeRoute c = false := by
  simp [eyeRoute, AtMost65Ppm, h]

/-- A mercury preservative in a product that is not only for the eye area, above a trace, never
ships, however good the preservative is. -/
theorem non_eye_preservative_blocks (c : Cosmetic) (h1 : c.eyeAreaOnly = false)
    (h2 : c.mercuryPpb = 1000) : ok700_13_d2 c = false := by
  simp [ok700_13_d2, traceRoute, eyeRoute, BelowOnePpm, AtMost65Ppm,h1, h2]

/-- The trace route needs the "unavoidable" judgment: a trace someone could have avoided blocks. -/
theorem avoidable_trace_blocks (c : Cosmetic) (h1 : c.mercuryPpb = 500) (h2 : c.mercuryUnavoidable = false)
    (h3 : c.eyeAreaOnly = false) : ok700_13_d2 c = false := by
  simp [ok700_13_d2, traceRoute, eyeRoute, BelowOnePpm, AtMost65Ppm,h1, h2, h3]

/-! ## 700.14 Vinyl chloride in aerosols -/

/-- 700.14: no aerosol contains vinyl chloride as an ingredient (including as a propellant). -/
def ok700_14 (c : Cosmetic) : Bool := !(c.aerosol && c.hasAsIngredient .vinylChloride)

theorem r700_14_mustNot : NeverWithout (gatedStep ok700_14) Gated.Done (Gated.Complete ok700_14) :=
  gated_mustNot _
theorem r700_14_must : DoesWhenAllowed (gatedStep ok700_14) () Gated.Done (Gated.Complete ok700_14) :=
  gated_must _
theorem r700_14_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok700_14) :=
  gated_doNothingFails _ clean rfl

/-! ## 700.15 Halogenated salicylanilides -/

/-- The four halogenated salicylanilides 700.15 names. -/
def IsNamedSalicylanilide : Substance → Bool
  | .tribromsalan | .dibromsalan | .metabromsalan | .tetrachlorosalicylanilide => true
  | _ => false

/-- 700.15: none of the four, as an ingredient, at any level, for any purpose. -/
def ok700_15 (c : Cosmetic) : Bool :=
  !(c.present.any (fun p => IsNamedSalicylanilide p.substance && p.asIngredient))

theorem r700_15_mustNot : NeverWithout (gatedStep ok700_15) Gated.Done (Gated.Complete ok700_15) :=
  gated_mustNot _
theorem r700_15_must : DoesWhenAllowed (gatedStep ok700_15) () Gated.Done (Gated.Complete ok700_15) :=
  gated_must _
theorem r700_15_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok700_15) :=
  gated_doNothingFails _ clean rfl

/-- Each of the four, on its own, blocks shipment. -/
theorem each_salicylanilide_blocks :
    ok700_15 { clean with present := [⟨.tribromsalan, true⟩] } = false ∧
    ok700_15 { clean with present := [⟨.dibromsalan, true⟩] } = false ∧
    ok700_15 { clean with present := [⟨.metabromsalan, true⟩] } = false ∧
    ok700_15 { clean with present := [⟨.tetrachlorosalicylanilide, true⟩] } = false := by decide

/-! ## 700.16 Zirconium in aerosols -/

/-- 700.16: no aerosol cosmetic contains zirconium, in any form or amount (strict reading, D0:
"containing zirconium" with no level and no "as an ingredient"). -/
def ok700_16 (c : Cosmetic) : Bool := !(c.aerosol && c.has .zirconium)

theorem r700_16_mustNot : NeverWithout (gatedStep ok700_16) Gated.Done (Gated.Complete ok700_16) :=
  gated_mustNot _
theorem r700_16_must : DoesWhenAllowed (gatedStep ok700_16) () Gated.Done (Gated.Complete ok700_16) :=
  gated_must _
theorem r700_16_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok700_16) :=
  gated_doNothingFails _ clean rfl

/-- Zirconium present only as a residue still blocks an aerosol. -/
theorem zirconium_residue_blocks_aerosol :
    ok700_16 { clean with present := [⟨.zirconium, false⟩] } = false := by decide

/-- A non-aerosol (for example a stick antiperspirant) is outside 700.16. -/
theorem zirconium_stick_outside_700_16 :
    ok700_16 { clean with aerosol := false, present := [⟨.zirconium, true⟩] } = true := by decide

/-! ## 700.18 Chloroform -/

/-- 700.18: no chloroform as an ingredient. A residue from use as a processing solvent, or a
byproduct of making an ingredient, is not "as an ingredient" (the regulation's own words). -/
def ok700_18 (c : Cosmetic) : Bool := !c.hasAsIngredient .chloroform

theorem r700_18_mustNot : NeverWithout (gatedStep ok700_18) Gated.Done (Gated.Complete ok700_18) :=
  gated_mustNot _
theorem r700_18_must : DoesWhenAllowed (gatedStep ok700_18) () Gated.Done (Gated.Complete ok700_18) :=
  gated_must _
theorem r700_18_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok700_18) :=
  gated_doNothingFails _ clean rfl

/-- A processing-solvent residue of chloroform is outside 700.18; chloroform added is not. -/
theorem chloroform_residue_vs_ingredient :
    ok700_18 { clean with present := [⟨.chloroform, false⟩] } = true ∧
    ok700_18 { clean with present := [⟨.chloroform, true⟩] } = false := by decide

/-! ## 700.19 Methylene chloride -/

/-- 700.19: no methylene chloride as an ingredient, in any cosmetic (not only aerosols). -/
def ok700_19 (c : Cosmetic) : Bool := !c.hasAsIngredient .methyleneChloride

theorem r700_19_mustNot : NeverWithout (gatedStep ok700_19) Gated.Done (Gated.Complete ok700_19) :=
  gated_mustNot _
theorem r700_19_must : DoesWhenAllowed (gatedStep ok700_19) () Gated.Done (Gated.Complete ok700_19) :=
  gated_must _
theorem r700_19_doNothingFails :
    ¬ DoesWhenAllowed (doNothing (E := Unit)) () Gated.Done (Gated.Complete ok700_19) :=
  gated_doNothingFails _ clean rfl

/-! ## All sections at once -/

/-- One shipping gate that applies every Subpart B section together. -/
def okAll (c : Cosmetic) : Bool :=
  ok700_11 c && ok700_13_d1 c && ok700_13_d2 c && ok700_14 c && ok700_15 c && ok700_16 c &&
    ok700_18 c && ok700_19 c

/-- The combined gate passes only what every section allows, and it still lets a clean product
ship, so the sections never contradict each other. -/
theorem all_sections_consistent :
    (∀ c, okAll c = true →
      ok700_11 c = true ∧ ok700_13_d1 c = true ∧ ok700_13_d2 c = true ∧ ok700_14 c = true ∧
      ok700_15 c = true ∧ ok700_16 c = true ∧ ok700_18 c = true ∧ ok700_19 c = true) ∧
    okAll clean = true := by
  refine ⟨?_, rfl⟩
  intro c h
  simp only [okAll, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

end GmpRules.Part700
