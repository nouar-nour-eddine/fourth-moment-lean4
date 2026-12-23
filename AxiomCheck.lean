/-
Axiom check for the formalization of "The fourth moment of reduced residues in short intervals".

This file proves nothing. It makes the build fail if one of the listed theorems depends on an
axiom other than `propext`, `Classical.choice`, `Quot.sound`. A `sorry` (axiom `sorryAx`), a
`native_decide`, a declared `axiom`, or a listed name that no longer exists, all make it fail.
For each theorem it prints the axioms actually used, so the build log shows them.

Run from the root of the project, after `lake build`:

    lake env lean AxiomCheck.lean
-/
import Lean
import FourthMomentZ

open Lean Elab Command

/-- `#assert_standard_axioms d₁ d₂ …` fails unless every axiom on which each `dᵢ` depends is one
of `propext`, `Classical.choice`, `Quot.sound`. It uses `Lean.collectAxioms`, the function behind
`#print axioms`. -/
elab "#assert_standard_axioms " ids:(ppSpace colGt ident)+ : command => do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for id in ids do
    for c in (← liftCoreM <| realizeGlobalConstWithInfos id) do
      let axioms ← collectAxioms c
      let bad := axioms.toList.filter (fun a => !allowed.contains a)
      unless bad.isEmpty do
        throwErrorAt id "'{c}' depends on non-standard axioms: {bad}"
      logInfoAt id m!"'{c}': standard axioms only {axioms.toList}"

-- Main theorem and corollaries (conditional on the hypothesis `HeathBrownBound`, an argument).
#assert_standard_axioms
  FourthMomentZ.thm_main
  FourthMomentZ.cor_moments
  FourthMomentZ.cor_R4
  FourthMomentZ.thm_fractions
  FourthMomentZ.prop_D

-- Unconditional statements.
#assert_standard_axioms
  FourthMomentZ.lem_coinc
  FourthMomentZ.lem_22
  FourthMomentZ.prop_P3
  FourthMomentZ.prop_sharph
  FourthMomentZ.rem_prime
  FourthMomentZ.rem_prime_m_periodic
  FourthMomentZ.rem_prime_V_periodic
  FourthMomentZ.rem_prime_bound_all

-- Intermediate results of Sections 2 to 9 (`prop_old` is conditional on `HeathBrownBound`).
#assert_standard_axioms
  FourthMomentZ.lem_dec
  FourthMomentZ.lem_F
  FourthMomentZ.lem_peel
  FourthMomentZ.lem_euler
  FourthMomentZ.lem_rho
  FourthMomentZ.lem_lattice
  FourthMomentZ.cor_box
  FourthMomentZ.lem_three
  FourthMomentZ.lem_U3flat
  FourthMomentZ.prop_U3
  FourthMomentZ.prop_old
  FourthMomentZ.lem_Y
  FourthMomentZ.lem_identity
  FourthMomentZ.lem_cumulant
  FourthMomentZ.lem_trunc

-- Passage from the cited primitive bound to the hypothesis used above, and the results under
-- the primitive bound.
#assert_standard_axioms
  FourthMomentZ.HeathBrownBound_of_primitive
  FourthMomentZ.thm_fractions_of_primitive
  FourthMomentZ.prop_D_of_primitive
  FourthMomentZ.thm_main_of_primitive
  FourthMomentZ.cor_moments_of_primitive
  FourthMomentZ.cor_R4_of_primitive

-- Facts that make three conventions of Lean harmless in the statements above: the product in
-- `Sg_full` converges, the sum (1.1) is real, the set counted in `thm_fractions` is finite.
#assert_standard_axioms
  FourthMomentZ.Sg_full_multipliable
  FourthMomentZ.Sg_q_primorial_tendsto_Sg_full
  FourthMomentZ.V_moment_C_eq_ofReal
  FourthMomentZ.thm_fractions_set_finite
