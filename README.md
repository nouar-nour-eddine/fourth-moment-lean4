[![Lean build](https://github.com/nouar-nour-eddine/fourth-moment-lean4/actions/workflows/lean.yml/badge.svg)](https://github.com/nouar-nour-eddine/fourth-moment-lean4/actions/workflows/lean.yml)

# Lean 4 formalization of "The fourth moment of reduced residues in short intervals"

Author: Nour Eddine Nouar

- Paper: https://doi.org/10.5281/zenodo.25109588
- This formalization, all versions: https://doi.org/10.5281/zenodo.25427025
- Version 0.1.0: https://doi.org/10.5281/zenodo.25427026

This is version 0.1.1. The numbers of results and equations below are those of the paper.

## What is formalized

Every numbered result of the paper has a statement in Lean 4 with Mathlib and a complete
proof, except Remarks 9.4, 10.4 and 10.5. The proofs are checked by Lean when the project is
built. All declarations are in the namespace `FourthMomentZ`.

### Main results

| Paper | Lean | File | Hypotheses |
|---|---|---|---|
| Theorem 1.1 | `thm_main` | `Main.lean` | `HeathBrownBound` |
| Corollary 1.2 | `cor_moments` | `Main.lean` | `HeathBrownBound` |
| Corollary 1.3 | `cor_R4` | `Main.lean` | `HeathBrownBound`; the second formula also `MS04R2Asymptotic` |
| Theorem 1.4 | `thm_fractions` | `Lattice.lean` | `HeathBrownBound` |
| Proposition 10.1 | `prop_P3` | `Remarks.lean` | none |
| Proposition 10.2 | `prop_sharph` | `Remarks.lean` | none |
| Remark 10.3 | `rem_prime`, `rem_prime_m_periodic`, `rem_prime_V_periodic`, `rem_prime_bound_all` | `Remarks.lean` | none |

### Intermediate results

| Section | File | Results |
|---|---|---|
| 2 | `Prelim.lean` | Lemma 2.1 `lem_dec`, Lemma 2.2 `lem_F`, Lemma 2.3 `lem_peel`, Lemma 2.4 `lem_euler`, Lemma 2.5 `lem_rho` |
| 3 | `Lattice.lean` | Lemma 3.1 `lem_lattice`, Corollary 3.2 `cor_box` |
| 4 and 6 | `ThreeFractions.lean` | Lemma 4.1 `lem_three`, Lemma 4.2 `lem_U3flat`, Proposition 6.1 `prop_U3` |
| 5 | `HeathBrown.lean` | the bound (5.1) from the bound of Heath-Brown: `HeathBrownBound_of_primitive` |
| 7 | `DistinctFour.lean` | Proposition 7.1 `prop_D`, under `HeathBrownBound` |
| 8 | `Coincident.lean` | Lemma 8.1 `lem_coinc`, Lemma 8.2 `lem_22`, Proposition 8.3 `prop_old`, the last under `HeathBrownBound` |
| 9 | `SingularSeriesR4.lean` | Lemma 9.1 `lem_Y`, Lemma 9.2 `lem_identity`, Lemma 9.3 `lem_cumulant`, Lemma 9.5 `lem_trunc` |

The definitions are in `Defs.lean`.

### Not formalized

- Remark 9.4, which the paper does not use in the proofs.
- Remark 10.4 (an open question) and Remark 10.5 (numerical observations).

## The two hypotheses

Two theorems of the literature are used. Each is a hypothesis written in the statement of the
theorems that use it. Neither is an axiom.

- `HeathBrownBound` is the bound (5.1) of the paper: N*(B) ≪ B (log 2B)⁷ for B ≥ 1, where N*(B)
  is the number of integer points of height at most B on Cayley's cubic surface outside its
  nine lines. The paper derives it from the upper bound of Heath-Brown for the primitive points,
  in the form N(B) ≪ B (log 2B)⁶ for B ≥ 1 (D. R. Heath-Brown, *The density of rational points
  on Cayley's cubic surface*, arXiv:math/0210333). That bound is `HeathBrownPrimitiveBound`,
  and the derivation is the theorem `HeathBrownBound_of_primitive`. The main results that use
  `HeathBrownBound`, and Proposition 7.1, are therefore also proved under
  `HeathBrownPrimitiveBound`: `thm_main_of_primitive`, `cor_moments_of_primitive`,
  `cor_R4_of_primitive`, `thm_fractions_of_primitive` and `prop_D_of_primitive`, all in
  `HeathBrown.lean`.
- `MS04R2Asymptotic` is the formula (1.6) for R₂(h), due to Montgomery and Soundararajan
  (*Primes in short intervals*, arXiv:math/0409258). It is used only for the second formula of
  Corollary 1.3.

## Three conventions of Lean

In Lean every expression has a value, including some that are undefined on paper. Three such
conventions occur in the main statements. For each, a theorem shows that it changes nothing
there.

| Convention | Theorem | File |
|---|---|---|
| an infinite product that does not converge has the value 1 | `Sg_full_multipliable`, `Sg_q_primorial_tendsto_Sg_full`: for a set of at most four integers, the product defining the singular series converges, to the limit of its partial products | `SingularSeriesR4.lean` |
| `V_moment` is the real part of the sum (1.1) | `V_moment_C_eq_ofReal`: for q > 1 and h ≥ 1, the sum (1.1) is equal to its real part | `Main.lean` |
| the number of elements of an infinite set is 0 | `thm_fractions_set_finite`: the set counted in Theorem 1.4 is finite | `Lattice.lean` |

## Building

    lake exe cache get
    lake build

The toolchain is `leanprover/lean4:v4.37.0-rc1` (file `lean-toolchain`), with Mathlib at the
tag `v4.37.0-rc1` (file `lakefile.toml`). With the prebuilt Mathlib files that the first
command downloads, the build takes five to six minutes on four cores.

## Axioms

There is no `sorry`, no `admit` and no declared axiom in the project. Every theorem named in
this file depends only on the three standard axioms of Lean with Mathlib, `propext`,
`Classical.choice` and `Quot.sound`. This is checked by the file `AxiomCheck.lean`:

    lake env lean AxiomCheck.lean

The command fails if one of the 38 theorems listed in that file depends on any other axiom.
The workflow of this repository runs it after the build, on every push and pull request.

## Correspondence with the paper

`CORRESPONDENCE_MAP.md` puts the statements of the paper and their Lean statements side by
side, with the definitions they depend on, the two hypotheses, and what is not formalized. It
is generated from the Lean source by `tools/build_map.py`, and the workflow checks that it
agrees with the source:

    python3 -I -B tools/build_map.py . --check CORRESPONDENCE_MAP.md

What the formalization does not establish: that the Lean statements say what the paper says,
which is a matter of reading, and which the correspondence map is meant to make short; the two
cited theorems; and anything about the novelty of the results.

## Files

| File | Contents |
|---|---|
| `FourthMomentZ.lean` | imports the ten modules of the folder `FourthMomentZ` |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | configuration of the build |
| `AxiomCheck.lean` | the axiom check |
| `CORRESPONDENCE_MAP.md`, `tools/build_map.py` | the correspondence map and its generator |
| `tools/check_prime_remark.py` | a check of Remark 10.3 in exact rational arithmetic for the primes below 60; no proof uses it, and the workflow runs it |
| `SHA256SUMS.txt` | SHA-256 of every other file of the repository; `sha256sum -c SHA256SUMS.txt` checks them |
| `CITATION.cff`, `LICENSE` | how to cite; Apache License 2.0 |
| `.gitignore` | keeps the build folder `.lake` out of the repository |

## Changes from version 0.1.0

Version 0.1.1 changes no statement and no proof of version 0.1.0: every declaration of that
version is kept word for word.

- Seven theorems are added: `thm_main_of_primitive`, `cor_moments_of_primitive` and
  `cor_R4_of_primitive`, and the four theorems of the section on conventions above.
- Comments are corrected: the numbers of sections and equations are those of the published
  paper, six results get the label comment that the others have, descriptions of earlier
  states of the files are removed, and comments that did not describe the declaration or the
  section at which they stood are set right. Each main theorem now stands under a heading of
  its own, and the head of `DistinctFour.lean` says where the Lean proof of Proposition 7.1
  differs from the proof in the paper.
- `AxiomCheck.lean`, the correspondence map and its generator are new, and so are
  `tools/check_prime_remark.py`, the numerical check that a comment of `Remarks.lean` reports,
  and `.gitignore`.
