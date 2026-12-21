[![Lean build](https://github.com/nouar-nour-eddine/fourth-moment-lean4/actions/workflows/lean.yml/badge.svg)](https://github.com/nouar-nour-eddine/fourth-moment-lean4/actions/workflows/lean.yml)

# Lean 4 Formalization of "The fourth moment of reduced residues in short intervals"

Author: Nour Eddine Nouar

Lean 4 / Mathlib formalization of the fourth-moment paper
(fourth_moment.tex): all lemmas, propositions, thm_main,
cor_moments, cor_R4, Propositions 10.1 and 10.2, and
Remark 10.3. Remark 10.4 is an open problem and Remark 10.5
records numerical observations; neither is formalized.

- Toolchain: leanprover/lean4:v4.37.0-rc1 (see lean-toolchain)
- Build: lake exe cache get && lake build
- 0 sorry/admit/axiom; #print axioms for main theorems:
  [propext, Classical.choice, Quot.sound] only.
- Explicit conditionality, as cited in the paper:
  HeathBrownBound hypothesis (Heath-Brown, cited) and
  MS04R2Asymptotic (MS04, cited) for cor_R4 second assertion.
  HeathBrown.lean derives HeathBrownBound from the cited
  primitive bound HeathBrownPrimitiveBound.

Zenodo deposit: https://doi.org/10.5281/zenodo.25427026
Paper: https://doi.org/10.5281/zenodo.25109588
