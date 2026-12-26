module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Data.Set.Card

/-!
# Challenge: The fourth moment of reduced residues in short intervals

Palomar challenge surface for the Lean 4 formalization of Nour Eddine Nouar's
paper *The fourth moment of reduced residues in short intervals*
(Zenodo deposit https://doi.org/10.5281/zenodo.25427026;
paper https://doi.org/10.5281/zenodo.25109588).

This file is self-contained: it imports only Mathlib, embeds verbatim (with
their docstrings) exactly the definitions from the project's
`FourthMomentZ/Defs.lean` that the headline statements below need, and states
the headline results with `sorry` proofs. The corresponding `Solution.lean`
proves the same declarations, with identical names and types, from the
library. Auditing this file against the paper is the intended check; no
fidelity beyond what is written here is claimed.

Headline results stated: the main theorem (`thm_main`), its corollaries
`cor_moments` and `cor_R4`, Propositions 10.1 (`prop_P3`) and 10.2
(`prop_sharph`), and Remark 10.3 (`rem_prime`, main statement).

Conditionality is explicit, exactly as cited in the paper:
`thm_main`, `cor_moments` and `cor_R4` take the hypothesis
`HeathBrownBound` (the Heath–Brown bound cited in Section 5, equation
(5.1), as a `Prop` defined below), and the second assertion of `cor_R4`
is additionally conditional on `MS04R2Asymptotic` (the
Montgomery–Soundararajan asymptotic cited in Section 1, equation (1.6),
as a `Prop` defined below). Neither is an axiom; both are hypotheses of
the statements as written.

Remarks 10.4 and 10.5 of the paper are **outside this formalization**:
Remark 10.4 is an open problem and Remark 10.5 records numerical
observations; neither is stated or proved here or in the library.
-/

@[expose] public section

open scoped BigOperators
open ArithmeticFunction

namespace FourthMomentZ

/-! ## Definitions (verbatim from `FourthMomentZ/Defs.lean`) -/

/-- P(q) = q / φ(q). -/
noncomputable def P (q : ℕ) : ℝ :=
  (q : ℝ) / (Nat.totient q : ℝ)

/-- Number of reduced residues modulo q in {n+1, …, n+h}. -/
def reducedResiduesCount (q h n : ℕ) : ℕ :=
  ((Finset.Icc 1 h).filter (fun m => Nat.Coprime (m + n) q)).card

/-- The k-th centred moment m_k(q; h) of reduced residues modulo q in an interval of length h. -/
noncomputable def m_moment (k q h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 q,
    ((reducedResiduesCount q h n : ℝ) - (Nat.totient q : ℝ) / (q : ℝ) * (h : ℝ)) ^ k

/-- Additive character e(α) = exp(2πiα). -/
noncomputable def eExp (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * α)

/-- Exponential sum E(α) = ∑_{m=1}^{h} e(mα). -/
noncomputable def E_sum (h : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 h, eExp ((m : ℝ) * α)

/-- Complex-valued V_k(q; h) defined directly by equation (1.1). -/
noncomputable def V_moment_C (k q h : ℕ) : ℂ :=
  ∑ qvec ∈ Fintype.piFinset (fun _ : Fin k => q.divisors.erase 1),
    (∏ i : Fin k, ((moebius (qvec i) : ℂ) / (Nat.totient (qvec i) : ℂ))) *
    ∑ avec ∈ (Fintype.piFinset (fun i : Fin k =>
        (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
        (fun a => (∑ i : Fin k, (a i : ℚ) / (qvec i : ℚ)).den = 1),
      ∏ i : Fin k, E_sum h ((avec i : ℝ) / (qvec i : ℝ))

/-- Real-valued V_k(q; h) (real part of V_moment_C; proved real in Lemma lem:Y). -/
noncomputable def V_moment (k q h : ℕ) : ℝ :=
  (V_moment_C k q h).re

/-- Number of residue classes modulo p occupied by a finite set D ⊂ ℤ. -/
def nu_p (p : ℕ) (D : Finset ℤ) : ℕ :=
  (D.image (fun d : ℤ => (d : ZMod p))).card

/-- Truncated singular series 𝔖(D; q) from equation (1.4). -/
noncomputable def Sg_q (D : Finset ℤ) (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors,
    (1 - (1 : ℝ) / (p : ℝ)) ^ (-(D.card : ℤ)) * (1 - (nu_p p D : ℝ) / (p : ℝ))

/-- Truncated Möbius-inverted singular series 𝔖_0(D; q) from equation (1.4). -/
noncomputable def Sg0_q (D : Finset ℤ) (q : ℕ) : ℝ :=
  ∑ J ∈ D.powerset, (-1 : ℝ) ^ (D.card - J.card) * Sg_q J q

/-- Full Hardy–Littlewood singular series 𝔖(D) as an infinite product over all primes. -/
noncomputable def Sg_full (D : Finset ℤ) : ℝ :=
  ∏' p : Nat.Primes,
    (1 - (1 : ℝ) / ((p : ℕ) : ℝ)) ^ (-(D.card : ℤ)) * (1 - (nu_p p D : ℝ) / ((p : ℕ) : ℝ))

/-- Full Möbius-inverted singular series 𝔖_0(D). -/
noncomputable def Sg0_full (D : Finset ℤ) : ℝ :=
  ∑ J ∈ D.powerset, (-1 : ℝ) ^ (D.card - J.card) * Sg_full J

/-- Set of k-tuples of distinct integers in [1, h]. -/
def distinctTuples (k h : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ))).filter Function.Injective

/-- Truncated sum R_k(h; q). -/
noncomputable def R_q (k h q : ℕ) : ℝ :=
  ∑ d ∈ distinctTuples k h, Sg0_q (Finset.univ.image d) q

/-- Full sum R_k(h). -/
noncomputable def R_full (k h : ℕ) : ℝ :=
  ∑ d ∈ distinctTuples k h, Sg0_full (Finset.univ.image d)

/-- Connected sums C_2(h; q), C_3(h; q), C_4(h; q) from equation (1.5). -/
noncomputable def C2 (h q : ℕ) : ℝ :=
  R_q 2 h q - (h : ℝ)

noncomputable def C3 (h q : ℕ) : ℝ :=
  R_q 3 h q - 6 * R_q 2 h q + 2 * (h : ℝ)

noncomputable def C4 (h q : ℕ) : ℝ :=
  R_q 4 h q - 3 * (R_q 2 h q) ^ 2 - 12 * R_q 3 h q + 36 * R_q 2 h q - 6 * (h : ℝ)

/-- Cayley's cubic surface: x_2 x_3 x_4 + x_1 x_3 x_4 + x_1 x_2 x_4 + x_1 x_2 x_3 = 0. -/
def cayleySurface (x : Fin 4 → ℤ) : Prop :=
  x 1 * x 2 * x 3 + x 0 * x 2 * x 3 + x 0 * x 1 * x 3 + x 0 * x 1 * x 2 = 0

/-- Complement U of the nine lines on Cayley's cubic surface. -/
def cayleyU (x : Fin 4 → ℤ) : Prop :=
  cayleySurface x ∧
  (∀ i j : Fin 4, i ≠ j → ¬(x i = 0 ∧ x j = 0)) ∧
  (∀ i j : Fin 4, i ≠ j → x i + x j ≠ 0)

instance (x : Fin 4 → ℤ) : Decidable (cayleySurface x) := by
  unfold cayleySurface; infer_instance

instance (x : Fin 4 → ℤ) : Decidable (cayleyU x) := by
  unfold cayleyU; infer_instance

/-- N^*(B) = #{x ∈ ℤ^4 : x ∈ U, max |x_i| ≤ B} from Section 5. -/
noncomputable def cayleyCountAll (B : ℝ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin 4 =>
      Finset.Icc (-(Int.floor B)) (Int.floor B))).filter cayleyU).card

/-- External theorem cited in Section 5, equation (5.1) (Heath-Brown 2003):
N^*(B) ≪ B (log 2B)^7 for B ≥ 1. Passed as an explicit hypothesis so the entire
project remains strictly free of non-standard axioms. -/
def HeathBrownBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
    (cayleyCountAll B : ℝ) ≤ C * B * (Real.log (2 * B)) ^ 7

/-- External theorem cited in Section 1, equation (1.6) (Montgomery–Soundararajan 2004):
asymptotic formula for R_2(h), used only for the second assertion of Corollary cor:R4. -/
def MS04R2Asymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
    |R_full 2 h - (-(h : ℝ) * Real.log h +
      (2 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) * (h : ℝ))| ≤
      C * (h : ℝ) ^ ((1 : ℝ) / 2 + ε)

end FourthMomentZ

open FourthMomentZ

/-! ## Headline results (statements verbatim from the library) -/

/-- Main theorem (\label{thm:main}) of the paper. -/
theorem thm_main (hHB : HeathBrownBound) :
    (∀ q h : ℕ, 1 < q → 2 ≤ h →
      V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2 =
        (h : ℝ) * (P q) ^ 3 + 7 * (P q) ^ 2 * C2 h q + 6 * P q * C3 h q + C4 h q) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ q h : ℕ, 1 < q → 2 ≤ h →
      |C2 h q| ≤ C * (h : ℝ) * (1 + Real.log h) ^ 2) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ q h : ℕ, 1 < q → 2 ≤ h →
      |C3 h q| ≤ C * (h : ℝ) * (1 + Real.log h) ^ 48) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ q h : ℕ, 1 < q → 2 ≤ h →
      |C4 h q| ≤ C * (h : ℝ) ^ (1 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ q h : ℕ, 1 < q → 2 ≤ h →
      |V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2| ≤
        C * ((h : ℝ) * (P q) ^ 3 + (h : ℝ) ^ (1 + ε))) := by
  sorry

/-- Corollary (\label{cor:moments}) of the paper. -/
theorem cor_moments (hHB : HeathBrownBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q h : ℕ, 1 < q → 2 ≤ h →
        |m_moment 4 q h - 3 * (m_moment 2 q h) ^ 2 / (q : ℝ)| ≤
          C * ((Nat.totient q : ℝ) * (h : ℝ) +
               (q : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) ^ 4 * (h : ℝ) ^ (1 + ε)) := by
  sorry

/-- Corollary (\label{cor:R4}) of the paper. The second assertion is conditional on `MS04R2Asymptotic`, explicitly. -/
theorem cor_R4 (hHB : HeathBrownBound) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
      |R_full 4 h - 3 * (R_full 2 h) ^ 2| ≤ C * (h : ℝ) ^ (1 + ε)) ∧
    (MS04R2Asymptotic →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
        |R_full 4 h - 3 * (-(h : ℝ) * Real.log h +
          (2 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) * (h : ℝ)) ^ 2| ≤
          C * (h : ℝ) ^ ((3 : ℝ) / 2 + ε)) := by
  sorry

/-- Proposition 10.1 (\label{prop:P3}) of the paper. -/
theorem prop_P3 :
    ∀ h : ℕ, 1 ≤ h → ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, 1 < q → Squarefree q →
        |(V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2) - (h : ℝ) * (P q) ^ 3| ≤
          C * (P q) ^ 2 := by
  sorry

/-- Proposition 10.2 (\label{prop:sharph}) of the paper. -/
theorem prop_sharph :
    (∀ (h : ℕ) (y : ℝ) (q : ℕ),
      1 ≤ h → 2 ≤ y → 1 < q → Squarefree q →
      (∀ p ∈ q.primeFactors, max (h : ℝ) y < (p : ℝ)) →
      let π : ℝ := 1 / P q
      |(V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2) -
        (h : ℝ) * (P q) ^ 3 * (1 - π) * (1 - 6 * π * (1 - π))| ≤
        556 * (P q) ^ 4 * (h : ℝ) ^ 4 / y) ∧
    (∀ (h : ℕ) (y : ℝ), 1 ≤ h → 2 ≤ y →
      ∃ q : ℕ, 1 < q ∧ Squarefree q ∧
        (∀ p ∈ q.primeFactors, max (h : ℝ) y < (p : ℝ)) ∧
        2 ≤ P q ∧ P q < 2 + 4 / y ∧
        (10 ^ 6 * (h : ℝ) ^ 4 ≤ y →
          V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2 ≤ -(h : ℝ))) := by
  sorry

/-- Remark 10.3 (\label{rem:prime}), main statement: prime modulus. -/
theorem rem_prime {p h : ℕ} (hp : p.Prime) (hh : h < p) :
    let u : ℝ := (h : ℝ) / p * (1 - (h : ℝ) / p)
    m_moment 2 p h / p = u ∧ m_moment 4 p h / p = u * (1 - 3 * u) ∧
    V_moment 4 p h - 3 * (V_moment 2 p h) ^ 2
      = (1 - 1 / (p : ℝ)) ^ (-4 : ℤ) * u * (1 - 6 * u) ∧
    |V_moment 4 p h - 3 * (V_moment 2 p h) ^ 2| ≤ 2 := by
  sorry
