module

public import FourthMomentZ

/-!
# Solution: The fourth moment of reduced residues in short intervals

Same declarations, names and types as `Challenge.lean`; proofs delegate
to the corresponding library theorems in the `FourthMomentZ` namespace.
Theorem names are at root in both files because redeclaring
`FourthMomentZ.<name>` after importing the library is a duplicate
declaration; the definitions are `FourthMomentZ.*` on both sides.
-/

@[expose] public section

open scoped BigOperators
open ArithmeticFunction

open FourthMomentZ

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
        C * ((h : ℝ) * (P q) ^ 3 + (h : ℝ) ^ (1 + ε))) :=
  FourthMomentZ.thm_main hHB

/-- Corollary (\label{cor:moments}) of the paper. -/
theorem cor_moments (hHB : HeathBrownBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q h : ℕ, 1 < q → 2 ≤ h →
        |m_moment 4 q h - 3 * (m_moment 2 q h) ^ 2 / (q : ℝ)| ≤
          C * ((Nat.totient q : ℝ) * (h : ℝ) +
               (q : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) ^ 4 * (h : ℝ) ^ (1 + ε)) :=
  FourthMomentZ.cor_moments hHB

/-- Corollary (\label{cor:R4}) of the paper. The second assertion is conditional on `MS04R2Asymptotic`, explicitly. -/
theorem cor_R4 (hHB : HeathBrownBound) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
      |R_full 4 h - 3 * (R_full 2 h) ^ 2| ≤ C * (h : ℝ) ^ (1 + ε)) ∧
    (MS04R2Asymptotic →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
        |R_full 4 h - 3 * (-(h : ℝ) * Real.log h +
          (2 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) * (h : ℝ)) ^ 2| ≤
          C * (h : ℝ) ^ ((3 : ℝ) / 2 + ε)) :=
  FourthMomentZ.cor_R4 hHB

/-- Proposition 10.1 (\label{prop:P3}) of the paper. -/
theorem prop_P3 :
    ∀ h : ℕ, 1 ≤ h → ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, 1 < q → Squarefree q →
        |(V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2) - (h : ℝ) * (P q) ^ 3| ≤
          C * (P q) ^ 2 :=
  FourthMomentZ.prop_P3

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
          V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2 ≤ -(h : ℝ))) :=
  FourthMomentZ.prop_sharph

/-- Remark 10.3 (\label{rem:prime}), main statement: prime modulus. -/
theorem rem_prime {p h : ℕ} (hp : p.Prime) (hh : h < p) :
    let u : ℝ := (h : ℝ) / p * (1 - (h : ℝ) / p)
    m_moment 2 p h / p = u ∧ m_moment 4 p h / p = u * (1 - 3 * u) ∧
    V_moment 4 p h - 3 * (V_moment 2 p h) ^ 2
      = (1 - 1 / (p : ℝ)) ^ (-4 : ℤ) * u * (1 - 6 * u) ∧
    |V_moment 4 p h - 3 * (V_moment 2 p h) ^ 2| ≤ 2 :=
  FourthMomentZ.rem_prime hp hh
