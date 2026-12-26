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

@[expose] public section

/-!
# Fourth Moment of Reduced Residues in Short Intervals — Core Definitions

Mathematically faithful Lean 4 definitions for Noureddine Nouar's Zenodo paper
*The fourth moment of reduced residues in short intervals* (fourth_moment.tex).

This file contains zero sorrys and defines the frozen interface shared by
all 6 worker tracks.
-/

open scoped BigOperators
open ArithmeticFunction

namespace FourthMomentZ

/-! ## Section 1: Basic arithmetic functions, moments, and singular series -/

/-- P(q) = q / φ(q). -/
noncomputable def P (q : ℕ) : ℝ :=
  (q : ℝ) / (Nat.totient q : ℝ)

/-- Number of distinct prime factors ω(n). -/
def omega (n : ℕ) : ℕ :=
  n.primeFactors.card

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

lemma eExp_add_int (α : ℝ) (n : ℤ) : eExp (α + n) = eExp α := by
  unfold eExp
  have h1 : (2 : ℂ) * Real.pi * Complex.I * ((α + (n : ℝ) : ℝ) : ℂ)
      = 2 * Real.pi * Complex.I * α + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exponential sum E(α) = ∑_{m=1}^{h} e(mα). -/
noncomputable def E_sum (h : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 h, eExp ((m : ℝ) * α)

lemma E_sum_add_int (h : ℕ) (α : ℝ) (n : ℤ) : E_sum h (α + n) = E_sum h α := by
  unfold E_sum
  refine Finset.sum_congr rfl ?_
  intro m _
  have hmul : (m : ℝ) * (α + (n : ℝ)) = (m : ℝ) * α + ((m * n : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hmul, eExp_add_int]

/-- Exponential sum E on ℝ/ℤ. -/
noncomputable def E_circle (h : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  Quotient.liftOn' x (E_sum h) (by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    rcases AddSubgroup.mem_zmultiples_iff.mp hab with ⟨n, hn⟩
    have hb : b = a + (n : ℝ) := by
      have : (n : ℝ) = -a + b := by simpa [zsmul_eq_mul] using hn
      linarith
    rw [hb, E_sum_add_int])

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

/-! ### Singular series and connected sums -/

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

/-- Tuple version ν_p(D_J) for not necessarily distinct d : Fin k → ℤ (Section 8). -/
def nu_p_tuple {k : ℕ} (p : ℕ) (d : Fin k → ℤ) (J : Finset (Fin k)) : ℕ :=
  (J.image (fun i => (d i : ZMod p))).card

/-- Tuple version 𝔖(D_J; q) (Section 8). -/
noncomputable def Sg_tuple_q {k : ℕ} (d : Fin k → ℤ) (J : Finset (Fin k)) (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors,
    (1 - (1 : ℝ) / (p : ℝ)) ^ (-(J.card : ℤ)) * (1 - (nu_p_tuple p d J : ℝ) / (p : ℝ))

/-- Tuple version 𝔖_0(D; q) (Section 8). -/
noncomputable def Sg0_tuple_q {k : ℕ} (d : Fin k → ℤ) (q : ℕ) : ℝ :=
  ∑ J : Finset (Fin k), (-1 : ℝ) ^ (k - J.card) * Sg_tuple_q d J q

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

/-- Primorial up to bound X: ∏_{p ≤ X} p. -/
def primorial (X : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 X).filter Nat.Prime, p

/-- Truncated modulus q̃ = ∏_{p ∣ q, p ≤ h^5} p. -/
def truncMod (q h : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => p ≤ h ^ 5), p

/-! ## Section 2: Circle norm, weight F, finite group G = (1/q)ℤ/ℤ, solutions, graph & shells -/

/-- Distance from a real number x to the nearest integer: ‖x‖. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

lemma distToInt_add_int (x : ℝ) (n : ℤ) : distToInt (x + n) = distToInt x := by
  unfold distToInt
  rw [round_add_intCast]
  push_cast
  ring_nf

/-- Distance to the nearest integer on ℝ/ℤ. -/
noncomputable def normCircle (x : AddCircle (1 : ℝ)) : ℝ :=
  Quotient.liftOn' x distToInt (by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    rcases AddSubgroup.mem_zmultiples_iff.mp hab with ⟨n, hn⟩
    have hb : b = a + (n : ℝ) := by
      have : (n : ℝ) = -a + b := by simpa [zsmul_eq_mul] using hn
      linarith
    rw [hb, distToInt_add_int])

/-- The weight F(x) = min(h, 1/‖x‖) with F(0) = h. -/
noncomputable def F_weight (h : ℕ) (x : AddCircle (1 : ℝ)) : ℝ :=
  if normCircle x = 0 then (h : ℝ) else min (h : ℝ) (1 / normCircle x)

/-- Canonical embedding of ZMod d (representing (1/d)ℤ/ℤ) into ℝ/ℤ. -/
noncomputable def zmodToCircle (d : ℕ) (a : ZMod d) : AddCircle (1 : ℝ) :=
  (((a.val : ℝ) / (d : ℝ) : ℝ) : AddCircle (1 : ℝ))

/-- Denominator in lowest terms of x ∈ ZMod q ≅ (1/q)ℤ/ℤ. -/
def den (q : ℕ) (x : ZMod q) : ℕ :=
  q / Nat.gcd x.val q

/-- Weight ν(x) = 1 / φ(den(x)). -/
noncomputable def nu (q : ℕ) (x : ZMod q) : ℝ :=
  1 / (Nat.totient (den q x) : ℝ)

/-- Reduced fractions with denominator d inside G = ZMod q: ℱ(d). -/
def Fset (q d : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.filter (fun x => den q x = d)

/-- The p-component of x ∈ ZMod q for squarefree q and prime p ∣ q. -/
def primeComp (q p : ℕ) (x : ZMod q) : ZMod q :=
  let m := q / p
  let inv : ℕ := ((m : ZMod p)⁻¹).val
  ((m * inv : ℕ) : ZMod q) * x

/-- Admissible denominator vector qvec: every prime divides none or at least two coordinates. -/
def Admissible {k : ℕ} (qvec : Fin k → ℕ) : Prop :=
  ∀ p ∈ Finset.univ.biUnion (fun i => (qvec i).primeFactors),
    2 ≤ (Finset.univ.filter (fun i => p ∣ qvec i)).card

instance {k : ℕ} (qvec : Fin k → ℕ) : Decidable (Admissible qvec) := by
  unfold Admissible; infer_instance

/-- Solutions Sol(qvec) = {x : x_i ∈ ℱ(q_i), ∑ x_i = 0}. -/
def Sol (q : ℕ) [NeZero q] {k : ℕ} (qvec : Fin k → ℕ) : Finset (Fin k → ZMod q) :=
  (Fintype.piFinset (fun i => Fset q (qvec i))).filter (fun x => ∑ i, x i = 0)

/-- Weighted sum S(qvec) = ∑_{x ∈ Sol(qvec)} ∏_i F(x_i). -/
noncomputable def S_weight (q h : ℕ) [NeZero q] {k : ℕ} (qvec : Fin k → ℕ) : ℝ :=
  ∑ x ∈ Sol q qvec, ∏ i, F_weight h (zmodToCircle q (x i))

/-- λ(qvec) = ∏_i 1 / φ(q_i). -/
noncomputable def lambda_vec {k : ℕ} (qvec : Fin k → ℕ) : ℝ :=
  ∏ i : Fin k, (1 / (Nat.totient (qvec i) : ℝ))

/-- L(qvec) = lcm(q_1, …, q_k). -/
def L_vec {k : ℕ} (qvec : Fin k → ℕ) : ℕ :=
  Finset.univ.lcm qvec

/-- The gcd graph Γ(qvec): i ≠ j joined iff gcd(q_i, q_j) ≥ 2h. -/
def gammaGraph {k : ℕ} (h : ℕ) (qvec : Fin k → ℕ) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ 2 * h ≤ Nat.gcd (qvec i) (qvec j)
  symm := ⟨fun _ _ ⟨hne, hle⟩ => ⟨hne.symm, by rwa [Nat.gcd_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- ρ(t) from Lemma lem:rho. -/
noncomputable def rho (q : ℕ) [NeZero q] (t : ZMod q) : ℝ :=
  ∑ u₁ ∈ q.divisors, ∑ u₂ ∈ q.divisors,
    (1 / ((Nat.totient u₁ : ℝ) * (Nat.totient u₂ : ℝ))) *
    (((Fset q u₁ ×ˢ Fset q u₂).filter (fun p => p.1 + p.2 = t)).card : ℝ)

/-! ## Sections 4–7: Small-denominator sums, Cayley's cubic surface, U_3, T_D, and partition types -/

/-- U_3^♭(Y) from Section 4 (Lemma lem:U3flat): sum over reduced triples with squarefree 1 < q_i ≤ Y. -/
noncomputable def U3_flat (h : ℕ) (Y : ℝ) : ℝ :=
  let sfDivs := (Finset.Icc 2 (Nat.floor Y)).filter Squarefree
  ∑ qvec ∈ Fintype.piFinset (fun _ : Fin 3 => sfDivs),
    lambda_vec qvec *
    ∑ avec ∈ (Fintype.piFinset (fun i : Fin 3 =>
        (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
        (fun a => (∑ i : Fin 3, (a i : ℚ) / (qvec i : ℚ)).den = 1),
      ∏ i : Fin 3, F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ))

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

/-- U_3(q) from Section 6. -/
noncomputable def U3 (q h : ℕ) [NeZero q] : ℝ :=
  ∑ qvec ∈ Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1),
    lambda_vec qvec * S_weight q h qvec

/-- Set D of pairwise distinct divisor 4-tuples q_i > 1 dividing q. -/
def D_set (q : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 4 => q.divisors.erase 1)).filter Function.Injective

/-- T_D(q) from Section 1 (1.9) and Section 6. -/
noncomputable def T_D (q h : ℕ) [NeZero q] : ℝ :=
  ∑ qvec ∈ D_set q, lambda_vec qvec * S_weight q h qvec

/-- Type 22: denominators equal in two distinct pairs. -/
def isType22 (qvec : Fin 4 → ℕ) : Prop :=
  (Finset.univ.image qvec).card = 2 ∧
  ∀ d ∈ Finset.univ.image qvec, (Finset.univ.filter (fun i => qvec i = d)).card = 2

instance (qvec : Fin 4 → ℕ) : Decidable (isType22 qvec) := by
  unfold isType22; infer_instance

/-- Types 4, 31, and 211 (all non-distinct, non-22 denominator patterns). -/
def isType4_31_211 (qvec : Fin 4 → ℕ) : Prop :=
  ¬Function.Injective qvec ∧ ¬isType22 qvec

instance (qvec : Fin 4 → ℕ) : Decidable (isType4_31_211 qvec) := by
  unfold isType4_31_211; infer_instance

/-- Sum of ∏_i ν(x_i) F(x_i) over solutions of length 4 of types 4, 31, 211. -/
noncomputable def coincSum (q h : ℕ) [NeZero q] : ℝ :=
  ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 4 => q.divisors.erase 1)).filter isType4_31_211,
    lambda_vec qvec * S_weight q h qvec

/-- Σ_{22}: the part of V_4(q; h) over solutions of type 22 (Lemma lem:22). -/
noncomputable def Sigma22 (q h : ℕ) [NeZero q] : ℂ :=
  ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 4 => q.divisors.erase 1)).filter isType22,
    (∏ i : Fin 4, ((moebius (qvec i) : ℂ) / (Nat.totient (qvec i) : ℂ))) *
    ∑ x ∈ Sol q qvec, ∏ i : Fin 4, E_circle h (zmodToCircle q (x i))

/-! ## Section 8: Probabilistic notation on ℤ/qℤ -/

/-- Random variable Y_d(n) = P(q) · 1_{(n+d, q)=1} - 1 on ZMod q. -/
noncomputable def Y_rv (q : ℕ) (d : ℤ) (n : ZMod q) : ℝ :=
  P q * (if Int.gcd ((n.val : ℤ) + d) q = 1 then 1 else 0) - 1

/-- Uniform expectation 𝔼[f(n)] over n ∈ ZMod q. -/
noncomputable def E_unif (q : ℕ) [NeZero q] (f : ZMod q → ℝ) : ℝ :=
  (1 / (q : ℝ)) * ∑ n : ZMod q, f n

end FourthMomentZ
