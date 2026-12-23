import FourthMomentZ.Defs
import FourthMomentZ.Prelim
import FourthMomentZ.ThreeFractions
import FourthMomentZ.Coincident
import FourthMomentZ.SingularSeriesR4
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Final Assembly: Main Theorem & Corollaries (Section 1 / Section 9)

Contains:
- `thm_main` (\label{thm:main})
- `cor_moments` (\label{cor:moments})
- `cor_R4` (\label{cor:R4})
- `V_moment_C_eq_ofReal`, at the end of the file: the sum (1.1) is real for `q > 1`, `h ≥ 1`
-/

open scoped BigOperators
open ArithmeticFunction

namespace FourthMomentZ

/-! ## Radical reduction -/

/-! ## The radical of `q`

The radical is defined here as the product `∏ p ∈ q.primeFactors, p`, and
Mathlib's `UniqueFactorizationMonoid.radical` is not used. For this product Mathlib provides
`Nat.primeFactors_prod_primeFactors`, `Nat.squarefree_prod_primeFactors`
and `Nat.prod_primeFactors_dvd`. -/

/-- The radical of `q`: product of its distinct prime factors. -/
private def main_radical (q : ℕ) : ℕ := ∏ p ∈ q.primeFactors, p

private theorem main_primeFactors_radical (q : ℕ) :
    (main_radical q).primeFactors = q.primeFactors :=
  Nat.primeFactors_prod_primeFactors q

private theorem main_squarefree_radical (q : ℕ) : Squarefree (main_radical q) :=
  Nat.squarefree_prod_primeFactors q

private theorem main_radical_dvd (q : ℕ) : main_radical q ∣ q :=
  Nat.prod_primeFactors_dvd q

private theorem main_radical_ne_zero (q : ℕ) : main_radical q ≠ 0 :=
  (main_squarefree_radical q).ne_zero

private theorem main_radical_pos (q : ℕ) : 0 < main_radical q :=
  Nat.pos_of_ne_zero (main_radical_ne_zero q)

private theorem main_radical_eq_self_of_squarefree {q : ℕ} (hq : Squarefree q) :
    main_radical q = q :=
  Nat.prod_primeFactors_of_squarefree hq

private theorem main_one_lt_radical {q : ℕ} (hq : 1 < q) : 1 < main_radical q := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have hpmem : p ∈ q.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
  have hpdvd' : p ∣ main_radical q :=
    Finset.dvd_prod_of_mem (fun p : ℕ => p) hpmem
  have hple : p ≤ main_radical q :=
    Nat.le_of_dvd (main_radical_pos q) hpdvd'
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- A squarefree divisor of `q ≠ 0` divides the radical of `q`. -/
private theorem main_dvd_radical_of_squarefree_dvd {d q : ℕ} (hd : Squarefree d)
    (hdq : d ∣ q) (hq : q ≠ 0) : d ∣ main_radical q := by
  rw [← main_radical_eq_self_of_squarefree hd]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Nat.primeFactors_mono hdq hq)

/-! ## `P` and `φ(q)/q` depend only on the radical -/

private theorem main_P_radical {q : ℕ} (hq : q ≠ 0) : P (main_radical q) = P q := by
  have h1 : P (main_radical q)
      = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [P_eq_prod (main_squarefree_radical q), main_primeFactors_radical]
  have h2 : P q = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
    ratio_eq_prod_all q (Nat.one_le_iff_ne_zero.mpr hq)
  rw [h1, h2]

private theorem main_totient_div_radical {q : ℕ} (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / (q : ℝ)
      = (Nat.totient (main_radical q) : ℝ) / (main_radical q : ℝ) := by
  have hP := main_P_radical hq
  unfold P at hP
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hr' : (main_radical q : ℝ) ≠ 0 := by
    exact_mod_cast main_radical_ne_zero q
  have hφq : (Nat.totient q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  have hφr : (Nat.totient (main_radical q) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (main_radical_pos q)).ne'
  rw [div_eq_div_iff hφr hφq] at hP
  rw [div_eq_div_iff hq' hr']
  -- hP : ↑(main_radical q) * ↑φ(q) = ↑q * ↑φ(main_radical q)
  linear_combination hP

/-! ## `R_q`, `C2`, `C3`, `C4` depend only on the prime factors -/

private theorem main_Sg_q_of_primeFactors_eq {D : Finset ℤ} {q q' : ℕ}
    (h : q.primeFactors = q'.primeFactors) : Sg_q D q = Sg_q D q' := by
  unfold Sg_q
  rw [h]

private theorem main_Sg0_q_of_primeFactors_eq {D : Finset ℤ} {q q' : ℕ}
    (h : q.primeFactors = q'.primeFactors) : Sg0_q D q = Sg0_q D q' := by
  unfold Sg0_q
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [main_Sg_q_of_primeFactors_eq h]

private theorem main_R_q_of_primeFactors_eq {k h q q' : ℕ}
    (hpf : q.primeFactors = q'.primeFactors) : R_q k h q = R_q k h q' := by
  unfold R_q
  refine Finset.sum_congr rfl fun d _ => ?_
  exact main_Sg0_q_of_primeFactors_eq hpf

private theorem main_R_q_radical (k h q : ℕ) :
    R_q k h q = R_q k h (main_radical q) :=
  main_R_q_of_primeFactors_eq (main_primeFactors_radical q).symm

private theorem main_C2_radical (h q : ℕ) : C2 h q = C2 h (main_radical q) := by
  unfold C2
  rw [main_R_q_radical]

private theorem main_C3_radical (h q : ℕ) : C3 h q = C3 h (main_radical q) := by
  unfold C3
  rw [main_R_q_radical 3 h q, main_R_q_radical 2 h q]

private theorem main_C4_radical (h q : ℕ) : C4 h q = C4 h (main_radical q) := by
  unfold C4
  rw [main_R_q_radical 4 h q, main_R_q_radical 2 h q, main_R_q_radical 3 h q]

/-! ## `V_moment_C` depends only on the radical -/

private theorem main_V_moment_C_radical (k q h : ℕ) :
    V_moment_C k q h = V_moment_C k (main_radical q) h := by
  classical
  -- Coordinate sets: divisors of the radical (≠ 1) are divisors of `q` (≠ 1).
  have hcoord : (main_radical q).divisors.erase 1 ⊆ q.divisors.erase 1 := by
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd ⊢
    obtain ⟨hd1, hdvd, -⟩ := hd
    have hq : q ≠ 0 := by
      rintro rfl
      -- `main_radical 0 = 1`, so `d ∣ 1`, contradicting `d ≠ 1`.
      have : main_radical 0 = 1 := by simp [main_radical]
      rw [this] at hdvd
      exact hd1 (Nat.dvd_one.mp hdvd)
    exact ⟨hd1, hdvd.trans (main_radical_dvd q), hq⟩
  have hsubset : Fintype.piFinset (fun _ : Fin k => (main_radical q).divisors.erase 1)
      ⊆ Fintype.piFinset (fun _ : Fin k => q.divisors.erase 1) := by
    intro qvec hqvec
    rw [Fintype.mem_piFinset] at hqvec ⊢
    exact fun i => hcoord (hqvec i)
  unfold V_moment_C
  refine (Finset.sum_subset hsubset ?_).symm
  intro qvec hqvec hqvec'
  -- Some coordinate `d = qvec i` divides `q`, `d ≠ 1`, but `d ∤ main_radical q`
  -- (or `d = 1`, excluded); hence `d` is not squarefree and `μ d = 0`.
  obtain ⟨i, hi⟩ : ∃ i, qvec i ∉ (main_radical q).divisors.erase 1 := by
    by_contra hcon
    push Not at hcon
    exact hqvec' (Fintype.mem_piFinset.mpr hcon)
  rw [Fintype.mem_piFinset] at hqvec
  have hiq := hqvec i
  rw [Finset.mem_erase, Nat.mem_divisors] at hiq
  obtain ⟨hd1, hdvd, hq⟩ := hiq
  have hnsf : ¬ Squarefree (qvec i) := by
    intro hsf
    apply hi
    rw [Finset.mem_erase, Nat.mem_divisors]
    exact ⟨hd1, main_dvd_radical_of_squarefree_dvd hsf hdvd hq,
      main_radical_ne_zero q⟩
  have hμ : moebius (qvec i) = 0 := moebius_eq_zero_of_not_squarefree hnsf
  have hprod : (∏ i : Fin k, ((moebius (qvec i) : ℂ) / (Nat.totient (qvec i) : ℂ))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hμ]
    simp
  rw [hprod, zero_mul]

private theorem main_V_moment_radical (k q h : ℕ) :
    V_moment k q h = V_moment k (main_radical q) h := by
  unfold V_moment
  rw [main_V_moment_C_radical]

/-! ## `m_moment`: reduction to the radical with multiplicity `q / main_radical q` -/

private theorem main_coprime_radical_iff {x q : ℕ} (hx : x ≠ 0) (hq : q ≠ 0) :
    Nat.Coprime x q ↔ Nat.Coprime x (main_radical q) := by
  rw [← Nat.disjoint_primeFactors hx hq,
    ← Nat.disjoint_primeFactors hx (main_radical_ne_zero q),
    main_primeFactors_radical]

private theorem main_reducedResiduesCount_radical {q : ℕ} (hq : q ≠ 0) (h n : ℕ) :
    reducedResiduesCount q h n = reducedResiduesCount (main_radical q) h n := by
  unfold reducedResiduesCount
  congr 1
  refine Finset.filter_congr fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  exact main_coprime_radical_iff (by omega) hq

/-- Iterating a period. -/
private theorem main_periodic_add_mul {r : ℕ} {f : ℕ → ℝ} (hf : ∀ n, f (n + r) = f n)
    (t n : ℕ) : f (n + t * r) = f n := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have : n + (t + 1) * r = (n + r) + t * r := by ring
    rw [this, ih, hf]

/-- Sum of a periodic function over `r * t` consecutive terms. -/
private theorem main_sum_range_mul_periodic {r : ℕ} {f : ℕ → ℝ}
    (hf : ∀ n, f (n + r) = f n) (t : ℕ) :
    ∑ n ∈ Finset.range (r * t), f n = (t : ℝ) * ∑ n ∈ Finset.range r, f n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : r * (t + 1) = r * t + r := by ring
    rw [hsplit, Finset.sum_range_add, ih]
    have hblock : ∑ x ∈ Finset.range r, f (r * t + x) = ∑ x ∈ Finset.range r, f x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have : r * t + x = x + t * r := by ring
      rw [this, main_periodic_add_mul hf]
    rw [hblock]
    push_cast
    ring

private theorem main_m_moment_radical {k q h : ℕ} (hq : 0 < q) :
    m_moment k q h = (q / main_radical q : ℝ) * m_moment k (main_radical q) h := by
  -- The summand, written with the radical throughout.
  set F : ℕ → ℝ := fun n =>
    ((reducedResiduesCount (main_radical q) h n : ℝ)
      - (Nat.totient (main_radical q) : ℝ) / (main_radical q : ℝ) * (h : ℝ)) ^ k with hF
  have hterm : ∀ n, ((reducedResiduesCount q h n : ℝ)
        - (Nat.totient q : ℝ) / (q : ℝ) * (h : ℝ)) ^ k = F n := by
    intro n
    rw [hF]
    simp only
    rw [main_reducedResiduesCount_radical hq.ne' h n,
      main_totient_div_radical hq.ne']
  have hcount_per : ∀ n, reducedResiduesCount (main_radical q) h (n + main_radical q)
      = reducedResiduesCount (main_radical q) h n := by
    intro n
    unfold reducedResiduesCount
    congr 1
    refine Finset.filter_congr fun m _ => ?_
    -- `Coprime (m + (n + rad)) rad ↔ Coprime (m + n) rad`.
    have : m + (n + main_radical q) = (m + n) + 1 * main_radical q := by ring
    rw [this, Nat.coprime_add_mul_right_left]
  have hper : ∀ n, F (n + main_radical q) = F n := by
    intro n
    rw [hF]
    simp only
    rw [hcount_per n]
  have hsum : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N,
        ((reducedResiduesCount q h n : ℝ)
          - (Nat.totient q : ℝ) / (q : ℝ) * (h : ℝ)) ^ k)
      = ∑ i ∈ Finset.range N, F (1 + i) := by
    intro N
    rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i _ => hterm (1 + i)
  have hsum_rad : m_moment k (main_radical q) h
      = ∑ i ∈ Finset.range (main_radical q), F (1 + i) := by
    unfold m_moment
    rw [show Finset.Icc 1 (main_radical q) = Finset.Ico 1 (main_radical q + 1) from by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hq_eq : q = main_radical q * (q / main_radical q) :=
    (Nat.mul_div_cancel' (main_radical_dvd q)).symm
  calc m_moment k q h
      = ∑ i ∈ Finset.range q, F (1 + i) := hsum q
    _ = ∑ i ∈ Finset.range (main_radical q * (q / main_radical q)), F (1 + i) := by
        nth_rewrite 1 [hq_eq]
        rfl
    _ = ((q / main_radical q : ℕ) : ℝ)
          * ∑ i ∈ Finset.range (main_radical q), F (1 + i) := by
        refine main_sum_range_mul_periodic (f := fun i => F (1 + i)) ?_ _
        intro i
        have : 1 + (i + main_radical q) = (1 + i) + main_radical q := by ring
        rw [this, hper]
    _ = (q / main_radical q : ℝ) * m_moment k (main_radical q) h := by
        -- NB: `(q / main_radical q : ℝ)` is real division `↑q / ↑(main_radical q)`;
        -- it equals the cast of the natural quotient since `main_radical q ∣ q`.
        rw [hsum_rad, Nat.cast_div (main_radical_dvd q)
          (by exact_mod_cast main_radical_ne_zero q)]


/-! ## Bridges: `|V_3| ≤ U3` and bounds for `V_2`

The private lemmas of this section before `main_abs_V3_le_U3` have counterparts in
`Coincident.lean`, with the prefix `coinc_` in place of `main_`; those are private there. -/


open Finset in
/-- Bound a sum by an injective reindexing into a larger finset. -/
private theorem main_sum_le_of_injOn {α β : Type*} (s : Finset α) (t : Finset β)
    (i : α → β) (f : α → ℝ) (g : β → ℝ)
    (hi : ∀ a ∈ s, i a ∈ t) (hfg : ∀ a ∈ s, f a ≤ g (i a))
    (hinj : Set.InjOn i s) (hg : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (i a) := Finset.sum_le_sum hfg
    _ = ∑ b ∈ s.image i, g b := (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
    _ ≤ ∑ b ∈ t, g b :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun b hb => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            exact hi a ha)
          (fun b hb _ => hg b hb)

private theorem main_E_circle_coe (h : ℕ) (α : ℝ) :
    E_circle h ((α : ℝ) : AddCircle (1 : ℝ)) = E_sum h α := rfl

private theorem main_norm_eExp (α : ℝ) : ‖eExp α‖ = 1 := by
  unfold eExp
  rw [Complex.norm_exp]
  simp

private theorem main_E_sum_le (h : ℕ) (α : ℝ) :
    ‖E_sum h α‖ ≤ F_weight h ((α : ℝ) : AddCircle (1 : ℝ)) := by
  by_cases hnorm : normCircle ((α : ℝ) : AddCircle (1 : ℝ)) = 0
  · have hF : F_weight h ((α : ℝ) : AddCircle (1 : ℝ)) = h := by
      unfold F_weight
      rw [if_pos hnorm]
    rw [hF]
    calc ‖E_sum h α‖ ≤ ∑ m ∈ Finset.Icc 1 h, ‖eExp ((m : ℝ) * α)‖ := by
          unfold E_sum
          exact norm_sum_le _ _
      _ = h := by
          rw [Finset.sum_congr rfl (fun m _ => main_norm_eExp _)]
          simp
  · have hF : F_weight h ((α : ℝ) : AddCircle (1 : ℝ))
        = min (h : ℝ) (1 / normCircle ((α : ℝ) : AddCircle (1 : ℝ))) := by
      unfold F_weight
      rw [if_neg hnorm]
    rw [hF]
    apply le_min
    · calc ‖E_sum h α‖ ≤ ∑ m ∈ Finset.Icc 1 h, ‖eExp ((m : ℝ) * α)‖ := by
            unfold E_sum
            exact norm_sum_le _ _
        _ = h := by
            rw [Finset.sum_congr rfl (fun m _ => main_norm_eExp _)]
            simp
    · -- geometric sum bound
      set z : ℂ := eExp α with hz
      have hz1 : ‖z‖ = 1 := main_norm_eExp α
      have hgeom : (z - 1) * E_sum h α = z * (z ^ h - 1) := by
        have hE : ∀ n : ℕ, E_sum n α = ∑ i ∈ Finset.range n, z ^ (i + 1) := by
          intro n
          induction n with
          | zero => simp [E_sum]
          | succ n ih =>
            unfold E_sum at ih ⊢
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih,
              Finset.sum_range_succ]
            congr 1
            have hm : eExp (((n + 1 : ℕ) : ℝ) * α) = z ^ (n + 1) := by
              show eExp (((n + 1 : ℕ) : ℝ) * α) = (eExp α) ^ (n + 1)
              unfold eExp
              rw [← Complex.exp_nsmul]
              congr 1
              simp only [nsmul_eq_mul]
              push_cast
              ring
            exact hm
        rw [hE h, Finset.mul_sum]
        have hterm : ∀ i ∈ Finset.range h, (z - 1) * z ^ (i + 1)
            = z ^ (i + 1 + 1) - z ^ (i + 1) := by
          intro i _
          rw [sub_mul, one_mul, ← pow_succ']
        rw [Finset.sum_congr rfl hterm]
        have htele : ∀ n : ℕ,
            (∑ i ∈ Finset.range n, (z ^ (i + 1 + 1) - z ^ (i + 1)))
              = z ^ (n + 1) - z := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            ring
        rw [htele h]
        simp [pow_succ]
        ring
      have hnormz : 2 * normCircle ((α : ℝ) : AddCircle (1 : ℝ)) ≤ ‖z - 1‖ := by
        have hchord : ‖z - 1‖ = 2 * |Real.sin (Real.pi * α)| := by
          have hzexp : z = Complex.exp (Complex.I * ((2 * Real.pi * α : ℝ) : ℂ)) := by
            unfold z eExp
            congr 1
            push_cast
            ring
          rw [hzexp, Complex.norm_exp_I_mul_ofReal_sub_one]
          have : (2 * Real.pi * α) / 2 = Real.pi * α := by ring
          rw [this]
          simp [Real.norm_eq_abs, abs_mul]
        rw [hchord]
        have hdist : normCircle ((α : ℝ) : AddCircle (1 : ℝ)) = |α - round α| := rfl
        rw [hdist]
        have ht : |α - round α| ≤ 1 / 2 := abs_sub_round α
        have hsin : |Real.sin (Real.pi * α)|
            = |Real.sin (Real.pi * (α - round α))| := by
          have e : Real.pi * α = Real.pi * (α - round α) + (round α) * Real.pi := by
            push_cast
            ring
          rw [e, Real.sin_add_int_mul_pi]
          simp
        rw [hsin]
        have h2 : 2 * |α - round α| ≤ |Real.sin (Real.pi * (α - round α))| := by
          have hpi : (0:ℝ) < Real.pi := Real.pi_pos
          have hle : Real.pi * |α - round α| ≤ Real.pi / 2 := by
            have := mul_le_mul_of_nonneg_left ht hpi.le
            calc Real.pi * |α - round α| ≤ Real.pi * (1 / 2) := this
              _ = Real.pi / 2 := by ring
          have hj := Real.mul_le_sin (x := Real.pi * |α - round α|)
            (by positivity) hle
          have e1 : 2 / Real.pi * (Real.pi * |α - round α|) = 2 * |α - round α| := by
            field_simp
          rw [e1] at hj
          have e2 : |Real.sin (Real.pi * (α - round α))|
              = Real.sin (Real.pi * |α - round α|) := by
            rcases le_total 0 (α - round α) with hsign | hsign
            · rw [abs_of_nonneg hsign]
              apply abs_of_nonneg
              apply Real.sin_nonneg_of_nonneg_of_le_pi
              · positivity
              · have hle2 := mul_le_mul_of_nonneg_left ht hpi.le
                have ht2 : α - round α ≤ |α - round α| := le_abs_self _
                have hle3 := mul_le_mul_of_nonneg_left ht2 hpi.le
                linarith [hle2, hle3, Real.pi_pos]
            · rw [abs_of_nonpos hsign]
              have e : Real.pi * (α - round α) = -(Real.pi * (-(α - round α))) := by ring
              rw [e, Real.sin_neg, abs_neg]
              apply abs_of_nonneg
              apply Real.sin_nonneg_of_nonneg_of_le_pi
              · exact mul_nonneg hpi.le (neg_nonneg.mpr hsign)
              · have h' : |α - round α| = -(α - round α) := abs_of_nonpos hsign
                have hle2 := mul_le_mul_of_nonneg_left ht hpi.le
                rw [h'] at hle2
                linarith [hle2, Real.pi_pos]
          rw [e2]
          exact hj
        linarith [h2, abs_nonneg (Real.sin (Real.pi * (α - round α)))]
      have hpos : 0 < normCircle ((α : ℝ) : AddCircle (1 : ℝ)) := by
        have hnn : 0 ≤ normCircle ((α : ℝ) : AddCircle (1 : ℝ)) := by
          rw [normCircle_eq_norm]
          exact norm_nonneg _
        exact lt_of_le_of_ne hnn (Ne.symm hnorm)
      have hmul : ‖z - 1‖ * ‖E_sum h α‖ ≤ 2 := by
        have h1 : ‖z ^ h - 1‖ ≤ 2 := by
          calc ‖z ^ h - 1‖ ≤ ‖z ^ h‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by norm_num [hz1]
        calc ‖z - 1‖ * ‖E_sum h α‖ = ‖z‖ * ‖z ^ h - 1‖ := by
              rw [← norm_mul, ← norm_mul, hgeom]
          _ = ‖z ^ h - 1‖ := by rw [hz1, one_mul]
          _ ≤ 2 := h1
      rw [le_div_iff₀ hpos]
      have hE0 : 0 ≤ ‖E_sum h α‖ := norm_nonneg _
      nlinarith [hmul, hnormz, hE0, hpos]

private theorem main_norm_E_circle_le (h : ℕ) (y : AddCircle (1 : ℝ)) :
    ‖E_circle h y‖ ≤ F_weight h y := by
  induction y using Quotient.inductionOn with
  | _ α => exact main_E_sum_le h α

/-- Reduction of `x ∈ ZMod q` with denominator dividing `d` to `ZMod d`. -/
private def main_red (q d : ℕ) (x : ZMod q) : ZMod d :=
  ((x.val / (q / d) : ℕ) : ZMod d)

private theorem main_gcd_eq {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 0 < d)
    {x : ZMod q} (hden : den q x = d) :
    Nat.gcd x.val q = q / d := by
  have h1 : d * Nat.gcd x.val q = q := by
    have h2 : (q / Nat.gcd x.val q) * Nat.gcd x.val q = q :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right x.val q)
    unfold den at hden
    rw [hden] at h2
    exact h2
  have h3 : d * (q / d) = q := Nat.mul_div_cancel' hdvd
  exact Nat.mul_left_cancel hd (h1.trans h3.symm)

private theorem main_dvd_val_of_den_eq {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 0 < d)
    {x : ZMod q} (hden : den q x = d) :
    (q / d) ∣ x.val := by
  rw [← main_gcd_eq hdvd hd hden]
  exact Nat.gcd_dvd_left x.val q

private theorem main_red_val {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 0 < d)
    (x : ZMod q) :
    (main_red q d x).val = x.val / (q / d) := by
  have hqd : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) hd
  have hlt : x.val / (q / d) < d := by
    apply (Nat.div_lt_iff_lt_mul hqd).mpr
    rw [Nat.mul_div_cancel' hdvd]
    exact ZMod.val_lt x
  unfold main_red
  rw [ZMod.val_natCast_of_lt hlt]

private theorem main_circle_red {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 0 < d)
    {x : ZMod q} (hdvdval : (q / d) ∣ x.val) :
    zmodToCircle q x = zmodToCircle d (main_red q d x) := by
  haveI : NeZero d := ⟨hd.ne'⟩
  unfold zmodToCircle
  rw [main_red_val hdvd hd x]
  congr 1
  have hq : (q : ℝ) = d * (q / d : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hx : (x.val : ℝ) = (q / d : ℕ) * (x.val / (q / d) : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvdval).symm
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hqd : ((q / d : ℕ) : ℝ) ≠ 0 := by
    have : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) hd
    exact_mod_cast this.ne'
  rw [hx, hq]
  field_simp

private theorem main_red_ne_zero {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 2 ≤ d)
    {x : ZMod q} (hden : den q x = d) :
    main_red q d x ≠ 0 := by
  have hx : x ≠ 0 := by
    intro h0
    rw [h0] at hden
    have : den q (0 : ZMod q) = 1 := (den_eq_one_iff_eq_zero 0).mpr rfl
    omega
  have hval : 0 < x.val := by
    rcases Nat.eq_zero_or_pos x.val with h | h
    · exfalso
      apply hx
      have : x.val = (0 : ZMod q).val := by simp [h]
      exact ZMod.val_injective q this
    · exact h
  have hdvdval := main_dvd_val_of_den_eq hdvd (by omega) hden
  have hqd : 0 < q / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) (by omega)
  have hquot : 0 < x.val / (q / d) :=
    Nat.div_pos (Nat.le_of_dvd hval hdvdval) hqd
  intro h0
  have : (main_red q d x).val = 0 := by rw [h0]; simp
  rw [main_red_val hdvd (by omega) x] at this
  omega

private theorem main_red_injOn {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 0 < d) :
    Set.InjOn (main_red q d) (Fset q d) := by
  intro x hx y hy hxy
  simp only [Fset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have hvalx : x.val = (q / d) * (x.val / (q / d)) :=
    (Nat.mul_div_cancel' (main_dvd_val_of_den_eq hdvd hd hx)).symm
  have hvaly : y.val = (q / d) * (y.val / (q / d)) :=
    (Nat.mul_div_cancel' (main_dvd_val_of_den_eq hdvd hd hy)).symm
  have hquot : x.val / (q / d) = y.val / (q / d) := by
    have := congrArg ZMod.val hxy
    rwa [main_red_val hdvd hd x, main_red_val hdvd hd y] at this
  apply ZMod.val_injective q
  rw [hvalx, hvaly, hquot]

private theorem main_sum_Fset_le {q d h : ℕ} [NeZero q] [NeZero d] (hdvd : d ∣ q) (hd : 2 ≤ d)
    (G : AddCircle (1 : ℝ) → ℝ) (hG : ∀ y, 0 ≤ G y) :
    ∑ x ∈ Fset q d, G (zmodToCircle q x)
      ≤ ∑ a ∈ (Finset.univ : Finset (ZMod d)).erase 0, G (zmodToCircle d a) := by
  haveI : NeZero d := ⟨by omega⟩
  apply main_sum_le_of_injOn (Fset q d) ((Finset.univ : Finset (ZMod d)).erase 0)
    (main_red q d) (fun x => G (zmodToCircle q x)) (fun a => G (zmodToCircle d a))
  · intro x hx
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact main_red_ne_zero hdvd hd hx
  · intro x hx
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [main_circle_red hdvd (by omega) (main_dvd_val_of_den_eq hdvd (by omega) hx)]
  · exact main_red_injOn hdvd (by omega)
  · intro a _
    exact hG _

private theorem main_sum_Fset_sq_le {q d h : ℕ} [NeZero q] (hh : 2 ≤ h)
    (hdvd : d ∣ q) (hd : 2 ≤ d) :
    ∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2
      ≤ 6 * (d : ℝ) * (min d h : ℝ) := by
  haveI : NeZero d := ⟨by omega⟩
  calc ∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2
      ≤ ∑ a ∈ (Finset.univ : Finset (ZMod d)).erase 0,
          (F_weight h (zmodToCircle d a)) ^ 2 :=
        main_sum_Fset_le (h := h) hdvd hd _ (fun y => sq_nonneg _)
    _ ≤ 6 * (d : ℝ) * (min d h : ℝ) := F_sq_sum_nonzero_le hh hd

private theorem main_den_dvd_of_mul_eq_zero {q d : ℕ} [NeZero q] {b : ZMod q}
    (h : (d : ZMod q) * b = 0) :
    den q b ∣ d := by
  by_cases hb : b = 0
  · subst hb
    have : den q (0 : ZMod q) = 1 := (den_eq_one_iff_eq_zero 0).mpr rfl
    rw [this]
    exact one_dvd d
  · have hq : q ∣ d * b.val := by
      have hcast : ((d * b.val : ℕ) : ZMod q) = 0 := by
        simpa using h
      exact (ZMod.natCast_eq_zero_iff (d * b.val) q).mp hcast
    set g := Nat.gcd b.val q with hg
    set w := den q b with hw
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne q))
    have hq_eq : q = g * w := by
      unfold w den
      rw [Nat.mul_comm]
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_right b.val q)).symm
    have hb_eq : b.val = g * (b.val / g) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left b.val q)).symm
    have hcop : Nat.Coprime w (b.val / g) := by
      have h1 := Nat.coprime_div_gcd_div_gcd (m := b.val) (n := q) hgpos
      -- h1 : Coprime (b.val / g) (q / g)
      have h2 : q / g = w := rfl
      rw [h2] at h1
      exact h1.symm
    have hdvd : w ∣ d * (b.val / g) := by
      have h3 : g * w ∣ g * (d * (b.val / g)) := by
        calc g * w = q := hq_eq.symm
          _ ∣ d * b.val := hq
          _ = g * (d * (b.val / g)) := by nth_rewrite 1 [hb_eq]; ring
      exact Nat.dvd_of_mul_dvd_mul_left hgpos h3
    exact hcop.dvd_of_dvd_mul_right hdvd

/-- Real weight of a solution tuple: `∏ ν(x_i) F(x_i)`. -/
private noncomputable def main_w {k : ℕ} (q h : ℕ) [NeZero q] (x : Fin k → ZMod q) : ℝ :=
  ∏ i, nu q (x i) * F_weight h (zmodToCircle q (x i))

/-- Complex weight of a solution tuple: `∏ (μ(den x_i)/φ(den x_i)) E(x_i)`. -/
private noncomputable def main_cw {k : ℕ} (q h : ℕ) [NeZero q] (x : Fin k → ZMod q) : ℂ :=
  ∏ i, ((ArithmeticFunction.moebius (den q (x i)) : ℂ)
    / (Nat.totient (den q (x i)) : ℂ)) * E_circle h (zmodToCircle q (x i))

/-- Reindex a sum over denominator vectors and solutions as a sum over tuples. -/
private theorem main_sum_qvec_sol {q k : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (P : (Fin k → ℕ) → Prop) [DecidablePred P] (Φ : (Fin k → ZMod q) → M) :
    (∑ qvec ∈ (Fintype.piFinset (fun _ : Fin k => q.divisors.erase 1)).filter P,
        ∑ x ∈ Sol q qvec, Φ x)
      = ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0 ∧ P (fun i => den q (x i))), Φ x := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun z _ => z.2) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at hz
    obtain ⟨⟨hqvec, hP⟩, hx⟩ := hz
    simp only [Sol, Finset.mem_filter, Fintype.mem_piFinset] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hden : ∀ i, den q (z.2 i) = z.1 i := by
      intro i
      have hi := hx.1 i
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    refine ⟨?_, hx.2, ?_⟩
    · intro i
      rw [hden i]
      have hi := hqvec i
      simp only [Finset.mem_erase, Nat.mem_divisors] at hi
      have hpos : 0 < z.1 i := Nat.pos_of_dvd_of_pos hi.2.1 (Nat.pos_of_ne_zero (NeZero.ne q))
      omega
    · have : (fun i => den q (z.2 i)) = z.1 := funext hden
      rw [this]
      exact hP
  · intro z₁ hz₁ z₂ hz₂ hzz
    obtain ⟨q₁, x₁⟩ := z₁
    obtain ⟨q₂, x₂⟩ := z₂
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at hz₁ hz₂
    obtain ⟨⟨-, -⟩, hx₁⟩ := hz₁
    obtain ⟨⟨-, -⟩, hx₂⟩ := hz₂
    simp only [Sol, Finset.mem_filter, Fintype.mem_piFinset] at hx₁ hx₂
    simp only [] at hzz
    subst hzz
    congr 1
    funext i
    have h1 := hx₁.1 i
    have h2 := hx₂.1 i
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [← h1, ← h2]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨⟨fun i => den q (x i), x⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨⟨?_, hx.2.2⟩, ?_⟩
    · intro i
      simp only [Finset.mem_erase, Nat.mem_divisors]
      refine ⟨by have hi := hx.1 i; omega, den_dvd q (x i), NeZero.ne q⟩
    · simp only [Sol, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨?_, hx.2.1⟩
      intro i
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
  · intro z _
    rfl

private theorem main_lambda_mul_S {q h : ℕ} [NeZero q] {k : ℕ} (qvec : Fin k → ℕ) :
    lambda_vec qvec * S_weight q h qvec = ∑ x ∈ Sol q qvec, main_w q h x := by
  unfold lambda_vec S_weight main_w nu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Sol, Finset.mem_filter, Fintype.mem_piFinset] at hx
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hi := hx.1 i
  simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [hi]

private theorem main_U3_eq {q h : ℕ} [NeZero q] :
    U3 q h = ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → ZMod q =>
        (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0), main_w q h x := by
  unfold U3
  rw [Finset.sum_congr rfl (fun qvec _ => main_lambda_mul_S qvec)]
  have h := main_sum_qvec_sol (q := q) (k := 3) (fun _ => True) (main_w q h)
  simp only [Finset.filter_true] at h
  rw [h]
  apply Finset.sum_congr _ (fun x _ => rfl)
  ext x
  simp [and_assoc]

private theorem main_den_mul_self {q : ℕ} [NeZero q] (y : ZMod q) :
    ((den q y : ℕ) : ZMod q) * y = 0 := by
  have hcast : (((den q y * y.val : ℕ)) : ZMod q) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    unfold den
    have hg : Nat.gcd y.val q ∣ q := Nat.gcd_dvd_right y.val q
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left y.val q
    use a
    show q / Nat.gcd y.val q * y.val = q * a
    nth_rewrite 2 [ha]
    calc q / Nat.gcd y.val q * (Nat.gcd y.val q * a)
        = (q / Nat.gcd y.val q * Nat.gcd y.val q) * a := by ring
      _ = q * a := by rw [Nat.div_mul_cancel hg]
  push_cast at hcast
  rwa [ZMod.natCast_val, ZMod.cast_id] at hcast

private theorem main_den_neg {q : ℕ} [NeZero q] (y : ZMod q) :
    den q (-y) = den q y := by
  apply Nat.dvd_antisymm
  · apply main_den_dvd_of_mul_eq_zero (b := -y)
    rw [mul_neg, main_den_mul_self, neg_zero]
  · apply main_den_dvd_of_mul_eq_zero (b := y)
    have h := main_den_mul_self (-y)
    rw [mul_neg, neg_eq_zero] at h
    exact h

private theorem main_norm_cw_le {k q h : ℕ} [NeZero q] (x : Fin k → ZMod q) :
    ‖main_cw q h x‖ ≤ main_w q h x := by
  unfold main_cw main_w nu
  rw [norm_prod]
  apply Finset.prod_le_prod₀
  · intro i _
    positivity
  · intro i _
    have hdenpos : 0 < den q (x i) := den_pos (NeZero.ne q) _
    have hphi : (0:ℝ) < Nat.totient (den q (x i)) := by
      exact_mod_cast Nat.totient_pos.mpr hdenpos
    have hmu : ‖(ArithmeticFunction.moebius (den q (x i)) : ℂ)‖ ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := den q (x i))
      rw [Complex.norm_intCast]
      exact_mod_cast h
    calc ‖((ArithmeticFunction.moebius (den q (x i)) : ℂ)
            / (Nat.totient (den q (x i)) : ℂ))
          * E_circle h (zmodToCircle q (x i))‖
        = (‖(ArithmeticFunction.moebius (den q (x i)) : ℂ)‖
            / (Nat.totient (den q (x i)) : ℝ))
          * ‖E_circle h (zmodToCircle q (x i))‖ := by
          rw [norm_mul, norm_div]
          congr 1
          rw [Complex.norm_natCast]
      _ ≤ (1 / (Nat.totient (den q (x i)) : ℝ))
            * F_weight h (zmodToCircle q (x i)) := by
          apply mul_le_mul _ (main_norm_E_circle_le h _) (norm_nonneg _)
          · positivity
          · exact div_le_div_of_nonneg_right hmu hphi.le

private theorem main_E_circle_neg (h : ℕ) (y : AddCircle (1 : ℝ)) :
    E_circle h (-y) = starRingEnd ℂ (E_circle h y) := by
  induction y using Quotient.inductionOn with
  | _ α =>
    have hneg : (-((α : ℝ) : AddCircle (1 : ℝ))) = ((-α : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← AddCircle.coe_neg]
    rw [hneg, main_E_circle_coe, main_E_circle_coe]
    unfold E_sum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    unfold eExp
    rw [← Complex.exp_conj]
    congr 1
    apply Complex.ext <;> simp <;> ring

/-- Denominator of the element `a/d` viewed in `ZMod q`. -/
private theorem main_den_natCast_mul {q d a : ℕ} [NeZero q] (hdvd : d ∣ q)
    (hd : 0 < d) (hcop : Nat.Coprime a d) :
    den q (((q / d * a : ℕ)) : ZMod q) = d := by
  have hqd : 0 < q / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) hd
  have hq : q = (q / d) * d := (Nat.div_mul_cancel hdvd).symm
  have hgcd : Nat.gcd ((q / d * a) % q) q = q / d := by
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    conv_rhs => rw [← Nat.mul_one (q / d)]
    nth_rewrite 2 [hq]
    rw [Nat.gcd_mul_left, hcop]
  unfold den
  rw [ZMod.val_natCast, hgcd]
  apply Nat.mul_left_cancel hqd
  rw [Nat.mul_div_cancel' (Nat.div_dvd_of_dvd hdvd), Nat.div_mul_cancel hdvd]

private theorem main_circle_natCast_mul {q d a : ℕ} [NeZero q] (hdvd : d ∣ q)
    (hd : 1 < d) (ha : a < d) :
    zmodToCircle q (((q / d * a : ℕ)) : ZMod q)
      = (((a : ℝ) / (d : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  have hqd : 0 < q / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) (by omega)
  have hlt : q / d * a < q := by
    calc q / d * a < q / d * d := (Nat.mul_lt_mul_left hqd).mpr ha
      _ = q := Nat.div_mul_cancel hdvd
  unfold zmodToCircle
  rw [ZMod.val_natCast_of_lt hlt]
  congr 1
  have hq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  rw [hq]
  push_cast
  field_simp

/-- An element `x` of `ZMod q` with `den q x = d > 1` as a reduced fraction `a / d`,
`a = x.val / (q / d)`: `1 ≤ a < d`, `a` is coprime to `d`, `x = (q / d) * a`, and
`E_circle` at `x` is `E_sum` at `a / d`. -/
private theorem main_coord_of_den {q d h : ℕ} [NeZero q] (hdvd : d ∣ q)
    (hd : 1 < d) {x : ZMod q} (hden : den q x = d) :
    1 ≤ x.val / (q / d) ∧ x.val / (q / d) < d
      ∧ Nat.Coprime (x.val / (q / d)) d
      ∧ x = (((q / d * (x.val / (q / d)) : ℕ)) : ZMod q)
      ∧ E_circle h (zmodToCircle q x)
          = E_sum h (((x.val / (q / d) : ℕ) : ℝ) / (d : ℝ)) := by
  have hqd : 0 < q / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) (by omega)
  have hdvdval : (q / d) ∣ x.val := main_dvd_val_of_den_eq hdvd (by omega) hden
  have hval : x.val = (q / d) * (x.val / (q / d)) := (Nat.mul_div_cancel' hdvdval).symm
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hden
    have : den q (0 : ZMod q) = 1 := (den_eq_one_iff_eq_zero 0).mpr rfl
    omega
  have hvalpos : 0 < x.val := by
    rcases Nat.eq_zero_or_pos x.val with h | h
    · exfalso
      apply hx0
      have : x.val = (0 : ZMod q).val := by simp [h]
      exact ZMod.val_injective q this
    · exact h
  have ha1 : 1 ≤ x.val / (q / d) := by
    rcases Nat.eq_zero_or_pos (x.val / (q / d)) with h | h
    · rw [h, mul_zero] at hval
      omega
    · exact h
  have had : x.val / (q / d) < d := by
    have hlt : (q / d) * (x.val / (q / d)) < (q / d) * d := by
      rw [← hval, Nat.div_mul_cancel hdvd]
      exact ZMod.val_lt x
    exact (Nat.mul_lt_mul_left hqd).mp hlt
  have hcop : Nat.Coprime (x.val / (q / d)) d := by
    have hgcd := main_gcd_eq hdvd (by omega) hden
    rw [hval] at hgcd
    have key : ∀ a : ℕ, Nat.gcd ((q / d) * a) q = q / d → Nat.Coprime a d := by
      intro a hg
      have hq : q = (q / d) * d := (Nat.div_mul_cancel hdvd).symm
      nth_rewrite 2 [hq] at hg
      rw [Nat.gcd_mul_left] at hg
      unfold Nat.Coprime
      exact Nat.mul_left_cancel hqd (by simpa using hg)
    exact key _ hgcd
  have hxeq : x = (((q / d * (x.val / (q / d)) : ℕ)) : ZMod q) := by
    apply ZMod.val_injective q
    have hlt : q / d * (x.val / (q / d)) < q := by
      calc q / d * (x.val / (q / d)) < q / d * d :=
            (Nat.mul_lt_mul_left hqd).mpr had
        _ = q := Nat.div_mul_cancel hdvd
    rw [ZMod.val_natCast_of_lt hlt]
    exact hval
  have hE : E_circle h (zmodToCircle q x)
      = E_sum h (((x.val / (q / d) : ℕ) : ℝ) / (d : ℝ)) := by
    conv_lhs => rw [hxeq, main_circle_natCast_mul hdvd hd had]
    rfl
  exact ⟨ha1, had, hcop, hxeq, hE⟩

private theorem main_rat_sum_den_eq_one_iff {k q : ℕ} [NeZero q]
    {qvec : Fin k → ℕ} (hqvec : ∀ i, qvec i ∣ q ∧ 1 < qvec i) (a : Fin k → ℕ) :
    (∑ i, (a i : ℚ) / (qvec i : ℚ)).den = 1
      ↔ q ∣ ∑ i, (q / qvec i) * a i := by
  have hS : (∑ i, (a i : ℚ) / (qvec i : ℚ))
      = ((∑ i, (q / qvec i) * a i : ℕ) : ℚ) / (q : ℚ) := by
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hdvd := (hqvec i).1
    have hd1 : 1 < qvec i := (hqvec i).2
    have hd : (0:ℚ) < qvec i := by exact_mod_cast (by omega : 0 < qvec i)
    have hqd0 : (((q / qvec i : ℕ)) : ℚ) ≠ 0 := by
      have hpos : 0 < q / qvec i :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) (by omega)
      exact_mod_cast hpos.ne'
    have hq : (q : ℚ) = (qvec i : ℚ) * ((q / qvec i : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    rw [hq]
    push_cast
    field_simp
  rw [hS]
  constructor
  · intro hden
    have hnum := (Rat.den_eq_one_iff _).mp hden
    -- ((N : ℚ) / q) = num, so N = q * num in ℚ
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hN : ((∑ i, (q / qvec i) * a i : ℕ) : ℚ)
        = (q : ℚ) * (((((∑ i, (q / qvec i) * a i : ℕ) : ℚ) / (q : ℚ)).num : ℤ) : ℚ) := by
      calc ((∑ i, (q / qvec i) * a i : ℕ) : ℚ)
          = (q : ℚ) * (((∑ i, (q / qvec i) * a i : ℕ) : ℚ) / (q : ℚ)) := by
            field_simp
        _ = (q : ℚ) * (((((∑ i, (q / qvec i) * a i : ℕ) : ℚ) / (q : ℚ)).num : ℤ) : ℚ) := by
            conv_lhs => rw [← hnum]
    set n := (((∑ i, (q / qvec i) * a i : ℕ) : ℚ) / (q : ℚ)).num with hn
    have hn0 : 0 ≤ n := by
      by_contra hneg
      push Not at hneg
      have h1 : ((∑ i, (q / qvec i) * a i : ℕ) : ℚ) ≥ 0 := by positivity
      have h2 : (q : ℚ) * (n : ℚ) < 0 := by
        apply mul_neg_of_pos_of_neg
        · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        · exact_mod_cast hneg
      rw [hN] at h1
      linarith
    refine ⟨n.toNat, ?_⟩
    have hN' : ((∑ i, (q / qvec i) * a i : ℕ) : ℚ) = ((q * n.toNat : ℕ) : ℚ) := by
      rw [hN]
      push_cast
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg hn0).symm
    exact_mod_cast hN'
  · rintro ⟨m, hm⟩
    rw [hm]
    push_cast
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne q : (q : ℚ) ≠ 0)]
    exact Rat.den_natCast m

/-- The numerator-tuple sum for a fixed denominator vector, as a `Sol` sum. -/
private theorem main_avec_sum_eq_sol {k q h : ℕ} [NeZero q] (qvec : Fin k → ℕ)
    (hqvec : ∀ i, qvec i ∈ q.divisors.erase 1) :
    (∑ avec ∈ (Fintype.piFinset (fun i : Fin k =>
        (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
        (fun a => (∑ i : Fin k, (a i : ℚ) / (qvec i : ℚ)).den = 1),
      ∏ i : Fin k, E_sum h ((avec i : ℝ) / (qvec i : ℝ)))
    = ∑ x ∈ Sol q qvec, ∏ i : Fin k, E_circle h (zmodToCircle q (x i)) := by
  classical
  have hqvec' : ∀ i, qvec i ∣ q ∧ 1 < qvec i := by
    intro i
    have hi := hqvec i
    simp only [Finset.mem_erase, Nat.mem_divisors] at hi
    have hpos : 0 < qvec i :=
      Nat.pos_of_dvd_of_pos hi.2.1 (Nat.pos_of_ne_zero (NeZero.ne q))
    exact ⟨hi.2.1, by omega⟩
  have ha_lt : ∀ a ∈ (Fintype.piFinset (fun i : Fin k =>
        (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
        (fun a => (∑ i : Fin k, (a i : ℚ) / (qvec i : ℚ)).den = 1),
      ∀ i, a i < qvec i := by
    intro a ha i
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at ha
    obtain ⟨ha1, -⟩ := ha
    obtain ⟨⟨-, hle⟩, hcop⟩ := ha1 i
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      rw [← h] at hcop
      rw [Nat.coprime_self] at hcop
      have := (hqvec' i).2
      omega
  refine Finset.sum_bij
    (fun a _ i => (((q / qvec i * a i : ℕ)) : ZMod q)) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at ha
    obtain ⟨ha1, hden⟩ := ha
    simp only [Sol, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · intro i
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact main_den_natCast_mul (hqvec' i).1 (by have := (hqvec' i).2; omega)
        (ha1 i).2
    · have hdvd : q ∣ ∑ i, (q / qvec i) * a i :=
        (main_rat_sum_den_eq_one_iff hqvec' a).mp hden
      rw [← Nat.cast_sum]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  · intro a ha b hb hab
    funext i
    have hi := congrFun hab i
    have hlt_a : q / qvec i * a i < q := by
      calc q / qvec i * a i < q / qvec i * qvec i :=
            (Nat.mul_lt_mul_left (Nat.div_pos
              (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (hqvec' i).1)
              (by have := (hqvec' i).2; omega))).mpr (ha_lt a ha i)
        _ = q := Nat.div_mul_cancel (hqvec' i).1
    have hlt_b : q / qvec i * b i < q := by
      calc q / qvec i * b i < q / qvec i * qvec i :=
            (Nat.mul_lt_mul_left (Nat.div_pos
              (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (hqvec' i).1)
              (by have := (hqvec' i).2; omega))).mpr (ha_lt b hb i)
        _ = q := Nat.div_mul_cancel (hqvec' i).1
    have hval := congrArg ZMod.val hi
    rw [ZMod.val_natCast_of_lt hlt_a, ZMod.val_natCast_of_lt hlt_b] at hval
    exact Nat.mul_left_cancel (Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (hqvec' i).1)
      (by have := (hqvec' i).2; omega)) hval
  · intro x hx
    simp only [Sol, Finset.mem_filter, Fintype.mem_piFinset] at hx
    obtain ⟨hx1, hxsum⟩ := hx
    have hden : ∀ i, den q (x i) = qvec i := by
      intro i
      have hi := hx1 i
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    refine ⟨fun i => (x i).val / (q / qvec i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      constructor
      · intro i
        have hc := main_coord_of_den (h := h) (hqvec' i).1 (hqvec' i).2 (hden i)
        exact ⟨⟨hc.1, hc.2.1.le⟩, hc.2.2.1⟩
      · apply (main_rat_sum_den_eq_one_iff hqvec' _).mpr
        have hsumcast : ((∑ i, (q / qvec i) * ((x i).val / (q / qvec i)) : ℕ) : ZMod q)
            = 0 := by
          rw [Nat.cast_sum]
          rw [← hxsum]
          apply Finset.sum_congr rfl
          intro i _
          have hc := main_coord_of_den (h := h) (hqvec' i).1 (hqvec' i).2 (hden i)
          exact hc.2.2.2.1.symm
        exact (ZMod.natCast_eq_zero_iff _ _).mp hsumcast
    · funext i
      have hc := main_coord_of_den (h := h) (hqvec' i).1 (hqvec' i).2 (hden i)
      exact hc.2.2.2.1.symm
  · intro a ha
    apply Finset.prod_congr rfl
    intro i _
    rw [main_circle_natCast_mul (hqvec' i).1 (hqvec' i).2 (ha_lt a ha i)]
    exact (main_E_circle_coe h _).symm

/-- Bridge: `V_moment_C` as a sum over solution tuples. -/
private theorem main_V_eq {k q h : ℕ} [NeZero q] :
    V_moment_C k q h
      = ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0), main_cw q h x := by
  classical
  unfold V_moment_C
  have hterm : ∀ qvec : Fin k → ℕ, (∀ i, qvec i ∈ q.divisors.erase 1) →
      (∏ i : Fin k, ((ArithmeticFunction.moebius (qvec i) : ℂ)
          / (Nat.totient (qvec i) : ℂ)))
        * ∑ avec ∈ (Fintype.piFinset (fun i : Fin k =>
            (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
            (fun a => (∑ i : Fin k, (a i : ℚ) / (qvec i : ℚ)).den = 1),
          ∏ i : Fin k, E_sum h ((avec i : ℝ) / (qvec i : ℝ))
      = ∑ x ∈ Sol q qvec, main_cw q h x := by
    intro qvec hqvec
    rw [main_avec_sum_eq_sol qvec hqvec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Sol, Finset.mem_filter, Fintype.mem_piFinset] at hx
    unfold main_cw
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi := hx.1 i
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi]
  rw [Finset.sum_congr rfl (fun qvec hqvec => hterm qvec (by
    simpa [Fintype.mem_piFinset] using hqvec))]
  have hsum := main_sum_qvec_sol (q := q) (k := k) (fun _ => True) (main_cw q h)
  simp only [Finset.filter_true] at hsum
  rw [hsum]
  apply Finset.sum_congr _ (fun x _ => rfl)
  ext x
  simp [and_assoc]

/-- `v(d) = φ(d)⁻² ∑_{x ∈ ℱ(d)} ‖E(x)‖²`. -/
private noncomputable def main_v (q h d : ℕ) [NeZero q] : ℝ :=
  ((Nat.totient d : ℝ))⁻¹ ^ 2
    * ∑ x ∈ Fset q d, ‖E_circle h (zmodToCircle q x)‖ ^ 2

private theorem main_v_nonneg {q h d : ℕ} [NeZero q] : 0 ≤ main_v q h d := by
  unfold main_v
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro x _
  positivity

/-- `V_2` as the sum of `v(d)` over `d ∣ q`, `d > 1` (for squarefree `q`). -/
private theorem main_V2_eq {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) :
    V_moment_C 2 q h
      = ((∑ d ∈ q.divisors.erase 1, main_v q h d : ℝ) : ℂ) := by
  classical
  rw [main_V_eq]
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin 2 → ZMod q =>
        (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0), main_cw q h x)
      = ∑ z ∈ (q.divisors.erase 1).sigma (fun d => Fset q d),
          ((((Nat.totient z.1 : ℝ))⁻¹ ^ 2
            * ‖E_circle h (zmodToCircle q z.2)‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_bij (fun x _ => ⟨den q (x 0), x 0⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_sigma, Finset.mem_erase, Nat.mem_divisors]
      refine ⟨⟨by have := hx.1 0; omega, den_dvd q (x 0), NeZero.ne q⟩, ?_⟩
      simp [Fset]
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hx0 : x 0 = y 0 := by
        have := congrArg Sigma.snd hxy
        simpa using this
      have hx1 : x 1 = -x 0 := by
        have hsum : x 0 + x 1 = 0 := by
          have := hx.2
          rwa [Fin.sum_univ_two] at this
        exact eq_neg_of_add_eq_zero_right hsum
      have hy1 : y 1 = -y 0 := by
        have hsum : y 0 + y 1 = 0 := by
          have := hy.2
          rwa [Fin.sum_univ_two] at this
        exact eq_neg_of_add_eq_zero_right hsum
      funext i
      fin_cases i
      · exact hx0
      · show x 1 = y 1
        rw [hx1, hy1, hx0]
    · intro z hz
      simp only [Finset.mem_sigma, Finset.mem_erase, Nat.mem_divisors] at hz
      obtain ⟨⟨hz1, hzdvd, -⟩, hzF⟩ := hz
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hzF
      have hd1 : 1 < z.1 := by
        have hpos : 0 < z.1 := Nat.pos_of_dvd_of_pos hzdvd (by omega)
        omega
      refine ⟨fun i => if i = 0 then z.2 else -z.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro i
          fin_cases i
          · show 1 < den q z.2
            rw [hzF]
            exact hd1
          · show 1 < den q (-z.2)
            rw [main_den_neg, hzF]
            exact hd1
        · rw [Fin.sum_univ_two]
          simp
      · apply Sigma.ext
        · show den q z.2 = z.1
          exact hzF
        · simp
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx1 : x 1 = -x 0 := by
        have hsum : x 0 + x 1 = 0 := by
          have := hx.2
          rwa [Fin.sum_univ_two] at this
        exact eq_neg_of_add_eq_zero_right hsum
      have hden1 : den q (x 1) = den q (x 0) := by
        rw [hx1, main_den_neg]
      have hdsf : Squarefree (den q (x 0)) :=
        hsf.squarefree_of_dvd (den_dvd q (x 0))
      have hmu : (ArithmeticFunction.moebius (den q (x 0)) : ℂ) ^ 2 = 1 := by
        have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hdsf
        exact_mod_cast h
      unfold main_cw
      rw [Fin.prod_univ_two, hden1]
      have hE1 : E_circle h (zmodToCircle q (x 1))
          = starRingEnd ℂ (E_circle h (zmodToCircle q (x 0))) := by
        rw [hx1, zmodToCircle_neg, main_E_circle_neg]
      rw [hE1]
      have hphi : ((Nat.totient (den q (x 0)) : ℂ)) ≠ 0 := by
        have hpos : 0 < Nat.totient (den q (x 0)) :=
          Nat.totient_pos.mpr (den_pos (NeZero.ne q) _)
        exact_mod_cast hpos.ne'
      have hnorm : E_circle h (zmodToCircle q (x 0))
          * starRingEnd ℂ (E_circle h (zmodToCircle q (x 0)))
          = ((‖E_circle h (zmodToCircle q (x 0))‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj]
        push_cast
        simp [Complex.normSq_eq_norm_sq]
      calc ((ArithmeticFunction.moebius (den q (x 0)) : ℂ)
              / (Nat.totient (den q (x 0)) : ℂ))
            * E_circle h (zmodToCircle q (x 0))
            * (((ArithmeticFunction.moebius (den q (x 0)) : ℂ)
              / (Nat.totient (den q (x 0)) : ℂ))
            * starRingEnd ℂ (E_circle h (zmodToCircle q (x 0))))
          = ((ArithmeticFunction.moebius (den q (x 0)) : ℂ) ^ 2
              / (Nat.totient (den q (x 0)) : ℂ) ^ 2)
            * (E_circle h (zmodToCircle q (x 0))
              * starRingEnd ℂ (E_circle h (zmodToCircle q (x 0)))) := by
            field_simp
        _ = (((Nat.totient (den q (x 0)) : ℝ))⁻¹ ^ 2
              * ‖E_circle h (zmodToCircle q (x 0))‖ ^ 2 : ℝ) := by
            rw [hmu, hnorm]
            push_cast
            field_simp
  rw [hsum, Finset.sum_sigma]
  push_cast
  apply Finset.sum_congr rfl
  intro d _
  unfold main_v
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  push_cast
  ring

private theorem main_abs_V3_le_U3 {q h : ℕ} [NeZero q] :
    |V_moment 3 q h| ≤ U3 q h := by
  unfold V_moment
  calc |(V_moment_C 3 q h).re| ≤ ‖V_moment_C 3 q h‖ :=
        Complex.abs_re_le_norm _
    _ = ‖∑ x ∈ Finset.univ.filter (fun x : Fin 3 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0), main_cw q h x‖ := by
        rw [main_V_eq]
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0), ‖main_cw q h x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0), main_w q h x :=
        Finset.sum_le_sum (fun x _ => main_norm_cw_le x)
    _ = U3 q h := main_U3_eq.symm

private theorem main_V2_nonneg_and_le {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (hh : 2 ≤ h) :
    0 ≤ V_moment 2 q h ∧ V_moment 2 q h ≤ 6 * h * (P q) ^ 2 := by
  have hV : V_moment 2 q h = ∑ d ∈ q.divisors.erase 1, main_v q h d := by
    unfold V_moment
    rw [main_V2_eq hq1 hsf]
    simp
  refine ⟨?_, ?_⟩
  · rw [hV]
    exact Finset.sum_nonneg (fun d _ => main_v_nonneg)
  · have hterm : ∀ d ∈ q.divisors.erase 1,
        main_v q h d ≤ 6 * (h : ℝ) * ((d : ℝ) / (Nat.totient d : ℝ) ^ 2) := by
      intro d hd
      simp only [Finset.mem_erase, Nat.mem_divisors] at hd
      obtain ⟨hd1, hdvd, -⟩ := hd
      have hdpos : 0 < d :=
        Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne q))
      have hd2 : 2 ≤ d := by omega
      have hsumE : ∑ x ∈ Fset q d, ‖E_circle h (zmodToCircle q x)‖ ^ 2
          ≤ 6 * (d : ℝ) * (h : ℝ) := by
        calc ∑ x ∈ Fset q d, ‖E_circle h (zmodToCircle q x)‖ ^ 2
            ≤ ∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2 :=
              Finset.sum_le_sum (fun x _ =>
                pow_le_pow_left₀ (norm_nonneg _) (main_norm_E_circle_le h _) 2)
          _ ≤ 6 * (d : ℝ) * (min d h : ℝ) :=
              main_sum_Fset_sq_le hh hdvd hd2
          _ ≤ 6 * (d : ℝ) * (h : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact_mod_cast min_le_right d h
      have hφ : (Nat.totient d : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr hdpos).ne'
      unfold main_v
      calc ((Nat.totient d : ℝ))⁻¹ ^ 2
            * ∑ x ∈ Fset q d, ‖E_circle h (zmodToCircle q x)‖ ^ 2
          ≤ ((Nat.totient d : ℝ))⁻¹ ^ 2 * (6 * (d : ℝ) * (h : ℝ)) :=
            mul_le_mul_of_nonneg_left hsumE (by positivity)
        _ = 6 * (h : ℝ) * ((d : ℝ) / (Nat.totient d : ℝ) ^ 2) := by
            field_simp
    calc V_moment 2 q h
        = ∑ d ∈ q.divisors.erase 1, main_v q h d := hV
      _ ≤ ∑ d ∈ q.divisors.erase 1,
            6 * (h : ℝ) * ((d : ℝ) / (Nat.totient d : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = 6 * (h : ℝ) * ∑ d ∈ q.divisors.erase 1,
            (d : ℝ) / (Nat.totient d : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 6 * (h : ℝ) * ∑ d ∈ q.divisors,
            (d : ℝ) / (Nat.totient d : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.erase_subset 1 q.divisors
          · intro d _ _
            positivity
      _ ≤ 6 * (h : ℝ) * (P q) ^ 2 :=
          mul_le_mul_of_nonneg_left (euler_ii_b hsf) (by positivity)
      _ = 6 * h * (P q) ^ 2 := by push_cast; ring


/-! ## Assembly algebra helpers -/

private theorem main_P2L2_le {P L : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) :
    P ^ 2 * L ^ 2 ≤ P ^ 3 + L ^ 6 := by
  by_cases h : L ^ 2 ≤ P
  · have h1 : P ^ 2 * L ^ 2 ≤ P ^ 2 * P :=
      mul_le_mul_of_nonneg_left h (by positivity)
    have h2 : (0:ℝ) ≤ L ^ 6 := by positivity
    nlinarith
  · push_neg at h
    have h1 : P ^ 2 * L ^ 2 ≤ (L ^ 2) ^ 2 * L ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ hP h.le 2
    have h2 : (0:ℝ) ≤ P ^ 3 := by positivity
    nlinarith [h1]

private theorem main_PL48_le {P L : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) :
    P * L ^ 48 ≤ P ^ 3 + L ^ 72 := by
  by_cases h : L ^ 24 ≤ P
  · have h1 : L ^ 48 ≤ P ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ L ^ 24) h 2
      nlinarith [this]
    have h2 : P * L ^ 48 ≤ P * P ^ 2 :=
      mul_le_mul_of_nonneg_left h1 hP
    have h3 : (0:ℝ) ≤ L ^ 72 := by positivity
    nlinarith
  · push_neg at h
    have h1 : P * L ^ 48 ≤ L ^ 24 * L ^ 48 :=
      mul_le_mul_of_nonneg_right h.le (by positivity)
    have h2 : (0:ℝ) ≤ P ^ 3 := by positivity
    have heq : L ^ 24 * L ^ 48 = L ^ 72 := by ring
    nlinarith [h1, heq.le]


private theorem main_log_pow_le_rpow (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
      (1 + Real.log h) ^ n ≤ C * (h : ℝ) ^ ε := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨1, one_pos, fun h hh => ?_⟩
    simp only [pow_zero]
    have h1 : (1:ℝ) ≤ (h:ℝ) ^ ε := by
      apply Real.one_le_rpow _ hε.le
      exact_mod_cast (by omega : 1 ≤ h)
    linarith
  · set δ : ℝ := ε / (2 * n) with hδdef
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    have hδ : 0 < δ := by positivity
    refine ⟨(1 + 1 / δ) ^ n, by positivity, fun h hh => ?_⟩
    have hhR : (2:ℝ) ≤ h := by exact_mod_cast hh
    have hlog_nonneg : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
    have hδlog : δ * Real.log h ≤ (h:ℝ) ^ δ := by
      have h1 : Real.log ((h:ℝ) ^ δ) ≤ (h:ℝ) ^ δ - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow (by linarith)] at h1
      linarith
    have hlog_le : Real.log h ≤ (1 / δ) * (h:ℝ) ^ δ := by
      have h2 : (1 / δ) * (δ * Real.log h) ≤ (1 / δ) * (h:ℝ) ^ δ :=
        mul_le_mul_of_nonneg_left hδlog (by positivity)
      rw [one_div, inv_mul_cancel_left₀ hδ.ne'] at h2
      simpa [one_div] using h2
    have hone_le : (1:ℝ) ≤ (h:ℝ) ^ δ :=
      Real.one_le_rpow (by linarith) hδ.le
    have hbase : 1 + Real.log h ≤ (1 + 1 / δ) * (h:ℝ) ^ δ := by
      have : (1 + 1 / δ) * (h:ℝ) ^ δ = (h:ℝ) ^ δ + (1 / δ) * (h:ℝ) ^ δ := by ring
      rw [this]
      linarith
    have hpow : (1 + Real.log h) ^ n ≤ ((1 + 1 / δ) * (h:ℝ) ^ δ) ^ n :=
      pow_le_pow_left₀ (by linarith) hbase n
    have hδn : δ * (n : ℝ) = ε / 2 := by
      rw [hδdef]; field_simp
    have hpow_eq : ((h:ℝ) ^ δ) ^ n = (h:ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_natCast ((h:ℝ) ^ δ) n, ← Real.rpow_mul (by linarith), hδn]
    have hmono : (h:ℝ) ^ (ε / 2) ≤ (h:ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc (1 + Real.log h) ^ n ≤ ((1 + 1 / δ) * (h:ℝ) ^ δ) ^ n := hpow
      _ = (1 + 1 / δ) ^ n * (h:ℝ) ^ (ε / 2) := by rw [mul_pow, hpow_eq]
      _ ≤ (1 + 1 / δ) ^ n * (h:ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hmono (by positivity)



/-! ## Truncation / primorial basics and Mertens bound -/
section Estimates
open Finset


/-! ### `truncMod` and `primorial`: basic facts -/

private theorem main_squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq))
    (fun p hp ↦ (hs p hp).prime.squarefree)

private theorem main_truncMod_squarefree (q h : ℕ) : Squarefree (truncMod q h) := by
  unfold truncMod
  apply main_squarefree_prod_primes
  intro p hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private theorem main_truncMod_dvd (q h : ℕ) : truncMod q h ∣ q := by
  unfold truncMod
  exact prod_subset_dvd (Finset.filter_subset _ _)

private theorem main_primeFactors_truncMod (q h : ℕ) :
    (truncMod q h).primeFactors = q.primeFactors.filter (fun p => p ≤ h ^ 5) := by
  unfold truncMod
  exact primeFactors_prod_subset (Finset.filter_subset _ _)

private theorem main_one_le_truncMod (q h : ℕ) : 1 ≤ truncMod q h := by
  unfold truncMod
  apply Finset.one_le_prod
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le

private theorem main_truncMod_eq_one_or_gt (q h : ℕ) :
    truncMod q h = 1 ∨ 1 < truncMod q h := by
  have h1 := main_one_le_truncMod q h
  omega

private theorem main_primorial_squarefree (X : ℕ) : Squarefree (primorial X) := by
  unfold primorial
  apply main_squarefree_prod_primes
  intro p hp
  exact (Finset.mem_filter.mp hp).2

private theorem main_primeFactors_primorial (X : ℕ) :
    (primorial X).primeFactors = (Finset.Icc 1 X).filter Nat.Prime := by
  unfold primorial
  apply Nat.primeFactors_prod
  intro p hp
  exact (Finset.mem_filter.mp hp).2

private theorem main_one_lt_primorial {h : ℕ} (hh : 2 ≤ h) : 1 < primorial (h ^ 5) := by
  have h25 : 2 ≤ h ^ 5 := by
    calc (2 : ℕ) ≤ h := hh
      _ ≤ h ^ 5 := Nat.le_self_pow (by norm_num) h
  have hmem : 2 ∈ (Finset.Icc 1 (h ^ 5)).filter Nat.Prime := by
    simp [Finset.mem_Icc, h25, Nat.prime_two]
  have hdvd : 2 ∣ primorial (h ^ 5) := by
    unfold primorial
    exact Finset.dvd_prod_of_mem _ hmem
  have hpos : 0 < primorial (h ^ 5) := by
    unfold primorial
    apply Finset.prod_pos
    intro p hp
    exact (Finset.mem_filter.mp hp).2.pos
  have := Nat.le_of_dvd hpos hdvd
  omega

/-! ### Small `rpow` helpers -/

private theorem main_rpow_one_add {x : ℝ} (hx : 0 < x) (ε : ℝ) :
    x ^ (1 + ε) = x * x ^ ε := by
  rw [Real.rpow_add hx, Real.rpow_one]

private theorem main_rpow_le_rpow_of_exponent_le {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

private theorem main_one_le_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 ≤ ε) : 1 ≤ x ^ ε :=
  Real.one_le_rpow hx hε

private theorem main_one_le_nat_rpow {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 ≤ ε) :
    1 ≤ (h : ℝ) ^ ε :=
  main_one_le_rpow (by exact_mod_cast hh) hε


/-! ### Mertens-type bound.

No Mertens theorem is taken from Mathlib. The upper-bound halves are proved here: the first
theorem from Chebyshev's bound for `ψ`, the second from the first by partial summation. -/

/-- Telescoping over `Icc 2 (x-1)`. -/
private theorem main_sum_Icc_sub_telescope (f : ℕ → ℝ) {x : ℕ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 2 (x - 1), (f (n + 1) - f n) = f x - f 2 := by
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    have hx1 : x + 1 - 1 = x := by omega
    rw [hx1]
    have hsplit : ∑ n ∈ Finset.Icc 2 x, (f (n + 1) - f n)
        = (∑ n ∈ Finset.Icc 2 (x - 1), (f (n + 1) - f n)) + (f (x + 1) - f x) := by
      have h := Finset.sum_Icc_succ_top (a := 2) (b := x - 1)
        (f := fun n => f (n + 1) - f n) (by omega)
      rwa [show x - 1 + 1 = x by omega] at h
    rw [hsplit, ih]
    ring

/-- Mertens first theorem, upper-bound half, for the von Mangoldt function:
`∑_{d ≤ n} Λ(d)/d ≤ log n + (log 4 + 4)`.  Via
`∑_{k ≤ n} log k = ∑_{d ≤ n} Λ(d) ⌊n/d⌋` and Chebyshev's `ψ(n) ≤ (log 4 + 4) n`
(`Chebyshev.psi_le_const_mul_self`). -/
private theorem main_sum_vonMangoldt_div_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / d
      ≤ Real.log n + (Real.log 4 + 4) := by
  -- The log-factorial identity.
  have hident : ∑ k ∈ Finset.Icc 1 n, Real.log k
      = ∑ d ∈ Finset.Icc 1 n, (n / d : ℕ) * ArithmeticFunction.vonMangoldt d := by
    have step1 : ∑ k ∈ Finset.Icc 1 n, Real.log k
        = ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d := by
      apply Finset.sum_congr rfl
      intro k _
      rw [ArithmeticFunction.vonMangoldt_sum]
    rw [step1]
    rw [Finset.sum_comm' (s := Finset.Icc 1 n) (t := fun k => k.divisors)
      (t' := Finset.Icc 1 n) (s' := fun d => (Finset.Icc 1 n).filter (fun k => d ∣ k))
      (f := fun _ d => ArithmeticFunction.vonMangoldt d) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_const]
      -- card of multiples of d in Icc 1 n equals n / d
      have hset : (Finset.Icc 1 n).filter (fun k => d ∣ k)
          = (Finset.Ioc 0 n).filter (fun k => d ∣ k) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [hset, Nat.Ioc_filter_dvd_card_eq_div]
      simp [nsmul_eq_mul]
    · intro k d
      simp only [Finset.mem_Icc, Nat.mem_divisors, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hk1, hkn⟩, hdvd, hk0⟩
        have hd0 : d ≠ 0 := fun hd => by
          subst hd; simp at hdvd; omega
        have hdle : d ≤ k := Nat.le_of_dvd (by omega) hdvd
        exact ⟨⟨⟨hk1, hkn⟩, hdvd⟩, by omega, by omega⟩
      · rintro ⟨⟨⟨hk1, hkn⟩, hdvd⟩, -, -⟩
        exact ⟨⟨hk1, hkn⟩, hdvd, by omega⟩
  -- Bounds for the two pieces.
  have hlogsum : ∑ k ∈ Finset.Icc 1 n, Real.log k ≤ n * Real.log n := by
    calc ∑ k ∈ Finset.Icc 1 n, Real.log k
        ≤ ∑ _k ∈ Finset.Icc 1 n, Real.log n := by
          apply Finset.sum_le_sum
          intro k hk
          apply Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hk).1)
          exact_mod_cast (Finset.mem_Icc.mp hk).2
      _ = n * Real.log n := by
          rw [Finset.sum_const, Nat.card_Icc]
          simp [nsmul_eq_mul]
  have hpsi : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d
      ≤ (Real.log 4 + 4) * n := by
    have h := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) (by positivity)
    unfold Chebyshev.psi at h
    rw [Nat.floor_natCast] at h
    have hset : Finset.Ioc 0 n = Finset.Icc 1 n := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rwa [hset] at h
  -- Multiply through by n.
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have key : (n : ℝ) * (∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / d)
      ≤ (n : ℝ) * (Real.log n + (Real.log 4 + 4)) := by
    rw [Finset.mul_sum]
    calc ∑ d ∈ Finset.Icc 1 n, (n : ℝ) * (ArithmeticFunction.vonMangoldt d / d)
        ≤ ∑ d ∈ Finset.Icc 1 n,
            ((n / d : ℕ) * ArithmeticFunction.vonMangoldt d
              + ArithmeticFunction.vonMangoldt d) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
          have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt d :=
            ArithmeticFunction.vonMangoldt_nonneg
          have hdiv : (n : ℝ) / d ≤ (n / d : ℕ) + 1 := by
            rw [div_le_iff₀ hdpos]
            have h1 : n ≤ d * (n / d) + d := by
              have hdm := Nat.mod_add_div n d
              have hmod : n % d ≤ d := Nat.le_of_lt (Nat.mod_lt n (by omega))
              omega
            have h2 : (n : ℝ) ≤ d * ((n / d : ℕ) + 1) := by
              have := h1
              have hcast : ((d * (n / d) + d : ℕ) : ℝ) ≤ (d : ℝ) * ((n / d : ℕ) + 1) := by
                push_cast
                ring_nf
                exact le_refl _
              exact le_trans (by exact_mod_cast this) hcast
            calc (n : ℝ) ≤ (d : ℝ) * ((n / d : ℕ) + 1) := h2
              _ = ((n / d : ℕ) + 1) * d := by ring
          have heq : (n : ℝ) * (ArithmeticFunction.vonMangoldt d / d)
              = ArithmeticFunction.vonMangoldt d * ((n : ℝ) / d) := by ring
          rw [heq]
          calc ArithmeticFunction.vonMangoldt d * ((n : ℝ) / d)
              ≤ ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) + 1) :=
                mul_le_mul_of_nonneg_left hdiv hΛ
            _ = (n / d : ℕ) * ArithmeticFunction.vonMangoldt d
                + ArithmeticFunction.vonMangoldt d := by ring
      _ = (∑ d ∈ Finset.Icc 1 n, (n / d : ℕ) * ArithmeticFunction.vonMangoldt d)
            + ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d :=
          Finset.sum_add_distrib
      _ ≤ n * Real.log n + (Real.log 4 + 4) * n := by
          rw [← hident]
          exact add_le_add hlogsum hpsi
      _ = (n : ℝ) * (Real.log n + (Real.log 4 + 4)) := by ring
  exact le_of_mul_le_mul_left key hnpos

/-- Mertens first theorem, upper-bound half, prime form:
`∑_{p ≤ n} (log p)/p ≤ log n + (log 4 + 4)`. -/
private theorem main_sum_log_prime_div_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p
      ≤ Real.log n + (Real.log 4 + 4) := by
  refine le_trans ?_ (main_sum_vonMangoldt_div_le hn)
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro d _
  by_cases hd : d.Prime
  · simp [hd, ArithmeticFunction.vonMangoldt_apply_prime hd]
  · simp only [hd, ↓reduceIte]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

/-- Discrete partial (Abel) summation over `Icc 2 x`. -/
private theorem main_abel_Icc (a b : ℕ → ℝ) {x : ℕ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 2 x, a n * b n
      = (∑ n ∈ Finset.Icc 2 x, a n) * b x
        + ∑ n ∈ Finset.Icc 2 (x - 1), (∑ m ∈ Finset.Icc 2 n, a m) * (b n - b (n + 1)) := by
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    have hsplit_ab : ∑ n ∈ Finset.Icc 2 (x + 1), a n * b n
        = (∑ n ∈ Finset.Icc 2 x, a n * b n) + a (x + 1) * b (x + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hsplit_a : ∑ n ∈ Finset.Icc 2 (x + 1), a n
        = (∑ n ∈ Finset.Icc 2 x, a n) + a (x + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hsplit_diff : ∑ n ∈ Finset.Icc 2 (x + 1 - 1),
          (∑ m ∈ Finset.Icc 2 n, a m) * (b n - b (n + 1))
        = (∑ n ∈ Finset.Icc 2 (x - 1), (∑ m ∈ Finset.Icc 2 n, a m) * (b n - b (n + 1)))
          + (∑ m ∈ Finset.Icc 2 x, a m) * (b x - b (x + 1)) := by
      have h := Finset.sum_Icc_succ_top (a := 2) (b := x - 1)
        (f := fun n => (∑ m ∈ Finset.Icc 2 n, a m) * (b n - b (n + 1))) (by omega)
      rw [show x - 1 + 1 = x by omega] at h
      rw [show x + 1 - 1 = x by omega]
      exact h
    rw [hsplit_ab, hsplit_a, hsplit_diff, ih]
    ring

/-- The Mertens weight `a n = (log n)/n` for primes, `0` otherwise. -/
private noncomputable def main_a (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

private theorem main_sum_main_a_eq {m : ℕ} (_hm : 2 ≤ m) :
    ∑ n ∈ Finset.Icc 2 m, main_a n
      = ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, Real.log p / p := by
  rw [Finset.sum_filter]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n hn hn2
    simp only [Finset.mem_Icc] at hn hn2
    have hn1 : n = 1 := by omega
    subst hn1
    simp [main_a]

/-- Mertens' second theorem, upper-bound half (with explicit constant):
`∑_{p ≤ x} 1/p ≤ log log x + C₁` for `x ≥ 2`, where
`C₁ = 1 - log log 2 + 2 (log 4 + 4) / log 2`. -/
private theorem main_sum_prime_recip_le {x : ℕ} (hx : 2 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, 1 / (p : ℝ)
      ≤ Real.log (Real.log x)
        + (1 - Real.log (Real.log 2) + 2 * (Real.log 4 + 4) / Real.log 2) := by
  set C0 : ℝ := Real.log 4 + 4 with hC0def
  have hC0 : 0 < C0 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 < Real.log x := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < x)
  -- Bound on partial sums of `main_a`.
  have hA : ∀ m : ℕ, 2 ≤ m → ∑ n ∈ Finset.Icc 2 m, main_a n ≤ Real.log m + C0 := by
    intro m hm
    rw [main_sum_main_a_eq hm]
    exact main_sum_log_prime_div_le (by omega)
  -- Rewrite the target sum in Abel form.
  have htarget : ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, 1 / (p : ℝ)
      = ∑ n ∈ Finset.Icc 2 x, main_a n * (1 / Real.log n) := by
    rw [Finset.sum_filter]
    symm
    have hterm : ∑ n ∈ Finset.Icc 2 x, main_a n * (1 / Real.log n)
        = ∑ n ∈ Finset.Icc 2 x, (if n.Prime then 1 / (n : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      by_cases hnp : n.Prime
      · have hlogn : Real.log n ≠ 0 := by
          apply ne_of_gt
          apply Real.log_pos
          exact_mod_cast (by omega : 1 < n)
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        simp only [main_a, hnp, ↓reduceIte]
        field_simp
      · simp [main_a, hnp]
    rw [hterm]
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro n hn hn2
      simp only [Finset.mem_Icc] at hn hn2
      have hn1 : n = 1 := by omega
      subst hn1
      simp [Nat.not_prime_one]
  rw [htarget, main_abel_Icc main_a (fun n => 1 / Real.log n) hx]
  -- First term.
  have hfirst : (∑ n ∈ Finset.Icc 2 x, main_a n) * (1 / Real.log x)
      ≤ 1 + C0 / Real.log 2 := by
    calc (∑ n ∈ Finset.Icc 2 x, main_a n) * (1 / Real.log x)
        ≤ (Real.log x + C0) * (1 / Real.log x) :=
          mul_le_mul_of_nonneg_right (hA x hx) (by positivity)
      _ = 1 + C0 / Real.log x := by field_simp
      _ ≤ 1 + C0 / Real.log 2 := by
          have hle : Real.log 2 ≤ Real.log x := by
            apply Real.log_le_log (by norm_num)
            exact_mod_cast hx
          have := div_le_div_of_nonneg_left hC0.le hlog2 hle
          linarith
  -- Difference sum.
  have hdiff : ∑ n ∈ Finset.Icc 2 (x - 1),
        (∑ m ∈ Finset.Icc 2 n, main_a m) * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ))
      ≤ (Real.log (Real.log x) - Real.log (Real.log 2)) + C0 / Real.log 2 := by
    have hterm : ∀ n ∈ Finset.Icc 2 (x - 1),
        (∑ m ∈ Finset.Icc 2 n, main_a m) * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ))
          ≤ (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log n))
            + C0 * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hlogn : 0 < Real.log n := by
        apply Real.log_pos
        exact_mod_cast (by omega : 1 < n)
      have hlogn1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) := by
        apply Real.log_pos
        push_cast
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      have hle_log : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
        apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
        push_cast
        linarith
      have hdiff_nn : 0 ≤ 1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
        have := one_div_le_one_div_of_le hlogn hle_log
        linarith
      have hkey : Real.log n * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ))
          ≤ Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log n) := by
        have heq : Real.log n * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ))
            = 1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ) := by
          field_simp
        rw [heq]
        have h := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < Real.log n / Real.log ((n + 1 : ℕ) : ℝ) from div_pos hlogn hlogn1)
        rw [Real.log_div hlogn.ne' hlogn1.ne'] at h
        linarith
      calc (∑ m ∈ Finset.Icc 2 n, main_a m) * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ))
          ≤ (Real.log n + C0) * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (hA n hn2) hdiff_nn
        _ = Real.log n * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ))
            + C0 * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log n))
            + C0 * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by linarith [hkey]
    calc ∑ n ∈ Finset.Icc 2 (x - 1),
          (∑ m ∈ Finset.Icc 2 n, main_a m) * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        ≤ ∑ n ∈ Finset.Icc 2 (x - 1),
            ((Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log n))
              + C0 * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (∑ n ∈ Finset.Icc 2 (x - 1),
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log n)))
            + ∑ n ∈ Finset.Icc 2 (x - 1),
              C0 * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_add_distrib
      _ ≤ (Real.log (Real.log x) - Real.log (Real.log 2)) + C0 / Real.log 2 := by
          have htele1 := main_sum_Icc_sub_telescope
            (fun n => Real.log (Real.log n)) hx
          have htele2 : ∑ n ∈ Finset.Icc 2 (x - 1),
                C0 * (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ))
              = C0 * (1 / Real.log 2 - 1 / Real.log x) := by
            have h := main_sum_Icc_sub_telescope (fun n => -1 / Real.log n) hx
            rw [← Finset.mul_sum]
            congr 1
            calc ∑ n ∈ Finset.Icc 2 (x - 1),
                    (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ))
                = ∑ n ∈ Finset.Icc 2 (x - 1),
                    (-1 / Real.log ((n + 1 : ℕ) : ℝ) - -1 / Real.log n) := by
                  apply Finset.sum_congr rfl
                  intro n _
                  ring
              _ = -1 / Real.log x - -1 / Real.log ((2 : ℕ) : ℝ) := h
              _ = 1 / Real.log 2 - 1 / Real.log x := by
                  push_cast
                  ring
          simp only [Nat.cast_ofNat] at htele1
          rw [htele1, htele2]
          have hpos : 0 ≤ C0 * (1 / Real.log x) := by positivity
          have heq : C0 * (1 / Real.log 2 - 1 / Real.log x)
              = C0 / Real.log 2 - C0 * (1 / Real.log x) := by ring
          linarith [hpos]
  have htwo : 2 * C0 / Real.log 2 = C0 / Real.log 2 + C0 / Real.log 2 := by ring
  linarith [hfirst, hdiff, htwo]

/-- The product of `p / (p - 1)` over a set of primes `≤ x` is `O(log x)`, with explicit constant. -/
private theorem main_prod_prime_ratio_le {S : Finset ℕ} {x : ℕ} (hx : 2 ≤ x)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ x) :
    ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)
      ≤ Real.exp (1 - Real.log (Real.log 2) + 2 * (Real.log 4 + 4) / Real.log 2 + 1)
        * Real.log x := by
  have hlogx : 0 < Real.log x := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < x)
  have hprodpos : 0 < ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.two_le
    exact div_pos (by linarith) (by linarith)
  -- Sum of reciprocals over S.
  have hsum1 : ∑ p ∈ S, 1 / (p : ℝ)
      ≤ Real.log (Real.log x)
        + (1 - Real.log (Real.log 2) + 2 * (Real.log 4 + 4) / Real.log 2) := by
    refine le_trans ?_ (main_sum_prime_recip_le hx)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨(hS p hp).1.one_le, (hS p hp).2⟩, (hS p hp).1⟩
    · intro p _ _
      positivity
  -- Sum of `1 / (p (p-1))` over S is at most 1.
  have hsum2 : ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    calc ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ n ∈ Finset.Icc 2 x, 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [Finset.mem_Icc]
            exact ⟨(hS p hp).1.two_le, (hS p hp).2⟩
          · intro n hn _
            have hn2 : (2 : ℝ) ≤ n := by
              exact_mod_cast (Finset.mem_Icc.mp hn).1
            exact one_div_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
      _ = ∑ n ∈ Finset.Icc 2 x, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hn2 : (2 : ℝ) ≤ n := by
            exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
          field_simp
          ring
      _ = (-1 / (((x + 1 : ℕ) : ℝ) - 1)) - (-1 / (((2 : ℕ) : ℝ) - 1)) := by
          have h := main_sum_Icc_sub_telescope
            (fun m : ℕ => -1 / ((m : ℝ) - 1)) (x := x + 1) (by omega)
          rw [show x + 1 - 1 = x by omega] at h
          rw [← h]
          apply Finset.sum_congr rfl
          intro n hn
          have hn2 : (2 : ℝ) ≤ n := by
            exact_mod_cast (Finset.mem_Icc.mp hn).1
          push_cast
          ring_nf
      _ ≤ 1 := by
          have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
          have heq : (-1 / (((x + 1 : ℕ) : ℝ) - 1)) - (-1 / (((2 : ℕ) : ℝ) - 1))
              = 1 - 1 / (x : ℝ) := by
            push_cast
            ring_nf
          rw [heq]
          have h1 : (0 : ℝ) ≤ 1 / (x : ℝ) := one_div_nonneg.mpr hxpos.le
          linarith
  -- Log of the product.
  have hlogprod : Real.log (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1))
      ≤ Real.log (Real.log x)
        + (1 - Real.log (Real.log 2) + 2 * (Real.log 4 + 4) / Real.log 2) + 1 := by
    rw [Real.log_prod (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.two_le
      exact ne_of_gt (div_pos (by linarith) (by linarith)))]
    calc ∑ p ∈ S, Real.log ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∑ p ∈ S, (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.two_le
          have hp0 : (p : ℝ) ≠ 0 := by positivity
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have h := Real.log_le_sub_one_of_pos
            (show (0 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) from div_pos (by linarith) (by linarith))
          have heq1 : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by
            field_simp
            ring
          have heq2 : (1 : ℝ) / ((p : ℝ) - 1)
              = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            field_simp
            ring
          linarith [h, heq1 ▸ heq2]
      _ = (∑ p ∈ S, 1 / (p : ℝ))
            + ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := Finset.sum_add_distrib
      _ ≤ (Real.log (Real.log x)
            + (1 - Real.log (Real.log 2) + 2 * (Real.log 4 + 4) / Real.log 2)) + 1 :=
          add_le_add hsum1 hsum2
  calc ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)
      = Real.exp (Real.log (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1))) :=
        (Real.exp_log hprodpos).symm
    _ ≤ Real.exp (Real.log (Real.log x)
          + (1 - Real.log (Real.log 2) + 2 * (Real.log 4 + 4) / Real.log 2 + 1)) := by
        apply Real.exp_le_exp.mpr
        linarith [hlogprod]
    _ = Real.exp (1 - Real.log (Real.log 2) + 2 * (Real.log 4 + 4) / Real.log 2 + 1)
          * Real.log x := by
        rw [Real.exp_add, Real.exp_log hlogx]
        ring

private theorem main_P_truncMod_le :
    ∃ C > 0, ∀ q h : ℕ, 2 ≤ h → P (truncMod q h) ≤ C * (1 + Real.log h) := by
  refine ⟨5 * Real.exp (1 - Real.log (Real.log 2)
      + 2 * (Real.log 4 + 4) / Real.log 2 + 1), by positivity, fun q h hh => ?_⟩
  have hx : 2 ≤ h ^ 5 := by
    calc (2 : ℕ) ≤ h := hh
      _ ≤ h ^ 5 := Nat.le_self_pow (by norm_num) h
  have hlogh : 0 ≤ Real.log h := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ h)
  rw [P_eq_prod (main_truncMod_squarefree q h), main_primeFactors_truncMod]
  calc ∏ p ∈ q.primeFactors.filter (fun p => p ≤ h ^ 5), (p : ℝ) / ((p : ℝ) - 1)
      ≤ Real.exp (1 - Real.log (Real.log 2)
          + 2 * (Real.log 4 + 4) / Real.log 2 + 1) * Real.log ((h ^ 5 : ℕ) : ℝ) := by
        apply main_prod_prime_ratio_le hx
        intro p hp
        exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
          (Finset.mem_filter.mp hp).2⟩
    _ = (5 * Real.exp (1 - Real.log (Real.log 2)
          + 2 * (Real.log 4 + 4) / Real.log 2 + 1)) * Real.log h := by
        have hlogpow : Real.log ((h ^ 5 : ℕ) : ℝ) = 5 * Real.log h := by
          push_cast
          rw [Real.log_pow]
          norm_num
        rw [hlogpow]
        ring
    _ ≤ (5 * Real.exp (1 - Real.log (Real.log 2)
          + 2 * (Real.log 4 + 4) / Real.log 2 + 1)) * (1 + Real.log h) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem main_P_primorial_le :
    ∃ C > 0, ∀ h : ℕ, 2 ≤ h → P (primorial (h ^ 5)) ≤ C * (1 + Real.log h) := by
  refine ⟨5 * Real.exp (1 - Real.log (Real.log 2)
      + 2 * (Real.log 4 + 4) / Real.log 2 + 1), by positivity, fun h hh => ?_⟩
  have hx : 2 ≤ h ^ 5 := by
    calc (2 : ℕ) ≤ h := hh
      _ ≤ h ^ 5 := Nat.le_self_pow (by norm_num) h
  have hlogh : 0 ≤ Real.log h := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ h)
  rw [P_eq_prod (main_primorial_squarefree (h ^ 5)), main_primeFactors_primorial]
  calc ∏ p ∈ (Finset.Icc 1 (h ^ 5)).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)
      ≤ Real.exp (1 - Real.log (Real.log 2)
          + 2 * (Real.log 4 + 4) / Real.log 2 + 1) * Real.log ((h ^ 5 : ℕ) : ℝ) := by
        apply main_prod_prime_ratio_le hx
        intro p hp
        exact ⟨(Finset.mem_filter.mp hp).2,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
    _ = (5 * Real.exp (1 - Real.log (Real.log 2)
          + 2 * (Real.log 4 + 4) / Real.log 2 + 1)) * Real.log h := by
        have hlogpow : Real.log ((h ^ 5 : ℕ) : ℝ) = 5 * Real.log h := by
          push_cast
          rw [Real.log_pow]
          norm_num
        rw [hlogpow]
        ring
    _ ≤ (5 * Real.exp (1 - Real.log (Real.log 2)
          + 2 * (Real.log 4 + 4) / Real.log 2 + 1)) * (1 + Real.log h) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Estimates

/-! ## Bounds for C_2, C_3, C_4 for squarefree q via truncation -/

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
private theorem main_C_bounds_sqfree (hHB : HeathBrownBound)
    (hPtrunc : ∃ C : ℝ, 0 < C ∧ ∀ q h : ℕ, 2 ≤ h →
      P (truncMod q h) ≤ C * (1 + Real.log h))
    (ht_sf : ∀ q h : ℕ, Squarefree (truncMod q h)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ q h : ℕ, Squarefree q → 1 < q → 2 ≤ h →
      |C2 h q| ≤ C * (h : ℝ) * (1 + Real.log h) ^ 2 ∧
      |C3 h q| ≤ C * (h : ℝ) * (1 + Real.log h) ^ 48 ∧
      |C4 h q| ≤ C * (h : ℝ) ^ (1 + ε) := by
  obtain ⟨Ct, hCt, htrunc⟩ := lem_trunc
  obtain ⟨CU, hCU, hU3⟩ := prop_U3
  obtain ⟨CM, hCM, hPtr⟩ := hPtrunc
  intro ε hε
  obtain ⟨Cold, hCold, hold⟩ := prop_old hHB (ε / 2) (by linarith)
  obtain ⟨Cabs1, hCabs1, habs1⟩ := main_log_pow_le_rpow (ε / 2) (by linarith) 176
  obtain ⟨Cabs2, hCabs2, habs2⟩ := main_log_pow_le_rpow ε hε 49
  set A : ℝ := max (max Ct CU) (max CM 1) with hAdef
  have hA1 : (1:ℝ) ≤ A := le_max_of_le_right (le_max_right CM 1)
  have hCtA : Ct ≤ A := le_max_of_le_left (le_max_left Ct CU)
  have hCUA : CU ≤ A := le_max_of_le_left (le_max_right Ct CU)
  have hCMA : CM ≤ A := le_max_of_le_right (le_max_left CM 1)
  have hApos : (0:ℝ) < A := by linarith
  refine ⟨(7 * A ^ 2 + A) + (A ^ 33 + 20 * A ^ 3 + 7 * A)
      + Cold * A ^ 176 * Cabs1
      + (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * Cabs2 + 1,
    by positivity, ?_⟩
  intro q h hqsf hq1 hh
  set L : ℝ := 1 + Real.log h with hLdef
  set t : ℕ := truncMod q h with htdef
  have hhR : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hlog : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  have hL1 : (1:ℝ) ≤ L := by rw [hLdef]; linarith
  have hLpos : (0:ℝ) < L := by linarith
  have hL_le_h : L ≤ (h : ℝ) := by
    have hlog_le : Real.log h ≤ (h : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    rw [hLdef]; linarith
  have ht_sf' : Squarefree t := ht_sf q h
  have ht_pos : 0 < t := by
    rw [htdef, truncMod]
    exact Finset.prod_pos (fun p hp => by
      simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
      exact hp.1.1.pos)
  have ht_cases : t = 1 ∨ 1 < t := by omega
  have hPt_le : P t ≤ A * L := by
    calc P t ≤ CM * L := hPtr q h hh
      _ ≤ A * L := mul_le_mul_of_nonneg_right hCMA hLpos.le
  have hPt_nonneg : 0 ≤ P t := P_nonneg t
  -- truncation differences for R_k
  have hΔ : ∀ k : ℕ, k = 2 ∨ k = 3 ∨ k = 4 →
      |R_q k h q - R_q k h t| ≤ Ct * (h : ℝ) ^ ((k : ℤ) - 5) * L ^ (k - 1) := by
    intro k hk
    have hk' : k ∈ ({2, 3, 4} : Finset ℕ) := by
      rcases hk with rfl | rfl | rfl <;> simp
    exact (htrunc h hh k hk').1 q (by omega) hqsf
  have hzpow_le : ∀ m : ℕ, (h : ℝ) ^ (-(m : ℤ)) ≤ 1 := by
    intro m
    rw [zpow_neg, zpow_natCast]
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ (by linarith : (1:ℝ) ≤ h)
  have hΔ2 : |R_q 2 h q - R_q 2 h t| ≤ A * L := by
    have hΔk := hΔ 2 (Or.inl rfl)
    have h1 : (h : ℝ) ^ ((2 : ℤ) - 5) ≤ 1 := by
      have : ((2 : ℤ) - 5) = -((3 : ℕ) : ℤ) := by norm_num
      rw [this]; exact hzpow_le 3
    calc |R_q 2 h q - R_q 2 h t| ≤ Ct * (h : ℝ) ^ ((2 : ℤ) - 5) * L ^ (2 - 1) := hΔk
      _ ≤ A * L := by
          have hL1' : L ^ (2 - 1) = L := by norm_num
          rw [hL1']
          have h2 : Ct * (h : ℝ) ^ ((2 : ℤ) - 5) ≤ A := by
            calc Ct * (h : ℝ) ^ ((2 : ℤ) - 5) ≤ Ct * 1 :=
                  mul_le_mul_of_nonneg_left h1 hCt.le
              _ = Ct := mul_one Ct
              _ ≤ A := hCtA
          exact mul_le_mul_of_nonneg_right h2 hLpos.le
  have hΔ3 : |R_q 3 h q - R_q 3 h t| ≤ A * L ^ 2 := by
    have hΔk := hΔ 3 (Or.inr (Or.inl rfl))
    have h1 : (h : ℝ) ^ ((3 : ℤ) - 5) ≤ 1 := by
      have : ((3 : ℤ) - 5) = -((2 : ℕ) : ℤ) := by norm_num
      rw [this]; exact hzpow_le 2
    calc |R_q 3 h q - R_q 3 h t| ≤ Ct * (h : ℝ) ^ ((3 : ℤ) - 5) * L ^ (3 - 1) := hΔk
      _ ≤ A * L ^ 2 := by
          have h2 : Ct * (h : ℝ) ^ ((3 : ℤ) - 5) ≤ A := by
            calc Ct * (h : ℝ) ^ ((3 : ℤ) - 5) ≤ Ct * 1 :=
                  mul_le_mul_of_nonneg_left h1 hCt.le
              _ = Ct := mul_one Ct
              _ ≤ A := hCtA
          have h3 : L ^ (3 - 1) = L ^ 2 := by norm_num
          rw [h3]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hΔ4 : |R_q 4 h q - R_q 4 h t| ≤ A * L ^ 3 := by
    have hΔk := hΔ 4 (Or.inr (Or.inr rfl))
    have h1 : (h : ℝ) ^ ((4 : ℤ) - 5) ≤ 1 := by
      have : ((4 : ℤ) - 5) = -((1 : ℕ) : ℤ) := by norm_num
      rw [this]; exact hzpow_le 1
    calc |R_q 4 h q - R_q 4 h t| ≤ Ct * (h : ℝ) ^ ((4 : ℤ) - 5) * L ^ (4 - 1) := hΔk
      _ ≤ A * L ^ 3 := by
          have h2 : Ct * (h : ℝ) ^ ((4 : ℤ) - 5) ≤ A := by
            calc Ct * (h : ℝ) ^ ((4 : ℤ) - 5) ≤ Ct * 1 :=
                  mul_le_mul_of_nonneg_left h1 hCt.le
              _ = Ct := mul_one Ct
              _ ≤ A := hCtA
          have h3 : L ^ (4 - 1) = L ^ 3 := by norm_num
          rw [h3]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
  -- bounds at the truncated modulus t
  have hLpow_mono : ∀ m n : ℕ, m ≤ n → L ^ m ≤ L ^ n :=
    fun m n hmn => pow_le_pow_right₀ hL1 hmn
  have ht_bounds : |C2 h t| ≤ 7 * A ^ 2 * (h : ℝ) * L ^ 2 ∧
      |C3 h t| ≤ (A ^ 33 + 20 * A ^ 3) * (h : ℝ) * L ^ 48 ∧
      |C4 h t| ≤ Cold * A ^ 176 * (h : ℝ) ^ (1 + ε / 2) * L ^ 176
        + (6 * A ^ 34 + 72 * A ^ 4) * (h : ℝ) * L ^ 49 ∧
      |R_q 2 h t| ≤ (7 * A ^ 2 + 1) * (h : ℝ) * L ^ 2 := by
    rcases ht_cases with ht1 | ht1
    · have hR : ∀ k : ℕ, k = 2 ∨ k = 3 ∨ k = 4 → R_q k h t = 0 := by
        intro k hk
        have hk' : k ∈ ({2, 3, 4} : Finset ℕ) := by
          rcases hk with rfl | rfl | rfl <;> simp
        rw [ht1]
        exact (htrunc h hh k hk').2.1
      have hC2 : C2 h t = -(h : ℝ) := by
        unfold C2; rw [hR 2 (Or.inl rfl)]; ring
      have hC3 : C3 h t = 2 * (h : ℝ) := by
        unfold C3; rw [hR 3 (Or.inr (Or.inl rfl)), hR 2 (Or.inl rfl)]; ring
      have hC4 : C4 h t = -(6 * (h : ℝ)) := by
        unfold C4
        rw [hR 4 (Or.inr (Or.inr rfl)), hR 3 (Or.inr (Or.inl rfl)),
          hR 2 (Or.inl rfl)]; ring
      have hA2 : (1:ℝ) ≤ A ^ 2 := one_le_pow₀ hA1
      have hL2 : (1:ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
      have hL48 : (1:ℝ) ≤ L ^ 48 := one_le_pow₀ hL1
      have hL49 : (1:ℝ) ≤ L ^ 49 := one_le_pow₀ hL1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hC2, abs_neg, abs_of_pos (by linarith : (0:ℝ) < h)]
        nlinarith [mul_le_mul hA2 hL2 (by norm_num : (0:ℝ) ≤ 1) (by positivity : (0:ℝ) ≤ A ^ 2)]
      · rw [hC3, abs_of_pos (by linarith : (0:ℝ) < 2 * (h : ℝ))]
        have h1 : (2:ℝ) ≤ A ^ 33 + 20 * A ^ 3 := by
          have : (1:ℝ) ≤ A ^ 33 := one_le_pow₀ hA1
          have : (1:ℝ) ≤ A ^ 3 := one_le_pow₀ hA1
          nlinarith
        nlinarith [mul_le_mul h1 hL48 (by norm_num : (0:ℝ) ≤ 1) (by positivity)]
      · rw [hC4, abs_neg, abs_of_pos (by linarith : (0:ℝ) < 6 * (h : ℝ))]
        have h1 : (6:ℝ) ≤ 6 * A ^ 34 + 72 * A ^ 4 := by
          have : (1:ℝ) ≤ A ^ 34 := one_le_pow₀ hA1
          have : (0:ℝ) ≤ A ^ 4 := by positivity
          nlinarith
        have h2 : (0:ℝ) ≤ Cold * A ^ 176 * (h : ℝ) ^ (1 + ε / 2) * L ^ 176 := by
          positivity
        nlinarith [mul_le_mul h1 hL49 (by norm_num : (0:ℝ) ≤ 1) (by positivity)]
      · rw [hR 2 (Or.inl rfl), abs_zero]
        positivity
    · haveI : NeZero t := ⟨by omega⟩
      obtain ⟨hC2eq, hC3eq, hC4eq, -⟩ := lem_cumulant ht1 ht_sf' (by omega : 1 ≤ h)
      obtain ⟨hV2nn, hV2le⟩ := main_V2_nonneg_and_le ht1 ht_sf' hh
      have hV3le : |V_moment 3 t h| ≤ A ^ 33 * (h : ℝ) * L ^ 48 := by
        calc |V_moment 3 t h| ≤ U3 t h := main_abs_V3_le_U3
          _ ≤ CU * (h : ℝ) * L ^ 16 * (P t) ^ 32 := hU3 t h ht1 ht_sf' hh
          _ ≤ A * (h : ℝ) * L ^ 16 * (A * L) ^ 32 := by
              apply mul_le_mul _ (pow_le_pow_left₀ hPt_nonneg hPt_le 32)
                (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCUA (by linarith)) (by positivity)
          _ = A ^ 33 * (h : ℝ) * L ^ 48 := by
              have hA33 : A ^ 33 = A * A ^ 32 := by rw [pow_succ']
              have hL48 : L ^ 48 = L ^ 16 * L ^ 32 := by
                rw [show (48 : ℕ) = 16 + 32 from rfl, pow_add]
              rw [hA33, hL48, mul_pow]
              generalize A ^ 32 = X
              generalize L ^ 16 = Y
              generalize L ^ 32 = Z
              ring
      have hV4le : |V_moment 4 t h - 3 * (V_moment 2 t h) ^ 2|
          ≤ Cold * A ^ 176 * (h : ℝ) ^ (1 + ε / 2) * L ^ 176 := by
        calc |V_moment 4 t h - 3 * (V_moment 2 t h) ^ 2|
            ≤ Cold * (h : ℝ) ^ (1 + ε / 2) * (P t) ^ 176 := hold t h ht1 hh
          _ ≤ Cold * (h : ℝ) ^ (1 + ε / 2) * (A * L) ^ 176 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPt_nonneg hPt_le 176)
                (by positivity)
          _ = Cold * A ^ 176 * (h : ℝ) ^ (1 + ε / 2) * L ^ 176 := by
              rw [mul_pow]
              generalize A ^ 176 = X
              generalize L ^ 176 = Y
              ring
      have hV2le' : V_moment 2 t h ≤ 6 * A ^ 2 * (h : ℝ) * L ^ 2 := by
        calc V_moment 2 t h ≤ 6 * (h : ℝ) * (P t) ^ 2 := hV2le
          _ ≤ 6 * (h : ℝ) * (A * L) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPt_nonneg hPt_le 2)
                (by linarith)
          _ = 6 * A ^ 2 * (h : ℝ) * L ^ 2 := by ring
      have hPt_h : P t * (h : ℝ) ≤ A ^ 2 * (h : ℝ) * L ^ 2 := by
        calc P t * (h : ℝ) ≤ (A * L) * (h : ℝ) :=
              mul_le_mul_of_nonneg_right hPt_le (by linarith)
          _ ≤ A ^ 2 * (h : ℝ) * L ^ 2 := by
              have h1 : A * L * (h : ℝ) ≤ A ^ 2 * (h : ℝ) * L ^ 2 := by
                have hAL : A * L ≤ A ^ 2 * L ^ 2 :=
                  mul_le_mul (by nlinarith [hA1] : A ≤ A ^ 2)
                    (by nlinarith [hL1] : L ≤ L ^ 2) (by linarith) (by positivity)
                calc A * L * (h : ℝ) ≤ (A ^ 2 * L ^ 2) * (h : ℝ) :=
                      mul_le_mul_of_nonneg_right hAL (by linarith)
                  _ = A ^ 2 * (h : ℝ) * L ^ 2 := by ring
              linarith [h1]
      have hC2b : |C2 h t| ≤ 7 * A ^ 2 * (h : ℝ) * L ^ 2 := by
        rw [hC2eq]
        calc |V_moment 2 t h - P t * (h : ℝ)|
            ≤ |V_moment 2 t h| + |P t * (h : ℝ)| := abs_sub _ _
          _ ≤ 6 * A ^ 2 * (h : ℝ) * L ^ 2 + A ^ 2 * (h : ℝ) * L ^ 2 := by
              apply add_le_add
              · rwa [abs_of_nonneg hV2nn]
              · rwa [abs_of_nonneg (by positivity : (0:ℝ) ≤ P t * (h : ℝ))]
          _ = 7 * A ^ 2 * (h : ℝ) * L ^ 2 := by ring
      refine ⟨hC2b, ?_, ?_, ?_⟩
      · rw [hC3eq]
        calc |V_moment 3 t h - 3 * P t * V_moment 2 t h + 2 * (P t) ^ 2 * (h : ℝ)|
            ≤ |V_moment 3 t h| + |3 * P t * V_moment 2 t h|
              + |2 * (P t) ^ 2 * (h : ℝ)| := by
              refine le_trans (abs_add_le _ _) ?_
              refine add_le_add ?_ (le_refl _)
              exact abs_sub _ _
          _ ≤ A ^ 33 * (h : ℝ) * L ^ 48
              + 18 * A ^ 3 * (h : ℝ) * L ^ 48
              + 2 * A ^ 3 * (h : ℝ) * L ^ 48 := by
              apply add_le_add (add_le_add hV3le ?_) ?_
              · have h1 : |3 * P t * V_moment 2 t h|
                    = 3 * P t * V_moment 2 t h := by
                  apply abs_of_nonneg
                  positivity
                rw [h1]
                calc 3 * P t * V_moment 2 t h
                    ≤ 3 * (A * L) * (6 * A ^ 2 * (h : ℝ) * L ^ 2) := by
                      apply mul_le_mul _ hV2le' hV2nn (by positivity)
                      exact mul_le_mul_of_nonneg_left hPt_le (by norm_num)
                  _ = 18 * A ^ 3 * (h : ℝ) * L ^ 3 := by ring
                  _ ≤ 18 * A ^ 3 * (h : ℝ) * L ^ 48 := by
                      apply mul_le_mul_of_nonneg_left (hLpow_mono 3 48 (by norm_num))
                      positivity
              · have h1 : |2 * (P t) ^ 2 * (h : ℝ)| = 2 * (P t) ^ 2 * (h : ℝ) :=
                  abs_of_nonneg (by positivity)
                rw [h1]
                calc 2 * (P t) ^ 2 * (h : ℝ) ≤ 2 * (A * L) ^ 2 * (h : ℝ) := by
                      apply mul_le_mul_of_nonneg_right _ (by linarith)
                      exact mul_le_mul_of_nonneg_left
                        (pow_le_pow_left₀ hPt_nonneg hPt_le 2) (by norm_num)
                  _ = 2 * A ^ 2 * (h : ℝ) * L ^ 2 := by ring
                  _ ≤ 2 * A ^ 3 * (h : ℝ) * L ^ 48 := by
                      have hA23 : A ^ 2 ≤ A ^ 3 := by
                        calc A ^ 2 = A ^ 2 * 1 := by ring
                          _ ≤ A ^ 2 * A := by
                              apply mul_le_mul_of_nonneg_left hA1 (by positivity)
                          _ = A ^ 3 := by ring
                      calc 2 * A ^ 2 * (h : ℝ) * L ^ 2
                          ≤ 2 * A ^ 3 * (h : ℝ) * L ^ 2 := by
                            apply mul_le_mul_of_nonneg_right _ (by positivity)
                            apply mul_le_mul_of_nonneg_right _ (by linarith)
                            exact mul_le_mul_of_nonneg_left hA23 (by norm_num)
                        _ ≤ 2 * A ^ 3 * (h : ℝ) * L ^ 48 := by
                            apply mul_le_mul_of_nonneg_left (hLpow_mono 2 48 (by norm_num))
                            positivity
          _ = (A ^ 33 + 20 * A ^ 3) * (h : ℝ) * L ^ 48 := by
              generalize A ^ 33 = X; generalize A ^ 3 = Y; generalize L ^ 48 = Z; ring
      · rw [hC4eq]
        calc |(V_moment 4 t h - 3 * (V_moment 2 t h) ^ 2)
              - 6 * P t * V_moment 3 t h + 11 * (P t) ^ 2 * V_moment 2 t h
              - 6 * (P t) ^ 3 * (h : ℝ)|
            ≤ |V_moment 4 t h - 3 * (V_moment 2 t h) ^ 2|
              + |6 * P t * V_moment 3 t h|
              + |11 * (P t) ^ 2 * V_moment 2 t h|
              + |6 * (P t) ^ 3 * (h : ℝ)| := by
              refine le_trans (abs_sub _ _) ?_
              refine add_le_add ?_ (le_refl _)
              refine le_trans (abs_add_le _ _) ?_
              refine add_le_add ?_ (le_refl _)
              exact abs_sub _ _
          _ ≤ Cold * A ^ 176 * (h : ℝ) ^ (1 + ε / 2) * L ^ 176
              + 6 * A ^ 34 * (h : ℝ) * L ^ 49
              + 66 * A ^ 4 * (h : ℝ) * L ^ 49
              + 6 * A ^ 4 * (h : ℝ) * L ^ 49 := by
              refine add_le_add (add_le_add (add_le_add hV4le ?_) ?_) ?_
              · calc |6 * P t * V_moment 3 t h|
                    = 6 * P t * |V_moment 3 t h| := by
                      rw [abs_mul, abs_mul]
                      simp [abs_of_nonneg hPt_nonneg]
                  _ ≤ 6 * (A * L) * (A ^ 33 * (h : ℝ) * L ^ 48) := by
                      apply mul_le_mul _ hV3le (abs_nonneg _) (by positivity)
                      exact mul_le_mul_of_nonneg_left hPt_le (by norm_num)
                  _ = 6 * A ^ 34 * (h : ℝ) * L ^ 49 := by
                      have hA34 : A ^ 34 = A * A ^ 33 := by rw [pow_succ']
                      have hL49 : L ^ 49 = L * L ^ 48 := by rw [pow_succ']
                      rw [hA34, hL49]
                      generalize A ^ 33 = X; generalize L ^ 48 = Z; ring
              · have h1 : |11 * (P t) ^ 2 * V_moment 2 t h|
                    = 11 * (P t) ^ 2 * V_moment 2 t h :=
                  abs_of_nonneg (by positivity)
                rw [h1]
                calc 11 * (P t) ^ 2 * V_moment 2 t h
                    ≤ 11 * (A * L) ^ 2 * (6 * A ^ 2 * (h : ℝ) * L ^ 2) := by
                      apply mul_le_mul _ hV2le' hV2nn (by positivity)
                      exact mul_le_mul_of_nonneg_left
                        (pow_le_pow_left₀ hPt_nonneg hPt_le 2) (by norm_num)
                  _ = 66 * A ^ 4 * (h : ℝ) * L ^ 4 := by ring
                  _ ≤ 66 * A ^ 4 * (h : ℝ) * L ^ 49 := by
                      apply mul_le_mul_of_nonneg_left (hLpow_mono 4 49 (by norm_num))
                      positivity
              · have h1 : |6 * (P t) ^ 3 * (h : ℝ)| = 6 * (P t) ^ 3 * (h : ℝ) :=
                  abs_of_nonneg (by positivity)
                rw [h1]
                calc 6 * (P t) ^ 3 * (h : ℝ) ≤ 6 * (A * L) ^ 3 * (h : ℝ) := by
                      apply mul_le_mul_of_nonneg_right _ (by linarith)
                      exact mul_le_mul_of_nonneg_left
                        (pow_le_pow_left₀ hPt_nonneg hPt_le 3) (by norm_num)
                  _ = 6 * A ^ 3 * (h : ℝ) * L ^ 3 := by ring
                  _ ≤ 6 * A ^ 4 * (h : ℝ) * L ^ 49 := by
                      have hA34 : A ^ 3 ≤ A ^ 4 := by
                        calc A ^ 3 = A ^ 3 * 1 := by ring
                          _ ≤ A ^ 3 * A :=
                              mul_le_mul_of_nonneg_left hA1 (by positivity)
                          _ = A ^ 4 := by ring
                      calc 6 * A ^ 3 * (h : ℝ) * L ^ 3
                          ≤ 6 * A ^ 4 * (h : ℝ) * L ^ 3 := by
                            apply mul_le_mul_of_nonneg_right _ (by positivity)
                            apply mul_le_mul_of_nonneg_right _ (by linarith)
                            exact mul_le_mul_of_nonneg_left hA34 (by norm_num)
                        _ ≤ 6 * A ^ 4 * (h : ℝ) * L ^ 49 := by
                            apply mul_le_mul_of_nonneg_left
                              (hLpow_mono 3 49 (by norm_num)) (by positivity)
          _ = Cold * A ^ 176 * (h : ℝ) ^ (1 + ε / 2) * L ^ 176
              + (6 * A ^ 34 + 72 * A ^ 4) * (h : ℝ) * L ^ 49 := by
              generalize A ^ 34 = X; generalize A ^ 4 = Y; generalize L ^ 49 = Z
              generalize Cold * A ^ 176 * (h : ℝ) ^ (1 + ε / 2) * L ^ 176 = W; ring
      · have hR2eq : R_q 2 h t = C2 h t + (h : ℝ) := by unfold C2; ring
        rw [hR2eq]
        calc |C2 h t + (h : ℝ)| ≤ |C2 h t| + |(h : ℝ)| := abs_add_le _ _
          _ ≤ 7 * A ^ 2 * (h : ℝ) * L ^ 2 + (h : ℝ) * L ^ 2 := by
              apply add_le_add hC2b
              rw [abs_of_pos (by linarith : (0:ℝ) < h)]
              calc (h : ℝ) = (h : ℝ) * 1 := by ring
                _ ≤ (h : ℝ) * L ^ 2 :=
                    mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by linarith)
          _ = (7 * A ^ 2 + 1) * (h : ℝ) * L ^ 2 := by ring
  obtain ⟨htC2, htC3, htC4, htR2⟩ := ht_bounds
  -- transfer from t to q
  have hC2diff : |C2 h q - C2 h t| ≤ A * (h : ℝ) * L ^ 2 := by
    have heq : C2 h q - C2 h t = R_q 2 h q - R_q 2 h t := by
      unfold C2; ring
    rw [heq]
    refine le_trans hΔ2 ?_
    have h2 : L ≤ (h : ℝ) * L ^ 2 :=
      le_trans hL_le_h (by
        have h3 : (h : ℝ) * 1 ≤ (h : ℝ) * L ^ 2 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by linarith)
        linarith)
    calc A * L ≤ A * ((h : ℝ) * L ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hApos.le
      _ = A * (h : ℝ) * L ^ 2 := by ring
  have hC3diff : |C3 h q - C3 h t| ≤ 7 * A * (h : ℝ) * L ^ 48 := by
    have heq : C3 h q - C3 h t
        = (R_q 3 h q - R_q 3 h t) - 6 * (R_q 2 h q - R_q 2 h t) := by
      unfold C3; ring
    rw [heq]
    calc |(R_q 3 h q - R_q 3 h t) - 6 * (R_q 2 h q - R_q 2 h t)|
        ≤ |R_q 3 h q - R_q 3 h t| + 6 * |R_q 2 h q - R_q 2 h t| := by
          refine le_trans (abs_sub _ _) ?_
          rw [abs_mul]
          norm_num
      _ ≤ A * (h : ℝ) * L ^ 48 + 6 * (A * (h : ℝ) * L ^ 48) := by
          apply add_le_add
          · calc |R_q 3 h q - R_q 3 h t| ≤ A * L ^ 2 := hΔ3
              _ ≤ A * (h : ℝ) * L ^ 48 := by
                  calc A * L ^ 2 ≤ A * (h : ℝ) * L ^ 2 := by
                        apply mul_le_mul_of_nonneg_right _ (by positivity)
                        calc A = A * 1 := by ring
                          _ ≤ A * (h : ℝ) :=
                              mul_le_mul_of_nonneg_left (by linarith) hApos.le
                    _ ≤ A * (h : ℝ) * L ^ 48 := by
                        apply mul_le_mul_of_nonneg_left (hLpow_mono 2 48 (by norm_num))
                        positivity
          · apply mul_le_mul_of_nonneg_left _ (by norm_num)
            calc |R_q 2 h q - R_q 2 h t| ≤ A * L := hΔ2
              _ ≤ A * (h : ℝ) * L ^ 48 := by
                  calc A * L ≤ A * (h : ℝ) * L := by
                        apply mul_le_mul_of_nonneg_right _ hLpos.le
                        calc A = A * 1 := by ring
                          _ ≤ A * (h : ℝ) :=
                              mul_le_mul_of_nonneg_left (by linarith) hApos.le
                    _ ≤ A * (h : ℝ) * L ^ 48 := by
                        apply mul_le_mul_of_nonneg_left _ (by positivity)
                        calc L = L ^ 1 := by ring
                          _ ≤ L ^ 48 := hLpow_mono 1 48 (by norm_num)
      _ = 7 * A * (h : ℝ) * L ^ 48 := by
          generalize L ^ 48 = Z; ring
  have hC4diff : |C4 h q - C4 h t|
      ≤ (3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * (h : ℝ) * L ^ 49 := by
    have heq : C4 h q - C4 h t
        = (R_q 4 h q - R_q 4 h t)
          - 3 * (R_q 2 h q - R_q 2 h t) * (R_q 2 h q + R_q 2 h t)
          - 12 * (R_q 3 h q - R_q 3 h t)
          + 36 * (R_q 2 h q - R_q 2 h t) := by
      unfold C4; ring
    have hsum_le : |R_q 2 h q + R_q 2 h t| ≤ (14 * A ^ 2 + A + 2) * (h : ℝ) * L ^ 2 := by
      have heq2 : R_q 2 h q + R_q 2 h t
          = 2 * R_q 2 h t + (R_q 2 h q - R_q 2 h t) := by ring
      rw [heq2]
      calc |2 * R_q 2 h t + (R_q 2 h q - R_q 2 h t)|
          ≤ 2 * |R_q 2 h t| + |R_q 2 h q - R_q 2 h t| := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul]
            norm_num
        _ ≤ 2 * ((7 * A ^ 2 + 1) * (h : ℝ) * L ^ 2) + A * (h : ℝ) * L ^ 2 := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left htR2 (by norm_num)
            · calc |R_q 2 h q - R_q 2 h t| ≤ A * L := hΔ2
                _ ≤ A * (h : ℝ) * L ^ 2 := by
                    calc A * L = A * L * 1 := by ring
                      _ ≤ A * (h : ℝ) * L ^ 2 := by
                          apply mul_le_mul _ (by nlinarith [hL1] : (1:ℝ) ≤ L ^ 2)
                            (by norm_num) (by positivity)
                          apply mul_le_mul_of_nonneg_left _ hApos.le
                          exact hL_le_h
        _ = (14 * A ^ 2 + A + 2) * (h : ℝ) * L ^ 2 := by ring
    rw [heq]
    calc |(R_q 4 h q - R_q 4 h t)
          - 3 * (R_q 2 h q - R_q 2 h t) * (R_q 2 h q + R_q 2 h t)
          - 12 * (R_q 3 h q - R_q 3 h t)
          + 36 * (R_q 2 h q - R_q 2 h t)|
        ≤ |R_q 4 h q - R_q 4 h t|
          + 3 * |R_q 2 h q - R_q 2 h t| * |R_q 2 h q + R_q 2 h t|
          + 12 * |R_q 3 h q - R_q 3 h t|
          + 36 * |R_q 2 h q - R_q 2 h t| := by
          refine le_trans (abs_add_le _ _) ?_
          refine add_le_add ?_ ?_
          · refine le_trans (abs_sub _ _) ?_
            refine add_le_add ?_ ?_
            · refine le_trans (abs_sub _ _) ?_
              rw [abs_mul, abs_mul]
              norm_num
            · rw [abs_mul]; norm_num
          · rw [abs_mul]; norm_num
      _ ≤ A * (h : ℝ) * L ^ 49
          + 3 * A * (14 * A ^ 2 + A + 2) * (h : ℝ) * L ^ 49
          + 12 * (A * (h : ℝ) * L ^ 49)
          + 36 * (A * (h : ℝ) * L ^ 49) := by
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · calc |R_q 4 h q - R_q 4 h t| ≤ A * L ^ 3 := hΔ4
              _ ≤ A * (h : ℝ) * L ^ 49 := by
                  calc A * L ^ 3 ≤ A * (h : ℝ) * L ^ 3 := by
                        apply mul_le_mul_of_nonneg_right _ (by positivity)
                        calc A = A * 1 := by ring
                          _ ≤ A * (h : ℝ) :=
                              mul_le_mul_of_nonneg_left (by linarith) hApos.le
                    _ ≤ A * (h : ℝ) * L ^ 49 := by
                        apply mul_le_mul_of_nonneg_left (hLpow_mono 3 49 (by norm_num))
                        positivity
          · calc 3 * |R_q 2 h q - R_q 2 h t| * |R_q 2 h q + R_q 2 h t|
                ≤ 3 * (A * L) * ((14 * A ^ 2 + A + 2) * (h : ℝ) * L ^ 2) := by
                  apply mul_le_mul _ hsum_le (abs_nonneg _) (by positivity)
                  exact mul_le_mul_of_nonneg_left hΔ2 (by norm_num)
              _ = 3 * A * (14 * A ^ 2 + A + 2) * (h : ℝ) * L ^ 3 := by ring
              _ ≤ 3 * A * (14 * A ^ 2 + A + 2) * (h : ℝ) * L ^ 49 := by
                  apply mul_le_mul_of_nonneg_left (hLpow_mono 3 49 (by norm_num))
                  positivity
          · apply mul_le_mul_of_nonneg_left _ (by norm_num)
            calc |R_q 3 h q - R_q 3 h t| ≤ A * L ^ 2 := hΔ3
              _ ≤ A * (h : ℝ) * L ^ 49 := by
                  calc A * L ^ 2 ≤ A * (h : ℝ) * L ^ 2 := by
                        apply mul_le_mul_of_nonneg_right _ (by positivity)
                        calc A = A * 1 := by ring
                          _ ≤ A * (h : ℝ) :=
                              mul_le_mul_of_nonneg_left (by linarith) hApos.le
                    _ ≤ A * (h : ℝ) * L ^ 49 := by
                        apply mul_le_mul_of_nonneg_left (hLpow_mono 2 49 (by norm_num))
                        positivity
          · apply mul_le_mul_of_nonneg_left _ (by norm_num)
            calc |R_q 2 h q - R_q 2 h t| ≤ A * L := hΔ2
              _ ≤ A * (h : ℝ) * L ^ 49 := by
                  calc A * L ≤ A * (h : ℝ) * L := by
                        apply mul_le_mul_of_nonneg_right _ hLpos.le
                        calc A = A * 1 := by ring
                          _ ≤ A * (h : ℝ) :=
                              mul_le_mul_of_nonneg_left (by linarith) hApos.le
                    _ ≤ A * (h : ℝ) * L ^ 49 := by
                        apply mul_le_mul_of_nonneg_left _ (by positivity)
                        calc L = L ^ 1 := by ring
                          _ ≤ L ^ 49 := hLpow_mono 1 49 (by norm_num)
      _ = (3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * (h : ℝ) * L ^ 49 := by
          generalize L ^ 49 = Z; ring
  -- assemble
  have hCfinal : ∀ a b : ℝ, 0 ≤ b → a ≤ (7 * A ^ 2 + A) + (A ^ 33 + 20 * A ^ 3 + 7 * A)
        + Cold * A ^ 176 * Cabs1
        + (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * Cabs2 + 1 →
      a * b ≤ ((7 * A ^ 2 + A) + (A ^ 33 + 20 * A ^ 3 + 7 * A)
        + Cold * A ^ 176 * Cabs1
        + (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * Cabs2 + 1) * b :=
    fun a b hb hab => mul_le_mul_of_nonneg_right hab hb
  refine ⟨?_, ?_, ?_⟩
  · calc |C2 h q| = |C2 h t + (C2 h q - C2 h t)| := by congr 1; ring
      _ ≤ |C2 h t| + |C2 h q - C2 h t| := abs_add_le _ _
      _ ≤ 7 * A ^ 2 * (h : ℝ) * L ^ 2 + A * (h : ℝ) * L ^ 2 :=
          add_le_add htC2 hC2diff
      _ = (7 * A ^ 2 + A) * ((h : ℝ) * L ^ 2) := by ring
      _ ≤ ((7 * A ^ 2 + A) + (A ^ 33 + 20 * A ^ 3 + 7 * A)
            + Cold * A ^ 176 * Cabs1
            + (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * Cabs2 + 1)
            * ((h : ℝ) * L ^ 2) := by
          apply hCfinal _ _ (by positivity)
          have h1 : (0:ℝ) ≤ A ^ 33 + 20 * A ^ 3 + 7 * A := by positivity
          have h2 : (0:ℝ) ≤ Cold * A ^ 176 * Cabs1 := by positivity
          have h3 : (0:ℝ) ≤ (6 * A ^ 34 + 72 * A ^ 4
              + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * Cabs2 := by positivity
          linarith
      _ = ((7 * A ^ 2 + A) + (A ^ 33 + 20 * A ^ 3 + 7 * A)
            + Cold * A ^ 176 * Cabs1
            + (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * Cabs2 + 1)
            * (h : ℝ) * L ^ 2 := by ring
  · calc |C3 h q| = |C3 h t + (C3 h q - C3 h t)| := by congr 1; ring
      _ ≤ |C3 h t| + |C3 h q - C3 h t| := abs_add_le _ _
      _ ≤ (A ^ 33 + 20 * A ^ 3) * (h : ℝ) * L ^ 48
          + 7 * A * (h : ℝ) * L ^ 48 := add_le_add htC3 hC3diff
      _ = (A ^ 33 + 20 * A ^ 3 + 7 * A) * ((h : ℝ) * L ^ 48) := by
          generalize A ^ 33 = X; generalize L ^ 48 = Z; ring
      _ ≤ ((7 * A ^ 2 + A) + (A ^ 33 + 20 * A ^ 3 + 7 * A)
            + Cold * A ^ 176 * Cabs1
            + (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * Cabs2 + 1)
            * ((h : ℝ) * L ^ 48) := by
          apply hCfinal _ _ (by positivity)
          have h1 : (0:ℝ) ≤ 7 * A ^ 2 + A := by positivity
          have h2 : (0:ℝ) ≤ Cold * A ^ 176 * Cabs1 := by positivity
          have h3 : (0:ℝ) ≤ (6 * A ^ 34 + 72 * A ^ 4
              + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * Cabs2 := by positivity
          linarith
      _ = ((7 * A ^ 2 + A) + (A ^ 33 + 20 * A ^ 3 + 7 * A)
            + Cold * A ^ 176 * Cabs1
            + (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * Cabs2 + 1)
            * (h : ℝ) * L ^ 48 := by ring
  · have habs176 : L ^ 176 ≤ Cabs1 * (h : ℝ) ^ (ε / 2) := habs1 h hh
    have habs49 : L ^ 49 ≤ Cabs2 * (h : ℝ) ^ ε := habs2 h hh
    have hrpow : (h : ℝ) ^ (1 + ε / 2) * (h : ℝ) ^ (ε / 2) = (h : ℝ) ^ (1 + ε) := by
      rw [← Real.rpow_add (by linarith : (0:ℝ) < h)]
      ring_nf
    calc |C4 h q| = |C4 h t + (C4 h q - C4 h t)| := by congr 1; ring
      _ ≤ |C4 h t| + |C4 h q - C4 h t| := abs_add_le _ _
      _ ≤ (Cold * A ^ 176 * (h : ℝ) ^ (1 + ε / 2) * L ^ 176
            + (6 * A ^ 34 + 72 * A ^ 4) * (h : ℝ) * L ^ 49)
          + (3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * (h : ℝ) * L ^ 49 :=
          add_le_add htC4 hC4diff
      _ ≤ Cold * A ^ 176 * Cabs1 * (h : ℝ) ^ (1 + ε)
          + (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A)
            * Cabs2 * (h : ℝ) ^ (1 + ε) := by
          have hterm1 : Cold * A ^ 176 * (h : ℝ) ^ (1 + ε / 2) * L ^ 176
              ≤ Cold * A ^ 176 * Cabs1 * (h : ℝ) ^ (1 + ε) := by
            calc Cold * A ^ 176 * (h : ℝ) ^ (1 + ε / 2) * L ^ 176
                ≤ Cold * A ^ 176 * (h : ℝ) ^ (1 + ε / 2)
                    * (Cabs1 * (h : ℝ) ^ (ε / 2)) := by
                  apply mul_le_mul_of_nonneg_left habs176 (by positivity)
              _ = Cold * A ^ 176 * Cabs1
                    * ((h : ℝ) ^ (1 + ε / 2) * (h : ℝ) ^ (ε / 2)) := by ring
              _ = Cold * A ^ 176 * Cabs1 * (h : ℝ) ^ (1 + ε) := by rw [hrpow]
          have hterm2 : (6 * A ^ 34 + 72 * A ^ 4) * (h : ℝ) * L ^ 49
              + (3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * (h : ℝ) * L ^ 49
              ≤ (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A)
                * Cabs2 * (h : ℝ) ^ (1 + ε) := by
            have heq : (6 * A ^ 34 + 72 * A ^ 4) * (h : ℝ) * L ^ 49
                + (3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * (h : ℝ) * L ^ 49
                = (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A)
                  * ((h : ℝ) * L ^ 49) := by ring
            rw [heq]
            have hhl : (h : ℝ) * L ^ 49 ≤ Cabs2 * (h : ℝ) ^ (1 + ε) := by
              calc (h : ℝ) * L ^ 49 ≤ (h : ℝ) * (Cabs2 * (h : ℝ) ^ ε) :=
                    mul_le_mul_of_nonneg_left habs49 (by linarith)
                _ = Cabs2 * ((h : ℝ) * (h : ℝ) ^ ε) := by ring
                _ = Cabs2 * (h : ℝ) ^ (1 + ε) := by
                    congr 1
                    rw [show (1 + ε) = 1 + ε from rfl, Real.rpow_add (by linarith : (0:ℝ) < h),
                      Real.rpow_one]
            calc (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A)
                  * ((h : ℝ) * L ^ 49)
                ≤ (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A)
                  * (Cabs2 * (h : ℝ) ^ (1 + ε)) :=
                  mul_le_mul_of_nonneg_left hhl (by positivity)
              _ = (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A)
                  * Cabs2 * (h : ℝ) ^ (1 + ε) := by ring
          linarith [hterm1, hterm2]
      _ ≤ ((7 * A ^ 2 + A) + (A ^ 33 + 20 * A ^ 3 + 7 * A)
            + Cold * A ^ 176 * Cabs1
            + (6 * A ^ 34 + 72 * A ^ 4 + 3 * A * (14 * A ^ 2 + A + 2) + 49 * A) * Cabs2 + 1)
            * (h : ℝ) ^ (1 + ε) := by
          have hpos : (0:ℝ) ≤ (h : ℝ) ^ (1 + ε) := by positivity
          have h1 : (0:ℝ) ≤ (7 * A ^ 2 + A) + (A ^ 33 + 20 * A ^ 3 + 7 * A) + 1 := by
            positivity
          nlinarith [mul_le_mul_of_nonneg_right h1 hpos]

/-! ## The main theorem and its corollaries -/

-- \label{thm:main}
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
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
  have hCb := main_C_bounds_sqfree hHB main_P_truncMod_le main_truncMod_squarefree
  obtain ⟨C1, hC1, hC1b⟩ := hCb 1 one_pos
  refine ⟨?_, ⟨C1, hC1, ?_⟩, ⟨C1, hC1, ?_⟩, ?_, ?_⟩
  · intro q h hq hh
    have hr1 : 1 < main_radical q := main_one_lt_radical hq
    have hrsf : Squarefree (main_radical q) := main_squarefree_radical q
    rw [main_V_moment_radical 4 q h, main_V_moment_radical 2 q h,
      ← main_P_radical (by omega : q ≠ 0), main_C2_radical, main_C3_radical,
      main_C4_radical]
    exact (lem_cumulant hr1 hrsf (by omega : 1 ≤ h)).2.2.2
  · intro q h hq hh
    rw [main_C2_radical]
    exact (hC1b (main_radical q) h (main_squarefree_radical q)
      (main_one_lt_radical hq) hh).1
  · intro q h hq hh
    rw [main_C3_radical]
    exact (hC1b (main_radical q) h (main_squarefree_radical q)
      (main_one_lt_radical hq) hh).2.1
  · intro ε hε
    obtain ⟨C, hC, hb⟩ := hCb ε hε
    refine ⟨C, hC, fun q h hq hh => ?_⟩
    rw [main_C4_radical]
    exact (hb (main_radical q) h (main_squarefree_radical q)
      (main_one_lt_radical hq) hh).2.2
  · intro ε hε
    obtain ⟨C, hC, hb⟩ := hCb ε hε
    obtain ⟨Ca6, hCa6, ha6⟩ := main_log_pow_le_rpow ε hε 6
    obtain ⟨Ca72, hCa72, ha72⟩ := main_log_pow_le_rpow ε hε 72
    refine ⟨1 + 13 * C + 7 * C * Ca6 + 6 * C * Ca72 + C, by positivity,
      fun q h hq hh => ?_⟩
    have hr1 : 1 < main_radical q := main_one_lt_radical hq
    have hrsf : Squarefree (main_radical q) := main_squarefree_radical q
    obtain ⟨hb2, hb3, hb4⟩ := hb (main_radical q) h hrsf hr1 hh
    rw [← main_C2_radical h q] at hb2
    rw [← main_C3_radical h q] at hb3
    rw [← main_C4_radical h q] at hb4
    have hident : V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2 =
        (h : ℝ) * (P q) ^ 3 + 7 * (P q) ^ 2 * C2 h q + 6 * P q * C3 h q
          + C4 h q := by
      rw [main_V_moment_radical 4 q h, main_V_moment_radical 2 q h,
        ← main_P_radical (by omega : q ≠ 0), main_C2_radical, main_C3_radical,
        main_C4_radical]
      exact (lem_cumulant hr1 hrsf (by omega : 1 ≤ h)).2.2.2
    set L : ℝ := 1 + Real.log h with hLdef
    have hhR : (2:ℝ) ≤ h := by exact_mod_cast hh
    have hL1 : (1:ℝ) ≤ L := by
      have hlog : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
      rw [hLdef]; linarith
    have hPnn : 0 ≤ P q := P_nonneg q
    have hhL6 : (h : ℝ) * L ^ 6 ≤ Ca6 * (h : ℝ) ^ (1 + ε) := by
      calc (h : ℝ) * L ^ 6 ≤ (h : ℝ) * (Ca6 * (h : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left (ha6 h hh) (by linarith)
        _ = Ca6 * ((h : ℝ) * (h : ℝ) ^ ε) := by ring
        _ = Ca6 * (h : ℝ) ^ (1 + ε) := by
            congr 1
            rw [Real.rpow_add (by linarith : (0:ℝ) < h), Real.rpow_one]
    have hhL72 : (h : ℝ) * L ^ 72 ≤ Ca72 * (h : ℝ) ^ (1 + ε) := by
      calc (h : ℝ) * L ^ 72 ≤ (h : ℝ) * (Ca72 * (h : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left (ha72 h hh) (by linarith)
        _ = Ca72 * ((h : ℝ) * (h : ℝ) ^ ε) := by ring
        _ = Ca72 * (h : ℝ) ^ (1 + ε) := by
            congr 1
            rw [Real.rpow_add (by linarith : (0:ℝ) < h), Real.rpow_one]
    have hterm2 : 7 * (P q) ^ 2 * |C2 h q|
        ≤ 7 * C * ((h : ℝ) * (P q) ^ 3 + Ca6 * (h : ℝ) ^ (1 + ε)) := by
      calc 7 * (P q) ^ 2 * |C2 h q|
          ≤ 7 * (P q) ^ 2 * (C * (h : ℝ) * L ^ 2) := by
            apply mul_le_mul_of_nonneg_left hb2 (by positivity)
        _ = 7 * C * ((h : ℝ) * ((P q) ^ 2 * L ^ 2)) := by ring
        _ ≤ 7 * C * ((h : ℝ) * ((P q) ^ 3 + L ^ 6)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left (main_P2L2_le hPnn (by linarith))
              (by linarith)
        _ = 7 * C * ((h : ℝ) * (P q) ^ 3 + (h : ℝ) * L ^ 6) := by ring
        _ ≤ 7 * C * ((h : ℝ) * (P q) ^ 3 + Ca6 * (h : ℝ) ^ (1 + ε)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact add_le_add (le_refl _) hhL6
    have hterm3 : 6 * P q * |C3 h q|
        ≤ 6 * C * ((h : ℝ) * (P q) ^ 3 + Ca72 * (h : ℝ) ^ (1 + ε)) := by
      calc 6 * P q * |C3 h q|
          ≤ 6 * P q * (C * (h : ℝ) * L ^ 48) := by
            apply mul_le_mul_of_nonneg_left hb3 (by positivity)
        _ = 6 * C * ((h : ℝ) * (P q * L ^ 48)) := by ring
        _ ≤ 6 * C * ((h : ℝ) * ((P q) ^ 3 + L ^ 72)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left (main_PL48_le hPnn (by linarith))
              (by linarith)
        _ = 6 * C * ((h : ℝ) * (P q) ^ 3 + (h : ℝ) * L ^ 72) := by ring
        _ ≤ 6 * C * ((h : ℝ) * (P q) ^ 3 + Ca72 * (h : ℝ) ^ (1 + ε)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact add_le_add (le_refl _) hhL72
    calc |V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2|
        = |(h : ℝ) * (P q) ^ 3 + 7 * (P q) ^ 2 * C2 h q + 6 * P q * C3 h q
            + C4 h q| := by rw [hident]
      _ ≤ (h : ℝ) * (P q) ^ 3 + 7 * (P q) ^ 2 * |C2 h q|
            + 6 * P q * |C3 h q| + |C4 h q| := by
          have e1 : |(h : ℝ) * (P q) ^ 3| = (h : ℝ) * (P q) ^ 3 :=
            abs_of_nonneg (by positivity)
          have e2 : |7 * (P q) ^ 2 * C2 h q| = 7 * (P q) ^ 2 * |C2 h q| := by
            rw [abs_mul, abs_mul]
            simp [abs_of_nonneg hPnn]
          have e3 : |6 * P q * C3 h q| = 6 * P q * |C3 h q| := by
            rw [abs_mul, abs_mul]
            simp [abs_of_nonneg hPnn]
          refine le_trans (abs_add_le _ _) ?_
          refine add_le_add ?_ (le_refl _)
          refine le_trans (abs_add_le _ _) ?_
          refine add_le_add ?_ ?_
          · refine le_trans (abs_add_le _ _) ?_
            rw [e1, e2]
          · rw [e3]
      _ ≤ (h : ℝ) * (P q) ^ 3
            + 7 * C * ((h : ℝ) * (P q) ^ 3 + Ca6 * (h : ℝ) ^ (1 + ε))
            + 6 * C * ((h : ℝ) * (P q) ^ 3 + Ca72 * (h : ℝ) ^ (1 + ε))
            + C * (h : ℝ) ^ (1 + ε) := by
          exact add_le_add (add_le_add (add_le_add (le_refl _) hterm2) hterm3) hb4
      _ ≤ (1 + 13 * C + 7 * C * Ca6 + 6 * C * Ca72 + C)
            * ((h : ℝ) * (P q) ^ 3 + (h : ℝ) ^ (1 + ε)) := by
          have h1 : (0:ℝ) ≤ (h : ℝ) * (P q) ^ 3 := by positivity
          have h2 : (0:ℝ) ≤ (h : ℝ) ^ (1 + ε) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hC.le h1,
            mul_le_mul_of_nonneg_right hCa6.le h2,
            mul_le_mul_of_nonneg_right hCa72.le h2]

-- \label{cor:moments}
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem cor_moments (hHB : HeathBrownBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q h : ℕ, 1 < q → 2 ≤ h →
        |m_moment 4 q h - 3 * (m_moment 2 q h) ^ 2 / (q : ℝ)| ≤
          C * ((Nat.totient q : ℝ) * (h : ℝ) +
               (q : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) ^ 4 * (h : ℝ) ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := (thm_main hHB).2.2.2.2 ε hε
  refine ⟨C, hC, fun q h hq hh => ?_⟩
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hφ0 : (Nat.totient q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  set a : ℝ := (Nat.totient q : ℝ) / (q : ℝ) with hadef
  have ha_pos : 0 < a := by
    rw [hadef]
    positivity
  have hm : ∀ k : ℕ, m_moment k q h = (q : ℝ) * a ^ k * V_moment k q h := by
    intro k
    have hr1 : 1 < main_radical q := main_one_lt_radical hq
    have hrsf : Squarefree (main_radical q) := main_squarefree_radical q
    haveI : NeZero (main_radical q) := ⟨main_radical_ne_zero q⟩
    have hY := (lem_Y hr1 hrsf).2.2.2.2 k h (by omega)
    rw [main_m_moment_radical (by omega : 0 < q), hY,
      ← main_V_moment_radical k q h, ← main_totient_div_radical (by omega : q ≠ 0)]
    have hr0 : (main_radical q : ℝ) ≠ 0 := by
      exact_mod_cast main_radical_ne_zero q
    field_simp
    rw [hadef]
    ring
  have hdiff : m_moment 4 q h - 3 * (m_moment 2 q h) ^ 2 / (q : ℝ)
      = (q : ℝ) * a ^ 4 * (V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2) := by
    rw [hm 4, hm 2]
    field_simp
  have haP : a * P q = 1 := by
    rw [hadef]
    unfold P
    field_simp
  have hkey : (q : ℝ) * a ^ 4 * ((h : ℝ) * (P q) ^ 3)
      = (Nat.totient q : ℝ) * (h : ℝ) := by
    have hqa : (q : ℝ) * a = (Nat.totient q : ℝ) := by
      rw [hadef]
      field_simp
    calc (q : ℝ) * a ^ 4 * ((h : ℝ) * (P q) ^ 3)
        = (h : ℝ) * ((q : ℝ) * a) * (a * P q) ^ 3 := by ring
      _ = (Nat.totient q : ℝ) * (h : ℝ) := by rw [haP, hqa]; ring
  calc |m_moment 4 q h - 3 * (m_moment 2 q h) ^ 2 / (q : ℝ)|
      = (q : ℝ) * a ^ 4 * |V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2| := by
        rw [hdiff, abs_mul]
        congr 1
        exact abs_of_nonneg (by positivity)
    _ ≤ (q : ℝ) * a ^ 4 * (C * ((h : ℝ) * (P q) ^ 3 + (h : ℝ) ^ (1 + ε))) := by
        exact mul_le_mul_of_nonneg_left (hb q h hq hh) (by positivity)
    _ = C * ((Nat.totient q : ℝ) * (h : ℝ)
          + (q : ℝ) * a ^ 4 * (h : ℝ) ^ (1 + ε)) := by
        have e : (q : ℝ) * a ^ 4 * (C * ((h : ℝ) * (P q) ^ 3 + (h : ℝ) ^ (1 + ε)))
            = C * ((q : ℝ) * a ^ 4 * ((h : ℝ) * (P q) ^ 3)
              + (q : ℝ) * a ^ 4 * (h : ℝ) ^ (1 + ε)) := by ring
        rw [e, hkey]

-- \label{cor:R4}
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem cor_R4 (hHB : HeathBrownBound) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
      |R_full 4 h - 3 * (R_full 2 h) ^ 2| ≤ C * (h : ℝ) ^ (1 + ε)) ∧
    (MS04R2Asymptotic →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
        |R_full 4 h - 3 * (-(h : ℝ) * Real.log h +
          (2 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) * (h : ℝ)) ^ 2| ≤
          C * (h : ℝ) ^ ((3 : ℝ) / 2 + ε)) := by
  have hmain := thm_main hHB
  obtain ⟨Cc2, hCc2, hbC2⟩ := hmain.2.1
  obtain ⟨Cc3, hCc3, hbC3⟩ := hmain.2.2.1
  obtain ⟨Ct, hCt, htrunc⟩ := lem_trunc
  have hfirst : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
      |R_full 4 h - 3 * (R_full 2 h) ^ 2| ≤ C * (h : ℝ) ^ (1 + ε) := by
    intro ε hε
    obtain ⟨Cc4, hCc4, hbC4⟩ := hmain.2.2.2.1 ε hε
    obtain ⟨Ca48, hCa48, ha48⟩ := main_log_pow_le_rpow ε hε 48
    obtain ⟨Ca49, hCa49, ha49⟩ := main_log_pow_le_rpow ε hε 49
    refine ⟨Cc4 + 12 * (Cc3 + 6 * Cc2 + 4) * Ca48 + 36 * (Cc2 + 1) * Ca48
        + 6 + Ct * Ca48 + 3 * Ct * (2 * Cc2 + 2 + Ct) * Ca49,
      by positivity, fun h hh => ?_⟩
    set L : ℝ := 1 + Real.log h with hLdef
    set q0 : ℕ := primorial (h ^ 5) with hq0def
    have hhR : (2:ℝ) ≤ h := by exact_mod_cast hh
    have hlog : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
    have hL1 : (1:ℝ) ≤ L := by rw [hLdef]; linarith
    have hq0 : 1 < q0 := main_one_lt_primorial hh
    have hLmono : ∀ m n : ℕ, m ≤ n → L ^ m ≤ L ^ n :=
      fun m n hmn => pow_le_pow_right₀ hL1 hmn
    have hhL48 : (h : ℝ) * L ^ 48 ≤ Ca48 * (h : ℝ) ^ (1 + ε) := by
      calc (h : ℝ) * L ^ 48 ≤ (h : ℝ) * (Ca48 * (h : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left (ha48 h hh) (by linarith)
        _ = Ca48 * ((h : ℝ) * (h : ℝ) ^ ε) := by ring
        _ = Ca48 * (h : ℝ) ^ (1 + ε) := by
            congr 1
            rw [Real.rpow_add (by linarith : (0:ℝ) < h), Real.rpow_one]
    have hh_le : (h : ℝ) ≤ (h : ℝ) ^ (1 + ε) := by
      calc (h : ℝ) = (h : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ (h : ℝ) ^ (1 + ε) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hR2q0 : |R_q 2 h q0| ≤ (Cc2 + 1) * (h : ℝ) * L ^ 2 := by
      have heq : R_q 2 h q0 = C2 h q0 + (h : ℝ) := by unfold C2; ring
      rw [heq]
      calc |C2 h q0 + (h : ℝ)| ≤ |C2 h q0| + |(h : ℝ)| := abs_add_le _ _
        _ ≤ Cc2 * (h : ℝ) * L ^ 2 + (h : ℝ) * L ^ 2 := by
            apply add_le_add (hbC2 q0 h hq0 hh)
            rw [abs_of_pos (by linarith : (0:ℝ) < h)]
            calc (h : ℝ) = (h : ℝ) * 1 := by ring
              _ ≤ (h : ℝ) * L ^ 2 :=
                  mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by linarith)
        _ = (Cc2 + 1) * (h : ℝ) * L ^ 2 := by ring
    have hR3q0 : |R_q 3 h q0| ≤ (Cc3 + 6 * Cc2 + 4) * (h : ℝ) * L ^ 48 := by
      have heq : R_q 3 h q0 = C3 h q0 + 6 * C2 h q0 + 4 * (h : ℝ) := by
        unfold C3 C2; ring
      rw [heq]
      calc |C3 h q0 + 6 * C2 h q0 + 4 * (h : ℝ)|
          ≤ |C3 h q0| + 6 * |C2 h q0| + 4 * (h : ℝ) := by
            refine le_trans (abs_add_le _ _) ?_
            refine add_le_add ?_ ?_
            · refine le_trans (abs_add_le _ _) ?_
              refine add_le_add (le_refl _) ?_
              rw [abs_mul]
              norm_num
            · rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < h)]
              norm_num
        _ ≤ Cc3 * (h : ℝ) * L ^ 48 + 6 * (Cc2 * (h : ℝ) * L ^ 48)
              + 4 * ((h : ℝ) * L ^ 48) := by
            refine add_le_add (add_le_add (hbC3 q0 h hq0 hh) ?_) ?_
            · apply mul_le_mul_of_nonneg_left _ (by norm_num)
              calc |C2 h q0| ≤ Cc2 * (h : ℝ) * L ^ 2 := hbC2 q0 h hq0 hh
                _ ≤ Cc2 * (h : ℝ) * L ^ 48 := by
                    apply mul_le_mul_of_nonneg_left (hLmono 2 48 (by norm_num))
                    positivity
            · calc 4 * (h : ℝ) = 4 * ((h : ℝ) * 1) := by ring
                _ ≤ 4 * ((h : ℝ) * L ^ 48) := by
                    apply mul_le_mul_of_nonneg_left _ (by norm_num)
                    exact mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by linarith)
        _ = (Cc3 + 6 * Cc2 + 4) * (h : ℝ) * L ^ 48 := by ring
    have hR4q0 : |R_q 4 h q0 - 3 * (R_q 2 h q0) ^ 2|
        ≤ Cc4 * (h : ℝ) ^ (1 + ε)
          + 12 * (Cc3 + 6 * Cc2 + 4) * Ca48 * (h : ℝ) ^ (1 + ε)
          + 36 * (Cc2 + 1) * Ca48 * (h : ℝ) ^ (1 + ε)
          + 6 * (h : ℝ) ^ (1 + ε) := by
      have heq : R_q 4 h q0 - 3 * (R_q 2 h q0) ^ 2
          = C4 h q0 + 12 * R_q 3 h q0 - 36 * R_q 2 h q0 + 6 * (h : ℝ) := by
        unfold C4; ring
      rw [heq]
      calc |C4 h q0 + 12 * R_q 3 h q0 - 36 * R_q 2 h q0 + 6 * (h : ℝ)|
          ≤ |C4 h q0| + 12 * |R_q 3 h q0| + 36 * |R_q 2 h q0|
              + 6 * (h : ℝ) := by
            refine le_trans (abs_add_le _ _) ?_
            refine add_le_add ?_ ?_
            · refine le_trans (abs_sub _ _) ?_
              refine add_le_add ?_ ?_
              · refine le_trans (abs_add_le _ _) ?_
                refine add_le_add (le_refl _) ?_
                rw [abs_mul]; norm_num
              · rw [abs_mul]; norm_num
            · rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < h)]; norm_num
        _ ≤ Cc4 * (h : ℝ) ^ (1 + ε)
              + 12 * ((Cc3 + 6 * Cc2 + 4) * Ca48 * (h : ℝ) ^ (1 + ε))
              + 36 * ((Cc2 + 1) * Ca48 * (h : ℝ) ^ (1 + ε))
              + 6 * (h : ℝ) ^ (1 + ε) := by
            refine add_le_add (add_le_add (add_le_add (hbC4 q0 h hq0 hh) ?_) ?_) ?_
            · calc 12 * |R_q 3 h q0|
                  ≤ 12 * ((Cc3 + 6 * Cc2 + 4) * ((h : ℝ) * L ^ 48)) := by
                    apply mul_le_mul_of_nonneg_left _ (by norm_num)
                    calc |R_q 3 h q0| ≤ (Cc3 + 6 * Cc2 + 4) * (h : ℝ) * L ^ 48 :=
                          hR3q0
                      _ = (Cc3 + 6 * Cc2 + 4) * ((h : ℝ) * L ^ 48) := by ring
                _ ≤ 12 * ((Cc3 + 6 * Cc2 + 4) * (Ca48 * (h : ℝ) ^ (1 + ε))) := by
                    apply mul_le_mul_of_nonneg_left _ (by norm_num)
                    exact mul_le_mul_of_nonneg_left hhL48 (by positivity)
                _ = 12 * ((Cc3 + 6 * Cc2 + 4) * Ca48 * (h : ℝ) ^ (1 + ε)) := by ring
            · calc 36 * |R_q 2 h q0|
                  ≤ 36 * ((Cc2 + 1) * ((h : ℝ) * L ^ 48)) := by
                    apply mul_le_mul_of_nonneg_left _ (by norm_num)
                    calc |R_q 2 h q0| ≤ (Cc2 + 1) * (h : ℝ) * L ^ 2 := hR2q0
                      _ ≤ (Cc2 + 1) * (h : ℝ) * L ^ 48 := by
                          apply mul_le_mul_of_nonneg_left (hLmono 2 48 (by norm_num))
                          positivity
                      _ = (Cc2 + 1) * ((h : ℝ) * L ^ 48) := by ring
                _ ≤ 36 * ((Cc2 + 1) * (Ca48 * (h : ℝ) ^ (1 + ε))) := by
                    apply mul_le_mul_of_nonneg_left _ (by norm_num)
                    exact mul_le_mul_of_nonneg_left hhL48 (by positivity)
                _ = 36 * ((Cc2 + 1) * Ca48 * (h : ℝ) ^ (1 + ε)) := by ring
            · exact mul_le_mul_of_nonneg_left hh_le (by norm_num)
        _ = Cc4 * (h : ℝ) ^ (1 + ε)
              + 12 * (Cc3 + 6 * Cc2 + 4) * Ca48 * (h : ℝ) ^ (1 + ε)
              + 36 * (Cc2 + 1) * Ca48 * (h : ℝ) ^ (1 + ε)
              + 6 * (h : ℝ) ^ (1 + ε) := by ring
    have hΔfull : ∀ k : ℕ, k = 2 ∨ k = 4 →
        |R_full k h - R_q k h q0| ≤ Ct * L ^ 48 := by
      intro k hk
      have hk' : k ∈ ({2, 3, 4} : Finset ℕ) := by
        rcases hk with rfl | rfl <;> simp
      have htr := (htrunc h hh k hk').2.2
      have hz : (h : ℝ) ^ ((k : ℤ) - 5) ≤ 1 := by
        rcases hk with rfl | rfl
        · have e : (((2 : ℕ) : ℤ) - 5) = -((3 : ℕ) : ℤ) := by norm_num
          rw [e, zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1:ℝ) ≤ h))
        · have e : (((4 : ℕ) : ℤ) - 5) = -((1 : ℕ) : ℤ) := by norm_num
          rw [e, zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1:ℝ) ≤ h))
      calc |R_full k h - R_q k h q0|
          ≤ Ct * (h : ℝ) ^ ((k : ℤ) - 5) * L ^ (k - 1) := htr
        _ ≤ Ct * L ^ 48 := by
            have h1 : Ct * (h : ℝ) ^ ((k : ℤ) - 5) ≤ Ct := by
              calc Ct * (h : ℝ) ^ ((k : ℤ) - 5) ≤ Ct * 1 :=
                    mul_le_mul_of_nonneg_left hz hCt.le
                _ = Ct := mul_one Ct
            have h2 : L ^ (k - 1) ≤ L ^ 48 := by
              apply hLmono
              rcases hk with rfl | rfl <;> norm_num
            exact mul_le_mul h1 h2 (by positivity) hCt.le
    have hΔ4 : |R_full 4 h - R_q 4 h q0| ≤ Ct * Ca48 * (h : ℝ) ^ (1 + ε) := by
      calc |R_full 4 h - R_q 4 h q0| ≤ Ct * L ^ 48 := hΔfull 4 (Or.inr rfl)
        _ ≤ Ct * (Ca48 * (h : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left (ha48 h hh) hCt.le
        _ ≤ Ct * Ca48 * (h : ℝ) ^ (1 + ε) := by
            have h1 : (h : ℝ) ^ ε ≤ (h : ℝ) ^ (1 + ε) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            calc Ct * (Ca48 * (h : ℝ) ^ ε)
                ≤ Ct * (Ca48 * (h : ℝ) ^ (1 + ε)) := by
                  apply mul_le_mul_of_nonneg_left _ hCt.le
                  exact mul_le_mul_of_nonneg_left h1 hCa48.le
              _ = Ct * Ca48 * (h : ℝ) ^ (1 + ε) := by ring
    have hsum : |R_full 2 h + R_q 2 h q0|
        ≤ (2 * Cc2 + 2 + Ct) * (h : ℝ) * L ^ 48 := by
      have heq : R_full 2 h + R_q 2 h q0
          = 2 * R_q 2 h q0 + (R_full 2 h - R_q 2 h q0) := by ring
      rw [heq]
      calc |2 * R_q 2 h q0 + (R_full 2 h - R_q 2 h q0)|
          ≤ 2 * |R_q 2 h q0| + |R_full 2 h - R_q 2 h q0| := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul]; norm_num
        _ ≤ 2 * ((Cc2 + 1) * (h : ℝ) * L ^ 48) + Ct * ((h : ℝ) * L ^ 48) := by
            refine add_le_add ?_ ?_
            · apply mul_le_mul_of_nonneg_left _ (by norm_num)
              calc |R_q 2 h q0| ≤ (Cc2 + 1) * (h : ℝ) * L ^ 2 := hR2q0
                _ ≤ (Cc2 + 1) * (h : ℝ) * L ^ 48 := by
                    apply mul_le_mul_of_nonneg_left (hLmono 2 48 (by norm_num))
                    positivity
            · calc |R_full 2 h - R_q 2 h q0| ≤ Ct * L ^ 48 :=
                    hΔfull 2 (Or.inl rfl)
                _ ≤ Ct * ((h : ℝ) * L ^ 48) := by
                    apply mul_le_mul_of_nonneg_left _ hCt.le
                    calc L ^ 48 = 1 * L ^ 48 := by ring
                      _ ≤ (h : ℝ) * L ^ 48 := by
                          apply mul_le_mul_of_nonneg_right _ (by positivity)
                          linarith
        _ = (2 * Cc2 + 2 + Ct) * (h : ℝ) * L ^ 48 := by ring
    have hprod : 3 * |R_full 2 h - R_q 2 h q0| * |R_full 2 h + R_q 2 h q0|
        ≤ 3 * Ct * (2 * Cc2 + 2 + Ct) * Ca49 * (h : ℝ) ^ (1 + ε) := by
      calc 3 * |R_full 2 h - R_q 2 h q0| * |R_full 2 h + R_q 2 h q0|
          ≤ 3 * (Ct * L) * ((2 * Cc2 + 2 + Ct) * (h : ℝ) * L ^ 48) := by
            apply mul_le_mul _ hsum (abs_nonneg _) (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have h2tr := (htrunc h hh 2 (by simp)).2.2
            have hz2 : (h : ℝ) ^ ((2 : ℤ) - 5) ≤ 1 := by
              have e : ((2 : ℤ) - 5) = -((3 : ℕ) : ℤ) := by norm_num
              rw [e, zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1:ℝ) ≤ h))
            calc |R_full 2 h - R_q 2 h q0|
                ≤ Ct * (h : ℝ) ^ ((2 : ℤ) - 5) * L ^ (2 - 1) := h2tr
              _ ≤ Ct * L := by
                  have hL1' : L ^ (2 - 1) = L := by norm_num
                  rw [hL1']
                  apply mul_le_mul_of_nonneg_right _ (by linarith [hL1])
                  calc Ct * (h : ℝ) ^ ((2 : ℤ) - 5) ≤ Ct * 1 :=
                        mul_le_mul_of_nonneg_left hz2 hCt.le
                    _ = Ct := mul_one Ct
        _ = 3 * Ct * (2 * Cc2 + 2 + Ct) * ((h : ℝ) * L ^ 49) := by
            have hL49 : L ^ 49 = L * L ^ 48 := by rw [pow_succ']
            rw [hL49]
            generalize L ^ 48 = Z
            ring
        _ ≤ 3 * Ct * (2 * Cc2 + 2 + Ct) * (Ca49 * (h : ℝ) ^ (1 + ε)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc (h : ℝ) * L ^ 49 ≤ (h : ℝ) * (Ca49 * (h : ℝ) ^ ε) :=
                  mul_le_mul_of_nonneg_left (ha49 h hh) (by linarith)
              _ = Ca49 * ((h : ℝ) * (h : ℝ) ^ ε) := by ring
              _ = Ca49 * (h : ℝ) ^ (1 + ε) := by
                  congr 1
                  rw [Real.rpow_add (by linarith : (0:ℝ) < h), Real.rpow_one]
        _ = 3 * Ct * (2 * Cc2 + 2 + Ct) * Ca49 * (h : ℝ) ^ (1 + ε) := by ring
    calc |R_full 4 h - 3 * (R_full 2 h) ^ 2|
        ≤ |R_q 4 h q0 - 3 * (R_q 2 h q0) ^ 2|
            + |R_full 4 h - R_q 4 h q0|
            + 3 * |R_full 2 h - R_q 2 h q0| * |R_full 2 h + R_q 2 h q0| := by
          have heq : R_full 4 h - 3 * (R_full 2 h) ^ 2
              = (R_q 4 h q0 - 3 * (R_q 2 h q0) ^ 2)
                + (R_full 4 h - R_q 4 h q0)
                - 3 * (R_full 2 h - R_q 2 h q0) * (R_full 2 h + R_q 2 h q0) := by
            ring
          rw [heq]
          refine le_trans (abs_sub _ _) ?_
          refine add_le_add ?_ ?_
          · exact abs_add_le _ _
          · rw [abs_mul, abs_mul]
            norm_num
      _ ≤ (Cc4 + 12 * (Cc3 + 6 * Cc2 + 4) * Ca48 + 36 * (Cc2 + 1) * Ca48
            + 6 + Ct * Ca48 + 3 * Ct * (2 * Cc2 + 2 + Ct) * Ca49)
            * (h : ℝ) ^ (1 + ε) := by
          have h2 : (0:ℝ) ≤ (h : ℝ) ^ (1 + ε) := by positivity
          nlinarith [hR4q0, hΔ4, hprod, h2]
  refine ⟨hfirst, fun hMS ε hε => ?_⟩
  obtain ⟨C1, hC1, hb1⟩ := hfirst (ε + 1 / 2) (by linarith)
  obtain ⟨Cm, hCm, hbMS⟩ := hMS (ε / 2) (by linarith)
  obtain ⟨Ca, hCa, ha⟩ := main_log_pow_le_rpow (ε / 2) (by linarith) 1
  set K0 : ℝ := 1 + |2 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)|
    with hK0def
  refine ⟨C1 + 3 * Cm ^ 2 + 6 * Cm * K0 * Ca, by positivity, fun h hh => ?_⟩
  set L : ℝ := 1 + Real.log h with hLdef
  set Ah : ℝ := -(h : ℝ) * Real.log h
    + (2 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) * (h : ℝ)
    with hAhdef
  have hhR : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hlog : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  have hL1 : (1:ℝ) ≤ L := by rw [hLdef]; linarith
  have hAh : |Ah| ≤ K0 * (h : ℝ) * L := by
    calc |Ah| ≤ (h : ℝ) * Real.log h
          + |2 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)| * (h : ℝ) := by
          refine le_trans (abs_add_le _ _) ?_
          refine add_le_add ?_ ?_
          · rw [abs_mul, abs_neg, abs_of_pos (by linarith : (0:ℝ) < h),
              abs_of_nonneg hlog]
          · rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < h)]
      _ ≤ K0 * (h : ℝ) * L := by
          have h1 : Real.log h ≤ L := by rw [hLdef]; linarith
          have h2 : (1:ℝ) ≤ L := hL1
          have h3 : (0:ℝ) ≤ |2 - Real.eulerMascheroniConstant
              - Real.log (2 * Real.pi)| := abs_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ h),
            mul_le_mul_of_nonneg_left h2 (by positivity :
              (0:ℝ) ≤ |2 - Real.eulerMascheroniConstant
                - Real.log (2 * Real.pi)| * (h : ℝ))]
  have hdiffMS : |R_full 2 h - Ah| ≤ Cm * (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) :=
    hbMS h hh
  have hsumMS : |R_full 2 h + Ah|
      ≤ Cm * (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) + 2 * K0 * (h : ℝ) * L := by
    have heq : R_full 2 h + Ah = (R_full 2 h - Ah) + 2 * Ah := by ring
    rw [heq]
    calc |(R_full 2 h - Ah) + 2 * Ah|
        ≤ |R_full 2 h - Ah| + 2 * |Ah| := by
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul]; norm_num
      _ ≤ Cm * (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) + 2 * (K0 * (h : ℝ) * L) :=
          add_le_add hdiffMS (mul_le_mul_of_nonneg_left hAh (by norm_num))
      _ = Cm * (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) + 2 * K0 * (h : ℝ) * L := by ring
  have hprodMS : 3 * |R_full 2 h - Ah| * |R_full 2 h + Ah|
      ≤ 3 * Cm ^ 2 * (h : ℝ) ^ ((3 : ℝ) / 2 + ε)
        + 6 * Cm * K0 * Ca * (h : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
    have hr1 : (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2)
        * (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) = (h : ℝ) ^ (1 + ε) := by
      rw [← Real.rpow_add (by linarith : (0:ℝ) < h)]
      congr 1
      ring
    have hr2 : (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) * (h : ℝ)
        = (h : ℝ) ^ ((3 : ℝ) / 2 + ε / 2) := by
      calc (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) * (h : ℝ)
          = (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) * (h : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (h : ℝ) ^ ((3 : ℝ) / 2 + ε / 2) := by
            rw [← Real.rpow_add (by linarith : (0:ℝ) < h)]
            congr 1
            ring
    have hmono : (h : ℝ) ^ (1 + ε) ≤ (h : ℝ) ^ ((3 : ℝ) / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc 3 * |R_full 2 h - Ah| * |R_full 2 h + Ah|
        ≤ 3 * (Cm * (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2))
            * (Cm * (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) + 2 * K0 * (h : ℝ) * L) := by
          apply mul_le_mul _ hsumMS (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hdiffMS (by norm_num)
      _ = 3 * Cm ^ 2 * ((h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2)
              * (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2))
            + 6 * Cm * K0 * ((h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) * (h : ℝ) * L) := by
          ring
      _ ≤ 3 * Cm ^ 2 * (h : ℝ) ^ ((3 : ℝ) / 2 + ε)
            + 6 * Cm * K0 * Ca * (h : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
          refine add_le_add ?_ ?_
          · rw [hr1]
            exact mul_le_mul_of_nonneg_left hmono (by positivity)
          · have hLle : L ≤ Ca * (h : ℝ) ^ (ε / 2) := by
              have h := ha h hh
              simpa using h
            calc 6 * Cm * K0 * ((h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) * (h : ℝ) * L)
                ≤ 6 * Cm * K0
                    * ((h : ℝ) ^ ((3 : ℝ) / 2 + ε / 2) * (Ca * (h : ℝ) ^ (ε / 2))) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  calc (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) * (h : ℝ) * L
                      = (h : ℝ) ^ ((3 : ℝ) / 2 + ε / 2) * L := by
                        rw [← hr2]
                    _ ≤ (h : ℝ) ^ ((3 : ℝ) / 2 + ε / 2)
                          * (Ca * (h : ℝ) ^ (ε / 2)) :=
                        mul_le_mul_of_nonneg_left hLle (by positivity)
              _ = 6 * Cm * K0 * Ca
                    * ((h : ℝ) ^ ((3 : ℝ) / 2 + ε / 2) * (h : ℝ) ^ (ε / 2)) := by
                  ring
              _ = 6 * Cm * K0 * Ca * (h : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
                  congr 1
                  rw [← Real.rpow_add (by linarith : (0:ℝ) < h)]
                  congr 1
                  ring
  calc |R_full 4 h - 3 * Ah ^ 2|
      ≤ |R_full 4 h - 3 * (R_full 2 h) ^ 2|
          + 3 * |R_full 2 h - Ah| * |R_full 2 h + Ah| := by
        have heq : R_full 4 h - 3 * Ah ^ 2
            = (R_full 4 h - 3 * (R_full 2 h) ^ 2)
              + 3 * (R_full 2 h - Ah) * (R_full 2 h + Ah) := by ring
        rw [heq]
        refine le_trans (abs_add_le _ _) ?_
        refine add_le_add (le_refl _) ?_
        rw [abs_mul, abs_mul]
        norm_num
    _ ≤ C1 * (h : ℝ) ^ ((3 : ℝ) / 2 + ε)
          + (3 * Cm ^ 2 * (h : ℝ) ^ ((3 : ℝ) / 2 + ε)
            + 6 * Cm * K0 * Ca * (h : ℝ) ^ ((3 : ℝ) / 2 + ε)) := by
        refine add_le_add ?_ hprodMS
        have h := hb1 h hh
        have e : (1 : ℝ) + (ε + 1 / 2) = (3 : ℝ) / 2 + ε := by ring
        rwa [e] at h
    _ = (C1 + 3 * Cm ^ 2 + 6 * Cm * K0 * Ca)
          * (h : ℝ) ^ ((3 : ℝ) / 2 + ε) := by ring


/-! ## The sum (1.1) is real -/

/-- For `q > 1` and `h ≥ 1` the sum (1.1), `V_moment_C k q h`, is real: it is equal to its real
part `V_moment k q h`. So nothing is lost when the statements are written with
`V_moment`. -/
theorem V_moment_C_eq_ofReal {q : ℕ} (hq : 1 < q) (k : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    V_moment_C k q h = ((V_moment k q h : ℝ) : ℂ) := by
  have hr1 : 1 < main_radical q := main_one_lt_radical hq
  have hrsf : Squarefree (main_radical q) := main_squarefree_radical q
  have : NeZero (main_radical q) := ⟨main_radical_ne_zero q⟩
  have hY := (lem_Y hr1 hrsf).2.2.1 k h hh
  unfold V_moment
  rw [main_V_moment_C_radical, hY, Complex.ofReal_re]

end FourthMomentZ
