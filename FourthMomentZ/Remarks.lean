import FourthMomentZ.Defs
import FourthMomentZ.SingularSeriesR4
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Optimality Remarks (Section 10 / `sec:remarks`)

Contains Remark 10.3 (`rem_prime`, at the end of the file) and the 2 optimality propositions from Section 10:
- `prop_P3` (\label{prop:P3})
- `prop_sharph` (\label{prop:sharph})
-/

open scoped BigOperators

namespace FourthMomentZ

/-! ## CRT joint-indicator expectation
The five lemmas of this section have counterparts in the file `SingularSeriesR4.lean`
(`ssr4_expect_indicator` and its private helpers), with the prefix `ssr4_` in place of `rm_`; those are private there. -/

/-- Product of `0/1` indicators. -/
private theorem rm_prod_indicator {ι : Type*} (s : Finset ι) (p : ι → Prop)
    [DecidablePred p] :
    (∏ i ∈ s, (if p i then (1 : ℝ) else 0)) = if (∀ i ∈ s, p i) then 1 else 0 := by
  by_cases h : ∀ i ∈ s, p i
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i hi => if_pos (h i hi))
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, hpi⟩ := h
    exact Finset.prod_eq_zero hi (if_neg hpi)

/-- `gcd(t, q) = 1` iff no prime factor of `q` divides `t`. -/
private theorem rm_gcd_eq_one_iff {q : ℕ} (hq : q ≠ 0) (t : ℤ) :
    Int.gcd t q = 1 ↔ ∀ p ∈ q.primeFactors, ¬ ((p : ℤ) ∣ t) := by
  constructor
  · intro h p hp hpd
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpdq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    have : p ∣ Int.gcd t q := by
      rw [Int.gcd_def]
      apply Nat.dvd_gcd _ hpdq
      exact Int.natCast_dvd.mp (by simpa using hpd)
    rw [h] at this
    exact hpp.not_dvd_one this
  · intro h
    by_contra hne
    have hg0 : Int.gcd t q ≠ 0 := by
      rw [Int.gcd_def]
      simp [Nat.gcd_eq_zero_iff, hq]
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show Int.gcd t q ≠ 1 from hne)
    have hpd' : p ∣ Nat.gcd t.natAbs q := by
      have h := hpd
      rw [Int.gcd_def] at h
      simpa using h
    have hpdq : p ∣ q := hpd'.trans (Nat.gcd_dvd_right _ _)
    have hpq : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdq, hq⟩
    apply h p hpq
    have hpdt : p ∣ t.natAbs := hpd'.trans (Nat.gcd_dvd_left _ _)
    exact Int.natCast_dvd.mpr hpdt

/-- The CRT coordinate condition: `p ∣ n + d` iff the `p`-coordinate of `n`
equals `-d` in `ZMod p` (written in `ZMod (p ^ factorization)`). -/
private theorem rm_crt_add_eq_zero_iff {q : ℕ} [NeZero q] (hsf : Squarefree q)
    (n : ZMod q) (d : ℤ) (p : q.primeFactors) :
    crt n p + (d : ZMod ((p : ℕ) ^ (q.factorization p))) = 0 ↔ ((p : ℕ) : ℤ) ∣ ((n.val : ℤ) + d) := by
  have hn : crt n p = ((n.val : ℤ) : ZMod ((p : ℕ) ^ (q.factorization p))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val n]
    rw [crt_natCast]
    push_cast
    rfl
  rw [hn, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd,
    pow_factorization_eq_self hsf p]

/-- Local count: number of residues mod `p` avoiding `-d_i`, `i ∈ J`. -/
private theorem rm_local_count {q k : ℕ} [NeZero q] (hsf : Squarefree q)
    (d : Fin k → ℤ) (J : Finset (Fin k)) (p : q.primeFactors) :
    (∑ a : ZMod ((p : ℕ) ^ (q.factorization p)),
      ∏ i ∈ J, (if a + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0 then (0 : ℝ) else 1))
      = (p : ℝ) - (nu_p_tuple (p : ℕ) d J : ℝ) := by
  haveI : NeZero (p : ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.2).pos.ne'⟩
  -- Transport the sum along `ZMod (p ^ factorization) ≃+* ZMod p`.
  have htransport : (∑ a : ZMod ((p : ℕ) ^ (q.factorization p)),
        ∏ i ∈ J, (if a + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
          then (0 : ℝ) else 1))
      = ∑ a : ZMod (p : ℕ),
          ∏ i ∈ J, (if a + (d i : ZMod (p : ℕ)) = 0 then (0 : ℝ) else 1) := by
    set e := ZMod.ringEquivCongr (pow_factorization_eq_self hsf p) with he
    have h1 : ∀ a : ZMod ((p : ℕ) ^ (q.factorization p)),
        (∏ i ∈ J, (if a + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
            then (0 : ℝ) else 1))
          = ∏ i ∈ J, (if e a + (d i : ZMod (p : ℕ)) = 0 then (0 : ℝ) else 1) := by
      intro a
      apply Finset.prod_congr rfl
      intro i _
      have hcond : (a + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0)
          ↔ (e a + (d i : ZMod (p : ℕ)) = 0) := by
        have hmap : e (a + (d i : ZMod ((p : ℕ) ^ (q.factorization p))))
            = e a + (d i : ZMod (p : ℕ)) := by
          rw [map_add, ZMod.ringEquivCongr_intCast]
        constructor
        · intro h
          rw [← hmap, h, _root_.map_zero]
        · intro h
          have : e (a + (d i : ZMod ((p : ℕ) ^ (q.factorization p)))) = 0 := by
            rw [hmap]; exact h
          exact (map_eq_zero_iff e e.injective).mp this
      by_cases h : a + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
      · rw [if_pos h, if_pos (hcond.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hcond.mpr h'))]
    rw [Finset.sum_congr rfl (fun a _ => h1 a)]
    exact Equiv.sum_comp e.toEquiv
      (fun a : ZMod (p : ℕ) =>
        ∏ i ∈ J, (if a + (d i : ZMod (p : ℕ)) = 0 then (0 : ℝ) else 1))
  rw [htransport]
  have hsum : (∑ a : ZMod (p : ℕ),
        ∏ i ∈ J, (if a + (d i : ZMod (p : ℕ)) = 0 then (0 : ℝ) else 1))
      = ((Finset.univ \ J.image (fun i => -(d i : ZMod (p : ℕ)))).card : ℝ) := by
    have hpoint : ∀ a : ZMod (p : ℕ),
        (∏ i ∈ J, (if a + (d i : ZMod (p : ℕ)) = 0 then (0 : ℝ) else 1))
          = if a ∈ J.image (fun i => -(d i : ZMod (p : ℕ))) then 0 else 1 := by
      intro a
      by_cases ha : a ∈ J.image (fun i => -(d i : ZMod (p : ℕ)))
      · rw [if_pos ha]
        obtain ⟨i, hiJ, hi⟩ := Finset.mem_image.mp ha
        have hzero : a + (d i : ZMod (p : ℕ)) = 0 := by rw [← hi]; simp
        exact Finset.prod_eq_zero hiJ (if_pos hzero)
      · rw [if_neg ha]
        apply Finset.prod_eq_one
        intro i hiJ
        rw [if_neg]
        intro hzero
        apply ha
        rw [Finset.mem_image]
        exact ⟨i, hiJ, (eq_neg_of_add_eq_zero_left hzero).symm⟩
    rw [Finset.sum_congr rfl (fun a _ => hpoint a)]
    have hfilter : Finset.univ.filter
          (fun a : ZMod (p : ℕ) => a ∉ J.image (fun i => -(d i : ZMod (p : ℕ))))
        = Finset.univ \ J.image (fun i => -(d i : ZMod (p : ℕ))) := by
      ext a
      simp [Finset.mem_sdiff]
    have hsum2 : (∑ a : ZMod (p : ℕ),
          if a ∈ J.image (fun i => -(d i : ZMod (p : ℕ))) then (0 : ℝ) else 1)
        = ∑ a ∈ Finset.univ.filter
            (fun a : ZMod (p : ℕ) => a ∉ J.image (fun i => -(d i : ZMod (p : ℕ)))),
            (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ J.image (fun i => -(d i : ZMod (p : ℕ))) <;> simp [ha]
    rw [hsum2, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
  have hcard : (J.image (fun i => -(d i : ZMod (p : ℕ)))).card = nu_p_tuple (p : ℕ) d J := by
    unfold nu_p_tuple
    have himage : J.image (fun i => -(d i : ZMod (p : ℕ)))
        = (J.image (fun i => (d i : ZMod (p : ℕ)))).image Neg.neg := by
      rw [Finset.image_image]
      rfl
    rw [himage, Finset.card_image_of_injective]
    intro a b h
    exact neg_inj.mp h
  rw [hcard]
  have hle : nu_p_tuple (p : ℕ) d J ≤ (p : ℕ) := by
    unfold nu_p_tuple
    calc (J.image (fun i => (d i : ZMod (p : ℕ)))).card
        ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = (p : ℕ) := by rw [Finset.card_univ, ZMod.card]
  rw [Nat.cast_sub hle]

/-- Expectation of a product of coprimality indicators (CRT). -/
private theorem rm_expect_indicator {q k : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (d : Fin k → ℤ) (J : Finset (Fin k)) :
    E_unif q (fun n => ∏ i ∈ J,
        (if Int.gcd ((n.val : ℤ) + d i) q = 1 then (1 : ℝ) else 0))
      = ∏ p ∈ q.primeFactors, (1 - (nu_p_tuple p d J : ℝ) / (p : ℝ)) := by
  have hq0 : q ≠ 0 := by omega
  -- Rewrite the summand as a product of local factors.
  have hsummand : ∀ n : ZMod q,
      (∏ i ∈ J, (if Int.gcd ((n.val : ℤ) + d i) q = 1 then (1 : ℝ) else 0))
        = ∏ p : q.primeFactors, ∏ i ∈ J,
            (if crt n p + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
              then (0 : ℝ) else 1) := by
    intro n
    have hL : (∏ i ∈ J, (if Int.gcd ((n.val : ℤ) + d i) q = 1 then (1 : ℝ) else 0))
        = if (∀ i ∈ J, ∀ p ∈ q.primeFactors, ¬ (((p : ℕ) : ℤ) ∣ ((n.val : ℤ) + d i)))
            then 1 else 0 := by
      rw [rm_prod_indicator]
      congr 1
      apply propext
      constructor
      · intro h i hi p hp
        exact (rm_gcd_eq_one_iff hq0 _).mp (h i hi) p hp
      · intro h i hi
        exact (rm_gcd_eq_one_iff hq0 _).mpr (fun p hp => h i hi p hp)
    have hR : (∏ p : q.primeFactors, ∏ i ∈ J,
            (if crt n p + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
              then (0 : ℝ) else 1))
        = if (∀ i ∈ J, ∀ p ∈ q.primeFactors, ¬ (((p : ℕ) : ℤ) ∣ ((n.val : ℤ) + d i)))
            then 1 else 0 := by
      rw [Finset.prod_comm]
      -- now product over i of product over p; each inner factor is 0/1
      have h1 : ∀ i : Fin k,
          (∏ p : q.primeFactors,
            (if crt n p + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
              then (0 : ℝ) else 1))
          = if (∀ p ∈ q.primeFactors, ¬ (((p : ℕ) : ℤ) ∣ ((n.val : ℤ) + d i)))
              then 1 else 0 := by
        intro i
        by_cases h : ∀ p ∈ q.primeFactors, ¬ (((p : ℕ) : ℤ) ∣ ((n.val : ℤ) + d i))
        · rw [if_pos h]
          apply Finset.prod_eq_one
          intro p _
          rw [if_neg]
          rw [rm_crt_add_eq_zero_iff hsf n (d i) p]
          exact h (p : ℕ) p.2
        · rw [if_neg h]
          push Not at h
          obtain ⟨p, hp, hpd⟩ := h
          apply Finset.prod_eq_zero (Finset.mem_univ ⟨p, hp⟩)
          rw [if_pos]
          rw [rm_crt_add_eq_zero_iff hsf n (d i) ⟨p, hp⟩]
          exact hpd
      rw [Finset.prod_congr rfl (fun i _ => h1 i)]
      by_cases h : ∀ i ∈ J, ∀ p ∈ q.primeFactors,
          ¬ (((p : ℕ) : ℤ) ∣ ((n.val : ℤ) + d i))
      · rw [if_pos h]
        exact Finset.prod_eq_one (fun i hi => if_pos (h i hi))
      · rw [if_neg h]
        push Not at h
        obtain ⟨i, hi, hpi⟩ := h
        refine Finset.prod_eq_zero hi (if_neg ?_)
        intro hall
        obtain ⟨p, hp, hpd⟩ := hpi
        exact hall p hp hpd
    rw [hL, hR]
  unfold E_unif
  rw [Finset.sum_congr rfl (fun n _ => hsummand n)]
  -- CRT factorisation of the sum.
  have hfact : (∑ n : ZMod q, ∏ p : q.primeFactors, ∏ i ∈ J,
        (if crt n p + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
          then (0 : ℝ) else 1))
      = ∏ p : q.primeFactors, ∑ a : ZMod ((p : ℕ) ^ (q.factorization p)),
          ∏ i ∈ J, (if a + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
            then (0 : ℝ) else 1) := by
    have hbij := Equiv.sum_comp (ZMod.equivPi q hq0).toEquiv
      (fun f => ∏ p : q.primeFactors, ∏ i ∈ J,
        (if f p + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
          then (0 : ℝ) else 1))
    rw [show (∑ n : ZMod q, ∏ p : q.primeFactors, ∏ i ∈ J,
          (if crt n p + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
            then (0 : ℝ) else 1))
        = ∑ n : ZMod q, ∏ p : q.primeFactors, ∏ i ∈ J,
          (if (ZMod.equivPi q hq0).toEquiv n p
              + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
            then (0 : ℝ) else 1) from rfl, hbij]
    exact (Fintype.prod_sum (fun (p : q.primeFactors)
        (a : ZMod ((p : ℕ) ^ (q.factorization p))) => ∏ i ∈ J,
      (if a + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
        then (0 : ℝ) else 1))).symm
  rw [hfact]
  rw [show (∏ p : q.primeFactors, ∑ a : ZMod ((p : ℕ) ^ (q.factorization p)),
        ∏ i ∈ J, (if a + (d i : ZMod ((p : ℕ) ^ (q.factorization p))) = 0
          then (0 : ℝ) else 1))
      = ∏ p : q.primeFactors, ((p : ℝ) - (nu_p_tuple (p : ℕ) d J : ℝ)) from
    Finset.prod_congr rfl (fun p _ => rm_local_count hsf d J p)]
  -- (1/q) * ∏ (p - ν) = ∏ (1 - ν/p), using q = ∏ p.
  rw [Finset.prod_coe_sort q.primeFactors
    (fun p : ℕ => (p : ℝ) - (nu_p_tuple p d J : ℝ))]
  have hqprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hsf).symm
  rw [hqprod, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := prime_ge_two hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  field_simp

/-! ## Helpers for Section 10: the random variable `X` and factorial moments -/

/-- Indicator that `n + d` is prime to `q`. -/
private noncomputable def rmInd (q : ℕ) (d : ℤ) (n : ZMod q) : ℝ :=
  if Int.gcd ((n.val : ℤ) + d) q = 1 then 1 else 0

/-- `X = #{d ∈ [1,h] : (n+d, q) = 1}` as a real-valued random variable. -/
private noncomputable def rmX (q h : ℕ) (n : ZMod q) : ℝ :=
  ∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), rmInd q d n

/-- Factorial moment `f_j = E[(X)_j]`, `(X)_j = X(X-1)⋯(X-j+1)`. -/
private noncomputable def rmF (q h j : ℕ) [NeZero q] : ℝ :=
  E_unif q (fun n => ∏ t ∈ Finset.range j, (rmX q h n - (t : ℝ)))

private theorem rmInd_nonneg (q : ℕ) (d : ℤ) (n : ZMod q) : 0 ≤ rmInd q d n := by
  unfold rmInd; split <;> norm_num

private theorem rmInd_le_one (q : ℕ) (d : ℤ) (n : ZMod q) : rmInd q d n ≤ 1 := by
  unfold rmInd; split <;> norm_num

private theorem rmX_nonneg (q h : ℕ) (n : ZMod q) : 0 ≤ rmX q h n :=
  Finset.sum_nonneg (fun d _ => rmInd_nonneg q d n)

private theorem rmX_le (q h : ℕ) (n : ZMod q) : rmX q h n ≤ (h : ℝ) := by
  unfold rmX
  calc ∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), rmInd q d n
      ≤ ∑ _d ∈ Finset.Icc (1 : ℤ) (h : ℤ), (1 : ℝ) :=
        Finset.sum_le_sum (fun d _ => rmInd_le_one q d n)
    _ = (h : ℝ) := by
        rw [Finset.sum_const, Int.card_Icc]
        simp

private theorem rmX_eq_card (q h : ℕ) (n : ZMod q) :
    rmX q h n = (((Finset.Icc (1 : ℤ) (h : ℤ)).filter
      (fun d => Int.gcd ((n.val : ℤ) + d) q = 1)).card : ℝ) := by
  unfold rmX rmInd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ### Linearity of `E_unif` -/

private theorem rm_E_add {q : ℕ} [NeZero q] (f g : ZMod q → ℝ) :
    E_unif q (fun n => f n + g n) = E_unif q f + E_unif q g := by
  unfold E_unif
  dsimp only
  rw [Finset.sum_add_distrib, mul_add]

private theorem rm_E_sub {q : ℕ} [NeZero q] (f g : ZMod q → ℝ) :
    E_unif q (fun n => f n - g n) = E_unif q f - E_unif q g := by
  unfold E_unif
  dsimp only
  rw [Finset.sum_sub_distrib, mul_sub]

private theorem rm_E_mul_const {q : ℕ} [NeZero q] (c : ℝ) (f : ZMod q → ℝ) :
    E_unif q (fun n => c * f n) = c * E_unif q f := by
  unfold E_unif
  rw [← Finset.mul_sum]
  ring

private theorem rm_E_const {q : ℕ} [NeZero q] (c : ℝ) :
    E_unif q (fun _ => c) = c := by
  unfold E_unif
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

private theorem rm_E_sum {q : ℕ} [NeZero q] {ι : Type*}
    (s : Finset ι) (f : ι → ZMod q → ℝ) :
    E_unif q (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, E_unif q (f i) := by
  unfold E_unif
  rw [Finset.mul_sum,
    Finset.sum_congr rfl (g := fun n : ZMod q =>
      ∑ i ∈ s, (1 / (q : ℝ)) * f i n) (fun n _ => Finset.mul_sum ..),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

private theorem rm_E_congr {q : ℕ} [NeZero q] {f g : ZMod q → ℝ}
    (h : ∀ n, f n = g n) : E_unif q f = E_unif q g := by
  congr 1; funext n; exact h n

/-! ### `V_k = E[(P X - h)^k]` from `lem_Y` -/

private theorem rm_sum_Y (q h : ℕ) (n : ZMod q) :
    (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d n) = P q * rmX q h n - (h : ℝ) := by
  have hY : ∀ d : ℤ, Y_rv q d n = P q * rmInd q d n - 1 := by
    intro d
    unfold Y_rv rmInd
    ring
  rw [Finset.sum_congr rfl (fun d _ => hY d), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_const, Int.card_Icc]
  simp

private theorem rm_V_eq {q k h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (hh : 1 ≤ h) :
    V_moment k q h = E_unif q (fun n => (P q * rmX q h n - (h : ℝ)) ^ k) := by
  have hY := (lem_Y hq1 hsf).2.2.1 k h hh
  unfold V_moment
  rw [hY, Complex.ofReal_re]
  apply rm_E_congr
  intro n
  rw [rm_sum_Y]

/-! ### Factorial moments as sums over injective tuples -/

/-- Number of injective tuples `d : Fin j → [1,h]` with all values in `S ⊆ [1,h]`
is `(card S)_j`. -/
private theorem rm_card_inj {h j : ℕ} {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc (1 : ℤ) (h : ℤ)) :
    ((Fintype.piFinset (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter
      (fun d => Function.Injective d ∧ ∀ i, d i ∈ S)).card
      = Nat.descFactorial S.card j := by
  have hcard : Fintype.card (Fin j ↪ S) = Nat.descFactorial S.card j := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  rw [← hcard]
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  refine ⟨fun d => ⟨fun i => ⟨d.1 i, (Finset.mem_filter.mp d.2).2.2 i⟩, ?_⟩,
    fun e => ⟨fun i => (e i : ℤ), ?_⟩, ?_, ?_⟩
  · intro i i' hii
    exact (Finset.mem_filter.mp d.2).2.1 (congrArg Subtype.val hii)
  · rw [Finset.mem_filter]
    refine ⟨?_, ?_, fun i => (e i).2⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact hS (e i).2
    · intro i i' hii
      exact e.injective (Subtype.ext hii)
  · intro d
    rfl
  · intro e
    apply DFunLike.ext
    intro i
    rfl

/-- Pointwise: `(X)_j = ∑_{injective d} ∏_i 1_{(n+d_i,q)=1}`. -/
private theorem rm_desc_eq_sum_inj (q h j : ℕ) (n : ZMod q) :
    (∏ t ∈ Finset.range j, (rmX q h n - (t : ℝ)))
      = ∑ d ∈ (Fintype.piFinset (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter
          Function.Injective,
        ∏ i, rmInd q (d i) n := by
  set S := (Finset.Icc (1 : ℤ) (h : ℤ)).filter
    (fun d => Int.gcd ((n.val : ℤ) + d) q = 1) with hSdef
  have hSsub : S ⊆ Finset.Icc (1 : ℤ) (h : ℤ) := Finset.filter_subset _ _
  have hRHS : (∑ d ∈ (Fintype.piFinset
        (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter Function.Injective,
        ∏ i, rmInd q (d i) n)
      = (Nat.descFactorial S.card j : ℝ) := by
    have hterm : ∀ d ∈ (Fintype.piFinset
          (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter Function.Injective,
        (∏ i, rmInd q (d i) n) = if (∀ i, d i ∈ S) then 1 else 0 := by
      intro d hd
      have hdIcc : ∀ i, d i ∈ Finset.Icc (1 : ℤ) (h : ℤ) :=
        fun i => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 i
      unfold rmInd
      rw [rm_prod_indicator]
      congr 1
      apply propext
      constructor
      · intro hd' i
        rw [hSdef, Finset.mem_filter]
        exact ⟨hdIcc i, hd' i (Finset.mem_univ i)⟩
      · intro hd' i _
        exact (Finset.mem_filter.mp (hd' i)).2
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilter : ((Fintype.piFinset
          (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter
            Function.Injective).filter (fun d => ∀ i, d i ∈ S)
        = (Fintype.piFinset (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter
            (fun d => Function.Injective d ∧ ∀ i, d i ∈ S) := by
      rw [Finset.filter_filter]
    rw [hfilter, rm_card_inj hSsub]
  rw [hRHS, rmX_eq_card]
  by_cases hj : j ≤ S.card
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [Nat.cast_sub (by omega : t ≤ S.card)]
  · push Not at hj
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj, Nat.cast_zero]
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
    exact sub_self _

/-- Factorial moment as a sum over injective tuples of joint probabilities. -/
private theorem rmF_eq_sum_inj {q h j : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) :
    rmF q h j
      = ∑ d ∈ (Fintype.piFinset (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter
            Function.Injective,
          ∏ p ∈ q.primeFactors, (1 - (nu_p_tuple p d Finset.univ : ℝ) / (p : ℝ)) := by
  unfold rmF
  rw [rm_E_congr (fun n => rm_desc_eq_sum_inj q h j n), rm_E_sum]
  apply Finset.sum_congr rfl
  intro d _
  have := rm_expect_indicator hq1 hsf d Finset.univ
  rw [← this]
  apply rm_E_congr
  intro n
  rfl

/-- `∏_{p∣q} (1 - 1/p) = 1 / P q` for squarefree `q`. -/
private theorem rm_prod_one_sub {q : ℕ} (hsf : Squarefree q) :
    (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) = 1 / P q := by
  rw [P_eq_prod hsf, one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := prime_ge_two hp
  field_simp

/-- If `p > h`, distinct `d_i ∈ [1,h]` are distinct mod `p`: `ν_p = j`. -/
private theorem rm_nu_eq {h j p : ℕ} (hp : h < p)
    {d : Fin j → ℤ} (hd : ∀ i, d i ∈ Finset.Icc (1 : ℤ) (h : ℤ))
    (hinj : Function.Injective d) :
    nu_p_tuple p d Finset.univ = j := by
  unfold nu_p_tuple
  rw [Finset.card_image_of_injOn]
  · simp
  · intro i _ i' _ hii
    by_contra hne
    have hdi := hd i
    have hdi' := hd i'
    rw [Finset.mem_Icc] at hdi hdi'
    have hdvd : (p : ℤ) ∣ (d i - d i') := by
      have hii' : (d i : ZMod p) = (d i' : ZMod p) := hii
      have h1 : ((d i - d i' : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [hii', sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
    have hph : (h : ℤ) < (p : ℤ) := by exact_mod_cast hp
    have hlt : |d i - d i'| < (p : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have hzero : d i - d i' = 0 := by
      by_contra hdiff
      have hle : p ≤ (d i - d i').natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hdiff)
          (Int.natAbs_dvd_natAbs.mpr (by simpa using hdvd))
      have h2 : ((d i - d i').natAbs : ℤ) < (p : ℤ) := by
        rw [Int.natCast_natAbs]
        exact hlt
      omega
    exact hne (hinj (by omega))

/-- Factorial moments when all prime factors exceed `h`:
`f_j = (h)_j ∏_{p∣q} (1 - j/p)`. -/
private theorem rmF_sharp {q h j : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (hp : ∀ p ∈ q.primeFactors, h < p) :
    rmF q h j = (Nat.descFactorial h j : ℝ) *
      ∏ p ∈ q.primeFactors, (1 - (j : ℝ) / (p : ℝ)) := by
  rw [rmF_eq_sum_inj hq1 hsf]
  have hterm : ∀ d ∈ (Fintype.piFinset
        (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter Function.Injective,
      (∏ p ∈ q.primeFactors, (1 - (nu_p_tuple p d Finset.univ : ℝ) / (p : ℝ)))
        = ∏ p ∈ q.primeFactors, (1 - (j : ℝ) / (p : ℝ)) := by
    intro d hd
    apply Finset.prod_congr rfl
    intro p hpq
    rw [rm_nu_eq (hp p hpq)
      (fun i => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 i)
      (Finset.mem_filter.mp hd).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : ((Fintype.piFinset
        (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter
          Function.Injective).card = Nat.descFactorial h j := by
    have hcard' := rm_card_inj (j := j) (S := Finset.Icc (1 : ℤ) (h : ℤ)) (subset_refl _)
    have hfilter : (Fintype.piFinset
          (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter
            (fun d => Function.Injective d ∧
              ∀ i, d i ∈ Finset.Icc (1 : ℤ) (h : ℤ))
        = (Fintype.piFinset
          (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter
            Function.Injective := by
      apply Finset.filter_congr
      intro d hd
      constructor
      · intro hh'; exact hh'.1
      · intro hinj
        exact ⟨hinj, fun i =>
          Fintype.mem_piFinset.mp hd i⟩
    rw [hfilter] at hcard'
    rw [hcard', Int.card_Icc]
    simp
  rw [hcard]


/-! ### The fourth cumulant as a polynomial in factorial moments -/

/-- `κ₄` in terms of factorial moments `g_j`:
`κ_[4] + 6κ_[3] + 7κ_[2] + κ_[1]` with the paper's formulas. -/
private def rmK (g : ℕ → ℝ) : ℝ :=
  (g 4 - 4 * g 3 * g 1 - 3 * (g 2) ^ 2 + 12 * g 2 * (g 1) ^ 2 - 6 * (g 1) ^ 4)
    + 6 * (g 3 - 3 * g 2 * g 1 + 2 * (g 1) ^ 3)
    + 7 * (g 2 - (g 1) ^ 2) + g 1

private theorem rm_E_le {q : ℕ} [NeZero q] {f g : ZMod q → ℝ}
    (h : ∀ n, f n ≤ g n) : E_unif q f ≤ E_unif q g := by
  unfold E_unif
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum (fun n _ => h n)

/-- `(X)_j` pointwise as a cast descending factorial of the count. -/
private theorem rm_desc_cast (q h j : ℕ) (n : ZMod q) :
    (∏ t ∈ Finset.range j, (rmX q h n - (t : ℝ)))
      = (Nat.descFactorial
          ((Finset.Icc (1 : ℤ) (h : ℤ)).filter
            (fun d => Int.gcd ((n.val : ℤ) + d) q = 1)).card j : ℝ) := by
  set m := ((Finset.Icc (1 : ℤ) (h : ℤ)).filter
    (fun d => Int.gcd ((n.val : ℤ) + d) q = 1)).card with hm
  rw [rmX_eq_card]
  by_cases hj : j ≤ m
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [Nat.cast_sub (by omega : t ≤ m)]
  · push Not at hj
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj, Nat.cast_zero]
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
    exact sub_self _

private theorem rmF_nonneg {q h j : ℕ} [NeZero q] : 0 ≤ rmF q h j := by
  unfold rmF
  rw [← rm_E_const (q := q) 0]
  apply rm_E_le
  intro n
  rw [rm_desc_cast]
  positivity

/-- `f_1 = E X = h / P`. -/
private theorem rmF_one {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) : rmF q h 1 = (h : ℝ) / P q := by
  have hX : rmF q h 1 = E_unif q (rmX q h) := by
    unfold rmF
    apply rm_E_congr
    intro n
    simp
  rw [hX]
  have hInd : ∀ d : ℤ, E_unif q (fun n => rmInd q d n) = 1 / P q := by
    intro d
    have h1 := rm_expect_indicator hq1 hsf (fun _ : Fin 1 => d) Finset.univ
    have hnu : ∀ p : ℕ, nu_p_tuple p (fun _ : Fin 1 => d) Finset.univ = 1 := by
      intro p
      unfold nu_p_tuple
      simp
    rw [Finset.prod_congr rfl (fun p _ => by rw [hnu p])] at h1
    simp only [Nat.cast_one] at h1
    rw [rm_prod_one_sub hsf] at h1
    rw [← h1]
    apply rm_E_congr
    intro n
    simp [rmInd]
  unfold rmX
  rw [rm_E_sum, Finset.sum_congr rfl (fun d _ => hInd d),
    Finset.sum_const, Int.card_Icc]
  simp only [add_sub_cancel_right, Int.toNat_natCast, nsmul_eq_mul]
  rw [mul_one_div]

/-- Raw moments in terms of factorial moments. -/
private theorem rm_raw_moments {q h : ℕ} [NeZero q] :
    E_unif q (fun n => rmX q h n) = rmF q h 1 ∧
    E_unif q (fun n => (rmX q h n) ^ 2) = rmF q h 2 + rmF q h 1 ∧
    E_unif q (fun n => (rmX q h n) ^ 3)
      = rmF q h 3 + 3 * rmF q h 2 + rmF q h 1 ∧
    E_unif q (fun n => (rmX q h n) ^ 4)
      = rmF q h 4 + 6 * rmF q h 3 + 7 * rmF q h 2 + rmF q h 1 := by
  have hdesc1 : ∀ n : ZMod q,
      (∏ t ∈ Finset.range 1, (rmX q h n - (t : ℝ))) = rmX q h n := by
    intro n; simp
  have hdesc2 : ∀ n : ZMod q,
      (∏ t ∈ Finset.range 2, (rmX q h n - (t : ℝ)))
        = rmX q h n * (rmX q h n - 1) := by
    intro n; simp [Finset.prod_range_succ]
  have hdesc3 : ∀ n : ZMod q,
      (∏ t ∈ Finset.range 3, (rmX q h n - (t : ℝ)))
        = rmX q h n * (rmX q h n - 1) * (rmX q h n - 2) := by
    intro n; simp [Finset.prod_range_succ]
  have hdesc4 : ∀ n : ZMod q,
      (∏ t ∈ Finset.range 4, (rmX q h n - (t : ℝ)))
        = rmX q h n * (rmX q h n - 1) * (rmX q h n - 2) * (rmX q h n - 3) := by
    intro n; simp [Finset.prod_range_succ]
  have hF : ∀ j : ℕ, rmF q h j
      = E_unif q (fun n => ∏ t ∈ Finset.range j, (rmX q h n - (t : ℝ))) :=
    fun j => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF 1]
    apply rm_E_congr
    intro n
    simp
  · have hpoint : ∀ n : ZMod q, (rmX q h n) ^ 2
        = (∏ t ∈ Finset.range 2, (rmX q h n - (t : ℝ)))
          + (∏ t ∈ Finset.range 1, (rmX q h n - (t : ℝ))) := by
      intro n
      rw [hdesc2 n, hdesc1 n]
      ring
    rw [rm_E_congr hpoint, rm_E_add, ← hF 2, ← hF 1]
  · have hpoint : ∀ n : ZMod q, (rmX q h n) ^ 3
        = (∏ t ∈ Finset.range 3, (rmX q h n - (t : ℝ)))
          + 3 * (∏ t ∈ Finset.range 2, (rmX q h n - (t : ℝ)))
          + (∏ t ∈ Finset.range 1, (rmX q h n - (t : ℝ))) := by
      intro n
      rw [hdesc3 n, hdesc2 n, hdesc1 n]
      ring
    rw [rm_E_congr hpoint, rm_E_add, rm_E_add, ← hF 3, ← hF 1,
      rm_E_mul_const, ← hF 2]
  · have hpoint : ∀ n : ZMod q, (rmX q h n) ^ 4
        = (∏ t ∈ Finset.range 4, (rmX q h n - (t : ℝ)))
          + 6 * (∏ t ∈ Finset.range 3, (rmX q h n - (t : ℝ)))
          + 7 * (∏ t ∈ Finset.range 2, (rmX q h n - (t : ℝ)))
          + (∏ t ∈ Finset.range 1, (rmX q h n - (t : ℝ))) := by
      intro n
      rw [hdesc4 n, hdesc3 n, hdesc2 n, hdesc1 n]
      ring
    rw [rm_E_congr hpoint, rm_E_add, rm_E_add, rm_E_add, ← hF 4, ← hF 1,
      rm_E_mul_const, ← hF 3, rm_E_mul_const, ← hF 2]

/-- `V_4 - 3 V_2^2 = P^4 κ₄(X)` with `κ₄` the factorial-moment polynomial. -/
private theorem rm_V4_sub {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (hh : 1 ≤ h) :
    V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2
      = (P q) ^ 4 * rmK (fun j => rmF q h j) := by
  have hP : (0 : ℝ) < P q := by
    have := P_ge_one (show q ≠ 0 by omega)
    linarith
  set μ : ℝ := (h : ℝ) / P q with hμ
  have hf1 : rmF q h 1 = μ := rmF_one hq1 hsf
  obtain ⟨hm1, hm2, hm3, hm4⟩ := rm_raw_moments (q := q) (h := h)
  have hcent : ∀ k : ℕ, E_unif q (fun n => (P q * rmX q h n - (h : ℝ)) ^ k)
      = (P q) ^ k * E_unif q (fun n => (rmX q h n - μ) ^ k) := by
    intro k
    rw [← rm_E_mul_const]
    apply rm_E_congr
    intro n
    have : P q * rmX q h n - (h : ℝ) = P q * (rmX q h n - μ) := by
      rw [hμ]
      field_simp
    rw [this, mul_pow]
  have hE2 : E_unif q (fun n => (rmX q h n - μ) ^ 2)
      = E_unif q (fun n => (rmX q h n) ^ 2)
        - 2 * μ * E_unif q (fun n => rmX q h n) + μ ^ 2 := by
    have hpoint : ∀ n : ZMod q, (rmX q h n - μ) ^ 2
        = (rmX q h n) ^ 2 - (2 * μ) * rmX q h n + μ ^ 2 := by
      intro n; ring
    rw [rm_E_congr hpoint, rm_E_add, rm_E_sub, rm_E_mul_const, rm_E_const]
  have hE4 : E_unif q (fun n => (rmX q h n - μ) ^ 4)
      = E_unif q (fun n => (rmX q h n) ^ 4)
        - 4 * μ * E_unif q (fun n => (rmX q h n) ^ 3)
        + 6 * μ ^ 2 * E_unif q (fun n => (rmX q h n) ^ 2)
        - 4 * μ ^ 3 * E_unif q (fun n => rmX q h n) + μ ^ 4 := by
    have hpoint : ∀ n : ZMod q, (rmX q h n - μ) ^ 4
        = (rmX q h n) ^ 4 - (4 * μ) * (rmX q h n) ^ 3
          + (6 * μ ^ 2) * (rmX q h n) ^ 2 - (4 * μ ^ 3) * rmX q h n + μ ^ 4 := by
      intro n; ring
    rw [rm_E_congr hpoint, rm_E_add, rm_E_sub, rm_E_add, rm_E_sub,
      rm_E_mul_const, rm_E_mul_const, rm_E_mul_const, rm_E_const]
  rw [rm_V_eq hq1 hsf hh, rm_V_eq hq1 hsf hh, hcent 4, hcent 2, hE4, hE2,
    hm1, hm2, hm3, hm4, ← hf1]
  unfold rmK
  ring


/-! ### Proposition `prop:P3`: pair-probability bound -/

/-- `c_h = ∏_{p<h} p/(p-1)`. -/
private noncomputable def rmC (h : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range h).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)

private theorem rmC_ge_one (h : ℕ) : 1 ≤ rmC h := by
  unfold rmC
  apply Finset.one_le_prod₀
  intro p hp
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
  linarith

private theorem rm_card_inj_Icc {h j : ℕ} :
    ((Fintype.piFinset (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter
      Function.Injective).card = Nat.descFactorial h j := by
  have hcard' := rm_card_inj (j := j) (S := Finset.Icc (1 : ℤ) (h : ℤ))
    (subset_refl _)
  have hfilter : (Fintype.piFinset
        (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter
          (fun d => Function.Injective d ∧
            ∀ i, d i ∈ Finset.Icc (1 : ℤ) (h : ℤ))
      = (Fintype.piFinset
        (fun _ : Fin j => Finset.Icc (1 : ℤ) (h : ℤ))).filter
          Function.Injective := by
    apply Finset.filter_congr
    intro d hd
    constructor
    · intro hh'; exact hh'.1
    · intro hinj
      exact ⟨hinj, fun i => Fintype.mem_piFinset.mp hd i⟩
  rw [hfilter] at hcard'
  rw [hcard', Int.card_Icc]
  simp

/-- Pair probability bound: for distinct `d, d' ∈ [1,h]`,
`∏_{p∣q} (1 - ν_p/p) ≤ c_h / P^2`. -/
private theorem rm_pair_le {q h : ℕ} (hsf : Squarefree q)
    {d : Fin 2 → ℤ} (hd : ∀ i, d i ∈ Finset.Icc (1 : ℤ) (h : ℤ))
    (hinj : Function.Injective d) :
    (∏ p ∈ q.primeFactors,
        (1 - (nu_p_tuple p d Finset.univ : ℝ) / (p : ℝ)))
      ≤ rmC h / (P q) ^ 2 := by
  have hν : ∀ p : ℕ, 1 ≤ nu_p_tuple p d Finset.univ
      ∧ nu_p_tuple p d Finset.univ ≤ 2 := by
    intro p
    unfold nu_p_tuple
    constructor
    · rw [Finset.one_le_card]
      exact ⟨(d 0 : ZMod p), Finset.mem_image.mpr
        ⟨0, Finset.mem_univ 0, rfl⟩⟩
    · calc (Finset.univ.image (fun i => (d i : ZMod p))).card
          ≤ Finset.univ.card := Finset.card_image_le
        _ = 2 := by simp
  have hfactor : ∀ p ∈ q.primeFactors,
      0 ≤ 1 - (nu_p_tuple p d Finset.univ : ℝ) / (p : ℝ) ∧
      1 - (nu_p_tuple p d Finset.univ : ℝ) / (p : ℝ)
        ≤ (1 - 1 / (p : ℝ)) ^ 2 *
            (if nu_p_tuple p d Finset.univ = 1 then (p : ℝ) / ((p : ℝ) - 1)
             else 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := prime_ge_two hp
    have hp0 : (0 : ℝ) < p := by linarith
    obtain ⟨hν1, hν2⟩ := hν p
    have hνR : (nu_p_tuple p d Finset.univ : ℝ) ≤ 2 := by exact_mod_cast hν2
    constructor
    · have : (nu_p_tuple p d Finset.univ : ℝ) / (p : ℝ) ≤ 1 := by
        rw [div_le_one hp0]
        linarith
      linarith
    · by_cases h1 : nu_p_tuple p d Finset.univ = 1
      · rw [if_pos h1, h1]
        norm_num only [Nat.cast_one]
        have heq : (1 - 1 / (p : ℝ)) ^ 2 * ((p : ℝ) / ((p : ℝ) - 1))
            = 1 - 1 / (p : ℝ) := by
          field_simp
        rw [heq]
      · have h2 : nu_p_tuple p d Finset.univ = 2 := by omega
        rw [if_neg h1, h2, mul_one]
        norm_num only [Nat.cast_ofNat]
        have heq : (1 - 1 / (p : ℝ)) ^ 2
            = 1 - 2 / (p : ℝ) + (1 / (p : ℝ)) ^ 2 := by ring
        rw [heq]
        linarith [sq_nonneg (1 / (p : ℝ))]
  have hprod_le : (∏ p ∈ q.primeFactors,
        (1 - (nu_p_tuple p d Finset.univ : ℝ) / (p : ℝ)))
      ≤ ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) ^ 2 *
          (if nu_p_tuple p d Finset.univ = 1 then (p : ℝ) / ((p : ℝ) - 1)
           else 1) :=
    Finset.prod_le_prod₀ (fun p hp => (hfactor p hp).1)
      (fun p hp => (hfactor p hp).2)
  have hprod_eq : (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) ^ 2 *
        (if nu_p_tuple p d Finset.univ = 1 then (p : ℝ) / ((p : ℝ) - 1)
         else 1))
      = (1 / P q) ^ 2 *
          ∏ p ∈ q.primeFactors.filter
              (fun p => nu_p_tuple p d Finset.univ = 1),
            (p : ℝ) / ((p : ℝ) - 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow, rm_prod_one_sub hsf,
      ← Finset.prod_filter]
  have hsubset : q.primeFactors.filter
        (fun p => nu_p_tuple p d Finset.univ = 1)
      ⊆ (Finset.range h).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpq, hν1⟩ := hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpq
    refine ⟨Finset.mem_range.mpr ?_, hpp⟩
    -- ν_p = 1 forces d 0 ≡ d 1 (mod p), so p ∣ d 0 - d 1, hence p < h.
    have hcong : (d 0 : ZMod p) = (d 1 : ZMod p) := by
      have hcard : (Finset.univ.image (fun i => (d i : ZMod p))).card = 1 := hν1
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      have h0 : (d 0 : ZMod p) = a := by
        have : (d 0 : ZMod p) ∈ Finset.univ.image (fun i => (d i : ZMod p)) :=
          Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
        rw [ha] at this
        exact Finset.mem_singleton.mp this
      have h1 : (d 1 : ZMod p) = a := by
        have : (d 1 : ZMod p) ∈ Finset.univ.image (fun i => (d i : ZMod p)) :=
          Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
        rw [ha] at this
        exact Finset.mem_singleton.mp this
      rw [h0, h1]
    have hdvd : (p : ℤ) ∣ (d 0 - d 1) := by
      have h1 : ((d 0 - d 1 : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [hcong, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
    have hne : d 0 - d 1 ≠ 0 := by
      intro hzero
      have : d 0 = d 1 := by omega
      have := hinj this
      simp at this
    have hd0 := hd 0
    have hd1 := hd 1
    rw [Finset.mem_Icc] at hd0 hd1
    have hle : p ≤ (d 0 - d 1).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
        (Int.natAbs_dvd_natAbs.mpr (by simpa using hdvd))
    have hlt : (d 0 - d 1).natAbs < h := by
      have h2 : ((d 0 - d 1).natAbs : ℤ) < (h : ℤ) := by
        rw [Int.natCast_natAbs, abs_lt]
        constructor <;> omega
      exact_mod_cast h2
    omega
  have hfilter_le : (∏ p ∈ q.primeFactors.filter
        (fun p => nu_p_tuple p d Finset.univ = 1), (p : ℝ) / ((p : ℝ) - 1))
      ≤ rmC h := by
    unfold rmC
    apply Finset.prod_le_prod_of_subset_of_one_le₀ hsubset
    · intro p hp
      have hpp : p.Prime :=
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      exact div_nonneg (by linarith) (by linarith)
    intro p hp _
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
    linarith
  calc (∏ p ∈ q.primeFactors,
        (1 - (nu_p_tuple p d Finset.univ : ℝ) / (p : ℝ)))
      ≤ (1 / P q) ^ 2 *
          ∏ p ∈ q.primeFactors.filter
              (fun p => nu_p_tuple p d Finset.univ = 1),
            (p : ℝ) / ((p : ℝ) - 1) := by
        rw [← hprod_eq]; exact hprod_le
    _ ≤ (1 / P q) ^ 2 * rmC h :=
        mul_le_mul_of_nonneg_left hfilter_le (by positivity)
    _ = rmC h / (P q) ^ 2 := by
        rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]

/-- `f_2 ≤ h^2 c_h / P^2`. -/
private theorem rmF_two_le {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) :
    rmF q h 2 ≤ (h : ℝ) ^ 2 * rmC h / (P q) ^ 2 := by
  rw [rmF_eq_sum_inj hq1 hsf]
  calc (∑ d ∈ (Fintype.piFinset
          (fun _ : Fin 2 => Finset.Icc (1 : ℤ) (h : ℤ))).filter
            Function.Injective,
        ∏ p ∈ q.primeFactors, (1 - (nu_p_tuple p d Finset.univ : ℝ) / (p : ℝ)))
      ≤ ∑ _d ∈ (Fintype.piFinset
          (fun _ : Fin 2 => Finset.Icc (1 : ℤ) (h : ℤ))).filter
            Function.Injective, rmC h / (P q) ^ 2 :=
        Finset.sum_le_sum (fun d hd => rm_pair_le hsf
          (fun i => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 i)
          (Finset.mem_filter.mp hd).2)
    _ = (Nat.descFactorial h 2 : ℝ) * (rmC h / (P q) ^ 2) := by
        rw [Finset.sum_const, rm_card_inj_Icc, nsmul_eq_mul]
    _ ≤ (h : ℝ) ^ 2 * (rmC h / (P q) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by
          apply div_nonneg (by linarith [rmC_ge_one h]) (by positivity))
        have hle : Nat.descFactorial h 2 ≤ h ^ 2 := Nat.descFactorial_le_pow h 2
        exact_mod_cast hle
    _ = (h : ℝ) ^ 2 * rmC h / (P q) ^ 2 := by ring

/-- `f_3 ≤ h f_2`. -/
private theorem rmF_three_le {q h : ℕ} [NeZero q] :
    rmF q h 3 ≤ (h : ℝ) * rmF q h 2 := by
  unfold rmF
  rw [← rm_E_mul_const]
  apply rm_E_le
  intro n
  rw [rm_desc_cast, rm_desc_cast]
  set m := ((Finset.Icc (1 : ℤ) (h : ℤ)).filter
    (fun d => Int.gcd ((n.val : ℤ) + d) q = 1)).card with hm
  have hmh : m ≤ h := by
    calc m ≤ (Finset.Icc (1 : ℤ) (h : ℤ)).card :=
          Finset.card_filter_le _ _
      _ = h := by rw [Int.card_Icc]; simp
  have hle : Nat.descFactorial m 3 ≤ h * Nat.descFactorial m 2 := by
    have h3 : Nat.descFactorial m 3 = (m - 2) * Nat.descFactorial m 2 :=
      Nat.descFactorial_succ m 2
    rw [h3]
    exact Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast hle

/-- `f_4 ≤ h^2 f_2`, from `f_4 ≤ h f_3` and `rmF_three_le`. -/
private theorem rmF_four_le {q h : ℕ} [NeZero q] :
    rmF q h 4 ≤ (h : ℝ) ^ 2 * rmF q h 2 := by
  have h3 := rmF_three_le (q := q) (h := h)
  have h43 : rmF q h 4 ≤ (h : ℝ) * rmF q h 3 := by
    unfold rmF
    rw [← rm_E_mul_const]
    apply rm_E_le
    intro n
    rw [rm_desc_cast, rm_desc_cast]
    set m := ((Finset.Icc (1 : ℤ) (h : ℤ)).filter
      (fun d => Int.gcd ((n.val : ℤ) + d) q = 1)).card with hm
    have hmh : m ≤ h := by
      calc m ≤ (Finset.Icc (1 : ℤ) (h : ℤ)).card :=
            Finset.card_filter_le _ _
        _ = h := by rw [Int.card_Icc]; simp
    have hle : Nat.descFactorial m 4 ≤ h * Nat.descFactorial m 3 := by
      have h4 : Nat.descFactorial m 4 = (m - 3) * Nat.descFactorial m 3 :=
        Nat.descFactorial_succ m 3
      rw [h4]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast hle
  calc rmF q h 4 ≤ (h : ℝ) * rmF q h 3 := h43
    _ ≤ (h : ℝ) * ((h : ℝ) * rmF q h 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (h : ℝ) ^ 2 * rmF q h 2 := by ring

-- \label{prop:P3}
theorem prop_P3 :
    ∀ h : ℕ, 1 ≤ h → ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, 1 < q → Squarefree q →
        |(V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2) - (h : ℝ) * (P q) ^ 3| ≤
          C * (P q) ^ 2 := by
  intro h hh
  set c : ℝ := rmC h with hc
  have hc1 : 1 ≤ c := rmC_ge_one h
  set K : ℝ := (h : ℝ) ^ 4 * c + 6 * (h : ℝ) ^ 3 * c + 7 * (h : ℝ) ^ 2 * c
    + 4 * (h : ℝ) ^ 4 * c + 3 * (h : ℝ) ^ 4 * c ^ 2 + 12 * (h : ℝ) ^ 4 * c
    + 18 * (h : ℝ) ^ 3 * c + 6 * (h : ℝ) ^ 4 + 12 * (h : ℝ) ^ 3
    + 7 * (h : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  refine ⟨K + 1, by linarith, ?_⟩
  intro q hq1 hsf
  haveI : NeZero q := ⟨by omega⟩
  have hP1 : 1 ≤ P q := P_ge_one (by omega)
  have hP0 : (0 : ℝ) < P q := by linarith
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set f : ℕ → ℝ := fun j => rmF q h j with hf
  have hf1 : f 1 = (h : ℝ) / P q := rmF_one hq1 hsf
  have hf1nn : 0 ≤ f 1 := rmF_nonneg
  have hf2nn : 0 ≤ f 2 := rmF_nonneg
  have hf3nn : 0 ≤ f 3 := rmF_nonneg
  have hf4nn : 0 ≤ f 4 := rmF_nonneg
  have hf1le : f 1 ≤ (h : ℝ) := by
    rw [hf1, div_le_iff₀ hP0]
    nlinarith [hhR, hP1]
  have hf2 : f 2 ≤ (h : ℝ) ^ 2 * c / (P q) ^ 2 := rmF_two_le hq1 hsf
  have hf3 : f 3 ≤ (h : ℝ) ^ 3 * c / (P q) ^ 2 := by
    calc f 3 ≤ (h : ℝ) * f 2 := rmF_three_le
      _ ≤ (h : ℝ) * ((h : ℝ) ^ 2 * c / (P q) ^ 2) :=
          mul_le_mul_of_nonneg_left hf2 (by linarith)
      _ = (h : ℝ) ^ 3 * c / (P q) ^ 2 := by ring
  have hf4 : f 4 ≤ (h : ℝ) ^ 4 * c / (P q) ^ 2 := by
    calc f 4 ≤ (h : ℝ) ^ 2 * f 2 := rmF_four_le
      _ ≤ (h : ℝ) ^ 2 * ((h : ℝ) ^ 2 * c / (P q) ^ 2) :=
          mul_le_mul_of_nonneg_left hf2 (by positivity)
      _ = (h : ℝ) ^ 4 * c / (P q) ^ 2 := by ring
  -- Monomial bounds, all `O_h(1/P^2)`.
  have hP2 : (1 : ℝ) ≤ (P q) ^ 2 := by nlinarith [hP1]
  have h1P2 : (0 : ℝ) ≤ 1 / (P q) ^ 2 := by positivity
  have hf1sq : (f 1) ^ 2 ≤ (h : ℝ) ^ 2 / (P q) ^ 2 := by
    rw [hf1, div_pow]
  have hf1cu : (f 1) ^ 3 ≤ (h : ℝ) ^ 3 / (P q) ^ 2 := by
    rw [hf1, div_pow]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [hP1, hP0]
  have hf1q : (f 1) ^ 4 ≤ (h : ℝ) ^ 4 / (P q) ^ 2 := by
    rw [hf1, div_pow]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [hP1, hP0, hP2]
  have hf3f1 : f 3 * f 1 ≤ (h : ℝ) ^ 4 * c / (P q) ^ 2 := by
    calc f 3 * f 1 ≤ ((h : ℝ) ^ 3 * c / (P q) ^ 2) * (h : ℝ) :=
          mul_le_mul hf3 hf1le hf1nn (by
            apply div_nonneg _ (by positivity)
            positivity)
      _ = (h : ℝ) ^ 4 * c / (P q) ^ 2 := by ring
  have hf2sq : (f 2) ^ 2 ≤ (h : ℝ) ^ 4 * c ^ 2 / (P q) ^ 2 := by
    have hsq : (f 2) ^ 2 ≤ ((h : ℝ) ^ 2 * c / (P q) ^ 2) ^ 2 :=
      pow_le_pow_left₀ hf2nn hf2 2
    refine hsq.trans ?_
    have heq : ((h : ℝ) ^ 2 * c / (P q) ^ 2) ^ 2
        = ((h : ℝ) ^ 4 * c ^ 2) / ((P q) ^ 2) ^ 2 := by ring
    rw [heq]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [hP2, sq_nonneg ((P q) ^ 2 - 1)]
  have hf2f1sq : f 2 * (f 1) ^ 2 ≤ (h : ℝ) ^ 4 * c / (P q) ^ 2 := by
    calc f 2 * (f 1) ^ 2 ≤ ((h : ℝ) ^ 2 * c / (P q) ^ 2) * (h : ℝ) ^ 2 := by
          apply mul_le_mul hf2 _ (by positivity) (by
            apply div_nonneg _ (by positivity)
            positivity)
          nlinarith [hf1le, hf1nn, hhR]
      _ = (h : ℝ) ^ 4 * c / (P q) ^ 2 := by ring
  have hf2f1 : f 2 * f 1 ≤ (h : ℝ) ^ 3 * c / (P q) ^ 2 := by
    calc f 2 * f 1 ≤ ((h : ℝ) ^ 2 * c / (P q) ^ 2) * (h : ℝ) :=
          mul_le_mul hf2 hf1le hf1nn (by
            apply div_nonneg _ (by positivity)
            positivity)
      _ = (h : ℝ) ^ 3 * c / (P q) ^ 2 := by ring
  have hκ : rmK f - f 1
      = (f 4 + 6 * f 3 + 7 * f 2)
        - 4 * (f 3 * f 1) - 3 * (f 2) ^ 2 + 12 * (f 2 * (f 1) ^ 2)
        - 18 * (f 2 * f 1)
        - 6 * (f 1) ^ 4 + 12 * (f 1) ^ 3 - 7 * (f 1) ^ 2 := by
    unfold rmK
    ring
  have hκbound : |rmK f - f 1| ≤ K / (P q) ^ 2 := by
    rw [hκ, abs_le]
    have hKdiv : K / (P q) ^ 2
        = (h : ℝ) ^ 4 * c / (P q) ^ 2 + 6 * ((h : ℝ) ^ 3 * c / (P q) ^ 2)
          + 7 * ((h : ℝ) ^ 2 * c / (P q) ^ 2)
          + 4 * ((h : ℝ) ^ 4 * c / (P q) ^ 2)
          + 3 * ((h : ℝ) ^ 4 * c ^ 2 / (P q) ^ 2)
          + 12 * ((h : ℝ) ^ 4 * c / (P q) ^ 2)
          + 18 * ((h : ℝ) ^ 3 * c / (P q) ^ 2)
          + 6 * ((h : ℝ) ^ 4 / (P q) ^ 2) + 12 * ((h : ℝ) ^ 3 / (P q) ^ 2)
          + 7 * ((h : ℝ) ^ 2 / (P q) ^ 2) := by
      rw [hK]
      ring
    rw [hKdiv]
    constructor <;> linarith [hf2, hf3, hf4, hf3f1, hf2sq, hf2f1sq, hf2f1,
      hf1sq, hf1cu, hf1q, hf2nn, hf3nn, hf4nn,
      mul_nonneg hf3nn hf1nn, sq_nonneg (f 2),
      mul_nonneg hf2nn (sq_nonneg (f 1)), mul_nonneg hf2nn hf1nn,
      pow_nonneg hf1nn 4, pow_nonneg hf1nn 3, sq_nonneg (f 1)]
  have hmain : V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2 - (h : ℝ) * (P q) ^ 3
      = (P q) ^ 4 * (rmK f - f 1) := by
    rw [rm_V4_sub hq1 hsf hh, hf1]
    field_simp
    ring
  rw [hmain, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (P q) ^ 4)]
  calc (P q) ^ 4 * |rmK f - f 1|
      ≤ (P q) ^ 4 * (K / (P q) ^ 2) :=
        mul_le_mul_of_nonneg_left hκbound (by positivity)
    _ = K * (P q) ^ 2 := by
        field_simp
    _ ≤ (K + 1) * (P q) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith


/-! ### Proposition `prop:sharph`: `η_j` bounds, cumulant error, prime existence, proof -/

private theorem rm_prod_one_sub_ge {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      have ha' : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 :=
        fun j hj => ha j (Finset.mem_insert_of_mem hj)
      have ih' := ih ha'
      have hi' := ha i (Finset.mem_insert_self i s)
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have hsum : 0 ≤ ∑ j ∈ s, a j :=
        Finset.sum_nonneg fun j hj => (ha' j hj).1
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - a i by linarith)
          (show (0 : ℝ) ≤ (∏ j ∈ s, (1 - a j)) - (1 - ∑ j ∈ s, a j) by linarith),
        mul_nonneg hi'.1 hsum]

/-- The local factor estimate `1 - j²/p² ≤ (1 - 1/p)⁻ʲ (1 - j/p) ≤ 1`
for `j ∈ {2, 3, 4}` and `p > j` (here `p` need not be prime). -/
private theorem rm_eta_factor (p j : ℕ) (hj : j = 2 ∨ j = 3 ∨ j = 4) (hp : (j : ℝ) < p) :
    1 - (j : ℝ)^2 / (p : ℝ)^2 ≤ ((1 - 1 / (p : ℝ)) ^ j)⁻¹ * (1 - (j : ℝ) / p)
    ∧ ((1 - 1 / (p : ℝ)) ^ j)⁻¹ * (1 - (j : ℝ) / p) ≤ 1 := by
  rcases hj with rfl | rfl | rfl
  · -- j = 2
    simp only [Nat.cast_ofNat] at hp ⊢
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hform : ((1 - 1 / (p : ℝ)) ^ 2)⁻¹ * (1 - 2 / p)
        = ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1)^2 := by
      field_simp
    constructor
    · rw [hform, show (1 : ℝ) - 2^2 / (p : ℝ)^2 = ((p : ℝ)^2 - 4) / (p : ℝ)^2 by
        field_simp; norm_num]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (p : ℝ) - 2 by linarith)
        (show (0 : ℝ) ≤ 3 * (p : ℝ) - 2 by linarith)]
    · rw [hform, div_le_one (by positivity)]
      nlinarith [sq_nonneg ((p : ℝ) - 1)]
  · -- j = 3
    simp only [Nat.cast_ofNat] at hp ⊢
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hform : ((1 - 1 / (p : ℝ)) ^ 3)⁻¹ * (1 - 3 / p)
        = ((p : ℝ)^2 * ((p : ℝ) - 3)) / ((p : ℝ) - 1)^3 := by
      field_simp
    constructor
    · rw [hform, show (1 : ℝ) - 3^2 / (p : ℝ)^2 = ((p : ℝ)^2 - 9) / (p : ℝ)^2 by
        field_simp; norm_num]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (p : ℝ) - 3 by linarith)
        (show (0 : ℝ) ≤ 6 * (p : ℝ)^2 - 8 * (p : ℝ) + 3 by
          nlinarith [sq_nonneg ((p : ℝ) - 1)])]
    · rw [hform, div_le_one (by positivity)]
      nlinarith
  · -- j = 4
    simp only [Nat.cast_ofNat] at hp ⊢
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hform : ((1 - 1 / (p : ℝ)) ^ 4)⁻¹ * (1 - 4 / p)
        = ((p : ℝ)^3 * ((p : ℝ) - 4)) / ((p : ℝ) - 1)^4 := by
      field_simp
    constructor
    · rw [hform, show (1 : ℝ) - 4^2 / (p : ℝ)^2 = ((p : ℝ)^2 - 16) / (p : ℝ)^2 by
        field_simp; norm_num]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (p : ℝ) - 4 by linarith)
        (show (0 : ℝ) ≤ 10 * (p : ℝ)^3 - 20 * (p : ℝ)^2 + 15 * (p : ℝ) - 4 by
          nlinarith [sq_nonneg ((p : ℝ) - 1), mul_pos hp0 hp0])]
    · rw [hform, div_le_one (by positivity)]
      nlinarith [sq_nonneg ((p : ℝ) - 1)]

/-- `∑_{p ∈ s} 1/p² ≤ 2/y` for a finset of integers `p > y ≥ 2`,
by comparison with the telescoping series `1/(n-1) - 1/n`. -/
private theorem rm_sum_inv_sq_le (s : Finset ℕ) (y : ℝ) (hy : 2 ≤ y)
    (hs : ∀ p ∈ s, y < (p : ℝ)) :
    ∑ p ∈ s, 1 / (p : ℝ)^2 ≤ 2 / y := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
    positivity
  -- `N = ⌊y⌋₊ ≥ 2`; every `p ∈ s` satisfies `p ≥ N + 1`.
  set N := ⌊y⌋₊ with hNdef
  have hy0 : (0 : ℝ) < y := by linarith
  have hNle : (N : ℝ) ≤ y := Nat.floor_le hy0.le
  have hylt : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
  have hN2 : 2 ≤ N := by
    rw [hNdef]
    exact Nat.le_floor hy
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- The telescoping majorant.
  have hterm : ∀ p : ℕ, 2 ≤ p → 1 / (p : ℝ)^2 ≤ 1 / ((p : ℝ) - 1) - 1 / p := by
    intro p hp2
    have hp : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have heq : (1 : ℝ) / ((p : ℝ) - 1) - 1 / p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp
      ring
    rw [heq]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  set M := s.max' hsne with hMdef
  obtain ⟨p₀, hp₀⟩ := hsne
  have hNM : N + 1 ≤ M := by
    have h1 : N + 1 ≤ p₀ := by
      have hlt : (N : ℝ) < p₀ := lt_of_le_of_lt hNle (hs p₀ hp₀)
      have : N < p₀ := by exact_mod_cast hlt
      omega
    exact le_trans h1 (Finset.le_max' s p₀ hp₀)
  have hsubset : s ⊆ Finset.Ico (N + 1) (M + 1) := by
    intro p hp
    rw [Finset.mem_Ico]
    constructor
    · have hlt : (N : ℝ) < p := lt_of_le_of_lt hNle (hs p hp)
      have : N < p := by exact_mod_cast hlt
      omega
    · have := Finset.le_max' s p hp
      omega
  calc ∑ p ∈ s, 1 / (p : ℝ)^2
      ≤ ∑ p ∈ s, (1 / ((p : ℝ) - 1) - 1 / p) := by
        apply Finset.sum_le_sum
        intro p hp
        apply hterm
        have hlt : (N : ℝ) < p := lt_of_le_of_lt hNle (hs p hp)
        have : N < p := by exact_mod_cast hlt
        omega
    _ ≤ ∑ p ∈ Finset.Ico (N + 1) (M + 1), (1 / ((p : ℝ) - 1) - 1 / p) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
        intro p hp _
        rw [Finset.mem_Ico] at hp
        have h := hterm p (by omega)
        have hnn : (0 : ℝ) ≤ 1 / (p : ℝ)^2 := by positivity
        linarith
    _ = 1 / (N : ℝ) - 1 / (M : ℝ) := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hlen : M + 1 - (N + 1) = M - N := by omega
        rw [hlen]
        have hterm' : ∀ i : ℕ,
            (1 : ℝ) / (((N + 1 + i : ℕ) : ℝ) - 1) - 1 / ((N + 1 + i : ℕ) : ℝ)
              = (fun k : ℕ => 1 / ((N : ℝ) + k)) i
                - (fun k : ℕ => 1 / ((N : ℝ) + k)) (i + 1) := by
          intro i
          simp only [Nat.cast_add, Nat.cast_one]
          ring_nf
        rw [Finset.sum_congr rfl (fun i _ => hterm' i)]
        rw [Finset.sum_range_sub' (fun k : ℕ => 1 / ((N : ℝ) + k)) (M - N)]
        have hMN : (N : ℝ) + ((M - N : ℕ) : ℝ) = M := by
          rw [Nat.cast_sub (by omega : N ≤ M)]
          ring
        simp only [Nat.cast_zero, add_zero]
        rw [hMN]
    _ ≤ 1 / (N : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
        linarith
    _ ≤ 2 / y := by
        rw [div_le_div_iff₀ hNpos hy0]
        nlinarith [hylt, hy]

/-- If `0 ≤ a ≤ A` and `|η| ≤ c`, then `|a * η| ≤ A * c`. -/

private theorem rm_abs_mul_le_of_le {a A η c : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ A)
    (hη : |η| ≤ c) : |a * η| ≤ A * c := by
  rw [abs_mul, abs_of_nonneg ha0]
  exact mul_le_mul ha hη (abs_nonneg η) (le_trans ha0 ha)

/-- Scaling an absolute-value bound by a nonnegative constant. -/
private theorem rm_abs_const_mul_le {c x B : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ B) :
    |c * x| ≤ c * B := by
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hx hc

/-- Cumulant error bound with the paper's hypothesis `h ≥ 1`
(the constant is `248 + 6·42 + 7·8 = 556`). -/

private theorem rm_cumulant_error (h y : ℝ) (f b η : ℕ → ℝ)
    (hh : 1 ≤ h) (hy : 0 < y)
    (hf : ∀ j, f j = b j * (1 + η j))
    (hη1 : η 1 = 0)
    (hη : ∀ j ∈ ({2, 3, 4} : Finset ℕ), -1 ≤ η j ∧ η j ≤ 0 ∧ |η j| ≤ 2 * (j : ℝ)^2 / y)
    (hb : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), 0 ≤ b j ∧ b j ≤ h ^ j) :
    |rmK f - rmK b| ≤ 556 * h^4 / y := by
  have hh0 : (0 : ℝ) ≤ h := by linarith
  have hU : (0 : ℝ) ≤ h^4 / y := div_nonneg (pow_nonneg hh0 4) hy.le
  -- Extract the hypotheses at `j = 1, 2, 3, 4`.
  have hb1 := hb 1 (by norm_num)
  have hb2 := hb 2 (by norm_num)
  have hb3 := hb 3 (by norm_num)
  have hb4 := hb 4 (by norm_num)
  rw [pow_one] at hb1
  have hη2 := hη 2 (by norm_num)
  have hη3 := hη 3 (by norm_num)
  have hη4 := hη 4 (by norm_num)
  norm_num at hη2 hη3 hη4
  -- `f₁ = b₁`, and the other factorial moments.
  have e1 : f 1 = b 1 := by rw [hf 1, hη1]; ring
  have e2 : f 2 = b 2 * (1 + η 2) := hf 2
  have e3 : f 3 = b 3 * (1 + η 3) := hf 3
  have e4 : f 4 = b 4 * (1 + η 4) := hf 4
  have hf2nn : 0 ≤ f 2 := by
    rw [e2]; exact mul_nonneg hb2.1 (by linarith [hη2.1])
  have hf2le : f 2 ≤ b 2 := by
    rw [e2]
    have hle : b 2 * η 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb2.1 hη2.2.1
    linarith [show b 2 * (1 + η 2) = b 2 + b 2 * η 2 by ring]
  -- Powers of `h`: `h ≤ h²`, `h² ≤ h⁴`, `h³ ≤ h⁴`.
  have hh2 : h ≤ h^2 := le_self_pow₀ hh (by norm_num)
  have h24 : h^2 ≤ h^4 := pow_le_pow_right₀ hh (by norm_num)
  have h34 : h^3 ≤ h^4 := pow_le_pow_right₀ hh (by norm_num)
  have hb1' : b 1 ≤ h^2 := le_trans hb1.2 hh2
  have hb3' : b 3 ≤ h^4 := le_trans hb3.2 h34
  have hb2' : b 2 ≤ h^4 := le_trans hb2.2 h24
  -- Monomial differences, as `b`-products times an `η`.
  have d2 : f 2 - b 2 = b 2 * η 2 := by rw [e2]; ring
  have d3 : f 3 - b 3 = b 3 * η 3 := by rw [e3]; ring
  have d4 : f 4 - b 4 = b 4 * η 4 := by rw [e4]; ring
  have d31 : f 3 * f 1 - b 3 * b 1 = (b 3 * b 1) * η 3 := by
    rw [e3, e1]; ring
  have d21 : f 2 * f 1 - b 2 * b 1 = (b 2 * b 1) * η 2 := by
    rw [e2, e1]; ring
  have d211 : f 2 * (f 1)^2 - b 2 * (b 1)^2 = (b 2 * (b 1)^2) * η 2 := by
    rw [e2, e1]; ring
  have d22 : (f 2)^2 - (b 2)^2 = (b 2 * η 2) * (f 2 + b 2) := by
    rw [e2]; ring
  -- Product bounds for the `b`-monomials.
  have hprod31 : b 3 * b 1 ≤ h^4 := by
    calc b 3 * b 1 ≤ h^3 * h :=
          mul_le_mul hb3.2 hb1.2 hb1.1 (pow_nonneg hh0 3)
      _ = h^4 := by ring
  have hprod21 : b 2 * b 1 ≤ h^4 := by
    calc b 2 * b 1 ≤ h^2 * h^2 :=
          mul_le_mul hb2.2 hb1' hb1.1 (pow_nonneg hh0 2)
      _ = h^4 := by ring
  have hprod211 : b 2 * (b 1)^2 ≤ h^4 := by
    have hb1sq : (b 1)^2 ≤ h^2 := pow_le_pow_left₀ hb1.1 hb1.2 2
    calc b 2 * (b 1)^2 ≤ h^2 * h^2 :=
          mul_le_mul hb2.2 hb1sq (sq_nonneg (b 1)) (pow_nonneg hh0 2)
      _ = h^4 := by ring
  -- The unit `U = h⁴ / y`; each monomial bound is a multiple of `U`.
  -- κ[2] difference: `≤ 8U` (in fact `≤ 8h²/y`).
  have hκ2 : |f 2 - b 2| ≤ 8 * (h^4 / y) := by
    rw [d2]
    calc |b 2 * η 2| ≤ h^4 * (8 / y) :=
          rm_abs_mul_le_of_le hb2.1 hb2' hη2.2.2
      _ = 8 * (h^4 / y) := by ring
  -- κ[3] difference: `18U + 3·8U = 42U` (in fact `≤ 42h³/y`).
  have hκ3 : |(f 3 - b 3) - 3 * (f 2 * f 1 - b 2 * b 1)| ≤ 42 * (h^4 / y) := by
    have t1 : |f 3 - b 3| ≤ 18 * (h^4 / y) := by
      rw [d3]
      calc |b 3 * η 3| ≤ h^4 * (18 / y) :=
            rm_abs_mul_le_of_le hb3.1 hb3' hη3.2.2
        _ = 18 * (h^4 / y) := by ring
    have t2 : |3 * (f 2 * f 1 - b 2 * b 1)| ≤ 24 * (h^4 / y) := by
      have hbound : |(b 2 * b 1) * η 2| ≤ 8 * (h^4 / y) := by
        calc |(b 2 * b 1) * η 2| ≤ h^4 * (8 / y) :=
              rm_abs_mul_le_of_le (mul_nonneg hb2.1 hb1.1) hprod21 hη2.2.2
          _ = 8 * (h^4 / y) := by ring
      rw [d21]
      calc |3 * ((b 2 * b 1) * η 2)| ≤ 3 * (8 * (h^4 / y)) :=
            rm_abs_const_mul_le (by norm_num) hbound
        _ = 24 * (h^4 / y) := by ring
    calc |(f 3 - b 3) - 3 * (f 2 * f 1 - b 2 * b 1)|
        ≤ |f 3 - b 3| + |3 * (f 2 * f 1 - b 2 * b 1)| := abs_sub _ _
      _ ≤ 42 * (h^4 / y) := by linarith
  -- κ[4] difference: `32U + 4·18U + 3·16U + 12·8U = 248U`.
  have hκ4 : |(f 4 - b 4) - 4 * (f 3 * f 1 - b 3 * b 1)
        - 3 * ((f 2)^2 - (b 2)^2) + 12 * (f 2 * (f 1)^2 - b 2 * (b 1)^2)|
      ≤ 248 * (h^4 / y) := by
    have t1 : |f 4 - b 4| ≤ 32 * (h^4 / y) := by
      rw [d4]
      calc |b 4 * η 4| ≤ h^4 * (32 / y) :=
            rm_abs_mul_le_of_le hb4.1 hb4.2 hη4.2.2
        _ = 32 * (h^4 / y) := by ring
    have t2 : |4 * (f 3 * f 1 - b 3 * b 1)| ≤ 72 * (h^4 / y) := by
      have hbound : |(b 3 * b 1) * η 3| ≤ 18 * (h^4 / y) := by
        calc |(b 3 * b 1) * η 3| ≤ h^4 * (18 / y) :=
              rm_abs_mul_le_of_le (mul_nonneg hb3.1 hb1.1) hprod31 hη3.2.2
          _ = 18 * (h^4 / y) := by ring
      rw [d31]
      calc |4 * ((b 3 * b 1) * η 3)| ≤ 4 * (18 * (h^4 / y)) :=
            rm_abs_const_mul_le (by norm_num) hbound
        _ = 72 * (h^4 / y) := by ring
    have t3 : |3 * ((f 2)^2 - (b 2)^2)| ≤ 48 * (h^4 / y) := by
      rw [d22]
      have hbound1 : |b 2 * η 2| ≤ h^2 * (8 / y) :=
        rm_abs_mul_le_of_le hb2.1 hb2.2 hη2.2.2
      have hbound2 : |f 2 + b 2| ≤ 2 * h^2 := by
        rw [abs_of_nonneg (by linarith [hf2nn, hb2.1])]
        linarith [hf2le, hb2.2]
      have hprod : |(b 2 * η 2) * (f 2 + b 2)| ≤ 16 * (h^4 / y) := by
        rw [abs_mul]
        calc |b 2 * η 2| * |f 2 + b 2| ≤ (h^2 * (8 / y)) * (2 * h^2) :=
              mul_le_mul hbound1 hbound2 (abs_nonneg _)
                (le_trans (abs_nonneg _) hbound1)
          _ = 16 * (h^4 / y) := by ring
      calc |3 * ((b 2 * η 2) * (f 2 + b 2))| ≤ 3 * (16 * (h^4 / y)) :=
            rm_abs_const_mul_le (by norm_num) hprod
        _ = 48 * (h^4 / y) := by ring
    have t4 : |12 * (f 2 * (f 1)^2 - b 2 * (b 1)^2)| ≤ 96 * (h^4 / y) := by
      have hbound : |(b 2 * (b 1)^2) * η 2| ≤ 8 * (h^4 / y) := by
        calc |(b 2 * (b 1)^2) * η 2| ≤ h^4 * (8 / y) :=
              rm_abs_mul_le_of_le (mul_nonneg hb2.1 (sq_nonneg (b 1)))
                hprod211 hη2.2.2
          _ = 8 * (h^4 / y) := by ring
      rw [d211]
      calc |12 * ((b 2 * (b 1)^2) * η 2)| ≤ 12 * (8 * (h^4 / y)) :=
            rm_abs_const_mul_le (by norm_num) hbound
        _ = 96 * (h^4 / y) := by ring
    calc |(f 4 - b 4) - 4 * (f 3 * f 1 - b 3 * b 1)
          - 3 * ((f 2)^2 - (b 2)^2) + 12 * (f 2 * (f 1)^2 - b 2 * (b 1)^2)|
        ≤ |f 4 - b 4| + |4 * (f 3 * f 1 - b 3 * b 1)|
          + |3 * ((f 2)^2 - (b 2)^2)|
          + |12 * (f 2 * (f 1)^2 - b 2 * (b 1)^2)| := by
          refine (abs_add_le _ _).trans ?_
          refine add_le_add ?_ le_rfl
          refine (abs_sub _ _).trans ?_
          refine add_le_add ?_ le_rfl
          exact abs_sub _ _
      _ ≤ 248 * (h^4 / y) := by linarith
  -- Assemble: `248 + 6·42 + 7·8 = 556`.
  have hdecomp : rmK f - rmK b
      = ((f 4 - b 4) - 4 * (f 3 * f 1 - b 3 * b 1)
          - 3 * ((f 2)^2 - (b 2)^2) + 12 * (f 2 * (f 1)^2 - b 2 * (b 1)^2))
        + 6 * ((f 3 - b 3) - 3 * (f 2 * f 1 - b 2 * b 1))
        + 7 * (f 2 - b 2) := by
    unfold rmK
    rw [e1]
    ring
  rw [hdecomp]
  calc |((f 4 - b 4) - 4 * (f 3 * f 1 - b 3 * b 1)
          - 3 * ((f 2)^2 - (b 2)^2) + 12 * (f 2 * (f 1)^2 - b 2 * (b 1)^2))
        + 6 * ((f 3 - b 3) - 3 * (f 2 * f 1 - b 2 * b 1))
        + 7 * (f 2 - b 2)|
      ≤ |((f 4 - b 4) - 4 * (f 3 * f 1 - b 3 * b 1)
          - 3 * ((f 2)^2 - (b 2)^2) + 12 * (f 2 * (f 1)^2 - b 2 * (b 1)^2))|
        + |6 * ((f 3 - b 3) - 3 * (f 2 * f 1 - b 2 * b 1))|
        + |7 * (f 2 - b 2)| := by
        refine (abs_add_le _ _).trans ?_
        exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 248 * (h^4 / y) + 6 * (42 * (h^4 / y)) + 7 * (8 * (h^4 / y)) := by
        exact add_le_add (add_le_add hκ4
          (rm_abs_const_mul_le (by norm_num) hκ3))
          (rm_abs_const_mul_le (by norm_num) hκ2)
    _ = 556 * h^4 / y := by ring

/-- The fourth cumulant of a binomial law, via its factorial moments
`(h)_j π^j`. -/
private theorem rm_binomial_K (h π : ℝ) :
    rmK (fun j => (∏ t ∈ Finset.range j, (h - (t : ℝ))) * π ^ j)
      = h * π * (1 - π) * (1 - 6 * π * (1 - π)) := by
  norm_num [rmK, Finset.prod_range_succ]
  ring


/-- For nonnegative `a i`, the product `∏ (1 + a i)` dominates `1 + ∑ a i`. -/
private lemma rm_one_add_sum_le_prod {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) :
    1 + ∑ i ∈ S, a i ≤ ∏ i ∈ S, (1 + a i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
      have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      have hsum : 0 ≤ ∑ i ∈ s, a i :=
        Finset.sum_nonneg (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      have hprod_ge : (1 : ℝ) ≤ ∏ i ∈ s, (1 + a i) := by linarith
      have hmul : a x * 1 ≤ a x * ∏ i ∈ s, (1 + a i) :=
        mul_le_mul_of_nonneg_left hprod_ge hax
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      nlinarith [ih', hmul, hax, hsum]

/-- For a finset of primes, `1 + ∑ 1/p ≤ ∏ p / (p - 1)`. -/
private lemma rm_one_add_sum_inv_le_prod (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    1 + ∑ p ∈ S, (1 : ℝ) / p ≤ ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := by
  have hfactor : ∀ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have hne : ((p : ℝ) - 1) ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [Finset.prod_congr rfl hfactor]
  refine le_trans ?_ (rm_one_add_sum_le_prod S (fun p => 1 / ((p : ℝ) - 1)) ?_)
  · refine add_le_add le_rfl ?_
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    apply one_div_le_one_div_of_le (by linarith : (0 : ℝ) < p - 1) (by linarith)
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    exact one_div_nonneg.mpr (by linarith)

private theorem rm_exists_prime_prod (h : ℕ) (y : ℝ) (hy : 2 ≤ y) :
    ∃ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ max (h : ℝ) y < (p : ℝ)) ∧
      2 ≤ ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ∧
      (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) < 2 + 4 / y := by
  classical
  -- Abbreviations: `M` is the threshold, `P` the qualifying-prime predicate,
  -- `Sof N` the qualifying primes in `[1, N]`, and `F N` the product of `p / (p - 1)` over them.
  set M : ℝ := max (h : ℝ) y with hMdef
  set P : ℕ → Prop := fun p => p.Prime ∧ M < (p : ℝ) with hPdef
  set Sof : ℕ → Finset ℕ := fun N => (Finset.Icc 1 N).filter P with hSofdef
  set F : ℕ → ℝ := fun N => ∏ p ∈ Sof N, (p : ℝ) / ((p : ℝ) - 1) with hFdef
  have hMy : y ≤ M := le_max_right _ _
  have hM2 : (2 : ℝ) ≤ M := le_trans hy hMy
  have hSof_mem : ∀ {N p : ℕ}, p ∈ Sof N ↔ 1 ≤ p ∧ p ≤ N ∧ P p := by
    intro N p
    simp [hSofdef, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  -- Step 1: some `F N` reaches `2`, by divergence of `∑ 1/p` over primes.
  have hex : ∃ N, 2 ≤ F N := by
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    -- The indicator-like sequence `g` of `1/p` over qualifying primes.
    set g : ℕ → ℝ := fun n => if P n then (1 : ℝ) / n else 0 with hgdef
    have hg_nonneg : ∀ n, 0 ≤ g n := by
      intro n
      by_cases hn : P n <;> simp [hgdef, hn]
    have hg_sum_le : ∀ n, ∑ i ∈ Finset.range n, g i ≤ 1 := by
      intro n
      have h1 : ∑ i ∈ Finset.range n, g i
          = ∑ i ∈ (Finset.range n).filter P, (1 : ℝ) / i := by
        rw [Finset.sum_filter]
      have hsub : (Finset.range n).filter P ⊆ Sof n := by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rw [hSof_mem]
        exact ⟨hi.2.1.one_le, le_of_lt hi.1, hi.2⟩
      have h2 : ∑ i ∈ (Finset.range n).filter P, (1 : ℝ) / i
          ≤ ∑ i ∈ Sof n, (1 : ℝ) / i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _
        positivity
      have h3 : 1 + ∑ i ∈ Sof n, (1 : ℝ) / i ≤ F n := by
        apply rm_one_add_sum_inv_le_prod
        intro p hp
        exact (hSof_mem.mp hp).2.2.1
      have h4 : F n < 2 := hcon n
      linarith [h1 ▸ le_trans h2 (by linarith : ∑ i ∈ Sof n, (1 : ℝ) / i ≤ 1)]
    have hg_summable : Summable g := summable_of_sum_range_le hg_nonneg hg_sum_le
    -- `g` agrees eventually with the prime indicator of `1/n`.
    obtain ⟨K, hK⟩ := exists_nat_gt M
    have hev : g =ᶠ[Filter.atTop] Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) := by
      filter_upwards [Filter.eventually_ge_atTop K] with n hn
      have hMn : M < (n : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hn)
      by_cases hprime : n.Prime
      · have hPn : P n := ⟨hprime, hMn⟩
        simp [hgdef, hPn, Set.indicator_of_mem (show n ∈ {p | p.Prime} from hprime)]
      · have hPn : ¬ P n := fun hP => hprime hP.1
        simp [hgdef, hPn, Set.indicator_of_notMem (show n ∉ {p | p.Prime} from hprime)]
    exact not_summable_one_div_on_primes (hg_summable.congr_atTop hev)
  -- Step 2: take the least such `N`.
  set N : ℕ := Nat.find hex with hNdef
  have hN : 2 ≤ F N := Nat.find_spec hex
  have hNpos : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · exfalso
      have : F N = 1 := by
        rw [h0]
        simp [hFdef, hSofdef]
      linarith
    · exact hpos
  have hprev : F (N - 1) < 2 := by
    have hlt : N - 1 < N := Nat.sub_one_lt_of_lt hNpos
    have := Nat.find_min hex hlt
    exact lt_of_not_ge this
  -- Step 3: `N` itself must be a qualifying prime, else `F N = F (N - 1)`.
  have hPN : P N := by
    by_contra hnot
    have hSeq : Sof N = Sof (N - 1) := by
      ext p
      rw [hSof_mem, hSof_mem]
      constructor
      · rintro ⟨hp1, hpN, hpP⟩
        have hpne : p ≠ N := fun he => hnot (he ▸ hpP)
        exact ⟨hp1, by omega, hpP⟩
      · rintro ⟨hp1, hpN, hpP⟩
        exact ⟨hp1, by omega, hpP⟩
    have : F N = F (N - 1) := by simp [hFdef, hSeq]
    linarith
  obtain ⟨hNprime, hNM⟩ := hPN
  have hNy : y < (N : ℝ) := lt_of_le_of_lt hMy hNM
  -- Step 4: split off the last factor and bound the overshoot.
  have hSsplit : Sof N = insert N (Sof (N - 1)) := by
    ext p
    rw [hSof_mem, Finset.mem_insert, hSof_mem]
    constructor
    · rintro ⟨hp1, hpN, hpP⟩
      by_cases hpe : p = N
      · exact Or.inl hpe
      · exact Or.inr ⟨hp1, by omega, hpP⟩
    · rintro (rfl | ⟨hp1, hpN, hpP⟩)
      · exact ⟨hNpos, le_rfl, ⟨hNprime, hNM⟩⟩
      · exact ⟨hp1, by omega, hpP⟩
  have hNnotmem : N ∉ Sof (N - 1) := by
    intro hmem
    have := (hSof_mem.mp hmem).2.1
    omega
  have hFsplit : F N = ((N : ℝ) / ((N : ℝ) - 1)) * F (N - 1) := by
    show (∏ p ∈ Sof N, (p : ℝ) / ((p : ℝ) - 1))
        = ((N : ℝ) / ((N : ℝ) - 1)) * ∏ p ∈ Sof (N - 1), (p : ℝ) / ((p : ℝ) - 1)
    rw [hSsplit, Finset.prod_insert hNnotmem]
  have hN2 : (2 : ℝ) < N := lt_of_le_of_lt hy hNy
  have hfactor_pos : (0 : ℝ) < (N : ℝ) / ((N : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  have hlt1 : F N < ((N : ℝ) / ((N : ℝ) - 1)) * 2 := by
    rw [hFsplit]
    exact mul_lt_mul_of_pos_left hprev hfactor_pos
  have hlt2 : ((N : ℝ) / ((N : ℝ) - 1)) * 2 < 2 + 4 / y := by
    have hN1 : y / 2 < (N : ℝ) - 1 := by linarith
    have hdiv : (2 : ℝ) / ((N : ℝ) - 1) < 4 / y := by
      have h := div_lt_div_of_pos_left (show (0 : ℝ) < 2 by norm_num)
        (show (0 : ℝ) < y / 2 by linarith) hN1
      have heq : (2 : ℝ) / (y / 2) = 4 / y := by
        have hy0 : y ≠ 0 := by linarith
        field_simp [hy0]
        norm_num
      rwa [heq] at h
    have heq2 : ((N : ℝ) / ((N : ℝ) - 1)) * 2 = 2 + 2 / ((N : ℝ) - 1) := by
      have hne : ((N : ℝ) - 1) ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [heq2]
    linarith
  -- Conclusion with `S = Sof N`.
  refine ⟨Sof N, ?_, hN, lt_trans hlt1 hlt2⟩
  intro p hp
  have hpP := (hSof_mem.mp hp).2.2
  exact ⟨hpP.1, hpP.2⟩



/-- `(h)_j` as a real product `∏_{t<j} (h - t)`. -/
private theorem rm_desc_cast_prod (h j : ℕ) :
    (Nat.descFactorial h j : ℝ) = ∏ t ∈ Finset.range j, ((h : ℝ) - (t : ℝ)) := by
  by_cases hj : j ≤ h
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [Nat.cast_sub (by omega : t ≤ h)]
  · push Not at hj
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj, Nat.cast_zero]
    symm
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
    simp

/-- First part of `prop:sharph`: the formula with error `556 P^4 h^4 / y`. -/
private theorem rm_sharph_formula (h : ℕ) (y : ℝ) (q : ℕ)
    (hh : 1 ≤ h) (hy : 2 ≤ y) (hq1 : 1 < q) (hsf : Squarefree q)
    (hpmax : ∀ p ∈ q.primeFactors, max (h : ℝ) y < (p : ℝ)) :
    |(V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2) -
      (h : ℝ) * (P q) ^ 3 * (1 - 1 / P q) * (1 - 6 * (1 / P q) * (1 - 1 / P q))|
      ≤ 556 * (P q) ^ 4 * (h : ℝ) ^ 4 / y := by
  haveI : NeZero q := ⟨by omega⟩
  have hP1 : 1 ≤ P q := P_ge_one (by omega)
  have hP0 : (0 : ℝ) < P q := by linarith
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set π : ℝ := 1 / P q with hπdef
  have hπ0 : 0 < π := by rw [hπdef]; positivity
  have hπ1 : π ≤ 1 := by
    rw [hπdef, div_le_one hP0]
    linarith
  have hp_h : ∀ p ∈ q.primeFactors, h < p := by
    intro p hp
    have := hpmax p hp
    have hlt : (h : ℝ) < (p : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) this
    exact_mod_cast hlt
  have hp_y : ∀ p ∈ q.primeFactors, y < (p : ℝ) :=
    fun p hp => lt_of_le_of_lt (le_max_right _ _) (hpmax p hp)
  set f : ℕ → ℝ := fun j => rmF q h j with hfdef
  set b : ℕ → ℝ := fun j => (Nat.descFactorial h j : ℝ) * π ^ j with hbdef
  set η : ℕ → ℝ := fun j =>
    if j = 1 ∨ h < j then 0
    else (∏ p ∈ q.primeFactors,
      ((1 - 1 / (p : ℝ)) ^ j)⁻¹ * (1 - (j : ℝ) / (p : ℝ))) - 1 with hηdef
  have hf_eq : ∀ j, f j = b j * (1 + η j) := by
    intro j
    by_cases hj1 : j = 1
    · subst hj1
      have hη1 : η 1 = 0 := by rw [hηdef]; simp
      rw [hη1, add_zero, mul_one]
      show rmF q h 1 = (Nat.descFactorial h 1 : ℝ) * π ^ 1
      rw [rmF_one hq1 hsf, hπdef, Nat.descFactorial_one, pow_one,
        div_eq_mul_one_div]
    · by_cases hjh : h < j
      · have hηj : η j = 0 := by
          rw [hηdef]
          simp [hj1, hjh]
        rw [hηj, add_zero, mul_one]
        show rmF q h j = (Nat.descFactorial h j : ℝ) * π ^ j
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjh, Nat.cast_zero, zero_mul,
          rmF_sharp hq1 hsf hp_h,
          Nat.descFactorial_eq_zero_iff_lt.mpr hjh, Nat.cast_zero, zero_mul]
      · push Not at hjh
        have hηj : η j = (∏ p ∈ q.primeFactors,
            ((1 - 1 / (p : ℝ)) ^ j)⁻¹ * (1 - (j : ℝ) / (p : ℝ))) - 1 := by
          rw [hηdef]
          simp [hj1, not_lt.mpr hjh]
        rw [hηj]
        show rmF q h j = (Nat.descFactorial h j : ℝ) * π ^ j *
          (1 + ((∏ p ∈ q.primeFactors,
            ((1 - 1 / (p : ℝ)) ^ j)⁻¹ * (1 - (j : ℝ) / (p : ℝ))) - 1))
        rw [add_comm (1 : ℝ) _, sub_add_cancel, rmF_sharp hq1 hsf hp_h,
          mul_assoc]
        congr 1
        have hπprod : π ^ j = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) ^ j := by
          rw [hπdef, ← rm_prod_one_sub hsf, Finset.prod_pow]
        rw [hπprod, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := prime_ge_two hp
        have hne : (1 - 1 / (p : ℝ)) ^ j ≠ 0 := by
          apply pow_ne_zero
          have : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
            rw [sub_pos, div_lt_one (by linarith)]
            linarith
          exact ne_of_gt this
        rw [mul_inv_cancel_left₀ hne]
  have hη1 : η 1 = 0 := by rw [hηdef]; simp
  have hηbounds : ∀ j ∈ ({2, 3, 4} : Finset ℕ),
      -1 ≤ η j ∧ η j ≤ 0 ∧ |η j| ≤ 2 * (j : ℝ) ^ 2 / y := by
    intro j hj
    have hj24 : j = 2 ∨ j = 3 ∨ j = 4 := by
      fin_cases hj <;> tauto
    by_cases hjh : h < j
    · have hηj : η j = 0 := by
        rw [hηdef]
        simp [hjh]
      rw [hηj]
      refine ⟨by norm_num, le_refl 0, ?_⟩
      simp only [abs_zero]
      apply div_nonneg (by positivity) (by linarith)
    · push Not at hjh
      have hj1 : j ≠ 1 := by
        rcases hj24 with rfl | rfl | rfl <;> norm_num
      have hηj : η j = (∏ p ∈ q.primeFactors,
          ((1 - 1 / (p : ℝ)) ^ j)⁻¹ * (1 - (j : ℝ) / (p : ℝ))) - 1 := by
        rw [hηdef]
        simp [hj1, not_lt.mpr hjh]
      set g : ℕ → ℝ := fun p =>
        ((1 - 1 / (p : ℝ)) ^ j)⁻¹ * (1 - (j : ℝ) / (p : ℝ)) with hgdef
      have hg_bounds : ∀ p ∈ q.primeFactors,
          1 - (j : ℝ) ^ 2 / (p : ℝ) ^ 2 ≤ g p ∧ g p ≤ 1 ∧ 0 ≤ g p := by
        intro p hp
        have hpj : (j : ℝ) < (p : ℝ) := by
          have h1 : j ≤ h := hjh
          have h2 : h < p := hp_h p hp
          exact_mod_cast lt_of_le_of_lt h1 h2
        obtain ⟨hlo, hhi⟩ := rm_eta_factor p j hj24 hpj
        refine ⟨hlo, hhi, ?_⟩
        have hpos : (0 : ℝ) < 1 - (j : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
          have hp0 : (0 : ℝ) < p := by
            have := prime_ge_two hp
            linarith
          rw [sub_pos, div_lt_one (by positivity)]
          nlinarith [hpj, hp0, sq_nonneg ((p : ℝ) - j)]
        linarith
      have hprod_le_one : (∏ p ∈ q.primeFactors, g p) ≤ 1 :=
        Finset.prod_le_one₀ (fun p hp => (hg_bounds p hp).2.2)
          (fun p hp => (hg_bounds p hp).2.1)
      have hprod_nonneg : 0 ≤ ∏ p ∈ q.primeFactors, g p :=
        Finset.prod_nonneg (fun p hp => (hg_bounds p hp).2.2)
      have hprod_ge : 1 - 2 * (j : ℝ) ^ 2 / y ≤ ∏ p ∈ q.primeFactors, g p := by
        have h1 : (∏ p ∈ q.primeFactors, (1 - (j : ℝ) ^ 2 / (p : ℝ) ^ 2))
            ≤ ∏ p ∈ q.primeFactors, g p :=
          Finset.prod_le_prod₀
            (fun p hp => by
              have hpj : (j : ℝ) < (p : ℝ) := by
                exact_mod_cast lt_of_le_of_lt hjh (hp_h p hp)
              have hp0 : (0 : ℝ) < p := by
                have := prime_ge_two hp
                linarith
              rw [sub_nonneg, div_le_one (by positivity)]
              nlinarith [hpj, hp0])
            (fun p hp => (hg_bounds p hp).1)
        have h2 : 1 - ∑ p ∈ q.primeFactors, (j : ℝ) ^ 2 / (p : ℝ) ^ 2
            ≤ ∏ p ∈ q.primeFactors, (1 - (j : ℝ) ^ 2 / (p : ℝ) ^ 2) :=
          rm_prod_one_sub_ge q.primeFactors
            (fun p => (j : ℝ) ^ 2 / (p : ℝ) ^ 2)
            (fun p hp => by
              constructor
              · positivity
              · have hpj : (j : ℝ) < (p : ℝ) := by
                  exact_mod_cast lt_of_le_of_lt hjh (hp_h p hp)
                have hp0 : (0 : ℝ) < p := by
                  have := prime_ge_two hp
                  linarith
                rw [div_le_one (by positivity)]
                nlinarith [hpj, hp0])
        have h3 : (∑ p ∈ q.primeFactors, (j : ℝ) ^ 2 / (p : ℝ) ^ 2)
            ≤ 2 * (j : ℝ) ^ 2 / y := by
          have hsum := rm_sum_inv_sq_le q.primeFactors y hy hp_y
          have heq : (∑ p ∈ q.primeFactors, (j : ℝ) ^ 2 / (p : ℝ) ^ 2)
              = (j : ℝ) ^ 2 * ∑ p ∈ q.primeFactors, 1 / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            ring
          rw [heq]
          calc (j : ℝ) ^ 2 * ∑ p ∈ q.primeFactors, 1 / (p : ℝ) ^ 2
              ≤ (j : ℝ) ^ 2 * (2 / y) :=
                mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = 2 * (j : ℝ) ^ 2 / y := by ring
        linarith
      rw [hηj]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [abs_le]
      constructor <;> linarith
  have hb_bounds : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ),
      0 ≤ b j ∧ b j ≤ (h : ℝ) ^ j := by
    intro j _
    show 0 ≤ (Nat.descFactorial h j : ℝ) * π ^ j ∧
      (Nat.descFactorial h j : ℝ) * π ^ j ≤ (h : ℝ) ^ j
    constructor
    · positivity
    · calc (Nat.descFactorial h j : ℝ) * π ^ j
          ≤ (h : ℝ) ^ j * 1 := by
            apply mul_le_mul _ _ (by positivity) (by positivity)
            · have hle : Nat.descFactorial h j ≤ h ^ j :=
                Nat.descFactorial_le_pow h j
              exact_mod_cast hle
            · exact pow_le_one₀ hπ0.le hπ1
        _ = (h : ℝ) ^ j := mul_one _
  have herr := rm_cumulant_error (h : ℝ) y f b η hhR (by linarith)
    hf_eq hη1 hηbounds hb_bounds
  have hbK : rmK b = (h : ℝ) * π * (1 - π) * (1 - 6 * π * (1 - π)) := by
    have heq : b = fun j => (∏ t ∈ Finset.range j, ((h : ℝ) - (t : ℝ))) * π ^ j := by
      funext j
      show (Nat.descFactorial h j : ℝ) * π ^ j = _
      rw [rm_desc_cast_prod]
    rw [heq]
    exact rm_binomial_K (h : ℝ) π
  have hmain_eq : (h : ℝ) * (P q) ^ 3 * (1 - π) * (1 - 6 * π * (1 - π))
      = (P q) ^ 4 * rmK b := by
    rw [hbK, hπdef]
    field_simp
  have hV : V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2 = (P q) ^ 4 * rmK f :=
    rm_V4_sub hq1 hsf hh
  have hgoal_eq : (V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2) -
        (h : ℝ) * (P q) ^ 3 * (1 - π) * (1 - 6 * π * (1 - π))
      = (P q) ^ 4 * (rmK f - rmK b) := by
    rw [hV, hmain_eq]
    ring
  rw [hgoal_eq, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (P q) ^ 4)]
  calc (P q) ^ 4 * |rmK f - rmK b|
      ≤ (P q) ^ 4 * (556 * (h : ℝ) ^ 4 / y) :=
        mul_le_mul_of_nonneg_left herr (by positivity)
    _ = 556 * (P q) ^ 4 * (h : ℝ) ^ 4 / y := by ring

/-- Second part of `prop:sharph`: existence of `q` with `2 ≤ P < 2 + 4/y`,
and `V_4 - 3V_2^2 ≤ -h` when `y ≥ 10^6 h^4`. -/
private theorem rm_sharph_exists (h : ℕ) (y : ℝ) (hh : 1 ≤ h) (hy : 2 ≤ y) :
    ∃ q : ℕ, 1 < q ∧ Squarefree q ∧
      (∀ p ∈ q.primeFactors, max (h : ℝ) y < (p : ℝ)) ∧
      2 ≤ P q ∧ P q < 2 + 4 / y ∧
      (10 ^ 6 * (h : ℝ) ^ 4 ≤ y →
        V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2 ≤ -(h : ℝ)) := by
  obtain ⟨S, hS, hPge, hPlt⟩ := rm_exists_prime_prod h y hy
  set q : ℕ := ∏ p ∈ S, p with hqdef
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hPge
    simp at hPge
  have hq1 : 1 < q := by
    obtain ⟨p, hpS⟩ := hSne
    have hpp : p.Prime := hSprime p hpS
    have hdvd : p ∣ q := Finset.dvd_prod_of_mem _ hpS
    have hqpos : 0 < q := by
      apply Finset.prod_pos
      intro p hp
      exact (hSprime p hp).pos
    have hle : p ≤ q := Nat.le_of_dvd hqpos hdvd
    have hp2 : 2 ≤ p := hpp.two_le
    omega
  have hprimeFactors : q.primeFactors = S := Nat.primeFactors_prod hSprime
  have hsf : Squarefree q := by
    have h := Nat.squarefree_prod_primeFactors q
    rw [hprimeFactors] at h
    exact h
  have hpmax : ∀ p ∈ q.primeFactors, max (h : ℝ) y < (p : ℝ) := by
    intro p hp
    rw [hprimeFactors] at hp
    exact (hS p hp).2
  have hPq : P q = ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [P_eq_prod hsf, hprimeFactors]
  refine ⟨q, hq1, hsf, hpmax, by rw [hPq]; exact hPge,
    by rw [hPq]; exact hPlt, ?_⟩
  intro hybig
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hP2 : 2 ≤ P q := by rw [hPq]; exact hPge
  have hP3 : P q < 3 := by
    have h1 : P q < 2 + 4 / y := by rw [hPq]; exact hPlt
    have hy6 : (10 : ℝ) ^ 6 ≤ y := by
      calc (10 : ℝ) ^ 6 = 10 ^ 6 * 1 := by norm_num
        _ ≤ 10 ^ 6 * (h : ℝ) ^ 4 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            calc (1 : ℝ) = 1 ^ 4 := by norm_num
              _ ≤ (h : ℝ) ^ 4 :=
                  pow_le_pow_left₀ zero_le_one hhR 4
        _ ≤ y := hybig
    have h4y : 4 / y < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hform := rm_sharph_formula h y q hh hy hq1 hsf hpmax
  set π : ℝ := 1 / P q with hπdef
  have hP0 : (0 : ℝ) < P q := by linarith
  have hπ_half : π ≤ 1 / 2 := by
    rw [hπdef, div_le_div_iff₀ hP0 (by norm_num)]
    nlinarith [hP2]
  have hπ_third : 1 / 3 < π := by
    rw [hπdef, div_lt_div_iff₀ (by norm_num) hP0]
    nlinarith [hP3]
  have hmain : (h : ℝ) * (P q) ^ 3 * (1 - π) * (1 - 6 * π * (1 - π))
      ≤ -4 * (h : ℝ) / 3 := by
    have h1 : (1 : ℝ) / 2 ≤ 1 - π := by linarith
    have h2 : (1 : ℝ) / 3 ≤ 6 * π * (1 - π) - 1 := by
      have hnn := mul_nonneg (show (0 : ℝ) ≤ π - 1 / 3 by linarith)
        (show (0 : ℝ) ≤ 2 / 3 - π by linarith)
      have h6 : (0 : ℝ) ≤ 6 * ((π - 1 / 3) * (2 / 3 - π)) := by
        linarith [hnn]
      calc (1 : ℝ) / 3
          = (6 * π * (1 - π) - 1) - 6 * ((π - 1 / 3) * (2 / 3 - π)) := by ring
        _ ≤ 6 * π * (1 - π) - 1 := by linarith [h6]
    have h3 : (8 : ℝ) ≤ (P q) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (P q) ^ 3 := pow_le_pow_left₀ (by norm_num) hP2 3
    have hprod : (4 : ℝ) * (h : ℝ) / 3
        ≤ (h : ℝ) * (P q) ^ 3 * (1 - π) * (6 * π * (1 - π) - 1) := by
      calc (4 : ℝ) * (h : ℝ) / 3 = (h : ℝ) * 8 * (1 / 2) * (1 / 3) := by ring
        _ ≤ (h : ℝ) * (P q) ^ 3 * (1 - π) * (6 * π * (1 - π) - 1) := by
            apply mul_le_mul _ h2 (by norm_num) (by positivity)
            apply mul_le_mul _ h1 (by norm_num) (by positivity)
            exact mul_le_mul_of_nonneg_left h3 (by linarith)
    have heq : (h : ℝ) * (P q) ^ 3 * (1 - π) * (1 - 6 * π * (1 - π))
        = -((h : ℝ) * (P q) ^ 3 * (1 - π) * (6 * π * (1 - π) - 1)) := by ring
    rw [heq]
    linarith
  have herr : 556 * (P q) ^ 4 * (h : ℝ) ^ 4 / y ≤ 0.05 := by
    have hP4 : (P q) ^ 4 ≤ 81 := by
      have := pow_le_pow_left₀ hP0.le hP3.le 4
      norm_num at this ⊢
      linarith [this]
    have hhy : (h : ℝ) ^ 4 / y ≤ 1 / 10 ^ 6 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [hybig, pow_pos (show (0 : ℝ) < h by linarith) 4]
    calc 556 * (P q) ^ 4 * (h : ℝ) ^ 4 / y
        = 556 * (P q) ^ 4 * ((h : ℝ) ^ 4 / y) := by ring
      _ ≤ 556 * 81 * (1 / 10 ^ 6) := by
          apply mul_le_mul _ hhy (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_left hP4 (by norm_num)
      _ ≤ 0.05 := by norm_num
  have hle : V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2
      - (h : ℝ) * (P q) ^ 3 * (1 - π) * (1 - 6 * π * (1 - π))
      ≤ 556 * (P q) ^ 4 * (h : ℝ) ^ 4 / y :=
    le_trans (le_abs_self _) hform
  linarith [hle, hmain, herr, hhR]

-- \label{prop:sharph}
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
  exact ⟨rm_sharph_formula, rm_sharph_exists⟩

/-! ## Remark 10.3 (rem:prime): prime modulus

Paper (Section 10, `rem:prime`): let `q = p` be prime. The moments have
period `p` in `h`; for `0 ≤ h < p` and `u = (h/p)(1-h/p)` the number of
reduced residues in an interval of length `h` is `h-1` with probability
`h/p` and `h` otherwise, so `m_2/p = u`, `m_4/p = u(1-3u)` and
`V_4 - 3V_2^2 = (1-1/p)^{-4} u (1-6u)`, at most `2` in absolute value.

Proved below. For `0 ≤ h < p`: the two-value distribution (private lemma
`remPrime_m_moment_eq`) and, in `rem_prime`, `m_2/p = u`, `m_4/p = u(1-3u)`,
the `V` identity via `m_k = p·((p-1)/p)^k·V_k` (lem:Y) and the bound `2`.
For all `h`: the period `p` (`rem_prime_m_periodic`, `rem_prime_V_periodic`)
and the bound `2` (`rem_prime_bound_all`). The bound is attained: at
`p = 2, h = 1` the identity gives the value `-2`; this instance is not stated
as a theorem. The same statements were also checked in exact rational
arithmetic for all primes `p < 60` and all `0 ≤ h < p`, by the script
`tools/check_prime_remark.py`. Edge case `h = 0`: `u = 0`, both moments and
`V_2 = V_4 = 0`; the `h-1` class is empty. -/

/-- For prime `p`, `Coprime (m+n) p` iff `p ∤ m+n`. -/
private theorem remPrime_coprime_iff {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    Nat.Coprime (m + n) p ↔ ¬ p ∣ m + n := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]

/-- At most one `m` in an interval of length `< p` has `p ∣ m + n`. -/
private theorem remPrime_bad_card_le_one {p h n : ℕ} (hh : h < p) :
    ((Finset.Icc 1 h).filter (fun m => p ∣ m + n)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
  wlog hab : a ≤ b generalizing a b with H
  · exact (H b a hb ha (le_of_not_ge hab)).symm
  have hdvd : p ∣ b - a := by
    have := Nat.dvd_sub hb.2 ha.2
    rwa [show b + n - (a + n) = b - a by omega] at this
  have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-- Exactly one `j ∈ [1,p]` has `p ∣ j + c`. -/
private theorem remPrime_bad_card_eq_one {p : ℕ} (hp : p.Prime) (c : ℕ) :
    ((Finset.Icc 1 p).filter (fun j => p ∣ j + c)).card = 1 := by
  have hp0 : 0 < p := hp.pos
  apply Finset.card_eq_one.mpr
  refine ⟨p - c % p, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  have hmod : c % p < p := Nat.mod_lt c hp0
  have hdiv : p * (c / p) + c % p = c := Nat.div_add_mod c p
  constructor
  · rintro ⟨⟨hj1, hj2⟩, hdvd⟩
    -- j and p - c%p both in [1,p], congruent mod p, hence equal
    have hdvd2 : p ∣ (p - c % p) + c := ⟨c / p + 1, by
      have : (p - c % p) + c = p * (c / p + 1) := by
        rw [Nat.mul_succ]; omega
      rw [this]⟩
    rcases le_total j (p - c % p) with hle | hle
    · have hd : p ∣ (p - c % p) - j := by
        have := Nat.dvd_sub hdvd2 hdvd
        rwa [show (p - c % p) + c - (j + c) = (p - c % p) - j by omega] at this
      have : (p - c % p) - j = 0 :=
        Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    · have hd : p ∣ j - (p - c % p) := by
        have := Nat.dvd_sub hdvd hdvd2
        rwa [show j + c - ((p - c % p) + c) = j - (p - c % p) by omega] at this
      have : j - (p - c % p) = 0 :=
        Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
  · intro hj
    subst hj
    refine ⟨⟨by omega, by omega⟩, ⟨c / p + 1, ?_⟩⟩
    rw [Nat.mul_succ]; omega

/-- The set of `n ∈ [1,p]` for which some `m ∈ [1,h]` has `p ∣ m+n`
(the `h-1` class) has cardinality `h`, for `h < p`. -/
private theorem remPrime_class_card {p h : ℕ} (_hp : p.Prime) (hh : h < p) :
    ((Finset.Icc 1 p).filter
      (fun n => ∃ m ∈ Finset.Icc 1 h, p ∣ m + n)).card = h := by
  have hset : (Finset.Icc 1 p).filter (fun n => ∃ m ∈ Finset.Icc 1 h, p ∣ m + n)
      = (Finset.Icc 1 h).image (fun m => p - m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, m, ⟨hm1, hm2⟩, hdvd⟩
      refine ⟨m, ⟨hm1, hm2⟩, ?_⟩
      obtain ⟨t, ht⟩ := hdvd
      -- m + n = p * t with 2 ≤ m + n ≤ h + p < 2p, so t = 1
      have ht1 : t = 1 := by
        rcases Nat.lt_trichotomy t 1 with h1 | h1 | h1
        · have ht0 : t = 0 := by omega
          subst ht0
          simp at ht
          omega
        · exact h1
        · have : m + n ≥ 2 * p := by
            calc m + n = p * t := ht
              _ ≥ p * 2 := Nat.mul_le_mul_left p h1
              _ = 2 * p := by ring
          omega
      rw [ht1] at ht
      simp at ht
      omega
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, m, ⟨hm1, hm2⟩, ⟨1, by omega⟩⟩
  rw [hset, Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    dsimp only at hab
    omega

/-- Count value on each class, as a real number. -/
private theorem remPrime_count_eq {p h n : ℕ} (hp : p.Prime) (hh : h < p) :
    (reducedResiduesCount p h n : ℝ)
      = if (∃ m ∈ Finset.Icc 1 h, p ∣ m + n) then (h : ℝ) - 1 else (h : ℝ) := by
  have hcard : reducedResiduesCount p h n
      + ((Finset.Icc 1 h).filter (fun m => p ∣ m + n)).card = h := by
    unfold reducedResiduesCount
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 h) (p := fun m => Nat.Coprime (m + n) p)
    have h2 : (Finset.Icc 1 h).filter (fun m => ¬ Nat.Coprime (m + n) p)
        = (Finset.Icc 1 h).filter (fun m => p ∣ m + n) := by
      apply Finset.filter_congr
      intro m _
      rw [remPrime_coprime_iff hp]
      simp
    rw [h2] at h1
    simpa using h1
  by_cases hex : ∃ m ∈ Finset.Icc 1 h, p ∣ m + n
  · rw [if_pos hex]
    have hbad : ((Finset.Icc 1 h).filter (fun m => p ∣ m + n)).card = 1 := by
      apply le_antisymm (remPrime_bad_card_le_one hh)
      rw [Finset.one_le_card]
      obtain ⟨m, hm, hdvd⟩ := hex
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hdvd⟩⟩
    have : (reducedResiduesCount p h n : ℝ) + 1 = h := by
      have := congrArg (fun t : ℕ => (t : ℝ)) hcard
      rw [hbad] at this
      push_cast at this
      linarith
    linarith
  · rw [if_neg hex]
    have hbad : ((Finset.Icc 1 h).filter (fun m => p ∣ m + n)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm hdvd
      exact hex ⟨m, hm, hdvd⟩
    rw [hbad, add_zero] at hcard
    rw [hcard]

/-- Two-value distribution: `m_k` as a sum over the two classes. -/
private theorem remPrime_m_moment_eq {p h k : ℕ} (hp : p.Prime) (hh : h < p) :
    m_moment k p h
      = (h : ℝ) * ((h : ℝ) - 1 - ((p : ℝ) - 1) / p * h) ^ k
        + ((p : ℝ) - h) * ((h : ℝ) - ((p : ℝ) - 1) / p * h) ^ k := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold m_moment
  rw [Nat.totient_prime hp]
  have hcast : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le]; simp
  rw [hcast]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 p)
    (fun n => ∃ m ∈ Finset.Icc 1 h, p ∣ m + n)
    (fun n => ((reducedResiduesCount p h n : ℝ)
      - ((p : ℝ) - 1) / p * h) ^ k)]
  have hsum1 : (∑ n ∈ (Finset.Icc 1 p).filter
        (fun n => ∃ m ∈ Finset.Icc 1 h, p ∣ m + n),
        ((reducedResiduesCount p h n : ℝ) - ((p : ℝ) - 1) / p * h) ^ k)
      = (h : ℝ) * ((h : ℝ) - 1 - ((p : ℝ) - 1) / p * h) ^ k := by
    rw [Finset.sum_congr rfl (g := fun _ =>
      ((h : ℝ) - 1 - ((p : ℝ) - 1) / p * h) ^ k) ?_]
    · rw [Finset.sum_const, remPrime_class_card hp hh, nsmul_eq_mul]
    · intro n hn
      rw [Finset.mem_filter] at hn
      rw [remPrime_count_eq hp hh, if_pos hn.2]
  have hsum2 : (∑ n ∈ (Finset.Icc 1 p).filter
        (fun n => ¬ ∃ m ∈ Finset.Icc 1 h, p ∣ m + n),
        ((reducedResiduesCount p h n : ℝ) - ((p : ℝ) - 1) / p * h) ^ k)
      = ((p : ℝ) - h) * ((h : ℝ) - ((p : ℝ) - 1) / p * h) ^ k := by
    rw [Finset.sum_congr rfl (g := fun _ =>
      ((h : ℝ) - ((p : ℝ) - 1) / p * h) ^ k) ?_]
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc 1 p).filter
          (fun n => ¬ ∃ m ∈ Finset.Icc 1 h, p ∣ m + n)).card = p - h := by
        have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 p) (p := fun n => ∃ m ∈ Finset.Icc 1 h, p ∣ m + n)
        rw [remPrime_class_card hp hh, Nat.card_Icc] at h1
        simp only [Nat.add_sub_cancel] at h1
        omega
      rw [hcard]
      have : (((p - h : ℕ) : ℝ)) = (p : ℝ) - h := by
        rw [Nat.cast_sub hh.le]
      rw [this]
    · intro n hn
      rw [Finset.mem_filter] at hn
      rw [remPrime_count_eq hp hh, if_neg hn.2]
  rw [hsum1, hsum2]

/-- `V_k = 0` at `h = 0` for `k ≥ 1`, directly from the definition. -/
private theorem remPrime_V_zero {p k : ℕ} (hk : 1 ≤ k) :
    V_moment k p 0 = 0 := by
  unfold V_moment V_moment_C
  rw [Finset.sum_eq_zero]
  · simp
  · intro qvec _
    rw [mul_eq_zero]
    right
    apply Finset.sum_eq_zero
    intro avec _
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩)
    unfold E_sum
    simp

/-- `m_k = 0` at `h = 0` for `k ≥ 1`. -/
private theorem remPrime_m_zero {p k : ℕ} (hk : 1 ≤ k) :
    m_moment k p 0 = 0 := by
  unfold m_moment reducedResiduesCount
  apply Finset.sum_eq_zero
  intro n _
  simp [show k ≠ 0 by omega]

/-- Relation `m_k = p·((p-1)/p)^k·V_k` for prime `p`, `h ≥ 1` (lem:Y). -/
private theorem remPrime_m_eq_V {p h k : ℕ} (hp : p.Prime) (hh : 1 ≤ h) :
    m_moment k p h = (p : ℝ) * (((p : ℝ) - 1) / p) ^ k * V_moment k p h := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have h := (lem_Y (q := p) hp.one_lt hp.squarefree).2.2.2.2 k h hh
  rw [Nat.totient_prime hp] at h
  have hcast : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le]; simp
  rw [hcast] at h
  exact h

-- \label{rem:prime}
/-- Remark 10.3 (`rem:prime`), main statement: for prime `p` and `0 ≤ h < p`,
with `u = (h/p)(1-h/p)`, `m_2/p = u`, `m_4/p = u(1-3u)`,
`V_4 - 3V_2^2 = (1-1/p)^{-4} u (1-6u)`, and `|V_4 - 3V_2^2| ≤ 2`. -/
theorem rem_prime {p h : ℕ} (hp : p.Prime) (hh : h < p) :
    let u : ℝ := (h : ℝ) / p * (1 - (h : ℝ) / p)
    m_moment 2 p h / p = u ∧ m_moment 4 p h / p = u * (1 - 3 * u) ∧
    V_moment 4 p h - 3 * (V_moment 2 p h) ^ 2
      = (1 - 1 / (p : ℝ)) ^ (-4 : ℤ) * u * (1 - 6 * u) ∧
    |V_moment 4 p h - 3 * (V_moment 2 p h) ^ 2| ≤ 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set u : ℝ := (h : ℝ) / p * (1 - (h : ℝ) / p) with hu
  have hm2 : m_moment 2 p h = (p : ℝ) * u := by
    rw [remPrime_m_moment_eq hp hh, hu]
    field_simp
    ring
  have hm4 : m_moment 4 p h = (p : ℝ) * (u * (1 - 3 * u)) := by
    rw [remPrime_m_moment_eq hp hh, hu]
    field_simp
    ring
  have hV : V_moment 4 p h - 3 * (V_moment 2 p h) ^ 2
      = (1 - 1 / (p : ℝ)) ^ (-4 : ℤ) * u * (1 - 6 * u) := by
    rcases Nat.eq_zero_or_pos h with rfl | hh1
    · rw [remPrime_V_zero (by norm_num), remPrime_V_zero (by norm_num)]
      simp [hu]
    · have ha : ((p : ℝ) - 1) / p ≠ 0 := by
        apply div_ne_zero _ hp0
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        linarith
      have hrel2 := remPrime_m_eq_V (k := 2) hp hh1
      have hrel4 := remPrime_m_eq_V (k := 4) hp hh1
      rw [hm2] at hrel2
      rw [hm4] at hrel4
      have hV2 : V_moment 2 p h = u / (((p : ℝ) - 1) / p) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 ha)]
        apply mul_left_cancel₀ hp0
        linear_combination -hrel2
      have hV4 : V_moment 4 p h
          = (u * (1 - 3 * u)) / (((p : ℝ) - 1) / p) ^ 4 := by
        rw [eq_div_iff (pow_ne_zero 4 ha)]
        apply mul_left_cancel₀ hp0
        linear_combination -hrel4
      rw [hV2, hV4]
      have hbase : (1 : ℝ) - 1 / p = ((p : ℝ) - 1) / p := by field_simp
      rw [hbase]
      field_simp
      ring
  have hu0 : 0 ≤ u := by
    rw [hu]
    apply mul_nonneg (by positivity)
    have : (h : ℝ) / p ≤ 1 := by
      rw [div_le_one hp0']
      exact_mod_cast hh.le
    linarith
  have hu14 : u ≤ 1 / 4 := by
    have hsq := sq_nonneg ((h : ℝ) / p - 1 / 2)
    rw [hu]
    nlinarith [hsq]
  have habsu : |u * (1 - 6 * u)| ≤ 1 / 8 := by
    rw [abs_le]
    constructor
    · have hnn := mul_nonneg (show (0 : ℝ) ≤ 1 / 4 - u by linarith)
        (show (0 : ℝ) ≤ u + 1 / 12 by linarith)
      nlinarith [hnn]
    · have hsq := sq_nonneg (u - 1 / 12)
      nlinarith [hsq]
  have hfactor : |(1 - 1 / (p : ℝ)) ^ (-4 : ℤ)| ≤ 16 := by
    have hb12 : (1 : ℝ) / 2 ≤ 1 - 1 / p := by
      have h1 : (1 : ℝ) / p ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        exact_mod_cast hp2
      linarith
    have hbpos : (0 : ℝ) < 1 - 1 / p := by linarith
    have heq : (1 - 1 / (p : ℝ)) ^ (-4 : ℤ) = ((1 - 1 / (p : ℝ))⁻¹) ^ 4 := by
      rw [zpow_neg, zpow_ofNat, ← inv_pow]
    rw [heq, abs_of_pos (by positivity)]
    have hinv : (1 - 1 / (p : ℝ))⁻¹ ≤ 2 := by
      have := inv_anti₀ (show (0 : ℝ) < 1 / 2 by norm_num) hb12
      simpa using this
    calc ((1 - 1 / (p : ℝ))⁻¹) ^ 4 ≤ (2 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hinv 4
      _ = 16 := by norm_num
  refine ⟨by rw [hm2]; exact mul_div_cancel_left₀ u hp0,
    by rw [hm4]; exact mul_div_cancel_left₀ _ hp0, hV, ?_⟩
  rw [hV]
  calc |(1 - 1 / (p : ℝ)) ^ (-4 : ℤ) * u * (1 - 6 * u)|
      = |(1 - 1 / (p : ℝ)) ^ (-4 : ℤ)| * |u * (1 - 6 * u)| := by
        rw [mul_assoc, abs_mul]
    _ ≤ 16 * (1 / 8) :=
        mul_le_mul hfactor habsu (abs_nonneg _) (by norm_num)
    _ = 2 := by norm_num

/-- Count periodicity: shifting the interval length by `p` adds exactly
`p - 1` reduced residues. -/
private theorem remPrime_count_add_p {p h n : ℕ} (hp : p.Prime) :
    reducedResiduesCount p (h + p) n
      = reducedResiduesCount p h n + (p - 1) := by
  unfold reducedResiduesCount
  have hsplit : Finset.Icc 1 (h + p)
      = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (h + p) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hsplit, Finset.filter_union]
  have hdisj : Disjoint
      ((Finset.Icc 1 h).filter (fun m => Nat.Coprime (m + n) p))
      ((Finset.Icc (h + 1) (h + p)).filter (fun m => Nat.Coprime (m + n) p)) := by
    apply Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
    apply Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  congr 1
  have himage : (Finset.Icc (h + 1) (h + p)).filter
        (fun m => Nat.Coprime (m + n) p)
      = ((Finset.Icc 1 p).filter
          (fun j => Nat.Coprime (j + (h + n)) p)).image (fun j => j + h) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      exact ⟨m - h, ⟨⟨by omega, by omega⟩,
        by rwa [show m - h + (h + n) = m + n by omega]⟩, by omega⟩
    · rintro ⟨j, ⟨⟨h1, h2⟩, hc⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩,
        by rwa [show j + h + n = j + (h + n) by ring]⟩
  rw [himage, Finset.card_image_of_injOn]
  · have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 p) (p := fun j => Nat.Coprime (j + (h + n)) p)
    have h2 : (Finset.Icc 1 p).filter
          (fun j => ¬ Nat.Coprime (j + (h + n)) p)
        = (Finset.Icc 1 p).filter (fun j => p ∣ j + (h + n)) := by
      apply Finset.filter_congr
      intro j _
      rw [remPrime_coprime_iff hp]
      simp
    rw [h2, remPrime_bad_card_eq_one hp] at h1
    simp at h1
    omega
  · intro a _ b _ hab
    simp only [] at hab
    omega

/-- Period `p` in `h` for the moments `m_k` (Remark 10.3). -/
theorem rem_prime_m_periodic {p k h : ℕ} (hp : p.Prime) :
    m_moment k p (h + p) = m_moment k p h := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold m_moment
  rw [Nat.totient_prime hp]
  have hcast : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le]; simp
  rw [hcast]
  apply Finset.sum_congr rfl
  intro n _
  rw [remPrime_count_add_p hp]
  push_cast [hcast]
  congr 1
  field_simp
  ring

/-- Period `p` in `h` for `V_k`, `k ≥ 1` (Remark 10.3). -/
theorem rem_prime_V_periodic {p k h : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    V_moment k p (h + p) = V_moment k p h := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha : ((p : ℝ) - 1) / p ≠ 0 := by
    apply div_ne_zero _ hp0
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rcases Nat.eq_zero_or_pos h with rfl | hh1
  · simp only [zero_add]
    rw [remPrime_V_zero hk]
    have hrel := remPrime_m_eq_V (k := k) (h := p) hp hp.pos
    have hm : m_moment k p p = 0 := by
      have := rem_prime_m_periodic (k := k) (h := 0) hp
      simpa [remPrime_m_zero hk] using this
    rw [hm] at hrel
    have : (p : ℝ) * (((p : ℝ) - 1) / p) ^ k ≠ 0 :=
      mul_ne_zero hp0 (pow_ne_zero k ha)
    exact (mul_eq_zero.mp hrel.symm).resolve_left this
  · have hrel1 := remPrime_m_eq_V (k := k) (h := h + p) hp (by omega)
    have hrel2 := remPrime_m_eq_V (k := k) (h := h) hp hh1
    rw [rem_prime_m_periodic hp] at hrel1
    have hcancel : (p : ℝ) * (((p : ℝ) - 1) / p) ^ k ≠ 0 :=
      mul_ne_zero hp0 (pow_ne_zero k ha)
    exact mul_left_cancel₀ hcancel (hrel1.symm.trans hrel2)

/-- `V_k` depends only on `h mod p`, `k ≥ 1`. -/
private theorem remPrime_V_add_mul {p k r t : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    V_moment k p (r + t * p) = V_moment k p r := by
  induction t with
  | zero => simp
  | succ t ih =>
    have : r + (t + 1) * p = (r + t * p) + p := by ring
    rw [this, rem_prime_V_periodic hp hk, ih]

/-- Bound `|V_4 - 3V_2^2| ≤ 2` for prime `p` and **all** `h`
(Remark 10.3, via period `p`). -/
theorem rem_prime_bound_all {p h : ℕ} (hp : p.Prime) :
    |V_moment 4 p h - 3 * (V_moment 2 p h) ^ 2| ≤ 2 := by
  have hV : ∀ k : ℕ, 1 ≤ k → V_moment k p h = V_moment k p (h % p) := by
    intro k hk
    have hdecomp : h = h % p + (h / p) * p := by
      rw [Nat.mul_comm]
      exact (Nat.mod_add_div h p).symm
    conv_lhs => rw [hdecomp]
    exact remPrime_V_add_mul hp hk
  rw [hV 4 (by norm_num), hV 2 (by norm_num)]
  exact (rem_prime hp (Nat.mod_lt h hp.pos)).2.2.2


end FourthMomentZ
