import FourthMomentZ.Prelim
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Sums of Singular Series, Identities & Truncation (Section 9 / `sec:R4`)

Contains the 4 lemmas from Section 9:
- `lem_Y` (\label{lem:Y})
- `lem_identity` (\label{lem:identity})
- `lem_cumulant` (\label{lem:cumulant})
- `lem_trunc` (\label{lem:trunc})

At the end of the file: for a set `J` of at most four integers, the product that
defines `Sg_full J` converges (`Sg_full_multipliable`, `Sg_q_primorial_tendsto_Sg_full`).
-/

open scoped BigOperators
open ArithmeticFunction

namespace FourthMomentZ

/-! ## Helpers for `lem_Y`: exponentials, CRT counting -/

private theorem ssr4_eExp_add (α β : ℝ) : eExp (α + β) = eExp α * eExp β := by
  unfold eExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem ssr4_eExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eExp (∑ i ∈ s, f i) = ∏ i ∈ s, eExp (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [eExp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ssr4_eExp_add, ih]

private theorem ssr4_eExp_int (n : ℤ) : eExp (n : ℝ) = 1 := by
  have h := eExp_add_int 0 n
  simpa [eExp] using h

private theorem ssr4_eExp_eq_one_iff (α : ℝ) :
    eExp α = 1 ↔ ∃ n : ℤ, α = n := by
  unfold eExp
  constructor
  · intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (2 : ℂ) * Real.pi * Complex.I * α = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
    have h2 : (α : ℂ) = n := by
      apply mul_left_cancel₀ (a := (2 : ℂ) * Real.pi * Complex.I)
      · simp [hpi]
      · rw [this]; ring
    have hre := congrArg Complex.re h2
    simpa using hre
  · rintro ⟨n, rfl⟩
    exact ssr4_eExp_int n

/-- Product of `0/1` indicators. -/
private theorem ssr4_prod_indicator {ι : Type*} (s : Finset ι) (p : ι → Prop)
    [DecidablePred p] :
    (∏ i ∈ s, (if p i then (1 : ℝ) else 0)) = if (∀ i ∈ s, p i) then 1 else 0 := by
  by_cases h : ∀ i ∈ s, p i
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i hi => if_pos (h i hi))
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, hpi⟩ := h
    exact Finset.prod_eq_zero hi (if_neg hpi)

private theorem ssr4_prod_indicator_c {ι : Type*} (s : Finset ι) (p : ι → Prop)
    [DecidablePred p] :
    (∏ i ∈ s, (if p i then (1 : ℂ) else 0)) = if (∀ i ∈ s, p i) then 1 else 0 := by
  by_cases h : ∀ i ∈ s, p i
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i hi => if_pos (h i hi))
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, hpi⟩ := h
    exact Finset.prod_eq_zero hi (if_neg hpi)

/-- `gcd(t, q) = 1` iff no prime factor of `q` divides `t`. -/
private theorem ssr4_gcd_eq_one_iff {q : ℕ} (hq : q ≠ 0) (t : ℤ) :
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
private theorem ssr4_crt_add_eq_zero_iff {q : ℕ} [NeZero q] (hsf : Squarefree q)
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
private theorem ssr4_local_count {q k : ℕ} [NeZero q] (hsf : Squarefree q)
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
private theorem ssr4_expect_indicator {q k : ℕ} [NeZero q] (hq1 : 1 < q)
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
      rw [ssr4_prod_indicator]
      congr 1
      apply propext
      constructor
      · intro h i hi p hp
        exact (ssr4_gcd_eq_one_iff hq0 _).mp (h i hi) p hp
      · intro h i hi
        exact (ssr4_gcd_eq_one_iff hq0 _).mpr (fun p hp => h i hi p hp)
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
          rw [ssr4_crt_add_eq_zero_iff hsf n (d i) p]
          exact h (p : ℕ) p.2
        · rw [if_neg h]
          push Not at h
          obtain ⟨p, hp, hpd⟩ := h
          apply Finset.prod_eq_zero (Finset.mem_univ ⟨p, hp⟩)
          rw [if_pos]
          rw [ssr4_crt_add_eq_zero_iff hsf n (d i) ⟨p, hp⟩]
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
    Finset.prod_congr rfl (fun p _ => ssr4_local_count hsf d J p)]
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

/-- First part of `lem_Y`: expectation of a product of `Y`'s. -/
private theorem ssr4_expect_prod_Y {q k : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (d : Fin k → ℤ) :
    E_unif q (fun n => ∏ i : Fin k, Y_rv q (d i) n) = Sg0_tuple_q d q := by
  have hq0 : q ≠ 0 := by omega
  -- Expand the product over subsets J.
  have hexpand : ∀ n : ZMod q, (∏ i : Fin k, Y_rv q (d i) n)
      = ∑ J : Finset (Fin k), (-1 : ℝ) ^ (k - J.card) * (P q) ^ J.card *
          ∏ i ∈ J, (if Int.gcd ((n.val : ℤ) + d i) q = 1 then (1 : ℝ) else 0) := by
    intro n
    have hY : ∀ i : Fin k, Y_rv q (d i) n
        = (P q * (if Int.gcd ((n.val : ℤ) + d i) q = 1 then (1 : ℝ) else 0)) + (-1) := by
      intro i
      unfold Y_rv
      ring
    rw [Finset.prod_congr rfl (fun i _ => hY i), Fintype.prod_add]
    apply Finset.sum_congr rfl
    intro J _
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_compl,
      Fintype.card_fin]
    ring
  unfold E_unif Sg0_tuple_q
  rw [Finset.sum_congr rfl (fun n _ => hexpand n), Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  -- Pull constants out of the inner sum and use the indicator expectation.
  have hInd := ssr4_expect_indicator hq1 hsf d J
  unfold E_unif at hInd
  have hP : (P q) ^ J.card * ((1 / (q : ℝ)) * ∑ n : ZMod q,
        ∏ i ∈ J, (if Int.gcd ((n.val : ℤ) + d i) q = 1 then (1 : ℝ) else 0))
      = Sg_tuple_q d J q := by
    rw [hInd]
    unfold Sg_tuple_q
    rw [P_eq_prod hsf, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := prime_ge_two hp
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : ((p : ℝ) - 1) ≠ 0 := by linarith
    have hfactor : (1 - (1 : ℝ) / (p : ℝ)) = ((p : ℝ) - 1) / (p : ℝ) := by
      field_simp
    rw [hfactor, div_zpow]
    simp only [zpow_natCast, zpow_neg]
    rw [div_pow, inv_div_inv]
  have hsum : (∑ n : ZMod q, (-1 : ℝ) ^ (k - J.card) * (P q) ^ J.card *
        ∏ i ∈ J, (if Int.gcd ((n.val : ℤ) + d i) q = 1 then (1 : ℝ) else 0))
      = ((-1 : ℝ) ^ (k - J.card) * (P q) ^ J.card) * ∑ n : ZMod q,
          ∏ i ∈ J, (if Int.gcd ((n.val : ℤ) + d i) q = 1 then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
  rw [hsum]
  have hring : (1 / (q : ℝ)) * (((-1 : ℝ) ^ (k - J.card) * (P q) ^ J.card) *
        ∑ n : ZMod q, ∏ i ∈ J,
          (if Int.gcd ((n.val : ℤ) + d i) q = 1 then (1 : ℝ) else 0))
      = (-1 : ℝ) ^ (k - J.card) * ((P q) ^ J.card * ((1 / (q : ℝ)) *
          ∑ n : ZMod q, ∏ i ∈ J,
            (if Int.gcd ((n.val : ℤ) + d i) q = 1 then (1 : ℝ) else 0))) := by
    ring
  rw [hring, hP]

/-! ## Helpers for `lem_Y`: Ramanujan sums and Fourier expansion of `Y` -/

private theorem ssr4_eExp_nat_mul (b : ℕ) (α : ℝ) :
    eExp ((b : ℝ) * α) = (eExp α) ^ b := by
  induction b with
  | zero => simp [eExp]
  | succ b ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ssr4_eExp_add, ih, pow_succ, mul_comm]

/-- Geometric sum of additive character over a complete residue system. -/
private theorem ssr4_geom_eExp {m : ℕ} (hm : 0 < m) (t : ℤ) :
    (∑ b ∈ Finset.Icc 1 m, eExp ((b : ℝ) * (t : ℝ) / (m : ℝ)))
      = if ((m : ℤ) ∣ t) then (m : ℂ) else 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set ζ : ℂ := eExp ((t : ℝ) / (m : ℝ)) with hζ
  have hterm : ∀ b : ℕ, eExp ((b : ℝ) * (t : ℝ) / (m : ℝ)) = ζ ^ b := by
    intro b
    rw [hζ, ← ssr4_eExp_nat_mul]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl (fun b _ => hterm b)]
  have hIcc : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  -- ∑ i ∈ range m, ζ^(1+i) = ζ * ∑ i ∈ range m, ζ^i
  have hfactor : (∑ i ∈ Finset.range m, ζ ^ (1 + i))
      = ζ * ∑ i ∈ Finset.range m, ζ ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, pow_one]
  rw [hfactor]
  by_cases hdvd : (m : ℤ) ∣ t
  · rw [if_pos hdvd]
    obtain ⟨c, hc⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [hζ]
      have : (t : ℝ) / (m : ℝ) = (c : ℝ) := by
        rw [hc]
        push_cast
        field_simp
      rw [this]
      exact ssr4_eExp_int c
    rw [hζ1]
    simp
  · rw [if_neg hdvd]
    have hζm : ζ ^ m = 1 := by
      rw [hζ, ← ssr4_eExp_nat_mul]
      have : (m : ℝ) * ((t : ℝ) / (m : ℝ)) = (t : ℝ) := by field_simp
      rw [this]
      exact ssr4_eExp_int t
    have hζ1 : ζ ≠ 1 := by
      intro hζeq
      rw [hζ, ssr4_eExp_eq_one_iff] at hζeq
      obtain ⟨c, hc⟩ := hζeq
      apply hdvd
      use c
      have : (t : ℝ) = (m : ℝ) * c := by
        have := congrArg (fun x : ℝ => (m : ℝ) * x) hc
        rw [mul_div_cancel₀ _ hm'] at this
        rw [this]
      exact_mod_cast this
    have hgeom := geom_sum_mul ζ m
    rw [hζm] at hgeom
    simp only [sub_self] at hgeom
    have hsum0 : (∑ i ∈ Finset.range m, ζ ^ i) = 0 := by
      rcases mul_eq_zero.mp hgeom with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hζ1
    rw [hsum0, mul_zero]

/-- Ramanujan sum `c_r(t)`. -/
private noncomputable def ssr4_ram (r : ℕ) (t : ℤ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
    eExp ((a : ℝ) * (t : ℝ) / (r : ℝ))

private theorem ssr4_sum_moebius_divisors (n : ℕ) :
    (∑ e ∈ n.divisors, (moebius e : ℤ)) = if n = 1 then 1 else 0 := by
  have h := congrFun (congrArg DFunLike.coe
    ArithmeticFunction.moebius_mul_coe_zeta) n
  simp only [ArithmeticFunction.coe_mul_zeta_apply] at h
  rw [h]
  by_cases hn : n = 1
  · simp [hn]
  · simp [hn, ArithmeticFunction.one_apply_ne hn]

/-- Coprimality indicator via Möbius inversion. -/
private theorem ssr4_coprime_indicator {a r : ℕ} (hr : r ≠ 0) :
    (if Nat.Coprime a r then (1 : ℂ) else 0)
      = ∑ e ∈ r.divisors, (if e ∣ a then (moebius e : ℂ) else 0) := by
  rw [← Finset.sum_filter]
  have hfilter : r.divisors.filter (fun e => e ∣ a) = (Nat.gcd a r).divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨her, -⟩, hea⟩
      exact ⟨Nat.dvd_gcd hea her, by
        simp [Nat.gcd_eq_zero_iff, hr]⟩
    · rintro ⟨heg, -⟩
      exact ⟨⟨heg.trans (Nat.gcd_dvd_right a r), hr⟩,
        heg.trans (Nat.gcd_dvd_left a r)⟩
  rw [hfilter, ← Int.cast_sum, ssr4_sum_moebius_divisors]
  by_cases h : Nat.Coprime a r
  · rw [if_pos h, if_pos (Nat.coprime_iff_gcd_eq_one.mp h)]
    norm_num
  · rw [if_neg h, if_neg (fun hg => h (Nat.coprime_iff_gcd_eq_one.mpr hg))]
    norm_num

/-- Ramanujan sum as a divisor sum. -/
private theorem ssr4_ram_eq {r : ℕ} (hr : 0 < r) (t : ℤ) :
    ssr4_ram r t = ∑ s ∈ r.divisors.filter (fun s : ℕ => ((s : ℤ) ∣ t)),
      (moebius (r / s) : ℂ) * (s : ℂ) := by
  have hr0 : r ≠ 0 := hr.ne'
  unfold ssr4_ram
  rw [Finset.sum_filter]
  -- insert the Möbius indicator
  have h1 : (∑ a ∈ Finset.Icc 1 r,
        (if Nat.Coprime a r then eExp ((a : ℝ) * (t : ℝ) / (r : ℝ)) else 0))
      = ∑ a ∈ Finset.Icc 1 r, ∑ e ∈ r.divisors,
          (if e ∣ a then (moebius e : ℂ) else 0) *
            eExp ((a : ℝ) * (t : ℝ) / (r : ℝ)) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, ← ssr4_coprime_indicator hr0]
    by_cases h : Nat.Coprime a r <;> simp [h]
  rw [h1, Finset.sum_comm]
  -- inner sum over a for fixed e ∣ r
  have h2 : ∀ e ∈ r.divisors,
      (∑ a ∈ Finset.Icc 1 r, (if e ∣ a then (moebius e : ℂ) else 0) *
          eExp ((a : ℝ) * (t : ℝ) / (r : ℝ)))
        = (moebius e : ℂ) * (if (((r / e : ℕ) : ℤ) ∣ t) then ((r / e : ℕ) : ℂ) else 0) := by
    intro e he
    have hedvd : e ∣ r := Nat.dvd_of_mem_divisors he
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    have hmpos : 0 < r / e := Nat.div_pos (Nat.le_of_dvd hr hedvd) hepos
    have hfactor : ∀ a : ℕ, (if e ∣ a then (moebius e : ℂ) else 0) *
          eExp ((a : ℝ) * (t : ℝ) / (r : ℝ))
        = (moebius e : ℂ) * (if e ∣ a then
            eExp ((a : ℝ) * (t : ℝ) / (r : ℝ)) else 0) := by
      intro a
      by_cases h : e ∣ a <;> simp [h]
    rw [Finset.sum_congr rfl (fun a _ => hfactor a), ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    -- reindex a = e * b
    have himage : (Finset.Icc 1 r).filter (fun a => e ∣ a)
        = (Finset.Icc 1 (r / e)).image (fun b => e * b) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha1, har⟩, hea⟩
        refine ⟨a / e, ⟨?_, Nat.div_le_div_right har⟩, Nat.mul_div_cancel' hea⟩
        exact Nat.one_le_div_iff hepos |>.mpr (Nat.le_of_dvd (by omega) hea)
      · rintro ⟨b, ⟨hb1, hbr⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hepos hb1, ?_⟩, dvd_mul_right e b⟩
        calc e * b ≤ e * (r / e) := Nat.mul_le_mul_left e hbr
          _ ≤ r := Nat.mul_div_le r e
    rw [himage, Finset.sum_image (fun x _ y _ hxy =>
      Nat.mul_left_cancel hepos hxy)]
    have hterm : ∀ b ∈ Finset.Icc 1 (r / e),
        eExp (((e * b : ℕ) : ℝ) * (t : ℝ) / (r : ℝ))
          = eExp ((b : ℝ) * (t : ℝ) / ((r / e : ℕ) : ℝ)) := by
      intro b _
      congr 1
      have hre : (r : ℝ) = (e : ℝ) * ((r / e : ℕ) : ℝ) := by
        rw [Nat.cast_div hedvd (by exact_mod_cast hepos.ne')]
        field_simp
      rw [hre]
      push_cast
      field_simp
    rw [Finset.sum_congr rfl hterm]
    exact ssr4_geom_eExp hmpos t
  rw [Finset.sum_congr rfl h2]
  -- reindex s = r / e over the divisors of r
  have hreindex : (∑ e ∈ r.divisors,
        (moebius e : ℂ) * (if (((r / e : ℕ) : ℤ) ∣ t) then ((r / e : ℕ) : ℂ) else 0))
      = ∑ s ∈ r.divisors,
          (moebius (r / s) : ℂ) * (if ((s : ℤ) ∣ t) then (s : ℂ) else 0) := by
    apply Finset.sum_bij (fun e _ => r / e)
    · intro e he
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hr0⟩
    · intro e₁ he₁ e₂ he₂ h
      have hd₁ : e₁ ∣ r := Nat.dvd_of_mem_divisors he₁
      have hd₂ : e₂ ∣ r := Nat.dvd_of_mem_divisors he₂
      have h1 : r / (r / e₁) = e₁ :=
        Nat.div_div_self hd₁ hr0
      have h2 : r / (r / e₂) = e₂ :=
        Nat.div_div_self hd₂ hr0
      rw [← h1, ← h2, h]
    · intro s hs
      refine ⟨r / s, Nat.mem_divisors.mpr
        ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hs), hr0⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hs) hr0
    · intro e he
      have hd : e ∣ r := Nat.dvd_of_mem_divisors he
      rw [Nat.div_div_self hd hr0]
  rw [hreindex, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : ((s : ℤ) ∣ t)
  · rw [if_pos hs, if_pos hs]
  · rw [if_neg hs, if_neg hs, mul_zero]

private theorem ssr4_coprime_prod_primes {a : ℕ} (ha : a.Prime)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (haS : a ∉ S) :
    Nat.Coprime a (∏ p ∈ S, p) := by
  rw [Nat.Prime.coprime_iff_not_dvd ha]
  intro hdvd
  rw [ha.prime.dvd_finsetProd_iff] at hdvd
  obtain ⟨p, hpS, hap⟩ := hdvd
  have : a = p := (Nat.prime_dvd_prime_iff_eq ha (hS p hpS)).mp hap
  exact haS (this ▸ hpS)

private theorem ssr4_moebius_prod_primes {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    moebius (∏ p ∈ S, p) = (-1) ^ S.card := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius
      (ssr4_coprime_prod_primes (hS a (Finset.mem_insert_self a S)) hS' ha),
      ArithmeticFunction.moebius_apply_prime (hS a (Finset.mem_insert_self a S)),
      ih hS', pow_succ]
    ring

private theorem ssr4_totient_prod_primes {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    ((Nat.totient (∏ p ∈ S, p) : ℕ) : ℂ) = ∏ p ∈ S, ((p : ℂ) - 1) := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Nat.totient_mul
      (ssr4_coprime_prod_primes (hS a (Finset.mem_insert_self a S)) hS' ha),
      Nat.totient_prime (hS a (Finset.mem_insert_self a S))]
    push_cast [Nat.cast_sub (hS a (Finset.mem_insert_self a S)).one_le]
    rw [ih hS']

/-- Evaluation of the Ramanujan sum for squarefree `r`. -/
private theorem ssr4_ram_eval {r : ℕ} (hr : 0 < r) (hsf : Squarefree r) (t : ℤ) :
    ssr4_ram r t = (moebius (r / Nat.gcd r t.natAbs) : ℂ) *
      (Nat.totient (Nat.gcd r t.natAbs) : ℂ) := by
  set g := Nat.gcd r t.natAbs with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hr
  have hgdvd : g ∣ r := Nat.gcd_dvd_left r t.natAbs
  rw [ssr4_ram_eq hr]
  have hfilter : r.divisors.filter (fun s : ℕ => ((s : ℤ) ∣ t)) = g.divisors := by
    ext s
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hsr, -⟩, hst⟩
      refine ⟨Nat.dvd_gcd hsr ?_, hgpos.ne'⟩
      exact Int.natCast_dvd.mp hst
    · rintro ⟨hsg, -⟩
      refine ⟨⟨hsg.trans hgdvd, hr.ne'⟩, ?_⟩
      exact Int.natCast_dvd.mpr (hsg.trans (Nat.gcd_dvd_right r t.natAbs))
  rw [hfilter]
  -- Integer identity, then cast.
  have hint : (∑ s ∈ g.divisors, moebius (r / s) * (s : ℤ))
      = moebius (r / g) * (Nat.totient g : ℤ) := by
    have hcop : Nat.Coprime g (r / g) :=
      coprime_div_of_squarefree hsf hgdvd (dvd_refl r)
    have hterm : ∀ s ∈ g.divisors,
        moebius (r / s) * (s : ℤ)
          = moebius (r / g) * (moebius (g / s) * (s : ℤ)) := by
      intro s hs
      have hsdvd : s ∣ g := Nat.dvd_of_mem_divisors hs
      have hdiv : r / s = (r / g) * (g / s) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hgdvd]
        rw [mul_comm g (r / g), Nat.mul_div_assoc _ hsdvd]
      have hcop' : Nat.Coprime (r / g) (g / s) :=
        hcop.symm.coprime_dvd_right (Nat.div_dvd_of_dvd hsdvd)
      rw [hdiv, ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
        ArithmeticFunction.isMultiplicative_moebius hcop']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    -- ∑ s ∣ g, μ(g/s) * s = φ(g), by Möbius inversion of ∑_{d∣g} φ(d) = g.
    have hφ : (Nat.totient g : ℤ)
        = ∑ d ∈ g.divisors, moebius d * ((g / d : ℕ) : ℤ) := by
      have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
        (f := fun n => (Nat.totient n : ℤ)) (g := fun n => (n : ℤ))).mp ?_ g hgpos
      · have h2 : (∑ d ∈ g.divisors, moebius d * ((g / d : ℕ) : ℤ))
            = (Nat.totient g : ℤ) := by
          rw [← Nat.sum_divisorsAntidiagonal (f := fun a b => (moebius a : ℤ) * (b : ℤ))]
          exact h
        exact h2.symm
      · intro n _
        exact_mod_cast Nat.sum_totient n
    rw [hφ]
    apply Finset.sum_bij (fun s _ => g / s)
    · intro s hs
      exact Nat.mem_divisors.mpr
        ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hs), hgpos.ne'⟩
    · intro s₁ hs₁ s₂ hs₂ h
      have h1 : g / (g / s₁) = s₁ :=
        Nat.div_div_self (Nat.dvd_of_mem_divisors hs₁) hgpos.ne'
      have h2 : g / (g / s₂) = s₂ :=
        Nat.div_div_self (Nat.dvd_of_mem_divisors hs₂) hgpos.ne'
      rw [← h1, ← h2, h]
    · intro d hd
      refine ⟨g / d, Nat.mem_divisors.mpr
        ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hgpos.ne'⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hgpos.ne'
    · intro s hs
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hs) hgpos.ne']
  have hcast := congrArg (fun z : ℤ => (z : ℂ)) hint
  push_cast at hcast
  exact hcast

private theorem ssr4_prod_sub_one_ne_zero {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) : (∏ p ∈ S, ((p : ℂ) - 1)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp h
  have h1 : (p : ℂ) = 1 := by linear_combination h
  have h2 : (p : ℝ) = 1 := by exact_mod_cast congrArg Complex.re h1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
  linarith

/-- The local factorisation of `μ(r)/φ(r) * c_r(t)` over primes dividing `r`. -/
private theorem ssr4_T_prod {q r : ℕ} (hsf : Squarefree q) (hr : r ∣ q) (t : ℤ) :
    ((moebius r : ℂ) / (Nat.totient r : ℂ)) * ssr4_ram r t
      = ∏ p ∈ r.primeFactors,
          (if ((p : ℤ) ∣ t) then (-1 : ℂ) else ((p : ℂ) - 1)⁻¹) := by
  have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hr (Nat.pos_of_ne_zero hsf.ne_zero)
  have hrsf : Squarefree r := hsf.squarefree_of_dvd hr
  set A := r.primeFactors.filter (fun p : ℕ => ((p : ℤ) ∣ t)) with hA
  set B := r.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ t)) with hB
  set g := Nat.gcd r t.natAbs with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hrpos
  have hAprime : ∀ p ∈ A, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hBprime : ∀ p ∈ B, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hpfprime : ∀ p ∈ r.primeFactors, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  -- g = ∏ p ∈ A, p
  have hg_eq : g = ∏ p ∈ A, p := by
    have hpf : g.primeFactors = A := by
      ext p
      simp only [hA, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpg, -⟩
        refine ⟨⟨hp, (hpg.trans (Nat.gcd_dvd_left r t.natAbs)), hrpos.ne'⟩, ?_⟩
        exact Int.natCast_dvd.mpr (hpg.trans (Nat.gcd_dvd_right r t.natAbs))
      · rintro ⟨⟨hp, hpr, -⟩, hpt⟩
        exact ⟨hp, Nat.dvd_gcd hpr (Int.natCast_dvd.mp hpt), hgpos.ne'⟩
    have hgsf : Squarefree g := hrsf.squarefree_of_dvd (Nat.gcd_dvd_left r t.natAbs)
    rw [← Nat.prod_primeFactors_of_squarefree hgsf, hpf]
  -- r / g = ∏ p ∈ B, p
  have hrg_eq : r / g = ∏ p ∈ B, p := by
    have hr_eq : r = (∏ p ∈ A, p) * (∏ p ∈ B, p) := by
      rw [hA, hB, Finset.prod_filter_mul_prod_filter_not r.primeFactors
        (fun p : ℕ => ((p : ℤ) ∣ t))]
      exact (Nat.prod_primeFactors_of_squarefree hrsf).symm
    rw [hr_eq, hg_eq, Nat.mul_div_cancel_left _ (Finset.prod_pos
      (fun p hp => (hAprime p hp).pos))]
  -- Evaluate all pieces.
  rw [ssr4_ram_eval hrpos hrsf t, ← hg, hrg_eq, hg_eq]
  have hμr : moebius r = (-1) ^ r.primeFactors.card := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hrsf]
    exact ssr4_moebius_prod_primes hpfprime
  have hφr : ((Nat.totient r : ℕ) : ℂ) = ∏ p ∈ r.primeFactors, ((p : ℂ) - 1) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hrsf]
    exact ssr4_totient_prod_primes hpfprime
  rw [hμr, hφr, ssr4_moebius_prod_primes hBprime, ssr4_totient_prod_primes hAprime]
  -- Split products over A and B.
  have hsplit_prod : ∀ f : ℕ → ℂ,
      (∏ p ∈ r.primeFactors, f p) = (∏ p ∈ A, f p) * (∏ p ∈ B, f p) := by
    intro f
    rw [hA, hB]
    exact (Finset.prod_filter_mul_prod_filter_not r.primeFactors
      (fun p : ℕ => ((p : ℤ) ∣ t)) f).symm
  rw [hsplit_prod (fun p => ((p : ℂ) - 1)),
    hsplit_prod (fun p => if ((p : ℤ) ∣ t) then (-1 : ℂ) else ((p : ℂ) - 1)⁻¹)]
  have hAprod : (∏ p ∈ A, (if ((p : ℤ) ∣ t) then (-1 : ℂ) else ((p : ℂ) - 1)⁻¹))
      = (-1) ^ A.card := by
    rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℂ))
      (fun p hp => if_pos (Finset.mem_filter.mp hp).2), Finset.prod_const]
  have hBprod : (∏ p ∈ B, (if ((p : ℤ) ∣ t) then (-1 : ℂ) else ((p : ℂ) - 1)⁻¹))
      = (∏ p ∈ B, ((p : ℂ) - 1))⁻¹ := by
    have h1 : (∏ p ∈ B, (if ((p : ℤ) ∣ t) then (-1 : ℂ) else ((p : ℂ) - 1)⁻¹))
        = ∏ p ∈ B, ((p : ℂ) - 1)⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hB] at hp
      exact if_neg (Finset.mem_filter.mp hp).2
    rw [h1, Finset.prod_inv_distrib]
  rw [hAprod, hBprod]
  have hcard : r.primeFactors.card = A.card + B.card := by
    rw [hA, hB]
    exact (Finset.card_filter_add_card_filter_not (s := r.primeFactors)
      (p := fun p : ℕ => ((p : ℤ) ∣ t))).symm
  rw [hcard]
  have hAne : (∏ p ∈ A, ((p : ℂ) - 1)) ≠ 0 := ssr4_prod_sub_one_ne_zero hAprime
  have hBne : (∏ p ∈ B, ((p : ℂ) - 1)) ≠ 0 := ssr4_prod_sub_one_ne_zero hBprime
  field_simp
  push_cast
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- Fourier expansion of `Y_d(n)`. -/
private theorem ssr4_Y_fourier {q : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (d : ℤ) (n : ZMod q) :
    (Y_rv q d n : ℂ) = ∑ r ∈ q.divisors.erase 1,
      ((moebius r : ℂ) / (Nat.totient r : ℂ)) * ssr4_ram r ((n.val : ℤ) + d) := by
  set t : ℤ := (n.val : ℤ) + d with ht
  have hsum_all : (∑ r ∈ q.divisors,
        ((moebius r : ℂ) / (Nat.totient r : ℂ)) * ssr4_ram r t)
      = if Int.gcd t q = 1 then (P q : ℂ) else 0 := by
    rw [divisors_eq_image hsf, Finset.sum_image prod_subset_injOn]
    have hterm : ∀ S ∈ q.primeFactors.powerset,
        ((moebius (∏ p ∈ S, p) : ℂ) / (Nat.totient (∏ p ∈ S, p) : ℂ)) *
            ssr4_ram (∏ p ∈ S, p) t
          = ∏ p ∈ S, (if ((p : ℤ) ∣ t) then (-1 : ℂ) else ((p : ℂ) - 1)⁻¹) := by
      intro S hS
      have hSsub : S ⊆ q.primeFactors := Finset.mem_powerset.mp hS
      rw [ssr4_T_prod hsf (prod_subset_dvd hSsub) t,
        primeFactors_prod_subset hSsub]
    rw [Finset.sum_congr rfl hterm, ← Finset.prod_one_add]
    by_cases hex : ∃ p ∈ q.primeFactors, ((p : ℤ) ∣ t)
    · obtain ⟨p, hp, hpt⟩ := hex
      rw [Finset.prod_eq_zero hp]
      · rw [if_neg]
        intro hgcd
        exact (ssr4_gcd_eq_one_iff hsf.ne_zero t).mp hgcd p hp hpt
      · rw [if_pos hpt]
        norm_num
    · rw [if_pos]
      · have hfactor : ∀ p ∈ q.primeFactors,
            (1 + (if ((p : ℤ) ∣ t) then (-1 : ℂ) else ((p : ℂ) - 1)⁻¹))
              = (p : ℂ) / ((p : ℂ) - 1) := by
          intro p hp
          have hpt : ¬ ((p : ℤ) ∣ t) := fun h => hex ⟨p, hp, h⟩
          rw [if_neg hpt]
          have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
          have hp1 : ((p : ℂ) - 1) ≠ 0 := by
            intro h
            have h1 : (p : ℂ) = 1 := by linear_combination h
            have h2 : (p : ℝ) = 1 := by exact_mod_cast congrArg Complex.re h1
            norm_num at h2
            omega
          field_simp
          ring
        rw [Finset.prod_congr rfl hfactor, P_eq_prod hsf]
        push_cast
        rw [Finset.prod_div_distrib]
      · apply (ssr4_gcd_eq_one_iff hsf.ne_zero t).mpr
        intro p hp hpt
        exact hex ⟨p, hp, hpt⟩
  have hT1 : ((moebius 1 : ℂ) / (Nat.totient 1 : ℂ)) * ssr4_ram 1 t = 1 := by
    simp [ssr4_ram, ssr4_eExp_int]
  have h1mem : 1 ∈ q.divisors := Nat.one_mem_divisors.mpr hsf.ne_zero
  have herase : (∑ r ∈ q.divisors.erase 1,
        ((moebius r : ℂ) / (Nat.totient r : ℂ)) * ssr4_ram r t)
      = (if Int.gcd t q = 1 then (P q : ℂ) else 0) - 1 := by
    rw [← hsum_all, ← Finset.sum_erase_add _ _ h1mem, hT1]
    ring
  rw [herase]
  unfold Y_rv
  rw [← ht]
  by_cases hgcd : Int.gcd t q = 1
  · rw [if_pos hgcd, if_pos hgcd]
    push_cast
    ring
  · rw [if_neg hgcd, if_neg hgcd]
    push_cast
    ring

/-- The sum of an additive character over `ZMod q` is `q` if the
rational frequency is an integer, and `0` otherwise. -/
private theorem ssr4_sum_eExp_val {q k : ℕ} [NeZero q]
    (qvec : Fin k → ℕ) (hqvec : ∀ i, qvec i ∣ q) (avec : Fin k → ℕ) :
    (∑ n : ZMod q, eExp ((n.val : ℝ) * (∑ i, (avec i : ℝ) / (qvec i : ℝ))))
      = if (∑ i, (avec i : ℚ) / (qvec i : ℚ)).den = 1 then (q : ℂ) else 0 := by
  set αq : ℚ := ∑ i, (avec i : ℚ) / (qvec i : ℚ) with hαq
  set αr : ℝ := ∑ i, (avec i : ℝ) / (qvec i : ℝ) with hαr
  have hα : αr = (αq : ℝ) := by
    rw [hαr, hαq]
    push_cast
    rfl
  set ζ : ℂ := eExp αr with hζ
  have hsum_range : (∑ n : ZMod q, eExp ((n.val : ℝ) * αr))
      = ∑ m ∈ Finset.range q, ζ ^ m := by
    apply Finset.sum_bij (fun n _ => n.val)
    · intro n _
      exact Finset.mem_range.mpr (ZMod.val_lt n)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro m hm
      refine ⟨(m : ZMod q), Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)
    · intro n _
      exact ssr4_eExp_nat_mul n.val αr
  rw [hsum_range]
  by_cases hden : αq.den = 1
  · rw [if_pos hden]
    have hζ1 : ζ = 1 := by
      have hαint : αr = (αq.num : ℝ) := by
        rw [hα, ← Rat.intCast_num_of_den_eq_one hden]
        push_cast
        rfl
      rw [hζ, hαint, ssr4_eExp_int]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
      (fun m _ => by rw [hζ1, one_pow]), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  · rw [if_neg hden]
    have hζ1 : ζ ≠ 1 := by
      intro hζeq
      obtain ⟨c, hc⟩ := (ssr4_eExp_eq_one_iff αr).mp hζeq
      apply hden
      have hαqc : αq = (c : ℚ) := by
        have hcast : (αq : ℝ) = ((c : ℚ) : ℝ) := by
          rw [← hα, hc]
          push_cast
          rfl
        exact_mod_cast hcast
      rw [hαqc]
      exact Rat.den_intCast c
    have hζq : ζ ^ q = 1 := by
      rw [hζ, ← ssr4_eExp_nat_mul]
      have hN : (q : ℝ) * αr
          = ((∑ i, avec i * (q / qvec i) : ℕ) : ℝ) := by
        have hqα : (q : ℚ) * αq
            = ((∑ i, avec i * (q / qvec i) : ℕ) : ℚ) := by
          rw [hαq, Finset.mul_sum]
          push_cast
          apply Finset.sum_congr rfl
          intro i _
          obtain ⟨c, hc⟩ := hqvec i
          have hqi : 0 < qvec i := by
            rcases Nat.eq_zero_or_pos (qvec i) with h | h
            · rw [h, zero_mul] at hc
              exact absurd hc (NeZero.ne q)
            · exact h
          rw [hc, Nat.mul_div_cancel_left c hqi]
          push_cast
          field_simp
        have hcast := congrArg (fun x : ℚ => (x : ℝ)) hqα
        push_cast at hcast
        rw [← hα] at hcast
        push_cast
        exact hcast
      rw [hN]
      exact ssr4_eExp_int _
    have hgeom := geom_sum_mul ζ q
    rw [hζq] at hgeom
    simp only [sub_self] at hgeom
    rcases mul_eq_zero.mp hgeom with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hζ1

/-- Second part of `lem_Y`: Fourier expansion of `Sg0_tuple_q`. -/
private theorem ssr4_sg0_fourier {q k : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (d : Fin k → ℤ) :
    (Sg0_tuple_q d q : ℂ) =
      ∑ qvec ∈ Fintype.piFinset (fun _ : Fin k => q.divisors.erase 1),
        (∏ i : Fin k, ((moebius (qvec i) : ℂ) / (Nat.totient (qvec i) : ℂ))) *
        ∑ avec ∈ (Fintype.piFinset (fun i : Fin k =>
            (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
            (fun a => (∑ i : Fin k, (a i : ℚ) / (qvec i : ℚ)).den = 1),
          eExp (∑ i : Fin k, ((avec i : ℝ) * (d i : ℝ)) / (qvec i : ℝ)) := by
  have hE : (Sg0_tuple_q d q : ℂ)
      = (1 / (q : ℂ)) * ∑ n : ZMod q, ∏ i, (Y_rv q (d i) n : ℂ) := by
    rw [← ssr4_expect_prod_Y hq1 hsf d]
    unfold E_unif
    push_cast
    rfl
  rw [hE]
  have hterm_n : ∀ n : ZMod q,
      (∏ i, (Y_rv q (d i) n : ℂ))
        = ∑ qvec ∈ Fintype.piFinset (fun _ : Fin k => q.divisors.erase 1),
            (∏ i, ((moebius (qvec i) : ℂ) / (Nat.totient (qvec i) : ℂ))) *
            ∑ avec ∈ Fintype.piFinset (fun i : Fin k =>
                (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i))),
              eExp ((n.val : ℝ) * (∑ i, (avec i : ℝ) / (qvec i : ℝ))
                + ∑ i, ((avec i : ℝ) * (d i : ℝ)) / (qvec i : ℝ)) := by
    intro n
    rw [Finset.prod_congr rfl (g := fun i =>
      ∑ r ∈ q.divisors.erase 1,
        ((moebius r : ℂ) / (Nat.totient r : ℂ)) * ssr4_ram r ((n.val : ℤ) + d i))
      (fun i _ => ssr4_Y_fourier hq1 hsf (d i) n),
      Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro qvec _
    rw [Finset.prod_mul_distrib]
    congr 1
    have hram : ∀ i : Fin k, ssr4_ram (qvec i) ((n.val : ℤ) + d i)
        = ∑ a ∈ (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)),
            eExp ((a : ℝ) * ((n.val : ℝ) + (d i : ℝ)) / (qvec i : ℝ)) := by
      intro i
      unfold ssr4_ram
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      push_cast
      ring
    rw [Finset.prod_congr rfl (fun i _ => hram i), Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro avec _
    rw [← ssr4_eExp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Finset.sum_congr rfl (fun n _ => hterm_n n), Finset.mul_sum,
    Finset.sum_congr rfl (g := fun n : ZMod q =>
      ∑ qvec ∈ Fintype.piFinset (fun _ : Fin k => q.divisors.erase 1),
        (1 / (q : ℂ)) * ((∏ i, ((moebius (qvec i) : ℂ) /
            (Nat.totient (qvec i) : ℂ))) *
          ∑ avec ∈ Fintype.piFinset (fun i : Fin k =>
              (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i))),
            eExp ((n.val : ℝ) * (∑ i, (avec i : ℝ) / (qvec i : ℝ))
              + ∑ i, ((avec i : ℝ) * (d i : ℝ)) / (qvec i : ℝ))))
      (fun n _ => Finset.mul_sum ..),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro qvec hqvec
  have hqvec_dvd : ∀ i, qvec i ∣ q := by
    intro i
    have hi : qvec i ∈ q.divisors.erase 1 :=
      Fintype.mem_piFinset.mp hqvec i
    exact Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hi).2
  have hfactor : ∀ n : ZMod q,
      (1 / (q : ℂ)) * ((∏ i, ((moebius (qvec i) : ℂ) /
            (Nat.totient (qvec i) : ℂ))) *
          ∑ avec ∈ Fintype.piFinset (fun i : Fin k =>
              (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i))),
            eExp ((n.val : ℝ) * (∑ i, (avec i : ℝ) / (qvec i : ℝ))
              + ∑ i, ((avec i : ℝ) * (d i : ℝ)) / (qvec i : ℝ)))
        = (∏ i, ((moebius (qvec i) : ℂ) / (Nat.totient (qvec i) : ℂ))) *
            ((1 / (q : ℂ)) *
              ∑ avec ∈ Fintype.piFinset (fun i : Fin k =>
                  (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i))),
                eExp ((n.val : ℝ) * (∑ i, (avec i : ℝ) / (qvec i : ℝ))
                  + ∑ i, ((avec i : ℝ) * (d i : ℝ)) / (qvec i : ℝ))) := by
    intro n
    ring
  rw [Finset.sum_congr rfl (fun n _ => hfactor n), ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl (g := fun n : ZMod q =>
      ∑ avec ∈ Fintype.piFinset (fun i : Fin k =>
          (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i))),
        (1 / (q : ℂ)) * eExp ((n.val : ℝ) * (∑ i, (avec i : ℝ) / (qvec i : ℝ))
          + ∑ i, ((avec i : ℝ) * (d i : ℝ)) / (qvec i : ℝ)))
      (fun n _ => Finset.mul_sum ..),
    Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro avec _
  have hsplit : ∀ n : ZMod q,
      (1 / (q : ℂ)) * eExp ((n.val : ℝ) * (∑ i, (avec i : ℝ) / (qvec i : ℝ))
          + ∑ i, ((avec i : ℝ) * (d i : ℝ)) / (qvec i : ℝ))
        = ((1 / (q : ℂ)) * eExp (∑ i, ((avec i : ℝ) * (d i : ℝ)) / (qvec i : ℝ))) *
            eExp ((n.val : ℝ) * (∑ i, (avec i : ℝ) / (qvec i : ℝ))) := by
    intro n
    rw [ssr4_eExp_add]
    ring
  rw [Finset.sum_congr rfl (fun n _ => hsplit n), ← Finset.mul_sum,
    ssr4_sum_eExp_val qvec hqvec_dvd avec]
  by_cases hden : (∑ i, (avec i : ℚ) / (qvec i : ℚ)).den = 1
  · rw [if_pos hden, if_pos hden]
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    rw [one_div, mul_comm ((q : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hq0, mul_one]
  · rw [if_neg hden, if_neg hden, mul_zero]

private theorem ssr4_E_unif_sum {q : ℕ} [NeZero q] {ι : Type*}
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

private theorem ssr4_E_W_pow {q k h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) :
    E_unif q (fun n => (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d n) ^ k)
      = ∑ dvec ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ)),
          Sg0_tuple_q dvec q := by
  have hpoint : ∀ n : ZMod q,
      (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d n) ^ k
        = ∑ dvec ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ)),
            ∏ i, Y_rv q (dvec i) n :=
    fun n => Finset.sum_pow' _ _ _
  rw [show (fun n => (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d n) ^ k)
      = fun n => ∑ dvec ∈ Fintype.piFinset
          (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ)),
          ∏ i, Y_rv q (dvec i) n from funext hpoint,
    ssr4_E_unif_sum]
  apply Finset.sum_congr rfl
  intro dvec _
  exact ssr4_expect_prod_Y hq1 hsf dvec

private theorem ssr4_VC_eq {q k h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) :
    V_moment_C k q h
      = ∑ dvec ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ)),
          (Sg0_tuple_q dvec q : ℂ) := by
  have hEprod : ∀ (qvec avec : Fin k → ℕ),
      (∏ i, E_sum h ((avec i : ℝ) / (qvec i : ℝ)))
        = ∑ dvec ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ)),
            eExp (∑ i, ((avec i : ℝ) * (dvec i : ℝ)) / (qvec i : ℝ)) := by
    intro qvec avec
    have h1 : (∏ i, E_sum h ((avec i : ℝ) / (qvec i : ℝ)))
        = ∑ mvec ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 h),
            eExp (∑ i, ((avec i : ℝ) * (mvec i : ℝ)) / (qvec i : ℝ)) := by
      unfold E_sum
      rw [Finset.prod_univ_sum]
      apply Finset.sum_congr rfl
      intro mvec _
      rw [← ssr4_eExp_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1]
    apply Finset.sum_bij (fun mvec _ i => (mvec i : ℤ))
    · intro mvec hmvec
      rw [Fintype.mem_piFinset]
      intro i
      have hi := Fintype.mem_piFinset.mp hmvec i
      rw [Finset.mem_Icc] at hi ⊢
      exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
    · intro a _ b _ hab
      funext i
      have := congrFun hab i
      exact_mod_cast this
    · intro dvec hdvec
      refine ⟨fun i => (dvec i).toNat, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        have hi := Fintype.mem_piFinset.mp hdvec i
        rw [Finset.mem_Icc] at hi ⊢
        constructor
        · omega
        · omega
      · funext i
        have hi := Fintype.mem_piFinset.mp hdvec i
        rw [Finset.mem_Icc] at hi
        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ dvec i)]
    · intro mvec _
      congr 1
  unfold V_moment_C
  have step1 : (∑ qvec ∈ Fintype.piFinset (fun _ : Fin k => q.divisors.erase 1),
        (∏ i : Fin k, ((moebius (qvec i) : ℂ) / (Nat.totient (qvec i) : ℂ))) *
        ∑ avec ∈ (Fintype.piFinset (fun i : Fin k =>
            (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
            (fun a => (∑ i : Fin k, (a i : ℚ) / (qvec i : ℚ)).den = 1),
          ∏ i : Fin k, E_sum h ((avec i : ℝ) / (qvec i : ℝ)))
      = ∑ qvec ∈ Fintype.piFinset (fun _ : Fin k => q.divisors.erase 1),
          ∑ avec ∈ (Fintype.piFinset (fun i : Fin k =>
              (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
              (fun a => (∑ i : Fin k, (a i : ℚ) / (qvec i : ℚ)).den = 1),
            ∑ dvec ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ)),
              (∏ i : Fin k, ((moebius (qvec i) : ℂ) /
                  (Nat.totient (qvec i) : ℂ))) *
                eExp (∑ i, ((avec i : ℝ) * (dvec i : ℝ)) / (qvec i : ℝ)) := by
    apply Finset.sum_congr rfl
    intro qvec _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro avec _
    rw [hEprod, Finset.mul_sum]
  rw [step1,
    Finset.sum_congr rfl (g := fun qvec : Fin k → ℕ =>
      ∑ dvec ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ)),
        ∑ avec ∈ (Fintype.piFinset (fun i : Fin k =>
            (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
            (fun a => (∑ i : Fin k, (a i : ℚ) / (qvec i : ℚ)).den = 1),
          (∏ i : Fin k, ((moebius (qvec i) : ℂ) / (Nat.totient (qvec i) : ℂ))) *
            eExp (∑ i, ((avec i : ℝ) * (dvec i : ℝ)) / (qvec i : ℝ)))
      (fun qvec _ => Finset.sum_comm),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro dvec _
  rw [ssr4_sg0_fourier hq1 hsf dvec]
  apply Finset.sum_congr rfl
  intro qvec _
  rw [Finset.mul_sum]

private theorem ssr4_V_eq_E {q k h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) :
    V_moment k q h
      = E_unif q (fun n => (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d n) ^ k) := by
  unfold V_moment
  rw [ssr4_VC_eq hq1 hsf, ← Complex.ofReal_sum, Complex.ofReal_re,
    ← ssr4_E_W_pow hq1 hsf]

private theorem ssr4_coprime_shift {q n : ℕ} {d : ℤ} (hd : 1 ≤ d) :
    Int.gcd (((n : ZMod q).val : ℤ) + d) q = 1
      ↔ Nat.Coprime (d.toNat + n) q := by
  have hval : ((n : ZMod q).val : ℤ) = (n % q : ℕ) := by
    rw [ZMod.val_natCast]
  have ht : ((n : ZMod q).val : ℤ) + d = ((n % q + d.toNat : ℕ) : ℤ) := by
    rw [hval]
    push_cast [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ d)]
    ring
  rw [ht]
  unfold Int.gcd
  simp only [Int.natAbs_natCast]
  constructor
  · intro h
    have h2 : Nat.Coprime (d.toNat + n % q) q := by
      rw [Nat.Coprime, add_comm]
      exact h
    have hn : d.toNat + n = (d.toNat + n % q) + (n / q) * q := by
      conv_lhs => rw [← Nat.div_add_mod n q]
      ring
    rw [hn]
    exact (Nat.coprime_add_mul_right_left _ _ _).mpr h2
  · intro h
    have hn : d.toNat + n = (d.toNat + n % q) + (n / q) * q := by
      conv_lhs => rw [← Nat.div_add_mod n q]
      ring
    rw [hn] at h
    have h2 := (Nat.coprime_add_mul_right_left _ _ _).mp h
    rw [Nat.Coprime, add_comm] at h2
    exact h2

private theorem ssr4_W_eq {q h n : ℕ} :
    (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d (n : ZMod q))
      = P q * (reducedResiduesCount q h n : ℝ) - (h : ℝ) := by
  have hsum : (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d (n : ZMod q))
      = P q * (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ),
          (if Int.gcd (((n : ZMod q).val : ℤ) + d) q = 1 then (1 : ℝ) else 0))
        - (h : ℝ) := by
    rw [Finset.mul_sum]
    have hcard : (Finset.Icc (1 : ℤ) (h : ℤ)).card = h := by
      rw [Int.card_Icc]
      simp
    have hconst : (h : ℝ) = ∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), (1 : ℝ) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    rw [hconst, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    unfold Y_rv
    ring
  rw [hsum]
  congr 1
  congr 1
  have hfilter : (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ),
        (if Int.gcd (((n : ZMod q).val : ℤ) + d) q = 1 then (1 : ℝ) else 0))
      = (((Finset.Icc (1 : ℤ) (h : ℤ)).filter
          (fun d => Int.gcd (((n : ZMod q).val : ℤ) + d) q = 1)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hfilter, reducedResiduesCount]
  congr 1
  apply Finset.card_bij (fun d _ => d.toNat)
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact (ssr4_coprime_shift hd.1.1).mp hd.2
  · intro a ha b hb hab
    rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
    have ha' : a = (a.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hb' : b = (b.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [ha', hb', hab]
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    refine ⟨(m : ℤ), ?_, by simp⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by exact_mod_cast hm.1.1, by exact_mod_cast hm.1.2⟩, ?_⟩
    have h1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm.1.1
    have h2 := (ssr4_coprime_shift (q := q) (n := n) (d := (m : ℤ)) h1).mpr
    apply h2
    simpa using hm.2

private theorem ssr4_sum_Icc_cast {q : ℕ} [NeZero q] (f : ZMod q → ℝ) :
    (∑ n ∈ Finset.Icc 1 q, f (n : ZMod q)) = ∑ x : ZMod q, f x := by
  apply Finset.sum_bij (s := Finset.Icc 1 q) (t := Finset.univ)
    (f := fun n => f (n : ZMod q)) (g := f) (fun n _ => (n : ZMod q))
  · intro n _
    exact Finset.mem_univ _
  · intro a ha b hb hab
    rw [Finset.mem_Icc] at ha hb
    rw [ZMod.natCast_eq_natCast_iff] at hab
    unfold Nat.ModEq at hab
    by_cases haq : a = q
    · rw [haq, Nat.mod_self] at hab
      have hqdvd : q ∣ b := Nat.dvd_of_mod_eq_zero hab.symm
      have := Nat.le_of_dvd (by omega) hqdvd
      omega
    · by_cases hbq : b = q
      · rw [hbq, Nat.mod_self, Nat.mod_eq_of_lt (by omega : a < q)] at hab
        omega
      · rw [Nat.mod_eq_of_lt (by omega : a < q),
          Nat.mod_eq_of_lt (by omega : b < q)] at hab
        exact hab
  · intro x _
    by_cases hx : x.val = 0
    · refine ⟨q, Finset.mem_Icc.mpr ⟨NeZero.pos q, le_refl q⟩, ?_⟩
      have hx0 : x = 0 := by
        rw [← ZMod.natCast_zmod_val x, hx]
        simp
      rw [hx0]
      simp
    · refine ⟨x.val, Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hx, ZMod.val_lt x |>.le⟩, ?_⟩
      exact ZMod.natCast_zmod_val x
  · intro n _
    rfl

private theorem ssr4_m_moment {q k h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) :
    m_moment k q h
      = (q : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) ^ k * V_moment k q h := by
  have hφpos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hφ0 : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast hφpos.ne'
  have hterm : ∀ n : ℕ,
      ((reducedResiduesCount q h n : ℝ)
          - (Nat.totient q : ℝ) / (q : ℝ) * (h : ℝ)) ^ k
        = ((Nat.totient q : ℝ) / (q : ℝ)) ^ k *
            (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d (n : ZMod q)) ^ k := by
    intro n
    rw [ssr4_W_eq, ← mul_pow]
    congr 1
    unfold P
    field_simp
  unfold m_moment
  rw [Finset.sum_congr rfl (fun n _ => hterm n), ← Finset.mul_sum,
    show (∑ i ∈ Finset.Icc 1 q,
        (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d (i : ZMod q)) ^ k)
      = ∑ x : ZMod q, (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d x) ^ k
      from ssr4_sum_Icc_cast (q := q)
        (f := fun x : ZMod q =>
          (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d x) ^ k),
      ssr4_V_eq_E hq1 hsf]
  unfold E_unif
  field_simp

-- \label{lem:Y}
theorem lem_Y {q : ℕ} [NeZero q] (hq1 : 1 < q) (hqsf : Squarefree q) :
    (∀ {k : ℕ} (d : Fin k → ℤ),
      E_unif q (fun n => ∏ i : Fin k, Y_rv q (d i) n) = Sg0_tuple_q d q) ∧
    (∀ {k : ℕ} (d : Fin k → ℤ),
      (Sg0_tuple_q d q : ℂ) =
        ∑ qvec ∈ Fintype.piFinset (fun _ : Fin k => q.divisors.erase 1),
          (∏ i : Fin k, ((moebius (qvec i) : ℂ) / (Nat.totient (qvec i) : ℂ))) *
          ∑ avec ∈ (Fintype.piFinset (fun i : Fin k =>
              (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
              (fun a => (∑ i : Fin k, (a i : ℚ) / (qvec i : ℚ)).den = 1),
            eExp (∑ i : Fin k, ((avec i : ℝ) * (d i : ℝ)) / (qvec i : ℝ))) ∧
    (∀ (k h : ℕ), 1 ≤ h →
      V_moment_C k q h =
        (E_unif q (fun n => (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d n) ^ k) : ℂ)) ∧
    (∀ (k h : ℕ), 1 ≤ h →
      V_moment k q h =
        ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ)),
          Sg0_tuple_q d q) ∧
    (∀ (k h : ℕ), 1 ≤ h →
      m_moment k q h =
        (q : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) ^ k * V_moment k q h) := by
  refine ⟨fun d => ssr4_expect_prod_Y hq1 hqsf d,
    fun d => ssr4_sg0_fourier hq1 hqsf d, ?_, ?_, ?_⟩
  · intro k h _
    rw [ssr4_VC_eq hq1 hqsf, ← Complex.ofReal_sum, ← ssr4_E_W_pow hq1 hqsf]
  · intro k h _
    rw [ssr4_V_eq_E hq1 hqsf, ssr4_E_W_pow hq1 hqsf]
  · intro k h _
    exact ssr4_m_moment hq1 hqsf

/-! ## Helpers for `lem_identity`: elementary symmetric sums (Newton identities
for `k = 2, 3, 4`) -/

/-- Elementary symmetric sum of `y` over `k`-subsets of `s`. -/
private def ssr4_esymm (s : Finset ℤ) (y : ℤ → ℝ) (k : ℕ) : ℝ :=
  ∑ J ∈ s.powersetCard k, ∏ d ∈ J, y d

private theorem ssr4_esymm_zero (s : Finset ℤ) (y : ℤ → ℝ) :
    ssr4_esymm s y 0 = 1 := by
  simp [ssr4_esymm]

private theorem ssr4_esymm_one (s : Finset ℤ) (y : ℤ → ℝ) :
    ssr4_esymm s y 1 = ∑ a ∈ s, y a := by
  unfold ssr4_esymm
  rw [Finset.powersetCard_one, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  simp

private theorem ssr4_esymm_split {s : Finset ℤ} {a : ℤ} (ha : a ∈ s)
    (y : ℤ → ℝ) (k : ℕ) :
    ssr4_esymm s y (k + 1)
      = ssr4_esymm (s.erase a) y (k + 1) + y a * ssr4_esymm (s.erase a) y k := by
  conv_lhs => rw [← Finset.insert_erase ha]
  unfold ssr4_esymm
  rw [Finset.powersetCard_succ_insert (Finset.notMem_erase a s) k,
    Finset.sum_union]
  · congr 1
    rw [Finset.mul_sum, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro J hJ
      have haJ : a ∉ J := by
        have hJsub : J ⊆ s.erase a := (Finset.mem_powersetCard.mp hJ).1
        exact fun h => Finset.notMem_erase a s (hJsub h)
      rw [Finset.prod_insert haJ]
    · intro J hJ K hK h
      have haJ : a ∉ J := by
        have hJsub : J ⊆ s.erase a := (Finset.mem_powersetCard.mp hJ).1
        exact fun hh => Finset.notMem_erase a s (hJsub hh)
      have haK : a ∉ K := by
        have hKsub : K ⊆ s.erase a := (Finset.mem_powersetCard.mp hK).1
        exact fun hh => Finset.notMem_erase a s (hKsub hh)
      have : (insert a J).erase a = (insert a K).erase a := by rw [h]
      rwa [Finset.erase_insert haJ, Finset.erase_insert haK] at this
  · rw [Finset.disjoint_left]
    intro J hJ hJ2
    have hJsub : J ⊆ s.erase a := (Finset.mem_powersetCard.mp hJ).1
    obtain ⟨K, -, rfl⟩ := Finset.mem_image.mp hJ2
    exact Finset.notMem_erase a s (hJsub (Finset.mem_insert_self a K))

private theorem ssr4_esymm_L2 (s : Finset ℤ) (y : ℤ → ℝ) (m k : ℕ) :
    (∑ a ∈ s, (y a) ^ (m + 1) * ssr4_esymm (s.erase a) y (k + 1))
      = (∑ a ∈ s, (y a) ^ (m + 1)) * ssr4_esymm s y (k + 1)
        - ∑ a ∈ s, (y a) ^ (m + 2) * ssr4_esymm (s.erase a) y k := by
  have hterm : ∀ a ∈ s,
      (y a) ^ (m + 1) * ssr4_esymm (s.erase a) y (k + 1)
        = (y a) ^ (m + 1) * ssr4_esymm s y (k + 1)
          - (y a) ^ (m + 2) * ssr4_esymm (s.erase a) y k := by
    intro a ha
    rw [ssr4_esymm_split ha y k]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]

private theorem ssr4_esymm_L1 (s : Finset ℤ) (y : ℤ → ℝ) (k : ℕ) :
    (∑ a ∈ s, y a) * ssr4_esymm s y (k + 1)
      = ((k : ℝ) + 2) * ssr4_esymm s y (k + 2)
        + ∑ a ∈ s, (y a) ^ 2 * ssr4_esymm (s.erase a) y k := by
  have hLHS : (∑ a ∈ s, y a) * ssr4_esymm s y (k + 1)
      = ∑ a ∈ s, ∑ J ∈ s.powersetCard (k + 1), y a * ∏ d ∈ J, y d := by
    unfold ssr4_esymm
    rw [Finset.sum_mul_sum]
  rw [hLHS]
  have hsplit : ∀ a ∈ s,
      (∑ J ∈ s.powersetCard (k + 1), y a * ∏ d ∈ J, y d)
        = (∑ J ∈ (s.erase a).powersetCard (k + 1), y a * ∏ d ∈ J, y d)
          + (y a) ^ 2 * ssr4_esymm (s.erase a) y k := by
    intro a ha
    rw [← Finset.sum_filter_add_sum_filter_not (s.powersetCard (k + 1))
      (fun J => a ∈ J) (fun J => y a * ∏ d ∈ J, y d), add_comm]
    congr 1
    · -- J not containing a
      have hset : (s.powersetCard (k + 1)).filter (fun J => ¬ a ∈ J)
          = (s.erase a).powersetCard (k + 1) := by
        ext J
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hJsub, hJcard⟩, haJ⟩
          exact ⟨Finset.subset_erase.mpr ⟨hJsub, haJ⟩, hJcard⟩
        · rintro ⟨hJsub, hJcard⟩
          exact ⟨⟨hJsub.trans (Finset.erase_subset a s), hJcard⟩,
            fun h => Finset.notMem_erase a s (hJsub h)⟩
      rw [hset]
    · -- J containing a
      unfold ssr4_esymm
      rw [Finset.mul_sum]
      apply Finset.sum_bij (fun J _ => J.erase a)
      · intro J hJ
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase a hJ.1.1, ?_⟩
        rw [Finset.card_erase_of_mem hJ.2, hJ.1.2]
        omega
      · intro J hJ K hK h
        rw [Finset.mem_filter] at hJ hK
        have hJ' : J = insert a (J.erase a) := (Finset.insert_erase hJ.2).symm
        have hK' : K = insert a (K.erase a) := (Finset.insert_erase hK.2).symm
        rw [hJ', hK', h]
      · intro K hK
        rw [Finset.mem_powersetCard] at hK
        have haK : a ∉ K :=
          fun h => Finset.notMem_erase a s (hK.1 h)
        refine ⟨insert a K, ?_, Finset.erase_insert haK⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.insert_subset ha (hK.1.trans (Finset.erase_subset a s)),
          ?_⟩, Finset.mem_insert_self a K⟩
        rw [Finset.card_insert_of_notMem haK, hK.2]
      · intro J hJ
        rw [Finset.mem_filter] at hJ
        rw [← Finset.mul_prod_erase J y hJ.2]
        ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  -- The "a ∉ J" part equals (k+2) * E_{k+2}.
  have hfiber : (∑ a ∈ s, ∑ J ∈ (s.erase a).powersetCard (k + 1),
        y a * ∏ d ∈ J, y d)
      = ∑ K ∈ s.powersetCard (k + 2), ((k : ℝ) + 2) * ∏ d ∈ K, y d := by
    rw [Finset.sum_sigma' s (fun a => (s.erase a).powersetCard (k + 1))
      (fun a J => y a * ∏ d ∈ J, y d)]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : Σ _ : ℤ, Finset ℤ => insert p.1 p.2)
      (t := s.powersetCard (k + 2))
      (f := fun p : Σ _ : ℤ, Finset ℤ => y p.1 * ∏ d ∈ p.2, y d)]
    · apply Finset.sum_congr rfl
      intro K hK
      rw [Finset.mem_powersetCard] at hK
      have hfiber_sum : (∑ p ∈ (s.sigma (fun a => (s.erase a).powersetCard (k + 1))).filter
            (fun p => insert p.1 p.2 = K), y p.1 * ∏ d ∈ p.2, y d)
          = ∑ a ∈ K, ∏ d ∈ K, y d := by
        apply Finset.sum_bij (fun p _ => p.1)
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_sigma] at hp
          rw [← hp.2]
          exact Finset.mem_insert_self p.1 p.2
        · intro p hp q hq hpq
          rw [Finset.mem_filter, Finset.mem_sigma] at hp hq
          have hp2 : p.2 = K.erase p.1 := by
            have haJ : p.1 ∉ p.2 := by
              have hsub : p.2 ⊆ s.erase p.1 :=
                (Finset.mem_powersetCard.mp hp.1.2).1
              exact fun h => Finset.notMem_erase p.1 s (hsub h)
            have : (insert p.1 p.2).erase p.1 = K.erase p.1 := by rw [hp.2]
            rwa [Finset.erase_insert haJ] at this
          have hq2 : q.2 = K.erase q.1 := by
            have haJ : q.1 ∉ q.2 := by
              have hsub : q.2 ⊆ s.erase q.1 :=
                (Finset.mem_powersetCard.mp hq.1.2).1
              exact fun h => Finset.notMem_erase q.1 s (hsub h)
            have : (insert q.1 q.2).erase q.1 = K.erase q.1 := by rw [hq.2]
            rwa [Finset.erase_insert haJ] at this
          obtain ⟨p1, p2⟩ := p
          obtain ⟨q1, q2⟩ := q
          simp only [] at hpq hp2 hq2
          subst hpq
          rw [hp2, hq2]
        · intro a haK
          refine ⟨⟨a, K.erase a⟩, ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_sigma]
          refine ⟨⟨hK.1 haK, ?_⟩, Finset.insert_erase haK⟩
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.erase_subset_erase a hK.1, ?_⟩
          rw [Finset.card_erase_of_mem haK, hK.2]
          omega
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_sigma] at hp
          have haJ : p.1 ∉ p.2 := by
            have hsub : p.2 ⊆ s.erase p.1 :=
              (Finset.mem_powersetCard.mp hp.1.2).1
            exact fun h => Finset.notMem_erase p.1 s (hsub h)
          rw [← hp.2, Finset.prod_insert haJ]
      rw [hfiber_sum, Finset.sum_const, hK.2, nsmul_eq_mul]
      push_cast
      ring
    · intro p hp
      rw [Finset.mem_sigma] at hp
      rw [Finset.mem_powersetCard] at hp ⊢
      have haJ : p.1 ∉ p.2 :=
        fun h => Finset.notMem_erase p.1 s (hp.2.1 h)
      exact ⟨Finset.insert_subset hp.1 (hp.2.1.trans (Finset.erase_subset p.1 s)),
        by rw [Finset.card_insert_of_notMem haJ, hp.2.2]⟩
  rw [hfiber]
  unfold ssr4_esymm
  rw [Finset.mul_sum]

private theorem ssr4_esymm_formulas (s : Finset ℤ) (y : ℤ → ℝ) :
    (2 * ssr4_esymm s y 2
      = (∑ a ∈ s, y a) ^ 2 - ∑ a ∈ s, (y a) ^ 2) ∧
    (6 * ssr4_esymm s y 3
      = (∑ a ∈ s, y a) ^ 3 - 3 * (∑ a ∈ s, y a) * (∑ a ∈ s, (y a) ^ 2)
        + 2 * ∑ a ∈ s, (y a) ^ 3) ∧
    (24 * ssr4_esymm s y 4
      = (∑ a ∈ s, y a) ^ 4 - 6 * (∑ a ∈ s, y a) ^ 2 * (∑ a ∈ s, (y a) ^ 2)
        + 3 * (∑ a ∈ s, (y a) ^ 2) ^ 2
        + 8 * (∑ a ∈ s, y a) * (∑ a ∈ s, (y a) ^ 3)
        - 6 * ∑ a ∈ s, (y a) ^ 4) := by
  have hL1_0 := ssr4_esymm_L1 s y 0
  have hL1_1 := ssr4_esymm_L1 s y 1
  have hL1_2 := ssr4_esymm_L1 s y 2
  have hL2_10 := ssr4_esymm_L2 s y 1 0
  have hL2_11 := ssr4_esymm_L2 s y 1 1
  have hL2_20 := ssr4_esymm_L2 s y 2 0
  norm_num at hL1_0 hL1_1 hL1_2 hL2_10 hL2_11 hL2_20
  simp only [ssr4_esymm_zero, ssr4_esymm_one] at hL1_0 hL1_1 hL1_2 hL2_10 hL2_11 hL2_20
  have hnorm : ∀ (f : ℤ → ℝ), (∑ a ∈ s, f a * 1) = ∑ a ∈ s, f a := by
    intro f
    simp
  simp only [hnorm] at hL1_0 hL2_10 hL2_20
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -hL1_0
  · linear_combination -(∑ a ∈ s, y a) * hL1_0 - 2 * hL1_1 - 2 * hL2_10
  · linear_combination -6 * hL1_2 - 6 * hL2_11 + 6 * hL2_20
      + (∑ a ∈ s, y a) * (-(∑ a ∈ s, y a) * hL1_0 - 2 * hL1_1 - 2 * hL2_10)
      + 3 * (∑ a ∈ s, (y a) ^ 2) * hL1_0

private theorem ssr4_Sg0_image_eq_tuple {k : ℕ} (d : Fin k → ℤ)
    (hd : Function.Injective d) (q : ℕ) :
    Sg0_q (Finset.univ.image d) q = Sg0_tuple_q d q := by
  unfold Sg0_q Sg0_tuple_q
  apply Finset.sum_bij' (fun J _ => Finset.univ.filter (fun i => d i ∈ J))
    (fun J _ => J.image d)
  · intro J _
    exact Finset.mem_univ _
  · intro J _
    rw [Finset.mem_powerset]
    exact Finset.image_subset_image (Finset.subset_univ J)
  · intro J hJ
    rw [Finset.mem_powerset] at hJ
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hiJ, rfl⟩
      exact hiJ
    · intro hxJ
      have hx : x ∈ Finset.univ.image d := hJ hxJ
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, hi ▸ hxJ, hi⟩
  · intro J _
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨j, hjJ, hji⟩
      have : j = i := hd hji
      rwa [this] at hjJ
    · intro hiJ
      exact ⟨i, hiJ, rfl⟩
  · intro J hJ
    rw [Finset.mem_powerset] at hJ
    have hJeq : (Finset.univ.filter (fun i => d i ∈ J)).image d = J := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hiJ, rfl⟩
        exact hiJ
      · intro hxJ
        have hx : x ∈ Finset.univ.image d := hJ hxJ
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
        exact ⟨i, hi ▸ hxJ, hi⟩
    have hcard_image : (Finset.univ.image d).card = k := by
      rw [Finset.card_image_of_injective _ hd, Finset.card_univ, Fintype.card_fin]
    have hcard_filter : (Finset.univ.filter (fun i => d i ∈ J)).card = J.card := by
      conv_rhs => rw [← hJeq]
      rw [Finset.card_image_of_injOn hd.injOn]
    have hnu : ∀ p : ℕ, nu_p p J
        = nu_p_tuple p d (Finset.univ.filter (fun i => d i ∈ J)) := by
      intro p
      unfold nu_p nu_p_tuple
      conv_lhs => rw [← hJeq]
      rw [Finset.image_image]
      rfl
    rw [hcard_image, hcard_filter]
    congr 1
    unfold Sg_q Sg_tuple_q
    apply Finset.prod_congr rfl
    intro p _
    rw [hcard_filter, hnu p]

private theorem ssr4_exists_enum (J : Finset ℤ) :
    ∃ e : Fin J.card → ℤ, Function.Injective e ∧ Finset.univ.image e = J := by
  refine ⟨fun i => ((J.equivFinOfCardEq rfl).symm i : ℤ), ?_, ?_⟩
  · intro i j h
    apply (J.equivFinOfCardEq rfl).symm.injective
    exact Subtype.ext h
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ((J.equivFinOfCardEq rfl).symm i).2
    · intro hxJ
      refine ⟨(J.equivFinOfCardEq rfl) ⟨x, hxJ⟩, ?_⟩
      simp

private theorem ssr4_Sg0_q_eq_E {q : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (J : Finset ℤ) :
    Sg0_q J q = E_unif q (fun n => ∏ d ∈ J, Y_rv q d n) := by
  obtain ⟨e, he_inj, he_image⟩ := ssr4_exists_enum J
  rw [← he_image, ssr4_Sg0_image_eq_tuple e he_inj q,
    ← ssr4_expect_prod_Y hq1 hsf e]
  congr 1
  funext n
  rw [Finset.prod_image he_inj.injOn]

private theorem ssr4_sum_Sg0_eq_E {q k h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) :
    (∑ J ∈ (Finset.Icc (1 : ℤ) (h : ℤ)).powersetCard k, Sg0_q J q)
      = E_unif q (fun n => ssr4_esymm (Finset.Icc (1 : ℤ) (h : ℤ))
          (fun d => Y_rv q d n) k) := by
  unfold ssr4_esymm
  rw [ssr4_E_unif_sum]
  apply Finset.sum_congr rfl
  intro J _
  exact ssr4_Sg0_q_eq_E hq1 hsf J

private theorem ssr4_fiber_card {k h : ℕ} {J : Finset ℤ}
    (hJ : J ⊆ Finset.Icc (1 : ℤ) (h : ℤ)) (hcard : J.card = k) :
    ((distinctTuples k h).filter (fun d => Finset.univ.image d = J)).card
      = k.factorial := by
  set e : Fin k → ℤ := fun i => ((J.equivFinOfCardEq hcard).symm i : ℤ) with he
  have he_inj : Function.Injective e := by
    intro i j hij
    apply (J.equivFinOfCardEq hcard).symm.injective
    exact Subtype.ext hij
  have he_image : Finset.univ.image e = J := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, he]
    constructor
    · rintro ⟨i, rfl⟩
      exact ((J.equivFinOfCardEq hcard).symm i).2
    · intro hxJ
      exact ⟨(J.equivFinOfCardEq hcard) ⟨x, hxJ⟩, by simp⟩
  have he_mem : ∀ i, e i ∈ J := by
    intro i
    rw [← he_image]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  -- Equivalence between the fiber and permutations of `Fin k`.
  have hEquiv : {d // d ∈ (distinctTuples k h).filter
        (fun d => Finset.univ.image d = J)} ≃ Equiv.Perm (Fin k) := by
    refine { toFun := fun d => ?_, invFun := fun σ => ?_, left_inv := ?_, right_inv := ?_ }
    · -- d ↦ permutation
      obtain ⟨d, hd⟩ := d
      have hd' := Finset.mem_filter.mp hd
      have hd_inj : Function.Injective d := by
        have h1 := hd'.1
        unfold distinctTuples at h1
        exact (Finset.mem_filter.mp h1).2
      have hd_mem : ∀ i, d i ∈ J := by
        intro i
        rw [← hd'.2]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      exact Equiv.ofBijective
        (fun i => (J.equivFinOfCardEq hcard) ⟨d i, hd_mem i⟩)
        (Finite.injective_iff_bijective.mp (fun i j hij => by
          apply hd_inj
          have h := (J.equivFinOfCardEq hcard).injective hij
          exact congrArg Subtype.val h))
    · -- σ ↦ e ∘ σ
      refine ⟨e ∘ σ, ?_⟩
      rw [Finset.mem_filter]
      constructor
      · unfold distinctTuples
        rw [Finset.mem_filter]
        constructor
        · rw [Fintype.mem_piFinset]
          intro i
          exact hJ (he_mem (σ i))
        · exact he_inj.comp σ.injective
      · have h1 : Finset.univ.image (e ∘ σ)
            = (Finset.univ.image σ).image e := Finset.image_comp
        rw [h1, Finset.image_univ_of_surjective σ.surjective, he_image]
    · -- left inverse
      rintro ⟨d, hd⟩
      apply Subtype.ext
      funext i
      simp only [Function.comp_apply, he]
      congr 1
      simp
    · -- right inverse
      intro σ
      apply Equiv.ext
      intro i
      simp [he]
  have hcard_eq : ((distinctTuples k h).filter
        (fun d => Finset.univ.image d = J)).card
      = Fintype.card (Equiv.Perm (Fin k)) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr hEquiv
  rw [hcard_eq, Fintype.card_perm, Fintype.card_fin]

private theorem ssr4_R_eq_factorial {k h q : ℕ} :
    R_q k h q = (k.factorial : ℝ) *
      ∑ J ∈ (Finset.Icc (1 : ℤ) (h : ℤ)).powersetCard k, Sg0_q J q := by
  unfold R_q
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun d : Fin k → ℤ => Finset.univ.image d)
    (t := (Finset.Icc (1 : ℤ) (h : ℤ)).powersetCard k)
    (f := fun d : Fin k → ℤ => Sg0_q (Finset.univ.image d) q)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J hJ
    rw [Finset.mem_powersetCard] at hJ
    have hinner : (∑ d ∈ (distinctTuples k h).filter
          (fun d => Finset.univ.image d = J), Sg0_q (Finset.univ.image d) q)
        = ((distinctTuples k h).filter
            (fun d => Finset.univ.image d = J)).card • Sg0_q J q := by
      rw [Finset.sum_congr rfl (g := fun _ => Sg0_q J q)
        (fun d hd => by rw [(Finset.mem_filter.mp hd).2]), Finset.sum_const]
    rw [hinner, ssr4_fiber_card hJ.1 hJ.2, nsmul_eq_mul]
  · intro d hd
    unfold distinctTuples at hd
    rw [Finset.mem_filter] at hd
    rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Fintype.mem_piFinset.mp hd.1 i
    · rw [Finset.card_image_of_injective _ hd.2, Finset.card_univ,
        Fintype.card_fin]

private theorem ssr4_E_add {q : ℕ} [NeZero q] (f g : ZMod q → ℝ) :
    E_unif q (fun n => f n + g n) = E_unif q f + E_unif q g := by
  unfold E_unif
  rw [Finset.sum_add_distrib, mul_add]

private theorem ssr4_E_sub {q : ℕ} [NeZero q] (f g : ZMod q → ℝ) :
    E_unif q (fun n => f n - g n) = E_unif q f - E_unif q g := by
  unfold E_unif
  rw [Finset.sum_sub_distrib, mul_sub]

private theorem ssr4_E_mul_const {q : ℕ} [NeZero q] (c : ℝ) (f : ZMod q → ℝ) :
    E_unif q (fun n => c * f n) = c * E_unif q f := by
  unfold E_unif
  rw [← Finset.mul_sum]
  ring

private theorem ssr4_E_const {q : ℕ} [NeZero q] (c : ℝ) :
    E_unif q (fun _ => c) = c := by
  unfold E_unif
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

private theorem ssr4_E_Y_eq_zero {q : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (d : ℤ) :
    E_unif q (fun n => Y_rv q d n) = 0 := by
  have hφpos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hφ0 : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast hφpos.ne'
  have hind : E_unif q (fun n =>
        if Int.gcd ((n.val : ℤ) + d) q = 1 then (1 : ℝ) else 0)
      = (Nat.totient q : ℝ) / (q : ℝ) := by
    have h := ssr4_expect_indicator hq1 hsf (fun _ : Fin 1 => d) Finset.univ
    have hprod : (fun n : ZMod q => ∏ i ∈ Finset.univ,
          (if Int.gcd ((n.val : ℤ) + (fun _ : Fin 1 => d) i) q = 1
            then (1 : ℝ) else 0))
        = fun n : ZMod q =>
          if Int.gcd ((n.val : ℤ) + d) q = 1 then (1 : ℝ) else 0 := by
      funext n
      simp
    rw [hprod] at h
    rw [h]
    have hnu : ∀ p ∈ q.primeFactors,
        nu_p_tuple p (fun _ : Fin 1 => d) Finset.univ = 1 := by
      intro p _
      unfold nu_p_tuple
      simp
    rw [Finset.prod_congr rfl (g := fun p : ℕ => 1 - (1 : ℝ) / (p : ℝ))
      (fun p hp => by rw [hnu p hp]; norm_num)]
    have hφ : (Nat.totient q : ℝ)
        = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
      have h1 := totient_primeFactors_prod hsf (t := q.primeFactors) (subset_refl _)
      rwa [Nat.prod_primeFactors_of_squarefree hsf] at h1
    have hq_eq : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
    rw [hφ, hq_eq, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := prime_ge_two hp
    field_simp
  have hE : E_unif q (fun n => Y_rv q d n)
      = P q * E_unif q (fun n =>
          if Int.gcd ((n.val : ℤ) + d) q = 1 then (1 : ℝ) else 0) - 1 := by
    unfold E_unif Y_rv
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  rw [hE, hind]
  unfold P
  field_simp
  norm_num

private theorem ssr4_Y_pow {q : ℕ} (d : ℤ) (n : ZMod q) :
    ((Y_rv q d n) ^ 2 = (P q - 2) * Y_rv q d n + (P q - 1)) ∧
    ((Y_rv q d n) ^ 3
      = ((P q) ^ 2 - 3 * P q + 3) * Y_rv q d n + (P q - 1) * (P q - 2)) ∧
    ((Y_rv q d n) ^ 4
      = ((P q) ^ 3 - 4 * (P q) ^ 2 + 6 * P q - 4) * Y_rv q d n
        + (P q - 1) * ((P q) ^ 2 - 3 * P q + 3)) := by
  by_cases h : Int.gcd ((n.val : ℤ) + d) q = 1
  · unfold Y_rv
    rw [if_pos h]
    refine ⟨by ring, by ring, by ring⟩
  · unfold Y_rv
    rw [if_neg h]
    refine ⟨by ring, by ring, by ring⟩

private theorem ssr4_sum_Y_pow {q h : ℕ} (n : ZMod q) :
    ((∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), (Y_rv q d n) ^ 2)
      = (P q - 2) * (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d n)
        + (P q - 1) * (h : ℝ)) ∧
    ((∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), (Y_rv q d n) ^ 3)
      = ((P q) ^ 2 - 3 * P q + 3)
          * (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d n)
        + (P q - 1) * (P q - 2) * (h : ℝ)) ∧
    ((∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), (Y_rv q d n) ^ 4)
      = ((P q) ^ 3 - 4 * (P q) ^ 2 + 6 * P q - 4)
          * (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d n)
        + (P q - 1) * ((P q) ^ 2 - 3 * P q + 3) * (h : ℝ)) := by
  have hcard : (Finset.Icc (1 : ℤ) (h : ℤ)).card = h := by
    rw [Int.card_Icc]
    simp
  have hgen : ∀ (a b : ℝ) (m : ℕ),
      (∀ d : ℤ, (Y_rv q d n) ^ m = a * Y_rv q d n + b) →
      (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), (Y_rv q d n) ^ m)
        = a * (∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d n) + b * (h : ℝ) := by
    intro a b m hm
    rw [Finset.sum_congr rfl (fun d _ => hm d), Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have := hgen (P q - 2) (P q - 1) 2 (fun d => (ssr4_Y_pow d n).1)
    convert this using 1
  · have := hgen ((P q) ^ 2 - 3 * P q + 3) ((P q - 1) * (P q - 2)) 3
      (fun d => (ssr4_Y_pow d n).2.1)
    convert this using 1
  · have := hgen ((P q) ^ 3 - 4 * (P q) ^ 2 + 6 * P q - 4)
      ((P q - 1) * ((P q) ^ 2 - 3 * P q + 3)) 4 (fun d => (ssr4_Y_pow d n).2.2)
    convert this using 1

private theorem ssr4_E_W {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) :
    E_unif q (fun n => ∑ d ∈ Finset.Icc (1 : ℤ) (h : ℤ), Y_rv q d n) = 0 := by
  rw [ssr4_E_unif_sum]
  simp [ssr4_E_Y_eq_zero hq1 hsf]

private theorem ssr4_R_formulas {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) :
    (R_q 2 h q = V_moment 2 q h - (P q - 1) * (h : ℝ)) ∧
    (R_q 3 h q = V_moment 3 q h - 3 * (P q - 2) * V_moment 2 q h
      + 2 * (P q - 1) * (P q - 2) * (h : ℝ)) ∧
    (R_q 4 h q = V_moment 4 q h - 6 * (P q - 2) * V_moment 3 q h
      + (-6 * (P q - 1) * (h : ℝ) + 3 * (P q - 2) ^ 2
          + 8 * ((P q) ^ 2 - 3 * P q + 3)) * V_moment 2 q h
      + (3 * (P q - 1) ^ 2 * (h : ℝ) ^ 2
          - 6 * (P q - 1) * ((P q) ^ 2 - 3 * P q + 3) * (h : ℝ))) := by
  set s : Finset ℤ := Finset.Icc (1 : ℤ) (h : ℤ) with hs
  set W : ZMod q → ℝ := fun n => ∑ d ∈ s, Y_rv q d n with hW
  have hR : ∀ k : ℕ, R_q k h q
      = (k.factorial : ℝ) * E_unif q (fun n => ssr4_esymm s (fun d => Y_rv q d n) k) := by
    intro k
    rw [ssr4_R_eq_factorial, ssr4_sum_Sg0_eq_E hq1 hsf]
  have hEW : E_unif q W = 0 := ssr4_E_W hq1 hsf
  have hEW2 : E_unif q (fun n => (W n) ^ 2) = V_moment 2 q h :=
    (ssr4_V_eq_E hq1 hsf).symm
  have hEW3 : E_unif q (fun n => (W n) ^ 3) = V_moment 3 q h :=
    (ssr4_V_eq_E hq1 hsf).symm
  have hEW4 : E_unif q (fun n => (W n) ^ 4) = V_moment 4 q h :=
    (ssr4_V_eq_E hq1 hsf).symm
  refine ⟨?_, ?_, ?_⟩
  · have hpoint : ∀ n : ZMod q, 2 * ssr4_esymm s (fun d => Y_rv q d n) 2
        = (W n) ^ 2 - ((P q - 2) * W n + (P q - 1) * (h : ℝ)) := by
      intro n
      have hf := (ssr4_esymm_formulas s (fun d => Y_rv q d n)).1
      have hb := (ssr4_sum_Y_pow (q := q) (h := h) n).1
      simp only [hs, hW] at hf hb ⊢
      linarith
    rw [hR 2]
    norm_num [Nat.factorial]
    rw [← ssr4_E_mul_const, show (fun n => 2 * ssr4_esymm s (fun d => Y_rv q d n) 2)
        = fun n => (W n) ^ 2 - ((P q - 2) * W n + (P q - 1) * (h : ℝ))
        from funext hpoint, ssr4_E_sub, ssr4_E_add, ssr4_E_mul_const,
      ssr4_E_const, hEW2, hEW]
    ring
  · have hpoint : ∀ n : ZMod q, 6 * ssr4_esymm s (fun d => Y_rv q d n) 3
        = (W n) ^ 3 + (-3 * (P q - 2)) * (W n) ^ 2
          + (-3 * (P q - 1) * (h : ℝ)
              + 2 * ((P q) ^ 2 - 3 * P q + 3)) * W n
          + 2 * (P q - 1) * (P q - 2) * (h : ℝ) := by
      intro n
      have hf := (ssr4_esymm_formulas s (fun d => Y_rv q d n)).2.1
      have hb := (ssr4_sum_Y_pow (q := q) (h := h) n).1
      have hc := (ssr4_sum_Y_pow (q := q) (h := h) n).2.1
      simp only [hs, hW] at hf hb hc ⊢
      rw [hf, hb, hc]
      ring
    rw [hR 3]
    norm_num [Nat.factorial]
    rw [← ssr4_E_mul_const, show (fun n => 6 * ssr4_esymm s (fun d => Y_rv q d n) 3)
        = fun n => (W n) ^ 3 + (-3 * (P q - 2)) * (W n) ^ 2
          + (-3 * (P q - 1) * (h : ℝ)
              + 2 * ((P q) ^ 2 - 3 * P q + 3)) * W n
          + 2 * (P q - 1) * (P q - 2) * (h : ℝ) from funext hpoint]
    simp only [ssr4_E_add, ssr4_E_mul_const, ssr4_E_const, hEW3, hEW2, hEW]
    ring
  · have hpoint : ∀ n : ZMod q, 24 * ssr4_esymm s (fun d => Y_rv q d n) 4
        = (W n) ^ 4 + (-6 * (P q - 2)) * (W n) ^ 3
          + (-6 * (P q - 1) * (h : ℝ) + 3 * (P q - 2) ^ 2
              + 8 * ((P q) ^ 2 - 3 * P q + 3)) * (W n) ^ 2
          + (6 * (P q - 2) * (P q - 1) * (h : ℝ)
              + 8 * (P q - 1) * (P q - 2) * (h : ℝ)
              - 6 * ((P q) ^ 3 - 4 * (P q) ^ 2 + 6 * P q - 4)) * W n
          + (3 * (P q - 1) ^ 2 * (h : ℝ) ^ 2
              - 6 * (P q - 1) * ((P q) ^ 2 - 3 * P q + 3) * (h : ℝ)) := by
      intro n
      have hf := (ssr4_esymm_formulas s (fun d => Y_rv q d n)).2.2
      have hb := (ssr4_sum_Y_pow (q := q) (h := h) n).1
      have hc := (ssr4_sum_Y_pow (q := q) (h := h) n).2.1
      have hd := (ssr4_sum_Y_pow (q := q) (h := h) n).2.2
      simp only [hs, hW] at hf hb hc hd ⊢
      rw [hf, hb, hc, hd]
      ring
    rw [hR 4]
    norm_num [Nat.factorial]
    rw [← ssr4_E_mul_const, show (fun n => 24 * ssr4_esymm s (fun d => Y_rv q d n) 4)
        = fun n => (W n) ^ 4 + (-6 * (P q - 2)) * (W n) ^ 3
          + (-6 * (P q - 1) * (h : ℝ) + 3 * (P q - 2) ^ 2
              + 8 * ((P q) ^ 2 - 3 * P q + 3)) * (W n) ^ 2
          + (6 * (P q - 2) * (P q - 1) * (h : ℝ)
              + 8 * (P q - 1) * (P q - 2) * (h : ℝ)
              - 6 * ((P q) ^ 3 - 4 * (P q) ^ 2 + 6 * P q - 4)) * W n
          + (3 * (P q - 1) ^ 2 * (h : ℝ) ^ 2
              - 6 * (P q - 1) * ((P q) ^ 2 - 3 * P q + 3) * (h : ℝ))
        from funext hpoint]
    simp only [ssr4_E_add, ssr4_E_mul_const, ssr4_E_const, hEW4, hEW3, hEW2, hEW]
    ring

/-! ## `lem_identity` and `lem_cumulant` -/

-- \label{lem:identity}
theorem lem_identity {q h : ℕ} (hq1 : 1 < q) (hqsf : Squarefree q) (hh : 1 ≤ h) :
    (R_q 2 h q = V_moment 2 q h - (P q - 1) * (h : ℝ)) ∧
    (R_q 3 h q =
      V_moment 3 q h - 3 * (P q - 2) * V_moment 2 q h +
      2 * (P q - 1) * (P q - 2) * (h : ℝ)) ∧
    (R_q 4 h q - 3 * (R_q 2 h q) ^ 2 =
      (V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2) -
      6 * (P q - 2) * V_moment 3 q h +
      (11 * (P q) ^ 2 - 36 * P q + 36) * V_moment 2 q h -
      6 * (P q - 1) * ((P q) ^ 2 - 3 * P q + 3) * (h : ℝ)) := by
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨h2, h3, h4⟩ := ssr4_R_formulas hq1 hqsf
  refine ⟨h2, h3, ?_⟩
  rw [h4, h2]
  ring

-- \label{lem:cumulant}
theorem lem_cumulant {q h : ℕ} (hq1 : 1 < q) (hqsf : Squarefree q) (hh : 1 ≤ h) :
    (C2 h q = V_moment 2 q h - P q * (h : ℝ)) ∧
    (C3 h q = V_moment 3 q h - 3 * P q * V_moment 2 q h + 2 * (P q) ^ 2 * (h : ℝ)) ∧
    (C4 h q =
      (V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2) -
      6 * P q * V_moment 3 q h +
      11 * (P q) ^ 2 * V_moment 2 q h -
      6 * (P q) ^ 3 * (h : ℝ)) ∧
    (V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2 =
      (h : ℝ) * (P q) ^ 3 + 7 * (P q) ^ 2 * C2 h q + 6 * P q * C3 h q + C4 h q) := by
  obtain ⟨h1, h2, h3⟩ := lem_identity hq1 hqsf hh
  unfold C2 C3 C4
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination h2 - 6 * h1
  · linear_combination h3 - 12 * h2 + 36 * h1
  · linear_combination -h3 + (12 - 6 * P q) * h2
      - (7 * (P q) ^ 2 - 36 * P q + 36) * h1

/-! ## Helpers for `lem_trunc` -/

/-- Local factor of the singular series at a prime `p`. -/
private noncomputable def ssr4_fac (J : Finset ℤ) (p : ℕ) : ℝ :=
  (1 - (1 : ℝ) / (p : ℝ)) ^ (-(J.card : ℤ)) * (1 - (nu_p p J : ℝ) / (p : ℝ))

private theorem ssr4_Sg_q_eq (J : Finset ℤ) (q : ℕ) :
    Sg_q J q = ∏ p ∈ q.primeFactors, ssr4_fac J p := rfl

private theorem ssr4_nu_le (J : Finset ℤ) {p : ℕ} (hp : p.Prime) :
    nu_p p J ≤ p := by
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  unfold nu_p
  calc (J.image (fun d : ℤ => (d : ZMod p))).card
      ≤ (Finset.univ : Finset (ZMod p)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = p := by rw [Finset.card_univ, ZMod.card]

private theorem ssr4_fac_nonneg (J : Finset ℤ) {p : ℕ} (hp : p.Prime) :
    0 ≤ ssr4_fac J p := by
  unfold ssr4_fac
  apply mul_nonneg
  · apply zpow_nonneg
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have : (1 : ℝ) / p ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  · have hnu : (nu_p p J : ℝ) ≤ p := by exact_mod_cast ssr4_nu_le J hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [sub_nonneg, div_le_one hp0]
    exact hnu

private theorem ssr4_fac_eq_pow (J : Finset ℤ) {p : ℕ} (hp : p.Prime) :
    ssr4_fac J p
      = ((p : ℝ) / ((p : ℝ) - 1)) ^ J.card * (1 - (nu_p p J : ℝ) / (p : ℝ)) := by
  unfold ssr4_fac
  congr 1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (1 : ℝ) - 1 / p = ((p : ℝ) - 1) / p := by field_simp
  rw [h1, zpow_neg, zpow_natCast, ← inv_pow, inv_div]

private theorem ssr4_fac_le (J : Finset ℤ) {p : ℕ} (hp : p.Prime)
    (hJ : J.Nonempty) :
    ssr4_fac J p ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ (J.card - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hnu1 : 1 ≤ nu_p p J := by
    unfold nu_p
    rw [Finset.one_le_card]
    obtain ⟨d, hd⟩ := hJ
    exact ⟨(d : ZMod p), Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
  have hfactor : (1 - (nu_p p J : ℝ) / (p : ℝ)) ≤ ((p : ℝ) - 1) / p := by
    have hnu : (1 : ℝ) ≤ nu_p p J := by exact_mod_cast hnu1
    rw [le_div_iff₀ hp0]
    have heq : (1 - (nu_p p J : ℝ) / p) * p = p - nu_p p J := by
      field_simp
    rw [heq]
    linarith
  have hpow_nonneg : 0 ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ J.card :=
    pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  rw [ssr4_fac_eq_pow J hp]
  calc ((p : ℝ) / ((p : ℝ) - 1)) ^ J.card * (1 - (nu_p p J : ℝ) / (p : ℝ))
      ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ J.card * (((p : ℝ) - 1) / p) :=
        mul_le_mul_of_nonneg_left hfactor hpow_nonneg
    _ = ((p : ℝ) / ((p : ℝ) - 1)) ^ (J.card - 1) := by
        have hcard : 1 ≤ J.card := Finset.card_pos.mpr hJ
        conv_lhs => rw [show J.card = (J.card - 1) + 1 by omega, pow_succ]
        rw [mul_assoc, show ((p : ℝ) / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / p) = 1 by
          field_simp
          exact div_self (by linarith), mul_one]

private theorem ssr4_nu_eq_card_of_lt {J : Finset ℤ} {h p : ℕ}
    (hJ : ∀ d ∈ J, 1 ≤ d ∧ d ≤ (h : ℤ)) (hp : h < p) :
    nu_p p J = J.card := by
  unfold nu_p
  rw [Finset.card_image_of_injOn]
  intro d1 hd1 d2 hd2 hcast
  have h1 := hJ d1 hd1
  have h2 := hJ d2 hd2
  have hdvd : (p : ℤ) ∣ d2 - d1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub d1 d2 p).mp hcast
  have hAbs : |d2 - d1| < (p : ℤ) := by
    rw [abs_lt]
    have hhp : (h : ℤ) < p := by exact_mod_cast hp
    constructor <;> omega
  have hzero : d2 - d1 = 0 := by
    by_contra hne
    obtain ⟨c, hc⟩ := hdvd
    have hcne : c ≠ 0 := by
      rintro rfl
      simp at hc
      exact hne hc
    rw [hc, abs_mul] at hAbs
    have hp_abs : |(p : ℤ)| = (p : ℤ) := abs_of_nonneg (by exact_mod_cast Nat.zero_le p)
    rw [hp_abs] at hAbs
    have hc1 : 1 ≤ |c| := by
      by_cases h : 0 ≤ c
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg (by omega)]; omega
    have hppos : (0 : ℤ) < p := by
      have : 0 < p := by omega
      exact_mod_cast this
    nlinarith
  omega

private theorem ssr4_fac_close {J : Finset ℤ} {p : ℕ} (hp : p.Prime)
    (hnu : nu_p p J = J.card) (hj : J.card ≤ 4) :
    1 - 16 / (p : ℝ) ^ 2 ≤ ssr4_fac J p ∧ ssr4_fac J p ≤ 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hjp : J.card ≤ p := hnu ▸ ssr4_nu_le J hp
  have hjpR : (J.card : ℝ) ≤ p := by exact_mod_cast hjp
  have hjR : (J.card : ℝ) ≤ 4 := by exact_mod_cast hj
  have hnum_nonneg : 0 ≤ 1 - (J.card : ℝ) / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hjpR
  constructor
  · -- lower bound via Bernoulli for (p/(p-1))^j ≥ 1 + j/p
    rw [ssr4_fac_eq_pow J hp, hnu]
    have hbern : 1 + (J.card : ℝ) / p ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ J.card := by
      have h := one_add_mul_le_pow (a := 1 / ((p : ℝ) - 1)) (by
        have hnn : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
          div_nonneg zero_le_one (by linarith)
        linarith) J.card
      have hbase : (1 : ℝ) + 1 / ((p : ℝ) - 1) = p / (p - 1) := by
        rw [eq_div_iff (by linarith : ((p : ℝ) - 1) ≠ 0), add_mul, one_mul,
          div_mul_cancel₀ 1 (by linarith : ((p : ℝ) - 1) ≠ 0)]
        ring
      rw [hbase] at h
      refine le_trans ?_ h
      have hle : (J.card : ℝ) / p ≤ J.card * (1 / ((p : ℝ) - 1)) := by
        rw [div_eq_mul_one_div]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    calc 1 - 16 / (p : ℝ) ^ 2
        ≤ 1 - ((J.card : ℝ) / p) ^ 2 := by
          have : ((J.card : ℝ) / p) ^ 2 ≤ 16 / (p : ℝ) ^ 2 := by
            rw [div_pow, div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < p ^ 2)]
            nlinarith [hjR, Nat.cast_nonneg (α := ℝ) J.card]
          linarith
      _ = (1 + (J.card : ℝ) / p) * (1 - (J.card : ℝ) / p) := by ring
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ J.card * (1 - (J.card : ℝ) / p) :=
          mul_le_mul_of_nonneg_right hbern hnum_nonneg
  · -- upper bound via Bernoulli for (1 - 1/p)^j ≥ 1 - j/p
    have hfac : ssr4_fac J p
        = (1 - (J.card : ℝ) / p) / (1 - (1 : ℝ) / p) ^ J.card := by
      unfold ssr4_fac
      rw [hnu, zpow_neg, zpow_natCast, div_eq_mul_inv]
      ring
    rw [hfac, div_le_one (pow_pos (by
      rw [sub_pos, div_lt_one hp0]; linarith) _)]
    have h := one_add_mul_le_pow (a := -(1 / (p : ℝ))) (by
      have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one hp0]; linarith
      linarith) J.card
    have hbase : (1 : ℝ) + -(1 / p) = 1 - 1 / p := by ring
    rw [hbase] at h
    have : (J.card : ℝ) * -(1 / p) = -((J.card : ℝ) / p) := by ring
    rw [this] at h
    linarith

/-- Elementary product bound avoiding Mertens. -/
private theorem ssr4_prod_p_div_le (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (s.card : ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hmax a h)
    have ha2 : 2 ≤ a := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have ih' := ih hs'
    have hcard_le : s.card ≤ a - 2 := by
      have hsub : s ⊆ Finset.Icc 2 (a - 1) := by
        intro p hp
        rw [Finset.mem_Icc]
        exact ⟨hs' p hp, by have := hmax p hp; omega⟩
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha2
    have hcardR : (s.card : ℝ) + 2 ≤ a := by
      have : s.card + 2 ≤ a := by omega
      exact_mod_cast this
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    have hfactor : (a : ℝ) / (a - 1) ≤ ((s.card : ℝ) + 2) / ((s.card : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [hcardR, Nat.cast_nonneg (α := ℝ) s.card]
    have hprod_nonneg : 0 ≤ ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg (fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hs' p hp
        exact div_nonneg (by linarith) (by linarith))
    calc (a : ℝ) / (a - 1) * ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1))
        ≤ (((s.card : ℝ) + 2) / ((s.card : ℝ) + 1)) * ((s.card : ℝ) + 1) :=
          mul_le_mul hfactor ih' hprod_nonneg (by positivity)
      _ = (s.card : ℝ) + 2 := by
          field_simp
      _ ≤ (s.card : ℝ) + 1 + 1 := by linarith

private theorem ssr4_Sg_le {J : Finset ℤ} {h q : ℕ} (hh : 2 ≤ h)
    (hJ : ∀ d ∈ J, 1 ≤ d ∧ d ≤ (h : ℤ)) (hcard : J.card ≤ 4) :
    Sg_q J q ≤ (18 * (1 + Real.log h)) ^ (J.card - 1) := by
  have hlog : 0 ≤ Real.log h := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ h)
  have hbase_nonneg : 0 ≤ 18 * (1 + Real.log h) := by positivity
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · simp [Sg_q, ssr4_fac, nu_p]
  set bad := q.primeFactors.filter (fun p => nu_p p J < J.card) with hbad
  have hsplit : Sg_q J q
      = (∏ p ∈ bad, ssr4_fac J p)
        * ∏ p ∈ q.primeFactors.filter (fun p => ¬ nu_p p J < J.card),
            ssr4_fac J p := by
    rw [ssr4_Sg_q_eq, hbad]
    exact (Finset.prod_filter_mul_prod_filter_not q.primeFactors
      (fun p => nu_p p J < J.card) (ssr4_fac J)).symm
  have hgood_le_one : (∏ p ∈ q.primeFactors.filter
        (fun p => ¬ nu_p p J < J.card), ssr4_fac J p) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p hp
      exact ssr4_fac_nonneg J (Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp hp).1)
    · intro p hp
      have hpprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hnu_eq : nu_p p J = J.card := by
        have hle : nu_p p J ≤ J.card := by
          unfold nu_p
          exact Finset.card_image_le
        have hnot := (Finset.mem_filter.mp hp).2
        omega
      exact (ssr4_fac_close hpprime hnu_eq hcard).2
  have hgood_nonneg : 0 ≤ ∏ p ∈ q.primeFactors.filter
        (fun p => ¬ nu_p p J < J.card), ssr4_fac J p :=
    Finset.prod_nonneg (fun p hp => ssr4_fac_nonneg J
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  -- Bound on the number of bad primes.
  have hbad_card : (bad.card : ℝ) + 1 ≤ 18 * (1 + Real.log h) := by
    -- Δ = product of differences
    set Δ : ℕ := ∏ p ∈ J.sigma (fun a => J.erase a), (p.1 - p.2).natAbs with hΔ
    have hΔne : Δ ≠ 0 := by
      rw [hΔ, Finset.prod_ne_zero_iff]
      intro p hp
      rw [Finset.mem_sigma] at hp
      have hne : p.1 ≠ p.2 := by
        have := (Finset.mem_erase.mp hp.2).1
        exact fun h => this h.symm
      simp [sub_ne_zero.mpr hne]
    have hΔle : Δ ≤ h ^ 12 := by
      have hfactor_le : ∀ p ∈ J.sigma (fun a => J.erase a),
          (p.1 - p.2).natAbs ≤ h := by
        intro p hp
        rw [Finset.mem_sigma] at hp
        have h1 := hJ p.1 hp.1
        have h2 := hJ p.2 (Finset.mem_erase.mp hp.2).2
        have hAbs : |p.1 - p.2| ≤ (h : ℤ) := by
          rw [abs_le]
          constructor <;> omega
        have : (p.1 - p.2).natAbs ≤ h := by
          have h3 : ((p.1 - p.2).natAbs : ℤ) ≤ (h : ℤ) := by
            rw [Int.natCast_natAbs]
            exact hAbs
          exact_mod_cast h3
        exact this
      have hsigma_card : (J.sigma (fun a => J.erase a)).card ≤ 12 := by
        rw [Finset.card_sigma]
        have : ∑ a ∈ J, (J.erase a).card ≤ ∑ _a ∈ J, 3 := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Finset.card_erase_of_mem ha]
          omega
        refine le_trans this ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have : (J.card : ℝ) ≤ 4 := by exact_mod_cast hcard
        have hcard_nat : J.card * 3 ≤ 12 := by omega
        exact_mod_cast hcard_nat
      calc Δ ≤ h ^ (J.sigma (fun a => J.erase a)).card :=
            Finset.prod_le_pow_card _ _ _ hfactor_le
        _ ≤ h ^ 12 := Nat.pow_le_pow_right (by omega) hsigma_card
    have hbad_sub : bad ⊆ Δ.primeFactors := by
      intro p hp
      rw [hbad, Finset.mem_filter] at hp
      have hpprime := Nat.prime_of_mem_primeFactors hp.1
      -- p divides some difference
      have hex : ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ (a : ZMod p) = (b : ZMod p) := by
        by_contra hcon
        push_neg at hcon
        have hinj : Set.InjOn (fun d : ℤ => (d : ZMod p)) J := by
          intro a ha b hb hab
          by_contra hne
          exact hcon a ha b hb hne hab
        have hnu : nu_p p J = J.card := by
          unfold nu_p
          exact Finset.card_image_of_injOn hinj
        omega
      obtain ⟨a, ha, b, hb, hne, hcast⟩ := hex
      have hdvd_diff : p ∣ (a - b).natAbs := by
        have hdvd : (p : ℤ) ∣ b - a :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp hcast
        obtain ⟨c, hc⟩ := hdvd
        use c.natAbs
        have : (a - b).natAbs = (b - a).natAbs := by
          rw [show a - b = -(b - a) by ring, Int.natAbs_neg]
        rw [this, hc, Int.natAbs_mul, Int.natAbs_natCast]
      have hdvd_Δ : p ∣ Δ := by
        apply dvd_trans hdvd_diff
        rw [hΔ]
        exact Finset.dvd_prod_of_mem
          (fun p : Σ _ : ℤ, ℤ => (p.1 - p.2).natAbs)
          (show (⟨a, b⟩ : Σ _ : ℤ, ℤ) ∈ J.sigma (fun a => J.erase a) from
            Finset.mem_sigma.mpr ⟨ha, Finset.mem_erase.mpr ⟨fun h => hne h.symm, hb⟩⟩)
      exact Nat.mem_primeFactors.mpr ⟨hpprime, hdvd_Δ, hΔne⟩
    have hprod_dvd : (∏ p ∈ bad, p) ∣ Δ :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hbad_sub).trans
        (Nat.prod_primeFactors_dvd Δ)
    have hprod_le : ∏ p ∈ bad, p ≤ h ^ 12 :=
      le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hΔne) hprod_dvd) hΔle
    have hpow_le : 2 ^ bad.card ≤ h ^ 12 := by
      refine le_trans ?_ hprod_le
      calc 2 ^ bad.card = ∏ _p ∈ bad, 2 := by
              rw [Finset.prod_const]
        _ ≤ ∏ p ∈ bad, p := by
              apply Finset.prod_le_prod
              intro p hp
              have hpprime := Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp (hbad ▸ hp)).1
              exact hpprime.two_le
    -- Take logarithms.
    have hlog_ineq : (bad.card : ℝ) * Real.log 2 ≤ 12 * Real.log h := by
      have h1 : Real.log ((2 : ℝ) ^ bad.card) ≤ Real.log ((h : ℝ) ^ 12) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast hpow_le
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      convert h1 using 1 <;> ring
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hcard_nonneg : (0 : ℝ) ≤ bad.card := Nat.cast_nonneg _
    nlinarith [hlog_ineq, hlog2, hlog, hcard_nonneg]
  have hbad_prod_le : (∏ p ∈ bad, ssr4_fac J p)
      ≤ (18 * (1 + Real.log h)) ^ (J.card - 1) := by
    calc (∏ p ∈ bad, ssr4_fac J p)
        ≤ ∏ p ∈ bad, ((p : ℝ) / ((p : ℝ) - 1)) ^ (J.card - 1) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            exact ssr4_fac_nonneg J (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp (hbad ▸ hp)).1)
          · intro p hp
            exact ssr4_fac_le J (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp (hbad ▸ hp)).1) hJne
      _ = (∏ p ∈ bad, ((p : ℝ) / ((p : ℝ) - 1))) ^ (J.card - 1) := by
          rw [Finset.prod_pow]
      _ ≤ ((bad.card : ℝ) + 1) ^ (J.card - 1) := by
          apply pow_le_pow_left₀
          · apply Finset.prod_nonneg
            intro p hp
            have hpprime := Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp (hbad ▸ hp)).1
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
            exact div_nonneg (by linarith) (by linarith)
          · apply ssr4_prod_p_div_le
            intro p hp
            exact (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp (hbad ▸ hp)).1).two_le
      _ ≤ (18 * (1 + Real.log h)) ^ (J.card - 1) :=
          pow_le_pow_left₀ (by positivity) hbad_card _
  rw [hsplit]
  calc (∏ p ∈ bad, ssr4_fac J p)
        * ∏ p ∈ q.primeFactors.filter (fun p => ¬ nu_p p J < J.card),
            ssr4_fac J p
      ≤ (18 * (1 + Real.log h)) ^ (J.card - 1) * 1 :=
        mul_le_mul hbad_prod_le hgood_le_one hgood_nonneg
          (pow_nonneg hbase_nonneg _)
    _ = (18 * (1 + Real.log h)) ^ (J.card - 1) := mul_one _

private theorem ssr4_prod_one_sub_ge (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    have hax := ha x (Finset.mem_insert_self x s)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => (ha i (Finset.mem_insert_of_mem hi)).1)
    calc 1 - (a x + ∑ i ∈ s, a i)
        ≤ (1 - a x) * (1 - ∑ i ∈ s, a i) := by
          have : 0 ≤ a x * ∑ i ∈ s, a i := mul_nonneg hax.1 hsum_nonneg
          nlinarith
      _ ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)

private theorem ssr4_sum_inv_sq_le (s : Finset ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hs : ∀ n ∈ s, N < n) :
    ∑ n ∈ s, 1 / (n : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Nat.cast_pos.mpr (by omega : 0 < N)]
  set M := s.max' hne with hM
  have hNM : N < M := hs M (Finset.max'_mem s hne)
  have hsub : s ⊆ Finset.Ico (N + 1) (M + 1) := by
    intro n hn
    rw [Finset.mem_Ico]
    exact ⟨by have := hs n hn; omega,
      by have := Finset.le_max' s n hn; omega⟩
  calc ∑ n ∈ s, 1 / (n : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.Ico (N + 1) (M + 1), 1 / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => by positivity)
    _ = ∑ i ∈ Finset.Ico N M, 1 / ((i : ℝ) + 1) ^ 2 := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
        have hcard : M + 1 - (N + 1) = M - N := by omega
        rw [hcard]
        apply Finset.sum_congr rfl
        intro i _
        push_cast
        ring_nf
    _ ≤ ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_Ico] at hi
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
        have h1 : 1 / ((i : ℝ) + 1) ^ 2 ≤ 1 / ((i : ℝ) * ((i : ℝ) + 1)) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        have h2 : 1 / ((i : ℝ) * ((i : ℝ) + 1))
            = 1 / (i : ℝ) - 1 / ((i : ℝ) + 1) := by
          field_simp
          ring
        rwa [h2] at h1
    _ = 1 / (N : ℝ) - 1 / (M : ℝ) := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hterm : ∀ i ∈ Finset.range (M - N),
            (1 / ((N + i : ℕ) : ℝ) - 1 / (((N + i : ℕ) : ℝ) + 1))
              = (-(1 / ((N + (i + 1) : ℕ) : ℝ))) - (-(1 / ((N + i : ℕ) : ℝ))) := by
          intro i _
          push_cast
          ring_nf
        rw [Finset.sum_congr rfl hterm,
          Finset.sum_range_sub (fun j : ℕ => -(1 / ((N + j : ℕ) : ℝ))) (M - N)]
        have hNM' : N + (M - N) = M := by omega
        rw [hNM']
        simp
        ring
    _ ≤ 1 / (N : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
        linarith

private theorem ssr4_primeFactors_truncMod (q h : ℕ) :
    (truncMod q h).primeFactors = q.primeFactors.filter (fun p => p ≤ h ^ 5) := by
  unfold truncMod
  exact primeFactors_prod_subset (Finset.filter_subset _ _)

private theorem ssr4_Sg_diff_le {J : Finset ℤ} {h q : ℕ} (hh : 2 ≤ h)
    (hJ : ∀ d ∈ J, 1 ≤ d ∧ d ≤ (h : ℤ)) (hcard : J.card ≤ 4) :
    |Sg_q J q - Sg_q J (truncMod q h)|
      ≤ 16 / (h : ℝ) ^ 5 * (18 * (1 + Real.log h)) ^ (J.card - 1) := by
  have hlog : 0 ≤ Real.log h := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ h)
  set T : ℝ := ∏ p ∈ q.primeFactors.filter (fun p => h ^ 5 < p), ssr4_fac J p with hT
  have hsplit : Sg_q J q = Sg_q J (truncMod q h) * T := by
    rw [ssr4_Sg_q_eq, ssr4_Sg_q_eq, ssr4_primeFactors_truncMod, hT]
    have hprod := Finset.prod_filter_mul_prod_filter_not q.primeFactors
      (fun p => p ≤ h ^ 5) (ssr4_fac J)
    have hfilter_eq : q.primeFactors.filter (fun p => ¬ p ≤ h ^ 5)
        = q.primeFactors.filter (fun p => h ^ 5 < p) := by
      ext p
      simp [not_le]
    rw [hfilter_eq] at hprod
    exact hprod.symm
  have htail_prime : ∀ p ∈ q.primeFactors.filter (fun p => h ^ 5 < p),
      p.Prime ∧ h < p := by
    intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨Nat.prime_of_mem_primeFactors hp.1, ?_⟩
    have h5 : h < h ^ 5 := by
      calc h = h ^ 1 := (pow_one h).symm
        _ < h ^ 5 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    omega
  have hT_le_one : T ≤ 1 := by
    rw [hT]
    apply Finset.prod_le_one₀
    · intro p hp
      exact ssr4_fac_nonneg J (htail_prime p hp).1
    · intro p hp
      have hp' := htail_prime p hp
      exact (ssr4_fac_close hp'.1 (ssr4_nu_eq_card_of_lt hJ hp'.2) hcard).2
  have hT_ge : 1 - 16 / (h : ℝ) ^ 5 ≤ T := by
    have h1 : (∏ p ∈ q.primeFactors.filter (fun p => h ^ 5 < p),
          (1 - 16 / (p : ℝ) ^ 2)) ≤ T := by
      rw [hT]
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp' := htail_prime p hp
        have hp32 : (32 : ℝ) ≤ p := by
          have : 32 ≤ p := by
            have h5 : 32 ≤ h ^ 5 := by
              calc (32 : ℕ) = 2 ^ 5 := by norm_num
                _ ≤ h ^ 5 := Nat.pow_le_pow_left hh 5
            have := (Finset.mem_filter.mp hp).2
            omega
          exact_mod_cast this
        have : 16 / (p : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
        linarith
      · intro p hp
        have hp' := htail_prime p hp
        exact (ssr4_fac_close hp'.1 (ssr4_nu_eq_card_of_lt hJ hp'.2) hcard).1
    have h2 : 1 - ∑ p ∈ q.primeFactors.filter (fun p => h ^ 5 < p),
          16 / (p : ℝ) ^ 2
        ≤ ∏ p ∈ q.primeFactors.filter (fun p => h ^ 5 < p),
            (1 - 16 / (p : ℝ) ^ 2) := by
      apply ssr4_prod_one_sub_ge
      intro p hp
      have hp' := htail_prime p hp
      have hp32 : (32 : ℝ) ≤ p := by
        have h32 : 32 ≤ p := by
          have h5 : 32 ≤ h ^ 5 := by
            calc (32 : ℕ) = 2 ^ 5 := by norm_num
              _ ≤ h ^ 5 := Nat.pow_le_pow_left hh 5
          have := (Finset.mem_filter.mp hp).2
          omega
        exact_mod_cast h32
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        nlinarith
    have h3 : ∑ p ∈ q.primeFactors.filter (fun p => h ^ 5 < p),
          16 / (p : ℝ) ^ 2 ≤ 16 / (h : ℝ) ^ 5 := by
      have hsum : ∑ p ∈ q.primeFactors.filter (fun p => h ^ 5 < p),
            16 / (p : ℝ) ^ 2
          = 16 * ∑ p ∈ q.primeFactors.filter (fun p => h ^ 5 < p),
              1 / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      rw [hsum]
      have hle := ssr4_sum_inv_sq_le
        (q.primeFactors.filter (fun p => h ^ 5 < p))
        (N := h ^ 5) (Nat.one_le_pow 5 h (by omega))
        (fun p hp => (Finset.mem_filter.mp hp).2)
      have h16 : (16 : ℝ) * (1 / ((h ^ 5 : ℕ) : ℝ)) = 16 / (h : ℝ) ^ 5 := by
        push_cast
        ring
      calc 16 * ∑ p ∈ q.primeFactors.filter (fun p => h ^ 5 < p),
              1 / (p : ℝ) ^ 2
          ≤ 16 * (1 / ((h ^ 5 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by norm_num)
        _ = 16 / (h : ℝ) ^ 5 := h16
    linarith
  have hSg_nonneg : 0 ≤ Sg_q J (truncMod q h) := by
    rw [ssr4_Sg_q_eq]
    apply Finset.prod_nonneg
    intro p hp
    exact ssr4_fac_nonneg J (Nat.prime_of_mem_primeFactors hp)
  have hSg_le : Sg_q J (truncMod q h)
      ≤ (18 * (1 + Real.log h)) ^ (J.card - 1) :=
    ssr4_Sg_le hh hJ hcard
  have hbound_nonneg : 0 ≤ (18 * (1 + Real.log h)) ^ (J.card - 1) :=
    pow_nonneg (by positivity) _
  have hdiff : Sg_q J q - Sg_q J (truncMod q h)
      = Sg_q J (truncMod q h) * (T - 1) := by
    rw [hsplit]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hSg_nonneg]
  have hT_abs : |T - 1| ≤ 16 / (h : ℝ) ^ 5 := by
    rw [abs_le]
    constructor <;> linarith [hT_le_one, hT_ge,
      show (0 : ℝ) ≤ 16 / (h : ℝ) ^ 5 by positivity]
  calc Sg_q J (truncMod q h) * |T - 1|
      ≤ (18 * (1 + Real.log h)) ^ (J.card - 1) * (16 / (h : ℝ) ^ 5) :=
        mul_le_mul hSg_le hT_abs (abs_nonneg _) hbound_nonneg
    _ = 16 / (h : ℝ) ^ 5 * (18 * (1 + Real.log h)) ^ (J.card - 1) := by ring

private theorem ssr4_primeFactors_primorial (y : ℕ) :
    (primorial y).primeFactors = (Finset.Icc 1 y).filter Nat.Prime := by
  unfold primorial
  apply Nat.primeFactors_prod
  intro p hp
  exact (Finset.mem_filter.mp hp).2

private theorem ssr4_truncMod_primorial {y h : ℕ} (hy : h ^ 5 ≤ y) :
    truncMod (primorial y) h = primorial (h ^ 5) := by
  unfold truncMod
  rw [ssr4_primeFactors_primorial]
  unfold primorial
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, hp⟩, hle⟩; exact ⟨⟨h1, hle⟩, hp⟩
  · rintro ⟨⟨h1, hle⟩, hp⟩; exact ⟨⟨⟨h1, le_trans hle hy⟩, hp⟩, hle⟩

/-- `Sg_q J 1 = 1`: the product over the prime factors of `1` is empty. -/

private theorem ssr4_Sg_q_one (J : Finset ℤ) : Sg_q J 1 = 1 := by
  unfold Sg_q
  simp

private theorem ssr4_Sg0_q_one {D : Finset ℤ} (hD : D.Nonempty) : Sg0_q D 1 = 0 := by
  unfold Sg0_q
  simp only [ssr4_Sg_q_one, mul_one]
  have hfact : ∀ J ∈ D.powerset,
      (-1 : ℝ) ^ (D.card - J.card) = (-1 : ℝ) ^ D.card * (-1 : ℝ) ^ J.card := by
    intro J hJ
    have hsub : J ⊆ D := Finset.mem_powerset.mp hJ
    have hcard : J.card ≤ D.card := Finset.card_le_card hsub
    have hpar : (-1 : ℝ) ^ (D.card - J.card) = (-1 : ℝ) ^ (D.card + J.card) := by
      rw [show D.card + J.card = (D.card - J.card) + 2 * J.card by omega, pow_add, pow_mul]
      simp
    rw [hpar, pow_add]
  rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum]
  have hsum : ∑ J ∈ D.powerset, (-1 : ℝ) ^ J.card = 0 := by
    have h := Finset.prod_one_add (s := D) (f := fun _ : ℤ => (-1 : ℝ))
    simp only [Finset.prod_const] at h
    rw [← h]
    simp [Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr hD)]
  rw [hsum, mul_zero]

private theorem ssr4_R_q_one {k h : ℕ} (hk : 1 ≤ k) : R_q k h 1 = 0 := by
  unfold R_q
  apply Finset.sum_eq_zero
  intro d _
  apply ssr4_Sg0_q_one
  refine ⟨d ⟨0, hk⟩, ?_⟩
  simp

/-! ### The first bound: number of tuples and the numerical constant -/


private theorem ssr4_distinctTuples_card_le (k h : ℕ) :
    (distinctTuples k h).card ≤ h ^ k := by
  unfold distinctTuples
  calc ((Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ))).filter
        Function.Injective).card
      ≤ (Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ))).card :=
        Finset.card_filter_le _ _
    _ = h ^ k := by
        rw [Fintype.card_piFinset_const]
        congr 1
        simp

private theorem ssr4_numeric {h k : ℕ} (hh : 2 ≤ h) (hk : k ≤ 4) :
    (h : ℝ) ^ k * ((2 : ℝ) ^ k * (16 / (h : ℝ) ^ 5 *
        (18 * (1 + Real.log h)) ^ (k - 1)))
      ≤ (16 * 2 ^ 4 * 18 ^ 3) * (h : ℝ) ^ ((k : ℤ) - 5) * (1 + Real.log h) ^ (k - 1) := by
  have hhpos : (0 : ℝ) < h := by exact_mod_cast lt_of_lt_of_le (by norm_num) hh
  have hL : (1 : ℝ) ≤ 1 + Real.log h := by
    have : 0 < Real.log (h : ℝ) :=
      Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num) hh)
    linarith
  have hzpow : (h : ℝ) ^ ((k : ℤ) - 5) = (h : ℝ) ^ k / (h : ℝ) ^ 5 := by
    rw [show ((k : ℤ) - 5) = (k : ℤ) - ((5 : ℕ) : ℤ) by norm_num,
      zpow_sub₀ hhpos.ne', zpow_natCast, zpow_natCast]
  have h18 : (18 : ℝ) ^ (k - 1) ≤ 18 ^ 3 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ 4 :=
    pow_le_pow_right₀ (by norm_num) hk
  rw [hzpow, mul_pow]
  have hA : (0 : ℝ) ≤ 16 * ((h : ℝ) ^ k / (h : ℝ) ^ 5) := by positivity
  have heqL : (h : ℝ) ^ k * ((2 : ℝ) ^ k * (16 / (h : ℝ) ^ 5 *
        (18 ^ (k - 1) * (1 + Real.log h) ^ (k - 1))))
      = (16 * ((h : ℝ) ^ k / (h : ℝ) ^ 5)) *
        ((2 : ℝ) ^ k * (18 ^ (k - 1) * (1 + Real.log h) ^ (k - 1))) := by
    field_simp
  have heqR : (16 * 2 ^ 4 * 18 ^ 3) * ((h : ℝ) ^ k / (h : ℝ) ^ 5) *
        (1 + Real.log h) ^ (k - 1)
      = (16 * ((h : ℝ) ^ k / (h : ℝ) ^ 5)) *
        ((2 : ℝ) ^ 4 * (18 ^ 3 * (1 + Real.log h) ^ (k - 1))) := by ring
  rw [heqL, heqR]
  apply mul_le_mul_of_nonneg_left _ hA
  apply mul_le_mul h2 _ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right h18 (pow_nonneg (by linarith) _)

/-- First bound of `lem_trunc` with `C = 16 * 2^4 * 18^3`, for every `q`
(no squarefreeness needed); the bad primes are counted in the proof of `ssr4_Sg_le`. -/

private theorem ssr4_R_trunc_le {h k : ℕ} (hh : 2 ≤ h) (hk : k ≤ 4) (q : ℕ) :
    |R_q k h q - R_q k h (truncMod q h)| ≤
      (16 * 2 ^ 4 * 18 ^ 3) * (h : ℝ) ^ ((k : ℤ) - 5) * (1 + Real.log h) ^ (k - 1) := by
  have hL : (1 : ℝ) ≤ 18 * (1 + Real.log h) := by
    have hlog : 0 ≤ Real.log (h : ℝ) :=
      Real.log_nonneg (by exact_mod_cast le_trans (by norm_num) hh)
    linarith
  have hconst_nonneg : (0:ℝ) ≤ 16 / (h : ℝ) ^ 5 * (18 * (1 + Real.log h)) ^ (k - 1) := by
    apply mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  -- per-tuple bound
  have htuple : ∀ d ∈ distinctTuples k h,
      |Sg0_q (Finset.univ.image d) q - Sg0_q (Finset.univ.image d) (truncMod q h)|
        ≤ (2 : ℝ) ^ k * (16 / (h : ℝ) ^ 5 * (18 * (1 + Real.log h)) ^ (k - 1)) := by
    intro d hd
    have hd' : d ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ))
        ∧ Function.Injective d := by
      have := hd
      unfold distinctTuples at this
      exact Finset.mem_filter.mp this
    have hdmem : ∀ i, d i ∈ Finset.Icc (1 : ℤ) (h : ℤ) :=
      Fintype.mem_piFinset.mp hd'.1
    set D := Finset.univ.image d with hD
    have hDsub : D ⊆ Finset.Icc (1 : ℤ) (h : ℤ) := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hdmem i
    have hDcard : D.card = k := by
      rw [hD, Finset.card_image_of_injective _ hd'.2, Finset.card_univ, Fintype.card_fin]
    have hdiff : Sg0_q D q - Sg0_q D (truncMod q h)
        = ∑ J ∈ D.powerset, (-1 : ℝ) ^ (D.card - J.card) *
            (Sg_q J q - Sg_q J (truncMod q h)) := by
      unfold Sg0_q
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun J _ => by ring
    calc |Sg0_q D q - Sg0_q D (truncMod q h)|
        ≤ ∑ J ∈ D.powerset, |(-1 : ℝ) ^ (D.card - J.card) *
            (Sg_q J q - Sg_q J (truncMod q h))| := by
          rw [hdiff]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _J ∈ D.powerset,
            16 / (h : ℝ) ^ 5 * (18 * (1 + Real.log h)) ^ (k - 1) := by
          apply Finset.sum_le_sum
          intro J hJ
          have hJsubD : J ⊆ D := Finset.mem_powerset.mp hJ
          have hJsub : J ⊆ Finset.Icc (1 : ℤ) (h : ℤ) := subset_trans hJsubD hDsub
          have hJcard_le : J.card ≤ k := by
            calc J.card ≤ D.card := Finset.card_le_card hJsubD
              _ = k := hDcard
          have hJcard : J.card ≤ 4 := le_trans hJcard_le hk
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact le_trans (ssr4_Sg_diff_le hh
              (fun d hd => Finset.mem_Icc.mp (hJsub hd)) hJcard)
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hL (Nat.sub_le_sub_right hJcard_le 1)) (by positivity))
      _ = (2 : ℝ) ^ k * (16 / (h : ℝ) ^ 5 * (18 * (1 + Real.log h)) ^ (k - 1)) := by
          rw [Finset.sum_const, Finset.card_powerset, hDcard, nsmul_eq_mul]
          push_cast
          ring
  calc |R_q k h q - R_q k h (truncMod q h)|
      ≤ ∑ d ∈ distinctTuples k h,
          |Sg0_q (Finset.univ.image d) q
            - Sg0_q (Finset.univ.image d) (truncMod q h)| := by
        unfold R_q
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ distinctTuples k h,
          (2 : ℝ) ^ k * (16 / (h : ℝ) ^ 5 * (18 * (1 + Real.log h)) ^ (k - 1)) :=
        Finset.sum_le_sum htuple
    _ = ((distinctTuples k h).card : ℝ) *
          ((2 : ℝ) ^ k * (16 / (h : ℝ) ^ 5 * (18 * (1 + Real.log h)) ^ (k - 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (h : ℝ) ^ k *
          ((2 : ℝ) ^ k * (16 / (h : ℝ) ^ 5 * (18 * (1 + Real.log h)) ^ (k - 1))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard := ssr4_distinctTuples_card_le k h
        calc ((distinctTuples k h).card : ℝ) ≤ ((h ^ k : ℕ) : ℝ) := by exact_mod_cast hcard
          _ = (h : ℝ) ^ k := by push_cast; ring
    _ ≤ (16 * 2 ^ 4 * 18 ^ 3) * (h : ℝ) ^ ((k : ℤ) - 5) *
          (1 + Real.log h) ^ (k - 1) := ssr4_numeric hh hk


/-! ### Limit: `Sg_q J (primorial y) → Sg_full J`, hence the bound for `R_full` -/


private theorem ssr4_fac_sub_one_abs_le {J : Finset ℤ} {h p : ℕ} (hp : p.Prime)
    (hJ : J ⊆ Finset.Icc (1 : ℤ) (h : ℤ)) (hcard : J.card ≤ 4) :
    |ssr4_fac J p - 1| ≤ (16 + 8 * (h : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hppos : (0 : ℝ) < p := by linarith
  by_cases hph : h < p
  · have hb := ssr4_fac_close hp
      (ssr4_nu_eq_card_of_lt (fun d hd => Finset.mem_Icc.mp (hJ hd)) hph) hcard
    have h1 : |ssr4_fac J p - 1| ≤ 16 / (p : ℝ) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hb.1, hb.2,
        show (0:ℝ) ≤ 16 / (p : ℝ) ^ 2 by positivity]
    refine le_trans h1 ?_
    rw [div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < (p : ℝ) ^ 2)]
    have : (0:ℝ) ≤ 8 * (h : ℝ) ^ 2 := by positivity
    linarith
  · have hph : p ≤ h := Nat.le_of_not_lt hph
    have hfac_nonneg := ssr4_fac_nonneg J hp
    have hfac_le : ssr4_fac J p ≤ 8 := by
      rcases J.eq_empty_or_nonempty with rfl | hJne
      · simp [ssr4_fac, nu_p]
      · have hratio_le : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
          rw [div_le_iff₀ (by linarith : (0:ℝ) < (p : ℝ) - 1)]
          linarith
        have hratio_nonneg : (0:ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) :=
          div_nonneg (by linarith) (by linarith)
        calc ssr4_fac J p ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ (J.card - 1) :=
              ssr4_fac_le J hp hJne
          _ ≤ (2 : ℝ) ^ (J.card - 1) :=
              pow_le_pow_left₀ hratio_nonneg hratio_le _
          _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 8 := by norm_num
    have h8 : (8 : ℝ) ≤ (16 + 8 * (h : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < (p : ℝ) ^ 2)]
      have hple : (p : ℝ) ≤ h := by exact_mod_cast hph
      have hsq : (p : ℝ) ^ 2 ≤ (h : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hple 2
      nlinarith
    rw [abs_le]
    constructor <;> linarith


private theorem ssr4_summable_fac_sub_one {J : Finset ℤ} {h : ℕ}
    (hJ : J ⊆ Finset.Icc (1 : ℤ) (h : ℤ)) (hcard : J.card ≤ 4) :
    Summable (fun p : Nat.Primes => ssr4_fac J (p : ℕ) - 1) := by
  apply Summable.of_norm_bounded
    (g := fun p : Nat.Primes => (16 + 8 * (h : ℝ) ^ 2) * ((p : ℕ) : ℝ) ^ (-2 : ℝ))
  · exact ((Nat.Primes.summable_rpow).mpr (by norm_num)).mul_left _
  · intro p
    have hp : (p : ℕ).Prime := p.prop
    have hppos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hp.pos
    have hrpow : ((p : ℕ) : ℝ) ^ (-2 : ℝ) = (((p : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hppos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hrpow, Real.norm_eq_abs, ← div_eq_mul_inv]
    exact ssr4_fac_sub_one_abs_le hp hJ hcard

private theorem ssr4_multipliable_fac {J : Finset ℤ} {h : ℕ}
    (hJ : J ⊆ Finset.Icc (1 : ℤ) (h : ℤ)) (hcard : J.card ≤ 4) :
    Multipliable (fun p : Nat.Primes => ssr4_fac J (p : ℕ)) := by
  have hsum := ssr4_summable_fac_sub_one hJ hcard
  have h := Real.multipliable_one_add_of_summable hsum
  simpa using h

private theorem ssr4_tendsto_Sg_primorial {J : Finset ℤ} {h : ℕ}
    (hJ : J ⊆ Finset.Icc (1 : ℤ) (h : ℤ)) (hcard : J.card ≤ 4) :
    Filter.Tendsto (fun y : ℕ => Sg_q J (primorial y)) Filter.atTop (nhds (Sg_full J)) := by
  have hmult := ssr4_multipliable_fac hJ hcard
  have hfull : Sg_full J = ∏' p : Nat.Primes, ssr4_fac J (p : ℕ) := rfl
  have hmult_ite : Multipliable (fun n : ℕ => if n.Prime then ssr4_fac J n else 1) :=
    (Nat.Primes.multipliable_iff_multipliable_ite (fun n => ssr4_fac J n)).mp hmult
  have hprod_eq : (∏' n : ℕ, if n.Prime then ssr4_fac J n else 1) = Sg_full J := by
    rw [← Nat.Primes.tprod_eq_tprod_ite (fun n => ssr4_fac J n), ← hfull]
  have htendsto := (hmult_ite.hasProd).tendsto_prod_nat
  rw [hprod_eq] at htendsto
  have htendsto' := htendsto.comp (Filter.tendsto_add_atTop_nat 1)
  apply Filter.Tendsto.congr _ htendsto'
  intro y
  have hset : (Finset.Icc 1 y).filter Nat.Prime
      = (Finset.range (y + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨-, hle⟩, hprime⟩; exact ⟨by omega, hprime⟩
    · rintro ⟨hlt, hprime⟩; exact ⟨⟨by have := hprime.two_le; omega, by omega⟩, hprime⟩
  show (∏ i ∈ Finset.range (y + 1), if i.Prime then ssr4_fac J i else 1)
      = Sg_q J (primorial y)
  rw [ssr4_Sg_q_eq, ssr4_primeFactors_primorial, hset, Finset.prod_filter]


private theorem ssr4_tendsto_R_primorial {k h : ℕ} (hk : k ≤ 4) :
    Filter.Tendsto (fun y : ℕ => R_q k h (primorial y)) Filter.atTop
      (nhds (R_full k h)) := by
  unfold R_q R_full Sg0_q Sg0_full
  apply tendsto_finsetSum
  intro d hd
  have hd' : d ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ))
      ∧ Function.Injective d := by
    have hdm := hd
    unfold distinctTuples at hdm
    exact Finset.mem_filter.mp hdm
  have hdmem : ∀ i, d i ∈ Finset.Icc (1 : ℤ) (h : ℤ) :=
    Fintype.mem_piFinset.mp hd'.1
  have hDsub : Finset.univ.image d ⊆ Finset.Icc (1 : ℤ) (h : ℤ) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hdmem i
  have hDcard : (Finset.univ.image d).card = k := by
    rw [Finset.card_image_of_injective _ hd'.2, Finset.card_univ, Fintype.card_fin]
  apply tendsto_finsetSum
  intro J hJ
  have hJsubD : J ⊆ Finset.univ.image d := Finset.mem_powerset.mp hJ
  have hJsub : J ⊆ Finset.Icc (1 : ℤ) (h : ℤ) := subset_trans hJsubD hDsub
  have hJcard : J.card ≤ 4 := by
    calc J.card ≤ (Finset.univ.image d).card := Finset.card_le_card hJsubD
      _ = k := hDcard
      _ ≤ 4 := hk
  exact Filter.Tendsto.const_mul _ (ssr4_tendsto_Sg_primorial hJsub hJcard)

/-- The bound for `R_full` in `lem_trunc`, obtained as `y` tends to infinity
(from the first bound applied to `q = primorial y`, `y ≥ h^5`). -/

private theorem ssr4_R_full_le {h k : ℕ} (hh : 2 ≤ h) (hk : k ≤ 4) :
    |R_full k h - R_q k h (primorial (h ^ 5))| ≤
      (16 * 2 ^ 4 * 18 ^ 3) * (h : ℝ) ^ ((k : ℤ) - 5) * (1 + Real.log h) ^ (k - 1) := by
  have htendsto : Filter.Tendsto
      (fun y : ℕ => |R_q k h (primorial y) - R_q k h (primorial (h ^ 5))|)
      Filter.atTop (nhds |R_full k h - R_q k h (primorial (h ^ 5))|) :=
    (continuous_abs.tendsto _).comp
      ((ssr4_tendsto_R_primorial hk).sub_const _)
  apply le_of_tendsto_of_tendsto htendsto tendsto_const_nhds
  refine Filter.eventually_atTop.mpr ⟨h ^ 5, fun y hy => ?_⟩
  have hfirst := ssr4_R_trunc_le hh hk (primorial y)
  rwa [ssr4_truncMod_primorial hy] at hfirst


/-! ### `lem_trunc` -/

-- \label{lem:trunc}
theorem lem_trunc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : ℕ), 2 ≤ h → ∀ (k : ℕ), k ∈ ({2, 3, 4} : Finset ℕ) →
        (∀ q : ℕ, 1 ≤ q → Squarefree q →
          |R_q k h q - R_q k h (truncMod q h)| ≤
            C * (h : ℝ) ^ ((k : ℤ) - 5) * (1 + Real.log h) ^ (k - 1)) ∧
        R_q k h 1 = 0 ∧
        |R_full k h - R_q k h (primorial (h ^ 5))| ≤
          C * (h : ℝ) ^ ((k : ℤ) - 5) * (1 + Real.log h) ^ (k - 1) := by
  refine ⟨16 * 2 ^ 4 * 18 ^ 3, by norm_num, fun h hh k hk => ?_⟩
  have hk' : k = 2 ∨ k = 3 ∨ k = 4 := by simpa using hk
  have hk4 : k ≤ 4 := by omega
  have hk1 : 1 ≤ k := by omega
  exact ⟨fun q _ _ => ssr4_R_trunc_le hh hk4 q,
    ssr4_R_q_one hk1,
    ssr4_R_full_le hh hk4⟩


/-! ## The infinite product in `Sg_full` converges -/

/-- The product over all primes that defines `Sg_full J` converges: for a set `J`
of at most four integers of `[1, h]`, the family of its factors is multipliable.
So `∏'` in `Sg_full J` is the value of a convergent product, and not the value `1`
that Lean gives to a product that does not converge. These are the sets `J` that
occur in `R_full k h` for `k ≤ 4`. -/
theorem Sg_full_multipliable {J : Finset ℤ} {h : ℕ}
    (hJ : J ⊆ Finset.Icc (1 : ℤ) (h : ℤ)) (hcard : J.card ≤ 4) :
    Multipliable (fun p : Nat.Primes =>
      (1 - (1 : ℝ) / ((p : ℕ) : ℝ)) ^ (-(J.card : ℤ)) * (1 - (nu_p p J : ℝ) / ((p : ℕ) : ℝ))) :=
  ssr4_multipliable_fac hJ hcard

/-- `Sg_full J` is the limit of the products over the primes up to `y`:
`Sg_q J (primorial y)`, where `primorial y` is the product of the primes up to `y`,
tends to `Sg_full J` as `y` tends to infinity. -/
theorem Sg_q_primorial_tendsto_Sg_full {J : Finset ℤ} {h : ℕ}
    (hJ : J ⊆ Finset.Icc (1 : ℤ) (h : ℤ)) (hcard : J.card ≤ 4) :
    Filter.Tendsto (fun y : ℕ => Sg_q J (primorial y)) Filter.atTop (nhds (Sg_full J)) :=
  ssr4_tendsto_Sg_primorial hJ hcard

end FourthMomentZ
