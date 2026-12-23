import FourthMomentZ.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.ZMod.QuotientRing

/-!
# Preliminaries (Section 2)

Contains the 5 foundational lemmas from Section 2 of `fourth_moment.tex`:
- `lem_dec` (\label{lem:dec})
- `lem_F` (\label{lem:F})
- `lem_peel` (\label{lem:peel})
- `lem_euler` (\label{lem:euler})
- `lem_rho` (\label{lem:rho})
-/

open scoped BigOperators

namespace FourthMomentZ

/-! ## Auxiliary lemmas: prime components -/

/-- The natural-number multiplier defining `primeComp`. -/
def pcCoef (q p : ℕ) : ℕ := (q / p) * (((q / p : ℕ) : ZMod p)⁻¹).val

theorem primeComp_eq (q p : ℕ) (x : ZMod q) :
    primeComp q p x = ((pcCoef q p : ℕ) : ZMod q) * x := rfl

/-- For squarefree `q` and a prime `p ∣ q`, the multiplier is `1` modulo `p`. -/
theorem pcCoef_mod_self {q p : ℕ} (hsf : Squarefree q) (hp : p ∈ q.primeFactors) :
    pcCoef q p ≡ 1 [MOD p] := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpp⟩
  have hq0 : q ≠ 0 := hsf.ne_zero
  -- p does not divide q / p
  have hnd : ¬ p ∣ q / p := by
    intro hd
    have hsq : p * p ∣ q := by
      obtain ⟨c, hc⟩ := hd
      refine ⟨c, ?_⟩
      calc q = p * (q / p) := (Nat.mul_div_cancel' hpq).symm
        _ = p * p * c := by rw [hc]; ring
    exact hpp.not_isUnit (hsf p hsq)
  have hunit : IsUnit ((q / p : ℕ) : ZMod p) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hnd).symm
  have hinv : ((q / p : ℕ) : ZMod p) * (((q / p : ℕ) : ZMod p)⁻¹) = 1 :=
    ZMod.mul_inv_of_unit _ hunit
  have hp1 : 1 < p := hpp.one_lt
  unfold pcCoef Nat.ModEq
  have hinvval : (((((q / p : ℕ) : ZMod p)⁻¹).val : ℕ) : ZMod p) = ((q / p : ℕ) : ZMod p)⁻¹ :=
    ZMod.natCast_zmod_val _
  have hprod : (((q / p) * (((q / p : ℕ) : ZMod p)⁻¹).val : ℕ) : ZMod p) = 1 := by
    push_cast
    rw [hinvval, hinv]
  have h2 := (ZMod.natCast_eq_natCast_iff' _ 1 _).mp (by rw [hprod, Nat.cast_one])
  show _ % p = 1 % p
  rw [h2, Nat.mod_eq_of_lt hp1]

theorem pcCoef_mod_other {q p p' : ℕ} (hpq : p ∣ q) (hp' : p' ∣ q) (hne : p' ≠ p)
    (hpp : p.Prime) (hpp' : p'.Prime) : pcCoef q p ≡ 0 [MOD p'] := by
  have hco : Nat.Coprime p' p := (Nat.coprime_primes hpp' hpp).mpr hne
  have hdvd : p' ∣ q / p := by
    have h1 : p' ∣ (q / p) * p := by rwa [Nat.div_mul_cancel hpq]
    exact (Nat.Coprime.dvd_of_dvd_mul_right hco) h1
  unfold pcCoef Nat.ModEq
  exact Nat.mod_eq_zero_of_dvd (hdvd.mul_right _)

theorem den_pos {q : ℕ} (hq : q ≠ 0) (x : ZMod q) : 0 < den q x := by
  unfold den
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hq))

theorem den_dvd (q : ℕ) (x : ZMod q) : den q x ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

/-- For squarefree `q`, `p ∈ q.primeFactors` divides `den q x` iff `p` does not divide `x.val`. -/
theorem prime_dvd_den_iff {q p : ℕ} [NeZero q] (hsf : Squarefree q) (hp : p ∈ q.primeFactors)
    (x : ZMod q) : p ∣ den q x ↔ ¬ p ∣ x.val := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
  have hg : Nat.gcd x.val q ∣ q := Nat.gcd_dvd_right _ _
  have hmul : den q x * Nat.gcd x.val q = q := Nat.div_mul_cancel hg
  constructor
  · intro hd hx
    have hpg : p ∣ Nat.gcd x.val q := Nat.dvd_gcd hx hpq
    have : p * p ∣ q := by
      rw [← hmul]; exact mul_dvd_mul hd hpg
    exact hpp.not_isUnit (hsf p this)
  · intro hx
    have hnd : ¬ p ∣ Nat.gcd x.val q := fun h => hx (h.trans (Nat.gcd_dvd_left _ _))
    have h1 : p ∣ den q x * Nat.gcd x.val q := by rw [hmul]; exact hpq
    exact ((Nat.Prime.dvd_mul hpp).mp h1).resolve_right hnd

theorem den_squarefree {q : ℕ} (hsf : Squarefree q) (x : ZMod q) : Squarefree (den q x) :=
  hsf.squarefree_of_dvd (den_dvd q x)

/-- `den q x = ∏_{p ∣ q, p ∣ den x} p` for squarefree `q`. -/
theorem den_eq_prod {q : ℕ} [NeZero q] (hsf : Squarefree q) (x : ZMod q) :
    den q x = ∏ p ∈ q.primeFactors.filter (fun p => p ∣ den q x), p := by
  have hdsf := den_squarefree hsf x
  rw [← Nat.prod_primeFactors_of_squarefree hdsf]
  congr 1
  ext p
  rw [Nat.prod_primeFactors_of_squarefree hdsf]
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpd, _⟩
    have hpq : p ∣ q := hpd.trans (den_dvd q x)
    exact ⟨⟨hp, hpq, NeZero.ne q⟩, hpd⟩
  · rintro ⟨⟨hp, _, _⟩, hpd⟩
    exact ⟨hp, hpd, (den_pos (NeZero.ne q) x).ne'⟩

/-- If `p ∣ q`, divisibility of `(c * x).val` by `p` is divisibility of `c.val * x.val`. -/
theorem prime_dvd_val_mul {q p : ℕ} (hpq : p ∣ q) (c x : ZMod q) :
    p ∣ (c * x).val ↔ p ∣ c.val * x.val := by
  rw [ZMod.val_mul]
  have key : ∀ a : ℕ, p ∣ a % q ↔ p ∣ a := by
    intro a
    conv_rhs => rw [← Nat.mod_add_div a q]
    rw [mul_comm q]
    exact ⟨fun h => Nat.dvd_add h (dvd_mul_of_dvd_right hpq _),
      fun h => (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpq _)).mpr h⟩
  exact key _

/-- Characterisation of the `p`-component: for `p' ∣ q` prime, `p' ∣ (x_p).val` is decided by CRT. -/
theorem prime_dvd_primeComp_val {q p p' : ℕ} [NeZero q] (hsf : Squarefree q)
    (hp : p ∈ q.primeFactors) (hp' : p' ∈ q.primeFactors) (x : ZMod q) :
    p' ∣ (primeComp q p x).val ↔ (p' ≠ p ∨ p ∣ x.val) := by
  have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
  have hp'q : p' ∣ q := Nat.dvd_of_mem_primeFactors hp'
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpp' : p'.Prime := Nat.prime_of_mem_primeFactors hp'
  rw [primeComp_eq, prime_dvd_val_mul hp'q]
  have hval : (((pcCoef q p : ℕ) : ZMod q)).val = pcCoef q p % q := ZMod.val_natCast _ _
  rw [hval]
  have hmod_q : ∀ a : ℕ, p' ∣ a % q ↔ p' ∣ a := by
    intro a
    conv_rhs => rw [← Nat.mod_add_div a q]
    rw [mul_comm q]
    exact ⟨fun h => Nat.dvd_add h (dvd_mul_of_dvd_right hp'q _),
      fun h => (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hp'q _)).mpr h⟩
  rw [(Nat.Prime.dvd_mul hpp'), hmod_q]
  by_cases heq : p' = p
  · subst heq
    have h1 : pcCoef q p' ≡ 1 [MOD p'] := pcCoef_mod_self hsf hp
    have : (pcCoef q p' * x.val) % p' = (1 * x.val) % p' := Nat.ModEq.mul_right _ h1
    rw [one_mul] at this
    have hmod : p' ∣ pcCoef q p' * x.val ↔ p' ∣ x.val := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, this]
    -- coefficient is 1 mod p', so it is not divisible by p'
    have hnd : ¬ p' ∣ pcCoef q p' := by
      intro hd
      have h0 : pcCoef q p' % p' = 0 := Nat.mod_eq_zero_of_dvd hd
      have h1' : pcCoef q p' % p' = 1 % p' := h1
      rw [h0, Nat.mod_eq_of_lt hpp'.one_lt] at h1'
      exact zero_ne_one h1'
    simp [hnd]
  · have h0 : pcCoef q p ≡ 0 [MOD p'] := pcCoef_mod_other hpq hp'q heq hpp hpp'
    have : p' ∣ pcCoef q p := Nat.dvd_of_mod_eq_zero h0
    exact iff_of_true (Or.inl this) (Or.inl heq)


/-! ### Divisibility of `.val` under sums, and sums of prime components -/

theorem prime_dvd_val_add {q p : ℕ} [NeZero q] (hpq : p ∣ q) (a b : ZMod q) :
    p ∣ (a + b).val ↔ p ∣ a.val + b.val := by
  rw [ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) q]
  rw [mul_comm q]
  exact ⟨fun h => Nat.dvd_add h (dvd_mul_of_dvd_right hpq _),
    fun h => (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpq _)).mpr h⟩

theorem prime_dvd_val_neg {q p : ℕ} [NeZero q] (hpq : p ∣ q) (a : ZMod q) :
    p ∣ (-a).val ↔ p ∣ a.val := by
  have h : p ∣ (-a + a).val ↔ p ∣ (-a).val + a.val := prime_dvd_val_add hpq _ _
  rw [neg_add_cancel] at h
  have hsum : p ∣ (-a).val + a.val := h.mp (by simp)
  constructor
  · intro hn; exact (Nat.dvd_add_iff_right hn).mpr hsum
  · intro ha; exact (Nat.dvd_add_iff_left ha).mpr hsum

theorem prime_dvd_val_sum {q p : ℕ} [NeZero q] (hpq : p ∣ q) {ι : Type*} (s : Finset ι) (f : ι → ZMod q)
    (hf : ∀ i ∈ s, p ∣ (f i).val) : p ∣ (∑ i ∈ s, f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, prime_dvd_val_add hpq]
    exact Nat.dvd_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem primeComp_sum {q p k : ℕ} (x : Fin k → ZMod q) :
    primeComp q p (∑ i, x i) = ∑ i, primeComp q p (x i) := by
  simp only [primeComp_eq, Finset.mul_sum]

theorem primeComp_zero (q p : ℕ) : primeComp q p 0 = 0 := by
  rw [primeComp_eq, mul_zero]

/-- Key characterisation: for a prime `p' ∣ q` and `Pset ⊆ primeFactors q`,
`p'` divides the value of `∑_{p ∈ Pset} x_p` iff `p' ∉ Pset` or `p' ∣ x.val`. -/
theorem prime_dvd_val_sum_primeComp {q p' : ℕ} [NeZero q] (hsf : Squarefree q)
    (hp' : p' ∈ q.primeFactors) (Pset : Finset ℕ) (hP : Pset ⊆ q.primeFactors)
    (x : ZMod q) :
    p' ∣ (∑ p ∈ Pset, primeComp q p x).val ↔ (p' ∉ Pset ∨ p' ∣ x.val) := by
  classical
  have hp'q : p' ∣ q := Nat.dvd_of_mem_primeFactors hp'
  by_cases hmem : p' ∈ Pset
  · rw [← Finset.sum_erase_add _ _ hmem]
    rw [prime_dvd_val_add hp'q]
    have herase : p' ∣ (∑ p ∈ Pset.erase p', primeComp q p x).val := by
      apply prime_dvd_val_sum hp'q
      intro p hp
      rw [prime_dvd_primeComp_val hsf (hP (Finset.mem_of_mem_erase hp)) hp']
      left
      exact fun h => (Finset.ne_of_mem_erase hp) h.symm
    have hcomp : p' ∣ (primeComp q p' x).val ↔ p' ∣ x.val := by
      rw [prime_dvd_primeComp_val hsf (hP hmem) hp']
      simp
    constructor
    · intro h
      right
      rw [← hcomp]
      exact (Nat.dvd_add_iff_right herase).mpr h
    · rintro (h | h)
      · exact absurd hmem h
      · exact Nat.dvd_add herase (hcomp.mpr h)
  · have hall : p' ∣ (∑ p ∈ Pset, primeComp q p x).val := by
      apply prime_dvd_val_sum hp'q
      intro p hp
      rw [prime_dvd_primeComp_val hsf (hP hp) hp']
      left
      intro h
      exact hmem (h ▸ hp)
    simp [hall, hmem]

/-- `den` is determined by the primes dividing `q` that do not divide the value. -/
theorem den_eq_of_prime_dvd_val_iff {q : ℕ} [NeZero q] (hsf : Squarefree q) (a b : ZMod q)
    (h : ∀ p ∈ q.primeFactors, (p ∣ a.val ↔ p ∣ b.val)) : den q a = den q b := by
  have ha := den_squarefree hsf a
  have hb := den_squarefree hsf b
  rw [Nat.Squarefree.ext_iff ha hb]
  intro p hp
  constructor
  · intro hpa
    have hpq : p ∈ q.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpa.trans (den_dvd q a), NeZero.ne q⟩
    rw [prime_dvd_den_iff hsf hpq] at hpa ⊢
    rwa [← h p hpq]
  · intro hpb
    have hpq : p ∈ q.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpb.trans (den_dvd q b), NeZero.ne q⟩
    rw [prime_dvd_den_iff hsf hpq] at hpb ⊢
    rwa [h p hpq]


/-! ### `lem_dec` -/

theorem den_eq_one_iff_eq_zero {q : ℕ} [NeZero q] (z : ZMod q) : den q z = 1 ↔ z = 0 := by
  unfold den
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hg : Nat.gcd z.val q ∣ q := Nat.gcd_dvd_right _ _
  constructor
  · intro h
    have : Nat.gcd z.val q = q := by
      have := Nat.div_mul_cancel hg
      rw [h, one_mul] at this
      exact this
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left z.val q
    have hqz : q ∣ z.val := ⟨c, by rw [hc, this]⟩
    exact (ZMod.val_eq_zero z).mp (Nat.eq_zero_of_dvd_of_lt hqz (ZMod.val_lt z))
  · intro h
    subst h
    simp [Nat.gcd_zero_left, Nat.div_self hq]

/-- The CRT idempotents sum to `1`. -/
theorem sum_pcCoef_modEq {q : ℕ} [NeZero q] (hsf : Squarefree q) :
    ∑ p ∈ q.primeFactors, pcCoef q p ≡ 1 [MOD q] := by
  -- reduce to each prime factor
  have key : ∀ (S : Finset ℕ), S ⊆ q.primeFactors →
      (∀ p' ∈ S, (∑ p ∈ q.primeFactors, pcCoef q p) ≡ 1 [MOD p']) →
      (∑ p ∈ q.primeFactors, pcCoef q p) ≡ 1 [MOD ∏ p' ∈ S, p'] := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ _; simp [Nat.modEq_one]
    | insert a S ha ih =>
      intro hsub hall
      rw [Finset.prod_insert ha]
      have haP : a ∈ q.primeFactors := hsub (Finset.mem_insert_self a S)
      have hcop : a.Coprime (∏ p' ∈ S, p') := by
        apply Nat.Coprime.prod_right
        intro p' hp'
        have hp'P : p' ∈ q.primeFactors := hsub (Finset.mem_insert_of_mem hp')
        exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors haP)
          (Nat.prime_of_mem_primeFactors hp'P)).mpr (fun h => ha (h ▸ hp'))
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
      exact ⟨hall a (Finset.mem_insert_self a S),
        ih (fun p hp => hsub (Finset.mem_insert_of_mem hp))
          (fun p hp => hall p (Finset.mem_insert_of_mem hp))⟩
  have hfin := key q.primeFactors (subset_refl _) ?_
  · rwa [Nat.prod_primeFactors_of_squarefree hsf] at hfin
  intro p' hp'
  have hpp' : p'.Prime := Nat.prime_of_mem_primeFactors hp'
  rw [Nat.ModEq]
  -- sum modulo p'
  have hmod : (∑ p ∈ q.primeFactors, pcCoef q p) % p' = (pcCoef q p') % p' := by
    rw [← Finset.sum_erase_add _ _ hp']
    rw [Nat.add_mod]
    have hz : (∑ p ∈ q.primeFactors.erase p', pcCoef q p) % p' = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      apply Finset.dvd_sum
      intro p hp
      have hne : p' ≠ p := fun h => (Finset.ne_of_mem_erase hp) h.symm
      exact Nat.dvd_of_mod_eq_zero (pcCoef_mod_other (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
        (Nat.dvd_of_mem_primeFactors hp') hne (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)) hpp')
    rw [hz, zero_add, Nat.mod_mod]
  rw [hmod]
  exact pcCoef_mod_self hsf hp'

theorem sum_primeComp_all {q : ℕ} [NeZero q] (hsf : Squarefree q) (x : ZMod q) :
    ∑ p ∈ q.primeFactors, primeComp q p x = x := by
  simp only [primeComp_eq, ← Finset.sum_mul]
  have h : ((∑ p ∈ q.primeFactors, pcCoef q p : ℕ) : ZMod q) = 1 := by
    have := sum_pcCoef_modEq hsf
    rw [Nat.ModEq] at this
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact this
  rw [← Nat.cast_sum, h, one_mul]


/-- `p' ∣ den q (∑_{p ∈ Pset} x_p)` iff `p' ∈ Pset` and `p' ∣ den q x`. -/
theorem prime_dvd_den_sum_primeComp {q p' : ℕ} [NeZero q] (hsf : Squarefree q)
    (hp' : p' ∈ q.primeFactors) (Pset : Finset ℕ) (hP : Pset ⊆ q.primeFactors) (x : ZMod q) :
    p' ∣ den q (∑ p ∈ Pset, primeComp q p x) ↔ p' ∈ Pset ∧ p' ∣ den q x := by
  rw [prime_dvd_den_iff hsf hp', prime_dvd_val_sum_primeComp hsf hp' Pset hP, prime_dvd_den_iff hsf hp']
  tauto

-- \label{lem:dec}
theorem lem_dec {q k : ℕ} [NeZero q] (hq1 : 1 < q) (hqsf : Squarefree q)
    (x : Fin k → ZMod q) (hxne : ∀ i, x i ≠ 0) (hxsum : ∑ i, x i = 0)
    (Pset : Finset ℕ) (hP : Pset ⊆ q.primeFactors) :
    let qvec := fun i => den q (x i)
    let α := fun i => ∑ p ∈ Pset, primeComp q p (x i)
    let y := fun i => x i - α i
    (∑ i, α i = 0) ∧
    (∑ i, y i = 0) ∧
    (∀ i, den q (α i) = ∏ p ∈ Pset.filter (fun p => p ∣ qvec i), p) ∧
    (∀ i, den q (y i) = qvec i / den q (α i)) ∧
    (∀ i, x i = α i + y i) := by
  intro qvec α y
  have hαsum : ∑ i, α i = 0 := by
    show ∑ i, ∑ p ∈ Pset, primeComp q p (x i) = 0
    rw [Finset.sum_comm]
    simp only [← primeComp_sum, hxsum, primeComp_zero, Finset.sum_const_zero]
  refine ⟨hαsum, ?_, ?_, ?_, ?_⟩
  · show ∑ i, (x i - α i) = 0
    rw [Finset.sum_sub_distrib, hxsum, hαsum, sub_zero]
  · intro i
    show den q (∑ p ∈ Pset, primeComp q p (x i)) = ∏ p ∈ Pset.filter (fun p => p ∣ qvec i), p
    rw [den_eq_prod hqsf]
    congr 1
    ext p'
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp', hd⟩
      rw [prime_dvd_den_sum_primeComp hqsf hp' Pset hP] at hd
      exact ⟨hd.1, hd.2⟩
    · rintro ⟨hp', hd⟩
      have hp'q : p' ∈ q.primeFactors := hP hp'
      exact ⟨hp'q, (prime_dvd_den_sum_primeComp hqsf hp'q Pset hP _).mpr ⟨hp', hd⟩⟩
  · intro i
    -- y i = sum of components outside Pset
    have hy : y i = ∑ p ∈ q.primeFactors \ Pset, primeComp q p (x i) := by
      have hs := Finset.sum_sdiff (f := fun p => primeComp q p (x i)) hP
      rw [sum_primeComp_all hqsf (x i)] at hs
      have h1 : y i = x i - ∑ p ∈ Pset, primeComp q p (x i) := rfl
      rw [h1, sub_eq_iff_eq_add]
      exact hs.symm
    have hsub : q.primeFactors \ Pset ⊆ q.primeFactors := Finset.sdiff_subset
    -- compare prime factors of den y and of den x / den α
    have hαdvd : den q (α i) ∣ qvec i := by
      show den q (α i) ∣ den q (x i)
      rw [den_eq_prod hqsf (α i), den_eq_prod hqsf (x i)]
      apply Finset.prod_dvd_prod_of_subset
      intro p' hp'
      simp only [Finset.mem_filter] at hp' ⊢
      exact ⟨hp'.1, ((prime_dvd_den_sum_primeComp hqsf hp'.1 Pset hP _).mp hp'.2).2⟩
    have hdsf := den_squarefree hqsf (y i)
    have hlhs : Squarefree (den q (y i)) := hdsf
    have hrhs : Squarefree (qvec i / den q (α i)) := by
      apply hqsf.squarefree_of_dvd
      exact (Nat.div_dvd_of_dvd hαdvd).trans (den_dvd q (x i))
    rw [Nat.Squarefree.ext_iff hlhs hrhs]
    intro p' hp'
    -- p' ∣ den y ↔ p' ∣ q ∧ p' ∉ Pset ∧ p' ∣ den x
    -- p' ∣ den x / den α ↔ p' ∣ den x ∧ ¬ p' ∣ den α
    constructor
    · intro hd
      have hp'q : p' ∈ q.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp', hd.trans (den_dvd q _), NeZero.ne q⟩
      rw [hy, prime_dvd_den_sum_primeComp hqsf hp'q _ hsub] at hd
      obtain ⟨hmem, hdx⟩ := hd
      have hnotP : p' ∉ Pset := (Finset.mem_sdiff.mp hmem).2
      -- p' does not divide den α
      have hndα : ¬ p' ∣ den q (α i) := by
        intro h
        exact hnotP ((prime_dvd_den_sum_primeComp hqsf hp'q Pset hP _).mp h).1
      have hα0 : den q (α i) ≠ 0 := (den_pos (NeZero.ne q) _).ne'
      -- p' ∣ qvec / den α
      have hmul : qvec i / den q (α i) * den q (α i) = qvec i := Nat.div_mul_cancel hαdvd
      have : p' ∣ qvec i / den q (α i) * den q (α i) := by rw [hmul]; exact hdx
      exact ((Nat.Prime.dvd_mul hp').mp this).resolve_right hndα
    · intro hd
      have hmul : qvec i / den q (α i) * den q (α i) = qvec i := Nat.div_mul_cancel hαdvd
      have hp'q : p' ∈ q.primeFactors := by
        refine Nat.mem_primeFactors.mpr ⟨hp', ?_, NeZero.ne q⟩
        have : p' ∣ qvec i := by rw [← hmul]; exact hd.mul_right _
        exact this.trans (den_dvd q (x i))
      have hdx : p' ∣ qvec i := by rw [← hmul]; exact hd.mul_right _
      have hndα : ¬ p' ∣ den q (α i) := by
        intro h
        -- squarefree: p'^2 ∣ qvec
        have : p' * p' ∣ qvec i := by rw [← hmul]; exact mul_dvd_mul hd h
        exact hp'.not_isUnit ((den_squarefree hqsf (x i)) p' this)
      have hnotP : p' ∉ Pset := by
        intro hmem
        exact hndα ((prime_dvd_den_sum_primeComp hqsf hp'q Pset hP _).mpr ⟨hmem, hdx⟩)
      rw [hy, prime_dvd_den_sum_primeComp hqsf hp'q _ hsub]
      exact ⟨Finset.mem_sdiff.mpr ⟨hp'q, hnotP⟩, hdx⟩
  · intro i
    show x i = α i + (x i - α i)
    rw [add_sub_cancel]


/-! ### The weight `F` -/

theorem normCircle_eq_norm (x : AddCircle (1 : ℝ)) : normCircle x = ‖x‖ := by
  induction x using QuotientAddGroup.induction_on
  rw [UnitAddCircle.norm_eq]; rfl

theorem norm_le_half (x : AddCircle (1 : ℝ)) : ‖x‖ ≤ 1 / 2 := by
  have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := x) one_ne_zero
  simpa using this

theorem F_nonneg (h : ℕ) (x : AddCircle (1 : ℝ)) : 0 ≤ F_weight h x := by
  unfold F_weight
  split_ifs
  · positivity
  · have hn : 0 ≤ normCircle x := by rw [normCircle_eq_norm]; exact norm_nonneg _
    positivity

theorem F_le_h (h : ℕ) (x : AddCircle (1 : ℝ)) : F_weight h x ≤ h := by
  unfold F_weight
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- If `0 < δ` and `‖x‖ ≤ δ`, then `min h (1/δ) ≤ F x`; `x = 0` is allowed. -/
theorem min_le_F {h : ℕ} {x : AddCircle (1 : ℝ)} {δ : ℝ} (hδ : 0 < δ) (hx : normCircle x ≤ δ) :
    min (h : ℝ) (1 / δ) ≤ F_weight h x := by
  unfold F_weight
  split_ifs with h0
  · exact min_le_left _ _
  · apply min_le_min le_rfl
    have hpos : 0 < normCircle x := lt_of_le_of_ne (by rw [normCircle_eq_norm]; exact norm_nonneg _) (Ne.symm h0)
    exact one_div_le_one_div_of_le hpos hx

theorem F_le_inv {h : ℕ} {x : AddCircle (1 : ℝ)} (hx : normCircle x ≠ 0) :
    F_weight h x ≤ 1 / normCircle x := by
  unfold F_weight
  rw [if_neg hx]
  exact min_le_right _ _

theorem F_eq_of_ne {h : ℕ} {x : AddCircle (1 : ℝ)} (hx : normCircle x ≠ 0) :
    F_weight h x = min (h : ℝ) (1 / normCircle x) := by
  unfold F_weight; rw [if_neg hx]

theorem normCircle_eq_zero_iff (x : AddCircle (1 : ℝ)) : normCircle x = 0 ↔ x = 0 := by
  rw [normCircle_eq_norm, norm_eq_zero]

/-- `min (F x) (F y) ≤ 2 F (x + y)`; Lemma lem:F (i) follows from it (`F_mul_le`). -/
theorem min_F_F (h : ℕ) (x y : AddCircle (1 : ℝ)) :
    min (F_weight h x) (F_weight h y) ≤ 2 * F_weight h (x + y) := by
  set M := max (normCircle x) (normCircle y) with hM
  have hM0 : 0 ≤ M := le_max_of_le_left (by rw [normCircle_eq_norm]; exact norm_nonneg _)
  -- the sum's norm is ≤ 2M
  have hsum : normCircle (x + y) ≤ 2 * M := by
    simp only [normCircle_eq_norm] at hM ⊢
    rw [hM]
    calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
      _ ≤ max ‖x‖ ‖y‖ + max ‖x‖ ‖y‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖x‖ ‖y‖ := by ring
  by_cases hMz : M = 0
  · -- both zero
    have hx0 : normCircle x = 0 := le_antisymm (hMz ▸ le_max_left _ _) (by rw [normCircle_eq_norm]; exact norm_nonneg _)
    have hy0 : normCircle y = 0 := le_antisymm (hMz ▸ le_max_right _ _) (by rw [normCircle_eq_norm]; exact norm_nonneg _)
    have hs0 : normCircle (x + y) = 0 := le_antisymm (by linarith) (by rw [normCircle_eq_norm]; exact norm_nonneg _)
    have hFx : F_weight h x = h := by unfold F_weight; rw [if_pos hx0]
    have hFy : F_weight h y = h := by unfold F_weight; rw [if_pos hy0]
    have hFs : F_weight h (x + y) = h := by unfold F_weight; rw [if_pos hs0]
    rw [hFx, hFy, hFs, min_self]
    linarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)]
  · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMz)
    -- min (F x) (F y) ≤ min h (1/M)
    have hmin : min (F_weight h x) (F_weight h y) ≤ min (h : ℝ) (1 / M) := by
      rcases le_total (normCircle x) (normCircle y) with hle | hle
      · have : M = normCircle y := max_eq_right hle
        have hy : normCircle y ≠ 0 := by rw [← this]; exact hMz
        calc min (F_weight h x) (F_weight h y) ≤ F_weight h y := min_le_right _ _
          _ = min (h : ℝ) (1 / M) := by rw [F_eq_of_ne hy, this]
      · have : M = normCircle x := max_eq_left hle
        have hx : normCircle x ≠ 0 := by rw [← this]; exact hMz
        calc min (F_weight h x) (F_weight h y) ≤ F_weight h x := min_le_left _ _
          _ = min (h : ℝ) (1 / M) := by rw [F_eq_of_ne hx, this]
    refine hmin.trans ?_
    by_cases hs0 : normCircle (x + y) = 0
    · have : F_weight h (x + y) = h := by unfold F_weight; rw [if_pos hs0]
      rw [this]
      have : min (h : ℝ) (1 / M) ≤ h := min_le_left _ _
      linarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)]
    · -- 1/M ≤ 2 / ‖x+y‖
      have hspos : 0 < normCircle (x + y) :=
        lt_of_le_of_ne (by rw [normCircle_eq_norm]; exact norm_nonneg _) (Ne.symm hs0)
      have h1 : 1 / (2 * M) ≤ 1 / normCircle (x + y) := one_div_le_one_div_of_le hspos hsum
      have h2 : 1 / M ≤ 2 * (1 / normCircle (x + y)) := by
        have : 1 / M = 2 * (1 / (2 * M)) := by field_simp
        rw [this]; linarith
      have hF := F_le_h h (x + y)
      rw [F_eq_of_ne hs0]
      rcases le_total (h : ℝ) (1 / normCircle (x + y)) with hh | hh
      · rw [min_eq_left hh]
        have : min (h : ℝ) (1 / M) ≤ h := min_le_left _ _
        linarith
      · rw [min_eq_right hh]
        calc min (h : ℝ) (1 / M) ≤ 1 / M := min_le_right _ _
          _ ≤ 2 * (1 / normCircle (x + y)) := h2

theorem F_mul_le (h : ℕ) (x y : AddCircle (1 : ℝ)) :
    F_weight h x * F_weight h y ≤ 2 * F_weight h (x + y) * (F_weight h x + F_weight h y) := by
  have h1 := F_nonneg h x
  have h2 := F_nonneg h y
  have hm := min_F_F h x y
  have hprod : F_weight h x * F_weight h y =
      min (F_weight h x) (F_weight h y) * max (F_weight h x) (F_weight h y) := by
    rcases le_total (F_weight h x) (F_weight h y) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, mul_comm]
  have hmax : max (F_weight h x) (F_weight h y) ≤ F_weight h x + F_weight h y :=
    max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1)
  have hmin0 : 0 ≤ min (F_weight h x) (F_weight h y) := le_min h1 h2
  rw [hprod]
  calc min (F_weight h x) (F_weight h y) * max (F_weight h x) (F_weight h y)
      ≤ min (F_weight h x) (F_weight h y) * (F_weight h x + F_weight h y) :=
        mul_le_mul_of_nonneg_left hmax hmin0
    _ ≤ 2 * F_weight h (x + y) * (F_weight h x + F_weight h y) :=
        mul_le_mul_of_nonneg_right hm (by linarith)


/-! ### Circle norm of `k/g` and the signed representative -/

theorem coe_eq_zero_iff (t : ℝ) : ((t : ℝ) : AddCircle (1 : ℝ)) = 0 ↔ ∃ n : ℤ, t = n := by
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨n, h⟩ => ⟨n, h.symm⟩, fun ⟨n, h⟩ => ⟨n, h.symm⟩⟩

/-- `‖k / g‖ ≥ 1/g` on the circle when `g ∤ k`. -/
theorem norm_int_div_ge {g : ℕ} (hg : 0 < g) (k : ℤ) (hk : ¬ (g : ℤ) ∣ k) :
    1 / (g : ℝ) ≤ ‖(((k : ℝ) / g : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  rw [AddCircle.norm_eq]
  simp only [inv_one, one_mul]
  set n := round ((k : ℝ) / g) with hn
  -- |k/g - n| = |k - n g| / g and |k - n g| ≥ 1
  have hne : k - n * g ≠ 0 := by
    intro h
    apply hk
    exact ⟨n, by linarith⟩
  have h1 : (1 : ℝ) ≤ |(k - n * g : ℤ)| := by
    exact_mod_cast Int.one_le_abs hne
  have : (k : ℝ) / g - n = ((k - n * g : ℤ) : ℝ) / g := by
    push_cast
    field_simp
  rw [mul_one] at *
  rw [this, abs_div, abs_of_pos hg']
  rw [Int.cast_abs] at h1
  exact div_le_div_of_nonneg_right h1 hg'.le

/-- The signed representative of a circle point, in `[-1/2, 1/2)`. -/
noncomputable def srep (x : AddCircle (1 : ℝ)) : ℝ :=
  Quotient.liftOn' x (fun t : ℝ => t - round t) (by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    rcases AddSubgroup.mem_zmultiples_iff.mp hab with ⟨n, hn⟩
    have hb : b = a + (n : ℝ) := by
      have : (n : ℝ) = -a + b := by simpa [zsmul_eq_mul] using hn
      linarith
    rw [hb, round_add_intCast]
    push_cast
    ring)

theorem srep_coe (t : ℝ) : srep ((t : ℝ) : AddCircle (1 : ℝ)) = t - round t := rfl

theorem abs_srep (x : AddCircle (1 : ℝ)) : |srep x| = ‖x‖ := by
  induction x using QuotientAddGroup.induction_on
  rw [UnitAddCircle.norm_eq]
  rfl

/-- The difference of two reals in `[-1/2, 1/2]` of the same sign (zero allowed) has absolute value
`≤ 1/2`. -/
theorem abs_sub_le_half_of_same_sign {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2)
    (h : 0 ≤ u * v) : |u - v| ≤ 1 / 2 := by
  rw [abs_le] at hu hv ⊢
  rcases mul_nonneg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor <;> linarith
  · constructor <;> linarith

theorem norm_sub_eq_abs_srep_sub {a b : AddCircle (1 : ℝ)} (h : 0 ≤ srep a * srep b) :
    ‖a - b‖ = |srep a - srep b| := by
  have ha : |srep a| ≤ 1 / 2 := by rw [abs_srep]; exact norm_le_half a
  have hb : |srep b| ≤ 1 / 2 := by rw [abs_srep]; exact norm_le_half b
  have hca : ((srep a : ℝ) : AddCircle (1 : ℝ)) = a := by
    induction a using QuotientAddGroup.induction_on with
    | _ t =>
      rw [srep_coe, AddCircle.coe_sub]
      simp
  have hcb : ((srep b : ℝ) : AddCircle (1 : ℝ)) = b := by
    induction b using QuotientAddGroup.induction_on with
    | _ t =>
      rw [srep_coe, AddCircle.coe_sub]
      simp
  have hdiff := abs_sub_le_half_of_same_sign ha hb h
  have hab : a - b = ((srep a - srep b : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, hca, hcb]
  rw [hab]
  exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using hdiff)


/-! ### Sums of `min h (g/k)` -/

theorem sum_min_le {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) :
    ∑ k ∈ Finset.Icc 1 g, min (h : ℝ) ((g : ℝ) / k) ≤ (g : ℝ) * (2 + Real.log h) := by
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  by_cases hgh : g ≤ h
  · have hgh' : (g : ℝ) ≤ h := by exact_mod_cast hgh
    have : ∑ k ∈ Finset.Icc 1 g, min (h : ℝ) ((g : ℝ) / k) = (g : ℝ) * ∑ k ∈ Finset.Icc 1 g, ((k : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkg : k ≤ g := (Finset.mem_Icc.mp hk).2
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have : (g : ℝ) / k ≤ h := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      rw [min_eq_right this, div_eq_mul_inv]
    rw [this]
    have hhq : ∑ k ∈ Finset.Icc 1 g, ((k : ℝ))⁻¹ = (harmonic g : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    rw [hhq]
    have h1 : (harmonic g : ℝ) ≤ 1 + Real.log g := harmonic_le_one_add_log g
    have h2 : Real.log g ≤ Real.log h := Real.log_le_log (by linarith) hgh'
    have h3 : (0 : ℝ) ≤ harmonic g := by
      rw [harmonic_eq_sum_Icc]; positivity
    push_cast at h1
    nlinarith
  · push Not at hgh
    have hgh' : (h : ℝ) < g := by exact_mod_cast hgh
    have hhpos : (0 : ℝ) < h := by linarith
    set K := g / h with hK
    have hK1 : 1 ≤ K := Nat.div_pos hgh.le (by omega)
    have hsplit : ∑ k ∈ Finset.Icc 1 g, min (h : ℝ) ((g : ℝ) / k) =
        ∑ k ∈ Finset.Icc 1 K, min (h : ℝ) ((g : ℝ) / k) +
        ∑ k ∈ Finset.Icc (K + 1) g, min (h : ℝ) ((g : ℝ) / k) := by
      rw [← Finset.sum_union]
      · congr 1
        ext k
        simp only [Finset.mem_union, Finset.mem_Icc]
        have hKg : K ≤ g := Nat.div_le_self g h
        omega
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
    rw [hsplit]
    have hA : ∑ k ∈ Finset.Icc 1 K, min (h : ℝ) ((g : ℝ) / k) ≤ g := by
      calc ∑ k ∈ Finset.Icc 1 K, min (h : ℝ) ((g : ℝ) / k) ≤ ∑ k ∈ Finset.Icc 1 K, (h : ℝ) :=
            Finset.sum_le_sum (fun k _ => min_le_left _ _)
        _ = K * h := by simp [Nat.card_Icc]
        _ ≤ g := by
            have hKh : K * h ≤ g := Nat.div_mul_le_self g h
            have : ((K * h : ℕ) : ℝ) ≤ g := by exact_mod_cast hKh
            push_cast at this
            linarith
    have hB : ∑ k ∈ Finset.Icc (K + 1) g, min (h : ℝ) ((g : ℝ) / k) ≤ (g : ℝ) * (1 + Real.log h) := by
      have hKg : K + 1 ≤ g + 1 := by exact Nat.add_le_add_right (Nat.div_le_self g h) 1
      calc ∑ k ∈ Finset.Icc (K + 1) g, min (h : ℝ) ((g : ℝ) / k)
          ≤ ∑ k ∈ Finset.Icc (K + 1) g, (g : ℝ) * ((k : ℝ))⁻¹ := by
            apply Finset.sum_le_sum
            intro k _
            calc min (h : ℝ) ((g : ℝ) / k) ≤ (g : ℝ) / k := min_le_right _ _
              _ = (g : ℝ) * (k : ℝ)⁻¹ := div_eq_mul_inv _ _
        _ = (g : ℝ) * ∑ k ∈ Finset.Icc (K + 1) g, ((k : ℝ))⁻¹ := by rw [Finset.mul_sum]
        _ ≤ (g : ℝ) * (1 + Real.log h) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            -- harmonic tail
            have htail : ∑ k ∈ Finset.Icc (K + 1) g, ((k : ℝ))⁻¹ = (harmonic g : ℝ) - harmonic K := by
              have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 g := Finset.Icc_subset_Icc le_rfl (Nat.div_le_self g h)
              have hd : Finset.Icc 1 g \ Finset.Icc 1 K = Finset.Icc (K + 1) g := by
                ext k
                simp only [Finset.mem_sdiff, Finset.mem_Icc]
                omega
              have := Finset.sum_sdiff (f := fun k : ℕ => ((k : ℝ))⁻¹) hsub
              rw [hd] at this
              have e1 : ∑ k ∈ Finset.Icc 1 g, ((k : ℝ))⁻¹ = (harmonic g : ℝ) := by
                rw [harmonic_eq_sum_Icc]; push_cast; rfl
              have e2 : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ = (harmonic K : ℝ) := by
                rw [harmonic_eq_sum_Icc]; push_cast; rfl
              rw [e1, e2] at this
              linarith
            rw [htail]
            have hup : (harmonic g : ℝ) ≤ 1 + Real.log g := by
              have := harmonic_le_one_add_log g; push_cast at this; exact this
            have hlow : Real.log ((K : ℝ) + 1) ≤ harmonic K := by
              have := log_add_one_le_harmonic K; push_cast at this; exact this
            have hKbig : (g : ℝ) / h < K + 1 := by
              have := Nat.lt_div_mul_add (a := g) (b := h) (by omega)
              -- g < h * (K + 1)
              have h2 : (g : ℝ) < ((K : ℝ) + 1) * h := by
                have e : g / h * h + h = (K + 1) * h := by rw [hK]; ring
                rw [e] at this
                exact_mod_cast this
              rw [div_lt_iff₀ hhpos]; linarith [h2]
            have hratio : (g : ℝ) / ((K : ℝ) + 1) < h := by
              rw [div_lt_iff₀ (by positivity)]
              rw [div_lt_iff₀ hhpos] at hKbig
              linarith
            have hlog : Real.log g - Real.log ((K : ℝ) + 1) ≤ Real.log h := by
              rw [← Real.log_div (by positivity) (by positivity)]
              apply Real.log_le_log (by positivity)
              exact hratio.le
            linarith
    linarith


/-! ### Sorted separated points -/

theorem sorted_gap {R : Finset ℝ} {m : ℕ} (hm : R.card = m) (δ : ℝ)
    (hsep : ∀ a ∈ R, ∀ b ∈ R, a < b → δ ≤ b - a) (i : ℕ) (hi : i < m) :
    R.orderEmbOfFin hm ⟨0, by omega⟩ + i * δ ≤ R.orderEmbOfFin hm ⟨i, hi⟩ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < m := by omega
    have h1 := ih hi'
    have hlt : R.orderEmbOfFin hm ⟨i, hi'⟩ < R.orderEmbOfFin hm ⟨i + 1, hi⟩ :=
      (R.orderEmbOfFin hm).strictMono (by simp [Fin.lt_def])
    have hgap := hsep _ (Finset.orderEmbOfFin_mem R hm _) _ (Finset.orderEmbOfFin_mem R hm _) hlt
    push_cast
    linarith

/-- Auxiliary: gap counted from the top. -/
theorem sorted_gap_rev_aux {R : Finset ℝ} {m : ℕ} (hm : R.card = m) (δ : ℝ)
    (hsep : ∀ a ∈ R, ∀ b ∈ R, a < b → δ ≤ b - a) (d : ℕ) :
    ∀ (i : ℕ) (hi : i < m), m - 1 - i = d →
    R.orderEmbOfFin hm ⟨i, hi⟩ + d * δ ≤ R.orderEmbOfFin hm ⟨m - 1, by omega⟩ := by
  induction d with
  | zero =>
    intro i hi hd
    have : i = m - 1 := by omega
    subst this
    simp
  | succ d ih =>
    intro i hi hd
    have hi1 : i + 1 < m := by omega
    have h1 := ih (i + 1) hi1 (by omega)
    have hlt : R.orderEmbOfFin hm ⟨i, hi⟩ < R.orderEmbOfFin hm ⟨i + 1, hi1⟩ :=
      (R.orderEmbOfFin hm).strictMono (by simp [Fin.lt_def])
    have hgap := hsep _ (Finset.orderEmbOfFin_mem R hm _) _ (Finset.orderEmbOfFin_mem R hm _) hlt
    push_cast
    push_cast at h1
    linarith

theorem sorted_gap_rev {R : Finset ℝ} {m : ℕ} (hm : R.card = m) (δ : ℝ)
    (hsep : ∀ a ∈ R, ∀ b ∈ R, a < b → δ ≤ b - a) (i : ℕ) (hi : i < m) :
    R.orderEmbOfFin hm ⟨i, hi⟩ + ((m - 1 - i : ℕ) : ℝ) * δ ≤ R.orderEmbOfFin hm ⟨m - 1, by omega⟩ :=
  sorted_gap_rev_aux hm δ hsep (m - 1 - i) i hi rfl


/-- Bound for a sum of `F` over a finset of circle points that are pairwise `1/g`-separated and
all lie on the same closed half of the circle (same sign of `srep`). -/
theorem sum_F_half_le {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) (T : Finset (AddCircle (1 : ℝ)))
    (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 1 / (g : ℝ) ≤ ‖a - b‖)
    (hsign : ∀ a ∈ T, ∀ b ∈ T, 0 ≤ srep a * srep b) :
    ∑ x ∈ T, F_weight h x ≤ h + ∑ k ∈ Finset.Icc 1 g, min (h : ℝ) ((g : ℝ) / k) := by
  classical
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  have hδpos : (0 : ℝ) < 1 / g := by positivity
  have hsummin : 0 ≤ ∑ k ∈ Finset.Icc 1 g, min (h : ℝ) ((g : ℝ) / k) :=
    Finset.sum_nonneg (fun k _ => le_min (by positivity) (by positivity))
  set R := T.image srep with hR
  have hinj : Set.InjOn srep T := by
    intro a ha b hb hab
    by_contra hne
    have h1 := hsep a ha b hb hne
    rw [norm_sub_eq_abs_srep_sub (hsign a ha b hb), hab, sub_self, abs_zero] at h1
    linarith
  have hsum : ∑ x ∈ T, F_weight h x = ∑ r ∈ R, F_weight h ((r : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hR, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    induction x using QuotientAddGroup.induction_on with
    | _ t => rw [srep_coe]; symm; rw [AddCircle.coe_sub]; simp
  rw [hsum]
  set m := R.card with hmdef
  have hm : R.card = m := rfl
  have hsepR : ∀ a ∈ R, ∀ b ∈ R, a < b → 1 / (g : ℝ) ≤ b - a := by
    intro a ha b hb hab
    obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp hb
    have hne : xa ≠ xb := by intro e; rw [e] at hab; exact lt_irrefl _ hab
    have := hsep xa hxa xb hxb hne
    rw [norm_sub_eq_abs_srep_sub (hsign xa hxa xb hxb), abs_sub_comm, abs_of_pos (sub_pos.mpr hab)] at this
    exact this
  have hre : ∑ r ∈ R, F_weight h ((r : ℝ) : AddCircle (1 : ℝ)) =
      ∑ i : Fin m, F_weight h (((R.orderEmbOfFin hm i : ℝ)) : AddCircle (1 : ℝ)) := by
    rw [← Finset.sum_coe_sort R]
    exact (Fintype.sum_equiv (R.orderIsoOfFin hm).toEquiv _ _ (fun i => rfl)).symm
  rw [hre]
  by_cases hm0 : m = 0
  · have : IsEmpty (Fin m) := by rw [hm0]; infer_instance
    rw [Finset.sum_of_isEmpty]
    linarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hRsign : (∀ r ∈ R, 0 ≤ r) ∨ (∀ r ∈ R, r ≤ 0) := by
    by_cases hpos : ∀ r ∈ R, 0 ≤ r
    · exact Or.inl hpos
    · right
      push Not at hpos
      obtain ⟨r0, hr0, hr0neg⟩ := hpos
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hr0
      have hs := hsign x hx x0 hx0
      by_contra hn
      push Not at hn
      have := mul_neg_of_pos_of_neg hn hr0neg
      linarith
  -- generic bound: if `|r_i| ≥ c / g` with `c ≥ 1`, then `F ≤ min h (g / c)`
  have hgen : ∀ (i : Fin m) (c : ℕ), 1 ≤ c → (c : ℝ) / g ≤ |R.orderEmbOfFin hm i| →
      F_weight h (((R.orderEmbOfFin hm i : ℝ)) : AddCircle (1 : ℝ)) ≤ min (h : ℝ) ((g : ℝ) / c) := by
    intro i c hc hlow
    set r := R.orderEmbOfFin hm i with hr
    have hrmem : r ∈ R := Finset.orderEmbOfFin_mem R hm i
    have hrhalf : |r| ≤ 1 / 2 := by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hrmem
      rw [← hx, abs_srep]; exact norm_le_half x
    have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
    have hrne : r ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hlow
      have : (0 : ℝ) < (c : ℝ) / g := by positivity
      linarith
    have hnorm : normCircle (((r : ℝ)) : AddCircle (1 : ℝ)) = |r| := by
      rw [normCircle_eq_norm]
      exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using hrhalf)
    have hnz : normCircle (((r : ℝ)) : AddCircle (1 : ℝ)) ≠ 0 := by rw [hnorm]; exact abs_ne_zero.mpr hrne
    apply le_min (F_le_h h _)
    calc F_weight h (((r : ℝ)) : AddCircle (1 : ℝ)) ≤ 1 / normCircle (((r : ℝ)) : AddCircle (1 : ℝ)) :=
          F_le_inv hnz
      _ = 1 / |r| := by rw [hnorm]
      _ ≤ 1 / ((c : ℝ) / g) := one_div_le_one_div_of_le (by positivity) hlow
      _ = (g : ℝ) / c := one_div_div _ _
  -- the bound for the tail sum, for an injective index map `c`
  have htail : ∀ (c : Fin m → ℕ) (i0 : Fin m), (∀ i, i ≠ i0 → 1 ≤ c i) → (∀ i, i ≠ i0 → c i ≤ g) →
      Function.Injective c →
      (∀ i, i ≠ i0 → F_weight h (((R.orderEmbOfFin hm i : ℝ)) : AddCircle (1 : ℝ)) ≤
        min (h : ℝ) ((g : ℝ) / c i)) →
      ∑ i : Fin m, F_weight h (((R.orderEmbOfFin hm i : ℝ)) : AddCircle (1 : ℝ)) ≤
        h + ∑ k ∈ Finset.Icc 1 g, min (h : ℝ) ((g : ℝ) / k) := by
    intro c i0 hc1 hcg hcinj hbd
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h1 : F_weight h (((R.orderEmbOfFin hm i0 : ℝ)) : AddCircle (1 : ℝ)) ≤ h := F_le_h h _
    have h2 : ∑ i ∈ Finset.univ.erase i0, F_weight h (((R.orderEmbOfFin hm i : ℝ)) : AddCircle (1 : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 g, min (h : ℝ) ((g : ℝ) / k) := by
      calc ∑ i ∈ Finset.univ.erase i0, F_weight h (((R.orderEmbOfFin hm i : ℝ)) : AddCircle (1 : ℝ))
          ≤ ∑ i ∈ Finset.univ.erase i0, min (h : ℝ) ((g : ℝ) / c i) :=
            Finset.sum_le_sum (fun i hi => hbd i (Finset.ne_of_mem_erase hi))
        _ = ∑ k ∈ (Finset.univ.erase i0).image c, min (h : ℝ) ((g : ℝ) / k) :=
            (Finset.sum_image (f := fun k : ℕ => min (h : ℝ) ((g : ℝ) / k))
              (fun a _ b _ hab => hcinj hab)).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 g, min (h : ℝ) ((g : ℝ) / k) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_Icc.mpr ⟨hc1 i (Finset.ne_of_mem_erase ‹_›), hcg i (Finset.ne_of_mem_erase ‹_›)⟩
            · intro k _ _
              exact le_min (by positivity) (by positivity)
    linarith
  -- cardinality bound: m ≤ g
  have hmg : m ≤ g := by
    by_cases hm1 : m ≤ 1
    · omega
    have h0m : 0 < m := hmpos
    have hlast : m - 1 < m := by omega
    have hgap := sorted_gap hm (1 / (g : ℝ)) hsepR (m - 1) hlast
    have hfirst := Finset.orderEmbOfFin_mem R hm ⟨0, by omega⟩
    have hlmem := Finset.orderEmbOfFin_mem R hm ⟨m - 1, hlast⟩
    have hb1 : |R.orderEmbOfFin hm ⟨0, by omega⟩| ≤ 1 / 2 := by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hfirst
      rw [← hx, abs_srep]; exact norm_le_half x
    have hb2 : |R.orderEmbOfFin hm ⟨m - 1, hlast⟩| ≤ 1 / 2 := by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hlmem
      rw [← hx, abs_srep]; exact norm_le_half x
    have hlt : R.orderEmbOfFin hm ⟨0, by omega⟩ < R.orderEmbOfFin hm ⟨m - 1, hlast⟩ :=
      (R.orderEmbOfFin hm).strictMono (by simp [Fin.lt_def]; omega)
    -- difference < 1
    have hdiff : R.orderEmbOfFin hm ⟨m - 1, hlast⟩ - R.orderEmbOfFin hm ⟨0, by omega⟩ < 1 := by
      rw [abs_le] at hb1 hb2
      rcases hRsign with hA | hA
      · have := hA _ hfirst
        linarith
      · have := hA _ hlmem
        linarith
    have hmul : ((m - 1 : ℕ) : ℝ) * (1 / g) < 1 := by linarith
    have : ((m - 1 : ℕ) : ℝ) < g := by
      rw [mul_one_div, div_lt_one hgpos] at hmul
      exact hmul
    have : m - 1 < g := by exact_mod_cast this
    omega
  rcases hRsign with hA | hA
  · -- nonnegative side: index 0 is the smallest
    refine htail (fun i => (i : ℕ)) ⟨0, hmpos⟩ ?_ ?_ (fun a b hab => Fin.ext hab) ?_
    · intro i hi
      exact Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
    · intro i _; have := i.isLt; omega
    · intro i hi
      have hi0 : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
      apply hgen i i (Nat.pos_of_ne_zero hi0)
      have hgap := sorted_gap hm (1 / (g : ℝ)) hsepR i i.isLt
      have h0 : 0 ≤ R.orderEmbOfFin hm ⟨0, by omega⟩ := hA _ (Finset.orderEmbOfFin_mem R hm _)
      have hri : 0 ≤ R.orderEmbOfFin hm i := hA _ (Finset.orderEmbOfFin_mem R hm _)
      rw [abs_of_nonneg hri]
      have : (i : ℕ) * (1 / (g : ℝ)) = (i : ℕ) / g := by ring
      linarith
  · -- nonpositive side: index m-1 is the largest (closest to zero)
    refine htail (fun i => m - 1 - (i : ℕ)) ⟨m - 1, by omega⟩ ?_ ?_ ?_ ?_
    · intro i hi
      have := i.isLt
      apply Nat.pos_of_ne_zero
      intro e
      apply hi
      apply Fin.ext
      simp only
      omega
    · intro i _; have := i.isLt; omega
    · intro a b hab
      have ha := a.isLt
      have hb := b.isLt
      apply Fin.ext
      simp only at hab
      omega
    · intro i hi
      have hilt := i.isLt
      have hne : m - 1 - (i : ℕ) ≠ 0 := by
        intro e
        apply hi
        apply Fin.ext
        simp only
        omega
      apply hgen i (m - 1 - (i : ℕ)) (Nat.pos_of_ne_zero hne)
      have hgap := sorted_gap_rev hm (1 / (g : ℝ)) hsepR i i.isLt
      have hl : R.orderEmbOfFin hm ⟨m - 1, by omega⟩ ≤ 0 := hA _ (Finset.orderEmbOfFin_mem R hm _)
      have hri : R.orderEmbOfFin hm i ≤ 0 := hA _ (Finset.orderEmbOfFin_mem R hm _)
      rw [abs_of_nonpos hri]
      have : ((m - 1 - (i : ℕ) : ℕ) : ℝ) * (1 / (g : ℝ)) = ((m - 1 - (i : ℕ) : ℕ) : ℝ) / g := by ring
      linarith


/-! ### The points `θ + j/g`: `lem:F` (ii) -/

/-- The points `θ + j/g`, `j ∈ ZMod g`. -/
noncomputable def pts (g : ℕ) (θ : AddCircle (1 : ℝ)) (j : ZMod g) : AddCircle (1 : ℝ) :=
  θ + zmodToCircle g j

theorem pts_sub {g : ℕ} [NeZero g] (θ : AddCircle (1 : ℝ)) (j j' : ZMod g) :
    pts g θ j - pts g θ j' = (((((j.val : ℤ) - j'.val : ℤ) : ℝ) / g : ℝ) : AddCircle (1 : ℝ)) := by
  unfold pts zmodToCircle
  rw [add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
  congr 1
  push_cast
  ring

theorem pts_sep {g : ℕ} [NeZero g] (θ : AddCircle (1 : ℝ)) (j j' : ZMod g) (hne : j ≠ j') :
    1 / (g : ℝ) ≤ ‖pts g θ j - pts g θ j'‖ := by
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  rw [pts_sub]
  apply norm_int_div_ge hg
  intro hd
  apply hne
  have h1 : (j.val : ℤ) < g := by exact_mod_cast ZMod.val_lt j
  have h2 : (j'.val : ℤ) < g := by exact_mod_cast ZMod.val_lt j'
  have h3 : (0 : ℤ) ≤ j.val := by positivity
  have h4 : (0 : ℤ) ≤ j'.val := by positivity
  have : (j.val : ℤ) - j'.val = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_natCast]
    omega)
  apply ZMod.val_injective
  omega

theorem pts_injective {g : ℕ} [NeZero g] (θ : AddCircle (1 : ℝ)) : Function.Injective (pts g θ) := by
  intro j j' hjj
  by_contra hne
  have := pts_sep θ j j' hne
  rw [hjj, sub_self, norm_zero] at this
  have : (0 : ℝ) < 1 / g := by
    have : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
    positivity
  linarith

/-- Lemma lem:F (ii). -/
theorem F_sum_shift_le {h g : ℕ} [NeZero g] (hh : 2 ≤ h) (hg : 1 ≤ g) (θ : AddCircle (1 : ℝ)) :
    ∑ j : ZMod g, F_weight h (θ + zmodToCircle g j) ≤
      2 * (h : ℝ) + 2 * (g : ℝ) * (2 + Real.log h) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod g))
    (fun j => 0 ≤ srep (pts g θ j)) (fun j => F_weight h (pts g θ j))
  have hinj := pts_injective (g := g) θ
  -- nonnegative half
  have hpos : ∑ j ∈ Finset.univ.filter (fun j => 0 ≤ srep (pts g θ j)), F_weight h (pts g θ j)
      ≤ h + ∑ k ∈ Finset.Icc 1 g, min (h : ℝ) ((g : ℝ) / k) := by
    rw [← Finset.sum_image (f := fun x => F_weight h x) (fun a _ b _ hab => hinj hab)]
    apply sum_F_half_le hh hg
    · intro a ha b hb hab
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hb
      exact pts_sep θ j j' (fun e => hab (by rw [e]))
    · intro a ha b hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hb
      have h1 : 0 ≤ srep (pts g θ j) := (Finset.mem_filter.mp hj).2
      have h2 : 0 ≤ srep (pts g θ j') := (Finset.mem_filter.mp hj').2
      exact mul_nonneg h1 h2
  have hneg : ∑ j ∈ Finset.univ.filter (fun j => ¬ 0 ≤ srep (pts g θ j)), F_weight h (pts g θ j)
      ≤ h + ∑ k ∈ Finset.Icc 1 g, min (h : ℝ) ((g : ℝ) / k) := by
    rw [← Finset.sum_image (f := fun x => F_weight h x) (fun a _ b _ hab => hinj hab)]
    apply sum_F_half_le hh hg
    · intro a ha b hb hab
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hb
      exact pts_sep θ j j' (fun e => hab (by rw [e]))
    · intro a ha b hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hb
      have h1 : srep (pts g θ j) < 0 := not_le.mp (Finset.mem_filter.mp hj).2
      have h2 : srep (pts g θ j') < 0 := not_le.mp (Finset.mem_filter.mp hj').2
      exact (mul_pos_of_neg_of_neg h1 h2).le
  have hmin := sum_min_le hh hg
  have : ∑ j : ZMod g, F_weight h (pts g θ j) =
      ∑ j ∈ Finset.univ.filter (fun j => 0 ≤ srep (pts g θ j)), F_weight h (pts g θ j) +
      ∑ j ∈ Finset.univ.filter (fun j => ¬ 0 ≤ srep (pts g θ j)), F_weight h (pts g θ j) := hsplit.symm
  show ∑ j : ZMod g, F_weight h (pts g θ j) ≤ _
  rw [this]
  linarith


/-! ### Nonzero residues: `lem:F` (iii) -/

/-- Distance to the nearest endpoint: `min (x.val) (d - x.val)`. -/
def dhalf (d : ℕ) (x : ZMod d) : ℕ := min x.val (d - x.val)

theorem norm_zmodToCircle {d : ℕ} [NeZero d] (x : ZMod d) :
    ‖zmodToCircle d x‖ = (dhalf d x : ℝ) / d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hxd : x.val < d := ZMod.val_lt x
  unfold zmodToCircle
  rw [AddCircle.norm_eq]
  simp only [inv_one, one_mul]
  unfold dhalf
  -- round(x/d) is 0 or 1
  rcases lt_or_ge (2 * x.val) d with hle | hgt
  · have hr : round ((x.val : ℝ) / d) = 0 := by
      rw [round_eq_zero_iff]
      constructor
      · have : (0 : ℝ) ≤ (x.val : ℝ) / d := by positivity
        linarith
      · rw [div_lt_iff₀ hd]
        have : (2 : ℝ) * x.val < d := by exact_mod_cast hle
        linarith
    rw [hr, show min x.val (d - x.val) = x.val from min_eq_left (by omega)]
    simp only [Int.cast_zero, zero_mul, sub_zero]
    exact abs_of_nonneg (by positivity)
  · have hr : round ((x.val : ℝ) / d) = 1 := by
      rw [round_eq_iff]
      simp only [Int.cast_one]
      constructor
      · rw [le_div_iff₀ hd]
        have : (d : ℝ) ≤ 2 * x.val := by exact_mod_cast hgt
        linarith
      · rw [div_lt_iff₀ hd]
        have : (x.val : ℝ) < d := by exact_mod_cast hxd
        linarith
    rw [hr, min_eq_right (by omega)]
    simp only [Int.cast_one, one_mul]
    rw [abs_of_nonpos]
    · rw [Nat.cast_sub hxd.le]
      field_simp
      ring
    · rw [sub_nonpos, div_le_one hd]
      exact_mod_cast hxd.le

theorem dhalf_pos {d : ℕ} [NeZero d] {x : ZMod d} (hx : x ≠ 0) : 1 ≤ dhalf d x := by
  unfold dhalf
  have h1 : x.val ≠ 0 := fun e => hx ((ZMod.val_eq_zero x).mp e)
  have h2 : x.val < d := ZMod.val_lt x
  omega

theorem dhalf_le {d : ℕ} [NeZero d] (x : ZMod d) : 2 * dhalf d x ≤ d := by
  unfold dhalf
  have := ZMod.val_lt x
  omega

theorem F_zmod_le {h d : ℕ} [NeZero d] {x : ZMod d} (hx : x ≠ 0) :
    F_weight h (zmodToCircle d x) ≤ min (h : ℝ) ((d : ℝ) / dhalf d x) := by
  have hnorm : normCircle (zmodToCircle d x) = (dhalf d x : ℝ) / d := by
    rw [normCircle_eq_norm, norm_zmodToCircle]
  have hpos : 1 ≤ dhalf d x := dhalf_pos hx
  have hnz : normCircle (zmodToCircle d x) ≠ 0 := by
    rw [hnorm]
    have : (0 : ℝ) < dhalf d x := by exact_mod_cast hpos
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  rw [F_eq_of_ne hnz, hnorm]
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [one_div_div]

/-- Each value of `dhalf` is attained at most twice. -/
theorem card_dhalf_le {d : ℕ} [NeZero d] (a : ℕ) :
    (((Finset.univ : Finset (ZMod d)).erase 0).filter (fun x => dhalf d x = a)).card ≤ 2 := by
  classical
  have hsub : ((Finset.univ : Finset (ZMod d)).erase 0).filter (fun x => dhalf d x = a) ⊆
      {((a : ℕ) : ZMod d), ((d - a : ℕ) : ZMod d)} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx
    obtain ⟨_, hxa⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold dhalf at hxa
    have hxd : x.val < d := ZMod.val_lt x
    rcases min_choice x.val (d - x.val) with hm | hm
    · left
      rw [hm] at hxa
      rw [← hxa, ZMod.natCast_zmod_val]
    · right
      rw [hm] at hxa
      have : x.val = d - a := by omega
      rw [← this, ZMod.natCast_zmod_val]
  calc _ ≤ ({((a : ℕ) : ZMod d), ((d - a : ℕ) : ZMod d)} : Finset (ZMod d)).card := Finset.card_le_card hsub
    _ ≤ 2 := by
      have := Finset.card_insert_le ((a : ℕ) : ZMod d) ({((d - a : ℕ) : ZMod d)} : Finset (ZMod d))
      simp only [Finset.card_singleton] at this
      omega

/-- Sum over nonzero residues is at most twice the sum over `a = 1, …, d`. -/
theorem sum_nonzero_le_two_sum {d : ℕ} [NeZero d] (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a)
    (g : ZMod d → ℝ) (hg : ∀ x, x ≠ 0 → g x ≤ f (dhalf d x)) :
    ∑ x ∈ (Finset.univ : Finset (ZMod d)).erase 0, g x ≤ 2 * ∑ a ∈ Finset.Icc 1 d, f a := by
  classical
  have hmaps : ∀ x ∈ (Finset.univ : Finset (ZMod d)).erase 0, dhalf d x ∈ Finset.Icc 1 d := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have := dhalf_le x
    exact Finset.mem_Icc.mpr ⟨dhalf_pos hx0, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps g]
  calc ∑ a ∈ Finset.Icc 1 d, ∑ x ∈ ((Finset.univ : Finset (ZMod d)).erase 0).filter (fun x => dhalf d x = a), g x
      ≤ ∑ a ∈ Finset.Icc 1 d, ∑ x ∈ ((Finset.univ : Finset (ZMod d)).erase 0).filter (fun x => dhalf d x = a), f a := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_erase] at hx
        rw [← hx.2]
        exact hg x hx.1.1
    _ = ∑ a ∈ Finset.Icc 1 d, ((((Finset.univ : Finset (ZMod d)).erase 0).filter
          (fun x => dhalf d x = a)).card : ℝ) * f a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ Finset.Icc 1 d, 2 * f a := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_right _ (hf a)
        exact_mod_cast card_dhalf_le a
    _ = 2 * ∑ a ∈ Finset.Icc 1 d, f a := by rw [Finset.mul_sum]

theorem sum_inv_sq_Icc_le (n : ℕ) : ∑ a ∈ Finset.Icc 1 n, ((a : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : ∑ a ∈ Finset.Icc 1 n, ((a : ℝ) ^ 2)⁻¹ = 1 + ∑ a ∈ Finset.Ioc 1 n, ((a : ℝ) ^ 2)⁻¹ := by
    rw [← Finset.sum_Ioc_add_eq_sum_Icc hn]
    norm_num
    ring
  rw [h1]
  have h2 : ∑ a ∈ Finset.Ioc 1 n, ((a : ℝ) ^ 2)⁻¹ ≤ ((1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have : n = 1 := by omega
      subst this
      simp
    · exact (sum_Ioc_inv_sq_le_sub (by norm_num) (by omega)).trans (by norm_num)
  have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  norm_num at h2
  linarith


/-- Lemma lem:F (iii), first sum. -/
theorem F_sum_nonzero_le {h d : ℕ} [NeZero d] (hh : 2 ≤ h) (hd : 2 ≤ d) :
    ∑ x ∈ (Finset.univ : Finset (ZMod d)).erase 0, F_weight h (zmodToCircle d x) ≤
      2 * (d : ℝ) * (2 + Real.log h) := by
  have hd1 : 1 ≤ d := by omega
  calc ∑ x ∈ (Finset.univ : Finset (ZMod d)).erase 0, F_weight h (zmodToCircle d x)
      ≤ 2 * ∑ a ∈ Finset.Icc 1 d, min (h : ℝ) ((d : ℝ) / a) :=
        sum_nonzero_le_two_sum (fun a => min (h : ℝ) ((d : ℝ) / a))
          (fun a => le_min (by positivity) (by positivity)) _ (fun x hx => F_zmod_le hx)
    _ ≤ 2 * ((d : ℝ) * (2 + Real.log h)) := by
        apply mul_le_mul_of_nonneg_left (sum_min_le hh hd1) (by norm_num)
    _ = 2 * (d : ℝ) * (2 + Real.log h) := by ring

theorem F_zmod_sq_le {h d : ℕ} [NeZero d] {x : ZMod d} (hx : x ≠ 0) :
    (F_weight h (zmodToCircle d x)) ^ 2 ≤ min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (dhalf d x : ℝ) ^ 2) := by
  have hF0 := F_nonneg h (zmodToCircle d x)
  have hle := F_zmod_le (h := h) hx
  apply le_min
  · have := F_le_h h (zmodToCircle d x)
    exact pow_le_pow_left₀ hF0 this 2
  · have h1 : F_weight h (zmodToCircle d x) ≤ (d : ℝ) / dhalf d x := hle.trans (min_le_right _ _)
    calc (F_weight h (zmodToCircle d x)) ^ 2 ≤ ((d : ℝ) / dhalf d x) ^ 2 := pow_le_pow_left₀ hF0 h1 2
      _ = (d : ℝ) ^ 2 / (dhalf d x : ℝ) ^ 2 := div_pow _ _ _

/-- Lemma lem:F (iii), second sum. -/
theorem F_sq_sum_nonzero_le {h d : ℕ} [NeZero d] (hh : 2 ≤ h) (hd : 2 ≤ d) :
    ∑ x ∈ (Finset.univ : Finset (ZMod d)).erase 0, (F_weight h (zmodToCircle d x)) ^ 2 ≤
      6 * (d : ℝ) * (min d h : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hbase : ∑ x ∈ (Finset.univ : Finset (ZMod d)).erase 0, (F_weight h (zmodToCircle d x)) ^ 2 ≤
      2 * ∑ a ∈ Finset.Icc 1 d, min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2) :=
    sum_nonzero_le_two_sum (fun a => min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2))
      (fun a => le_min (by positivity) (by positivity)) _ (fun x hx => F_zmod_sq_le hx)
  by_cases hdh : d ≤ h
  · have hdh' : (d : ℝ) ≤ h := by exact_mod_cast hdh
    rw [min_eq_left (by exact_mod_cast hdh : (d:ℝ) ≤ h)]
    have hsq : ∑ a ∈ Finset.Icc 1 d, min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2) ≤ 2 * (d : ℝ) ^ 2 := by
      calc ∑ a ∈ Finset.Icc 1 d, min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2)
          ≤ ∑ a ∈ Finset.Icc 1 d, (d : ℝ) ^ 2 * ((a : ℝ) ^ 2)⁻¹ := by
            apply Finset.sum_le_sum
            intro a _
            calc min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2) ≤ (d : ℝ) ^ 2 / (a : ℝ) ^ 2 := min_le_right _ _
              _ = (d : ℝ) ^ 2 * ((a : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ = (d : ℝ) ^ 2 * ∑ a ∈ Finset.Icc 1 d, ((a : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ (d : ℝ) ^ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le d) (by positivity)
        _ = 2 * (d : ℝ) ^ 2 := by ring
    nlinarith
  · push Not at hdh
    have hdh' : (h : ℝ) < d := by exact_mod_cast hdh
    rw [min_eq_right (by exact_mod_cast hdh.le : (h:ℝ) ≤ d)]
    set K := d / h with hK
    have hK1 : 1 ≤ K := Nat.div_pos hdh.le (by omega)
    have hKd : K ≤ d := Nat.div_le_self d h
    have hsplit : ∑ a ∈ Finset.Icc 1 d, min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2) =
        ∑ a ∈ Finset.Icc 1 K, min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2) +
        ∑ a ∈ Finset.Icc (K + 1) d, min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2) := by
      rw [← Finset.sum_union]
      · congr 1
        ext a
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      · rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [Finset.mem_Icc] at h1 h2
        omega
    have hA : ∑ a ∈ Finset.Icc 1 K, min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2) ≤ (d : ℝ) * h := by
      calc ∑ a ∈ Finset.Icc 1 K, min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2)
          ≤ ∑ a ∈ Finset.Icc 1 K, (h : ℝ) ^ 2 := Finset.sum_le_sum (fun a _ => min_le_left _ _)
        _ = K * (h : ℝ) ^ 2 := by simp [Nat.card_Icc]
        _ ≤ (d : ℝ) * h := by
            have hKh : K * h ≤ d := Nat.div_mul_le_self d h
            have : ((K * h : ℕ) : ℝ) ≤ d := by exact_mod_cast hKh
            push_cast at this
            nlinarith
    have hB : ∑ a ∈ Finset.Icc (K + 1) d, min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2) ≤ 2 * (d : ℝ) * h := by
      calc ∑ a ∈ Finset.Icc (K + 1) d, min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2)
          ≤ ∑ a ∈ Finset.Icc (K + 1) d, (d : ℝ) ^ 2 * ((a : ℝ) ^ 2)⁻¹ := by
            apply Finset.sum_le_sum
            intro a _
            calc min ((h : ℝ) ^ 2) ((d : ℝ) ^ 2 / (a : ℝ) ^ 2) ≤ (d : ℝ) ^ 2 / (a : ℝ) ^ 2 := min_le_right _ _
              _ = (d : ℝ) ^ 2 * ((a : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ = (d : ℝ) ^ 2 * ∑ a ∈ Finset.Icc (K + 1) d, ((a : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ (d : ℝ) ^ 2 * (K : ℝ)⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rcases Nat.lt_or_ge d (K + 1) with hlt | hge
            · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
              positivity
            · have hsub : Finset.Icc (K + 1) d ⊆ Finset.Ioc K d := by
                intro a ha
                simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha ⊢
                omega
              calc ∑ a ∈ Finset.Icc (K + 1) d, ((a : ℝ) ^ 2)⁻¹
                  ≤ ∑ a ∈ Finset.Ioc K d, ((a : ℝ) ^ 2)⁻¹ :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by positivity)
                _ ≤ (K : ℝ)⁻¹ - (d : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub (by omega) (by omega : K ≤ d)
                _ ≤ (K : ℝ)⁻¹ := by
                    have : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
                    linarith
        _ ≤ 2 * (d : ℝ) * h := by
            -- `d < (K + 1) * h`, since `K = d / h` (division of natural numbers);
            -- with `K ≥ 1` this gives `d < 2 * K * h`
            have hlt : (d : ℝ) < ((K : ℝ) + 1) * h := by
              have := Nat.lt_div_mul_add (a := d) (b := h) (by omega)
              have e : d / h * h + h = (K + 1) * h := by rw [hK]; ring
              rw [e] at this
              exact_mod_cast this
            have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
            have hKpos : (0 : ℝ) < K := by linarith
            have hdK : (d : ℝ) < 2 * K * h := by nlinarith
            rw [← div_eq_mul_inv]
            rw [div_le_iff₀ hKpos]
            nlinarith
    rw [hsplit] at hbase
    nlinarith


/-! ### `lem:F` (iv) and `lem_F` -/

theorem zmodToCircle_neg {d : ℕ} [NeZero d] (x : ZMod d) : zmodToCircle d (-x) = - zmodToCircle d x := by
  unfold zmodToCircle
  by_cases hx : x = 0
  · subst hx; simp
  · rw [ZMod.neg_val, if_neg hx, ← AddCircle.coe_neg]
    have hxd : x.val < d := ZMod.val_lt x
    rw [Nat.cast_sub hxd.le]
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
    have e : ((d : ℝ) - x.val) / d = -((x.val : ℝ) / d) + 1 := by field_simp; ring
    rw [e]
    exact AddCircle.coe_add_period (p := (1:ℝ)) _

theorem normCircle_neg (x : AddCircle (1 : ℝ)) : normCircle (-x) = normCircle x := by
  rw [normCircle_eq_norm, normCircle_eq_norm, norm_neg]

theorem F_neg (h : ℕ) (x : AddCircle (1 : ℝ)) : F_weight h (-x) = F_weight h x := by
  unfold F_weight
  rw [normCircle_neg]

/-- Lemma lem:F (iv). -/
theorem F_conv_le {h d : ℕ} [NeZero d] (hh : 2 ≤ h) (hd : 2 ≤ d) (β : ZMod d) :
    ∑ x ∈ ((Finset.univ : Finset (ZMod d)).erase 0).erase β,
      F_weight h (zmodToCircle d x) * F_weight h (zmodToCircle d (β - x)) ≤
      8 * (d : ℝ) * (2 + Real.log h) * F_weight h (zmodToCircle d β) := by
  classical
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
  by_cases hβ : β = 0
  · subst hβ
    have hset : ((Finset.univ : Finset (ZMod d)).erase 0).erase 0 = (Finset.univ : Finset (ZMod d)).erase 0 := by
      ext x; simp
    rw [hset]
    have hz : zmodToCircle d (0 : ZMod d) = 0 := by
      unfold zmodToCircle; simp
    rw [hz]
    have hF0 : F_weight h (0 : AddCircle (1 : ℝ)) = h := by
      unfold F_weight
      rw [if_pos (by rw [normCircle_eq_norm, norm_zero])]
    rw [hF0]
    have hsq := F_sq_sum_nonzero_le (h := h) (d := d) hh hd
    have heq : ∑ x ∈ (Finset.univ : Finset (ZMod d)).erase 0,
        F_weight h (zmodToCircle d x) * F_weight h (zmodToCircle d (0 - x)) =
        ∑ x ∈ (Finset.univ : Finset (ZMod d)).erase 0, (F_weight h (zmodToCircle d x)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [zero_sub]
      have := zmodToCircle_neg x
      rw [zmodToCircle_neg, F_neg, sq]
    rw [heq]
    have hmin : min (d : ℝ) h ≤ h := min_le_right _ _
    have hh0 : (0 : ℝ) ≤ h := by positivity
    have hd0 : (0 : ℝ) ≤ d := hdpos.le
    have h1 : 6 * (d : ℝ) * min (d : ℝ) h ≤ 6 * d * h := by nlinarith
    have h2 : 6 * (d : ℝ) * h ≤ 8 * d * (2 + Real.log h) * h := by nlinarith [mul_nonneg (mul_nonneg hd0 hh0) hlogh]
    linarith
  · -- β ≠ 0
    set S := ((Finset.univ : Finset (ZMod d)).erase 0).erase β with hS
    have hFβ0 := F_nonneg h (zmodToCircle d β)
    have hadd : ∀ x : ZMod d, zmodToCircle d x + zmodToCircle d (β - x) = zmodToCircle d β := by
      intro x
      unfold zmodToCircle
      rw [← AddCircle.coe_add]
      have hval : x.val + (β - x).val = β.val + d * ((x.val + (β - x).val) / d) := by
        have hm : (x.val + (β - x).val) % d = β.val := by
          have := ZMod.val_add x (β - x)
          rw [add_sub_cancel] at this
          exact this.symm
        have := Nat.mod_add_div (x.val + (β - x).val) d
        omega
      have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
      have e : (x.val : ℝ) / d + ((β - x).val : ℝ) / d =
          (β.val : ℝ) / d + ((x.val + (β - x).val) / d : ℕ) := by
        have : ((x.val + (β - x).val : ℕ) : ℝ) = (β.val : ℝ) + d * (((x.val + (β - x).val) / d : ℕ) : ℝ) := by
          exact_mod_cast hval
        push_cast at this
        field_simp
        linarith
      rw [e]
      generalize ((x.val + (β - x).val) / d) = k
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        rw [show (β.val : ℝ) / d + ((k : ℝ) + 1) = ((β.val : ℝ) / d + k) + 1 by ring,
          AddCircle.coe_add_period (p := (1:ℝ))]
        exact ih
    have hterm : ∀ x ∈ S, F_weight h (zmodToCircle d x) * F_weight h (zmodToCircle d (β - x)) ≤
        2 * F_weight h (zmodToCircle d β) *
          (F_weight h (zmodToCircle d x) + F_weight h (zmodToCircle d (β - x))) := by
      intro x _
      have := F_mul_le h (zmodToCircle d x) (zmodToCircle d (β - x))
      rw [hadd] at this
      linarith
    have hsum1 : ∑ x ∈ S, F_weight h (zmodToCircle d x) ≤ 2 * d * (2 + Real.log h) := by
      calc ∑ x ∈ S, F_weight h (zmodToCircle d x)
          ≤ ∑ x ∈ (Finset.univ : Finset (ZMod d)).erase 0, F_weight h (zmodToCircle d x) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun x _ _ => F_nonneg h _)
        _ ≤ 2 * d * (2 + Real.log h) := F_sum_nonzero_le hh hd
    have hsum2 : ∑ x ∈ S, F_weight h (zmodToCircle d (β - x)) ≤ 2 * d * (2 + Real.log h) := by
      have himg : ∑ x ∈ S, F_weight h (zmodToCircle d (β - x)) =
          ∑ y ∈ S.image (fun x => β - x), F_weight h (zmodToCircle d y) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact sub_right_injective hab
      rw [himg]
      calc ∑ y ∈ S.image (fun x => β - x), F_weight h (zmodToCircle d y)
          ≤ ∑ x ∈ (Finset.univ : Finset (ZMod d)).erase 0, F_weight h (zmodToCircle d x) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro y hy
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
              simp only [hS, Finset.mem_erase, Finset.mem_univ, and_true] at hx
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              intro h0
              apply hx.1
              have : β - x = 0 := h0
              exact (sub_eq_zero.mp this).symm
            · intro y _ _; exact F_nonneg h _
        _ ≤ 2 * d * (2 + Real.log h) := F_sum_nonzero_le hh hd
    calc ∑ x ∈ S, F_weight h (zmodToCircle d x) * F_weight h (zmodToCircle d (β - x))
        ≤ ∑ x ∈ S, 2 * F_weight h (zmodToCircle d β) *
          (F_weight h (zmodToCircle d x) + F_weight h (zmodToCircle d (β - x))) :=
          Finset.sum_le_sum hterm
      _ = 2 * F_weight h (zmodToCircle d β) *
          (∑ x ∈ S, F_weight h (zmodToCircle d x) + ∑ x ∈ S, F_weight h (zmodToCircle d (β - x))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * F_weight h (zmodToCircle d β) * (2 * d * (2 + Real.log h) + 2 * d * (2 + Real.log h)) := by
          apply mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
      _ = 8 * (d : ℝ) * (2 + Real.log h) * F_weight h (zmodToCircle d β) := by ring


-- \label{lem:F}
theorem lem_F {h : ℕ} (hh : 2 ≤ h) :
    (∀ x y : AddCircle (1 : ℝ),
      F_weight h x * F_weight h y ≤
        2 * F_weight h (x + y) * (F_weight h x + F_weight h y)) ∧
    (∀ (g : ℕ) [NeZero g] (θ : AddCircle (1 : ℝ)), 1 ≤ g →
      ∑ j : ZMod g, F_weight h (θ + zmodToCircle g j) ≤
        2 * (h : ℝ) + 2 * (g : ℝ) * (2 + Real.log h)) ∧
    (∀ (d : ℕ) [NeZero d], 2 ≤ d →
      (∑ x ∈ (Finset.univ : Finset (ZMod d)).erase 0, F_weight h (zmodToCircle d x) ≤
        2 * (d : ℝ) * (2 + Real.log h)) ∧
      (∑ x ∈ (Finset.univ : Finset (ZMod d)).erase 0, (F_weight h (zmodToCircle d x)) ^ 2 ≤
        6 * (d : ℝ) * (min d h : ℝ))) ∧
    (∀ (d : ℕ) [NeZero d] (β : ZMod d), 2 ≤ d →
      ∑ x ∈ ((Finset.univ : Finset (ZMod d)).erase 0).erase β,
        F_weight h (zmodToCircle d x) * F_weight h (zmodToCircle d (β - x)) ≤
        8 * (d : ℝ) * (2 + Real.log h) * F_weight h (zmodToCircle d β)) := by
  refine ⟨fun x y => F_mul_le h x y, fun g _ θ hg => F_sum_shift_le hh hg θ,
    fun d _ hd => ⟨F_sum_nonzero_le hh hd, F_sq_sum_nonzero_le hh hd⟩,
    fun d _ β hd => F_conv_le hh hd β⟩

/-! ### `lem_peel` -/

-- \label{lem:peel}
theorem lem_peel {h g : ℕ} [NeZero g] (hh : 2 ≤ h) (hg : h ≤ g)
    (y₁ y₂ : AddCircle (1 : ℝ)) :
    ∑ α : ZMod g,
      F_weight h (zmodToCircle g α + y₁) * F_weight h (-zmodToCircle g α + y₂) ≤
      8 * (g : ℝ) * (3 + Real.log h) * F_weight h (y₁ + y₂) := by
  have hg1 : 1 ≤ g := le_trans (by omega) hg
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg1
  have hh0 : (0 : ℝ) ≤ h := by positivity
  have hgh : (h : ℝ) ≤ g := by exact_mod_cast hg
  have hFy := F_nonneg h (y₁ + y₂)
  have hterm : ∀ α : ZMod g,
      F_weight h (zmodToCircle g α + y₁) * F_weight h (-zmodToCircle g α + y₂) ≤
      2 * F_weight h (y₁ + y₂) *
        (F_weight h (zmodToCircle g α + y₁) + F_weight h (-zmodToCircle g α + y₂)) := by
    intro α
    have := F_mul_le h (zmodToCircle g α + y₁) (-zmodToCircle g α + y₂)
    have e : zmodToCircle g α + y₁ + (-zmodToCircle g α + y₂) = y₁ + y₂ := by abel
    rw [e] at this
    linarith
  have hs1 : ∑ α : ZMod g, F_weight h (zmodToCircle g α + y₁) ≤ 2 * h + 2 * g * (2 + Real.log h) := by
    have := F_sum_shift_le (h := h) (g := g) hh hg1 y₁
    refine le_trans (le_of_eq ?_) this
    apply Finset.sum_congr rfl
    intro α _
    rw [add_comm]
  have hs2 : ∑ α : ZMod g, F_weight h (-zmodToCircle g α + y₂) ≤ 2 * h + 2 * g * (2 + Real.log h) := by
    have := F_sum_shift_le (h := h) (g := g) hh hg1 y₂
    refine le_trans (le_of_eq ?_) this
    rw [← Equiv.sum_comp (Equiv.neg (ZMod g)) (fun α => F_weight h (-zmodToCircle g α + y₂))]
    apply Finset.sum_congr rfl
    intro α _
    simp only [Equiv.neg_apply]
    rw [zmodToCircle_neg, neg_neg, add_comm]
  have hbound : 2 * (h : ℝ) + 2 * g * (2 + Real.log h) ≤ 2 * g * (3 + Real.log h) := by nlinarith
  calc ∑ α : ZMod g,
      F_weight h (zmodToCircle g α + y₁) * F_weight h (-zmodToCircle g α + y₂)
      ≤ ∑ α : ZMod g, 2 * F_weight h (y₁ + y₂) *
        (F_weight h (zmodToCircle g α + y₁) + F_weight h (-zmodToCircle g α + y₂)) :=
        Finset.sum_le_sum (fun α _ => hterm α)
    _ = 2 * F_weight h (y₁ + y₂) *
        (∑ α : ZMod g, F_weight h (zmodToCircle g α + y₁) +
          ∑ α : ZMod g, F_weight h (-zmodToCircle g α + y₂)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * F_weight h (y₁ + y₂) * (2 * g * (3 + Real.log h) + 2 * g * (3 + Real.log h)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = 8 * (g : ℝ) * (3 + Real.log h) * F_weight h (y₁ + y₂) := by ring


/-! ### Euler products over divisors of a squarefree number -/

theorem prod_subset_dvd {q : ℕ} {t : Finset ℕ} (ht : t ⊆ q.primeFactors) : (∏ p ∈ t, p) ∣ q :=
  (Finset.prod_dvd_prod_of_subset _ _ _ ht).trans (Nat.prod_primeFactors_dvd q)

theorem prod_subset_squarefree {q : ℕ} (hsf : Squarefree q) {t : Finset ℕ} (ht : t ⊆ q.primeFactors) :
    Squarefree (∏ p ∈ t, p) := hsf.squarefree_of_dvd (prod_subset_dvd ht)

theorem primeFactors_prod_subset {q : ℕ} {t : Finset ℕ} (ht : t ⊆ q.primeFactors) :
    (∏ p ∈ t, p).primeFactors = t := by
  apply Nat.primeFactors_prod
  intro p hp
  exact Nat.prime_of_mem_primeFactors (ht hp)

theorem prod_subset_injOn {q : ℕ} : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) q.primeFactors.powerset := by
  intro a ha b hb hab
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at ha hb
  have := congrArg Nat.primeFactors hab
  rwa [primeFactors_prod_subset ha, primeFactors_prod_subset hb] at this

theorem divisors_eq_image {q : ℕ} (hsf : Squarefree q) :
    q.divisors = q.primeFactors.powerset.image (fun t => ∏ p ∈ t, p) := by
  ext m
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hm, _⟩
    refine ⟨m.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd hm)⟩
    exact Nat.primeFactors_mono hm hsf.ne_zero
  · rintro ⟨t, ht, rfl⟩
    exact ⟨prod_subset_dvd ht, hsf.ne_zero⟩

/-- Sum over divisors of a squarefree `q` as a sum over subsets of its prime factors. -/
theorem sum_divisors_eq_sum_powerset {q : ℕ} (hsf : Squarefree q) (f : ℕ → ℝ) :
    ∑ m ∈ q.divisors, f m = ∑ t ∈ q.primeFactors.powerset, f (∏ p ∈ t, p) := by
  rw [divisors_eq_image hsf, Finset.sum_image prod_subset_injOn]

theorem sum_divisors_eq_prod {q : ℕ} (hsf : Squarefree q) (f : ℕ → ℝ)
    (hf : ∀ t ⊆ q.primeFactors, f (∏ p ∈ t, p) = ∏ p ∈ t, f p) :
    ∑ m ∈ q.divisors, f m = ∏ p ∈ q.primeFactors, (1 + f p) := by
  rw [sum_divisors_eq_sum_powerset hsf, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro t ht
  exact hf t (Finset.mem_powerset.mp ht)

theorem primeFactors_prime {p : ℕ} (hp : p.Prime) : p.primeFactors = {p} := hp.primeFactors

theorem totient_primeFactors_prod {q : ℕ} (hsf : Squarefree q) {t : Finset ℕ} (ht : t ⊆ q.primeFactors) :
    ((∏ p ∈ t, p).totient : ℝ) = ∏ p ∈ t, ((p : ℝ) - 1) := by
  have hsf' := prod_subset_squarefree hsf ht
  have h := Nat.totient_mul_prod_primeFactors (∏ p ∈ t, p)
  rw [Nat.prod_primeFactors_of_squarefree hsf', primeFactors_prod_subset ht] at h
  -- `h` now reads `φ * ∏ p = ∏ p * ∏ (p - 1)`
  have hpos : (0 : ℝ) < ∏ p ∈ t, (p : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors (ht hp)).pos
  have h' : ((∏ p ∈ t, p).totient : ℝ) * ∏ p ∈ t, (p : ℝ) = (∏ p ∈ t, (p : ℝ)) * ∏ p ∈ t, ((p : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast at this
    convert this using 2 <;> try (rw [Finset.prod_natCast])
    · symm
      push_cast
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors (ht hp)).one_le, Nat.cast_one]
  -- cancel
  have := mul_right_cancel₀ hpos.ne' (by rw [h', mul_comm] : ((∏ p ∈ t, p).totient : ℝ) * ∏ p ∈ t, (p : ℝ) =
    (∏ p ∈ t, ((p : ℝ) - 1)) * ∏ p ∈ t, (p : ℝ))
  exact this

theorem P_eq_prod {q : ℕ} (hsf : Squarefree q) : P q = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  unfold P
  have h := totient_primeFactors_prod hsf (t := q.primeFactors) (subset_refl _)
  rw [Nat.prod_primeFactors_of_squarefree hsf] at h
  rw [h, Finset.prod_div_distrib]
  congr 1
  rw [← Nat.cast_prod]
  exact congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hsf).symm

theorem prime_ge_two {q p : ℕ} (hp : p ∈ q.primeFactors) : (2 : ℝ) ≤ p := by
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le


theorem euler_i {q : ℕ} (hsf : Squarefree q) {c : ℝ} (hc : 1 ≤ c) :
    ∏ p ∈ q.primeFactors, (1 + c / (p : ℝ)) ≤ (P q) ^ c := by
  rw [P_eq_prod hsf, ← Real.finsetProd_rpow _ _ (fun p hp => by
    have := prime_ge_two hp; exact div_nonneg (by linarith) (by linarith))]
  apply Finset.prod_le_prod₀
  · intro p hp
    have := prime_ge_two hp
    have hp0 : (0 : ℝ) < p := by linarith
    positivity
  · intro p hp
    have hp2 := prime_ge_two hp
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hbern : 1 + c * (1 / ((p : ℝ) - 1)) ≤ (1 + 1 / ((p : ℝ) - 1)) ^ c :=
      one_add_mul_self_le_rpow_one_add (by
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by positivity
        linarith) hc
    have heq : 1 + 1 / ((p : ℝ) - 1) = (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp
      ring
    rw [heq] at hbern
    calc 1 + c / (p : ℝ) ≤ 1 + c * (1 / ((p : ℝ) - 1)) := by
          have : c / (p : ℝ) ≤ c * (1 / ((p : ℝ) - 1)) := by
            rw [div_eq_mul_one_div, div_eq_mul_one_div]
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            rw [one_mul]
            exact one_div_le_one_div_of_le hp1 (by linarith [hp2])
          linarith
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ c := hbern

theorem P_nonneg (q : ℕ) : 0 ≤ P q := by unfold P; positivity

theorem P_ge_one {q : ℕ} (hq : q ≠ 0) : 1 ≤ P q := by
  unfold P
  have hφ : 0 < Nat.totient q := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)
  have hφ' : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  rw [le_div_iff₀ (by exact_mod_cast hφ)]
  linarith


theorem euler_ii_a {q : ℕ} (hsf : Squarefree q) :
    ∑ m ∈ q.divisors, (1 : ℝ) / (Nat.totient m : ℝ) = P q := by
  rw [sum_divisors_eq_prod hsf (fun m => (1 : ℝ) / (Nat.totient m : ℝ)) ?_]
  · rw [P_eq_prod hsf]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 := prime_ge_two hp
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp), Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]
    push_cast
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [eq_div_iff hne, add_mul, one_mul, div_mul_cancel₀ _ hne]
    ring
  · intro t ht
    rw [totient_primeFactors_prod hsf ht, Finset.prod_div_distrib]
    simp only [Finset.prod_const_one]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors (ht hp)), Nat.cast_sub (Nat.prime_of_mem_primeFactors (ht hp)).one_le]
    simp

theorem euler_ii_b {q : ℕ} (hsf : Squarefree q) :
    ∑ m ∈ q.divisors, (m : ℝ) / (Nat.totient m : ℝ) ^ 2 ≤ (P q) ^ 2 := by
  rw [sum_divisors_eq_prod hsf (fun m => (m : ℝ) / (Nat.totient m : ℝ) ^ 2) ?_]
  · rw [P_eq_prod hsf, ← Finset.prod_pow]
    apply Finset.prod_le_prod₀
    · intro p hp
      have hp2 := prime_ge_two hp
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · intro p hp
      have hp2 := prime_ge_two hp
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp), Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]
      push_cast
      rw [div_pow]
      have hsq : (0 : ℝ) < ((p:ℝ) - 1) ^ 2 := by positivity
      rw [le_div_iff₀ hsq]
      have e : (1 + (p:ℝ) / ((p:ℝ) - 1) ^ 2) * ((p:ℝ) - 1) ^ 2 = ((p:ℝ) - 1) ^ 2 + p := by
        field_simp
      rw [e]
      nlinarith
  · intro t ht
    rw [totient_primeFactors_prod hsf ht, ← Finset.prod_pow, Finset.prod_div_distrib, Nat.cast_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors (ht hp)), Nat.cast_sub (Nat.prime_of_mem_primeFactors (ht hp)).one_le]
    push_cast
    ring

theorem sum_divisors_dvd_eq {q w : ℕ} (hsf : Squarefree q) (hw : w ∣ q) (f : ℕ → ℝ) :
    ∑ m ∈ q.divisors.filter (fun m => w ∣ m), f m = ∑ m ∈ (q / w).divisors, f (w * m) := by
  have hq0 : q ≠ 0 := hsf.ne_zero
  have hw0 : w ≠ 0 := by rintro rfl; exact hq0 (zero_dvd_iff.mp hw)
  symm
  apply Finset.sum_nbij' (fun m => w * m) (fun m => m / w)
  · intro m hm
    simp only [Nat.mem_divisors] at hm
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hq0⟩, dvd_mul_right w m⟩
    obtain ⟨c, hc⟩ := hm.1
    refine ⟨c, ?_⟩
    calc q = w * (q / w) := (Nat.mul_div_cancel' hw).symm
      _ = w * (m * c) := by rw [hc]
      _ = w * m * c := by ring
  · intro m hm
    simp only [Finset.mem_filter, Nat.mem_divisors] at hm
    obtain ⟨⟨hmq, _⟩, hwm⟩ := hm
    simp only [Nat.mem_divisors]
    refine ⟨?_, ?_⟩
    · have h1 : w * (m / w) ∣ w * (q / w) := by
        rw [Nat.mul_div_cancel' hwm, Nat.mul_div_cancel' hw]
        exact hmq
      exact (mul_dvd_mul_iff_left hw0).mp h1
    · exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hw) (Nat.pos_of_ne_zero hw0)).ne'
  · intro m hm
    exact Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hw0)
  · intro m hm
    simp only [Finset.mem_filter] at hm
    exact Nat.mul_div_cancel' hm.2
  · intro m _; rfl


theorem P_le_of_dvd {q w : ℕ} (hsf : Squarefree q) (hw : w ∣ q) : P w ≤ P q := by
  have hwsf := hsf.squarefree_of_dvd hw
  rw [P_eq_prod hwsf, P_eq_prod hsf]
  apply Finset.prod_le_prod_of_subset_of_one_le₀ (Nat.primeFactors_mono hw hsf.ne_zero)
  · intro p hp
    have := prime_ge_two hp
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  · intro p hp _
    have := prime_ge_two hp
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [le_div_iff₀ this]
    linarith

theorem coprime_div_of_squarefree {q w m : ℕ} (hsf : Squarefree q) (hwm : w ∣ m) (hmq : m ∣ q) :
    Nat.Coprime w (m / w) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpw : p ∣ w := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpm : p ∣ m / w := hpd.trans (Nat.gcd_dvd_right _ _)
  have : p * p ∣ m := by
    obtain ⟨c, hc⟩ := hpm
    obtain ⟨c', hc'⟩ := hpw
    refine ⟨c' * c, ?_⟩
    calc m = w * (m / w) := (Nat.mul_div_cancel' hwm).symm
      _ = (p * c') * (p * c) := by rw [hc, hc']
      _ = p * p * (c' * c) := by ring
  exact hp.not_isUnit (hsf p (this.trans hmq))

theorem euler_ii_c {q w : ℕ} (hsf : Squarefree q) (hw : w ∈ q.divisors) :
    (∑ m ∈ q.divisors.filter (fun m => w ∣ m), (m : ℝ) / (Nat.totient m : ℝ) ^ 2 ≤
      ((w : ℝ) / (Nat.totient w : ℝ) ^ 2) * (P q) ^ 2) ∧
    (((w : ℝ) / (Nat.totient w : ℝ) ^ 2) * (P q) ^ 2 ≤ (P q) ^ 3 / (Nat.totient w : ℝ)) := by
  have hwd : w ∣ q := (Nat.mem_divisors.mp hw).1
  have hq0 : q ≠ 0 := hsf.ne_zero
  have hw0 : w ≠ 0 := by rintro rfl; exact hq0 (zero_dvd_iff.mp hwd)
  have hqw_sf : Squarefree (q / w) := hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hwd)
  constructor
  · rw [sum_divisors_dvd_eq hsf hwd]
    have heq : ∑ m ∈ (q / w).divisors, ((w * m : ℕ) : ℝ) / (Nat.totient (w * m) : ℝ) ^ 2 =
        ((w : ℝ) / (Nat.totient w : ℝ) ^ 2) * ∑ m ∈ (q / w).divisors, (m : ℝ) / (Nat.totient m : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hmd : m ∣ q / w := (Nat.mem_divisors.mp hm).1
      have hwm : w * m ∣ q := by
        obtain ⟨c, hc⟩ := hmd
        refine ⟨c, ?_⟩
        calc q = w * (q / w) := (Nat.mul_div_cancel' hwd).symm
          _ = w * (m * c) := by rw [hc]
          _ = w * m * c := by ring
      have hcop : Nat.Coprime w m := by
        have := coprime_div_of_squarefree hsf (dvd_mul_right w m) hwm
        rwa [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hw0)] at this
      rw [Nat.totient_mul hcop]
      push_cast
      ring
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ m ∈ (q / w).divisors, (m : ℝ) / (Nat.totient m : ℝ) ^ 2 ≤ (P (q / w)) ^ 2 := euler_ii_b hqw_sf
      _ ≤ (P q) ^ 2 := pow_le_pow_left₀ (P_nonneg _) (P_le_of_dvd hsf (Nat.div_dvd_of_dvd hwd)) 2
  · have hφ : (0 : ℝ) < Nat.totient w := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hw0)
    have hPw : (w : ℝ) / Nat.totient w ≤ P q := P_le_of_dvd hsf hwd
    rw [le_div_iff₀ hφ]
    calc (w : ℝ) / (Nat.totient w : ℝ) ^ 2 * (P q) ^ 2 * Nat.totient w
        = ((w : ℝ) / Nat.totient w) * (P q) ^ 2 := by field_simp
      _ ≤ P q * (P q) ^ 2 := mul_le_mul_of_nonneg_right hPw (by positivity)
      _ = P q ^ 3 := by ring


theorem omega_prod_subset {q : ℕ} {t : Finset ℕ} (ht : t ⊆ q.primeFactors) :
    omega (∏ p ∈ t, p) = t.card := by
  unfold omega
  rw [primeFactors_prod_subset ht]

theorem euler_iii {q : ℕ} (hsf : Squarefree q) {c : ℝ} (j : ℕ) (hc : 1 ≤ c) :
    ∑ w ∈ q.divisors,
      c ^ (omega w) * ((w : ℝ) / (Nat.totient w : ℝ)) ^ j / (w : ℝ) ≤
      (P q) ^ (c * (2 : ℝ) ^ j) := by
  have hc0 : 0 ≤ c := by linarith
  rw [sum_divisors_eq_prod hsf
    (fun w => c ^ (omega w) * ((w : ℝ) / (Nat.totient w : ℝ)) ^ j / (w : ℝ)) ?_]
  · have hc2 : 1 ≤ c * (2 : ℝ) ^ j := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    refine le_trans ?_ (euler_i hsf hc2)
    apply Finset.prod_le_prod₀
    · intro p hp
      have hp2 := prime_ge_two hp
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · intro p hp
      have hp2 := prime_ge_two hp
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hratio : ((p : ℝ) / (Nat.totient p : ℝ)) = (p : ℝ) / ((p : ℝ) - 1) := by
        rw [Nat.totient_prime hpp, Nat.cast_sub hpp.one_le, Nat.cast_one]
      have hratio_le : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hp1]
        linarith
      have hratio_pos : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by positivity
      have hpow : ((p : ℝ) / ((p : ℝ) - 1)) ^ j ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ hratio_pos hratio_le j
      have homega : omega p = 1 := by unfold omega; rw [primeFactors_prime hpp]; simp
      rw [homega, pow_one, hratio]
      have hle : c * ((p : ℝ) / ((p : ℝ) - 1)) ^ j / p ≤ c * (2 : ℝ) ^ j / p := by
        apply div_le_div_of_nonneg_right _ hp0.le
        exact mul_le_mul_of_nonneg_left hpow hc0
      linarith
  · intro t ht
    rw [omega_prod_subset ht, totient_primeFactors_prod hsf ht, Nat.cast_prod]
    have hcard : c ^ t.card = ∏ p ∈ t, c := by
      rw [Finset.prod_const]
    simp only [div_pow, ← Finset.prod_pow, hcard, div_div, mul_div_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (ht hp)
    have homega : omega p = 1 := by unfold omega; rw [primeFactors_prime hpp]; simp
    rw [homega, pow_one, Nat.totient_prime hpp, Nat.cast_sub hpp.one_le, Nat.cast_one]


/-! ### Euler (iv): admissible vectors -/open Finset

theorem prime_dvd_finset_lcm {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℕ) :
    p ∣ s.lcm f ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    change p ∣ Nat.lcm (f a) (s.lcm f) ↔ _
    rw [Nat.Prime.dvd_lcm hp, ih, Finset.exists_mem_insert]

/-- Signature of a divisor vector: for each prime `p ∣ q`, the set of coordinates divisible by `p`. -/
def sig {q k : ℕ} (qvec : Fin k → ℕ) (p : q.primeFactors) : Finset (Fin k) :=
  univ.filter (fun i => (p : ℕ) ∣ qvec i)

/-- The divisor vector reconstructed from a signature. -/
def vecOf {q k : ℕ} (S : q.primeFactors → Finset (Fin k)) (i : Fin k) : ℕ :=
  ∏ p ∈ q.primeFactors.attach.filter (fun p => i ∈ S p), (p : ℕ)

theorem attach_filter_image {q k : ℕ} (S : q.primeFactors → Finset (Fin k)) (i : Fin k) :
    (q.primeFactors.attach.filter (fun p => i ∈ S p)).image (fun p : q.primeFactors => (p : ℕ)) =
      q.primeFactors.filter (fun p => ∃ hp : p ∈ q.primeFactors, i ∈ S ⟨p, hp⟩) := by
  ext p
  simp only [mem_image, mem_filter, mem_attach, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, a.2, ha⟩
  · rintro ⟨hp, hp', hi⟩; exact ⟨⟨p, hp⟩, hi, rfl⟩

theorem vecOf_eq {q k : ℕ} (S : q.primeFactors → Finset (Fin k)) (i : Fin k) :
    vecOf S i = ∏ p ∈ q.primeFactors.filter (fun p => ∃ hp : p ∈ q.primeFactors, i ∈ S ⟨p, hp⟩), p := by
  unfold vecOf
  rw [← attach_filter_image S i, Finset.prod_image]
  intro a _ b _ h; exact Subtype.ext h

theorem vecOf_subset {q k : ℕ} (S : q.primeFactors → Finset (Fin k)) (i : Fin k) :
    q.primeFactors.filter (fun p => ∃ hp : p ∈ q.primeFactors, i ∈ S ⟨p, hp⟩) ⊆ q.primeFactors :=
  filter_subset _ _

theorem vecOf_mem {q k : ℕ} (hsf : Squarefree q) (S : q.primeFactors → Finset (Fin k)) (i : Fin k) :
    vecOf S i ∈ q.divisors := by
  rw [vecOf_eq]
  exact Nat.mem_divisors.mpr ⟨prod_subset_dvd (vecOf_subset S i), hsf.ne_zero⟩

theorem sig_vecOf {q k : ℕ} (S : q.primeFactors → Finset (Fin k)) : sig (vecOf S) = S := by
  funext p
  ext i
  simp only [sig, mem_filter, mem_univ, true_and]
  rw [vecOf_eq, (Prime.dvd_finsetProd_iff (Nat.prime_of_mem_primeFactors p.2).prime)]
  constructor
  · rintro ⟨r, hr, hpr⟩
    rw [mem_filter] at hr
    have hrp : (p : ℕ) = r := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors p.2)
      (Nat.prime_of_mem_primeFactors hr.1)).mp hpr
    obtain ⟨hrp', hi⟩ := hr.2
    subst hrp
    exact hi
  · intro hi
    refine ⟨p, ?_, dvd_rfl⟩
    exact mem_filter.mpr ⟨p.2, p.2, hi⟩

theorem vecOf_sig {q k : ℕ} (hsf : Squarefree q) {qvec : Fin k → ℕ}
    (hq : ∀ i, qvec i ∈ q.divisors) : vecOf (sig (q := q) qvec) = qvec := by
  funext i
  have hdvd : qvec i ∣ q := (Nat.mem_divisors.mp (hq i)).1
  have hsf' : Squarefree (qvec i) := hsf.squarefree_of_dvd hdvd
  rw [vecOf_eq, ← Nat.prod_primeFactors_of_squarefree hsf']
  congr 1
  ext p
  simp only [mem_filter, sig, mem_univ, true_and]
  constructor
  · rintro ⟨hpq, hpq', hi⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpq, hi, hsf'.ne_zero⟩
  · intro hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpq : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans hdvd, hsf.ne_zero⟩
    exact ⟨hpq, hpq, hpd⟩

/-- Local factor at the prime `p` for a set `T` of coordinates divisible by `p`. -/
noncomputable def loc {k : ℕ} (p : ℕ) (T : Finset (Fin k)) : ℝ :=
  if T = ∅ then 1 else ((p : ℝ) / ((p : ℝ) - 1)) ^ T.card / p

theorem primeFactors_vecOf {q k : ℕ} (S : q.primeFactors → Finset (Fin k)) (i : Fin k) :
    (vecOf S i).primeFactors =
      q.primeFactors.filter (fun p => ∃ hp : p ∈ q.primeFactors, i ∈ S ⟨p, hp⟩) := by
  rw [vecOf_eq, primeFactors_prod_subset (vecOf_subset S i)]

theorem ratio_vecOf {q k : ℕ} (hsf : Squarefree q) (S : q.primeFactors → Finset (Fin k)) (i : Fin k) :
    (vecOf S i : ℝ) / (Nat.totient (vecOf S i) : ℝ) =
      ∏ p ∈ q.primeFactors.attach, (if i ∈ S p then (p : ℝ) / ((p : ℝ) - 1) else 1) := by
  have hsub := vecOf_subset S i
  have hφ := totient_primeFactors_prod hsf hsub
  rw [← vecOf_eq] at hφ
  have hpos : (0 : ℝ) < ∏ p ∈ (vecOf S i).primeFactors, ((p : ℝ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := prime_ge_two hp
    linarith
  have hnum : (vecOf S i : ℝ) = ∏ p ∈ (vecOf S i).primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd (vecOf_mem hsf S i |> Nat.dvd_of_mem_divisors))]
  rw [hφ, hnum, primeFactors_vecOf, ← Finset.prod_div_distrib]
  rw [Finset.prod_filter]
  rw [← Finset.prod_attach q.primeFactors (fun p => if ∃ hp : p ∈ q.primeFactors, i ∈ S ⟨p, hp⟩ then (p : ℝ) / ((p : ℝ) - 1) else 1)]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hi : i ∈ S p
  · have : (∃ hp : (p : ℕ) ∈ q.primeFactors, i ∈ S ⟨(p : ℕ), hp⟩) := ⟨p.2, hi⟩
    rw [if_pos this, if_pos hi]
  · have : ¬ (∃ hp : (p : ℕ) ∈ q.primeFactors, i ∈ S ⟨(p : ℕ), hp⟩) := by
      rintro ⟨hp, h⟩; exact hi h
    rw [if_neg this, if_neg hi]

theorem prod_ratio_vecOf {q k : ℕ} (hsf : Squarefree q) (S : q.primeFactors → Finset (Fin k)) :
    ∏ i : Fin k, (vecOf S i : ℝ) / (Nat.totient (vecOf S i) : ℝ) =
      ∏ p ∈ q.primeFactors.attach, ((p : ℝ) / ((p : ℝ) - 1)) ^ (S p).card := by
  simp_rw [ratio_vecOf hsf S]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro p _
  rw [← Finset.prod_filter]
  rw [Finset.prod_const]
  simp

theorem lcm_vecOf {q k : ℕ} (hsf : Squarefree q) (S : q.primeFactors → Finset (Fin k)) :
    (L_vec (vecOf S) : ℝ) =
      ∏ p ∈ q.primeFactors.attach, (if S p = ∅ then 1 else (p : ℝ)) := by
  -- L is squarefree divisor of q
  have hL_dvd : L_vec (vecOf (q := q) S) ∣ q := by
    unfold L_vec
    rw [Finset.lcm_dvd_iff]
    intro i _
    exact Nat.dvd_of_mem_divisors (vecOf_mem hsf S i)
  have hLsf : Squarefree (L_vec (vecOf (q := q) S)) := hsf.squarefree_of_dvd hL_dvd
  have hpf : (L_vec (vecOf (q := q) S)).primeFactors =
      q.primeFactors.filter (fun p => ∃ hp : p ∈ q.primeFactors, S ⟨p, hp⟩ ≠ ∅) := by
    ext p
    simp only [mem_filter]
    constructor
    · intro hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpL := Nat.dvd_of_mem_primeFactors hp
      have hpq : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpL.trans hL_dvd, hsf.ne_zero⟩
      refine ⟨hpq, hpq, ?_⟩
      unfold L_vec at hpL
      obtain ⟨i, _, hi⟩ := (prime_dvd_finset_lcm hpp _ _).mp hpL
      rw [vecOf_eq, Prime.dvd_finsetProd_iff hpp.prime] at hi
      obtain ⟨r, hr, hpr⟩ := hi
      rw [mem_filter] at hr
      have : p = r := (Nat.prime_dvd_prime_iff_eq hpp (Nat.prime_of_mem_primeFactors hr.1)).mp hpr
      subst this
      obtain ⟨_, hi'⟩ := hr.2
      exact Finset.nonempty_iff_ne_empty.mp ⟨i, hi'⟩
    · rintro ⟨hpq, hpq', hne⟩
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpp := Nat.prime_of_mem_primeFactors hpq
      have hpi : p ∣ vecOf S i := by
        rw [vecOf_eq, Prime.dvd_finsetProd_iff hpp.prime]
        exact ⟨p, mem_filter.mpr ⟨hpq, hpq, hi⟩, dvd_rfl⟩
      have hpL : p ∣ L_vec (vecOf (q := q) S) := by
        unfold L_vec
        exact hpi.trans (Finset.dvd_lcm (Finset.mem_univ i))
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpL, hLsf.ne_zero⟩
  have hcast : (L_vec (vecOf (q := q) S) : ℝ) = ∏ p ∈ (L_vec (vecOf (q := q) S)).primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hLsf]
  rw [hcast, hpf, Finset.prod_filter,
    ← Finset.prod_attach q.primeFactors (fun p => if ∃ hp : p ∈ q.primeFactors, S ⟨p, hp⟩ ≠ ∅ then (p : ℝ) else 1)]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : S p = ∅
  · have : ¬ ∃ hp : (p : ℕ) ∈ q.primeFactors, S ⟨(p : ℕ), hp⟩ ≠ ∅ := by
      rintro ⟨_, h'⟩; exact h' h
    rw [if_neg this, if_pos h]
  · have : ∃ hp : (p : ℕ) ∈ q.primeFactors, S ⟨(p : ℕ), hp⟩ ≠ ∅ := ⟨p.2, h⟩
    rw [if_pos this, if_neg h]

theorem weight_vecOf {q k : ℕ} (hsf : Squarefree q) (S : q.primeFactors → Finset (Fin k)) :
    (∏ i : Fin k, (vecOf S i : ℝ) / (Nat.totient (vecOf S i) : ℝ)) / (L_vec (vecOf S) : ℝ) =
      ∏ p ∈ q.primeFactors.attach, loc (p : ℕ) (S p) := by
  rw [prod_ratio_vecOf hsf, lcm_vecOf hsf, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p _
  unfold loc
  by_cases h : S p = ∅
  · rw [if_pos h, if_pos h, h]
    simp
  · rw [if_neg h, if_neg h]

theorem admissible_vecOf_iff {q k : ℕ} (S : q.primeFactors → Finset (Fin k)) :
    Admissible (vecOf S) ↔ ∀ p, S p = ∅ ∨ 2 ≤ (S p).card := by
  constructor
  · intro hA p
    by_cases h : S p = ∅
    · exact Or.inl h
    · right
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have hpp := Nat.prime_of_mem_primeFactors p.2
      have hmem : (p : ℕ) ∈ Finset.univ.biUnion (fun i => (vecOf S i).primeFactors) := by
        rw [Finset.mem_biUnion]
        refine ⟨i, Finset.mem_univ _, ?_⟩
        rw [primeFactors_vecOf]
        exact mem_filter.mpr ⟨p.2, p.2, hi⟩
      have := hA p hmem
      have heq : Finset.univ.filter (fun i => (p : ℕ) ∣ vecOf S i) = S p := by
        have := congrFun (sig_vecOf S) p
        exact this
      rwa [heq] at this
  · intro hS p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨i, _, hi⟩ := hp
    rw [primeFactors_vecOf, mem_filter] at hi
    obtain ⟨hpq, hpq', hii⟩ := hi
    have hne : S ⟨p, hpq⟩ ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨i, hii⟩
    have heq : Finset.univ.filter (fun i => p ∣ vecOf S i) = S ⟨p, hpq⟩ := congrFun (sig_vecOf S) ⟨p, hpq⟩
    rw [heq]
    rcases hS ⟨p, hpq⟩ with h | h
    · exact absurd h hne
    · exact h


theorem sum_admissible_eq {q k : ℕ} (hsf : Squarefree q) :
    ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin k => q.divisors)).filter Admissible,
        (∏ i : Fin k, (qvec i : ℝ) / (Nat.totient (qvec i) : ℝ)) / (L_vec qvec : ℝ) =
      ∏ p ∈ q.primeFactors.attach,
        ∑ T ∈ (univ : Finset (Finset (Fin k))).filter (fun T => T = ∅ ∨ 2 ≤ T.card), loc (p : ℕ) T := by
  rw [show (∏ p ∈ q.primeFactors.attach, ∑ T ∈ (univ : Finset (Finset (Fin k))).filter (fun T => T = ∅ ∨ 2 ≤ T.card), loc (p : ℕ) T) =
      ∏ p : q.primeFactors, ∑ T ∈ (univ : Finset (Finset (Fin k))).filter (fun T => T = ∅ ∨ 2 ≤ T.card), loc (p : ℕ) T from rfl, Finset.prod_univ_sum]
  symm
  apply Finset.sum_nbij (fun S => vecOf S)
  · intro S hS
    rw [Fintype.mem_piFinset] at hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => vecOf_mem hsf S i, ?_⟩
    rw [admissible_vecOf_iff]
    intro p
    exact hS p
  · intro S₁ _ S₂ _ h
    have := congrArg (sig (q := q)) h
    rwa [sig_vecOf, sig_vecOf] at this
  · intro qvec hqv
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hqv
    refine ⟨sig qvec, ?_, vecOf_sig hsf hqv.1⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro p
    have hadm := hqv.2
    have := admissible_vecOf_iff (sig (q := q) qvec)
    rw [vecOf_sig hsf hqv.1] at this
    exact this.mp hadm p
  · intro S _
    exact (weight_vecOf hsf S).symm

theorem card_good_four :
    ((univ : Finset (Finset (Fin 4))).filter (fun T => T = ∅ ∨ 2 ≤ T.card)).card = 12 := by decide

theorem card_good_three :
    ((univ : Finset (Finset (Fin 3))).filter (fun T => T = ∅ ∨ 2 ≤ T.card)).card = 5 := by decide

theorem euler_iv {q k : ℕ} (hsf : Squarefree q) {N c : ℝ}
    (hN : (((univ : Finset (Finset (Fin k))).filter (fun T => T = ∅ ∨ 2 ≤ T.card)).card : ℝ) - 1 ≤ N)
    (hN0 : 0 ≤ N) (hc : 1 ≤ c) (hcN : N * (2 : ℝ) ^ k ≤ c) :
    ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin k => q.divisors)).filter Admissible,
        (∏ i : Fin k, (qvec i : ℝ) / (Nat.totient (qvec i) : ℝ)) / (L_vec qvec : ℝ) ≤ (P q) ^ c := by
  rw [sum_admissible_eq hsf]
  refine le_trans ?_ (euler_i hsf hc)
  rw [← Finset.prod_attach q.primeFactors (fun p => 1 + c / (p : ℝ))]
  apply Finset.prod_le_prod₀
  · intro p _
    apply Finset.sum_nonneg
    intro T _
    unfold loc
    split_ifs
    · norm_num
    · have hp2 := prime_ge_two p.2
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
  · intro p _
    have hp2 := prime_ge_two p.2
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hratio_le : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hp1]; linarith
    have hratio0 : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by positivity
    set G := (univ : Finset (Finset (Fin k))).filter (fun T => T = ∅ ∨ 2 ≤ T.card) with hG
    have hempty : (∅ : Finset (Fin k)) ∈ G := by simp [hG]
    rw [← Finset.add_sum_erase _ _ hempty]
    have hloc0 : loc (k := k) (p : ℕ) ∅ = 1 := by simp [loc]
    rw [hloc0]
    gcongr
    calc ∑ T ∈ G.erase ∅, loc (p : ℕ) T
        ≤ ∑ T ∈ G.erase ∅, (2 : ℝ) ^ k / p := by
          apply Finset.sum_le_sum
          intro T hT
          have hTne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
          unfold loc
          rw [if_neg hTne]
          apply div_le_div_of_nonneg_right _ hp0.le
          calc ((p : ℝ) / ((p : ℝ) - 1)) ^ T.card ≤ (2 : ℝ) ^ T.card := pow_le_pow_left₀ hratio0 hratio_le _
            _ ≤ (2 : ℝ) ^ k := by
              apply pow_le_pow_right₀ (by norm_num)
              exact le_trans (Finset.card_le_univ T) (by simp)
      _ = ((G.card : ℝ) - 1) * ((2 : ℝ) ^ k / p) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hempty, nsmul_eq_mul]
          have : 1 ≤ G.card := Finset.card_pos.mpr ⟨∅, hempty⟩
          rw [Nat.cast_sub this, Nat.cast_one]
      _ ≤ N * ((2 : ℝ) ^ k / p) := by
          apply mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (N * 2 ^ k) / p := by ring
      _ ≤ c / p := div_le_div_of_nonneg_right hcN hp0.le



/-! ### Euler (v) -/

theorem ratio_eq_prod_all (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / (Nat.totient n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have h' : (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun m : ℕ => (m : ℝ)) h
    push_cast at this
    convert this using 2
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hφ : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.mpr hn
  have hprod : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hprodpos : (0 : ℝ) < ∏ p ∈ n.primeFactors, (p : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [Finset.prod_div_distrib, div_eq_div_iff hφ.ne' hprod.ne']
  linarith [h']

theorem euler_v {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) / (Nat.totient n : ℝ) ≤ (1 + Real.log n) ^ 2 := by
  rw [ratio_eq_prod_all n hn]
  have hsq : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ))) ^ 2 := by
    rw [← Finset.prod_pow]
    apply Finset.prod_le_prod₀
    · intro p hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [div_le_iff₀ hp1, ← sub_nonneg]
      have key : (1 + 1 / (p : ℝ)) ^ 2 * ((p : ℝ) - 1) - p = ((p : ℝ) ^ 2 - p - 1) / (p : ℝ) ^ 2 := by
        field_simp
        ring
      rw [key]
      apply div_nonneg _ (by positivity)
      nlinarith
  refine hsq.trans ?_
  have hprod1 : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ)) =
      ∑ t ∈ n.primeFactors.powerset, ∏ p ∈ t, (1 / (p : ℝ)) := by
    rw [Finset.prod_one_add]
  have hle : ∑ t ∈ n.primeFactors.powerset, ∏ p ∈ t, (1 / (p : ℝ)) ≤ ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / d := by
    have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) n.primeFactors.powerset := prod_subset_injOn
    have himg : ∑ t ∈ n.primeFactors.powerset, ∏ p ∈ t, (1 / (p : ℝ)) =
        ∑ d ∈ n.primeFactors.powerset.image (fun t => ∏ p ∈ t, p), (1 : ℝ) / d := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
    rw [himg]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      rw [Finset.mem_image] at hd
      obtain ⟨t, ht, rfl⟩ := hd
      rw [Finset.mem_powerset] at ht
      have hdvd : (∏ p ∈ t, p) ∣ n := (Finset.prod_dvd_prod_of_subset _ _ _ ht).trans (Nat.prod_primeFactors_dvd n)
      have hpos : 0 < ∏ p ∈ t, p := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (ht hp)).pos)
      rw [Finset.mem_Icc]
      exact ⟨hpos, Nat.le_of_dvd hn hdvd⟩
    · intro d _ _
      positivity
  have hharm : ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / d ≤ 1 + Real.log n := by
    have := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  have hnn : 0 ≤ ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ)) := by
    apply Finset.prod_nonneg
    intro p _
    positivity
  calc (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ))) ^ 2
      ≤ (1 + Real.log n) ^ 2 := by
        apply pow_le_pow_left₀ hnn
        rw [hprod1]
        exact hle.trans hharm


-- \label{lem:euler}
theorem lem_euler {q : ℕ} (hq1 : 1 < q) (hqsf : Squarefree q) :
    (∀ c : ℝ, 1 ≤ c →
      ∏ p ∈ q.primeFactors, (1 + c / (p : ℝ)) ≤ (P q) ^ c) ∧
    ((∑ m ∈ q.divisors, (1 : ℝ) / (Nat.totient m : ℝ) = P q) ∧
     (∑ m ∈ q.divisors, (m : ℝ) / (Nat.totient m : ℝ) ^ 2 ≤ (P q) ^ 2) ∧
     (∀ w ∈ q.divisors,
       (∑ m ∈ q.divisors.filter (fun m => w ∣ m), (m : ℝ) / (Nat.totient m : ℝ) ^ 2 ≤
         ((w : ℝ) / (Nat.totient w : ℝ) ^ 2) * (P q) ^ 2) ∧
       (((w : ℝ) / (Nat.totient w : ℝ) ^ 2) * (P q) ^ 2 ≤
         (P q) ^ 3 / (Nat.totient w : ℝ)))) ∧
    (∀ (c : ℝ) (j : ℕ), 1 ≤ c →
      ∑ w ∈ q.divisors,
        c ^ (omega w) * ((w : ℝ) / (Nat.totient w : ℝ)) ^ j / (w : ℝ) ≤
        (P q) ^ (c * (2 : ℝ) ^ j)) ∧
    ((∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 4 => q.divisors)).filter Admissible,
        (∏ i : Fin 4, (qvec i : ℝ) / (Nat.totient (qvec i) : ℝ)) / (L_vec qvec : ℝ) ≤
        (P q) ^ 176) ∧
     (∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors)).filter Admissible,
        (∏ i : Fin 3, (qvec i : ℝ) / (Nat.totient (qvec i) : ℝ)) / (L_vec qvec : ℝ) ≤
        (P q) ^ 32)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (n : ℝ) / (Nat.totient n : ℝ) ≤ (1 + Real.log n) ^ 2) := by
  refine ⟨fun c hc => euler_i hqsf hc, ⟨euler_ii_a hqsf, euler_ii_b hqsf, fun w hw => euler_ii_c hqsf hw⟩,
    fun c j hc => euler_iii hqsf j hc, ⟨?_, ?_⟩, fun n hn => euler_v hn⟩
  · have h := euler_iv (k := 4) hqsf (N := 11) (c := 176) (by rw [card_good_four]; norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    rw [show P q ^ (176 : ℕ) = P q ^ (176 : ℝ) from (Real.rpow_natCast _ 176).symm]
    exact h
  · have h := euler_iv (k := 3) hqsf (N := 4) (c := 32) (by rw [card_good_three]; norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    rw [show P q ^ (32 : ℕ) = P q ^ (32 : ℝ) from (Real.rpow_natCast _ 32).symm]
    exact h

/-! ### lem:rho -/
open Finset

theorem rho_eq_sum {q : ℕ} [NeZero q] (t : ZMod q) :
    rho q t = ∑ y : ZMod q, 1 / ((Nat.totient (den q y) : ℝ) * (Nat.totient (den q (t - y)) : ℝ)) := by
  unfold rho
  -- turn each inner count into a sum of indicators
  have hcount : ∀ u₁ ∈ q.divisors, ∀ u₂ ∈ q.divisors,
      (1 / ((Nat.totient u₁ : ℝ) * (Nat.totient u₂ : ℝ))) * (((Fset q u₁ ×ˢ Fset q u₂).filter (fun p => p.1 + p.2 = t)).card : ℝ)
      = ∑ y : ZMod q, if den q y = u₁ ∧ den q (t - y) = u₂ then 1 / ((Nat.totient u₁ : ℝ) * (Nat.totient u₂ : ℝ)) else 0 := by
    intro u₁ _ u₂ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm]
    congr 1
    norm_cast
    apply Finset.card_nbij (fun p => p.1)
    · rintro ⟨a, b⟩ hp
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and]
      refine ⟨hp.1.1, ?_⟩
      have : t - a = b := by rw [← hp.2]; ring
      rw [this]; exact hp.1.2
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' h
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hp hp'
      simp only at h
      subst h
      have hb : b = b' := by
        have h1 : a + b = t := hp.2
        have h2 : a + b' = t := hp'.2
        exact add_left_cancel (h1.trans h2.symm)
      rw [hb]
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hy
      refine ⟨(y, t - y), ?_, rfl⟩
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Fset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy, by ring⟩
  rw [Finset.sum_congr rfl (fun u₁ hu₁ => Finset.sum_congr rfl (fun u₂ hu₂ => hcount u₁ hu₁ u₂ hu₂))]
  simp_rw [Finset.sum_comm (s := q.divisors) (t := (Finset.univ : Finset (ZMod q)))]
  apply Finset.sum_congr rfl
  intro y _
  symm
  have hd1 : den q y ∈ q.divisors := Nat.mem_divisors.mpr ⟨den_dvd q y, NeZero.ne q⟩
  have hd2 : den q (t - y) ∈ q.divisors := Nat.mem_divisors.mpr ⟨den_dvd q (t - y), NeZero.ne q⟩
  rw [Finset.sum_eq_single (den q y)]
  · rw [Finset.sum_eq_single (den q (t - y))]
    · simp
    · intro u₂ _ hne
      rw [if_neg]
      rintro ⟨_, h⟩; exact hne h.symm
    · intro h; exact absurd hd2 h
  · intro u₁ _ hne
    apply Finset.sum_eq_zero
    intro u₂ _
    rw [if_neg]
    rintro ⟨h, _⟩; exact hne h.symm
  · intro h; exact absurd hd1 h


theorem factorization_eq_one_of_squarefree {q : ℕ} (hsf : Squarefree q) {p : ℕ} (hp : p ∈ q.primeFactors) :
    q.factorization p = 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h1 : 1 ≤ q.factorization p := hpp.factorization_pos_of_dvd hsf.ne_zero (Nat.dvd_of_mem_primeFactors hp)
  have h2 : q.factorization p ≤ 1 := by
    by_contra h
    push Not at h
    have : p ^ 2 ∣ q := (hpp.pow_dvd_iff_le_factorization hsf.ne_zero).mpr h
    rw [sq] at this
    exact hpp.not_isUnit (hsf p this)
  omega

theorem pow_factorization_eq_self {q : ℕ} (hsf : Squarefree q) (p : q.primeFactors) :
    (p : ℕ) ^ (q.factorization p) = p := by
  rw [factorization_eq_one_of_squarefree hsf p.2, pow_one]

/-- Local factor of `1/φ(den z)` at the prime `p`. -/
noncomputable def lw {q : ℕ} (p : ℕ) (z : ZMod q) : ℝ :=
  if p ∣ den q z then 1 / ((p : ℝ) - 1) else 1

theorem inv_totient_den_eq_prod {q : ℕ} [NeZero q] (hsf : Squarefree q) (z : ZMod q) :
    1 / (Nat.totient (den q z) : ℝ) = ∏ p ∈ q.primeFactors, lw p z := by
  have hdsf := den_squarefree hsf z
  have hsub : (den q z).primeFactors ⊆ q.primeFactors := Nat.primeFactors_mono (den_dvd q z) (NeZero.ne q)
  have hφ : (Nat.totient (den q z) : ℝ) = ∏ p ∈ (den q z).primeFactors, ((p : ℝ) - 1) := by
    have := totient_primeFactors_prod hsf hsub
    rwa [Nat.prod_primeFactors_of_squarefree hdsf] at this
  have hfilter : q.primeFactors.filter (fun p => p ∣ den q z) = (den q z).primeFactors := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, _, _⟩, hpd⟩
      exact ⟨hp, hpd, hdsf.ne_zero⟩
    · rintro ⟨hp, hpd, _⟩
      exact ⟨⟨hp, hpd.trans (den_dvd q z), NeZero.ne q⟩, hpd⟩
  unfold lw
  rw [← Finset.prod_filter, hfilter, hφ, Finset.prod_div_distrib, Finset.prod_const_one]
/-- The CRT coordinate of `z` at the prime `p ∣ q`. -/
noncomputable def crt {q : ℕ} [NeZero q] (z : ZMod q) (p : q.primeFactors) : ZMod ((p : ℕ) ^ (q.factorization p)) :=
  ZMod.equivPi q (NeZero.ne q) z p

theorem crt_natCast {q : ℕ} [NeZero q] (a : ℕ) (p : q.primeFactors) :
    crt (a : ZMod q) p = (a : ZMod ((p : ℕ) ^ (q.factorization p))) := by
  dsimp only [crt]
  exact map_natCast (Pi.evalRingHom (fun p : q.primeFactors => ZMod ((p : ℕ) ^ q.factorization p)) p |>.comp (ZMod.equivPi q (NeZero.ne q)).toRingHom) a

theorem crt_eq_zero_iff {q : ℕ} [NeZero q] (hsf : Squarefree q) (z : ZMod q) (p : q.primeFactors) :
    crt z p = 0 ↔ (p : ℕ) ∣ z.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [crt_natCast, ZMod.natCast_eq_zero_iff, pow_factorization_eq_self hsf]

theorem lw_eq_crt {q : ℕ} [NeZero q] (hsf : Squarefree q) (z : ZMod q) (p : q.primeFactors) :
    lw (p : ℕ) z = if crt z p = 0 then 1 else 1 / (((p : ℕ) : ℝ) - 1) := by
  unfold lw
  have hd := prime_dvd_den_iff hsf p.2 z
  have hc := crt_eq_zero_iff hsf z p
  by_cases h : (p : ℕ) ∣ z.val
  · rw [if_neg (fun h' => (hd.mp h') h), if_pos (hc.mpr h)]
  · rw [if_pos (hd.mpr h), if_neg (fun h0 => h (hc.mp h0))]

theorem crt_sub {q : ℕ} [NeZero q] (t y : ZMod q) (p : q.primeFactors) :
    crt (t - y) p = crt t p - crt y p := by
  unfold crt
  exact map_sub ((Pi.evalRingHom (fun p : q.primeFactors => ZMod ((p : ℕ) ^ q.factorization p)) p).comp
    (ZMod.equivPi q (NeZero.ne q)).toRingHom) t y

theorem crt_bijective {q : ℕ} [NeZero q] : Function.Bijective (fun y : ZMod q => fun p : q.primeFactors => crt y p) :=
  (ZMod.equivPi q (NeZero.ne q)).bijective

/-- The modulus `p ^ (q.factorization p)` of the coordinate `crt z p` is not zero. -/
instance instNeZeroPowFact {q : ℕ} [NeZero q] (p : q.primeFactors) : NeZero ((p : ℕ) ^ (q.factorization p)) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩

/-- Local factor at `p` for the pair `(y, t - y)`, as a function of the coordinate `a = crt y p`. -/
noncomputable def lf {q : ℕ} [NeZero q] (t : ZMod q) (p : q.primeFactors)
    (a : ZMod ((p : ℕ) ^ (q.factorization p))) : ℝ :=
  (if a = 0 then 1 else 1 / (((p : ℕ) : ℝ) - 1)) *
    (if crt t p - a = 0 then 1 else 1 / (((p : ℕ) : ℝ) - 1))

theorem rho_eq_prod {q : ℕ} [NeZero q] (hsf : Squarefree q) (t : ZMod q) :
    rho q t = ∏ p : q.primeFactors, ∑ a : ZMod ((p : ℕ) ^ (q.factorization p)), lf t p a := by
  rw [rho_eq_sum]
  have hsummand : ∀ y : ZMod q,
      1 / ((Nat.totient (den q y) : ℝ) * (Nat.totient (den q (t - y)) : ℝ)) =
        ∏ p : q.primeFactors, lf t p (crt y p) := by
    intro y
    rw [← one_div_mul_one_div]
    rw [inv_totient_den_eq_prod hsf y, inv_totient_den_eq_prod hsf (t - y),
      ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort q.primeFactors]
    apply Finset.prod_congr rfl
    intro p _
    unfold lf
    rw [lw_eq_crt hsf, lw_eq_crt hsf, crt_sub]
  rw [Finset.sum_congr rfl (fun y _ => hsummand y)]
  have hbij := Equiv.sum_comp (ZMod.equivPi q (NeZero.ne q)).toEquiv
    (fun f => ∏ p : q.primeFactors, lf t p (f p))
  rw [show (∑ y, ∏ p : q.primeFactors, lf t p (crt y p)) = ∑ i, ∏ p : q.primeFactors, lf t p ((ZMod.equivPi q (NeZero.ne q)).toEquiv i p) from rfl, hbij]
  exact (Fintype.prod_sum (fun p a => lf t p a)).symm

theorem sum_lf_of_zero {q : ℕ} [NeZero q] (hsf : Squarefree q) (t : ZMod q) (p : q.primeFactors)
    (ht : crt t p = 0) :
    ∑ a : ZMod ((p : ℕ) ^ (q.factorization p)), lf t p a = 1 + 1 / (((p : ℕ) : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := prime_ge_two p.2
  have hp1 : (((p : ℕ) : ℝ) - 1) ≠ 0 := by intro h; linarith [sub_eq_zero.mp h]
  have hcard : Fintype.card (ZMod ((p : ℕ) ^ (q.factorization p))) = p := by
    rw [ZMod.card, pow_factorization_eq_self hsf]
  unfold lf
  rw [ht]
  simp only [zero_sub, neg_eq_zero]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod ((p : ℕ) ^ (q.factorization p))))]
  have h0 : (if (0 : ZMod ((p : ℕ) ^ (q.factorization p))) = 0 then (1 : ℝ) else 1 / (((p : ℕ) : ℝ) - 1)) *
      (if (0 : ZMod ((p : ℕ) ^ (q.factorization p))) = 0 then (1 : ℝ) else 1 / (((p : ℕ) : ℝ) - 1)) = 1 := by simp
  rw [h0]
  have hrest : ∀ a ∈ Finset.univ.erase (0 : ZMod ((p : ℕ) ^ (q.factorization p))),
      (if a = 0 then (1 : ℝ) else 1 / (((p : ℕ) : ℝ) - 1)) * (if a = 0 then (1 : ℝ) else 1 / (((p : ℕ) : ℝ) - 1))
      = 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by
    intro a ha
    rw [if_neg (Finset.ne_of_mem_erase ha)]; field_simp
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard,
    nsmul_eq_mul]
  have hp1n : 1 ≤ (p : ℕ) := (Nat.prime_of_mem_primeFactors p.2).one_le
  rw [Nat.cast_sub hp1n, Nat.cast_one]
  field_simp
  ring

theorem sum_lf_of_ne {q : ℕ} [NeZero q] (hsf : Squarefree q) (t : ZMod q) (p : q.primeFactors)
    (ht : crt t p ≠ 0) :
    ∑ a : ZMod ((p : ℕ) ^ (q.factorization p)), lf t p a =
      2 / (((p : ℕ) : ℝ) - 1) + (((p : ℕ) : ℝ) - 2) / (((p : ℕ) : ℝ) - 1) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := prime_ge_two p.2
  have hcard : Fintype.card (ZMod ((p : ℕ) ^ (q.factorization p))) = p := by
    rw [ZMod.card, pow_factorization_eq_self hsf]
  unfold lf
  have hne : (0 : ZMod ((p : ℕ) ^ (q.factorization p))) ≠ crt t p := Ne.symm ht
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod ((p : ℕ) ^ (q.factorization p))))]
  rw [← Finset.sum_erase_add (Finset.univ.erase (0 : ZMod ((p : ℕ) ^ (q.factorization p)))) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  have h0 : (if (0 : ZMod ((p : ℕ) ^ (q.factorization p))) = 0 then (1 : ℝ) else 1 / (((p : ℕ) : ℝ) - 1)) *
      (if crt t p - 0 = 0 then (1 : ℝ) else 1 / (((p : ℕ) : ℝ) - 1)) = 1 / (((p : ℕ) : ℝ) - 1) := by
    rw [sub_zero, if_pos rfl, if_neg ht, one_mul]
  have htp : (if crt t p = 0 then (1 : ℝ) else 1 / (((p : ℕ) : ℝ) - 1)) *
      (if crt t p - crt t p = 0 then (1 : ℝ) else 1 / (((p : ℕ) : ℝ) - 1)) = 1 / (((p : ℕ) : ℝ) - 1) := by
    rw [sub_self, if_pos rfl, if_neg ht, mul_one]
  rw [h0, htp]
  have hrest : ∀ a ∈ (Finset.univ.erase (0 : ZMod ((p : ℕ) ^ (q.factorization p)))).erase (crt t p),
      (if a = 0 then (1 : ℝ) else 1 / (((p : ℕ) : ℝ) - 1)) *
        (if crt t p - a = 0 then (1 : ℝ) else 1 / (((p : ℕ) : ℝ) - 1)) = 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by
    intro a ha
    have ha' := Finset.mem_erase.mp ha
    have ha0 := Finset.ne_of_mem_erase ha'.2
    have hat : crt t p - a ≠ 0 := fun h => ha'.1 (sub_eq_zero.mp h).symm
    rw [if_neg ha0, if_neg hat]
    field_simp
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul]
  have hcards : ((Finset.univ.erase (0 : ZMod ((p : ℕ) ^ (q.factorization p)))).erase (crt t p)).card = p - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    omega
  rw [hcards]
  have hp2n : 2 ≤ (p : ℕ) := (Nat.prime_of_mem_primeFactors p.2).two_le
  rw [Nat.cast_sub hp2n, Nat.cast_ofNat]
  ring

theorem sum_lf_nonneg {q : ℕ} [NeZero q] (hsf : Squarefree q) (t : ZMod q) (p : q.primeFactors) :
    0 ≤ ∑ a : ZMod ((p : ℕ) ^ (q.factorization p)), lf t p a := by
  apply Finset.sum_nonneg
  intro a _
  unfold lf
  have hp2 : (2 : ℝ) ≤ p := prime_ge_two p.2
  have : 0 ≤ 1 / (((p : ℕ) : ℝ) - 1) := by apply div_nonneg zero_le_one; linarith
  split_ifs <;> positivity

theorem sum_lf_le {q : ℕ} [NeZero q] (hsf : Squarefree q) (t : ZMod q) (p : q.primeFactors) :
    ∑ a : ZMod ((p : ℕ) ^ (q.factorization p)), lf t p a ≤
      (((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1)) * (if (p : ℕ) ∣ den q t then 3 / (((p : ℕ) : ℝ) - 1) else 1) := by
  have hp2 : (2 : ℝ) ≤ p := prime_ge_two p.2
  have hp1 : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by linarith
  have hratio : (1 : ℝ) ≤ ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  by_cases hd : (p : ℕ) ∣ den q t
  · rw [if_pos hd]
    have ht : crt t p ≠ 0 := by
      rw [prime_dvd_den_iff hsf p.2] at hd
      exact fun h => hd ((crt_eq_zero_iff hsf t p).mp h)
    rw [sum_lf_of_ne hsf t p ht]
    have hloc : 2 / (((p : ℕ) : ℝ) - 1) + (((p : ℕ) : ℝ) - 2) / (((p : ℕ) : ℝ) - 1) ^ 2 ≤
        3 / (((p : ℕ) : ℝ) - 1) := by
      rw [div_add_div _ _ hp1.ne' (pow_ne_zero 2 hp1.ne'), div_le_div_iff₀ (by positivity) hp1]
      nlinarith
    have h0 : 0 ≤ 3 / (((p : ℕ) : ℝ) - 1) := by positivity
    calc _ ≤ 3 / (((p : ℕ) : ℝ) - 1) := hloc
      _ = 1 * (3 / (((p : ℕ) : ℝ) - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio h0
  · rw [if_neg hd, mul_one]
    have ht : crt t p = 0 := by
      rw [prime_dvd_den_iff hsf p.2] at hd
      exact (crt_eq_zero_iff hsf t p).mpr (not_not.mp hd)
    rw [sum_lf_of_zero hsf t p ht]
    apply le_of_eq
    field_simp
    ring

-- \label{lem:rho}
theorem lem_rho {q : ℕ} [NeZero q] (hq1 : 1 < q) (hqsf : Squarefree q)
    (t : ZMod q) (ht : t ≠ 0) :
    rho q t ≤ P q * (3 : ℝ) ^ (omega (den q t)) / (Nat.totient (den q t) : ℝ) := by
  rw [rho_eq_prod hqsf]
  have hP : P q = ∏ p : q.primeFactors, (((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1)) := by
    rw [P_eq_prod hqsf, Finset.prod_coe_sort q.primeFactors (fun p => (p : ℝ) / ((p : ℝ) - 1))]
  have hdsf := den_squarefree hqsf t
  have hsub : (den q t).primeFactors ⊆ q.primeFactors := Nat.primeFactors_mono (den_dvd q t) (NeZero.ne q)
  have hφ : (Nat.totient (den q t) : ℝ) = ∏ p ∈ (den q t).primeFactors, ((p : ℝ) - 1) := by
    have := totient_primeFactors_prod hqsf hsub
    rwa [Nat.prod_primeFactors_of_squarefree hdsf] at this
  have hfilter : q.primeFactors.filter (fun p => p ∣ den q t) = (den q t).primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, _, _⟩, hpd⟩
      exact ⟨hp, hpd, hdsf.ne_zero⟩
    · rintro ⟨hp, hpd, _⟩
      exact ⟨⟨hp, hpd.trans (den_dvd q t), NeZero.ne q⟩, hpd⟩
  have hrhs : P q * (3 : ℝ) ^ (omega (den q t)) / (Nat.totient (den q t) : ℝ) =
      ∏ p : q.primeFactors, (((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1)) *
        (if (p : ℕ) ∣ den q t then 3 / (((p : ℕ) : ℝ) - 1) else 1) := by
    rw [Finset.prod_mul_distrib, ← hP]
    have hprodif : ∏ p : q.primeFactors, (if (p : ℕ) ∣ den q t then 3 / (((p : ℕ) : ℝ) - 1) else 1) =
        (3 : ℝ) ^ (omega (den q t)) / (Nat.totient (den q t) : ℝ) := by
      rw [← Finset.prod_filter]
      have himg : ((@Finset.filter _ (fun a : q.primeFactors => (a : ℕ) ∣ den q t) _ Finset.univ).image (fun a : q.primeFactors => (a : ℕ)))
          = (den q t).primeFactors := by
        rw [← hfilter]
        ext p
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
        · rintro ⟨hp, hd⟩; exact ⟨⟨p, hp⟩, hd, rfl⟩
      have hcard : ((@Finset.filter _ (fun a : q.primeFactors => (a : ℕ) ∣ den q t) _ Finset.univ)).card = omega (den q t) := by
        unfold omega
        rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      have hden : ∏ a ∈ (@Finset.filter _ (fun a : q.primeFactors => (a : ℕ) ∣ den q t) _ Finset.univ), (((a : ℕ) : ℝ) - 1)
          = ∏ p ∈ (den q t).primeFactors, ((p : ℝ) - 1) := by
        rw [← himg, Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard, hden, hφ]
    rw [hprodif]
    ring
  rw [hrhs]
  apply Finset.prod_le_prod₀
  · intro p _
    exact sum_lf_nonneg hqsf t p
  · intro p _
    exact sum_lf_le hqsf t p


end FourthMomentZ