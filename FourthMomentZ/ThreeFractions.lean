import FourthMomentZ.Defs
import FourthMomentZ.Prelim
import FourthMomentZ.Lattice
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Three Fractions (Sections 4 & 6)

Contains:
- `lem_three` (\label{lem:three})
- `lem_U3flat` (\label{lem:U3flat})
- `prop_U3` (\label{prop:U3})
-/

open scoped BigOperators

namespace FourthMomentZ

/-! ## `lem_three` -/

private def tf3_Sset (Qvec aL aR : Fin 3 → ℝ) : Set ((Fin 3 → ℤ) × (Fin 3 → ℕ)) :=
  {p | (∀ i, Squarefree (p.2 i) ∧ 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i) ∧
       (∀ i, Int.gcd (p.1 i) (p.2 i) = 1) ∧
       (∀ i, aL i ≤ (p.1 i : ℝ) / (p.2 i : ℝ) ∧ (p.1 i : ℝ) / (p.2 i : ℝ) ≤ aR i) ∧
       ((∑ i : Fin 3, (p.1 i : ℚ) / (p.2 i : ℚ)).den = 1)}

private def tf3_g (q : Fin 3 → ℕ) : ℕ :=
  ∏ p ∈ (q 0).primeFactors ∩ (q 1).primeFactors ∩ (q 2).primeFactors, p

private def tf3_g01 (q : Fin 3 → ℕ) : ℕ :=
  ∏ p ∈ ((q 0).primeFactors ∩ (q 1).primeFactors) \ (q 2).primeFactors, p

private def tf3_g02 (q : Fin 3 → ℕ) : ℕ :=
  ∏ p ∈ ((q 0).primeFactors ∩ (q 2).primeFactors) \ (q 1).primeFactors, p

private def tf3_g12 (q : Fin 3 → ℕ) : ℕ :=
  ∏ p ∈ ((q 1).primeFactors ∩ (q 2).primeFactors) \ (q 0).primeFactors, p

private def tf3_n (p : (Fin 3 → ℤ) × (Fin 3 → ℕ)) : ℤ :=
  (∑ i : Fin 3, (p.1 i : ℚ) / (p.2 i : ℚ)).num

private def tf3_class (q : Fin 3 → ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (Nat.log 2 (tf3_g q), Nat.log 2 (tf3_g01 q), Nat.log 2 (tf3_g02 q),
   Nat.log 2 (tf3_g12 q))

private noncomputable def tf3_j (aL Q x : ℝ) : ℕ := Nat.floor ((x - aL) * Q)

private def tf3_b (p : (Fin 3 → ℤ) × (Fin 3 → ℕ)) : ℕ :=
  ((-(p.1 0) : ZMod (tf3_g01 p.2)) * ((tf3_g02 p.2 : ZMod (tf3_g01 p.2)))⁻¹).val

private def tf3_k (p : (Fin 3 → ℤ) × (Fin 3 → ℕ)) : ℤ :=
  (p.1 1 - (tf3_b p : ℤ) * (tf3_g12 p.2 : ℤ)) / (tf3_g01 p.2 : ℤ)

private def tf3_r (p : (Fin 3 → ℤ) × (Fin 3 → ℕ)) : ℚ :=
  (tf3_k p : ℚ) / (tf3_g12 p.2 : ℚ)

private noncomputable def tf3_κ (Qvec aL _aR : Fin 3 → ℝ) (p : (Fin 3 → ℤ) × (Fin 3 → ℕ)) :
    ℕ × ℕ × ℕ × ℕ × ℤ × ℕ :=
  (tf3_g p.2, tf3_g01 p.2, tf3_g02 p.2,
   tf3_j (aL 0) (Qvec 0) ((p.1 0 : ℝ) / (p.2 0 : ℝ)),
   p.1 0 - Int.floor ((p.2 0 : ℝ) *
     (aL 0 + (tf3_j (aL 0) (Qvec 0) ((p.1 0 : ℝ) / (p.2 0 : ℝ)) : ℝ) / Qvec 0)),
   tf3_j (aL 1) (Qvec 1) ((p.1 1 : ℝ) / (p.2 1 : ℝ)))

private lemma tf3_prod_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    1 ≤ ∏ p ∈ s, p :=
  Finset.one_le_prod (fun p hp => (hs p hp).one_lt.le)

private lemma tf3_prime_of_mem {s : Finset ℕ} {q : ℕ} (hsub : s ⊆ q.primeFactors)
    {p : ℕ} (hp : p ∈ s) : p.Prime :=
  Nat.prime_of_mem_primeFactors (hsub hp)

private lemma tf3_g_pos (q : Fin 3 → ℕ) : 1 ≤ tf3_g q :=
  tf3_prod_pos (fun p hp => tf3_prime_of_mem (by
    intro r hr
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp hr).1).1) hp)

private lemma tf3_g01_pos (q : Fin 3 → ℕ) : 1 ≤ tf3_g01 q :=
  tf3_prod_pos (fun p hp => tf3_prime_of_mem (by
    intro r hr
    exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hr).1).1) hp)

private lemma tf3_g02_pos (q : Fin 3 → ℕ) : 1 ≤ tf3_g02 q :=
  tf3_prod_pos (fun p hp => tf3_prime_of_mem (by
    intro r hr
    exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hr).1).1) hp)

private lemma tf3_g12_pos (q : Fin 3 → ℕ) : 1 ≤ tf3_g12 q :=
  tf3_prod_pos (fun p hp => tf3_prime_of_mem (by
    intro r hr
    exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hr).1).1) hp)

private lemma tf3_coprime_prod {s t : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    (hdisj : Disjoint s t) :
    Nat.Coprime (∏ p ∈ s, p) (∏ p ∈ t, p) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro r hr
  exact (Nat.coprime_primes (hs p hp) (ht r hr)).mpr
    (fun h => (Finset.disjoint_left.mp hdisj hp) (h ▸ hr))

private lemma tf3_dyadic {g e : ℕ} (hg : 1 ≤ g) (h : Nat.log 2 g = e) :
    2 ^ e ≤ g ∧ g < 2 * 2 ^ e := by
  constructor
  · rw [← h]; exact Nat.pow_log_le_self 2 (by omega)
  · have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) g
    rw [h] at h2
    have : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
    omega

/-- Separated reduced fractions in an interval (shifted-floor injection). -/
private lemma tf3_separated {R : Finset ℚ} {D : ℕ} (hD : 1 ≤ D)
    {x L : ℝ} (hL : 0 ≤ L)
    (hden : ∀ r ∈ R, r.den ≤ D)
    (hI : ∀ r ∈ R, x ≤ (r : ℝ) ∧ (r : ℝ) ≤ x + L) :
    (R.card : ℝ) ≤ 1 + (D : ℝ) ^ 2 * L := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  -- spacing
  have hspace : ∀ r ∈ R, ∀ r' ∈ R, r < r' → 1 / (D : ℝ) ^ 2 ≤ (r' : ℝ) - r := by
    intro r hr r' hr' hlt
    have hnum : 0 < r'.num * r.den - r.num * r'.den := by
      have h1 : (r.num : ℚ) / r.den < (r'.num : ℚ) / r'.den := by
        rw [Rat.num_div_den, Rat.num_div_den]; exact hlt
      have h2 := (div_lt_div_iff₀ (by exact_mod_cast r.den_pos)
        (by exact_mod_cast r'.den_pos)).mp h1
      have h3 : r.num * r'.den < r'.num * r.den := by exact_mod_cast h2
      omega
    have hnum1 : (1 : ℝ) ≤ (r'.num : ℝ) * r.den - (r.num : ℝ) * r'.den := by
      have h : (1 : ℤ) ≤ r'.num * r.den - r.num * r'.den := hnum
      have h' : ((1 : ℤ) : ℝ) ≤ ((r'.num * r.den - r.num * r'.den : ℤ) : ℝ) := by
        exact_mod_cast h
      push_cast at h'
      linarith
    have hdenle : r.den * r'.den ≤ D ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (hden r hr) (hden r' hr')
    have hdenleR : (r.den : ℝ) * r'.den ≤ (D : ℝ) ^ 2 := by
      have h : ((r.den * r'.den : ℕ) : ℝ) ≤ ((D ^ 2 : ℕ) : ℝ) := by exact_mod_cast hdenle
      push_cast at h
      exact h
    have hdenposR : (0 : ℝ) < (r.den : ℝ) * r'.den := by
      positivity
    have hrR : (r : ℝ) = (r.num : ℝ) / r.den := by
      have h := congrArg (fun y : ℚ => (y : ℝ)) (Rat.num_div_den r)
      push_cast at h
      exact h.symm
    have hr'R : (r' : ℝ) = (r'.num : ℝ) / r'.den := by
      have h := congrArg (fun y : ℚ => (y : ℝ)) (Rat.num_div_den r')
      push_cast at h
      exact h.symm
    have hcast : (r' : ℝ) - r =
        ((r'.num : ℝ) * r.den - (r.num : ℝ) * r'.den) / ((r.den : ℝ) * r'.den) := by
      rw [hrR, hr'R]
      field_simp
    rw [hcast]
    calc 1 / (D : ℝ) ^ 2 ≤ 1 / ((r.den : ℝ) * r'.den) :=
          one_div_le_one_div_of_le hdenposR hdenleR
      _ ≤ ((r'.num : ℝ) * r.den - (r.num : ℝ) * r'.den) / ((r.den : ℝ) * r'.den) := by
          gcongr
  -- shifted floor injection
  set f : ℚ → ℤ := fun r => Int.floor (((r : ℝ) - x) * (D : ℝ) ^ 2) with hf
  have hmaps : Set.MapsTo f R (Finset.Icc 0 (Int.floor (L * (D : ℝ) ^ 2))) := by
    intro r hr
    simp only [Finset.coe_Icc, Set.mem_Icc]
    obtain ⟨h1, h2⟩ := hI r (Finset.mem_coe.mp hr)
    constructor
    · rw [hf]
      simp only
      rw [Int.floor_nonneg]
      exact mul_nonneg (sub_nonneg.mpr h1) (le_of_lt hD2)
    · apply Int.floor_mono
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hD2)
      linarith
  have hinj : Set.InjOn f R := by
    intro r hr r' hr' heq
    by_contra hne
    have hrR : r ∈ R := Finset.mem_coe.mp hr
    have hr'R : r' ∈ R := Finset.mem_coe.mp hr'
    rcases lt_trichotomy r r' with h | h | h
    · have hsp := hspace r hrR r' hr'R h
      have h1 : (1 : ℝ) ≤ ((r' : ℝ) - r) * (D : ℝ) ^ 2 :=
        (div_le_iff₀ hD2).mp hsp
      have h2 : ((r : ℝ) - x) * (D : ℝ) ^ 2 + 1 ≤ ((r' : ℝ) - x) * (D : ℝ) ^ 2 := by
        have : ((r' : ℝ) - x) * (D : ℝ) ^ 2 =
            ((r : ℝ) - x) * (D : ℝ) ^ 2 + ((r' : ℝ) - r) * (D : ℝ) ^ 2 := by ring
        linarith
      have h3 : f r + 1 ≤ f r' := by
        have h4 := Int.floor_mono h2
        rw [Int.floor_add_one] at h4
        exact h4
      omega
    · exact hne h
    · have hsp := hspace r' hr'R r hrR h
      have h1 : (1 : ℝ) ≤ ((r : ℝ) - r') * (D : ℝ) ^ 2 :=
        (div_le_iff₀ hD2).mp hsp
      have h2 : ((r' : ℝ) - x) * (D : ℝ) ^ 2 + 1 ≤ ((r : ℝ) - x) * (D : ℝ) ^ 2 := by
        have : ((r : ℝ) - x) * (D : ℝ) ^ 2 =
            ((r' : ℝ) - x) * (D : ℝ) ^ 2 + ((r : ℝ) - r') * (D : ℝ) ^ 2 := by ring
        linarith
      have h3 : f r' + 1 ≤ f r := by
        have h4 := Int.floor_mono h2
        rw [Int.floor_add_one] at h4
        exact h4
      omega
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Int.card_Icc] at hcard
  have hfl : 0 ≤ Int.floor (L * (D : ℝ) ^ 2) := by
    rw [Int.floor_nonneg]
    exact mul_nonneg hL (le_of_lt hD2)
  have hcast : (R.card : ℝ) ≤ (Int.floor (L * (D : ℝ) ^ 2) : ℝ) + 1 := by
    have h1 : (R.card : ℝ) ≤ ((Int.floor (L * (D : ℝ) ^ 2) + 1 - 0).toNat : ℝ) := by
      exact_mod_cast hcard
    have h2 : (((Int.floor (L * (D : ℝ) ^ 2) + 1 - 0).toNat : ℕ) : ℝ) =
        ((Int.floor (L * (D : ℝ) ^ 2) + 1 - 0 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ Int.floor (L * (D : ℝ) ^ 2) + 1 - 0)
    rw [h2] at h1
    push_cast at h1
    linarith
  have h2 := Int.floor_le (L * (D : ℝ) ^ 2)
  linarith [hcast, h2]

private lemma tf3_j_spec {aL aR Q x : ℝ} (hQ : 0 < Q) (hx : aL ≤ x ∧ x ≤ aR) :
    tf3_j aL Q x ≤ Nat.floor ((aR - aL) * Q) ∧
    aL + (tf3_j aL Q x : ℝ) / Q ≤ x ∧
    x < aL + ((tf3_j aL Q x : ℝ) + 1) / Q := by
  unfold tf3_j
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hQ)
    linarith [hx.1, hx.2]
  · have h1 : ((Nat.floor ((x - aL) * Q) : ℕ) : ℝ) ≤ (x - aL) * Q :=
      Nat.floor_le (mul_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hQ))
    have h2 : (Nat.floor ((x - aL) * Q) : ℝ) / Q ≤ x - aL := by
      rw [div_le_iff₀ hQ]
      linarith [h1]
    linarith
  · have h1 : (x - aL) * Q < (Nat.floor ((x - aL) * Q) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : x - aL < ((Nat.floor ((x - aL) * Q) : ℝ) + 1) / Q := by
      rw [lt_div_iff₀ hQ]
      linarith [h1]
    linarith


/-- If `Int.gcd a q = 1` and prime `r ∣ q`, then `r ∤ a`. -/
private lemma tf3_not_dvd_of_gcd {a : ℤ} {q r : ℕ} (hgcd : Int.gcd a q = 1)
    (hr : r.Prime) (hrq : r ∣ q) : ¬ (r : ℤ) ∣ a := by
  intro hra
  have h1 : r ∣ a.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hra
    simpa using h
  have h2 : r ∣ Int.gcd a q := Nat.dvd_gcd h1 hrq
  rw [hgcd] at h2
  have h3 := Nat.le_of_dvd (by norm_num) h2
  have h4 := hr.two_le
  omega

/-- If `gcd(a0, q0) = 1` and the integer equation `hE` holds, a prime dividing `q0` divides `q1` or `q2`. -/
private lemma tf3_prime_dvd_two {a0 a1 a2 n : ℤ} {q0 q1 q2 r : ℕ}
    (hgcd : Int.gcd a0 q0 = 1)
    (hE : a0 * q1 * q2 + a1 * q0 * q2 + a2 * q0 * q1 = n * q0 * q1 * q2)
    (hr : r.Prime) (hr0 : r ∣ q0) : r ∣ q1 ∨ r ∣ q2 := by
  by_contra h
  push Not at h
  haveI : Fact r.Prime := ⟨hr⟩
  have hq0z : ((q0 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff q0 r).mpr hr0
  have hq1z : ((q1 : ℕ) : ZMod r) ≠ 0 := by
    intro hz
    exact h.1 ((ZMod.natCast_eq_zero_iff q1 r).mp hz)
  have hq2z : ((q2 : ℕ) : ZMod r) ≠ 0 := by
    intro hz
    exact h.2 ((ZMod.natCast_eq_zero_iff q2 r).mp hz)
  have ha0z : ((a0 : ℤ) : ZMod r) ≠ 0 := by
    intro hz
    exact tf3_not_dvd_of_gcd hgcd hr hr0
      ((ZMod.intCast_zmod_eq_zero_iff_dvd a0 r).mp hz)
  have hEz := congrArg (fun y : ℤ => (y : ZMod r)) hE
  push_cast at hEz
  rw [hq0z] at hEz
  simp only [mul_zero, zero_mul, add_zero] at hEz
  -- hEz : a0 * q1 * q2 = 0
  rcases mul_eq_zero.mp hEz with h' | h'
  · rcases mul_eq_zero.mp h' with h'' | h''
    · exact ha0z h''
    · exact hq1z h''
  · exact hq2z h'

/-- The arithmetic package for one triple in the counted set. -/
private structure tf3_Key (Qvec aL aR : Fin 3 → ℝ)
    (p : (Fin 3 → ℤ) × (Fin 3 → ℕ)) : Prop where
  hq0 : p.2 0 = tf3_g p.2 * tf3_g01 p.2 * tf3_g02 p.2
  hq1 : p.2 1 = tf3_g p.2 * tf3_g01 p.2 * tf3_g12 p.2
  hq2 : p.2 2 = tf3_g p.2 * tf3_g02 p.2 * tf3_g12 p.2
  hcop02_01 : Nat.Coprime (tf3_g02 p.2) (tf3_g01 p.2)
  hcop02_12 : Nat.Coprime (tf3_g02 p.2) (tf3_g12 p.2)
  hkey : p.1 0 * tf3_g12 p.2 + p.1 1 * tf3_g02 p.2 + p.1 2 * tf3_g01 p.2 =
    tf3_n p * tf3_g p.2 * tf3_g01 p.2 * tf3_g02 p.2 * tf3_g12 p.2
  hb_lt : tf3_b p < tf3_g01 p.2
  ha1 : p.1 1 = (tf3_b p : ℤ) * tf3_g12 p.2 + tf3_k p * tf3_g01 p.2
  hgcdk : Int.gcd (tf3_k p) (tf3_g12 p.2) = 1
  hrden : (tf3_r p).den = tf3_g12 p.2
  hrnum : (tf3_r p).num = tf3_k p
  hrR : ((tf3_r p : ℚ) : ℝ) =
    (tf3_g p.2 : ℝ) * ((p.1 1 : ℝ) / (p.2 1 : ℝ)) -
      (tf3_b p : ℝ) / (tf3_g01 p.2 : ℝ)
  hsumQ : (∑ i : Fin 3, (p.1 i : ℚ) / (p.2 i : ℚ)) = (tf3_n p : ℚ)
  hq : ∀ i, Squarefree (p.2 i) ∧ 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i
  hgcd : ∀ i, Int.gcd (p.1 i) (p.2 i) = 1
  hbd : ∀ i, aL i ≤ (p.1 i : ℝ) / (p.2 i : ℝ) ∧
    (p.1 i : ℝ) / (p.2 i : ℝ) ≤ aR i

private lemma tf3_key {Qvec aL aR : Fin 3 → ℝ}
    {p : (Fin 3 → ℤ) × (Fin 3 → ℕ)} (hp : p ∈ tf3_Sset Qvec aL aR) :
    tf3_Key Qvec aL aR p := by
  obtain ⟨hq, hgcd, hbd, hden⟩ := hp
  -- abbreviations
  set a := p.1 with ha
  set q := p.2 with hqdef
  set g := tf3_g q with hgdef
  set g01 := tf3_g01 q with hg01def
  set g02 := tf3_g02 q with hg02def
  set g12 := tf3_g12 q with hg12def
  have hgpos : 1 ≤ g := tf3_g_pos q
  have hg01pos : 1 ≤ g01 := tf3_g01_pos q
  have hg02pos : 1 ≤ g02 := tf3_g02_pos q
  have hg12pos : 1 ≤ g12 := tf3_g12_pos q
  have hqpos : ∀ i, 1 ≤ q i := fun i => (hq i).2.1
  -- sum is the integer tf3_n p
  have hsumQ : (∑ i : Fin 3, (a i : ℚ) / (q i : ℚ)) = (tf3_n p : ℚ) := by
    have h := Rat.num_div_den (∑ i : Fin 3, (a i : ℚ) / (q i : ℚ))
    rw [hden] at h
    simp only [Nat.cast_one, div_one] at h
    exact h.symm
  have hsum3 : (a 0 : ℚ) / q 0 + (a 1 : ℚ) / q 1 + (a 2 : ℚ) / q 2 =
      (tf3_n p : ℚ) := by
    have h := hsumQ
    rw [Fin.sum_univ_three] at h
    exact h
  -- integer equation (E)
  have hE : a 0 * q 1 * q 2 + a 1 * q 0 * q 2 + a 2 * q 0 * q 1 =
      tf3_n p * q 0 * q 1 * q 2 := by
    have hq0ne : ((q 0 : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (by have := hqpos 0; omega)
    have hq1ne : ((q 1 : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (by have := hqpos 1; omega)
    have hq2ne : ((q 2 : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (by have := hqpos 2; omega)
    have h : ((a 0 * q 1 * q 2 + a 1 * q 0 * q 2 + a 2 * q 0 * q 1 : ℤ) : ℚ) =
        ((tf3_n p * q 0 * q 1 * q 2 : ℤ) : ℚ) := by
      push_cast
      rw [← hsum3]
      field_simp
    exact_mod_cast h
  -- no prime divides exactly one q i
  have hcover0 : ∀ r ∈ (q 0).primeFactors, r ∈ (q 1).primeFactors ∨
      r ∈ (q 2).primeFactors := by
    intro r hr
    simp only [Nat.mem_primeFactors] at hr ⊢
    obtain ⟨hrp, hr0, -⟩ := hr
    rcases tf3_prime_dvd_two (hgcd 0) hE hrp hr0 with h | h
    · exact Or.inl ⟨hrp, h, by have := hqpos 1; omega⟩
    · exact Or.inr ⟨hrp, h, by have := hqpos 2; omega⟩
  have hE1 : a 1 * q 0 * q 2 + a 0 * q 1 * q 2 + a 2 * q 1 * q 0 =
      tf3_n p * q 1 * q 0 * q 2 := by linear_combination hE
  have hcover1 : ∀ r ∈ (q 1).primeFactors, r ∈ (q 0).primeFactors ∨
      r ∈ (q 2).primeFactors := by
    intro r hr
    simp only [Nat.mem_primeFactors] at hr ⊢
    obtain ⟨hrp, hr1, -⟩ := hr
    rcases tf3_prime_dvd_two (hgcd 1) hE1 hrp hr1 with h | h
    · exact Or.inl ⟨hrp, h, by have := hqpos 0; omega⟩
    · exact Or.inr ⟨hrp, h, by have := hqpos 2; omega⟩
  have hE2 : a 2 * q 0 * q 1 + a 0 * q 2 * q 1 + a 1 * q 2 * q 0 =
      tf3_n p * q 2 * q 0 * q 1 := by linear_combination hE
  have hcover2 : ∀ r ∈ (q 2).primeFactors, r ∈ (q 0).primeFactors ∨
      r ∈ (q 1).primeFactors := by
    intro r hr
    simp only [Nat.mem_primeFactors] at hr ⊢
    obtain ⟨hrp, hr2, -⟩ := hr
    rcases tf3_prime_dvd_two (hgcd 2) hE2 hrp hr2 with h | h
    · exact Or.inl ⟨hrp, h, by have := hqpos 0; omega⟩
    · exact Or.inr ⟨hrp, h, by have := hqpos 1; omega⟩
  -- prime set partitions
  have hpart0 : (q 0).primeFactors =
      ((q 0).primeFactors ∩ (q 1).primeFactors ∩ (q 2).primeFactors) ∪
      (((q 0).primeFactors ∩ (q 1).primeFactors) \ (q 2).primeFactors) ∪
      (((q 0).primeFactors ∩ (q 2).primeFactors) \ (q 1).primeFactors) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro hr
      rcases hcover0 r hr with h | h
      · by_cases h2 : r ∈ (q 2).primeFactors
        · exact Or.inl (Or.inl ⟨⟨hr, h⟩, h2⟩)
        · exact Or.inl (Or.inr ⟨⟨hr, h⟩, h2⟩)
      · by_cases h1 : r ∈ (q 1).primeFactors
        · exact Or.inl (Or.inl ⟨⟨hr, h1⟩, h⟩)
        · exact Or.inr ⟨⟨hr, h⟩, h1⟩
    · rintro ((⟨⟨hr, -⟩, -⟩ | ⟨⟨hr, -⟩, -⟩) | ⟨⟨hr, -⟩, -⟩) <;> exact hr
  have hpart1 : (q 1).primeFactors =
      ((q 0).primeFactors ∩ (q 1).primeFactors ∩ (q 2).primeFactors) ∪
      (((q 0).primeFactors ∩ (q 1).primeFactors) \ (q 2).primeFactors) ∪
      (((q 1).primeFactors ∩ (q 2).primeFactors) \ (q 0).primeFactors) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro hr
      rcases hcover1 r hr with h | h
      · by_cases h2 : r ∈ (q 2).primeFactors
        · exact Or.inl (Or.inl ⟨⟨h, hr⟩, h2⟩)
        · exact Or.inl (Or.inr ⟨⟨h, hr⟩, h2⟩)
      · by_cases h0 : r ∈ (q 0).primeFactors
        · exact Or.inl (Or.inl ⟨⟨h0, hr⟩, h⟩)
        · exact Or.inr ⟨⟨hr, h⟩, h0⟩
    · rintro ((⟨⟨-, hr⟩, -⟩ | ⟨⟨-, hr⟩, -⟩) | ⟨⟨hr, -⟩, -⟩) <;> exact hr
  have hpart2 : (q 2).primeFactors =
      ((q 0).primeFactors ∩ (q 1).primeFactors ∩ (q 2).primeFactors) ∪
      (((q 0).primeFactors ∩ (q 2).primeFactors) \ (q 1).primeFactors) ∪
      (((q 1).primeFactors ∩ (q 2).primeFactors) \ (q 0).primeFactors) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro hr
      rcases hcover2 r hr with h | h
      · by_cases h1 : r ∈ (q 1).primeFactors
        · exact Or.inl (Or.inl ⟨⟨h, h1⟩, hr⟩)
        · exact Or.inl (Or.inr ⟨⟨h, hr⟩, h1⟩)
      · by_cases h0 : r ∈ (q 0).primeFactors
        · exact Or.inl (Or.inl ⟨⟨h0, h⟩, hr⟩)
        · exact Or.inr ⟨⟨h, hr⟩, h0⟩
    · rintro ((⟨⟨-, -⟩, hr⟩ | ⟨⟨-, hr⟩, -⟩) | ⟨⟨-, hr⟩, -⟩) <;> exact hr
  -- disjointness of the pieces appearing together
  have hdisj : ∀ {s t : Finset ℕ}, (∀ r, r ∈ s → r ∈ t → False) →
      Disjoint s t := by
    intro s t h
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact h r hr1 hr2
  have hd_T_T01 : Disjoint
      ((q 0).primeFactors ∩ (q 1).primeFactors ∩ (q 2).primeFactors)
      (((q 0).primeFactors ∩ (q 1).primeFactors) \ (q 2).primeFactors) := by
    apply hdisj
    intro r hr1 hr2
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hr1 hr2
    exact hr2.2 hr1.2
  have hd_T_T02 : Disjoint
      ((q 0).primeFactors ∩ (q 1).primeFactors ∩ (q 2).primeFactors)
      (((q 0).primeFactors ∩ (q 2).primeFactors) \ (q 1).primeFactors) := by
    apply hdisj
    intro r hr1 hr2
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hr1 hr2
    exact hr2.2 hr1.1.2
  have hd_T_T12 : Disjoint
      ((q 0).primeFactors ∩ (q 1).primeFactors ∩ (q 2).primeFactors)
      (((q 1).primeFactors ∩ (q 2).primeFactors) \ (q 0).primeFactors) := by
    apply hdisj
    intro r hr1 hr2
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hr1 hr2
    exact hr2.2 hr1.1.1
  have hd_T01_T02 : Disjoint
      (((q 0).primeFactors ∩ (q 1).primeFactors) \ (q 2).primeFactors)
      (((q 0).primeFactors ∩ (q 2).primeFactors) \ (q 1).primeFactors) := by
    apply hdisj
    intro r hr1 hr2
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hr1 hr2
    exact hr1.2 hr2.1.2
  have hd_T01_T12 : Disjoint
      (((q 0).primeFactors ∩ (q 1).primeFactors) \ (q 2).primeFactors)
      (((q 1).primeFactors ∩ (q 2).primeFactors) \ (q 0).primeFactors) := by
    apply hdisj
    intro r hr1 hr2
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hr1 hr2
    exact hr1.2 hr2.1.2
  have hd_T02_T12 : Disjoint
      (((q 0).primeFactors ∩ (q 2).primeFactors) \ (q 1).primeFactors)
      (((q 1).primeFactors ∩ (q 2).primeFactors) \ (q 0).primeFactors) := by
    apply hdisj
    intro r hr1 hr2
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hr1 hr2
    exact hr1.2 hr2.1.1
  -- factorisations
  have hfact : ∀ {i : Fin 3} {s t u : Finset ℕ},
      (q i).primeFactors = s ∪ t ∪ u → Disjoint s t →
      Disjoint (s ∪ t) u →
      q i = (∏ r ∈ s, r) * (∏ r ∈ t, r) * (∏ r ∈ u, r) := by
    intro i s t u hpart hd1 hd2
    have h := Nat.prod_primeFactors_of_squarefree (hq i).1
    rw [hpart, Finset.prod_union hd2, Finset.prod_union hd1] at h
    exact h.symm
  have hq0 : q 0 = g * g01 * g02 := by
    apply hfact hpart0 hd_T_T01
    rw [Finset.disjoint_union_left]
    exact ⟨hd_T_T02, hd_T01_T02⟩
  have hq1 : q 1 = g * g01 * g12 := by
    apply hfact hpart1 hd_T_T01
    rw [Finset.disjoint_union_left]
    exact ⟨hd_T_T12, hd_T01_T12⟩
  have hq2 : q 2 = g * g02 * g12 := by
    apply hfact hpart2 hd_T_T02
    rw [Finset.disjoint_union_left]
    exact ⟨hd_T_T12, hd_T02_T12⟩
  -- coprimality
  have hprimeT : ∀ r ∈ (q 0).primeFactors ∩ (q 1).primeFactors ∩
      (q 2).primeFactors, r.Prime := fun r hr =>
    Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp (Finset.mem_inter.mp hr).1).1
  have hprimeT01 : ∀ r ∈ ((q 0).primeFactors ∩ (q 1).primeFactors) \
      (q 2).primeFactors, r.Prime := fun r hr =>
    Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp (Finset.mem_sdiff.mp hr).1).1
  have hprimeT02 : ∀ r ∈ ((q 0).primeFactors ∩ (q 2).primeFactors) \
      (q 1).primeFactors, r.Prime := fun r hr =>
    Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp (Finset.mem_sdiff.mp hr).1).1
  have hprimeT12 : ∀ r ∈ ((q 1).primeFactors ∩ (q 2).primeFactors) \
      (q 0).primeFactors, r.Prime := fun r hr =>
    Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp (Finset.mem_sdiff.mp hr).1).1
  have hcop02_01 : Nat.Coprime g02 g01 :=
    tf3_coprime_prod hprimeT02 hprimeT01 hd_T01_T02.symm
  have hcop02_12 : Nat.Coprime g02 g12 :=
    tf3_coprime_prod hprimeT02 hprimeT12 hd_T02_T12
  -- key equation
  have hkey : a 0 * g12 + a 1 * g02 + a 2 * g01 =
      tf3_n p * g * g01 * g02 * g12 := by
    have hF : ((g : ℤ) ^ 2 * g01 * g02 * g12) *
        (a 0 * g12 + a 1 * g02 + a 2 * g01) =
        ((g : ℤ) ^ 2 * g01 * g02 * g12) *
        (tf3_n p * g * g01 * g02 * g12) := by
      have hE' := hE
      rw [hq0, hq1, hq2] at hE'
      push_cast at hE' ⊢
      linear_combination hE'
    have hFne : ((g : ℤ) ^ 2 * g01 * g02 * g12) ≠ 0 := by
      positivity
    exact mul_left_cancel₀ hFne hF
  -- the b package
  haveI : NeZero g01 := ⟨by omega⟩
  have hb_lt : tf3_b p < g01 := ZMod.val_lt _
  have hunit : IsUnit ((g02 : ℕ) : ZMod g01) :=
    (ZMod.isUnit_iff_coprime g02 g01).mpr hcop02_01
  have hb_eq : ((tf3_b p : ℕ) : ZMod g01) * ((g02 : ℕ) : ZMod g01) =
      -((a 0 : ℤ) : ZMod g01) := by
    unfold tf3_b
    rw [ZMod.natCast_zmod_val]
    push_cast
    calc (-((a 0 : ℤ) : ZMod g01)) * ((g02 : ℕ) : ZMod g01)⁻¹ *
          ((g02 : ℕ) : ZMod g01)
        = (-((a 0 : ℤ) : ZMod g01)) *
          (((g02 : ℕ) : ZMod g01)⁻¹ * ((g02 : ℕ) : ZMod g01)) := by ring
      _ = -((a 0 : ℤ) : ZMod g01) := by
          rw [ZMod.inv_mul_of_unit _ hunit, mul_one]
  -- divisibility
  have hdvd : (g01 : ℤ) ∣ a 1 - (tf3_b p : ℤ) * g12 := by
    have hkeyz := congrArg (fun y : ℤ => (y : ZMod g01)) hkey
    push_cast at hkeyz
    rw [ZMod.natCast_self] at hkeyz
    simp only [mul_zero, zero_mul, add_zero] at hkeyz
    have hprod : ((g02 : ℕ) : ZMod g01) *
        (((a 1 - (tf3_b p : ℤ) * g12 : ℤ)) : ZMod g01) = 0 := by
      push_cast
      linear_combination hkeyz - ((g12 : ℕ) : ZMod g01) * hb_eq
    have hz : (((a 1 - (tf3_b p : ℤ) * g12 : ℤ)) : ZMod g01) = 0 :=
      (IsUnit.mul_right_eq_zero hunit).mp hprod
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ g01).mp hz
  have ha1 : a 1 = (tf3_b p : ℤ) * g12 + tf3_k p * g01 := by
    have h := Int.ediv_mul_cancel hdvd
    unfold tf3_k at *
    linarith [h]
  -- gcd k g12 = 1
  have hgcdk : Int.gcd (tf3_k p) g12 = 1 := by
    by_contra hne
    have hdpos : 0 < Int.gcd (tf3_k p) g12 := by
      apply Int.gcd_pos_of_ne_zero_right
      exact_mod_cast (by omega : g12 ≠ 0)
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne
    have hrk : (r : ℤ) ∣ tf3_k p :=
      dvd_trans (by exact_mod_cast hrd) (Int.gcd_dvd_left _ _)
    have hrg12 : r ∣ g12 := by
      have h : (r : ℤ) ∣ (g12 : ℤ) :=
        dvd_trans (by exact_mod_cast hrd) (Int.gcd_dvd_right _ _)
      exact_mod_cast h
    have hra1 : (r : ℤ) ∣ a 1 := by
      rw [ha1]
      apply dvd_add
      · exact dvd_mul_of_dvd_right (by exact_mod_cast hrg12) _
      · exact dvd_mul_of_dvd_left hrk _
    have hrq1 : r ∣ q 1 := by
      rw [hq1]
      exact dvd_mul_of_dvd_right hrg12 _
    exact tf3_not_dvd_of_gcd (hgcd 1) hrp hrq1 hra1
  -- r.den = g12, r.num = k
  have hcross : (tf3_r p).num * g12 = tf3_k p * (tf3_r p).den := by
    have h1 : ((tf3_r p).num : ℚ) / (tf3_r p).den = (tf3_k p : ℚ) / g12 := by
      rw [Rat.num_div_den]
      rfl
    have h2 := (div_eq_div_iff (by exact_mod_cast (tf3_r p).den_pos.ne')
      (by exact_mod_cast (by omega : g12 ≠ 0))).mp h1
    have h3 : ((tf3_r p).num * g12 : ℤ) = tf3_k p * (tf3_r p).den := by
      have h2' : (((tf3_r p).num * (g12 : ℤ) : ℤ) : ℚ) =
          ((tf3_k p * ((tf3_r p).den : ℤ) : ℤ) : ℚ) := by
        push_cast
        push_cast at h2
        linarith [h2]
      exact_mod_cast h2'
    exact h3
  have hrden : (tf3_r p).den = g12 := by
    have hcopk : IsCoprime (tf3_k p) (g12 : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr hgcdk
    have hd1 : g12 ∣ (tf3_r p).den := by
      have h : (g12 : ℤ) ∣ tf3_k p * (tf3_r p).den := by
        rw [← hcross]
        exact dvd_mul_left _ _
      have h' := hcopk.symm.dvd_of_dvd_mul_left h
      exact_mod_cast h'
    have hcopr : IsCoprime (tf3_r p).num ((tf3_r p).den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact (tf3_r p).reduced
    have hd2 : (tf3_r p).den ∣ g12 := by
      have h : ((tf3_r p).den : ℤ) ∣ (tf3_r p).num * g12 := by
        rw [hcross]
        exact dvd_mul_left _ _
      have h' := hcopr.symm.dvd_of_dvd_mul_left h
      exact_mod_cast h'
    exact Nat.dvd_antisymm hd2 hd1
  have hrnum : (tf3_r p).num = tf3_k p := by
    rw [hrden] at hcross
    have : (g12 : ℤ) ≠ 0 := by exact_mod_cast (by omega : g12 ≠ 0)
    exact mul_right_cancel₀ this hcross
  -- interval identity
  have hrR : ((tf3_r p : ℚ) : ℝ) =
      (g : ℝ) * ((a 1 : ℝ) / (q 1 : ℝ)) - (tf3_b p : ℝ) / (g01 : ℝ) := by
    have ha1R : (a 1 : ℝ) = (tf3_b p : ℝ) * g12 + (tf3_k p : ℝ) * g01 := by
      have h : ((a 1 : ℤ) : ℝ) =
          (((tf3_b p : ℤ) * g12 + tf3_k p * g01 : ℤ) : ℝ) := by
        exact_mod_cast ha1
      push_cast at h
      exact h
    have hg01R : (g01 : ℝ) ≠ 0 := by exact_mod_cast (by omega : g01 ≠ 0)
    have hg12R : (g12 : ℝ) ≠ 0 := by exact_mod_cast (by omega : g12 ≠ 0)
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    have hkey1 : (tf3_k p : ℝ) / g12 =
        (a 1 : ℝ) / ((g01 : ℝ) * g12) - (tf3_b p : ℝ) / g01 := by
      rw [ha1R]
      field_simp
      ring
    have hkey2 : (g : ℝ) * ((a 1 : ℝ) / (q 1 : ℝ)) =
        (a 1 : ℝ) / ((g01 : ℝ) * g12) := by
      rw [hq1]
      push_cast
      field_simp
    unfold tf3_r
    push_cast
    rw [hkey1, hkey2]
  exact ⟨hq0, hq1, hq2, hcop02_01, hcop02_12, hkey, hb_lt, ha1, hgcdk,
    hrden, hrnum, hrR, hsumQ, hq, hgcd, hbd⟩


/-- The `ε0` component of `tf3_κ` lies in `{0, 1}`. -/
private lemma tf3_eps_mem {Qvec aL aR : Fin 3 → ℝ}
    {p : (Fin 3 → ℤ) × (Fin 3 → ℕ)} (hQ0 : 1 ≤ Qvec 0)
    (key : tf3_Key Qvec aL aR p) :
    p.1 0 - Int.floor ((p.2 0 : ℝ) *
      (aL 0 + (tf3_j (aL 0) (Qvec 0) ((p.1 0 : ℝ) / (p.2 0 : ℝ)) : ℝ) /
        Qvec 0)) ∈ Finset.Icc 0 1 := by
  set j0 := tf3_j (aL 0) (Qvec 0) ((p.1 0 : ℝ) / (p.2 0 : ℝ)) with hj0
  have hspec := tf3_j_spec (show 0 < Qvec 0 by linarith) (key.hbd 0)
  have hq0pos : (0 : ℝ) < p.2 0 := by
    exact_mod_cast (key.hq 0).2.1
  have hq0ne : (p.2 0 : ℝ) ≠ 0 := ne_of_gt hq0pos
  set y : ℝ := (p.2 0 : ℝ) * (aL 0 + (j0 : ℝ) / Qvec 0) with hy
  have h1 : y ≤ p.1 0 := by
    have h := mul_le_mul_of_nonneg_left hspec.2.1 (le_of_lt hq0pos)
    rw [mul_div_cancel₀ _ hq0ne] at h
    exact h
  have h2 : (p.1 0 : ℝ) < y + 1 := by
    have hlt := hspec.2.2
    have heq : aL 0 + ((j0 : ℝ) + 1) / Qvec 0 =
        (aL 0 + (j0 : ℝ) / Qvec 0) + 1 / Qvec 0 := by
      field_simp
      ring
    rw [heq] at hlt
    have h := mul_lt_mul_of_pos_left hlt hq0pos
    rw [mul_div_cancel₀ _ hq0ne] at h
    have hqQ : (p.2 0 : ℝ) / Qvec 0 ≤ 1 := by
      rw [div_le_one (by linarith : 0 < Qvec 0)]
      exact (key.hq 0).2.2
    have h3 : (p.2 0 : ℝ) * ((aL 0 + (j0 : ℝ) / Qvec 0) + 1 / Qvec 0) =
        y + (p.2 0 : ℝ) / Qvec 0 := by
      rw [hy]
      field_simp
    linarith [h, hqQ, h3.le]
  have hfl1 : Int.floor y ≤ p.1 0 := by
    have h : (Int.floor y : ℝ) ≤ (p.1 0 : ℝ) :=
      le_trans (Int.floor_le y) h1
    exact_mod_cast h
  have hfl2 : p.1 0 ≤ Int.floor y + 1 := by
    have h : (p.1 0 : ℝ) < (Int.floor y : ℝ) + 2 := by
      have := Int.lt_floor_add_one y
      linarith
    have h' : p.1 0 < Int.floor y + 2 := by exact_mod_cast h
    omega
  rw [Finset.mem_Icc]
  constructor <;> omega

/-- One `(n, class)` fiber, case `G01 ≤ G12`, where `G01 = 2 ^ e01` and `G12 = 2 ^ e12`. -/
private lemma tf3_fiber_le (Qvec aL aR : Fin 3 → ℝ)
    (hQ : ∀ i, 1 ≤ Qvec i) (haL : ∀ i, -1 ≤ aL i) (haR : ∀ i, aR i ≤ 1)
    (hδ : ∀ i, 1 / Qvec i ≤ aR i - aL i)
    (s : Finset ((Fin 3 → ℤ) × (Fin 3 → ℕ)))
    (hs : ∀ p ∈ s, p ∈ tf3_Sset Qvec aL aR)
    (n : ℤ) (e e01 e02 e12 : ℕ) (hcase : 2 ^ e01 ≤ 2 ^ e12) :
    ((s.filter (fun p => (tf3_n p, tf3_class p.2) =
      (n, (e, e01, e02, e12)))).card : ℝ)
      ≤ 40 * ((aR 0 - aL 0) * (aR 1 - aL 1)) * (Qvec 0 * Qvec 1 * Qvec 2) := by
  classical
  set s1 := s.filter (fun p => (tf3_n p, tf3_class p.2) =
    (n, (e, e01, e02, e12))) with hs1def
  have hδQ : ∀ i, 1 ≤ (aR i - aL i) * Qvec i := by
    intro i
    have hQi : 0 < Qvec i := by have := hQ i; linarith
    exact (div_le_iff₀ hQi).mp (hδ i)
  have hδpos : ∀ i, 0 < aR i - aL i := by
    intro i
    have hQi : 0 < Qvec i := by have := hQ i; linarith
    have h1 : (0 : ℝ) < 1 / Qvec i := by positivity
    linarith [hδ i]
  -- component extraction for members of s1
  have hcomp : ∀ p ∈ s1, tf3_n p = n ∧ Nat.log 2 (tf3_g p.2) = e ∧
      Nat.log 2 (tf3_g01 p.2) = e01 ∧ Nat.log 2 (tf3_g02 p.2) = e02 ∧
      Nat.log 2 (tf3_g12 p.2) = e12 ∧ p ∈ s := by
    intro p hp
    rw [hs1def, Finset.mem_filter] at hp
    have h := hp.2
    simp only [tf3_class, Prod.mk.injEq] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hp.1⟩
  by_cases hs1empty : s1 = ∅
  · rw [hs1empty]
    simp only [Finset.card_empty, Nat.cast_zero]
    apply mul_nonneg
    · apply mul_nonneg (by norm_num)
      exact mul_nonneg (le_of_lt (hδpos 0)) (le_of_lt (hδpos 1))
    · have h0 := hQ 0; have h1 := hQ 1; have h2 := hQ 2
      positivity
  obtain ⟨pstar, hpstar⟩ := Finset.nonempty_iff_ne_empty.mpr hs1empty
  have keystar := tf3_key (hs pstar (hcomp pstar hpstar).2.2.2.2.2)
  have hcompstar := hcomp pstar hpstar
  -- G * G02 * G12 ≤ Q 2
  have hQ2bound : ((2 ^ e : ℕ) : ℝ) * ((2 ^ e02 : ℕ) : ℝ) *
      ((2 ^ e12 : ℕ) : ℝ) ≤ Qvec 2 := by
    have hd1 := (tf3_dyadic (tf3_g_pos pstar.2) hcompstar.2.1).1
    have hd02 := (tf3_dyadic (tf3_g02_pos pstar.2) hcompstar.2.2.2.1).1
    have hd12 := (tf3_dyadic (tf3_g12_pos pstar.2) hcompstar.2.2.2.2.1).1
    calc ((2 ^ e : ℕ) : ℝ) * ((2 ^ e02 : ℕ) : ℝ) * ((2 ^ e12 : ℕ) : ℝ)
        ≤ (tf3_g pstar.2 : ℝ) * (tf3_g02 pstar.2 : ℝ) *
            (tf3_g12 pstar.2 : ℝ) := by
          apply mul_le_mul
          · apply mul_le_mul (by exact_mod_cast hd1) (by exact_mod_cast hd02)
              (by positivity) (by positivity)
          · exact_mod_cast hd12
          · positivity
          · positivity
      _ = (pstar.2 2 : ℝ) := by
          rw [keystar.hq2]
          push_cast
          ring
      _ ≤ Qvec 2 := (keystar.hq 2).2.2
  -- the key finset K
  set K : Finset (ℕ × ℕ × ℕ × ℕ × ℤ × ℕ) :=
    Finset.Ico (2 ^ e) (2 * 2 ^ e) ×ˢ Finset.Ico (2 ^ e01) (2 * 2 ^ e01) ×ˢ
    Finset.Ico (2 ^ e02) (2 * 2 ^ e02) ×ˢ
    Finset.range (Nat.floor ((aR 0 - aL 0) * Qvec 0) + 1) ×ˢ
    Finset.Icc 0 1 ×ˢ
    Finset.range (Nat.floor ((aR 1 - aL 1) * Qvec 1) + 1) with hKdef
  have hmaps : Set.MapsTo (tf3_κ Qvec aL aR) s1 K := by
    intro p hp
    have hp1 : p ∈ s1 := Finset.mem_coe.mp hp
    have hc := hcomp p hp1
    have key := tf3_key (hs p hc.2.2.2.2.2)
    have hd := tf3_dyadic (tf3_g_pos p.2) hc.2.1
    have hd01 := tf3_dyadic (tf3_g01_pos p.2) hc.2.2.1
    have hd02 := tf3_dyadic (tf3_g02_pos p.2) hc.2.2.2.1
    have hspec0 := tf3_j_spec (show 0 < Qvec 0 by have := hQ 0; linarith)
      (key.hbd 0)
    have hspec1 := tf3_j_spec (show 0 < Qvec 1 by have := hQ 1; linarith)
      (key.hbd 1)
    have heps := tf3_eps_mem (hQ 0) key
    rw [Finset.mem_coe, hKdef]
    unfold tf3_κ
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range,
      Finset.mem_Icc]
    refine ⟨⟨hd.1, hd.2⟩, ⟨hd01.1, hd01.2⟩, ⟨hd02.1, hd02.2⟩,
      by omega, Finset.mem_Icc.mp heps, by omega⟩
  have hpart : s1.card = ∑ κ ∈ K,
      (s1.filter (fun p => tf3_κ Qvec aL aR p = κ)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  -- bound for one κ-fiber
  have hκbound : ∀ κ ∈ K,
      ((s1.filter (fun p => tf3_κ Qvec aL aR p = κ)).card : ℝ) ≤
        5 * ((2 ^ e12 : ℕ) : ℝ) / ((2 ^ e01 : ℕ) : ℝ) := by
    intro κ _
    obtain ⟨gκ, g01κ, g02κ, j0κ, ε0κ, j1κ⟩ := κ
    set s2 := s1.filter (fun p => tf3_κ Qvec aL aR p =
      (gκ, g01κ, g02κ, j0κ, ε0κ, j1κ)) with hs2def
    have hG01posR : (0 : ℝ) < ((2 ^ e01 : ℕ) : ℝ) := by positivity
    have hG12posR : (0 : ℝ) < ((2 ^ e12 : ℕ) : ℝ) := by positivity
    by_cases hs2empty : s2 = ∅
    · rw [hs2empty]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hs2empty
    -- components on s2
    have hcomp2 : ∀ p ∈ s2, tf3_g p.2 = gκ ∧ tf3_g01 p.2 = g01κ ∧
        tf3_g02 p.2 = g02κ ∧
        tf3_j (aL 0) (Qvec 0) ((p.1 0 : ℝ) / (p.2 0 : ℝ)) = j0κ ∧
        p.1 0 - Int.floor ((p.2 0 : ℝ) *
          (aL 0 + (tf3_j (aL 0) (Qvec 0) ((p.1 0 : ℝ) / (p.2 0 : ℝ)) : ℝ) /
            Qvec 0)) = ε0κ ∧
        tf3_j (aL 1) (Qvec 1) ((p.1 1 : ℝ) / (p.2 1 : ℝ)) = j1κ ∧
        p ∈ s1 := by
      intro p hp
      rw [hs2def, Finset.mem_filter] at hp
      have h := hp.2
      simp only [tf3_κ, Prod.mk.injEq] at h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hp.1⟩
    have key_of : ∀ p ∈ s2, tf3_Key Qvec aL aR p := fun p hp =>
      tf3_key (hs p (hcomp p (hcomp2 p hp).2.2.2.2.2.2).2.2.2.2.2)
    have ha0const : ∀ p ∈ s2, p.1 0 = p0.1 0 := by
      intro p hp
      have hc := hcomp2 p hp
      have hc0 := hcomp2 p0 hp0
      have hq0eq : p.2 0 = p0.2 0 := by
        rw [(key_of p hp).hq0, (key_of p0 hp0).hq0, hc.1, hc.2.1, hc.2.2.1,
          hc0.1, hc0.2.1, hc0.2.2.1]
      have hε := hc.2.2.2.2.1
      have hε0 := hc0.2.2.2.2.1
      rw [hc.2.2.2.1, hq0eq] at hε
      rw [hc0.2.2.2.1] at hε0
      omega
    have hbconst : ∀ p ∈ s2, tf3_b p = tf3_b p0 := by
      intro p hp
      have hc := hcomp2 p hp
      have hc0 := hcomp2 p0 hp0
      unfold tf3_b
      rw [ha0const p hp, hc.2.1, hc0.2.1, hc.2.2.1, hc0.2.2.1]
    -- injectivity of tf3_r on s2
    have hinj : Set.InjOn tf3_r s2 := by
      intro p hp p' hp' hrEq
      have hp2 : p ∈ s2 := Finset.mem_coe.mp hp
      have hp'2 : p' ∈ s2 := Finset.mem_coe.mp hp'
      have hc := hcomp2 p hp2
      have hc' := hcomp2 p' hp'2
      have key := key_of p hp2
      have key' := key_of p' hp'2
      have hg_eq : tf3_g p.2 = tf3_g p'.2 := hc.1.trans hc'.1.symm
      have hg01_eq : tf3_g01 p.2 = tf3_g01 p'.2 := hc.2.1.trans hc'.2.1.symm
      have hg02_eq : tf3_g02 p.2 = tf3_g02 p'.2 :=
        hc.2.2.1.trans hc'.2.2.1.symm
      have ha0_eq : p.1 0 = p'.1 0 :=
        (ha0const p hp2).trans (ha0const p' hp'2).symm
      have hg12_eq : tf3_g12 p.2 = tf3_g12 p'.2 := by
        rw [← key.hrden, ← key'.hrden, hrEq]
      have hk_eq : tf3_k p = tf3_k p' := by
        rw [← key.hrnum, ← key'.hrnum, hrEq]
      have hb_eq : tf3_b p = tf3_b p' :=
        (hbconst p hp2).trans (hbconst p' hp'2).symm
      have hq0_eq : p.2 0 = p'.2 0 := by
        rw [key.hq0, key'.hq0, hg_eq, hg01_eq, hg02_eq]
      have hq1_eq : p.2 1 = p'.2 1 := by
        rw [key.hq1, key'.hq1, hg_eq, hg01_eq, hg12_eq]
      have hq2_eq : p.2 2 = p'.2 2 := by
        rw [key.hq2, key'.hq2, hg_eq, hg02_eq, hg12_eq]
      have ha1_eq : p.1 1 = p'.1 1 := by
        rw [key.ha1, key'.ha1, hb_eq, hg12_eq, hk_eq, hg01_eq]
      have hn_eq : tf3_n p = tf3_n p' :=
        (hcomp p hc.2.2.2.2.2.2).1.trans (hcomp p' hc'.2.2.2.2.2.2).1.symm
      have ha2_eq : p.1 2 = p'.1 2 := by
        have hkey' := key'.hkey
        rw [← hg_eq, ← hg01_eq, ← hg02_eq, ← hg12_eq, ← ha0_eq, ← ha1_eq,
          ← hn_eq] at hkey'
        have hdiff : (p.1 2 - p'.1 2) * (tf3_g01 p.2 : ℤ) = 0 := by
          linear_combination key.hkey - hkey'
        rcases mul_eq_zero.mp hdiff with h | h
        · omega
        · have hpos := tf3_g01_pos p.2
          have : (tf3_g01 p.2 : ℤ) ≠ 0 := by exact_mod_cast (by omega)
          exact absurd h this
      apply Prod.ext
      · funext i
        fin_cases i
        · exact ha0_eq
        · exact ha1_eq
        · exact ha2_eq
      · funext i
        fin_cases i
        · exact hq0_eq
        · exact hq1_eq
        · exact hq2_eq
    -- the image is separated in a short interval
    set R := s2.image tf3_r with hRdef
    have hcardR : R.card = s2.card := Finset.card_image_of_injOn hinj
    set xκ : ℝ := (gκ : ℝ) * (aL 1 + (j1κ : ℝ) / Qvec 1) -
      (tf3_b p0 : ℝ) / (g01κ : ℝ) with hxκ
    have hc0 := hcomp2 p0 hp0
    have key0 := key_of p0 hp0
    have hgκpos : 1 ≤ gκ := by
      have hd := (tf3_dyadic (tf3_g_pos p0.2)
        (hcomp p0 hc0.2.2.2.2.2.2).2.1).1
      have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      omega
    have hg01κge : 2 ^ e01 ≤ g01κ := by
      have hd := (tf3_dyadic (tf3_g01_pos p0.2)
        (hcomp p0 hc0.2.2.2.2.2.2).2.2.1).1
      omega
    have hg12p0ge : 2 ^ e12 ≤ tf3_g12 p0.2 :=
      (tf3_dyadic (tf3_g12_pos p0.2)
        (hcomp p0 hc0.2.2.2.2.2.2).2.2.2.2.1).1
    -- gκ / Q 1 ≤ 1 / (G01 * G12)
    have hgQ : (gκ : ℝ) / Qvec 1 ≤
        1 / (((2 ^ e01 : ℕ) : ℝ) * ((2 ^ e12 : ℕ) : ℝ)) := by
      have hq1p0 : p0.2 1 = gκ * g01κ * tf3_g12 p0.2 := by
        rw [key0.hq1, hc0.1, hc0.2.1]
      have hgκR : (0 : ℝ) < gκ := by exact_mod_cast hgκpos
      have hg01κR : (0 : ℝ) < g01κ := by
        have h : 1 ≤ g01κ := by
          have := hg01κge
          have h2 : 1 ≤ 2 ^ e01 := Nat.one_le_two_pow
          omega
        exact_mod_cast h
      have hg12R : (0 : ℝ) < tf3_g12 p0.2 := by
        exact_mod_cast tf3_g12_pos p0.2
      calc (gκ : ℝ) / Qvec 1 ≤ (gκ : ℝ) / (p0.2 1 : ℝ) := by
            gcongr
            · exact_mod_cast (key0.hq 1).2.1
            · exact (key0.hq 1).2.2
        _ = 1 / ((g01κ : ℝ) * (tf3_g12 p0.2 : ℝ)) := by
            rw [hq1p0]
            push_cast
            field_simp
        _ ≤ 1 / (((2 ^ e01 : ℕ) : ℝ) * ((2 ^ e12 : ℕ) : ℝ)) := by
            apply one_div_le_one_div_of_le
            · positivity
            · apply mul_le_mul (by exact_mod_cast hg01κge)
                (by exact_mod_cast hg12p0ge) (by positivity) (by positivity)
    have hsep := tf3_separated (R := R) (D := 2 * 2 ^ e12)
      (Nat.mul_pos (by norm_num) (pow_pos (show 0 < 2 by norm_num) _)) (x := xκ)
      (L := 1 / (((2 ^ e01 : ℕ) : ℝ) * ((2 ^ e12 : ℕ) : ℝ)))
      (by positivity)
      (by
        intro r hr
        rw [hRdef, Finset.mem_image] at hr
        obtain ⟨p, hp, rfl⟩ := hr
        have key := key_of p hp
        rw [key.hrden]
        have hd := (tf3_dyadic (tf3_g12_pos p.2)
          (hcomp p (hcomp2 p hp).2.2.2.2.2.2).2.2.2.2.1).2
        omega)
      (by
        intro r hr
        rw [hRdef, Finset.mem_image] at hr
        obtain ⟨p, hp, rfl⟩ := hr
        have key := key_of p hp
        have hc := hcomp2 p hp
        have hrR := key.hrR
        rw [hc.1, hc.2.1, hbconst p hp] at hrR
        have hspec1 := tf3_j_spec (show 0 < Qvec 1 by have := hQ 1; linarith)
          (key.hbd 1)
        rw [hc.2.2.2.2.2.1] at hspec1
        have hgκR : (0 : ℝ) ≤ gκ := by positivity
        constructor
        · rw [hrR, hxκ]
          have h := mul_le_mul_of_nonneg_left hspec1.2.1 hgκR
          linarith
        · rw [hrR, hxκ]
          have heq : aL 1 + ((j1κ : ℝ) + 1) / Qvec 1 =
              (aL 1 + (j1κ : ℝ) / Qvec 1) + 1 / Qvec 1 := by
            field_simp
            ring
          rw [heq] at hspec1
          have hgκR' : (0 : ℝ) < gκ := by exact_mod_cast hgκpos
          have h := mul_lt_mul_of_pos_left hspec1.2.2 hgκR'
          have h3 : (gκ : ℝ) * ((aL 1 + (j1κ : ℝ) / Qvec 1) + 1 / Qvec 1) =
              (gκ : ℝ) * (aL 1 + (j1κ : ℝ) / Qvec 1) + (gκ : ℝ) / Qvec 1 := by
            field_simp
          linarith [h, hgQ, h3.le])
    rw [hcardR] at hsep
    have heq : (((2 * 2 ^ e12 : ℕ) : ℝ)) ^ 2 *
        (1 / (((2 ^ e01 : ℕ) : ℝ) * ((2 ^ e12 : ℕ) : ℝ))) =
        4 * (((2 ^ e12 : ℕ) : ℝ) / ((2 ^ e01 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    rw [heq] at hsep
    have h1le : (1 : ℝ) ≤ ((2 ^ e12 : ℕ) : ℝ) / ((2 ^ e01 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hG01posR]
      have h : ((2 ^ e01 : ℕ) : ℝ) ≤ ((2 ^ e12 : ℕ) : ℝ) := by
        exact_mod_cast hcase
      linarith
    have heq2 : 5 * ((2 ^ e12 : ℕ) : ℝ) / ((2 ^ e01 : ℕ) : ℝ) =
        5 * (((2 ^ e12 : ℕ) : ℝ) / ((2 ^ e01 : ℕ) : ℝ)) := by ring
    rw [heq2]
    linarith [hsep, h1le]
  -- card of K
  have hIco : ∀ m : ℕ, (Finset.Ico m (2 * m)).card = m := by
    intro m
    rw [Nat.card_Ico]
    omega
  have hKcard : K.card = 2 ^ e * (2 ^ e01 * (2 ^ e02 *
      ((Nat.floor ((aR 0 - aL 0) * Qvec 0) + 1) *
        (2 * (Nat.floor ((aR 1 - aL 1) * Qvec 1) + 1))))) := by
    rw [hKdef]
    simp [Finset.card_product, hIco, Int.card_Icc, Finset.card_range]
  have hfloor : ∀ i, (Nat.floor ((aR i - aL i) * Qvec i) : ℝ) + 1 ≤
      2 * (aR i - aL i) * Qvec i := by
    intro i
    have h1 : (Nat.floor ((aR i - aL i) * Qvec i) : ℝ) ≤
        (aR i - aL i) * Qvec i :=
      Nat.floor_le (by have := hδQ i; linarith)
    have h2 := hδQ i
    linarith
  have hKbound : (K.card : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) * (((2 ^ e01 : ℕ) : ℝ) *
      (((2 ^ e02 : ℕ) : ℝ) * ((2 * (aR 0 - aL 0) * Qvec 0) *
        (2 * (2 * (aR 1 - aL 1) * Qvec 1))))) := by
    rw [hKcard]
    push_cast
    gcongr
    · apply mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hδpos 0)))
      have := hQ 0; linarith
    · exact hfloor 0
    · exact hfloor 1
  -- assemble
  have hsum : (s1.card : ℝ) ≤ (K.card : ℝ) *
      (5 * ((2 ^ e12 : ℕ) : ℝ) / ((2 ^ e01 : ℕ) : ℝ)) := by
    have h1 : (s1.card : ℝ) = ∑ κ ∈ K,
        ((s1.filter (fun p => tf3_κ Qvec aL aR p = κ)).card : ℝ) := by
      rw [hpart]
      push_cast
      rfl
    rw [h1]
    calc ∑ κ ∈ K, ((s1.filter (fun p => tf3_κ Qvec aL aR p = κ)).card : ℝ)
        ≤ ∑ _κ ∈ K, (5 * ((2 ^ e12 : ℕ) : ℝ) / ((2 ^ e01 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hκbound
      _ = (K.card : ℝ) * (5 * ((2 ^ e12 : ℕ) : ℝ) / ((2 ^ e01 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hG01ne : ((2 ^ e01 : ℕ) : ℝ) ≠ 0 := by positivity
  calc (s1.card : ℝ)
      ≤ (((2 ^ e : ℕ) : ℝ) * (((2 ^ e01 : ℕ) : ℝ) *
          (((2 ^ e02 : ℕ) : ℝ) * ((2 * (aR 0 - aL 0) * Qvec 0) *
            (2 * (2 * (aR 1 - aL 1) * Qvec 1)))))) *
          (5 * ((2 ^ e12 : ℕ) : ℝ) / ((2 ^ e01 : ℕ) : ℝ)) :=
        le_trans hsum (mul_le_mul_of_nonneg_right hKbound (by positivity))
    _ = 40 * ((aR 0 - aL 0) * (aR 1 - aL 1)) * (Qvec 0 * Qvec 1) *
          (((2 ^ e : ℕ) : ℝ) * ((2 ^ e02 : ℕ) : ℝ) *
            ((2 ^ e12 : ℕ) : ℝ)) := by
        field_simp
        ring
    _ ≤ 40 * ((aR 0 - aL 0) * (aR 1 - aL 1)) * (Qvec 0 * Qvec 1) *
          Qvec 2 := by
        apply mul_le_mul_of_nonneg_left hQ2bound
        apply mul_nonneg
        · apply mul_nonneg (by norm_num)
          exact mul_nonneg (le_of_lt (hδpos 0)) (le_of_lt (hδpos 1))
        · have h0 := hQ 0; have h1 := hQ 1
          positivity
    _ = 40 * ((aR 0 - aL 0) * (aR 1 - aL 1)) *
          (Qvec 0 * Qvec 1 * Qvec 2) := by ring


private def tf3_swapPair (p : (Fin 3 → ℤ) × (Fin 3 → ℕ)) :
    (Fin 3 → ℤ) × (Fin 3 → ℕ) :=
  (p.1 ∘ Equiv.swap 0 2, p.2 ∘ Equiv.swap 0 2)

private lemma tf3_swap_involutive : Function.Involutive tf3_swapPair := by
  intro p
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [tf3_swapPair]

private lemma tf3_swapPair_mem {Qvec aL aR : Fin 3 → ℝ}
    {p : (Fin 3 → ℤ) × (Fin 3 → ℕ)} (hp : p ∈ tf3_Sset Qvec aL aR) :
    tf3_swapPair p ∈ tf3_Sset (Qvec ∘ Equiv.swap 0 2) (aL ∘ Equiv.swap 0 2)
      (aR ∘ Equiv.swap 0 2) := by
  obtain ⟨hq, hgcd, hbd, hden⟩ := hp
  refine ⟨fun i => hq (Equiv.swap 0 2 i), fun i => hgcd (Equiv.swap 0 2 i),
    fun i => hbd (Equiv.swap 0 2 i), ?_⟩
  have hsum : (∑ i : Fin 3, ((tf3_swapPair p).1 i : ℚ) /
      ((tf3_swapPair p).2 i : ℚ)) =
      ∑ i : Fin 3, (p.1 i : ℚ) / (p.2 i : ℚ) := by
    simp only [tf3_swapPair, Function.comp_apply]
    exact Equiv.sum_comp (Equiv.swap (0 : Fin 3) 2) (fun i => (p.1 i : ℚ) / (p.2 i : ℚ))
  rw [hsum]
  exact hden

private lemma tf3_n_swap (p : (Fin 3 → ℤ) × (Fin 3 → ℕ)) :
    tf3_n (tf3_swapPair p) = tf3_n p := by
  unfold tf3_n
  congr 1
  simp only [tf3_swapPair, Function.comp_apply]
  exact Equiv.sum_comp (Equiv.swap (0 : Fin 3) 2) (fun i => (p.1 i : ℚ) / (p.2 i : ℚ))

private lemma tf3_class_swap (q : Fin 3 → ℕ) :
    tf3_class (q ∘ Equiv.swap 0 2) =
      (Nat.log 2 (tf3_g q), Nat.log 2 (tf3_g12 q), Nat.log 2 (tf3_g02 q),
       Nat.log 2 (tf3_g01 q)) := by
  have h0 : (q ∘ Equiv.swap 0 2) 0 = q 2 := by simp
  have h1 : (q ∘ Equiv.swap 0 2) 1 = q 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have h2 : (q ∘ Equiv.swap 0 2) 2 = q 0 := by simp
  have hg : tf3_g (q ∘ Equiv.swap 0 2) = tf3_g q := by
    unfold tf3_g
    rw [h0, h1, h2]
    congr 1
    ext r
    simp only [Finset.mem_inter]
    tauto
  have hg01 : tf3_g01 (q ∘ Equiv.swap 0 2) = tf3_g12 q := by
    unfold tf3_g01 tf3_g12
    rw [h0, h1, h2]
    congr 1
    ext r
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hg02 : tf3_g02 (q ∘ Equiv.swap 0 2) = tf3_g02 q := by
    unfold tf3_g02
    rw [h0, h1, h2]
    congr 1
    ext r
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hg12 : tf3_g12 (q ∘ Equiv.swap 0 2) = tf3_g01 q := by
    unfold tf3_g12 tf3_g01
    rw [h0, h1, h2]
    congr 1
    ext r
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  unfold tf3_class
  rw [hg, hg01, hg02, hg12]

/-- One `(n, class)` fiber, case `G12 ≤ G01`, by transport `0 ↔ 2`. -/
private lemma tf3_fiber_ge (Qvec aL aR : Fin 3 → ℝ)
    (hQ : ∀ i, 1 ≤ Qvec i) (haL : ∀ i, -1 ≤ aL i) (haR : ∀ i, aR i ≤ 1)
    (hδ : ∀ i, 1 / Qvec i ≤ aR i - aL i)
    (s : Finset ((Fin 3 → ℤ) × (Fin 3 → ℕ)))
    (hs : ∀ p ∈ s, p ∈ tf3_Sset Qvec aL aR)
    (n : ℤ) (e e01 e02 e12 : ℕ) (hcase : 2 ^ e12 ≤ 2 ^ e01) :
    ((s.filter (fun p => (tf3_n p, tf3_class p.2) =
      (n, (e, e01, e02, e12)))).card : ℝ)
      ≤ 40 * ((aR 1 - aL 1) * (aR 2 - aL 2)) * (Qvec 0 * Qvec 1 * Qvec 2) := by
  classical
  set s' := s.image tf3_swapPair with hs'def
  have hbound := tf3_fiber_le (Qvec ∘ Equiv.swap 0 2) (aL ∘ Equiv.swap 0 2)
    (aR ∘ Equiv.swap 0 2)
    (fun i => hQ (Equiv.swap 0 2 i)) (fun i => haL (Equiv.swap 0 2 i))
    (fun i => haR (Equiv.swap 0 2 i)) (fun i => hδ (Equiv.swap 0 2 i))
    s'
    (by
      intro p' hp'
      rw [hs'def, Finset.mem_image] at hp'
      obtain ⟨p, hp, rfl⟩ := hp'
      exact tf3_swapPair_mem (hs p hp))
    n e e12 e02 e01 hcase
  have hcardEq : (s.filter (fun p => (tf3_n p, tf3_class p.2) =
        (n, (e, e01, e02, e12)))).card =
      (s'.filter (fun p => (tf3_n p, tf3_class p.2) =
        (n, (e, e12, e02, e01)))).card := by
    apply Finset.card_bij (fun p _ => tf3_swapPair p)
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨?_, ?_⟩
      · rw [hs'def, Finset.mem_image]
        exact ⟨p, hp.1, rfl⟩
      · have hsrc := hp.2
        simp only [tf3_class, Prod.mk.injEq] at hsrc
        have hclass : tf3_class (tf3_swapPair p).2 =
            (Nat.log 2 (tf3_g p.2), Nat.log 2 (tf3_g12 p.2),
             Nat.log 2 (tf3_g02 p.2), Nat.log 2 (tf3_g01 p.2)) :=
          tf3_class_swap p.2
        rw [tf3_n_swap, hclass]
        simp only [Prod.mk.injEq]
        exact ⟨hsrc.1, hsrc.2.1, hsrc.2.2.2.2, hsrc.2.2.2.1, hsrc.2.2.1⟩
    · intro p _ p' _ h
      exact tf3_swap_involutive.injective h
    · intro p' hp'
      rw [Finset.mem_filter] at hp'
      obtain ⟨hp's', hcond⟩ := hp'
      rw [hs'def, Finset.mem_image] at hp's'
      obtain ⟨p, hp, rfl⟩ := hp's'
      refine ⟨p, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨hp, ?_⟩
      have hclass : tf3_class (tf3_swapPair p).2 =
          (Nat.log 2 (tf3_g p.2), Nat.log 2 (tf3_g12 p.2),
           Nat.log 2 (tf3_g02 p.2), Nat.log 2 (tf3_g01 p.2)) :=
        tf3_class_swap p.2
      rw [tf3_n_swap, hclass] at hcond
      simp only [tf3_class, Prod.mk.injEq] at hcond ⊢
      exact ⟨hcond.1, hcond.2.1, hcond.2.2.2.2, hcond.2.2.2.1, hcond.2.2.1⟩
  rw [hcardEq]
  refine le_trans hbound (le_of_eq ?_)
  have hs0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by simp
  have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have hs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by simp
  simp only [Function.comp_apply, hs0, hs1, hs2]
  ring


-- \label{lem:three}
theorem lem_three
    (Qvec aL aR : Fin 3 → ℝ)
    (hQ : ∀ i, 1 ≤ Qvec i)
    (haL : ∀ i, -1 ≤ aL i) (haR : ∀ i, aR i ≤ 1)
    (hδ : ∀ i, 1 / Qvec i ≤ aR i - aL i) :
    let δ := fun i => aR i - aL i
    let Qmax := max (Qvec 0) (max (Qvec 1) (Qvec 2))
    ({p : (Fin 3 → ℤ) × (Fin 3 → ℕ) |
        (∀ i, Squarefree (p.2 i) ∧ 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i) ∧
        (∀ i, Int.gcd (p.1 i) (p.2 i) = 1) ∧
        (∀ i, aL i ≤ (p.1 i : ℝ) / (p.2 i : ℝ) ∧ (p.1 i : ℝ) / (p.2 i : ℝ) ≤ aR i) ∧
        ((∑ i : Fin 3, (p.1 i : ℚ) / (p.2 i : ℚ)).den = 1)}.ncard : ℝ) ≤
      280 * (1 + Real.log Qmax / Real.log 2) ^ 4 *
        max (δ 0 * δ 1) (δ 1 * δ 2) * (Qvec 0 * Qvec 1 * Qvec 2) := by
  classical
  show ((tf3_Sset Qvec aL aR).ncard : ℝ) ≤
    280 * (1 + Real.log (max (Qvec 0) (max (Qvec 1) (Qvec 2))) /
      Real.log 2) ^ 4 *
      max ((aR 0 - aL 0) * (aR 1 - aL 1)) ((aR 1 - aL 1) * (aR 2 - aL 2)) *
      (Qvec 0 * Qvec 1 * Qvec 2)
  set Qmax : ℝ := max (Qvec 0) (max (Qvec 1) (Qvec 2)) with hQmaxdef
  set L : ℝ := Real.log Qmax / Real.log 2 with hLdef
  set M : ℕ := Nat.floor L + 1 with hMdef
  have hQmax1 : 1 ≤ Qmax := le_trans (hQ 0) (le_max_left _ _)
  have hδpos : ∀ i, 0 < aR i - aL i := by
    intro i
    have hQi : 0 < Qvec i := by have := hQ i; linarith
    have h1 : (0 : ℝ) < 1 / Qvec i := by positivity
    linarith [hδ i]
  -- finset version of the counted set
  set T : Finset ((Fin 3 → ℤ) × (Fin 3 → ℕ)) :=
    (Fintype.piFinset (fun i => Finset.Icc (-(Nat.floor (Qvec i) : ℤ))
      (Nat.floor (Qvec i) : ℤ))) ×ˢ
    (Fintype.piFinset (fun i => Finset.Icc 1 (Nat.floor (Qvec i)))) with hTdef
  set s : Finset ((Fin 3 → ℤ) × (Fin 3 → ℕ)) :=
    T.filter (fun p => p ∈ tf3_Sset Qvec aL aR) with hsdef
  have hsS : (s : Set ((Fin 3 → ℤ) × (Fin 3 → ℕ))) =
      tf3_Sset Qvec aL aR := by
    ext p
    simp only [hsdef, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨-, hp⟩
      exact hp
    · intro hp
      refine ⟨?_, hp⟩
      have key := tf3_key hp
      rw [hTdef]
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i => ?_, fun i => ⟨(key.hq i).2.1,
        Nat.le_floor (key.hq i).2.2⟩⟩
      have habs : |(p.1 i : ℝ)| ≤ Qvec i := by
        have ht : |(p.1 i : ℝ) / (p.2 i : ℝ)| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [haL i, haR i, (key.hbd i).1, (key.hbd i).2]
        have hqpos : (0 : ℝ) < p.2 i := by exact_mod_cast (key.hq i).2.1
        have heq : |(p.1 i : ℝ)| =
            |(p.1 i : ℝ) / (p.2 i : ℝ)| * (p.2 i : ℝ) := by
          rw [abs_div, abs_of_nonneg (le_of_lt hqpos)]
          field_simp
        rw [heq]
        calc |(p.1 i : ℝ) / (p.2 i : ℝ)| * (p.2 i : ℝ)
            ≤ 1 * Qvec i :=
              mul_le_mul ht (key.hq i).2.2 (le_of_lt hqpos) (by norm_num)
          _ = Qvec i := one_mul _
      have hf := Nat.lt_floor_add_one (Qvec i)
      have haQ := abs_le.mp habs
      constructor
      · by_contra h
        push Not at h
        have h2 : p.1 i + 1 ≤ -(Nat.floor (Qvec i) : ℤ) := by omega
        have h3 : (p.1 i : ℝ) + 1 ≤ -(Nat.floor (Qvec i) : ℝ) := by
          have h4 : ((p.1 i + 1 : ℤ) : ℝ) ≤
              ((-(Nat.floor (Qvec i) : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
          push_cast at h4
          linarith
        linarith
      · by_contra h
        push Not at h
        have h2 : (Nat.floor (Qvec i) : ℤ) + 1 ≤ p.1 i := by omega
        have h3 : (Nat.floor (Qvec i) : ℝ) + 1 ≤ (p.1 i : ℝ) := by
          have h4 : (((Nat.floor (Qvec i) : ℤ) + 1 : ℤ) : ℝ) ≤
              ((p.1 i : ℤ) : ℝ) := by exact_mod_cast h2
          push_cast at h4
          linarith
        linarith
  have hs_mem : ∀ p ∈ s, p ∈ tf3_Sset Qvec aL aR := by
    intro p hp
    rw [hsdef, Finset.mem_filter] at hp
    exact hp.2
  rw [← hsS, Set.ncard_coe_finset]
  -- partition by (n, class)
  set t : Finset (ℤ × (ℕ × ℕ × ℕ × ℕ)) :=
    Finset.Icc (-3) 3 ×ˢ (Finset.range M ×ˢ Finset.range M ×ˢ
      Finset.range M ×ˢ Finset.range M) with htdef
  have hexp : ∀ {g : ℕ}, 1 ≤ g → (g : ℝ) ≤ Qmax → Nat.log 2 g < M := by
    intro g hg hgQ
    have h1 : ((2 ^ Nat.log 2 g : ℕ) : ℝ) ≤ Qmax := by
      have h2 : 2 ^ Nat.log 2 g ≤ g :=
        Nat.pow_log_le_self 2 (by omega)
      have h3 : ((2 ^ Nat.log 2 g : ℕ) : ℝ) ≤ (g : ℝ) := by
        exact_mod_cast h2
      linarith
    have hlog : (Nat.log 2 g : ℝ) * Real.log 2 ≤ Real.log Qmax := by
      have h2 := Real.log_le_log (by positivity : (0 : ℝ) <
        ((2 ^ Nat.log 2 g : ℕ) : ℝ)) h1
      push_cast at h2
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith [h2]
    have hle : (Nat.log 2 g : ℝ) ≤ L := by
      rw [hLdef, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      linarith [hlog]
    have h4 : Nat.log 2 g ≤ Nat.floor L := Nat.le_floor hle
    omega
  have hmaps : Set.MapsTo (fun p => (tf3_n p, tf3_class p.2)) s t := by
    intro p hp
    have hp1 : p ∈ s := Finset.mem_coe.mp hp
    have key := tf3_key (hs_mem p hp1)
    have hnbound : tf3_n p ∈ Finset.Icc (-3) 3 := by
      have hsumR : ((tf3_n p : ℤ) : ℝ) =
          ∑ i : Fin 3, (p.1 i : ℝ) / (p.2 i : ℝ) := by
        have h := congrArg (fun y : ℚ => (y : ℝ)) key.hsumQ
        push_cast at h
        exact h.symm
      rw [Fin.sum_univ_three] at hsumR
      have hb : ∀ i, -1 ≤ (p.1 i : ℝ) / (p.2 i : ℝ) ∧
          (p.1 i : ℝ) / (p.2 i : ℝ) ≤ 1 := fun i =>
        ⟨by linarith [haL i, (key.hbd i).1],
         by linarith [haR i, (key.hbd i).2]⟩
      rw [Finset.mem_Icc]
      constructor
      · have h : ((-3 : ℤ) : ℝ) ≤ ((tf3_n p : ℤ) : ℝ) := by
          rw [hsumR]
          push_cast
          linarith [(hb 0).1, (hb 1).1, (hb 2).1]
        exact_mod_cast h
      · have h : ((tf3_n p : ℤ) : ℝ) ≤ ((3 : ℤ) : ℝ) := by
          rw [hsumR]
          push_cast
          linarith [(hb 0).2, (hb 1).2, (hb 2).2]
        exact_mod_cast h
    have hdvd_le : ∀ {d : ℕ} {i : Fin 3}, d ∣ p.2 i →
        (p.2 i : ℝ) ≤ Qmax → (d : ℝ) ≤ Qmax := by
      intro d i hd hi
      have h1 : d ≤ p.2 i := Nat.le_of_dvd (key.hq i).2.1 hd
      have h2 : (d : ℝ) ≤ (p.2 i : ℝ) := by exact_mod_cast h1
      linarith
    have hQ0le : Qvec 0 ≤ Qmax := le_max_left _ _
    have hQ1le : Qvec 1 ≤ Qmax :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hg_le : (tf3_g p.2 : ℝ) ≤ Qmax :=
      hdvd_le ⟨tf3_g01 p.2 * tf3_g02 p.2, by rw [key.hq0]; ring⟩
        (le_trans (key.hq 0).2.2 hQ0le)
    have hg01_le : (tf3_g01 p.2 : ℝ) ≤ Qmax :=
      hdvd_le ⟨tf3_g p.2 * tf3_g02 p.2, by rw [key.hq0]; ring⟩
        (le_trans (key.hq 0).2.2 hQ0le)
    have hg02_le : (tf3_g02 p.2 : ℝ) ≤ Qmax :=
      hdvd_le ⟨tf3_g p.2 * tf3_g01 p.2, by rw [key.hq0]; ring⟩
        (le_trans (key.hq 0).2.2 hQ0le)
    have hg12_le : (tf3_g12 p.2 : ℝ) ≤ Qmax :=
      hdvd_le ⟨tf3_g p.2 * tf3_g01 p.2, by rw [key.hq1]; ring⟩
        (le_trans (key.hq 1).2.2 hQ1le)
    rw [Finset.mem_coe, htdef]
    unfold tf3_class
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨hnbound, hexp (tf3_g_pos p.2) hg_le,
      hexp (tf3_g01_pos p.2) hg01_le, hexp (tf3_g02_pos p.2) hg02_le,
      hexp (tf3_g12_pos p.2) hg12_le⟩
  have hpart : s.card = ∑ y ∈ t,
      (s.filter (fun p => (tf3_n p, tf3_class p.2) = y)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ y ∈ t,
      ((s.filter (fun p => (tf3_n p, tf3_class p.2) = y)).card : ℝ) ≤
        40 * max ((aR 0 - aL 0) * (aR 1 - aL 1))
          ((aR 1 - aL 1) * (aR 2 - aL 2)) * (Qvec 0 * Qvec 1 * Qvec 2) := by
    intro y _
    obtain ⟨n, e, e01, e02, e12⟩ := y
    have hQprod : (0 : ℝ) ≤ Qvec 0 * Qvec 1 * Qvec 2 := by
      have h0 := hQ 0; have h1 := hQ 1; have h2 := hQ 2
      positivity
    by_cases hcase : 2 ^ e01 ≤ 2 ^ e12
    · refine le_trans (tf3_fiber_le Qvec aL aR hQ haL haR hδ s hs_mem
        n e e01 e02 e12 hcase) ?_
      apply mul_le_mul_of_nonneg_right _ hQprod
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · have hcase' : 2 ^ e12 ≤ 2 ^ e01 := by omega
      refine le_trans (tf3_fiber_ge Qvec aL aR hQ haL haR hδ s hs_mem
        n e e01 e02 e12 hcase') ?_
      apply mul_le_mul_of_nonneg_right _ hQprod
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have htcard : t.card = 7 * M ^ 4 := by
    rw [htdef]
    simp only [Finset.card_product, Int.card_Icc, Finset.card_range]
    norm_num
    ring
  have hMle : (M : ℝ) ≤ 1 + L := by
    have hLnn : 0 ≤ L := by
      rw [hLdef]
      apply div_nonneg (Real.log_nonneg hQmax1)
      exact le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    have h1 : (Nat.floor L : ℝ) ≤ L := Nat.floor_le hLnn
    rw [hMdef]
    push_cast
    linarith
  have hsum : (s.card : ℝ) ≤ (t.card : ℝ) *
      (40 * max ((aR 0 - aL 0) * (aR 1 - aL 1))
        ((aR 1 - aL 1) * (aR 2 - aL 2)) * (Qvec 0 * Qvec 1 * Qvec 2)) := by
    have h1 : (s.card : ℝ) = ∑ y ∈ t,
        ((s.filter (fun p => (tf3_n p, tf3_class p.2) = y)).card : ℝ) := by
      rw [hpart]
      push_cast
      rfl
    rw [h1]
    calc ∑ y ∈ t, ((s.filter (fun p => (tf3_n p, tf3_class p.2) = y)).card : ℝ)
        ≤ ∑ _y ∈ t, (40 * max ((aR 0 - aL 0) * (aR 1 - aL 1))
            ((aR 1 - aL 1) * (aR 2 - aL 2)) *
            (Qvec 0 * Qvec 1 * Qvec 2)) :=
          Finset.sum_le_sum hfiber
      _ = (t.card : ℝ) * (40 * max ((aR 0 - aL 0) * (aR 1 - aL 1))
            ((aR 1 - aL 1) * (aR 2 - aL 2)) *
            (Qvec 0 * Qvec 1 * Qvec 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc (s.card : ℝ)
      ≤ (t.card : ℝ) * (40 * max ((aR 0 - aL 0) * (aR 1 - aL 1))
          ((aR 1 - aL 1) * (aR 2 - aL 2)) * (Qvec 0 * Qvec 1 * Qvec 2)) :=
        hsum
    _ = 280 * (M : ℝ) ^ 4 * max ((aR 0 - aL 0) * (aR 1 - aL 1))
          ((aR 1 - aL 1) * (aR 2 - aL 2)) * (Qvec 0 * Qvec 1 * Qvec 2) := by
        rw [htcard]
        push_cast
        ring
    _ ≤ 280 * (1 + L) ^ 4 * max ((aR 0 - aL 0) * (aR 1 - aL 1))
          ((aR 1 - aL 1) * (aR 2 - aL 2)) * (Qvec 0 * Qvec 1 * Qvec 2) := by
        have hpow : (M : ℝ) ^ 4 ≤ (1 + L) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hMle 4
        have hmaxnn : 0 ≤ max ((aR 0 - aL 0) * (aR 1 - aL 1))
            ((aR 1 - aL 1) * (aR 2 - aL 2)) :=
          le_trans (mul_nonneg (le_of_lt (hδpos 0)) (le_of_lt (hδpos 1)))
            (le_max_left _ _)
        have hQprod : (0 : ℝ) ≤ Qvec 0 * Qvec 1 * Qvec 2 := by
          have h0 := hQ 0; have h1 := hQ 1; have h2 := hQ 2
          positivity
        have hnonneg : (0 : ℝ) ≤ 280 * max ((aR 0 - aL 0) * (aR 1 - aL 1))
            ((aR 1 - aL 1) * (aR 2 - aL 2)) * (Qvec 0 * Qvec 1 * Qvec 2) :=
          mul_nonneg (mul_nonneg (by norm_num) hmaxnn) hQprod
        calc 280 * (M : ℝ) ^ 4 * max ((aR 0 - aL 0) * (aR 1 - aL 1))
              ((aR 1 - aL 1) * (aR 2 - aL 2)) * (Qvec 0 * Qvec 1 * Qvec 2)
            = (M : ℝ) ^ 4 * (280 * max ((aR 0 - aL 0) * (aR 1 - aL 1))
                ((aR 1 - aL 1) * (aR 2 - aL 2)) *
                (Qvec 0 * Qvec 1 * Qvec 2)) := by ring
          _ ≤ (1 + L) ^ 4 * (280 * max ((aR 0 - aL 0) * (aR 1 - aL 1))
                ((aR 1 - aL 1) * (aR 2 - aL 2)) *
                (Qvec 0 * Qvec 1 * Qvec 2)) :=
              mul_le_mul_of_nonneg_right hpow hnonneg
          _ = 280 * (1 + L) ^ 4 * max ((aR 0 - aL 0) * (aR 1 - aL 1))
                ((aR 1 - aL 1) * (aR 2 - aL 2)) *
                (Qvec 0 * Qvec 1 * Qvec 2) := by ring

/-! ## `lem_U3flat` -/

/-! ## Log helpers and a min–max inequality -/

private lemma tfU_log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma tfU_natLog_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (Nat.log 2 n)) hpow
  rw [Real.log_pow] at hlog
  rw [le_div_iff₀ tfU_log_two_pos]
  linarith

/-- The constant factor converting `1 + log Y` and `1 + log₂ (2Y)` to `log (2Y)`. -/
private noncomputable def tfU_K : ℝ := 1 + 1 / Real.log 2

private lemma tfU_K_pos : 0 < tfU_K := by
  unfold tfU_K
  have := tfU_log_two_pos
  positivity

private lemma tfU_log_two_mul_ge {Y : ℝ} (hY : 2 ≤ Y) :
    2 * Real.log 2 ≤ Real.log (2 * Y) := by
  have h : Real.log 4 ≤ Real.log (2 * Y) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    norm_num
  linarith

private lemma tfU_log_two_mul_pos {Y : ℝ} (hY : 2 ≤ Y) : 0 < Real.log (2 * Y) := by
  have h1 := tfU_log_two_mul_ge hY
  have h2 := tfU_log_two_pos
  linarith

private lemma tfU_one_le_log_two_mul {Y : ℝ} (hY : 2 ≤ Y) :
    1 ≤ Real.log (2 * Y) := by
  have h1 := tfU_log_two_mul_ge hY
  have h2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

private lemma tfU_K_mul_eq (t : ℝ) :
    tfU_K * t = t + t / Real.log 2 := by
  unfold tfU_K
  field_simp

private lemma tfU_one_add_log_le {Y : ℝ} (hY : 2 ≤ Y) :
    1 + Real.log Y ≤ tfU_K * Real.log (2 * Y) := by
  rw [tfU_K_mul_eq]
  have hlogY : Real.log Y ≤ Real.log (2 * Y) :=
    Real.log_le_log (by linarith) (by linarith)
  have hts : (2 : ℝ) ≤ Real.log (2 * Y) / Real.log 2 := by
    rw [le_div_iff₀ tfU_log_two_pos]
    have := tfU_log_two_mul_ge hY
    linarith
  linarith

private lemma tfU_P_le {Y : ℝ} (hY : 2 ≤ Y) :
    1 + Real.log (2 * Y) / Real.log 2 ≤ tfU_K * Real.log (2 * Y) := by
  rw [tfU_K_mul_eq]
  have h1 := tfU_one_le_log_two_mul hY
  linarith

private lemma tfU_P_nonneg {Y : ℝ} (hY : 2 ≤ Y) :
    0 ≤ 1 + Real.log (2 * Y) / Real.log 2 := by
  have h1 := tfU_log_two_mul_pos hY
  have h2 := tfU_log_two_pos
  positivity

/-- `min (8h/A) (8h/B) * max A B ≤ 8h`. -/
private lemma tfU_min_mul_max {A B h : ℝ} (hA : 0 < A) (hB : 0 < B) (hh : 0 ≤ h) :
    min (8 * h / A) (8 * h / B) * max A B ≤ 8 * h := by
  rcases le_total A B with hAB | hAB
  · have hdiv : 8 * h / B ≤ 8 * h / A := by
      apply div_le_div_of_nonneg_left (by positivity) hA hAB
    rw [min_eq_right hdiv, max_eq_right hAB]
    rw [div_mul_cancel₀ _ hB.ne']
  · have hdiv : 8 * h / A ≤ 8 * h / B := by
      apply div_le_div_of_nonneg_left (by positivity) hB hAB
    rw [min_eq_left hdiv, max_eq_left hAB]
    rw [div_mul_cancel₀ _ hA.ne']

/-! ## Signed representatives -/

/-- Signed representative of `a / q` in `(-1/2, 1/2]`. -/
private def tfU_b (q a : ℕ) : ℤ :=
  if 2 * a ≤ q then (a : ℤ) else (a : ℤ) - q

private lemma tfU_a_lt {q a : ℕ} (hq : 2 ≤ q) (haq : a ≤ q)
    (hcop : Nat.Coprime a q) : a < q := by
  rcases eq_or_lt_of_le haq with h | h
  · subst h
    unfold Nat.Coprime at hcop
    rw [Nat.gcd_self] at hcop
    omega
  · exact h

private lemma tfU_b_natAbs {q a : ℕ} (haq : a ≤ q) :
    (tfU_b q a).natAbs = min a (q - a) := by
  unfold tfU_b
  split_ifs with h
  · simp [min_eq_left (by omega : a ≤ q - a)]
  · have hneg : (a : ℤ) - q = -((q - a : ℕ) : ℤ) := by
      rw [Nat.cast_sub haq]
      ring
    rw [hneg]
    simp [min_eq_right (by omega : q - a ≤ a)]

private lemma tfU_b_natAbs_pos {q a : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a) (haq : a ≤ q)
    (hcop : Nat.Coprime a q) : 1 ≤ (tfU_b q a).natAbs := by
  have hlt := tfU_a_lt hq haq hcop
  rw [tfU_b_natAbs haq]
  omega

private lemma tfU_two_natAbs_le {q a : ℕ} (haq : a ≤ q) :
    2 * (tfU_b q a).natAbs ≤ q := by
  rw [tfU_b_natAbs haq]
  omega

private lemma tfU_b_gcd {q a : ℕ} (haq : a ≤ q) (hcop : Nat.Coprime a q) :
    Int.gcd (tfU_b q a) q = 1 := by
  rw [Int.gcd_def, tfU_b_natAbs haq]
  simp only [Int.natAbs_natCast]
  rcases le_total a (q - a) with h | h
  · rw [min_eq_left h]
    exact hcop
  · rw [min_eq_right h, Nat.gcd_self_sub_left haq]
    exact hcop

private lemma tfU_b_norm {q a : ℕ} (hq : 2 ≤ q) (haq : a ≤ q)
    (hcop : Nat.Coprime a q) :
    normCircle (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      ((tfU_b q a).natAbs : ℝ) / q := by
  haveI : NeZero q := ⟨by omega⟩
  have hlt := tfU_a_lt hq haq hcop
  have hcirc : (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      zmodToCircle q ((a : ℕ) : ZMod q) := by
    unfold zmodToCircle
    rw [ZMod.val_natCast_of_lt hlt]
  rw [hcirc, normCircle_eq_norm, norm_zmodToCircle]
  unfold dhalf
  rw [ZMod.val_natCast_of_lt hlt, ← tfU_b_natAbs haq]

private lemma tfU_F_le {h q a : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a) (haq : a ≤ q)
    (hcop : Nat.Coprime a q) :
    F_weight h (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) ≤
      (q : ℝ) / (tfU_b q a).natAbs := by
  have hnorm := tfU_b_norm hq haq hcop
  have hpos := tfU_b_natAbs_pos hq ha1 haq hcop
  have hnz : normCircle (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    rw [hnorm]
    positivity
  calc F_weight h (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))
      ≤ 1 / normCircle (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) := F_le_inv hnz
    _ = (q : ℝ) / (tfU_b q a).natAbs := by rw [hnorm, one_div_div]

private lemma tfU_b_recovery {q a : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a) (haq : a ≤ q)
    (hcop : Nat.Coprime a q) :
    a = if 0 < tfU_b q a then (tfU_b q a).toNat else (tfU_b q a + q).toNat := by
  have hlt := tfU_a_lt hq haq hcop
  unfold tfU_b
  by_cases h : 2 * a ≤ q
  · rw [ite_eq_left h, ite_eq_left (show (0 : ℤ) < a by omega)]
    simp
  · rw [ite_eq_right h]
    have hneg : ¬ (0 : ℤ) < (a : ℤ) - q := by
      have : (a : ℤ) < q := by exact_mod_cast hlt
      omega
    rw [ite_eq_right hneg]
    have heq : (a : ℤ) - q + q = a := by ring
    rw [heq]
    simp

/-- The signed fractions still sum to an integer. -/
private lemma tfU_den_b {qvec avec : Fin 3 → ℕ}
    (hq : ∀ i, 2 ≤ qvec i) (_haq : ∀ i, avec i ≤ qvec i)
    (hden : (∑ i : Fin 3, (avec i : ℚ) / (qvec i : ℚ)).den = 1) :
    (∑ i : Fin 3, (tfU_b (qvec i) (avec i) : ℚ) / (qvec i : ℚ)).den = 1 := by
  have hterm : ∀ i : Fin 3, (tfU_b (qvec i) (avec i) : ℚ) / (qvec i : ℚ) =
      (avec i : ℚ) / (qvec i : ℚ) -
        ((if 2 * avec i ≤ qvec i then 0 else 1 : ℕ) : ℚ) := by
    intro i
    have hqpos : (qvec i : ℚ) ≠ 0 := by
      have := hq i
      positivity
    unfold tfU_b
    split_ifs with h
    · simp
    · push_cast
      field_simp
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (∑ i : Fin 3, (avec i : ℚ) / (qvec i : ℚ)) = n := by
    refine ⟨(∑ i : Fin 3, (avec i : ℚ) / (qvec i : ℚ)).num, ?_⟩
    have h := Rat.num_div_den (∑ i : Fin 3, (avec i : ℚ) / (qvec i : ℚ))
    rw [hden] at h
    simpa using h.symm
  rw [hn, ← Nat.cast_sum]
  have : ((n : ℚ) - ((∑ i : Fin 3, if 2 * avec i ≤ qvec i then 0 else 1 : ℕ) : ℚ)) =
      ((n - (∑ i : Fin 3, if 2 * avec i ≤ qvec i then 0 else 1 : ℕ) : ℤ) : ℚ) := by
    push_cast
    ring
  rw [this, Rat.den_intCast]

/-! ## Dyadic blocks -/

/-- Dyadic scale `2^(e i + 1)`. -/
private def tfU_pow (e : Fin 3 → ℕ) (i : Fin 3) : ℕ := 2 ^ (e i + 1)

private lemma tfU_pow_pos (e : Fin 3 → ℕ) (i : Fin 3) : 0 < tfU_pow e i := by
  unfold tfU_pow
  positivity

/-- The explicit finset version of the `lem_three` set for a block
`blk = (e, f)`, with the interval condition written in naturals:
`|b i| / q i ≤ min (1/2) (2 M i / Q i)` iff `2|b i| ≤ q i` and
`|b i| * Q i ≤ 2 M i * q i`, where `Q i = tfU_pow e i` and `M i = tfU_pow f i`. -/
private def tfU_A (blk : (Fin 3 → ℕ) × (Fin 3 → ℕ)) :
    Finset ((Fin 3 → ℤ) × (Fin 3 → ℕ)) :=
  ((Fintype.piFinset fun i => Finset.Icc (-(tfU_pow blk.1 i : ℤ)) (tfU_pow blk.1 i)) ×ˢ
    (Fintype.piFinset fun i => Finset.Icc 1 (tfU_pow blk.1 i))).filter
    (fun p =>
      (∀ i, Squarefree (p.2 i) ∧ 1 ≤ p.2 i ∧ p.2 i ≤ tfU_pow blk.1 i) ∧
      (∀ i, Int.gcd (p.1 i) (p.2 i) = 1) ∧
      (∀ i, 2 * (p.1 i).natAbs ≤ p.2 i ∧
        (p.1 i).natAbs * tfU_pow blk.1 i ≤ 2 * tfU_pow blk.2 i * p.2 i) ∧
      (∑ i : Fin 3, (p.1 i : ℚ) / (p.2 i : ℚ)).den = 1)

/-- Constant weight bound on a block. -/
private noncomputable def tfU_W (h : ℕ) (Y : ℝ) (blk : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : ℝ :=
  (1 + Real.log Y) ^ 6 *
    min (8 * h / ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2))
      (8 * h / ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0))

private lemma tfU_W_nonneg {h : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (blk : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : 0 ≤ tfU_W h Y blk := by
  unfold tfU_W
  have hlog : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have h1 : (0 : ℝ) ≤ 8 * h / ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2) := by
    positivity
  have h2 : (0 : ℝ) ≤ 8 * h / ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0) := by
    positivity
  positivity

/-- Ratio bound, natural form to real form. -/
private lemma tfU_ratio_le {b : ℤ} {q Q M : ℕ} (hq : 0 < q) (hQ : 0 < Q)
    (h1 : 2 * b.natAbs ≤ q) (h2 : b.natAbs * Q ≤ 2 * M * q) :
    |(b : ℝ) / q| ≤ min (1 / 2 : ℝ) (2 * (M : ℝ) / Q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1R : (2 : ℝ) * b.natAbs ≤ q := by exact_mod_cast h1
  have h2R : (b.natAbs : ℝ) * Q ≤ 2 * M * q := by
    have := h2
    exact_mod_cast this
  rw [abs_div, ← Int.cast_abs, Int.abs_eq_natAbs]
  simp only [Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q)]
  apply le_min
  · rw [div_le_iff₀ hqR]
    linarith
  · rw [div_le_div_iff₀ hqR hQR]
    push_cast
    linarith

/-- Ratio bound, real form to natural form. -/
private lemma tfU_ratio_le_nat {b : ℤ} {q Q M : ℕ} (hq : 0 < q) (hQ : 0 < Q)
    (h : |(b : ℝ) / q| ≤ min (1 / 2 : ℝ) (2 * (M : ℝ) / Q)) :
    2 * b.natAbs ≤ q ∧ b.natAbs * Q ≤ 2 * M * q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hhalf : |(b : ℝ) / q| ≤ 1 / 2 := h.trans (min_le_left _ _)
  have hMQ : |(b : ℝ) / q| ≤ 2 * (M : ℝ) / Q := h.trans (min_le_right _ _)
  rw [abs_div, ← Int.cast_abs, Int.abs_eq_natAbs] at hhalf hMQ
  simp only [Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q)] at hhalf hMQ
  constructor
  · have : (b.natAbs : ℝ) ≤ (1 / 2) * q := by
      rwa [div_le_iff₀ hqR] at hhalf
    have : (2 : ℝ) * b.natAbs ≤ q := by linarith
    exact_mod_cast this
  · rw [div_le_div_iff₀ hqR hQR] at hMQ
    have : (b.natAbs : ℝ) * Q ≤ 2 * M * q := by
      linarith
    exact_mod_cast this

/-- `tfU_A blk` as a set is exactly the `lem_three` set for the block intervals. -/
private lemma tfU_A_eq_set (blk : (Fin 3 → ℕ) × (Fin 3 → ℕ)) :
    (tfU_A blk : Set ((Fin 3 → ℤ) × (Fin 3 → ℕ))) =
      {p : (Fin 3 → ℤ) × (Fin 3 → ℕ) |
        (∀ i, Squarefree (p.2 i) ∧ 1 ≤ p.2 i ∧
          (p.2 i : ℝ) ≤ (tfU_pow blk.1 i : ℝ)) ∧
        (∀ i, Int.gcd (p.1 i) (p.2 i) = 1) ∧
        (∀ i, -min (1 / 2) (2 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i) ≤
            (p.1 i : ℝ) / (p.2 i : ℝ) ∧
          (p.1 i : ℝ) / (p.2 i : ℝ) ≤
            min (1 / 2) (2 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i)) ∧
        ((∑ i : Fin 3, (p.1 i : ℚ) / (p.2 i : ℚ)).den = 1)} := by
  ext p
  simp only [tfU_A, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hb, hqmem⟩, hsf, hgcd, hratio, hden⟩
    refine ⟨fun i => ⟨(hsf i).1, (hsf i).2.1, by exact_mod_cast (hsf i).2.2⟩, hgcd,
      fun i => ?_, hden⟩
    have hle := tfU_ratio_le (q := p.2 i) (Q := tfU_pow blk.1 i) (M := tfU_pow blk.2 i)
      (hsf i).2.1 (tfU_pow_pos _ i) (hratio i).1 (hratio i).2
    exact abs_le.mp hle
  · rintro ⟨hsf, hgcd, hbound, hden⟩
    have hqle : ∀ i, p.2 i ≤ tfU_pow blk.1 i := fun i => by
      exact_mod_cast (hsf i).2.2
    have hratio : ∀ i, 2 * (p.1 i).natAbs ≤ p.2 i ∧
        (p.1 i).natAbs * tfU_pow blk.1 i ≤ 2 * tfU_pow blk.2 i * p.2 i := by
      intro i
      apply tfU_ratio_le_nat (hsf i).2.1 (tfU_pow_pos _ i)
      exact abs_le.mpr (hbound i)
    refine ⟨⟨fun i => ?_, fun i => ⟨(hsf i).2.1, hqle i⟩⟩,
      fun i => ⟨(hsf i).1, (hsf i).2.1, hqle i⟩, hgcd, hratio, hden⟩
    have hQ : (0 : ℤ) ≤ tfU_pow blk.1 i := by positivity
    have hle : (p.1 i).natAbs ≤ tfU_pow blk.1 i := by
      have h1 := (hratio i).1
      have h2 := hqle i
      omega
    constructor <;> [skip; skip]
    · have : |(p.1 i : ℤ)| ≤ tfU_pow blk.1 i := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hle
      linarith [neg_abs_le (p.1 i)]
    · have : |(p.1 i : ℤ)| ≤ tfU_pow blk.1 i := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hle
      linarith [le_abs_self (p.1 i)]


/-! ## Per-block count via `lem_three` -/

private lemma tfU_pow_two_le (e : Fin 3 → ℕ) (i : Fin 3) : 2 ≤ tfU_pow e i := by
  unfold tfU_pow
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (e i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma tfU_block_bound {h : ℕ} {Y : ℝ} (hh : 2 ≤ h) (hY : 2 ≤ Y)
    (blk : (Fin 3 → ℕ) × (Fin 3 → ℕ))
    (hQle : ∀ i, (tfU_pow blk.1 i : ℝ) ≤ 2 * Y) :
    tfU_W h Y blk * (tfU_A blk).card ≤
      35840 * h * (1 + Real.log Y) ^ 6 * (1 + Real.log (2 * Y) / Real.log 2) ^ 4 := by
  have hQpos : ∀ i, (0 : ℝ) < tfU_pow blk.1 i := fun i => by
    exact_mod_cast tfU_pow_pos blk.1 i
  have hMpos : ∀ i, (0 : ℝ) < tfU_pow blk.2 i := fun i => by
    exact_mod_cast tfU_pow_pos blk.2 i
  have hQ1 : ∀ i, (1 : ℝ) ≤ tfU_pow blk.1 i := fun i => by
    have := tfU_pow_two_le blk.1 i
    exact_mod_cast (by omega : 1 ≤ tfU_pow blk.1 i)
  have hM1 : ∀ i, (1 : ℝ) ≤ tfU_pow blk.2 i := fun i => by
    have := tfU_pow_two_le blk.2 i
    exact_mod_cast (by omega : 1 ≤ tfU_pow blk.2 i)
  -- δ i in closed form
  have hδeq : ∀ i, min (1 / 2 : ℝ) (2 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i) -
        -min (1 / 2 : ℝ) (2 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i) =
      min 1 (4 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i) := by
    intro i
    rcases le_total (1 / 2 : ℝ) (2 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i) with hle | hle
    · rw [min_eq_left hle]
      have hle2 : (1 : ℝ) ≤ 4 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i := by
        rw [le_div_iff₀ (hQpos i)]
        have h := (le_div_iff₀ (hQpos i)).mp hle
        linarith
      rw [min_eq_left hle2]
      norm_num
    · rw [min_eq_right hle]
      have hle2 : 4 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i ≤ 1 := by
        rw [div_le_iff₀ (hQpos i)]
        have h := (div_le_iff₀ (hQpos i)).mp hle
        linarith
      rw [min_eq_right hle2]
      ring
  have hthree := lem_three (fun i => (tfU_pow blk.1 i : ℝ))
    (fun i => -min (1 / 2 : ℝ) (2 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i))
    (fun i => min (1 / 2 : ℝ) (2 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i))
    hQ1
    (fun i => by
      have h := min_le_left (1 / 2 : ℝ) (2 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i)
      linarith)
    (fun i => by
      have h := min_le_left (1 / 2 : ℝ) (2 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i)
      linarith)
    (fun i => by
      rw [hδeq i]
      apply le_min
      · rw [div_le_one (hQpos i)]
        exact hQ1 i
      · gcongr
        have := hM1 i
        linarith)
  dsimp only [] at hthree
  rw [hδeq 0, hδeq 1, hδeq 2] at hthree
  have hcard : ((tfU_A blk).card : ℝ) ≤
      280 * (1 + Real.log (max (tfU_pow blk.1 0 : ℝ)
          (max (tfU_pow blk.1 1 : ℝ) (tfU_pow blk.1 2 : ℝ))) / Real.log 2) ^ 4 *
        max (min 1 (4 * (tfU_pow blk.2 0 : ℝ) / tfU_pow blk.1 0) *
            min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1))
          (min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1) *
            min 1 (4 * (tfU_pow blk.2 2 : ℝ) / tfU_pow blk.1 2)) *
        ((tfU_pow blk.1 0 : ℝ) * tfU_pow blk.1 1 * tfU_pow blk.1 2) := by
    have hncard : ((tfU_A blk : Set ((Fin 3 → ℤ) × (Fin 3 → ℕ))).ncard : ℝ) =
        (tfU_A blk).card := by simp
    rw [tfU_A_eq_set blk] at hncard
    rw [← hncard]
    exact hthree
  -- δ bounds
  have hδnn : ∀ i, 0 ≤ min 1 (4 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i) := fun i =>
    le_min (by norm_num) (by positivity)
  have hδQ : ∀ i, min 1 (4 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i) *
      (tfU_pow blk.1 i : ℝ) ≤ 4 * tfU_pow blk.2 i := by
    intro i
    have hle : min 1 (4 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i) ≤
        4 * (tfU_pow blk.2 i : ℝ) / tfU_pow blk.1 i := min_le_right _ _
    have h := mul_le_mul_of_nonneg_right hle (hQpos i).le
    rwa [div_mul_cancel₀ _ (hQpos i).ne'] at h
  have ht1 : (min 1 (4 * (tfU_pow blk.2 0 : ℝ) / tfU_pow blk.1 0) *
        min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1)) *
        ((tfU_pow blk.1 0 : ℝ) * tfU_pow blk.1 1 * tfU_pow blk.1 2) ≤
      16 * ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2) := by
    calc (min 1 (4 * (tfU_pow blk.2 0 : ℝ) / tfU_pow blk.1 0) *
            min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1)) *
            ((tfU_pow blk.1 0 : ℝ) * tfU_pow blk.1 1 * tfU_pow blk.1 2)
        = (min 1 (4 * (tfU_pow blk.2 0 : ℝ) / tfU_pow blk.1 0) * tfU_pow blk.1 0) *
            (min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1) * tfU_pow blk.1 1) *
            tfU_pow blk.1 2 := by ring
      _ ≤ (4 * (tfU_pow blk.2 0 : ℝ)) * (4 * tfU_pow blk.2 1) * tfU_pow blk.1 2 := by
          apply mul_le_mul _ le_rfl (hQpos 2).le
          · positivity
          · exact mul_le_mul (hδQ 0) (hδQ 1) (by positivity) (by positivity)
      _ = 16 * ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2) := by ring
  have ht2 : (min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1) *
        min 1 (4 * (tfU_pow blk.2 2 : ℝ) / tfU_pow blk.1 2)) *
        ((tfU_pow blk.1 0 : ℝ) * tfU_pow blk.1 1 * tfU_pow blk.1 2) ≤
      16 * ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0) := by
    calc (min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1) *
            min 1 (4 * (tfU_pow blk.2 2 : ℝ) / tfU_pow blk.1 2)) *
            ((tfU_pow blk.1 0 : ℝ) * tfU_pow blk.1 1 * tfU_pow blk.1 2)
        = (min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1) * tfU_pow blk.1 1) *
            (min 1 (4 * (tfU_pow blk.2 2 : ℝ) / tfU_pow blk.1 2) * tfU_pow blk.1 2) *
            tfU_pow blk.1 0 := by ring
      _ ≤ (4 * (tfU_pow blk.2 1 : ℝ)) * (4 * tfU_pow blk.2 2) * tfU_pow blk.1 0 := by
          apply mul_le_mul _ le_rfl (hQpos 0).le
          · positivity
          · exact mul_le_mul (hδQ 1) (hδQ 2) (by positivity) (by positivity)
      _ = 16 * ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0) := by ring
  have hmaxδ : max (min 1 (4 * (tfU_pow blk.2 0 : ℝ) / tfU_pow blk.1 0) *
          min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1))
        (min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1) *
          min 1 (4 * (tfU_pow blk.2 2 : ℝ) / tfU_pow blk.1 2)) *
        ((tfU_pow blk.1 0 : ℝ) * tfU_pow blk.1 1 * tfU_pow blk.1 2) ≤
      16 * max ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2)
        ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0) := by
    rw [max_mul_of_nonneg _ _ (by positivity)]
    apply max_le
    · exact ht1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    · exact ht2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  -- log Qmax bound
  have hQmax_le : max (tfU_pow blk.1 0 : ℝ)
      (max (tfU_pow blk.1 1 : ℝ) (tfU_pow blk.1 2 : ℝ)) ≤ 2 * Y :=
    max_le (hQle 0) (max_le (hQle 1) (hQle 2))
  have hQmax_pos : (0 : ℝ) < max (tfU_pow blk.1 0 : ℝ)
      (max (tfU_pow blk.1 1 : ℝ) (tfU_pow blk.1 2 : ℝ)) :=
    lt_of_lt_of_le (hQpos 0) (le_max_left _ _)
  have hlogmax : 1 + Real.log (max (tfU_pow blk.1 0 : ℝ)
        (max (tfU_pow blk.1 1 : ℝ) (tfU_pow blk.1 2 : ℝ))) / Real.log 2 ≤
      1 + Real.log (2 * Y) / Real.log 2 := by
    have h := Real.log_le_log hQmax_pos hQmax_le
    have h2 := tfU_log_two_pos
    gcongr
  have hlogmax_nn : 0 ≤ 1 + Real.log (max (tfU_pow blk.1 0 : ℝ)
      (max (tfU_pow blk.1 1 : ℝ) (tfU_pow blk.1 2 : ℝ))) / Real.log 2 := by
    have hge : (2 : ℝ) ≤ max (tfU_pow blk.1 0 : ℝ)
        (max (tfU_pow blk.1 1 : ℝ) (tfU_pow blk.1 2 : ℝ)) := by
      apply le_trans _ (le_max_left _ _)
      exact_mod_cast tfU_pow_two_le blk.1 0
    have hlog : Real.log 2 ≤ Real.log (max (tfU_pow blk.1 0 : ℝ)
        (max (tfU_pow blk.1 1 : ℝ) (tfU_pow blk.1 2 : ℝ))) :=
      Real.log_le_log (by norm_num) hge
    have h2 := tfU_log_two_pos
    have hdiv : (1 : ℝ) ≤ Real.log (max (tfU_pow blk.1 0 : ℝ)
        (max (tfU_pow blk.1 1 : ℝ) (tfU_pow blk.1 2 : ℝ))) / Real.log 2 := by
      rw [le_div_iff₀ h2]
      linarith
    linarith
  have hpow4 : (1 + Real.log (max (tfU_pow blk.1 0 : ℝ)
        (max (tfU_pow blk.1 1 : ℝ) (tfU_pow blk.1 2 : ℝ))) / Real.log 2) ^ 4 ≤
      (1 + Real.log (2 * Y) / Real.log 2) ^ 4 :=
    pow_le_pow_left₀ hlogmax_nn hlogmax 4
  have hcard2 : ((tfU_A blk).card : ℝ) ≤
      280 * (1 + Real.log (2 * Y) / Real.log 2) ^ 4 *
        (16 * max ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2)
          ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0)) := by
    calc ((tfU_A blk).card : ℝ)
        ≤ (280 * (1 + Real.log (max (tfU_pow blk.1 0 : ℝ)
              (max (tfU_pow blk.1 1 : ℝ) (tfU_pow blk.1 2 : ℝ))) / Real.log 2) ^ 4) *
            (max (min 1 (4 * (tfU_pow blk.2 0 : ℝ) / tfU_pow blk.1 0) *
                min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1))
              (min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1) *
                min 1 (4 * (tfU_pow blk.2 2 : ℝ) / tfU_pow blk.1 2)) *
            ((tfU_pow blk.1 0 : ℝ) * tfU_pow blk.1 1 * tfU_pow blk.1 2)) := by
          have h := hcard
          calc ((tfU_A blk).card : ℝ) ≤ _ := h
            _ = _ := by ring
      _ ≤ (280 * (1 + Real.log (2 * Y) / Real.log 2) ^ 4) *
            (16 * max ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2)
              ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0)) := by
          have hδprod : 0 ≤ max (min 1 (4 * (tfU_pow blk.2 0 : ℝ) / tfU_pow blk.1 0) *
                min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1))
              (min 1 (4 * (tfU_pow blk.2 1 : ℝ) / tfU_pow blk.1 1) *
                min 1 (4 * (tfU_pow blk.2 2 : ℝ) / tfU_pow blk.1 2)) :=
            le_max_of_le_left (mul_nonneg (hδnn 0) (hδnn 1))
          have hP := tfU_P_nonneg hY
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow4 (by norm_num)) hmaxδ
            (mul_nonneg hδprod (by positivity)) (by positivity)
      _ = 280 * (1 + Real.log (2 * Y) / Real.log 2) ^ 4 *
            (16 * max ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2)
              ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0)) := by ring
  -- combine with the weight
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hXnn : 0 ≤ (1 + Real.log Y) ^ 6 := by positivity
  have hminnn : 0 ≤ min (8 * (h : ℝ) /
        ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2))
      (8 * (h : ℝ) / ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0)) :=
    le_min (by positivity) (by positivity)
  unfold tfU_W
  calc ((1 + Real.log Y) ^ 6 *
        min (8 * (h : ℝ) / ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2))
          (8 * (h : ℝ) / ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0))) *
        ((tfU_A blk).card : ℝ)
      ≤ (1 + Real.log Y) ^ 6 *
          (min (8 * (h : ℝ) / ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2))
            (8 * (h : ℝ) / ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0)) *
          (280 * (1 + Real.log (2 * Y) / Real.log 2) ^ 4 *
            (16 * max ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2)
              ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0)))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcard2 hminnn) hXnn
    _ = (280 * 16) * (1 + Real.log Y) ^ 6 * (1 + Real.log (2 * Y) / Real.log 2) ^ 4 *
          (min (8 * (h : ℝ) / ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2))
            (8 * (h : ℝ) / ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0)) *
          max ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2)
            ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0)) := by ring
    _ ≤ (280 * 16) * (1 + Real.log Y) ^ 6 * (1 + Real.log (2 * Y) / Real.log 2) ^ 4 *
          (8 * h) := by
        apply mul_le_mul_of_nonneg_left _ (by
          have hP := tfU_P_nonneg hY
          positivity)
        exact tfU_min_mul_max (mul_pos (mul_pos (hMpos 0) (hMpos 1)) (hQpos 2))
          (mul_pos (mul_pos (hMpos 1) (hMpos 2)) (hQpos 0)) (by positivity)
    _ = 35840 * h * (1 + Real.log Y) ^ 6 *
          (1 + Real.log (2 * Y) / Real.log 2) ^ 4 := by ring

/-! ## Per-term weight bound -/

private lemma tfU_term_bound {h : ℕ} {Y : ℝ} {qvec avec : Fin 3 → ℕ}
    {blk : (Fin 3 → ℕ) × (Fin 3 → ℕ)} (hY : 2 ≤ Y)
    (hq2 : ∀ i, 2 ≤ qvec i) (hqY : ∀ i, (qvec i : ℝ) ≤ Y)
    (ha1 : ∀ i, 1 ≤ avec i) (haq : ∀ i, avec i ≤ qvec i)
    (hcop : ∀ i, Nat.Coprime (avec i) (qvec i))
    (hQle : ∀ i, tfU_pow blk.1 i ≤ 2 * qvec i)
    (hMle : ∀ i, tfU_pow blk.2 i ≤ 2 * (tfU_b (qvec i) (avec i)).natAbs) :
    lambda_vec qvec *
        ∏ i, F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)) ≤
      tfU_W h Y blk := by
  have hqpos : ∀ i, (0 : ℝ) < qvec i := fun i => by
    have := hq2 i
    positivity
  have hQpos : ∀ i, (0 : ℝ) < tfU_pow blk.1 i := fun i => by
    exact_mod_cast tfU_pow_pos blk.1 i
  have hMpos : ∀ i, (0 : ℝ) < tfU_pow blk.2 i := fun i => by
    exact_mod_cast tfU_pow_pos blk.2 i
  have hFnn : ∀ i, 0 ≤ F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) :
      AddCircle (1 : ℝ)) := fun i => F_nonneg h _
  have hgnn : ∀ i, 0 ≤ F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) :
      AddCircle (1 : ℝ)) / qvec i := fun i =>
    div_nonneg (hFnn i) (hqpos i).le
  -- F i / q i ≤ 2 / M i
  have hg1 : ∀ i, F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) :
        AddCircle (1 : ℝ)) / qvec i ≤ 2 / tfU_pow blk.2 i := by
    intro i
    have hapos : (0 : ℝ) < (tfU_b (qvec i) (avec i)).natAbs := by
      exact_mod_cast tfU_b_natAbs_pos (hq2 i) (ha1 i) (haq i) (hcop i)
    calc F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)) / qvec i
        ≤ 1 / (tfU_b (qvec i) (avec i)).natAbs := by
          rw [div_le_iff₀ (hqpos i)]
          calc F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ))
              ≤ (qvec i : ℝ) / (tfU_b (qvec i) (avec i)).natAbs :=
                tfU_F_le (hq2 i) (ha1 i) (haq i) (hcop i)
            _ = 1 / (tfU_b (qvec i) (avec i)).natAbs * qvec i := by
                rw [one_div, inv_mul_eq_div]
      _ ≤ 2 / tfU_pow blk.2 i := by
          rw [div_le_div_iff₀ hapos (hMpos i)]
          have hMleR : (tfU_pow blk.2 i : ℝ) ≤
              2 * (tfU_b (qvec i) (avec i)).natAbs := by exact_mod_cast hMle i
          push_cast
          linarith
  -- F i / q i ≤ 2h / Q i
  have hg2 : ∀ i, F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) :
        AddCircle (1 : ℝ)) / qvec i ≤ 2 * h / tfU_pow blk.1 i := by
    intro i
    calc F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)) / qvec i
        ≤ (h : ℝ) / qvec i := by
          gcongr
          exact F_le_h h _
      _ ≤ 2 * h / tfU_pow blk.1 i := by
          rw [div_le_div_iff₀ (hqpos i) (hQpos i)]
          have hQleR : (tfU_pow blk.1 i : ℝ) ≤ 2 * qvec i := by exact_mod_cast hQle i
          have hh : (0 : ℝ) ≤ h := by positivity
          nlinarith
  -- factor bound via euler_v
  have hfactor : ∀ i, (1 / (Nat.totient (qvec i) : ℝ)) *
        F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)) ≤
      (1 + Real.log Y) ^ 2 *
        (F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)) / qvec i) := by
    intro i
    have hφpos : (0 : ℝ) < Nat.totient (qvec i) := by
      exact_mod_cast Nat.totient_pos.mpr (by have := hq2 i; omega)
    have hratio : (qvec i : ℝ) / Nat.totient (qvec i) ≤ (1 + Real.log Y) ^ 2 := by
      calc (qvec i : ℝ) / Nat.totient (qvec i)
          ≤ (1 + Real.log (qvec i)) ^ 2 := euler_v (by have := hq2 i; omega)
        _ ≤ (1 + Real.log Y) ^ 2 := by
            apply pow_le_pow_left₀ _ _ 2
            · have hlog : 0 ≤ Real.log (qvec i : ℝ) :=
                Real.log_nonneg (by exact_mod_cast (by have := hq2 i; omega : 1 ≤ qvec i))
              linarith
            · have h := Real.log_le_log (hqpos i) (hqY i)
              linarith
    have heq : (1 / (Nat.totient (qvec i) : ℝ)) *
          F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        ((qvec i : ℝ) / Nat.totient (qvec i)) *
          (F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)) /
            qvec i) := by
      field_simp [hφpos.ne', (hqpos i).ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hratio (hgnn i)
  have hprodmin : ∏ i, (F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) :
        AddCircle (1 : ℝ)) / qvec i) ≤
      min (8 * (h : ℝ) / ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2))
        (8 * (h : ℝ) / ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0)) := by
    rw [Fin.prod_univ_three]
    apply le_min
    · calc (F_weight h (((avec 0 : ℝ) / (qvec 0 : ℝ) : ℝ) : AddCircle (1 : ℝ)) / qvec 0) *
            (F_weight h (((avec 1 : ℝ) / (qvec 1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) / qvec 1) *
            (F_weight h (((avec 2 : ℝ) / (qvec 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) / qvec 2)
          ≤ (2 / (tfU_pow blk.2 0 : ℝ)) * (2 / tfU_pow blk.2 1) *
              (2 * h / tfU_pow blk.1 2) := by
            apply mul_le_mul _ (hg2 2) (hgnn 2) (by positivity)
            exact mul_le_mul (hg1 0) (hg1 1) (hgnn 1) (by positivity)
        _ = 8 * (h : ℝ) / ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2) := by
            field_simp
            ring
    · calc (F_weight h (((avec 0 : ℝ) / (qvec 0 : ℝ) : ℝ) : AddCircle (1 : ℝ)) / qvec 0) *
            (F_weight h (((avec 1 : ℝ) / (qvec 1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) / qvec 1) *
            (F_weight h (((avec 2 : ℝ) / (qvec 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) / qvec 2)
          ≤ (2 * (h : ℝ) / tfU_pow blk.1 0) * (2 / tfU_pow blk.2 1) *
              (2 / tfU_pow blk.2 2) := by
            apply mul_le_mul _ (hg1 2) (hgnn 2) (by positivity)
            exact mul_le_mul (hg2 0) (hg1 1) (hgnn 1) (by positivity)
        _ = 8 * (h : ℝ) / ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0) := by
            field_simp
            ring
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  calc lambda_vec qvec *
        ∏ i, F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ))
      = ∏ i, (1 / (Nat.totient (qvec i) : ℝ)) *
          F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
        unfold lambda_vec
        rw [Finset.prod_mul_distrib]
    _ ≤ ∏ i, (1 + Real.log Y) ^ 2 *
          (F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)) /
            qvec i) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact mul_nonneg (by positivity) (hFnn i)
        · intro i _
          exact hfactor i
    _ = (1 + Real.log Y) ^ 6 *
          ∏ i, (F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)) /
            qvec i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
    _ ≤ (1 + Real.log Y) ^ 6 *
          min (8 * (h : ℝ) / ((tfU_pow blk.2 0 : ℝ) * tfU_pow blk.2 1 * tfU_pow blk.1 2))
            (8 * (h : ℝ) / ((tfU_pow blk.2 1 : ℝ) * tfU_pow blk.2 2 * tfU_pow blk.1 0)) :=
        mul_le_mul_of_nonneg_left hprodmin (by positivity)
    _ = tfU_W h Y blk := rfl



/-! ## Flattening and reindexing -/

/-- The flattened index set of `U3_flat`. -/
private noncomputable def tfU_T (Y : ℝ) : Finset (Σ qvec : Fin 3 → ℕ, Fin 3 → ℕ) :=
  Finset.sigma
    (Fintype.piFinset fun _ : Fin 3 => Finset.filter Squarefree (Finset.Icc 2 ⌊Y⌋₊))
    (fun qvec => Finset.filter
      (fun a => (∑ i : Fin 3, (a i : ℚ) / (qvec i : ℚ)).den = 1)
      (Fintype.piFinset fun i : Fin 3 =>
        Finset.filter (fun a => Nat.Coprime a (qvec i)) (Finset.Icc 1 (qvec i))))

/-- Block indices: exponents `≤ Nat.log 2 ⌊Y⌋₊` in each coordinate. -/
private noncomputable def tfU_Blocks (Y : ℝ) : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc 0 (Nat.log 2 ⌊Y⌋₊)) ×ˢ
    Fintype.piFinset (fun _ : Fin 3 => Finset.Icc 0 (Nat.log 2 ⌊Y⌋₊))

/-- The block of a term `(qvec, avec)`. -/
private def tfU_blkOf (qvec avec : Fin 3 → ℕ) : (Fin 3 → ℕ) × (Fin 3 → ℕ) :=
  (fun i => Nat.log 2 (qvec i),
   fun i => Nat.log 2 (tfU_b (qvec i) (avec i)).natAbs)

/-- The reindexing map into blocks. -/
private def tfU_map (t : Σ qvec : Fin 3 → ℕ, Fin 3 → ℕ) :
    Σ blk : (Fin 3 → ℕ) × (Fin 3 → ℕ), (Fin 3 → ℤ) × (Fin 3 → ℕ) :=
  ⟨tfU_blkOf t.1 t.2, (fun i => tfU_b (t.1 i) (t.2 i), t.1)⟩

private lemma tfU_T_props {Y : ℝ} {qvec avec : Fin 3 → ℕ}
    (hmem : (⟨qvec, avec⟩ : Σ qvec : Fin 3 → ℕ, Fin 3 → ℕ) ∈ tfU_T Y) :
    (∀ i, 2 ≤ qvec i ∧ qvec i ≤ ⌊Y⌋₊ ∧ Squarefree (qvec i)) ∧
    (∀ i, 1 ≤ avec i ∧ avec i ≤ qvec i ∧ Nat.Coprime (avec i) (qvec i)) ∧
    (∑ i : Fin 3, (avec i : ℚ) / (qvec i : ℚ)).den = 1 := by
  simp only [tfU_T, Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_filter,
    Finset.mem_Icc] at hmem
  obtain ⟨hq, ha, hden⟩ := hmem
  refine ⟨fun i => ⟨(hq i).1.1, (hq i).1.2, (hq i).2⟩,
    fun i => ⟨(ha i).1.1, (ha i).1.2, (ha i).2⟩, hden⟩

private lemma tfU_blkOf_mem_Blocks {Y : ℝ} {qvec avec : Fin 3 → ℕ}
    (hqfloor : ∀ i, qvec i ≤ ⌊Y⌋₊) (haq : ∀ i, avec i ≤ qvec i) :
    tfU_blkOf qvec avec ∈ tfU_Blocks Y := by
  simp only [tfU_Blocks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    tfU_blkOf]
  constructor
  · intro i
    exact ⟨Nat.zero_le _, Nat.log_mono_right (hqfloor i)⟩
  · intro i
    refine ⟨Nat.zero_le _, Nat.log_mono_right ?_⟩
    have h1 := tfU_two_natAbs_le (haq i)
    have h2 := hqfloor i
    omega

private lemma tfU_Q_le {qvec avec : Fin 3 → ℕ} (hq2 : ∀ i, 2 ≤ qvec i) (i : Fin 3) :
    tfU_pow (tfU_blkOf qvec avec).1 i ≤ 2 * qvec i := by
  have h := Nat.pow_log_le_self 2 (show qvec i ≠ 0 by have := hq2 i; omega)
  unfold tfU_pow tfU_blkOf
  calc 2 ^ (Nat.log 2 (qvec i) + 1) = 2 * 2 ^ Nat.log 2 (qvec i) := by
        rw [pow_succ']
    _ ≤ 2 * qvec i := Nat.mul_le_mul_left 2 h

private lemma tfU_M_le {qvec avec : Fin 3 → ℕ} (hq2 : ∀ i, 2 ≤ qvec i)
    (ha1 : ∀ i, 1 ≤ avec i) (haq : ∀ i, avec i ≤ qvec i)
    (hcop : ∀ i, Nat.Coprime (avec i) (qvec i)) (i : Fin 3) :
    tfU_pow (tfU_blkOf qvec avec).2 i ≤ 2 * (tfU_b (qvec i) (avec i)).natAbs := by
  have hpos := tfU_b_natAbs_pos (hq2 i) (ha1 i) (haq i) (hcop i)
  have h := Nat.pow_log_le_self 2
    (show (tfU_b (qvec i) (avec i)).natAbs ≠ 0 by omega)
  unfold tfU_pow tfU_blkOf
  calc 2 ^ (Nat.log 2 (tfU_b (qvec i) (avec i)).natAbs + 1) =
        2 * 2 ^ Nat.log 2 (tfU_b (qvec i) (avec i)).natAbs := by
        rw [pow_succ']
    _ ≤ 2 * (tfU_b (qvec i) (avec i)).natAbs := Nat.mul_le_mul_left 2 h

private lemma tfU_mem_A {qvec avec : Fin 3 → ℕ}
    (hq2 : ∀ i, 2 ≤ qvec i) (hsf : ∀ i, Squarefree (qvec i))
    (ha1 : ∀ i, 1 ≤ avec i) (haq : ∀ i, avec i ≤ qvec i)
    (hcop : ∀ i, Nat.Coprime (avec i) (qvec i))
    (hden : (∑ i : Fin 3, (avec i : ℚ) / (qvec i : ℚ)).den = 1) :
    (fun i => tfU_b (qvec i) (avec i), qvec) ∈ tfU_A (tfU_blkOf qvec avec) := by
  have hqQ : ∀ i, qvec i ≤ tfU_pow (tfU_blkOf qvec avec).1 i := by
    intro i
    have h := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (qvec i)
    simpa [tfU_pow, tfU_blkOf] using le_of_lt h
  have hnatM : ∀ i, (tfU_b (qvec i) (avec i)).natAbs ≤
      tfU_pow (tfU_blkOf qvec avec).2 i := by
    intro i
    have h := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num)
      (tfU_b (qvec i) (avec i)).natAbs
    simpa [tfU_pow, tfU_blkOf] using le_of_lt h
  simp only [tfU_A, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Icc]
  refine ⟨⟨fun i => ?_, fun i => ⟨by have := hq2 i; omega, hqQ i⟩⟩,
    fun i => ⟨hsf i, by have := hq2 i; omega, hqQ i⟩,
    fun i => tfU_b_gcd (haq i) (hcop i),
    fun i => ⟨tfU_two_natAbs_le (haq i), ?_⟩,
    tfU_den_b hq2 haq hden⟩
  · -- signed representative in `Icc (-Q) Q`
    have hle : (tfU_b (qvec i) (avec i)).natAbs ≤
        tfU_pow (tfU_blkOf qvec avec).1 i := by
      have h1 := tfU_two_natAbs_le (haq i)
      have h2 := hqQ i
      omega
    have habs : |(tfU_b (qvec i) (avec i) : ℤ)| ≤
        (tfU_pow (tfU_blkOf qvec avec).1 i : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hle
    constructor
    · linarith [neg_abs_le (tfU_b (qvec i) (avec i))]
    · linarith [le_abs_self (tfU_b (qvec i) (avec i))]
  · -- `|b i| * Q i ≤ 2 * M i * q i`
    calc (tfU_b (qvec i) (avec i)).natAbs * tfU_pow (tfU_blkOf qvec avec).1 i
        ≤ tfU_pow (tfU_blkOf qvec avec).2 i * (2 * qvec i) :=
          Nat.mul_le_mul (hnatM i) (tfU_Q_le hq2 i)
      _ = 2 * tfU_pow (tfU_blkOf qvec avec).2 i * qvec i := by ring

private lemma tfU_Blocks_Q_le {Y : ℝ} (hY : 2 ≤ Y)
    {blk : (Fin 3 → ℕ) × (Fin 3 → ℕ)} (hblk : blk ∈ tfU_Blocks Y) (i : Fin 3) :
    (tfU_pow blk.1 i : ℝ) ≤ 2 * Y := by
  have hfloor2 : 2 ≤ ⌊Y⌋₊ := by
    have h := Nat.le_floor hY
    norm_num at h
    exact h
  have he : blk.1 i ≤ Nat.log 2 ⌊Y⌋₊ := by
    have h := hblk
    simp only [tfU_Blocks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at h
    exact (h.1 i).2
  have hnat : tfU_pow blk.1 i ≤ 2 * ⌊Y⌋₊ := by
    unfold tfU_pow
    calc 2 ^ (blk.1 i + 1) ≤ 2 ^ (Nat.log 2 ⌊Y⌋₊ + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 * 2 ^ Nat.log 2 ⌊Y⌋₊ := by rw [pow_succ']
      _ ≤ 2 * ⌊Y⌋₊ :=
          Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hcast : (tfU_pow blk.1 i : ℝ) ≤ 2 * ⌊Y⌋₊ := by exact_mod_cast hnat
  have hfloor : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
  linarith

private lemma tfU_Blocks_card (Y : ℝ) :
    (tfU_Blocks Y).card = (Nat.log 2 ⌊Y⌋₊ + 1) ^ 6 := by
  unfold tfU_Blocks
  rw [Finset.card_product, Fintype.card_piFinset]
  simp only [Nat.card_Icc, Nat.sub_zero]
  rw [Fin.prod_univ_three]
  ring

/-! ## Main theorem -/

-- \label{lem:U3flat}
theorem lem_U3flat :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ), 2 ≤ h → ∀ (Y : ℝ), 2 ≤ Y →
      U3_flat h Y ≤ C * (h : ℝ) * (Real.log (2 * Y)) ^ 16 := by
  refine ⟨35840 * tfU_K ^ 16,
    mul_pos (by norm_num) (pow_pos tfU_K_pos 16), ?_⟩
  intro h hh Y hY
  have hfloor2 : 2 ≤ ⌊Y⌋₊ := by
    have h := Nat.le_floor hY
    norm_num at h
    exact h
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hPnn := tfU_P_nonneg hY
  -- flatten `U3_flat`
  have hU : U3_flat h Y = ∑ t ∈ tfU_T Y, lambda_vec t.1 *
      ∏ i, F_weight h (((t.2 i : ℝ) / (t.1 i : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    unfold U3_flat tfU_T
    dsimp only
    rw [← Finset.sum_sigma'
      (Fintype.piFinset fun _ : Fin 3 => Finset.filter Squarefree (Finset.Icc 2 ⌊Y⌋₊))
      (fun qvec => Finset.filter
        (fun a => (∑ i : Fin 3, (a i : ℚ) / (qvec i : ℚ)).den = 1)
        (Fintype.piFinset fun i : Fin 3 =>
          Finset.filter (fun a => Nat.Coprime a (qvec i)) (Finset.Icc 1 (qvec i))))
      (fun qvec avec => lambda_vec qvec *
        ∏ i, F_weight h (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)))]
    apply Finset.sum_congr rfl
    intro qvec _
    rw [Finset.mul_sum]
  -- reindex into blocks
  have hstep1 : (∑ t ∈ tfU_T Y, lambda_vec t.1 *
        ∏ i, F_weight h (((t.2 i : ℝ) / (t.1 i : ℝ) : ℝ) : AddCircle (1 : ℝ))) ≤
      ∑ s ∈ (tfU_Blocks Y).sigma tfU_A, tfU_W h Y s.1 := by
    apply Finset.sum_le_sum_of_injOn tfU_map
    · -- injectivity, via recovery of `avec` from the signed representatives
      intro t1 ht1 t2 ht2 heq
      obtain ⟨q1, a1⟩ := t1
      obtain ⟨q2, a2⟩ := t2
      obtain ⟨hq1p, ha1p, -⟩ := tfU_T_props ht1
      obtain ⟨hq2p, ha2p, -⟩ := tfU_T_props ht2
      have hpair : (fun i => tfU_b (q1 i) (a1 i), q1) =
          (fun i => tfU_b (q2 i) (a2 i), q2) := congrArg Sigma.snd heq
      obtain ⟨hb, hq⟩ := Prod.ext_iff.mp hpair
      dsimp only at hb hq
      have ha : a1 = a2 := by
        funext i
        rw [tfU_b_recovery (hq1p i).1 (ha1p i).1 (ha1p i).2.1 (ha1p i).2.2,
          tfU_b_recovery (hq2p i).1 (ha2p i).1 (ha2p i).2.1 (ha2p i).2.2,
          congrFun hb i, congrFun hq i]
      rw [ha, hq]
    · -- image lands in the block sigma
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨qvec, avec⟩ := t
      obtain ⟨hqp, hap, hden⟩ := tfU_T_props ht
      apply Finset.mem_sigma.mpr
      exact ⟨tfU_blkOf_mem_Blocks (fun i => (hqp i).2.1) (fun i => (hap i).2.1),
        tfU_mem_A (fun i => (hqp i).1) (fun i => (hqp i).2.2) (fun i => (hap i).1)
          (fun i => (hap i).2.1) (fun i => (hap i).2.2) hden⟩
    · -- per-term weight bound
      intro t ht
      obtain ⟨qvec, avec⟩ := t
      obtain ⟨hqp, hap, -⟩ := tfU_T_props ht
      apply tfU_term_bound hY (fun i => (hqp i).1) _ (fun i => (hap i).1)
        (fun i => (hap i).2.1) (fun i => (hap i).2.2)
        (fun i => tfU_Q_le (fun j => (hqp j).1) i)
        (fun i => tfU_M_le (fun j => (hqp j).1) (fun j => (hap j).1)
          (fun j => (hap j).2.1) (fun j => (hap j).2.2) i)
      intro i
      calc (qvec i : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast (hqp i).2.1
        _ ≤ Y := Nat.floor_le (by linarith)
    · -- off-image nonnegativity
      intro s _ _
      exact tfU_W_nonneg hY s.1
  have hstep2 : (∑ s ∈ (tfU_Blocks Y).sigma tfU_A, tfU_W h Y s.1) =
      ∑ blk ∈ tfU_Blocks Y, tfU_W h Y blk * (tfU_A blk).card := by
    rw [← Finset.sum_sigma' _ _ (fun blk _ => tfU_W h Y blk)]
    apply Finset.sum_congr rfl
    intro blk _
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hstep3 : (∑ blk ∈ tfU_Blocks Y, tfU_W h Y blk * (tfU_A blk).card) ≤
      ∑ _blk ∈ tfU_Blocks Y,
        35840 * h * (1 + Real.log Y) ^ 6 * (1 + Real.log (2 * Y) / Real.log 2) ^ 4 := by
    apply Finset.sum_le_sum
    intro blk hblk
    exact tfU_block_bound hh hY blk (fun i => tfU_Blocks_Q_le hY hblk i)
  have hcardP : ((tfU_Blocks Y).card : ℝ) ≤
      (1 + Real.log (2 * Y) / Real.log 2) ^ 6 := by
    rw [tfU_Blocks_card]
    push_cast
    apply pow_le_pow_left₀ (by positivity) _ 6
    have hE : (Nat.log 2 ⌊Y⌋₊ : ℝ) ≤ Real.log (2 * Y) / Real.log 2 := by
      calc (Nat.log 2 ⌊Y⌋₊ : ℝ) ≤ Real.log ⌊Y⌋₊ / Real.log 2 :=
            tfU_natLog_le (by omega)
        _ ≤ Real.log Y / Real.log 2 := by
            gcongr
            exact Nat.floor_le (by linarith)
        _ ≤ Real.log (2 * Y) / Real.log 2 := by
            gcongr
            linarith
    push_cast
    linarith
  calc U3_flat h Y
      = ∑ t ∈ tfU_T Y, lambda_vec t.1 *
          ∏ i, F_weight h (((t.2 i : ℝ) / (t.1 i : ℝ) : ℝ) : AddCircle (1 : ℝ)) := hU
    _ ≤ ∑ s ∈ (tfU_Blocks Y).sigma tfU_A, tfU_W h Y s.1 := hstep1
    _ = ∑ blk ∈ tfU_Blocks Y, tfU_W h Y blk * (tfU_A blk).card := hstep2
    _ ≤ ∑ _blk ∈ tfU_Blocks Y,
          35840 * h * (1 + Real.log Y) ^ 6 *
            (1 + Real.log (2 * Y) / Real.log 2) ^ 4 := hstep3
    _ = ((tfU_Blocks Y).card : ℝ) *
          (35840 * h * (1 + Real.log Y) ^ 6 *
            (1 + Real.log (2 * Y) / Real.log 2) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + Real.log (2 * Y) / Real.log 2) ^ 6 *
          (35840 * h * (1 + Real.log Y) ^ 6 *
            (1 + Real.log (2 * Y) / Real.log 2) ^ 4) :=
        mul_le_mul_of_nonneg_right hcardP (by positivity)
    _ = (35840 * h) * ((1 + Real.log Y) ^ 6 *
          (1 + Real.log (2 * Y) / Real.log 2) ^ 10) := by ring
    _ ≤ (35840 * h) * ((tfU_K * Real.log (2 * Y)) ^ 6 *
          (tfU_K * Real.log (2 * Y)) ^ 10) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by linarith) (tfU_one_add_log_le hY) 6
        · exact pow_le_pow_left₀ hPnn (tfU_P_le hY) 10
        · positivity
        · exact pow_nonneg (mul_nonneg tfU_K_pos.le (tfU_log_two_mul_pos hY).le) 6
    _ = (35840 * tfU_K ^ 16) * h * (Real.log (2 * Y)) ^ 16 := by ring

/-! ## `prop_U3` -/

/-! ## Basic helpers -/

private lemma tfP_lambda_nonneg {k : ℕ} (qvec : Fin k → ℕ) : 0 ≤ lambda_vec qvec := by
  unfold lambda_vec
  apply Finset.prod_nonneg
  intro i _
  positivity

private lemma tfP_S_nonneg (q h : ℕ) [NeZero q] {k : ℕ} (qvec : Fin k → ℕ) :
    0 ≤ S_weight q h qvec := by
  unfold S_weight
  apply Finset.sum_nonneg
  intro x _
  apply Finset.prod_nonneg
  intro i _
  exact F_nonneg h _

private lemma tfP_term_nonneg (q h : ℕ) [NeZero q] (qvec : Fin 3 → ℕ) :
    0 ≤ lambda_vec qvec * S_weight q h qvec :=
  mul_nonneg (tfP_lambda_nonneg qvec) (tfP_S_nonneg q h qvec)

private lemma tfP_prod3 {α : Type*} [CommMonoid α] {j m l : Fin 3}
    (hjm : j ≠ m) (hjl : j ≠ l) (hml : m ≠ l)
    (hcover : ∀ i : Fin 3, i = j ∨ i = m ∨ i = l) (f : Fin 3 → α) :
    ∏ i, f i = f j * f m * f l := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {j, m, l} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcover i
  rw [huniv, Finset.prod_insert (by simp [hjm, hjl]),
    Finset.prod_insert (by simp [hml]), Finset.prod_singleton, mul_assoc]

private lemma tfP_sum3 {α : Type*} [AddCommMonoid α] {j m l : Fin 3}
    (hjm : j ≠ m) (hjl : j ≠ l) (hml : m ≠ l)
    (hcover : ∀ i : Fin 3, i = j ∨ i = m ∨ i = l) (f : Fin 3 → α) :
    ∑ i, f i = f j + f m + f l := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {j, m, l} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcover i
  rw [huniv, Finset.sum_insert (by simp [hjm, hjl]),
    Finset.sum_insert (by simp [hml]), Finset.sum_singleton, add_assoc]

/-- The reduced numerator of `x` when `den q x = d`: `x.val = (q / d) * rep`. -/
private def tfP_rep (q d : ℕ) (x : ZMod q) : ℕ := x.val / (q / d)

private lemma tfP_rep_spec {q d : ℕ} [NeZero q] (hdq : d ∣ q) (hd : 1 ≤ d)
    {x : ZMod q} (hx : den q x = d) :
    tfP_rep q d x < d ∧ Nat.Coprime (tfP_rep q d x) d ∧
      x.val = (q / d) * tfP_rep q d x ∧
      zmodToCircle q x = (((tfP_rep q d x : ℝ) / (d : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqdpos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hqpos hdq) hd
  have hgcd_dvd : Nat.gcd x.val q ∣ q := Nat.gcd_dvd_right _ _
  have hmul : d * Nat.gcd x.val q = q := by
    have h := Nat.div_mul_cancel hgcd_dvd
    unfold den at hx
    rw [hx] at h
    exact h
  have hgcd_eq : Nat.gcd x.val q = q / d := by
    exact Nat.mul_left_cancel hd (by rw [hmul, Nat.mul_div_cancel' hdq])
  have hdiv : (q / d) ∣ x.val := hgcd_eq ▸ Nat.gcd_dvd_left x.val q
  obtain ⟨a, ha⟩ := hdiv
  have hrep : tfP_rep q d x = a := by
    unfold tfP_rep
    rw [ha, Nat.mul_div_cancel_left a hqdpos]
  have hq_eq : q = (q / d) * d := (Nat.div_mul_cancel hdq).symm
  have halt : a < d := by
    apply (Nat.mul_lt_mul_left hqdpos).mp
    rw [← ha, ← hq_eq]
    exact ZMod.val_lt x
  have hcop : Nat.Coprime a d := by
    have h1 : Nat.gcd ((q / d) * a) ((q / d) * d) = q / d := by
      rw [← ha, ← hq_eq]; exact hgcd_eq
    rw [Nat.gcd_mul_left] at h1
    have h2 : (q / d) * Nat.gcd a d = (q / d) * 1 := by rw [h1, mul_one]
    exact Nat.mul_left_cancel hqdpos h2
  refine ⟨hrep ▸ halt, hrep ▸ hcop, by rw [hrep]; exact ha, ?_⟩
  unfold zmodToCircle
  congr 1
  have hqdR : ((q / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hqdpos.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hqR : (q : ℝ) = ((q / d : ℕ) : ℝ) * (d : ℝ) := by
    exact_mod_cast hq_eq
  rw [hrep, ha]
  push_cast
  rw [hqR]
  field_simp

private lemma tfP_rep_pos {q d : ℕ} [NeZero q] (hdq : d ∣ q) (hd : 2 ≤ d)
    {x : ZMod q} (hx : den q x = d) : 1 ≤ tfP_rep q d x := by
  obtain ⟨-, hcop, -, -⟩ := tfP_rep_spec hdq (by omega) hx
  rcases Nat.eq_zero_or_pos (tfP_rep q d x) with h | h
  · rw [h] at hcop
    simp [Nat.Coprime] at hcop
    omega
  · exact h

private lemma tfP_zmodToCircle_add {d : ℕ} [NeZero d] (x y : ZMod d) :
    zmodToCircle d (x + y) = zmodToCircle d x + zmodToCircle d y := by
  unfold zmodToCircle
  rw [← AddCircle.coe_add]
  have hval : x.val + y.val = (x + y).val + d * ((x.val + y.val) / d) := by
    have hm : (x.val + y.val) % d = (x + y).val := (ZMod.val_add x y).symm
    have := Nat.mod_add_div (x.val + y.val) d
    omega
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have e : (x.val : ℝ) / d + (y.val : ℝ) / d =
      ((x + y).val : ℝ) / d + (((x.val + y.val) / d : ℕ) : ℝ) := by
    have hcast : ((x.val + y.val : ℕ) : ℝ) =
        ((x + y).val : ℝ) + d * (((x.val + y.val) / d : ℕ) : ℝ) := by
      exact_mod_cast hval
    push_cast at hcast
    field_simp
    linarith
  rw [e]
  generalize ((x.val + y.val) / d) = k
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [show ((x + y).val : ℝ) / d + ((k : ℝ) + 1) =
        (((x + y).val : ℝ) / d + k) + 1 by ring,
      AddCircle.coe_add_period (p := (1 : ℝ))]
    exact ih

private lemma tfP_den_neg {q : ℕ} [NeZero q] (hqsf : Squarefree q) (x : ZMod q) :
    den q (-x) = den q x :=
  den_eq_of_prime_dvd_val_iff hqsf (-x) x
    (fun p hp => prime_dvd_val_neg (Nat.dvd_of_mem_primeFactors hp) x)

private lemma tfP_dvd_of_primeFactors_subset {m n : ℕ} (hm : Squarefree m)
    (h : m.primeFactors ⊆ n.primeFactors) : m ∣ n := by
  calc m = ∏ p ∈ m.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hm).symm
    _ ∣ ∏ p ∈ n.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ h
    _ ∣ n := Nat.prod_primeFactors_dvd n

/-! ## Admissibility combinatorics -/

private lemma tfP_adm_prime_dvd_other {qvec : Fin 3 → ℕ} (hq : ∀ i, 1 ≤ qvec i)
    (hadm : Admissible qvec)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hcover : ∀ k : Fin 3, k = i ∨ k = j ∨ k = l)
    {p : ℕ} (hp : p.Prime) (hpi : p ∣ qvec i) (hpj : ¬ p ∣ qvec j) :
    p ∣ qvec l := by
  by_contra hpl
  have hpmem : p ∈ Finset.univ.biUnion (fun i => (qvec i).primeFactors) := by
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i,
      Nat.mem_primeFactors.mpr ⟨hp, hpi, by have := hq i; omega⟩⟩
  have hcard := hadm p hpmem
  have hsub : Finset.univ.filter (fun k => p ∣ qvec k) ⊆ {i} := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rcases hcover k with rfl | rfl | rfl
    · simp
    · exact absurd hk.2 hpj
    · exact absurd hk.2 hpl
  have : (Finset.univ.filter (fun k => p ∣ qvec k)).card ≤ 1 := by
    calc _ ≤ ({i} : Finset (Fin 3)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton i
  omega

private lemma tfP_adm_prime_dvd_or {qvec : Fin 3 → ℕ} (hq : ∀ i, 1 ≤ qvec i)
    (hadm : Admissible qvec)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hcover : ∀ k : Fin 3, k = i ∨ k = j ∨ k = l)
    {p : ℕ} (hp : p.Prime) (hpi : p ∣ qvec i) :
    p ∣ qvec j ∨ p ∣ qvec l := by
  by_cases hj : p ∣ qvec j
  · exact Or.inl hj
  · exact Or.inr (tfP_adm_prime_dvd_other hq hadm hij hil hjl hcover hp hpi hj)

/-! ## Vanishing of a prime component -/

private lemma tfP_primeComp_eq_zero_iff {q p : ℕ} [NeZero q] (hqsf : Squarefree q)
    (hp : p ∈ q.primeFactors) (x : ZMod q) :
    primeComp q p x = 0 ↔ ¬ p ∣ den q x := by
  have hkey := prime_dvd_den_sum_primeComp hqsf hp {p} (by simpa using hp) x
  rw [Finset.sum_singleton] at hkey
  constructor
  · intro h0 hd
    rw [h0, (den_eq_one_iff_eq_zero (0 : ZMod q)).mpr rfl] at hkey
    exact (Nat.Prime.not_dvd_one (Nat.prime_of_mem_primeFactors hp))
      ((hkey.mpr ⟨Finset.mem_singleton_self p, hd⟩))
  · intro hd
    by_contra hne
    have hden1 : den q (primeComp q p x) = 1 := by
      rw [den_eq_prod hqsf]
      have hempty : q.primeFactors.filter (fun p' => p' ∣ den q (primeComp q p x)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p' hp' hd'
        have := prime_dvd_den_sum_primeComp hqsf hp' {p} (by simpa using hp) x
        rw [Finset.sum_singleton] at this
        obtain ⟨hmem, hdvd⟩ := this.mp hd'
        rw [Finset.mem_singleton] at hmem
        subst hmem
        exact hd hdvd
      rw [hempty, Finset.prod_empty]
    exact hne ((den_eq_one_iff_eq_zero _).mp hden1)

/-! ## Facts about divisor vectors and solutions -/

private lemma tfP_qvec_facts {q : ℕ} [NeZero q] (hqsf : Squarefree q)
    {qvec : Fin 3 → ℕ}
    (hmem : qvec ∈ Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)) :
    ∀ i, qvec i ∣ q ∧ 2 ≤ qvec i ∧ Squarefree (qvec i) := by
  intro i
  have hi := Fintype.mem_piFinset.mp hmem i
  rw [Finset.mem_erase] at hi
  obtain ⟨hne, hdiv⟩ := hi
  rw [Nat.mem_divisors] at hdiv
  refine ⟨hdiv.1, ?_, hqsf.squarefree_of_dvd hdiv.1⟩
  have hpos : 0 < qvec i := by
    apply Nat.pos_of_ne_zero
    intro h0
    apply hdiv.2
    rw [h0] at hdiv
    exact zero_dvd_iff.mp hdiv.1
  omega

private lemma tfP_sol_facts {q : ℕ} [NeZero q] {qvec : Fin 3 → ℕ}
    {x : Fin 3 → ZMod q} (hx : x ∈ Sol q qvec) :
    (∀ i, den q (x i) = qvec i) ∧ ∑ i, x i = 0 := by
  unfold Sol at hx
  rw [Finset.mem_filter] at hx
  refine ⟨fun i => ?_, hx.2⟩
  have hi := Fintype.mem_piFinset.mp hx.1 i
  unfold Fset at hi
  rw [Finset.mem_filter] at hi
  exact hi.2

/-! ## Non-admissible vectors contribute zero -/

private lemma tfP_S_eq_zero_of_not_adm {q h : ℕ} [NeZero q] (hqsf : Squarefree q)
    {qvec : Fin 3 → ℕ} (hqdvd : ∀ i, qvec i ∣ q) (hq2 : ∀ i, 2 ≤ qvec i)
    (hna : ¬ Admissible qvec) : S_weight q h qvec = 0 := by
  classical
  unfold Admissible at hna
  push Not at hna
  obtain ⟨p, hpmem, hcard⟩ := hna
  rw [Finset.mem_biUnion] at hpmem
  obtain ⟨i, -, hpi_mem⟩ := hpmem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpi_mem
  have hpi : p ∣ qvec i := Nat.dvd_of_mem_primeFactors hpi_mem
  have hex : ∀ i : Fin 3, ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      ∀ k : Fin 3, k = i ∨ k = j ∨ k = l := by decide
  obtain ⟨j, l, hij, hil, hjl, hcover⟩ := hex i
  have hmem_i : i ∈ Finset.univ.filter (fun k => p ∣ qvec k) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, hpi⟩
  have hpj : ¬ p ∣ qvec j := by
    intro hj
    have hmem_j : j ∈ Finset.univ.filter (fun k => p ∣ qvec k) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ j, hj⟩
    have h2 : 1 < (Finset.univ.filter (fun k => p ∣ qvec k)).card :=
      Finset.one_lt_card.mpr ⟨i, hmem_i, j, hmem_j, hij⟩
    omega
  have hpl : ¬ p ∣ qvec l := by
    intro hl
    have hmem_l : l ∈ Finset.univ.filter (fun k => p ∣ qvec k) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ l, hl⟩
    have h2 : 1 < (Finset.univ.filter (fun k => p ∣ qvec k)).card :=
      Finset.one_lt_card.mpr ⟨i, hmem_i, l, hmem_l, hil⟩
    omega
  have hpq : p ∈ q.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpi.trans (hqdvd i), NeZero.ne q⟩
  unfold S_weight
  apply Finset.sum_eq_zero
  intro x hx
  exfalso
  obtain ⟨hden, hsum⟩ := tfP_sol_facts hx
  have hpcsum : ∑ k, primeComp q p (x k) = 0 := by
    rw [← primeComp_sum, hsum, primeComp_zero]
  rw [tfP_sum3 hij hil hjl hcover] at hpcsum
  have hpcj : primeComp q p (x j) = 0 :=
    (tfP_primeComp_eq_zero_iff hqsf hpq (x j)).mpr (by rw [hden j]; exact hpj)
  have hpcl : primeComp q p (x l) = 0 :=
    (tfP_primeComp_eq_zero_iff hqsf hpq (x l)).mpr (by rw [hden l]; exact hpl)
  have hpci : primeComp q p (x i) ≠ 0 := by
    intro h0
    have hnd := (tfP_primeComp_eq_zero_iff hqsf hpq (x i)).mp h0
    rw [hden i] at hnd
    exact hnd hpi
  rw [hpcj, hpcl, add_zero, add_zero] at hpcsum
  exact hpci hpcsum

/-! ## Case I / isolated vertex dichotomy -/

private def tfP_CaseI (h : ℕ) (qvec : Fin 3 → ℕ) : Prop :=
  ∃ m, ∀ l, l ≠ m → 2 * h ≤ Nat.gcd (qvec m) (qvec l)

private lemma tfP_exists_isolated {h : ℕ} {qvec : Fin 3 → ℕ}
    (hI : ¬ tfP_CaseI h qvec) :
    ∃ i₀, ∀ l, l ≠ i₀ → Nat.gcd (qvec i₀) (qvec l) < 2 * h := by
  by_cases h01 : 2 * h ≤ Nat.gcd (qvec 0) (qvec 1)
  · by_cases h02 : 2 * h ≤ Nat.gcd (qvec 0) (qvec 2)
    · exfalso
      apply hI
      refine ⟨0, fun l hl => ?_⟩
      fin_cases l <;> simp_all
    · by_cases h12 : 2 * h ≤ Nat.gcd (qvec 1) (qvec 2)
      · exfalso
        apply hI
        refine ⟨1, fun l hl => ?_⟩
        fin_cases l <;> simp_all [Nat.gcd_comm (qvec 1) (qvec 0)]
      · refine ⟨2, fun l hl => ?_⟩
        fin_cases l <;> simp_all [Nat.gcd_comm (qvec 2) (qvec 0),
          Nat.gcd_comm (qvec 2) (qvec 1)]
  · by_cases h02 : 2 * h ≤ Nat.gcd (qvec 0) (qvec 2)
    · by_cases h12 : 2 * h ≤ Nat.gcd (qvec 1) (qvec 2)
      · exfalso
        apply hI
        refine ⟨2, fun l hl => ?_⟩
        fin_cases l <;> simp_all [Nat.gcd_comm (qvec 2) (qvec 0),
          Nat.gcd_comm (qvec 2) (qvec 1)]
      · refine ⟨1, fun l hl => ?_⟩
        fin_cases l <;> simp_all [Nat.gcd_comm (qvec 1) (qvec 0)]
    · refine ⟨0, fun l hl => ?_⟩
      fin_cases l <;> simp_all

/-! ## Shells -/

private def tfP_Rset (h : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.log 2 h + 1)).image (2 ^ ·)

private def tfP_H (h : ℕ) : ℕ := 2 ^ (Nat.log 2 h + 1)

private lemma tfP_h_lt_H (h : ℕ) : h < tfP_H h :=
  Nat.lt_pow_succ_log_self (by norm_num) h

private lemma tfP_H_le (h : ℕ) (hh : 2 ≤ h) : tfP_H h ≤ 2 * h := by
  unfold tfP_H
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 (by omega : h ≠ 0)
  omega

private lemma tfP_Rset_bounds {h r : ℕ} (hr : r ∈ tfP_Rset h) :
    2 ≤ r ∧ r ≤ tfP_H h := by
  unfold tfP_Rset at hr
  rw [Finset.mem_image] at hr
  obtain ⟨s, hs, rfl⟩ := hr
  rw [Finset.mem_Icc] at hs
  constructor
  · calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs.1
  · unfold tfP_H
    exact Nat.pow_le_pow_right (by norm_num) hs.2

private lemma tfP_Rset_card_le (h : ℕ) (hh : 2 ≤ h) :
    (tfP_Rset h).card ≤ 3 * (1 + Real.log h) := by
  have hcard : (tfP_Rset h).card ≤ Nat.log 2 h + 1 := by
    unfold tfP_Rset
    calc ((Finset.Icc 1 (Nat.log 2 h + 1)).image (2 ^ ·)).card
        ≤ (Finset.Icc 1 (Nat.log 2 h + 1)).card := Finset.card_image_le
      _ = Nat.log 2 h + 1 := by rw [Nat.card_Icc]; omega
  have hlogh : 0 ≤ Real.log h :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hpow : (2 : ℝ) ^ (Nat.log 2 h) ≤ h := by
    have h1 := Nat.pow_log_le_self 2 (by omega : h ≠ 0)
    exact_mod_cast h1
  have hlog_le : (Nat.log 2 h : ℝ) * Real.log 2 ≤ Real.log h := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 h) := by positivity
    have := Real.log_le_log hpos hpow
    rwa [Real.log_pow] at this
  have hnatlog : (Nat.log 2 h : ℝ) ≤ 2 * Real.log h := by
    nlinarith [hlog_le, hlog2, hlogh,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (n := Nat.log 2 h)) (by norm_num : (0:ℝ) ≤ 1)]
  have hcardR : ((tfP_Rset h).card : ℝ) ≤ Nat.log 2 h + 1 := by exact_mod_cast hcard
  linarith

private lemma tfP_exists_shell {h : ℕ} (hh : 2 ≤ h) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    ∃ r ∈ tfP_Rset h, t ≤ 1 / (r : ℝ) ∧ min (h : ℝ) (1 / t) ≤ 2 * r := by
  have hH : h < tfP_H h := tfP_h_lt_H h
  have hHpos : (0 : ℝ) < tfP_H h := by
    exact_mod_cast (by unfold tfP_H; positivity : 0 < tfP_H h)
  by_cases hcase : (tfP_H h : ℝ) ≤ 1 / t
  · refine ⟨tfP_H h, ?_, ?_, ?_⟩
    · unfold tfP_Rset tfP_H
      rw [Finset.mem_image]
      exact ⟨Nat.log 2 h + 1, by rw [Finset.mem_Icc]; omega, rfl⟩
    · have := one_div_le_one_div_of_le hHpos hcase
      rwa [one_div_one_div] at this
    · have hmin : min (h : ℝ) (1 / t) ≤ h := min_le_left _ _
      have hhH : (h : ℝ) ≤ tfP_H h := by exact_mod_cast hH.le
      linarith
  · push Not at hcase
    have h2t : (2 : ℝ) ≤ 1 / t := by
      have := one_div_le_one_div_of_le ht0 ht1
      norm_num at this
      simpa [one_div] using this
    set N := ⌊1 / t⌋₊ with hN
    have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast h2t)
    have hNle : (N : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
    have hNlt : 1 / t < N + 1 := Nat.lt_floor_add_one _
    set s := Nat.log 2 N with hs
    refine ⟨2 ^ s, ?_, ?_, ?_⟩
    · unfold tfP_Rset
      rw [Finset.mem_image]
      refine ⟨s, ?_, rfl⟩
      rw [Finset.mem_Icc]
      constructor
      · apply Nat.le_log_of_pow_le (by norm_num)
        calc 2 ^ 1 = 2 := by norm_num
          _ ≤ N := hN2
      · by_contra hgt
        push Not at hgt
        have hrH : tfP_H h ≤ 2 ^ s := by
          unfold tfP_H
          exact Nat.pow_le_pow_right (by norm_num) hgt.le
        have hrN : 2 ^ s ≤ N := Nat.pow_log_le_self 2 (by omega)
        have hNH : (N : ℝ) < tfP_H h := lt_of_le_of_lt hNle hcase
        have : (tfP_H h : ℝ) ≤ N := by exact_mod_cast le_trans hrH hrN
        linarith
    · have hrN : 2 ^ s ≤ N := Nat.pow_log_le_self 2 (by omega)
      have hrpos : (0 : ℝ) < (2 ^ s : ℕ) := by positivity
      have hrle : ((2 ^ s : ℕ) : ℝ) ≤ 1 / t :=
        le_trans (by exact_mod_cast hrN) hNle
      have := one_div_le_one_div_of_le hrpos hrle
      rwa [one_div_one_div] at this
    · have hlt : N < 2 * 2 ^ s := by
        have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
        rw [← hs, pow_succ] at h1
        omega
      have hmin : min (h : ℝ) (1 / t) ≤ 1 / t := min_le_right _ _
      have hcast : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ s := by push_cast; ring
      have hNcast : (N : ℝ) + 1 ≤ 2 * ((2 ^ s : ℕ) : ℝ) := by
        have : N + 1 ≤ 2 * 2 ^ s := hlt
        exact_mod_cast this
      push_cast
      linarith [hmin, hNlt, hNcast]

/-! ## Signed representatives -/

/-- Signed representative of `a / d` in `(-1/2, 1/2]`. -/
private def tfP_srep (d a : ℕ) : ℤ := if 2 * a ≤ d then (a : ℤ) else (a : ℤ) - d

private lemma tfP_srep_abs {d a : ℕ} (ha : a ≤ d) :
    |(tfP_srep d a : ℝ)| = (min a (d - a) : ℕ) := by
  unfold tfP_srep
  by_cases h : 2 * a ≤ d
  · rw [ite_eq_left h]
    have hmin : min a (d - a) = a := min_eq_left (by omega)
    rw [hmin]
    push_cast
    exact abs_of_nonneg (by positivity)
  · rw [ite_eq_right h]
    have hmin : min a (d - a) = d - a := min_eq_right (by omega)
    rw [hmin]
    have e : (((a : ℤ) - (d : ℤ) : ℤ) : ℝ) = -((d - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub ha]
      push_cast
      ring
    rw [e, abs_neg]
    exact abs_of_nonneg (by positivity)

private lemma tfP_srep_abs_le {d a : ℕ} (ha : a ≤ d) :
    |(tfP_srep d a : ℝ)| ≤ (d : ℝ) / 2 := by
  rw [tfP_srep_abs ha]
  have h : 2 * min a (d - a) ≤ d := by omega
  have h' : (2 : ℝ) * (min a (d - a) : ℕ) ≤ d := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

private lemma tfP_srep_div {d a : ℕ} (hd : d ≠ 0) :
    ∃ ε : ℕ, ε ≤ 1 ∧ (tfP_srep d a : ℝ) / d = (a : ℝ) / d - ε := by
  unfold tfP_srep
  by_cases h : 2 * a ≤ d
  · rw [ite_eq_left h]
    exact ⟨0, by norm_num, by push_cast; ring⟩
  · rw [ite_eq_right h]
    refine ⟨1, by norm_num, ?_⟩
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    push_cast
    field_simp

private lemma tfP_srep_recover {d a : ℕ} (ha1 : 1 ≤ a) (had : a < d) :
    a = if 0 < tfP_srep d a then (tfP_srep d a).toNat
        else (tfP_srep d a + d).toNat := by
  unfold tfP_srep
  by_cases h : 2 * a ≤ d
  · rw [ite_eq_left h, if_pos (by exact_mod_cast ha1 : (0 : ℤ) < a)]
    simp
  · rw [ite_eq_right h, if_neg]
    · have e : (a : ℤ) - d + d = a := by ring
      rw [e]
      simp
    · push Not
      have : (a : ℤ) < d := by exact_mod_cast had
      omega

private lemma tfP_normCircle_eq {q d : ℕ} [NeZero q] (hdq : d ∣ q) (hd : 2 ≤ d)
    {x : ZMod q} (hx : den q x = d) :
    normCircle (zmodToCircle q x) =
      (min (tfP_rep q d x) (d - tfP_rep q d x) : ℕ) / (d : ℝ) := by
  obtain ⟨halt, -, -, hcirc⟩ := tfP_rep_spec hdq (by omega) hx
  haveI : NeZero d := ⟨by omega⟩
  have hcirc2 : zmodToCircle d ((tfP_rep q d x : ℕ) : ZMod d) =
      zmodToCircle q x := by
    rw [hcirc]
    unfold zmodToCircle
    rw [ZMod.val_natCast_of_lt halt]
  rw [← hcirc2, normCircle_eq_norm, norm_zmodToCircle]
  unfold dhalf
  rw [ZMod.val_natCast_of_lt halt]

/-! ## The spanning tree centred at `m` -/

private def tfP_tree (m : Fin 3) : SimpleGraph (Fin 3) where
  Adj i j := i ≠ j ∧ (i = m ∨ j = m)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma tfP_tree_adj {m i j : Fin 3} :
    (tfP_tree m).Adj i j ↔ i ≠ j ∧ (i = m ∨ j = m) := Iff.rfl

private lemma tfP_tree_isTree {j m l : Fin 3}
    (hjm : j ≠ m) (hjl : j ≠ l) (hml : m ≠ l)
    (hcover : ∀ i : Fin 3, i = j ∨ i = m ∨ i = l) :
    (tfP_tree m).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · haveI : Nonempty (Fin 3) := ⟨m⟩
    refine ⟨fun u v => ?_⟩
    by_cases hu : u = m
    · rw [hu]
      by_cases hv : v = m
      · rw [hv]
      · exact SimpleGraph.Adj.reachable ⟨Ne.symm hv, Or.inl rfl⟩
    · by_cases hv : v = m
      · rw [hv]
        exact SimpleGraph.Adj.reachable ⟨hu, Or.inr rfl⟩
      · exact (SimpleGraph.Adj.reachable (G := tfP_tree m) ⟨hu, Or.inr rfl⟩).trans
          (SimpleGraph.Adj.reachable ⟨Ne.symm hv, Or.inl rfl⟩)
  · have hedge : (tfP_tree m).edgeSet = {s(j, m), s(l, m)} := by
      ext e
      induction e using Sym2.inductionOn with
      | hf a b =>
        simp only [SimpleGraph.mem_edgeSet, tfP_tree_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨hab, ha | hb⟩
          · rcases hcover b with hb | hb | hb <;> rw [ha, hb]
            · left; exact Sym2.eq_swap
            · exact absurd rfl (by rwa [ha, hb] at hab)
            · right; exact Sym2.eq_swap
          · rcases hcover a with ha | ha | ha <;> rw [ha, hb]
            · left; rfl
            · exact absurd rfl (by rwa [ha, hb] at hab)
            · right; rfl
        · rintro (h | h)
          · obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.rel_iff.mp (Sym2.eq.mp h)
            · rw [h1, h2]; exact ⟨hjm, Or.inr rfl⟩
            · rw [h1, h2]; exact ⟨Ne.symm hjm, Or.inl rfl⟩
          · obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.rel_iff.mp (Sym2.eq.mp h)
            · rw [h1, h2]; exact ⟨Ne.symm hml, Or.inr rfl⟩
            · rw [h1, h2]; exact ⟨hml, Or.inl rfl⟩
    have hne : s(j, m) ≠ s(l, m) := by
      intro h
      obtain ⟨h1, -⟩ | ⟨h1, -⟩ := Sym2.rel_iff.mp (Sym2.eq.mp h)
      · exact hjl h1
      · exact hjm h1
    rw [hedge]
    have hcard : Nat.card ({s(j, m), s(l, m)} : Set (Sym2 (Fin 3))) = 2 := by
      rw [Nat.card_eq_fintype_card]
      simp [hne]
    rw [hcard]
    simp

/-! ## Case I: the box count for a shell -/

private lemma tfP_L_pos {qvec : Fin 3 → ℕ} (hq2 : ∀ i, 2 ≤ qvec i) :
    0 < L_vec qvec := by
  unfold L_vec
  apply Nat.pos_of_ne_zero
  rw [ne_eq, Finset.lcm_eq_zero_iff]
  push Not
  intro i _
  have := hq2 i
  omega

/-- Signed-representative map for a solution `x`. -/
private def tfP_bmap {q : ℕ} (qvec : Fin 3 → ℕ) (x : Fin 3 → ZMod q) (i : Fin 3) : ℤ :=
  tfP_srep (qvec i) (tfP_rep q (qvec i) (x i))

/-- The box of signed representatives with sum `c`. -/
private def tfP_box (qvec rvec : Fin 3 → ℕ) (c : ℝ) : Set (Fin 3 → ℤ) :=
  {a : Fin 3 → ℤ | (∀ i, |(a i : ℝ)| ≤ (qvec i : ℝ) / (rvec i : ℝ)) ∧
    ∑ i, (a i : ℝ) / (qvec i : ℝ) = c}

private lemma tfP_caseI_count {q h : ℕ} [NeZero q] (hh : 2 ≤ h)
    {qvec : Fin 3 → ℕ} (hqdvd : ∀ i, qvec i ∣ q) (hq2 : ∀ i, 2 ≤ qvec i)
    {j m l : Fin 3} (hjm : j ≠ m) (hjl : j ≠ l) (hml : m ≠ l)
    (hcover : ∀ i : Fin 3, i = j ∨ i = m ∨ i = l)
    (hcenter : ∀ l', l' ≠ m → 2 * h ≤ Nat.gcd (qvec m) (qvec l'))
    {rvec : Fin 3 → ℕ} (hrvec : ∀ i, rvec i ∈ tfP_Rset h) :
    (((Sol q qvec).filter
        (fun x => ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (rvec i : ℝ))).card : ℝ)
      ≤ 432 * (∏ i, (qvec i : ℝ) / (rvec i : ℝ)) *
          ((rvec j : ℝ) / (L_vec qvec : ℝ)) := by
  classical
  have hr2 : ∀ i, 2 ≤ rvec i := fun i => (tfP_Rset_bounds (hrvec i)).1
  have hrH : ∀ i, rvec i ≤ tfP_H h := fun i => (tfP_Rset_bounds (hrvec i)).2
  have hLpos : 0 < L_vec qvec := tfP_L_pos hq2
  have hqne : ∀ i, (qvec i : ℝ) ≠ 0 :=
    fun i => by exact_mod_cast (by have := hq2 i; omega : qvec i ≠ 0)
  have hrne : ∀ i, (rvec i : ℝ) ≠ 0 :=
    fun i => by exact_mod_cast (by have := hr2 i; omega : rvec i ≠ 0)
  -- The three boxes, via `cor_box`.
  have hcor : ∀ c : ℝ, ((tfP_box qvec rvec c).ncard : ℝ) ≤
      144 * (∏ i, (qvec i : ℝ) / (rvec i : ℝ)) *
        ((rvec j : ℝ) / (L_vec qvec : ℝ)) := by
    intro c
    have hedge : ∀ i j' : Fin 3, (tfP_tree m).Adj i j' →
        max ((qvec i : ℝ) / ((qvec i : ℝ) / (rvec i : ℝ)))
            ((qvec j' : ℝ) / ((qvec j' : ℝ) / (rvec j' : ℝ))) ≤
          (Nat.gcd (qvec i) (qvec j') : ℝ) := by
      intro i j' hadj
      obtain ⟨hij, ha | hb⟩ := hadj
      · rw [ha] at hij ⊢
        have h1 : (qvec m : ℝ) / ((qvec m : ℝ) / (rvec m : ℝ)) = rvec m := by
          field_simp [hqne m, hrne m]
        have h2 : (qvec j' : ℝ) / ((qvec j' : ℝ) / (rvec j' : ℝ)) = rvec j' := by
          field_simp [hqne j', hrne j']
        rw [h1, h2]
        have hgcd : 2 * h ≤ Nat.gcd (qvec m) (qvec j') := hcenter j' (Ne.symm hij)
        have hHle : tfP_H h ≤ 2 * h := tfP_H_le h hh
        have e1 : (rvec m : ℝ) ≤ Nat.gcd (qvec m) (qvec j') := by
          exact_mod_cast le_trans (hrH m) (le_trans hHle hgcd)
        have e2 : (rvec j' : ℝ) ≤ Nat.gcd (qvec m) (qvec j') := by
          exact_mod_cast le_trans (hrH j') (le_trans hHle hgcd)
        exact max_le e1 e2
      · rw [hb] at hij ⊢
        have h1 : (qvec i : ℝ) / ((qvec i : ℝ) / (rvec i : ℝ)) = rvec i := by
          field_simp [hqne i, hrne i]
        have h2 : (qvec m : ℝ) / ((qvec m : ℝ) / (rvec m : ℝ)) = rvec m := by
          field_simp [hqne m, hrne m]
        rw [h1, h2, Nat.gcd_comm (qvec i) (qvec m)]
        have hgcd : 2 * h ≤ Nat.gcd (qvec m) (qvec i) := hcenter i hij
        have hHle : tfP_H h ≤ 2 * h := tfP_H_le h hh
        have e1 : (rvec i : ℝ) ≤ Nat.gcd (qvec m) (qvec i) := by
          exact_mod_cast le_trans (hrH i) (le_trans hHle hgcd)
        have e2 : (rvec m : ℝ) ≤ Nat.gcd (qvec m) (qvec i) := by
          exact_mod_cast le_trans (hrH m) (le_trans hHle hgcd)
        exact max_le e1 e2
    have h := cor_box (k := 3) (by norm_num) qvec (fun i => by have := hq2 i; omega)
      (fun i => (qvec i : ℝ) / (rvec i : ℝ))
      (fun i => div_pos (by exact_mod_cast (by have := hq2 i; omega : 0 < qvec i))
        (by exact_mod_cast (by have := hr2 i; omega : 0 < rvec i))) (tfP_tree m)
      (tfP_tree_isTree hjm hjl hml hcover) hedge c
    have h144 : (4 * ((3 : ℕ) : ℝ)) ^ (3 - 1) = 144 := by norm_num
    rw [h144] at h
    refine le_trans h ?_
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun j' : Fin 3 => (qvec j' : ℝ) /
          (((qvec j' : ℝ) / (rvec j' : ℝ)) * (L_vec qvec : ℝ))) ≤
        (rvec j : ℝ) / (L_vec qvec : ℝ) := by
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ j)) ?_
      have hqj : (qvec j : ℝ) ≠ 0 := by
        exact_mod_cast (by have := hq2 j; omega : qvec j ≠ 0)
      have hrj : (rvec j : ℝ) ≠ 0 := by
        exact_mod_cast (by have := hr2 j; omega : rvec j ≠ 0)
      have hL : (L_vec qvec : ℝ) ≠ 0 := by exact_mod_cast hLpos.ne'
      apply le_of_eq
      field_simp
    have hprod_nonneg : 0 ≤ 144 * ∏ i, (qvec i : ℝ) / (rvec i : ℝ) := by
      apply mul_nonneg (by norm_num)
      apply Finset.prod_nonneg
      intro i _
      positivity
    exact mul_le_mul_of_nonneg_left hinf hprod_nonneg
  -- Signed-representative map into the union of the three boxes.
  have hmaps : ∀ x ∈ (Sol q qvec).filter
        (fun x => ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (rvec i : ℝ)),
      tfP_bmap qvec x ∈ tfP_box qvec rvec (-1) ∪ tfP_box qvec rvec 0 ∪ tfP_box qvec rvec 1 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hden, hsum⟩ := tfP_sol_facts hx.1
    have hbound : ∀ i, |(tfP_bmap qvec x i : ℝ)| ≤ (qvec i : ℝ) / (rvec i : ℝ) := by
      intro i
      obtain ⟨halt, -, -, -⟩ := tfP_rep_spec (hqdvd i) (by have := hq2 i; omega) (hden i)
      have hnorm := hx.2 i
      rw [tfP_normCircle_eq (hqdvd i) (hq2 i) (hden i)] at hnorm
      have hqi : (0 : ℝ) < qvec i := by exact_mod_cast (by have := hq2 i; omega)
      have hri : (0 : ℝ) < rvec i := by exact_mod_cast (by have := hr2 i; omega)
      have hmul := mul_le_mul_of_nonneg_left hnorm hqi.le
      have hcancel : (qvec i : ℝ) *
          ((min (tfP_rep q (qvec i) (x i)) (qvec i - tfP_rep q (qvec i) (x i)) : ℕ) /
            (qvec i : ℝ)) =
          (min (tfP_rep q (qvec i) (x i)) (qvec i - tfP_rep q (qvec i) (x i)) : ℕ) := by
        field_simp [hqne i]
      rw [hcancel] at hmul
      have habs : |(tfP_bmap qvec x i : ℝ)| =
          (min (tfP_rep q (qvec i) (x i)) (qvec i - tfP_rep q (qvec i) (x i)) : ℕ) :=
        tfP_srep_abs halt.le
      rw [habs]
      calc ((min (tfP_rep q (qvec i) (x i))
              (qvec i - tfP_rep q (qvec i) (x i)) : ℕ) : ℝ)
          ≤ (qvec i : ℝ) * (1 / (rvec i : ℝ)) := hmul
        _ = (qvec i : ℝ) / (rvec i : ℝ) := by ring
    -- The signed sum is an integer in `[-3/2, 3/2]`.
    have hε : ∀ i, ∃ ε : ℕ, ε ≤ 1 ∧
        (tfP_bmap qvec x i : ℝ) / (qvec i : ℝ) =
          (tfP_rep q (qvec i) (x i) : ℝ) / (qvec i : ℝ) - ε :=
      fun i => tfP_srep_div (by have := hq2 i; omega)
    choose ε hεle hεeq using hε
    have hsumval : q ∣ ∑ i, (x i).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [Nat.cast_sum] using hsum
    obtain ⟨k, hk⟩ := hsumval
    have hrepsum : ∑ i, (tfP_rep q (qvec i) (x i) : ℝ) / (qvec i : ℝ) = k := by
      have hterm : ∀ i, (tfP_rep q (qvec i) (x i) : ℝ) / (qvec i : ℝ) =
          ((x i).val : ℝ) / q := by
        intro i
        obtain ⟨halt, -, hval, -⟩ :=
          tfP_rep_spec (hqdvd i) (by have := hq2 i; omega) (hden i)
        have hq_eq : q = (q / qvec i) * qvec i := (Nat.div_mul_cancel (hqdvd i)).symm
        have h1 : ((x i).val : ℝ) =
            ((q / qvec i : ℕ) : ℝ) * (tfP_rep q (qvec i) (x i) : ℝ) := by
          rw [hval]; push_cast; ring
        have h2 : (q : ℝ) = ((q / qvec i : ℕ) : ℝ) * (qvec i : ℝ) := by
          exact_mod_cast hq_eq
        have hqd : ((q / qvec i : ℕ) : ℝ) ≠ 0 := by
          have hpos : 0 < q / qvec i :=
            Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (hqdvd i))
              (by have := hq2 i; omega)
          exact_mod_cast hpos.ne'
        have hqi : (qvec i : ℝ) ≠ 0 := by
          exact_mod_cast (by have := hq2 i; omega : qvec i ≠ 0)
        rw [h1, h2]
        field_simp [hqd, hqi]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_div]
      have hcast : ((∑ i, (x i).val : ℕ) : ℝ) = (q : ℝ) * k := by
        rw [hk]; push_cast; ring
      rw [Nat.cast_sum] at hcast
      rw [hcast]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
      field_simp [hqR]
    have hbsum : ∑ i, (tfP_bmap qvec x i : ℝ) / (qvec i : ℝ) =
        ((k : ℤ) - (ε j + ε m + ε l : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl (fun i _ => hεeq i), Finset.sum_sub_distrib, hrepsum,
        tfP_sum3 hjm hjl hml hcover (fun i => (ε i : ℝ))]
      push_cast
      ring
    have habs_sum : |∑ i, (tfP_bmap qvec x i : ℝ) / (qvec i : ℝ)| ≤ 3 / 2 := by
      rw [tfP_sum3 hjm hjl hml hcover]
      have hterm : ∀ i, |(tfP_bmap qvec x i : ℝ) / (qvec i : ℝ)| ≤ 1 / 2 := by
        intro i
        obtain ⟨halt, -, -, -⟩ :=
          tfP_rep_spec (hqdvd i) (by have := hq2 i; omega) (hden i)
        have hqi : (0 : ℝ) < qvec i := by exact_mod_cast (by have := hq2 i; omega)
        rw [abs_div, abs_of_pos hqi, div_le_iff₀ hqi]
        have hle := tfP_srep_abs_le (d := qvec i) (a := tfP_rep q (qvec i) (x i)) halt.le
        unfold tfP_bmap
        linarith
      calc |(tfP_bmap qvec x j : ℝ) / (qvec j : ℝ) + (tfP_bmap qvec x m : ℝ) / (qvec m : ℝ) +
              (tfP_bmap qvec x l : ℝ) / (qvec l : ℝ)|
          ≤ |(tfP_bmap qvec x j : ℝ) / (qvec j : ℝ)| + |(tfP_bmap qvec x m : ℝ) / (qvec m : ℝ)| +
              |(tfP_bmap qvec x l : ℝ) / (qvec l : ℝ)| := by
            refine le_trans (abs_add_le _ _) ?_
            have := abs_add_le ((tfP_bmap qvec x j : ℝ) / (qvec j : ℝ))
              ((tfP_bmap qvec x m : ℝ) / (qvec m : ℝ))
            linarith
        _ ≤ 1 / 2 + 1 / 2 + 1 / 2 :=
            add_le_add (add_le_add (hterm j) (hterm m)) (hterm l)
        _ = 3 / 2 := by norm_num
    set n : ℤ := (k : ℤ) - (ε j + ε m + ε l : ℕ) with hn_def
    have hbsum' : ∑ i, (tfP_bmap qvec x i : ℝ) / (qvec i : ℝ) = (n : ℝ) := by
      rw [hbsum, hn_def]
      push_cast
      ring
    have hn_abs : |(n : ℝ)| ≤ 3 / 2 := by rwa [← hbsum']
    have hn1 : -1 ≤ n := by
      by_contra hlt
      push Not at hlt
      have : (n : ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ -2)
      have := abs_le.mp hn_abs
      linarith
    have hn2 : n ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      have := abs_le.mp hn_abs
      linarith
    have hn_cases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    have hmem : ∀ c : ℝ, ∑ i, (tfP_bmap qvec x i : ℝ) / (qvec i : ℝ) = c → tfP_bmap qvec x ∈ tfP_box qvec rvec c :=
      fun c hc => ⟨hbound, hc⟩
    rcases hn_cases with hn | hn | hn
    · exact Or.inl (Or.inl (hmem (-1) (by rw [hbsum', hn]; norm_num)))
    · exact Or.inl (Or.inr (hmem 0 (by rw [hbsum', hn]; norm_num)))
    · exact Or.inr (hmem 1 (by rw [hbsum', hn]; norm_num))
  have hinj : Set.InjOn (tfP_bmap (q := q) qvec)
      ↑((Sol q qvec).filter
        (fun x => ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (rvec i : ℝ))) := by
    intro x hx y hy hxy
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    obtain ⟨hdenx, -⟩ := tfP_sol_facts hx.1
    obtain ⟨hdeny, -⟩ := tfP_sol_facts hy.1
    funext i
    have hbi : tfP_bmap qvec x i = tfP_bmap qvec y i := congrFun hxy i
    have hrepx : tfP_rep q (qvec i) (x i) =
        if 0 < tfP_bmap qvec x i then (tfP_bmap qvec x i).toNat else (tfP_bmap qvec x i + qvec i).toNat :=
      tfP_srep_recover (tfP_rep_pos (hqdvd i) (hq2 i) (hdenx i))
        (tfP_rep_spec (hqdvd i) (by have := hq2 i; omega) (hdenx i)).1
    have hrepy : tfP_rep q (qvec i) (y i) =
        if 0 < tfP_bmap qvec y i then (tfP_bmap qvec y i).toNat else (tfP_bmap qvec y i + qvec i).toNat :=
      tfP_srep_recover (tfP_rep_pos (hqdvd i) (hq2 i) (hdeny i))
        (tfP_rep_spec (hqdvd i) (by have := hq2 i; omega) (hdeny i)).1
    have hrep : tfP_rep q (qvec i) (x i) = tfP_rep q (qvec i) (y i) := by
      rw [hrepx, hrepy, hbi]
    have hvalx := (tfP_rep_spec (hqdvd i) (by have := hq2 i; omega) (hdenx i)).2.2.1
    have hvaly := (tfP_rep_spec (hqdvd i) (by have := hq2 i; omega) (hdeny i)).2.2.1
    have hval : (x i).val = (y i).val := by rw [hvalx, hvaly, hrep]
    rw [← ZMod.natCast_zmod_val (x i), ← ZMod.natCast_zmod_val (y i), hval]
  have hboxfin : ∀ c : ℝ, (tfP_box qvec rvec c).Finite := by
    intro c
    apply Set.Finite.subset
      (Finset.finite_toSet (Fintype.piFinset
        (fun i => Finset.Icc (-⌊(qvec i : ℝ) / (rvec i : ℝ)⌋)
          ⌊(qvec i : ℝ) / (rvec i : ℝ)⌋)))
    intro a ha
    rw [Fintype.coe_piFinset]
    intro i _
    obtain ⟨hbound, -⟩ := ha
    have hb := hbound i
    simp only [Finset.mem_coe, Finset.mem_Icc]
    constructor
    · have h1 : (-(a i) : ℝ) ≤ (qvec i : ℝ) / (rvec i : ℝ) := by
        have := neg_abs_le (a i : ℝ)
        push_cast
        linarith [abs_le.mp hb]
      have h2 : -(a i) ≤ ⌊(qvec i : ℝ) / (rvec i : ℝ)⌋ :=
        Int.le_floor.mpr (by exact_mod_cast h1)
      omega
    · exact Int.le_floor.mpr (by
        have := abs_le.mp hb
        exact_mod_cast this.2)
  have hcardle : ((Sol q qvec).filter
        (fun x => ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (rvec i : ℝ))).card ≤
      (tfP_box qvec rvec (-1) ∪ tfP_box qvec rvec 0 ∪ tfP_box qvec rvec 1).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn (tfP_bmap (q := q) qvec)
      (fun x hx => hmaps x (by simpa using hx)) hinj
      (((hboxfin (-1)).union (hboxfin 0)).union (hboxfin 1))
  have hunion : (tfP_box qvec rvec (-1) ∪ tfP_box qvec rvec 0 ∪ tfP_box qvec rvec 1).ncard ≤
      (tfP_box qvec rvec (-1)).ncard + (tfP_box qvec rvec 0).ncard + (tfP_box qvec rvec 1).ncard :=
    le_trans (Set.ncard_union_le _ _)
      (add_le_add (Set.ncard_union_le _ _) le_rfl)
  have hcast : (((Sol q qvec).filter
        (fun x => ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (rvec i : ℝ))).card : ℝ)
      ≤ ((tfP_box qvec rvec (-1)).ncard : ℝ) + ((tfP_box qvec rvec 0).ncard : ℝ) + ((tfP_box qvec rvec 1).ncard : ℝ) := by
    have h1 : (((Sol q qvec).filter
          (fun x => ∀ i, normCircle (zmodToCircle q (x i)) ≤
            1 / (rvec i : ℝ))).card : ℝ) ≤
        ((tfP_box qvec rvec (-1)).ncard + (tfP_box qvec rvec 0).ncard + (tfP_box qvec rvec 1).ncard : ℕ) := by
      exact_mod_cast le_trans hcardle hunion
    push_cast at h1
    exact h1
  have hc1 := hcor (-1)
  have hc2 := hcor 0
  have hc3 := hcor 1
  linarith

private lemma tfP_shell_bound {q h : ℕ} [NeZero q] (hh : 2 ≤ h)
    {qvec : Fin 3 → ℕ} (hq2 : ∀ i, 2 ≤ qvec i) :
    S_weight q h qvec ≤ 8 * ∑ rvec ∈ Fintype.piFinset (fun _ : Fin 3 => tfP_Rset h),
      (∏ i, (rvec i : ℝ)) *
        (((Sol q qvec).filter
          (fun x => ∀ i, normCircle (zmodToCircle q (x i)) ≤
            1 / (rvec i : ℝ))).card : ℝ) := by
  classical
  have hpoint : ∀ x ∈ Sol q qvec,
      ∏ i, F_weight h (zmodToCircle q (x i)) ≤
        8 * ∑ rvec ∈ Fintype.piFinset (fun _ : Fin 3 => tfP_Rset h),
          (∏ i, (rvec i : ℝ)) *
            (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (rvec i : ℝ)
             then 1 else 0) := by
    intro x hx
    obtain ⟨hden, -⟩ := tfP_sol_facts hx
    have ht0 : ∀ i, 0 < normCircle (zmodToCircle q (x i)) := by
      intro i
      have hxi : x i ≠ 0 := by
        intro h0
        have hdeni := hden i
        rw [h0, (den_eq_one_iff_eq_zero (0 : ZMod q)).mpr rfl] at hdeni
        have := hq2 i
        omega
      rw [normCircle_eq_norm, norm_zmodToCircle]
      have h1 : 1 ≤ dhalf q (x i) := dhalf_pos hxi
      have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      positivity
    have ht1 : ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / 2 := by
      intro i
      rw [normCircle_eq_norm]
      exact norm_le_half _
    have hex : ∀ i, ∃ r ∈ tfP_Rset h,
        normCircle (zmodToCircle q (x i)) ≤ 1 / (r : ℝ) ∧
          min (h : ℝ) (1 / normCircle (zmodToCircle q (x i))) ≤ 2 * r :=
      fun i => tfP_exists_shell hh (ht0 i) (ht1 i)
    choose rvec hrmem hrt hrmin using hex
    have hF : ∀ i, F_weight h (zmodToCircle q (x i)) ≤ 2 * (rvec i : ℝ) := by
      intro i
      rw [F_eq_of_ne (ne_of_gt (ht0 i))]
      exact hrmin i
    have hprod : ∏ i, F_weight h (zmodToCircle q (x i)) ≤
        8 * ∏ i, (rvec i : ℝ) := by
      calc ∏ i, F_weight h (zmodToCircle q (x i))
          ≤ ∏ i, (2 * (rvec i : ℝ)) :=
            Finset.prod_le_prod₀ (fun i _ => F_nonneg h _) (fun i _ => hF i)
        _ = 8 * ∏ i, (rvec i : ℝ) := by
            rw [Finset.prod_mul_distrib]
            norm_num
    refine le_trans hprod ?_
    have hsingle : (∏ i, (rvec i : ℝ)) *
          (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (rvec i : ℝ)
           then 1 else 0) ≤
        ∑ rvec' ∈ Fintype.piFinset (fun _ : Fin 3 => tfP_Rset h),
          (∏ i, (rvec' i : ℝ)) *
            (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (rvec' i : ℝ)
             then 1 else 0) := by
      apply Finset.single_le_sum (f := fun rvec' : Fin 3 → ℕ =>
        (∏ i, (rvec' i : ℝ)) *
          (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (rvec' i : ℝ)
           then 1 else 0))
      · intro rvec' _
        apply mul_nonneg
        · apply Finset.prod_nonneg
          intro i _
          positivity
        · split_ifs <;> norm_num
      · rw [Fintype.mem_piFinset]
        exact hrmem
    have hif : (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (rvec i : ℝ)
        then (1 : ℝ) else 0) = 1 := ite_eq_left hrt
    calc 8 * ∏ i, (rvec i : ℝ)
        = 8 * ((∏ i, (rvec i : ℝ)) *
            (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (rvec i : ℝ)
             then 1 else 0)) := by rw [hif]; ring
      _ ≤ 8 * ∑ rvec' ∈ Fintype.piFinset (fun _ : Fin 3 => tfP_Rset h),
            (∏ i, (rvec' i : ℝ)) *
              (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (rvec' i : ℝ)
               then 1 else 0) :=
          mul_le_mul_of_nonneg_left hsingle (by norm_num)
  unfold S_weight
  refine le_trans (Finset.sum_le_sum hpoint) ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro rvec _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by
    apply Finset.prod_nonneg
    intro i _
    positivity)
  rw [← Finset.sum_filter]
  simp

private lemma tfP_caseI_term {q h : ℕ} [NeZero q] (hh : 2 ≤ h)
    {qvec : Fin 3 → ℕ} (hqdvd : ∀ i, qvec i ∣ q) (hq2 : ∀ i, 2 ≤ qvec i)
    {j m l : Fin 3} (hjm : j ≠ m) (hjl : j ≠ l) (hml : m ≠ l)
    (hcover : ∀ i : Fin 3, i = j ∨ i = m ∨ i = l)
    (hcenter : ∀ l', l' ≠ m → 2 * h ≤ Nat.gcd (qvec m) (qvec l')) :
    lambda_vec qvec * S_weight q h qvec ≤
      186624 * (h : ℝ) * (1 + Real.log h) ^ 3 *
        ((∏ i, (qvec i : ℝ) / (Nat.totient (qvec i) : ℝ)) / (L_vec qvec : ℝ)) := by
  classical
  have hlogh : 0 ≤ Real.log h :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
  have hLpos : 0 < L_vec qvec := tfP_L_pos hq2
  have hLne : (L_vec qvec : ℝ) ≠ 0 := by exact_mod_cast hLpos.ne'
  -- Per-shell estimate.
  have hshell : ∀ rvec ∈ Fintype.piFinset (fun _ : Fin 3 => tfP_Rset h),
      (∏ i, (rvec i : ℝ)) *
          (((Sol q qvec).filter
            (fun x => ∀ i, normCircle (zmodToCircle q (x i)) ≤
              1 / (rvec i : ℝ))).card : ℝ) ≤
        432 * ((∏ i, (qvec i : ℝ)) / (L_vec qvec : ℝ)) * (rvec j : ℝ) := by
    intro rvec hrvec
    rw [Fintype.mem_piFinset] at hrvec
    have hcount := tfP_caseI_count hh hqdvd hq2 hjm hjl hml hcover hcenter hrvec
    have hrpos : ∀ i, (0 : ℝ) < rvec i := by
      intro i
      have := (tfP_Rset_bounds (hrvec i)).1
      exact_mod_cast (by omega : 0 < rvec i)
    have hprod_r_nonneg : 0 ≤ ∏ i, (rvec i : ℝ) :=
      Finset.prod_nonneg (fun i _ => (hrpos i).le)
    have hmul := mul_le_mul_of_nonneg_left hcount hprod_r_nonneg
    refine le_trans hmul (le_of_eq ?_)
    rw [Finset.prod_div_distrib]
    have hprod_r_ne : (∏ i, (rvec i : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => (hrpos i).ne')
    field_simp [hprod_r_ne, hLne]
  -- Sum of shell radii.
  have hsum_r : ∑ rvec ∈ Fintype.piFinset (fun _ : Fin 3 => tfP_Rset h),
        (rvec j : ℝ) ≤ 54 * (h : ℝ) * (1 + Real.log h) ^ 3 := by
    have hcard : (Fintype.piFinset (fun _ : Fin 3 => tfP_Rset h)).card =
        (tfP_Rset h).card ^ 3 := by
      rw [Fintype.card_piFinset]
      simp
    have hle : ∑ rvec ∈ Fintype.piFinset (fun _ : Fin 3 => tfP_Rset h),
          (rvec j : ℝ) ≤
        ((Fintype.piFinset (fun _ : Fin 3 => tfP_Rset h)).card : ℝ) * (tfP_H h : ℝ) := by
      have h1 : ∑ rvec ∈ Fintype.piFinset (fun _ : Fin 3 => tfP_Rset h),
            (rvec j : ℝ) ≤
          ∑ _rvec ∈ Fintype.piFinset (fun _ : Fin 3 => tfP_Rset h), (tfP_H h : ℝ) := by
        apply Finset.sum_le_sum
        intro rvec hrvec
        rw [Fintype.mem_piFinset] at hrvec
        exact_mod_cast (tfP_Rset_bounds (hrvec j)).2
      refine le_trans h1 (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans hle ?_
    rw [hcard]
    have hcard_le := tfP_Rset_card_le h hh
    have hH_le : (tfP_H h : ℝ) ≤ 2 * h := by
      exact_mod_cast tfP_H_le h hh
    have hpow_le : (((tfP_Rset h).card : ℝ)) ^ 3 ≤ (3 * (1 + Real.log h)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hcard_le 3
    have hmul := mul_le_mul hpow_le hH_le (by positivity)
      (by positivity : (0 : ℝ) ≤ (3 * (1 + Real.log h)) ^ 3)
    refine le_trans (by exact_mod_cast hmul) (le_of_eq ?_)
    push_cast
    ring
  have hS : S_weight q h qvec ≤
      8 * (432 * ((∏ i, (qvec i : ℝ)) / (L_vec qvec : ℝ)) *
        (54 * (h : ℝ) * (1 + Real.log h) ^ 3)) := by
    refine le_trans (tfP_shell_bound hh hq2) ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans (Finset.sum_le_sum hshell) ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left hsum_r
    positivity
  have hlam : lambda_vec qvec * (∏ i, (qvec i : ℝ)) =
      ∏ i, (qvec i : ℝ) / (Nat.totient (qvec i) : ℝ) := by
    unfold lambda_vec
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one]
    ring
  have hmul := mul_le_mul_of_nonneg_left hS (tfP_lambda_nonneg qvec)
  refine le_trans hmul (le_of_eq ?_)
  have heq : lambda_vec qvec *
        (8 * (432 * ((∏ i, (qvec i : ℝ)) / (L_vec qvec : ℝ)) *
          (54 * (h : ℝ) * (1 + Real.log h) ^ 3))) =
      186624 * (h : ℝ) * (1 + Real.log h) ^ 3 *
        ((lambda_vec qvec * ∏ i, (qvec i : ℝ)) / (L_vec qvec : ℝ)) := by
    field_simp
    ring
  rw [heq, hlam]

private lemma tfP_caseI_sum {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hqsf : Squarefree q) (hh : 2 ≤ h)
    {j m l : Fin 3} (hjm : j ≠ m) (hjl : j ≠ l) (hml : m ≠ l)
    (hcover : ∀ i : Fin 3, i = j ∨ i = m ∨ i = l) :
    ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧
          ∀ l', l' ≠ m → 2 * h ≤ Nat.gcd (qvec m) (qvec l')),
      lambda_vec qvec * S_weight q h qvec ≤
      186624 * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32 := by
  classical
  have hlogh : 0 ≤ Real.log h :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
  have hterm : ∀ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧
          ∀ l', l' ≠ m → 2 * h ≤ Nat.gcd (qvec m) (qvec l')),
      lambda_vec qvec * S_weight q h qvec ≤
        (186624 * (h : ℝ) * (1 + Real.log h) ^ 3) *
          ((∏ i, (qvec i : ℝ) / (Nat.totient (qvec i) : ℝ)) /
            (L_vec qvec : ℝ)) := by
    intro qvec hqvec
    rw [Finset.mem_filter] at hqvec
    have hfact := tfP_qvec_facts hqsf hqvec.1
    have h := tfP_caseI_term hh (fun i => (hfact i).1) (fun i => (hfact i).2.1)
      hjm hjl hml hcover hqvec.2.2
    refine le_trans h (le_of_eq ?_)
    ring
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  have heuler : ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧
          ∀ l', l' ≠ m → 2 * h ≤ Nat.gcd (qvec m) (qvec l')),
      (∏ i, (qvec i : ℝ) / (Nat.totient (qvec i) : ℝ)) / (L_vec qvec : ℝ) ≤
      (P q) ^ 32 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
      ((lem_euler hq1 hqsf).2.2.2.1.2)
    · intro qvec hqvec
      rw [Finset.mem_filter] at hqvec ⊢
      refine ⟨?_, hqvec.2.1⟩
      rw [Fintype.mem_piFinset] at hqvec ⊢
      intro i
      exact Finset.mem_of_mem_erase (hqvec.1 i)
    · intro qvec _ _
      apply div_nonneg _ (by positivity)
      apply Finset.prod_nonneg
      intro i _
      positivity
  have hC_nonneg : 0 ≤ 186624 * (h : ℝ) * (1 + Real.log h) ^ 3 := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left heuler hC_nonneg) ?_
  have hpow : (1 + Real.log h) ^ 3 ≤ (1 + Real.log h) ^ 16 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hP_nonneg : 0 ≤ (P q) ^ 32 := by positivity
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 186624 * h)) hP_nonneg
  refine le_trans (le_of_eq ?_) (le_trans hmul (le_of_eq ?_)) <;> ring

/-! ## Case II: isolated vertex structure -/

private lemma tfP_isolated_facts {q h : ℕ} [NeZero q] (hqsf : Squarefree q)
    {qvec : Fin 3 → ℕ} (hqdvd : ∀ i, qvec i ∣ q) (hq2 : ∀ i, 2 ≤ qvec i)
    (hqsqf : ∀ i, Squarefree (qvec i)) (hadm : Admissible qvec)
    {i₀ j l : Fin 3} (hi₀j : i₀ ≠ j) (hi₀l : i₀ ≠ l) (hjl : j ≠ l)
    (hcover : ∀ k : Fin 3, k = i₀ ∨ k = j ∨ k = l)
    (hiso : ∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) :
    Nat.gcd (qvec i₀) (qvec j) < 2 * h ∧ Nat.gcd (qvec i₀) (qvec l) < 2 * h ∧
    1 ≤ Nat.gcd (qvec i₀) (qvec j) ∧ 1 ≤ Nat.gcd (qvec i₀) (qvec l) ∧
    1 ≤ qvec j / Nat.gcd (qvec i₀) (qvec j) ∧
    qvec j = (qvec j / Nat.gcd (qvec i₀) (qvec j)) * Nat.gcd (qvec i₀) (qvec j) ∧
    qvec l = (qvec j / Nat.gcd (qvec i₀) (qvec j)) * Nat.gcd (qvec i₀) (qvec l) ∧
    Nat.Coprime (qvec j / Nat.gcd (qvec i₀) (qvec j))
      (Nat.gcd (qvec i₀) (qvec j)) ∧
    Nat.Coprime (qvec j / Nat.gcd (qvec i₀) (qvec j))
      (Nat.gcd (qvec i₀) (qvec l)) ∧
    qvec i₀ ∣ Nat.gcd (qvec i₀) (qvec j) * Nat.gcd (qvec i₀) (qvec l) ∧
    qvec j / Nat.gcd (qvec i₀) (qvec j) ∣ q ∧
    Nat.gcd (qvec i₀) (qvec j) ∣ q ∧ Nat.gcd (qvec i₀) (qvec l) ∣ q ∧
    (∀ p, p.Prime → (p ∣ qvec j / Nat.gcd (qvec i₀) (qvec j) ↔
      p ∣ qvec j ∧ ¬ p ∣ qvec i₀)) ∧
    (∀ p, p.Prime → (p ∣ qvec j / Nat.gcd (qvec i₀) (qvec j) ↔
      p ∣ qvec l ∧ ¬ p ∣ qvec i₀)) := by
  classical
  set γj := Nat.gcd (qvec i₀) (qvec j) with hγj_def
  set γl := Nat.gcd (qvec i₀) (qvec l) with hγl_def
  set g := qvec j / γj with hg_def
  have hγj_dvd_i₀ : γj ∣ qvec i₀ := Nat.gcd_dvd_left _ _
  have hγj_dvd_j : γj ∣ qvec j := Nat.gcd_dvd_right _ _
  have hγl_dvd_i₀ : γl ∣ qvec i₀ := Nat.gcd_dvd_left _ _
  have hγl_dvd_l : γl ∣ qvec l := Nat.gcd_dvd_right _ _
  have hγj_pos : 1 ≤ γj :=
    Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hγj_dvd_j
      have := hq2 j
      have : qvec j = 0 := zero_dvd_iff.mp hγj_dvd_j
      omega)
  have hγl_pos : 1 ≤ γl :=
    Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hγl_dvd_l
      have := hq2 l
      have : qvec l = 0 := zero_dvd_iff.mp hγl_dvd_l
      omega)
  have hg_dvd_j : g ∣ qvec j := Nat.div_dvd_of_dvd hγj_dvd_j
  have hg_pos : 1 ≤ g :=
    Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hg_dvd_j
      have := hq2 j
      have : qvec j = 0 := zero_dvd_iff.mp hg_dvd_j
      omega)
  have hqj_eq : qvec j = g * γj := by
    rw [hg_def, Nat.div_mul_cancel hγj_dvd_j]
  -- Prime divisors of `g`.
  have hprime_j : ∀ p, p.Prime → (p ∣ g ↔ p ∣ qvec j ∧ ¬ p ∣ qvec i₀) := by
    intro p hp
    constructor
    · intro hpg
      refine ⟨hpg.trans hg_dvd_j, fun hpi₀ => ?_⟩
      have hpγj : p ∣ γj := Nat.dvd_gcd hpi₀ (hpg.trans hg_dvd_j)
      have hpp : p * p ∣ qvec j := by
        rw [hqj_eq]
        exact mul_dvd_mul hpg hpγj
      exact hp.not_isUnit ((hqsqf j) p hpp)
    · rintro ⟨hpj, hpi₀⟩
      have h1 : p ∣ γj * g := by rw [mul_comm γj g, ← hqj_eq]; exact hpj
      rcases (Nat.Prime.dvd_mul hp).mp h1 with hpγj | hpg
      · exact absurd (hpγj.trans hγj_dvd_i₀) hpi₀
      · exact hpg
  have hcover_j : ∀ k : Fin 3, k = j ∨ k = i₀ ∨ k = l := by
    intro k
    rcases hcover k with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hcover_l : ∀ k : Fin 3, k = l ∨ k = i₀ ∨ k = j := by
    intro k
    rcases hcover k with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  have hprime_l : ∀ p, p.Prime → (p ∣ g ↔ p ∣ qvec l ∧ ¬ p ∣ qvec i₀) := by
    intro p hp
    constructor
    · intro hpg
      obtain ⟨hpj, hpi₀⟩ := (hprime_j p hp).mp hpg
      refine ⟨?_, hpi₀⟩
      exact tfP_adm_prime_dvd_other (fun i => by have := hq2 i; omega) hadm
        (Ne.symm hi₀j) hjl hi₀l hcover_j hp hpj hpi₀
    · rintro ⟨hpl, hpi₀⟩
      have hpj : p ∣ qvec j :=
        tfP_adm_prime_dvd_other (fun i => by have := hq2 i; omega) hadm
          (Ne.symm hi₀l) (Ne.symm hjl) hi₀j hcover_l hp hpl hpi₀
      exact (hprime_j p hp).mpr ⟨hpj, hpi₀⟩
  have hprime_div_l : ∀ p, p.Prime →
      (p ∣ qvec l / γl ↔ p ∣ qvec l ∧ ¬ p ∣ qvec i₀) := by
    intro p hp
    have hql_eq : qvec l = (qvec l / γl) * γl := by
      rw [Nat.div_mul_cancel hγl_dvd_l]
    constructor
    · intro hpd
      refine ⟨hpd.trans (Nat.div_dvd_of_dvd hγl_dvd_l), fun hpi₀ => ?_⟩
      have hpγl : p ∣ γl := Nat.dvd_gcd hpi₀ (hpd.trans (Nat.div_dvd_of_dvd hγl_dvd_l))
      have hpp : p * p ∣ qvec l := by
        rw [hql_eq]
        exact mul_dvd_mul hpd hpγl
      exact hp.not_isUnit ((hqsqf l) p hpp)
    · rintro ⟨hpl, hpi₀⟩
      have h1 : p ∣ γl * (qvec l / γl) := by rw [mul_comm γl (qvec l / γl), ← hql_eq]; exact hpl
      rcases (Nat.Prime.dvd_mul hp).mp h1 with hpγl | hpd
      · exact absurd (hpγl.trans hγl_dvd_i₀) hpi₀
      · exact hpd
  have hg_eq_div_l : g = qvec l / γl := by
    have hg_sq : Squarefree g := hqsf.squarefree_of_dvd (hg_dvd_j.trans (hqdvd j))
    have hdiv_sq : Squarefree (qvec l / γl) :=
      hqsf.squarefree_of_dvd ((Nat.div_dvd_of_dvd hγl_dvd_l).trans (hqdvd l))
    rw [Nat.Squarefree.ext_iff hg_sq hdiv_sq]
    intro p hp
    rw [hprime_l p hp, hprime_div_l p hp]
  have hql_eq : qvec l = g * γl := by
    rw [hg_eq_div_l, Nat.div_mul_cancel hγl_dvd_l]
  have hcop_j : Nat.Coprime g γj := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpg : p ∣ g := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpγj : p ∣ γj := hpd.trans (Nat.gcd_dvd_right _ _)
    exact ((hprime_j p hp).mp hpg).2 (hpγj.trans hγj_dvd_i₀)
  have hcop_l : Nat.Coprime g γl := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpg : p ∣ g := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpγl : p ∣ γl := hpd.trans (Nat.gcd_dvd_right _ _)
    exact ((hprime_l p hp).mp hpg).2 (hpγl.trans hγl_dvd_i₀)
  have hi₀_dvd : qvec i₀ ∣ γj * γl := by
    apply tfP_dvd_of_primeFactors_subset (hqsqf i₀)
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    obtain ⟨hp_prime, hpi₀, -⟩ := hp
    have hor : p ∣ qvec j ∨ p ∣ qvec l :=
      tfP_adm_prime_dvd_or (fun i => by have := hq2 i; omega) hadm
        hi₀j hi₀l hjl hcover hp_prime hpi₀
    refine ⟨hp_prime, ?_, by positivity⟩
    rcases hor with hpj | hpl
    · exact (Nat.dvd_gcd hpi₀ hpj).mul_right γl
    · exact (Nat.dvd_gcd hpi₀ hpl).mul_left γj
  exact ⟨hiso j (Ne.symm hi₀j), hiso l (Ne.symm hi₀l), hγj_pos, hγl_pos, hg_pos,
    hqj_eq, hql_eq, hcop_j, hcop_l, hi₀_dvd, hg_dvd_j.trans (hqdvd j),
    hγj_dvd_i₀.trans (hqdvd i₀), hγl_dvd_i₀.trans (hqdvd i₀), hprime_j, hprime_l⟩

private lemma tfP_rep_sum_den {q : ℕ} [NeZero q] {qvec : Fin 3 → ℕ}
    (hqdvd : ∀ i, qvec i ∣ q) (hq2 : ∀ i, 2 ≤ qvec i)
    {x : Fin 3 → ZMod q} (hx : x ∈ Sol q qvec) :
    (∑ i, (tfP_rep q (qvec i) (x i) : ℚ) / (qvec i : ℚ)).den = 1 := by
  obtain ⟨hden, hsum⟩ := tfP_sol_facts hx
  have hsumval : q ∣ ∑ i, (x i).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [Nat.cast_sum] using hsum
  obtain ⟨k, hk⟩ := hsumval
  have hterm : ∀ i, (tfP_rep q (qvec i) (x i) : ℚ) / (qvec i : ℚ) =
      ((x i).val : ℚ) / q := by
    intro i
    obtain ⟨-, -, hval, -⟩ :=
      tfP_rep_spec (hqdvd i) (by have := hq2 i; omega) (hden i)
    have hq_eq : q = (q / qvec i) * qvec i := (Nat.div_mul_cancel (hqdvd i)).symm
    have h1 : ((x i).val : ℚ) =
        ((q / qvec i : ℕ) : ℚ) * (tfP_rep q (qvec i) (x i) : ℚ) := by
      rw [hval]; push_cast; ring
    have h2 : (q : ℚ) = ((q / qvec i : ℕ) : ℚ) * (qvec i : ℚ) := by
      exact_mod_cast hq_eq
    have hqd : ((q / qvec i : ℕ) : ℚ) ≠ 0 := by
      have hpos : 0 < q / qvec i :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (hqdvd i))
          (by have := hq2 i; omega)
      exact_mod_cast hpos.ne'
    have hqi : (qvec i : ℚ) ≠ 0 := by
      exact_mod_cast (by have := hq2 i; omega : qvec i ≠ 0)
    rw [h1, h2]
    field_simp [hqd, hqi]
  have hsum_eq : ∑ i, (tfP_rep q (qvec i) (x i) : ℚ) / (qvec i : ℚ) = k := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_div]
    have hcast : ((∑ i, (x i).val : ℕ) : ℚ) = (q : ℚ) * k := by
      rw [hk]; push_cast; ring
    rw [Nat.cast_sum] at hcast
    rw [hcast]
    have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
    field_simp [hqQ]
  rw [hsum_eq]
  exact Rat.den_natCast k

private lemma tfP_isolated_small {q h : ℕ} [NeZero q] (hqsf : Squarefree q)
    {i₀ j l : Fin 3} (hi₀j : i₀ ≠ j) (hi₀l : i₀ ≠ l) (hjl : j ≠ l)
    (hcover : ∀ k : Fin 3, k = i₀ ∨ k = j ∨ k = l) :
    ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧
          (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) ∧
          ¬ h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)),
      lambda_vec qvec * S_weight q h qvec ≤
      U3_flat h ((4 * h ^ 2 : ℕ) : ℝ) := by
  classical
  have hLHS : ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧
          (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) ∧
          ¬ h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)),
      lambda_vec qvec * S_weight q h qvec =
      ∑ t ∈ ((Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧
            (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) ∧
            ¬ h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j))).sigma
          (fun qvec => Sol q qvec),
        lambda_vec t.1 * ∏ i, F_weight h (zmodToCircle q (t.2 i)) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro qvec _
    unfold S_weight
    rw [Finset.mul_sum]
  have hRHS : U3_flat h ((4 * h ^ 2 : ℕ) : ℝ) =
      ∑ t ∈ (Fintype.piFinset
          (fun _ : Fin 3 => (Finset.Icc 2 (4 * h ^ 2)).filter Squarefree)).sigma
          (fun qvec => (Fintype.piFinset (fun i : Fin 3 =>
            (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
            (fun a => (∑ i : Fin 3, (a i : ℚ) / (qvec i : ℚ)).den = 1)),
        lambda_vec t.1 *
          ∏ i, F_weight h (((t.2 i : ℝ) / (t.1 i : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    unfold U3_flat
    rw [Nat.floor_natCast, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro qvec _
    rw [Finset.mul_sum]
  rw [hLHS, hRHS]
  apply Finset.sum_le_sum_of_injOn
    (fun t : Sigma (fun qvec : Fin 3 → ℕ => Fin 3 → ZMod q) =>
      (⟨t.1, fun i => tfP_rep q (t.1 i) (t.2 i)⟩ :
        Sigma (fun _ : Fin 3 → ℕ => Fin 3 → ℕ)))
  · -- Injectivity.
    intro t ht s hs hts
    rw [Finset.coe_sigma, Set.mem_ofPred_eq] at ht hs
    obtain ⟨qvec, x⟩ := t
    obtain ⟨qvec', y⟩ := s
    have hq : qvec = qvec' := congrArg Sigma.fst hts
    subst hq
    have ha : (fun i => tfP_rep q (qvec i) (x i)) =
        (fun i => tfP_rep q (qvec i) (y i)) := congrArg Sigma.snd hts
    have hfact := tfP_qvec_facts hqsf (Finset.mem_filter.mp ht.1).1
    obtain ⟨hdenx, -⟩ := tfP_sol_facts ht.2
    obtain ⟨hdeny, -⟩ := tfP_sol_facts hs.2
    have hxy : x = y := by
      funext i
      have hrep : tfP_rep q (qvec i) (x i) = tfP_rep q (qvec i) (y i) :=
        congrFun ha i
      have hvalx := (tfP_rep_spec (hfact i).1
        (by have := (hfact i).2.1; omega) (hdenx i)).2.2.1
      have hvaly := (tfP_rep_spec (hfact i).1
        (by have := (hfact i).2.1; omega) (hdeny i)).2.2.1
      have hval : (x i).val = (y i).val := by rw [hvalx, hvaly, hrep]
      rw [← ZMod.natCast_zmod_val (x i), ← ZMod.natCast_zmod_val (y i), hval]
    rw [hxy]
  · -- Maps into.
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [Finset.mem_sigma] at ht ⊢
    obtain ⟨ht1, ht2⟩ := ht
    rw [Finset.mem_filter] at ht1
    obtain ⟨ht1mem, hadm, hiso, hglt⟩ := ht1
    have hfact := tfP_qvec_facts hqsf ht1mem
    have hqdvd : ∀ i, t.1 i ∣ q := fun i => (hfact i).1
    have hq2 : ∀ i, 2 ≤ t.1 i := fun i => (hfact i).2.1
    have hqsqf : ∀ i, Squarefree (t.1 i) := fun i => (hfact i).2.2
    obtain ⟨hγjlt, hγllt, hγj1, hγl1, hg1, hqj_eq, hql_eq, -, -, hi₀_dvd,
      -, -, -, -, -⟩ :=
      tfP_isolated_facts hqsf hqdvd hq2 hqsqf hadm hi₀j hi₀l hjl hcover hiso
    have hg_lt : t.1 j / Nat.gcd (t.1 i₀) (t.1 j) < h := by omega
    have hbound : ∀ i, t.1 i < 4 * h ^ 2 := by
      intro i
      rcases hcover i with hi | hi | hi <;> rw [hi]
      · calc t.1 i₀ ≤ Nat.gcd (t.1 i₀) (t.1 j) * Nat.gcd (t.1 i₀) (t.1 l) :=
              Nat.le_of_dvd (Nat.mul_pos hγj1 hγl1) hi₀_dvd
          _ < (2 * h) * (2 * h) := mul_lt_mul'' hγjlt hγllt (Nat.zero_le _) (Nat.zero_le _)
          _ = 4 * h ^ 2 := by ring
      · calc t.1 j = (t.1 j / Nat.gcd (t.1 i₀) (t.1 j)) *
                Nat.gcd (t.1 i₀) (t.1 j) := hqj_eq
          _ < h * (2 * h) := mul_lt_mul'' hg_lt hγjlt (Nat.zero_le _) (Nat.zero_le _)
          _ ≤ 4 * h ^ 2 := by nlinarith [sq_nonneg (h : ℤ)]
      · calc t.1 l = (t.1 j / Nat.gcd (t.1 i₀) (t.1 j)) *
                Nat.gcd (t.1 i₀) (t.1 l) := hql_eq
          _ < h * (2 * h) := mul_lt_mul'' hg_lt hγllt (Nat.zero_le _) (Nat.zero_le _)
          _ ≤ 4 * h ^ 2 := by nlinarith [sq_nonneg (h : ℤ)]
    obtain ⟨hden, -⟩ := tfP_sol_facts ht2
    constructor
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hq2 i, (hbound i).le⟩, hqsqf i⟩
    · rw [Finset.mem_filter]
      constructor
      · rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_filter, Finset.mem_Icc]
        obtain ⟨halt, hcop, -, -⟩ :=
          tfP_rep_spec (hqdvd i) (by have := hq2 i; omega) (hden i)
        exact ⟨⟨tfP_rep_pos (hqdvd i) (hq2 i) (hden i), halt.le⟩, hcop⟩
      · exact tfP_rep_sum_den hqdvd hq2 ht2
  · -- Weight equality.
    intro t ht
    rw [Finset.mem_sigma] at ht
    have hfact := tfP_qvec_facts hqsf (Finset.mem_filter.mp ht.1).1
    obtain ⟨hden, -⟩ := tfP_sol_facts ht.2
    apply le_of_eq
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [(tfP_rep_spec (hfact i).1 (by have := (hfact i).2.1; omega) (hden i)).2.2.2]
  · -- Off-image nonnegativity.
    intro s _ _
    apply mul_nonneg (tfP_lambda_nonneg s.1)
    apply Finset.prod_nonneg
    intro i _
    exact F_nonneg h _

/-- The `g`-component of a solution, as in `lem_dec`. -/
private def tfP_alpha {q : ℕ} (g : ℕ) (x : Fin 3 → ZMod q) (i : Fin 3) : ZMod q :=
  ∑ p ∈ g.primeFactors, primeComp q p (x i)

/-- The complementary component `y = x - α`. -/
private def tfP_y {q : ℕ} (g : ℕ) (x : Fin 3 → ZMod q) (i : Fin 3) : ZMod q :=
  x i - tfP_alpha g x i

/-- Triples `(x₀, yj, yl)` with `yj + yl = -x₀` and prescribed denominators. -/
private def tfP_T (q q₀ γj γl : ℕ) [NeZero q] :
    Finset ((ZMod q × ZMod q) × ZMod q) :=
  ((Fset q q₀ ×ˢ Fset q γj) ×ˢ Fset q γl).filter
    (fun t => t.1.2 + t.2 = -t.1.1)

private lemma tfP_isolated_large_term {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hqsf : Squarefree q) (hh : 2 ≤ h)
    {qvec : Fin 3 → ℕ} (hqdvd : ∀ i, qvec i ∣ q) (hq2 : ∀ i, 2 ≤ qvec i)
    (hqsqf : ∀ i, Squarefree (qvec i)) (hadm : Admissible qvec)
    {i₀ j l : Fin 3} (hi₀j : i₀ ≠ j) (hi₀l : i₀ ≠ l) (hjl : j ≠ l)
    (hcover : ∀ k : Fin 3, k = i₀ ∨ k = j ∨ k = l)
    (hiso : ∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h)
    (hg : h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)) :
    lambda_vec qvec * S_weight q h qvec ≤
      (8 * (qvec j / Nat.gcd (qvec i₀) (qvec j) : ℕ) * (3 + Real.log h) /
          (Nat.totient (qvec j / Nat.gcd (qvec i₀) (qvec j)) : ℝ) ^ 2) *
        ∑ t ∈ tfP_T q (qvec i₀) (Nat.gcd (qvec i₀) (qvec j))
            (Nat.gcd (qvec i₀) (qvec l)),
          F_weight h (zmodToCircle q t.1.1) ^ 2 /
            ((Nat.totient (qvec i₀) : ℝ) *
              (Nat.totient (Nat.gcd (qvec i₀) (qvec j)) : ℝ) *
              (Nat.totient (Nat.gcd (qvec i₀) (qvec l)) : ℝ)) := by
  classical
  obtain ⟨hγjlt, hγllt, hγj1, hγl1, hg1, hqj_eq, hql_eq, hcop_j, hcop_l,
    hi₀_dvd, hg_dvd_q, hγj_dvd_q, hγl_dvd_q, hprime_j, hprime_l⟩ :=
    tfP_isolated_facts hqsf hqdvd hq2 hqsqf hadm hi₀j hi₀l hjl hcover hiso
  set γj := Nat.gcd (qvec i₀) (qvec j) with hγj_def
  set γl := Nat.gcd (qvec i₀) (qvec l) with hγl_def
  set g := qvec j / γj with hg_def
  have hg_pos : 0 < g := hg1
  haveI : NeZero g := ⟨hg_pos.ne'⟩
  have hg_sq : Squarefree g := hqsf.squarefree_of_dvd hg_dvd_q
  have hlogh : 0 ≤ Real.log h :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
  -- Decomposition facts for each solution.
  have hdecomp : ∀ x ∈ Sol q qvec,
      tfP_alpha g x i₀ = 0 ∧ den q (tfP_alpha g x j) = g ∧
      den q (tfP_alpha g x l) = g ∧ den q (tfP_y g x i₀) = qvec i₀ ∧
      den q (tfP_y g x j) = γj ∧ den q (tfP_y g x l) = γl ∧
      tfP_alpha g x l = -tfP_alpha g x j ∧
      tfP_y g x j + tfP_y g x l = -x i₀ ∧
      x j = tfP_alpha g x j + tfP_y g x j ∧
      x l = -tfP_alpha g x j + tfP_y g x l := by
    intro x hx
    obtain ⟨hden, hsum⟩ := tfP_sol_facts hx
    have hxne : ∀ i, x i ≠ 0 := by
      intro i h0
      have hdeni := hden i
      rw [h0, (den_eq_one_iff_eq_zero (0 : ZMod q)).mpr rfl] at hdeni
      have := hq2 i
      omega
    have hP : g.primeFactors ⊆ q.primeFactors :=
      Nat.primeFactors_mono hg_dvd_q (NeZero.ne q)
    obtain ⟨hαsum, hysum, hαden, hyden, hxy⟩ :=
      lem_dec hq1 hqsf x hxne hsum g.primeFactors hP
    have hαsum2 : ∑ i, tfP_alpha g x i = 0 := hαsum
    have hysum2 : ∑ i, tfP_y g x i = 0 := hysum
    have hαden2 : ∀ i, den q (tfP_alpha g x i) =
        ∏ p ∈ g.primeFactors.filter (fun p => p ∣ den q (x i)), p := hαden
    have hyden2 : ∀ i, den q (tfP_y g x i) =
        den q (x i) / den q (tfP_alpha g x i) := hyden
    have hxy2 : ∀ i, x i = tfP_alpha g x i + tfP_y g x i := hxy
    have hαden' : ∀ i, den q (tfP_alpha g x i) =
        ∏ p ∈ g.primeFactors.filter (fun p => p ∣ qvec i), p := by
      intro i
      have h := hαden2 i
      rw [hden i] at h
      exact h
    have hαi₀ : den q (tfP_alpha g x i₀) = 1 := by
      rw [hαden' i₀]
      have hempty : g.primeFactors.filter (fun p => p ∣ qvec i₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hpi₀
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpg : p ∣ g := Nat.dvd_of_mem_primeFactors hp
        exact ((hprime_j p hp_prime).mp hpg).2 hpi₀
      rw [hempty, Finset.prod_empty]
    have hαj : den q (tfP_alpha g x j) = g := by
      rw [hαden' j]
      have hfilter : g.primeFactors.filter (fun p => p ∣ qvec j) = g.primeFactors := by
        apply Finset.filter_true_of_mem
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        exact ((hprime_j p hp_prime).mp (Nat.dvd_of_mem_primeFactors hp)).1
      rw [hfilter, Nat.prod_primeFactors_of_squarefree hg_sq]
    have hαl : den q (tfP_alpha g x l) = g := by
      rw [hαden' l]
      have hfilter : g.primeFactors.filter (fun p => p ∣ qvec l) = g.primeFactors := by
        apply Finset.filter_true_of_mem
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        exact ((hprime_l p hp_prime).mp (Nat.dvd_of_mem_primeFactors hp)).1
      rw [hfilter, Nat.prod_primeFactors_of_squarefree hg_sq]
    have hαi₀_zero : tfP_alpha g x i₀ = 0 :=
      (den_eq_one_iff_eq_zero _).mp hαi₀
    have hyi₀ : den q (tfP_y g x i₀) = qvec i₀ := by
      have h := hyden2 i₀
      rw [hden i₀, hαi₀, Nat.div_one] at h
      exact h
    have hyj : den q (tfP_y g x j) = γj := by
      have h := hyden2 j
      rw [hden j, hαj, hqj_eq, Nat.mul_div_cancel_left γj hg_pos] at h
      exact h
    have hyl : den q (tfP_y g x l) = γl := by
      have h := hyden2 l
      rw [hden l, hαl, hql_eq, Nat.mul_div_cancel_left γl hg_pos] at h
      exact h
    have hαsum' : tfP_alpha g x j + tfP_alpha g x l = 0 := by
      have h := hαsum2
      rw [tfP_sum3 hi₀j hi₀l hjl hcover] at h
      rw [hαi₀_zero, zero_add] at h
      exact h
    have hαl_eq : tfP_alpha g x l = -tfP_alpha g x j := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hαsum'
    have hyi₀_eq : tfP_y g x i₀ = x i₀ := by
      unfold tfP_y
      rw [hαi₀_zero, sub_zero]
    have hysum' : tfP_y g x j + tfP_y g x l = -x i₀ := by
      have h := hysum2
      rw [tfP_sum3 hi₀j hi₀l hjl hcover, hyi₀_eq] at h
      rw [eq_neg_iff_add_eq_zero]
      calc tfP_y g x j + tfP_y g x l + x i₀
          = x i₀ + tfP_y g x j + tfP_y g x l := by abel
        _ = 0 := h
    refine ⟨hαi₀_zero, hαj, hαl, hyi₀, hyj, hyl, hαl_eq, hysum', hxy2 j, ?_⟩
    rw [hxy2 l, hαl_eq]
  -- Grouping bound for `S_weight`.
  have hS_le : S_weight q h qvec ≤
      8 * (g : ℝ) * (3 + Real.log h) *
        ∑ t ∈ tfP_T q (qvec i₀) γj γl,
          F_weight h (zmodToCircle q t.1.1) ^ 2 := by
    have hgroup : S_weight q h qvec ≤
        ∑ u ∈ (tfP_T q (qvec i₀) γj γl).sigma (fun _ => Fset q g),
          F_weight h (zmodToCircle q u.1.1.1) *
            F_weight h (zmodToCircle q u.2 + zmodToCircle q u.1.1.2) *
            F_weight h (-zmodToCircle q u.2 + zmodToCircle q u.1.2) := by
      unfold S_weight
      apply Finset.sum_le_sum_of_injOn
        (fun x : Fin 3 → ZMod q =>
          (⟨((x i₀, tfP_y g x j), tfP_y g x l), tfP_alpha g x j⟩ :
            Sigma (fun _ : (ZMod q × ZMod q) × ZMod q => ZMod q)))
      · intro x hx y hy hxy
        have hx' : x ∈ Sol q qvec := by simpa using hx
        have hy' : y ∈ Sol q qvec := by simpa using hy
        have ht : ((x i₀, tfP_y g x j), tfP_y g x l) =
            ((y i₀, tfP_y g y j), tfP_y g y l) := congrArg Sigma.fst hxy
        have hα : tfP_alpha g x j = tfP_alpha g y j := congrArg Sigma.snd hxy
        simp only [Prod.mk.injEq] at ht
        obtain ⟨⟨hx0_eq, hyj_eq⟩, hyl_eq⟩ := ht
        obtain ⟨-, -, -, -, -, -, -, -, hxj_eq, hxl_eq⟩ := hdecomp x hx'
        obtain ⟨-, -, -, -, -, -, -, -, hyj_eq', hyl_eq'⟩ := hdecomp y hy'
        funext i
        rcases hcover i with hi | hi | hi <;> rw [hi]
        · exact hx0_eq
        · rw [hxj_eq, hyj_eq', hα, hyj_eq]
        · rw [hxl_eq, hyl_eq', hα, hyl_eq]
      · intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨x, hx, rfl⟩ := hu
        obtain ⟨hden, -⟩ := tfP_sol_facts hx
        obtain ⟨-, hαj_den, -, -, hyj_den, hyl_den, -, hysum', -, -⟩ :=
          hdecomp x hx
        rw [Finset.mem_sigma]
        constructor
        · unfold tfP_T
          rw [Finset.mem_filter]
          refine ⟨?_, hysum'⟩
          rw [Finset.mem_product]
          constructor
          · rw [Finset.mem_product]
            constructor
            · unfold Fset
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hden i₀⟩
            · unfold Fset
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hyj_den⟩
          · unfold Fset
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hyl_den⟩
        · unfold Fset
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hαj_den⟩
      · intro x hx
        obtain ⟨-, -, -, -, -, -, -, -, hxj_eq, hxl_eq⟩ := hdecomp x hx
        apply le_of_eq
        rw [tfP_prod3 hi₀j hi₀l hjl hcover, hxj_eq, hxl_eq,
          tfP_zmodToCircle_add, tfP_zmodToCircle_add, zmodToCircle_neg]
      · intro u _ _
        apply mul_nonneg
        · apply mul_nonneg <;> exact F_nonneg h _
        · exact F_nonneg h _
    calc S_weight q h qvec
        ≤ ∑ t ∈ tfP_T q (qvec i₀) γj γl, ∑ α ∈ Fset q g,
            F_weight h (zmodToCircle q t.1.1) *
              F_weight h (zmodToCircle q α + zmodToCircle q t.1.2) *
              F_weight h (-zmodToCircle q α + zmodToCircle q t.2) := by
          refine le_trans hgroup (le_of_eq ?_)
          rw [Finset.sum_sigma]
      _ ≤ ∑ t ∈ tfP_T q (qvec i₀) γj γl,
            F_weight h (zmodToCircle q t.1.1) *
              (8 * (g : ℝ) * (3 + Real.log h) *
                F_weight h (zmodToCircle q t.1.1)) := by
          apply Finset.sum_le_sum
          intro t ht
          unfold tfP_T at ht
          rw [Finset.mem_filter] at ht
          obtain ⟨-, htcond⟩ := ht
          have hinner : ∑ α ∈ Fset q g,
                F_weight h (zmodToCircle q t.1.1) *
                  F_weight h (zmodToCircle q α + zmodToCircle q t.1.2) *
                  F_weight h (-zmodToCircle q α + zmodToCircle q t.2) =
              F_weight h (zmodToCircle q t.1.1) *
                ∑ α ∈ Fset q g,
                  F_weight h (zmodToCircle q α + zmodToCircle q t.1.2) *
                    F_weight h (-zmodToCircle q α + zmodToCircle q t.2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro α _
            ring
          rw [hinner]
          have hpeel : ∑ α ∈ Fset q g,
                F_weight h (zmodToCircle q α + zmodToCircle q t.1.2) *
                  F_weight h (-zmodToCircle q α + zmodToCircle q t.2) ≤
              8 * (g : ℝ) * (3 + Real.log h) *
                F_weight h (zmodToCircle q t.1.1) := by
            have hθ : zmodToCircle q t.1.2 + zmodToCircle q t.2 =
                -zmodToCircle q t.1.1 := by
              rw [← tfP_zmodToCircle_add, htcond, zmodToCircle_neg]
            calc ∑ α ∈ Fset q g,
                  F_weight h (zmodToCircle q α + zmodToCircle q t.1.2) *
                    F_weight h (-zmodToCircle q α + zmodToCircle q t.2)
                ≤ ∑ β : ZMod g,
                    F_weight h (zmodToCircle g β + zmodToCircle q t.1.2) *
                      F_weight h (-zmodToCircle g β + zmodToCircle q t.2) := by
                  apply Finset.sum_le_sum_of_injOn
                    (fun α : ZMod q => ((tfP_rep q g α : ℕ) : ZMod g))
                  · intro α hα β hβ hαβ
                    have hα' : α ∈ Fset q g := by simpa using hα
                    have hβ' : β ∈ Fset q g := by simpa using hβ
                    unfold Fset at hα' hβ'
                    rw [Finset.mem_filter] at hα' hβ'
                    have hrep : tfP_rep q g α = tfP_rep q g β := by
                      have h1 := congrArg ZMod.val hαβ
                      have haltα := (tfP_rep_spec hg_dvd_q hg1 hα'.2).1
                      have haltβ := (tfP_rep_spec hg_dvd_q hg1 hβ'.2).1
                      rwa [ZMod.val_natCast_of_lt haltα,
                        ZMod.val_natCast_of_lt haltβ] at h1
                    have hvalα := (tfP_rep_spec hg_dvd_q hg1 hα'.2).2.2.1
                    have hvalβ := (tfP_rep_spec hg_dvd_q hg1 hβ'.2).2.2.1
                    have hval : α.val = β.val := by rw [hvalα, hvalβ, hrep]
                    rw [← ZMod.natCast_zmod_val α, ← ZMod.natCast_zmod_val β, hval]
                  · intro β _
                    exact Finset.mem_univ β
                  · intro α hα
                    unfold Fset at hα
                    rw [Finset.mem_filter] at hα
                    have hcirc : zmodToCircle q α =
                        zmodToCircle g ((tfP_rep q g α : ℕ) : ZMod g) := by
                      obtain ⟨halt, -, -, hcirc⟩ := tfP_rep_spec hg_dvd_q hg1 hα.2
                      rw [hcirc]
                      unfold zmodToCircle
                      rw [ZMod.val_natCast_of_lt halt]
                    rw [hcirc]
                  · intro β _ _
                    apply mul_nonneg <;> exact F_nonneg h _
              _ ≤ 8 * (g : ℝ) * (3 + Real.log h) *
                    F_weight h (zmodToCircle q t.1.2 + zmodToCircle q t.2) :=
                  lem_peel hh hg (zmodToCircle q t.1.2) (zmodToCircle q t.2)
              _ = 8 * (g : ℝ) * (3 + Real.log h) *
                    F_weight h (zmodToCircle q t.1.1) := by
                  rw [hθ, F_neg]
          exact mul_le_mul_of_nonneg_left hpeel (F_nonneg h _)
      _ = 8 * (g : ℝ) * (3 + Real.log h) *
            ∑ t ∈ tfP_T q (qvec i₀) γj γl,
              F_weight h (zmodToCircle q t.1.1) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring
  -- Lambda algebra.
  have hφg : (Nat.totient g : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hg_pos).ne'
  have hφγj : (Nat.totient γj : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hγj1).ne'
  have hφγl : (Nat.totient γl : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hγl1).ne'
  have hφq0 : (Nat.totient (qvec i₀) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by have := hq2 i₀; omega)).ne'
  have hlam : lambda_vec qvec =
      1 / ((Nat.totient (qvec i₀) : ℝ) * (Nat.totient g : ℝ) ^ 2 *
        (Nat.totient γj : ℝ) * (Nat.totient γl : ℝ)) := by
    unfold lambda_vec
    rw [tfP_prod3 hi₀j hi₀l hjl hcover, hqj_eq, hql_eq,
      Nat.totient_mul hcop_j, Nat.totient_mul hcop_l]
    push_cast
    field_simp [hφg, hφγj, hφγl, hφq0]
  have hmul := mul_le_mul_of_nonneg_left hS_le (tfP_lambda_nonneg qvec)
  refine le_trans hmul (le_of_eq ?_)
  rw [hlam, ← Finset.sum_div]
  field_simp [hφg, hφγj, hφγl, hφq0]

private lemma tfP_Bsum_le {q : ℕ} [NeZero q] (h : ℕ) :
    ∑ s ∈ q.divisors.erase 1 ×ˢ (q.divisors ×ˢ q.divisors),
        ∑ t ∈ tfP_T q s.1 s.2.1 s.2.2,
          F_weight h (zmodToCircle q t.1.1) ^ 2 /
            ((Nat.totient s.1 : ℝ) * (Nat.totient s.2.1 : ℝ) *
              (Nat.totient s.2.2 : ℝ)) ≤
      ∑ x₀ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        F_weight h (zmodToCircle q x₀) ^ 2 / (Nat.totient (den q x₀) : ℝ) *
          rho q (-x₀) := by
  classical
  have hTfacts : ∀ (s : ℕ × ℕ × ℕ) (t : (ZMod q × ZMod q) × ZMod q),
      t ∈ tfP_T q s.1 s.2.1 s.2.2 →
      den q t.1.1 = s.1 ∧ den q t.1.2 = s.2.1 ∧ den q t.2 = s.2.2 ∧
        t.1.2 + t.2 = -t.1.1 := by
    intro s t ht
    unfold tfP_T at ht
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hcond⟩ := ht
    unfold Fset at h1 h2 h3
    rw [Finset.mem_filter] at h1 h2 h3
    exact ⟨h1.2, h2.2, h3.2, hcond⟩
  have hRHS : ∑ x₀ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        F_weight h (zmodToCircle q x₀) ^ 2 / (Nat.totient (den q x₀) : ℝ) *
          rho q (-x₀) =
      ∑ p ∈ (Finset.univ : Finset (ZMod q)).erase 0 ×ˢ Finset.univ,
        F_weight h (zmodToCircle q p.1) ^ 2 / (Nat.totient (den q p.1) : ℝ) *
          (1 / ((Nat.totient (den q p.2) : ℝ) *
            (Nat.totient (den q (-p.1 - p.2)) : ℝ))) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x₀ _
    rw [rho_eq_sum, Finset.mul_sum]
  rw [hRHS]
  have hLHS : ∑ s ∈ q.divisors.erase 1 ×ˢ (q.divisors ×ˢ q.divisors),
        ∑ t ∈ tfP_T q s.1 s.2.1 s.2.2,
          F_weight h (zmodToCircle q t.1.1) ^ 2 /
            ((Nat.totient s.1 : ℝ) * (Nat.totient s.2.1 : ℝ) *
              (Nat.totient s.2.2 : ℝ)) =
      ∑ u ∈ (q.divisors.erase 1 ×ˢ (q.divisors ×ˢ q.divisors)).sigma
          (fun s => tfP_T q s.1 s.2.1 s.2.2),
        F_weight h (zmodToCircle q u.2.1.1) ^ 2 /
          ((Nat.totient u.1.1 : ℝ) * (Nat.totient u.1.2.1 : ℝ) *
            (Nat.totient u.1.2.2 : ℝ)) :=
by rw [Finset.sum_sigma]
  rw [hLHS]
  apply Finset.sum_le_sum_of_injOn
    (fun u : Sigma (fun _ : ℕ × ℕ × ℕ => (ZMod q × ZMod q) × ZMod q) =>
      (u.2.1.1, u.2.1.2))
  · intro u hu v hv huv
    rw [Finset.coe_sigma, Set.mem_ofPred_eq] at hu hv
    obtain ⟨s, t⟩ := u
    obtain ⟨s', t'⟩ := v
    simp only [Prod.mk.injEq] at huv
    obtain ⟨hx0_eq, hyj_eq⟩ := huv
    obtain ⟨hdenx0, hdenyj, hdenyl, hcond⟩ := hTfacts s t hu.2
    obtain ⟨hdenx0', hdenyj', hdenyl', hcond'⟩ := hTfacts s' t' hv.2
    have hs_eq : s = s' := by
      obtain ⟨q₀, γj, γl⟩ := s
      obtain ⟨q₀', γj', γl'⟩ := s'
      dsimp only at hdenx0 hdenyj hdenyl hdenx0' hdenyj' hdenyl'
      simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [← hdenx0, ← hdenx0', hx0_eq]
      · rw [← hdenyj, ← hdenyj', hyj_eq]
      · have hyl_eq : t.2 = t'.2 := by
          have h1 : t.2 = -t.1.1 - t.1.2 := by
            calc t.2 = (t.1.2 + t.2) - t.1.2 := by abel
              _ = -t.1.1 - t.1.2 := by rw [hcond]
          have h2 : t'.2 = -t'.1.1 - t'.1.2 := by
            calc t'.2 = (t'.1.2 + t'.2) - t'.1.2 := by abel
              _ = -t'.1.1 - t'.1.2 := by rw [hcond']
          rw [h1, h2, hx0_eq, hyj_eq]
        rw [← hdenyl, ← hdenyl', hyl_eq]
    subst hs_eq
    congr 1
    obtain ⟨⟨x₀, yj⟩, yl⟩ := t
    obtain ⟨⟨x₀', yj'⟩, yl'⟩ := t'
    dsimp only at hx0_eq hyj_eq hcond hcond'
    simp only [Prod.mk.injEq]
    refine ⟨⟨hx0_eq, hyj_eq⟩, ?_⟩
    have h1 : yl = -x₀ - yj := by
      calc yl = (yj + yl) - yj := by abel
        _ = -x₀ - yj := by rw [hcond]
    have h2 : yl' = -x₀' - yj' := by
      calc yl' = (yj' + yl') - yj' := by abel
        _ = -x₀' - yj' := by rw [hcond']
    rw [h1, h2, hx0_eq, hyj_eq]
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    rw [Finset.mem_sigma] at hu
    obtain ⟨hs, ht⟩ := hu
    rw [Finset.mem_product] at hs ⊢
    obtain ⟨hs1, -⟩ := hs
    obtain ⟨hdenx0, -, -, -⟩ := hTfacts u.1 u.2 ht
    constructor
    · rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hx0_zero
      rw [Finset.mem_erase] at hs1
      obtain ⟨hq0_ne, hq0_div⟩ := hs1
      rw [Nat.mem_divisors] at hq0_div
      have hq0_pos : 0 < u.1.1 :=
        Nat.pos_of_ne_zero (fun h0 => hq0_div.2 (by
          rw [h0] at hq0_div
          exact zero_dvd_iff.mp hq0_div.1))
      have hq0_ge : 2 ≤ u.1.1 := by omega
      rw [hx0_zero, (den_eq_one_iff_eq_zero (0 : ZMod q)).mpr rfl] at hdenx0
      omega
    · exact Finset.mem_univ _
  · intro u hu
    rw [Finset.mem_sigma] at hu
    obtain ⟨hdenx0, hdenyj, hdenyl, hcond⟩ := hTfacts u.1 u.2 hu.2
    apply le_of_eq
    have hden_neg : den q (-u.2.1.1 - u.2.1.2) = u.1.2.2 := by
      have heq : -u.2.1.1 - u.2.1.2 = u.2.2 := by
        calc -u.2.1.1 - u.2.1.2 = (u.2.1.2 + u.2.2) - u.2.1.2 := by
              rw [hcond]
          _ = u.2.2 := by abel
      rw [heq, hdenyl]
    rw [hdenx0, hdenyj, hden_neg]
    ring
  · intro p _ _
    apply mul_nonneg
    · apply div_nonneg (sq_nonneg _)
      positivity
    · positivity

private lemma tfP_Fsq_Fset_le {q h : ℕ} [NeZero q] (hh : 2 ≤ h)
    {q₀ : ℕ} (hq₀dvd : q₀ ∣ q) (hq₀ : 2 ≤ q₀) :
    ∑ x ∈ Fset q q₀, F_weight h (zmodToCircle q x) ^ 2 ≤
      6 * (q₀ : ℝ) * h := by
  classical
  haveI : NeZero q₀ := ⟨by omega⟩
  refine le_trans ?_ (le_trans (F_sq_sum_nonzero_le hh hq₀) ?_)
  · apply Finset.sum_le_sum_of_injOn
      (fun x : ZMod q => ((tfP_rep q q₀ x : ℕ) : ZMod q₀))
    · intro x hx y hy hxy
      have hx' : x ∈ Fset q q₀ := by simpa using hx
      have hy' : y ∈ Fset q q₀ := by simpa using hy
      unfold Fset at hx' hy'
      rw [Finset.mem_filter] at hx' hy'
      have hrep : tfP_rep q q₀ x = tfP_rep q q₀ y := by
        have h1 := congrArg ZMod.val hxy
        have haltx := (tfP_rep_spec hq₀dvd (by omega) hx'.2).1
        have halty := (tfP_rep_spec hq₀dvd (by omega) hy'.2).1
        rwa [ZMod.val_natCast_of_lt haltx, ZMod.val_natCast_of_lt halty] at h1
      have hvalx := (tfP_rep_spec hq₀dvd (by omega) hx'.2).2.2.1
      have hvaly := (tfP_rep_spec hq₀dvd (by omega) hy'.2).2.2.1
      have hval : x.val = y.val := by rw [hvalx, hvaly, hrep]
      rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hval]
    · intro β hβ
      rw [Finset.mem_image] at hβ
      obtain ⟨x, hx, rfl⟩ := hβ
      unfold Fset at hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hzero
      have hrep_pos : 1 ≤ tfP_rep q q₀ x := tfP_rep_pos hq₀dvd hq₀ hx.2
      have halt := (tfP_rep_spec hq₀dvd (by omega) hx.2).1
      have hval := congrArg ZMod.val hzero
      rw [ZMod.val_natCast_of_lt halt] at hval
      simp at hval
      omega
    · intro x hx
      unfold Fset at hx
      rw [Finset.mem_filter] at hx
      obtain ⟨halt, -, -, hcirc⟩ := tfP_rep_spec hq₀dvd (by omega) hx.2
      have hcirc2 : zmodToCircle q x =
          zmodToCircle q₀ ((tfP_rep q q₀ x : ℕ) : ZMod q₀) := by
        rw [hcirc]
        unfold zmodToCircle
        rw [ZMod.val_natCast_of_lt halt]
      rw [hcirc2]
    · intro β _ _
      exact sq_nonneg _
  · have hmin : (min q₀ h : ℝ) ≤ h := by
      exact_mod_cast min_le_right q₀ h
    have hq0_nonneg : (0 : ℝ) ≤ q₀ := by positivity
    nlinarith [hmin, hq0_nonneg]

private lemma tfP_euler_iii_sum {q : ℕ} (hq1 : 1 < q) (hqsf : Squarefree q) :
    ∑ w ∈ q.divisors.erase 1,
        (3 : ℝ) ^ (omega w) * (w : ℝ) / (Nat.totient w : ℝ) ^ 2 ≤
      (P q) ^ 12 := by
  classical
  have h := (lem_euler hq1 hqsf).2.2.1 3 2 (by norm_num)
  have hRHS : (P q) ^ ((3 : ℝ) * (2 : ℝ) ^ 2) = (P q) ^ 12 := by
    norm_num [Real.rpow_natCast]
  rw [hRHS] at h
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset 1 q.divisors) ?_) ?_
  · intro w _ _
    positivity
  · refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro w hw
    rw [Nat.mem_divisors] at hw
    have hw_pos : 0 < w :=
      Nat.pos_of_ne_zero (fun h0 => hw.2 (by
        rw [h0] at hw
        exact zero_dvd_iff.mp hw.1))
    have hφ : (Nat.totient w : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hw_pos).ne'
    have hwR : (w : ℝ) ≠ 0 := by exact_mod_cast hw_pos.ne'
    field_simp [hφ, hwR]

private lemma tfP_rho_sum_le {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hqsf : Squarefree q) (hh : 2 ≤ h) :
    ∑ x₀ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        F_weight h (zmodToCircle q x₀) ^ 2 / (Nat.totient (den q x₀) : ℝ) *
          rho q (-x₀) ≤
      6 * (h : ℝ) * (P q) ^ 13 := by
  classical
  have hP_nonneg : 0 ≤ P q := P_nonneg q
  -- Bound each term by `lem_rho` and group by denominator.
  have hgroup : ∑ x₀ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        F_weight h (zmodToCircle q x₀) ^ 2 / (Nat.totient (den q x₀) : ℝ) *
          rho q (-x₀) ≤
      P q * ∑ q₀ ∈ q.divisors.erase 1,
        ((3 : ℝ) ^ (omega q₀) / (Nat.totient q₀ : ℝ) ^ 2) *
          ∑ x₀ ∈ Fset q q₀, F_weight h (zmodToCircle q x₀) ^ 2 := by
    have hterm : ∀ x₀ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        F_weight h (zmodToCircle q x₀) ^ 2 / (Nat.totient (den q x₀) : ℝ) *
            rho q (-x₀) ≤
          P q * (((3 : ℝ) ^ (omega (den q x₀)) /
            (Nat.totient (den q x₀) : ℝ) ^ 2) *
            F_weight h (zmodToCircle q x₀) ^ 2) := by
      intro x₀ hx₀
      rw [Finset.mem_erase] at hx₀
      have hrho := lem_rho hq1 hqsf (-x₀) (neg_ne_zero.mpr hx₀.1)
      rw [tfP_den_neg hqsf x₀] at hrho
      have hfactor_nonneg :
          0 ≤ F_weight h (zmodToCircle q x₀) ^ 2 /
            (Nat.totient (den q x₀) : ℝ) := by
        apply div_nonneg (sq_nonneg _)
        positivity
      refine le_trans (mul_le_mul_of_nonneg_left hrho hfactor_nonneg)
        (le_of_eq ?_)
      have hφ : (Nat.totient (den q x₀) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr
          (den_pos (NeZero.ne q) x₀)).ne'
      field_simp [hφ]
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hP_nonneg
    have hRHS : ∑ q₀ ∈ q.divisors.erase 1,
          ((3 : ℝ) ^ (omega q₀) / (Nat.totient q₀ : ℝ) ^ 2) *
            ∑ x₀ ∈ Fset q q₀, F_weight h (zmodToCircle q x₀) ^ 2 =
        ∑ u ∈ (q.divisors.erase 1).sigma (fun q₀ => Fset q q₀),
          ((3 : ℝ) ^ (omega u.1) / (Nat.totient u.1 : ℝ) ^ 2) *
            F_weight h (zmodToCircle q u.2) ^ 2 := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro q₀ _
      rw [Finset.mul_sum]
    rw [hRHS]
    apply Finset.sum_le_sum_of_injOn
      (fun x₀ : ZMod q => (⟨den q x₀, x₀⟩ : Sigma (fun _ : ℕ => ZMod q)))
    · intro x₀ _ y₀ _ hxy
      exact congrArg Sigma.snd hxy
    · intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨x₀, hx₀, rfl⟩ := hu
      rw [Finset.mem_erase] at hx₀
      rw [Finset.mem_sigma]
      constructor
      · rw [Finset.mem_erase, Nat.mem_divisors]
        refine ⟨?_, den_dvd q x₀, NeZero.ne q⟩
        intro hden1
        exact hx₀.1 ((den_eq_one_iff_eq_zero x₀).mp hden1)
      · unfold Fset
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, rfl⟩
    · intro x₀ _
      exact le_rfl
    · intro u _ _
      apply mul_nonneg _ (sq_nonneg _)
      positivity
  refine le_trans hgroup ?_
  have hinner : ∑ q₀ ∈ q.divisors.erase 1,
        ((3 : ℝ) ^ (omega q₀) / (Nat.totient q₀ : ℝ) ^ 2) *
          ∑ x₀ ∈ Fset q q₀, F_weight h (zmodToCircle q x₀) ^ 2 ≤
      6 * (h : ℝ) * (P q) ^ 12 := by
    have hterm : ∀ q₀ ∈ q.divisors.erase 1,
        ((3 : ℝ) ^ (omega q₀) / (Nat.totient q₀ : ℝ) ^ 2) *
            ∑ x₀ ∈ Fset q q₀, F_weight h (zmodToCircle q x₀) ^ 2 ≤
          6 * (h : ℝ) *
            ((3 : ℝ) ^ (omega q₀) * (q₀ : ℝ) / (Nat.totient q₀ : ℝ) ^ 2) := by
      intro q₀ hq₀
      rw [Finset.mem_erase, Nat.mem_divisors] at hq₀
      obtain ⟨hq0_ne, hq0_dvd, -⟩ := hq₀
      have hq0_pos : 0 < q₀ :=
        Nat.pos_of_ne_zero (fun h0 => by
          rw [h0] at hq0_dvd
          exact (NeZero.ne q) (zero_dvd_iff.mp hq0_dvd))
      have hq0_ge : 2 ≤ q₀ := by omega
      have hfactor_nonneg :
          0 ≤ (3 : ℝ) ^ (omega q₀) / (Nat.totient q₀ : ℝ) ^ 2 := by
        positivity
      refine le_trans (mul_le_mul_of_nonneg_left
        (tfP_Fsq_Fset_le hh hq0_dvd hq0_ge) hfactor_nonneg) (le_of_eq ?_)
      ring
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (tfP_euler_iii_sum hq1 hqsf)
      (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left hinner hP_nonneg) (le_of_eq ?_)
  ring

private lemma tfP_isolated_large_sum {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hqsf : Squarefree q) (hh : 2 ≤ h)
    {i₀ j l : Fin 3} (hi₀j : i₀ ≠ j) (hi₀l : i₀ ≠ l) (hjl : j ≠ l)
    (hcover : ∀ k : Fin 3, k = i₀ ∨ k = j ∨ k = l) :
    ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧
          (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) ∧
          h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)),
      lambda_vec qvec * S_weight q h qvec ≤
      144 * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32 := by
  classical
  have hlogh : 0 ≤ Real.log h :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
  -- Enlarge to tuples `(g, q₀, γj, γl)`.
  have henlarge : ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧
          (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) ∧
          h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)),
      lambda_vec qvec * S_weight q h qvec ≤
      ∑ p ∈ q.divisors ×ˢ (q.divisors.erase 1 ×ˢ (q.divisors ×ˢ q.divisors)),
        (8 * (p.1 : ℝ) * (3 + Real.log h) / (Nat.totient p.1 : ℝ) ^ 2) *
          ∑ t ∈ tfP_T q p.2.1 p.2.2.1 p.2.2.2,
            F_weight h (zmodToCircle q t.1.1) ^ 2 /
              ((Nat.totient p.2.1 : ℝ) * (Nat.totient p.2.2.1 : ℝ) *
                (Nat.totient p.2.2.2 : ℝ)) := by
    apply Finset.sum_le_sum_of_injOn
      (fun qvec : Fin 3 → ℕ =>
        (qvec j / Nat.gcd (qvec i₀) (qvec j),
          qvec i₀, Nat.gcd (qvec i₀) (qvec j), Nat.gcd (qvec i₀) (qvec l)))
    · intro qvec hqvec_mem qvec' hqvec'_mem hEq
      have hqvec' : qvec ∈ (Fintype.piFinset
          (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧
            (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) ∧
            h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)) := by simpa using hqvec_mem
      have hqvec'' : qvec' ∈ (Fintype.piFinset
          (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧
            (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) ∧
            h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)) := by simpa using hqvec'_mem
      rw [Finset.mem_filter] at hqvec' hqvec''
      have hfact := tfP_qvec_facts hqsf hqvec'.1
      have hfact' := tfP_qvec_facts hqsf hqvec''.1
      obtain ⟨-, -, -, -, -, hqj_eq, hql_eq, -, -, -, -, -, -, -, -⟩ :=
        tfP_isolated_facts hqsf (fun i => (hfact i).1) (fun i => (hfact i).2.1)
          (fun i => (hfact i).2.2) hqvec'.2.1 hi₀j hi₀l hjl hcover hqvec'.2.2.1
      obtain ⟨-, -, -, -, -, hqj_eq', hql_eq', -, -, -, -, -, -, -, -⟩ :=
        tfP_isolated_facts hqsf (fun i => (hfact' i).1) (fun i => (hfact' i).2.1)
          (fun i => (hfact' i).2.2) hqvec''.2.1 hi₀j hi₀l hjl hcover hqvec''.2.2.1
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨hg_eq, hi0_eq, hγj_eq, hγl_eq⟩ := hEq
      funext i
      rcases hcover i with hi | hi | hi <;> rw [hi]
      · exact hi0_eq
      · rw [hqj_eq, hqj_eq', hg_eq, hγj_eq]
      · rw [hql_eq, hql_eq', hg_eq, hγl_eq]
    · intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨qvec, hqvec, rfl⟩ := hp
      rw [Finset.mem_filter] at hqvec
      have hfact := tfP_qvec_facts hqsf hqvec.1
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hg_dvd_q, hγj_dvd_q, hγl_dvd_q,
        -, -⟩ :=
        tfP_isolated_facts hqsf (fun i => (hfact i).1) (fun i => (hfact i).2.1)
          (fun i => (hfact i).2.2) hqvec.2.1 hi₀j hi₀l hjl hcover hqvec.2.2.1
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
      refine ⟨Nat.mem_divisors.mpr ⟨hg_dvd_q, NeZero.ne q⟩,
        Fintype.mem_piFinset.mp hqvec.1 i₀,
        Nat.mem_divisors.mpr ⟨hγj_dvd_q, NeZero.ne q⟩,
        Nat.mem_divisors.mpr ⟨hγl_dvd_q, NeZero.ne q⟩⟩
    · intro qvec hqvec
      rw [Finset.mem_filter] at hqvec
      have hfact := tfP_qvec_facts hqsf hqvec.1
      exact tfP_isolated_large_term hq1 hqsf hh (fun i => (hfact i).1)
        (fun i => (hfact i).2.1) (fun i => (hfact i).2.2) hqvec.2.1
        hi₀j hi₀l hjl hcover hqvec.2.2.1 hqvec.2.2.2
    · intro p _ _
      apply mul_nonneg
      · apply div_nonneg _ (by positivity)
        positivity
      · apply Finset.sum_nonneg
        intro t _
        apply div_nonneg (sq_nonneg _)
        positivity
  refine le_trans henlarge ?_
  -- Factor the tuple sum.
  have hfactor : ∑ p ∈ q.divisors ×ˢ (q.divisors.erase 1 ×ˢ (q.divisors ×ˢ q.divisors)),
        (8 * (p.1 : ℝ) * (3 + Real.log h) / (Nat.totient p.1 : ℝ) ^ 2) *
          ∑ t ∈ tfP_T q p.2.1 p.2.2.1 p.2.2.2,
            F_weight h (zmodToCircle q t.1.1) ^ 2 /
              ((Nat.totient p.2.1 : ℝ) * (Nat.totient p.2.2.1 : ℝ) *
                (Nat.totient p.2.2.2 : ℝ)) =
      (∑ g ∈ q.divisors,
          8 * (g : ℝ) * (3 + Real.log h) / (Nat.totient g : ℝ) ^ 2) *
        ∑ s ∈ q.divisors.erase 1 ×ˢ (q.divisors ×ˢ q.divisors),
          ∑ t ∈ tfP_T q s.1 s.2.1 s.2.2,
            F_weight h (zmodToCircle q t.1.1) ^ 2 /
              ((Nat.totient s.1 : ℝ) * (Nat.totient s.2.1 : ℝ) *
                (Nat.totient s.2.2 : ℝ)) := by
    rw [Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum]
  rw [hfactor]
  have hA : ∑ g ∈ q.divisors,
        8 * (g : ℝ) * (3 + Real.log h) / (Nat.totient g : ℝ) ^ 2 ≤
      8 * (3 + Real.log h) * (P q) ^ 2 := by
    have heq : ∑ g ∈ q.divisors,
          8 * (g : ℝ) * (3 + Real.log h) / (Nat.totient g : ℝ) ^ 2 =
        (8 * (3 + Real.log h)) *
          ∑ g ∈ q.divisors, (g : ℝ) / (Nat.totient g : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left ((lem_euler hq1 hqsf).2.1.2.1)
      (by positivity)
  have hB : ∑ s ∈ q.divisors.erase 1 ×ˢ (q.divisors ×ˢ q.divisors),
        ∑ t ∈ tfP_T q s.1 s.2.1 s.2.2,
          F_weight h (zmodToCircle q t.1.1) ^ 2 /
            ((Nat.totient s.1 : ℝ) * (Nat.totient s.2.1 : ℝ) *
              (Nat.totient s.2.2 : ℝ)) ≤
      6 * (h : ℝ) * (P q) ^ 13 :=
    le_trans (tfP_Bsum_le h) (tfP_rho_sum_le hq1 hqsf hh)
  have hA_nonneg : 0 ≤ ∑ g ∈ q.divisors,
      8 * (g : ℝ) * (3 + Real.log h) / (Nat.totient g : ℝ) ^ 2 := by
    apply Finset.sum_nonneg
    intro g _
    apply div_nonneg _ (by positivity)
    positivity
  have hB_nonneg : 0 ≤ ∑ s ∈ q.divisors.erase 1 ×ˢ (q.divisors ×ˢ q.divisors),
        ∑ t ∈ tfP_T q s.1 s.2.1 s.2.2,
          F_weight h (zmodToCircle q t.1.1) ^ 2 /
            ((Nat.totient s.1 : ℝ) * (Nat.totient s.2.1 : ℝ) *
              (Nat.totient s.2.2 : ℝ)) := by
    apply Finset.sum_nonneg
    intro s _
    apply Finset.sum_nonneg
    intro t _
    apply div_nonneg (sq_nonneg _)
    positivity
  refine le_trans (mul_le_mul hA hB hB_nonneg
    (le_trans hA_nonneg hA)) ?_
  -- Constant/exponent absorption.
  have hP_ge : 1 ≤ P q := P_ge_one (NeZero.ne q)
  have hpowP : (P q) ^ 15 ≤ (P q) ^ 32 :=
    pow_le_pow_right₀ hP_ge (by norm_num)
  have hlog_le : 3 + Real.log h ≤ 3 * (1 + Real.log h) ^ 16 := by
    have h1 : (1 + Real.log h) ≤ (1 + Real.log h) ^ 16 := by
      have h := pow_le_pow_right₀ (a := 1 + Real.log h) (by linarith)
        (show 1 ≤ 16 by norm_num)
      simpa using h
    nlinarith [h1, hlogh]
  have hmul := mul_le_mul hlog_le hpowP
    (by positivity : (0 : ℝ) ≤ (P q) ^ 15)
    (by positivity : (0 : ℝ) ≤ 3 * (1 + Real.log h) ^ 16)
  have hh_nonneg : (0 : ℝ) ≤ h := by positivity
  nlinarith [hmul, hh_nonneg,
    mul_nonneg hh_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * (1 + Real.log h) ^ 16)
      (by positivity : (0 : ℝ) ≤ (P q) ^ 32))]

private lemma tfP_isolated_sum {Cflat : ℝ} (hCflat : 0 < Cflat)
    (hflat : ∀ (h : ℕ), 2 ≤ h → ∀ (Y : ℝ), 2 ≤ Y →
      U3_flat h Y ≤ Cflat * (h : ℝ) * (Real.log (2 * Y)) ^ 16)
    {q h : ℕ} [NeZero q] (hq1 : 1 < q) (hqsf : Squarefree q) (hh : 2 ≤ h)
    {i₀ j l : Fin 3} (hi₀j : i₀ ≠ j) (hi₀l : i₀ ≠ l) (hjl : j ≠ l)
    (hcover : ∀ k : Fin 3, k = i₀ ∨ k = j ∨ k = l) :
    ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧
          ∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h),
      lambda_vec qvec * S_weight q h qvec ≤
      (Cflat * 9 ^ 16 + 144) * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32 := by
  classical
  have hlogh : 0 ≤ Real.log h :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
  have hsplit : ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧
          ∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h),
      lambda_vec qvec * S_weight q h qvec =
      (∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧
            (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) ∧
            ¬ h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)),
        lambda_vec qvec * S_weight q h qvec) +
      ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧
            (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) ∧
            h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)),
        lambda_vec qvec * S_weight q h qvec := by
    have h1 := Finset.sum_filter_add_sum_filter_not
      ((Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧
          ∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h))
      (fun qvec => h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j))
      (fun qvec => lambda_vec qvec * S_weight q h qvec)
    have hfilter1 : ((Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧
            ∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h)).filter
          (fun qvec => h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)) =
        (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧
            (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) ∧
            h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)) := by
      ext qvec
      simp only [Finset.mem_filter]
      tauto
    have hfilter2 : ((Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧
            ∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h)).filter
          (fun qvec => ¬ h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)) =
        (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧
            (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) ∧
            ¬ h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)) := by
      ext qvec
      simp only [Finset.mem_filter]
      tauto
    rw [hfilter1, hfilter2] at h1
    rw [← h1, add_comm]
  rw [hsplit]
  have hsmall : ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧
          (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h) ∧
          ¬ h ≤ qvec j / Nat.gcd (qvec i₀) (qvec j)),
      lambda_vec qvec * S_weight q h qvec ≤
      Cflat * 9 ^ 16 * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32 := by
    refine le_trans (tfP_isolated_small hqsf hi₀j hi₀l hjl hcover) ?_
    have hY : (2 : ℝ) ≤ ((4 * h ^ 2 : ℕ) : ℝ) := by
      have h1 : 16 ≤ 4 * h ^ 2 := by nlinarith [hh]
      exact_mod_cast (by omega : 2 ≤ 4 * h ^ 2)
    refine le_trans (hflat h hh _ hY) ?_
    have hlog_eq : Real.log (2 * ((4 * h ^ 2 : ℕ) : ℝ)) =
        Real.log 8 + 2 * Real.log h := by
      have heq : 2 * ((4 * h ^ 2 : ℕ) : ℝ) = 8 * (h : ℝ) ^ 2 := by
        push_cast
        ring
      rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    have hlog8 : Real.log 8 ≤ 7 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
      norm_num at h
      exact h
    have hlog_nonneg : 0 ≤ Real.log (2 * ((4 * h ^ 2 : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      have h1 : (16 : ℝ) ≤ ((4 * h ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith [hh] : 16 ≤ 4 * h ^ 2)
      linarith
    have hlog_le : Real.log (2 * ((4 * h ^ 2 : ℕ) : ℝ)) ≤
        9 * (1 + Real.log h) := by
      rw [hlog_eq]
      linarith [hlog8, hlogh]
    have hpow : (Real.log (2 * ((4 * h ^ 2 : ℕ) : ℝ))) ^ 16 ≤
        9 ^ 16 * (1 + Real.log h) ^ 16 := by
      calc (Real.log (2 * ((4 * h ^ 2 : ℕ) : ℝ))) ^ 16
          ≤ (9 * (1 + Real.log h)) ^ 16 :=
            pow_le_pow_left₀ hlog_nonneg hlog_le 16
        _ = 9 ^ 16 * (1 + Real.log h) ^ 16 := by rw [mul_pow]
    have hP_ge : 1 ≤ (P q) ^ 32 := by
      have h1 : 1 ≤ P q := P_ge_one (NeZero.ne q)
      calc (1 : ℝ) = 1 ^ 32 := by norm_num
        _ ≤ (P q) ^ 32 := pow_le_pow_left₀ (by norm_num) h1 32
    have hfactor_nonneg : 0 ≤ Cflat * (h : ℝ) := by positivity
    calc Cflat * (h : ℝ) * (Real.log (2 * ((4 * h ^ 2 : ℕ) : ℝ))) ^ 16
        ≤ Cflat * (h : ℝ) * (9 ^ 16 * (1 + Real.log h) ^ 16) :=
          mul_le_mul_of_nonneg_left hpow hfactor_nonneg
      _ ≤ Cflat * 9 ^ 16 * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32 := by
          have hbase_nonneg :
              0 ≤ Cflat * (h : ℝ) * (9 ^ 16 * (1 + Real.log h) ^ 16) := by
            positivity
          have h := le_mul_of_one_le_right hbase_nonneg hP_ge
          refine le_trans h (le_of_eq ?_)
          ring
  have hlarge := tfP_isolated_large_sum hq1 hqsf hh hi₀j hi₀l hjl hcover
  have heq : (Cflat * 9 ^ 16 + 144) * (h : ℝ) * (1 + Real.log h) ^ 16 *
        (P q) ^ 32 =
      Cflat * 9 ^ 16 * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32 +
        144 * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32 := by ring
  rw [heq]
  exact add_le_add hsmall hlarge

/-! ## Assembly -/

-- \label{prop:U3}
theorem prop_U3 :
    ∃ C : ℝ, 0 < C ∧ ∀ (q h : ℕ) [NeZero q],
      1 < q → Squarefree q → 2 ≤ h →
      U3 q h ≤ C * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32 := by
  classical
  obtain ⟨Cflat, hCflat, hflat⟩ := lem_U3flat
  refine ⟨559872 + 3 * (Cflat * 9 ^ 16 + 144), by positivity, ?_⟩
  intro q h inst hq1 hqsf hh
  haveI := inst
  -- Restrict to admissible vectors.
  have hU3_adm : U3 q h =
      ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          Admissible,
        lambda_vec qvec * S_weight q h qvec := by
    unfold U3
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro qvec hqvec hnot
    have hna : ¬ Admissible qvec := by
      intro hadm
      exact hnot (Finset.mem_filter.mpr ⟨hqvec, hadm⟩)
    have hfact := tfP_qvec_facts hqsf hqvec
    rw [tfP_S_eq_zero_of_not_adm hqsf (fun i => (hfact i).1)
      (fun i => (hfact i).2.1) hna, mul_zero]
  -- Case I total.
  have hCaseI : ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧ tfP_CaseI h qvec),
      lambda_vec qvec * S_weight q h qvec ≤
      3 * 186624 * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32 := by
    calc ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧ tfP_CaseI h qvec),
        lambda_vec qvec * S_weight q h qvec
        ≤ ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
            (fun qvec => Admissible qvec ∧ tfP_CaseI h qvec),
          ∑ m : Fin 3, if (∀ l', l' ≠ m → 2 * h ≤ Nat.gcd (qvec m) (qvec l'))
            then lambda_vec qvec * S_weight q h qvec else 0 := by
          apply Finset.sum_le_sum
          intro qvec hqvec
          rw [Finset.mem_filter] at hqvec
          obtain ⟨m, hm⟩ := hqvec.2.2
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum ?_ (Finset.mem_univ m))
          · rw [ite_eq_left hm]
          · intro m' _
            split_ifs
            · exact tfP_term_nonneg q h qvec
            · exact le_rfl
      _ = ∑ m : Fin 3,
            ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
              (fun qvec => Admissible qvec ∧
                ∀ l', l' ≠ m → 2 * h ≤ Nat.gcd (qvec m) (qvec l')),
              lambda_vec qvec * S_weight q h qvec := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m _
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun qvec _ => rfl)
          ext qvec
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨h1, h2, -⟩, h3⟩
            exact ⟨h1, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨⟨h1, h2, ⟨m, h3⟩⟩, h3⟩
      _ ≤ ∑ _m : Fin 3,
            186624 * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32 := by
          apply Finset.sum_le_sum
          intro m _
          fin_cases m
          · exact tfP_caseI_sum (j := 1) (m := 0) (l := 2) hq1 hqsf hh
              (by decide) (by decide) (by decide) (by decide)
          · exact tfP_caseI_sum (j := 0) (m := 1) (l := 2) hq1 hqsf hh
              (by decide) (by decide) (by decide) (by decide)
          · exact tfP_caseI_sum (j := 0) (m := 2) (l := 1) hq1 hqsf hh
              (by decide) (by decide) (by decide) (by decide)
      _ = 3 * 186624 * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32 := by
          rw [Finset.sum_const, Finset.card_univ]
          norm_num
          ring
  -- Case II total.
  have hCaseII : ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        (fun qvec => Admissible qvec ∧ ¬ tfP_CaseI h qvec),
      lambda_vec qvec * S_weight q h qvec ≤
      3 * (Cflat * 9 ^ 16 + 144) * (h : ℝ) * (1 + Real.log h) ^ 16 *
        (P q) ^ 32 := by
    calc ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧ ¬ tfP_CaseI h qvec),
        lambda_vec qvec * S_weight q h qvec
        ≤ ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
            (fun qvec => Admissible qvec ∧ ¬ tfP_CaseI h qvec),
          ∑ i₀ : Fin 3, if (∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h)
            then lambda_vec qvec * S_weight q h qvec else 0 := by
          apply Finset.sum_le_sum
          intro qvec hqvec
          rw [Finset.mem_filter] at hqvec
          obtain ⟨i₀, hi₀⟩ := tfP_exists_isolated hqvec.2.2
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum ?_ (Finset.mem_univ i₀))
          · rw [ite_eq_left hi₀]
          · intro i₀' _
            split_ifs
            · exact tfP_term_nonneg q h qvec
            · exact le_rfl
      _ = ∑ i₀ : Fin 3,
            ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
              (fun qvec => Admissible qvec ∧
                ∀ t, t ≠ i₀ → Nat.gcd (qvec i₀) (qvec t) < 2 * h),
              lambda_vec qvec * S_weight q h qvec := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i₀ _
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun qvec _ => rfl)
          ext qvec
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨h1, h2, -⟩, h3⟩
            exact ⟨h1, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩
            refine ⟨⟨h1, h2, ?_⟩, h3⟩
            intro hCaseI
            obtain ⟨m, hm⟩ := hCaseI
            -- Center `m` and isolated `i₀` are incompatible: if `m ≠ i₀`,
            -- `gcd (qvec m) (qvec i₀) ≥ 2h` contradicts isolation at `i₀`;
            -- if `m = i₀`, any other index gives the contradiction.
            by_cases hm_eq : m = i₀
            · subst hm_eq
              have hex : ∃ t : Fin 3, t ≠ m := by
                fin_cases m
                · exact ⟨1, by decide⟩
                · exact ⟨0, by decide⟩
                · exact ⟨0, by decide⟩
              obtain ⟨t, ht⟩ := hex
              have h1 := hm t ht
              have h2 := h3 t ht
              omega
            · have h1 := hm i₀ (Ne.symm hm_eq)
              have h2 := h3 m hm_eq
              rw [Nat.gcd_comm] at h1
              omega
      _ ≤ ∑ _i₀ : Fin 3,
            (Cflat * 9 ^ 16 + 144) * (h : ℝ) * (1 + Real.log h) ^ 16 *
              (P q) ^ 32 := by
          apply Finset.sum_le_sum
          intro i₀ _
          fin_cases i₀
          · exact tfP_isolated_sum (i₀ := 0) (j := 1) (l := 2) hCflat hflat
              hq1 hqsf hh (by decide) (by decide) (by decide) (by decide)
          · exact tfP_isolated_sum (i₀ := 1) (j := 0) (l := 2) hCflat hflat
              hq1 hqsf hh (by decide) (by decide) (by decide) (by decide)
          · exact tfP_isolated_sum (i₀ := 2) (j := 0) (l := 1) hCflat hflat
              hq1 hqsf hh (by decide) (by decide) (by decide) (by decide)
      _ = 3 * (Cflat * 9 ^ 16 + 144) * (h : ℝ) * (1 + Real.log h) ^ 16 *
            (P q) ^ 32 := by
          rw [Finset.sum_const, Finset.card_univ]
          norm_num
          ring
  -- Combine.
  have hsplit : ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
        Admissible,
      lambda_vec qvec * S_weight q h qvec =
      (∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧ tfP_CaseI h qvec),
        lambda_vec qvec * S_weight q h qvec) +
      ∑ qvec ∈ (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧ ¬ tfP_CaseI h qvec),
        lambda_vec qvec * S_weight q h qvec := by
    have h1 := Finset.sum_filter_add_sum_filter_not
      ((Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter Admissible)
      (fun qvec => tfP_CaseI h qvec)
      (fun qvec => lambda_vec qvec * S_weight q h qvec)
    have hfilter1 : ((Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          Admissible).filter (fun qvec => tfP_CaseI h qvec) =
        (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧ tfP_CaseI h qvec) := by
      ext qvec
      simp only [Finset.mem_filter]
      tauto
    have hfilter2 : ((Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          Admissible).filter (fun qvec => ¬ tfP_CaseI h qvec) =
        (Fintype.piFinset (fun _ : Fin 3 => q.divisors.erase 1)).filter
          (fun qvec => Admissible qvec ∧ ¬ tfP_CaseI h qvec) := by
      ext qvec
      simp only [Finset.mem_filter]
      tauto
    rw [hfilter1, hfilter2] at h1
    rw [← h1]
  rw [hU3_adm, hsplit]
  have heq : (559872 + 3 * (Cflat * 9 ^ 16 + 144)) * (h : ℝ) *
        (1 + Real.log h) ^ 16 * (P q) ^ 32 =
      3 * 186624 * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32 +
        3 * (Cflat * 9 ^ 16 + 144) * (h : ℝ) * (1 + Real.log h) ^ 16 *
          (P q) ^ 32 := by ring
  rw [heq]
  exact add_le_add hCaseI hCaseII

end FourthMomentZ
