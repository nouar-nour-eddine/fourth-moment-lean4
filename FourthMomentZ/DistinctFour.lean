import FourthMomentZ.Defs
import FourthMomentZ.Prelim
import FourthMomentZ.Lattice
import FourthMomentZ.ThreeFractions

/-!
# Four Fractions with Distinct Denominators (Section 7 / `sec:distinct`)

Contains the main analytic bound for distinct denominators:
- `prop_D` (\label{prop:D})

## Roadmap of the proof in the paper (Section 7, proof of Proposition 7.1)
1. **Case I** (`Γ(qvec)` has a connected component of size ≥ 3):
   - Sub-case I.1: `Γ(qvec)` connected → spanning tree + `cor_box` + `lem_euler(iv)` → `T_I ≪ h (1 + log h) P^176`.
   - Sub-case I.2: component of size 3 → fix `a_1 ≠ 0`, apply `cor_box` to the 3-component + `lem_euler(iv)`.
2. **Case II** (every component of `Γ(qvec)` has size ≤ 2):
   - Partition indices into `{1,2}, {3,4}` with `gcd(q_i, q_j) < 2h` across pairs; decompose `q_1 = g u_1, q_2 = g u_2, q_3 = g' u_3, q_4 = g' u_4` via `lem_dec`.
   - Sub-case (a) `g ≥ h, g' ≥ h`: apply `lem_peel` twice + `lem_rho` + `lem_F(iii)` + `lem_euler(ii),(iii)` → `T_a ≤ 384 (3 + log h)^2 h P^42`.
   - Sub-case (b) `g' ≥ h > g`: apply `lem_peel` once + `lem_U3flat` + divisor bound `3^{ω(w)} ≪_ε h^ε` → `T_b ≪_ε h^{1+2ε} P^3`.
   - Sub-case (c) `g < h, g' < h`: `max q_i < 4 h^3`, shift `a_j` so `∑ a'_i/q_i = 0`, apply `thm_fractions` (using `hHB`) → `T_c ≪_ε h^{1+13ε}`.

## The Lean proof

It follows the roadmap, with these differences.
- Case I is one argument. `distinctFour_caseI` asks for three distinct indices `a, b, c` with
  `gcd(q_a, q_b) ≥ 2h` and `gcd(q_b, q_c) ≥ 2h`; they are permuted to `0, 1, 2`, the numerator
  `a 3` is fixed, and `cor_box` is applied to the path on three vertices. The bound is
  `46080 J^4 h P^176` with `J = distinctFour_J h ≤ 2 (1 + log h)` (`distinctFour_caseI_sum_le`,
  `distinctFour_J_le`).
- The decomposition in Case II is `distinctFour_decomp`, a decomposition of the kind of `lem_dec`
  that does not assume `x i ≠ 0`; `lem_dec` itself is not used in this file.
- The bounds of the three sub-cases are stated as `100000 (3 + log h)^2 h P^42`
  (`distinctFour_caseIIa_bound`), `C h^{1+ε} P^3` (`distinctFour_caseIIb_bound`) and
  `C h^{1+ε} P^4` (`distinctFour_caseIIc_bound`).
-/

open scoped BigOperators

namespace FourthMomentZ
/-! ## Circle map lemmas, and the denominator of `-t` -/

private theorem distinctFour_coe_add_nat (x : ℝ) (k : ℕ) :
    (((x + k : ℝ)) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [AddCircle.coe_add]
  have hk : (((k : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
    have : (k : ℝ) = (k : ℤ) • (1 : ℝ) := by simp
    rw [this, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [hk, add_zero]

private theorem distinctFour_coe_add_int (x : ℝ) (k : ℤ) :
    (((x + k : ℝ)) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [AddCircle.coe_add]
  have hk : (((k : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
    have : (k : ℝ) = k • (1 : ℝ) := by simp
    rw [this, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [hk, add_zero]

private theorem distinctFour_zmodToCircle_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    zmodToCircle q (a + b) = zmodToCircle q a + zmodToCircle q b := by
  unfold zmodToCircle
  rw [← AddCircle.coe_add]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hval : (a + b).val = (a.val + b.val) % q := ZMod.val_add a b
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a.val + b.val = (a + b).val + k * q := by
    refine ⟨(a.val + b.val) / q, ?_⟩
    rw [hval, mul_comm ((a.val + b.val) / q) q, Nat.mod_add_div]
  have hsum : ((a.val : ℝ) / q + (b.val : ℝ) / q)
      = ((a + b).val : ℝ) / q + k := by
    field_simp
    have hk' : (a.val : ℝ) + b.val = (a + b).val + k * q := by exact_mod_cast hk
    linarith [hk']
  rw [hsum, distinctFour_coe_add_nat]

private theorem distinctFour_zmodToCircle_zero {q : ℕ} [NeZero q] :
    zmodToCircle q (0 : ZMod q) = 0 := by
  unfold zmodToCircle
  simp

private theorem distinctFour_zmodToCircle_neg {q : ℕ} [NeZero q] (a : ZMod q) :
    zmodToCircle q (-a) = -zmodToCircle q a := by
  have h := distinctFour_zmodToCircle_add a (-a)
  rw [add_neg_cancel, distinctFour_zmodToCircle_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem distinctFour_den_neg {q : ℕ} [NeZero q] (hqsf : Squarefree q) (t : ZMod q) :
    den q (-t) = den q t := by
  apply den_eq_of_prime_dvd_val_iff hqsf
  intro p hp
  rw [prime_dvd_val_neg (Nat.dvd_of_mem_primeFactors hp)]


/-! ## Reduced representative of an element of `ZMod q` -/

/-- Numerator `a₀ ∈ [0, den x)` with `x = a₀ / den x` in `ℚ/ℤ`. -/
private def distinctFour_a0 (q : ℕ) (x : ZMod q) : ℕ :=
  x.val / (q / den q x)

/-- Signed representative in `(-den x / 2, den x / 2]`. -/
private def distinctFour_rep (q : ℕ) (x : ZMod q) : ℤ :=
  if 2 * distinctFour_a0 q x ≤ den q x then (distinctFour_a0 q x : ℤ)
  else (distinctFour_a0 q x : ℤ) - den q x

private theorem distinctFour_gcd_eq {q : ℕ} [NeZero q] (x : ZMod q) :
    Nat.gcd x.val q = q / den q x := by
  have hd : den q x * Nat.gcd x.val q = q :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right x.val q)
  have hdpos : 0 < den q x := den_pos (NeZero.ne q) x
  have hmul : den q x * (q / den q x) = q := Nat.mul_div_cancel' (den_dvd q x)
  exact Nat.mul_left_cancel hdpos (hd.trans hmul.symm)

private theorem distinctFour_val_eq {q : ℕ} [NeZero q] (x : ZMod q) :
    x.val = (q / den q x) * distinctFour_a0 q x := by
  unfold distinctFour_a0
  rw [← distinctFour_gcd_eq x]
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left x.val q)).symm

private theorem distinctFour_m_pos {q : ℕ} [NeZero q] (x : ZMod q) :
    0 < q / den q x :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (den_dvd q x))
    (den_pos (NeZero.ne q) x)

private theorem distinctFour_q_eq {q : ℕ} [NeZero q] (x : ZMod q) :
    q = (q / den q x) * den q x := by
  rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' (den_dvd q x)).symm

private theorem distinctFour_a0_lt {q : ℕ} [NeZero q] (x : ZMod q) :
    distinctFour_a0 q x < den q x := by
  set m := q / den q x with hm
  have h1 : m * distinctFour_a0 q x < q := by
    rw [← distinctFour_val_eq x]; exact ZMod.val_lt x
  have h2 : q = m * den q x := distinctFour_q_eq x
  exact Nat.lt_of_mul_lt_mul_left (h1.trans_eq h2)

private theorem distinctFour_coprime_a0 {q : ℕ} [NeZero q] (x : ZMod q) :
    Nat.Coprime (distinctFour_a0 q x) (den q x) := by
  set m := q / den q x with hm
  have hmpos : 0 < m := distinctFour_m_pos x
  have h : Nat.gcd (m * distinctFour_a0 q x) (m * den q x) = m := by
    have h1 := distinctFour_gcd_eq x
    rw [distinctFour_val_eq x, ← hm] at h1
    have h2 : Nat.gcd (m * distinctFour_a0 q x) (m * den q x)
        = Nat.gcd (m * distinctFour_a0 q x) q := by
      congr 1
      exact (distinctFour_q_eq x).symm
    rw [h2]
    exact h1
  rw [Nat.gcd_mul_left] at h
  exact Nat.mul_left_cancel hmpos (by simpa using h)

private theorem distinctFour_a0_pos {q : ℕ} [NeZero q] {x : ZMod q} (hx : x ≠ 0) :
    0 < distinctFour_a0 q x := by
  rcases Nat.eq_zero_or_pos (distinctFour_a0 q x) with h | h
  · exfalso; apply hx
    apply ZMod.val_injective q
    rw [distinctFour_val_eq x, h, mul_zero]
    simp
  · exact h

private theorem distinctFour_rep_cases (q : ℕ) (x : ZMod q) :
    distinctFour_rep q x = distinctFour_a0 q x ∨
    distinctFour_rep q x = (distinctFour_a0 q x : ℤ) - den q x := by
  unfold distinctFour_rep
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem distinctFour_rep_modEq (q : ℕ) (x : ZMod q) :
    distinctFour_rep q x ≡ (distinctFour_a0 q x : ℤ) [ZMOD den q x] := by
  rcases distinctFour_rep_cases q x with h | h
  · rw [h]
  · rw [h]
    exact Int.modEq_iff_dvd.mpr (by simp)

private theorem distinctFour_rep_abs_le {q : ℕ} [NeZero q] (x : ZMod q) :
    |(distinctFour_rep q x : ℝ)| ≤ den q x / 2 := by
  have ha0 := distinctFour_a0_lt x
  unfold distinctFour_rep
  split_ifs with h
  · push_cast
    rw [abs_of_nonneg (by positivity)]
    have h2 : (2 : ℝ) * distinctFour_a0 q x ≤ den q x := by exact_mod_cast h
    linarith
  · have hlt : den q x < 2 * distinctFour_a0 q x := Nat.lt_of_not_le h
    push_cast
    rw [abs_of_nonpos (by
      have h3 : (distinctFour_a0 q x : ℝ) ≤ den q x := by exact_mod_cast ha0.le
      linarith)]
    have h2 : (den q x : ℝ) < 2 * distinctFour_a0 q x := by exact_mod_cast hlt
    have h3 : (distinctFour_a0 q x : ℝ) < den q x := by exact_mod_cast ha0
    linarith

private theorem distinctFour_rep_gt {q : ℕ} [NeZero q] (x : ZMod q) :
    -(den q x : ℝ) / 2 < distinctFour_rep q x := by
  have hd : (0 : ℝ) < den q x := by exact_mod_cast den_pos (NeZero.ne q) x
  unfold distinctFour_rep
  split_ifs with h
  · push_cast
    have h2 : (0 : ℝ) ≤ distinctFour_a0 q x := by positivity
    linarith
  · have hlt : den q x < 2 * distinctFour_a0 q x := Nat.lt_of_not_le h
    have h2 : (den q x : ℝ) < 2 * distinctFour_a0 q x := by exact_mod_cast hlt
    push_cast
    linarith

private theorem distinctFour_rep_ne_zero {q : ℕ} [NeZero q] {x : ZMod q} (hx : x ≠ 0) :
    distinctFour_rep q x ≠ 0 := by
  have ha0 := distinctFour_a0_pos hx
  have ha0lt := distinctFour_a0_lt x
  unfold distinctFour_rep
  split_ifs with h
  · exact_mod_cast ha0.ne'
  · intro hcon
    have h1 : (distinctFour_a0 q x : ℤ) = den q x := by linarith [hcon]
    have h2 : distinctFour_a0 q x = den q x := by exact_mod_cast h1
    omega

private theorem distinctFour_norm_eq {q : ℕ} [NeZero q] (x : ZMod q) :
    normCircle (zmodToCircle q x) = |(distinctFour_rep q x : ℝ)| / den q x := by
  have hd : (0 : ℝ) < den q x := by exact_mod_cast den_pos (NeZero.ne q) x
  set m := q / den q x with hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast distinctFour_m_pos x
  have hnorm : normCircle (zmodToCircle q x) = (dhalf q x : ℝ) / q := by
    rw [normCircle_eq_norm, norm_zmodToCircle]
  have hdhalf : dhalf q x = m * min (distinctFour_a0 q x)
      (den q x - distinctFour_a0 q x) := by
    unfold dhalf
    rw [distinctFour_val_eq x, ← hm]
    have hsub : q - m * distinctFour_a0 q x = m * (den q x - distinctFour_a0 q x) := by
      have h1 : q - m * distinctFour_a0 q x = m * den q x - m * distinctFour_a0 q x := by
        congr 1
        exact distinctFour_q_eq x
      rw [h1, Nat.mul_sub]
    rw [hsub]
    rcases le_total (distinctFour_a0 q x) (den q x - distinctFour_a0 q x) with hle | hle
    · rw [min_eq_left hle, min_eq_left (Nat.mul_le_mul_left m hle)]
    · rw [min_eq_right hle, min_eq_right (Nat.mul_le_mul_left m hle)]
  have hrepabs : |(distinctFour_rep q x : ℝ)|
      = min (distinctFour_a0 q x) (den q x - distinctFour_a0 q x) := by
    have ha0lt := distinctFour_a0_lt x
    unfold distinctFour_rep
    split_ifs with h
    · push_cast
      rw [abs_of_nonneg (by positivity),
        min_eq_left (by exact_mod_cast (by omega : distinctFour_a0 q x
          ≤ den q x - distinctFour_a0 q x))]
    · have hlt : den q x < 2 * distinctFour_a0 q x := Nat.lt_of_not_le h
      push_cast
      rw [abs_of_nonpos (by
        have h3 : (distinctFour_a0 q x : ℝ) ≤ den q x := by exact_mod_cast ha0lt.le
        linarith), min_eq_right (by exact_mod_cast (by omega :
          den q x - distinctFour_a0 q x ≤ distinctFour_a0 q x))]
      rw [Nat.cast_sub ha0lt.le]
      push_cast
      ring
  rw [hnorm, hdhalf, hrepabs]
  have hq' : (q : ℝ) = m * den q x := by
    have h : q = m * den q x := distinctFour_q_eq x
    exact_mod_cast h
  rw [hq']
  push_cast
  field_simp

private theorem distinctFour_circle_eq_rep {q : ℕ} [NeZero q] (x : ZMod q) :
    zmodToCircle q x
      = (((distinctFour_rep q x : ℝ) / den q x : ℝ) : AddCircle (1 : ℝ)) := by
  have hd : (0 : ℝ) < den q x := by exact_mod_cast den_pos (NeZero.ne q) x
  set m := q / den q x with hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast distinctFour_m_pos x
  have hval : (x.val : ℝ) / q = distinctFour_a0 q x / den q x := by
    rw [distinctFour_val_eq x, ← hm]
    have hq' : (q : ℝ) = m * den q x := by
      have h : q = m * den q x := distinctFour_q_eq x
      exact_mod_cast h
    rw [hq']
    push_cast
    field_simp
  unfold zmodToCircle
  rw [hval]
  rcases distinctFour_rep_cases q x with h | h
  · rw [h]
    push_cast
    ring_nf
  · rw [h]
    push_cast
    have hsub : ((distinctFour_a0 q x : ℝ) - den q x) / den q x
        = distinctFour_a0 q x / den q x - 1 := by
      field_simp
    rw [hsub]
    have h1 : ((distinctFour_a0 q x : ℝ) / den q x - 1)
        = (distinctFour_a0 q x : ℝ) / den q x + (-1 : ℤ) := by
      push_cast
      ring
    rw [h1, distinctFour_coe_add_int]

private theorem distinctFour_rep_rat {q : ℕ} [NeZero q] (x : ZMod q) :
    ∃ k : ℤ, (distinctFour_rep q x : ℚ) / den q x = (x.val : ℚ) / q + k := by
  have hd : (den q x : ℚ) ≠ 0 := by
    exact_mod_cast (den_pos (NeZero.ne q) x).ne'
  set m := q / den q x with hm
  have hmpos : (m : ℚ) ≠ 0 := by exact_mod_cast (distinctFour_m_pos x).ne'
  have hval : (distinctFour_a0 q x : ℚ) / den q x = (x.val : ℚ) / q := by
    rw [distinctFour_val_eq x, ← hm]
    have hq' : (q : ℚ) = m * den q x := by
      have h : q = m * den q x := distinctFour_q_eq x
      exact_mod_cast h
    rw [hq']
    push_cast
    field_simp
  rcases distinctFour_rep_cases q x with h | h
  · refine ⟨0, ?_⟩
    rw [h]
    push_cast
    rw [hval]
    simp
  · refine ⟨-1, ?_⟩
    rw [h]
    push_cast
    rw [sub_div, div_self hd, ← hval]
    ring

/-- An element is determined by its denominator and the class of its representative. -/
private theorem distinctFour_eq_of_den_rep_modEq {q : ℕ} [NeZero q] {x y : ZMod q}
    (hden : den q x = den q y)
    (hrep : distinctFour_rep q x ≡ distinctFour_rep q y [ZMOD den q x]) :
    x = y := by
  have h1 : (distinctFour_a0 q x : ℤ) ≡ (distinctFour_a0 q y : ℤ) [ZMOD den q x] := by
    have hx := distinctFour_rep_modEq q x
    have hy := distinctFour_rep_modEq q y
    rw [← hden] at hy
    exact (hx.symm.trans hrep).trans hy
  have h2 : distinctFour_a0 q x ≡ distinctFour_a0 q y [MOD den q x] :=
    Int.natCast_modEq_iff.mp h1
  have ha0 : distinctFour_a0 q x = distinctFour_a0 q y := by
    apply Nat.ModEq.eq_of_lt_of_lt h2 (distinctFour_a0_lt x)
    rw [hden]; exact distinctFour_a0_lt y
  apply ZMod.val_injective q
  rw [distinctFour_val_eq x, distinctFour_val_eq y, hden, ha0]


/-! ## Solutions, admissibility, permutations -/

private theorem distinctFour_mem_Sol {q k : ℕ} [NeZero q] {qvec : Fin k → ℕ}
    {x : Fin k → ZMod q} :
    x ∈ Sol q qvec ↔ (∀ i, den q (x i) = qvec i) ∧ ∑ i, x i = 0 := by
  unfold Sol Fset
  simp [Finset.mem_filter, Fintype.mem_piFinset]

private theorem distinctFour_sol_empty_of_not_admissible {q k : ℕ} [NeZero q]
    (hqsf : Squarefree q) {qvec : Fin k → ℕ} (hqvec : ∀ i, qvec i ∣ q)
    (hnadm : ¬ Admissible qvec) :
    Sol q qvec = ∅ := by
  classical
  unfold Admissible at hnadm
  push_neg at hnadm
  obtain ⟨p, hp, hcard⟩ := hnadm
  rw [Finset.mem_biUnion] at hp
  obtain ⟨i, -, hpi⟩ := hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpi
  have hpdvdqi : p ∣ qvec i := Nat.dvd_of_mem_primeFactors hpi
  have hpq : p ∈ q.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpp, hpdvdqi.trans (hqvec i), NeZero.ne q⟩
  have hmem : i ∈ Finset.univ.filter (fun j => p ∣ qvec j) := by
    simp [hpdvdqi]
  have hcard1 : (Finset.univ.filter (fun j => p ∣ qvec j)).card = 1 := by
    have hpos : 0 < (Finset.univ.filter (fun j => p ∣ qvec j)).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  have hfilter : Finset.univ.filter (fun j => p ∣ qvec j) = {i} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have hai : a = i := by
      have hi : i ∈ ({a} : Finset (Fin k)) := ha ▸ hmem
      exact (Finset.mem_singleton.mp hi).symm
    rw [ha, hai]
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  rw [distinctFour_mem_Sol] at hx
  obtain ⟨hden, hsum⟩ := hx
  have hnotdvd : ∀ j, j ≠ i → ¬ p ∣ qvec j := by
    intro j hji hpd
    have : j ∈ Finset.univ.filter (fun j => p ∣ qvec j) := by simp [hpd]
    rw [hfilter] at this
    exact hji (by simpa using this)
  have hsumi : ∑ j ∈ Finset.univ.erase i, x j = -x i := by
    have h := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    rw [hsum] at h
    exact eq_neg_of_add_eq_zero_right h
  have hdvd1 : p ∣ (∑ j ∈ Finset.univ.erase i, x j).val := by
    apply prime_dvd_val_sum (Nat.dvd_of_mem_primeFactors hpq)
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have h1 : ¬ p ∣ den q (x j) := by
      rw [hden j]; exact hnotdvd j hji
    by_contra hc
    exact h1 ((prime_dvd_den_iff hqsf hpq (x j)).mpr hc)
  rw [hsumi, prime_dvd_val_neg (Nat.dvd_of_mem_primeFactors hpq)] at hdvd1
  have h2 : p ∣ den q (x i) := by rw [hden i]; exact hpdvdqi
  exact (prime_dvd_den_iff hqsf hpq (x i)).mp h2 hdvd1

private theorem distinctFour_S_weight_perm {q h k : ℕ} [NeZero q]
    (qvec : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    S_weight q h (qvec ∘ σ) = S_weight q h qvec := by
  classical
  unfold S_weight
  apply Finset.sum_equiv (Equiv.piCongrLeft' (fun _ => ZMod q) σ)
  · intro x
    rw [distinctFour_mem_Sol, distinctFour_mem_Sol]
    constructor
    · rintro ⟨hden, hsum⟩
      refine ⟨fun i => ?_, ?_⟩
      · have := hden (σ.symm i)
        simpa using this
      · exact (Equiv.sum_comp σ.symm x).trans hsum
    · rintro ⟨hden, hsum⟩
      refine ⟨fun i => ?_, ?_⟩
      · have := hden (σ i)
        simpa using this
      · exact (Equiv.sum_comp σ.symm x) ▸ hsum
  · intro x _
    exact (Equiv.prod_comp σ.symm (fun i => F_weight h (zmodToCircle q (x i)))).symm

private theorem distinctFour_lambda_perm {k : ℕ} (qvec : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) :
    lambda_vec (qvec ∘ σ) = lambda_vec qvec := by
  unfold lambda_vec
  exact Equiv.prod_comp σ (fun i => (1 : ℝ) / Nat.totient (qvec i))

private theorem distinctFour_L_perm {k : ℕ} (qvec : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) :
    L_vec (qvec ∘ σ) = L_vec qvec := by
  unfold L_vec
  rw [← Finset.lcm_image]
  congr 1
  exact Finset.image_univ_equiv σ

private theorem distinctFour_prod_perm {k : ℕ} (qvec : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) :
    (∏ i, (qvec ∘ σ) i) = ∏ i, qvec i :=
  Equiv.prod_comp σ qvec

private theorem distinctFour_admissible_perm {k : ℕ} {qvec : Fin k → ℕ}
    (σ : Equiv.Perm (Fin k)) (hadm : Admissible qvec) :
    Admissible (qvec ∘ σ) := by
  intro p hp
  rw [Finset.mem_biUnion] at hp
  obtain ⟨i, -, hpi⟩ := hp
  have hp' : p ∈ Finset.univ.biUnion (fun i => (qvec i).primeFactors) := by
    rw [Finset.mem_biUnion]
    exact ⟨σ i, Finset.mem_univ _, hpi⟩
  have hcard := hadm p hp'
  have heq : (Finset.univ.filter (fun j => p ∣ (qvec ∘ σ) j)).card
      = (Finset.univ.filter (fun j => p ∣ qvec j)).card := by
    apply Finset.card_bij (fun j _ => σ j)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa using hj
  rw [heq]
  exact hcard

/-! ## Products of distinct primes -/

private theorem distinctFour_prod_primes_dvd {s : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ n) :
    (∏ p ∈ s, p) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hap : a.Prime := hprime a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hpp : p.Prime := hprime p (Finset.mem_insert_of_mem hp)
      exact (Nat.coprime_primes hap hpp).mpr (fun h => ha (h ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private theorem distinctFour_squarefree_dvd_of_prime_dvd {d n : ℕ}
    (hsf : Squarefree d) (h : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ n) :
    d ∣ n := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
  apply distinctFour_prod_primes_dvd
  · intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  · intro p hp
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-! ## Prime-component decomposition (lem:dec without nonvanishing) -/

private theorem distinctFour_decomp {q k : ℕ} [NeZero q] (hqsf : Squarefree q)
    (x : Fin k → ZMod q) (hxsum : ∑ i, x i = 0)
    (Pset : Finset ℕ) (hP : Pset ⊆ q.primeFactors) :
    let α := fun i => ∑ p ∈ Pset, primeComp q p (x i)
    let y := fun i => x i - α i
    (∑ i, α i = 0) ∧ (∑ i, y i = 0) ∧ (∀ i, x i = α i + y i) ∧
    (∀ i, den q (α i) = ∏ p ∈ Pset.filter (fun p => p ∣ den q (x i)), p) ∧
    (∀ i, y i = ∑ p ∈ q.primeFactors \ Pset, primeComp q p (x i)) ∧
    (∀ i, den q (y i)
      = ∏ p ∈ (q.primeFactors \ Pset).filter (fun p => p ∣ den q (x i)), p) := by
  intro α y
  have hαsum : ∑ i, α i = 0 := by
    show ∑ i, ∑ p ∈ Pset, primeComp q p (x i) = 0
    rw [Finset.sum_comm]
    simp only [← primeComp_sum, hxsum, primeComp_zero, Finset.sum_const_zero]
  have hy : ∀ i, y i = ∑ p ∈ q.primeFactors \ Pset, primeComp q p (x i) := by
    intro i
    have hs := Finset.sum_sdiff (f := fun p => primeComp q p (x i)) hP
    rw [sum_primeComp_all hqsf (x i)] at hs
    have h1 : y i = x i - ∑ p ∈ Pset, primeComp q p (x i) := rfl
    rw [h1, sub_eq_iff_eq_add]
    exact hs.symm
  have hden : ∀ (S : Finset ℕ), S ⊆ q.primeFactors → ∀ i,
      den q (∑ p ∈ S, primeComp q p (x i))
        = ∏ p ∈ S.filter (fun p => p ∣ den q (x i)), p := by
    intro S hS i
    rw [den_eq_prod hqsf]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hd⟩
      rw [prime_dvd_den_sum_primeComp hqsf hp S hS] at hd
      exact ⟨hd.1, hd.2⟩
    · rintro ⟨hp, hd⟩
      have hpq : p ∈ q.primeFactors := hS hp
      exact ⟨hpq, (prime_dvd_den_sum_primeComp hqsf hpq S hS _).mpr ⟨hp, hd⟩⟩
  refine ⟨hαsum, ?_, fun i => by show x i = α i + (x i - α i); rw [add_sub_cancel],
    fun i => hden Pset hP i, hy, fun i => by
      rw [hy i]; exact hden _ Finset.sdiff_subset i⟩
  show ∑ i, (x i - α i) = 0
  rw [Finset.sum_sub_distrib, hxsum, hαsum, sub_zero]


/-! ## Dyadic shells -/

/-- `J` with `h ≤ 2^J < 2h`. -/
private def distinctFour_J (h : ℕ) : ℕ := Nat.log 2 (2 * h - 1)

private theorem distinctFour_J_spec {h : ℕ} (hh : 2 ≤ h) :
    1 ≤ distinctFour_J h ∧ h ≤ 2 ^ distinctFour_J h ∧ 2 ^ distinctFour_J h < 2 * h := by
  unfold distinctFour_J
  have h1 : 2 ^ Nat.log 2 (2 * h - 1) ≤ 2 * h - 1 :=
    Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 * h - 1 < 2 ^ (Nat.log 2 (2 * h - 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  rw [pow_succ] at h2
  have hJ1 : h ≤ 2 ^ Nat.log 2 (2 * h - 1) := by omega
  have hJ2 : 2 ^ Nat.log 2 (2 * h - 1) < 2 * h := by omega
  have hJ3 : 1 ≤ Nat.log 2 (2 * h - 1) := by
    rcases Nat.eq_zero_or_pos (Nat.log 2 (2 * h - 1)) with h0 | h0
    · rw [h0] at hJ1
      simp at hJ1
      omega
    · exact h0
  exact ⟨hJ3, hJ1, hJ2⟩

private theorem distinctFour_J_le {h : ℕ} (hh : 2 ≤ h) :
    (distinctFour_J h : ℝ) ≤ 2 * (1 + Real.log h) := by
  obtain ⟨-, -, hlt⟩ := distinctFour_J_spec hh
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlogh : 0 ≤ Real.log (h : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ h)
  have h1 : ((2 ^ distinctFour_J h : ℕ) : ℝ) ≤ 2 * h := by exact_mod_cast hlt.le
  have h2 : Real.log ((2 ^ distinctFour_J h : ℕ) : ℝ) ≤ Real.log (2 * h) := by
    apply Real.log_le_log _ h1
    positivity
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
  have h3 : Real.log (2 * (h : ℝ)) = Real.log 2 + Real.log h := by
    rw [Real.log_mul (by norm_num) (by positivity)]
  rw [h3] at h2
  have hJ : (0 : ℝ) ≤ distinctFour_J h := by positivity
  nlinarith [h2, hlog2, hlogh, hJ]

private theorem distinctFour_F_dyadic {q h : ℕ} [NeZero q] (hh : 2 ≤ h)
    {x : ZMod q} (hx : x ≠ 0) :
    F_weight h (zmodToCircle q x)
      ≤ ∑ j ∈ Finset.Icc 1 (distinctFour_J h),
          (if normCircle (zmodToCircle q x) ≤ 1 / (2 : ℝ) ^ j
           then (2 : ℝ) ^ (j + 1) else 0) := by
  classical
  set F := F_weight h (zmodToCircle q x) with hFdef
  have hFh : F ≤ h := F_le_h h _
  have hF2 : 2 ≤ F := by
    unfold F_weight at hFdef
    rw [hFdef]
    split_ifs with hn
    · exact_mod_cast hh
    · have hnormpos : 0 < normCircle (zmodToCircle q x) :=
        lt_of_le_of_ne (by
          rw [normCircle_eq_norm]; exact norm_nonneg _) (Ne.symm hn)
      have hnormle : normCircle (zmodToCircle q x) ≤ 1 / 2 := by
        rw [normCircle_eq_norm]; exact norm_le_half _
      have h1 : (2 : ℝ) ≤ 1 / normCircle (zmodToCircle q x) := by
        have h := one_div_le_one_div_of_le hnormpos hnormle
        norm_num at h
        rwa [one_div]
      exact le_min (by exact_mod_cast hh) h1
  set n := ⌊F⌋₊ with hn
  have hn2 : 2 ≤ n := by
    rw [hn, Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ F)]
    exact_mod_cast hF2
  set j := Nat.log 2 n with hj
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exfalso
      have hlt : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      rw [h0] at hlt
      simp at hlt
      omega
    · exact h0
  have hpowj : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hFlt : F < (2 : ℝ) ^ (j + 1) := by
    have h1 : F < n + 1 := Nat.lt_floor_add_one F
    have h2 : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h3 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
      have : n + 1 ≤ 2 ^ (j + 1) := h2
      exact_mod_cast this
    linarith
  have hjJ : j ≤ distinctFour_J h := by
    obtain ⟨-, hhJ, -⟩ := distinctFour_J_spec hh
    by_contra hcon
    push Not at hcon
    have h1 : 2 ^ (distinctFour_J h + 1) ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by norm_num) hcon
    have h2 : (2 : ℝ) ^ j ≤ F := by
      have h3 : ((2 ^ j : ℕ) : ℝ) ≤ n := by exact_mod_cast hpowj
      have h4 : (n : ℝ) ≤ F := Nat.floor_le (by linarith)
      push_cast at h3
      linarith
    have h3 : h < 2 ^ j := by
      have h4 : 2 * h ≤ 2 ^ (distinctFour_J h + 1) := by
        rw [pow_succ]
        omega
      omega
    have h5 : (h : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast h3
    linarith
  have hnormj : normCircle (zmodToCircle q x) ≤ 1 / (2 : ℝ) ^ j := by
    by_cases hn0 : normCircle (zmodToCircle q x) = 0
    · rw [hn0]
      positivity
    · have hnormpos : 0 < normCircle (zmodToCircle q x) :=
        lt_of_le_of_ne (by
          rw [normCircle_eq_norm]; exact norm_nonneg _) (Ne.symm hn0)
      have hFle : F ≤ 1 / normCircle (zmodToCircle q x) := by
        rw [hFdef]
        unfold F_weight
        rw [if_neg hn0]
        exact min_le_right _ _
      have h2j : (2 : ℝ) ^ j ≤ F := by
        have h3 : ((2 ^ j : ℕ) : ℝ) ≤ n := by exact_mod_cast hpowj
        have h4 : (n : ℝ) ≤ F := Nat.floor_le (by linarith)
        push_cast at h3
        linarith
      have h3 : (2 : ℝ) ^ j ≤ 1 / normCircle (zmodToCircle q x) := le_trans h2j hFle
      have h4 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 ^ j) h3
      rwa [one_div_one_div] at h4
  calc F ≤ (2 : ℝ) ^ (j + 1) := hFlt.le
    _ = (if normCircle (zmodToCircle q x) ≤ 1 / (2 : ℝ) ^ j
          then (2 : ℝ) ^ (j + 1) else 0) := by rw [if_pos hnormj]
    _ ≤ ∑ j' ∈ Finset.Icc 1 (distinctFour_J h),
          (if normCircle (zmodToCircle q x) ≤ 1 / (2 : ℝ) ^ j'
           then (2 : ℝ) ^ (j' + 1) else 0) := by
        apply Finset.single_le_sum (f := fun j' =>
          if normCircle (zmodToCircle q x) ≤ 1 / (2 : ℝ) ^ j'
          then (2 : ℝ) ^ (j' + 1) else 0)
        · intro j' _
          split_ifs <;> positivity
        · exact Finset.mem_Icc.mpr ⟨hj1, hjJ⟩

private theorem distinctFour_shell_bound {q h : ℕ} [NeZero q] (hh : 2 ≤ h)
    {qvec : Fin 4 → ℕ} (hqvec : ∀ i, 1 < qvec i) :
    S_weight q h qvec
      ≤ 16 * ∑ jvec ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h)),
          (∏ i, (2 : ℝ) ^ (jvec i)) *
            (((Sol q qvec).filter (fun x => ∀ i,
              normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i))).card : ℝ) := by
  classical
  unfold S_weight
  have hterm : ∀ x ∈ Sol q qvec,
      (∏ i, F_weight h (zmodToCircle q (x i)))
        ≤ ∑ jvec ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h)),
            (16 * ∏ i, (2 : ℝ) ^ (jvec i)) *
              (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)
               then 1 else 0) := by
    intro x hx
    rw [distinctFour_mem_Sol] at hx
    have hxne : ∀ i, x i ≠ 0 := by
      intro i hi
      have : den q (x i) = 1 := (den_eq_one_iff_eq_zero (x i)).mpr hi
      rw [hx.1 i] at this
      have := hqvec i
      omega
    calc (∏ i, F_weight h (zmodToCircle q (x i)))
        ≤ ∏ i, ∑ j ∈ Finset.Icc 1 (distinctFour_J h),
            (if normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ j
             then (2 : ℝ) ^ (j + 1) else 0) := by
          apply Finset.prod_le_prod₀
          · intro i _
            exact F_nonneg h _
          · intro i _
            exact distinctFour_F_dyadic hh (hxne i)
      _ = ∑ jvec ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h)),
            ∏ i, (if normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)
                  then (2 : ℝ) ^ (jvec i + 1) else 0) := by
          exact Finset.prod_univ_sum _ _
      _ = ∑ jvec ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h)),
            (16 * ∏ i, (2 : ℝ) ^ (jvec i)) *
              (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)
               then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro jvec _
          by_cases hall : ∀ i, normCircle (zmodToCircle q (x i))
              ≤ 1 / (2 : ℝ) ^ (jvec i)
          · rw [if_pos hall, mul_one]
            have : (∏ i, (if normCircle (zmodToCircle q (x i))
                    ≤ 1 / (2 : ℝ) ^ (jvec i) then (2 : ℝ) ^ (jvec i + 1) else 0))
                = ∏ i, (2 : ℝ) ^ (jvec i + 1) := by
              apply Finset.prod_congr rfl
              intro i _
              rw [if_pos (hall i)]
            rw [this]
            have h2 : (∏ i : Fin 4, (2 : ℝ) ^ (jvec i + 1))
                = 16 * ∏ i, (2 : ℝ) ^ (jvec i) := by
              rw [Finset.prod_congr rfl (g := fun i => 2 * (2 : ℝ) ^ (jvec i))
                (fun i _ => by rw [pow_succ'])]
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin]
              norm_num
            exact h2
          · rw [if_neg hall, mul_zero]
            obtain ⟨i, hi⟩ := not_forall.mp hall
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            rw [if_neg hi]
  calc (∑ x ∈ Sol q qvec, ∏ i, F_weight h (zmodToCircle q (x i)))
      ≤ ∑ x ∈ Sol q qvec,
          ∑ jvec ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h)),
            (16 * ∏ i, (2 : ℝ) ^ (jvec i)) *
              (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)
               then 1 else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ jvec ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h)),
          ∑ x ∈ Sol q qvec,
            (16 * ∏ i, (2 : ℝ) ^ (jvec i)) *
              (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)
               then 1 else 0) :=
        Finset.sum_comm
    _ = 16 * ∑ jvec ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h)),
          (∏ i, (2 : ℝ) ^ (jvec i)) *
            (((Sol q qvec).filter (fun x => ∀ i,
              normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i))).card : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro jvec _
        rw [← Finset.mul_sum]
        have hsum : (∑ x ∈ Sol q qvec,
              (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)
               then (1 : ℝ) else 0))
            = (((Sol q qvec).filter (fun x => ∀ i,
                normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i))).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum]
        ring

/-! ## Case I: a triple with large gcds -/

private theorem distinctFour_L_pos {k : ℕ} {qvec : Fin k → ℕ}
    (hq : ∀ i, 0 < qvec i) (i : Fin k) : 0 < L_vec qvec := by
  unfold L_vec
  rcases Nat.eq_zero_or_pos (Finset.univ.lcm qvec) with h0 | h0
  · exfalso
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    exact (hq j).ne' hj
  · exact h0

private theorem distinctFour_L_triple_eq {q : ℕ} (hqsf : Squarefree q)
    {qvec : Fin 4 → ℕ} (hqvec : ∀ i, qvec i ∣ q) (hqvec1 : ∀ i, 1 < qvec i)
    (hadm : Admissible qvec) :
    L_vec (qvec ∘ Fin.castSucc) = L_vec qvec := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i _
    exact Finset.dvd_lcm (Finset.mem_univ i.castSucc)
  · apply Finset.lcm_dvd
    intro i _
    fin_cases i
    · exact Finset.dvd_lcm (Finset.mem_univ (0 : Fin 3))
    · exact Finset.dvd_lcm (Finset.mem_univ (1 : Fin 3))
    · exact Finset.dvd_lcm (Finset.mem_univ (2 : Fin 3))
    · -- qvec 3 ∣ lcm of the triple, by admissibility
      apply distinctFour_squarefree_dvd_of_prime_dvd (hqsf.squarefree_of_dvd (hqvec 3))
      intro p hp hpdvd
      have hp' : p ∈ Finset.univ.biUnion (fun i => (qvec i).primeFactors) := by
        rw [Finset.mem_biUnion]
        exact ⟨3, Finset.mem_univ 3,
          Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by
            have h1 := hqvec1 3
            omega⟩⟩
      have hcard := hadm p hp'
      obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard
      have hex : ∃ j, j ≠ 3 ∧ p ∣ qvec j := by
        by_cases ha3 : a = 3
        · refine ⟨b, fun hb3 => hab (ha3.trans hb3.symm), ?_⟩
          exact (Finset.mem_filter.mp hb).2
        · exact ⟨a, ha3, (Finset.mem_filter.mp ha).2⟩
      obtain ⟨j, hj3, hpj⟩ := hex
      fin_cases j
      · exact hpj.trans (Finset.dvd_lcm (Finset.mem_univ (0 : Fin 3)))
      · exact hpj.trans (Finset.dvd_lcm (Finset.mem_univ (1 : Fin 3)))
      · exact hpj.trans (Finset.dvd_lcm (Finset.mem_univ (2 : Fin 3)))
      · exact absurd rfl hj3

private theorem distinctFour_card_int_box_le {n : ℝ} (hn : 0 ≤ n) :
    (((Finset.Icc (-⌊n⌋) ⌊n⌋).erase 0).card : ℝ) ≤ 2 * n := by
  have hfloor : 0 ≤ ⌊n⌋ := Int.floor_nonneg.mpr hn
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-⌊n⌋) ⌊n⌋ := by
    rw [Finset.mem_Icc]
    omega
  rw [Finset.card_erase_of_mem h0mem, Int.card_Icc]
  have h1 : (⌊n⌋ + 1 - -⌊n⌋).toNat = 2 * ⌊n⌋.toNat + 1 := by omega
  rw [h1]
  have h2 : (⌊n⌋.toNat : ℝ) ≤ n := by
    have h := Int.floor_le n
    have hcast : (⌊n⌋.toNat : ℝ) = (⌊n⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfloor]
    rwa [hcast]
  have h3 : ((2 * ⌊n⌋.toNat + 1 - 1 : ℕ) : ℝ) = 2 * ⌊n⌋.toNat := by
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  rw [h3]
  linarith


private theorem distinctFour_shell_count_le {q h : ℕ} [NeZero q] (hqsf : Squarefree q)
    (hh : 2 ≤ h) {qvec : Fin 4 → ℕ} (hqvec : ∀ i, qvec i ∣ q)
    (hqvec1 : ∀ i, 1 < qvec i) (hadm : Admissible qvec)
    (hg01 : 2 * h ≤ Nat.gcd (qvec 0) (qvec 1))
    (hg12 : 2 * h ≤ Nat.gcd (qvec 1) (qvec 2))
    {jvec : Fin 4 → ℕ} (hj : ∀ i, 1 ≤ jvec i ∧ jvec i ≤ distinctFour_J h) :
    (((Sol q qvec).filter (fun x => ∀ i,
        normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i))).card : ℝ)
      ≤ 2880 * h * (∏ i, (qvec i : ℝ))
          / ((∏ i, (2 : ℝ) ^ (jvec i)) * L_vec qvec) := by
  classical
  set r : Fin 4 → ℝ := fun i => (2 : ℝ) ^ (jvec i) with hrdef
  set n : Fin 4 → ℝ := fun i => (qvec i : ℝ) / r i with hndef
  have hrpos : ∀ i, 0 < r i := fun i => by positivity
  have hqpos : ∀ i, (0 : ℝ) < qvec i := fun i => by
    exact_mod_cast (by have := hqvec1 i; omega : 0 < qvec i)
  have hnpos : ∀ i, 0 < n i := fun i => div_pos (hqpos i) (hrpos i)
  have hrle : ∀ i, r i ≤ 2 * h := by
    intro i
    obtain ⟨-, -, hJlt⟩ := distinctFour_J_spec hh
    have h1 : (2 : ℝ) ^ (jvec i) ≤ (2 : ℝ) ^ (distinctFour_J h) :=
      pow_le_pow_right₀ (by norm_num) (hj i).2
    have h2 : ((2 ^ distinctFour_J h : ℕ) : ℝ) < 2 * h := by exact_mod_cast hJlt
    have h3 : (2 : ℝ) ^ (distinctFour_J h) < 2 * h := by
      push_cast at h2
      exact h2
    exact le_trans h1 h3.le
  have hLpos : (0 : ℝ) < L_vec qvec := by
    exact_mod_cast distinctFour_L_pos (fun i => by have := hqvec1 i; omega) 0
  set A := (Sol q qvec).filter (fun x => ∀ i,
    normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)) with hAdef
  set repVec : (Fin 4 → ZMod q) → (Fin 4 → ℤ) :=
    fun x i => distinctFour_rep q (x i) with hrepdef
  set A' := A.image repVec with hA'def
  have hcardA : A'.card = A.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    rw [Finset.mem_coe, hAdef, Finset.mem_filter] at hx hy
    rw [distinctFour_mem_Sol] at hx hy
    funext i
    apply distinctFour_eq_of_den_rep_modEq (x := x i) (y := y i)
    · rw [hx.1.1 i, hy.1.1 i]
    · have h1 : distinctFour_rep q (x i) = distinctFour_rep q (y i) :=
        congrFun hxy i
      rw [h1]
  -- properties of representatives
  have ha_prop : ∀ a ∈ A',
      (∀ i, |(a i : ℝ)| ≤ n i ∧ a i ≠ 0) ∧
      ∃ m : ℤ, (∑ i, (a i : ℚ) / qvec i) = m ∧ -2 ≤ m ∧ m ≤ 2 := by
    intro a ha
    rw [hA'def, Finset.mem_image] at ha
    obtain ⟨x, hxA, rfl⟩ := ha
    rw [hAdef, Finset.mem_filter] at hxA
    obtain ⟨hxSol, hshell⟩ := hxA
    rw [distinctFour_mem_Sol] at hxSol
    obtain ⟨hden, hsum⟩ := hxSol
    have hxne : ∀ i, x i ≠ 0 := by
      intro i hi
      have h1 : den q (x i) = 1 := (den_eq_one_iff_eq_zero (x i)).mpr hi
      rw [hden i] at h1
      have := hqvec1 i
      omega
    constructor
    · intro i
      refine ⟨?_, distinctFour_rep_ne_zero (hxne i)⟩
      have hnorm := distinctFour_norm_eq (x i)
      rw [hden i] at hnorm
      have hshelli := hshell i
      have h1 : |(distinctFour_rep q (x i) : ℝ)| / qvec i ≤ 1 / r i := by
        rw [← hnorm]
        exact hshelli
      have h2 : |(distinctFour_rep q (x i) : ℝ)| ≤ (qvec i : ℝ) / r i := by
        have h3 : |(distinctFour_rep q (x i) : ℝ)| ≤ (1 / r i) * qvec i :=
          (div_le_iff₀ (hqpos i)).mp h1
        have heq : (qvec i : ℝ) / r i = (1 / r i) * qvec i := by ring
        rw [heq]
        exact h3
      exact h2
    · -- integer sum
      have hk : ∀ i, ∃ k : ℤ, (distinctFour_rep q (x i) : ℚ) / qvec i
          = (x i).val / q + k := by
        intro i
        obtain ⟨k, hk⟩ := distinctFour_rep_rat (x i)
        rw [hden i] at hk
        exact ⟨k, hk⟩
      choose k hk using hk
      have hdvd : q ∣ ∑ i, (x i).val := by
        have h1 : ((∑ i, (x i).val : ℕ) : ZMod q) = 0 := by
          push_cast
          simp only [ZMod.natCast_zmod_val]
          exact hsum
        have h2 : (((∑ i, (x i).val : ℕ) : ℤ) : ZMod q) = 0 := by
          exact_mod_cast h1
        have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
        exact_mod_cast h3
      obtain ⟨t, ht⟩ := hdvd
      have hsumq : (∑ i, (distinctFour_rep q (x i) : ℚ) / qvec i)
          = (((t : ℤ) + ∑ i, k i : ℤ) : ℚ) := by
        calc (∑ i, (distinctFour_rep q (x i) : ℚ) / qvec i)
            = (∑ i, ((x i).val : ℚ)) / q + ∑ i, (k i : ℚ) := by
              rw [Finset.sum_congr rfl (g := fun i => ((x i).val : ℚ) / q + k i)
                (fun i _ => hk i), Finset.sum_add_distrib, ← Finset.sum_div]
          _ = (t : ℚ) + ∑ i, (k i : ℚ) := by
              congr 1
              have htq : (∑ i, ((x i).val : ℚ)) = (q : ℚ) * (t : ℚ) := by
                exact_mod_cast ht
              rw [htq]
              exact mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne q)
          _ = (((t : ℤ) + ∑ i, k i : ℤ) : ℚ) := by
              push_cast
              ring
      have habs : |(∑ i, (distinctFour_rep q (x i) : ℚ) / qvec i)| ≤ 2 := by
        calc |(∑ i, (distinctFour_rep q (x i) : ℚ) / qvec i)|
            ≤ ∑ i, |(distinctFour_rep q (x i) : ℚ) / qvec i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 4, (1 : ℚ) / 2 := by
              apply Finset.sum_le_sum
              intro i _
              have h1 := distinctFour_rep_abs_le (x i)
              rw [hden i] at h1
              have hInt : 2 * |distinctFour_rep q (x i)| ≤ (qvec i : ℤ) := by
                have h2 : ((2 * |distinctFour_rep q (x i)| : ℤ) : ℝ)
                    ≤ (qvec i : ℝ) := by
                  push_cast
                  linarith [h1]
                exact_mod_cast h2
              have hq1 : (0 : ℚ) < qvec i := by exact_mod_cast (hqpos i)
              have h2 : (2 : ℚ) * |(distinctFour_rep q (x i) : ℚ)|
                  ≤ qvec i := by
                exact_mod_cast hInt
              rw [abs_div, abs_of_nonneg hq1.le, div_le_iff₀ hq1]
              linarith [h2]
          _ = 2 := by norm_num [Finset.sum_const, Finset.card_univ]
      rw [hsumq] at habs
      have h5 := abs_le.mp habs
      refine ⟨(t : ℤ) + ∑ i, k i, hsumq, ?_, ?_⟩
      · exact_mod_cast h5.1
      · exact_mod_cast h5.2
  -- box for `a 3`
  set B3 : Finset ℤ := ((Finset.Icc (-⌊n 3⌋) ⌊n 3⌋).erase 0).filter
    (fun a : ℤ => |(a : ℝ)| ≤ n 3) with hB3def
  have hB3card : (B3.card : ℝ) ≤ 2 * n 3 := by
    rw [hB3def]
    refine le_trans ?_ (distinctFour_card_int_box_le (hnpos 3).le)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hg10 : 2 * h ≤ Nat.gcd (qvec 1) (qvec 0) := by
    rw [Nat.gcd_comm]
    exact hg01
  have hg21 : 2 * h ≤ Nat.gcd (qvec 2) (qvec 1) := by
    rw [Nat.gcd_comm]
    exact hg12
  -- count of each fiber via cor_box
  have hE : ∀ (a3 : ℤ) (m : ℤ),
      ((A'.filter (fun a => a 3 = a3 ∧ (∑ i, (a i : ℚ) / qvec i) = m)).card : ℝ)
        ≤ 144 * (n 0 * n 1 * n 2) * (2 * h / L_vec qvec) := by
    intro a3 m
    set E := A'.filter (fun a => a 3 = a3 ∧ (∑ i, (a i : ℚ) / qvec i) = m) with hEdef
    set S3 : Set (Fin 3 → ℤ) := {b | (∀ i, |(b i : ℝ)| ≤ n i.castSucc) ∧
      ∑ i, (b i : ℝ) / (qvec i.castSucc : ℝ) = (m : ℝ) - a3 / qvec 3} with hS3def
    have hcor := cor_box (k := 3) (by norm_num) (qvec ∘ Fin.castSucc)
      (fun i => by show 1 ≤ qvec i.castSucc; have := hqvec1 i.castSucc; omega)
      (n ∘ Fin.castSucc) (fun i => hnpos i.castSucc)
      (SimpleGraph.pathGraph 3) (SimpleGraph.isTree_pathGraph.mpr (by norm_num))
      (by
        intro i j hadj
        have hqr : ∀ i : Fin 4, (qvec i : ℝ) / n i = r i := by
          intro i
          show (qvec i : ℝ) / ((qvec i : ℝ) / r i) = r i
          have h1 : (qvec i : ℝ) ≠ 0 := (hqpos i).ne'
          have h2 : r i ≠ 0 := (hrpos i).ne'
          field_simp
        show max ((qvec i.castSucc : ℝ) / n i.castSucc)
            ((qvec j.castSucc : ℝ) / n j.castSucc) ≤ _
        rw [hqr, hqr]
        fin_cases i <;> fin_cases j <;>
          rw [SimpleGraph.pathGraph_adj] at hadj <;> simp at hadj
        all_goals
          apply max_le <;> refine le_trans (hrle _) ?_ <;>
            first
              | exact_mod_cast hg01
              | exact_mod_cast hg10
              | exact_mod_cast hg12
              | exact_mod_cast hg21)
      ((m : ℝ) - a3 / qvec 3)
    -- simplify cor_box bound
    have hprod3 : (∏ i : Fin 3, (n ∘ Fin.castSucc) i) = n 0 * n 1 * n 2 := by
      rw [Fin.prod_univ_three]
      rfl
    have hinf : Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin 3 => ((qvec ∘ Fin.castSucc) j : ℝ)
            / ((n ∘ Fin.castSucc) j * L_vec (qvec ∘ Fin.castSucc)))
        ≤ 2 * h / L_vec qvec := by
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
      rw [distinctFour_L_triple_eq hqsf hqvec hqvec1 hadm]
      show (qvec (0 : Fin 4) : ℝ) / (n 0 * L_vec qvec) ≤ 2 * h / L_vec qvec
      have hqr0 : (qvec 0 : ℝ) / n 0 = r 0 := by
        show (qvec 0 : ℝ) / ((qvec 0 : ℝ) / r 0) = r 0
        have h1 : (qvec 0 : ℝ) ≠ 0 := (hqpos 0).ne'
        have h2 : r 0 ≠ 0 := (hrpos 0).ne'
        field_simp
      have heq : (qvec 0 : ℝ) / (n 0 * L_vec qvec) = r 0 / L_vec qvec := by
        rw [← div_div, hqr0]
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_right (hrle 0)
        (inv_nonneg.mpr hLpos.le)
      simpa [div_eq_mul_inv] using hmul
    have hcor' : (S3.ncard : ℝ) ≤ 144 * (n 0 * n 1 * n 2) * (2 * h / L_vec qvec) := by
      refine le_trans hcor ?_
      rw [hprod3]
      have h144 : (4 * ((3 : ℕ) : ℝ)) ^ ((3 : ℕ) - 1) = 144 := by norm_num
      rw [h144]
      have hnn : (0 : ℝ) ≤ n 0 * n 1 * n 2 :=
        mul_nonneg (mul_nonneg (hnpos 0).le (hnpos 1).le) (hnpos 2).le
      have hpos144 : (0 : ℝ) ≤ 144 * (n 0 * n 1 * n 2) :=
        mul_nonneg (by norm_num) hnn
      exact mul_le_mul_of_nonneg_left hinf hpos144
    -- injection E → S3
    have hcardE : (E.card : ℝ) ≤ S3.ncard := by
      have hnat : E.card ≤ S3.ncard := by
        rw [← Set.ncard_coe_finset]
        exact (Set.ncard_le_ncard_of_injOn
          (fun a i => a i.castSucc)
          (by
            intro a ha
            rw [Finset.mem_coe, hEdef, Finset.mem_filter] at ha
            obtain ⟨haA', ha3, hsumq⟩ := ha
            obtain ⟨habound, -⟩ := ha_prop a haA'
            refine ⟨fun i => (habound i.castSucc).1, ?_⟩
            have hcast : (∑ i, (a i : ℝ) / qvec i) = m := by
              have h1 := congrArg (fun z : ℚ => (z : ℝ)) hsumq
              push_cast at h1
              exact h1
            rw [Fin.sum_univ_four] at hcast
            rw [Fin.sum_univ_three]
            show (a 0 : ℝ) / qvec 0 + (a 1 : ℝ) / qvec 1 + (a 2 : ℝ) / qvec 2
              = (m : ℝ) - a3 / qvec 3
            rw [← ha3]
            linarith [hcast])
          (by
            intro a ha a' ha' heq
            rw [Finset.mem_coe, hEdef, Finset.mem_filter] at ha ha'
            funext i
            fin_cases i
            · exact congrFun heq 0
            · exact congrFun heq 1
            · exact congrFun heq 2
            · exact ha.2.1.trans ha'.2.1.symm)
          (by
            apply Set.Finite.subset
              (Set.Finite.pi (fun i : Fin 3 => Set.finite_Icc (-⌈n i.castSucc⌉)
                ⌈n i.castSucc⌉))
            intro b hb
            rw [hS3def] at hb
            rw [Set.mem_univ_pi]
            intro i
            rw [Set.mem_Icc]
            have h1 := hb.1 i
            constructor
            · have h2 : -(b i : ℝ) ≤ n i.castSucc := by
                have := neg_abs_le (b i : ℝ)
                linarith [h1]
              have h3 : -(b i) ≤ ⌈n i.castSucc⌉ := by
                rw [Int.le_ceil_iff]
                push_cast
                linarith [h2]
              omega
            · rw [Int.le_ceil_iff]; push_cast; have hb2 := le_trans (le_abs_self (b i : ℝ)) h1; linarith))
      exact_mod_cast (hnat)
    exact (le_trans hcardE hcor')
  -- assemble
  have hcover : A' ⊆ B3.biUnion (fun a3 => (Finset.Icc (-2 : ℤ) 2).biUnion
      (fun m : ℤ => A'.filter (fun a => a 3 = a3 ∧ (∑ i, (a i : ℚ) / qvec i) = m))) := by
    intro a ha
    obtain ⟨habound, m, hsumq, hm1, hm2⟩ := ha_prop a ha
    rw [Finset.mem_biUnion]
    refine ⟨a 3, ?_, ?_⟩
    · rw [hB3def, Finset.mem_filter, Finset.mem_erase]
      refine ⟨⟨(habound 3).2, ?_⟩, (habound 3).1⟩
      rw [Finset.mem_Icc]
      constructor
      · have h1 : -(a 3 : ℝ) ≤ n 3 := by
          have h2 := neg_abs_le (a 3 : ℝ)
          linarith [(habound 3).1]
        have h3 : -(a 3) ≤ ⌊n 3⌋ := Int.le_floor.mpr (by
          push_cast
          linarith [h1])
        omega
      · exact Int.le_floor.mpr (le_trans (le_abs_self _) (habound 3).1)
    · rw [Finset.mem_biUnion]
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩,
        Finset.mem_filter.mpr ⟨ha, rfl, hsumq⟩⟩
  have hcardle : (A'.card : ℝ)
      ≤ (B3.card : ℝ) * 5 * (144 * (n 0 * n 1 * n 2) * (2 * h / L_vec qvec)) := by
    have h1 : A'.card ≤ ∑ a3 ∈ B3, ∑ m ∈ Finset.Icc (-2 : ℤ) 2,
        (A'.filter (fun a => a 3 = a3 ∧ (∑ i, (a i : ℚ) / qvec i) = m)).card :=
      le_trans (Finset.card_le_card hcover)
        (le_trans Finset.card_biUnion_le
          (Finset.sum_le_sum (fun a3 _ => Finset.card_biUnion_le)))
    have h2 : ((∑ a3 ∈ B3, ∑ m ∈ Finset.Icc (-2 : ℤ) 2,
        (A'.filter (fun a => a 3 = a3 ∧ (∑ i, (a i : ℚ) / qvec i) = m)).card : ℕ) : ℝ)
        ≤ (B3.card : ℝ) * 5 * (144 * (n 0 * n 1 * n 2) * (2 * h / L_vec qvec)) := by
      push_cast
      refine le_trans (Finset.sum_le_sum (fun a3 _ =>
        Finset.sum_le_sum (fun m _ => hE a3 m))) ?_
      rw [Finset.sum_const, Finset.sum_const]
      have hcardIcc : (Finset.Icc (-2 : ℤ) 2).card = 5 := by
        rw [Int.card_Icc]
        norm_num
      rw [hcardIcc, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      apply le_of_eq
      ring
    exact (le_trans (by exact_mod_cast h1) h2)
  rw [hcardA] at hcardle
  refine le_trans hcardle ?_
  have hnprod : n 0 * n 1 * n 2 * n 3
      = (∏ i, (qvec i : ℝ)) / (∏ i, (2 : ℝ) ^ (jvec i)) := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    show (qvec 0 / r 0) * (qvec 1 / r 1) * (qvec 2 / r 2) * (qvec 3 / r 3)
      = (qvec 0 * qvec 1 * qvec 2 * qvec 3) / (r 0 * r 1 * r 2 * r 3)
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
  have hB3' : (B3.card : ℝ) * 5 * (144 * (n 0 * n 1 * n 2) * (2 * h / L_vec qvec))
      ≤ (2 * n 3) * 5 * (144 * (n 0 * n 1 * n 2) * (2 * h / L_vec qvec)) := by
    apply mul_le_mul_of_nonneg_right _ ?_
    · exact mul_le_mul_of_nonneg_right hB3card (by norm_num)
    · have hnn : (0 : ℝ) ≤ n 0 * n 1 * n 2 :=
        mul_nonneg (mul_nonneg (hnpos 0).le (hnpos 1).le) (hnpos 2).le
      exact mul_nonneg (mul_nonneg (by norm_num) hnn)
        (div_nonneg (by positivity) hLpos.le)
  refine le_trans hB3' ?_
  have heq : (2 * n 3) * 5 * (144 * (n 0 * n 1 * n 2) * (2 * h / L_vec qvec))
      = 2880 * h * (∏ i, (qvec i : ℝ))
          / ((∏ i, (2 : ℝ) ^ (jvec i)) * L_vec qvec) := by
    have hL : (L_vec qvec : ℝ) ≠ 0 := hLpos.ne'
    have hrprod : (∏ i, (2 : ℝ) ^ (jvec i)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      positivity
    have step1 : (2 * n 3) * 5 * (144 * (n 0 * n 1 * n 2) * (2 * h / L_vec qvec))
        = 2880 * h * (n 0 * n 1 * n 2 * n 3) / L_vec qvec := by
      field_simp
      ring
    rw [step1, hnprod]
    field_simp
  exact le_of_eq heq


/-! ## Case I bound for one denominator vector -/

private theorem distinctFour_caseI_standard {q h : ℕ} [NeZero q]
    (hqsf : Squarefree q) (hh : 2 ≤ h) {qvec : Fin 4 → ℕ}
    (hqvec : ∀ i, qvec i ∣ q) (hqvec1 : ∀ i, 1 < qvec i)
    (hadm : Admissible qvec)
    (hg01 : 2 * h ≤ Nat.gcd (qvec 0) (qvec 1))
    (hg12 : 2 * h ≤ Nat.gcd (qvec 1) (qvec 2)) :
    S_weight q h qvec
      ≤ 46080 * (distinctFour_J h : ℝ) ^ 4 * h * (∏ i, (qvec i : ℝ))
          / L_vec qvec := by
  have hLpos : (0 : ℝ) < L_vec qvec := by
    exact_mod_cast distinctFour_L_pos (fun i => by have := hqvec1 i; omega) 0
  calc S_weight q h qvec
      ≤ 16 * ∑ jvec ∈ Fintype.piFinset
            (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h)),
          (∏ i, (2 : ℝ) ^ (jvec i)) *
            (((Sol q qvec).filter (fun x => ∀ i,
              normCircle (zmodToCircle q (x i)) ≤
                1 / (2 : ℝ) ^ (jvec i))).card : ℝ) :=
        distinctFour_shell_bound hh hqvec1
    _ ≤ 16 * ∑ _jvec ∈ Fintype.piFinset
            (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h)),
          2880 * h * (∏ i, (qvec i : ℝ)) / L_vec qvec := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro jvec hjmem
        have hj : ∀ i, 1 ≤ jvec i ∧ jvec i ≤ distinctFour_J h := by
          intro i
          have hi := Fintype.mem_piFinset.mp hjmem i
          exact Finset.mem_Icc.mp hi
        have hrprod : (0 : ℝ) < ∏ i, (2 : ℝ) ^ (jvec i) := by positivity
        calc (∏ i, (2 : ℝ) ^ (jvec i)) *
              (((Sol q qvec).filter (fun x => ∀ i,
                normCircle (zmodToCircle q (x i)) ≤
                  1 / (2 : ℝ) ^ (jvec i))).card : ℝ)
            ≤ (∏ i, (2 : ℝ) ^ (jvec i)) *
                (2880 * h * (∏ i, (qvec i : ℝ))
                  / ((∏ i, (2 : ℝ) ^ (jvec i)) * L_vec qvec)) :=
              mul_le_mul_of_nonneg_left
                (distinctFour_shell_count_le hqsf hh hqvec hqvec1 hadm
                  hg01 hg12 hj) hrprod.le
          _ = 2880 * h * (∏ i, (qvec i : ℝ)) / L_vec qvec := by
              field_simp
    _ = 46080 * (distinctFour_J h : ℝ) ^ 4 * h * (∏ i, (qvec i : ℝ))
          / L_vec qvec := by
        rw [Finset.sum_const]
        have hcard : (Fintype.piFinset
            (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h))).card
            = distinctFour_J h ^ 4 := by
          simp [Fintype.piFinset]
        rw [hcard, nsmul_eq_mul]
        push_cast
        ring


private theorem distinctFour_exists_perm_three :
    ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by
  decide

/-- Case I predicate: three distinct indices forming a path of large-gcd edges. -/
private def distinctFour_caseI (h : ℕ) (qvec : Fin 4 → ℕ) : Prop :=
  ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    2 * h ≤ Nat.gcd (qvec a) (qvec b) ∧
    2 * h ≤ Nat.gcd (qvec b) (qvec c)

private theorem distinctFour_caseI_bound {q h : ℕ} [NeZero q]
    (hqsf : Squarefree q) (hh : 2 ≤ h) {qvec : Fin 4 → ℕ}
    (hqvec : ∀ i, qvec i ∣ q) (hqvec1 : ∀ i, 1 < qvec i)
    (hadm : Admissible qvec) (hI : distinctFour_caseI h qvec) :
    S_weight q h qvec
      ≤ 46080 * (distinctFour_J h : ℝ) ^ 4 * h * (∏ i, (qvec i : ℝ))
          / L_vec qvec := by
  obtain ⟨a, b, c, hab, hac, hbc, hg1, hg2⟩ := hI
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := distinctFour_exists_perm_three a b c hab hac hbc
  have hstd := distinctFour_caseI_standard hqsf hh
    (qvec := qvec ∘ σ)
    (fun i => hqvec (σ i)) (fun i => hqvec1 (σ i))
    (distinctFour_admissible_perm σ hadm)
    (by simpa [hσ0, hσ1] using hg1)
    (by simpa [hσ1, hσ2] using hg2)
  rw [distinctFour_S_weight_perm, distinctFour_L_perm] at hstd
  have hprod : (∏ i, ((qvec ∘ σ) i : ℝ)) = ∏ i, (qvec i : ℝ) :=
    Equiv.prod_comp σ (fun i => (qvec i : ℝ))
  rw [hprod] at hstd
  exact hstd


private instance (h : ℕ) : DecidablePred (distinctFour_caseI h) := fun qvec => by
  unfold distinctFour_caseI
  infer_instance

/-! ## Basic term estimates and the Case I sum -/

private theorem distinctFour_lambda_nonneg {k : ℕ} (qvec : Fin k → ℕ) :
    0 ≤ lambda_vec qvec := by
  unfold lambda_vec
  apply Finset.prod_nonneg
  intro i _
  positivity

private theorem distinctFour_S_weight_nonneg {q h k : ℕ} [NeZero q]
    (qvec : Fin k → ℕ) : 0 ≤ S_weight q h qvec := by
  unfold S_weight
  apply Finset.sum_nonneg
  intro x _
  apply Finset.prod_nonneg
  intro i _
  exact F_nonneg h _

private theorem distinctFour_S_weight_eq_zero_of_not_admissible
    {q h k : ℕ} [NeZero q] (hqsf : Squarefree q) {qvec : Fin k → ℕ}
    (hqvec : ∀ i, qvec i ∣ q) (hnadm : ¬ Admissible qvec) :
    S_weight q h qvec = 0 := by
  unfold S_weight
  rw [distinctFour_sol_empty_of_not_admissible hqsf hqvec hnadm]
  simp

private theorem distinctFour_mem_D_set {q : ℕ} (hq : q ≠ 0)
    {qvec : Fin 4 → ℕ} :
    qvec ∈ D_set q ↔
      (∀ i, qvec i ∣ q ∧ 1 < qvec i) ∧ Function.Injective qvec := by
  unfold D_set
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hmem, hinj⟩
    refine ⟨fun i => ?_, hinj⟩
    have hi := hmem i
    rw [Finset.mem_erase, Nat.mem_divisors] at hi
    have hpos : 0 < qvec i := Nat.pos_of_dvd_of_pos hi.2.1 (Nat.pos_of_ne_zero hq)
    exact ⟨hi.2.1, by omega⟩
  · rintro ⟨hmem, hinj⟩
    refine ⟨fun i => ?_, hinj⟩
    rw [Finset.mem_erase, Nat.mem_divisors]
    exact ⟨by have := (hmem i).2; omega, (hmem i).1, hq⟩

private theorem distinctFour_caseI_sum_le {q h : ℕ} [NeZero q]
    (hqsf : Squarefree q) (hh : 2 ≤ h) :
    ∑ qvec ∈ (D_set q).filter (distinctFour_caseI h),
        lambda_vec qvec * S_weight q h qvec
      ≤ 46080 * (distinctFour_J h : ℝ) ^ 4 * h * (P q) ^ 176 := by
  classical
  set C : ℝ := 46080 * (distinctFour_J h : ℝ) ^ 4 * h with hCdef
  have hC : 0 ≤ C := by
    rw [hCdef]
    positivity
  have hterm : ∀ qvec ∈ ((D_set q).filter (distinctFour_caseI h)).filter
        Admissible,
      lambda_vec qvec * S_weight q h qvec
        ≤ C * ((∏ i, (qvec i : ℝ) / Nat.totient (qvec i)) / L_vec qvec) := by
    intro qvec hqvecmem
    rw [Finset.mem_filter, Finset.mem_filter] at hqvecmem
    obtain ⟨⟨hqvecD, hI⟩, hadm⟩ := hqvecmem
    have hD := (distinctFour_mem_D_set (NeZero.ne q)).mp hqvecD
    have hbound := distinctFour_caseI_bound hqsf hh
      (fun i => (hD.1 i).1) (fun i => (hD.1 i).2) hadm hI
    refine le_trans (mul_le_mul_of_nonneg_left hbound
      (distinctFour_lambda_nonneg qvec)) (le_of_eq ?_)
    have hlambda : lambda_vec qvec
        = (∏ i, (Nat.totient (qvec i) : ℝ))⁻¹ := by
      unfold lambda_vec
      simp [one_div, Finset.prod_inv_distrib]
    rw [hlambda, Finset.prod_div_distrib, hCdef]
    ring
  have hsum_eq : ∑ qvec ∈ (D_set q).filter (distinctFour_caseI h),
        lambda_vec qvec * S_weight q h qvec
      = ∑ qvec ∈ ((D_set q).filter (distinctFour_caseI h)).filter
          Admissible,
        lambda_vec qvec * S_weight q h qvec := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((D_set q).filter (distinctFour_caseI h)) Admissible
      (fun qvec => lambda_vec qvec * S_weight q h qvec)]
    have hzero : ∑ qvec ∈ ((D_set q).filter (distinctFour_caseI h)).filter
          (fun qvec => ¬ Admissible qvec),
          lambda_vec qvec * S_weight q h qvec = 0 := by
      apply Finset.sum_eq_zero
      intro qvec hqvecmem
      rw [Finset.mem_filter, Finset.mem_filter] at hqvecmem
      have hD := (distinctFour_mem_D_set (NeZero.ne q)).mp hqvecmem.1.1
      rw [distinctFour_S_weight_eq_zero_of_not_admissible hqsf
        (fun i => (hD.1 i).1) hqvecmem.2, mul_zero]
    rw [hzero, add_zero]
  refine le_trans (le_of_eq hsum_eq) ?_
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  have heuler := euler_iv (k := 4) hqsf (N := 11) (c := 176)
    (by rw [card_good_four]; norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show (P q) ^ (176 : ℝ) = (P q) ^ 176 from
    Real.rpow_natCast (P q) 176] at heuler
  refine le_trans ?_ heuler
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro qvec hqvecmem
    rw [Finset.mem_filter, Finset.mem_filter] at hqvecmem
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    have hD := (distinctFour_mem_D_set (NeZero.ne q)).mp hqvecmem.1.1
    exact ⟨fun i => Nat.mem_divisors.mpr ⟨(hD.1 i).1, NeZero.ne q⟩,
      hqvecmem.2⟩
  · intro qvec _ _
    apply div_nonneg _ (by positivity)
    apply Finset.prod_nonneg
    intro i _
    positivity


/-! ## Reindexing `T_D` by solutions -/

private def distinctFour_denVec (q : ℕ) (x : Fin 4 → ZMod q) : Fin 4 → ℕ :=
  fun i => den q (x i)

private def distinctFour_solSet (q : ℕ) [NeZero q] :
    Finset (Fin 4 → ZMod q) :=
  Finset.univ.filter (fun x =>
    (∑ i, x i) = 0 ∧ Function.Injective (distinctFour_denVec q x) ∧
      ∀ i, 1 < den q (x i))

private noncomputable def distinctFour_solWeight (q h : ℕ) [NeZero q]
    (x : Fin 4 → ZMod q) : ℝ :=
  lambda_vec (distinctFour_denVec q x) *
    ∏ i, F_weight h (zmodToCircle q (x i))

private theorem distinctFour_solWeight_nonneg {q h : ℕ} [NeZero q]
    (x : Fin 4 → ZMod q) : 0 ≤ distinctFour_solWeight q h x := by
  unfold distinctFour_solWeight
  apply mul_nonneg (distinctFour_lambda_nonneg _)
  apply Finset.prod_nonneg
  intro i _
  exact F_nonneg h _

private theorem distinctFour_T_D_eq_sum_sol {q h : ℕ} [NeZero q] :
    T_D q h = ∑ x ∈ distinctFour_solSet q, distinctFour_solWeight q h x := by
  classical
  have hset : distinctFour_solSet q
      = (D_set q).biUnion (fun qvec => Sol q qvec) := by
    ext x
    simp only [distinctFour_solSet, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hsum, hinj, hgt⟩
      refine ⟨distinctFour_denVec q x, ?_, ?_⟩
      · rw [distinctFour_mem_D_set (NeZero.ne q)]
        exact ⟨fun i => ⟨den_dvd q (x i), hgt i⟩, hinj⟩
      · rw [distinctFour_mem_Sol]
        exact ⟨fun i => rfl, hsum⟩
    · rintro ⟨qvec, hqvecD, hxSol⟩
      rw [distinctFour_mem_Sol] at hxSol
      have hD := (distinctFour_mem_D_set (NeZero.ne q)).mp hqvecD
      refine ⟨hxSol.2, ?_, fun i => by rw [hxSol.1 i]; exact (hD.1 i).2⟩
      have hdenvec : distinctFour_denVec q x = qvec := funext hxSol.1
      rw [hdenvec]
      exact hD.2
  have hdisj : ∀ qvec ∈ D_set q, ∀ qvec' ∈ D_set q, qvec ≠ qvec' →
      Disjoint (Sol q qvec) (Sol q qvec') := by
    intro qvec _ qvec' _ hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [distinctFour_mem_Sol] at hx hx'
    apply hne
    funext i
    rw [← hx.1 i, hx'.1 i]
  rw [hset, Finset.sum_biUnion hdisj]
  unfold T_D S_weight
  apply Finset.sum_congr rfl
  intro qvec _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [distinctFour_mem_Sol] at hx
  unfold distinctFour_solWeight
  have hdenvec : distinctFour_denVec q x = qvec := funext hx.1
  rw [hdenvec]


/-! ## Case II partitions -/

/-- Standard pair partition `{0,1} | {2,3}` has all cross gcds `< 2h`. -/
private def distinctFour_part01 (h : ℕ) (qvec : Fin 4 → ℕ) : Prop :=
  Nat.gcd (qvec 0) (qvec 2) < 2 * h ∧ Nat.gcd (qvec 0) (qvec 3) < 2 * h ∧
  Nat.gcd (qvec 1) (qvec 2) < 2 * h ∧ Nat.gcd (qvec 1) (qvec 3) < 2 * h

private def distinctFour_part02 (h : ℕ) (qvec : Fin 4 → ℕ) : Prop :=
  Nat.gcd (qvec 0) (qvec 1) < 2 * h ∧ Nat.gcd (qvec 0) (qvec 3) < 2 * h ∧
  Nat.gcd (qvec 2) (qvec 1) < 2 * h ∧ Nat.gcd (qvec 2) (qvec 3) < 2 * h

private def distinctFour_part03 (h : ℕ) (qvec : Fin 4 → ℕ) : Prop :=
  Nat.gcd (qvec 0) (qvec 1) < 2 * h ∧ Nat.gcd (qvec 0) (qvec 2) < 2 * h ∧
  Nat.gcd (qvec 3) (qvec 1) < 2 * h ∧ Nat.gcd (qvec 3) (qvec 2) < 2 * h

private theorem distinctFour_partition_bool :
    ∀ a b c d e f : Bool,
      (!(a && b) && !(a && c) && !(a && d) && !(a && e) &&
        !(b && c) && !(b && d) && !(b && f) &&
        !(c && e) && !(c && f) &&
        !(d && e) && !(d && f) && !(e && f)) = true →
      ((!b && !c && !d && !e) || (!a && !c && !d && !f) ||
        (!a && !b && !e && !f)) = true := by
  decide

private theorem distinctFour_exists_partition_of_not_caseI {h : ℕ}
    {qvec : Fin 4 → ℕ} (hnot : ¬ distinctFour_caseI h qvec) :
    distinctFour_part01 h qvec ∨ distinctFour_part02 h qvec ∨
      distinctFour_part03 h qvec := by
  have hpath : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ¬ (2 * h ≤ Nat.gcd (qvec a) (qvec b) ∧
        2 * h ≤ Nat.gcd (qvec b) (qvec c)) := by
    intro a b c hab hac hbc hcon
    exact hnot ⟨a, b, c, hab, hac, hbc, hcon.1, hcon.2⟩
  have e01 := hpath 0 1 2 (by decide) (by decide) (by decide)
  have e02 := hpath 0 2 1 (by decide) (by decide) (by decide)
  have e03 := hpath 0 3 1 (by decide) (by decide) (by decide)
  have e10 := hpath 1 0 2 (by decide) (by decide) (by decide)
  have e12 := hpath 1 2 0 (by decide) (by decide) (by decide)
  have e13 := hpath 1 3 0 (by decide) (by decide) (by decide)
  have e20 := hpath 2 0 1 (by decide) (by decide) (by decide)
  have e21 := hpath 2 1 0 (by decide) (by decide) (by decide)
  have e23 := hpath 2 3 0 (by decide) (by decide) (by decide)
  have e30 := hpath 3 0 1 (by decide) (by decide) (by decide)
  have e31 := hpath 3 1 0 (by decide) (by decide) (by decide)
  have e32 := hpath 3 2 0 (by decide) (by decide) (by decide)
  have e203 := hpath 2 0 3 (by decide) (by decide) (by decide)
  have e213 := hpath 2 1 3 (by decide) (by decide) (by decide)
  have e123 := hpath 1 2 3 (by decide) (by decide) (by decide)
  have e132 := hpath 1 3 2 (by decide) (by decide) (by decide)
  rw [Nat.gcd_comm (qvec 2) (qvec 1)] at e02
  rw [Nat.gcd_comm (qvec 3) (qvec 1)] at e03
  rw [Nat.gcd_comm (qvec 1) (qvec 0)] at e10
  rw [Nat.gcd_comm (qvec 2) (qvec 0)] at e12
  rw [Nat.gcd_comm (qvec 3) (qvec 0)] at e13
  rw [Nat.gcd_comm (qvec 2) (qvec 0)] at e20
  rw [Nat.gcd_comm (qvec 2) (qvec 1), Nat.gcd_comm (qvec 1) (qvec 0)] at e21
  rw [Nat.gcd_comm (qvec 3) (qvec 0)] at e23
  rw [Nat.gcd_comm (qvec 3) (qvec 0)] at e30
  rw [Nat.gcd_comm (qvec 3) (qvec 1), Nat.gcd_comm (qvec 1) (qvec 0)] at e31
  rw [Nat.gcd_comm (qvec 3) (qvec 2), Nat.gcd_comm (qvec 2) (qvec 0)] at e32
  rw [Nat.gcd_comm (qvec 2) (qvec 0)] at e203
  rw [Nat.gcd_comm (qvec 2) (qvec 1)] at e213
  rw [Nat.gcd_comm (qvec 3) (qvec 2)] at e132
  have key := distinctFour_partition_bool
    (decide (2 * h ≤ Nat.gcd (qvec 0) (qvec 1)))
    (decide (2 * h ≤ Nat.gcd (qvec 0) (qvec 2)))
    (decide (2 * h ≤ Nat.gcd (qvec 0) (qvec 3)))
    (decide (2 * h ≤ Nat.gcd (qvec 1) (qvec 2)))
    (decide (2 * h ≤ Nat.gcd (qvec 1) (qvec 3)))
    (decide (2 * h ≤ Nat.gcd (qvec 2) (qvec 3)))
    (by
      have mk : ∀ {A B : Prop} [Decidable A] [Decidable B],
          ¬ (A ∧ B) → (!(decide A && decide B)) = true := by
        intro A B _ _ h
        simp [not_and_or.mp h]
      simp only [Bool.and_eq_true, and_assoc]
      exact ⟨mk e10, mk (fun h => e30 ⟨h.2, h.1⟩), mk e01,
        mk (fun h => e31 ⟨h.2, h.1⟩), mk e203, mk e02,
        mk (fun h => e32 ⟨h.2, h.1⟩), mk e03,
        mk (fun h => e23 ⟨h.2, h.1⟩), mk e213, mk e123, mk e132⟩)
  unfold distinctFour_part01 distinctFour_part02 distinctFour_part03
  rw [Nat.gcd_comm (qvec 2) (qvec 1), Nat.gcd_comm (qvec 3) (qvec 1),
    Nat.gcd_comm (qvec 3) (qvec 2)]
  simpa [and_assoc, or_assoc] using key

/-! ## Solution sums and permutation transport -/

private noncomputable def distinctFour_solSum (q h : ℕ) [NeZero q]
    (P : (Fin 4 → ℕ) → Prop) [DecidablePred P] : ℝ :=
  ∑ x ∈ distinctFour_solSet q |>.filter
      (fun x => P (distinctFour_denVec q x)),
    distinctFour_solWeight q h x

private theorem distinctFour_mem_solSet {q : ℕ} [NeZero q]
    {x : Fin 4 → ZMod q} :
    x ∈ distinctFour_solSet q ↔
      (∑ i, x i) = 0 ∧ Function.Injective (distinctFour_denVec q x) ∧
        ∀ i, 1 < den q (x i) := by
  unfold distinctFour_solSet
  simp

private theorem distinctFour_solWeight_perm {q h : ℕ} [NeZero q]
    (x : Fin 4 → ZMod q) (σ : Equiv.Perm (Fin 4)) :
    distinctFour_solWeight q h (x ∘ σ) = distinctFour_solWeight q h x := by
  unfold distinctFour_solWeight distinctFour_denVec lambda_vec
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ (fun i => (1 : ℝ) / Nat.totient (den q (x i))),
    Equiv.prod_comp σ (fun i => F_weight h (zmodToCircle q (x i)))]

private theorem distinctFour_solSum_perm {q h : ℕ} [NeZero q]
    (P : (Fin 4 → ℕ) → Prop) [DecidablePred P]
    (σ : Equiv.Perm (Fin 4)) :
    distinctFour_solSum q h (fun qvec => P (qvec ∘ σ))
      = distinctFour_solSum q h P := by
  classical
  unfold distinctFour_solSum
  apply Finset.sum_bij (fun x _ => x ∘ σ)
  · intro x hx
    rw [Finset.mem_filter, distinctFour_mem_solSet] at hx ⊢
    obtain ⟨⟨hsum, hinj, hgt⟩, hP⟩ := hx
    refine ⟨⟨?_, ?_, fun i => hgt (σ i)⟩, ?_⟩
    · exact (Equiv.sum_comp σ x).trans hsum
    · intro i j hij
      apply σ.injective
      apply hinj
      exact hij
    · have hden : distinctFour_denVec q (x ∘ σ)
          = distinctFour_denVec q x ∘ σ := rfl
      rw [hden]
      exact hP
  · intro x _ y _ hxy
    funext i
    have := congrFun hxy (σ.symm i)
    simpa using this
  · intro y hy
    rw [Finset.mem_filter, distinctFour_mem_solSet] at hy
    obtain ⟨⟨hsum, hinj, hgt⟩, hP⟩ := hy
    refine ⟨y ∘ σ.symm, ?_, ?_⟩
    · rw [Finset.mem_filter, distinctFour_mem_solSet]
      refine ⟨⟨?_, ?_, fun i => hgt (σ.symm i)⟩, ?_⟩
      · exact (Equiv.sum_comp σ.symm y).trans hsum
      · intro i j hij
        apply σ.symm.injective
        apply hinj
        exact hij
      · have hden : distinctFour_denVec q (y ∘ σ.symm)
            = distinctFour_denVec q y ∘ σ.symm := rfl
        rw [hden]
        have hcomp : (distinctFour_denVec q y ∘ σ.symm) ∘ σ
            = distinctFour_denVec q y := by
          funext i
          simp
        show P ((distinctFour_denVec q y ∘ σ.symm) ∘ σ)
        rw [hcomp]
        exact hP
    · funext i
      simp
  · intro x _
    exact (distinctFour_solWeight_perm (h := h) x σ).symm


/-! ## Case II: the two prime sets, their products `g, g'` and the residual denominators `u_i` -/

private def distinctFour_Pset (q : ℕ) (qvec : Fin 4 → ℕ) : Finset ℕ :=
  q.primeFactors.filter (fun p =>
    (p ∣ qvec 0 ∨ p ∣ qvec 1) ∧ ¬ p ∣ qvec 2 ∧ ¬ p ∣ qvec 3)

private def distinctFour_Pset' (q : ℕ) (qvec : Fin 4 → ℕ) : Finset ℕ :=
  q.primeFactors.filter (fun p =>
    (p ∣ qvec 2 ∨ p ∣ qvec 3) ∧ ¬ p ∣ qvec 0 ∧ ¬ p ∣ qvec 1)

private def distinctFour_gOf (q : ℕ) (qvec : Fin 4 → ℕ) : ℕ :=
  ∏ p ∈ distinctFour_Pset q qvec, p

private def distinctFour_g'Of (q : ℕ) (qvec : Fin 4 → ℕ) : ℕ :=
  ∏ p ∈ distinctFour_Pset' q qvec, p

private def distinctFour_pairG (q : ℕ) (qvec : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  if i = 0 ∨ i = 1 then distinctFour_gOf q qvec
  else distinctFour_g'Of q qvec

private def distinctFour_uOf (q : ℕ) (qvec : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  ∏ p ∈ (q.primeFactors \
      (distinctFour_Pset q qvec ∪ distinctFour_Pset' q qvec)).filter
      (fun p => p ∣ qvec i), p

private theorem distinctFour_Pset_subset (q : ℕ) (qvec : Fin 4 → ℕ) :
    distinctFour_Pset q qvec ⊆ q.primeFactors :=
  Finset.filter_subset _ _

private theorem distinctFour_Pset'_subset (q : ℕ) (qvec : Fin 4 → ℕ) :
    distinctFour_Pset' q qvec ⊆ q.primeFactors :=
  Finset.filter_subset _ _

private theorem distinctFour_Pset_disjoint (q : ℕ) (qvec : Fin 4 → ℕ) :
    Disjoint (distinctFour_Pset q qvec) (distinctFour_Pset' q qvec) := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  unfold distinctFour_Pset at hp
  unfold distinctFour_Pset' at hp'
  rw [Finset.mem_filter] at hp hp'
  rcases hp.2.1 with h | h
  · exact hp'.2.2.1 h
  · exact hp'.2.2.2 h

private theorem distinctFour_dvd_pair_of_mem_Pset {q : ℕ}
    {qvec : Fin 4 → ℕ} (hqvec : ∀ i, 0 < qvec i)
    (hadm : Admissible qvec) {p : ℕ}
    (hp : p ∈ distinctFour_Pset q qvec) :
    p ∣ qvec 0 ∧ p ∣ qvec 1 := by
  unfold distinctFour_Pset at hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpq, hor, hnot2, hnot3⟩ := hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpq
  have hpmem : p ∈ Finset.univ.biUnion (fun i => (qvec i).primeFactors) := by
    rw [Finset.mem_biUnion]
    rcases hor with h | h
    · exact ⟨0, Finset.mem_univ 0,
        Nat.mem_primeFactors.mpr ⟨hpp, h, (hqvec 0).ne'⟩⟩
    · exact ⟨1, Finset.mem_univ 1,
        Nat.mem_primeFactors.mpr ⟨hpp, h, (hqvec 1).ne'⟩⟩
  have hcard := hadm p hpmem
  have hsubset : Finset.univ.filter (fun i => p ∣ qvec i) ⊆ {0, 1} := by
    intro j hj
    rw [Finset.mem_filter] at hj
    fin_cases j
    · simp
    · simp
    · exact absurd hj.2 hnot2
    · exact absurd hj.2 hnot3
  have heq : Finset.univ.filter (fun i => p ∣ qvec i) = {0, 1} := by
    apply Finset.eq_of_subset_of_card_le hsubset
    rw [Finset.card_pair (by decide)]
    exact hcard
  constructor
  · have h0 : (0 : Fin 4) ∈ Finset.univ.filter (fun i => p ∣ qvec i) := by
      rw [heq]
      simp
    exact (Finset.mem_filter.mp h0).2
  · have h1 : (1 : Fin 4) ∈ Finset.univ.filter (fun i => p ∣ qvec i) := by
      rw [heq]
      simp
    exact (Finset.mem_filter.mp h1).2

private theorem distinctFour_dvd_pair_of_mem_Pset' {q : ℕ}
    {qvec : Fin 4 → ℕ} (hqvec : ∀ i, 0 < qvec i)
    (hadm : Admissible qvec) {p : ℕ}
    (hp : p ∈ distinctFour_Pset' q qvec) :
    p ∣ qvec 2 ∧ p ∣ qvec 3 := by
  unfold distinctFour_Pset' at hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpq, hor, hnot0, hnot1⟩ := hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpq
  have hpmem : p ∈ Finset.univ.biUnion (fun i => (qvec i).primeFactors) := by
    rw [Finset.mem_biUnion]
    rcases hor with h | h
    · exact ⟨2, Finset.mem_univ 2,
        Nat.mem_primeFactors.mpr ⟨hpp, h, (hqvec 2).ne'⟩⟩
    · exact ⟨3, Finset.mem_univ 3,
        Nat.mem_primeFactors.mpr ⟨hpp, h, (hqvec 3).ne'⟩⟩
  have hcard := hadm p hpmem
  have hsubset : Finset.univ.filter (fun i => p ∣ qvec i) ⊆ {2, 3} := by
    intro j hj
    rw [Finset.mem_filter] at hj
    fin_cases j
    · exact absurd hj.2 hnot0
    · exact absurd hj.2 hnot1
    · simp
    · simp
  have heq : Finset.univ.filter (fun i => p ∣ qvec i) = {2, 3} := by
    apply Finset.eq_of_subset_of_card_le hsubset
    rw [Finset.card_pair (by decide)]
    exact hcard
  constructor
  · have h2 : (2 : Fin 4) ∈ Finset.univ.filter (fun i => p ∣ qvec i) := by
      rw [heq]
      simp
    exact (Finset.mem_filter.mp h2).2
  · have h3 : (3 : Fin 4) ∈ Finset.univ.filter (fun i => p ∣ qvec i) := by
      rw [heq]
      simp
    exact (Finset.mem_filter.mp h3).2

private theorem distinctFour_gOf_dvd_q {q : ℕ} (hqsf : Squarefree q)
    (qvec : Fin 4 → ℕ) : distinctFour_gOf q qvec ∣ q := by
  unfold distinctFour_gOf
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hqsf]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (distinctFour_Pset_subset q qvec)

private theorem distinctFour_g'Of_dvd_q {q : ℕ} (hqsf : Squarefree q)
    (qvec : Fin 4 → ℕ) : distinctFour_g'Of q qvec ∣ q := by
  unfold distinctFour_g'Of
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hqsf]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (distinctFour_Pset'_subset q qvec)

private theorem distinctFour_gOf_pos (q : ℕ) (qvec : Fin 4 → ℕ) :
    0 < distinctFour_gOf q qvec := by
  unfold distinctFour_gOf
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors
    (distinctFour_Pset_subset q qvec hp)).pos

private theorem distinctFour_g'Of_pos (q : ℕ) (qvec : Fin 4 → ℕ) :
    0 < distinctFour_g'Of q qvec := by
  unfold distinctFour_g'Of
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors
    (distinctFour_Pset'_subset q qvec hp)).pos


private theorem distinctFour_uOf_dvd_q {q : ℕ} (hqsf : Squarefree q)
    (qvec : Fin 4 → ℕ) (i : Fin 4) : distinctFour_uOf q qvec i ∣ q := by
  unfold distinctFour_uOf
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hqsf]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1

private theorem distinctFour_pairG_dvd_q {q : ℕ} (hqsf : Squarefree q)
    (qvec : Fin 4 → ℕ) (i : Fin 4) : distinctFour_pairG q qvec i ∣ q := by
  unfold distinctFour_pairG
  split_ifs
  · exact distinctFour_gOf_dvd_q hqsf qvec
  · exact distinctFour_g'Of_dvd_q hqsf qvec

private theorem distinctFour_prime_mem_of_dvd_prod_primes {p : ℕ}
    (hp : p.Prime) {s : Finset ℕ} (hs : ∀ r ∈ s, r.Prime)
    (hdvd : p ∣ ∏ r ∈ s, r) : p ∈ s := by
  rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
  obtain ⟨r, hr, hpr⟩ := hdvd
  have hpr' : p = r := (Nat.prime_dvd_prime_iff_eq hp (hs r hr)).mp hpr
  rw [hpr']
  exact hr

private theorem distinctFour_coprime_pairG_uOf (q : ℕ) (qvec : Fin 4 → ℕ)
    (i : Fin 4) :
    Nat.Coprime (distinctFour_pairG q qvec i) (distinctFour_uOf q qvec i) := by
  apply Nat.coprime_of_dvd
  intro k hk hkpair hku
  have hkU : k ∈ (q.primeFactors \
      (distinctFour_Pset q qvec ∪ distinctFour_Pset' q qvec)).filter
      (fun p => p ∣ qvec i) := by
    apply distinctFour_prime_mem_of_dvd_prod_primes hk _ hku
    intro r hr
    exact Nat.prime_of_mem_primeFactors
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1
  have hknot : k ∉ distinctFour_Pset q qvec ∪ distinctFour_Pset' q qvec :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hkU).1).2
  apply hknot
  unfold distinctFour_pairG at hkpair
  split_ifs at hkpair
  · apply Finset.mem_union_left
    unfold distinctFour_gOf at hkpair
    apply distinctFour_prime_mem_of_dvd_prod_primes hk _ hkpair
    intro r hr
    exact Nat.prime_of_mem_primeFactors (distinctFour_Pset_subset q qvec hr)
  · apply Finset.mem_union_right
    unfold distinctFour_g'Of at hkpair
    apply distinctFour_prime_mem_of_dvd_prod_primes hk _ hkpair
    intro r hr
    exact Nat.prime_of_mem_primeFactors (distinctFour_Pset'_subset q qvec hr)

private theorem distinctFour_prod_filter_union_eq_pairG {q : ℕ}
    {qvec : Fin 4 → ℕ} (hqvec : ∀ i, 0 < qvec i)
    (hadm : Admissible qvec) (i : Fin 4) :
    (∏ p ∈ (qvec i).primeFactors.filter
        (fun p => p ∈ distinctFour_Pset q qvec ∪ distinctFour_Pset' q qvec), p)
      = distinctFour_pairG q qvec i := by
  fin_cases i
  · unfold distinctFour_pairG distinctFour_gOf
    rw [if_pos (by decide)]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpq0, hpP | hpP'⟩
      · exact hpP
      · exfalso
        unfold distinctFour_Pset' at hpP'
        rw [Finset.mem_filter] at hpP'
        exact hpP'.2.2.1 (Nat.dvd_of_mem_primeFactors hpq0)
    · intro hpP
      refine ⟨?_, Or.inl hpP⟩
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (distinctFour_Pset_subset q qvec hpP),
          (distinctFour_dvd_pair_of_mem_Pset hqvec hadm hpP).1, (hqvec 0).ne'⟩
  · unfold distinctFour_pairG distinctFour_gOf
    rw [if_pos (by decide)]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpq1, hpP | hpP'⟩
      · exact hpP
      · exfalso
        unfold distinctFour_Pset' at hpP'
        rw [Finset.mem_filter] at hpP'
        exact hpP'.2.2.2 (Nat.dvd_of_mem_primeFactors hpq1)
    · intro hpP
      refine ⟨?_, Or.inl hpP⟩
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (distinctFour_Pset_subset q qvec hpP),
          (distinctFour_dvd_pair_of_mem_Pset hqvec hadm hpP).2, (hqvec 1).ne'⟩
  · unfold distinctFour_pairG distinctFour_g'Of
    rw [if_neg (by decide)]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpq2, hpP | hpP'⟩
      · exfalso
        unfold distinctFour_Pset at hpP
        rw [Finset.mem_filter] at hpP
        exact hpP.2.2.1 (Nat.dvd_of_mem_primeFactors hpq2)
      · exact hpP'
    · intro hpP'
      refine ⟨?_, Or.inr hpP'⟩
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (distinctFour_Pset'_subset q qvec hpP'),
          (distinctFour_dvd_pair_of_mem_Pset' hqvec hadm hpP').1, (hqvec 2).ne'⟩
  · unfold distinctFour_pairG distinctFour_g'Of
    rw [if_neg (by decide)]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpq3, hpP | hpP'⟩
      · exfalso
        unfold distinctFour_Pset at hpP
        rw [Finset.mem_filter] at hpP
        exact hpP.2.2.2 (Nat.dvd_of_mem_primeFactors hpq3)
      · exact hpP'
    · intro hpP'
      refine ⟨?_, Or.inr hpP'⟩
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (distinctFour_Pset'_subset q qvec hpP'),
          (distinctFour_dvd_pair_of_mem_Pset' hqvec hadm hpP').2, (hqvec 3).ne'⟩

private theorem distinctFour_uOf_eq_prod_filter_not {q : ℕ} (hq : q ≠ 0)
    {qvec : Fin 4 → ℕ} (hqvecdvd : ∀ i, qvec i ∣ q)
    (hqvec : ∀ i, 0 < qvec i) (i : Fin 4) :
    distinctFour_uOf q qvec i
      = ∏ p ∈ (qvec i).primeFactors.filter
          (fun p => p ∉ distinctFour_Pset q qvec ∪
            distinctFour_Pset' q qvec), p := by
  unfold distinctFour_uOf
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hpq, hpnot⟩, hpdvd⟩
    refine ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hpq, hpdvd, (hqvec i).ne'⟩, hpnot⟩
  · rintro ⟨hpqi, hpnot⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpqi
    have hpdvd : p ∣ qvec i := Nat.dvd_of_mem_primeFactors hpqi
    have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    exact ⟨⟨Nat.mem_primeFactors.mpr
      ⟨hpp, hpdvd.trans (hqvecdvd i), hqpos.ne'⟩, hpnot⟩, hpdvd⟩

private theorem distinctFour_qvec_eq_pairG_mul_uOf {q : ℕ} (hq : q ≠ 0)
    (hqsf : Squarefree q) {qvec : Fin 4 → ℕ}
    (hqvecdvd : ∀ i, qvec i ∣ q) (hqvec : ∀ i, 0 < qvec i)
    (hadm : Admissible qvec) (i : Fin 4) :
    qvec i = distinctFour_pairG q qvec i * distinctFour_uOf q qvec i := by
  have hprod : (∏ p ∈ (qvec i).primeFactors, p) = qvec i :=
    Nat.prod_primeFactors_of_squarefree (hqsf.squarefree_of_dvd (hqvecdvd i))
  rw [← hprod,
    ← Finset.prod_filter_mul_prod_filter_not (qvec i).primeFactors
      (fun p => p ∈ distinctFour_Pset q qvec ∪ distinctFour_Pset' q qvec)
      (fun p => p),
    distinctFour_prod_filter_union_eq_pairG hqvec hadm i,
    ← distinctFour_uOf_eq_prod_filter_not hq hqvecdvd hqvec i]


private def distinctFour_crossProd (qvec : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  ![Nat.gcd (qvec 0) (qvec 2) * Nat.gcd (qvec 0) (qvec 3),
    Nat.gcd (qvec 1) (qvec 2) * Nat.gcd (qvec 1) (qvec 3),
    Nat.gcd (qvec 2) (qvec 0) * Nat.gcd (qvec 2) (qvec 1),
    Nat.gcd (qvec 3) (qvec 0) * Nat.gcd (qvec 3) (qvec 1)] i

private theorem distinctFour_uOf_lt {q h : ℕ} (hqsf : Squarefree q)
    {qvec : Fin 4 → ℕ} (hqvec : ∀ i, 0 < qvec i)
    (hpart : distinctFour_part01 h qvec) (i : Fin 4) :
    distinctFour_uOf q qvec i < 4 * h ^ 2 := by
  obtain ⟨h02, h03, h12, h13⟩ := hpart
  have key : ∀ i : Fin 4,
      (∀ p : ℕ, p.Prime →
        p ∈ (q.primeFactors \
          (distinctFour_Pset q qvec ∪ distinctFour_Pset' q qvec)).filter
          (fun p => p ∣ qvec i) →
        p ∣ distinctFour_crossProd qvec i) →
      distinctFour_uOf q qvec i ∣ distinctFour_crossProd qvec i := by
    intro i hi
    apply distinctFour_squarefree_dvd_of_prime_dvd
      (hqsf.squarefree_of_dvd (distinctFour_uOf_dvd_q hqsf qvec i))
    intro p hp hpdvd
    apply hi p hp
    apply distinctFour_prime_mem_of_dvd_prod_primes hp _ hpdvd
    intro r hr
    exact Nat.prime_of_mem_primeFactors
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1
  fin_cases i
  · refine lt_of_le_of_lt (Nat.le_of_dvd ?_ (key 0 ?_)) ?_
    · show 0 < distinctFour_crossProd qvec 0
      unfold distinctFour_crossProd
      simp only [Matrix.cons_val_zero]
      exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (hqvec 0))
        (Nat.gcd_pos_of_pos_left _ (hqvec 0))
    · intro p hp hpU
      have hpU' := Finset.mem_filter.mp hpU
      have hpq := (Finset.mem_sdiff.mp hpU'.1).1
      have hpnot := (Finset.mem_sdiff.mp hpU'.1).2
      have hpqi := hpU'.2
      have hpnotP : p ∉ distinctFour_Pset q qvec :=
        fun hmem => hpnot (Finset.mem_union_left _ hmem)
      show p ∣ distinctFour_crossProd qvec 0
      simp only [distinctFour_crossProd, Matrix.cons_val_zero]
      by_cases h2 : p ∣ qvec 2
      · exact dvd_mul_of_dvd_left (Nat.dvd_gcd hpqi h2) _
      · by_cases h3 : p ∣ qvec 3
        · exact dvd_mul_of_dvd_right (Nat.dvd_gcd hpqi h3) _
        · exfalso
          apply hpnotP
          unfold distinctFour_Pset
          rw [Finset.mem_filter]
          exact ⟨hpq, Or.inl hpqi, h2, h3⟩
    · show distinctFour_crossProd qvec 0 < 4 * h ^ 2
      unfold distinctFour_crossProd
      simp only [Matrix.cons_val_zero]
      nlinarith [h02, h03, Nat.gcd_pos_of_pos_left (qvec 2) (hqvec 0),
        Nat.gcd_pos_of_pos_left (qvec 3) (hqvec 0)]
  · refine lt_of_le_of_lt (Nat.le_of_dvd ?_ (key 1 ?_)) ?_
    · show 0 < distinctFour_crossProd qvec 1
      unfold distinctFour_crossProd
      simp only [Matrix.cons_val_one, Matrix.head_cons]
      exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (hqvec 1))
        (Nat.gcd_pos_of_pos_left _ (hqvec 1))
    · intro p hp hpU
      have hpU' := Finset.mem_filter.mp hpU
      have hpq := (Finset.mem_sdiff.mp hpU'.1).1
      have hpnot := (Finset.mem_sdiff.mp hpU'.1).2
      have hpqi := hpU'.2
      have hpnotP : p ∉ distinctFour_Pset q qvec :=
        fun hmem => hpnot (Finset.mem_union_left _ hmem)
      show p ∣ distinctFour_crossProd qvec 1
      simp only [distinctFour_crossProd, Matrix.cons_val_one, Matrix.head_cons]
      by_cases h2 : p ∣ qvec 2
      · exact dvd_mul_of_dvd_left (Nat.dvd_gcd hpqi h2) _
      · by_cases h3 : p ∣ qvec 3
        · exact dvd_mul_of_dvd_right (Nat.dvd_gcd hpqi h3) _
        · exfalso
          apply hpnotP
          unfold distinctFour_Pset
          rw [Finset.mem_filter]
          exact ⟨hpq, Or.inr hpqi, h2, h3⟩
    · show distinctFour_crossProd qvec 1 < 4 * h ^ 2
      unfold distinctFour_crossProd
      simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
      nlinarith [h12, h13, Nat.gcd_pos_of_pos_left (qvec 2) (hqvec 1),
        Nat.gcd_pos_of_pos_left (qvec 3) (hqvec 1)]
  · refine lt_of_le_of_lt (Nat.le_of_dvd ?_ (key 2 ?_)) ?_
    · show 0 < distinctFour_crossProd qvec 2
      unfold distinctFour_crossProd
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (hqvec 2))
        (Nat.gcd_pos_of_pos_left _ (hqvec 2))
    · intro p hp hpU
      have hpU' := Finset.mem_filter.mp hpU
      have hpq := (Finset.mem_sdiff.mp hpU'.1).1
      have hpnot := (Finset.mem_sdiff.mp hpU'.1).2
      have hpqi := hpU'.2
      have hpnotP' : p ∉ distinctFour_Pset' q qvec :=
        fun hmem => hpnot (Finset.mem_union_right _ hmem)
      show p ∣ distinctFour_crossProd qvec 2
      simp only [distinctFour_crossProd, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      by_cases h0 : p ∣ qvec 0
      · exact dvd_mul_of_dvd_left (Nat.dvd_gcd hpqi h0) _
      · by_cases h1 : p ∣ qvec 1
        · exact dvd_mul_of_dvd_right (Nat.dvd_gcd hpqi h1) _
        · exfalso
          apply hpnotP'
          unfold distinctFour_Pset'
          rw [Finset.mem_filter]
          exact ⟨hpq, Or.inl hpqi, h0, h1⟩
    · show distinctFour_crossProd qvec 2 < 4 * h ^ 2
      unfold distinctFour_crossProd
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [Nat.gcd_comm (qvec 2) (qvec 0), Nat.gcd_comm (qvec 2) (qvec 1)]
      nlinarith [h02, h12, Nat.gcd_pos_of_pos_left (qvec 2) (hqvec 0),
        Nat.gcd_pos_of_pos_left (qvec 2) (hqvec 1)]
  · refine lt_of_le_of_lt (Nat.le_of_dvd ?_ (key 3 ?_)) ?_
    · show 0 < distinctFour_crossProd qvec 3
      unfold distinctFour_crossProd
      simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (hqvec 3))
        (Nat.gcd_pos_of_pos_left _ (hqvec 3))
    · intro p hp hpU
      have hpU' := Finset.mem_filter.mp hpU
      have hpq := (Finset.mem_sdiff.mp hpU'.1).1
      have hpnot := (Finset.mem_sdiff.mp hpU'.1).2
      have hpqi := hpU'.2
      have hpnotP' : p ∉ distinctFour_Pset' q qvec :=
        fun hmem => hpnot (Finset.mem_union_right _ hmem)
      show p ∣ distinctFour_crossProd qvec 3
      simp only [distinctFour_crossProd, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons]
      by_cases h0 : p ∣ qvec 0
      · exact dvd_mul_of_dvd_left (Nat.dvd_gcd hpqi h0) _
      · by_cases h1 : p ∣ qvec 1
        · exact dvd_mul_of_dvd_right (Nat.dvd_gcd hpqi h1) _
        · exfalso
          apply hpnotP'
          unfold distinctFour_Pset'
          rw [Finset.mem_filter]
          exact ⟨hpq, Or.inr hpqi, h0, h1⟩
    · show distinctFour_crossProd qvec 3 < 4 * h ^ 2
      unfold distinctFour_crossProd
      simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      rw [Nat.gcd_comm (qvec 3) (qvec 0), Nat.gcd_comm (qvec 3) (qvec 1)]
      nlinarith [h03, h13, Nat.gcd_pos_of_pos_left (qvec 3) (hqvec 0),
        Nat.gcd_pos_of_pos_left (qvec 3) (hqvec 1)]

private theorem distinctFour_admissible_denVec_of_mem_solSet
    {q : ℕ} [NeZero q] (hqsf : Squarefree q)
    {x : Fin 4 → ZMod q} (hx : x ∈ distinctFour_solSet q) :
    Admissible (distinctFour_denVec q x) := by
  by_contra hnadm
  have hempty := distinctFour_sol_empty_of_not_admissible hqsf
    (qvec := distinctFour_denVec q x) (fun i => den_dvd q (x i)) hnadm
  have hxSol : x ∈ Sol q (distinctFour_denVec q x) := by
    rw [distinctFour_mem_Sol]
    exact ⟨fun i => rfl, (distinctFour_mem_solSet.mp hx).1⟩
  rw [hempty] at hxSol
  exact Finset.notMem_empty x hxSol


/-! ## Prime-component decomposition for the standard partition -/

private theorem distinctFour_decomp_pair {q h : ℕ} [NeZero q]
    (hqsf : Squarefree q) {x : Fin 4 → ZMod q}
    (hx : x ∈ distinctFour_solSet q)
    (hpart : distinctFour_part01 h (distinctFour_denVec q x)) :
    ∃ α α' y : Fin 4 → ZMod q,
      den q (α 0) = distinctFour_gOf q (distinctFour_denVec q x) ∧
      α 1 = -α 0 ∧ α 2 = 0 ∧ α 3 = 0 ∧
      den q (α' 2) = distinctFour_g'Of q (distinctFour_denVec q x) ∧
      α' 3 = -α' 2 ∧ α' 0 = 0 ∧ α' 1 = 0 ∧
      (∀ i, x i = α i + α' i + y i) ∧
      (∑ i, y i) = 0 ∧
      (∀ i, den q (y i)
        = distinctFour_uOf q (distinctFour_denVec q x) i) ∧
      y 0 + y 1 ≠ 0 ∧ y 2 + y 3 ≠ 0 := by
  classical
  set qvec := distinctFour_denVec q x with hqvecdef
  have hxmem := distinctFour_mem_solSet.mp hx
  obtain ⟨hsum, hinj, hgt⟩ := hxmem
  have hadm : Admissible qvec :=
    distinctFour_admissible_denVec_of_mem_solSet hqsf hx
  have hqvecpos : ∀ i, 0 < qvec i := fun i => by
    show 0 < den q (x i)
    have := hgt i
    omega
  set α : Fin 4 → ZMod q :=
    fun i => ∑ p ∈ distinctFour_Pset q qvec, primeComp q p (x i) with hαdef
  set α' : Fin 4 → ZMod q :=
    fun i => ∑ p ∈ distinctFour_Pset' q qvec, primeComp q p (x i) with hα'def
  set y : Fin 4 → ZMod q := fun i => x i - α i - α' i with hydef
  have hP := distinctFour_decomp hqsf x hsum (distinctFour_Pset q qvec)
    (distinctFour_Pset_subset q qvec)
  obtain ⟨hαsum, -, -, hαden, -, -⟩ := hP
  have hP' := distinctFour_decomp hqsf x hsum (distinctFour_Pset' q qvec)
    (distinctFour_Pset'_subset q qvec)
  obtain ⟨hα'sum, -, -, hα'den, -, -⟩ := hP'
  have hU := distinctFour_decomp hqsf x hsum
    (distinctFour_Pset q qvec ∪ distinctFour_Pset' q qvec)
    (Finset.union_subset (distinctFour_Pset_subset q qvec)
      (distinctFour_Pset'_subset q qvec))
  obtain ⟨-, hyUsum, hxU, -, -, hyUden⟩ := hU
  -- denominators of α
  have hα0den : den q (α 0) = distinctFour_gOf q qvec := by
    have h1 := hαden 0
    have hfilter : (distinctFour_Pset q qvec).filter
        (fun p => p ∣ den q (x 0)) = distinctFour_Pset q qvec := by
      apply Finset.filter_true_of_mem
      intro p hp
      exact (distinctFour_dvd_pair_of_mem_Pset hqvecpos hadm hp).1
    rw [hfilter] at h1
    exact h1
  have hα2 : α 2 = 0 := by
    have h1 := hαden 2
    have hfilter : (distinctFour_Pset q qvec).filter
        (fun p => p ∣ den q (x 2)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p hp
      unfold distinctFour_Pset at hp
      rw [Finset.mem_filter] at hp
      exact hp.2.2.1
    rw [hfilter] at h1
    simp at h1
    exact (den_eq_one_iff_eq_zero (α 2)).mp h1
  have hα3 : α 3 = 0 := by
    have h1 := hαden 3
    have hfilter : (distinctFour_Pset q qvec).filter
        (fun p => p ∣ den q (x 3)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p hp
      unfold distinctFour_Pset at hp
      rw [Finset.mem_filter] at hp
      exact hp.2.2.2
    rw [hfilter] at h1
    simp at h1
    exact (den_eq_one_iff_eq_zero (α 3)).mp h1
  have hα1 : α 1 = -α 0 := by
    have hαsum' : α 0 + α 1 + α 2 + α 3 = 0 := by
      have h1 := hαsum
      rw [Fin.sum_univ_four] at h1
      exact h1
    rw [hα2, hα3] at hαsum'
    simp at hαsum'
    exact eq_neg_of_add_eq_zero_right hαsum'
  -- denominators of α'
  have hα'2den : den q (α' 2) = distinctFour_g'Of q qvec := by
    have h1 := hα'den 2
    have hfilter : (distinctFour_Pset' q qvec).filter
        (fun p => p ∣ den q (x 2)) = distinctFour_Pset' q qvec := by
      apply Finset.filter_true_of_mem
      intro p hp
      exact (distinctFour_dvd_pair_of_mem_Pset' hqvecpos hadm hp).1
    rw [hfilter] at h1
    exact h1
  have hα'0 : α' 0 = 0 := by
    have h1 := hα'den 0
    have hfilter : (distinctFour_Pset' q qvec).filter
        (fun p => p ∣ den q (x 0)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p hp
      unfold distinctFour_Pset' at hp
      rw [Finset.mem_filter] at hp
      exact hp.2.2.1
    rw [hfilter] at h1
    simp at h1
    exact (den_eq_one_iff_eq_zero (α' 0)).mp h1
  have hα'1 : α' 1 = 0 := by
    have h1 := hα'den 1
    have hfilter : (distinctFour_Pset' q qvec).filter
        (fun p => p ∣ den q (x 1)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p hp
      unfold distinctFour_Pset' at hp
      rw [Finset.mem_filter] at hp
      exact hp.2.2.2
    rw [hfilter] at h1
    simp at h1
    exact (den_eq_one_iff_eq_zero (α' 1)).mp h1
  have hα'3 : α' 3 = -α' 2 := by
    have hα'sum' : α' 0 + α' 1 + α' 2 + α' 3 = 0 := by
      have h1 := hα'sum
      rw [Fin.sum_univ_four] at h1
      exact h1
    rw [hα'0, hα'1] at hα'sum'
    simp at hα'sum'
    exact eq_neg_of_add_eq_zero_right hα'sum'
  -- y from the union decomposition
  have hy_eq : ∀ i, y i
      = x i - ∑ p ∈ distinctFour_Pset q qvec ∪ distinctFour_Pset' q qvec,
          primeComp q p (x i) := by
    intro i
    show x i - α i - α' i = _
    rw [Finset.sum_union (distinctFour_Pset_disjoint q qvec)]
    abel
  have hyden : ∀ i, den q (y i) = distinctFour_uOf q qvec i := by
    intro i
    have h1 := hyUden i
    rw [hy_eq i]
    exact h1
  have hysum : (∑ i, y i) = 0 := by
    have h1 : ∀ i, y i
        = x i - ∑ p ∈ distinctFour_Pset q qvec ∪ distinctFour_Pset' q qvec,
            primeComp q p (x i) := hy_eq
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    exact hyUsum
  have hxeq : ∀ i, x i = α i + α' i + y i := by
    intro i
    show x i = α i + α' i + (x i - α i - α' i)
    abel
  have hpair01 : y 0 + y 1 ≠ 0 := by
    have hxy : y 0 + y 1 = x 0 + x 1 := by
      have h0 := hxeq 0
      have h1 := hxeq 1
      rw [hα'0] at h0
      rw [hα1, hα'1] at h1
      simp at h0 h1
      rw [h0, h1]
      abel
    rw [hxy]
    intro hcon
    have hx1 : x 1 = -x 0 := eq_neg_of_add_eq_zero_right hcon
    have hdeneq : qvec 1 = qvec 0 := by
      show den q (x 1) = den q (x 0)
      rw [hx1, distinctFour_den_neg hqsf]
    have : (1 : Fin 4) = 0 := hinj hdeneq
    exact absurd this (by decide)
  have hpair23 : y 2 + y 3 ≠ 0 := by
    have hxy : y 2 + y 3 = x 2 + x 3 := by
      have h2 := hxeq 2
      have h3 := hxeq 3
      rw [hα2] at h2
      rw [hα3, hα'3] at h3
      simp at h2 h3
      rw [h2, h3]
      abel
    rw [hxy]
    intro hcon
    have hx3 : x 3 = -x 2 := eq_neg_of_add_eq_zero_right hcon
    have hdeneq : qvec 3 = qvec 2 := by
      show den q (x 3) = den q (x 2)
      rw [hx3, distinctFour_den_neg hqsf]
    have : (3 : Fin 4) = 2 := hinj hdeneq
    exact absurd this (by decide)
  exact ⟨α, α', y, hα0den, hα1, hα2, hα3, hα'2den, hα'3, hα'0, hα'1,
    hxeq, hysum, hyden, hpair01, hpair23⟩


private theorem distinctFour_pairG_zero (q : ℕ) (qvec : Fin 4 → ℕ) :
    distinctFour_pairG q qvec 0 = distinctFour_gOf q qvec := by
  unfold distinctFour_pairG
  rw [if_pos (Or.inl rfl)]

private theorem distinctFour_pairG_one (q : ℕ) (qvec : Fin 4 → ℕ) :
    distinctFour_pairG q qvec 1 = distinctFour_gOf q qvec := by
  unfold distinctFour_pairG
  rw [if_pos (Or.inr rfl)]

private theorem distinctFour_pairG_two (q : ℕ) (qvec : Fin 4 → ℕ) :
    distinctFour_pairG q qvec 2 = distinctFour_g'Of q qvec := by
  unfold distinctFour_pairG
  rw [if_neg (by decide)]

private theorem distinctFour_pairG_three (q : ℕ) (qvec : Fin 4 → ℕ) :
    distinctFour_pairG q qvec 3 = distinctFour_g'Of q qvec := by
  unfold distinctFour_pairG
  rw [if_neg (by decide)]

private theorem distinctFour_solWeight_eq_pair {q h : ℕ} [NeZero q]
    (hqsf : Squarefree q) {x : Fin 4 → ZMod q}
    (hx : x ∈ distinctFour_solSet q) :
    distinctFour_solWeight q h x
      = (1 / ((Nat.totient (distinctFour_gOf q (distinctFour_denVec q x)) : ℝ) ^ 2
            * (Nat.totient (distinctFour_g'Of q (distinctFour_denVec q x)) : ℝ) ^ 2))
        * (∏ i, 1 / (Nat.totient
            (distinctFour_uOf q (distinctFour_denVec q x) i) : ℝ))
        * ∏ i, F_weight h (zmodToCircle q (x i)) := by
  classical
  set qvec := distinctFour_denVec q x with hqvecdef
  have hxmem := distinctFour_mem_solSet.mp hx
  have hadm : Admissible qvec :=
    distinctFour_admissible_denVec_of_mem_solSet hqsf hx
  have hqvecpos : ∀ i, 0 < qvec i := fun i => by
    show 0 < den q (x i)
    have := hxmem.2.2 i
    omega
  have hfact : ∀ i, qvec i
      = distinctFour_pairG q qvec i * distinctFour_uOf q qvec i :=
    fun i => distinctFour_qvec_eq_pairG_mul_uOf (NeZero.ne q) hqsf
      (fun j => den_dvd q (x j)) hqvecpos hadm i
  have htot : ∀ i, (Nat.totient (qvec i) : ℝ)
      = Nat.totient (distinctFour_pairG q qvec i)
        * Nat.totient (distinctFour_uOf q qvec i) := by
    intro i
    rw [hfact i, Nat.totient_mul (distinctFour_coprime_pairG_uOf q qvec i)]
    push_cast
    ring
  unfold distinctFour_solWeight lambda_vec
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four]
  rw [htot 0, htot 1, htot 2, htot 3,
    distinctFour_pairG_zero, distinctFour_pairG_one,
    distinctFour_pairG_two, distinctFour_pairG_three]
  ring


/-! ## Case II subcase predicates (standard partition) -/

private def distinctFour_caseIIa (q h : ℕ) (qvec : Fin 4 → ℕ) : Prop :=
  distinctFour_part01 h qvec ∧ h ≤ distinctFour_gOf q qvec ∧
    h ≤ distinctFour_g'Of q qvec

private def distinctFour_caseIIb (q h : ℕ) (qvec : Fin 4 → ℕ) : Prop :=
  distinctFour_part01 h qvec ∧ distinctFour_gOf q qvec < h ∧
    h ≤ distinctFour_g'Of q qvec

private def distinctFour_caseIIb' (q h : ℕ) (qvec : Fin 4 → ℕ) : Prop :=
  distinctFour_part01 h qvec ∧ distinctFour_g'Of q qvec < h ∧
    h ≤ distinctFour_gOf q qvec

private def distinctFour_caseIIc (q h : ℕ) (qvec : Fin 4 → ℕ) : Prop :=
  distinctFour_part01 h qvec ∧ distinctFour_gOf q qvec < h ∧
    distinctFour_g'Of q qvec < h

private instance (q h : ℕ) : DecidablePred (distinctFour_caseIIa q h) :=
  fun qvec => by unfold distinctFour_caseIIa distinctFour_part01; infer_instance

private instance (q h : ℕ) : DecidablePred (distinctFour_caseIIb q h) :=
  fun qvec => by unfold distinctFour_caseIIb distinctFour_part01; infer_instance

private instance (q h : ℕ) : DecidablePred (distinctFour_caseIIb' q h) :=
  fun qvec => by unfold distinctFour_caseIIb' distinctFour_part01; infer_instance

private instance (q h : ℕ) : DecidablePred (distinctFour_caseIIc q h) :=
  fun qvec => by unfold distinctFour_caseIIc distinctFour_part01; infer_instance


/-! ## Logarithmic absorption -/

private theorem distinctFour_log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith [h1]

/-- `(1 + log h) ^ A = O(h ^ ε)` for any fixed `A : ℕ` and `ε > 0`,
uniformly for `h ≥ 2`. -/
private theorem distinctFour_log_pow_le (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → (1 + Real.log (h : ℝ)) ^ A ≤ C * (h : ℝ) ^ ε := by
  -- Choose δ = ε / (A + 1), so that δ > 0 and δ * A ≤ ε.
  set δ : ℝ := ε / ((A : ℝ) + 1) with hδ_def
  have hA1 : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hA1
  have hδA : δ * (A : ℝ) ≤ ε := by
    rw [hδ_def, div_mul_eq_mul_div, div_le_iff₀ hA1]
    have hA : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    nlinarith [hε]
  -- The constant C = (1 + δ⁻¹) ^ A.
  refine ⟨(1 + δ⁻¹) ^ A, pow_pos (by positivity) A, ?_⟩
  intro h hh
  have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by linarith
  have hhpos : (0 : ℝ) < (h : ℝ) := by linarith
  have hlog_nonneg : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg hh1
  -- log h ≤ δ⁻¹ * h ^ δ
  have hlog_le : Real.log (h : ℝ) ≤ δ⁻¹ * (h : ℝ) ^ δ := by
    have := distinctFour_log_le_rpow_div hhpos hδ
    rwa [div_eq_inv_mul] at this
  -- 1 ≤ h ^ δ
  have hone_le : (1 : ℝ) ≤ (h : ℝ) ^ δ := by
    have := Real.rpow_le_rpow zero_le_one hh1 hδ.le
    rwa [Real.one_rpow] at this
  -- Hence 1 + log h ≤ (1 + δ⁻¹) * h ^ δ.
  have hbound : 1 + Real.log (h : ℝ) ≤ (1 + δ⁻¹) * (h : ℝ) ^ δ := by
    have hexp : (1 + δ⁻¹) * (h : ℝ) ^ δ = (h : ℝ) ^ δ + δ⁻¹ * (h : ℝ) ^ δ := by ring
    rw [hexp]
    linarith [hlog_le, hone_le]
  calc (1 + Real.log (h : ℝ)) ^ A
      ≤ ((1 + δ⁻¹) * (h : ℝ) ^ δ) ^ A :=
        pow_le_pow_left₀ (by linarith [hlog_nonneg]) hbound A
    _ = (1 + δ⁻¹) ^ A * ((h : ℝ) ^ δ) ^ A := mul_pow _ _ _
    _ = (1 + δ⁻¹) ^ A * (h : ℝ) ^ (δ * (A : ℝ)) := by
        have key : ((h : ℝ) ^ δ) ^ A = (h : ℝ) ^ (δ * (A : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hhpos.le]
        rw [key]
    _ ≤ (1 + δ⁻¹) ^ A * (h : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hh1 hδA)
          (pow_nonneg (by positivity) A)


/-! ## Solution sums over denominator vectors -/

private theorem distinctFour_solSum_eq_sum_ite {q h : ℕ} [NeZero q]
    (P : (Fin 4 → ℕ) → Prop) [DecidablePred P] :
    distinctFour_solSum q h P
      = ∑ x ∈ distinctFour_solSet q,
          if P (distinctFour_denVec q x)
          then distinctFour_solWeight q h x else 0 := by
  unfold distinctFour_solSum
  rw [Finset.sum_filter]

private theorem distinctFour_solSum_eq_sum_D {q h : ℕ} [NeZero q]
    (P : (Fin 4 → ℕ) → Prop) [DecidablePred P] :
    distinctFour_solSum q h P
      = ∑ qvec ∈ (D_set q).filter P,
          lambda_vec qvec * S_weight q h qvec := by
  classical
  have hset : (distinctFour_solSet q).filter
        (fun x => P (distinctFour_denVec q x))
      = ((D_set q).filter P).biUnion (fun qvec => Sol q qvec) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, hP⟩
      refine ⟨distinctFour_denVec q x, ⟨?_, hP⟩, ?_⟩
      · rw [distinctFour_mem_D_set (NeZero.ne q)]
        have hxmem := distinctFour_mem_solSet.mp hx
        exact ⟨fun i => ⟨den_dvd q (x i), hxmem.2.2 i⟩, hxmem.2.1⟩
      · rw [distinctFour_mem_Sol]
        exact ⟨fun i => rfl, (distinctFour_mem_solSet.mp hx).1⟩
    · rintro ⟨qvec, ⟨hqvecD, hP⟩, hxSol⟩
      rw [distinctFour_mem_Sol] at hxSol
      have hD := (distinctFour_mem_D_set (NeZero.ne q)).mp hqvecD
      have hdenvec : distinctFour_denVec q x = qvec := funext hxSol.1
      refine ⟨?_, by rw [hdenvec]; exact hP⟩
      rw [distinctFour_mem_solSet]
      refine ⟨hxSol.2, by rw [hdenvec]; exact hD.2,
        fun i => by rw [hxSol.1 i]; exact (hD.1 i).2⟩
  have hdisj : ∀ qvec ∈ (D_set q).filter P,
      ∀ qvec' ∈ (D_set q).filter P, qvec ≠ qvec' →
      Disjoint (Sol q qvec) (Sol q qvec') := by
    intro qvec _ qvec' _ hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [distinctFour_mem_Sol] at hx hx'
    apply hne
    funext i
    rw [← hx.1 i, hx'.1 i]
  unfold distinctFour_solSum
  rw [hset, Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro qvec _
  unfold S_weight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [distinctFour_mem_Sol] at hx
  unfold distinctFour_solWeight
  have hdenvec : distinctFour_denVec q x = qvec := funext hx.1
  rw [hdenvec]


/-! ## Permutations for the other partitions and pair swap -/

private noncomputable def distinctFour_perm02 : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![0, 2, 1, 3] (by decide)

private noncomputable def distinctFour_perm03 : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![0, 3, 1, 2] (by decide)

private noncomputable def distinctFour_permSwap : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![2, 3, 0, 1] (by decide)

private theorem distinctFour_part01_comp_perm02 {h : ℕ} {qvec : Fin 4 → ℕ} :
    distinctFour_part01 h (qvec ∘ distinctFour_perm02)
      ↔ distinctFour_part02 h qvec := by
  unfold distinctFour_part01 distinctFour_part02 distinctFour_perm02
  simp [Function.comp]

private theorem distinctFour_part01_comp_perm03 {h : ℕ} {qvec : Fin 4 → ℕ} :
    distinctFour_part01 h (qvec ∘ distinctFour_perm03)
      ↔ distinctFour_part03 h qvec := by
  unfold distinctFour_part01 distinctFour_part03 distinctFour_perm03
  simp [Function.comp]

private theorem distinctFour_Pset_comp_permSwap (q : ℕ) (qvec : Fin 4 → ℕ) :
    distinctFour_Pset q (qvec ∘ distinctFour_permSwap)
      = distinctFour_Pset' q qvec := by
  ext p
  unfold distinctFour_Pset distinctFour_Pset' distinctFour_permSwap
  simp only [Finset.mem_filter, Function.comp_apply, Equiv.ofBijective_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]

private theorem distinctFour_Pset'_comp_permSwap (q : ℕ) (qvec : Fin 4 → ℕ) :
    distinctFour_Pset' q (qvec ∘ distinctFour_permSwap)
      = distinctFour_Pset q qvec := by
  ext p
  unfold distinctFour_Pset distinctFour_Pset' distinctFour_permSwap
  simp only [Finset.mem_filter, Function.comp_apply, Equiv.ofBijective_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]

private theorem distinctFour_gOf_comp_permSwap (q : ℕ) (qvec : Fin 4 → ℕ) :
    distinctFour_gOf q (qvec ∘ distinctFour_permSwap)
      = distinctFour_g'Of q qvec := by
  unfold distinctFour_gOf distinctFour_g'Of
  rw [distinctFour_Pset_comp_permSwap]

private theorem distinctFour_g'Of_comp_permSwap (q : ℕ) (qvec : Fin 4 → ℕ) :
    distinctFour_g'Of q (qvec ∘ distinctFour_permSwap)
      = distinctFour_gOf q qvec := by
  unfold distinctFour_gOf distinctFour_g'Of
  rw [distinctFour_Pset'_comp_permSwap]

private theorem distinctFour_part01_comp_permSwap {h : ℕ} {qvec : Fin 4 → ℕ} :
    distinctFour_part01 h (qvec ∘ distinctFour_permSwap)
      ↔ distinctFour_part01 h qvec := by
  unfold distinctFour_part01 distinctFour_permSwap
  simp only [Function.comp_apply, Equiv.ofBijective_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three]
  rw [Nat.gcd_comm (qvec 2) (qvec 0), Nat.gcd_comm (qvec 2) (qvec 1),
    Nat.gcd_comm (qvec 3) (qvec 0), Nat.gcd_comm (qvec 3) (qvec 1)]
  tauto

private theorem distinctFour_caseIIb'_iff_comp_permSwap {q h : ℕ}
    {qvec : Fin 4 → ℕ} :
    distinctFour_caseIIb' q h qvec
      ↔ distinctFour_caseIIb q h (qvec ∘ distinctFour_permSwap) := by
  unfold distinctFour_caseIIb distinctFour_caseIIb'
  rw [distinctFour_part01_comp_permSwap, distinctFour_gOf_comp_permSwap,
    distinctFour_g'Of_comp_permSwap]


/-! ## Assembly of cases -/

private instance (h : ℕ) : DecidablePred (distinctFour_part01 h) :=
  fun qvec => by unfold distinctFour_part01; infer_instance

private theorem distinctFour_solSum_part01_le {q h : ℕ} [NeZero q] :
    distinctFour_solSum q h (distinctFour_part01 h)
      ≤ distinctFour_solSum q h (distinctFour_caseIIa q h)
        + distinctFour_solSum q h (distinctFour_caseIIb q h)
        + distinctFour_solSum q h (distinctFour_caseIIb' q h)
        + distinctFour_solSum q h (distinctFour_caseIIc q h) := by
  classical
  rw [distinctFour_solSum_eq_sum_ite, distinctFour_solSum_eq_sum_ite,
    distinctFour_solSum_eq_sum_ite, distinctFour_solSum_eq_sum_ite,
    distinctFour_solSum_eq_sum_ite, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  classical
  have hw := distinctFour_solWeight_nonneg (q := q) (h := h) x
  have hite : ∀ (P : Prop) [Decidable P],
      0 ≤ (if P then distinctFour_solWeight q h x else 0) := by
    intro P _
    split_ifs
    · exact hw
    · exact le_rfl
  by_cases hpart : distinctFour_part01 h (distinctFour_denVec q x)
  · rw [if_pos hpart]
    by_cases hg : distinctFour_gOf q (distinctFour_denVec q x) < h <;>
      by_cases hg' : distinctFour_g'Of q (distinctFour_denVec q x) < h
    · have hsub : distinctFour_caseIIc q h (distinctFour_denVec q x) :=
        ⟨hpart, hg, hg'⟩
      rw [if_pos hsub]
      linarith [hite (distinctFour_caseIIa q h (distinctFour_denVec q x)),
        hite (distinctFour_caseIIb q h (distinctFour_denVec q x)),
        hite (distinctFour_caseIIb' q h (distinctFour_denVec q x))]
    · have hsub : distinctFour_caseIIb q h (distinctFour_denVec q x) :=
        ⟨hpart, hg, not_lt.mp hg'⟩
      rw [if_pos hsub]
      linarith [hite (distinctFour_caseIIa q h (distinctFour_denVec q x)),
        hite (distinctFour_caseIIb' q h (distinctFour_denVec q x)),
        hite (distinctFour_caseIIc q h (distinctFour_denVec q x))]
    · have hsub : distinctFour_caseIIb' q h (distinctFour_denVec q x) :=
        ⟨hpart, hg', not_lt.mp hg⟩
      rw [if_pos hsub]
      linarith [hite (distinctFour_caseIIa q h (distinctFour_denVec q x)),
        hite (distinctFour_caseIIb q h (distinctFour_denVec q x)),
        hite (distinctFour_caseIIc q h (distinctFour_denVec q x))]
    · have hsub : distinctFour_caseIIa q h (distinctFour_denVec q x) :=
        ⟨hpart, not_lt.mp hg, not_lt.mp hg'⟩
      rw [if_pos hsub]
      linarith [hite (distinctFour_caseIIb q h (distinctFour_denVec q x)),
        hite (distinctFour_caseIIb' q h (distinctFour_denVec q x)),
        hite (distinctFour_caseIIc q h (distinctFour_denVec q x))]
  · rw [if_neg hpart]
    have hna : ¬ distinctFour_caseIIa q h (distinctFour_denVec q x) :=
      fun hsub => hpart hsub.1
    have hnb : ¬ distinctFour_caseIIb q h (distinctFour_denVec q x) :=
      fun hsub => hpart hsub.1
    have hnb' : ¬ distinctFour_caseIIb' q h (distinctFour_denVec q x) :=
      fun hsub => hpart hsub.1
    have hnc : ¬ distinctFour_caseIIc q h (distinctFour_denVec q x) :=
      fun hsub => hpart hsub.1
    rw [if_neg hna, if_neg hnb, if_neg hnb', if_neg hnc]
    norm_num

private theorem distinctFour_solSum_caseIIb' {q h : ℕ} [NeZero q] :
    distinctFour_solSum q h (distinctFour_caseIIb' q h)
      = distinctFour_solSum q h (distinctFour_caseIIb q h) := by
  classical
  have h1 : distinctFour_solSum q h (distinctFour_caseIIb' q h)
      = distinctFour_solSum q h
          (fun qvec => distinctFour_caseIIb q h
            (qvec ∘ distinctFour_permSwap)) := by
    congr 1
    funext qvec
    exact propext distinctFour_caseIIb'_iff_comp_permSwap
  rw [h1, distinctFour_solSum_perm]

private theorem distinctFour_T_D_le_of_caseII_bounds {q h : ℕ} [NeZero q]
    (hqsf : Squarefree q) (hh : 2 ≤ h) {A B C : ℝ}
    (hIIa : distinctFour_solSum q h (distinctFour_caseIIa q h) ≤ A)
    (hIIb : distinctFour_solSum q h (distinctFour_caseIIb q h) ≤ B)
    (hIIc : distinctFour_solSum q h (distinctFour_caseIIc q h) ≤ C) :
    T_D q h ≤ 46080 * (distinctFour_J h : ℝ) ^ 4 * h * (P q) ^ 176
      + 3 * (A + 2 * B + C) := by
  classical
  have hpart_bound : distinctFour_solSum q h (distinctFour_part01 h)
      ≤ A + 2 * B + C := by
    refine le_trans distinctFour_solSum_part01_le ?_
    rw [distinctFour_solSum_caseIIb']
    linarith [hIIa, hIIb, hIIc]
  have hcaseI : distinctFour_solSum q h (distinctFour_caseI h)
      ≤ 46080 * (distinctFour_J h : ℝ) ^ 4 * h * (P q) ^ 176 := by
    rw [distinctFour_solSum_eq_sum_D]
    exact distinctFour_caseI_sum_le hqsf hh
  rw [distinctFour_T_D_eq_sum_sol]
  have hpoint : ∀ x ∈ distinctFour_solSet q,
      distinctFour_solWeight q h x
        ≤ (if distinctFour_caseI h (distinctFour_denVec q x)
            then distinctFour_solWeight q h x else 0)
          + (if distinctFour_part01 h (distinctFour_denVec q x)
              then distinctFour_solWeight q h x else 0)
          + (if distinctFour_part01 h
                (distinctFour_denVec q x ∘ distinctFour_perm02)
              then distinctFour_solWeight q h x else 0)
          + (if distinctFour_part01 h
                (distinctFour_denVec q x ∘ distinctFour_perm03)
              then distinctFour_solWeight q h x else 0) := by
    intro x _
    have hw := distinctFour_solWeight_nonneg (q := q) (h := h) x
    have hite : ∀ (P : Prop) [Decidable P],
        0 ≤ (if P then distinctFour_solWeight q h x else 0) := by
      intro P _
      split_ifs
      · exact hw
      · exact le_rfl
    by_cases hI : distinctFour_caseI h (distinctFour_denVec q x)
    · rw [if_pos hI]
      linarith [hite (distinctFour_part01 h (distinctFour_denVec q x)),
        hite (distinctFour_part01 h
          (distinctFour_denVec q x ∘ distinctFour_perm02)),
        hite (distinctFour_part01 h
          (distinctFour_denVec q x ∘ distinctFour_perm03))]
    · obtain hpart | hpart | hpart :=
        distinctFour_exists_partition_of_not_caseI hI
      · rw [if_pos hpart]
        linarith [hite (distinctFour_caseI h (distinctFour_denVec q x)),
          hite (distinctFour_part01 h
            (distinctFour_denVec q x ∘ distinctFour_perm02)),
          hite (distinctFour_part01 h
            (distinctFour_denVec q x ∘ distinctFour_perm03))]
      · have hpart' : distinctFour_part01 h
            (distinctFour_denVec q x ∘ distinctFour_perm02) :=
          distinctFour_part01_comp_perm02.mpr hpart
        rw [if_pos hpart']
        linarith [hite (distinctFour_caseI h (distinctFour_denVec q x)),
          hite (distinctFour_part01 h (distinctFour_denVec q x)),
          hite (distinctFour_part01 h
            (distinctFour_denVec q x ∘ distinctFour_perm03))]
      · have hpart' : distinctFour_part01 h
            (distinctFour_denVec q x ∘ distinctFour_perm03) :=
          distinctFour_part01_comp_perm03.mpr hpart
        rw [if_pos hpart']
        linarith [hite (distinctFour_caseI h (distinctFour_denVec q x)),
          hite (distinctFour_part01 h (distinctFour_denVec q x)),
          hite (distinctFour_part01 h
            (distinctFour_denVec q x ∘ distinctFour_perm02))]
  refine le_trans (Finset.sum_le_sum hpoint) ?_
  have hsI : (∑ x ∈ distinctFour_solSet q,
        if distinctFour_caseI h (distinctFour_denVec q x)
        then distinctFour_solWeight q h x else 0)
      = distinctFour_solSum q h (distinctFour_caseI h) :=
    (distinctFour_solSum_eq_sum_ite _).symm
  have hs01 : (∑ x ∈ distinctFour_solSet q,
        if distinctFour_part01 h (distinctFour_denVec q x)
        then distinctFour_solWeight q h x else 0)
      = distinctFour_solSum q h (distinctFour_part01 h) :=
    (distinctFour_solSum_eq_sum_ite _).symm
  have hs02 : (∑ x ∈ distinctFour_solSet q,
        if distinctFour_part01 h
            (distinctFour_denVec q x ∘ distinctFour_perm02)
        then distinctFour_solWeight q h x else 0)
      = distinctFour_solSum q h (distinctFour_part01 h) := by
    have hperm := distinctFour_solSum_perm (q := q) (h := h)
      (P := distinctFour_part01 h) (σ := distinctFour_perm02)
    rw [distinctFour_solSum_eq_sum_ite] at hperm
    exact hperm
  have hs03 : (∑ x ∈ distinctFour_solSet q,
        if distinctFour_part01 h
            (distinctFour_denVec q x ∘ distinctFour_perm03)
        then distinctFour_solWeight q h x else 0)
      = distinctFour_solSum q h (distinctFour_part01 h) := by
    have hperm := distinctFour_solSum_perm (q := q) (h := h)
      (P := distinctFour_part01 h) (σ := distinctFour_perm03)
    rw [distinctFour_solSum_eq_sum_ite] at hperm
    exact hperm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hsI, hs01, hs02, hs03]
  linarith [hcaseI, hpart_bound]


/-! ## Final absorption helpers -/

private theorem distinctFour_P_pow_le {q : ℕ} (hq : q ≠ 0) {k : ℕ}
    (hk : k ≤ 176) : (P q) ^ k ≤ (P q) ^ 176 :=
  pow_le_pow_right₀ (P_ge_one hq) hk

private theorem distinctFour_J_pow_four_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
      (distinctFour_J h : ℝ) ^ 4 ≤ C * (h : ℝ) ^ ε := by
  obtain ⟨C, hC, hCbound⟩ := distinctFour_log_pow_le 4 hε
  refine ⟨16 * C, by positivity, fun h hh => ?_⟩
  have hJ := distinctFour_J_le hh
  have hJnn : (0 : ℝ) ≤ distinctFour_J h := by positivity
  have hlognn : (0 : ℝ) ≤ 1 + Real.log h := by
    have : (0 : ℝ) ≤ Real.log h :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
    linarith
  calc (distinctFour_J h : ℝ) ^ 4
      ≤ (2 * (1 + Real.log h)) ^ 4 := pow_le_pow_left₀ hJnn hJ 4
    _ = 16 * (1 + Real.log h) ^ 4 := by ring
    _ ≤ 16 * (C * (h : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (hCbound h hh) (by norm_num)
    _ = 16 * C * (h : ℝ) ^ ε := by ring

private theorem distinctFour_three_add_log_sq_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
      (3 + Real.log h) ^ 2 ≤ C * (h : ℝ) ^ ε := by
  obtain ⟨C, hC, hCbound⟩ := distinctFour_log_pow_le 2 hε
  refine ⟨9 * C, by positivity, fun h hh => ?_⟩
  have hlognn : (0 : ℝ) ≤ Real.log h :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
  calc (3 + Real.log h) ^ 2
      ≤ (3 * (1 + Real.log h)) ^ 2 := by
        apply pow_le_pow_left₀ (by linarith) _ 2
        linarith
    _ = 9 * (1 + Real.log h) ^ 2 := by ring
    _ ≤ 9 * (C * (h : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (hCbound h hh) (by norm_num)
    _ = 9 * C * (h : ℝ) ^ ε := by ring


private theorem distinctFour_h_mul_rpow_half_le {h : ℕ} (hh : 2 ≤ h)
    {ε : ℝ} (hε : 0 < ε) :
    (h : ℝ) * (h : ℝ) ^ (ε / 2) ≤ (h : ℝ) ^ (1 + ε) := by
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  calc (h : ℝ) * (h : ℝ) ^ (ε / 2)
      = (h : ℝ) ^ (1 + ε / 2) := by
        rw [Real.rpow_add hhpos, Real.rpow_one]
    _ ≤ (h : ℝ) ^ (1 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)

private theorem distinctFour_rpow_half_le {h : ℕ} (hh : 2 ≤ h)
    {ε : ℝ} (hε : 0 < ε) :
    (h : ℝ) ^ (1 + ε / 2) ≤ (h : ℝ) ^ (1 + ε) :=
  Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (by omega : 1 ≤ h)) (by linarith)


private theorem distinctFour_prop_D_of_bounds
    (hIIa : ∀ (q h : ℕ) [NeZero q], 1 < q → Squarefree q → 2 ≤ h →
      distinctFour_solSum q h (distinctFour_caseIIa q h)
        ≤ 100000 * (3 + Real.log h) ^ 2 * h * (P q) ^ 42)
    (hIIb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q h : ℕ) [NeZero q], 1 < q → Squarefree q → 2 ≤ h →
        distinctFour_solSum q h (distinctFour_caseIIb q h)
          ≤ C * (h : ℝ) ^ (1 + ε) * (P q) ^ 3)
    (hIIc : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q h : ℕ) [NeZero q], 1 < q → Squarefree q → 2 ≤ h →
        distinctFour_solSum q h (distinctFour_caseIIc q h)
          ≤ C * (h : ℝ) ^ (1 + ε) * (P q) ^ 4) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q h : ℕ) [NeZero q], 1 < q → Squarefree q → 2 ≤ h →
        T_D q h ≤ C * (h : ℝ) ^ (1 + ε) * (P q) ^ 176 := by
  intro ε hε
  obtain ⟨CJ, hCJ, hJbound⟩ :=
    distinctFour_J_pow_four_le (ε := ε / 2) (by linarith)
  obtain ⟨Clog, hClog, hlogbound⟩ :=
    distinctFour_three_add_log_sq_le (ε := ε / 2) (by linarith)
  obtain ⟨Cb, hCb, hBbound⟩ := hIIb (ε / 2) (by linarith)
  obtain ⟨Cc, hCc, hCbound⟩ := hIIc (ε / 2) (by linarith)
  refine ⟨46080 * CJ + 3 * (100000 * Clog + 2 * Cb + Cc) + 1,
    by positivity, ?_⟩
  intro q h _ hq1 hqsf hh
  have hq0 : q ≠ 0 := by omega
  have hPnn : (0 : ℝ) ≤ P q := P_nonneg q
  have hP176nn : (0 : ℝ) ≤ (P q) ^ 176 := pow_nonneg hPnn 176
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hrpownn : (0 : ℝ) ≤ (h : ℝ) ^ (1 + ε) :=
    Real.rpow_nonneg hhpos.le _
  set X : ℝ := (h : ℝ) ^ (1 + ε) * (P q) ^ 176 with hXdef
  have hXnn : 0 ≤ X := mul_nonneg hrpownn hP176nn
  have hCase : 46080 * (distinctFour_J h : ℝ) ^ 4 * h * (P q) ^ 176
      ≤ 46080 * CJ * X := by
    calc 46080 * (distinctFour_J h : ℝ) ^ 4 * h * (P q) ^ 176
        ≤ 46080 * (CJ * (h : ℝ) ^ (ε / 2)) * h * (P q) ^ 176 := by
          gcongr
          exact hJbound h hh
      _ = 46080 * CJ * ((h : ℝ) * (h : ℝ) ^ (ε / 2)) * (P q) ^ 176 := by ring
      _ ≤ 46080 * CJ * (h : ℝ) ^ (1 + ε) * (P q) ^ 176 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (distinctFour_h_mul_rpow_half_le hh hε)
              (by positivity : (0 : ℝ) ≤ 46080 * CJ)) hP176nn
      _ = 46080 * CJ * X := by rw [hXdef]; ring
  have hA : 100000 * (3 + Real.log h) ^ 2 * h * (P q) ^ 42
      ≤ 100000 * Clog * X := by
    calc 100000 * (3 + Real.log h) ^ 2 * h * (P q) ^ 42
        ≤ 100000 * (Clog * (h : ℝ) ^ (ε / 2)) * h * (P q) ^ 176 :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_left (hlogbound h hh) (by norm_num))
              le_rfl hhpos.le
              (mul_nonneg (by norm_num)
                (mul_nonneg hClog.le (Real.rpow_nonneg hhpos.le _))))
            (distinctFour_P_pow_le hq0 (by norm_num))
            (pow_nonneg hPnn 42)
            (mul_nonneg
              (mul_nonneg (by norm_num)
                (mul_nonneg hClog.le (Real.rpow_nonneg hhpos.le _)))
              hhpos.le)
      _ = 100000 * Clog * ((h : ℝ) * (h : ℝ) ^ (ε / 2)) * (P q) ^ 176 := by ring
      _ ≤ 100000 * Clog * (h : ℝ) ^ (1 + ε) * (P q) ^ 176 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (distinctFour_h_mul_rpow_half_le hh hε)
              (by positivity : (0 : ℝ) ≤ 100000 * Clog)) hP176nn
      _ = 100000 * Clog * X := by rw [hXdef]; ring
  have hB : Cb * (h : ℝ) ^ (1 + ε / 2) * (P q) ^ 3 ≤ Cb * X := by
    calc Cb * (h : ℝ) ^ (1 + ε / 2) * (P q) ^ 3
        ≤ Cb * (h : ℝ) ^ (1 + ε) * (P q) ^ 176 :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              (distinctFour_rpow_half_le hh hε) hCb.le)
            (distinctFour_P_pow_le hq0 (by norm_num))
            (pow_nonneg hPnn 3)
            (mul_nonneg hCb.le hrpownn)
      _ = Cb * X := by rw [hXdef]; ring
  have hC : Cc * (h : ℝ) ^ (1 + ε / 2) * (P q) ^ 4 ≤ Cc * X := by
    calc Cc * (h : ℝ) ^ (1 + ε / 2) * (P q) ^ 4
        ≤ Cc * (h : ℝ) ^ (1 + ε) * (P q) ^ 176 :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              (distinctFour_rpow_half_le hh hε) hCc.le)
            (distinctFour_P_pow_le hq0 (by norm_num))
            (pow_nonneg hPnn 4)
            (mul_nonneg hCc.le hrpownn)
      _ = Cc * X := by rw [hXdef]; ring
  have hT := distinctFour_T_D_le_of_caseII_bounds hqsf hh
    (hIIa q h hq1 hqsf hh) (hBbound q h hq1 hqsf hh)
    (hCbound q h hq1 hqsf hh)
  refine le_trans hT ?_
  have : (46080 * CJ + 3 * (100000 * Clog + 2 * Cb + Cc) + 1)
        * (h : ℝ) ^ (1 + ε) * (P q) ^ 176
      = (46080 * CJ + 3 * (100000 * Clog + 2 * Cb + Cc) + 1) * X := by
    rw [hXdef]; ring
  rw [this]
  linarith [hCase, hA, hB, hC, hXnn]


/-! ## Case IIb -/

private theorem distinctFour_three_pow_omega_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ, 1 ≤ w → (3 : ℝ) ^ (omega w) ≤ C * (w : ℝ) ^ ε := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((3 : ℝ) ^ (1 / ε))
  refine ⟨(3 : ℝ) ^ (M + 1), by positivity, ?_⟩
  intro w hw
  set S := w.primeFactors with hS
  set small := S.filter (fun p => p ≤ M) with hsmall_def
  set large := S.filter (fun p => ¬ p ≤ M) with hlarge_def
  have hcard : small.card + large.card = omega w :=
    Finset.card_filter_add_card_filter_not _
  have hsmall_card : small.card ≤ M + 1 := by
    calc small.card ≤ (Finset.range (M + 1)).card := by
          apply Finset.card_le_card
          intro p hp
          rw [hsmall_def, Finset.mem_filter] at hp
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2)
      _ = M + 1 := Finset.card_range _
  have hsmall : (3 : ℝ) ^ small.card ≤ (3 : ℝ) ^ (M + 1) :=
    pow_le_pow_right₀ (by norm_num) hsmall_card
  have hlarge_factor : ∀ p ∈ large, (3 : ℝ) ≤ (p : ℝ) ^ ε := by
    intro p hp
    rw [hlarge_def, Finset.mem_filter] at hp
    have hpM : M < p := Nat.lt_of_not_le hp.2
    have hB_nonneg : (0 : ℝ) ≤ (3 : ℝ) ^ (1 / ε) :=
      Real.rpow_nonneg (by norm_num) _
    have hBp : (3 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
      le_trans hM (by exact_mod_cast hpM.le)
    have h := Real.rpow_le_rpow hB_nonneg hBp hε.le
    have hBeq : ((3 : ℝ) ^ (1 / ε)) ^ ε = 3 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), one_div,
        inv_mul_cancel₀ hε.ne', Real.rpow_one]
    rwa [hBeq] at h
  have hlarge_prod : (3 : ℝ) ^ large.card ≤ (∏ p ∈ large, (p : ℝ)) ^ ε := by
    calc (3 : ℝ) ^ large.card = ∏ _p ∈ large, (3 : ℝ) :=
          (Finset.prod_const 3).symm
      _ ≤ ∏ p ∈ large, (p : ℝ) ^ ε :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num) hlarge_factor
      _ = (∏ p ∈ large, (p : ℝ)) ^ ε :=
          Real.finsetProd_rpow large (fun p => (p : ℝ))
            (fun _ _ => by positivity) ε
  have hprod_le : (∏ p ∈ large, p) ≤ w := by
    apply Nat.le_of_dvd (by omega)
    exact dvd_trans
      (Finset.prod_dvd_prod_of_subset large S (fun p => p)
        (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd w)
  have hlarge : (3 : ℝ) ^ large.card ≤ (w : ℝ) ^ ε := by
    refine le_trans hlarge_prod (Real.rpow_le_rpow (by positivity) ?_ hε.le)
    rw [← Nat.cast_prod]
    exact_mod_cast hprod_le
  calc (3 : ℝ) ^ (omega w)
      = (3 : ℝ) ^ small.card * (3 : ℝ) ^ large.card := by
        rw [← hcard, pow_add]
    _ ≤ (3 : ℝ) ^ (M + 1) * (w : ℝ) ^ ε :=
        mul_le_mul hsmall hlarge (by positivity) (by positivity)


private theorem distinctFour_den_add_dvd_mul {q : ℕ} [NeZero q]
    (hqsf : Squarefree q) (x y : ZMod q) :
    den q (x + y) ∣ den q x * den q y := by
  apply distinctFour_squarefree_dvd_of_prime_dvd (den_squarefree hqsf (x + y))
  intro p hp hpdvd
  by_contra hnot
  have hpx : ¬ p ∣ den q x :=
    fun h => hnot (dvd_mul_of_dvd_left h _)
  have hpy : ¬ p ∣ den q y :=
    fun h => hnot (dvd_mul_of_dvd_right h _)
  have hpq : p ∈ q.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans (den_dvd q (x + y)), NeZero.ne q⟩
  have hxval : p ∣ x.val := by
    by_contra h
    exact hpx ((prime_dvd_den_iff hqsf hpq x).mpr h)
  have hyval : p ∣ y.val := by
    by_contra h
    exact hpy ((prime_dvd_den_iff hqsf hpq y).mpr h)
  have hsumval : p ∣ (x + y).val :=
    (prime_dvd_val_add (Nat.dvd_of_mem_primeFactors hpq) x y).mpr
      (Nat.dvd_add hxval hyval)
  exact (prime_dvd_den_iff hqsf hpq (x + y)).mp hpdvd hsumval

/-- Circle value via the reduced numerator `a₀`. -/
private theorem distinctFour_circle_eq_a0 {q : ℕ} [NeZero q] (x : ZMod q) :
    zmodToCircle q x
      = (((distinctFour_a0 q x : ℝ) / den q x : ℝ) : AddCircle (1 : ℝ)) := by
  rw [distinctFour_circle_eq_rep x]
  rcases distinctFour_rep_cases q x with h | h
  · rw [h]
    push_cast
    ring_nf
  · rw [h]
    have hd : (den q x : ℝ) ≠ 0 := by
      exact_mod_cast (den_pos (NeZero.ne q) x).ne'
    push_cast
    have hsub : ((distinctFour_a0 q x : ℝ) - den q x) / den q x
        = distinctFour_a0 q x / den q x + (-1 : ℤ) := by
      push_cast
      field_simp
      ring
    rw [hsub, distinctFour_coe_add_int]

/-- Reduced numerator as a rational: `a₀ / den x = x.val / q`. -/
private theorem distinctFour_a0_rat {q : ℕ} [NeZero q] (x : ZMod q) :
    (distinctFour_a0 q x : ℚ) / den q x = (x.val : ℚ) / q := by
  set m := q / den q x with hm
  have hmpos : (m : ℚ) ≠ 0 := by exact_mod_cast (distinctFour_m_pos x).ne'
  rw [distinctFour_val_eq x, ← hm]
  have hq' : (q : ℚ) = m * den q x := by
    have h : q = m * den q x := distinctFour_q_eq x
    exact_mod_cast h
  rw [hq']
  push_cast
  field_simp

/-- Peel over the reduced fractions of denominator `g' ≥ h` inside `ZMod q`. -/
private theorem distinctFour_peel_Fset {q h g' : ℕ} [NeZero q]
    (hh : 2 ≤ h) (hg' : h ≤ g') (y₂ y₃ : ZMod q) :
    ∑ a' ∈ Fset q g',
        F_weight h (zmodToCircle q a' + zmodToCircle q y₂) *
          F_weight h (-zmodToCircle q a' + zmodToCircle q y₃)
      ≤ 8 * (g' : ℝ) * (3 + Real.log h) *
          F_weight h (zmodToCircle q (y₂ + y₃)) := by
  haveI : NeZero g' := ⟨by omega⟩
  have hterm : ∀ a' ∈ Fset q g',
      F_weight h (zmodToCircle q a' + zmodToCircle q y₂) *
          F_weight h (-zmodToCircle q a' + zmodToCircle q y₃)
        = F_weight h (zmodToCircle g' (distinctFour_a0 q a' : ZMod g')
              + zmodToCircle q y₂) *
            F_weight h (-zmodToCircle g' (distinctFour_a0 q a' : ZMod g')
              + zmodToCircle q y₃) := by
    intro a' ha'
    have hden : den q a' = g' := by
      unfold Fset at ha'
      exact (Finset.mem_filter.mp ha').2
    have hcircle : zmodToCircle g' (distinctFour_a0 q a' : ZMod g')
        = zmodToCircle q a' := by
      rw [distinctFour_circle_eq_a0 a', hden]
      unfold zmodToCircle
      congr 2
      have hlt : distinctFour_a0 q a' < g' := hden ▸ distinctFour_a0_lt a'
      rw [ZMod.val_natCast_of_lt hlt]
    rw [hcircle]
  have hinj : Set.InjOn (fun a' : ZMod q => (distinctFour_a0 q a' : ZMod g'))
      ↑(Fset q g') := by
    intro a' ha' b' hb' hab
    have hdena : den q a' = g' := (Finset.mem_filter.mp ha').2
    have hdenb : den q b' = g' := (Finset.mem_filter.mp hb').2
    have ha0 : distinctFour_a0 q a' = distinctFour_a0 q b' := by
      have h1 := congrArg ZMod.val hab
      simp only at h1
      rwa [ZMod.val_natCast_of_lt (hdena ▸ distinctFour_a0_lt a'),
        ZMod.val_natCast_of_lt (hdenb ▸ distinctFour_a0_lt b')] at h1
    apply ZMod.val_injective q
    rw [distinctFour_val_eq a', distinctFour_val_eq b', hdena, hdenb, ha0]
  calc ∑ a' ∈ Fset q g',
        F_weight h (zmodToCircle q a' + zmodToCircle q y₂) *
          F_weight h (-zmodToCircle q a' + zmodToCircle q y₃)
      ≤ ∑ α : ZMod g',
          F_weight h (zmodToCircle g' α + zmodToCircle q y₂) *
            F_weight h (-zmodToCircle g' α + zmodToCircle q y₃) := by
        apply Finset.sum_le_sum_of_injOn
          (fun a' : ZMod q => (distinctFour_a0 q a' : ZMod g')) hinj
        · intro α _
          exact Finset.mem_univ α
        · intro a' ha'
          rw [hterm a' ha']
        · intro α _ _
          exact mul_nonneg (F_nonneg h _) (F_nonneg h _)
    _ ≤ 8 * (g' : ℝ) * (3 + Real.log h) *
          F_weight h (zmodToCircle q y₂ + zmodToCircle q y₃) :=
        lem_peel hh hg' (zmodToCircle q y₂) (zmodToCircle q y₃)
    _ = 8 * (g' : ℝ) * (3 + Real.log h) *
          F_weight h (zmodToCircle q (y₂ + y₃)) := by
        rw [distinctFour_zmodToCircle_add]


/-- Pairs `(x₀, x₁)` with small denominators `> 1` and `x₀ + x₁ ≠ 0`. -/
private def distinctFour_pairSet (q h : ℕ) [NeZero q] :
    Finset (ZMod q × ZMod q) :=
  Finset.univ.filter (fun p =>
    1 < den q p.1 ∧ den q p.1 < 4 * h ^ 3 ∧
    1 < den q p.2 ∧ den q p.2 < 4 * h ^ 3 ∧ p.1 + p.2 ≠ 0)

/-- Weight of the triple `(x₀, x₁, -(x₀ + x₁))` in `U3_flat`. -/
private noncomputable def distinctFour_pairWeight (q h : ℕ) [NeZero q]
    (p : ZMod q × ZMod q) : ℝ :=
  (1 / ((Nat.totient (den q p.1) : ℝ) * (Nat.totient (den q p.2) : ℝ) *
      (Nat.totient (den q (-(p.1 + p.2))) : ℝ))) *
    F_weight h (zmodToCircle q p.1) * F_weight h (zmodToCircle q p.2) *
    F_weight h (zmodToCircle q (-(p.1 + p.2)))

private theorem distinctFour_pairWeight_nonneg {q h : ℕ} [NeZero q]
    (p : ZMod q × ZMod q) : 0 ≤ distinctFour_pairWeight q h p := by
  unfold distinctFour_pairWeight
  apply mul_nonneg
  · apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · exact F_nonneg h _
    · exact F_nonneg h _
  · exact F_nonneg h _

/-- The pair sum injects into `U3_flat h (16 h ^ 6)`. -/
private theorem distinctFour_pairSum_le_U3flat {q h : ℕ} [NeZero q]
    (hqsf : Squarefree q) (hh : 2 ≤ h) :
    ∑ p ∈ distinctFour_pairSet q h, distinctFour_pairWeight q h p
      ≤ U3_flat h (16 * (h : ℝ) ^ 6) := by
  classical
  set sfDivs := (Finset.Icc 2 (Nat.floor (16 * (h : ℝ) ^ 6))).filter Squarefree
    with hsfDivs
  set qvecOf : (ZMod q × ZMod q) → (Fin 3 → ℕ) :=
    fun p => ![den q p.1, den q p.2, den q (-(p.1 + p.2))] with hqvecOf
  set avecOf : (ZMod q × ZMod q) → (Fin 3 → ℕ) :=
    fun p => ![distinctFour_a0 q p.1, distinctFour_a0 q p.2,
      distinctFour_a0 q (-(p.1 + p.2))] with havecOf
  have hfloor : Nat.floor (16 * (h : ℝ) ^ 6) = 16 * h ^ 6 := by
    have heq : (16 * (h : ℝ) ^ 6) = ((16 * h ^ 6 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [heq, Nat.floor_natCast]
  have h43 : 4 * h ^ 3 ≤ 16 * h ^ 6 := by
    have h1 : (1 : ℕ) ≤ h ^ 3 := Nat.one_le_pow 3 h (by omega)
    calc 4 * h ^ 3 = 4 * h ^ 3 * 1 := by ring
      _ ≤ 4 * h ^ 3 * h ^ 3 := Nat.mul_le_mul_left _ h1
      _ ≤ 16 * h ^ 6 := by
          have h2 : 4 * h ^ 3 * h ^ 3 = 4 * h ^ 6 := by ring
          rw [h2]
          exact Nat.mul_le_mul_right _ (by norm_num)
  -- membership of the image triple in the `U3_flat` index set
  have hmem : ∀ p ∈ distinctFour_pairSet q h,
      (⟨qvecOf p, avecOf p⟩ :
          Σ qvec : Fin 3 → ℕ, Fin 3 → ℕ) ∈
        (Fintype.piFinset (fun _ : Fin 3 => sfDivs)).sigma
          (fun qvec => (Fintype.piFinset (fun i : Fin 3 =>
            (Finset.Icc 1 (qvec i)).filter
              (fun a => Nat.Coprime a (qvec i)))).filter
            (fun a => (∑ i : Fin 3, (a i : ℚ) / (qvec i : ℚ)).den = 1)) := by
    intro p hp
    rw [distinctFour_pairSet, Finset.mem_filter] at hp
    obtain ⟨-, hd1gt, hd1lt, hd2gt, hd2lt, ht⟩ := hp
    have hwle : den q (-(p.1 + p.2)) ≤ 16 * h ^ 6 := by
      have hdvd : den q (p.1 + p.2) ∣ den q p.1 * den q p.2 :=
        distinctFour_den_add_dvd_mul hqsf p.1 p.2
      have hle : den q (p.1 + p.2) ≤ den q p.1 * den q p.2 :=
        Nat.le_of_dvd (Nat.mul_pos (den_pos (NeZero.ne q) _)
          (den_pos (NeZero.ne q) _)) hdvd
      have hprod : den q p.1 * den q p.2 ≤ 16 * h ^ 6 := by
        calc den q p.1 * den q p.2 ≤ (4 * h ^ 3) * (4 * h ^ 3) :=
              Nat.mul_le_mul hd1lt.le hd2lt.le
          _ = 16 * h ^ 6 := by ring
      rw [distinctFour_den_neg hqsf]
      exact le_trans hle hprod
    have hmem_sf : ∀ d : ℕ, 1 < d → d ≤ 16 * h ^ 6 → Squarefree d →
        d ∈ sfDivs := by
      intro d hdgt hdle hdsf
      rw [hsfDivs, Finset.mem_filter, hfloor]
      exact ⟨Finset.mem_Icc.mpr ⟨hdgt, hdle⟩, hdsf⟩
    have hwgt : 1 < den q (-(p.1 + p.2)) := by
      have hne : den q (-(p.1 + p.2)) ≠ 1 := by
        intro hden1
        exact neg_ne_zero.mpr ht ((den_eq_one_iff_eq_zero _).mp hden1)
      have hpos := den_pos (NeZero.ne q) (-(p.1 + p.2))
      omega
    have hqvecmem : qvecOf p ∈ Fintype.piFinset (fun _ : Fin 3 => sfDivs) := by
      rw [Fintype.mem_piFinset]
      intro i
      fin_cases i
      · exact hmem_sf _ hd1gt (le_trans hd1lt.le h43) (den_squarefree hqsf _)
      · exact hmem_sf _ hd2gt (le_trans hd2lt.le h43) (den_squarefree hqsf _)
      · exact hmem_sf _ hwgt hwle (den_squarefree hqsf _)
    have hx1ne : p.1 ≠ 0 := by
      intro hx
      rw [hx] at hd1gt
      have : den q (0 : ZMod q) = 1 := (den_eq_one_iff_eq_zero 0).mpr rfl
      omega
    have hx2ne : p.2 ≠ 0 := by
      intro hx
      rw [hx] at hd2gt
      have : den q (0 : ZMod q) = 1 := (den_eq_one_iff_eq_zero 0).mpr rfl
      omega
    have havecmem : avecOf p ∈ (Fintype.piFinset (fun i : Fin 3 =>
          (Finset.Icc 1 (qvecOf p i)).filter
            (fun a => Nat.Coprime a (qvecOf p i)))).filter
          (fun a => (∑ i : Fin 3, (a i : ℚ) / (qvecOf p i : ℚ)).den = 1) := by
      rw [Finset.mem_filter]
      constructor
      · rw [Fintype.mem_piFinset]
        intro i
        fin_cases i
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨distinctFour_a0_pos hx1ne,
              (distinctFour_a0_lt p.1).le⟩, distinctFour_coprime_a0 p.1⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨distinctFour_a0_pos hx2ne,
              (distinctFour_a0_lt p.2).le⟩, distinctFour_coprime_a0 p.2⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨distinctFour_a0_pos (neg_ne_zero.mpr ht),
              (distinctFour_a0_lt (-(p.1 + p.2))).le⟩,
              distinctFour_coprime_a0 (-(p.1 + p.2))⟩
      · have hsumrat : (∑ i : Fin 3, (avecOf p i : ℚ) / (qvecOf p i : ℚ))
            = ((p.1.val + p.2.val + (-(p.1 + p.2)).val : ℕ) : ℚ) / q := by
          rw [Fin.sum_univ_three]
          simp only [havecOf, hqvecOf, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
          rw [distinctFour_a0_rat, distinctFour_a0_rat, distinctFour_a0_rat]
          push_cast
          ring
        have hdvd : q ∣ p.1.val + p.2.val + (-(p.1 + p.2)).val := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]
          abel
        obtain ⟨k, hk⟩ := hdvd
        rw [hsumrat, hk]
        have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
        have heq : (((q * k : ℕ)) : ℚ) / q = (k : ℤ) := by
          push_cast
          field_simp
        rw [heq]
        exact Rat.den_intCast k
    exact Finset.mem_sigma.mpr ⟨hqvecmem, havecmem⟩
  -- term equality
  have hterm : ∀ p : ZMod q × ZMod q,
      distinctFour_pairWeight q h p
        = lambda_vec (qvecOf p) *
            ∏ i : Fin 3, F_weight h
              (((avecOf p i : ℝ) / (qvecOf p i : ℝ) : ℝ) :
                AddCircle (1 : ℝ)) := by
    intro p
    unfold distinctFour_pairWeight lambda_vec
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [havecOf, hqvecOf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    rw [← distinctFour_circle_eq_a0 p.1, ← distinctFour_circle_eq_a0 p.2,
      ← distinctFour_circle_eq_a0 (-(p.1 + p.2))]
    ring
  -- injectivity
  have hinj : Set.InjOn
      (fun p : ZMod q × ZMod q =>
        (⟨qvecOf p, avecOf p⟩ : Σ qvec : Fin 3 → ℕ, Fin 3 → ℕ))
      ↑(distinctFour_pairSet q h) := by
    intro p _ p' _ heq
    have hqvec : qvecOf p = qvecOf p' := congrArg Sigma.fst heq
    have havec : avecOf p = avecOf p' :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hd0 : den q p.1 = den q p'.1 := by
      have h0 := congrFun hqvec 0
      simpa [hqvecOf] using h0
    have hd1 : den q p.2 = den q p'.2 := by
      have h1 := congrFun hqvec 1
      simpa [hqvecOf] using h1
    have ha0 : distinctFour_a0 q p.1 = distinctFour_a0 q p'.1 := by
      have h0 := congrFun havec 0
      simpa [havecOf] using h0
    have ha1 : distinctFour_a0 q p.2 = distinctFour_a0 q p'.2 := by
      have h1 := congrFun havec 1
      simpa [havecOf] using h1
    have hp1 : p.1 = p'.1 := by
      apply ZMod.val_injective q
      rw [distinctFour_val_eq p.1, distinctFour_val_eq p'.1, hd0, ha0]
    have hp2 : p.2 = p'.2 := by
      apply ZMod.val_injective q
      rw [distinctFour_val_eq p.2, distinctFour_val_eq p'.2, hd1, ha1]
    exact Prod.ext hp1 hp2
  have hU3 : U3_flat h (16 * (h : ℝ) ^ 6)
      = ∑ z ∈ (Fintype.piFinset (fun _ : Fin 3 => sfDivs)).sigma
            (fun qvec => (Fintype.piFinset (fun i : Fin 3 =>
              (Finset.Icc 1 (qvec i)).filter
                (fun a => Nat.Coprime a (qvec i)))).filter
              (fun a => (∑ i : Fin 3, (a i : ℚ) / (qvec i : ℚ)).den = 1)),
          lambda_vec z.1 *
            ∏ i : Fin 3, F_weight h
              (((z.2 i : ℝ) / (z.1 i : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    have step1 : U3_flat h (16 * (h : ℝ) ^ 6)
        = ∑ qvec ∈ Fintype.piFinset (fun _ : Fin 3 => sfDivs),
            ∑ avec ∈ (Fintype.piFinset (fun i : Fin 3 =>
                (Finset.Icc 1 (qvec i)).filter
                  (fun a => Nat.Coprime a (qvec i)))).filter
                (fun a => (∑ i : Fin 3, (a i : ℚ) / (qvec i : ℚ)).den = 1),
              lambda_vec qvec *
                ∏ i : Fin 3, F_weight h
                  (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
      unfold U3_flat
      dsimp only
      apply Finset.sum_congr rfl
      intro qvec _
      rw [Finset.mul_sum]
    rw [step1]
    exact Finset.sum_sigma' _ _
      (fun (qvec : Fin 3 → ℕ) (avec : Fin 3 → ℕ) => lambda_vec qvec *
        ∏ i : Fin 3, F_weight h
          (((avec i : ℝ) / (qvec i : ℝ) : ℝ) : AddCircle (1 : ℝ)))
  rw [hU3]
  apply Finset.sum_le_sum_of_injOn
    (fun p : ZMod q × ZMod q =>
      (⟨qvecOf p, avecOf p⟩ : Σ qvec : Fin 3 → ℕ, Fin 3 → ℕ)) hinj
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact hmem p hp
  · intro p _
    rw [hterm p]
  · intro z _ _
    apply mul_nonneg (distinctFour_lambda_nonneg z.1)
    apply Finset.prod_nonneg
    intro i _
    exact F_nonneg h _


/-- Enlarged index set for case IIb: `(g', α', (x₀, x₁), y₂)`. -/
private def distinctFour_iibSet (q h : ℕ) [NeZero q] :
    Finset (Σ g' : ℕ, ZMod q × (ZMod q × ZMod q) × ZMod q) :=
  (q.divisors.filter (fun g' => h ≤ g')).sigma
    (fun g' => Fset q g' ×ˢ distinctFour_pairSet q h ×ˢ Finset.univ)

/-- Weight of an enlarged index `(g', α', (x₀, x₁), y₂)`, with
`y₃ = -(x₀ + x₁) - y₂`. -/
private noncomputable def distinctFour_iibWeight (q h : ℕ) [NeZero q]
    (z : Σ g' : ℕ, ZMod q × (ZMod q × ZMod q) × ZMod q) : ℝ :=
  (1 / (Nat.totient z.1 : ℝ) ^ 2) *
    ((1 / ((Nat.totient (den q z.2.2.1.1) : ℝ) *
        (Nat.totient (den q z.2.2.1.2) : ℝ))) *
      F_weight h (zmodToCircle q z.2.2.1.1) *
      F_weight h (zmodToCircle q z.2.2.1.2)) *
    (1 / ((Nat.totient (den q z.2.2.2) : ℝ) *
        (Nat.totient (den q (-(z.2.2.1.1 + z.2.2.1.2) - z.2.2.2)) : ℝ))) *
    (F_weight h (zmodToCircle q z.2.1 + zmodToCircle q z.2.2.2) *
      F_weight h (-zmodToCircle q z.2.1 +
        zmodToCircle q (-(z.2.2.1.1 + z.2.2.1.2) - z.2.2.2)))

private theorem distinctFour_iibWeight_nonneg {q h : ℕ} [NeZero q]
    (z : Σ g' : ℕ, ZMod q × (ZMod q × ZMod q) × ZMod q) :
    0 ≤ distinctFour_iibWeight q h z := by
  unfold distinctFour_iibWeight
  apply mul_nonneg
  · apply mul_nonneg
    · apply mul_nonneg (by positivity)
      apply mul_nonneg
      · apply mul_nonneg (by positivity) (F_nonneg h _)
      · exact F_nonneg h _
    · positivity
  · exact mul_nonneg (F_nonneg h _) (F_nonneg h _)

/-- Peel over `α'` and sum `(y₂, y₃)` via `rho`. -/
private theorem distinctFour_iibSum_le {q h : ℕ} [NeZero q] (hh : 2 ≤ h) :
    ∑ z ∈ distinctFour_iibSet q h, distinctFour_iibWeight q h z
      ≤ 8 * (3 + Real.log h) *
          (∑ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
            (g' : ℝ) / (Nat.totient g' : ℝ) ^ 2) *
          ∑ p ∈ distinctFour_pairSet q h,
            ((1 / ((Nat.totient (den q p.1) : ℝ) *
                (Nat.totient (den q p.2) : ℝ))) *
              F_weight h (zmodToCircle q p.1) *
              F_weight h (zmodToCircle q p.2)) *
              F_weight h (zmodToCircle q (p.1 + p.2)) *
              rho q (-(p.1 + p.2)) := by
  classical
  have hsum_eq : ∑ z ∈ distinctFour_iibSet q h, distinctFour_iibWeight q h z
      = ∑ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
          ∑ p ∈ distinctFour_pairSet q h, ∑ y₂ : ZMod q,
            ∑ a' ∈ Fset q g', distinctFour_iibWeight q h ⟨g', a', p, y₂⟩ := by
    unfold distinctFour_iibSet
    calc ∑ z ∈ (q.divisors.filter (fun g' => h ≤ g')).sigma
            (fun g' => Fset q g' ×ˢ distinctFour_pairSet q h ×ˢ Finset.univ),
            distinctFour_iibWeight q h z
        = ∑ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
            ∑ r ∈ Fset q g' ×ˢ distinctFour_pairSet q h ×ˢ Finset.univ,
              distinctFour_iibWeight q h ⟨g', r⟩ :=
          (Finset.sum_sigma' _ _
            (fun g' r => distinctFour_iibWeight q h ⟨g', r⟩)).symm
      _ = ∑ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
            ∑ a' ∈ Fset q g', ∑ p ∈ distinctFour_pairSet q h,
              ∑ y₂ : ZMod q, distinctFour_iibWeight q h ⟨g', a', p, y₂⟩ := by
          apply Finset.sum_congr rfl
          intro g' _
          calc ∑ r ∈ Fset q g' ×ˢ distinctFour_pairSet q h ×ˢ Finset.univ,
                distinctFour_iibWeight q h ⟨g', r⟩
              = ∑ a' ∈ Fset q g',
                  ∑ s ∈ distinctFour_pairSet q h ×ˢ Finset.univ,
                    distinctFour_iibWeight q h ⟨g', a', s⟩ :=
                Finset.sum_product' _ _
                  (fun a' s => distinctFour_iibWeight q h ⟨g', a', s⟩)
            _ = ∑ a' ∈ Fset q g', ∑ p ∈ distinctFour_pairSet q h,
                  ∑ y₂ : ZMod q, distinctFour_iibWeight q h ⟨g', a', p, y₂⟩ := by
                apply Finset.sum_congr rfl
                intro a' _
                exact Finset.sum_product' _ _
                  (fun p y₂ => distinctFour_iibWeight q h ⟨g', a', p, y₂⟩)
      _ = ∑ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
            ∑ p ∈ distinctFour_pairSet q h, ∑ y₂ : ZMod q,
              ∑ a' ∈ Fset q g', distinctFour_iibWeight q h ⟨g', a', p, y₂⟩ := by
          apply Finset.sum_congr rfl
          intro g' _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_comm]
  have hinner : ∀ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
      ∀ p ∈ distinctFour_pairSet q h,
      (∑ y₂ : ZMod q, ∑ a' ∈ Fset q g',
          distinctFour_iibWeight q h ⟨g', a', p, y₂⟩)
        ≤ 8 * (3 + Real.log h) * ((g' : ℝ) / (Nat.totient g' : ℝ) ^ 2 *
            (((1 / ((Nat.totient (den q p.1) : ℝ) *
                (Nat.totient (den q p.2) : ℝ))) *
              F_weight h (zmodToCircle q p.1) *
              F_weight h (zmodToCircle q p.2)) *
              F_weight h (zmodToCircle q (p.1 + p.2)) *
              rho q (-(p.1 + p.2)))) := by
    intro g' hg' p _
    have hg'h : h ≤ g' := (Finset.mem_filter.mp hg').2
    have hBnonneg : 0 ≤ (1 / ((Nat.totient (den q p.1) : ℝ) *
          (Nat.totient (den q p.2) : ℝ))) *
        F_weight h (zmodToCircle q p.1) *
        F_weight h (zmodToCircle q p.2) :=
      mul_nonneg (mul_nonneg (by positivity) (F_nonneg h _)) (F_nonneg h _)
    have hpeel_y : ∀ y₂ : ZMod q,
        (∑ a' ∈ Fset q g', distinctFour_iibWeight q h ⟨g', a', p, y₂⟩)
          ≤ ((1 / (Nat.totient g' : ℝ) ^ 2) *
              ((1 / ((Nat.totient (den q p.1) : ℝ) *
                  (Nat.totient (den q p.2) : ℝ))) *
                F_weight h (zmodToCircle q p.1) *
                F_weight h (zmodToCircle q p.2)) *
              (1 / ((Nat.totient (den q y₂) : ℝ) *
                  (Nat.totient (den q (-(p.1 + p.2) - y₂)) : ℝ)))) *
              (8 * (g' : ℝ) * (3 + Real.log h) *
                F_weight h (zmodToCircle q (p.1 + p.2))) := by
      intro y₂
      have hKnonneg : 0 ≤ (1 / (Nat.totient g' : ℝ) ^ 2) *
            ((1 / ((Nat.totient (den q p.1) : ℝ) *
                (Nat.totient (den q p.2) : ℝ))) *
              F_weight h (zmodToCircle q p.1) *
              F_weight h (zmodToCircle q p.2)) *
            (1 / ((Nat.totient (den q y₂) : ℝ) *
                (Nat.totient (den q (-(p.1 + p.2) - y₂)) : ℝ))) :=
        mul_nonneg (mul_nonneg (by positivity) hBnonneg) (by positivity)
      calc (∑ a' ∈ Fset q g', distinctFour_iibWeight q h ⟨g', a', p, y₂⟩)
          = ((1 / (Nat.totient g' : ℝ) ^ 2) *
              ((1 / ((Nat.totient (den q p.1) : ℝ) *
                  (Nat.totient (den q p.2) : ℝ))) *
                F_weight h (zmodToCircle q p.1) *
                F_weight h (zmodToCircle q p.2)) *
              (1 / ((Nat.totient (den q y₂) : ℝ) *
                  (Nat.totient (den q (-(p.1 + p.2) - y₂)) : ℝ)))) *
              ∑ a' ∈ Fset q g',
                F_weight h (zmodToCircle q a' + zmodToCircle q y₂) *
                  F_weight h (-zmodToCircle q a' +
                    zmodToCircle q (-(p.1 + p.2) - y₂)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a' _
            unfold distinctFour_iibWeight
            ring
        _ ≤ ((1 / (Nat.totient g' : ℝ) ^ 2) *
              ((1 / ((Nat.totient (den q p.1) : ℝ) *
                  (Nat.totient (den q p.2) : ℝ))) *
                F_weight h (zmodToCircle q p.1) *
                F_weight h (zmodToCircle q p.2)) *
              (1 / ((Nat.totient (den q y₂) : ℝ) *
                  (Nat.totient (den q (-(p.1 + p.2) - y₂)) : ℝ)))) *
              (8 * (g' : ℝ) * (3 + Real.log h) *
                F_weight h (zmodToCircle q (y₂ + (-(p.1 + p.2) - y₂)))) :=
            mul_le_mul_of_nonneg_left
              (distinctFour_peel_Fset hh hg'h y₂ (-(p.1 + p.2) - y₂)) hKnonneg
        _ = ((1 / (Nat.totient g' : ℝ) ^ 2) *
              ((1 / ((Nat.totient (den q p.1) : ℝ) *
                  (Nat.totient (den q p.2) : ℝ))) *
                F_weight h (zmodToCircle q p.1) *
                F_weight h (zmodToCircle q p.2)) *
              (1 / ((Nat.totient (den q y₂) : ℝ) *
                  (Nat.totient (den q (-(p.1 + p.2) - y₂)) : ℝ)))) *
              (8 * (g' : ℝ) * (3 + Real.log h) *
                F_weight h (zmodToCircle q (p.1 + p.2))) := by
            rw [show y₂ + (-(p.1 + p.2) - y₂) = -(p.1 + p.2) by abel,
              distinctFour_zmodToCircle_neg, F_neg]
    calc (∑ y₂ : ZMod q, ∑ a' ∈ Fset q g',
            distinctFour_iibWeight q h ⟨g', a', p, y₂⟩)
        ≤ ∑ y₂ : ZMod q, ((1 / (Nat.totient g' : ℝ) ^ 2) *
              ((1 / ((Nat.totient (den q p.1) : ℝ) *
                  (Nat.totient (den q p.2) : ℝ))) *
                F_weight h (zmodToCircle q p.1) *
                F_weight h (zmodToCircle q p.2)) *
              (1 / ((Nat.totient (den q y₂) : ℝ) *
                  (Nat.totient (den q (-(p.1 + p.2) - y₂)) : ℝ)))) *
              (8 * (g' : ℝ) * (3 + Real.log h) *
                F_weight h (zmodToCircle q (p.1 + p.2))) :=
          Finset.sum_le_sum (fun y₂ _ => hpeel_y y₂)
      _ = (8 * (3 + Real.log h) * ((g' : ℝ) / (Nat.totient g' : ℝ) ^ 2 *
            (((1 / ((Nat.totient (den q p.1) : ℝ) *
                (Nat.totient (den q p.2) : ℝ))) *
              F_weight h (zmodToCircle q p.1) *
              F_weight h (zmodToCircle q p.2)) *
              F_weight h (zmodToCircle q (p.1 + p.2))))) *
            ∑ y₂ : ZMod q, 1 / ((Nat.totient (den q y₂) : ℝ) *
              (Nat.totient (den q (-(p.1 + p.2) - y₂)) : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y₂ _
          ring
      _ = 8 * (3 + Real.log h) * ((g' : ℝ) / (Nat.totient g' : ℝ) ^ 2 *
            (((1 / ((Nat.totient (den q p.1) : ℝ) *
                (Nat.totient (den q p.2) : ℝ))) *
              F_weight h (zmodToCircle q p.1) *
              F_weight h (zmodToCircle q p.2)) *
              F_weight h (zmodToCircle q (p.1 + p.2)) *
              rho q (-(p.1 + p.2)))) := by
          rw [← rho_eq_sum]
          ring
  calc ∑ z ∈ distinctFour_iibSet q h, distinctFour_iibWeight q h z
      = ∑ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
          ∑ p ∈ distinctFour_pairSet q h, ∑ y₂ : ZMod q,
            ∑ a' ∈ Fset q g', distinctFour_iibWeight q h ⟨g', a', p, y₂⟩ :=
        hsum_eq
    _ ≤ ∑ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
          ∑ p ∈ distinctFour_pairSet q h,
            8 * (3 + Real.log h) * ((g' : ℝ) / (Nat.totient g' : ℝ) ^ 2 *
              (((1 / ((Nat.totient (den q p.1) : ℝ) *
                  (Nat.totient (den q p.2) : ℝ))) *
                F_weight h (zmodToCircle q p.1) *
                F_weight h (zmodToCircle q p.2)) *
                F_weight h (zmodToCircle q (p.1 + p.2)) *
                rho q (-(p.1 + p.2)))) :=
        Finset.sum_le_sum (fun g' hg' =>
          Finset.sum_le_sum (fun p hp => hinner g' hg' p hp))
    _ = 8 * (3 + Real.log h) *
          ((∑ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
            (g' : ℝ) / (Nat.totient g' : ℝ) ^ 2) *
          ∑ p ∈ distinctFour_pairSet q h,
            ((1 / ((Nat.totient (den q p.1) : ℝ) *
                (Nat.totient (den q p.2) : ℝ))) *
              F_weight h (zmodToCircle q p.1) *
              F_weight h (zmodToCircle q p.2)) *
              F_weight h (zmodToCircle q (p.1 + p.2)) *
              rho q (-(p.1 + p.2))) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g' _
        rw [Finset.mul_sum]
    _ = 8 * (3 + Real.log h) *
          (∑ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
            (g' : ℝ) / (Nat.totient g' : ℝ) ^ 2) *
          ∑ p ∈ distinctFour_pairSet q h,
            ((1 / ((Nat.totient (den q p.1) : ℝ) *
                (Nat.totient (den q p.2) : ℝ))) *
              F_weight h (zmodToCircle q p.1) *
              F_weight h (zmodToCircle q p.2)) *
              F_weight h (zmodToCircle q (p.1 + p.2)) *
              rho q (-(p.1 + p.2)) := by ring


/-- Case IIb solutions inject into the enlarged index set. -/
private theorem distinctFour_solSum_caseIIb_le_iibSum {q h : ℕ} [NeZero q]
    (hqsf : Squarefree q) :
    distinctFour_solSum q h (distinctFour_caseIIb q h)
      ≤ ∑ z ∈ distinctFour_iibSet q h, distinctFour_iibWeight q h z := by
  classical
  have hex : ∀ x : Fin 4 → ZMod q, ∃ a' y₂ : ZMod q,
      x ∈ (distinctFour_solSet q).filter
          (fun x => distinctFour_caseIIb q h (distinctFour_denVec q x)) →
        den q a' = distinctFour_g'Of q (distinctFour_denVec q x) ∧
        x 2 = a' + y₂ ∧
        x 3 = -a' + (-(x 0 + x 1) - y₂) ∧
        den q y₂ = distinctFour_uOf q (distinctFour_denVec q x) 2 ∧
        den q (-(x 0 + x 1) - y₂)
          = distinctFour_uOf q (distinctFour_denVec q x) 3 ∧
        x 0 + x 1 ≠ 0 ∧
        den q (x 0) < 4 * h ^ 3 ∧ den q (x 1) < 4 * h ^ 3 ∧
        (Nat.totient (den q (x 0)) : ℝ)
          = (Nat.totient (distinctFour_gOf q (distinctFour_denVec q x)) : ℝ) *
            (Nat.totient (distinctFour_uOf q (distinctFour_denVec q x) 0) : ℝ) ∧
        (Nat.totient (den q (x 1)) : ℝ)
          = (Nat.totient (distinctFour_gOf q (distinctFour_denVec q x)) : ℝ) *
            (Nat.totient (distinctFour_uOf q (distinctFour_denVec q x) 1) : ℝ) := by
    intro x
    by_cases hx : x ∈ (distinctFour_solSet q).filter
        (fun x => distinctFour_caseIIb q h (distinctFour_denVec q x))
    · rw [Finset.mem_filter] at hx
      obtain ⟨hxSol, hcase⟩ := hx
      obtain ⟨hpart, hglt, hg'ge⟩ := hcase
      obtain ⟨α, α', y, hα0den, hα1, hα2, hα3, hα'2den, hα'3, hα'0, hα'1,
        hxeq, hysum, hyden, hpair01, hpair23⟩ :=
        distinctFour_decomp_pair hqsf hxSol hpart
      have hadm : Admissible (distinctFour_denVec q x) :=
        distinctFour_admissible_denVec_of_mem_solSet hqsf hxSol
      have hqvecpos : ∀ i, 0 < distinctFour_denVec q x i := fun i => by
        show 0 < den q (x i)
        have := (distinctFour_mem_solSet.mp hxSol).2.2 i
        omega
      have hfact : ∀ i, distinctFour_denVec q x i
          = distinctFour_pairG q (distinctFour_denVec q x) i *
            distinctFour_uOf q (distinctFour_denVec q x) i :=
        fun i => distinctFour_qvec_eq_pairG_mul_uOf (NeZero.ne q) hqsf
          (fun j => den_dvd q (x j)) hqvecpos hadm i
      have hden0 : den q (x 0)
          = distinctFour_gOf q (distinctFour_denVec q x) *
            distinctFour_uOf q (distinctFour_denVec q x) 0 := by
        have h0 := hfact 0
        simpa [distinctFour_denVec, distinctFour_pairG_zero] using h0
      have hden1 : den q (x 1)
          = distinctFour_gOf q (distinctFour_denVec q x) *
            distinctFour_uOf q (distinctFour_denVec q x) 1 := by
        have h1 := hfact 1
        simpa [distinctFour_denVec, distinctFour_pairG_one] using h1
      have htot0 : (Nat.totient (den q (x 0)) : ℝ)
          = (Nat.totient (distinctFour_gOf q (distinctFour_denVec q x)) : ℝ) *
            (Nat.totient (distinctFour_uOf q (distinctFour_denVec q x) 0) : ℝ) := by
        have hcop : Nat.Coprime (distinctFour_gOf q (distinctFour_denVec q x))
            (distinctFour_uOf q (distinctFour_denVec q x) 0) := by
          have h0 := distinctFour_coprime_pairG_uOf q (distinctFour_denVec q x) 0
          rwa [distinctFour_pairG_zero] at h0
        rw [hden0, Nat.totient_mul hcop]
        push_cast
        ring
      have htot1 : (Nat.totient (den q (x 1)) : ℝ)
          = (Nat.totient (distinctFour_gOf q (distinctFour_denVec q x)) : ℝ) *
            (Nat.totient (distinctFour_uOf q (distinctFour_denVec q x) 1) : ℝ) := by
        have hcop : Nat.Coprime (distinctFour_gOf q (distinctFour_denVec q x))
            (distinctFour_uOf q (distinctFour_denVec q x) 1) := by
          have h1 := distinctFour_coprime_pairG_uOf q (distinctFour_denVec q x) 1
          rwa [distinctFour_pairG_one] at h1
        rw [hden1, Nat.totient_mul hcop]
        push_cast
        ring
      have hu0lt := distinctFour_uOf_lt hqsf hqvecpos hpart 0
      have hu1lt := distinctFour_uOf_lt hqsf hqvecpos hpart 1
      have hd0lt : den q (x 0) < 4 * h ^ 3 := by
        rw [hden0]
        calc distinctFour_gOf q (distinctFour_denVec q x) *
              distinctFour_uOf q (distinctFour_denVec q x) 0
            < h * (4 * h ^ 2) :=
              mul_lt_mul'' hglt hu0lt (Nat.zero_le _) (Nat.zero_le _)
          _ = 4 * h ^ 3 := by ring
      have hd1lt : den q (x 1) < 4 * h ^ 3 := by
        rw [hden1]
        calc distinctFour_gOf q (distinctFour_denVec q x) *
              distinctFour_uOf q (distinctFour_denVec q x) 1
            < h * (4 * h ^ 2) :=
              mul_lt_mul'' hglt hu1lt (Nat.zero_le _) (Nat.zero_le _)
          _ = 4 * h ^ 3 := by ring
      have hx01 : x 0 + x 1 = y 0 + y 1 := by
        rw [hxeq 0, hxeq 1, hα'0, hα1, hα'1]
        abel
      have hsum4 : y 0 + y 1 + y 2 + y 3 = 0 := by
        have h4 := hysum
        rw [Fin.sum_univ_four] at h4
        exact h4
      have hy3 : y 3 = -(x 0 + x 1) - y 2 := by
        linear_combination hsum4 + hx01
      refine ⟨α' 2, y 2, fun _ => ⟨hα'2den, ?_, ?_, hyden 2, ?_, ?_,
        hd0lt, hd1lt, htot0, htot1⟩⟩
      · rw [hxeq 2, hα2]
        simp
      · rw [hxeq 3, hα3, hα'3, hy3]
        abel
      · rw [← hy3]
        exact hyden 3
      · rw [hx01]
        exact hpair01
    · exact ⟨0, 0, fun hmem => absurd hmem hx⟩
  choose a'Of y2Of hprops using hex
  unfold distinctFour_solSum
  apply Finset.sum_le_sum_of_injOn
    (fun x : Fin 4 → ZMod q =>
      (⟨distinctFour_g'Of q (distinctFour_denVec q x), a'Of x, (x 0, x 1),
        y2Of x⟩ :
        Σ g' : ℕ, ZMod q × (ZMod q × ZMod q) × ZMod q))
  · intro x hx x' hx' heq
    obtain ⟨-, hx2, hx3, -, -, -, -, -, -, -⟩ := hprops x hx
    obtain ⟨-, hx2', hx3', -, -, -, -, -, -, -⟩ := hprops x' hx'
    have hsnd := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    simp only [Prod.mk.injEq] at hsnd
    obtain ⟨ha', hp, hy2⟩ := hsnd
    obtain ⟨hx0, hx1⟩ := hp
    funext i
    fin_cases i
    · simpa using hx0
    · simpa using hx1
    · show x 2 = x' 2
      rw [hx2, hx2', ha', hy2]
    · show x 3 = x' 3
      rw [hx3, hx3', ha', hx0, hx1, hy2]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hdena', -, -, -, -, htne, hd0lt, hd1lt, -, -⟩ := hprops x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxSol, hcase⟩ := hx
    unfold distinctFour_iibSet
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr
          ⟨distinctFour_g'Of_dvd_q hqsf _, NeZero.ne q⟩, hcase.2.2⟩
    · apply Finset.mem_product.mpr
      constructor
      · unfold Fset
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdena'⟩
      · apply Finset.mem_product.mpr
        constructor
        · unfold distinctFour_pairSet
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (distinctFour_mem_solSet.mp hxSol).2.2 0, hd0lt,
            (distinctFour_mem_solSet.mp hxSol).2.2 1, hd1lt, htne⟩
        · exact Finset.mem_univ _
  · intro x hx
    obtain ⟨-, hx2, hx3, hdeny2, hdeny3, -, -, -, htot0, htot1⟩ :=
      hprops x hx
    have hxSol : x ∈ distinctFour_solSet q := (Finset.mem_filter.mp hx).1
    apply le_of_eq
    rw [distinctFour_solWeight_eq_pair hqsf hxSol, Fin.prod_univ_four,
      Fin.prod_univ_four]
    unfold distinctFour_iibWeight
    dsimp only
    rw [hdeny2, hdeny3, htot0, htot1, hx2, hx3,
      distinctFour_zmodToCircle_add, distinctFour_zmodToCircle_add,
      distinctFour_zmodToCircle_neg]
    ring
  · intro z _ _
    exact distinctFour_iibWeight_nonneg z



/-! ## Case IIa bound -/

private theorem distinctFour_iia_rho_nonneg {q : ℕ} [NeZero q] (t : ZMod q) :
    0 ≤ rho q t := by
  unfold rho
  apply Finset.sum_nonneg
  intro u₁ _
  apply Finset.sum_nonneg
  intro u₂ _
  positivity

/-- For a fixed denominator `w ∣ q`, the `F²`-mass of the fibre `den q t = w`
is at most `6 * w * h`. -/
private theorem distinctFour_iia_fiber_F_sq_le {q h w : ℕ} [NeZero q]
    (hh : 2 ≤ h) (hw : w ∣ q) :
    ∑ t ∈ (Finset.univ.erase 0).filter (fun t => den q t = w),
        (F_weight h (zmodToCircle q t)) ^ 2
      ≤ 6 * (w : ℝ) * (h : ℝ) := by
  classical
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hwpos : 0 < w := Nat.pos_of_dvd_of_pos hw hqpos
  rcases (by omega : w = 1 ∨ 2 ≤ w) with rfl | hw2
  · have hempty : (Finset.univ.erase (0 : ZMod q)).filter (fun t => den q t = 1) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      rw [Finset.mem_filter, Finset.mem_erase] at ht
      exact ht.1.1 ((den_eq_one_iff_eq_zero t).mp ht.2)
    rw [hempty, Finset.sum_empty]
    positivity
  ·
    haveI : NeZero w := ⟨by omega⟩
    have hqwpos : 0 < q / w := Nat.div_pos (Nat.le_of_dvd hqpos hw) hwpos
    have hq_eq : w * (q / w) = q := Nat.mul_div_cancel' hw
    have key : ∀ t ∈ (Finset.univ.erase 0).filter (fun t => den q t = w),
        t.val / (q / w) < w ∧ t.val / (q / w) ≠ 0 ∧
        t.val = (t.val / (q / w)) * (q / w) ∧
        zmodToCircle q t = zmodToCircle w ((t.val / (q / w) : ℕ) : ZMod w) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_erase] at ht
      obtain ⟨⟨ht0, -⟩, hden⟩ := ht
      have hgcd : Nat.gcd t.val q = q / w := by
        have h1 : w * Nat.gcd t.val q = q := by
          have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right t.val q)
          unfold den at hden
          rw [hden] at h2
          exact h2
        apply Nat.mul_left_cancel hwpos
        rw [h1, hq_eq]
      have hdvd : q / w ∣ t.val := hgcd ▸ Nat.gcd_dvd_left t.val q
      have ha_mul : (t.val / (q / w)) * (q / w) = t.val := Nat.div_mul_cancel hdvd
      have ha_lt : t.val / (q / w) < w := by
        have hlt : (t.val / (q / w)) * (q / w) < w * (q / w) := by
          rw [ha_mul, hq_eq]
          exact ZMod.val_lt t
        exact Nat.lt_of_mul_lt_mul_right hlt
      have ha_ne : t.val / (q / w) ≠ 0 := by
        intro ha
        apply ht0
        apply (ZMod.val_eq_zero t).mp
        rw [← ha_mul, ha, zero_mul]
      refine ⟨ha_lt, ha_ne, ha_mul.symm, ?_⟩
      unfold zmodToCircle
      congr 1
      rw [ZMod.val_cast_of_lt ha_lt]
      have hqwR : ((q / w : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hqwpos.ne'
      have hwR : (w : ℝ) ≠ 0 := by exact_mod_cast hwpos.ne'
      rw [show (t.val : ℝ) = (t.val / (q / w) : ℕ) * ((q / w : ℕ) : ℝ) by
            exact_mod_cast ha_mul.symm,
          show (q : ℝ) = (w : ℝ) * ((q / w : ℕ) : ℝ) by exact_mod_cast hq_eq.symm]
      field_simp
    calc ∑ t ∈ (Finset.univ.erase 0).filter (fun t => den q t = w),
            (F_weight h (zmodToCircle q t)) ^ 2
        ≤ ∑ a ∈ (Finset.univ : Finset (ZMod w)).erase 0,
            (F_weight h (zmodToCircle w a)) ^ 2 := by
          apply Finset.sum_le_sum_of_injOn
            (fun t => ((t.val / (q / w) : ℕ) : ZMod w))
          · intro t₁ ht₁ t₂ ht₂ heq
            have hval : t₁.val / (q / w) = t₂.val / (q / w) := by
              have := congrArg ZMod.val heq
              rwa [ZMod.val_cast_of_lt (key t₁ ht₁).1,
                ZMod.val_cast_of_lt (key t₂ ht₂).1] at this
            apply ZMod.val_injective
            rw [(key t₁ ht₁).2.2.1, (key t₂ ht₂).2.2.1, hval]
          · intro y hy
            rw [Finset.mem_image] at hy
            obtain ⟨t, ht, rfl⟩ := hy
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro hzero
            have hval := congrArg ZMod.val hzero
            rw [ZMod.val_cast_of_lt (key t ht).1, ZMod.val_zero] at hval
            exact (key t ht).2.1 hval
          · intro t ht
            rw [(key t ht).2.2.2]
          · intro a _ _
            positivity
      _ ≤ 6 * (w : ℝ) * (min w h : ℝ) := F_sq_sum_nonzero_le hh hw2
      _ ≤ 6 * (w : ℝ) * (h : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast min_le_right w h

/-- `∑_{t≠0} F(t)² ρ(t)ρ(-t) ≤ 6h P(q)^38`,
using `distinctFour_den_neg` of this file. -/
private theorem distinctFour_iia_sum_rho_rho_le {q h : ℕ} [NeZero q]
    (hq1 : 1 < q) (hqsf : Squarefree q) (hh : 2 ≤ h) :
    ∑ t ∈ Finset.univ.erase 0,
        (F_weight h (zmodToCircle q t)) ^ 2 * rho q t * rho q (-t)
      ≤ 6 * (h : ℝ) * (P q) ^ 38 := by
  classical
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set coeff : ℕ → ℝ := fun w =>
    (P q) ^ 2 * (9 : ℝ) ^ (omega w) / (Nat.totient w : ℝ) ^ 2 with hcoeff
  have hcoeff_nonneg : ∀ w, 0 ≤ coeff w := by
    intro w
    rw [hcoeff]
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (pow_nonneg (P_nonneg q) 2) (by positivity)
  have hterm : ∀ t ∈ Finset.univ.erase (0 : ZMod q),
      (F_weight h (zmodToCircle q t)) ^ 2 * rho q t * rho q (-t)
        ≤ coeff (den q t) * (F_weight h (zmodToCircle q t)) ^ 2 := by
    intro t ht
    rw [Finset.mem_erase] at ht
    have ht0 : t ≠ 0 := ht.1
    have hneg0 : -t ≠ 0 := neg_ne_zero.mpr ht0
    set B : ℝ := P q * (3 : ℝ) ^ (omega (den q t)) / (Nat.totient (den q t) : ℝ) with hB
    have hB_nonneg : 0 ≤ B := by
      rw [hB]
      exact div_nonneg (mul_nonneg (P_nonneg q) (by positivity)) (by positivity)
    have h1 : rho q t ≤ B := lem_rho hq1 hqsf t ht0
    have h2 : rho q (-t) ≤ B := by
      have := lem_rho hq1 hqsf (-t) hneg0
      rwa [distinctFour_den_neg hqsf t] at this
    have hprod : rho q t * rho q (-t) ≤ B * B :=
      mul_le_mul h1 h2 (distinctFour_iia_rho_nonneg (-t)) hB_nonneg
    have h9 : (9 : ℝ) ^ (omega (den q t)) = ((3 : ℝ) ^ (omega (den q t))) ^ 2 := by
      have h9' : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
      rw [h9', ← pow_mul, ← pow_mul, mul_comm 2 (omega (den q t))]
    calc (F_weight h (zmodToCircle q t)) ^ 2 * rho q t * rho q (-t)
        = (F_weight h (zmodToCircle q t)) ^ 2 * (rho q t * rho q (-t)) := by ring
      _ ≤ (F_weight h (zmodToCircle q t)) ^ 2 * (B * B) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = coeff (den q t) * (F_weight h (zmodToCircle q t)) ^ 2 := by
          rw [hcoeff, hB]
          dsimp only
          rw [h9]
          ring
  have hmaps : ∀ t ∈ Finset.univ.erase (0 : ZMod q), den q t ∈ q.divisors := by
    intro t _
    exact Nat.mem_divisors.mpr ⟨den_dvd q t, NeZero.ne q⟩
  calc ∑ t ∈ Finset.univ.erase 0,
          (F_weight h (zmodToCircle q t)) ^ 2 * rho q t * rho q (-t)
      ≤ ∑ t ∈ Finset.univ.erase 0,
          coeff (den q t) * (F_weight h (zmodToCircle q t)) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = ∑ w ∈ q.divisors,
          ∑ t ∈ (Finset.univ.erase 0).filter (fun t => den q t = w),
            coeff w * (F_weight h (zmodToCircle q t)) ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps
          (fun t => coeff (den q t) * (F_weight h (zmodToCircle q t)) ^ 2)]
        apply Finset.sum_congr rfl
        intro w _
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_filter] at ht
        rw [ht.2]
    _ = ∑ w ∈ q.divisors,
          coeff w * ∑ t ∈ (Finset.univ.erase 0).filter (fun t => den q t = w),
            (F_weight h (zmodToCircle q t)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.mul_sum]
    _ ≤ ∑ w ∈ q.divisors, coeff w * (6 * (w : ℝ) * (h : ℝ)) := by
        apply Finset.sum_le_sum
        intro w hw
        rw [Nat.mem_divisors] at hw
        exact mul_le_mul_of_nonneg_left
          (distinctFour_iia_fiber_F_sq_le hh hw.1) (hcoeff_nonneg w)
    _ = (6 * (h : ℝ) * (P q) ^ 2) *
          ∑ w ∈ q.divisors,
            (9 : ℝ) ^ (omega w) * ((w : ℝ) / (Nat.totient w : ℝ)) ^ 2 / (w : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w hw
        rw [Nat.mem_divisors] at hw
        have hwpos : 0 < w := Nat.pos_of_dvd_of_pos hw.1 hqpos
        have hφpos : 0 < Nat.totient w := Nat.totient_pos.mpr hwpos
        rw [hcoeff]
        dsimp only
        field_simp
    _ ≤ (6 * (h : ℝ) * (P q) ^ 2) * (P q) ^ 36 := by
        apply mul_le_mul_of_nonneg_left _ _
        · have he := euler_iii (q := q) hqsf (c := 9) 2 (by norm_num)
          norm_num at he
          exact he
        · exact mul_nonneg (mul_nonneg (by norm_num) (by positivity))
            (pow_nonneg (P_nonneg q) 2)
    _ = 6 * (h : ℝ) * (P q) ^ 38 := by ring

/-- Peel over `Fset q g` (elements of `ZMod q` of denominator `g`), by
injecting into `ZMod g` via `a ↦ a.val / (q/g)`. -/
private theorem distinctFour_iia_peel_Fset {q h g : ℕ} [NeZero q]
    (hh : 2 ≤ h) (hg : h ≤ g) (hgq : g ∣ q) (y₁ y₂ : ZMod q) :
    ∑ a ∈ Fset q g,
        F_weight h (zmodToCircle q (a + y₁)) *
          F_weight h (zmodToCircle q (-a + y₂))
      ≤ 8 * (g : ℝ) * (3 + Real.log h) *
          F_weight h (zmodToCircle q (y₁ + y₂)) := by
  classical
  haveI : NeZero g := ⟨by omega⟩
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hgpos : 0 < g := by omega
  have hqgpos : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hqpos hgq) hgpos
  have hq_eq : g * (q / g) = q := Nat.mul_div_cancel' hgq
  -- Key facts about elements of `Fset q g`.
  have key : ∀ a ∈ Fset q g,
      a.val / (q / g) < g ∧
      a.val = (a.val / (q / g)) * (q / g) ∧
      zmodToCircle q a
        = zmodToCircle g ((a.val / (q / g) : ℕ) : ZMod g) := by
    intro a ha
    unfold Fset at ha
    rw [Finset.mem_filter] at ha
    have hden : den q a = g := ha.2
    have hgcd : Nat.gcd a.val q = q / g := by
      have h1 : g * Nat.gcd a.val q = q := by
        have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right a.val q)
        unfold den at hden
        rw [hden] at h2
        exact h2
      apply Nat.mul_left_cancel hgpos
      rw [h1, hq_eq]
    have hdvd : q / g ∣ a.val := hgcd ▸ Nat.gcd_dvd_left a.val q
    have ha_mul : (a.val / (q / g)) * (q / g) = a.val := Nat.div_mul_cancel hdvd
    have ha_lt : a.val / (q / g) < g := by
      have hlt : (a.val / (q / g)) * (q / g) < g * (q / g) := by
        rw [ha_mul, hq_eq]
        exact ZMod.val_lt a
      exact Nat.lt_of_mul_lt_mul_right hlt
    refine ⟨ha_lt, ha_mul.symm, ?_⟩
    unfold zmodToCircle
    congr 1
    rw [ZMod.val_cast_of_lt ha_lt]
    have hqgR : ((q / g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hqgpos.ne'
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
    rw [show (a.val : ℝ) = (a.val / (q / g) : ℕ) * ((q / g : ℕ) : ℝ) by
          exact_mod_cast ha_mul.symm,
        show (q : ℝ) = (g : ℝ) * ((q / g : ℕ) : ℝ) by exact_mod_cast hq_eq.symm]
    field_simp
  calc ∑ a ∈ Fset q g,
          F_weight h (zmodToCircle q (a + y₁)) *
            F_weight h (zmodToCircle q (-a + y₂))
      ≤ ∑ α : ZMod g,
          F_weight h (zmodToCircle g α + zmodToCircle q y₁) *
            F_weight h (-zmodToCircle g α + zmodToCircle q y₂) := by
        apply Finset.sum_le_sum_of_injOn
          (fun a => ((a.val / (q / g) : ℕ) : ZMod g))
        · intro a₁ ha₁ a₂ ha₂ heq
          have hval : a₁.val / (q / g) = a₂.val / (q / g) := by
            have := congrArg ZMod.val heq
            rwa [ZMod.val_cast_of_lt (key a₁ ha₁).1,
              ZMod.val_cast_of_lt (key a₂ ha₂).1] at this
          apply ZMod.val_injective
          rw [(key a₁ ha₁).2.1, (key a₂ ha₂).2.1, hval]
        · intro α _
          exact Finset.mem_univ α
        · intro a ha
          have hcirc : zmodToCircle q a
              = zmodToCircle g ((a.val / (q / g) : ℕ) : ZMod g) := (key a ha).2.2
          have e1 : zmodToCircle q (a + y₁)
              = zmodToCircle g ((a.val / (q / g) : ℕ) : ZMod g)
                + zmodToCircle q y₁ := by
            rw [distinctFour_zmodToCircle_add, hcirc]
          have e2 : zmodToCircle q (-a + y₂)
              = -zmodToCircle g ((a.val / (q / g) : ℕ) : ZMod g)
                + zmodToCircle q y₂ := by
            rw [distinctFour_zmodToCircle_add, distinctFour_zmodToCircle_neg,
              hcirc]
          rw [e1, e2]
        · intro α _ _
          exact mul_nonneg (F_nonneg h _) (F_nonneg h _)
    _ ≤ 8 * (g : ℝ) * (3 + Real.log h) *
          F_weight h (zmodToCircle q y₁ + zmodToCircle q y₂) :=
        lem_peel hh hg _ _
    _ = 8 * (g : ℝ) * (3 + Real.log h) *
          F_weight h (zmodToCircle q (y₁ + y₂)) := by
        rw [distinctFour_zmodToCircle_add]

/-- The residual `y`-sum: group by `t = y 0 + y 1`, inject each fibre into
pairs `(y 0, y 2)` to bound it by `F(t)²ρ(t)ρ(-t)`, then apply the ρρ bound. -/
private theorem distinctFour_iia_ySum_le {q h : ℕ} [NeZero q]
    (hq1 : 1 < q) (hqsf : Squarefree q) (hh : 2 ≤ h) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 4 → ZMod q =>
        (∑ i, y i) = 0 ∧ y 0 + y 1 ≠ 0),
        (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ)) *
          (F_weight h (zmodToCircle q (y 0 + y 1))) ^ 2
      ≤ 6 * (h : ℝ) * (P q) ^ 38 := by
  classical
  set Y : Finset (Fin 4 → ZMod q) := Finset.univ.filter
    (fun y : Fin 4 → ZMod q => (∑ i, y i) = 0 ∧ y 0 + y 1 ≠ 0) with hYdef
  have hmaps : ∀ y ∈ Y, y 0 + y 1 ∈ Finset.univ.erase (0 : ZMod q) := by
    intro y hy
    rw [hYdef, Finset.mem_filter] at hy
    exact Finset.mem_erase.mpr ⟨hy.2.2, Finset.mem_univ _⟩
  have hinner : ∀ t ∈ Finset.univ.erase (0 : ZMod q),
      ∑ y ∈ Y.filter (fun y => y 0 + y 1 = t),
          (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ)) *
            (F_weight h (zmodToCircle q (y 0 + y 1))) ^ 2
        ≤ (F_weight h (zmodToCircle q t)) ^ 2 * rho q t * rho q (-t) := by
    intro t _
    -- Fibre facts.
    have hfacts : ∀ y ∈ Y.filter (fun y => y 0 + y 1 = t),
        y 0 + y 1 = t ∧ y 1 = t - y 0 ∧ y 3 = -t - y 2 := by
      intro y hy
      rw [Finset.mem_filter, hYdef, Finset.mem_filter] at hy
      obtain ⟨⟨-, hsum, -⟩, ht⟩ := hy
      rw [Fin.sum_univ_four] at hsum
      refine ⟨ht, by linear_combination ht, by linear_combination hsum - ht⟩
    calc ∑ y ∈ Y.filter (fun y => y 0 + y 1 = t),
            (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ)) *
              (F_weight h (zmodToCircle q (y 0 + y 1))) ^ 2
        ≤ ∑ p ∈ (Finset.univ : Finset (ZMod q)) ×ˢ Finset.univ,
            (F_weight h (zmodToCircle q t)) ^ 2 *
              ((1 / ((Nat.totient (den q p.1) : ℝ) *
                  (Nat.totient (den q (t - p.1)) : ℝ))) *
                (1 / ((Nat.totient (den q p.2) : ℝ) *
                  (Nat.totient (den q (-t - p.2)) : ℝ)))) := by
          apply Finset.sum_le_sum_of_injOn (fun y => (y 0, y 2))
          · intro y hy z hz heq
            obtain ⟨-, hy1, hy3⟩ := hfacts y hy
            obtain ⟨-, hz1, hz3⟩ := hfacts z hz
            rw [Prod.mk.injEq] at heq
            obtain ⟨h0, h2⟩ := heq
            funext i
            fin_cases i
            · exact h0
            · show y 1 = z 1
              rw [hy1, hz1, h0]
            · exact h2
            · show y 3 = z 3
              rw [hy3, hz3, h2]
          · intro p _
            exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
          · intro y hy
            obtain ⟨ht, hy1, hy3⟩ := hfacts y hy
            have heq : (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ)) *
                  (F_weight h (zmodToCircle q (y 0 + y 1))) ^ 2
                = (F_weight h (zmodToCircle q t)) ^ 2 *
                    ((1 / ((Nat.totient (den q (y 0)) : ℝ) *
                        (Nat.totient (den q (t - y 0)) : ℝ))) *
                      (1 / ((Nat.totient (den q (y 2)) : ℝ) *
                        (Nat.totient (den q (-t - y 2)) : ℝ)))) := by
              rw [Fin.prod_univ_four, ht, hy1, hy3]
              ring
            rw [heq]
          · intro p _ _
            positivity
      _ = (F_weight h (zmodToCircle q t)) ^ 2 *
            ∑ p ∈ (Finset.univ : Finset (ZMod q)) ×ˢ Finset.univ,
              (1 / ((Nat.totient (den q p.1) : ℝ) *
                  (Nat.totient (den q (t - p.1)) : ℝ))) *
                (1 / ((Nat.totient (den q p.2) : ℝ) *
                  (Nat.totient (den q (-t - p.2)) : ℝ))) := by
          rw [Finset.mul_sum]
      _ = (F_weight h (zmodToCircle q t)) ^ 2 *
            ((∑ u : ZMod q, 1 / ((Nat.totient (den q u) : ℝ) *
                (Nat.totient (den q (t - u)) : ℝ))) *
              (∑ v : ZMod q, 1 / ((Nat.totient (den q v) : ℝ) *
                (Nat.totient (den q (-t - v)) : ℝ)))) := by
          congr 1
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ = (F_weight h (zmodToCircle q t)) ^ 2 * rho q t * rho q (-t) := by
          rw [rho_eq_sum t, rho_eq_sum (-t)]
          ring
  calc ∑ y ∈ Y,
          (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ)) *
            (F_weight h (zmodToCircle q (y 0 + y 1))) ^ 2
      = ∑ t ∈ Finset.univ.erase (0 : ZMod q),
          ∑ y ∈ Y.filter (fun y => y 0 + y 1 = t),
            (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ)) *
              (F_weight h (zmodToCircle q (y 0 + y 1))) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod q),
          (F_weight h (zmodToCircle q t)) ^ 2 * rho q t * rho q (-t) :=
        Finset.sum_le_sum hinner
    _ ≤ 6 * (h : ℝ) * (P q) ^ 38 :=
        distinctFour_iia_sum_rho_rho_le hq1 hqsf hh

/-- Weight of a relaxed tuple `(g, g', y, a, b)` in the Case IIa injection. -/
private noncomputable def distinctFour_iia_relWeight (q h : ℕ) [NeZero q]
    (s : Σ _g : ℕ, Σ _g' : ℕ, Σ _y : Fin 4 → ZMod q, Σ _a : ZMod q, ZMod q) :
    ℝ :=
  (1 / ((Nat.totient s.1 : ℝ) ^ 2 * (Nat.totient s.2.1 : ℝ) ^ 2)) *
    (∏ i, 1 / (Nat.totient (den q (s.2.2.1 i)) : ℝ)) *
    (F_weight h (zmodToCircle q (s.2.2.2.1 + s.2.2.1 0)) *
      F_weight h (zmodToCircle q (-s.2.2.2.1 + s.2.2.1 1))) *
    (F_weight h (zmodToCircle q (s.2.2.2.2 + s.2.2.1 2)) *
      F_weight h (zmodToCircle q (-s.2.2.2.2 + s.2.2.1 3)))

private def distinctFour_iia_relSet (q h : ℕ) [NeZero q] :
    Finset (Σ _g : ℕ, Σ _g' : ℕ, Σ _y : Fin 4 → ZMod q, Σ _a : ZMod q,
      ZMod q) :=
  (q.divisors.filter (fun g => h ≤ g)).sigma (fun g =>
    (q.divisors.filter (fun g' => h ≤ g')).sigma (fun g' =>
      (Finset.univ.filter (fun y : Fin 4 → ZMod q =>
          (∑ i, y i) = 0 ∧ y 0 + y 1 ≠ 0)).sigma (fun y =>
        (Fset q g).sigma (fun _ => Fset q g'))))

private def distinctFour_iia_recon {q : ℕ}
    (s : Σ _g : ℕ, Σ _g' : ℕ, Σ _y : Fin 4 → ZMod q, Σ _a : ZMod q,
      ZMod q) : Fin 4 → ZMod q :=
  fun i => ![s.2.2.2.1 + s.2.2.1 0, -s.2.2.2.1 + s.2.2.1 1,
    s.2.2.2.2 + s.2.2.1 2, -s.2.2.2.2 + s.2.2.1 3] i

private theorem distinctFour_iia_relWeight_nonneg (q h : ℕ) [NeZero q]
    (s : Σ _g : ℕ, Σ _g' : ℕ, Σ _y : Fin 4 → ZMod q, Σ _a : ZMod q,
      ZMod q) :
    0 ≤ distinctFour_iia_relWeight q h s := by
  unfold distinctFour_iia_relWeight
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (by positivity)
        (Finset.prod_nonneg (fun i _ => by positivity)))
      (mul_nonneg (F_nonneg h _) (F_nonneg h _)))
    (mul_nonneg (F_nonneg h _) (F_nonneg h _))

private theorem distinctFour_iia_relSum_eq (q h : ℕ) [NeZero q] :
    ∑ s ∈ distinctFour_iia_relSet q h, distinctFour_iia_relWeight q h s
      = ∑ g ∈ q.divisors.filter (fun g => h ≤ g),
          ∑ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
            ∑ y ∈ Finset.univ.filter (fun y : Fin 4 → ZMod q =>
                (∑ i, y i) = 0 ∧ y 0 + y 1 ≠ 0),
              ∑ a ∈ Fset q g, ∑ b ∈ Fset q g',
                distinctFour_iia_relWeight q h ⟨g, g', y, a, b⟩ := by
  unfold distinctFour_iia_relSet
  rw [← Finset.sum_sigma' _ _
    (fun g rest => distinctFour_iia_relWeight q h ⟨g, rest⟩)]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.sum_sigma' _ _
    (fun g' rest => distinctFour_iia_relWeight q h ⟨g, g', rest⟩)]
  apply Finset.sum_congr rfl
  intro g' _
  rw [← Finset.sum_sigma' _ _
    (fun y rest => distinctFour_iia_relWeight q h ⟨g, g', y, rest⟩)]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_sigma' _ _
    (fun a b => distinctFour_iia_relWeight q h ⟨g, g', y, a, b⟩)]

/-- Case IIa bound: both pair denominators `g, g'` are at least `h`.
Inject solutions into relaxed tuples `(g, g', y, α₀, α'₂)`, peel `α₀` and
`α'₂`, sum `g/φ(g)²` and `g'/φ(g')²` by `euler_ii_b`, and bound the
residual `y`-sum by the ρρ bound.  The constant obtained is
`64 * 6 = 384 ≤ 100000`. -/
private theorem distinctFour_caseIIa_bound {q h : ℕ} [NeZero q]
    (hq1 : 1 < q) (hqsf : Squarefree q) (hh : 2 ≤ h) :
    distinctFour_solSum q h (distinctFour_caseIIa q h)
      ≤ 100000 * (3 + Real.log h) ^ 2 * h * (P q) ^ 42 := by
  classical
  set D : Finset ℕ := q.divisors.filter (fun g => h ≤ g) with hDdef
  set Y : Finset (Fin 4 → ZMod q) := Finset.univ.filter
    (fun y : Fin 4 → ZMod q => (∑ i, y i) = 0 ∧ y 0 + y 1 ≠ 0) with hYdef
  set A : ℕ → ℝ := fun g => (g : ℝ) / (Nat.totient g : ℝ) ^ 2 with hAdef
  set B : (Fin 4 → ZMod q) → ℝ := fun y =>
    (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ)) *
      (F_weight h (zmodToCircle q (y 0 + y 1))) ^ 2 with hBdef
  set K : ℝ := 64 * (3 + Real.log h) ^ 2 with hKdef
  have hlognn : 0 ≤ Real.log h :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
  have hLnn : (0 : ℝ) ≤ 3 + Real.log h := by linarith
  -- Step A: inject into relaxed tuples.
  set S : Finset (Fin 4 → ZMod q) := distinctFour_solSet q |>.filter
    (fun x => distinctFour_caseIIa q h (distinctFour_denVec q x)) with hSdef
  have hex : ∀ x ∈ S, ∃ s ∈ distinctFour_iia_relSet q h,
      distinctFour_iia_relWeight q h s = distinctFour_solWeight q h x ∧
        x = distinctFour_iia_recon s := by
    intro x hxS
    rw [hSdef, Finset.mem_filter] at hxS
    obtain ⟨hxSol, hcase⟩ := hxS
    unfold distinctFour_caseIIa at hcase
    obtain ⟨hpart, hg_le, hg'_le⟩ := hcase
    obtain ⟨α, α', y, hα0den, hα1, hα2, hα3, hα'2den, hα'3, hα'0, hα'1,
      hxeq, hysum, hyden, hy01, -⟩ :=
      distinctFour_decomp_pair hqsf hxSol hpart
    have hx0 : x 0 = α 0 + y 0 := by
      have h0 := hxeq 0
      rw [hα'0] at h0
      simpa using h0
    have hx1 : x 1 = -α 0 + y 1 := by
      have h1 := hxeq 1
      rw [hα1, hα'1] at h1
      simpa using h1
    have hx2 : x 2 = α' 2 + y 2 := by
      have h2 := hxeq 2
      rw [hα2] at h2
      simpa using h2
    have hx3 : x 3 = -α' 2 + y 3 := by
      have h3 := hxeq 3
      rw [hα3, hα'3] at h3
      simpa using h3
    have hprod_y : (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ))
        = ∏ i, 1 / (Nat.totient
            (distinctFour_uOf q (distinctFour_denVec q x) i) : ℝ) :=
      Finset.prod_congr rfl (fun i _ => by rw [hyden i])
    have hFx : (∏ i, F_weight h (zmodToCircle q (x i)))
        = F_weight h (zmodToCircle q (x 0)) *
            F_weight h (zmodToCircle q (x 1)) *
            F_weight h (zmodToCircle q (x 2)) *
            F_weight h (zmodToCircle q (x 3)) :=
      Fin.prod_univ_four _
    refine ⟨⟨distinctFour_gOf q (distinctFour_denVec q x),
      distinctFour_g'Of q (distinctFour_denVec q x), y, α 0, α' 2⟩,
      ?_, ?_, ?_⟩
    · simp only [distinctFour_iia_relSet, Finset.mem_sigma]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr
            ⟨distinctFour_gOf_dvd_q hqsf _, NeZero.ne q⟩, hg_le⟩
      · exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr
            ⟨distinctFour_g'Of_dvd_q hqsf _, NeZero.ne q⟩, hg'_le⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hysum, hy01⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα0den⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα'2den⟩
    · rw [distinctFour_solWeight_eq_pair hqsf hxSol]
      unfold distinctFour_iia_relWeight
      dsimp only
      rw [hprod_y, hFx, hx0, hx1, hx2, hx3]
      ring
    · funext i
      fin_cases i
      · show x 0 = α 0 + y 0
        exact hx0
      · show x 1 = -α 0 + y 1
        exact hx1
      · show x 2 = α' 2 + y 2
        exact hx2
      · show x 3 = -α' 2 + y 3
        exact hx3
  choose f hf using hex
  set i : (Fin 4 → ZMod q) →
      (Σ _g : ℕ, Σ _g' : ℕ, Σ _y : Fin 4 → ZMod q, Σ _a : ZMod q,
        ZMod q) :=
    fun x => if hx : x ∈ S then f x hx else ⟨0, 0, fun _ => 0, 0, 0⟩
    with hidef
  have hi_eq : ∀ x (hx : x ∈ S), i x = f x hx := by
    intro x hx
    simp only [hidef]
    exact dif_pos hx
  have hA : distinctFour_solSum q h (distinctFour_caseIIa q h)
      ≤ ∑ s ∈ distinctFour_iia_relSet q h,
          distinctFour_iia_relWeight q h s := by
    unfold distinctFour_solSum
    apply Finset.sum_le_sum_of_injOn i
    · intro x hx z hz heq
      rw [Finset.mem_coe] at hx hz
      rw [hi_eq x hx, hi_eq z hz] at heq
      rw [(hf x hx).2.2, (hf z hz).2.2, heq]
    · intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      rw [hi_eq x hx]
      exact (hf x hx).1
    · intro x hx
      rw [hi_eq x hx]
      exact le_of_eq (hf x hx).2.1.symm
    · intro s _ _
      exact distinctFour_iia_relWeight_nonneg q h s
  -- Step B: inner bound for fixed `g, g', y` by peeling.
  have hinner : ∀ g ∈ D, ∀ g' ∈ D, ∀ y ∈ Y,
      ∑ a ∈ Fset q g, ∑ b ∈ Fset q g',
          distinctFour_iia_relWeight q h ⟨g, g', y, a, b⟩
        ≤ K * A g * A g' * B y := by
    intro g hg g' hg' y hy
    rw [hDdef, Finset.mem_filter] at hg hg'
    rw [hYdef, Finset.mem_filter] at hy
    obtain ⟨hg_dvd, hg_le⟩ := hg
    obtain ⟨hg'_dvd, hg'_le⟩ := hg'
    rw [Nat.mem_divisors] at hg_dvd hg'_dvd
    obtain ⟨-, hysum, -⟩ := hy
    have h23 : y 2 + y 3 = -(y 0 + y 1) := by
      rw [Fin.sum_univ_four] at hysum
      linear_combination hysum
    have hF23 : F_weight h (zmodToCircle q (y 2 + y 3))
        = F_weight h (zmodToCircle q (y 0 + y 1)) := by
      rw [h23, distinctFour_zmodToCircle_neg, F_neg]
    have hpa : ∑ a ∈ Fset q g,
          F_weight h (zmodToCircle q (a + y 0)) *
            F_weight h (zmodToCircle q (-a + y 1))
        ≤ 8 * (g : ℝ) * (3 + Real.log h) *
            F_weight h (zmodToCircle q (y 0 + y 1)) :=
      distinctFour_iia_peel_Fset hh hg_le hg_dvd.1 (y 0) (y 1)
    have hpb : ∑ b ∈ Fset q g',
          F_weight h (zmodToCircle q (b + y 2)) *
            F_weight h (zmodToCircle q (-b + y 3))
        ≤ 8 * (g' : ℝ) * (3 + Real.log h) *
            F_weight h (zmodToCircle q (y 0 + y 1)) := by
      have hpb' := distinctFour_iia_peel_Fset hh hg'_le hg'_dvd.1 (y 2) (y 3)
      rwa [hF23] at hpb'
    have hCnn : 0 ≤ (1 / ((Nat.totient g : ℝ) ^ 2 *
          (Nat.totient g' : ℝ) ^ 2)) *
        (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ)) :=
      mul_nonneg (by positivity)
        (Finset.prod_nonneg (fun i _ => by positivity))
    have hSb_nn : 0 ≤ ∑ b ∈ Fset q g',
        F_weight h (zmodToCircle q (b + y 2)) *
          F_weight h (zmodToCircle q (-b + y 3)) :=
      Finset.sum_nonneg (fun b _ =>
        mul_nonneg (F_nonneg h _) (F_nonneg h _))
    have hpeelRHS_nn : 0 ≤ 8 * (g : ℝ) * (3 + Real.log h) *
        F_weight h (zmodToCircle q (y 0 + y 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
        hLnn) (F_nonneg h _)
    have hsum_eq : ∑ a ∈ Fset q g, ∑ b ∈ Fset q g',
          distinctFour_iia_relWeight q h ⟨g, g', y, a, b⟩
        = ((1 / ((Nat.totient g : ℝ) ^ 2 *
              (Nat.totient g' : ℝ) ^ 2)) *
            (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ))) *
          (∑ a ∈ Fset q g,
            F_weight h (zmodToCircle q (a + y 0)) *
              F_weight h (zmodToCircle q (-a + y 1))) *
          (∑ b ∈ Fset q g',
            F_weight h (zmodToCircle q (b + y 2)) *
              F_weight h (zmodToCircle q (-b + y 3))) := by
      calc ∑ a ∈ Fset q g, ∑ b ∈ Fset q g',
              distinctFour_iia_relWeight q h ⟨g, g', y, a, b⟩
          = ∑ a ∈ Fset q g, ∑ b ∈ Fset q g',
              ((1 / ((Nat.totient g : ℝ) ^ 2 *
                    (Nat.totient g' : ℝ) ^ 2)) *
                  (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ))) *
                ((F_weight h (zmodToCircle q (a + y 0)) *
                    F_weight h (zmodToCircle q (-a + y 1))) *
                  (F_weight h (zmodToCircle q (b + y 2)) *
                    F_weight h (zmodToCircle q (-b + y 3)))) := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            unfold distinctFour_iia_relWeight
            dsimp only
            ring
        _ = ((1 / ((Nat.totient g : ℝ) ^ 2 *
                  (Nat.totient g' : ℝ) ^ 2)) *
                (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ))) *
              ∑ a ∈ Fset q g, ∑ b ∈ Fset q g',
                (F_weight h (zmodToCircle q (a + y 0)) *
                    F_weight h (zmodToCircle q (-a + y 1))) *
                  (F_weight h (zmodToCircle q (b + y 2)) *
                    F_weight h (zmodToCircle q (-b + y 3))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
        _ = ((1 / ((Nat.totient g : ℝ) ^ 2 *
                  (Nat.totient g' : ℝ) ^ 2)) *
                (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ))) *
              ((∑ a ∈ Fset q g,
                  F_weight h (zmodToCircle q (a + y 0)) *
                    F_weight h (zmodToCircle q (-a + y 1))) *
                (∑ b ∈ Fset q g',
                  F_weight h (zmodToCircle q (b + y 2)) *
                    F_weight h (zmodToCircle q (-b + y 3)))) := by
            rw [Finset.sum_mul_sum]
        _ = ((1 / ((Nat.totient g : ℝ) ^ 2 *
                  (Nat.totient g' : ℝ) ^ 2)) *
                (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ))) *
              (∑ a ∈ Fset q g,
                F_weight h (zmodToCircle q (a + y 0)) *
                  F_weight h (zmodToCircle q (-a + y 1))) *
              (∑ b ∈ Fset q g',
                F_weight h (zmodToCircle q (b + y 2)) *
                  F_weight h (zmodToCircle q (-b + y 3))) := by
            ring
    calc ∑ a ∈ Fset q g, ∑ b ∈ Fset q g',
            distinctFour_iia_relWeight q h ⟨g, g', y, a, b⟩
        = ((1 / ((Nat.totient g : ℝ) ^ 2 *
                (Nat.totient g' : ℝ) ^ 2)) *
              (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ))) *
            (∑ a ∈ Fset q g,
              F_weight h (zmodToCircle q (a + y 0)) *
                F_weight h (zmodToCircle q (-a + y 1))) *
            (∑ b ∈ Fset q g',
              F_weight h (zmodToCircle q (b + y 2)) *
                F_weight h (zmodToCircle q (-b + y 3))) := hsum_eq
      _ ≤ ((1 / ((Nat.totient g : ℝ) ^ 2 *
                (Nat.totient g' : ℝ) ^ 2)) *
              (∏ i, 1 / (Nat.totient (den q (y i)) : ℝ))) *
            (8 * (g : ℝ) * (3 + Real.log h) *
              F_weight h (zmodToCircle q (y 0 + y 1))) *
            (8 * (g' : ℝ) * (3 + Real.log h) *
              F_weight h (zmodToCircle q (y 0 + y 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpa hCnn) hpb hSb_nn
            (mul_nonneg hCnn hpeelRHS_nn)
      _ = K * A g * A g' * B y := by
          show _ = (64 * (3 + Real.log h) ^ 2) *
            ((g : ℝ) / (Nat.totient g : ℝ) ^ 2) *
            ((g' : ℝ) / (Nat.totient g' : ℝ) ^ 2) *
            ((∏ i, 1 / (Nat.totient (den q (y i)) : ℝ)) *
              (F_weight h (zmodToCircle q (y 0 + y 1))) ^ 2)
          ring
  -- Step C: factor the triple sum.
  have hfact : (∑ g ∈ D, ∑ g' ∈ D, ∑ y ∈ Y, K * A g * A g' * B y)
      = K * (∑ g ∈ D, A g) * (∑ g' ∈ D, A g') * (∑ y ∈ Y, B y) := by
    calc (∑ g ∈ D, ∑ g' ∈ D, ∑ y ∈ Y, K * A g * A g' * B y)
        = ∑ g ∈ D, ∑ g' ∈ D, (K * A g * A g') * (∑ y ∈ Y, B y) := by
          apply Finset.sum_congr rfl
          intro g _
          apply Finset.sum_congr rfl
          intro g' _
          rw [Finset.mul_sum]
      _ = ∑ g ∈ D, (K * A g * (∑ y ∈ Y, B y)) * (∑ g' ∈ D, A g') := by
          apply Finset.sum_congr rfl
          intro g _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g' _
          ring
      _ = (K * (∑ y ∈ Y, B y) * (∑ g' ∈ D, A g')) * (∑ g ∈ D, A g) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g _
          ring
      _ = K * (∑ g ∈ D, A g) * (∑ g' ∈ D, A g') * (∑ y ∈ Y, B y) := by
          ring
  -- Step D: bound each factor.
  have hA_le : (∑ g ∈ D, A g) ≤ (P q) ^ 2 :=
    le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun g _ _ => by
          show (0 : ℝ) ≤ (g : ℝ) / (Nat.totient g : ℝ) ^ 2
          positivity))
      (euler_ii_b hqsf)
  have hA_nn : 0 ≤ ∑ g ∈ D, A g :=
    Finset.sum_nonneg (fun g _ => by
      show (0 : ℝ) ≤ (g : ℝ) / (Nat.totient g : ℝ) ^ 2
      positivity)
  have hB_le : (∑ y ∈ Y, B y) ≤ 6 * (h : ℝ) * (P q) ^ 38 :=
    distinctFour_iia_ySum_le hq1 hqsf hh
  have hB_nn : 0 ≤ ∑ y ∈ Y, B y :=
    Finset.sum_nonneg (fun y _ =>
      mul_nonneg (Finset.prod_nonneg (fun i _ => by positivity))
        (sq_nonneg _))
  have hKnn : 0 ≤ K := by
    show (0 : ℝ) ≤ 64 * (3 + Real.log h) ^ 2
    positivity
  have hP2nn : (0 : ℝ) ≤ (P q) ^ 2 := pow_nonneg (P_nonneg q) 2
  have hmul : K * (∑ g ∈ D, A g) * (∑ g' ∈ D, A g') * (∑ y ∈ Y, B y)
      ≤ K * (P q) ^ 2 * (P q) ^ 2 * (6 * (h : ℝ) * (P q) ^ 38) :=
    mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hA_le hKnn) hA_le hA_nn
        (mul_nonneg hKnn hP2nn))
      hB_le hB_nn (mul_nonneg (mul_nonneg hKnn hP2nn) hP2nn)
  have hfinal : K * (P q) ^ 2 * (P q) ^ 2 * (6 * (h : ℝ) * (P q) ^ 38)
      ≤ 100000 * (3 + Real.log h) ^ 2 * h * (P q) ^ 42 := by
    have hnn : (0 : ℝ) ≤ (3 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 42 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
        (pow_nonneg (P_nonneg q) 42)
    calc K * (P q) ^ 2 * (P q) ^ 2 * (6 * (h : ℝ) * (P q) ^ 38)
        = 384 * ((3 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 42) := by
          show (64 * (3 + Real.log h) ^ 2) * (P q) ^ 2 * (P q) ^ 2 *
              (6 * (h : ℝ) * (P q) ^ 38) = _
          ring
      _ ≤ 100000 * ((3 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 42) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnn
      _ = 100000 * (3 + Real.log h) ^ 2 * h * (P q) ^ 42 := by ring
  calc distinctFour_solSum q h (distinctFour_caseIIa q h)
      ≤ ∑ s ∈ distinctFour_iia_relSet q h,
          distinctFour_iia_relWeight q h s := hA
    _ = ∑ g ∈ D, ∑ g' ∈ D, ∑ y ∈ Y,
          ∑ a ∈ Fset q g, ∑ b ∈ Fset q g',
            distinctFour_iia_relWeight q h ⟨g, g', y, a, b⟩ :=
        distinctFour_iia_relSum_eq q h
    _ ≤ ∑ g ∈ D, ∑ g' ∈ D, ∑ y ∈ Y, K * A g * A g' * B y := by
        apply Finset.sum_le_sum
        intro g hg
        apply Finset.sum_le_sum
        intro g' hg'
        apply Finset.sum_le_sum
        intro y hy
        exact hinner g hg g' hg' y hy
    _ = K * (∑ g ∈ D, A g) * (∑ g' ∈ D, A g') * (∑ y ∈ Y, B y) := hfact
    _ ≤ K * (P q) ^ 2 * (P q) ^ 2 * (6 * (h : ℝ) * (P q) ^ 38) := hmul
    _ ≤ 100000 * (3 + Real.log h) ^ 2 * h * (P q) ^ 42 := hfinal


/-! ## Case IIb: the bound -/

/-- Case IIb bound.  Note the power `(P q) ^ 3`: the peel sum over `g'`
contributes `(P q) ^ 2` via `euler_ii_b` and `rho` contributes one further
factor `P q` via `lem_rho` (cf. `T_b ≪ h^{1+2ε} P^3` in (7.4) of the paper). -/
private theorem distinctFour_caseIIb_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q h : ℕ) [NeZero q], 1 < q → Squarefree q → 2 ≤ h →
      distinctFour_solSum q h (distinctFour_caseIIb q h)
        ≤ C * (h : ℝ) ^ (1 + ε) * (P q) ^ 3 := by
  obtain ⟨C_U, hC_U, hC_U_spec⟩ := lem_U3flat
  obtain ⟨C_ω, hC_ω, hC_ω_spec⟩ :=
    distinctFour_three_pow_omega_le (ε := ε / 12) (by positivity)
  obtain ⟨C_log, hC_log, hC_log_spec⟩ :=
    distinctFour_log_pow_le 17 (ε := ε / 2) (by positivity)
  refine ⟨8 * (3 * 31 ^ 16) * C_U * C_ω * (16 : ℝ) ^ (ε / 12) * C_log,
    by positivity, ?_⟩
  intro q h _ hq1 hqsf hh
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hlogh : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg hh1
  -- sum over `g'`
  have hg'sum : (∑ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
        (g' : ℝ) / (Nat.totient g' : ℝ) ^ 2) ≤ (P q) ^ 2 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun g' _ _ => by positivity)) (euler_ii_b hqsf)
  -- pair sum via `rho` and `U3_flat`
  have hconst_nonneg : 0 ≤ P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12) :=
    mul_nonneg (mul_nonneg (P_nonneg q) hC_ω.le)
      (Real.rpow_nonneg (by positivity) _)
  have hpair : (∑ p ∈ distinctFour_pairSet q h,
        ((1 / ((Nat.totient (den q p.1) : ℝ) *
            (Nat.totient (den q p.2) : ℝ))) *
          F_weight h (zmodToCircle q p.1) *
          F_weight h (zmodToCircle q p.2)) *
          F_weight h (zmodToCircle q (p.1 + p.2)) *
          rho q (-(p.1 + p.2)))
      ≤ (P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12)) *
          U3_flat h (16 * (h : ℝ) ^ 6) := by
    have htermwise : ∀ p ∈ distinctFour_pairSet q h,
        ((1 / ((Nat.totient (den q p.1) : ℝ) *
            (Nat.totient (den q p.2) : ℝ))) *
          F_weight h (zmodToCircle q p.1) *
          F_weight h (zmodToCircle q p.2)) *
          F_weight h (zmodToCircle q (p.1 + p.2)) *
          rho q (-(p.1 + p.2))
        ≤ (P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12)) *
            distinctFour_pairWeight q h p := by
      intro p hp
      rw [distinctFour_pairSet, Finset.mem_filter] at hp
      obtain ⟨-, hd1gt, hd1lt, hd2gt, hd2lt, ht⟩ := hp
      have hwle : den q (-(p.1 + p.2)) ≤ 16 * h ^ 6 := by
        have hdvd : den q (p.1 + p.2) ∣ den q p.1 * den q p.2 :=
          distinctFour_den_add_dvd_mul hqsf p.1 p.2
        have hle : den q (p.1 + p.2) ≤ den q p.1 * den q p.2 :=
          Nat.le_of_dvd (Nat.mul_pos (den_pos (NeZero.ne q) _)
            (den_pos (NeZero.ne q) _)) hdvd
        have hprod : den q p.1 * den q p.2 ≤ 16 * h ^ 6 := by
          calc den q p.1 * den q p.2 ≤ (4 * h ^ 3) * (4 * h ^ 3) :=
                Nat.mul_le_mul hd1lt.le hd2lt.le
            _ = 16 * h ^ 6 := by ring
        rw [distinctFour_den_neg hqsf]
        exact le_trans hle hprod
      have hwpos : 1 ≤ den q (-(p.1 + p.2)) := den_pos (NeZero.ne q) _
      have hφw : (0 : ℝ) < Nat.totient (den q (-(p.1 + p.2))) := by
        exact_mod_cast Nat.totient_pos.mpr hwpos
      have hrho : rho q (-(p.1 + p.2))
          ≤ P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12) /
              (Nat.totient (den q (-(p.1 + p.2))) : ℝ) := by
        refine le_trans (lem_rho hq1 hqsf (-(p.1 + p.2))
          (neg_ne_zero.mpr ht)) ?_
        apply div_le_div_of_nonneg_right _ hφw.le
        refine le_trans (mul_le_mul_of_nonneg_left
            (c := C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12)) ?_ (P_nonneg q))
          (le_of_eq (by ring))
        refine le_trans (hC_ω_spec _ hwpos) ?_
        apply mul_le_mul_of_nonneg_left _ hC_ω.le
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        have hcast : (den q (-(p.1 + p.2)) : ℝ)
            ≤ ((16 * h ^ 6 : ℕ) : ℝ) := by exact_mod_cast hwle
        refine le_trans hcast (le_of_eq ?_)
        push_cast
        ring
      have hBFnonneg : 0 ≤ ((1 / ((Nat.totient (den q p.1) : ℝ) *
              (Nat.totient (den q p.2) : ℝ))) *
            F_weight h (zmodToCircle q p.1) *
            F_weight h (zmodToCircle q p.2)) *
            F_weight h (zmodToCircle q (p.1 + p.2)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (F_nonneg h _))
          (F_nonneg h _)) (F_nonneg h _)
      calc ((1 / ((Nat.totient (den q p.1) : ℝ) *
              (Nat.totient (den q p.2) : ℝ))) *
            F_weight h (zmodToCircle q p.1) *
            F_weight h (zmodToCircle q p.2)) *
            F_weight h (zmodToCircle q (p.1 + p.2)) *
            rho q (-(p.1 + p.2))
          ≤ ((1 / ((Nat.totient (den q p.1) : ℝ) *
              (Nat.totient (den q p.2) : ℝ))) *
            F_weight h (zmodToCircle q p.1) *
            F_weight h (zmodToCircle q p.2)) *
            F_weight h (zmodToCircle q (p.1 + p.2)) *
            (P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12) /
              (Nat.totient (den q (-(p.1 + p.2))) : ℝ)) :=
            mul_le_mul_of_nonneg_left hrho hBFnonneg
        _ = (P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12)) *
              distinctFour_pairWeight q h p := by
            unfold distinctFour_pairWeight
            rw [show F_weight h (zmodToCircle q (p.1 + p.2))
                = F_weight h (zmodToCircle q (-(p.1 + p.2))) by
              rw [distinctFour_zmodToCircle_neg, F_neg]]
            ring
    calc (∑ p ∈ distinctFour_pairSet q h,
          ((1 / ((Nat.totient (den q p.1) : ℝ) *
              (Nat.totient (den q p.2) : ℝ))) *
            F_weight h (zmodToCircle q p.1) *
            F_weight h (zmodToCircle q p.2)) *
            F_weight h (zmodToCircle q (p.1 + p.2)) *
            rho q (-(p.1 + p.2)))
        ≤ ∑ p ∈ distinctFour_pairSet q h,
            (P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12)) *
              distinctFour_pairWeight q h p :=
          Finset.sum_le_sum htermwise
      _ = (P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12)) *
            ∑ p ∈ distinctFour_pairSet q h, distinctFour_pairWeight q h p :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12)) *
            U3_flat h (16 * (h : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left
            (distinctFour_pairSum_le_U3flat hqsf hh) hconst_nonneg
  have hU3 : U3_flat h (16 * (h : ℝ) ^ 6)
      ≤ C_U * (h : ℝ) * (Real.log (2 * (16 * (h : ℝ) ^ 6))) ^ 16 := by
    apply hC_U_spec h hh
    have h6 : (1 : ℝ) ≤ (h : ℝ) ^ 6 := one_le_pow₀ hh1
    linarith
  -- combine the three factors
  have hmain : distinctFour_solSum q h (distinctFour_caseIIb q h)
      ≤ 8 * (3 + Real.log h) * (P q) ^ 2 *
          ((P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12)) *
            (C_U * (h : ℝ) * (Real.log (2 * (16 * (h : ℝ) ^ 6))) ^ 16)) := by
    calc distinctFour_solSum q h (distinctFour_caseIIb q h)
        ≤ ∑ z ∈ distinctFour_iibSet q h, distinctFour_iibWeight q h z :=
          distinctFour_solSum_caseIIb_le_iibSum hqsf
      _ ≤ 8 * (3 + Real.log h) *
            (∑ g' ∈ q.divisors.filter (fun g' => h ≤ g'),
              (g' : ℝ) / (Nat.totient g' : ℝ) ^ 2) *
            ∑ p ∈ distinctFour_pairSet q h,
              ((1 / ((Nat.totient (den q p.1) : ℝ) *
                  (Nat.totient (den q p.2) : ℝ))) *
                F_weight h (zmodToCircle q p.1) *
                F_weight h (zmodToCircle q p.2)) *
                F_weight h (zmodToCircle q (p.1 + p.2)) *
                rho q (-(p.1 + p.2)) :=
          distinctFour_iibSum_le hh
      _ ≤ 8 * (3 + Real.log h) * (P q) ^ 2 *
            ((P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12)) *
              (C_U * (h : ℝ) *
                (Real.log (2 * (16 * (h : ℝ) ^ 6))) ^ 16)) := by
          have hpair' : (∑ p ∈ distinctFour_pairSet q h,
                ((1 / ((Nat.totient (den q p.1) : ℝ) *
                    (Nat.totient (den q p.2) : ℝ))) *
                  F_weight h (zmodToCircle q p.1) *
                  F_weight h (zmodToCircle q p.2)) *
                  F_weight h (zmodToCircle q (p.1 + p.2)) *
                  rho q (-(p.1 + p.2)))
              ≤ (P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12)) *
                  (C_U * (h : ℝ) *
                    (Real.log (2 * (16 * (h : ℝ) ^ 6))) ^ 16) :=
            le_trans hpair (mul_le_mul_of_nonneg_left hU3 hconst_nonneg)
          have h8 : (0 : ℝ) ≤ 8 * (3 + Real.log h) := by linarith
          have hpsum_nonneg : 0 ≤ ∑ p ∈ distinctFour_pairSet q h,
              ((1 / ((Nat.totient (den q p.1) : ℝ) *
                  (Nat.totient (den q p.2) : ℝ))) *
                F_weight h (zmodToCircle q p.1) *
                F_weight h (zmodToCircle q p.2)) *
                F_weight h (zmodToCircle q (p.1 + p.2)) *
                rho q (-(p.1 + p.2)) := by
            apply Finset.sum_nonneg
            intro p _
            have hrho_nonneg : 0 ≤ rho q (-(p.1 + p.2)) := by
              unfold rho
              apply Finset.sum_nonneg
              intro u₁ _
              apply Finset.sum_nonneg
              intro u₂ _
              positivity
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              (by positivity) (F_nonneg h _)) (F_nonneg h _))
              (F_nonneg h _)) hrho_nonneg
          exact mul_le_mul (mul_le_mul_of_nonneg_left hg'sum h8) hpair'
            hpsum_nonneg (mul_nonneg h8 (by positivity))
  refine le_trans hmain ?_
  -- absorb logarithms and the `omega` factor into `h ^ ε`
  have hlogfactor : (3 + Real.log (h : ℝ)) *
        (Real.log (2 * (16 * (h : ℝ) ^ 6))) ^ 16
      ≤ 3 * 31 ^ 16 * C_log * (h : ℝ) ^ (ε / 2) := by
    have hlogarg_eq : Real.log (2 * (16 * (h : ℝ) ^ 6))
        = Real.log 32 + 6 * Real.log (h : ℝ) := by
      rw [show 2 * (16 * (h : ℝ) ^ 6) = 32 * (h : ℝ) ^ 6 by ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      ring
    have hlog32 : Real.log (32 : ℝ) ≤ 31 :=
      le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
    have hlogarg_le : Real.log (2 * (16 * (h : ℝ) ^ 6))
        ≤ 31 * (1 + Real.log (h : ℝ)) := by
      rw [hlogarg_eq]
      linarith
    have hlogarg_nonneg : 0 ≤ Real.log (2 * (16 * (h : ℝ) ^ 6)) := by
      apply Real.log_nonneg
      have h6 : (1 : ℝ) ≤ (h : ℝ) ^ 6 := one_le_pow₀ hh1
      linarith
    calc (3 + Real.log (h : ℝ)) *
          (Real.log (2 * (16 * (h : ℝ) ^ 6))) ^ 16
        ≤ (3 * (1 + Real.log (h : ℝ))) *
            (31 * (1 + Real.log (h : ℝ))) ^ 16 :=
          mul_le_mul (by linarith)
            (pow_le_pow_left₀ hlogarg_nonneg hlogarg_le 16)
            (by positivity) (by linarith)
      _ = 3 * 31 ^ 16 * (1 + Real.log (h : ℝ)) ^ 17 := by ring
      _ ≤ 3 * 31 ^ 16 * (C_log * (h : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left (hC_log_spec h hh) (by positivity)
      _ = 3 * 31 ^ 16 * C_log * (h : ℝ) ^ (ε / 2) := by ring
  have hrpow16 : (16 * (h : ℝ) ^ 6) ^ (ε / 12)
      = (16 : ℝ) ^ (ε / 12) * (h : ℝ) ^ (ε / 2) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (h : ℝ) 6, ← Real.rpow_mul hhpos.le]
    congr 1
    push_cast
    ring
  calc 8 * (3 + Real.log h) * (P q) ^ 2 *
        ((P q * C_ω * (16 * (h : ℝ) ^ 6) ^ (ε / 12)) *
          (C_U * (h : ℝ) * (Real.log (2 * (16 * (h : ℝ) ^ 6))) ^ 16))
      = (8 * C_U * C_ω * (16 : ℝ) ^ (ε / 12)) *
          ((3 + Real.log (h : ℝ)) *
            (Real.log (2 * (16 * (h : ℝ) ^ 6))) ^ 16) *
          (h : ℝ) ^ (ε / 2) * (h : ℝ) * (P q) ^ 3 := by
        rw [hrpow16]
        ring
    _ ≤ (8 * C_U * C_ω * (16 : ℝ) ^ (ε / 12)) *
          (3 * 31 ^ 16 * C_log * (h : ℝ) ^ (ε / 2)) *
          (h : ℝ) ^ (ε / 2) * (h : ℝ) * (P q) ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (P_nonneg q) 3)
        apply mul_le_mul_of_nonneg_right _ hhpos.le
        apply mul_le_mul_of_nonneg_right _
          (Real.rpow_nonneg hhpos.le _)
        exact mul_le_mul_of_nonneg_left hlogfactor (by positivity)
    _ = (8 * (3 * 31 ^ 16) * C_U * C_ω * (16 : ℝ) ^ (ε / 12) * C_log) *
          (h : ℝ) ^ (1 + ε) * (P q) ^ 3 := by
        have hpow : (h : ℝ) ^ (ε / 2) * (h : ℝ) ^ (ε / 2) * (h : ℝ)
            = (h : ℝ) ^ (1 + ε) := by
          rw [show (1 : ℝ) + ε = ε / 2 + ε / 2 + 1 by ring,
            Real.rpow_add hhpos, Real.rpow_add hhpos, Real.rpow_one]
        calc (8 * C_U * C_ω * (16 : ℝ) ^ (ε / 12)) *
              (3 * 31 ^ 16 * C_log * (h : ℝ) ^ (ε / 2)) *
              (h : ℝ) ^ (ε / 2) * (h : ℝ) * (P q) ^ 3
            = (8 * (3 * 31 ^ 16) * C_U * C_ω * (16 : ℝ) ^ (ε / 12) *
                C_log) *
                ((h : ℝ) ^ (ε / 2) * (h : ℝ) ^ (ε / 2) * (h : ℝ)) *
                (P q) ^ 3 := by ring
          _ = (8 * (3 * 31 ^ 16) * C_U * C_ω * (16 : ℝ) ^ (ε / 12) *
                C_log) * (h : ℝ) ^ (1 + ε) * (P q) ^ 3 := by
              rw [hpow]


/-! ## Case IIc: `g < h` and `g' < h` -/

private theorem distinctFour_iic_log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith [h1]

private theorem distinctFour_iic_log_pow_le (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → (1 + Real.log (h : ℝ)) ^ A ≤ C * (h : ℝ) ^ ε := by
  set δ : ℝ := ε / ((A : ℝ) + 1) with hδ_def
  have hA1 : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hA1
  have hδA : δ * (A : ℝ) ≤ ε := by
    rw [hδ_def, div_mul_eq_mul_div, div_le_iff₀ hA1]
    have hA : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    nlinarith [hε]
  refine ⟨(1 + δ⁻¹) ^ A, pow_pos (by positivity) A, ?_⟩
  intro h hh
  have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by linarith
  have hhpos : (0 : ℝ) < (h : ℝ) := by linarith
  have hlog_nonneg : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg hh1
  have hlog_le : Real.log (h : ℝ) ≤ δ⁻¹ * (h : ℝ) ^ δ := by
    have := distinctFour_iic_log_le_rpow_div hhpos hδ
    rwa [div_eq_inv_mul] at this
  have hone_le : (1 : ℝ) ≤ (h : ℝ) ^ δ := by
    have := Real.rpow_le_rpow zero_le_one hh1 hδ.le
    rwa [Real.one_rpow] at this
  have hbound : 1 + Real.log (h : ℝ) ≤ (1 + δ⁻¹) * (h : ℝ) ^ δ := by
    have hexp : (1 + δ⁻¹) * (h : ℝ) ^ δ = (h : ℝ) ^ δ + δ⁻¹ * (h : ℝ) ^ δ := by ring
    rw [hexp]
    linarith [hlog_le, hone_le]
  calc (1 + Real.log (h : ℝ)) ^ A
      ≤ ((1 + δ⁻¹) * (h : ℝ) ^ δ) ^ A :=
        pow_le_pow_left₀ (by linarith [hlog_nonneg]) hbound A
    _ = (1 + δ⁻¹) ^ A * ((h : ℝ) ^ δ) ^ A := mul_pow _ _ _
    _ = (1 + δ⁻¹) ^ A * (h : ℝ) ^ (δ * (A : ℝ)) := by
        have key : ((h : ℝ) ^ δ) ^ A = (h : ℝ) ^ (δ * (A : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hhpos.le]
        rw [key]
    _ ≤ (1 + δ⁻¹) ^ A * (h : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hh1 hδA)
          (pow_nonneg (by positivity) A)

/-- `λ(denVec x) ≤ P(q)^4 / ∏ den x_i`. -/
private theorem distinctFour_iic_lambda_le {q : ℕ} [NeZero q] (hqsf : Squarefree q)
    {x : Fin 4 → ZMod q} (hx : x ∈ distinctFour_solSet q) :
    lambda_vec (distinctFour_denVec q x)
      ≤ (P q) ^ 4 / ∏ i, (den q (x i) : ℝ) := by
  have hxmem := distinctFour_mem_solSet.mp hx
  have hdenpos : ∀ i, (0 : ℝ) < den q (x i) := by
    intro i
    exact_mod_cast (by have := hxmem.2.2 i; omega : 0 < den q (x i))
  have hterm : ∀ i, (1 : ℝ) / Nat.totient (den q (x i))
      ≤ P q / den q (x i) := by
    intro i
    have hP : P (den q (x i)) ≤ P q := P_le_of_dvd hqsf (den_dvd q (x i))
    unfold P at hP ⊢
    rw [le_div_iff₀ (hdenpos i)]
    have heq : (1 : ℝ) / Nat.totient (den q (x i)) * den q (x i)
        = den q (x i) / Nat.totient (den q (x i)) := by ring
    rw [heq]
    exact hP
  unfold lambda_vec distinctFour_denVec
  calc ∏ i, (1 : ℝ) / Nat.totient (den q (x i))
      ≤ ∏ i, P q / den q (x i) := by
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          exact hterm i
    _ = (P q) ^ 4 / ∏ i, (den q (x i) : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]

/-- In case IIc every denominator is `< 4h^3`. -/
private theorem distinctFour_iic_den_lt {q h : ℕ} [NeZero q] (hqsf : Squarefree q)
    {x : Fin 4 → ZMod q} (hx : x ∈ distinctFour_solSet q)
    (hIIc : distinctFour_caseIIc q h (distinctFour_denVec q x)) (i : Fin 4) :
    den q (x i) < 4 * h ^ 3 := by
  obtain ⟨hpart, hg, hg'⟩ := hIIc
  have hxmem := distinctFour_mem_solSet.mp hx
  have hadm : Admissible (distinctFour_denVec q x) :=
    distinctFour_admissible_denVec_of_mem_solSet hqsf hx
  have hqvecpos : ∀ j, 0 < distinctFour_denVec q x j := by
    intro j
    show 0 < den q (x j)
    have := hxmem.2.2 j
    omega
  have hfact : distinctFour_denVec q x i
      = distinctFour_pairG q (distinctFour_denVec q x) i
        * distinctFour_uOf q (distinctFour_denVec q x) i :=
    distinctFour_qvec_eq_pairG_mul_uOf (NeZero.ne q) hqsf
      (fun j => den_dvd q (x j)) hqvecpos hadm i
  have hu : distinctFour_uOf q (distinctFour_denVec q x) i < 4 * h ^ 2 :=
    distinctFour_uOf_lt hqsf hqvecpos hpart i
  have hpair : distinctFour_pairG q (distinctFour_denVec q x) i < h := by
    fin_cases i
    · show distinctFour_pairG q (distinctFour_denVec q x) 0 < h
      rw [distinctFour_pairG_zero]; exact hg
    · show distinctFour_pairG q (distinctFour_denVec q x) 1 < h
      rw [distinctFour_pairG_one]; exact hg
    · show distinctFour_pairG q (distinctFour_denVec q x) 2 < h
      rw [distinctFour_pairG_two]; exact hg'
    · show distinctFour_pairG q (distinctFour_denVec q x) 3 < h
      rw [distinctFour_pairG_three]; exact hg'
  have hdeneq : den q (x i) = distinctFour_denVec q x i := rfl
  rw [hdeneq, hfact]
  have h1 : (distinctFour_pairG q (distinctFour_denVec q x) i : ℝ)
      * distinctFour_uOf q (distinctFour_denVec q x) i < 4 * (h : ℝ) ^ 3 := by
    have hp : (0 : ℝ) ≤ distinctFour_pairG q (distinctFour_denVec q x) i := by
      positivity
    have hpr : (distinctFour_pairG q (distinctFour_denVec q x) i : ℝ) < h := by
      exact_mod_cast hpair
    have hur : (distinctFour_uOf q (distinctFour_denVec q x) i : ℝ)
        < 4 * (h : ℝ) ^ 2 := by
      have : (distinctFour_uOf q (distinctFour_denVec q x) i : ℝ)
          < ((4 * h ^ 2 : ℕ) : ℝ) := by exact_mod_cast hu
      push_cast at this
      exact this
    have hhpos : (0 : ℝ) < h := by
      have : 0 < h := by
        by_contra hc
        push Not at hc
        interval_cases h
        simp at hg
      exact_mod_cast this
    nlinarith [hp, hpr, hur, hhpos,
      mul_pos hhpos hhpos, sq_nonneg (h : ℝ)]
  have h2 : ((distinctFour_pairG q (distinctFour_denVec q x) i
      * distinctFour_uOf q (distinctFour_denVec q x) i : ℕ) : ℝ)
      < ((4 * h ^ 3 : ℕ) : ℝ) := by
    push_cast
    push_cast at h1
    linarith [h1]
  exact_mod_cast h2

/-- The fractions `rep(x_i) / den(x_i)` of the signed representatives sum to an integer `s` with `|s| ≤ 2`. -/
private theorem distinctFour_iic_rep_sum_int {q : ℕ} [NeZero q]
    {x : Fin 4 → ZMod q} (hx : x ∈ distinctFour_solSet q) :
    ∃ s : ℤ, (∑ i, (distinctFour_rep q (x i) : ℚ) / den q (x i)) = s ∧
      |(s : ℝ)| ≤ ∑ i, |(distinctFour_rep q (x i) : ℝ)| / den q (x i) ∧
      |(s : ℝ)| ≤ 2 := by
  have hxmem := distinctFour_mem_solSet.mp hx
  obtain ⟨hsum, -, hgt⟩ := hxmem
  have hk : ∀ i, ∃ k : ℤ, (distinctFour_rep q (x i) : ℚ) / den q (x i)
      = (x i).val / q + k := fun i => distinctFour_rep_rat (x i)
  choose k hk using hk
  have hdvd : q ∣ ∑ i, (x i).val := by
    have h1 : ((∑ i, (x i).val : ℕ) : ZMod q) = 0 := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      exact hsum
    have h2 : (((∑ i, (x i).val : ℕ) : ℤ) : ZMod q) = 0 := by
      exact_mod_cast h1
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
    exact_mod_cast h3
  obtain ⟨t, ht⟩ := hdvd
  have hsumq : (∑ i, (distinctFour_rep q (x i) : ℚ) / den q (x i))
      = (((t : ℤ) + ∑ i, k i : ℤ) : ℚ) := by
    calc (∑ i, (distinctFour_rep q (x i) : ℚ) / den q (x i))
        = (∑ i, ((x i).val : ℚ)) / q + ∑ i, (k i : ℚ) := by
          rw [Finset.sum_congr rfl (g := fun i => ((x i).val : ℚ) / q + k i)
            (fun i _ => hk i), Finset.sum_add_distrib, ← Finset.sum_div]
      _ = (t : ℚ) + ∑ i, (k i : ℚ) := by
          congr 1
          have htq : (∑ i, ((x i).val : ℚ)) = (q : ℚ) * (t : ℚ) := by
            exact_mod_cast ht
          rw [htq]
          exact mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne q)
      _ = (((t : ℤ) + ∑ i, k i : ℤ) : ℚ) := by
          push_cast
          ring
  refine ⟨(t : ℤ) + ∑ i, k i, hsumq, ?_, ?_⟩
  · have hcast : (((t : ℤ) + ∑ i, k i : ℤ) : ℝ)
        = ∑ i, (distinctFour_rep q (x i) : ℝ) / den q (x i) := by
      have h1 := congrArg (fun z : ℚ => (z : ℝ)) hsumq
      push_cast at h1 ⊢
      exact h1.symm
    rw [hcast]
    calc |∑ i, (distinctFour_rep q (x i) : ℝ) / den q (x i)|
        ≤ ∑ i, |(distinctFour_rep q (x i) : ℝ) / den q (x i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |(distinctFour_rep q (x i) : ℝ)| / den q (x i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ den q (x i))]
  · have hcast : (((t : ℤ) + ∑ i, k i : ℤ) : ℝ)
        = ∑ i, (distinctFour_rep q (x i) : ℝ) / den q (x i) := by
      have h1 := congrArg (fun z : ℚ => (z : ℝ)) hsumq
      push_cast at h1 ⊢
      exact h1.symm
    rw [hcast]
    calc |∑ i, (distinctFour_rep q (x i) : ℝ) / den q (x i)|
        ≤ ∑ i, |(distinctFour_rep q (x i) : ℝ) / den q (x i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 4, (1 : ℝ) / 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hdenpos : (0 : ℝ) < den q (x i) := by
            exact_mod_cast (by have := hgt i; omega : 0 < den q (x i))
          rw [abs_div, abs_of_nonneg hdenpos.le, div_le_iff₀ hdenpos]
          have h1 := distinctFour_rep_abs_le (x i)
          linarith [h1]
      _ = 2 := by norm_num [Finset.sum_const, Finset.card_univ]

/-- Dyadic shell expansion of `∏ F(x_i)` for a single solution. -/
private theorem distinctFour_iic_prodF_le {q h : ℕ} [NeZero q] (hh : 2 ≤ h)
    {x : Fin 4 → ZMod q} (hx : x ∈ distinctFour_solSet q) :
    (∏ i, F_weight h (zmodToCircle q (x i)))
      ≤ 16 * ∑ jvec ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h)),
          (∏ i, (2 : ℝ) ^ (jvec i)) *
            (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)
             then 1 else 0) := by
  classical
  have hxmem := distinctFour_mem_solSet.mp hx
  have hxne : ∀ i, x i ≠ 0 := by
    intro i hi
    have h1 : den q (x i) = 1 := (den_eq_one_iff_eq_zero (x i)).mpr hi
    have := hxmem.2.2 i
    omega
  calc (∏ i, F_weight h (zmodToCircle q (x i)))
      ≤ ∏ i, ∑ j ∈ Finset.Icc 1 (distinctFour_J h),
          (if normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ j
           then (2 : ℝ) ^ (j + 1) else 0) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact F_nonneg h _
        · intro i _
          exact distinctFour_F_dyadic hh (hxne i)
    _ = ∑ jvec ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h)),
          ∏ i, (if normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)
                then (2 : ℝ) ^ (jvec i + 1) else 0) :=
        Finset.prod_univ_sum _ _
    _ = 16 * ∑ jvec ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 (distinctFour_J h)),
          (∏ i, (2 : ℝ) ^ (jvec i)) *
            (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)
             then 1 else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro jvec _
        by_cases hall : ∀ i, normCircle (zmodToCircle q (x i))
            ≤ 1 / (2 : ℝ) ^ (jvec i)
        · rw [if_pos hall, mul_one]
          have hprod : (∏ i, (if normCircle (zmodToCircle q (x i))
                  ≤ 1 / (2 : ℝ) ^ (jvec i) then (2 : ℝ) ^ (jvec i + 1) else 0))
              = ∏ i, (2 : ℝ) ^ (jvec i + 1) := by
            apply Finset.prod_congr rfl
            intro i _
            rw [if_pos (hall i)]
          rw [hprod]
          have h2 : (∏ i : Fin 4, (2 : ℝ) ^ (jvec i + 1))
              = 16 * ∏ i, (2 : ℝ) ^ (jvec i) := by
            rw [Finset.prod_congr rfl (g := fun i => 2 * (2 : ℝ) ^ (jvec i))
              (fun i _ => by rw [pow_succ'])]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin]
            norm_num
          exact h2
        · rw [if_neg hall, mul_zero, mul_zero]
          obtain ⟨i, hi⟩ := not_forall.mp hall
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          rw [if_neg hi]

/-- Count of IIc solutions in one dyadic shell/block, from the bound `hfrac`
for four fractions (`thm_fractions` supplies it in `distinctFour_caseIIc_bound`).
The numerator at a minimal-shell coordinate `k` is shifted only when `r_k ≤ 4`
(otherwise the integer sum is `0`); its bound is then `3 Q_k` in place of `Q_k / r_k`. -/
private theorem distinctFour_iic_count_le {q h : ℕ} [NeZero q] (hqsf : Squarefree q)
    (hh : 2 ≤ h) {jvec tvec : Fin 4 → ℕ}
    (hj : ∀ i, 1 ≤ jvec i ∧ jvec i ≤ distinctFour_J h)
    (ht : ∀ i, 1 ≤ tvec i)
    {Cfrac δ : ℝ} (hCfrac : 0 < Cfrac) (hδ : 0 < δ)
    (hfrac : ∀ (nvec Qvec : Fin 4 → ℝ),
      (∀ i, 1 ≤ nvec i) → (∀ i, 1 ≤ Qvec i) →
      ({p : (Fin 4 → ℤ) × (Fin 4 → ℕ) |
          (∀ i, 0 < |(p.1 i : ℝ)| ∧ |(p.1 i : ℝ)| ≤ nvec i) ∧
          (∀ i, 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i) ∧
          (∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
          (∀ i j : Fin 4, i ≠ j →
            (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0)}.ncard : ℝ) ≤
        Cfrac * (Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 4 => Qvec i * ∏ j ∈ Finset.univ.erase i, nvec j)) ^ (1 + δ)) :
    (((distinctFour_solSet q).filter
        (fun x => distinctFour_caseIIc q h (distinctFour_denVec q x)) |>.filter
        (fun x => ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)) |>.filter
        (fun x => (fun i => Nat.log 2 (den q (x i))) = tvec)).card : ℝ)
      ≤ Cfrac * (1728 * (∏ i, (2 : ℝ) ^ (tvec i + 1)) * (2 * h)
          / (∏ i, (2 : ℝ) ^ (jvec i)))
        * (1728 * (∏ i, (2 : ℝ) ^ (tvec i + 1)) * (2 * h)
          / (∏ i, (2 : ℝ) ^ (jvec i))) ^ δ := by
  classical
  set r : Fin 4 → ℝ := fun i => (2 : ℝ) ^ (jvec i) with hrdef
  set Q : Fin 4 → ℝ := fun i => (2 : ℝ) ^ (tvec i + 1) with hQdef
  obtain ⟨k, -, hkmin⟩ := Finset.exists_min_image Finset.univ jvec Finset.univ_nonempty
  have hkmin' : ∀ i, jvec k ≤ jvec i := fun i => hkmin i (Finset.mem_univ i)
  set nvec : Fin 4 → ℝ := fun i => if i = k ∧ r k ≤ 4 then 3 * Q i else Q i / r i with hndef
  set S := ((distinctFour_solSet q).filter
        (fun x => distinctFour_caseIIc q h (distinctFour_denVec q x)) |>.filter
        (fun x => ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)) |>.filter
        (fun x => (fun i => Nat.log 2 (den q (x i))) = tvec)) with hSdef
  set boundB : ℝ := 1728 * (∏ i, Q i) * (2 * h) / (∏ i, r i) with hBdef
  have hrpos : ∀ i, 0 < r i := fun i => by positivity
  have hQpos : ∀ i, 0 < Q i := fun i => by positivity
  have hrge : ∀ i, 2 ≤ r i := by
    intro i
    show (2 : ℝ) ≤ 2 ^ (jvec i)
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (jvec i) := pow_le_pow_right₀ (by norm_num) (hj i).1
  have hrle2h : ∀ i, r i ≤ 2 * h := by
    intro i
    obtain ⟨-, -, hJlt⟩ := distinctFour_J_spec hh
    have h1 : r i ≤ (2 : ℝ) ^ (distinctFour_J h) :=
      pow_le_pow_right₀ (by norm_num) (hj i).2
    have h2 : ((2 ^ distinctFour_J h : ℕ) : ℝ) < 2 * h := by exact_mod_cast hJlt
    have h3 : (2 : ℝ) ^ (distinctFour_J h) < 2 * h := by
      push_cast at h2
      exact h2
    exact le_trans h1 h3.le
  have hQge : ∀ i, 4 ≤ Q i := by
    intro i
    show (4 : ℝ) ≤ 2 ^ (tvec i + 1)
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (tvec i + 1) := pow_le_pow_right₀ (by norm_num) (by have := ht i; omega)
  have hboundB_nonneg : 0 ≤ boundB := by
    rw [hBdef]
    apply div_nonneg _ (Finset.prod_nonneg (fun i _ => (hrpos i).le))
    positivity
  -- per-solution facts
  have hxSol : ∀ x ∈ S, x ∈ distinctFour_solSet q := by
    intro x hx
    rw [hSdef, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hx
    exact hx.1.1.1
  have hshell : ∀ x ∈ S, ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / r i := by
    intro x hx i
    rw [hSdef, Finset.mem_filter, Finset.mem_filter] at hx
    exact hx.1.2 i
  have hblock : ∀ x ∈ S, ∀ i, Nat.log 2 (den q (x i)) = tvec i := by
    intro x hx i
    rw [hSdef, Finset.mem_filter] at hx
    exact congrFun hx.2 i
  have hdenQ : ∀ x ∈ S, ∀ i, (den q (x i) : ℝ) < Q i ∧ Q i / 2 ≤ den q (x i)
      ∧ 1 < den q (x i) ∧ x i ≠ 0 := by
    intro x hx i
    have hxmem := distinctFour_mem_solSet.mp (hxSol x hx)
    have hgt := hxmem.2.2 i
    have hxne : x i ≠ 0 := by
      intro hi
      have h1 : den q (x i) = 1 := (den_eq_one_iff_eq_zero (x i)).mpr hi
      omega
    refine ⟨?_, ?_, hgt, hxne⟩
    · have h1 : den q (x i) < 2 ^ (Nat.log 2 (den q (x i)) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      rw [hblock x hx i] at h1
      have h2 : ((den q (x i) : ℕ) : ℝ) < ((2 ^ (tvec i + 1) : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h2
      exact h2
    · have h1 : 2 ^ (Nat.log 2 (den q (x i))) ≤ den q (x i) :=
        Nat.pow_log_le_self 2 (by omega)
      rw [hblock x hx i] at h1
      have h2 : ((2 ^ (tvec i) : ℕ) : ℝ) ≤ (den q (x i) : ℝ) := by
        exact_mod_cast h1
      push_cast at h2
      have hQ2 : Q i / 2 = (2 : ℝ) ^ (tvec i) := by
        show (2 : ℝ) ^ (tvec i + 1) / 2 = (2 : ℝ) ^ (tvec i)
        rw [pow_succ]
        ring
      rw [hQ2]
      exact h2
  have hrep_le : ∀ x ∈ S, ∀ i,
      |(distinctFour_rep q (x i) : ℝ)| ≤ Q i / r i ∧
      |(distinctFour_rep q (x i) : ℝ)| / den q (x i) ≤ 1 / r i := by
    intro x hx i
    have hdenpos : (0 : ℝ) < den q (x i) := by
      exact_mod_cast (by have := (hdenQ x hx i).2.2.1; omega : 0 < den q (x i))
    have hnorm := distinctFour_norm_eq (x i)
    have h2 : |(distinctFour_rep q (x i) : ℝ)| / den q (x i) ≤ 1 / r i := by
      rw [← hnorm]
      exact hshell x hx i
    refine ⟨?_, h2⟩
    have h3 : |(distinctFour_rep q (x i) : ℝ)| ≤ den q (x i) / r i := by
      rw [div_le_iff₀ hdenpos] at h2
      calc |(distinctFour_rep q (x i) : ℝ)| ≤ (1 / r i) * den q (x i) := h2
        _ = den q (x i) / r i := by ring
    refine le_trans h3 ?_
    rw [div_le_div_iff₀ (hrpos i) (hrpos i)]
    nlinarith [(hdenQ x hx i).1.le, hrpos i]
  -- choice of integer shift
  have hs_exists : ∀ x : Fin 4 → ZMod q, ∃ s : ℤ, x ∈ S →
      (∑ i, (distinctFour_rep q (x i) : ℚ) / den q (x i)) = s ∧
      |(s : ℝ)| ≤ 2 ∧ |(s : ℝ)| ≤ ∑ i, 1 / r i := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨s, hsum, hle, hle2⟩ := distinctFour_iic_rep_sum_int (hxSol x hx)
      refine ⟨s, fun _ => ⟨hsum, hle2, le_trans hle ?_⟩⟩
      exact Finset.sum_le_sum (fun i _ => (hrep_le x hx i).2)
    · exact ⟨0, fun h => absurd h hx⟩
  choose sOf hsOf using hs_exists
  have hs0 : ∀ x ∈ S, 4 < r k → sOf x = 0 := by
    intro x hx hrk
    have hle := (hsOf x hx).2.2
    have hsumlt : (∑ i, 1 / r i) < 1 := by
      calc (∑ i, 1 / r i) ≤ ∑ _i : Fin 4, 1 / r k := by
            apply Finset.sum_le_sum
            intro i _
            apply one_div_le_one_div_of_le (hrpos k)
            exact pow_le_pow_right₀ (by norm_num) (hkmin' i)
        _ = 4 / r k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ < 1 := by
            rw [div_lt_one (hrpos k)]
            exact hrk
    have h1 : |(sOf x : ℝ)| < 1 := lt_of_le_of_lt hle hsumlt
    have h2 : |sOf x| < 1 := by
      have h3 : ((|sOf x| : ℤ) : ℝ) < 1 := by
        push_cast
        push_cast at h1
        exact h1
      exact_mod_cast h3
    have h3 := abs_lt.mp h2
    omega
  set avec : (Fin 4 → ZMod q) → Fin 4 → ℤ := fun x i =>
    if i = k then distinctFour_rep q (x i) - sOf x * den q (x i)
    else distinctFour_rep q (x i) with havedef
  have havec_div : ∀ x ∈ S, ∀ i,
      (avec x i : ℚ) / den q (x i)
        = (distinctFour_rep q (x i) : ℚ) / den q (x i)
          - (if i = k then (sOf x : ℚ) else 0) := by
    intro x hx i
    have hdenne : (den q (x i) : ℚ) ≠ 0 := by
      exact_mod_cast (by have := (hdenQ x hx i).2.2.1; omega : den q (x i) ≠ 0)
    by_cases hik : i = k
    · have havec_eq : avec x i
          = distinctFour_rep q (x i) - sOf x * den q (x i) := if_pos hik
      rw [havec_eq, if_pos hik]
      push_cast
      rw [sub_div, mul_div_cancel_right₀ _ hdenne]
    · have havec_eq : avec x i = distinctFour_rep q (x i) := if_neg hik
      rw [havec_eq, if_neg hik, sub_zero]
  by_cases hSempty : S = ∅
  · rw [hSempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    have h1 : (0 : ℝ) ≤ Cfrac * boundB * boundB ^ δ :=
      mul_nonneg (mul_nonneg hCfrac.le hboundB_nonneg)
        (Real.rpow_nonneg hboundB_nonneg δ)
    exact h1
  obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
  have hnvec : ∀ i, 1 ≤ nvec i := by
    intro i
    by_cases hcond : i = k ∧ r k ≤ 4
    · show 1 ≤ (if i = k ∧ r k ≤ 4 then 3 * Q i else Q i / r i)
      rw [if_pos hcond]
      have := hQge i
      linarith
    · show 1 ≤ (if i = k ∧ r k ≤ 4 then 3 * Q i else Q i / r i)
      rw [if_neg hcond]
      have hrep1 : (1 : ℝ) ≤ |(distinctFour_rep q (x0 i) : ℝ)| := by
        have h1 : 1 ≤ |distinctFour_rep q (x0 i)| :=
          Int.one_le_abs (distinctFour_rep_ne_zero (hdenQ x0 hx0 i).2.2.2)
        have h2 : ((1 : ℤ) : ℝ) ≤ ((|distinctFour_rep q (x0 i)| : ℤ) : ℝ) := by
          exact_mod_cast h1
        push_cast at h2
        exact h2
      exact le_trans hrep1 (hrep_le x0 hx0 i).1
  have hQvec : ∀ i, 1 ≤ Q i := fun i => by have := hQge i; linarith
  -- membership in the fractions set
  have hmem : ∀ x ∈ (↑S : Set (Fin 4 → ZMod q)),
      (avec x, distinctFour_denVec q x) ∈
        {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) |
          (∀ i, 0 < |(p.1 i : ℝ)| ∧ |(p.1 i : ℝ)| ≤ nvec i) ∧
          (∀ i, 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Q i) ∧
          (∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
          (∀ i j : Fin 4, i ≠ j →
            (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0)} := by
    intro x hx
    rw [Finset.mem_coe] at hx
    have hxmem := distinctFour_mem_solSet.mp (hxSol x hx)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      have hdenpos : (0 : ℝ) < den q (x i) := by
        exact_mod_cast (by have := (hdenQ x hx i).2.2.1; omega : 0 < den q (x i))
      have hrepne : distinctFour_rep q (x i) ≠ 0 :=
        distinctFour_rep_ne_zero (hdenQ x hx i).2.2.2
      have havecne : avec x i ≠ 0 := by
        by_cases hik : i = k
        · have havec_eq : avec x i
              = distinctFour_rep q (x i) - sOf x * den q (x i) := if_pos hik
          rw [havec_eq]
          intro hzero
          have hrep_eq : distinctFour_rep q (x i) = sOf x * den q (x i) :=
            eq_of_sub_eq_zero hzero
          by_cases hs : sOf x = 0
          · rw [hs] at hrep_eq
            simp at hrep_eq
            exact hrepne hrep_eq
          · have hs1 : (1 : ℝ) ≤ |(sOf x : ℝ)| := by
              have h1 : 1 ≤ |sOf x| := Int.one_le_abs hs
              have h2 : ((1 : ℤ) : ℝ) ≤ ((|sOf x| : ℤ) : ℝ) := by exact_mod_cast h1
              push_cast at h2
              exact h2
            have habs : |(distinctFour_rep q (x i) : ℝ)|
                = |(sOf x : ℝ)| * den q (x i) := by
              rw [hrep_eq]
              push_cast
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ den q (x i))]
            have hle := distinctFour_rep_abs_le (x i)
            nlinarith [habs, hle, hs1, hdenpos]
        · have havec_eq : avec x i = distinctFour_rep q (x i) := if_neg hik
          rw [havec_eq]
          exact hrepne
      refine ⟨by exact_mod_cast (abs_pos.mpr havecne), ?_⟩
      by_cases hcond : i = k ∧ r k ≤ 4
      · have hnveci : nvec i = 3 * Q i := if_pos hcond
        rw [hnveci]
        have havec_eq : avec x i
            = distinctFour_rep q (x i) - sOf x * den q (x i) := if_pos hcond.1
        rw [havec_eq]
        have hsle : |(sOf x : ℝ)| ≤ 2 := (hsOf x hx).2.1
        have hle := distinctFour_rep_abs_le (x i)
        have hdenQle : (den q (x i) : ℝ) ≤ Q i := (hdenQ x hx i).1.le
        calc |((distinctFour_rep q (x i) - sOf x * den q (x i) : ℤ) : ℝ)|
            ≤ |(distinctFour_rep q (x i) : ℝ)|
              + |(sOf x : ℝ)| * den q (x i) := by
              push_cast
              refine le_trans (abs_sub _ _) ?_
              rw [abs_mul, abs_of_nonneg hdenpos.le]
          _ ≤ den q (x i) / 2 + 2 * den q (x i) := by
              have h1 : |(sOf x : ℝ)| * den q (x i) ≤ 2 * den q (x i) :=
                mul_le_mul_of_nonneg_right hsle hdenpos.le
              linarith [hle, h1]
          _ ≤ 3 * Q i := by linarith [hdenQle, hdenpos]
      · have hnveci : nvec i = Q i / r i := if_neg hcond
        rw [hnveci]
        have havec_eq : avec x i = distinctFour_rep q (x i) := by
          by_cases hik : i = k
          · have hrk : 4 < r k := by
              by_contra hc
              push Not at hc
              exact hcond ⟨hik, hc⟩
            have havec_eq' : avec x i
                = distinctFour_rep q (x i) - sOf x * den q (x i) := if_pos hik
            rw [havec_eq', hs0 x hx hrk]
            simp
          · exact if_neg hik
        rw [havec_eq]
        exact (hrep_le x hx i).1
    · intro i
      dsimp only
      refine ⟨(hdenQ x hx i).2.2.1.le, (hdenQ x hx i).1.le⟩
    · have hsum : (∑ i, (avec x i : ℚ) / distinctFour_denVec q x i)
          = ∑ i, ((distinctFour_rep q (x i) : ℚ) / den q (x i)
              - (if i = k then (sOf x : ℚ) else 0)) :=
        Finset.sum_congr rfl (fun i _ => havec_div x hx i)
      rw [hsum, Finset.sum_sub_distrib, (hsOf x hx).1]
      have hite : (∑ i, (if i = k then (sOf x : ℚ) else 0)) = sOf x := by
        rw [Finset.sum_ite_eq' Finset.univ k (fun _ => (sOf x : ℚ))]
        simp
      rw [hite, sub_self]
    · intro i j hij hpair
      have hrep_pair : (distinctFour_rep q (x i) : ℚ) / den q (x i)
            + (distinctFour_rep q (x j) : ℚ) / den q (x j)
          = (if i = k then (sOf x : ℚ) else 0)
            + (if j = k then (sOf x : ℚ) else 0) := by
        have h1 := havec_div x hx i
        have h2 := havec_div x hx j
        have hpair' : (avec x i : ℚ) / den q (x i)
            + (avec x j : ℚ) / den q (x j) = 0 := hpair
        linarith [h1, h2, hpair']
      obtain ⟨ki, hki⟩ := distinctFour_rep_rat (x i)
      obtain ⟨kj, hkj⟩ := distinctFour_rep_rat (x j)
      have hint : ∃ m : ℤ, ((x i).val : ℚ) / q + ((x j).val : ℚ) / q = m := by
        refine ⟨(if i = k then sOf x else 0) + (if j = k then sOf x else 0)
          - ki - kj, ?_⟩
        have hite1 : (if i = k then (sOf x : ℚ) else 0)
            = ((if i = k then sOf x else 0 : ℤ) : ℚ) := by
          by_cases hcond : i = k <;> simp [hcond]
        have hite2 : (if j = k then (sOf x : ℚ) else 0)
            = ((if j = k then sOf x else 0 : ℤ) : ℚ) := by
          by_cases hcond : j = k <;> simp [hcond]
        rw [hite1, hite2] at hrep_pair
        push_cast
        linarith [hrep_pair, hki, hkj]
      obtain ⟨m, hm⟩ := hint
      have hdvd : q ∣ (x i).val + (x j).val := by
        have hq : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
        have h1 : (((x i).val + (x j).val : ℕ) : ℚ) = (q : ℚ) * m := by
          have hm' := hm
          field_simp at hm'
          push_cast
          push_cast at hm'
          linarith [hm']
        have h2 : (((x i).val + (x j).val : ℕ) : ℤ) = (q : ℤ) * m := by
          exact_mod_cast h1
        have h3 : (q : ℤ) ∣ (((x i).val + (x j).val : ℕ) : ℤ) := ⟨m, h2⟩
        exact_mod_cast h3
      have hsum0 : x i + x j = 0 := by
        have h1 : (((x i).val + (x j).val : ℕ) : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        push_cast at h1
        simp only [ZMod.natCast_zmod_val] at h1
        exact h1
      have hdeneq : den q (x j) = den q (x i) := by
        have hxj : x j = -x i := eq_neg_of_add_eq_zero_right hsum0
        rw [hxj, distinctFour_den_neg hqsf]
      exact hij (hxmem.2.1 hdeneq.symm)
  have hinj : Set.InjOn (fun x => (avec x, distinctFour_denVec q x)) (↑S) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    have hden : distinctFour_denVec q x = distinctFour_denVec q y :=
      congrArg Prod.snd hxy
    have havec : avec x = avec y := congrArg Prod.fst hxy
    funext i
    apply distinctFour_eq_of_den_rep_modEq (x := x i) (y := y i)
    · exact congrFun hden i
    · by_cases hik : i = k
      · have h1 : avec x i = avec y i := congrFun havec i
        have hdenk : den q (x i) = den q (y i) := congrFun hden i
        have hax : avec x i
            = distinctFour_rep q (x i) - sOf x * den q (x i) := if_pos hik
        have hay : avec y i
            = distinctFour_rep q (y i) - sOf y * den q (y i) := if_pos hik
        rw [hax, hay] at h1
        rw [Int.modEq_iff_dvd]
        refine ⟨sOf y - sOf x, ?_⟩
        rw [← hdenk] at h1
        push_cast
        linarith [h1]
      · have h1 : avec x i = avec y i := congrFun havec i
        have hax : avec x i = distinctFour_rep q (x i) := if_neg hik
        have hay : avec y i = distinctFour_rep q (y i) := if_neg hik
        rw [hax, hay] at h1
        rw [h1]
  have hcount := hfrac nvec Q hnvec hQvec
  have hcard_le : (S.card : ℝ)
      ≤ Cfrac * (Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 4 => Q i * ∏ j ∈ Finset.univ.erase i, nvec j)) ^ (1 + δ) := by
    have hnat : S.card ≤ {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) |
          (∀ i, 0 < |(p.1 i : ℝ)| ∧ |(p.1 i : ℝ)| ≤ nvec i) ∧
          (∀ i, 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Q i) ∧
          (∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
          (∀ i j : Fin 4, i ≠ j →
            (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0)}.ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard_of_injOn _ hmem hinj (by
        apply Set.Finite.subset
          (Finset.finite_toSet ((Fintype.piFinset
            (fun i => Finset.Icc (-⌈nvec i⌉) ⌈nvec i⌉)) ×ˢ
            (Fintype.piFinset (fun i => Finset.Icc 1 ⌈Q i⌉₊))))
        rintro p hp
        obtain ⟨hp1, hp2, -, -⟩ := hp
        rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe,
          Fintype.mem_piFinset, Fintype.mem_piFinset]
        constructor
        · intro i
          rw [Finset.mem_Icc]
          have h1 := (hp1 i).2
          have h2 : |(p.1 i : ℝ)| ≤ ⌈nvec i⌉ := le_trans h1 (Int.le_ceil _)
          constructor
          · have h3 : -(p.1 i : ℝ) ≤ nvec i := by
              have h4 := neg_abs_le (p.1 i : ℝ)
              linarith [h1]
            have h5 : -(p.1 i) ≤ ⌈nvec i⌉ := by
              rw [Int.le_ceil_iff]
              push_cast
              linarith [h3]
            omega
          · rw [Int.le_ceil_iff]
            push_cast
            have h3 := le_trans (le_abs_self (p.1 i : ℝ)) h1
            linarith [h3]
        · intro i
          rw [Finset.mem_Icc]
          refine ⟨(hp2 i).1, ?_⟩
          have hceil : Q i ≤ (⌈Q i⌉₊ : ℝ) := Nat.le_ceil _
          exact_mod_cast le_trans (hp2 i).2 hceil)
    exact le_trans (by exact_mod_cast hnat) hcount
  set B : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin 4 => Q i * ∏ j ∈ Finset.univ.erase i, nvec j) with hBdef'
  have hBpos : 0 < B := by
    refine lt_of_lt_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ 0))
    apply mul_pos (hQpos 0)
    apply Finset.prod_pos
    intro j _
    have := hnvec j
    linarith
  have hBle : B ≤ boundB := by
    rw [hBdef']
    apply Finset.sup'_le
    intro i _
    have hn_le : ∀ j, nvec j ≤ 12 * Q j / r j := by
      intro j
      by_cases hcond : j = k ∧ r k ≤ 4
      · have h1 : nvec j = 3 * Q j := if_pos hcond
        rw [h1]
        have hrj : r j ≤ 4 := by rw [hcond.1]; exact hcond.2
        rw [le_div_iff₀ (hrpos j)]
        nlinarith [hQpos j, hrj, hrpos j]
      · have h1 : nvec j = Q j / r j := if_neg hcond
        rw [h1]
        have h2 : (0 : ℝ) ≤ Q j / r j := div_nonneg (hQpos j).le (hrpos j).le
        have h3 : Q j / r j ≤ 12 * (Q j / r j) := by linarith [h2]
        have h4 : (12 : ℝ) * (Q j / r j) = 12 * Q j / r j := by ring
        linarith [h3, h4.le]
    have hprod_le : (∏ j ∈ Finset.univ.erase i, nvec j)
        ≤ ∏ j ∈ Finset.univ.erase i, 12 * Q j / r j := by
      apply Finset.prod_le_prod₀
      · intro j _
        have := hnvec j
        linarith
      · intro j _
        exact hn_le j
    have hprod_eq : (∏ j ∈ Finset.univ.erase i, 12 * Q j / r j)
        = 1728 * (∏ j ∈ Finset.univ.erase i, Q j)
          / (∏ j ∈ Finset.univ.erase i, r j) := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      norm_num
    calc Q i * ∏ j ∈ Finset.univ.erase i, nvec j
        ≤ Q i * (1728 * (∏ j ∈ Finset.univ.erase i, Q j)
            / (∏ j ∈ Finset.univ.erase i, r j)) :=
          mul_le_mul_of_nonneg_left (le_trans hprod_le (le_of_eq hprod_eq))
            (hQpos i).le
      _ = 1728 * ((∏ j, Q j) / (∏ j, r j)) * r i := by
          have hQe := Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ i)
          have hre := Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i)
          have hrei : (∏ j ∈ Finset.univ.erase i, r j) ≠ 0 := by
            apply Finset.prod_ne_zero_iff.mpr
            intro j _
            exact (hrpos j).ne'
          have hri : r i ≠ 0 := (hrpos i).ne'
          rw [← hQe, ← hre]
          field_simp
      _ ≤ 1728 * ((∏ j, Q j) / (∏ j, r j)) * (2 * h) := by
          apply mul_le_mul_of_nonneg_left (hrle2h i)
          apply mul_nonneg (by norm_num)
          exact div_nonneg (Finset.prod_nonneg (fun j _ => (hQpos j).le))
            (Finset.prod_nonneg (fun j _ => (hrpos j).le))
      _ = boundB := by
          rw [hBdef]
          ring
  have hfinal : (S.card : ℝ) ≤ Cfrac * boundB * boundB ^ δ := by
    calc (S.card : ℝ) ≤ Cfrac * B ^ (1 + δ) := hcard_le
      _ = Cfrac * (B * B ^ δ) := by
          rw [Real.rpow_add hBpos, Real.rpow_one]
      _ ≤ Cfrac * (boundB * boundB ^ δ) := by
          apply mul_le_mul_of_nonneg_left _ hCfrac.le
          exact mul_le_mul hBle
            (Real.rpow_le_rpow hBpos.le hBle hδ.le)
            (Real.rpow_nonneg hBpos.le δ) hboundB_nonneg
      _ = Cfrac * boundB * boundB ^ δ := by ring
  exact hfinal

/-- Case IIc bound: `T_c ≪_ε h^{1+ε} P(q)^4`. -/
private theorem distinctFour_caseIIc_bound (hHB : HeathBrownBound)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q h : ℕ) [NeZero q], 1 < q → Squarefree q → 2 ≤ h →
      distinctFour_solSum q h (distinctFour_caseIIc q h)
        ≤ C * (h : ℝ) ^ (1 + ε) * (P q) ^ 4 := by
  classical
  set δ : ℝ := ε / 26 with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; linarith
  obtain ⟨Cfrac, hCfrac, hfrac_all⟩ := thm_fractions hHB δ hδpos
  have hfrac : ∀ (nvec Qvec : Fin 4 → ℝ),
      (∀ i, 1 ≤ nvec i) → (∀ i, 1 ≤ Qvec i) →
      ({p : (Fin 4 → ℤ) × (Fin 4 → ℕ) |
          (∀ i, 0 < |(p.1 i : ℝ)| ∧ |(p.1 i : ℝ)| ≤ nvec i) ∧
          (∀ i, 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i) ∧
          (∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
          (∀ i j : Fin 4, i ≠ j →
            (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0)}.ncard : ℝ) ≤
        Cfrac * (Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 4 => Qvec i * ∏ j ∈ Finset.univ.erase i, nvec j)) ^ (1 + δ) := by
    intro nvec Qvec hn hQ
    exact hfrac_all nvec Qvec hn hQ
  obtain ⟨Clog, hClog, hlog⟩ := distinctFour_iic_log_pow_le 8 (by linarith : (0:ℝ) < ε / 2)
  refine ⟨884736 * Cfrac * (226492416 : ℝ) ^ δ * 65536 * Clog, ?_, ?_⟩
  · positivity
  intro q h _ hq hqsf hh
  set J : ℕ := distinctFour_J h with hJdef
  obtain ⟨hJ1, hhJ, hJlt⟩ := distinctFour_J_spec hh
  set S0 := (distinctFour_solSet q).filter
    (fun x => distinctFour_caseIIc q h (distinctFour_denVec q x)) with hS0def
  set jset := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 J) with hjsetdef
  set tset := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 (3 * J + 1)) with htsetdef
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hPnonneg : 0 ≤ (P q) ^ 4 := pow_nonneg (P_nonneg q) 4
  -- Step 2: lambda sum over a shell, grouped by dyadic block
  have hstep2 : ∀ jvec ∈ jset,
      (∑ x ∈ S0.filter
          (fun x => ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)),
        lambda_vec (distinctFour_denVec q x))
      ≤ ∑ tvec ∈ tset, (16 * (P q) ^ 4 / ∏ i, (2 : ℝ) ^ (tvec i + 1)) *
          (((S0.filter
            (fun x => ∀ i, normCircle (zmodToCircle q (x i))
              ≤ 1 / (2 : ℝ) ^ (jvec i))).filter
            (fun x => (fun i => Nat.log 2 (den q (x i))) = tvec)).card : ℝ) := by
    intro jvec _
    set Sj := S0.filter
      (fun x => ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)) with hSjdef
    have hxSol : ∀ x ∈ Sj, x ∈ distinctFour_solSet q := by
      intro x hx
      rw [hSjdef, Finset.mem_filter, hS0def, Finset.mem_filter] at hx
      exact hx.1.1
    have hxIIc : ∀ x ∈ Sj, distinctFour_caseIIc q h (distinctFour_denVec q x) := by
      intro x hx
      rw [hSjdef, Finset.mem_filter, hS0def, Finset.mem_filter] at hx
      exact hx.1.2
    have hlambda_block : ∀ x ∈ Sj,
        lambda_vec (distinctFour_denVec q x)
          ≤ 16 * (P q) ^ 4 / ∏ i, (2 : ℝ) ^ (Nat.log 2 (den q (x i)) + 1) := by
      intro x hx
      have hxmem := distinctFour_mem_solSet.mp (hxSol x hx)
      have hdenpos : ∀ i, (0 : ℝ) < den q (x i) := by
        intro i
        exact_mod_cast (by have := hxmem.2.2 i; omega : 0 < den q (x i))
      have hprodQ_le : (∏ i, (2 : ℝ) ^ (Nat.log 2 (den q (x i)) + 1))
          ≤ 16 * ∏ i, (den q (x i) : ℝ) := by
        calc (∏ i, (2 : ℝ) ^ (Nat.log 2 (den q (x i)) + 1))
            ≤ ∏ i, 2 * (den q (x i) : ℝ) := by
              apply Finset.prod_le_prod₀
              · intro i _
                positivity
              · intro i _
                have h1 : 2 ^ (Nat.log 2 (den q (x i))) ≤ den q (x i) :=
                  Nat.pow_log_le_self 2 (by have := hxmem.2.2 i; omega)
                have h2 : ((2 ^ (Nat.log 2 (den q (x i))) : ℕ) : ℝ)
                    ≤ (den q (x i) : ℝ) := by exact_mod_cast h1
                push_cast at h2
                rw [pow_succ]
                linarith [h2]
          _ = 16 * ∏ i, (den q (x i) : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin]
              norm_num
      refine le_trans (distinctFour_iic_lambda_le hqsf (hxSol x hx)) ?_
      rw [div_le_div_iff₀ (Finset.prod_pos (fun i _ => hdenpos i))
        (Finset.prod_pos (fun i _ => by positivity))]
      have h1 := mul_le_mul_of_nonneg_left hprodQ_le hPnonneg
      nlinarith [h1]
    have hmaps : ∀ x ∈ Sj, (fun i => Nat.log 2 (den q (x i))) ∈ tset := by
      intro x hx
      rw [htsetdef, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hxmem := distinctFour_mem_solSet.mp (hxSol x hx)
      have hdenlt := distinctFour_iic_den_lt hqsf (hxSol x hx) (hxIIc x hx) i
      refine ⟨Nat.log_pos (by norm_num) (by have := hxmem.2.2 i; omega), ?_⟩
      by_contra hcon
      push Not at hcon
      have hpow1 : 2 ^ (3 * J + 2) ≤ den q (x i) :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : 3 * J + 2
          ≤ Nat.log 2 (den q (x i))))
          (Nat.pow_log_le_self 2 (by have := hxmem.2.2 i; omega))
      have hpow2 : 4 * h ^ 3 ≤ 2 ^ (3 * J + 2) := by
        have heq : (2 : ℕ) ^ (3 * J + 2) = 4 * (2 ^ J) ^ 3 := by
          rw [pow_add, mul_comm 3 J, pow_mul]
          norm_num
          ring
        rw [heq]
        have h1 : h ^ 3 ≤ (2 ^ J) ^ 3 := Nat.pow_le_pow_left hhJ 3
        omega
      omega
    calc (∑ x ∈ Sj, lambda_vec (distinctFour_denVec q x))
        ≤ ∑ x ∈ Sj, 16 * (P q) ^ 4
            / ∏ i, (2 : ℝ) ^ (Nat.log 2 (den q (x i)) + 1) :=
          Finset.sum_le_sum hlambda_block
      _ = ∑ tvec ∈ tset, ∑ x ∈ Sj.filter
            (fun x => (fun i => Nat.log 2 (den q (x i))) = tvec),
            16 * (P q) ^ 4 / ∏ i, (2 : ℝ) ^ (Nat.log 2 (den q (x i)) + 1) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ tvec ∈ tset, (16 * (P q) ^ 4 / ∏ i, (2 : ℝ) ^ (tvec i + 1)) *
            ((Sj.filter
              (fun x => (fun i => Nat.log 2 (den q (x i))) = tvec)).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro tvec _
          rw [Finset.sum_congr rfl (g := fun _ =>
              16 * (P q) ^ 4 / ∏ i, (2 : ℝ) ^ (tvec i + 1))
            (by
              intro x hx
              rw [Finset.mem_filter] at hx
              have hblock : ∀ i, Nat.log 2 (den q (x i)) = tvec i :=
                fun i => congrFun hx.2 i
              rw [Finset.prod_congr rfl (g := fun i => (2 : ℝ) ^ (tvec i + 1))
                (fun i _ => by rw [hblock i])])]
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 3: per (shell, block) term bound
  have hterm : ∀ jvec ∈ jset, ∀ tvec ∈ tset,
      16 * (∏ i, (2 : ℝ) ^ (jvec i)) *
        ((16 * (P q) ^ 4 / ∏ i, (2 : ℝ) ^ (tvec i + 1)) *
          (((S0.filter
            (fun x => ∀ i, normCircle (zmodToCircle q (x i))
              ≤ 1 / (2 : ℝ) ^ (jvec i))).filter
            (fun x => (fun i => Nat.log 2 (den q (x i))) = tvec)).card : ℝ))
      ≤ 884736 * Cfrac * (226492416 : ℝ) ^ δ * (P q) ^ 4 * (h : ℝ) ^ (1 + ε / 2) := by
    intro jvec hjvec tvec htvec
    have hj : ∀ i, 1 ≤ jvec i ∧ jvec i ≤ J := by
      intro i
      have hi := Fintype.mem_piFinset.mp hjvec i
      exact Finset.mem_Icc.mp hi
    have ht : ∀ i, 1 ≤ tvec i ∧ tvec i ≤ 3 * J + 1 := by
      intro i
      have hi := Fintype.mem_piFinset.mp htvec i
      exact Finset.mem_Icc.mp hi
    have hcount := distinctFour_iic_count_le hqsf hh hj (fun i => (ht i).1)
      hCfrac hδpos hfrac
    set R : ℝ := ∏ i, (2 : ℝ) ^ (jvec i) with hRdef
    set Qp : ℝ := ∏ i, (2 : ℝ) ^ (tvec i + 1) with hQpdef
    set boundB : ℝ := 1728 * Qp * (2 * h) / R with hBdef
    have hRpos : 0 < R := Finset.prod_pos (fun i _ => by positivity)
    have hQppos : 0 < Qp := Finset.prod_pos (fun i _ => by positivity)
    have hboundB_nonneg : 0 ≤ boundB := by
      rw [hBdef]
      positivity
    have hQp_le : Qp ≤ (32 * (h : ℝ) ^ 3) ^ 4 := by
      calc Qp ≤ ∏ _i : Fin 4, 32 * (h : ℝ) ^ 3 := by
            apply Finset.prod_le_prod₀
            · intro i _
              positivity
            · intro i _
              have h1 : (2 : ℝ) ^ (tvec i + 1) ≤ (2 : ℝ) ^ (3 * J + 2) :=
                pow_le_pow_right₀ (by norm_num) (by have := (ht i).2; omega)
              have heq : ((2 : ℕ) ^ (3 * J + 2) : ℝ) = 4 * ((2 : ℝ) ^ J) ^ 3 := by
                have heqnat : (2 : ℕ) ^ (3 * J + 2) = 4 * (2 ^ J) ^ 3 := by
                  rw [pow_add, mul_comm 3 J, pow_mul]
                  norm_num
                  ring
                have hcast := congrArg (fun n : ℕ => (n : ℝ)) heqnat
                push_cast at hcast
                exact hcast
              have h2 : (2 : ℝ) ^ (3 * J + 2) = 4 * ((2 : ℝ) ^ J) ^ 3 := by
                have h3 : (2 : ℝ) ^ (3 * J + 2) = ((2 : ℕ) ^ (3 * J + 2) : ℝ) := by
                  push_cast
                  ring
                rw [h3, heq]
              have hJh : (2 : ℝ) ^ J < 2 * h := by
                have h3 : ((2 ^ J : ℕ) : ℝ) < 2 * h := by exact_mod_cast hJlt
                push_cast at h3
                exact h3
              have h4 : ((2 : ℝ) ^ J) ^ 3 ≤ (2 * h) ^ 3 :=
                pow_le_pow_left₀ (by positivity) hJh.le 3
              nlinarith [h1, h2.le, h4]
        _ = (32 * (h : ℝ) ^ 3) ^ 4 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hRge : (16 : ℝ) ≤ R := by
      calc (16 : ℝ) = ∏ _i : Fin 4, (2 : ℝ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            norm_num
        _ ≤ R := by
            apply Finset.prod_le_prod₀
            · intro i _
              norm_num
            · intro i _
              calc (2 : ℝ) = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (jvec i) := pow_le_pow_right₀ (by norm_num) (hj i).1
    have hboundB_le : boundB ≤ 226492416 * (h : ℝ) ^ 13 := by
      calc boundB ≤ 1728 * (32 * (h : ℝ) ^ 3) ^ 4 * (2 * h) / 16 := by
            apply div_le_div₀ _ _ (by norm_num) hRge
            · positivity
            · have h1 : Qp * (2 * h) ≤ (32 * (h : ℝ) ^ 3) ^ 4 * (2 * h) :=
                mul_le_mul_of_nonneg_right hQp_le (by positivity)
              nlinarith [h1]
        _ = 226492416 * (h : ℝ) ^ 13 := by ring
    have hboundBδ : boundB ^ δ ≤ (226492416 : ℝ) ^ δ * (h : ℝ) ^ (ε / 2) := by
      calc boundB ^ δ ≤ (226492416 * (h : ℝ) ^ 13) ^ δ :=
            Real.rpow_le_rpow hboundB_nonneg hboundB_le hδpos.le
        _ = (226492416 : ℝ) ^ δ * ((h : ℝ) ^ 13) ^ δ :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (226492416 : ℝ) ^ δ * (h : ℝ) ^ (ε / 2) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hhpos.le]
            congr 1
            rw [hδdef]
            ring
    have hcoeff_nonneg : 0 ≤ 16 * R * (16 * (P q) ^ 4 / Qp) := by
      positivity
    calc 16 * R * ((16 * (P q) ^ 4 / Qp) *
          (((S0.filter
            (fun x => ∀ i, normCircle (zmodToCircle q (x i))
              ≤ 1 / (2 : ℝ) ^ (jvec i))).filter
            (fun x => (fun i => Nat.log 2 (den q (x i))) = tvec)).card : ℝ))
        ≤ 16 * R * ((16 * (P q) ^ 4 / Qp) * (Cfrac * boundB * boundB ^ δ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hcount
      _ = 884736 * Cfrac * (P q) ^ 4 * h * boundB ^ δ := by
          rw [hBdef]
          field_simp
          ring
      _ ≤ 884736 * Cfrac * (P q) ^ 4 * h
            * ((226492416 : ℝ) ^ δ * (h : ℝ) ^ (ε / 2)) := by
          apply mul_le_mul_of_nonneg_left hboundBδ
          positivity
      _ = 884736 * Cfrac * (226492416 : ℝ) ^ δ * (P q) ^ 4
            * (h : ℝ) ^ (1 + ε / 2) := by
          have hpow : (h : ℝ) * (h : ℝ) ^ (ε / 2) = (h : ℝ) ^ (1 + ε / 2) := by
            have h1 := (Real.rpow_add hhpos (1 : ℝ) (ε / 2)).symm
            rwa [Real.rpow_one] at h1
          rw [← hpow]
          ring
  -- Step 1 (the dyadic expansion, first inequality below) and assembly
  have hK_nonneg : 0 ≤ 884736 * Cfrac * (226492416 : ℝ) ^ δ * (P q) ^ 4
      * (h : ℝ) ^ (1 + ε / 2) := by positivity
  calc distinctFour_solSum q h (distinctFour_caseIIc q h)
      = ∑ x ∈ S0, distinctFour_solWeight q h x := rfl
    _ ≤ ∑ x ∈ S0, lambda_vec (distinctFour_denVec q x) *
          (16 * ∑ jvec ∈ jset, (∏ i, (2 : ℝ) ^ (jvec i)) *
            (if ∀ i, normCircle (zmodToCircle q (x i)) ≤ 1 / (2 : ℝ) ^ (jvec i)
             then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [hS0def, Finset.mem_filter] at hx
        unfold distinctFour_solWeight
        exact mul_le_mul_of_nonneg_left
          (distinctFour_iic_prodF_le hh hx.1) (distinctFour_lambda_nonneg _)
    _ = ∑ jvec ∈ jset, 16 * (∏ i, (2 : ℝ) ^ (jvec i)) *
          ∑ x ∈ S0.filter
            (fun x => ∀ i, normCircle (zmodToCircle q (x i))
              ≤ 1 / (2 : ℝ) ^ (jvec i)),
            lambda_vec (distinctFour_denVec q x) := by
        rw [Finset.sum_congr rfl (g := fun x => ∑ jvec ∈ jset,
            16 * (∏ i, (2 : ℝ) ^ (jvec i)) *
              (lambda_vec (distinctFour_denVec q x) *
                (if ∀ i, normCircle (zmodToCircle q (x i))
                    ≤ 1 / (2 : ℝ) ^ (jvec i) then 1 else 0)))
          (by
            intro x _
            rw [← mul_assoc, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro jvec _
            ring)]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro jvec _
        rw [Finset.mul_sum, Finset.sum_filter
          (fun x => ∀ i, normCircle (zmodToCircle q (x i))
            ≤ 1 / (2 : ℝ) ^ (jvec i))
          (fun x => 16 * (∏ i, (2 : ℝ) ^ (jvec i))
            * lambda_vec (distinctFour_denVec q x))]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hshell : ∀ i, normCircle (zmodToCircle q (x i))
            ≤ 1 / (2 : ℝ) ^ (jvec i)
        · rw [if_pos hshell, if_pos hshell]
          ring
        · rw [if_neg hshell, if_neg hshell]
          ring
    _ ≤ ∑ jvec ∈ jset, ∑ tvec ∈ tset,
          16 * (∏ i, (2 : ℝ) ^ (jvec i)) *
            ((16 * (P q) ^ 4 / ∏ i, (2 : ℝ) ^ (tvec i + 1)) *
              (((S0.filter
                (fun x => ∀ i, normCircle (zmodToCircle q (x i))
                  ≤ 1 / (2 : ℝ) ^ (jvec i))).filter
                (fun x => (fun i => Nat.log 2 (den q (x i))) = tvec)).card : ℝ)) := by
        apply Finset.sum_le_sum
        intro jvec hjvec
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hstep2 jvec hjvec) (by positivity)
    _ ≤ ∑ _jvec ∈ jset, ∑ _tvec ∈ tset,
          884736 * Cfrac * (226492416 : ℝ) ^ δ * (P q) ^ 4
            * (h : ℝ) ^ (1 + ε / 2) := by
        apply Finset.sum_le_sum
        intro jvec hjvec
        apply Finset.sum_le_sum
        intro tvec htvec
        exact hterm jvec hjvec tvec htvec
    _ = ((J : ℝ) ^ 4 * (3 * J + 1) ^ 4) *
          (884736 * Cfrac * (226492416 : ℝ) ^ δ * (P q) ^ 4
            * (h : ℝ) ^ (1 + ε / 2)) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hcardj : jset.card = J ^ 4 := by
          rw [hjsetdef, Fintype.card_piFinset]
          simp [Nat.card_Icc]
        have hcardt : tset.card = (3 * J + 1) ^ 4 := by
          rw [htsetdef, Fintype.card_piFinset]
          simp [Nat.card_Icc]
        rw [hcardj, hcardt]
        push_cast
        ring
    _ ≤ (256 * (J : ℝ) ^ 8) *
          (884736 * Cfrac * (226492416 : ℝ) ^ δ * (P q) ^ 4
            * (h : ℝ) ^ (1 + ε / 2)) := by
        apply mul_le_mul_of_nonneg_right _ hK_nonneg
        have hJ1r : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
        have h1 : (3 * (J : ℝ) + 1) ^ 4 ≤ (4 * J) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        have h2 : (J : ℝ) ^ 4 * (3 * J + 1) ^ 4 ≤ J ^ 4 * (4 * J) ^ 4 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        refine le_trans h2 (le_of_eq ?_)
        ring
    _ ≤ (256 * (256 * Clog * (h : ℝ) ^ (ε / 2))) *
          (884736 * Cfrac * (226492416 : ℝ) ^ δ * (P q) ^ 4
            * (h : ℝ) ^ (1 + ε / 2)) := by
        apply mul_le_mul_of_nonneg_right _ hK_nonneg
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hJle : (J : ℝ) ≤ 2 * (1 + Real.log h) := distinctFour_J_le hh
        have hlogh : 0 ≤ Real.log (h : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
        calc (J : ℝ) ^ 8 ≤ (2 * (1 + Real.log h)) ^ 8 :=
              pow_le_pow_left₀ (by positivity) hJle 8
          _ = 256 * (1 + Real.log h) ^ 8 := by ring
          _ ≤ 256 * (Clog * (h : ℝ) ^ (ε / 2)) :=
              mul_le_mul_of_nonneg_left (hlog h hh) (by norm_num)
          _ = 256 * Clog * (h : ℝ) ^ (ε / 2) := by ring
    _ = (884736 * Cfrac * (226492416 : ℝ) ^ δ * 65536 * Clog)
          * (h : ℝ) ^ (1 + ε) * (P q) ^ 4 := by
        have hpow : (h : ℝ) ^ (ε / 2) * (h : ℝ) ^ (1 + ε / 2)
            = (h : ℝ) ^ (1 + ε) := by
          rw [← Real.rpow_add hhpos]
          congr 1
          ring
        rw [← hpow]
        ring

/-! ## Main theorem -/

-- \label{prop:D}
theorem prop_D (hHB : HeathBrownBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q h : ℕ) [NeZero q], 1 < q → Squarefree q → 2 ≤ h →
        T_D q h ≤ C * (h : ℝ) ^ (1 + ε) * (P q) ^ 176 :=
  distinctFour_prop_D_of_bounds
    (fun q h _ hq1 hqsf hh => distinctFour_caseIIa_bound hq1 hqsf hh)
    (fun ε hε => distinctFour_caseIIb_bound hε)
    (fun ε hε => distinctFour_caseIIc_bound hHB hε)

end FourthMomentZ
