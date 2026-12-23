import FourthMomentZ.DistinctFour
import FourthMomentZ.Main
import Mathlib.Tactic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# `cayleyU` alignment with the paper's `U`, and `HeathBrownBound`
# derived from the cited Heath–Brown theorem (Section 5 of `fourth_moment.tex`)

## What the paper says (Section 5, `sec:four`)

Cayley's cubic surface is `x₂x₃x₄ + x₁x₃x₄ + x₁x₂x₄ + x₁x₂x₃ = 0`. It contains
nine lines: the six lines `x_i = x_j = 0` and the three lines
`x_i + x_j = x_k + x_l = 0`. Let `U` be the complement of these lines in the
surface, and

* `N(B)  = #{x ∈ ℤ⁴ : x ∈ U, x primitive, max |x_i| ≤ B}`,
* `N*(B) = #{x ∈ ℤ⁴ : x ∈ U, max |x_i| ≤ B}`.

Heath–Brown [HB] proved `B (log B)⁶ ≪ N(B) ≪ B (log B)⁶`. The paper uses the
upper bound only, in the form `N(B) ≪ B (log 2B)⁶` for `B ≥ 1` ("for bounded
`B` this is trivial, after enlarging the constant"). Since
`N*(B) = ∑_{d ≤ B} N(B/d)`, the upper bound gives (eq:HB)
`N*(B) ≪ B (log 2B)⁷` for `B ≥ 1`.

## What is proved here, and what is the exact remaining gap

* `paperU` below is the paper's `U` transcribed literally (surface, off the
  six lines `x_i = x_j = 0`, off the three lines `x_i + x_j = x_k + x_l = 0`
  for the three pair partitions). `cayleyU_iff_paperU` proves it equals
  `Defs.lean`'s `cayleyU`. Note `cayleyU` looks a priori stronger, since it
  excludes *every* vanishing pair sum `x_i + x_j = 0`, not only the three
  complementary-pair lines. The equivalence is nevertheless exact on the
  surface: the surface equation factorises as
  `(x_i + x_j)·x_k·x_l + x_i·x_j·(x_k + x_l) = 0`, so if `x_i + x_j = 0` then
  `x_i·x_j·(x_k + x_l) = 0`; with no two coordinates zero this forces
  `x_k + x_l = 0`, i.e. the point lies on one of the three lines. So
  `cayleyU` of `Defs.lean` is the paper's `U`, the complement of the nine lines,
  as the comment on it in `Defs.lean` says.
* `cayleyCountPrim B` is the paper's `N(B)` (primitive = gcd of the four
  coordinates is `1`; the paper does not spell this out in Section 5, and
  this is the standard meaning). Both counts are taken over the same box.
  `cayleyCountAll B` in `Defs.lean` is `N*(B)`; its box
  `|x_i| ≤ ⌊B⌋` is exactly `max |x_i| ≤ B` for integer `x`.
* `HeathBrownPrimitiveBound` is the cited Heath–Brown upper bound in exactly
  the form the paper uses it, `N(B) ≤ C·B·(log 2B)⁶` for `B ≥ 1`, stated as
  an explicit hypothesis `Prop`. **This is the one external input and the
  exact conditional gap**: it is Heath–Brown's theorem [HB] (D. R.
  Heath–Brown, *The density of rational points on Cayley's cubic surface*,
  Bonner Math. Schriften 360, Univ. Bonn, 2003; arXiv:math/0210333), it is
  NOT proved in this file, and no theorem of Mathlib is used in its place.
  It is passed as a hypothesis argument, never as an
  axiom, so `#print axioms` stays standard-only. The passage in the paper
  from `N(B) ≪ B (log B)⁶` (an asymptotic as `B → ∞`) to
  `N(B) ≪ B (log 2B)⁶` for all `B ≥ 1` is justified as follows: on any
  bounded range `1 ≤ B ≤ B₀` the count `N(B)` is bounded while
  `B (log 2B)⁶ ≥ (log 2)⁶ > 0`, so enlarging `C` covers it; we take the
  resulting all-`B ≥ 1` form as the hypothesis, exactly as the paper uses it.
* `cayleyCountAll_eq_sum_prim` proves the paper's identity
  `N*(B) = ∑_{d ≤ B} N(B/d)` exactly (sum over integers `1 ≤ d ≤ ⌊B⌋`):
  every `x ∈ U` is nonzero (the zero vector lies on the lines) and writes
  uniquely as `x = d·y` with `d = gcd(x) > 0` and `y` primitive; `U` is
  preserved under scaling by homogeneity, and `max |x_i| ≤ B` iff
  `max |y_i| ≤ B/d`. The exponent of the logarithm is obtained as in the
  paper: summing `C·(B/d)·(log(2B/d))⁶ ≤ C·B·(log 2B)⁶/d`
  over `d ≤ B` costs one harmonic factor `∑_{d≤B} 1/d ≪ log 2B`, giving
  exponent `6 + 1 = 7` in eq:HB. `HeathBrownBound_of_primitive` carries out
  this derivation, with the explicit constant `C·(1 + (log 2)⁻¹)`.
* `thm_fractions_of_primitive` and `prop_D_of_primitive` compose the proved
  results with this derivation, so the *only* remaining conditionality of
  those downstream results is `HeathBrownPrimitiveBound` above.
* `thm_main_of_primitive`, `cor_moments_of_primitive` and
  `cor_R4_of_primitive` do the same for the main theorem and its two
  corollaries (`Main.lean`); the second clause of `cor_R4_of_primitive`
  keeps the hypothesis `MS04R2Asymptotic`.

Summary: `cayleyU_iff_paperU` identifies `cayleyU` of `Defs.lean` with the
paper's `U`; `cayleyCountAll_eq_sum_prim` is the decomposition identity of
Section 5, exactly; `HeathBrownBound_of_primitive` is the derivation of the
log-exponent `7 = 6 + 1`, as the paper states it. The single unproved input
of this derivation is the cited Heath–Brown bound itself, isolated as
`HeathBrownPrimitiveBound`.
-/

open scoped BigOperators

namespace FourthMomentZ

/-! ## The paper's `U` and its alignment with `cayleyU` -/

/-- The paper's `U` (Section 5), transcribed literally: on Cayley's cubic
surface, on none of the six lines `x_i = x_j = 0`, and on none of the three
lines `x_i + x_j = x_k + x_l = 0` for the three pair partitions
`{0,1}|{2,3}`, `{0,2}|{1,3}`, `{0,3}|{1,2}` (indices `0,1,2,3` for the
paper's `1,2,3,4`). -/
def paperU (x : Fin 4 → ℤ) : Prop :=
  cayleySurface x ∧
  (∀ i j : Fin 4, i ≠ j → ¬(x i = 0 ∧ x j = 0)) ∧
  ¬(x 0 + x 1 = 0 ∧ x 2 + x 3 = 0) ∧
  ¬(x 0 + x 2 = 0 ∧ x 1 + x 3 = 0) ∧
  ¬(x 0 + x 3 = 0 ∧ x 1 + x 2 = 0)

instance (x : Fin 4 → ℤ) : Decidable (paperU x) := by
  unfold paperU; infer_instance

/-- Key factorisation step: on the surface, if `a, b` are not both zero and
`a + b = 0`, `c + d = 0` do not both hold, then `a + b ≠ 0`. The surface
equation is `(a + b)·c·d + a·b·(c + d) = 0`, so `a + b = 0` would give `c + d = 0`. -/
private lemma pair_sum_ne_zero_of_surface {a b c d : ℤ}
    (hE : b * c * d + a * c * d + a * b * d + a * b * c = 0)
    (h0 : ¬(a = 0 ∧ b = 0))
    (hline : ¬(a + b = 0 ∧ c + d = 0)) :
    a + b ≠ 0 := by
  intro hab
  have hfact : (a + b) * c * d + a * b * (c + d) = 0 := by
    linear_combination hE
  rw [hab] at hfact
  simp only [zero_mul, zero_add] at hfact
  rcases mul_eq_zero.mp hfact with h | h
  · rcases mul_eq_zero.mp h with ha | hb
    · exact h0 ⟨ha, by rw [ha] at hab; simpa using hab⟩
    · exact h0 ⟨by rw [hb] at hab; simpa using hab, hb⟩
  · exact hline ⟨hab, h⟩

/-- **Alignment theorem.** `Defs.lean`'s `cayleyU` — which excludes every
vanishing pair sum `x_i + x_j = 0` — is exactly the paper's `U`, the
complement of the nine lines in Cayley's cubic surface. The apparently
stronger pair-sum condition is forced by the surface equation together with
exclusion of the lines (see `pair_sum_ne_zero_of_surface`). -/
theorem cayleyU_iff_paperU (x : Fin 4 → ℤ) : cayleyU x ↔ paperU x := by
  constructor
  · rintro ⟨hs, h0, hsum⟩
    refine ⟨hs, h0, ?_, ?_, ?_⟩
    · rintro ⟨h1, -⟩; exact hsum 0 1 (by decide) h1
    · rintro ⟨h1, -⟩; exact hsum 0 2 (by decide) h1
    · rintro ⟨h1, -⟩; exact hsum 0 3 (by decide) h1
  · rintro ⟨hs, h0, h01, h02, h03⟩
    have hs' : x 1 * x 2 * x 3 + x 0 * x 2 * x 3 + x 0 * x 1 * x 3
        + x 0 * x 1 * x 2 = 0 := hs
    -- The six unordered pair sums are nonzero, by the factorisation applied
    -- to each pairing (the surface equation is fully symmetric).
    have s01 : x 0 + x 1 ≠ 0 :=
      pair_sum_ne_zero_of_surface hs' (h0 0 1 (by decide)) h01
    have s23 : x 2 + x 3 ≠ 0 :=
      pair_sum_ne_zero_of_surface (a := x 2) (b := x 3) (c := x 0) (d := x 1)
        (by linear_combination hs') (h0 2 3 (by decide))
        (fun h => h01 ⟨h.2, h.1⟩)
    have s02 : x 0 + x 2 ≠ 0 :=
      pair_sum_ne_zero_of_surface (a := x 0) (b := x 2) (c := x 1) (d := x 3)
        (by linear_combination hs') (h0 0 2 (by decide)) h02
    have s13 : x 1 + x 3 ≠ 0 :=
      pair_sum_ne_zero_of_surface (a := x 1) (b := x 3) (c := x 0) (d := x 2)
        (by linear_combination hs') (h0 1 3 (by decide))
        (fun h => h02 ⟨h.2, h.1⟩)
    have s03 : x 0 + x 3 ≠ 0 :=
      pair_sum_ne_zero_of_surface (a := x 0) (b := x 3) (c := x 1) (d := x 2)
        (by linear_combination hs') (h0 0 3 (by decide)) h03
    have s12 : x 1 + x 2 ≠ 0 :=
      pair_sum_ne_zero_of_surface (a := x 1) (b := x 2) (c := x 0) (d := x 3)
        (by linear_combination hs') (h0 1 2 (by decide))
        (fun h => h03 ⟨h.2, h.1⟩)
    have s10 : x 1 + x 0 ≠ 0 := by rwa [add_comm]
    have s32 : x 3 + x 2 ≠ 0 := by rwa [add_comm]
    have s20 : x 2 + x 0 ≠ 0 := by rwa [add_comm]
    have s31 : x 3 + x 1 ≠ 0 := by rwa [add_comm]
    have s30 : x 3 + x 0 ≠ 0 := by rwa [add_comm]
    have s21 : x 2 + x 1 ≠ 0 := by rwa [add_comm]
    refine ⟨hs, h0, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | simpa using s01
        | simpa using s02
        | simpa using s03
        | simpa using s10
        | simpa using s12
        | simpa using s13
        | simpa using s20
        | simpa using s21
        | simpa using s23
        | simpa using s30
        | simpa using s31
        | simpa using s32

/-! ## Primitive points and the primitive count `N(B)` -/

/-- Gcd of the four coordinates. -/
def cayleyGcd (x : Fin 4 → ℤ) : ℕ :=
  Nat.gcd (Nat.gcd (x 0).natAbs (x 1).natAbs)
    (Nat.gcd (x 2).natAbs (x 3).natAbs)

/-- Primitive: gcd of the coordinates is `1` (standard meaning of the
paper's "primitive" in the definition of `N(B)`). -/
def cayleyPrimitive (x : Fin 4 → ℤ) : Prop :=
  cayleyGcd x = 1

instance (x : Fin 4 → ℤ) : Decidable (cayleyPrimitive x) := by
  unfold cayleyPrimitive; infer_instance

/-- `N(B) = #{x ∈ ℤ⁴ : x ∈ U, x primitive, max |x_i| ≤ B}` from Section 5,
with the same box formulation as `cayleyCountAll`. -/
noncomputable def cayleyCountPrim (B : ℝ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin 4 =>
      Finset.Icc (-(Int.floor B)) (Int.floor B))).filter
    (fun x => cayleyU x ∧ cayleyPrimitive x)).card

/-- The primitive count is unchanged if `U` is taken in the paper's literal
form `paperU` (by the alignment theorem). -/
theorem cayleyCountPrim_eq_paper (B : ℝ) :
    cayleyCountPrim B =
      ((Fintype.piFinset (fun _ : Fin 4 =>
          Finset.Icc (-(Int.floor B)) (Int.floor B))).filter
        (fun x => paperU x ∧ cayleyPrimitive x)).card := by
  unfold cayleyCountPrim
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [cayleyU_iff_paperU]

lemma cayleyGcd_dvd (x : Fin 4 → ℤ) (i : Fin 4) :
    cayleyGcd x ∣ (x i).natAbs := by
  fin_cases i <;> unfold cayleyGcd <;> simp only [Fin.isValue]
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

lemma cayleyGcd_pos_of_cayleyU {x : Fin 4 → ℤ} (hx : cayleyU x) :
    0 < cayleyGcd x := by
  apply Nat.pos_of_ne_zero
  intro hg
  unfold cayleyGcd at hg
  rw [Nat.gcd_eq_zero_iff, Nat.gcd_eq_zero_iff] at hg
  exact hx.2.1 0 1 (by decide)
    ⟨Int.natAbs_eq_zero.mp hg.1.1, Int.natAbs_eq_zero.mp hg.1.2⟩

lemma cayleyGcd_smul (d : ℕ) (y : Fin 4 → ℤ) :
    cayleyGcd (fun i => (d : ℤ) * y i) = d * cayleyGcd y := by
  unfold cayleyGcd
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]

/-- `U` is preserved under scaling by a positive integer (homogeneity). -/
lemma cayleyU_smul {d : ℕ} (hd : d ≠ 0) {y : Fin 4 → ℤ} (hy : cayleyU y) :
    cayleyU (fun i => (d : ℤ) * y i) := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd
  obtain ⟨hs, h0, hsum⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · unfold cayleySurface at hs ⊢
    simp only []
    linear_combination (d : ℤ) ^ 3 * hs
  · intro i j hij hzero
    exact h0 i j hij
      ⟨(mul_eq_zero.mp hzero.1).resolve_left hd',
       (mul_eq_zero.mp hzero.2).resolve_left hd'⟩
  · intro i j hij hzero
    apply hsum i j hij
    have h : (d : ℤ) * (y i + y j) = 0 := by linear_combination hzero
    exact (mul_eq_zero.mp h).resolve_left hd'

/-- If a positive integer multiple of `y` lies in `U`, so does `y`. -/
lemma cayleyU_of_smul {d : ℕ} (hd : d ≠ 0) {y : Fin 4 → ℤ}
    (h : cayleyU (fun i => (d : ℤ) * y i)) :
    cayleyU y := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd
  obtain ⟨hs, h0, hsum⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · unfold cayleySurface at hs ⊢
    have hE : (d : ℤ) ^ 3 * (y 1 * y 2 * y 3 + y 0 * y 2 * y 3
        + y 0 * y 1 * y 3 + y 0 * y 1 * y 2) = 0 := by
      linear_combination hs
    exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero 3 hd')
  · intro i j hij hzero
    exact h0 i j hij
      ⟨by show (d : ℤ) * y i = 0; rw [hzero.1, mul_zero],
       by show (d : ℤ) * y j = 0; rw [hzero.2, mul_zero]⟩
  · intro i j hij hzero
    exact hsum i j hij
      (by show (d : ℤ) * y i + (d : ℤ) * y j = 0
          rw [← mul_add, hzero, mul_zero])

/-! ## Box membership in real form -/

private lemma mem_box_iff {B : ℝ} {x : Fin 4 → ℤ} :
    x ∈ Fintype.piFinset (fun _ : Fin 4 =>
        Finset.Icc (-(Int.floor B)) (Int.floor B))
      ↔ ∀ i, |x i| ≤ Int.floor B := by
  simp [Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

private lemma abs_le_of_mem_box {B : ℝ} {x : Fin 4 → ℤ}
    (hx : ∀ i, |x i| ≤ Int.floor B) (i : Fin 4) :
    |(x i : ℝ)| ≤ B := by
  have h2 : ((|x i| : ℤ) : ℝ) ≤ (Int.floor B : ℝ) := by
    exact_mod_cast hx i
  push_cast at h2
  exact h2.trans (Int.floor_le B)

private lemma mem_box_of_abs_le {B : ℝ} {x : Fin 4 → ℤ}
    (hx : ∀ i, |(x i : ℝ)| ≤ B) :
    ∀ i, |x i| ≤ Int.floor B := by
  intro i
  rw [Int.le_floor]
  push_cast
  exact hx i

/-! ## The decomposition `N*(B) = ∑_{d ≤ B} N(B/d)` -/

/-- The paper's identity `N*(B) = ∑_{d ≤ B} N(B/d)`, exactly: the sum is
over integers `1 ≤ d ≤ ⌊B⌋`, grouping points of `U` by `d = gcd(x)`. -/
theorem cayleyCountAll_eq_sum_prim (B : ℝ) :
    cayleyCountAll B =
      ∑ d ∈ Finset.Icc 1 ⌊B⌋₊, cayleyCountPrim (B / d) := by
  show ((Fintype.piFinset (fun _ : Fin 4 =>
      Finset.Icc (-(Int.floor B)) (Int.floor B))).filter cayleyU).card = _
  refine Eq.trans (Finset.card_eq_sum_card_fiberwise (f := cayleyGcd)
    (t := Finset.Icc 1 ⌊B⌋₊) ?_) ?_
  · -- Every `x ∈ U` in the box has `1 ≤ gcd(x) ≤ ⌊B⌋`.
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    obtain ⟨hxbox, hxU⟩ := hx
    rw [mem_box_iff] at hxbox
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨cayleyGcd_pos_of_cayleyU hxU, ?_⟩
    -- Some coordinate is nonzero (not both `x 0, x 1` vanish).
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_cases h : x 0 = 0
      · exact ⟨1, fun h1 => hxU.2.1 0 1 (by decide) ⟨h, h1⟩⟩
      · exact ⟨0, h⟩
    have hB0 : 0 ≤ B :=
      le_trans (abs_nonneg _) (abs_le_of_mem_box hxbox i)
    refine le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hi)
      (cayleyGcd_dvd x i)) ?_
    rw [Nat.le_floor_iff hB0]
    have hcast : ((x i).natAbs : ℝ) = |(x i : ℝ)| := by simp
    rw [hcast]
    exact abs_le_of_mem_box hxbox i
  · apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_Icc] at hd
    obtain ⟨hd1, hdB⟩ := hd
    have hdpos : 0 < d := hd1
    have hB1 : 1 ≤ B := by
      by_contra h
      push_neg at h
      have : ⌊B⌋₊ = 0 := Nat.floor_eq_zero.mpr h
      omega
    have hdR : (d : ℝ) ≤ B :=
      (by exact_mod_cast hdB : (d : ℝ) ≤ ⌊B⌋₊).trans
        (Nat.floor_le (by linarith))
    have hdRpos : (0 : ℝ) < d := by exact_mod_cast hdpos
    show (Finset.filter (fun x => cayleyGcd x = d) _).card =
      ((Fintype.piFinset (fun _ : Fin 4 =>
          Finset.Icc (-(Int.floor (B / d))) (Int.floor (B / d)))).filter
        (fun y => cayleyU y ∧ cayleyPrimitive y)).card
    refine Finset.card_bij' (fun x _ => fun k => x k / (d : ℤ))
      (fun y _ => fun k => (d : ℤ) * y k) ?_ ?_ ?_ ?_
    · -- `x ↦ x / d` lands in the primitive count at `B / d`.
      intro x hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨⟨hxbox, hxU⟩, hgcd⟩ := hx
      rw [mem_box_iff] at hxbox
      have hdvd : ∀ k, (d : ℤ) ∣ x k := by
        intro k
        have hnat : d ∣ (x k).natAbs := hgcd ▸ cayleyGcd_dvd x k
        exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hnat)
      have hsmul : (fun k => (d : ℤ) * (x k / (d : ℤ))) = x :=
        funext fun k => Int.mul_ediv_cancel' (hdvd k)
      rw [Finset.mem_filter, mem_box_iff]
      refine ⟨?_, ?_, ?_⟩
      · apply mem_box_of_abs_le
        intro k
        have habs : |(x k : ℝ)| = (d : ℝ) * |((x k / (d : ℤ) : ℤ) : ℝ)| := by
          conv_lhs => rw [← Int.mul_ediv_cancel' (hdvd k)]
          push_cast
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
        have : |((x k / (d : ℤ) : ℤ) : ℝ)| = |(x k : ℝ)| / d := by
          rw [habs]
          field_simp
        rw [this]
        gcongr
        exact abs_le_of_mem_box hxbox k
      · apply cayleyU_of_smul hdpos.ne'
        rw [hsmul]
        exact hxU
      · have hmul : d * cayleyGcd (fun k => x k / (d : ℤ)) = d := by
          rw [← cayleyGcd_smul, hsmul, hgcd]
        unfold cayleyPrimitive
        exact Nat.eq_of_mul_eq_mul_left hdpos (by rw [mul_one]; exact hmul)
    · -- `y ↦ d • y` lands in the `gcd = d` fibre.
      intro y hy
      rw [Finset.mem_filter, mem_box_iff] at hy
      obtain ⟨hybox, hyU, hyprim⟩ := hy
      rw [Finset.mem_filter, Finset.mem_filter, mem_box_iff]
      refine ⟨⟨?_, cayleyU_smul hdpos.ne' hyU⟩, ?_⟩
      · apply mem_box_of_abs_le
        intro k
        have habs : |(((d : ℤ) * y k : ℤ) : ℝ)| = (d : ℝ) * |(y k : ℝ)| := by
          push_cast
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
        calc |(((d : ℤ) * y k : ℤ) : ℝ)|
            = (d : ℝ) * |(y k : ℝ)| := habs
          _ ≤ (d : ℝ) * (B / d) :=
              mul_le_mul_of_nonneg_left
                (abs_le_of_mem_box hybox k) (Nat.cast_nonneg d)
          _ = B := by field_simp
      · rw [cayleyGcd_smul, hyprim, mul_one]
    · -- Left inverse.
      intro x hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨⟨-, -⟩, hgcd⟩ := hx
      funext k
      have hnat : d ∣ (x k).natAbs := hgcd ▸ cayleyGcd_dvd x k
      exact Int.mul_ediv_cancel'
        (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hnat))
    · -- Right inverse.
      intro y _
      funext k
      exact Int.mul_ediv_cancel_left (y k) (by exact_mod_cast hdpos.ne')

/-! ## The cited Heath–Brown bound and the derivation of eq:HB -/

/-- **The exact conditional gap.** The cited Heath–Brown upper bound [HB]
in precisely the form the paper uses it (Section 5): `N(B) ≪ B (log 2B)⁶`
for `B ≥ 1`, where `N(B) = cayleyCountPrim B`. This is an external theorem
(D. R. Heath–Brown, *The density of rational points on Cayley's cubic
surface*, 2003; arXiv:math/0210333); it is not proved here, and no theorem
of Mathlib is used in its place. It is the only hypothesis that this file
introduces: `HeathBrownBound_of_primitive` and the theorems `…_of_primitive` after
it take it as a hypothesis, and the other results of the file do not use it. -/
def HeathBrownPrimitiveBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
    (cayleyCountPrim B : ℝ) ≤ C * B * (Real.log (2 * B)) ^ 6

/-- Derivation of eq:HB from the cited primitive bound, following the
paper: `N*(B) = ∑_{d ≤ B} N(B/d) ≤ ∑_{d ≤ B} C·B·(log 2B)⁶/d`, and the
harmonic sum contributes one further factor `≪ log 2B`, giving exponent
`6 + 1 = 7`. Explicit constant `C·(1 + (log 2)⁻¹)`. -/
theorem HeathBrownBound_of_primitive
    (hHB : HeathBrownPrimitiveBound) : HeathBrownBound := by
  obtain ⟨C, hC, hprim⟩ := hHB
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * (1 + (Real.log 2)⁻¹),
    mul_pos hC (add_pos one_pos (inv_pos.mpr hlog2)), ?_⟩
  intro B hB
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hlog2B : Real.log 2 ≤ Real.log (2 * B) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog2Bpos : 0 < Real.log (2 * B) := hlog2.trans_le hlog2B
  -- Termwise bound.
  have hterm : ∀ d ∈ Finset.Icc 1 ⌊B⌋₊,
      (cayleyCountPrim (B / d) : ℝ) ≤
        C * B * (Real.log (2 * B)) ^ 6 * (d : ℝ)⁻¹ := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    obtain ⟨hd1, hdB⟩ := hd
    have hdpos : 0 < d := hd1
    have hdRpos : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hdR1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hdR : (d : ℝ) ≤ B :=
      (by exact_mod_cast hdB : (d : ℝ) ≤ ⌊B⌋₊).trans (Nat.floor_le hB0)
    have hBd : 1 ≤ B / d := (one_le_div hdRpos).mpr hdR
    have hlogle : Real.log (2 * (B / d)) ≤ Real.log (2 * B) := by
      apply Real.log_le_log (by positivity)
      have : B / d ≤ B := div_le_self hB0 hdR1
      linarith
    have hlognn : 0 ≤ Real.log (2 * (B / d)) :=
      Real.log_nonneg (by linarith)
    calc (cayleyCountPrim (B / d) : ℝ)
        ≤ C * (B / d) * (Real.log (2 * (B / d))) ^ 6 := hprim _ hBd
      _ = (C * B * (d : ℝ)⁻¹) * (Real.log (2 * (B / d))) ^ 6 := by
          field_simp
      _ ≤ (C * B * (d : ℝ)⁻¹) * (Real.log (2 * B)) ^ 6 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlognn hlogle 6) (by positivity)
      _ = C * B * (Real.log (2 * B)) ^ 6 * (d : ℝ)⁻¹ := by ring
  -- Harmonic sum bound.
  have hharm : ∑ d ∈ Finset.Icc 1 ⌊B⌋₊, (d : ℝ)⁻¹ ≤ 1 + Real.log B := by
    have heq : ∑ d ∈ Finset.Icc 1 ⌊B⌋₊, (d : ℝ)⁻¹
        = ((harmonic ⌊B⌋₊ : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    rw [heq]
    exact harmonic_floor_le_one_add_log B hB
  have hlogB : Real.log B ≤ Real.log (2 * B) :=
    Real.log_le_log (by linarith) (by linarith)
  have hone : (1 : ℝ) ≤ Real.log (2 * B) / Real.log 2 :=
    (one_le_div hlog2).mpr hlog2B
  have hkey : 1 + Real.log B ≤ (1 + (Real.log 2)⁻¹) * Real.log (2 * B) := by
    have hexp : (1 + (Real.log 2)⁻¹) * Real.log (2 * B)
        = Real.log (2 * B) + Real.log (2 * B) / Real.log 2 := by
      field_simp
    rw [hexp]
    linarith
  -- Assemble.
  have hsum : (cayleyCountAll B : ℝ)
      = ∑ d ∈ Finset.Icc 1 ⌊B⌋₊, (cayleyCountPrim (B / d) : ℝ) := by
    rw [cayleyCountAll_eq_sum_prim, Nat.cast_sum]
  calc (cayleyCountAll B : ℝ)
      = ∑ d ∈ Finset.Icc 1 ⌊B⌋₊, (cayleyCountPrim (B / d) : ℝ) := hsum
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊B⌋₊,
          C * B * (Real.log (2 * B)) ^ 6 * (d : ℝ)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = C * B * (Real.log (2 * B)) ^ 6
          * ∑ d ∈ Finset.Icc 1 ⌊B⌋₊, (d : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ C * B * (Real.log (2 * B)) ^ 6
          * ((1 + (Real.log 2)⁻¹) * Real.log (2 * B)) :=
        mul_le_mul_of_nonneg_left (hharm.trans hkey) (by positivity)
    _ = C * (1 + (Real.log 2)⁻¹) * B * (Real.log (2 * B)) ^ 7 := by ring

/-! ## Conditional corollaries: downstream results modulo [HB] only -/

/-- `thm_fractions` (Section 5) conditional only on the cited Heath–Brown
primitive bound. -/
theorem thm_fractions_of_primitive (hHB : HeathBrownPrimitiveBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (nvec Qvec : Fin 4 → ℝ),
        (∀ i, 1 ≤ nvec i) → (∀ i, 1 ≤ Qvec i) →
        let B : ℝ := Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 4 => Qvec i * ∏ j ∈ Finset.univ.erase i, nvec j)
        ({p : (Fin 4 → ℤ) × (Fin 4 → ℕ) |
            (∀ i, 0 < |(p.1 i : ℝ)| ∧ |(p.1 i : ℝ)| ≤ nvec i) ∧
            (∀ i, 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i) ∧
            (∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
            (∀ i j : Fin 4, i ≠ j →
              (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0)}.ncard : ℝ) ≤
          C * B ^ (1 + ε) :=
  thm_fractions (HeathBrownBound_of_primitive hHB)

/-- `prop_D` (Section 7) conditional only on the cited Heath–Brown
primitive bound. -/
theorem prop_D_of_primitive (hHB : HeathBrownPrimitiveBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q h : ℕ) [NeZero q], 1 < q → Squarefree q → 2 ≤ h →
        T_D q h ≤ C * (h : ℝ) ^ (1 + ε) * (P q) ^ 176 :=
  prop_D (HeathBrownBound_of_primitive hHB)

/-- `thm_main` (Theorem 1.1) conditional only on the cited Heath–Brown
primitive bound. -/
theorem thm_main_of_primitive (hHB : HeathBrownPrimitiveBound) :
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
  thm_main (HeathBrownBound_of_primitive hHB)

/-- `cor_moments` (Corollary 1.2) conditional only on the cited Heath–Brown
primitive bound. -/
theorem cor_moments_of_primitive (hHB : HeathBrownPrimitiveBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q h : ℕ, 1 < q → 2 ≤ h →
        |m_moment 4 q h - 3 * (m_moment 2 q h) ^ 2 / (q : ℝ)| ≤
          C * ((Nat.totient q : ℝ) * (h : ℝ) +
               (q : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) ^ 4 * (h : ℝ) ^ (1 + ε)) :=
  cor_moments (HeathBrownBound_of_primitive hHB)

/-- `cor_R4` (Corollary 1.3) with the cited Heath–Brown primitive bound in
place of `HeathBrownBound`; its second clause keeps the hypothesis
`MS04R2Asymptotic`. -/
theorem cor_R4_of_primitive (hHB : HeathBrownPrimitiveBound) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
      |R_full 4 h - 3 * (R_full 2 h) ^ 2| ≤ C * (h : ℝ) ^ (1 + ε)) ∧
    (MS04R2Asymptotic →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
        |R_full 4 h - 3 * (-(h : ℝ) * Real.log h +
          (2 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) * (h : ℝ)) ^ 2| ≤
          C * (h : ℝ) ^ ((3 : ℝ) / 2 + ε)) :=
  cor_R4 (HeathBrownBound_of_primitive hHB)

end FourthMomentZ
