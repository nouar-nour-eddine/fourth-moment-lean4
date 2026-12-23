import FourthMomentZ.Defs
import FourthMomentZ.Prelim
import FourthMomentZ.ThreeFractions
import FourthMomentZ.DistinctFour
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Coincident Denominators & First Bound (Section 8 / `sec:proof`)

Contains:
- `lem_coinc` (\label{lem:coinc})
- `lem_22` (\label{lem:22})
- `prop_old` (\label{prop:old})
-/

open scoped BigOperators

namespace FourthMomentZ

/-! ## Private helpers for this file -/

open Finset in
/-- Bound a sum by an injective reindexing into a larger finset. -/
private theorem coinc_sum_le_of_injOn {α β : Type*} (s : Finset α) (t : Finset β)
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

private theorem coinc_zmodToCircle_zero (d : ℕ) :
    zmodToCircle d (0 : ZMod d) = 0 := by
  unfold zmodToCircle
  simp

private theorem coinc_zmodToCircle_add {d : ℕ} [NeZero d] (x y : ZMod d) :
    zmodToCircle d (x + y) = zmodToCircle d x + zmodToCircle d y := by
  unfold zmodToCircle
  rw [← AddCircle.coe_add]
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hval : x.val + y.val = (x + y).val + d * ((x.val + y.val) / d) := by
    have hm : (x.val + y.val) % d = (x + y).val := (ZMod.val_add x y).symm
    have := Nat.mod_add_div (x.val + y.val) d
    omega
  have e : (x.val : ℝ) / d + (y.val : ℝ) / d
      = ((x + y).val : ℝ) / d + (((x.val + y.val) / d : ℕ) : ℝ) := by
    have hcast : ((x.val + y.val : ℕ) : ℝ)
        = ((x + y).val : ℝ) + d * (((x.val + y.val) / d : ℕ) : ℝ) := by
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
    rw [show ((x + y).val : ℝ) / d + ((k : ℝ) + 1)
        = (((x + y).val : ℝ) / d + k) + 1 by ring,
      AddCircle.coe_add_period]
    exact ih

private theorem coinc_zmodToCircle_sub {d : ℕ} [NeZero d] (x y : ZMod d) :
    zmodToCircle d (x - y) = zmodToCircle d x - zmodToCircle d y := by
  have h : x - y + y = x := sub_add_cancel x y
  have := coinc_zmodToCircle_add (x - y) y
  rw [h] at this
  exact eq_sub_of_add_eq this.symm

private theorem coinc_E_circle_coe (h : ℕ) (α : ℝ) :
    E_circle h ((α : ℝ) : AddCircle (1 : ℝ)) = E_sum h α := rfl

private theorem coinc_norm_eExp (α : ℝ) : ‖eExp α‖ = 1 := by
  unfold eExp
  rw [Complex.norm_exp]
  simp

private theorem coinc_E_sum_le (h : ℕ) (α : ℝ) :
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
          rw [Finset.sum_congr rfl (fun m _ => coinc_norm_eExp _)]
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
            rw [Finset.sum_congr rfl (fun m _ => coinc_norm_eExp _)]
            simp
    · -- geometric sum bound
      set z : ℂ := eExp α with hz
      have hz1 : ‖z‖ = 1 := coinc_norm_eExp α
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

private theorem coinc_norm_E_circle_le (h : ℕ) (y : AddCircle (1 : ℝ)) :
    ‖E_circle h y‖ ≤ F_weight h y := by
  induction y using Quotient.inductionOn with
  | _ α => exact coinc_E_sum_le h α



/-- Reduction of `x ∈ ZMod q` with denominator dividing `d` to `ZMod d`. -/
private def coinc_red (q d : ℕ) (x : ZMod q) : ZMod d :=
  ((x.val / (q / d) : ℕ) : ZMod d)

private theorem coinc_gcd_eq {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 0 < d)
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

private theorem coinc_dvd_val_of_den_eq {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 0 < d)
    {x : ZMod q} (hden : den q x = d) :
    (q / d) ∣ x.val := by
  rw [← coinc_gcd_eq hdvd hd hden]
  exact Nat.gcd_dvd_left x.val q

private theorem coinc_red_val {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 0 < d)
    (x : ZMod q) :
    (coinc_red q d x).val = x.val / (q / d) := by
  have hqd : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) hd
  have hlt : x.val / (q / d) < d := by
    apply (Nat.div_lt_iff_lt_mul hqd).mpr
    rw [Nat.mul_div_cancel' hdvd]
    exact ZMod.val_lt x
  unfold coinc_red
  rw [ZMod.val_natCast_of_lt hlt]

private theorem coinc_circle_red {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 0 < d)
    {x : ZMod q} (hdvdval : (q / d) ∣ x.val) :
    zmodToCircle q x = zmodToCircle d (coinc_red q d x) := by
  haveI : NeZero d := ⟨hd.ne'⟩
  unfold zmodToCircle
  rw [coinc_red_val hdvd hd x]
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

private theorem coinc_red_ne_zero {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 2 ≤ d)
    {x : ZMod q} (hden : den q x = d) :
    coinc_red q d x ≠ 0 := by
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
  have hdvdval := coinc_dvd_val_of_den_eq hdvd (by omega) hden
  have hqd : 0 < q / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) (by omega)
  have hquot : 0 < x.val / (q / d) :=
    Nat.div_pos (Nat.le_of_dvd hval hdvdval) hqd
  intro h0
  have : (coinc_red q d x).val = 0 := by rw [h0]; simp
  rw [coinc_red_val hdvd (by omega) x] at this
  omega

private theorem coinc_red_injOn {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 0 < d) :
    Set.InjOn (coinc_red q d) (Fset q d) := by
  intro x hx y hy hxy
  simp only [Fset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have hvalx : x.val = (q / d) * (x.val / (q / d)) :=
    (Nat.mul_div_cancel' (coinc_dvd_val_of_den_eq hdvd hd hx)).symm
  have hvaly : y.val = (q / d) * (y.val / (q / d)) :=
    (Nat.mul_div_cancel' (coinc_dvd_val_of_den_eq hdvd hd hy)).symm
  have hquot : x.val / (q / d) = y.val / (q / d) := by
    have := congrArg ZMod.val hxy
    rwa [coinc_red_val hdvd hd x, coinc_red_val hdvd hd y] at this
  apply ZMod.val_injective q
  rw [hvalx, hvaly, hquot]

private theorem coinc_sum_Fset_le {q d h : ℕ} [NeZero q] [NeZero d] (hdvd : d ∣ q) (hd : 2 ≤ d)
    (G : AddCircle (1 : ℝ) → ℝ) (hG : ∀ y, 0 ≤ G y) :
    ∑ x ∈ Fset q d, G (zmodToCircle q x)
      ≤ ∑ a ∈ (Finset.univ : Finset (ZMod d)).erase 0, G (zmodToCircle d a) := by
  haveI : NeZero d := ⟨by omega⟩
  apply coinc_sum_le_of_injOn (Fset q d) ((Finset.univ : Finset (ZMod d)).erase 0)
    (coinc_red q d) (fun x => G (zmodToCircle q x)) (fun a => G (zmodToCircle d a))
  · intro x hx
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact coinc_red_ne_zero hdvd hd hx
  · intro x hx
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [coinc_circle_red hdvd (by omega) (coinc_dvd_val_of_den_eq hdvd (by omega) hx)]
  · exact coinc_red_injOn hdvd (by omega)
  · intro a _
    exact hG _

private theorem coinc_sum_Fset_sq_le {q d h : ℕ} [NeZero q] (hh : 2 ≤ h)
    (hdvd : d ∣ q) (hd : 2 ≤ d) :
    ∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2
      ≤ 6 * (d : ℝ) * (min d h : ℝ) := by
  haveI : NeZero d := ⟨by omega⟩
  calc ∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2
      ≤ ∑ a ∈ (Finset.univ : Finset (ZMod d)).erase 0,
          (F_weight h (zmodToCircle d a)) ^ 2 :=
        coinc_sum_Fset_le (h := h) hdvd hd _ (fun y => sq_nonneg _)
    _ ≤ 6 * (d : ℝ) * (min d h : ℝ) := F_sq_sum_nonzero_le hh hd

private theorem coinc_circle_eq_zero_iff {q : ℕ} [NeZero q] (x : ZMod q) :
    zmodToCircle q x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    unfold zmodToCircle at h0
    rw [coe_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlt : (x.val : ℝ) / q < 1 := by
      rw [div_lt_one hq]
      exact_mod_cast ZMod.val_lt x
    have hge : (0:ℝ) ≤ (x.val : ℝ) / q := by positivity
    rw [hn] at hlt hge
    have hn0 : n = 0 := by
      have h1 : (n : ℝ) < 1 := hlt
      have h2 : (0:ℝ) ≤ n := hge
      have : n < 1 := by exact_mod_cast h1
      have : 0 ≤ n := by exact_mod_cast h2
      omega
    subst hn0
    simp at hn
    have hval : x.val = 0 := by
      have : (x.val : ℝ) = 0 := by
        rcases hn with hcast | hq0
        · simpa using hcast
        · exact absurd hq0 (NeZero.ne q)
      exact_mod_cast this
    have : x.val = (0 : ZMod q).val := by simp [hval]
    exact ZMod.val_injective q this
  · intro h0
    rw [h0]
    exact coinc_zmodToCircle_zero q

private theorem coinc_dvd_val_of_den_dvd {q d : ℕ} [NeZero q] (hdvd : d ∣ q) (hd : 0 < d)
    {b : ZMod q} (hb : den q b ∣ d) :
    (q / d) ∣ b.val := by
  obtain ⟨t, ht⟩ := hb
  obtain ⟨s, hs⟩ := hdvd
  -- q = d * s = (den b * t) * s, and gcd b.val q = q / den b
  have hdenpos : 0 < den q b := den_pos (NeZero.ne q) b
  have hgcd : Nat.gcd b.val q = q / den q b :=
    coinc_gcd_eq (den_dvd q b) hdenpos rfl
  have hqd : q / d = s := by
    nth_rewrite 1 [hs]
    exact Nat.mul_div_cancel_left s hd
  have hqw : q / den q b = t * s := by
    have hq : q = den q b * (t * s) := by
      calc q = d * s := hs
        _ = (den q b * t) * s := by rw [ht]
        _ = den q b * (t * s) := by ring
    apply Nat.mul_left_cancel hdenpos
    rw [Nat.mul_div_cancel' (den_dvd q b)]
    exact hq
  rw [hqd]
  have : s ∣ q / den q b := by rw [hqw]; exact dvd_mul_left s t
  exact this.trans (by rw [← hgcd]; exact Nat.gcd_dvd_left b.val q)

private theorem coinc_den_dvd_of_mul_eq_zero {q d : ℕ} [NeZero q] {b : ZMod q}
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

/-- Convolution bound over `Fset q d`, transferred from `F_conv_le`. -/
private theorem coinc_conv_le {q d h : ℕ} [NeZero q] (hh : 2 ≤ h)
    (hdvd : d ∣ q) (hd : 2 ≤ d) (b : ZMod q) (hb : den q b ∣ d) :
    ∑ x ∈ (Fset q d).filter (fun x => b - x ∈ Fset q d),
        F_weight h (zmodToCircle q x) * F_weight h (zmodToCircle q (b - x))
      ≤ 8 * (d : ℝ) * (2 + Real.log h) * F_weight h (zmodToCircle q b) := by
  haveI : NeZero d := ⟨by omega⟩
  set β : ZMod d := coinc_red q d b with hβ
  have hcircle_b : zmodToCircle q b = zmodToCircle d β :=
    coinc_circle_red hdvd (by omega) (coinc_dvd_val_of_den_dvd hdvd (by omega) hb)
  calc ∑ x ∈ (Fset q d).filter (fun x => b - x ∈ Fset q d),
          F_weight h (zmodToCircle q x) * F_weight h (zmodToCircle q (b - x))
      ≤ ∑ a ∈ ((Finset.univ : Finset (ZMod d)).erase 0).erase β,
          F_weight h (zmodToCircle d a) * F_weight h (zmodToCircle d (β - a)) := by
        apply coinc_sum_le_of_injOn _ _ (coinc_red q d)
        · intro x hx
          simp only [Finset.mem_filter, Fset, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro hred
            -- red x = β implies circle (b - x) = 0, contradicting den (b-x) = d > 1
            have hcirc : zmodToCircle q (b - x) = 0 := by
              rw [coinc_zmodToCircle_sub, hcircle_b,
                coinc_circle_red hdvd (by omega)
                  (coinc_dvd_val_of_den_eq hdvd (by omega) hx.1), ← hred]
              simp [coinc_zmodToCircle_sub]
            have hbx : b - x = 0 := (coinc_circle_eq_zero_iff (b - x)).mp hcirc
            rw [hbx] at hx
            have : den q (0 : ZMod q) = 1 := (den_eq_one_iff_eq_zero 0).mpr rfl
            omega
          · exact coinc_red_ne_zero hdvd hd hx.1
        · intro x hx
          simp only [Finset.mem_filter, Fset, Finset.mem_univ, true_and] at hx
          rw [coinc_circle_red hdvd (by omega)
            (coinc_dvd_val_of_den_eq hdvd (by omega) hx.1)]
          congr 1
          rw [coinc_zmodToCircle_sub, hcircle_b,
            coinc_circle_red hdvd (by omega)
              (coinc_dvd_val_of_den_eq hdvd (by omega) hx.1),
            ← coinc_zmodToCircle_sub]
        · exact Set.InjOn.mono (fun x hx => by
            simp only [Finset.mem_coe, Finset.mem_filter] at hx
            exact hx.1) (coinc_red_injOn hdvd (by omega))
        · intro a _
          exact mul_nonneg (F_nonneg h _) (F_nonneg h _)
    _ ≤ 8 * (d : ℝ) * (2 + Real.log h) * F_weight h (zmodToCircle d β) :=
        F_conv_le hh hd β
    _ = 8 * (d : ℝ) * (2 + Real.log h) * F_weight h (zmodToCircle q b) := by
        rw [hcircle_b]


/-- Real weight of a solution tuple: `∏ ν(x_i) F(x_i)`. -/
private noncomputable def coinc_w {k : ℕ} (q h : ℕ) [NeZero q] (x : Fin k → ZMod q) : ℝ :=
  ∏ i, nu q (x i) * F_weight h (zmodToCircle q (x i))

/-- Complex weight of a solution tuple: `∏ (μ(den x_i)/φ(den x_i)) E(x_i)`. -/
private noncomputable def coinc_cw {k : ℕ} (q h : ℕ) [NeZero q] (x : Fin k → ZMod q) : ℂ :=
  ∏ i, ((ArithmeticFunction.moebius (den q (x i)) : ℂ)
    / (Nat.totient (den q (x i)) : ℂ)) * E_circle h (zmodToCircle q (x i))

private theorem coinc_w_nonneg {k q h : ℕ} [NeZero q] (x : Fin k → ZMod q) :
    0 ≤ coinc_w q h x := by
  unfold coinc_w nu
  apply Finset.prod_nonneg
  intro i _
  exact mul_nonneg (by positivity) (F_nonneg h _)

/-- Reindex a sum over denominator vectors and solutions as a sum over tuples. -/
private theorem coinc_sum_qvec_sol {q k : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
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

private theorem coinc_lambda_mul_S {q h : ℕ} [NeZero q] {k : ℕ} (qvec : Fin k → ℕ) :
    lambda_vec qvec * S_weight q h qvec = ∑ x ∈ Sol q qvec, coinc_w q h x := by
  unfold lambda_vec S_weight coinc_w nu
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

private theorem coinc_coincSum_eq {q h : ℕ} [NeZero q] :
    coincSum q h = ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
          ∧ isType4_31_211 (fun i => den q (x i))), coinc_w q h x := by
  unfold coincSum
  rw [Finset.sum_congr rfl (fun qvec _ => coinc_lambda_mul_S qvec)]
  exact coinc_sum_qvec_sol isType4_31_211 (coinc_w q h)

private theorem coinc_U3_eq {q h : ℕ} [NeZero q] :
    U3 q h = ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → ZMod q =>
        (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0), coinc_w q h x := by
  unfold U3
  rw [Finset.sum_congr rfl (fun qvec _ => coinc_lambda_mul_S qvec)]
  have h := coinc_sum_qvec_sol (q := q) (k := 3) (fun _ => True) (coinc_w q h)
  simp only [Finset.filter_true] at h
  rw [h]
  apply Finset.sum_congr _ (fun x _ => rfl)
  ext x
  simp [and_assoc]

private theorem coinc_TD_eq {q h : ℕ} [NeZero q] :
    T_D q h = ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
          ∧ Function.Injective (fun i => den q (x i))), coinc_w q h x := by
  unfold T_D D_set
  rw [Finset.sum_congr rfl (fun qvec _ => coinc_lambda_mul_S qvec)]
  exact coinc_sum_qvec_sol Function.Injective (coinc_w q h)

private theorem coinc_Sigma22_eq {q h : ℕ} [NeZero q] :
    Sigma22 q h = ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
          ∧ isType22 (fun i => den q (x i))), coinc_cw q h x := by
  unfold Sigma22
  have hterm : ∀ qvec : Fin 4 → ℕ,
      (∏ i : Fin 4, ((ArithmeticFunction.moebius (qvec i) : ℂ)
          / (Nat.totient (qvec i) : ℂ)))
        * ∑ x ∈ Sol q qvec, ∏ i : Fin 4, E_circle h (zmodToCircle q (x i))
      = ∑ x ∈ Sol q qvec, coinc_cw q h x := by
    intro qvec
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Sol, Finset.mem_filter, Fintype.mem_piFinset] at hx
    unfold coinc_cw
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi := hx.1 i
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi]
  rw [Finset.sum_congr rfl (fun qvec _ => hterm qvec)]
  exact coinc_sum_qvec_sol isType22 (coinc_cw q h)


private theorem coinc_den_mul_self {q : ℕ} [NeZero q] (y : ZMod q) :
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

private theorem coinc_den_neg {q : ℕ} [NeZero q] (y : ZMod q) :
    den q (-y) = den q y := by
  apply Nat.dvd_antisymm
  · apply coinc_den_dvd_of_mul_eq_zero (b := -y)
    rw [mul_neg, coinc_den_mul_self, neg_zero]
  · apply coinc_den_dvd_of_mul_eq_zero (b := y)
    have h := coinc_den_mul_self (-y)
    rw [mul_neg, neg_eq_zero] at h
    exact h

private theorem coinc_isType22_of_pair {v : Fin 4 → ℕ}
    (h01 : v 0 = v 1) (h23 : v 2 = v 3) (hne : v 0 ≠ v 2) :
    isType22 v := by
  constructor
  · have himg : Finset.univ.image v = {v 0, v 2} := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inl h01.symm
        · exact Or.inr rfl
        · exact Or.inr h23.symm
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
    rw [himg]
    rw [Finset.card_pair hne]
  · intro d hd
    have himg : Finset.univ.image v = {v 0, v 2} := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inl h01.symm
        · exact Or.inr rfl
        · exact Or.inr h23.symm
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
    rw [himg] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · have hf : Finset.univ.filter (fun i => v i = v 0) = {0, 1} := by
        ext i
        fin_cases i
        · simp
        · simp [h01]
        · simp [Ne.symm hne]
        · have h3 : v 3 ≠ v 0 := by
            rw [← h23]
            exact Ne.symm hne
          simp [h3]
      rw [hf]
      decide
    · have hf : Finset.univ.filter (fun i => v i = v 2) = {2, 3} := by
        ext i
        fin_cases i
        · simp [hne]
        · have h1 : v 1 ≠ v 2 := by
            rw [← h01]
            exact hne
          simp [h1]
        · simp
        · simp [h23]
      rw [hf]
      decide

/-- The diagonal Euler-product bound `36 h P^16` (equation (8.1) of the paper). -/
private theorem coinc_diag_euler_le {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (hh : 2 ≤ h) :
    (∑ d ∈ q.divisors.erase 1,
        ((Nat.totient d : ℝ))⁻¹ ^ 4
          * (∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2) ^ 2)
      ≤ 36 * (h : ℝ) * (P q) ^ 16 := by
  have hP : 0 ≤ P q := P_nonneg q
  have hterm : ∀ d ∈ q.divisors.erase 1,
      ((Nat.totient d : ℝ))⁻¹ ^ 4
          * (∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2) ^ 2
        ≤ 36 * (h : ℝ) * (((d : ℝ) / (Nat.totient d : ℝ)) ^ 4 / (d : ℝ)) := by
    intro d hd
    simp only [Finset.mem_erase, Nat.mem_divisors] at hd
    have hdvd : d ∣ q := hd.2.1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hd2 : 2 ≤ d := by omega
    have hphi : (0:ℝ) < Nat.totient d :=
      by exact_mod_cast Nat.totient_pos.mpr hdpos
    have hdR : (0:ℝ) < d := by exact_mod_cast hdpos
    have hsum := coinc_sum_Fset_sq_le (q := q) hh hdvd hd2
    have hsum0 : 0 ≤ ∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2 := by
      apply Finset.sum_nonneg
      intro x _
      positivity
    have hmin : (min (d : ℝ) (h : ℝ)) ^ 2 ≤ (h : ℝ) * d := by
      have h1 : min (d : ℝ) (h : ℝ) ≤ h := min_le_right _ _
      have h2 : min (d : ℝ) (h : ℝ) ≤ d := min_le_left _ _
      have h3 : 0 ≤ min (d : ℝ) (h : ℝ) := le_min hdR.le (by positivity)
      calc (min (d : ℝ) (h : ℝ)) ^ 2
          = min (d : ℝ) (h : ℝ) * min (d : ℝ) (h : ℝ) := by ring
        _ ≤ (h : ℝ) * d :=
            mul_le_mul h1 h2 h3 (by positivity)
    have hcastmin : ((min d h : ℕ) : ℝ) = min (d : ℝ) (h : ℝ) := by
      rw [Nat.cast_min]
    calc ((Nat.totient d : ℝ))⁻¹ ^ 4
            * (∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2) ^ 2
        ≤ ((Nat.totient d : ℝ))⁻¹ ^ 4 * (6 * (d : ℝ) * (min d h : ℝ)) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ hsum0 hsum 2
      _ = 36 * ((min (d : ℝ) (h : ℝ)) ^ 2 / (d : ℝ))
            * (((d : ℝ) / (Nat.totient d : ℝ)) ^ 4 / (d : ℝ)) := by
          field_simp
          ring
      _ ≤ 36 * (h : ℝ) * (((d : ℝ) / (Nat.totient d : ℝ)) ^ 4 / (d : ℝ)) := by
          have hfrac : (min (d : ℝ) (h : ℝ)) ^ 2 / (d : ℝ) ≤ h := by
            rw [div_le_iff₀ hdR]
            calc (min (d : ℝ) (h : ℝ)) ^ 2 ≤ (h : ℝ) * d := hmin
              _ = (h : ℝ) * d := rfl
          have hnonneg : 0 ≤ ((d : ℝ) / (Nat.totient d : ℝ)) ^ 4 / (d : ℝ) := by
            positivity
          have := mul_le_mul_of_nonneg_right hfrac hnonneg
          linarith [this]
  calc (∑ d ∈ q.divisors.erase 1,
          ((Nat.totient d : ℝ))⁻¹ ^ 4
            * (∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2) ^ 2)
      ≤ ∑ d ∈ q.divisors.erase 1,
          36 * (h : ℝ) * (((d : ℝ) / (Nat.totient d : ℝ)) ^ 4 / (d : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 36 * (h : ℝ) * ∑ d ∈ q.divisors.erase 1,
          (((d : ℝ) / (Nat.totient d : ℝ)) ^ 4 / (d : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 36 * (h : ℝ) * (P q) ^ 16 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ∑ d ∈ q.divisors.erase 1,
                (((d : ℝ) / (Nat.totient d : ℝ)) ^ 4 / (d : ℝ))
            = ∑ d ∈ q.divisors.erase 1,
                (1 : ℝ) ^ (omega d) * ((d : ℝ) / (Nat.totient d : ℝ)) ^ 4 / (d : ℝ) := by
              apply Finset.sum_congr rfl
              intro d _
              simp only [one_pow, one_mul]
          _ ≤ ∑ d ∈ q.divisors,
                (1 : ℝ) ^ (omega d) * ((d : ℝ) / (Nat.totient d : ℝ)) ^ 4 / (d : ℝ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 1 _)
              intro d _ _
              simp only [one_pow, one_mul]
              positivity
          _ ≤ (P q) ^ ((1 : ℝ) * (2 : ℝ) ^ 4) := euler_iii hsf 4 le_rfl
          _ = (P q) ^ 16 := by
              norm_num


/-- The set `𝒞` of the paper, after putting two equal denominators first. -/
private def coinc_C01 (q : ℕ) [NeZero q] (x : Fin 4 → ZMod q) : Prop :=
  (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
    ∧ den q (x 0) = den q (x 1) ∧ ¬ isType22 (fun i => den q (x i))

private instance (q : ℕ) [NeZero q] : DecidablePred (coinc_C01 q) := fun x => by
  unfold coinc_C01
  infer_instance

private theorem coinc_sum_four {q : ℕ} (x : Fin 4 → ZMod q) :
    (∑ i, x i) = x 0 + x 1 + x 2 + x 3 := by
  rw [Fin.sum_univ_four]

private theorem coinc_prod_four {M : Type*} [CommMonoid M] (f : Fin 4 → M) :
    (∏ i, f i) = f 0 * f 1 * f 2 * f 3 := by
  rw [Fin.prod_univ_four]

/-- Diagonal part `b = x₀ + x₁ = 0` of the coincident bound. -/
private theorem coinc_C01_diag_le {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (hh : 2 ≤ h) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        coinc_C01 q x ∧ x 0 + x 1 = 0), coinc_w q h x)
      ≤ 36 * (h : ℝ) * (P q) ^ 16 := by
  classical
  -- abbreviations for the target sum
  set g : ℕ × ZMod q × ZMod q → ℝ := fun z =>
    if z.1 = den q z.2.1 ∧ z.1 = den q z.2.2 then
      ((Nat.totient z.1 : ℝ))⁻¹ ^ 2 * (F_weight h (zmodToCircle q z.2.1)) ^ 2
        * (((Nat.totient z.1 : ℝ))⁻¹ ^ 2 * (F_weight h (zmodToCircle q z.2.2)) ^ 2)
    else 0 with hg
  have htarget : (∑ z ∈ (q.divisors.erase 1) ×ˢ (Finset.univ ×ˢ Finset.univ), g z)
      = ∑ d ∈ q.divisors.erase 1,
          ((Nat.totient d : ℝ))⁻¹ ^ 4
            * (∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2) ^ 2 := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_product]
    have hinner : ∀ x₀ : ZMod q,
        (∑ x₂ : ZMod q, g (d, x₀, x₂))
          = (if d = den q x₀ then
              ((Nat.totient d : ℝ))⁻¹ ^ 2 * (F_weight h (zmodToCircle q x₀)) ^ 2
            else 0)
            * ∑ x₂ : ZMod q, (if d = den q x₂ then
              ((Nat.totient d : ℝ))⁻¹ ^ 2 * (F_weight h (zmodToCircle q x₂)) ^ 2
            else 0) := by
      intro x₀
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x₂ _
      unfold g
      by_cases h0 : d = den q x₀ <;> by_cases h2 : d = den q x₂ <;>
        simp [h0, h2, mul_assoc]
    rw [Finset.sum_congr rfl (fun x₀ _ => hinner x₀), ← Finset.sum_mul]
    have hFset : ∀ (f : ZMod q → ℝ),
        (∑ x : ZMod q, if d = den q x then f x else 0)
          = ∑ x ∈ Fset q d, f x := by
      intro f
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun x _ => rfl)
      ext x
      simp [Fset, eq_comm]
    rw [hFset]
    simp only [← Finset.mul_sum]
    ring
  calc (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          coinc_C01 q x ∧ x 0 + x 1 = 0), coinc_w q h x)
      ≤ ∑ z ∈ (q.divisors.erase 1) ×ˢ (Finset.univ ×ˢ Finset.univ), g z := by
        apply coinc_sum_le_of_injOn _ _ (fun x => (den q (x 0), x 0, x 2))
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨⟨hden, -, -, -⟩, -⟩ := hx
          simp only [Finset.mem_product, Finset.mem_erase, Nat.mem_divisors,
            Finset.mem_univ, and_true]
          exact ⟨by have := hden 0; omega, den_dvd q (x 0), NeZero.ne q⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨⟨hden, hsum, h01, hnot22⟩, hb⟩ := hx
          have hx1 : x 1 = -x 0 := by
            have : x 0 + x 1 = 0 := hb
            exact eq_neg_of_add_eq_zero_right this
          have hx3 : x 3 = -x 2 := by
            rw [coinc_sum_four] at hsum
            have : x 2 + x 3 = 0 := by
              have h' : (x 0 + x 1) + (x 2 + x 3) = 0 := by
                calc (x 0 + x 1) + (x 2 + x 3) = x 0 + x 1 + x 2 + x 3 := by abel
                  _ = 0 := hsum
              rw [hb, zero_add] at h'
              exact h'
            exact eq_neg_of_add_eq_zero_right this
          have hden2 : den q (x 2) = den q (x 0) := by
            by_contra hne
            apply hnot22
            apply coinc_isType22_of_pair (v := fun i => den q (x i))
            · exact h01
            · show den q (x 2) = den q (x 3)
              rw [hx3, coinc_den_neg]
            · exact fun h => hne h.symm
          unfold g
          rw [if_pos ⟨rfl, hden2.symm⟩]
          unfold coinc_w nu
          rw [coinc_prod_four]
          have e1 : den q (x 1) = den q (x 0) := h01.symm
          have e2 : den q (x 2) = den q (x 0) := hden2
          have e3 : den q (x 3) = den q (x 0) := by
            rw [hx3, coinc_den_neg, hden2]
          rw [e1, e2, e3]
          have hF1 : F_weight h (zmodToCircle q (x 1))
              = F_weight h (zmodToCircle q (x 0)) := by
            rw [hx1, zmodToCircle_neg, F_neg]
          have hF3 : F_weight h (zmodToCircle q (x 3))
              = F_weight h (zmodToCircle q (x 2)) := by
            rw [hx3, zmodToCircle_neg, F_neg]
          rw [hF1, hF3]
          exact le_of_eq (by simp only [one_div]; ring)
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          obtain ⟨⟨-, hsumx, -, -⟩, hbx⟩ := hx
          obtain ⟨⟨-, hsumy, -, -⟩, hby⟩ := hy
          simp only [Prod.mk.injEq] at hxy
          obtain ⟨-, hx0, hx2⟩ := hxy
          funext i
          fin_cases i
          · exact hx0
          · show x 1 = y 1
            have ex : x 1 = -x 0 := eq_neg_of_add_eq_zero_right hbx
            have ey : y 1 = -y 0 := eq_neg_of_add_eq_zero_right hby
            rw [ex, ey, hx0]
          · exact hx2
          · show x 3 = y 3
            have ex : x 3 = -x 2 := by
              rw [coinc_sum_four] at hsumx
              have : x 2 + x 3 = 0 := by
                have h' : (x 0 + x 1) + (x 2 + x 3) = 0 := by
                  calc (x 0 + x 1) + (x 2 + x 3) = x 0 + x 1 + x 2 + x 3 := by abel
                    _ = 0 := hsumx
                rw [hbx, zero_add] at h'
                exact h'
              exact eq_neg_of_add_eq_zero_right this
            have ey : y 3 = -y 2 := by
              rw [coinc_sum_four] at hsumy
              have : y 2 + y 3 = 0 := by
                have h' : (y 0 + y 1) + (y 2 + y 3) = 0 := by
                  calc (y 0 + y 1) + (y 2 + y 3) = y 0 + y 1 + y 2 + y 3 := by abel
                    _ = 0 := hsumy
                rw [hby, zero_add] at h'
                exact h'
              exact eq_neg_of_add_eq_zero_right this
            rw [ex, ey, hx2]
        · intro z _
          unfold g
          split <;> positivity
    _ = ∑ d ∈ q.divisors.erase 1,
          ((Nat.totient d : ℝ))⁻¹ ^ 4
            * (∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2) ^ 2 := htarget
    _ ≤ 36 * (h : ℝ) * (P q) ^ 16 := coinc_diag_euler_le hq1 hsf hh


/-- `U3` as a triple sum over `(b, x₂, x₃)` with `b + x₂ + x₃ = 0`. -/
private theorem coinc_U3_triple {q h : ℕ} [NeZero q] :
    U3 q h = ∑ b : ZMod q, ∑ x₂ : ZMod q, ∑ x₃ : ZMod q,
      if b ≠ 0 ∧ 1 < den q x₂ ∧ 1 < den q x₃ ∧ x₂ + x₃ = -b then
        (nu q b * F_weight h (zmodToCircle q b))
          * (nu q x₂ * F_weight h (zmodToCircle q x₂))
          * (nu q x₃ * F_weight h (zmodToCircle q x₃))
      else 0 := by
  classical
  rw [coinc_U3_eq, Finset.sum_filter]
  -- reindex tuples by their three coordinates
  have hequiv : (∑ y : Fin 3 → ZMod q,
        if (∀ i, 1 < den q (y i)) ∧ (∑ i, y i) = 0 then coinc_w q h y else 0)
      = ∑ z : ZMod q × ZMod q × ZMod q,
        if z.1 ≠ 0 ∧ 1 < den q z.2.1 ∧ 1 < den q z.2.2 ∧ z.2.1 + z.2.2 = -z.1 then
          (nu q z.1 * F_weight h (zmodToCircle q z.1))
            * (nu q z.2.1 * F_weight h (zmodToCircle q z.2.1))
            * (nu q z.2.2 * F_weight h (zmodToCircle q z.2.2))
        else 0 := by
    refine Fintype.sum_equiv
      { toFun := fun y => (y 0, y 1, y 2)
        invFun := fun z => ![z.1, z.2.1, z.2.2]
        left_inv := fun y => by
          funext i
          fin_cases i <;> simp
        right_inv := fun z => by simp } _ _ ?_
    intro y
    show (if (∀ i, 1 < den q (y i)) ∧ (∑ i, y i) = 0 then coinc_w q h y else 0)
      = if y 0 ≠ 0 ∧ 1 < den q (y 1) ∧ 1 < den q (y 2) ∧ y 1 + y 2 = -y 0 then
          (nu q (y 0) * F_weight h (zmodToCircle q (y 0)))
            * (nu q (y 1) * F_weight h (zmodToCircle q (y 1)))
            * (nu q (y 2) * F_weight h (zmodToCircle q (y 2)))
        else 0
    by_cases hy : (∀ i, 1 < den q (y i)) ∧ (∑ i, y i) = 0
    · have hcond : y 0 ≠ 0 ∧ 1 < den q (y 1) ∧ 1 < den q (y 2)
          ∧ y 1 + y 2 = -y 0 := by
        refine ⟨?_, hy.1 1, hy.1 2, ?_⟩
        · intro h0
          have h10 := hy.1 0
          rw [h0] at h10
          have : den q (0 : ZMod q) = 1 := (den_eq_one_iff_eq_zero 0).mpr rfl
          omega
        · have hsum : y 0 + y 1 + y 2 = 0 := by
            have := hy.2
            rwa [Fin.sum_univ_three] at this
          exact eq_neg_of_add_eq_zero_right (show y 0 + (y 1 + y 2) = 0 by rw [← hsum]; abel)
      rw [if_pos hy, if_pos hcond]
      unfold coinc_w
      rw [Fin.prod_univ_three]
    · have hcond : ¬ (y 0 ≠ 0 ∧ 1 < den q (y 1) ∧ 1 < den q (y 2)
          ∧ y 1 + y 2 = -y 0) := by
        intro hc
        apply hy
        refine ⟨?_, ?_⟩
        · intro i
          fin_cases i
          · show 1 < den q (y 0)
            have hne : den q (y 0) ≠ 1 := by
              intro h1
              exact hc.1 ((den_eq_one_iff_eq_zero (y 0)).mp h1)
            have hpos : 0 < den q (y 0) := den_pos (NeZero.ne q) _
            omega
          · show 1 < den q (y 1)
            exact hc.2.1
          · show 1 < den q (y 2)
            exact hc.2.2.1
        · rw [Fin.sum_univ_three]
          have := hc.2.2.2
          -- y0 + y1 + y2 = y0 + (-y0) = 0
          calc y 0 + y 1 + y 2 = y 0 + (y 1 + y 2) := by abel
            _ = y 0 + (-y 0) := by rw [this]
            _ = 0 := add_neg_cancel _
      rw [if_neg hy, if_neg hcond]
  rw [hequiv, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]


/-- Off-diagonal part `b = x₀ + x₁ ≠ 0` of the coincident bound. -/
private theorem coinc_C01_offdiag_le {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (hh : 2 ≤ h) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        coinc_C01 q x ∧ x 0 + x 1 ≠ 0), coinc_w q h x)
      ≤ 8 * (2 + Real.log h) * (P q) ^ 3 * U3 q h := by
  classical
  have hlog : 0 ≤ 2 + Real.log h := by
    have : 0 ≤ Real.log (h : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
    linarith
  set g : ℕ × ZMod q × ZMod q × ZMod q × ZMod q → ℝ := fun z =>
    if (z.2.1 ≠ 0 ∧ den q z.2.1 ∣ z.1 ∧ 1 < den q z.2.2.1 ∧ 1 < den q z.2.2.2.1
        ∧ z.2.2.1 + z.2.2.2.1 = -z.2.1)
        ∧ z.2.2.2.2 ∈ Fset q z.1 ∧ z.2.1 - z.2.2.2.2 ∈ Fset q z.1 then
      ((Nat.totient z.1 : ℝ))⁻¹ ^ 2
        * (F_weight h (zmodToCircle q z.2.2.2.2)
            * F_weight h (zmodToCircle q (z.2.1 - z.2.2.2.2)))
        * (nu q z.2.2.1 * F_weight h (zmodToCircle q z.2.2.1))
        * (nu q z.2.2.2.1 * F_weight h (zmodToCircle q z.2.2.2.1))
    else 0 with hg
  have hnu : ∀ y : ZMod q, 0 ≤ nu q y := by
    intro y
    unfold nu
    positivity
  calc (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          coinc_C01 q x ∧ x 0 + x 1 ≠ 0), coinc_w q h x)
      ≤ ∑ z ∈ (q.divisors.erase 1) ×ˢ
            (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ))), g z := by
        apply coinc_sum_le_of_injOn _ _
          (fun x => (den q (x 0), x 0 + x 1, x 2, x 3, x 0))
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨⟨hden, -, -, -⟩, -⟩ := hx
          simp only [Finset.mem_product, Finset.mem_erase, Nat.mem_divisors,
            Finset.mem_univ, and_true]
          exact ⟨by have := hden 0; omega, den_dvd q (x 0), NeZero.ne q⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨⟨hden, hsum, h01, -⟩, hb⟩ := hx
          have hdenb : den q (x 0 + x 1) ∣ den q (x 0) := by
            apply coinc_den_dvd_of_mul_eq_zero (b := x 0 + x 1)
            have e1 : ((den q (x 0) : ℕ) : ZMod q) * x 0 = 0 := coinc_den_mul_self (x 0)
            have e2 : ((den q (x 0) : ℕ) : ZMod q) * x 1 = 0 := by
              rw [h01]
              exact coinc_den_mul_self (x 1)
            calc ((den q (x 0) : ℕ) : ZMod q) * (x 0 + x 1)
                = ((den q (x 0) : ℕ) : ZMod q) * x 0
                  + ((den q (x 0) : ℕ) : ZMod q) * x 1 := by ring
              _ = 0 := by rw [e1, e2, add_zero]
          have h23 : x 2 + x 3 = -(x 0 + x 1) := by
            rw [coinc_sum_four] at hsum
            have h' : (x 0 + x 1) + (x 2 + x 3) = 0 := by
              calc (x 0 + x 1) + (x 2 + x 3) = x 0 + x 1 + x 2 + x 3 := by abel
                _ = 0 := hsum
            exact eq_neg_of_add_eq_zero_right h'
          unfold g
          rw [if_pos]
          · unfold coinc_w nu
            rw [coinc_prod_four]
            have e1 : den q (x 1) = den q (x 0) := h01.symm
            rw [e1]
            have hbx : x 0 + x 1 - x 0 = x 1 := by abel
            rw [hbx]
            exact le_of_eq (by simp only [one_div]; ring)
          · refine ⟨⟨hb, hdenb, hden 2, hden 3, h23⟩, ?_, ?_⟩
            · simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
            · have hbx : x 0 + x 1 - x 0 = x 1 := by abel
              rw [hbx]
              simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
              exact h01.symm
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          simp only [Prod.mk.injEq] at hxy
          obtain ⟨-, hb, hx2, hx3, hx0⟩ := hxy
          funext i
          fin_cases i
          · exact hx0
          · show x 1 = y 1
            have ex : x 1 = (x 0 + x 1) - x 0 := by abel
            have ey : y 1 = (y 0 + y 1) - y 0 := by abel
            rw [ex, ey, hb, hx0]
          · exact hx2
          · exact hx3
        · intro z _
          unfold g
          split
          · apply mul_nonneg
            · apply mul_nonneg
              · apply mul_nonneg
                · positivity
                · exact mul_nonneg (F_nonneg h _) (F_nonneg h _)
              · exact mul_nonneg (hnu _) (F_nonneg h _)
            · exact mul_nonneg (hnu _) (F_nonneg h _)
          · exact le_rfl
    _ = ∑ d ∈ q.divisors.erase 1, ∑ b : ZMod q, ∑ x₂ : ZMod q, ∑ x₃ : ZMod q,
          ∑ x₀ : ZMod q, g (d, b, x₂, x₃, x₀) := by
        simp only [Finset.sum_product]
    _ ≤ ∑ d ∈ q.divisors.erase 1, ∑ b : ZMod q, ∑ x₂ : ZMod q, ∑ x₃ : ZMod q,
          if b ≠ 0 ∧ den q b ∣ d ∧ 1 < den q x₂ ∧ 1 < den q x₃ ∧ x₂ + x₃ = -b then
            ((Nat.totient d : ℝ))⁻¹ ^ 2
              * (nu q x₂ * F_weight h (zmodToCircle q x₂))
              * (nu q x₃ * F_weight h (zmodToCircle q x₃))
              * (8 * (d : ℝ) * (2 + Real.log h) * F_weight h (zmodToCircle q b))
          else 0 := by
        apply Finset.sum_le_sum
        intro d hd
        simp only [Finset.mem_erase, Nat.mem_divisors] at hd
        have hdvd : d ∣ q := hd.2.1
        have hd2 : 2 ≤ d := by
          have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
          omega
        apply Finset.sum_le_sum
        intro b _
        apply Finset.sum_le_sum
        intro x₂ _
        apply Finset.sum_le_sum
        intro x₃ _
        by_cases hcond : b ≠ 0 ∧ den q b ∣ d ∧ 1 < den q x₂ ∧ 1 < den q x₃
            ∧ x₂ + x₃ = -b
        · rw [if_pos hcond]
          have hinner : (∑ x₀ : ZMod q, g (d, b, x₂, x₃, x₀))
              = ((Nat.totient d : ℝ))⁻¹ ^ 2
                  * (nu q x₂ * F_weight h (zmodToCircle q x₂))
                  * (nu q x₃ * F_weight h (zmodToCircle q x₃))
                  * ∑ x₀ ∈ (Fset q d).filter (fun x₀ => b - x₀ ∈ Fset q d),
                      F_weight h (zmodToCircle q x₀)
                        * F_weight h (zmodToCircle q (b - x₀)) := by
            calc (∑ x₀ : ZMod q, g (d, b, x₂, x₃, x₀))
                = ∑ x₀ : ZMod q, if x₀ ∈ Fset q d ∧ b - x₀ ∈ Fset q d then
                    ((Nat.totient d : ℝ))⁻¹ ^ 2
                      * (nu q x₂ * F_weight h (zmodToCircle q x₂))
                      * (nu q x₃ * F_weight h (zmodToCircle q x₃))
                      * (F_weight h (zmodToCircle q x₀)
                          * F_weight h (zmodToCircle q (b - x₀)))
                  else 0 := by
                  apply Finset.sum_congr rfl
                  intro x₀ _
                  unfold g
                  by_cases hx₀ : x₀ ∈ Fset q d ∧ b - x₀ ∈ Fset q d
                  · rw [if_pos ⟨hcond, hx₀.1, hx₀.2⟩, if_pos hx₀]
                    ring
                  · rw [if_neg (fun hc => hx₀ ⟨hc.2.1, hc.2.2⟩), if_neg hx₀]
              _ = ((Nat.totient d : ℝ))⁻¹ ^ 2
                    * (nu q x₂ * F_weight h (zmodToCircle q x₂))
                    * (nu q x₃ * F_weight h (zmodToCircle q x₃))
                    * ∑ x₀ ∈ (Fset q d).filter (fun x₀ => b - x₀ ∈ Fset q d),
                        F_weight h (zmodToCircle q x₀)
                          * F_weight h (zmodToCircle q (b - x₀)) := by
                  rw [Finset.mul_sum, ← Finset.sum_filter]
                  apply Finset.sum_congr _ (fun x₀ _ => rfl)
                  ext x₀
                  simp
          rw [hinner]
          apply mul_le_mul_of_nonneg_left _ _
          · exact coinc_conv_le hh hdvd hd2 b hcond.2.1
          · apply mul_nonneg
            · apply mul_nonneg
              · positivity
              · exact mul_nonneg (hnu _) (F_nonneg h _)
            · exact mul_nonneg (hnu _) (F_nonneg h _)
        · rw [if_neg hcond]
          apply Finset.sum_nonpos
          intro x₀ _
          unfold g
          rw [if_neg (fun hc => hcond hc.1)]
    _ = ∑ b : ZMod q, ∑ x₂ : ZMod q, ∑ x₃ : ZMod q, ∑ d ∈ q.divisors.erase 1,
          if b ≠ 0 ∧ den q b ∣ d ∧ 1 < den q x₂ ∧ 1 < den q x₃ ∧ x₂ + x₃ = -b then
            ((Nat.totient d : ℝ))⁻¹ ^ 2
              * (nu q x₂ * F_weight h (zmodToCircle q x₂))
              * (nu q x₃ * F_weight h (zmodToCircle q x₃))
              * (8 * (d : ℝ) * (2 + Real.log h) * F_weight h (zmodToCircle q b))
          else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x₂ _
        rw [Finset.sum_comm]
    _ ≤ ∑ b : ZMod q, ∑ x₂ : ZMod q, ∑ x₃ : ZMod q,
          if b ≠ 0 ∧ 1 < den q x₂ ∧ 1 < den q x₃ ∧ x₂ + x₃ = -b then
            (nu q x₂ * F_weight h (zmodToCircle q x₂))
              * (nu q x₃ * F_weight h (zmodToCircle q x₃))
              * (8 * (2 + Real.log h) * F_weight h (zmodToCircle q b))
              * ((P q) ^ 3 / (Nat.totient (den q b) : ℝ))
          else 0 := by
        apply Finset.sum_le_sum
        intro b _
        apply Finset.sum_le_sum
        intro x₂ _
        apply Finset.sum_le_sum
        intro x₃ _
        by_cases hcond : b ≠ 0 ∧ 1 < den q x₂ ∧ 1 < den q x₃ ∧ x₂ + x₃ = -b
        · rw [if_pos hcond]
          have hdsum : (∑ d ∈ (q.divisors.erase 1).filter (fun d => den q b ∣ d),
                (d : ℝ) / (Nat.totient d : ℝ) ^ 2)
              ≤ (P q) ^ 3 / (Nat.totient (den q b) : ℝ) := by
            have hw : den q b ∈ q.divisors := by
              rw [Nat.mem_divisors]
              exact ⟨den_dvd q b, NeZero.ne q⟩
            calc (∑ d ∈ (q.divisors.erase 1).filter (fun d => den q b ∣ d),
                    (d : ℝ) / (Nat.totient d : ℝ) ^ 2)
                ≤ ∑ d ∈ q.divisors.filter (fun d => den q b ∣ d),
                    (d : ℝ) / (Nat.totient d : ℝ) ^ 2 := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro d hd
                    simp only [Finset.mem_filter, Finset.mem_erase] at hd ⊢
                    exact ⟨hd.1.2, hd.2⟩
                  · intro d _ _
                    positivity
              _ ≤ ((den q b : ℝ) / (Nat.totient (den q b) : ℝ) ^ 2) * (P q) ^ 2 :=
                  (euler_ii_c hsf hw).1
              _ ≤ (P q) ^ 3 / (Nat.totient (den q b) : ℝ) :=
                  (euler_ii_c hsf hw).2
          have hfactor : (∑ d ∈ q.divisors.erase 1,
                if b ≠ 0 ∧ den q b ∣ d ∧ 1 < den q x₂ ∧ 1 < den q x₃
                    ∧ x₂ + x₃ = -b then
                  ((Nat.totient d : ℝ))⁻¹ ^ 2
                    * (nu q x₂ * F_weight h (zmodToCircle q x₂))
                    * (nu q x₃ * F_weight h (zmodToCircle q x₃))
                    * (8 * (d : ℝ) * (2 + Real.log h)
                        * F_weight h (zmodToCircle q b))
                else 0)
              = (nu q x₂ * F_weight h (zmodToCircle q x₂))
                  * (nu q x₃ * F_weight h (zmodToCircle q x₃))
                  * (8 * (2 + Real.log h) * F_weight h (zmodToCircle q b))
                  * ∑ d ∈ (q.divisors.erase 1).filter (fun d => den q b ∣ d),
                      (d : ℝ) / (Nat.totient d : ℝ) ^ 2 := by
            calc (∑ d ∈ q.divisors.erase 1,
                  if b ≠ 0 ∧ den q b ∣ d ∧ 1 < den q x₂ ∧ 1 < den q x₃
                      ∧ x₂ + x₃ = -b then
                    ((Nat.totient d : ℝ))⁻¹ ^ 2
                      * (nu q x₂ * F_weight h (zmodToCircle q x₂))
                      * (nu q x₃ * F_weight h (zmodToCircle q x₃))
                      * (8 * (d : ℝ) * (2 + Real.log h)
                          * F_weight h (zmodToCircle q b))
                  else 0)
                = ∑ d ∈ q.divisors.erase 1, if den q b ∣ d then
                    (nu q x₂ * F_weight h (zmodToCircle q x₂))
                      * (nu q x₃ * F_weight h (zmodToCircle q x₃))
                      * (8 * (2 + Real.log h) * F_weight h (zmodToCircle q b))
                      * ((d : ℝ) / (Nat.totient d : ℝ) ^ 2)
                  else 0 := by
                  apply Finset.sum_congr rfl
                  intro d hd
                  simp only [Finset.mem_erase, Nat.mem_divisors] at hd
                  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.2.1 (by omega)
                  have hphi : (Nat.totient d : ℝ) ≠ 0 := by
                    exact_mod_cast (Nat.totient_pos.mpr hdpos).ne'
                  by_cases hdb : den q b ∣ d
                  · rw [if_pos ⟨hcond.1, hdb, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩,
                      if_pos hdb]
                    field_simp
                  · rw [if_neg (fun hc => hdb hc.2.1), if_neg hdb]
              _ = (nu q x₂ * F_weight h (zmodToCircle q x₂))
                    * (nu q x₃ * F_weight h (zmodToCircle q x₃))
                    * (8 * (2 + Real.log h) * F_weight h (zmodToCircle q b))
                    * ∑ d ∈ (q.divisors.erase 1).filter (fun d => den q b ∣ d),
                        (d : ℝ) / (Nat.totient d : ℝ) ^ 2 := by
                  rw [Finset.mul_sum, ← Finset.sum_filter]
          rw [hfactor]
          apply mul_le_mul_of_nonneg_left hdsum
          apply mul_nonneg
          · apply mul_nonneg
            · exact mul_nonneg (hnu _) (F_nonneg h _)
            · exact mul_nonneg (hnu _) (F_nonneg h _)
          · apply mul_nonneg
            · exact mul_nonneg (by norm_num) hlog
            · exact F_nonneg h _
        · rw [if_neg hcond]
          apply Finset.sum_nonpos
          intro d _
          rw [if_neg (fun hc => hcond ⟨hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩)]
    _ = 8 * (2 + Real.log h) * (P q) ^ 3 * U3 q h := by
        rw [coinc_U3_triple, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x₂ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x₃ _
        by_cases hcond : b ≠ 0 ∧ 1 < den q x₂ ∧ 1 < den q x₃ ∧ x₂ + x₃ = -b
        · rw [if_pos hcond, if_pos hcond]
          unfold nu
          field_simp
        · rw [if_neg hcond, if_neg hcond]
          ring

/-- Bound for the set `𝒞` (one choice of equal pair). -/
private theorem coinc_C01_le {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (hh : 2 ≤ h) :
    (∑ x ∈ Finset.univ.filter (coinc_C01 q), coinc_w q h x)
      ≤ 36 * (h : ℝ) * (P q) ^ 16
        + 8 * (2 + Real.log h) * (P q) ^ 3 * U3 q h := by
  classical
  have hsplit : (∑ x ∈ Finset.univ.filter (coinc_C01 q), coinc_w q h x)
      = (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
            coinc_C01 q x ∧ x 0 + x 1 = 0), coinc_w q h x)
        + ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
            coinc_C01 q x ∧ x 0 + x 1 ≠ 0), coinc_w q h x := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (coinc_C01 q))
      (fun x : Fin 4 → ZMod q => x 0 + x 1 = 0) (coinc_w q h)]
    congr 1
    · apply Finset.sum_congr _ (fun x _ => rfl)
      ext x
      simp [and_assoc]
    · apply Finset.sum_congr _ (fun x _ => rfl)
      ext x
      simp [and_assoc]
  rw [hsplit]
  have h1 := coinc_C01_diag_le hq1 hsf hh
  have h2 := coinc_C01_offdiag_le hq1 hsf hh
  linarith [h1, h2]


/-- The six permutations putting each pair of indices first. -/
private def coinc_perms : List (Equiv.Perm (Fin 4)) :=
  [1, Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 0 2, Equiv.swap 0 3,
    (Equiv.swap 0 2).trans (Equiv.swap 1 3)]

private theorem coinc_isType22_comp {v : Fin 4 → ℕ} (e : Equiv.Perm (Fin 4)) :
    isType22 (v ∘ e) ↔ isType22 v := by
  have himg : Finset.univ.image (v ∘ e) = Finset.univ.image v := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by simp [Function.comp_apply]⟩
  constructor
  · intro h
    constructor
    · rw [← himg]
      exact h.1
    · intro d hd
      rw [← himg] at hd
      have hfiber : (Finset.univ.filter (fun i => v i = d)).card
          = (Finset.univ.filter (fun i => (v ∘ e) i = d)).card := by
        apply Finset.card_bij (fun i _ => e.symm i)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          show v (e (e.symm i)) = d
          rw [Equiv.apply_symm_apply]
          exact hi
        · intro i _ j _ hij
          exact e.symm.injective hij
        · intro i hi
          refine ⟨e i, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
      rw [hfiber]
      exact h.2 d hd
  · intro h
    constructor
    · rw [himg]
      exact h.1
    · intro d hd
      rw [himg] at hd
      have hfiber : (Finset.univ.filter (fun i => (v ∘ e) i = d)).card
          = (Finset.univ.filter (fun i => v i = d)).card := by
        apply Finset.card_bij (fun i _ => e i)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro i _ j _ hij
          exact e.injective hij
        · intro i hi
          refine ⟨e.symm i, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          show v (e (e.symm i)) = d
          rw [Equiv.apply_symm_apply]
          exact hi
      rw [hfiber]
      exact h.2 d hd

/-- Permuting coordinates does not change the `𝒞` sum. -/
private theorem coinc_C01_perm_sum {q h : ℕ} [NeZero q] (e : Equiv.Perm (Fin 4)) :
    (∑ x : Fin 4 → ZMod q,
        if (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
            ∧ den q (x (e 0)) = den q (x (e 1))
            ∧ ¬ isType22 (fun i => den q (x i)) then coinc_w q h x else 0)
      = ∑ x ∈ Finset.univ.filter (coinc_C01 q), coinc_w q h x := by
  classical
  conv_rhs => rw [Finset.sum_filter]
  let hequiv : (Fin 4 → ZMod q) ≃ (Fin 4 → ZMod q) :=
    { toFun := fun x : Fin 4 → ZMod q => x ∘ e
      invFun := fun y : Fin 4 → ZMod q => y ∘ e.symm
      left_inv := fun x => by
        funext i
        simp [Function.comp_apply]
      right_inv := fun y => by
        funext i
        simp [Function.comp_apply] }
  rw [← Equiv.sum_comp hequiv (fun y => if coinc_C01 q y then coinc_w q h y else 0)]
  apply Finset.sum_congr rfl
  intro x _
  show (if (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
        ∧ den q (x (e 0)) = den q (x (e 1))
        ∧ ¬ isType22 (fun i => den q (x i)) then coinc_w q h x else 0)
    = if coinc_C01 q (x ∘ e) then coinc_w q h (x ∘ e) else 0
  have hw : coinc_w q h (x ∘ e) = coinc_w q h x := by
    unfold coinc_w
    exact Equiv.prod_comp e (fun i => nu q (x i) * F_weight h (zmodToCircle q (x i)))
  have hcond : coinc_C01 q (x ∘ e)
      ↔ (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
        ∧ den q (x (e 0)) = den q (x (e 1))
        ∧ ¬ isType22 (fun i => den q (x i)) := by
    unfold coinc_C01
    constructor
    · rintro ⟨hden, hsum, h01, hnot⟩
      refine ⟨fun i => ?_, ?_, h01, ?_⟩
      · have := hden (e.symm i)
        simpa [Function.comp_apply] using this
      · have : (∑ i, (x ∘ e) i) = ∑ i, x i := Equiv.sum_comp e x
        rw [this] at hsum
        exact hsum
      · intro h22
        apply hnot
        have hcomp : (fun i => den q ((x ∘ e) i)) = (fun i => den q (x i)) ∘ e := rfl
        rw [hcomp]
        exact (coinc_isType22_comp e).mpr h22
    · rintro ⟨hden, hsum, h01, hnot⟩
      refine ⟨fun i => hden (e i), ?_, h01, ?_⟩
      · have : (∑ i, (x ∘ e) i) = ∑ i, x i := Equiv.sum_comp e x
        rw [this]
        exact hsum
      · intro h22
        apply hnot
        have hcomp : (fun i => den q ((x ∘ e) i)) = (fun i => den q (x i)) ∘ e := rfl
        rw [hcomp] at h22
        exact (coinc_isType22_comp e).mp h22
  by_cases hc : (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
      ∧ den q (x (e 0)) = den q (x (e 1))
      ∧ ¬ isType22 (fun i => den q (x i))
  · rw [if_pos hc, if_pos (hcond.mpr hc), hw]
  · rw [if_neg hc, if_neg (fun h => hc (hcond.mp h))]

/-- Covering: coincident sum is at most six times the `𝒞` sum. -/
private theorem coinc_coincSum_le_six_C01 {q h : ℕ} [NeZero q] :
    coincSum q h ≤ 6 * ∑ x ∈ Finset.univ.filter (coinc_C01 q), coinc_w q h x := by
  classical
  rw [coinc_coincSum_eq]
  have hexists : ∀ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
          ∧ isType4_31_211 (fun i => den q (x i))),
      ∃ e ∈ coinc_perms,
        (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
          ∧ den q (x (e 0)) = den q (x (e 1))
          ∧ ¬ isType22 (fun i => den q (x i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hden, hsum, htype⟩ := hx
    obtain ⟨hnotinj, hnot22⟩ := htype
    have hex : ∃ i j : Fin 4, i ≠ j ∧ den q (x i) = den q (x j) := by
      by_contra hcon
      push_neg at hcon
      apply hnotinj
      intro i j hij
      by_contra hne
      exact hcon i j hne hij
    obtain ⟨i, j, hij_ne, hij⟩ := hex
    fin_cases i <;> fin_cases j <;> simp_all [coinc_perms, Equiv.swap_apply_def]
  calc (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
            ∧ isType4_31_211 (fun i => den q (x i))), coinc_w q h x)
      ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
            (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
              ∧ isType4_31_211 (fun i => den q (x i))),
          ∑ e ∈ coinc_perms.toFinset,
            if (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
                ∧ den q (x (e 0)) = den q (x (e 1))
                ∧ ¬ isType22 (fun i => den q (x i)) then coinc_w q h x else 0 := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨e, he, hcond⟩ := hexists x hx
        calc coinc_w q h x
            = if (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
                  ∧ den q (x (e 0)) = den q (x (e 1))
                  ∧ ¬ isType22 (fun i => den q (x i)) then coinc_w q h x else 0 := by
              rw [if_pos hcond]
          _ ≤ ∑ e' ∈ coinc_perms.toFinset,
                if (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
                    ∧ den q (x (e' 0)) = den q (x (e' 1))
                    ∧ ¬ isType22 (fun i => den q (x i)) then coinc_w q h x else 0 := by
              apply Finset.single_le_sum (f := fun e' : Equiv.Perm (Fin 4) =>
                if (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
                    ∧ den q (x (e' 0)) = den q (x (e' 1))
                    ∧ ¬ isType22 (fun i => den q (x i)) then coinc_w q h x else 0)
              · intro e' _
                split
                · exact coinc_w_nonneg x
                · exact le_rfl
              · simp [List.mem_toFinset, he]
    _ = ∑ e ∈ coinc_perms.toFinset,
          ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
              (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
                ∧ isType4_31_211 (fun i => den q (x i))),
            if (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
                ∧ den q (x (e 0)) = den q (x (e 1))
                ∧ ¬ isType22 (fun i => den q (x i)) then coinc_w q h x else 0 :=
        Finset.sum_comm
    _ ≤ ∑ e ∈ coinc_perms.toFinset,
          ∑ x : Fin 4 → ZMod q,
            if (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
                ∧ den q (x (e 0)) = den q (x (e 1))
                ∧ ¬ isType22 (fun i => den q (x i)) then coinc_w q h x else 0 := by
        apply Finset.sum_le_sum
        intro e _
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro x _ _
        split
        · exact coinc_w_nonneg x
        · exact le_rfl
    _ = ∑ _e ∈ coinc_perms.toFinset,
          ∑ x ∈ Finset.univ.filter (coinc_C01 q), coinc_w q h x := by
        apply Finset.sum_congr rfl
        intro e _
        exact coinc_C01_perm_sum e
    _ = 6 * ∑ x ∈ Finset.univ.filter (coinc_C01 q), coinc_w q h x := by
        rw [Finset.sum_const, show coinc_perms.toFinset.card = 6 from by decide]
        simp [nsmul_eq_mul]

/-! ## `lem_coinc` -/

-- \label{lem:coinc}
theorem lem_coinc :
    (∀ (q h : ℕ) [NeZero q], 1 < q → Squarefree q → 2 ≤ h →
      coincSum q h ≤
        6 * (36 * (h : ℝ) * (P q) ^ 16 +
             8 * (2 + Real.log h) * (P q) ^ 3 * U3 q h)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (q h : ℕ) [NeZero q], 1 < q → Squarefree q → 2 ≤ h →
      coincSum q h ≤ C * (h : ℝ) * (1 + Real.log h) ^ 17 * (P q) ^ 35) := by
  have hfirst : ∀ (q h : ℕ) [NeZero q], 1 < q → Squarefree q → 2 ≤ h →
      coincSum q h ≤
        6 * (36 * (h : ℝ) * (P q) ^ 16 +
             8 * (2 + Real.log h) * (P q) ^ 3 * U3 q h) := by
    intro q h _ hq1 hqsf hh
    calc coincSum q h
        ≤ 6 * ∑ x ∈ Finset.univ.filter (coinc_C01 q), coinc_w q h x :=
          coinc_coincSum_le_six_C01
      _ ≤ 6 * (36 * (h : ℝ) * (P q) ^ 16
            + 8 * (2 + Real.log h) * (P q) ^ 3 * U3 q h) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact coinc_C01_le hq1 hqsf hh
  refine ⟨hfirst, ?_⟩
  obtain ⟨C, hC, hU3⟩ := prop_U3
  refine ⟨216 + 96 * C, by positivity, ?_⟩
  intro q h _ hq1 hqsf hh
  have hP : (1 : ℝ) ≤ P q := P_ge_one (by omega)
  have hlog : 0 ≤ Real.log (h : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have h1log : (1 : ℝ) ≤ 1 + Real.log h := by linarith
  have hU := hU3 q h hq1 hqsf hh
  have hmain := hfirst q h hq1 hqsf hh
  -- bound the two terms separately
  have hterm1 : 6 * (36 * (h : ℝ) * (P q) ^ 16)
      ≤ 216 * ((h : ℝ) * (1 + Real.log h) ^ 17 * (P q) ^ 35) := by
    have hP16 : (P q) ^ 16 ≤ (P q) ^ 35 :=
      pow_le_pow_right₀ hP (by norm_num)
    have hlog17 : (1 : ℝ) ≤ (1 + Real.log h) ^ 17 :=
      one_le_pow₀ h1log
    nlinarith [mul_le_mul_of_nonneg_left hP16 (by positivity : (0:ℝ) ≤ h),
      mul_nonneg (by positivity : (0:ℝ) ≤ (h : ℝ) * (P q) ^ 35)
        (by linarith [hlog17] : (0:ℝ) ≤ (1 + Real.log h) ^ 17 - 1)]
  have hU3nn : 0 ≤ U3 q h := by
    rw [coinc_U3_eq]
    apply Finset.sum_nonneg
    intro x _
    exact coinc_w_nonneg x
  have hterm2 : 6 * (8 * (2 + Real.log h) * (P q) ^ 3 * U3 q h)
      ≤ 96 * C * ((h : ℝ) * (1 + Real.log h) ^ 17 * (P q) ^ 35) := by
    have h2log : 2 + Real.log h ≤ 2 * (1 + Real.log h) := by linarith
    have hP3 : (0:ℝ) ≤ (P q) ^ 3 := by positivity
    have hU3' : (P q) ^ 3 * U3 q h
        ≤ C * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 35 := by
      calc (P q) ^ 3 * U3 q h
          ≤ (P q) ^ 3 * (C * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 32) :=
            mul_le_mul_of_nonneg_left hU hP3
        _ = C * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 35 := by ring
    have hlogpos : (0:ℝ) ≤ 2 + Real.log h := by linarith
    calc 6 * (8 * (2 + Real.log h) * (P q) ^ 3 * U3 q h)
        = 48 * (2 + Real.log h) * ((P q) ^ 3 * U3 q h) := by ring
      _ ≤ 48 * (2 * (1 + Real.log h))
            * (C * (h : ℝ) * (1 + Real.log h) ^ 16 * (P q) ^ 35) := by
          apply mul_le_mul _ hU3' _ _
          · linarith [h2log]
          · exact mul_nonneg hP3 hU3nn
          · exact mul_nonneg (by norm_num) (by linarith [hlogpos])
      _ = 96 * C * ((h : ℝ) * (1 + Real.log h) ^ 17 * (P q) ^ 35) := by ring
  calc coincSum q h
      ≤ 6 * (36 * (h : ℝ) * (P q) ^ 16
            + 8 * (2 + Real.log h) * (P q) ^ 3 * U3 q h) := hmain
    _ = 6 * (36 * (h : ℝ) * (P q) ^ 16)
          + 6 * (8 * (2 + Real.log h) * (P q) ^ 3 * U3 q h) := by ring
    _ ≤ 216 * ((h : ℝ) * (1 + Real.log h) ^ 17 * (P q) ^ 35)
          + 96 * C * ((h : ℝ) * (1 + Real.log h) ^ 17 * (P q) ^ 35) :=
        add_le_add hterm1 hterm2
    _ = (216 + 96 * C) * (h : ℝ) * (1 + Real.log h) ^ 17 * (P q) ^ 35 := by ring


/-! ## Helpers for `lem_22` and `prop_old` -/

private theorem coinc_norm_cw_le {k q h : ℕ} [NeZero q] (x : Fin k → ZMod q) :
    ‖coinc_cw q h x‖ ≤ coinc_w q h x := by
  unfold coinc_cw coinc_w nu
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
          apply mul_le_mul _ (coinc_norm_E_circle_le h _) (norm_nonneg _)
          · positivity
          · exact div_le_div_of_nonneg_right hmu hphi.le

private theorem coinc_E_circle_neg (h : ℕ) (y : AddCircle (1 : ℝ)) :
    E_circle h (-y) = starRingEnd ℂ (E_circle h y) := by
  induction y using Quotient.inductionOn with
  | _ α =>
    have hneg : (-((α : ℝ) : AddCircle (1 : ℝ))) = ((-α : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← AddCircle.coe_neg]
    rw [hneg, coinc_E_circle_coe, coinc_E_circle_coe]
    unfold E_sum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    unfold eExp
    rw [← Complex.exp_conj]
    congr 1
    apply Complex.ext <;> simp <;> ring

private theorem coinc_not_isType22_of_three {v : Fin 4 → ℕ} {a b c : ℕ}
    (ha : a ∈ Finset.univ.image v) (hb : b ∈ Finset.univ.image v)
    (hc : c ∈ Finset.univ.image v) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ isType22 v := by
  intro h22
  have hsub : ({a, b, c} : Finset ℕ) ⊆ Finset.univ.image v := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have := Finset.card_le_card hsub
  rw [hcard, h22.1] at this
  omega

private theorem coinc_isType22_iff {v : Fin 4 → ℕ} :
    isType22 v ↔
      (v 0 = v 1 ∧ v 2 = v 3 ∧ v 0 ≠ v 2)
        ∨ (v 0 = v 2 ∧ v 1 = v 3 ∧ v 0 ≠ v 1)
        ∨ (v 0 = v 3 ∧ v 1 = v 2 ∧ v 0 ≠ v 1) := by
  constructor
  · intro h22
    have hmem : v 0 ∈ Finset.univ.image v := by
      simp
    have hfiber := h22.2 (v 0) hmem
    obtain ⟨a, b, hab, hF⟩ := Finset.card_eq_two.mp hfiber
    have h0mem : (0 : Fin 4) ∈ Finset.univ.filter (fun i => v i = v 0) := by simp
    rw [hF] at h0mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem
    -- the other element of the fibre
    obtain ⟨j, hj0, hFj⟩ : ∃ j : Fin 4, j ≠ 0 ∧
        Finset.univ.filter (fun i => v i = v 0) = {0, j} := by
      rcases h0mem with rfl | rfl
      · exact ⟨b, fun h => hab h.symm, by rw [hF]⟩
      · exact ⟨a, hab, by
          rw [hF]
          ext i
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto⟩
    have hvin : ∀ i : Fin 4, v i = v 0 ↔ i = 0 ∨ i = j := by
      intro i
      have : i ∈ Finset.univ.filter (fun i => v i = v 0) ↔ v i = v 0 := by simp
      rw [hFj] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.symm
    have hvj : v j = v 0 := (hvin j).mpr (Or.inr rfl)
    fin_cases j
    · exact absurd rfl hj0
    · -- j = 1
      left
      have hv2 : v 2 ≠ v 0 := by
        intro h
        rcases (hvin 2).mp h with h' | h'
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
      have hv3 : v 3 ≠ v 0 := by
        intro h
        rcases (hvin 3).mp h with h' | h'
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
      have hv23 : v 2 = v 3 := by
        by_contra hne
        exact coinc_not_isType22_of_three (v := v) (a := v 0) (b := v 2) (c := v 3)
          (by simp) (by simp) (by simp)
          (Ne.symm hv2) (Ne.symm hv3) hne h22
      exact ⟨hvj.symm, hv23, Ne.symm hv2⟩
    · -- j = 2
      right; left
      have hv1 : v 1 ≠ v 0 := by
        intro h
        rcases (hvin 1).mp h with h' | h'
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
      have hv3 : v 3 ≠ v 0 := by
        intro h
        rcases (hvin 3).mp h with h' | h'
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
      have hv13 : v 1 = v 3 := by
        by_contra hne
        exact coinc_not_isType22_of_three (v := v) (a := v 0) (b := v 1) (c := v 3)
          (by simp) (by simp) (by simp)
          (Ne.symm hv1) (Ne.symm hv3) hne h22
      exact ⟨hvj.symm, hv13, Ne.symm hv1⟩
    · -- j = 3
      right; right
      have hv1 : v 1 ≠ v 0 := by
        intro h
        rcases (hvin 1).mp h with h' | h'
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
      have hv2 : v 2 ≠ v 0 := by
        intro h
        rcases (hvin 2).mp h with h' | h'
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
      have hv12 : v 1 = v 2 := by
        by_contra hne
        exact coinc_not_isType22_of_three (v := v) (a := v 0) (b := v 1) (c := v 2)
          (by simp) (by simp) (by simp)
          (Ne.symm hv1) (Ne.symm hv2) hne h22
      exact ⟨hvj.symm, hv12, Ne.symm hv1⟩
  · rintro (⟨h01, h23, hne⟩ | ⟨h02, h13, hne⟩ | ⟨h03, h12, hne⟩)
    · exact coinc_isType22_of_pair h01 h23 hne
    · have hw : isType22 (v ∘ Equiv.swap 1 2) := by
        apply coinc_isType22_of_pair (v := v ∘ Equiv.swap 1 2)
        · show v ((Equiv.swap 1 2) 0) = v ((Equiv.swap 1 2) 1)
          simp [Equiv.swap_apply_def, h02]
        · show v ((Equiv.swap 1 2) 2) = v ((Equiv.swap 1 2) 3)
          simp [Equiv.swap_apply_def, h13]
        · show v ((Equiv.swap 1 2) 0) ≠ v ((Equiv.swap 1 2) 2)
          simp [Equiv.swap_apply_def, hne]
      have hv : v = (v ∘ Equiv.swap 1 2) ∘ Equiv.swap 1 2 := by
        funext i
        fin_cases i <;> simp [Equiv.swap_apply_def]
      rw [hv]
      exact (coinc_isType22_comp _).mpr hw
    · have hw : isType22 (v ∘ Equiv.swap 1 3) := by
        apply coinc_isType22_of_pair (v := v ∘ Equiv.swap 1 3)
        · show v ((Equiv.swap 1 3) 0) = v ((Equiv.swap 1 3) 1)
          simp [Equiv.swap_apply_def, h03]
        · show v ((Equiv.swap 1 3) 2) = v ((Equiv.swap 1 3) 3)
          simp [Equiv.swap_apply_def, h12]
        · show v 0 ≠ v 2
          rw [← h12]
          exact hne
      have hv : v = (v ∘ Equiv.swap 1 3) ∘ Equiv.swap 1 3 := by
        funext i
        fin_cases i <;> simp [Equiv.swap_apply_def]
      rw [hv]
      exact (coinc_isType22_comp _).mpr hw


/-- Denominator of the element `a/d` viewed in `ZMod q`. -/
private theorem coinc_den_natCast_mul {q d a : ℕ} [NeZero q] (hdvd : d ∣ q)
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

private theorem coinc_circle_natCast_mul {q d a : ℕ} [NeZero q] (hdvd : d ∣ q)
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
private theorem coinc_coord_of_den {q d h : ℕ} [NeZero q] (hdvd : d ∣ q)
    (hd : 1 < d) {x : ZMod q} (hden : den q x = d) :
    1 ≤ x.val / (q / d) ∧ x.val / (q / d) < d
      ∧ Nat.Coprime (x.val / (q / d)) d
      ∧ x = (((q / d * (x.val / (q / d)) : ℕ)) : ZMod q)
      ∧ E_circle h (zmodToCircle q x)
          = E_sum h (((x.val / (q / d) : ℕ) : ℝ) / (d : ℝ)) := by
  have hqd : 0 < q / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) (by omega)
  have hdvdval : (q / d) ∣ x.val := coinc_dvd_val_of_den_eq hdvd (by omega) hden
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
    have hgcd := coinc_gcd_eq hdvd (by omega) hden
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
    conv_lhs => rw [hxeq, coinc_circle_natCast_mul hdvd hd had]
    rfl
  exact ⟨ha1, had, hcop, hxeq, hE⟩

private theorem coinc_rat_sum_den_eq_one_iff {k q : ℕ} [NeZero q]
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
private theorem coinc_avec_sum_eq_sol {k q h : ℕ} [NeZero q] (qvec : Fin k → ℕ)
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
      exact coinc_den_natCast_mul (hqvec' i).1 (by have := (hqvec' i).2; omega)
        (ha1 i).2
    · have hdvd : q ∣ ∑ i, (q / qvec i) * a i :=
        (coinc_rat_sum_den_eq_one_iff hqvec' a).mp hden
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
        have hc := coinc_coord_of_den (h := h) (hqvec' i).1 (hqvec' i).2 (hden i)
        exact ⟨⟨hc.1, hc.2.1.le⟩, hc.2.2.1⟩
      · apply (coinc_rat_sum_den_eq_one_iff hqvec' _).mpr
        have hsumcast : ((∑ i, (q / qvec i) * ((x i).val / (q / qvec i)) : ℕ) : ZMod q)
            = 0 := by
          rw [Nat.cast_sum]
          rw [← hxsum]
          apply Finset.sum_congr rfl
          intro i _
          have hc := coinc_coord_of_den (h := h) (hqvec' i).1 (hqvec' i).2 (hden i)
          exact hc.2.2.2.1.symm
        exact (ZMod.natCast_eq_zero_iff _ _).mp hsumcast
    · funext i
      have hc := coinc_coord_of_den (h := h) (hqvec' i).1 (hqvec' i).2 (hden i)
      exact hc.2.2.2.1.symm
  · intro a ha
    apply Finset.prod_congr rfl
    intro i _
    rw [coinc_circle_natCast_mul (hqvec' i).1 (hqvec' i).2 (ha_lt a ha i)]
    exact (coinc_E_circle_coe h _).symm

/-- Bridge: `V_moment_C` as a sum over solution tuples. -/
private theorem coinc_V_eq {k q h : ℕ} [NeZero q] :
    V_moment_C k q h
      = ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0), coinc_cw q h x := by
  classical
  unfold V_moment_C
  have hterm : ∀ qvec : Fin k → ℕ, (∀ i, qvec i ∈ q.divisors.erase 1) →
      (∏ i : Fin k, ((ArithmeticFunction.moebius (qvec i) : ℂ)
          / (Nat.totient (qvec i) : ℂ)))
        * ∑ avec ∈ (Fintype.piFinset (fun i : Fin k =>
            (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
            (fun a => (∑ i : Fin k, (a i : ℚ) / (qvec i : ℚ)).den = 1),
          ∏ i : Fin k, E_sum h ((avec i : ℝ) / (qvec i : ℝ))
      = ∑ x ∈ Sol q qvec, coinc_cw q h x := by
    intro qvec hqvec
    rw [coinc_avec_sum_eq_sol qvec hqvec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Sol, Finset.mem_filter, Fintype.mem_piFinset] at hx
    unfold coinc_cw
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi := hx.1 i
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi]
  rw [Finset.sum_congr rfl (fun qvec hqvec => hterm qvec (by
    simpa [Fintype.mem_piFinset] using hqvec))]
  have hsum := coinc_sum_qvec_sol (q := q) (k := k) (fun _ => True) (coinc_cw q h)
  simp only [Finset.filter_true] at hsum
  rw [hsum]
  apply Finset.sum_congr _ (fun x _ => rfl)
  ext x
  simp [and_assoc]


/-- `v(d) = φ(d)⁻² ∑_{x ∈ ℱ(d)} ‖E(x)‖²`. -/
private noncomputable def coinc_v (q h d : ℕ) [NeZero q] : ℝ :=
  ((Nat.totient d : ℝ))⁻¹ ^ 2
    * ∑ x ∈ Fset q d, ‖E_circle h (zmodToCircle q x)‖ ^ 2

private theorem coinc_v_nonneg {q h d : ℕ} [NeZero q] : 0 ≤ coinc_v q h d := by
  unfold coinc_v
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro x _
  positivity

/-- `V_2` as the sum of `v(d)` over `d ∣ q`, `d > 1` (for squarefree `q`). -/
private theorem coinc_V2_eq {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) :
    V_moment_C 2 q h
      = ((∑ d ∈ q.divisors.erase 1, coinc_v q h d : ℝ) : ℂ) := by
  classical
  rw [coinc_V_eq]
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin 2 → ZMod q =>
        (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0), coinc_cw q h x)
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
            rw [coinc_den_neg, hzF]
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
        rw [hx1, coinc_den_neg]
      have hdsf : Squarefree (den q (x 0)) :=
        hsf.squarefree_of_dvd (den_dvd q (x 0))
      have hmu : (ArithmeticFunction.moebius (den q (x 0)) : ℂ) ^ 2 = 1 := by
        have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hdsf
        exact_mod_cast h
      unfold coinc_cw
      rw [Fin.prod_univ_two, hden1]
      have hE1 : E_circle h (zmodToCircle q (x 1))
          = starRingEnd ℂ (E_circle h (zmodToCircle q (x 0))) := by
        rw [hx1, zmodToCircle_neg, coinc_E_circle_neg]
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
  unfold coinc_v
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  push_cast
  ring

private theorem coinc_sum_v_sq_le {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (hh : 2 ≤ h) :
    (∑ d ∈ q.divisors.erase 1, (coinc_v q h d) ^ 2)
      ≤ 36 * (h : ℝ) * (P q) ^ 16 := by
  calc (∑ d ∈ q.divisors.erase 1, (coinc_v q h d) ^ 2)
      ≤ ∑ d ∈ q.divisors.erase 1,
          ((Nat.totient d : ℝ))⁻¹ ^ 4
            * (∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2) ^ 2 := by
        apply Finset.sum_le_sum
        intro d _
        have hvle : coinc_v q h d
            ≤ ((Nat.totient d : ℝ))⁻¹ ^ 2
              * ∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2 := by
          unfold coinc_v
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro x _
          exact pow_le_pow_left₀ (norm_nonneg _) (coinc_norm_E_circle_le h _) 2
        calc (coinc_v q h d) ^ 2
            ≤ (((Nat.totient d : ℝ))⁻¹ ^ 2
                * ∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2) ^ 2 :=
              pow_le_pow_left₀ coinc_v_nonneg hvle 2
          _ = ((Nat.totient d : ℝ))⁻¹ ^ 4
                * (∑ x ∈ Fset q d, (F_weight h (zmodToCircle q x)) ^ 2) ^ 2 := by
              ring
    _ ≤ 36 * (h : ℝ) * (P q) ^ 16 := coinc_diag_euler_le hq1 hsf hh

/-- One type-22 pattern: denominators `(d, d, d', d')`, `d ≠ d'`. -/
private def coinc_pat (q : ℕ) [NeZero q] (x : Fin 4 → ZMod q) : Prop :=
  (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
    ∧ den q (x 0) = den q (x 1) ∧ den q (x 2) = den q (x 3)
    ∧ den q (x 0) ≠ den q (x 2)

private instance (q : ℕ) [NeZero q] : DecidablePred (coinc_pat q) := fun x => by
  unfold coinc_pat
  infer_instance

private theorem coinc_cw_comp_perm {q h : ℕ} [NeZero q] (e : Equiv.Perm (Fin 4))
    (x : Fin 4 → ZMod q) :
    coinc_cw q h (x ∘ e) = coinc_cw q h x := by
  unfold coinc_cw
  exact Equiv.prod_comp e
    (fun i => ((ArithmeticFunction.moebius (den q (x i)) : ℂ)
      / (Nat.totient (den q (x i)) : ℂ)) * E_circle h (zmodToCircle q (x i)))

private theorem coinc_filter_cw_perm {q h : ℕ} [NeZero q]
    (P : (Fin 4 → ZMod q) → Prop) [DecidablePred P] (e : Equiv.Perm (Fin 4)) :
    (∑ x ∈ Finset.univ.filter (fun x => P (x ∘ e)), coinc_cw q h x)
      = ∑ x ∈ Finset.univ.filter P, coinc_cw q h x := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  let hequiv : (Fin 4 → ZMod q) ≃ (Fin 4 → ZMod q) :=
    { toFun := fun x : Fin 4 → ZMod q => x ∘ e
      invFun := fun y : Fin 4 → ZMod q => y ∘ e.symm
      left_inv := fun x => by
        funext i
        simp [Function.comp_apply]
      right_inv := fun y => by
        funext i
        simp [Function.comp_apply] }
  rw [← Equiv.sum_comp hequiv (fun y => if P y then coinc_cw q h y else 0)]
  apply Finset.sum_congr rfl
  intro x _
  show (if P (x ∘ e) then coinc_cw q h x else 0)
    = if P (x ∘ e) then coinc_cw q h (x ∘ e) else 0
  rw [coinc_cw_comp_perm]

/-- `Sigma22` is three times one pattern sum. -/
private theorem coinc_Sigma22_eq_three_pat {q h : ℕ} [NeZero q] :
    Sigma22 q h
      = 3 * ∑ x ∈ Finset.univ.filter (coinc_pat q), coinc_cw q h x := by
  classical
  rw [coinc_Sigma22_eq]
  have hpat2 : (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
          ∧ den q (x 0) = den q (x 2) ∧ den q (x 1) = den q (x 3)
          ∧ den q (x 0) ≠ den q (x 1)), coinc_cw q h x)
      = ∑ x ∈ Finset.univ.filter (coinc_pat q), coinc_cw q h x := by
    have h := coinc_filter_cw_perm (q := q) (h := h) (coinc_pat q) (Equiv.swap 1 2)
    rw [← h]
    apply Finset.sum_congr _ (fun x _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold coinc_pat
    constructor
    · rintro ⟨hden, hsum, h02, h13, hne⟩
      refine ⟨fun i => hden ((Equiv.swap 1 2) i), ?_, ?_, ?_, ?_⟩
      · have : (∑ i, (x ∘ Equiv.swap 1 2) i) = ∑ i, x i :=
          Equiv.sum_comp (Equiv.swap 1 2) x
        rw [this]
        exact hsum
      · show den q (x 0) = den q (x 2)
        exact h02
      · show den q (x 1) = den q (x 3)
        exact h13
      · show den q (x 0) ≠ den q (x 1)
        exact hne
    · rintro ⟨hden, hsum, h02, h13, hne⟩
      refine ⟨fun i => ?_, ?_, h02, h13, hne⟩
      · have := hden ((Equiv.swap 1 2).symm i)
        simpa [Function.comp_apply] using this
      · have : (∑ i, (x ∘ Equiv.swap 1 2) i) = ∑ i, x i :=
          Equiv.sum_comp (Equiv.swap 1 2) x
        rw [this] at hsum
        exact hsum
  have hpat3 : (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
          ∧ den q (x 0) = den q (x 3) ∧ den q (x 1) = den q (x 2)
          ∧ den q (x 0) ≠ den q (x 1)), coinc_cw q h x)
      = ∑ x ∈ Finset.univ.filter (coinc_pat q), coinc_cw q h x := by
    have h := coinc_filter_cw_perm (q := q) (h := h) (coinc_pat q) (Equiv.swap 1 3)
    rw [← h]
    apply Finset.sum_congr _ (fun x _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold coinc_pat
    constructor
    · rintro ⟨hden, hsum, h03, h12, hne⟩
      refine ⟨fun i => hden ((Equiv.swap 1 3) i), ?_, ?_, ?_, ?_⟩
      · have : (∑ i, (x ∘ Equiv.swap 1 3) i) = ∑ i, x i :=
          Equiv.sum_comp (Equiv.swap 1 3) x
        rw [this]
        exact hsum
      · show den q (x 0) = den q (x 3)
        exact h03
      · show den q (x 2) = den q (x 1)
        exact h12.symm
      · show den q (x 0) ≠ den q (x 2)
        intro h02
        apply hne
        rw [h02, ← h12]
    · rintro ⟨hden, hsum, h03, h21, hne02⟩
      refine ⟨fun i => ?_, ?_, h03, h21.symm, ?_⟩
      · have := hden ((Equiv.swap 1 3).symm i)
        simpa [Function.comp_apply] using this
      · have : (∑ i, (x ∘ Equiv.swap 1 3) i) = ∑ i, x i :=
          Equiv.sum_comp (Equiv.swap 1 3) x
        rw [this] at hsum
        exact hsum
      · intro h01
        have h21' : den q (x 2) = den q (x 1) := h21
        have hne02' : den q (x 0) ≠ den q (x 2) := hne02
        apply hne02'
        rw [h01, ← h21']
  have hsplit : (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
          ∧ isType22 (fun i => den q (x i))), coinc_cw q h x)
      = (∑ x ∈ Finset.univ.filter (coinc_pat q), coinc_cw q h x)
        + (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
            (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
              ∧ den q (x 0) = den q (x 2) ∧ den q (x 1) = den q (x 3)
              ∧ den q (x 0) ≠ den q (x 1)), coinc_cw q h x)
        + (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
            (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
              ∧ den q (x 0) = den q (x 3) ∧ den q (x 1) = den q (x 2)
              ∧ den q (x 0) ≠ den q (x 1)), coinc_cw q h x) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hden : ∀ i, 1 < den q (x i)
    · by_cases hsum : (∑ i, x i) = 0
      · have hiff := coinc_isType22_iff (v := fun i => den q (x i))
        by_cases h1 : den q (x 0) = den q (x 1) ∧ den q (x 2) = den q (x 3)
            ∧ den q (x 0) ≠ den q (x 2)
        · have h22 : isType22 (fun i => den q (x i)) := hiff.mpr (Or.inl h1)
          have hnot2 : ¬ (den q (x 0) = den q (x 2) ∧ den q (x 1) = den q (x 3)
              ∧ den q (x 0) ≠ den q (x 1)) := fun h => h1.2.2 h.1
          have hnot3 : ¬ (den q (x 0) = den q (x 3) ∧ den q (x 1) = den q (x 2)
              ∧ den q (x 0) ≠ den q (x 1)) := by
            rintro ⟨h03, h12, -⟩
            apply h1.2.2
            exact h03.trans h1.2.1.symm
          simp only [coinc_pat]
          rw [if_pos ⟨hden, hsum, h22⟩,
            if_pos ⟨hden, hsum, h1.1, h1.2.1, h1.2.2⟩,
            if_neg (fun h => hnot2 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩),
            if_neg (fun h => hnot3 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)]
          simp
        · by_cases h2 : den q (x 0) = den q (x 2) ∧ den q (x 1) = den q (x 3)
              ∧ den q (x 0) ≠ den q (x 1)
          · have h22 : isType22 (fun i => den q (x i)) := hiff.mpr (Or.inr (Or.inl h2))
            have hnot3 : ¬ (den q (x 0) = den q (x 3) ∧ den q (x 1) = den q (x 2)
                ∧ den q (x 0) ≠ den q (x 1)) := by
              rintro ⟨h03, h12, -⟩
              apply h2.2.2
              exact h2.1.trans h12.symm
            simp only [coinc_pat]
            rw [if_pos ⟨hden, hsum, h22⟩,
              if_neg (fun h => h1 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩),
              if_pos ⟨hden, hsum, h2.1, h2.2.1, h2.2.2⟩,
              if_neg (fun h => hnot3 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)]
            simp
          · by_cases h3 : den q (x 0) = den q (x 3) ∧ den q (x 1) = den q (x 2)
                ∧ den q (x 0) ≠ den q (x 1)
            · have h22 : isType22 (fun i => den q (x i)) :=
                hiff.mpr (Or.inr (Or.inr h3))
              simp only [coinc_pat]
              rw [if_pos ⟨hden, hsum, h22⟩,
                if_neg (fun h => h1 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩),
                if_neg (fun h => h2 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩),
                if_pos ⟨hden, hsum, h3.1, h3.2.1, h3.2.2⟩]
              simp
            · have hnot22 : ¬ isType22 (fun i => den q (x i)) := by
                intro h22
                rcases hiff.mp h22 with h | h | h
                · exact h1 h
                · exact h2 h
                · exact h3 h
              simp only [coinc_pat]
              rw [if_neg (fun h => hnot22 h.2.2),
                if_neg (fun h => h1 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩),
                if_neg (fun h => h2 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩),
                if_neg (fun h => h3 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)]
              simp
      · simp only [coinc_pat]
        rw [if_neg (fun h => hsum h.2.1),
          if_neg (fun h => hsum h.2.1),
          if_neg (fun h => hsum h.2.1),
          if_neg (fun h => hsum h.2.1)]
        simp
    · simp only [coinc_pat]
      rw [if_neg (fun h => hden h.1),
        if_neg (fun h => hden h.1),
        if_neg (fun h => hden h.1),
        if_neg (fun h => hden h.1)]
      simp
  rw [hsplit, hpat2, hpat3]
  ring


/-- A diagonal pair `(μ(d)/φ(d))² E(y)E(-y) = φ(d)⁻² ‖E(y)‖²`. -/
private theorem coinc_pair_factor {q h d : ℕ} [NeZero q] (hdsf : Squarefree d)
    (hd : 0 < d) (y : ZMod q) :
    ((ArithmeticFunction.moebius d : ℂ) / (Nat.totient d : ℂ))
        * E_circle h (zmodToCircle q y)
      * (((ArithmeticFunction.moebius d : ℂ) / (Nat.totient d : ℂ))
        * E_circle h (zmodToCircle q (-y)))
      = (((Nat.totient d : ℝ))⁻¹ ^ 2
          * ‖E_circle h (zmodToCircle q y)‖ ^ 2 : ℝ) := by
  have hmu : (ArithmeticFunction.moebius d : ℂ) ^ 2 = 1 := by
    have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hdsf
    exact_mod_cast h
  have hphi : ((Nat.totient d : ℂ)) ≠ 0 := by
    have hpos : 0 < Nat.totient d := Nat.totient_pos.mpr hd
    exact_mod_cast hpos.ne'
  have hE : E_circle h (zmodToCircle q (-y))
      = starRingEnd ℂ (E_circle h (zmodToCircle q y)) := by
    rw [zmodToCircle_neg, coinc_E_circle_neg]
  rw [hE]
  have hnorm : E_circle h (zmodToCircle q y)
      * starRingEnd ℂ (E_circle h (zmodToCircle q y))
      = ((‖E_circle h (zmodToCircle q y)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj]
    push_cast
    simp [Complex.normSq_eq_norm_sq]
  calc ((ArithmeticFunction.moebius d : ℂ) / (Nat.totient d : ℂ))
        * E_circle h (zmodToCircle q y)
        * (((ArithmeticFunction.moebius d : ℂ) / (Nat.totient d : ℂ))
        * starRingEnd ℂ (E_circle h (zmodToCircle q y)))
      = ((ArithmeticFunction.moebius d : ℂ) ^ 2 / (Nat.totient d : ℂ) ^ 2)
        * (E_circle h (zmodToCircle q y)
          * starRingEnd ℂ (E_circle h (zmodToCircle q y))) := by
        field_simp
    _ = (((Nat.totient d : ℝ))⁻¹ ^ 2
          * ‖E_circle h (zmodToCircle q y)‖ ^ 2 : ℝ) := by
        rw [hmu, hnorm]
        push_cast
        field_simp

/-- Diagonal part of one type-22 pattern. -/
private theorem coinc_pat_diag_eq {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        coinc_pat q x ∧ x 0 + x 1 = 0), coinc_cw q h x)
      = (((∑ d ∈ q.divisors.erase 1, coinc_v q h d) ^ 2
          - ∑ d ∈ q.divisors.erase 1, (coinc_v q h d) ^ 2 : ℝ) : ℂ) := by
  classical
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        coinc_pat q x ∧ x 0 + x 1 = 0), coinc_cw q h x)
      = ∑ z ∈ (q.divisors.erase 1).sigma (fun d =>
          ((q.divisors.erase 1).erase d).sigma (fun d' =>
            Fset q d ×ˢ Fset q d')),
          Complex.ofReal ((((Nat.totient z.1 : ℝ))⁻¹ ^ 2
              * ‖E_circle h (zmodToCircle q z.2.2.1)‖ ^ 2)
            * (((Nat.totient z.2.1 : ℝ))⁻¹ ^ 2
              * ‖E_circle h (zmodToCircle q z.2.2.2)‖ ^ 2)) := by
    refine Finset.sum_bij (fun x _ => ⟨den q (x 0), den q (x 2), x 0, x 2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨hden, -, -, -, hne⟩, -⟩ := hx
      simp only [Finset.mem_sigma, Finset.mem_erase, Nat.mem_divisors, Finset.mem_product]
      refine ⟨⟨by have := hden 0; omega, den_dvd q (x 0), NeZero.ne q⟩,
        ⟨⟨Ne.symm hne, by have := hden 2; omega, den_dvd q (x 2), NeZero.ne q⟩, ?_, ?_⟩⟩
      · simp [Fset]
      · simp [Fset]
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      obtain ⟨⟨-, hsumx, -, -, -⟩, hbx⟩ := hx
      obtain ⟨⟨-, hsumy, -, -, -⟩, hby⟩ := hy
      have hx0 : x 0 = y 0 := by
        have h1 := congrArg Sigma.snd hxy
        have h2 := congrArg Sigma.snd h1
        have h3 := congrArg Prod.fst h2
        simpa using h3
      have hx2 : x 2 = y 2 := by
        have h1 := congrArg Sigma.snd hxy
        have h2 := congrArg Sigma.snd h1
        have h3 := congrArg Prod.snd h2
        simpa using h3
      have hx1 : x 1 = -x 0 := eq_neg_of_add_eq_zero_right hbx
      have hy1 : y 1 = -y 0 := eq_neg_of_add_eq_zero_right hby
      have hx3 : x 3 = -x 2 := by
        rw [coinc_sum_four] at hsumx
        have h23 : x 2 + x 3 = 0 := by
          have h' : (x 0 + x 1) + (x 2 + x 3) = 0 := by
            calc (x 0 + x 1) + (x 2 + x 3) = x 0 + x 1 + x 2 + x 3 := by abel
              _ = 0 := hsumx
          rw [hbx, zero_add] at h'
          exact h'
        exact eq_neg_of_add_eq_zero_right h23
      have hy3 : y 3 = -y 2 := by
        rw [coinc_sum_four] at hsumy
        have h23 : y 2 + y 3 = 0 := by
          have h' : (y 0 + y 1) + (y 2 + y 3) = 0 := by
            calc (y 0 + y 1) + (y 2 + y 3) = y 0 + y 1 + y 2 + y 3 := by abel
              _ = 0 := hsumy
          rw [hby, zero_add] at h'
          exact h'
        exact eq_neg_of_add_eq_zero_right h23
      funext i
      fin_cases i
      · exact hx0
      · show x 1 = y 1
        rw [hx1, hy1, hx0]
      · exact hx2
      · show x 3 = y 3
        rw [hx3, hy3, hx2]
    · intro z hz
      obtain ⟨d, d', y, w⟩ := z
      simp only [Finset.mem_sigma, Finset.mem_erase, Nat.mem_divisors,
        Finset.mem_product] at hz
      obtain ⟨⟨hz1, hzdvd, -⟩, ⟨⟨hzne, hz1', hzdvd', -⟩, hzF, hzF'⟩⟩ := hz
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hzF hzF'
      have hd1 : 1 < d := by
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hzdvd (by omega)
        omega
      have hd1' : 1 < d' := by
        have hpos : 0 < d' := Nat.pos_of_dvd_of_pos hzdvd' (by omega)
        omega
      refine ⟨fun i => if i = 0 then y else if i = 1 then -y
          else if i = 2 then w else -w, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro i
            fin_cases i
            · show 1 < den q y
              rw [hzF]
              exact hd1
            · show 1 < den q (-y)
              rw [coinc_den_neg, hzF]
              exact hd1
            · show 1 < den q w
              rw [hzF']
              exact hd1'
            · show 1 < den q (-w)
              rw [coinc_den_neg, hzF']
              exact hd1'
          · rw [coinc_sum_four]
            simp
          · show den q y = den q (-y)
            rw [coinc_den_neg]
          · show den q w = den q (-w)
            rw [coinc_den_neg]
          · show den q y ≠ den q w
            rw [hzF, hzF']
            exact fun h => hzne h.symm
        · simp
      · simp [hzF, hzF']
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨hden, hsum, h01, h23, -⟩, hb⟩ := hx
      have hx1 : x 1 = -x 0 := eq_neg_of_add_eq_zero_right hb
      have hx3 : x 3 = -x 2 := by
        rw [coinc_sum_four] at hsum
        have h23' : x 2 + x 3 = 0 := by
          have h' : (x 0 + x 1) + (x 2 + x 3) = 0 := by
            calc (x 0 + x 1) + (x 2 + x 3) = x 0 + x 1 + x 2 + x 3 := by abel
              _ = 0 := hsum
          rw [hb, zero_add] at h'
          exact h'
        exact eq_neg_of_add_eq_zero_right h23'
      unfold coinc_cw
      rw [coinc_prod_four, ← h01, ← h23, hx1, hx3]
      have hpair1 := coinc_pair_factor (q := q) (h := h)
        (hsf.squarefree_of_dvd (den_dvd q (x 0))) (den_pos (NeZero.ne q) _) (x 0)
      have hpair2 := coinc_pair_factor (q := q) (h := h)
        (hsf.squarefree_of_dvd (den_dvd q (x 2))) (den_pos (NeZero.ne q) _) (x 2)
      calc ((ArithmeticFunction.moebius (den q (x 0)) : ℂ)
              / (Nat.totient (den q (x 0)) : ℂ))
            * E_circle h (zmodToCircle q (x 0))
            * (((ArithmeticFunction.moebius (den q (x 0)) : ℂ)
              / (Nat.totient (den q (x 0)) : ℂ))
            * E_circle h (zmodToCircle q (-x 0)))
            * (((ArithmeticFunction.moebius (den q (x 2)) : ℂ)
              / (Nat.totient (den q (x 2)) : ℂ))
            * E_circle h (zmodToCircle q (x 2)))
            * (((ArithmeticFunction.moebius (den q (x 2)) : ℂ)
              / (Nat.totient (den q (x 2)) : ℂ))
            * E_circle h (zmodToCircle q (-x 2)))
          = (((ArithmeticFunction.moebius (den q (x 0)) : ℂ)
              / (Nat.totient (den q (x 0)) : ℂ))
            * E_circle h (zmodToCircle q (x 0))
            * (((ArithmeticFunction.moebius (den q (x 0)) : ℂ)
              / (Nat.totient (den q (x 0)) : ℂ))
            * E_circle h (zmodToCircle q (-x 0))))
            * (((ArithmeticFunction.moebius (den q (x 2)) : ℂ)
              / (Nat.totient (den q (x 2)) : ℂ))
            * E_circle h (zmodToCircle q (x 2))
            * (((ArithmeticFunction.moebius (den q (x 2)) : ℂ)
              / (Nat.totient (den q (x 2)) : ℂ))
            * E_circle h (zmodToCircle q (-x 2)))) := by ring
        _ = Complex.ofReal ((((Nat.totient (den q (x 0)) : ℝ))⁻¹ ^ 2
              * ‖E_circle h (zmodToCircle q (x 0))‖ ^ 2)
            * (((Nat.totient (den q (x 2)) : ℝ))⁻¹ ^ 2
              * ‖E_circle h (zmodToCircle q (x 2))‖ ^ 2)) := by
            rw [hpair1, hpair2]
            push_cast
            ring
  rw [hsum]
  have htarget : (∑ z ∈ (q.divisors.erase 1).sigma (fun d =>
        ((q.divisors.erase 1).erase d).sigma (fun d' =>
          Fset q d ×ˢ Fset q d')),
        Complex.ofReal ((((Nat.totient z.1 : ℝ))⁻¹ ^ 2
            * ‖E_circle h (zmodToCircle q z.2.2.1)‖ ^ 2)
          * (((Nat.totient z.2.1 : ℝ))⁻¹ ^ 2
            * ‖E_circle h (zmodToCircle q z.2.2.2)‖ ^ 2)))
      = (((∑ d ∈ q.divisors.erase 1,
            ∑ d' ∈ (q.divisors.erase 1).erase d,
              coinc_v q h d * coinc_v q h d' : ℝ)) : ℂ) := by
    rw [Finset.sum_sigma]
    push_cast
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_sigma]
    push_cast
    apply Finset.sum_congr rfl
    intro d' _
    rw [Finset.sum_product]
    push_cast
    unfold coinc_v
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul_sum]
  rw [htarget]
  congr 1
  have hsq : (∑ d ∈ q.divisors.erase 1, coinc_v q h d) ^ 2
      = ∑ d ∈ q.divisors.erase 1, ∑ d' ∈ q.divisors.erase 1,
          coinc_v q h d * coinc_v q h d' := by
    rw [sq, Finset.sum_mul_sum]
  rw [hsq]
  have hsplit : ∀ d ∈ q.divisors.erase 1,
      (∑ d' ∈ q.divisors.erase 1, coinc_v q h d * coinc_v q h d')
        = (coinc_v q h d) ^ 2
          + ∑ d' ∈ (q.divisors.erase 1).erase d,
              coinc_v q h d * coinc_v q h d' := by
    intro d hd
    rw [← Finset.add_sum_erase _ _ hd]
    congr 1
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  ring


/-- Euler sum over multiples of `den b`, in the form needed off-diagonal. -/
private theorem coinc_euler_d_sum_le {q : ℕ} [NeZero q] (hsf : Squarefree q)
    (b : ZMod q) :
    (∑ d ∈ (q.divisors.erase 1).filter (fun d => den q b ∣ d),
        (d : ℝ) / (Nat.totient d : ℝ) ^ 2)
      ≤ (P q) ^ 3 / (Nat.totient (den q b) : ℝ) := by
  have hmem : den q b ∈ q.divisors := by
    rw [Nat.mem_divisors]
    exact ⟨den_dvd q b, NeZero.ne q⟩
  obtain ⟨h1, h2⟩ := euler_ii_c hsf hmem
  refine le_trans ?_ (le_trans h1 h2)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_erase] at hd ⊢
    exact ⟨hd.1.2, hd.2⟩
  · intro d _ _
    positivity

/-- `∑_{b ≠ 0} F(b)² / φ(den b)² ≤ 6 h P²`. -/
private theorem coinc_sum_b_sq_le {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (hh : 2 ≤ h) :
    (∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        (F_weight h (zmodToCircle q b)) ^ 2
          / (Nat.totient (den q b) : ℝ) ^ 2)
      ≤ 6 * (h : ℝ) * (P q) ^ 2 := by
  classical
  have hsum : (∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        (F_weight h (zmodToCircle q b)) ^ 2
          / (Nat.totient (den q b) : ℝ) ^ 2)
      = ∑ z ∈ (q.divisors.erase 1).sigma (fun d => Fset q d),
          (F_weight h (zmodToCircle q z.2)) ^ 2
            / (Nat.totient z.1 : ℝ) ^ 2 := by
    refine Finset.sum_bij (fun b _ => ⟨den q b, b⟩) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
      simp only [Finset.mem_sigma, Finset.mem_erase, Nat.mem_divisors]
      have hden1 : den q b ≠ 1 := by
        intro h1
        exact hb ((den_eq_one_iff_eq_zero b).mp h1)
      refine ⟨⟨hden1, den_dvd q b, NeZero.ne q⟩, ?_⟩
      simp [Fset]
    · intro b _ c _ hbc
      have := congrArg Sigma.snd hbc
      simpa using this
    · intro z hz
      simp only [Finset.mem_sigma, Finset.mem_erase, Nat.mem_divisors] at hz
      obtain ⟨⟨hz1, hzdvd, -⟩, hzF⟩ := hz
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hzF
      refine ⟨z.2, ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h0
        rw [h0] at hzF
        have : den q (0 : ZMod q) = 1 := (den_eq_one_iff_eq_zero 0).mpr rfl
        omega
      · simp [hzF]
    · intro b _
      rfl
  rw [hsum, Finset.sum_sigma]
  calc (∑ d ∈ q.divisors.erase 1, ∑ b ∈ Fset q d,
        (F_weight h (zmodToCircle q b)) ^ 2 / (Nat.totient d : ℝ) ^ 2)
      ≤ ∑ d ∈ q.divisors.erase 1, 6 * (h : ℝ)
          * ((d : ℝ) / (Nat.totient d : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro d hd
        simp only [Finset.mem_erase, Nat.mem_divisors] at hd
        have hdvd : d ∣ q := hd.2.1
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hd2 : 2 ≤ d := by omega
        have hphi : (0:ℝ) < (Nat.totient d : ℝ) ^ 2 := by
          have : 0 < Nat.totient d := Nat.totient_pos.mpr hdpos
          positivity
        calc (∑ b ∈ Fset q d,
              (F_weight h (zmodToCircle q b)) ^ 2 / (Nat.totient d : ℝ) ^ 2)
            = (∑ b ∈ Fset q d, (F_weight h (zmodToCircle q b)) ^ 2)
              / (Nat.totient d : ℝ) ^ 2 := by
              rw [Finset.sum_div]
          _ ≤ (6 * (d : ℝ) * (h : ℝ)) / (Nat.totient d : ℝ) ^ 2 := by
              apply div_le_div_of_nonneg_right _ hphi.le
              refine le_trans (coinc_sum_Fset_sq_le hh hdvd hd2) ?_
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hmin : (min d h : ℝ) ≤ h := min_le_right _ _
              exact hmin
          _ = 6 * (h : ℝ) * ((d : ℝ) / (Nat.totient d : ℝ) ^ 2) := by
              field_simp
    _ = 6 * (h : ℝ) * ∑ d ∈ q.divisors.erase 1,
          (d : ℝ) / (Nat.totient d : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 6 * (h : ℝ) * (P q) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans ?_ (euler_ii_b hsf)
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 1 _)
        intro d _ _
        positivity


/-- Off-diagonal part of one type-22 pattern. -/
private theorem coinc_pat_offdiag_le {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (hh : 2 ≤ h) :
    ‖∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        coinc_pat q x ∧ x 0 + x 1 ≠ 0), coinc_cw q h x‖
      ≤ 384 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 8 := by
  classical
  have hlog : 0 ≤ 2 + Real.log (h : ℝ) := by
    have : 0 ≤ Real.log (h : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
    linarith
  have hw : ‖∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
        coinc_pat q x ∧ x 0 + x 1 ≠ 0), coinc_cw q h x‖
      ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          coinc_pat q x ∧ x 0 + x 1 ≠ 0), coinc_w q h x := by
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum
    intro x _
    exact coinc_norm_cw_le x
  refine le_trans hw ?_
  set g : ℕ × ℕ × ZMod q × ZMod q × ZMod q → ℝ := fun z =>
    if den q z.2.2.1 ∣ z.1 ∧ den q z.2.2.1 ∣ z.2.1
        ∧ z.2.2.2.1 ∈ Fset q z.1 ∧ z.2.2.1 - z.2.2.2.1 ∈ Fset q z.1
        ∧ z.2.2.2.2 ∈ Fset q z.2.1 ∧ -z.2.2.1 - z.2.2.2.2 ∈ Fset q z.2.1 then
      ((Nat.totient z.1 : ℝ))⁻¹ ^ 2 * ((Nat.totient z.2.1 : ℝ))⁻¹ ^ 2
        * (F_weight h (zmodToCircle q z.2.2.2.1)
            * F_weight h (zmodToCircle q (z.2.2.1 - z.2.2.2.1)))
        * (F_weight h (zmodToCircle q z.2.2.2.2)
            * F_weight h (zmodToCircle q (-z.2.2.1 - z.2.2.2.2)))
    else 0 with hg
  have htarget : (∑ z ∈ (q.divisors.erase 1) ×ˢ (q.divisors.erase 1)
        ×ˢ ((Finset.univ : Finset (ZMod q)).erase 0) ×ˢ Finset.univ ×ˢ Finset.univ,
        g z)
      ≤ 384 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 8 := by
    simp only [Finset.sum_product]
    calc (∑ d ∈ q.divisors.erase 1, ∑ d' ∈ q.divisors.erase 1,
          ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ∑ x₀ : ZMod q, ∑ x₂ : ZMod q, g (d, d', b, x₀, x₂))
        ≤ ∑ d ∈ q.divisors.erase 1, ∑ d' ∈ q.divisors.erase 1,
            ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              if den q b ∣ d ∧ den q b ∣ d' then
                64 * (2 + Real.log h) ^ 2 * (F_weight h (zmodToCircle q b)) ^ 2
                  * ((d : ℝ) / (Nat.totient d : ℝ) ^ 2)
                  * ((d' : ℝ) / (Nat.totient d' : ℝ) ^ 2)
              else 0 := by
          apply Finset.sum_le_sum
          intro d hd
          apply Finset.sum_le_sum
          intro d' hd'
          apply Finset.sum_le_sum
          intro b hb
          simp only [Finset.mem_erase, Nat.mem_divisors] at hd hd'
          have hdvd : d ∣ q := hd.2.1
          have hdvd' : d' ∣ q := hd'.2.1
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
          have hdpos' : 0 < d' := Nat.pos_of_dvd_of_pos hdvd' (by omega)
          have hd2 : 2 ≤ d := by omega
          have hd2' : 2 ≤ d' := by omega
          by_cases hcond : den q b ∣ d ∧ den q b ∣ d'
          · rw [if_pos hcond]
            have hfactor : (∑ x₀ : ZMod q, ∑ x₂ : ZMod q, g (d, d', b, x₀, x₂))
                = ((Nat.totient d : ℝ))⁻¹ ^ 2 * ((Nat.totient d' : ℝ))⁻¹ ^ 2
                  * (∑ x₀ : ZMod q, if x₀ ∈ Fset q d ∧ b - x₀ ∈ Fset q d then
                      F_weight h (zmodToCircle q x₀)
                        * F_weight h (zmodToCircle q (b - x₀)) else 0)
                  * (∑ x₂ : ZMod q, if x₂ ∈ Fset q d' ∧ -b - x₂ ∈ Fset q d' then
                      F_weight h (zmodToCircle q x₂)
                        * F_weight h (zmodToCircle q (-b - x₂)) else 0) := by
              calc (∑ x₀ : ZMod q, ∑ x₂ : ZMod q, g (d, d', b, x₀, x₂))
                  = ∑ x₀ : ZMod q,
                      (((Nat.totient d : ℝ))⁻¹ ^ 2 * ((Nat.totient d' : ℝ))⁻¹ ^ 2
                        * (if x₀ ∈ Fset q d ∧ b - x₀ ∈ Fset q d then
                            F_weight h (zmodToCircle q x₀)
                              * F_weight h (zmodToCircle q (b - x₀)) else 0))
                      * (∑ x₂ : ZMod q, if x₂ ∈ Fset q d' ∧ -b - x₂ ∈ Fset q d' then
                          F_weight h (zmodToCircle q x₂)
                            * F_weight h (zmodToCircle q (-b - x₂)) else 0) := by
                    apply Finset.sum_congr rfl
                    intro x₀ _
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro x₂ _
                    unfold g
                    by_cases hx₀ : x₀ ∈ Fset q d ∧ b - x₀ ∈ Fset q d <;>
                      by_cases hx₂ : x₂ ∈ Fset q d' ∧ -b - x₂ ∈ Fset q d' <;>
                      simp [hcond, hx₀, hx₂] <;> ring
                _ = ((Nat.totient d : ℝ))⁻¹ ^ 2 * ((Nat.totient d' : ℝ))⁻¹ ^ 2
                      * (∑ x₀ : ZMod q, if x₀ ∈ Fset q d ∧ b - x₀ ∈ Fset q d then
                          F_weight h (zmodToCircle q x₀)
                            * F_weight h (zmodToCircle q (b - x₀)) else 0)
                      * (∑ x₂ : ZMod q, if x₂ ∈ Fset q d' ∧ -b - x₂ ∈ Fset q d' then
                          F_weight h (zmodToCircle q x₂)
                            * F_weight h (zmodToCircle q (-b - x₂)) else 0) := by
                    rw [← Finset.sum_mul, ← Finset.mul_sum]
            have hA : (∑ x₀ : ZMod q, if x₀ ∈ Fset q d ∧ b - x₀ ∈ Fset q d then
                  F_weight h (zmodToCircle q x₀)
                    * F_weight h (zmodToCircle q (b - x₀)) else 0)
                ≤ 8 * (d : ℝ) * (2 + Real.log h)
                    * F_weight h (zmodToCircle q b) := by
              rw [← Finset.sum_filter]
              have hfil : Finset.univ.filter (fun x₀ => x₀ ∈ Fset q d ∧ b - x₀ ∈ Fset q d)
                  = (Fset q d).filter (fun x₀ => b - x₀ ∈ Fset q d) := by
                ext x₀
                simp [and_comm]
              rw [hfil]
              exact coinc_conv_le hh hdvd hd2 b hcond.1
            have hB : (∑ x₂ : ZMod q, if x₂ ∈ Fset q d' ∧ -b - x₂ ∈ Fset q d' then
                  F_weight h (zmodToCircle q x₂)
                    * F_weight h (zmodToCircle q (-b - x₂)) else 0)
                ≤ 8 * (d' : ℝ) * (2 + Real.log h)
                    * F_weight h (zmodToCircle q b) := by
              rw [← Finset.sum_filter]
              have hfil : Finset.univ.filter (fun x₂ => x₂ ∈ Fset q d' ∧ -b - x₂ ∈ Fset q d')
                  = (Fset q d').filter (fun x₂ => -b - x₂ ∈ Fset q d') := by
                ext x₂
                simp [and_comm]
              rw [hfil]
              refine le_trans (coinc_conv_le hh hdvd' hd2' (-b) ?_) ?_
              · rw [coinc_den_neg]
                exact hcond.2
              · rw [zmodToCircle_neg, F_neg]
            have hAnn : 0 ≤ ∑ x₀ : ZMod q, if x₀ ∈ Fset q d ∧ b - x₀ ∈ Fset q d then
                  F_weight h (zmodToCircle q x₀)
                    * F_weight h (zmodToCircle q (b - x₀)) else 0 := by
              apply Finset.sum_nonneg
              intro x₀ _
              split
              · exact mul_nonneg (F_nonneg h _) (F_nonneg h _)
              · exact le_rfl
            have hBnn : 0 ≤ ∑ x₂ : ZMod q, if x₂ ∈ Fset q d' ∧ -b - x₂ ∈ Fset q d' then
                  F_weight h (zmodToCircle q x₂)
                    * F_weight h (zmodToCircle q (-b - x₂)) else 0 := by
              apply Finset.sum_nonneg
              intro x₂ _
              split
              · exact mul_nonneg (F_nonneg h _) (F_nonneg h _)
              · exact le_rfl
            have hphi : ((Nat.totient d : ℝ)) ≠ 0 := by
              have : 0 < Nat.totient d := Nat.totient_pos.mpr hdpos
              exact_mod_cast this.ne'
            have hphi' : ((Nat.totient d' : ℝ)) ≠ 0 := by
              have : 0 < Nat.totient d' := Nat.totient_pos.mpr hdpos'
              exact_mod_cast this.ne'
            rw [hfactor]
            calc ((Nat.totient d : ℝ))⁻¹ ^ 2 * ((Nat.totient d' : ℝ))⁻¹ ^ 2
                  * (∑ x₀ : ZMod q, if x₀ ∈ Fset q d ∧ b - x₀ ∈ Fset q d then
                      F_weight h (zmodToCircle q x₀)
                        * F_weight h (zmodToCircle q (b - x₀)) else 0)
                  * (∑ x₂ : ZMod q, if x₂ ∈ Fset q d' ∧ -b - x₂ ∈ Fset q d' then
                      F_weight h (zmodToCircle q x₂)
                        * F_weight h (zmodToCircle q (-b - x₂)) else 0)
                ≤ ((Nat.totient d : ℝ))⁻¹ ^ 2 * ((Nat.totient d' : ℝ))⁻¹ ^ 2
                    * (8 * (d : ℝ) * (2 + Real.log h)
                        * F_weight h (zmodToCircle q b))
                    * (8 * (d' : ℝ) * (2 + Real.log h)
                        * F_weight h (zmodToCircle q b)) := by
                  apply mul_le_mul _ hB hBnn
                  · apply mul_nonneg (by positivity)
                    apply mul_nonneg
                    · apply mul_nonneg (by positivity) hlog
                    · exact F_nonneg h _
                  · apply mul_le_mul_of_nonneg_left hA (by positivity)
              _ = 64 * (2 + Real.log h) ^ 2 * (F_weight h (zmodToCircle q b)) ^ 2
                    * ((d : ℝ) / (Nat.totient d : ℝ) ^ 2)
                    * ((d' : ℝ) / (Nat.totient d' : ℝ) ^ 2) := by
                  field_simp
                  ring
          · rw [if_neg hcond]
            have : (∑ x₀ : ZMod q, ∑ x₂ : ZMod q, g (d, d', b, x₀, x₂)) = 0 := by
              apply Finset.sum_eq_zero
              intro x₀ _
              apply Finset.sum_eq_zero
              intro x₂ _
              unfold g
              rw [if_neg (fun hc => hcond ⟨hc.1, hc.2.1⟩)]
            rw [this]
      _ = ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ∑ d ∈ q.divisors.erase 1, ∑ d' ∈ q.divisors.erase 1,
              if den q b ∣ d ∧ den q b ∣ d' then
                64 * (2 + Real.log h) ^ 2 * (F_weight h (zmodToCircle q b)) ^ 2
                  * ((d : ℝ) / (Nat.totient d : ℝ) ^ 2)
                  * ((d' : ℝ) / (Nat.totient d' : ℝ) ^ 2)
              else 0 := by
          rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm), Finset.sum_comm]
      _ ≤ ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            64 * (2 + Real.log h) ^ 2 * (F_weight h (zmodToCircle q b)) ^ 2
              * ((P q) ^ 3 / (Nat.totient (den q b) : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro b _
          have hfactor : (∑ d ∈ q.divisors.erase 1, ∑ d' ∈ q.divisors.erase 1,
                if den q b ∣ d ∧ den q b ∣ d' then
                  64 * (2 + Real.log h) ^ 2 * (F_weight h (zmodToCircle q b)) ^ 2
                    * ((d : ℝ) / (Nat.totient d : ℝ) ^ 2)
                    * ((d' : ℝ) / (Nat.totient d' : ℝ) ^ 2)
                else 0)
              = 64 * (2 + Real.log h) ^ 2 * (F_weight h (zmodToCircle q b)) ^ 2
                * (∑ d ∈ q.divisors.erase 1, if den q b ∣ d then
                    (d : ℝ) / (Nat.totient d : ℝ) ^ 2 else 0)
                * (∑ d' ∈ q.divisors.erase 1, if den q b ∣ d' then
                    (d' : ℝ) / (Nat.totient d' : ℝ) ^ 2 else 0) := by
            calc (∑ d ∈ q.divisors.erase 1, ∑ d' ∈ q.divisors.erase 1,
                  if den q b ∣ d ∧ den q b ∣ d' then
                    64 * (2 + Real.log h) ^ 2 * (F_weight h (zmodToCircle q b)) ^ 2
                      * ((d : ℝ) / (Nat.totient d : ℝ) ^ 2)
                      * ((d' : ℝ) / (Nat.totient d' : ℝ) ^ 2)
                  else 0)
                = ∑ d ∈ q.divisors.erase 1,
                    (64 * (2 + Real.log h) ^ 2 * (F_weight h (zmodToCircle q b)) ^ 2
                      * (if den q b ∣ d then
                          (d : ℝ) / (Nat.totient d : ℝ) ^ 2 else 0))
                    * (∑ d' ∈ q.divisors.erase 1, if den q b ∣ d' then
                        (d' : ℝ) / (Nat.totient d' : ℝ) ^ 2 else 0) := by
                  apply Finset.sum_congr rfl
                  intro d _
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro d' _
                  by_cases hd1 : den q b ∣ d <;> by_cases hd2 : den q b ∣ d' <;>
                    simp [hd1, hd2] <;> ring
              _ = 64 * (2 + Real.log h) ^ 2 * (F_weight h (zmodToCircle q b)) ^ 2
                    * (∑ d ∈ q.divisors.erase 1, if den q b ∣ d then
                        (d : ℝ) / (Nat.totient d : ℝ) ^ 2 else 0)
                    * (∑ d' ∈ q.divisors.erase 1, if den q b ∣ d' then
                        (d' : ℝ) / (Nat.totient d' : ℝ) ^ 2 else 0) := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
          have heuler : (∑ d ∈ q.divisors.erase 1, if den q b ∣ d then
                (d : ℝ) / (Nat.totient d : ℝ) ^ 2 else 0)
              ≤ (P q) ^ 3 / (Nat.totient (den q b) : ℝ) := by
            rw [← Finset.sum_filter]
            exact coinc_euler_d_sum_le hsf b
          have heulernn : 0 ≤ ∑ d ∈ q.divisors.erase 1, if den q b ∣ d then
                (d : ℝ) / (Nat.totient d : ℝ) ^ 2 else 0 := by
            apply Finset.sum_nonneg
            intro d _
            split
            · positivity
            · exact le_rfl
          rw [hfactor]
          calc 64 * (2 + Real.log h) ^ 2 * (F_weight h (zmodToCircle q b)) ^ 2
                * (∑ d ∈ q.divisors.erase 1, if den q b ∣ d then
                    (d : ℝ) / (Nat.totient d : ℝ) ^ 2 else 0)
                * (∑ d' ∈ q.divisors.erase 1, if den q b ∣ d' then
                    (d' : ℝ) / (Nat.totient d' : ℝ) ^ 2 else 0)
              ≤ 64 * (2 + Real.log h) ^ 2 * (F_weight h (zmodToCircle q b)) ^ 2
                  * ((P q) ^ 3 / (Nat.totient (den q b) : ℝ))
                  * ((P q) ^ 3 / (Nat.totient (den q b) : ℝ)) := by
                apply mul_le_mul _ heuler heulernn
                · apply mul_nonneg
                  · positivity
                  · apply div_nonneg (pow_nonneg (P_nonneg q) _)
                    positivity
                · apply mul_le_mul_of_nonneg_left heuler (by positivity)
            _ = 64 * (2 + Real.log h) ^ 2 * (F_weight h (zmodToCircle q b)) ^ 2
                  * ((P q) ^ 3 / (Nat.totient (den q b) : ℝ)) ^ 2 := by ring
      _ = 64 * (2 + Real.log h) ^ 2 * (P q) ^ 6
            * ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0,
                (F_weight h (zmodToCircle q b)) ^ 2
                  / (Nat.totient (den q b) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          have hphi : ((Nat.totient (den q b) : ℝ)) ≠ 0 := by
            have : 0 < Nat.totient (den q b) :=
              Nat.totient_pos.mpr (den_pos (NeZero.ne q) b)
            exact_mod_cast this.ne'
          field_simp
      _ ≤ 384 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 8 := by
          calc 64 * (2 + Real.log h) ^ 2 * (P q) ^ 6
                * ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0,
                    (F_weight h (zmodToCircle q b)) ^ 2
                      / (Nat.totient (den q b) : ℝ) ^ 2
              ≤ 64 * (2 + Real.log h) ^ 2 * (P q) ^ 6
                  * (6 * (h : ℝ) * (P q) ^ 2) := by
                apply mul_le_mul_of_nonneg_left (coinc_sum_b_sq_le hq1 hsf hh)
                positivity
            _ = 384 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 8 := by ring
  calc (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          coinc_pat q x ∧ x 0 + x 1 ≠ 0), coinc_w q h x)
      ≤ ∑ z ∈ (q.divisors.erase 1) ×ˢ (q.divisors.erase 1)
          ×ˢ ((Finset.univ : Finset (ZMod q)).erase 0) ×ˢ Finset.univ ×ˢ Finset.univ,
          g z := by
        apply coinc_sum_le_of_injOn _ _ (fun x => (den q (x 0), den q (x 2),
          x 0 + x 1, x 0, x 2))
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨⟨hden, -, -, -, -⟩, hb⟩ := hx
          simp only [Finset.mem_product, Finset.mem_erase, Nat.mem_divisors,
            Finset.mem_univ, and_true]
          exact ⟨⟨by have := hden 0; omega, den_dvd q (x 0), NeZero.ne q⟩,
            ⟨by have := hden 2; omega, den_dvd q (x 2), NeZero.ne q⟩, hb⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨⟨hden, hsum, h01, h23, -⟩, hb⟩ := hx
          have hx1 : x 1 = (x 0 + x 1) - x 0 := by abel
          have hx3 : x 3 = -(x 0 + x 1) - x 2 := by
            rw [coinc_sum_four] at hsum
            have : x 3 = -(x 0 + x 1 + x 2) := by
              have h' := hsum
              calc x 3 = (x 0 + x 1 + x 2 + x 3) - (x 0 + x 1 + x 2) := by abel
                _ = -(x 0 + x 1 + x 2) := by rw [h']; abel
            rw [this]
            abel
          have hdenb1 : den q (x 0 + x 1) ∣ den q (x 0) := by
            apply coinc_den_dvd_of_mul_eq_zero
            have h0 := coinc_den_mul_self (q := q) (x 0)
            have h1 := coinc_den_mul_self (q := q) (x 1)
            rw [← h01] at h1
            calc ((den q (x 0) : ℕ) : ZMod q) * (x 0 + x 1)
                = ((den q (x 0) : ℕ) : ZMod q) * x 0
                  + ((den q (x 0) : ℕ) : ZMod q) * x 1 := by ring
              _ = 0 := by rw [h0, h1, add_zero]
          have hdenb2 : den q (x 0 + x 1) ∣ den q (x 2) := by
            apply coinc_den_dvd_of_mul_eq_zero
            have h2 := coinc_den_mul_self (q := q) (x 2)
            have h3 := coinc_den_mul_self (q := q) (x 3)
            rw [← h23] at h3
            have hsum23 : x 2 + x 3 = -(x 0 + x 1) := by
              rw [coinc_sum_four] at hsum
              calc x 2 + x 3 = (x 0 + x 1 + x 2 + x 3) - (x 0 + x 1) := by abel
                _ = -(x 0 + x 1) := by rw [hsum]; abel
            calc ((den q (x 2) : ℕ) : ZMod q) * (x 0 + x 1)
                = -(((den q (x 2) : ℕ) : ZMod q) * (x 2 + x 3)) := by
                  rw [hsum23]
                  ring
              _ = 0 := by
                  rw [mul_add, h2, h3, add_zero, neg_zero]
          unfold g
          rw [if_pos ⟨hdenb1, hdenb2, by simp [Fset], by
            show (x 0 + x 1) - x 0 ∈ Fset q (den q (x 0))
            rw [← hx1]
            simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact h01.symm, by simp [Fset], by
            show -(x 0 + x 1) - x 2 ∈ Fset q (den q (x 2))
            rw [← hx3]
            simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact h23.symm⟩]
          unfold coinc_w nu
          rw [coinc_prod_four, ← h01, ← h23, hx1, hx3]
          exact le_of_eq (by simp only [one_div]; ring)
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          obtain ⟨⟨-, hsumx, -, -, -⟩, -⟩ := hx
          obtain ⟨⟨-, hsumy, -, -, -⟩, -⟩ := hy
          simp only [Prod.mk.injEq] at hxy
          obtain ⟨-, -, hb, hx0, hx2⟩ := hxy
          funext i
          fin_cases i
          · exact hx0
          · show x 1 = y 1
            have ex : x 1 = (x 0 + x 1) - x 0 := by abel
            have ey : y 1 = (y 0 + y 1) - y 0 := by abel
            rw [ex, ey, hb, hx0]
          · exact hx2
          · show x 3 = y 3
            have ex : x 3 = -(x 0 + x 1) - x 2 := by
              rw [coinc_sum_four] at hsumx
              calc x 3 = (x 0 + x 1 + x 2 + x 3) - (x 0 + x 1) - x 2 := by abel
                _ = -(x 0 + x 1) - x 2 := by rw [hsumx]; abel
            have ey : y 3 = -(y 0 + y 1) - y 2 := by
              rw [coinc_sum_four] at hsumy
              calc y 3 = (y 0 + y 1 + y 2 + y 3) - (y 0 + y 1) - y 2 := by abel
                _ = -(y 0 + y 1) - y 2 := by rw [hsumy]; abel
            rw [ex, ey, hb, hx2]
        · intro z _
          unfold g
          split
          · apply mul_nonneg
            · apply mul_nonneg
              · positivity
              · exact mul_nonneg (F_nonneg h _) (F_nonneg h _)
            · exact mul_nonneg (F_nonneg h _) (F_nonneg h _)
          · exact le_rfl
    _ ≤ 384 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 8 := htarget

/-! ## `lem_22` -/

-- \label{lem:22}
theorem lem_22 {q h : ℕ} [NeZero q] (hq1 : 1 < q) (hqsf : Squarefree q) (hh : 2 ≤ h) :
    ‖Sigma22 q h - 3 * (V_moment_C 2 q h) ^ 2‖ ≤
      108 * (h : ℝ) * (P q) ^ 16 +
      1152 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 20 := by
  classical
  have hpat : (∑ x ∈ Finset.univ.filter (coinc_pat q), coinc_cw q h x)
      = (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
            coinc_pat q x ∧ x 0 + x 1 = 0), coinc_cw q h x)
        + ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
            coinc_pat q x ∧ x 0 + x 1 ≠ 0), coinc_cw q h x := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (coinc_pat q))
      (fun x : Fin 4 → ZMod q => x 0 + x 1 = 0) (coinc_cw q h)]
    congr 1
    · apply Finset.sum_congr _ (fun x _ => rfl)
      ext x
      simp [and_assoc]
    · apply Finset.sum_congr _ (fun x _ => rfl)
      ext x
      simp [and_assoc]
  have heq : Sigma22 q h - 3 * (V_moment_C 2 q h) ^ 2
      = 3 * ((∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
            coinc_pat q x ∧ x 0 + x 1 ≠ 0), coinc_cw q h x)
        - ((∑ d ∈ q.divisors.erase 1, (coinc_v q h d) ^ 2 : ℝ) : ℂ)) := by
    rw [coinc_Sigma22_eq_three_pat, hpat, coinc_pat_diag_eq hq1 hqsf,
      coinc_V2_eq hq1 hqsf]
    push_cast
    ring
  have hP : (1 : ℝ) ≤ P q := P_ge_one (by omega)
  have hP8 : (P q) ^ 8 ≤ (P q) ^ 20 := pow_le_pow_right₀ hP (by norm_num)
  have hlog : 0 ≤ (2 + Real.log (h : ℝ)) ^ 2 * (h : ℝ) := by positivity
  have hvsqnn : 0 ≤ ∑ d ∈ q.divisors.erase 1, (coinc_v q h d) ^ 2 := by
    apply Finset.sum_nonneg
    intro d _
    positivity
  calc ‖Sigma22 q h - 3 * (V_moment_C 2 q h) ^ 2‖
      = 3 * ‖(∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
            coinc_pat q x ∧ x 0 + x 1 ≠ 0), coinc_cw q h x)
          - ((∑ d ∈ q.divisors.erase 1, (coinc_v q h d) ^ 2 : ℝ) : ℂ)‖ := by
        rw [heq, norm_mul]
        norm_num
    _ ≤ 3 * (384 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 8
          + 36 * (h : ℝ) * (P q) ^ 16) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine le_trans (norm_sub_le _ _) ?_
        apply add_le_add (coinc_pat_offdiag_le hq1 hqsf hh)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hvsqnn]
        exact coinc_sum_v_sq_le hq1 hqsf hh
    _ ≤ 108 * (h : ℝ) * (P q) ^ 16
          + 1152 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 20 := by
        have hterm : 384 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 8
            ≤ 384 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 20 := by
          apply mul_le_mul_of_nonneg_left hP8
          positivity
        linarith [hterm]


/-! ## Helpers for `prop_old` -/

/-- Absorbing a logarithm into a small power of `h`. -/
private theorem coinc_log_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℕ, 2 ≤ h →
      1 + Real.log (h : ℝ) ≤ K * (h : ℝ) ^ δ := by
  refine ⟨1 + 1 / δ, by positivity, ?_⟩
  intro h hh
  have hhpos : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hrpow1 : (1:ℝ) ≤ (h : ℝ) ^ δ :=
    Real.one_le_rpow hh1 hδ.le
  have hlog : Real.log (h : ℝ) ≤ (1 / δ) * ((h : ℝ) ^ δ - 1) := by
    have h1 : Real.log ((h : ℝ) ^ δ) ≤ (h : ℝ) ^ δ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hhpos δ)
    rw [Real.log_rpow hhpos] at h1
    have h2 : δ * Real.log (h : ℝ) ≤ (h : ℝ) ^ δ - 1 := h1
    calc Real.log (h : ℝ) = (1 / δ) * (δ * Real.log (h : ℝ)) := by
          field_simp
      _ ≤ (1 / δ) * ((h : ℝ) ^ δ - 1) := by
          apply mul_le_mul_of_nonneg_left h2
          positivity
  calc 1 + Real.log (h : ℝ)
      ≤ 1 + (1 / δ) * ((h : ℝ) ^ δ - 1) := by linarith [hlog]
    _ ≤ (1 + 1 / δ) * (h : ℝ) ^ δ := by
        have hδ' : (0:ℝ) ≤ 1 / δ := by positivity
        nlinarith [hrpow1, hδ']

private theorem coinc_V4_split {q h : ℕ} [NeZero q] :
    V_moment_C 4 q h
    = (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
            ∧ Function.Injective (fun i => den q (x i))), coinc_cw q h x)
      + Sigma22 q h
      + ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
            ∧ isType4_31_211 (fun i => den q (x i))), coinc_cw q h x := by
  classical
  rw [coinc_V_eq, coinc_Sigma22_eq]
  have hnotinj_of_22 : ∀ x : Fin 4 → ZMod q,
      isType22 (fun i => den q (x i)) →
      ¬ Function.Injective (fun i => den q (x i)) := by
    intro x h22 hinj
    have hcard : (Finset.univ.image (fun i => den q (x i))).card = 4 := by
      rw [Finset.card_image_of_injective _ hinj]
      simp
    rw [h22.1] at hcard
    omega
  have hsplit1 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun x : Fin 4 → ZMod q =>
      (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0))
    (fun x : Fin 4 → ZMod q => Function.Injective (fun i => den q (x i)))
    (coinc_cw q h)
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    ((Finset.univ.filter (fun x : Fin 4 → ZMod q =>
      (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0)).filter
      (fun x : Fin 4 → ZMod q =>
        ¬ Function.Injective (fun i => den q (x i))))
    (fun x : Fin 4 → ZMod q => isType22 (fun i => den q (x i)))
    (coinc_cw q h)
  have hA : (∑ x ∈ (Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0)).filter
          (fun x : Fin 4 → ZMod q =>
            Function.Injective (fun i => den q (x i))), coinc_cw q h x)
      = ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
            ∧ Function.Injective (fun i => den q (x i))), coinc_cw q h x := by
    apply Finset.sum_congr _ (fun x _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hB : (∑ x ∈ ((Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0)).filter
          (fun x : Fin 4 → ZMod q =>
            ¬ Function.Injective (fun i => den q (x i)))).filter
          (fun x : Fin 4 → ZMod q => isType22 (fun i => den q (x i))),
        coinc_cw q h x)
      = ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
            ∧ isType22 (fun i => den q (x i))), coinc_cw q h x := by
    apply Finset.sum_congr _ (fun x _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨hden, hsum⟩, -⟩, h22⟩
      exact ⟨hden, hsum, h22⟩
    · rintro ⟨hden, hsum, h22⟩
      exact ⟨⟨⟨hden, hsum⟩, hnotinj_of_22 x h22⟩, h22⟩
  have hC : (∑ x ∈ ((Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0)).filter
          (fun x : Fin 4 → ZMod q =>
            ¬ Function.Injective (fun i => den q (x i)))).filter
          (fun x : Fin 4 → ZMod q => ¬ isType22 (fun i => den q (x i))),
        coinc_cw q h x)
      = ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
            ∧ isType4_31_211 (fun i => den q (x i))), coinc_cw q h x := by
    apply Finset.sum_congr _ (fun x _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨hden, hsum⟩, hnotinj⟩, hnot22⟩
      exact ⟨hden, hsum, hnotinj, hnot22⟩
    · rintro ⟨hden, hsum, hnotinj, hnot22⟩
      exact ⟨⟨⟨hden, hsum⟩, hnotinj⟩, hnot22⟩
  rw [← hsplit1, ← hsplit2, hA, hB, hC]
  ring

private theorem coinc_inj_norm_le {q h : ℕ} [NeZero q] :
    ‖∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
      (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
        ∧ Function.Injective (fun i => den q (x i))), coinc_cw q h x‖
    ≤ T_D q h := by
  classical
  rw [coinc_TD_eq]
  refine le_trans (norm_sum_le _ _) ?_
  apply Finset.sum_le_sum
  intro x _
  exact coinc_norm_cw_le x
private theorem coinc_coinc_norm_le {q h : ℕ} [NeZero q] :
    ‖∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
      (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
        ∧ isType4_31_211 (fun i => den q (x i))), coinc_cw q h x‖
    ≤ coincSum q h := by
  classical
  rw [coinc_coincSum_eq]
  refine le_trans (norm_sum_le _ _) ?_
  apply Finset.sum_le_sum
  intro x _
  exact coinc_norm_cw_le x


private theorem coinc_V4_sub_eq {q h : ℕ} [NeZero q] :
    V_moment_C 4 q h - 3 * (V_moment_C 2 q h) ^ 2
    = (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
            ∧ Function.Injective (fun i => den q (x i))), coinc_cw q h x)
      + (∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod q =>
          (∀ i, 1 < den q (x i)) ∧ (∑ i, x i) = 0
            ∧ isType4_31_211 (fun i => den q (x i))), coinc_cw q h x)
      + (Sigma22 q h - 3 * (V_moment_C 2 q h) ^ 2) := by
  rw [coinc_V4_split]
  ring

private theorem coinc_V4_norm_le {q h : ℕ} [NeZero q] (hq1 : 1 < q)
    (hsf : Squarefree q) (hh : 2 ≤ h) :
    ‖V_moment_C 4 q h - 3 * (V_moment_C 2 q h) ^ 2‖
      ≤ T_D q h + coincSum q h
        + (108 * (h : ℝ) * (P q) ^ 16
          + 1152 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 20) := by
  rw [coinc_V4_sub_eq]
  have h22 := lem_22 hq1 hsf hh
  have hinj := @coinc_inj_norm_le q h _
  have hcoinc := @coinc_coinc_norm_le q h _
  have key : ∀ a b c : ℂ, ‖a‖ ≤ T_D q h → ‖b‖ ≤ coincSum q h →
      ‖c‖ ≤ 108 * (h : ℝ) * (P q) ^ 16
          + 1152 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 20 →
      ‖a + b + c‖ ≤ T_D q h + coincSum q h
          + (108 * (h : ℝ) * (P q) ^ 16
            + 1152 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 20) := by
    intro a b c ha hb hc
    calc ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
          refine le_trans (norm_add_le (a + b) c) ?_
          exact add_le_add (norm_add_le a b) le_rfl
      _ ≤ T_D q h + coincSum q h
            + (108 * (h : ℝ) * (P q) ^ 16
              + 1152 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 20) :=
          add_le_add (add_le_add ha hb) hc
  exact key _ _ _ hinj hcoinc h22


set_option maxRecDepth 10000 in
/-- `prop_old` for squarefree `q`. -/
private theorem coinc_prop_old_squarefree (hHB : HeathBrownBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q h : ℕ) [NeZero q], 1 < q → Squarefree q → 2 ≤ h →
        |V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2| ≤
          C * (h : ℝ) ^ (1 + ε) * (P q) ^ 176 := by
  intro ε hε
  obtain ⟨CD, hCD, hD⟩ := prop_D hHB (ε / 2) (by linarith)
  obtain ⟨Cc, hCc, hcoinc⟩ := lem_coinc.2
  obtain ⟨K1, hK1, hK1bound⟩ := coinc_log_le_rpow (δ := ε / 17) (by linarith)
  obtain ⟨K2, hK2, hK2bound⟩ := coinc_log_le_rpow (δ := ε / 2) (by linarith)
  refine ⟨CD + Cc * K1 ^ 17 + 108 + 1152 * (2 * K2) ^ 2, by positivity, ?_⟩
  intro q h _ hq1 hqsf hh
  have hhpos : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hP : (1 : ℝ) ≤ P q := P_ge_one (by omega)
  have hlognn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg hh1
  set X : ℝ := (h : ℝ) ^ (1 + ε) * (P q) ^ 176 with hX
  have hXnn : 0 ≤ X := by
    rw [hX]
    positivity
  have hrpow : (h : ℝ) ^ (1 + ε) = (h : ℝ) * (h : ℝ) ^ ε := by
    rw [Real.rpow_add hhpos, Real.rpow_one]
  -- real part identification
  have hreal : |V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2|
      ≤ ‖V_moment_C 4 q h - 3 * (V_moment_C 2 q h) ^ 2‖ := by
    have hV2 : V_moment 2 q h = ∑ d ∈ q.divisors.erase 1, coinc_v q h d := by
      unfold V_moment
      rw [coinc_V2_eq hq1 hqsf]
      simp
    have hV2C : V_moment_C 2 q h = ((V_moment 2 q h : ℝ) : ℂ) := by
      rw [coinc_V2_eq hq1 hqsf, ← hV2]
    have heq : V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2
        = (V_moment_C 4 q h - 3 * (V_moment_C 2 q h) ^ 2).re := by
      unfold V_moment
      rw [hV2C]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
      simp
    rw [heq]
    exact Complex.abs_re_le_norm _
  refine le_trans hreal ?_
  refine le_trans (coinc_V4_norm_le hq1 hqsf hh) ?_
  have hTD : T_D q h ≤ CD * X := by
    refine le_trans (hD q h hq1 hqsf hh) ?_
    rw [hX]
    have hrp : (h : ℝ) ^ (1 + ε / 2) ≤ (h : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
    calc CD * (h : ℝ) ^ (1 + ε / 2) * (P q) ^ 176
        ≤ CD * (h : ℝ) ^ (1 + ε) * (P q) ^ 176 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hrp hCD.le
      _ = CD * ((h : ℝ) ^ (1 + ε) * (P q) ^ 176) := by ring
  have hcoinc' : coincSum q h ≤ Cc * K1 ^ 17 * X := by
    refine le_trans (hcoinc q h hq1 hqsf hh) ?_
    have hlog17 : (1 + Real.log (h : ℝ)) ^ 17 ≤ K1 ^ 17 * (h : ℝ) ^ ε := by
      calc (1 + Real.log (h : ℝ)) ^ 17
          ≤ (K1 * (h : ℝ) ^ (ε / 17)) ^ 17 :=
            pow_le_pow_left₀ (by linarith [hlognn]) (hK1bound h hh) 17
        _ = K1 ^ 17 * (h : ℝ) ^ ε := by
            rw [mul_pow, ← Real.rpow_natCast ((h : ℝ) ^ (ε / 17)) 17,
              ← Real.rpow_mul hhpos.le]
            have hexp : ε / 17 * ((17 : ℕ) : ℝ) = ε := by push_cast; field_simp
            rw [hexp]
    have hP35 : (P q) ^ 35 ≤ (P q) ^ 176 := pow_le_pow_right₀ hP (by norm_num)
    calc Cc * (h : ℝ) * (1 + Real.log h) ^ 17 * (P q) ^ 35
        ≤ Cc * (h : ℝ) * (K1 ^ 17 * (h : ℝ) ^ ε) * (P q) ^ 176 := by
          apply mul_le_mul _ hP35 (pow_nonneg (P_nonneg q) _)
          · apply mul_nonneg
            · positivity
            · exact le_trans (by positivity) hlog17
          · apply mul_le_mul_of_nonneg_left hlog17
            positivity
      _ = Cc * K1 ^ 17 * X := by
          rw [hX, hrpow]
          ring
  have h108 : 108 * (h : ℝ) * (P q) ^ 16 ≤ 108 * X := by
    have hP16 : (P q) ^ 16 ≤ (P q) ^ 176 := pow_le_pow_right₀ hP (by norm_num)
    have hhε : (h : ℝ) ≤ (h : ℝ) ^ (1 + ε) := by
      rw [hrpow]
      have : (1:ℝ) ≤ (h : ℝ) ^ ε := Real.one_le_rpow hh1 hε.le
      nlinarith [hhpos, this]
    calc 108 * (h : ℝ) * (P q) ^ 16
        ≤ 108 * (h : ℝ) ^ (1 + ε) * (P q) ^ 176 := by
          apply mul_le_mul _ hP16 (pow_nonneg (P_nonneg q) _)
          · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hhpos.le _)
          · exact mul_le_mul_of_nonneg_left hhε (by norm_num)
      _ = 108 * X := by rw [hX]; ring
  have h1152 : 1152 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 20
      ≤ 1152 * (2 * K2) ^ 2 * X := by
    have hlog2 : (2 + Real.log (h : ℝ)) ^ 2 ≤ (2 * K2) ^ 2 * (h : ℝ) ^ ε := by
      have h1 : 2 + Real.log (h : ℝ) ≤ 2 * K2 * (h : ℝ) ^ (ε / 2) := by
        have := hK2bound h hh
        linarith [this, hlognn]
      calc (2 + Real.log (h : ℝ)) ^ 2
          ≤ (2 * K2 * (h : ℝ) ^ (ε / 2)) ^ 2 :=
            pow_le_pow_left₀ (by linarith [hlognn]) h1 2
        _ = (2 * K2) ^ 2 * (h : ℝ) ^ ε := by
            rw [mul_pow, ← Real.rpow_natCast ((h : ℝ) ^ (ε / 2)) 2,
              ← Real.rpow_mul hhpos.le]
            have hexp : ε / 2 * ((2 : ℕ) : ℝ) = ε := by push_cast; field_simp
            rw [hexp]
    have hP20 : (P q) ^ 20 ≤ (P q) ^ 176 := pow_le_pow_right₀ hP (by norm_num)
    calc 1152 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 20
        ≤ 1152 * ((2 * K2) ^ 2 * (h : ℝ) ^ ε) * (h : ℝ) * (P q) ^ 176 := by
          apply mul_le_mul _ hP20 (pow_nonneg (P_nonneg q) _)
          · apply mul_nonneg
            · apply mul_nonneg (by norm_num)
              exact le_trans (by positivity) hlog2
            · exact hhpos.le
          · apply mul_le_mul_of_nonneg_right _ hhpos.le
            exact mul_le_mul_of_nonneg_left hlog2 (by norm_num)
      _ = 1152 * (2 * K2) ^ 2 * X := by
          rw [hX, hrpow]
          ring
  calc T_D q h + coincSum q h
        + (108 * (h : ℝ) * (P q) ^ 16
          + 1152 * (2 + Real.log h) ^ 2 * (h : ℝ) * (P q) ^ 20)
      ≤ CD * X + Cc * K1 ^ 17 * X + (108 * X + 1152 * (2 * K2) ^ 2 * X) := by
        apply add_le_add (add_le_add hTD hcoinc') (add_le_add h108 h1152)
    _ = (CD + Cc * K1 ^ 17 + 108 + 1152 * (2 * K2) ^ 2)
          * (h : ℝ) ^ (1 + ε) * (P q) ^ 176 := by
        rw [hX]
        ring


/-- `P q` depends only on the squarefree kernel of `q`. -/
private theorem coinc_P_rad {q : ℕ} (hq1 : 1 < q) :
    P q = P (∏ p ∈ q.primeFactors, p) := by
  have h1 : P q = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    unfold P
    exact ratio_eq_prod_all q (by omega)
  have h2 : P (∏ p ∈ q.primeFactors, p)
      = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [P_eq_prod (Nat.squarefree_prod_primeFactors q),
      Nat.primeFactors_prod_primeFactors]
  rw [h1, h2]

/-- `V_moment_C` depends only on the squarefree kernel of `q`. -/
private theorem coinc_V_rad {k q h : ℕ} (hq1 : 1 < q) :
    V_moment_C k q h = V_moment_C k (∏ p ∈ q.primeFactors, p) h := by
  classical
  set r : ℕ := ∏ p ∈ q.primeFactors, p with hr
  have hrpos : 0 < r := by
    rw [hr]
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).pos
  have hcoord : r.divisors.erase 1
      = (q.divisors.erase 1).filter Squarefree := by
    ext d
    simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd1, hddvd, -⟩
      have hdvdq : d ∣ q :=
        dvd_trans hddvd (Nat.prod_primeFactors_dvd q)
      have hdsf : Squarefree d :=
        (Nat.squarefree_prod_primeFactors q).squarefree_of_dvd hddvd
      exact ⟨⟨hd1, hdvdq, by omega⟩, hdsf⟩
    · rintro ⟨⟨hd1, hdvdq, -⟩, hdsf⟩
      have hddvd : d ∣ r := by
        rw [hr, ← Nat.prod_primeFactors_of_squarefree hdsf]
        apply Finset.prod_dvd_prod_of_subset
        exact Nat.primeFactors_mono hdvdq (by omega)
      exact ⟨hd1, hddvd, hrpos.ne'⟩
  unfold V_moment_C
  rw [hcoord]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro qvec hqvec
    simp only [Fintype.mem_piFinset, Finset.mem_filter] at hqvec ⊢
    intro i
    exact (hqvec i).1
  · intro qvec hqvec hnot
    simp only [Fintype.mem_piFinset] at hqvec hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    simp only [Finset.mem_filter] at hi
    have hnotsf : ¬ Squarefree (qvec i) := by
      intro hsf
      exact hi ⟨hqvec i, hsf⟩
    have hmu : ArithmeticFunction.moebius (qvec i) = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnotsf
    have hcoeff : (∏ i : Fin k, ((ArithmeticFunction.moebius (qvec i) : ℂ)
        / (Nat.totient (qvec i) : ℂ))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hmu]
      simp
    rw [hcoeff, zero_mul]

/-! ## `prop_old` -/

-- \label{prop:old}
theorem prop_old (hHB : HeathBrownBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q h : ℕ, 1 < q → 2 ≤ h →
        |V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2| ≤
          C * (h : ℝ) ^ (1 + ε) * (P q) ^ 176 := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := coinc_prop_old_squarefree hHB ε hε
  refine ⟨C, hC, ?_⟩
  intro q h hq1 hh
  set r : ℕ := ∏ p ∈ q.primeFactors, p with hr
  have hrpos : 0 < r := by
    rw [hr]
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).pos
  have hr1 : 1 < r := by
    obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
    have hpmem : p ∈ q.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hp.1, hp.2, by omega⟩
    have hpdvd : p ∣ r := by
      rw [hr]
      exact Finset.dvd_prod_of_mem _ hpmem
    have hple : p ≤ r := Nat.le_of_dvd hrpos hpdvd
    have hp2 : 2 ≤ p := hp.1.two_le
    omega
  haveI : NeZero r := ⟨hrpos.ne'⟩
  have hV : ∀ k : ℕ, V_moment k q h = V_moment k r h := by
    intro k
    unfold V_moment
    rw [coinc_V_rad hq1]
  rw [hV 4, hV 2, coinc_P_rad hq1]
  exact hbound r h hr1 (Nat.squarefree_prod_primeFactors q) hh

end FourthMomentZ
