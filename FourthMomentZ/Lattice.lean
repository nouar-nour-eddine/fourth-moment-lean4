import FourthMomentZ.Defs
import Mathlib.Tactic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.PrincipalIdealDomain

open scoped BigOperators Pointwise
open MeasureTheory

namespace FourthMomentZ

/-! ## `lem_lattice` -/

/-- Two points of a parallelepiped fundamental domain whose difference lies in
the corresponding ℤ-span are equal (exact disjointness of the translates). -/
private lemma eq_of_mem_fundamentalDomain_of_sub_mem
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
    {c : Module.Basis ι ℝ V} {x y : V}
    (hx : x ∈ ZSpan.fundamentalDomain c) (hy : y ∈ ZSpan.fundamentalDomain c)
    (h : x - y ∈ Submodule.span ℤ (Set.range c)) : x = y := by
  have h1 : (⟨x - y, h⟩ : Submodule.span ℤ (Set.range c)) +ᵥ y
      ∈ ZSpan.fundamentalDomain c := by
    rw [Submodule.vadd_def, vadd_eq_add]
    simpa using hx
  have h2 : (0 : Submodule.span ℤ (Set.range c)) +ᵥ y
      ∈ ZSpan.fundamentalDomain c := by
    simpa using hy
  have h3 := (ZSpan.exist_unique_vadd_mem_fundamentalDomain c y).unique h1 h2
  have h4 : x - y = 0 := by
    have := congrArg Subtype.val h3
    simpa using this
  exact sub_eq_zero.mp h4

-- \label{lem:lattice}
theorem lem_lattice
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (hn : 1 ≤ Module.finrank ℝ V)
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : Set V) (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hK_indep : ∃ v : Fin (Module.finrank ℝ V) → V,
      (∀ i, v i ∈ (Λ : Set V) ∩ K) ∧ LinearIndependent ℝ v) :
    (((Λ : Set V) ∩ K).ncard : ℝ) ≤
      ((Module.finrank ℝ V : ℝ) + 1) ^ (Module.finrank ℝ V) *
        (μ K).toReal / ZLattice.covolume Λ μ := by
  classical
  set n := Module.finrank ℝ V with hn_def
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  obtain ⟨v, hvK, hvind⟩ := hK_indep
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- The independent vectors form a basis; `Λ'` is their ℤ-span, `Cell` its
  -- parallelepiped fundamental domain.
  set b := basisOfLinearIndependentOfCardEqFinrank hvind (by simp [hn_def]) with hb_def
  have hb : ∀ i, b i = v i := by
    intro i
    simp [hb_def]
  set Λ' := Submodule.span ℤ (Set.range b) with hΛ'_def
  haveI : DiscreteTopology Λ' := by
    rw [hΛ'_def]; infer_instance
  haveI : IsZLattice ℝ Λ' := ⟨ZSpan.span_top b⟩
  have hΛ'le : Λ' ≤ Λ := by
    rw [hΛ'_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hb i]
    exact (hvK i).1
  set Cell := ZSpan.fundamentalDomain b with hCell_def
  have hCellfund : IsAddFundamentalDomain Λ' Cell μ := ZSpan.isAddFundamentalDomain b μ
  have hCellmeas : MeasurableSet Cell := ZSpan.fundamentalDomain_measurableSet b
  have hCellbdd : Bornology.IsBounded Cell := ZSpan.fundamentalDomain_isBounded b
  have hCellfin : μ Cell ≠ ⊤ := hCellbdd.measure_lt_top.ne
  -- A fundamental domain `F` for `Λ` itself, from a ℤ-basis of `Λ`.
  haveI : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  haveI : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  set bΛ := Module.Free.chooseBasis ℤ Λ with hbΛ_def
  set c := bΛ.ofZLatticeBasis ℝ with hc_def
  set F := ZSpan.fundamentalDomain c with hF_def
  have hFfund : IsAddFundamentalDomain Λ F μ := ZLattice.isAddFundamentalDomain bΛ μ
  have hFmeas : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet c
  have hspan_c : Submodule.span ℤ (Set.range c) = Λ :=
    bΛ.ofZLatticeBasis_span ℝ
  -- Uniqueness inside the two parallelepipeds.
  have uniqCell : ∀ x ∈ Cell, ∀ y ∈ Cell, x - y ∈ Λ' → x = y :=
    fun x hx y hy h => eq_of_mem_fundamentalDomain_of_sub_mem hx hy h
  have uniqF : ∀ x ∈ F, ∀ y ∈ F, x - y ∈ Λ → x = y := by
    intro x hx y hy h
    apply eq_of_mem_fundamentalDomain_of_sub_mem hx hy
    rwa [hspan_c]
  -- Finiteness of lattice points in bounded/compact sets.
  have hΛclosed : IsClosed (Λ : Set V) := by
    haveI : DiscreteTopology Λ.toAddSubgroup := inferInstanceAs (DiscreteTopology Λ)
    have h : IsClosed (Λ.toAddSubgroup : Set V) :=
      AddSubgroup.isClosed_of_discrete
    simpa using h
  have hSfinite : ((Λ : Set V) ∩ K).Finite := by
    have h := Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hK_compact.isBounded hΛclosed
    rwa [Set.inter_comm] at h
  set Rset := (Λ : Set V) ∩ Cell with hRset_def
  have hRfinite : Rset.Finite := by
    have h := Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hCellbdd hΛclosed
    rw [hRset_def, Set.inter_comm]
    exact h
  set T := hSfinite.toFinset with hT_def
  set Rfin := hRfinite.toFinset with hRfin_def
  have hTmem : ∀ lam : V, lam ∈ T ↔ lam ∈ Λ ∧ lam ∈ K := by
    intro lam
    simp [hT_def, Set.Finite.mem_toFinset]
  have hRmem : ∀ r : V, r ∈ Rfin ↔ r ∈ Λ ∧ r ∈ Cell := by
    intro r
    simp [hRfin_def, hRset_def, Set.Finite.mem_toFinset]
  -- `Rset = Λ ∩ Cell` is a transversal for the cosets of `Λ'` in `Λ`.
  have hrep : ∀ lam : V, lam ∈ Λ → ∃! r : V, r ∈ Rset ∧ lam - r ∈ Λ' := by
    intro lam hlam
    obtain ⟨a, ha, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b lam
    refine ⟨(a : V) + lam, ⟨⟨add_mem (hΛ'le a.2) hlam, ?_⟩, ?_⟩, ?_⟩
    · have : (a : V) + lam = a +ᵥ lam := by
        rw [Submodule.vadd_def, vadd_eq_add]
      rw [this]
      exact ha
    · have : lam - ((a : V) + lam) = -(a : V) := by abel
      rw [this]
      exact neg_mem a.2
    · rintro r ⟨hrR, hrdiff⟩
      apply uniqCell r hrR.2 ((a : V) + lam)
      · have : (a : V) + lam = a +ᵥ lam := by
          rw [Submodule.vadd_def, vadd_eq_add]
        rw [this]
        exact ha
      · have heq : r - ((a : V) + lam) = (lam - ((a : V) + lam)) - (lam - r) := by abel
        rw [heq]
        apply sub_mem _ hrdiff
        have : lam - ((a : V) + lam) = -(a : V) := by abel
        rw [this]
        exact neg_mem a.2
  -- Translation of a set, in the form `{y | y - a ∈ s}`: measurable, same measure.
  have htrans_meas : ∀ (a : V) {s : Set V}, MeasurableSet s →
      MeasurableSet {y : V | y - a ∈ s} := by
    intro a s hs
    have hset : {y : V | y - a ∈ s} = (fun y : V => (-a) + y) ⁻¹' s := by
      ext y
      simp [sub_eq_add_neg, add_comm]
    rw [hset]
    exact hs.preimage (by fun_prop)
  have htrans_measure : ∀ (a : V) (s : Set V), μ {y : V | y - a ∈ s} = μ s := by
    intro a s
    have hset : {y : V | y - a ∈ s} = (fun y : V => (-a) + y) ⁻¹' s := by
      ext y
      simp [sub_eq_add_neg, add_comm]
    rw [hset]
    exact measure_preimage_add μ (-a) s
  -- `G`, the union of the translates of `F` by the transversal, is a
  -- fundamental domain for `Λ'`.
  set G := ⋃ r ∈ Rfin, {y : V | y - r ∈ F} with hG_def
  have hGfund : IsAddFundamentalDomain Λ' G μ := by
    apply IsAddFundamentalDomain.mk'
    · apply MeasurableSet.nullMeasurableSet
      exact MeasurableSet.biUnion Rfin.countable_toSet
        (fun r _ => htrans_meas r hFmeas)
    · intro x
      obtain ⟨a, ha, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain c x
      have hlam : (a : V) ∈ Λ := by
        have : (a : V) ∈ Submodule.span ℤ (Set.range c) := a.2
        simpa [hspan_c] using this
      obtain ⟨r, ⟨hrR, hrdiff⟩, -⟩ := hrep (-(a : V)) (neg_mem hlam)
      have hgmem : (a : V) + r ∈ Λ' := by
        have : (a : V) + r = -((-(a : V)) - r) := by abel
        rw [this]
        exact neg_mem hrdiff
      refine ⟨⟨(a : V) + r, hgmem⟩, ?_, ?_⟩
      · rw [hG_def]
        refine Set.mem_biUnion (Finset.mem_coe.mpr ((hRmem r).mpr hrR)) ?_
        simp only [Set.mem_setOf_eq]
        have heq : ((⟨(a : V) + r, hgmem⟩ : Λ') +ᵥ x) - r = (a : V) + x := by
          rw [Submodule.vadd_def, vadd_eq_add]
          show ((a : V) + r) + x - r = (a : V) + x
          rw [show ((a : V) + r) + x = ((a : V) + x) + r by abel,
            add_sub_cancel_right]
        rw [heq]
        have : (a : V) + x = a +ᵥ x := by
          rw [Submodule.vadd_def, vadd_eq_add]
        rw [this]
        exact ha
      · intro g hg
        rw [hG_def] at hg
        obtain ⟨r₂, hr₂, hg₂⟩ := Set.mem_iUnion₂.mp hg
        have hr₂R : r₂ ∈ Rset := by
          have := (hRmem r₂).mp hr₂
          exact this
        -- Compare with the chosen representative via uniqueness in `F` and `Cell`.
        have hgF : (g : V) + x - r₂ ∈ F := by
          have : (g : V) + x = g +ᵥ x := by
            rw [Submodule.vadd_def, vadd_eq_add]
          rw [this]
          exact hg₂
        have hchosenF : ((a : V) + r) + x - r ∈ F := by
          have heq : ((a : V) + r) + x - r = (a : V) + x := by abel
          rw [heq]
          have : (a : V) + x = a +ᵥ x := by
            rw [Submodule.vadd_def, vadd_eq_add]
          rw [this]
          exact ha
        have hdiffΛ : ((g : V) + x - r₂) - (((a : V) + r) + x - r) ∈ Λ := by
          have heq : ((g : V) + x - r₂) - (((a : V) + r) + x - r)
              = ((g : V) - r₂) - ((a : V) + r - r) := by abel
          rw [heq]
          apply sub_mem
          · exact sub_mem (hΛ'le g.2) hr₂R.1
          · exact sub_mem (add_mem hlam hrR.1) hrR.1
        have heqF := uniqF _ hgF _ hchosenF hdiffΛ
        have hgr : (g : V) - r₂ = (a : V) + r - r := by
          have := congrArg (fun z => z - x) heqF
          have e1 : (g : V) + x - r₂ - x = (g : V) - r₂ := by abel
          have e2 : ((a : V) + r) + x - r - x = (a : V) + r - r := by abel
          rwa [e1, e2] at this
        have hr_eq : r₂ = r := by
          apply uniqCell r₂ hr₂R.2 r hrR.2
          have heq : r₂ - r = (g : V) - ((a : V) + r) := by
            have := hgr
            -- rearrange
            have : (g : V) - r₂ = (a : V) := by
              rw [hgr]; abel
            -- from `(g:V) - r₂ = a` get `g = a + r₂`, hence `r₂ - r = g - (a + r)`
            have h2 : (g : V) = (a : V) + r₂ := by
              rw [← this]; abel
            rw [h2]; abel
          rw [heq]
          exact sub_mem g.2 hgmem
        apply Subtype.ext
        show (g : V) = (a : V) + r
        have : (g : V) - r₂ = (a : V) := by
          rw [hgr]; abel
        rw [hr_eq] at this
        rw [← this]; abel
  -- Measure of `G`: `m` disjoint translates of `F`, `m = #Rfin`.
  have hGmeasure : μ G = (Rfin.card : ENNReal) * μ F := by
    rw [hG_def, measure_biUnion_finset]
    · simp only [htrans_measure]
      rw [Finset.sum_const, nsmul_eq_mul]
    · intro r₁ hr₁ r₂ hr₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy₁ hy₂
      apply hne
      have hr₁' := (hRmem r₁).mp (Finset.mem_coe.mp hr₁)
      have hr₂' := (hRmem r₂).mp (Finset.mem_coe.mp hr₂)
      have heq := uniqF (y - r₁) hy₁ (y - r₂) hy₂ (by
        have e : (y - r₁) - (y - r₂) = r₂ - r₁ := by abel
        rw [e]
        exact sub_mem hr₂'.1 hr₁'.1)
      have : r₁ = r₂ := by
        have h := congrArg (fun z => y - z) heq
        have e1 : y - (y - r₁) = r₁ := by abel
        have e2 : y - (y - r₂) = r₂ := by abel
        rwa [e1, e2] at h
      exact this
    · intro r _
      exact htrans_meas r hFmeas
  -- Hence `μ.real Cell = m * covolume Λ`.
  have hcovCell : ZLattice.covolume Λ' μ = μ.real Cell :=
    ZLattice.covolume_eq_measure_fundamentalDomain Λ' μ hCellfund
  have hcovG : ZLattice.covolume Λ' μ = μ.real G :=
    ZLattice.covolume_eq_measure_fundamentalDomain Λ' μ hGfund
  have hcovF : ZLattice.covolume Λ μ = μ.real F :=
    ZLattice.covolume_eq_measure_fundamentalDomain Λ μ hFfund
  have hGreal : μ.real G = (Rfin.card : ℝ) * μ.real F := by
    show (μ G).toReal = (Rfin.card : ℝ) * (μ F).toReal
    rw [hGmeasure, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hp : μ.real Cell = (Rfin.card : ℝ) * ZLattice.covolume Λ μ := by
    rw [← hcovCell, hcovG, hGreal, ← hcovF]
  -- `Cell ⊆ n • K`: a point of `Cell` is `n` times an average of points of `K`.
  have hCellsub : ∀ z ∈ Cell, z ∈ (n : ℝ) • K := by
    intro z hz
    have ht : ∀ i, b.repr z i ∈ Set.Ico (0 : ℝ) 1 := hz
    have hpoint : ∀ i, (b.repr z i) • v i ∈ K := by
      intro i
      have hviK : v i ∈ K := (hvK i).2
      have h := hK_convex hviK (hK_symm _ hviK)
        (a := (1 + b.repr z i) / 2) (b := (1 - b.repr z i) / 2)
        (by have := ht i; linarith [this.1, this.2])
        (by have := ht i; linarith [this.1, this.2])
        (by ring)
      convert h using 1
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1
      ring
    set avg := ∑ i, ((n : ℝ)⁻¹) • ((b.repr z i) • v i) with havg_def
    have havgK : avg ∈ K := by
      apply hK_convex.sum_mem (t := Finset.univ)
        (w := fun _ => (n : ℝ)⁻¹) (z := fun i => (b.repr z i) • v i)
      · intro i _
        positivity
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hn0]
      · intro i _
        exact hpoint i
    refine ⟨avg, havgK, ?_⟩
    calc (n : ℝ) • avg = ∑ i, (b.repr z i) • v i := by
          rw [havg_def, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_smul, mul_inv_cancel₀ hn0, one_smul]
      _ = ∑ i, (b.repr z i) • b i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hb i]
      _ = z := b.sum_repr z
  -- Translating `Cell` by a point of `K` lands in `(n+1) • K`.
  have hadd_mem : ∀ a ∈ K, ∀ z ∈ Cell, a + z ∈ ((n : ℝ) + 1) • K := by
    intro a ha z hz
    obtain ⟨w, hw, hzw⟩ := hCellsub z hz
    refine ⟨((n : ℝ) + 1)⁻¹ • a + ((n : ℝ) / ((n : ℝ) + 1)) • w, ?_, ?_⟩
    · apply hK_convex ha hw
      · positivity
      · apply div_nonneg (by linarith) (by linarith)
      · rw [inv_eq_one_div, ← add_div,
          show (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 by ring, div_self hn1]
    · show ((n : ℝ) + 1) • (((n : ℝ) + 1)⁻¹ • a + ((n : ℝ) / ((n : ℝ) + 1)) • w) = a + z
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hn1, one_smul,
        show ((n : ℝ) + 1) * ((n : ℝ) / ((n : ℝ) + 1)) = (n : ℝ) by field_simp,
        ← hzw]
  -- Per-coset bound: translates of `Cell` by points of one coset are disjoint
  -- and contained in `(n+1) • K`.
  have hKfin : μ K ≠ ⊤ := hK_compact.measure_lt_top.ne
  have hbound : ∀ r ∈ Rfin,
      ((T.filter (fun lam => lam - r ∈ Λ')).card : ℝ) * μ.real Cell
        ≤ ((n : ℝ) + 1) ^ n * (μ K).toReal := by
    intro r hr
    set Tr := T.filter (fun lam => lam - r ∈ Λ') with hTr_def
    have hdisjU : (Tr : Set V).PairwiseDisjoint (fun lam => {y : V | y - lam ∈ Cell}) := by
      intro lam₁ hlam₁ lam₂ hlam₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy₁ hy₂
      apply hne
      have hlam₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hlam₁)
      have hlam₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hlam₂)
      have heq := uniqCell (y - lam₁) hy₁ (y - lam₂) hy₂ (by
        have e : (y - lam₁) - (y - lam₂) = (lam₂ - r) - (lam₁ - r) := by abel
        rw [e]
        exact sub_mem hlam₂'.2 hlam₁'.2)
      have h := congrArg (fun z => y - z) heq
      have e1 : y - (y - lam₁) = lam₁ := by abel
      have e2 : y - (y - lam₂) = lam₂ := by abel
      rwa [e1, e2] at h
    have hunion_sub : (⋃ lam ∈ Tr, {y : V | y - lam ∈ Cell}) ⊆ ((n : ℝ) + 1) • K := by
      intro y hy
      obtain ⟨lam, hlam, hylam⟩ := Set.mem_iUnion₂.mp hy
      have hlamT := (Finset.mem_filter.mp hlam).1
      have hlamK : lam ∈ K := ((hTmem lam).mp hlamT).2
      have : y = lam + (y - lam) := by abel
      rw [this]
      exact hadd_mem lam hlamK (y - lam) hylam
    have hmeas_union : μ (⋃ lam ∈ Tr, {y : V | y - lam ∈ Cell})
        = (Tr.card : ENNReal) * μ Cell := by
      rw [measure_biUnion_finset hdisjU
        (fun lam _ => htrans_meas lam hCellmeas)]
      simp only [htrans_measure]
      rw [Finset.sum_const, nsmul_eq_mul]
    have hENN : (Tr.card : ENNReal) * μ Cell
        ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ n) * μ K := by
      rw [← hmeas_union]
      refine le_trans (measure_mono hunion_sub) ?_
      rw [MeasureTheory.Measure.addHaar_smul, ← hn_def]
      congr 1
      rw [abs_of_nonneg (pow_nonneg (by linarith) n)]
    have hreal := (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hCellfin)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfin)).mpr hENN
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)] at hreal
    exact hreal
  -- Partition `T` by cosets and sum the per-coset bounds.
  have hTcard : T.card = ∑ r ∈ Rfin, (T.filter (fun lam => lam - r ∈ Λ')).card := by
    have hdecomp : T = Rfin.biUnion (fun r => T.filter (fun lam => lam - r ∈ Λ')) := by
      ext lam
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hlam
        obtain ⟨r, ⟨hrR, hrdiff⟩, -⟩ := hrep lam ((hTmem lam).mp hlam).1
        exact ⟨r, (hRmem r).mpr hrR, hlam, hrdiff⟩
      · rintro ⟨r, -, hlam, -⟩
        exact hlam
    refine Eq.trans (congrArg Finset.card hdecomp) (Finset.card_biUnion ?_)
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro lam hlam₁ hlam₂
    apply hne
    have hr₁' := (hRmem r₁).mp hr₁
    have hr₂' := (hRmem r₂).mp hr₂
    have h1 := (Finset.mem_filter.mp hlam₁).2
    have h2 := (Finset.mem_filter.mp hlam₂).2
    apply uniqCell r₁ hr₁'.2 r₂ hr₂'.2
    have e : r₁ - r₂ = (lam - r₂) - (lam - r₁) := by abel
    rw [e]
    exact sub_mem h2 h1
  have hsum : (T.card : ℝ) * μ.real Cell
      ≤ (Rfin.card : ℝ) * (((n : ℝ) + 1) ^ n * (μ K).toReal) := by
    calc (T.card : ℝ) * μ.real Cell
        = ∑ r ∈ Rfin, ((T.filter (fun lam => lam - r ∈ Λ')).card : ℝ) * μ.real Cell := by
          rw [hTcard]
          push_cast
          rw [Finset.sum_mul]
      _ ≤ ∑ _r ∈ Rfin, ((n : ℝ) + 1) ^ n * (μ K).toReal :=
          Finset.sum_le_sum hbound
      _ = (Rfin.card : ℝ) * (((n : ℝ) + 1) ^ n * (μ K).toReal) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Cancel `m = #Rfin > 0` and divide by the covolume.
  have hmpos : (0 : ℝ) < (Rfin.card : ℝ) := by
    have h0 : (0 : V) ∈ Rfin := by
      rw [hRmem]
      refine ⟨zero_mem Λ, ?_⟩
      intro i
      simp
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  have hcovpos : 0 < ZLattice.covolume Λ μ := ZLattice.covolume_pos Λ μ
  rw [hp] at hsum
  have hcancel : (T.card : ℝ) * ZLattice.covolume Λ μ
      ≤ ((n : ℝ) + 1) ^ n * (μ K).toReal := by
    apply le_of_mul_le_mul_left _ hmpos
    calc (Rfin.card : ℝ) * ((T.card : ℝ) * ZLattice.covolume Λ μ)
        = (T.card : ℝ) * ((Rfin.card : ℝ) * ZLattice.covolume Λ μ) := by ring
      _ ≤ (Rfin.card : ℝ) * (((n : ℝ) + 1) ^ n * (μ K).toReal) := hsum
  have hcard : ((Λ : Set V) ∩ K).ncard = T.card := by
    rw [hT_def]
    exact Set.ncard_eq_toFinset_card _ hSfinite
  rw [hcard]
  exact (le_div_iff₀ hcovpos).mpr hcancel

/-!
Proof of `cor_box` (Corollary 3.2 of the paper, \label{cor:box}).
The proof uses `lem_lattice`, which is proved above.
The private helpers come first;
`cor_box` itself follows them.
-/




/-! ## Private helpers for `cor_box` -/

/-- A submodule of `ι → ℝ` containing all coordinate vectors is everything. -/
private lemma mem_of_single_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℝ (ι → ℝ)} (h : ∀ i, Pi.single i (1 : ℝ) ∈ S) (x : ι → ℝ) :
    x ∈ S := by
  have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    funext t
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  rw [hx]
  exact S.sum_mem fun i _ => S.smul_mem _ (h i)

/-- A submodule contained in a discrete submodule is discrete. -/
private lemma discreteTopology_of_le {V : Type*} [NormedAddCommGroup V]
    {Λ L₂ : Submodule ℤ V} (h : Λ ≤ L₂) [DiscreteTopology L₂] :
    DiscreteTopology Λ :=
  DiscreteTopology.of_continuous_injective
    (Continuous.subtype_mk continuous_subtypeVal fun x => h x.2)
    (fun x y hxy => Subtype.ext (congrArg (fun z : L₂ => (z : V)) hxy))

/-- The inclusion `(ι → ℤ) → (ι → ℝ)` as a `ℤ`-linear map. -/
private def intCastLin (ι : Type*) : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun a i := (a i : ℝ)
  map_add' a b := by funext i; simp
  map_smul' z a := by
    funext i
    simp [Pi.smul_apply, zsmul_eq_mul]

private lemma intCastLin_apply {ι : Type*} (a : ι → ℤ) (i : ι) :
    intCastLin ι a i = (a i : ℝ) := rfl

private lemma intCastLin_injective (ι : Type*) :
    Function.Injective (intCastLin ι) := by
  intro a b hab
  funext i
  have := congrFun hab i
  simp only [intCastLin_apply] at this
  exact_mod_cast this

/-- The lattice `Λ_j = {b ∈ ℤ^{k-1} : Σ_{i≠j} b_i d_i ≡ 0 (mod d_j)}`,
realised inside `({i // i ≠ j} → ℝ)`. -/
private def boxLattice {k : ℕ} (d : Fin k → ℕ) (j : Fin k) :
    Submodule ℤ ({i // i ≠ j} → ℝ) where
  carrier := {b | (∀ i, ∃ z : ℤ, b i = (z : ℝ)) ∧
    ∃ m : ℤ, ∑ i, b i * (d i.1 : ℝ) = (m : ℝ) * (d j : ℝ)}
  zero_mem' := ⟨fun i => ⟨0, by simp⟩, 0, by simp⟩
  add_mem' := by
    rintro b c ⟨hb, m, hm⟩ ⟨hc, n, hn⟩
    refine ⟨fun i => ?_, m + n, ?_⟩
    · obtain ⟨z, hz⟩ := hb i
      obtain ⟨w, hw⟩ := hc i
      exact ⟨z + w, by simp [Pi.add_apply, hz, hw]⟩
    · have : ∑ i, (b + c) i * (d i.1 : ℝ)
          = (∑ i, b i * (d i.1 : ℝ)) + ∑ i, c i * (d i.1 : ℝ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_mul]
      rw [this, hm, hn]
      push_cast
      ring
  smul_mem' := by
    rintro z b ⟨hb, m, hm⟩
    refine ⟨fun i => ?_, z * m, ?_⟩
    · obtain ⟨w, hw⟩ := hb i
      exact ⟨z * w, by simp [Pi.smul_apply, zsmul_eq_mul, hw]⟩
    · have : ∑ i, (z • b) i * (d i.1 : ℝ)
          = (z : ℝ) * ∑ i, b i * (d i.1 : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Pi.smul_apply, zsmul_eq_mul]; ring
      rw [this, hm]
      push_cast
      ring

private lemma mem_boxLattice {k : ℕ} {d : Fin k → ℕ} {j : Fin k}
    {b : {i // i ≠ j} → ℝ} :
    b ∈ boxLattice d j ↔ (∀ i, ∃ z : ℤ, b i = (z : ℝ)) ∧
      ∃ m : ℤ, ∑ i, b i * (d i.1 : ℝ) = (m : ℝ) * (d j : ℝ) :=
  Iff.rfl

/-- The projected edge vector for an ordered pair `(u, v)`, forgetting `j`:
coordinate `q_u / gcd(q_u, q_v)` at `u`, `-q_v / gcd(q_u, q_v)` at `v`. -/
private noncomputable def edgeVec {k : ℕ} (qvec : Fin k → ℕ) (j u v : Fin k) :
    ({i // i ≠ j} → ℝ) :=
  fun i => (if i.1 = u then (qvec u : ℝ) / (Nat.gcd (qvec u) (qvec v) : ℝ) else 0)
    - (if i.1 = v then (qvec v : ℝ) / (Nat.gcd (qvec u) (qvec v) : ℝ) else 0)

private lemma edgeVec_neg {k : ℕ} (qvec : Fin k → ℕ) (j u v : Fin k) :
    edgeVec qvec j v u = -edgeVec qvec j u v := by
  funext i
  simp only [edgeVec, Pi.neg_apply, Nat.gcd_comm (qvec v) (qvec u)]
  ring

/-- The family of projected edge vectors indexed by the edges of `T`
(the orientation of an edge `e` is the representative `e.1.out` of the unordered pair). -/
private noncomputable def edgeFamily {k : ℕ} (qvec : Fin k → ℕ) (j : Fin k)
    (T : SimpleGraph (Fin k)) : T.edgeSet → ({i // i ≠ j} → ℝ) :=
  fun e => edgeVec qvec j e.1.out.1 e.1.out.2

private lemma edgeVec_mem_span_edgeFamily {k : ℕ} (qvec : Fin k → ℕ) (j : Fin k)
    (T : SimpleGraph (Fin k)) {u v : Fin k} (h : T.Adj u v) :
    edgeVec qvec j u v ∈
      Submodule.span ℝ (Set.range (edgeFamily qvec j T)) := by
  classical
  set e : T.edgeSet := ⟨s(u, v), by rwa [SimpleGraph.mem_edgeSet]⟩ with he
  have hmem : edgeFamily qvec j T e ∈
      Submodule.span ℝ (Set.range (edgeFamily qvec j T)) :=
    Submodule.subset_span ⟨e, rfl⟩
  have hout : s(e.1.out.1, e.1.out.2) = s(u, v) := e.1.out_eq
  rcases Sym2.rel_iff.mp (Sym2.eq.mp hout) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : edgeFamily qvec j T e = edgeVec qvec j u v := by
      simp only [edgeFamily, h1, h2]
    rwa [this] at hmem
  · have : edgeFamily qvec j T e = edgeVec qvec j v u := by
      simp only [edgeFamily, h1, h2]
    rw [this, edgeVec_neg] at hmem
    simpa using neg_mem hmem

/-- Telescoping along a walk: the vector `e_u - (q_i/q_u) e_i`
(projected, forgetting `j`) lies in the span of the projected edge vectors.
For `u = j` this is `-(q_i/q_j) e_i`, so the edge vectors span everything. -/
private lemma walk_mem_span {k : ℕ} (qvec : Fin k → ℕ) (hq : ∀ i, qvec i ≠ 0)
    (j : Fin k) (T : SimpleGraph (Fin k)) {u i : Fin k} (p : T.Walk u i) :
    (fun x : {t // t ≠ j} =>
      (if x.1 = u then (1 : ℝ) else 0)
        - (qvec i : ℝ) / (qvec u : ℝ) * (if x.1 = i then (1 : ℝ) else 0)) ∈
      Submodule.span ℝ (Set.range (edgeFamily qvec j T)) := by
  induction p with
  | nil =>
    rename_i w
    have hzero : (fun x : {t // t ≠ j} =>
        (if x.1 = w then (1 : ℝ) else 0)
          - (qvec w : ℝ) / (qvec w : ℝ) * (if x.1 = w then (1 : ℝ) else 0)) = 0 := by
      funext x
      by_cases hx : x.1 = w <;> simp [hx, hq w]
    rw [hzero]
    exact Submodule.zero_mem _
  | cons h p ih =>
    rename_i u v i
    have hγ : (Nat.gcd (qvec u) (qvec v) : ℝ) ≠ 0 := by
      have : 0 < Nat.gcd (qvec u) (qvec v) :=
        Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hq u))
      exact_mod_cast this.ne'
    have hqu : (qvec u : ℝ) ≠ 0 := by exact_mod_cast hq u
    have hqv : (qvec v : ℝ) ≠ 0 := by exact_mod_cast hq v
    have heq : (fun x : {t // t ≠ j} =>
          (if x.1 = u then (1 : ℝ) else 0)
            - (qvec i : ℝ) / (qvec u : ℝ) * (if x.1 = i then (1 : ℝ) else 0))
        = ((Nat.gcd (qvec u) (qvec v) : ℝ) / (qvec u : ℝ)) • edgeVec qvec j u v
          + ((qvec v : ℝ) / (qvec u : ℝ)) • (fun x : {t // t ≠ j} =>
              (if x.1 = v then (1 : ℝ) else 0)
                - (qvec i : ℝ) / (qvec v : ℝ) * (if x.1 = i then (1 : ℝ) else 0)) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, edgeVec, smul_eq_mul]
      split_ifs <;> field_simp <;> ring
    rw [heq]
    exact add_mem
      ((Submodule.span ℝ _).smul_mem _ (edgeVec_mem_span_edgeFamily qvec j T h))
      ((Submodule.span ℝ _).smul_mem _ ih)

/-- The homomorphism `b ↦ Σ_{i≠j} b_i d_i` from `ℤ^{k-1}` to `ZMod (d j)`.
When it is surjective, as in the proof of `cor_box`, its kernel has index `d_j`. -/
private def weightedZModHom {k : ℕ} (d : Fin k → ℕ) (j : Fin k) :
    ({i // i ≠ j} → ℤ) →+ ZMod (d j) where
  toFun a := ∑ i, (a i : ZMod (d j)) * (d i.1 : ZMod (d j))
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply, Int.cast_add, add_mul]
    rw [Finset.sum_add_distrib]

private lemma weightedZModHom_apply {k : ℕ} (d : Fin k → ℕ) (j : Fin k)
    (a : {i // i ≠ j} → ℤ) :
    weightedZModHom d j a = ∑ i, (a i : ZMod (d j)) * (d i.1 : ZMod (d j)) := rfl

/-- Sum over the subtype `{i // i ≠ j}` as a sum over `Finset.univ.erase j`. -/
private lemma sum_subtype_ne {k : ℕ} {j : Fin k} {β : Type*} [AddCommMonoid β]
    (g : Fin k → β) :
    ∑ i : {t // t ≠ j}, g i.1 = ∑ i ∈ Finset.univ.erase j, g i :=
  (Finset.sum_subtype (Finset.univ.erase j)
    (fun x => by simp [Finset.mem_erase]) g).symm

private lemma prod_subtype_ne {k : ℕ} {j : Fin k} {β : Type*} [CommMonoid β]
    (g : Fin k → β) :
    ∏ i : {t // t ≠ j}, g i.1 = ∏ i ∈ Finset.univ.erase j, g i :=
  (Finset.prod_subtype (Finset.univ.erase j)
    (fun x => by simp [Finset.mem_erase]) g).symm

/-! ## `cor_box` -/

-- \label{cor:box}
theorem cor_box {k : ℕ} (hk : 2 ≤ k)
    (qvec : Fin k → ℕ) (hq : ∀ i, 1 ≤ qvec i)
    (nvec : Fin k → ℝ) (hn : ∀ i, 0 < nvec i)
    (T : SimpleGraph (Fin k)) (hT : T.IsTree)
    (hedge : ∀ i j : Fin k, T.Adj i j →
      max ((qvec i : ℝ) / nvec i) ((qvec j : ℝ) / nvec j) ≤
        (Nat.gcd (qvec i) (qvec j) : ℝ))
    (c : ℝ) :
    haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    ({a : Fin k → ℤ |
        (∀ i, |(a i : ℝ)| ≤ nvec i) ∧
        ∑ i : Fin k, (a i : ℝ) / (qvec i : ℝ) = c}.ncard : ℝ) ≤
      (4 * (k : ℝ)) ^ (k - 1) * (∏ i : Fin k, nvec i) *
        Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin k => (qvec j : ℝ) / (nvec j * (L_vec qvec : ℝ))) := by
  classical
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  -- Choose `j` minimising `q_j / (n_j * L)`.
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin k => (qvec j : ℝ) / (nvec j * (L_vec qvec : ℝ)))
  rw [hj]
  set L : ℕ := L_vec qvec with hLdef
  set d : Fin k → ℕ := fun i => L / qvec i with hddef
  have hdvdL : ∀ i, qvec i ∣ L := by
    intro i
    rw [hLdef]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  have hLpos : 0 < L := by
    rw [hLdef]
    apply Nat.pos_of_ne_zero
    show Finset.univ.lcm qvec ≠ 0
    rw [ne_eq, Finset.lcm_eq_zero_iff]
    push_neg
    intro i _
    have hi := hq i
    omega
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hqd : ∀ i, qvec i * d i = L := fun i => Nat.mul_div_cancel' (hdvdL i)
  have hdpos : ∀ i, 0 < d i := by
    intro i
    by_contra h
    have h0 : d i = 0 := Nat.eq_zero_of_not_pos h
    have hi := hqd i
    rw [h0, mul_zero] at hi
    exact hLpos.ne' hi.symm
  have hqdR : ∀ i, (qvec i : ℝ) * (d i : ℝ) = (L : ℝ) := by
    intro i; exact_mod_cast hqd i
  have hdqR : ∀ i, (d i : ℝ) * (qvec i : ℝ) = (L : ℝ) := by
    intro i; rw [mul_comm]; exact hqdR i
  have hqr : ∀ i, (qvec i : ℝ) ≠ 0 := by
    intro i
    have hi := hq i
    exact_mod_cast (by omega : qvec i ≠ 0)
  have hdr : ∀ i, (d i : ℝ) ≠ 0 := by
    intro i; exact_mod_cast (hdpos i).ne'
  haveI : NeZero (d j) := ⟨(hdpos j).ne'⟩
  -- The counted set; dispose of the empty case.
  set A : Set (Fin k → ℤ) := {a : Fin k → ℤ |
    (∀ i, |(a i : ℝ)| ≤ nvec i) ∧
    ∑ i : Fin k, (a i : ℝ) / (qvec i : ℝ) = c} with hAdef
  by_cases hA : A = ∅
  · rw [hA, Set.ncard_empty]
    simp only [Nat.cast_zero]
    have hprod : 0 < ∏ i : Fin k, nvec i :=
      Finset.prod_pos fun i _ => hn i
    have hnj : 0 < nvec j := hn j
    have hqj : (0 : ℝ) < (qvec j : ℝ) := by exact_mod_cast hq j
    positivity
  obtain ⟨a0, ha0⟩ := Set.nonempty_iff_ne_empty.mpr hA
  obtain ⟨ha0bound, ha0sum⟩ := ha0
  -- The box `K = ∏_{i≠j} [-2 n_i, 2 n_i]`.
  set K : Set ({i // i ≠ j} → ℝ) :=
    Set.Icc (fun i => -2 * nvec i.1) (fun i => 2 * nvec i.1) with hKdef
  have hKmem : ∀ x : {i // i ≠ j} → ℝ,
      x ∈ K ↔ ∀ i, |x i| ≤ 2 * nvec i.1 := by
    intro x
    constructor
    · intro hx i
      rw [abs_le]
      constructor
      · have := hx.1 i; simpa using this
      · have := hx.2 i; simpa using this
    · intro hx
      constructor <;> intro i <;> have h := abs_le.mp (hx i)
      · simpa using h.1
      · simpa using h.2
  -- The standard lattice `ℤ^{k-1}` and its identification with a `ZSpan`.
  have hL2eq : LinearMap.range (intCastLin {i // i ≠ j})
      = Submodule.span ℤ (Set.range (Pi.basisFun ℝ {i // i ≠ j})) := by
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      have heq : intCastLin {i // i ≠ j} a
          = ∑ i, a i • Pi.basisFun ℝ {i // i ≠ j} i := by
        funext x
        rw [Finset.sum_apply]
        simp [intCastLin_apply, Pi.basisFun_apply, Pi.single_apply,
          Finset.sum_ite_eq', zsmul_eq_mul]
      rw [heq]
      exact (Submodule.span ℤ _).sum_mem fun i _ =>
        (Submodule.span ℤ _).smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hb
      have hle : Submodule.span ℤ (Set.range (Pi.basisFun ℝ {i // i ≠ j}))
          ≤ LinearMap.range (intCastLin {i // i ≠ j}) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨Pi.single i 1, ?_⟩
        funext x
        by_cases hx : x = i <;>
          simp [intCastLin_apply, Pi.basisFun_apply, Pi.single_apply, hx]
      exact hle hb
  haveI : DiscreteTopology (LinearMap.range (intCastLin {i // i ≠ j})) := by
    rw [hL2eq]; infer_instance
  haveI : IsZLattice ℝ (LinearMap.range (intCastLin {i // i ≠ j})) :=
    ⟨by rw [hL2eq]; exact ZSpan.span_top _⟩
  have hΛle : boxLattice d j ≤ LinearMap.range (intCastLin {i // i ≠ j}) := by
    intro b hb
    obtain ⟨hbint, -⟩ := mem_boxLattice.mp hb
    choose a ha using hbint
    exact ⟨a, by funext i; rw [intCastLin_apply]; exact (ha i).symm⟩
  haveI : DiscreteTopology (boxLattice d j) := discreteTopology_of_le hΛle
  haveI : IsZLattice ℝ (boxLattice d j) := ⟨by
    rw [eq_top_iff]
    intro x _
    apply mem_of_single_mem _ x
    intro i
    have hmem : (d j : ℝ) • Pi.single i (1 : ℝ) ∈ boxLattice d j := by
      rw [mem_boxLattice]
      constructor
      · intro t
        by_cases ht : t = i
        · subst ht
          exact ⟨(d j : ℤ), by simp [Pi.smul_apply, Pi.single_apply]⟩
        · exact ⟨0, by simp [Pi.smul_apply, Pi.single_apply, ht]⟩
      · refine ⟨(d i.1 : ℤ), ?_⟩
        rw [Finset.sum_eq_single i]
        · rw [Pi.smul_apply, Pi.single_eq_same]
          simp only [smul_eq_mul, mul_one]
          push_cast
          ring
        · intro t _ ht
          simp [Pi.smul_apply, Pi.single_apply, ht]
        · simp
    have h2 := (Submodule.span ℝ ((boxLattice d j : Submodule ℤ ({i // i ≠ j} → ℝ)) :
        Set ({i // i ≠ j} → ℝ))).smul_mem
      ((d j : ℝ))⁻¹ (Submodule.mem_span_of_mem (R := ℝ)
        (s := ((boxLattice d j : Submodule ℤ ({i // i ≠ j} → ℝ)) :
        Set ({i // i ≠ j} → ℝ)))
        (x := (d j : ℝ) • Pi.single i (1 : ℝ)) hmem)
    rwa [smul_smul, inv_mul_cancel₀ (hdr j), one_smul] at h2⟩
  -- `gcd_i d_i = 1`: if `g = gcd_i d_i` then every `q_i ∣ L / g`, so
  -- `L ∣ L / g`, forcing `g = 1`.
  have hgcd1 : Finset.univ.gcd d = 1 := by
    set g : ℕ := Finset.univ.gcd d with hgdef
    have hg_dvd : ∀ i, g ∣ d i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
    have hgpos : 0 < g :=
      Nat.pos_of_dvd_of_pos (hg_dvd ⟨0, by omega⟩) (hdpos ⟨0, by omega⟩)
    have hq_dvd : ∀ i, qvec i ∣ L / g := by
      intro i
      obtain ⟨t, ht⟩ := hg_dvd i
      refine ⟨t, ?_⟩
      have hL : L = g * (qvec i * t) := by
        rw [← hqd i, ht]; ring
      rw [hL, Nat.mul_div_cancel_left _ hgpos]
    have hlcm_dvd : L ∣ L / g :=
      Finset.lcm_dvd fun i _ => hq_dvd i
    have hg_dvd_L : g ∣ L :=
      dvd_trans (hg_dvd ⟨0, by omega⟩)
        ⟨qvec ⟨0, by omega⟩, by rw [mul_comm]; exact (hqd ⟨0, by omega⟩).symm⟩
    have hLg_pos : 0 < L / g :=
      Nat.div_pos (Nat.le_of_dvd hLpos hg_dvd_L) hgpos
    have heq : L / g = L :=
      le_antisymm (Nat.div_le_self L g) (Nat.le_of_dvd hLg_pos hlcm_dvd)
    have hmul : g * L = 1 * L := by
      have h1 : g * (L / g) = L := Nat.mul_div_cancel' hg_dvd_L
      rw [heq] at h1
      rw [h1, one_mul]
    exact Nat.mul_right_cancel hLpos hmul
  -- Bézout: `Σ_i d_i u_i = 1`, hence `weightedZModHom` is surjective.
  obtain ⟨u, hu⟩ := Finset.univ.gcd_eq_sum_mul (fun i => (d i : ℤ))
  have hgcdZ : Finset.univ.gcd (fun i => (d i : ℤ)) = 1 := by
    have hdvd1 : Finset.univ.gcd (fun i => (d i : ℤ)) ∣ 1 := by
      rw [← Nat.cast_one, ← hgcd1]
      exact Int.dvd_natCast.mpr
        (Finset.dvd_gcd fun i _ =>
          Int.dvd_natCast.mp (Finset.gcd_dvd (Finset.mem_univ i)))
    have hnat : (Finset.univ.gcd (fun i => (d i : ℤ))).natAbs = 1 :=
      Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr (by simpa using hdvd1))
    have hnonneg := Finset.Int.finsetGcd_nonneg (s := Finset.univ) (f := fun i => (d i : ℤ))
    omega
  rw [hgcdZ] at hu
  have hφsurj : Function.Surjective (weightedZModHom d j) := by
    have h1 : weightedZModHom d j (fun i => u i.1) = 1 := by
      have herase : ∑ i ∈ Finset.univ.erase j, (d i : ℤ) * u i
          = 1 - (d j : ℤ) * u j := by
        have h := Finset.add_sum_erase Finset.univ (fun i => (d i : ℤ) * u i)
          (Finset.mem_univ j)
        linarith
      have hcast : (∑ i ∈ Finset.univ.erase j,
            (u i : ZMod (d j)) * (d i : ZMod (d j)))
          = ((∑ i ∈ Finset.univ.erase j, (d i : ℤ) * u i : ℤ) : ZMod (d j)) := by
        rw [Int.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [weightedZModHom_apply,
        sum_subtype_ne (fun i => (u i : ZMod (d j)) * (d i : ZMod (d j))),
        hcast, herase]
      push_cast
      simp
    intro y
    refine ⟨y.val • (fun i => u i.1), ?_⟩
    rw [map_nsmul, h1]
    simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
  -- Identify `Λ_j` and `ℤ^{k-1}` as images from `ℤ^{k-1}`.
  have hΛadd : (boxLattice d j).toAddSubgroup
      = (AddMonoidHom.ker (weightedZModHom d j)).map
          (intCastLin {i // i ≠ j}).toAddMonoidHom := by
    ext b
    constructor
    · intro hb
      obtain ⟨hbint, m, hm⟩ := mem_boxLattice.mp hb
      choose a ha using hbint
      refine ⟨a, ?_, ?_⟩
      · show weightedZModHom d j a = 0
        rw [weightedZModHom_apply]
        have hsumZ : (d j : ℤ) ∣ ∑ i, a i * (d i.1 : ℤ) := by
          refine ⟨m, ?_⟩
          have hR : ((∑ i, a i * (d i.1 : ℤ) : ℤ) : ℝ)
              = (((d j : ℤ) * m : ℤ) : ℝ) := by
            push_cast
            rw [mul_comm (d j : ℝ) (m : ℝ), ← hm]
            exact Finset.sum_congr rfl fun i _ => by rw [ha i]
          exact_mod_cast hR
        have hcast : (∑ i, (a i : ZMod (d j)) * (d i.1 : ZMod (d j)))
            = ((∑ i, a i * (d i.1 : ℤ) : ℤ) : ZMod (d j)) := by
          rw [Int.cast_sum]
          exact Finset.sum_congr rfl fun i _ => by push_cast; ring
        rw [hcast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hsumZ
      · funext i
        show intCastLin {i // i ≠ j} a i = b i
        rw [intCastLin_apply]
        exact (ha i).symm
    · rintro ⟨a, ha, rfl⟩
      show intCastLin {i // i ≠ j} a ∈ boxLattice d j
      rw [mem_boxLattice]
      constructor
      · intro i
        exact ⟨a i, by rw [intCastLin_apply]⟩
      · have ha' : weightedZModHom d j a = 0 := ha
        rw [weightedZModHom_apply] at ha'
        have hdvd : (d j : ℤ) ∣ ∑ i, a i * (d i.1 : ℤ) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          have hcast : ((∑ i, a i * (d i.1 : ℤ) : ℤ) : ZMod (d j))
              = ∑ i, (a i : ZMod (d j)) * (d i.1 : ZMod (d j)) := by
            rw [Int.cast_sum]
            exact Finset.sum_congr rfl fun i _ => by push_cast; ring
          rw [hcast]
          exact ha'
        obtain ⟨m, hm⟩ := hdvd
        refine ⟨m, ?_⟩
        have hR : ((∑ i, a i * (d i.1 : ℤ) : ℤ) : ℝ)
            = (((d j : ℤ) * m : ℤ) : ℝ) := by rw [hm]
        push_cast at hR
        simp only [intCastLin_apply]
        linear_combination hR
  have hL2add : (LinearMap.range (intCastLin {i // i ≠ j})).toAddSubgroup
      = (⊤ : AddSubgroup ({i // i ≠ j} → ℤ)).map
          (intCastLin {i // i ≠ j}).toAddMonoidHom := by
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, AddSubgroup.mem_top a, rfl⟩
    · rintro ⟨a, -, rfl⟩
      exact ⟨a, rfl⟩
  have hrel : (boxLattice d j).toAddSubgroup.relIndex
      (LinearMap.range (intCastLin {i // i ≠ j})).toAddSubgroup = d j := by
    rw [hΛadd, hL2add,
      AddSubgroup.relIndex_map_map_of_injective _ _
        (intCastLin_injective {i // i ≠ j}),
      AddSubgroup.relIndex_top_right]
    unfold AddSubgroup.index
    rw [Nat.card_congr
        (QuotientAddGroup.quotientKerEquivOfSurjective _ hφsurj).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  -- Covolume of the standard lattice is `1`; hence covolume of `Λ_j` is `d_j`.
  have hcovL2 : ZLattice.covolume (LinearMap.range (intCastLin {i // i ≠ j}))
      MeasureTheory.volume = 1 := by
    set eΨ : ({i // i ≠ j} → ℤ) ≃ₗ[ℤ]
        LinearMap.range (intCastLin {i // i ≠ j}) :=
      LinearEquiv.ofInjective _ (intCastLin_injective {i // i ≠ j}) with heΨdef
    set bL2 := (Pi.basisFun ℤ {i // i ≠ j}).map eΨ with hbL2def
    rw [ZLattice.covolume_eq_det _ bL2]
    have hmat : Matrix.of (Subtype.val ∘ ⇑bL2) = 1 := by
      ext i x
      have hb : (bL2 i : {t // t ≠ j} → ℝ) = Pi.single i (1 : ℝ) := by
        have hbi : (bL2 i : {t // t ≠ j} → ℝ)
            = intCastLin {t // t ≠ j} (Pi.basisFun ℤ {t // t ≠ j} i) := rfl
        funext t
        rw [hbi]
        by_cases ht : t = i <;>
          simp [Pi.basisFun_apply, Pi.single_apply, intCastLin_apply, ht]
      simp only [Matrix.of_apply, Function.comp_apply, hb, Pi.single_apply,
        Matrix.one_apply]
      by_cases hxi : i = x
      · simp [hxi]
      · simp [hxi, Ne.symm hxi]
    rw [hmat, Matrix.det_one, abs_one]
  have hcov : ZLattice.covolume (boxLattice d j) MeasureTheory.volume
      = (d j : ℝ) := by
    have h := ZLattice.covolume_div_covolume_eq_relIndex (boxLattice d j)
      (LinearMap.range (intCastLin {i // i ≠ j})) hΛle
    rw [hrel, hcovL2, div_one] at h
    exact h
  -- Projected edge vectors lie in `Λ_j ∩ K`.
  have hedge_mem : ∀ u v : Fin k, T.Adj u v →
      edgeVec qvec j u v ∈ ((boxLattice d j : Submodule ℤ ({i // i ≠ j} → ℝ)) :
        Set ({i // i ≠ j} → ℝ)) ∩ K := by
    intro u v hadj
    set γ : ℕ := Nat.gcd (qvec u) (qvec v) with hγdef
    have hγpos : 0 < γ :=
      Nat.gcd_pos_of_pos_left _ (Nat.lt_of_lt_of_le zero_lt_one (hq u))
    have hγr : (γ : ℝ) ≠ 0 := by exact_mod_cast hγpos.ne'
    have hγdvd_u : γ ∣ qvec u := Nat.gcd_dvd_left _ _
    have hγdvd_v : γ ∣ qvec v := Nat.gcd_dvd_right _ _
    have hbound := hedge u v hadj
    have hqu_le : (qvec u : ℝ) / (γ : ℝ) ≤ nvec u := by
      have h1 : (qvec u : ℝ) / nvec u ≤ (γ : ℝ) :=
        le_trans (le_max_left _ _) hbound
      rw [div_le_iff₀ (hn u)] at h1
      rw [div_le_iff₀ (by exact_mod_cast hγpos : (0 : ℝ) < γ), mul_comm]
      exact h1
    have hqv_le : (qvec v : ℝ) / (γ : ℝ) ≤ nvec v := by
      have h1 : (qvec v : ℝ) / nvec v ≤ (γ : ℝ) :=
        le_trans (le_max_right _ _) hbound
      rw [div_le_iff₀ (hn v)] at h1
      rw [div_le_iff₀ (by exact_mod_cast hγpos : (0 : ℝ) < γ), mul_comm]
      exact h1
    have hLu : (qvec u : ℝ) / (γ : ℝ) * (d u : ℝ) = (L : ℝ) / (γ : ℝ) := by
      rw [div_mul_eq_mul_div, hqdR u]
    have hLv : (qvec v : ℝ) / (γ : ℝ) * (d v : ℝ) = (L : ℝ) / (γ : ℝ) := by
      rw [div_mul_eq_mul_div, hqdR v]
    constructor
    · show edgeVec qvec j u v ∈ boxLattice d j
      rw [mem_boxLattice]
      constructor
      · intro i
        refine ⟨(if i.1 = u then ((qvec u / γ : ℕ) : ℤ) else 0)
          - (if i.1 = v then ((qvec v / γ : ℕ) : ℤ) else 0), ?_⟩
        simp only [edgeVec, ← hγdef, Int.cast_sub, Int.cast_ite, Int.cast_zero,
          Int.cast_natCast]
        congr 1 <;> split_ifs <;>
          first
            | exact (Nat.cast_div hγdvd_u hγr).symm
            | exact (Nat.cast_div hγdvd_v hγr).symm
            | rfl
      · have hsum_ite : ∀ (t : Fin k) (A : ℝ),
            ∑ i : {s // s ≠ j}, (if i.1 = t then A else 0) * (d i.1 : ℝ)
              = if t ≠ j then A * (d t : ℝ) else 0 := by
          intro t A
          by_cases ht : t ≠ j
          · rw [if_pos ht, Finset.sum_eq_single ⟨t, ht⟩]
            · simp
            · intro i _ hi
              have hne : i.1 ≠ t := fun h => hi (Subtype.ext h)
              simp [hne]
            · simp
          · rw [if_neg ht]
            apply Finset.sum_eq_zero
            intro i _
            have hne : i.1 ≠ t := by
              rintro rfl
              exact i.2 (of_not_not ht)
            simp [hne]
        have hsumeq : ∑ i, edgeVec qvec j u v i * (d i.1 : ℝ)
            = (if u ≠ j then (qvec u : ℝ) / (γ : ℝ) * (d u : ℝ) else 0)
              - (if v ≠ j then (qvec v : ℝ) / (γ : ℝ) * (d v : ℝ) else 0) := by
          have hsplit : ∑ i, edgeVec qvec j u v i * (d i.1 : ℝ)
              = (∑ i : {s // s ≠ j}, (if i.1 = u then (qvec u : ℝ) / (γ : ℝ) else 0)
                    * (d i.1 : ℝ))
                - ∑ i : {s // s ≠ j}, (if i.1 = v then (qvec v : ℝ) / (γ : ℝ) else 0)
                    * (d i.1 : ℝ) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by
              simp only [edgeVec, ← hγdef]
              ring
          rw [hsplit, hsum_ite, hsum_ite]
        by_cases hu : u = j <;> by_cases hv : v = j
        · subst hu; subst hv
          exact absurd rfl hadj.ne
        · refine ⟨-((qvec j / γ : ℕ) : ℤ), ?_⟩
          have hγdvd_j : γ ∣ qvec j := hu ▸ hγdvd_u
          have hLj : (qvec j : ℝ) / (γ : ℝ) * (d j : ℝ) = (L : ℝ) / (γ : ℝ) :=
            hu ▸ hLu
          rw [hsumeq, if_neg (by simp [hu]), if_pos hv, hLv, zero_sub,
            Int.cast_neg, Int.cast_natCast, Nat.cast_div hγdvd_j hγr,
            neg_mul, hLj]
        · refine ⟨((qvec j / γ : ℕ) : ℤ), ?_⟩
          have hγdvd_j : γ ∣ qvec j := hv ▸ hγdvd_v
          have hLj : (qvec j : ℝ) / (γ : ℝ) * (d j : ℝ) = (L : ℝ) / (γ : ℝ) :=
            hv ▸ hLv
          rw [hsumeq, if_pos hu, if_neg (by simp [hv]), hLu, sub_zero,
            Int.cast_natCast, Nat.cast_div hγdvd_j hγr, hLj]
        · refine ⟨0, ?_⟩
          rw [hsumeq, if_pos hu, if_pos hv, hLu, hLv]
          simp
    · rw [hKmem]
      intro i
      by_cases hu : i.1 = u <;> by_cases hv : i.1 = v
      · exfalso
        exact hadj.ne (hu.symm.trans hv)
      · have he : edgeVec qvec j u v i = (qvec u : ℝ) / (γ : ℝ) := by
          simp only [edgeVec, ← hγdef, if_pos hu, if_neg hv, sub_zero]
        rw [he, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (qvec u : ℝ) / γ)]
        have h1 : nvec u = nvec i.1 := by rw [hu]
        linarith [hqu_le, hn i.1]
      · have he : edgeVec qvec j u v i = -((qvec v : ℝ) / (γ : ℝ)) := by
          simp only [edgeVec, ← hγdef, if_neg hu, if_pos hv, zero_sub]
        rw [he, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (qvec v : ℝ) / γ)]
        have h1 : nvec v = nvec i.1 := by rw [hv]
        linarith [hqv_le, hn i.1]
      · have he : edgeVec qvec j u v i = 0 := by
          simp only [edgeVec, ← hγdef, if_neg hu, if_neg hv, sub_self]
        rw [he, abs_zero]
        linarith [hn i.1]
  -- The edge vectors span: telescoping along walks from `j`.
  have hcard_subtype : Fintype.card {i // i ≠ j} = k - 1 := by
    have h1 := Fintype.card_subtype_compl (p := fun i : Fin k => i = j)
    simp only [Fintype.card_subtype_eq, Fintype.card_fin] at h1
    simpa using h1
  have hfinrank : Module.finrank ℝ ({i // i ≠ j} → ℝ) = k - 1 := by
    rw [Module.finrank_pi, hcard_subtype]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (edgeFamily qvec j T)) := by
    intro x _
    apply mem_of_single_mem _ x
    intro i
    obtain ⟨p⟩ := hT.connected.preconnected j i.1
    have hwalk := walk_mem_span qvec (fun t => by
      have := hq t; omega) j T p
    have heqvec : (fun x : {t // t ≠ j} =>
          (if x.1 = j then (1 : ℝ) else 0)
            - (qvec i.1 : ℝ) / (qvec j : ℝ) * (if x.1 = i.1 then (1 : ℝ) else 0))
        = (-((qvec i.1 : ℝ) / (qvec j : ℝ))) • Pi.single i (1 : ℝ) := by
      funext x
      by_cases hx : x = i
      · simp [hx, Pi.single_apply, x.2, i.2, hqr i.1, hqr j]
      · have hx1 : x.1 ≠ i.1 := fun h => hx (Subtype.ext h)
        simp [hx, hx1, Pi.single_apply, x.2]
    rw [heqvec] at hwalk
    have h2 := (Submodule.span ℝ (Set.range (edgeFamily qvec j T))).smul_mem
      (-((qvec i.1 : ℝ) / (qvec j : ℝ)))⁻¹ hwalk
    rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (div_ne_zero (hqr i.1) (hqr j))),
      one_smul] at h2
  have hcard_edge : Fintype.card T.edgeSet = k - 1 := by
    have h := hT.card_edgeFinset
    rw [Fintype.card_fin] at h
    have hcard2 : Fintype.card T.edgeSet = T.edgeFinset.card := by
      simp [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card]
    omega
  have hindep : LinearIndependent ℝ (edgeFamily qvec j T) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan
      (by rw [hcard_edge, hfinrank])
  -- Apply `lem_lattice` in `ℝ^{k-1}`.
  have hlem := lem_lattice (V := {i // i ≠ j} → ℝ) (μ := MeasureTheory.volume)
    (by rw [hfinrank]; omega) (boxLattice d j) K isCompact_Icc (convex_Icc _ _)
    (by
      intro x hx
      rw [hKmem] at hx ⊢
      intro i
      simpa using hx i)
    ⟨fun t => edgeFamily qvec j T
        ((Fintype.equivFinOfCardEq hcard_edge).symm (Fin.cast hfinrank t)),
      fun t => by
        set e := (Fintype.equivFinOfCardEq hcard_edge).symm (Fin.cast hfinrank t)
        have hadj : T.Adj e.1.out.1 e.1.out.2 := by
          have hmem : s(e.1.out.1, e.1.out.2) ∈ T.edgeSet := by
            rw [show s(e.1.out.1, e.1.out.2) = e.1 from e.1.out_eq]
            exact e.2
          rwa [SimpleGraph.mem_edgeSet] at hmem
        exact hedge_mem _ _ hadj,
      hindep.comp _ (Function.Injective.comp (Equiv.injective _)
        (Fin.cast_injective hfinrank))⟩
  -- Volume of the box.
  have hvol : (MeasureTheory.volume K).toReal
      = 4 ^ (k - 1) * ∏ i ∈ Finset.univ.erase j, nvec i := by
    rw [hKdef, Real.volume_Icc_pi_toReal (fun i => by
      have := hn i.1
      simp only
      linarith)]
    have hterm : ∀ i : {t // t ≠ j},
        2 * nvec i.1 - -2 * nvec i.1 = 4 * nvec i.1 := fun i => by ring
    rw [Finset.prod_congr rfl (fun i _ => hterm i), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hcard_subtype, prod_subtype_ne]
  -- Finiteness of `Λ_j ∩ K` (integer points in a box).
  have hfin_target : (((boxLattice d j : Submodule ℤ ({i // i ≠ j} → ℝ)) :
        Set ({i // i ≠ j} → ℝ)) ∩ K).Finite := by
    refine Set.Finite.subset (Finset.finite_toSet
      (Finset.image (intCastLin {i // i ≠ j})
        (Fintype.piFinset fun i : {t // t ≠ j} =>
          Finset.Icc (-⌈2 * nvec i.1⌉) ⌈2 * nvec i.1⌉))) ?_
    intro b hb
    obtain ⟨hbΛ, hbK⟩ := hb
    obtain ⟨hbint, -⟩ := mem_boxLattice.mp hbΛ
    choose z hz using hbint
    refine Finset.mem_image.mpr ⟨z, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hbi : |b i| ≤ 2 * nvec i.1 := (hKmem b).mp hbK i
      rw [hz i] at hbi
      have hle : |(z i : ℝ)| ≤ (⌈2 * nvec i.1⌉ : ℝ) :=
        le_trans hbi (Int.le_ceil _)
      have hleZ : |z i| ≤ ⌈2 * nvec i.1⌉ := by exact_mod_cast hle
      exact abs_le.mp hleZ
    · funext i
      rw [intCastLin_apply, hz i]
  -- Injection `a ↦ (a - a0)|_{i≠j}` from `A` into `Λ_j ∩ K`.
  have hmaps : Set.MapsTo (fun a : Fin k → ℤ =>
        fun i : {t // t ≠ j} => ((a i.1 - a0 i.1 : ℤ) : ℝ))
      A (((boxLattice d j : Submodule ℤ ({i // i ≠ j} → ℝ)) :
        Set ({i // i ≠ j} → ℝ)) ∩ K) := by
    intro a ha
    obtain ⟨habound, hasum⟩ := ha
    constructor
    · show (fun i : {t // t ≠ j} => ((a i.1 - a0 i.1 : ℤ) : ℝ)) ∈ boxLattice d j
      rw [mem_boxLattice]
      constructor
      · intro i
        exact ⟨a i.1 - a0 i.1, rfl⟩
      · refine ⟨-(a j - a0 j), ?_⟩
        have hfull : ∑ i : Fin k, ((a i - a0 i : ℤ) : ℝ) * (d i : ℝ) = 0 := by
          have hterm : ∀ i : Fin k, ((a i - a0 i : ℤ) : ℝ) * (d i : ℝ)
              = (L : ℝ) * ((a i : ℝ) / (qvec i : ℝ)
                  - (a0 i : ℝ) / (qvec i : ℝ)) := by
            intro i
            have hqi : (qvec i : ℝ) ≠ 0 := hqr i
            field_simp
            push_cast
            linear_combination ((a i : ℝ) - (a0 i : ℝ)) * hqdR i
          rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum,
            Finset.sum_sub_distrib, hasum, ha0sum, sub_self, mul_zero]
        have herase : ∑ i ∈ Finset.univ.erase j,
            ((a i - a0 i : ℤ) : ℝ) * (d i : ℝ)
            = -(((a j - a0 j : ℤ) : ℝ) * (d j : ℝ)) := by
          have h := Finset.sum_erase_add Finset.univ
            (fun i => ((a i - a0 i : ℤ) : ℝ) * (d i : ℝ)) (Finset.mem_univ j)
          rw [hfull] at h
          linarith
        rw [sum_subtype_ne (fun i => ((a i - a0 i : ℤ) : ℝ) * (d i : ℝ)),
          herase]
        push_cast
        ring
    · rw [hKmem]
      intro i
      calc |((a i.1 - a0 i.1 : ℤ) : ℝ)|
          = |(a i.1 : ℝ) - (a0 i.1 : ℝ)| := by rw [Int.cast_sub]
        _ ≤ |(a i.1 : ℝ)| + |(a0 i.1 : ℝ)| := abs_sub _ _
        _ ≤ nvec i.1 + nvec i.1 := add_le_add (habound i.1) (ha0bound i.1)
        _ = 2 * nvec i.1 := by ring
  have hinj : Set.InjOn (fun a : Fin k → ℤ =>
        fun i : {t // t ≠ j} => ((a i.1 - a0 i.1 : ℤ) : ℝ)) A := by
    intro a ha b hb hab
    obtain ⟨-, hasum⟩ := ha
    obtain ⟨-, hbsum⟩ := hb
    have hne : ∀ i : Fin k, i ≠ j → a i = b i := by
      intro i hi
      have h := congrFun hab ⟨i, hi⟩
      dsimp only at h
      have hZ : a i - a0 i = b i - a0 i := by exact_mod_cast h
      omega
    funext i
    by_cases hi : i = j
    · subst hi
      have hsum_eq : ∑ t : Fin k, (a t : ℝ) / (qvec t : ℝ)
          = ∑ t : Fin k, (b t : ℝ) / (qvec t : ℝ) := by rw [hasum, hbsum]
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i)
          (fun t => (a t : ℝ) / (qvec t : ℝ)),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i)
          (fun t => (b t : ℝ) / (qvec t : ℝ))] at hsum_eq
      have herase_eq : (∑ t ∈ Finset.univ \ {i}, (a t : ℝ) / (qvec t : ℝ))
          = ∑ t ∈ Finset.univ \ {i}, (b t : ℝ) / (qvec t : ℝ) :=
        Finset.sum_congr rfl fun t ht => by
          have htj : t ≠ i := by
            simpa using ht
          rw [hne t htj]
      rw [herase_eq] at hsum_eq
      have hdiv := add_right_cancel hsum_eq
      have hmul : (a i : ℝ) * (qvec i : ℝ) = (b i : ℝ) * (qvec i : ℝ) :=
        (div_eq_div_iff (hqr i) (hqr i)).mp hdiv
      have hreal : (a i : ℝ) = (b i : ℝ) :=
        mul_right_cancel₀ (hqr i) hmul
      exact_mod_cast hreal
    · exact hne i hi
  have hcount : A.ncard ≤ (((boxLattice d j : Submodule ℤ ({i // i ≠ j} → ℝ)) :
        Set ({i // i ≠ j} → ℝ)) ∩ K).ncard :=
    Set.ncard_le_ncard_of_injOn _ hmaps hinj hfin_target
  -- Assemble.
  calc (A.ncard : ℝ)
      ≤ ((((boxLattice d j : Submodule ℤ ({i // i ≠ j} → ℝ)) :
        Set ({i // i ≠ j} → ℝ)) ∩ K).ncard : ℝ) := by
        exact_mod_cast hcount
    _ ≤ ((Module.finrank ℝ ({i // i ≠ j} → ℝ) : ℝ) + 1) ^
          (Module.finrank ℝ ({i // i ≠ j} → ℝ)) *
          (MeasureTheory.volume K).toReal /
          ZLattice.covolume (boxLattice d j) MeasureTheory.volume := hlem
    _ = (4 * (k : ℝ)) ^ (k - 1) * (∏ i : Fin k, nvec i) *
          ((qvec j : ℝ) / (nvec j * (L : ℝ))) := by
        rw [hfinrank, hvol, hcov]
        have hkR : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]
          simp
        rw [hkR]
        have hprod : ∏ i : Fin k, nvec i
            = nvec j * ∏ i ∈ Finset.univ.erase j, nvec i :=
          (Finset.mul_prod_erase Finset.univ nvec (Finset.mem_univ j)).symm
        have hdjeq : (d j : ℝ) = (L : ℝ) / (qvec j : ℝ) :=
          (eq_div_iff (hqr j)).mpr (hdqR j)
        rw [hprod, hdjeq, mul_pow]
        have hnj0 : nvec j ≠ 0 := (hn j).ne'
        have hLj0 : (L : ℝ) ≠ 0 := hLr.ne'
        have hqj0 : (qvec j : ℝ) ≠ 0 := hqr j
        field_simp

/-!
Proof of `thm_fractions` (Theorem 1.4 of the paper, \label{thm:fractions}).
The private helpers come first, then `thm_fractions`, then `thm_fractions_set_finite`.

Outline, as in the paper: map a counted pair `(a, q)` to
`X i = q i * ∏ j ≠ i, a j ∈ U` with `|X i| ≤ B`; count the possible `X`
by the Heath–Brown bound; bound the fibre by divisor counts
`τ(|X_j|) ≪_δ B^δ`; absorb `(log 2B)^7` into `B^(ε/2)`.
-/


/-! ## Private helpers for `thm_fractions` -/


/-- A fixed index different from `i`, used to bound `a i` by a divisor count. -/
private def nxt (i : Fin 4) : Fin 4 :=
  ⟨(i.val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩

private lemma nxt_ne (i : Fin 4) : nxt i ≠ i := by
  fin_cases i <;> decide

/-- The substitution `X i = q i * ∏ j ≠ i, a j`. -/
private def Xmap (p : (Fin 4 → ℤ) × (Fin 4 → ℕ)) (i : Fin 4) : ℤ :=
  (p.2 i : ℤ) * ∏ j ∈ Finset.univ.erase i, p.1 j

/-- The surface equation as a multiple of `∑ a i / q i`, in coordinates. -/
private lemma surface_identity (a0 a1 a2 a3 q0 q1 q2 q3 : ℚ)
    (hq0 : q0 ≠ 0) (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hq3 : q3 ≠ 0) :
    (q1 * (a0 * a2 * a3)) * (q2 * (a0 * a1 * a3)) * (q3 * (a0 * a1 * a2))
      + (q0 * (a1 * a2 * a3)) * (q2 * (a0 * a1 * a3)) * (q3 * (a0 * a1 * a2))
      + (q0 * (a1 * a2 * a3)) * (q1 * (a0 * a2 * a3)) * (q3 * (a0 * a1 * a2))
      + (q0 * (a1 * a2 * a3)) * (q1 * (a0 * a2 * a3)) * (q2 * (a0 * a1 * a3))
      = (q0 * q1 * q2 * q3) * (a0 * a1 * a2 * a3) ^ 2
        * (a0 / q0 + a1 / q1 + a2 / q2 + a3 / q3) := by
  field_simp

/-- `Xmap p` lies in `U` (and every coordinate is nonzero) for a counted pair. -/
private lemma Xmap_mem_cayleyU {p : (Fin 4 → ℤ) × (Fin 4 → ℕ)}
    (ha : ∀ i, p.1 i ≠ 0) (hq : ∀ i, 1 ≤ p.2 i)
    (hsum : ∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0)
    (hpair : ∀ i j : Fin 4, i ≠ j →
      (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0) :
    cayleyU (Xmap p) ∧ ∀ i, Xmap p i ≠ 0 := by
  have hXne : ∀ i, Xmap p i ≠ 0 := by
    intro i
    unfold Xmap
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ha j)
    exact Int.natCast_ne_zero.mpr (by have := hq i; omega)
  have hX0 : Xmap p 0 = (p.2 0 : ℤ) * (p.1 1 * p.1 2 * p.1 3) := by
    have h : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    unfold Xmap
    rw [h]
    simp only [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton]
    ring
  have hX1 : Xmap p 1 = (p.2 1 : ℤ) * (p.1 0 * p.1 2 * p.1 3) := by
    have h : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
    unfold Xmap
    rw [h]
    simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton]
    ring
  have hX2 : Xmap p 2 = (p.2 2 : ℤ) * (p.1 0 * p.1 1 * p.1 3) := by
    have h : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
    unfold Xmap
    rw [h]
    simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton]
    ring
  have hX3 : Xmap p 3 = (p.2 3 : ℤ) * (p.1 0 * p.1 1 * p.1 2) := by
    have h : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
    unfold Xmap
    rw [h]
    simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
      Finset.prod_singleton]
    ring
  have hqQ : ∀ i, ((p.2 i : ℕ) : ℚ) ≠ 0 := by
    intro i
    exact Nat.cast_ne_zero.mpr (by have := hq i; omega)
  have hsurf : cayleySurface (Xmap p) := by
    unfold cayleySurface
    apply (Int.cast_eq_zero (α := ℚ)).mp
    rw [hX0, hX1, hX2, hX3]
    push_cast
    have hsum4 : (p.1 0 : ℚ) / (p.2 0 : ℚ) + (p.1 1 : ℚ) / (p.2 1 : ℚ)
        + (p.1 2 : ℚ) / (p.2 2 : ℚ) + (p.1 3 : ℚ) / (p.2 3 : ℚ) = 0 := by
      have h := hsum
      rwa [Fin.sum_univ_four] at h
    rw [surface_identity _ _ _ _ _ _ _ _ (hqQ 0) (hqQ 1) (hqQ 2) (hqQ 3),
      hsum4, mul_zero]
  refine ⟨⟨hsurf, ?_, ?_⟩, hXne⟩
  · intro i j _ hij
    exact hXne i hij.1
  · intro i j hij hsumij
    apply hpair i j hij
    have hprod : Xmap p i + Xmap p j
        = (∏ k ∈ (Finset.univ.erase i).erase j, p.1 k)
          * ((p.2 i : ℤ) * p.1 j + (p.2 j : ℤ) * p.1 i) := by
      unfold Xmap
      have hi : ∏ k ∈ Finset.univ.erase i, p.1 k
          = p.1 j * ∏ k ∈ (Finset.univ.erase i).erase j, p.1 k :=
        (Finset.mul_prod_erase _ _
          (Finset.mem_erase.mpr ⟨fun h => hij h.symm, Finset.mem_univ j⟩)).symm
      have hj : ∏ k ∈ Finset.univ.erase j, p.1 k
          = p.1 i * ∏ k ∈ (Finset.univ.erase i).erase j, p.1 k := by
        have h := (Finset.mul_prod_erase (Finset.univ.erase j) p.1
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)).symm
        rwa [Finset.erase_right_comm] at h
      rw [hi, hj]
      ring
    have hfactor_ne : (∏ k ∈ (Finset.univ.erase i).erase j, p.1 k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => ha k
    have hcross : (p.2 i : ℤ) * p.1 j + (p.2 j : ℤ) * p.1 i = 0 := by
      have h : (∏ k ∈ (Finset.univ.erase i).erase j, p.1 k)
          * ((p.2 i : ℤ) * p.1 j + (p.2 j : ℤ) * p.1 i) = 0 := by
        rw [← hprod]
        exact hsumij
      exact (mul_eq_zero.mp h).resolve_left hfactor_ne
    have hcast : ((p.2 i : ℤ) * p.1 j + (p.2 j : ℤ) * p.1 i : ℚ) = 0 := by
      exact_mod_cast hcross
    push_cast at hcast
    field_simp [hqQ i, hqQ j]
    linear_combination hcast

/-- Elementary exponential domination: `e + 1 ≤ C * (2^δ)^e`. -/
private lemma exists_const_succ_le_pow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ e : ℕ, (e : ℝ) + 1 ≤ C * ((2 : ℝ) ^ δ) ^ e := by
  set r : ℝ := (2 : ℝ) ^ δ with hrdef
  have hr : 1 < r := by
    have h : (1 : ℝ) ^ δ < (2 : ℝ) ^ δ :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) hδ
    simpa [hrdef] using h
  refine ⟨max 1 (1 / (r - 1)), le_max_left _ _, fun e => ?_⟩
  set C : ℝ := max 1 (1 / (r - 1)) with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC2 : 1 / (r - 1) ≤ C := le_max_right _ _
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hCmul : 1 ≤ C * (r - 1) := by
    have h := mul_le_mul_of_nonneg_right hC2 hr1.le
    rwa [one_div, inv_mul_cancel₀ hr1.ne'] at h
  have hbern : 1 + (e : ℝ) * (r - 1) ≤ r ^ e := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) e
    have h1r : (1 : ℝ) + (r - 1) = r := by ring
    rwa [h1r] at h
  calc (e : ℝ) + 1 = 1 + (e : ℝ) * 1 := by ring
    _ ≤ C + (e : ℝ) * (C * (r - 1)) :=
        add_le_add hC1 (mul_le_mul_of_nonneg_left hCmul (Nat.cast_nonneg e))
    _ = C * (1 + (e : ℝ) * (r - 1)) := by ring
    _ ≤ C * r ^ e := mul_le_mul_of_nonneg_left hbern (by linarith)

/-- Divisor bound `τ(n) ≤ C_δ * n^δ` for `n ≥ 1`, via prime factorisation:
for large primes `p^δ ≥ 2` absorbs `e + 1 ≤ 2^e`; the finitely many small
primes contribute a constant factor. -/
private lemma divisor_card_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨C0, hC0, hC0bound⟩ := exists_const_succ_le_pow hδ
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ (1 / δ))
  refine ⟨C0 ^ N, one_le_pow₀ hC0, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ)
      = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    simp [Nat.card_divisors hn0]
  have hnpow : (n : ℝ) ^ δ
      = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    have hn_eq : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hpt : ∀ (p e : ℕ), (((p : ℝ) ^ e)) ^ δ = ((p : ℝ) ^ δ) ^ e := by
      intro p e
      rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_comm ((e : ℝ)) δ, Real.rpow_mul (Nat.cast_nonneg p),
        Real.rpow_natCast]
    calc (n : ℝ) ^ δ = ((∏ p ∈ n.primeFactors, p ^ (n.factorization p) : ℕ) : ℝ) ^ δ := by
          rw [hn_eq]
      _ = (∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p))) ^ δ := by
          simp
      _ = ∏ p ∈ n.primeFactors, (((p : ℝ) ^ (n.factorization p))) ^ δ :=
          (Real.finsetProd_rpow _ _ (fun p _ => by positivity) δ).symm
      _ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) :=
          Finset.prod_congr rfl fun p _ => hpt p _
  have hfactor : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1)
        ≤ (if p < N then C0 else 1) * ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : 2 ≤ p := hprime.two_le
    set e : ℕ := n.factorization p with hedef
    by_cases hpN : p < N
    · simp only [hpN, ↓reduceIte]
      calc (e : ℝ) + 1 ≤ C0 * ((2 : ℝ) ^ δ) ^ e := hC0bound e
        _ ≤ C0 * ((p : ℝ) ^ δ) ^ e := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            refine pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) δ) ?_ e
            exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hδ.le
    · simp only [hpN, ↓reduceIte, one_mul]
      have hpδ : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have hple : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
          have hNp : (N : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast Nat.le_of_not_lt hpN
          linarith
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hδ.ne',
                Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ :=
              Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hple hδ.le
      calc (e : ℝ) + 1 ≤ ((2 : ℕ) ^ e : ℝ) := by
            have h : e + 1 ≤ 2 ^ e := Nat.succ_le_of_lt Nat.lt_two_pow_self
            exact_mod_cast h
        _ = (2 : ℝ) ^ e := by push_cast; ring
        _ ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (by norm_num) hpδ e
  calc (n.divisors.card : ℝ)
      = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hcard
    _ ≤ ∏ p ∈ n.primeFactors,
          (if p < N then C0 else 1) * ((p : ℝ) ^ δ) ^ (n.factorization p) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, (if p < N then C0 else 1))
          * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) :=
        Finset.prod_mul_distrib
    _ ≤ C0 ^ N * (n : ℝ) ^ δ := by
        rw [← hnpow]
        refine mul_le_mul_of_nonneg_right ?_
          (Real.rpow_nonneg (Nat.cast_nonneg n) δ)
        have hprod : (∏ p ∈ n.primeFactors, (if p < N then C0 else 1))
            = C0 ^ ((n.primeFactors.filter (· < N)).card) := by
          rw [← Finset.prod_const, Finset.prod_filter]
        rw [hprod]
        refine pow_le_pow_right₀ hC0 ?_
        calc (n.primeFactors.filter (· < N)).card
            ≤ (Finset.range N).card := by
              refine Finset.card_le_card ?_
              intro p hp
              simp only [Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2
          _ = N := Finset.card_range N

/-- Signed divisors are at most twice the unsigned ones (sign + `natAbs`). -/
private lemma int_divisors_card_le (z : ℤ) :
    (Int.divisors z).card ≤ 2 * z.natAbs.divisors.card := by
  have h := Finset.card_le_card_of_injOn
    (fun d : ℤ => (d.natAbs, decide (0 ≤ d)))
    (s := Int.divisors z)
    (t := z.natAbs.divisors ×ˢ (Finset.univ : Finset Bool)) ?_ ?_
  · calc (Int.divisors z).card
        ≤ (z.natAbs.divisors ×ˢ (Finset.univ : Finset Bool)).card := h
      _ = z.natAbs.divisors.card * 2 := by
          rw [Finset.card_product, Finset.card_univ]
          simp
      _ = 2 * z.natAbs.divisors.card := by ring
  · intro d hd
    obtain ⟨hdvd, hz⟩ := Int.mem_divisors.mp hd
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    refine Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hdvd, ?_⟩
    omega
  · intro a _ b _ hab
    dsimp only at hab
    obtain ⟨habs, hsign⟩ := Prod.ext_iff.mp hab
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · omega
    · simp [ha, hb] at hsign
    · simp [ha, hb] at hsign
    · omega

/-- `(log 2B)^7 ≪_ε B^(ε/2)` for `B ≥ 1`, from `log t ≤ t^δ / δ`. -/
private lemma log_pow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      (Real.log (2 * B)) ^ 7 ≤ C * B ^ (ε / 2) := by
  set δ : ℝ := ε / 14 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  refine ⟨(1 / δ) ^ 7 * (2 : ℝ) ^ (ε / 2), by positivity, fun B hB => ?_⟩
  have hB0 : 0 < B := by linarith
  have hlog_nonneg : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (2 * B) ≤ (2 * B) ^ δ / δ := by
    have h1 : δ * Real.log (2 * B) ≤ (2 * B) ^ δ := by
      have h := Real.log_le_sub_one_of_pos
        (x := (2 * B) ^ δ) (Real.rpow_pos_of_pos (by linarith) δ)
      rw [Real.log_rpow (by linarith)] at h
      have hpos : 0 < (2 * B) ^ δ := Real.rpow_pos_of_pos (by linarith) δ
      linarith
    rw [le_div_iff₀ hδ]
    linarith
  calc (Real.log (2 * B)) ^ 7 ≤ ((2 * B) ^ δ / δ) ^ 7 :=
        pow_le_pow_left₀ hlog_nonneg hlog_le 7
    _ = ((1 / δ) ^ 7 * (2 : ℝ) ^ (ε / 2)) * B ^ (ε / 2) := by
        rw [div_pow]
        have hpow : ((2 * B) ^ δ) ^ 7 = (2 : ℝ) ^ (ε / 2) * B ^ (ε / 2) := by
          have h : ((2 * B) ^ δ) ^ 7 = (2 * B) ^ (ε / 2) := by
            rw [← Real.rpow_natCast ((2 * B) ^ δ) 7,
              ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * B)]
            congr 1
            rw [hδdef]
            ring
          rw [h, Real.mul_rpow (by norm_num) hB0.le]
        rw [hpow]
        field_simp [hδ.ne']

/-! ## `thm_fractions` -/

-- \label{thm:fractions}
theorem thm_fractions (hHB : HeathBrownBound) :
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
          C * B ^ (1 + ε) := by
  obtain ⟨CHB, hCHB, hHBbound⟩ := hHB
  intro ε hε
  obtain ⟨Cτ, hCτ, hτ⟩ := divisor_card_le (δ := ε / 8) (by linarith)
  obtain ⟨Clog, hClog, hlog⟩ := log_pow_le hε
  have hCτpos : 0 < Cτ := by linarith
  refine ⟨CHB * Clog * (2 * Cτ) ^ 4, by positivity, fun nvec Qvec hn hQ => ?_⟩
  show ({p : (Fin 4 → ℤ) × (Fin 4 → ℕ) |
        (∀ i, 0 < |(p.1 i : ℝ)| ∧ |(p.1 i : ℝ)| ≤ nvec i) ∧
        (∀ i, 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i) ∧
        (∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
        (∀ i j : Fin 4, i ≠ j →
          (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0)}.ncard : ℝ)
      ≤ (CHB * Clog * (2 * Cτ) ^ 4)
        * (Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin 4 => Qvec i * ∏ j ∈ Finset.univ.erase i, nvec j)) ^ (1 + ε)
  set B : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin 4 => Qvec i * ∏ j ∈ Finset.univ.erase i, nvec j) with hBdef
  have hBge : ∀ i, Qvec i * ∏ j ∈ Finset.univ.erase i, nvec j ≤ B := by
    intro i
    rw [hBdef]
    exact Finset.le_sup' (fun i : Fin 4 => Qvec i * ∏ j ∈ Finset.univ.erase i, nvec j)
      (Finset.mem_univ i)
  have hB1 : 1 ≤ B := by
    have hprod : 1 ≤ ∏ j ∈ Finset.univ.erase (0 : Fin 4), nvec j := by
      have h := Finset.prod_le_prod₀ (s := Finset.univ.erase (0 : Fin 4))
        (f := fun _ => (1 : ℝ)) (g := nvec)
        (fun j _ => zero_le_one) (fun j _ => hn j)
      simpa using h
    have h0 : (1 : ℝ) ≤ Qvec 0 * ∏ j ∈ Finset.univ.erase (0 : Fin 4), nvec j := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Qvec 0 * ∏ j ∈ Finset.univ.erase (0 : Fin 4), nvec j :=
            mul_le_mul (hQ 0) hprod (by norm_num) (by linarith [hQ 0])
    exact le_trans h0 (hBge 0)
  have hB0 : 0 < B := by linarith
  classical
  -- The counted set as a finset `T`.
  set Aset : Fin 4 → Finset ℤ := fun i =>
    Finset.Icc (-(Nat.floor (nvec i) : ℤ)) (Nat.floor (nvec i) : ℤ) with hAsetdef
  set Qset : Fin 4 → Finset ℕ := fun i =>
    Finset.Icc 1 (Nat.floor (Qvec i)) with hQsetdef
  set T : Finset ((Fin 4 → ℤ) × (Fin 4 → ℕ)) :=
    ((Fintype.piFinset Aset) ×ˢ (Fintype.piFinset Qset)).filter (fun p =>
      (∀ i, 0 < |(p.1 i : ℝ)| ∧ |(p.1 i : ℝ)| ≤ nvec i) ∧
      (∀ i, 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i) ∧
      (∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
      (∀ i j : Fin 4, i ≠ j →
        (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0)) with hTdef
  have hST : ({p : (Fin 4 → ℤ) × (Fin 4 → ℕ) |
        (∀ i, 0 < |(p.1 i : ℝ)| ∧ |(p.1 i : ℝ)| ≤ nvec i) ∧
        (∀ i, 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i) ∧
        (∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
        (∀ i j : Fin 4, i ≠ j →
          (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0)}.ncard : ℝ)
      = (T.card : ℝ) := by
    have hset : {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) |
          (∀ i, 0 < |(p.1 i : ℝ)| ∧ |(p.1 i : ℝ)| ≤ nvec i) ∧
          (∀ i, 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i) ∧
          (∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
          (∀ i j : Fin 4, i ≠ j →
            (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0)}
        = ↑T := by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_coe]
      constructor
      · intro hp
        rw [hTdef]
        refine Finset.mem_filter.mpr ⟨?_, hp⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          rw [hAsetdef]
          simp only [Finset.mem_Icc]
          have hnat : (p.1 i).natAbs ≤ Nat.floor (nvec i) := by
            refine Nat.le_floor ?_
            rw [Nat.cast_natAbs, Int.cast_abs]
            exact (hp.1 i).2
          constructor <;> omega
        · rw [Fintype.mem_piFinset]
          intro i
          rw [hQsetdef]
          simp only [Finset.mem_Icc]
          exact ⟨(hp.2.1 i).1, Nat.le_floor (hp.2.1 i).2⟩
      · intro hp
        rw [hTdef] at hp
        exact (Finset.mem_filter.mp hp).2
    rw [hset, Set.ncard_coe_finset]
  -- Possible `X` values: in `U`, in the box, all coordinates nonzero.
  set Xfin : Finset (Fin 4 → ℤ) :=
    ((Fintype.piFinset (fun _ : Fin 4 =>
      Finset.Icc (-(Int.floor B)) (Int.floor B))).filter cayleyU).filter
        (fun x => ∀ i, x i ≠ 0) with hXfindef
  have hXfin_card : (Xfin.card : ℝ) ≤ (cayleyCountAll B : ℝ) := by
    have h : Xfin.card ≤ cayleyCountAll B := by
      rw [hXfindef]
      unfold cayleyCountAll
      exact Finset.card_filter_le _ _
    exact_mod_cast h
  -- Fibre over `X`: each `a i` is a signed divisor of `X (nxt i)`.
  set Dfin : (Fin 4 → ℤ) → Finset (Fin 4 → ℤ) := fun x =>
    Fintype.piFinset (fun i => Int.divisors (x (nxt i))) with hDfindef
  set Ufin : Finset (Sigma fun _ : Fin 4 → ℤ => Fin 4 → ℤ) :=
    Xfin.sigma Dfin with hUfindef
  have hcard_le : T.card ≤ Ufin.card := by
    refine Finset.card_le_card_of_injOn (fun p => ⟨Xmap p, p.1⟩) ?_ ?_
    · intro p hp
      rw [hTdef] at hp
      obtain ⟨_, ha_bound, hq_bound, hsum, hpair⟩ := Finset.mem_filter.mp hp
      have ha_ne : ∀ i, p.1 i ≠ 0 := by
        intro i hi
        have h := (ha_bound i).1
        rw [hi] at h
        simp at h
      have hq1 : ∀ i, 1 ≤ p.2 i := fun i => (hq_bound i).1
      obtain ⟨hU, hXne⟩ := Xmap_mem_cayleyU ha_ne hq1 hsum hpair
      have hXbound : ∀ i, |(Xmap p i : ℝ)| ≤ B := by
        intro i
        have h1 : |(Xmap p i : ℝ)|
            ≤ Qvec i * ∏ j ∈ Finset.univ.erase i, nvec j := by
          unfold Xmap
          push_cast
          rw [abs_mul, Finset.abs_prod, abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul (hq_bound i).2 ?_
            (Finset.prod_nonneg fun j _ => abs_nonneg _) (by linarith [hQ i])
          exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _)
            (fun j _ => (ha_bound j).2)
        exact le_trans h1 (hBge i)
      rw [hUfindef]
      simp only [Finset.mem_coe, Finset.mem_sigma]
      constructor
      · rw [hXfindef]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hU⟩, hXne⟩
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hXi := hXbound i
        constructor
        · have h : -Xmap p i ≤ Int.floor B := by
            refine Int.le_floor.mpr ?_
            push_cast
            have := (abs_le.mp hXi).1
            linarith
          omega
        · refine Int.le_floor.mpr ?_
          exact le_trans (le_abs_self _) hXi
      · rw [hDfindef]
        simp only [Fintype.mem_piFinset]
        intro i
        refine Int.mem_divisors.mpr ⟨?_, hXne (nxt i)⟩
        unfold Xmap
        refine Dvd.dvd.mul_left ?_ _
        exact Finset.dvd_prod_of_mem p.1
          (Finset.mem_erase.mpr ⟨fun h => nxt_ne i h.symm, Finset.mem_univ i⟩)
    · intro p hp p' hp' heq
      rw [hTdef] at hp
      obtain ⟨_, ha_bound, hq_bound, -, -⟩ := Finset.mem_filter.mp hp
      have ha_ne : ∀ i, p.1 i ≠ 0 := by
        intro i hi
        have h := (ha_bound i).1
        rw [hi] at h
        simp at h
      obtain ⟨hX, ha_heq⟩ := Sigma.mk.inj_iff.mp heq
      have ha : p.1 = p'.1 := eq_of_heq ha_heq
      refine Prod.ext ha (funext fun i => ?_)
      have hXi : Xmap p i = Xmap p' i := congrFun hX i
      unfold Xmap at hXi
      rw [ha] at hXi
      have hP : (∏ j ∈ Finset.univ.erase i, p'.1 j) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
        rw [← ha]
        exact ha_ne j
      have hcast : (p.2 i : ℤ) = (p'.2 i : ℤ) :=
        mul_right_cancel₀ hP hXi
      exact Int.natCast_inj.mp hcast
  -- Fibre bound.
  have hfiber : ∀ x ∈ Xfin, ((Dfin x).card : ℝ) ≤ (2 * Cτ * B ^ (ε / 8)) ^ 4 := by
    intro x hx
    rw [hXfindef] at hx
    obtain ⟨hxbox, hxne⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxmem, -⟩ := Finset.mem_filter.mp hxbox
    rw [Fintype.mem_piFinset] at hxmem
    have hxbound : ∀ i, |(x i : ℝ)| ≤ B := by
      intro i
      have hi := hxmem i
      rw [Finset.mem_Icc] at hi
      rw [abs_le]
      constructor
      · have h1 : ((-(Int.floor B) : ℤ) : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hi.1
        have h2 : (Int.floor B : ℝ) ≤ B := Int.floor_le B
        push_cast at h1
        linarith
      · have h1 : (x i : ℝ) ≤ ((Int.floor B : ℤ) : ℝ) := by exact_mod_cast hi.2
        have h2 : (Int.floor B : ℝ) ≤ B := Int.floor_le B
        linarith
    have hfactor : ∀ i, ((Int.divisors (x (nxt i))).card : ℝ)
        ≤ 2 * Cτ * B ^ (ε / 8) := by
      intro i
      set z : ℤ := x (nxt i) with hzdef
      have hz : z ≠ 0 := hxne (nxt i)
      have hnat : 1 ≤ z.natAbs := Int.natAbs_pos.mpr hz
      calc ((Int.divisors z).card : ℝ)
          ≤ 2 * (z.natAbs.divisors.card : ℝ) := by
            exact_mod_cast int_divisors_card_le z
        _ ≤ 2 * (Cτ * B ^ (ε / 8)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine le_trans (hτ z.natAbs hnat) ?_
            refine mul_le_mul_of_nonneg_left ?_ hCτpos.le
            refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
            rw [Nat.cast_natAbs, Int.cast_abs]
            exact hxbound (nxt i)
        _ = 2 * Cτ * B ^ (ε / 8) := by ring
    calc ((Dfin x).card : ℝ)
        = ∏ i : Fin 4, ((Int.divisors (x (nxt i))).card : ℝ) := by
          simp [hDfindef, Fintype.card_piFinset]
      _ ≤ ∏ _i : Fin 4, (2 * Cτ * B ^ (ε / 8)) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hfactor i)
      _ = (2 * Cτ * B ^ (ε / 8)) ^ 4 := by
          rw [Finset.prod_const, Finset.card_univ]
          simp
  have hfiber_nonneg : 0 ≤ (2 * Cτ * B ^ (ε / 8)) ^ 4 :=
    pow_nonneg (by positivity) 4
  have hTreal : (T.card : ℝ) ≤ (Xfin.card : ℝ) * (2 * Cτ * B ^ (ε / 8)) ^ 4 := by
    calc (T.card : ℝ) ≤ (Ufin.card : ℝ) := by exact_mod_cast hcard_le
      _ = ∑ x ∈ Xfin, ((Dfin x).card : ℝ) := by
          rw [hUfindef, Finset.card_sigma]
          exact Nat.cast_sum _ _
      _ ≤ ∑ _x ∈ Xfin, (2 * Cτ * B ^ (ε / 8)) ^ 4 :=
          Finset.sum_le_sum hfiber
      _ = (Xfin.card : ℝ) * (2 * Cτ * B ^ (ε / 8)) ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Assemble.
  have hpow1 : (B ^ (ε / 8)) ^ 4 = B ^ (ε / 2) := by
    rw [← Real.rpow_natCast (B ^ (ε / 8)) 4, ← Real.rpow_mul hB0.le]
    congr 1
    ring
  have hpow2 : B * B ^ (ε / 2) * B ^ (ε / 2) = B ^ (1 + ε) := by
    calc B * B ^ (ε / 2) * B ^ (ε / 2)
        = B ^ (1 : ℝ) * B ^ (ε / 2) * B ^ (ε / 2) := by rw [Real.rpow_one]
      _ = B ^ (1 + ε) := by
          rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]
          congr 1
          ring
  calc ({p : (Fin 4 → ℤ) × (Fin 4 → ℕ) |
        (∀ i, 0 < |(p.1 i : ℝ)| ∧ |(p.1 i : ℝ)| ≤ nvec i) ∧
        (∀ i, 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i) ∧
        (∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
        (∀ i j : Fin 4, i ≠ j →
          (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0)}.ncard : ℝ)
      = (T.card : ℝ) := hST
    _ ≤ (Xfin.card : ℝ) * (2 * Cτ * B ^ (ε / 8)) ^ 4 := hTreal
    _ ≤ (CHB * B * (Real.log (2 * B)) ^ 7) * (2 * Cτ * B ^ (ε / 8)) ^ 4 :=
        mul_le_mul_of_nonneg_right
          (le_trans hXfin_card (hHBbound B hB1)) hfiber_nonneg
    _ ≤ (CHB * B * (Clog * B ^ (ε / 2))) * (2 * Cτ * B ^ (ε / 8)) ^ 4 := by
        refine mul_le_mul_of_nonneg_right ?_ hfiber_nonneg
        refine mul_le_mul_of_nonneg_left (hlog B hB1) ?_
        positivity
    _ = (CHB * Clog * (2 * Cτ) ^ 4) * B ^ (1 + ε) := by
        rw [mul_pow, hpow1]
        linear_combination (CHB * Clog * (2 * Cτ) ^ 4) * hpow2


/-- The set counted in `thm_fractions` is finite, for all real `nvec` and `Qvec`.
So `Set.ncard` there is its number of elements, and not the value `0` that Lean
gives to the cardinality of an infinite set. -/
theorem thm_fractions_set_finite (nvec Qvec : Fin 4 → ℝ) :
    {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) |
        (∀ i, 0 < |(p.1 i : ℝ)| ∧ |(p.1 i : ℝ)| ≤ nvec i) ∧
        (∀ i, 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i) ∧
        (∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
        (∀ i j : Fin 4, i ≠ j →
          (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0)}.Finite := by
  refine Set.Finite.subset
    ((Set.Finite.pi (fun i : Fin 4 => Set.finite_Icc (-⌊nvec i⌋) ⌊nvec i⌋)).prod
      (Set.Finite.pi (fun i : Fin 4 => Set.finite_Icc 0 ⌊Qvec i⌋₊))) ?_
  rintro ⟨a, q⟩ ⟨ha, hq, -, -⟩
  refine ⟨fun i _ => ?_, fun i _ => ?_⟩
  · show -⌊nvec i⌋ ≤ a i ∧ a i ≤ ⌊nvec i⌋
    obtain ⟨hlo, hhi⟩ := abs_le.mp (ha i).2
    have h1 : ((-a i : ℤ) : ℝ) ≤ nvec i := by push_cast; linarith
    have h2 : -a i ≤ ⌊nvec i⌋ := Int.le_floor.mpr h1
    exact ⟨by omega, Int.le_floor.mpr hhi⟩
  · show 0 ≤ q i ∧ q i ≤ ⌊Qvec i⌋₊
    exact ⟨Nat.zero_le _, Nat.le_floor (hq i).2⟩

end FourthMomentZ
