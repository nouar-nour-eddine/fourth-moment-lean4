# Correspondence between the paper and its Lean formalization

**Paper.** *The fourth moment of reduced residues in short intervals*, [doi:10.5281/zenodo.25109588](https://doi.org/10.5281/zenodo.25109588). The numbers of results and equations below are those of this version; the version submitted for publication has the same numbering.

**Formalization.** https://github.com/nouar-nour-eddine/fourth-moment-lean4 at commit `07eac1d915223009b133d89655018adc5c595270`. The Lean files of this commit are later than version 0.1.0, which is archived at [doi:10.5281/zenodo.25427026](https://doi.org/10.5281/zenodo.25427026); the version number in `lakefile.toml` is 0.1.1. Lean toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib at the tag `v4.37.0-rc1`. All declarations are in the namespace `FourthMomentZ`. Every link below points to a line of this commit.

## 1. What the formalization establishes, and what it does not

Each theorem listed in this document is proved in Lean 4 with Mathlib from the hypotheses written in its statement. The proofs are checked by Lean when the project is built.

The main results are proved under one hypothesis, `HeathBrownBound`. It is the bound (5.1) of the paper, which the paper derives from a theorem of Heath-Brown. The second formula of Corollary 1.3 uses in addition `MS04R2Asymptotic`, the formula for R₂(h) in (1.6), due to Montgomery and Soundararajan. Both are hypotheses written in the statements, not axioms (Section 5). Propositions 10.1 and 10.2 and Remark 10.3 use neither. Theorems 1.1 and 1.4 and Corollaries 1.2 and 1.3 are also proved under `HeathBrownPrimitiveBound`, the bound of Heath-Brown in the form in which the paper quotes it (Section 5).

The formalization does not establish:

- that the Lean statements say what the paper says. This is a matter of reading; Sections 3 to 5 put the two texts side by side to make that reading short;
- the two cited theorems;
- the proofs as they are written in the paper. The formal proof follows the same route (Section 7 lists the intermediate statements), but what Lean checks is the formal proof;
- the parts of the paper listed in Section 8;
- anything about the novelty of the results.

## 2. How to read this document

To be convinced that the main results hold as they are stated in the paper, it suffices to compare:

- the 10 statements of Section 3 (71 lines of Lean);
- the 23 definitions of Section 4 (61 lines of Lean), which are all the definitions of the project on which those statements depend;
- the two hypotheses of Section 5.

The other 18 numbered results and 32 definitions (Section 7) are intermediate. Their agreement with the paper is not needed for the correctness of the main results, because the proofs are checked by Lean; they are listed to show that the formalization follows the paper.

Reading the Lean text:

- "X ≪ Y" is written `∃ C : ℝ, 0 < C ∧ ∀ …, X ≤ C * Y`, with `C` quantified before `q` and `h`; "X ≪\_ε Y" is written `∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ …, X ≤ C * Y`.
- `(h : ℝ)` is the natural number `h` regarded as a real number.
- `Nat.totient` is φ, `moebius` is μ, `Real.log` is the natural logarithm, `q.primeFactors` is the set of primes dividing `q`, and `q.divisors.erase 1` is the set of divisors of `q` other than 1.
- `Fin k` is the set {0, …, k − 1}; tuples are indexed from 0.

## 3. The main statements

### Theorem 1.1

**Paper.**

> For all integers q > 1 and h ≥ 2,
>
> &nbsp;&nbsp;&nbsp;&nbsp;V₄(q;h) − 3V₂(q;h)² = hP³ + 7P²·C₂(h;q) + 6P·C₃(h;q) + C₄(h;q),
>
> and, for every ε > 0,
>
> &nbsp;&nbsp;&nbsp;&nbsp;|C₂(h;q)| ≪ h(1 + log h)², &nbsp; |C₃(h;q)| ≪ h(1 + log h)⁴⁸, &nbsp; |C₄(h;q)| ≪\_ε h^(1+ε).
>
> Consequently |V₄(q;h) − 3V₂(q;h)²| ≪\_ε hP³ + h^(1+ε).

**Lean.** [`thm_main`][thm_main] (`Main.lean`, line 2558)

```lean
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
        C * ((h : ℝ) * (P q) ^ 3 + (h : ℝ) ^ (1 + ε)))
```

**Reading notes.**

- Five clauses joined by `∧`, in the order of the paper: the identity, the three bounds, the final bound.
- `V_moment 4 q h` is V₄(q;h), `P q` is P, and `C2 h q` is C₂(h;q): the arguments are in the order of the paper's notation.
- In each bound the constant `C` is quantified before `q` and `h`. In the bounds for C₂ and C₃ it is absolute; in the last two it depends on ε only.
- `hHB : HeathBrownBound` is the bound (5.1) of the paper, as a hypothesis (Section 5).

### Corollary 1.2

**Paper.**

> For all integers q > 1 and h ≥ 2, and every ε > 0,
>
> &nbsp;&nbsp;&nbsp;&nbsp;m₄(q;h) = 3m₂(q;h)²/q + O\_ε( φ(q)·h + q·(φ(q)/q)⁴·h^(1+ε) ).

**Lean.** [`cor_moments`][cor_moments] (`Main.lean`, line 2698)

```lean
theorem cor_moments (hHB : HeathBrownBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q h : ℕ, 1 < q → 2 ≤ h →
        |m_moment 4 q h - 3 * (m_moment 2 q h) ^ 2 / (q : ℝ)| ≤
          C * ((Nat.totient q : ℝ) * (h : ℝ) +
               (q : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) ^ 4 * (h : ℝ) ^ (1 + ε))
```

**Reading notes.**

- The O-term is written as a bound for the absolute value of the difference, with `C` depending on ε only.

### Corollary 1.3

**Paper.**

> For every ε > 0 and every integer h ≥ 2,
>
> &nbsp;&nbsp;&nbsp;&nbsp;R₄(h) = 3R₂(h)² + O\_ε(h^(1+ε)).
>
> Consequently R₄(h) = 3(−h log h + Ah)² + O\_ε(h^(3/2+ε)), &nbsp; where A = 2 − C₀ − log 2π and C₀ is Euler's constant.

**Lean.** [`cor_R4`][cor_R4] (`Main.lean`, line 2760)

```lean
theorem cor_R4 (hHB : HeathBrownBound) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
      |R_full 4 h - 3 * (R_full 2 h) ^ 2| ≤ C * (h : ℝ) ^ (1 + ε)) ∧
    (MS04R2Asymptotic →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
        |R_full 4 h - 3 * (-(h : ℝ) * Real.log h +
          (2 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) * (h : ℝ)) ^ 2| ≤
          C * (h : ℝ) ^ ((3 : ℝ) / 2 + ε))
```

**Reading notes.**

- Two clauses. The first is the first formula.
- The second clause is an implication: *if* `MS04R2Asymptotic` (the formula for R₂(h) in (1.6), Section 5), *then* the second formula. The first clause does not use it.
- `Real.eulerMascheroniConstant` is Euler's constant C₀.

### Theorem 1.4

**Paper.**

> Let nᵢ ≥ 1 and Qᵢ ≥ 1 be real numbers, 1 ≤ i ≤ 4, and B = maxᵢ Qᵢ·∏\_{j≠i} nⱼ. For every ε > 0 the number of (a, q) ∈ ℤ⁴ × ℕ⁴ with
>
> &nbsp;&nbsp;&nbsp;&nbsp;0 < |aᵢ| ≤ nᵢ, &nbsp; qᵢ ≤ Qᵢ, &nbsp; Σᵢ aᵢ/qᵢ = 0, &nbsp; aᵢ/qᵢ + aⱼ/qⱼ ≠ 0 (i ≠ j)
>
> is ≪\_ε B^(1+ε). In particular, for nᵢ = n and Qᵢ = Q it is ≪\_ε (n³Q)^(1+ε).

**Lean.** [`thm_fractions`][thm_fractions] (`Lattice.lean`, line 1571)

```lean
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
          C * B ^ (1 + ε)
```

**Reading notes.**

- `p` is the pair (a, q): `p.1 i` is aᵢ, an integer, and `p.2 i` is qᵢ, a natural number with `1 ≤ p.2 i` (ℕ in the paper is the set of positive integers).
- The fractions are added in ℚ.
- `Finset.univ.sup'` over the four indices is the maximum defining B.
- The number of solutions is `Set.ncard` of the set of solutions; the set is finite (Section 6).
- The sentence "In particular …" is the case nᵢ = n, Qᵢ = Q, in which B = Qn³; it is not a separate declaration.

### Proposition 10.1

**Paper.**

> For every integer h ≥ 1 and every squarefree q > 1,
>
> &nbsp;&nbsp;&nbsp;&nbsp;V₄(q;h) − 3V₂(q;h)² = hP³ + O\_h(P²).

**Lean.** [`prop_P3`][prop_P3] (`Remarks.lean`, line 992)

```lean
theorem prop_P3 :
    ∀ h : ℕ, 1 ≤ h → ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, 1 < q → Squarefree q →
        |(V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2) - (h : ℝ) * (P q) ^ 3| ≤
          C * (P q) ^ 2
```

**Reading notes.**

- The order of the quantifiers is `∀ h, ∃ C, ∀ q`: the constant depends on h only.
- The second sentence of the proposition ("In particular, for fixed h, no bound of the form O(P^c) with c < 3 holds uniformly in q") is not a separate declaration.

### Proposition 10.2

**Paper.**

> Let h ≥ 1 be an integer and y ≥ 2 a real number, let q > 1 be a squarefree integer all of whose prime factors exceed max(h, y), and π = 1/P. Then
>
> &nbsp;&nbsp;&nbsp;&nbsp;V₄(q;h) − 3V₂(q;h)² = hP³(1 − π)(1 − 6π(1 − π)) + 556·θ·P⁴h⁴/y &nbsp; (|θ| ≤ 1).
>
> For all such h and y there is such a q with 2 ≤ P < 2 + 4/y; if moreover y ≥ 10⁶h⁴, then V₄(q;h) − 3V₂(q;h)² ≤ −h.

**Lean.** [`prop_sharph`][prop_sharph] (`Remarks.lean`, line 1982)

```lean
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
          V_moment 4 q h - 3 * (V_moment 2 q h) ^ 2 ≤ -(h : ℝ)))
```

**Reading notes.**

- Two clauses. In the first, "= … + 556·θ·P⁴h⁴/y with |θ| ≤ 1" is written as a bound for the absolute value of the difference.
- The second clause gives, for all h ≥ 1 and y ≥ 2, one q with all the stated properties, the last of them under the condition 10⁶h⁴ ≤ y.
- The last sentence of the proposition ("In particular no bound of the form |V₄ − 3V₂²| ≤ C·h^ϑ·P^c with ϑ < 1 holds for all q and h") is not a separate declaration.

### Remark 10.3

**Paper.**

> Let q = p be prime. The moments have period p in h; for 0 ≤ h < p and u = (h/p)(1 − h/p),
>
> &nbsp;&nbsp;&nbsp;&nbsp;m₂/p = u, &nbsp; m₄/p = u(1 − 3u), &nbsp; V₄ − 3V₂² = (1 − 1/p)⁻⁴·u(1 − 6u),
>
> which is at most 2 in absolute value.

**Lean.** [`rem_prime`][rem_prime] (`Remarks.lean`, line 2231)

```lean
theorem rem_prime {p h : ℕ} (hp : p.Prime) (hh : h < p) :
    let u : ℝ := (h : ℝ) / p * (1 - (h : ℝ) / p)
    m_moment 2 p h / p = u ∧ m_moment 4 p h / p = u * (1 - 3 * u) ∧
    V_moment 4 p h - 3 * (V_moment 2 p h) ^ 2
      = (1 - 1 / (p : ℝ)) ^ (-4 : ℤ) * u * (1 - 6 * u) ∧
    |V_moment 4 p h - 3 * (V_moment 2 p h) ^ 2| ≤ 2
```

**Reading notes.**

- Four clauses for 0 ≤ h < p (h is a natural number, so only `h < p` is written). `m_moment 2 p h / p` is m₂/p.
- The period and the bound for every h are three further declarations, shown below.
- The last sentence of the remark compares these values with the bounds of the paper; it is commentary and is not formalized.

The period of mₖ: [`rem_prime_m_periodic`][rem_prime_m_periodic] (`Remarks.lean`, line 2374)

```lean
theorem rem_prime_m_periodic {p k h : ℕ} (hp : p.Prime) :
    m_moment k p (h + p) = m_moment k p h
```

The period of Vₖ, k ≥ 1: [`rem_prime_V_periodic`][rem_prime_V_periodic] (`Remarks.lean`, line 2391)

```lean
theorem rem_prime_V_periodic {p k h : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    V_moment k p (h + p) = V_moment k p h
```

The bound for every h: [`rem_prime_bound_all`][rem_prime_bound_all] (`Remarks.lean`, line 2427)

```lean
theorem rem_prime_bound_all {p h : ℕ} (hp : p.Prime) :
    |V_moment 4 p h - 3 * (V_moment 2 p h) ^ 2| ≤ 2
```

## 4. The definitions used by the main statements

These are the 23 definitions of the project that occur in the statements of Section 3, directly or through one another. For each: the paper's definition, the Lean text, and a note where the Lean text is not a word-for-word transcription.

### Moments

**P = P(q) = q/φ(q).** — [`Defs.lean:38`][P]

```lean
noncomputable def P (q : ℕ) : ℝ :=
  (q : ℝ) / (Nat.totient q : ℝ)
```

**The inner sum in mₖ: the number of m with 1 ≤ m ≤ h and (m + n, q) = 1.** — [`Defs.lean:46`][reducedResiduesCount]

```lean
def reducedResiduesCount (q h n : ℕ) : ℕ :=
  ((Finset.Icc 1 h).filter (fun m => Nat.Coprime (m + n) q)).card
```

**mₖ(q;h) = Σ\_{n=1}^{q} ( Σ\_{1≤m≤h, (m+n,q)=1} 1 − (φ(q)/q)·h )^k.** — [`Defs.lean:50`][m_moment]

```lean
noncomputable def m_moment (k q h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 q,
    ((reducedResiduesCount q h n : ℝ) - (Nat.totient q : ℝ) / (q : ℝ) * (h : ℝ)) ^ k
```

### Exponential sums and Vₖ

**e(α) = e^(2πiα).** — [`Defs.lean:55`][eExp]

```lean
noncomputable def eExp (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * α)
```

**E(α) = Σ\_{m=1}^{h} e(mα).** — [`Defs.lean:67`][E_sum]

```lean
noncomputable def E_sum (h : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 h, eExp ((m : ℝ) * α)
```

**(1.1): Vₖ(q;h) = Σ\_{q₁,…,qₖ | q, qᵢ > 1} ∏ᵢ μ(qᵢ)/φ(qᵢ) · Σ\_{1 ≤ aᵢ ≤ qᵢ, (aᵢ,qᵢ)=1, Σᵢ aᵢ/qᵢ ∈ ℤ} ∏ᵢ E(aᵢ/qᵢ).** — [`Defs.lean:91`][V_moment_C]

```lean
noncomputable def V_moment_C (k q h : ℕ) : ℂ :=
  ∑ qvec ∈ Fintype.piFinset (fun _ : Fin k => q.divisors.erase 1),
    (∏ i : Fin k, ((moebius (qvec i) : ℂ) / (Nat.totient (qvec i) : ℂ))) *
    ∑ avec ∈ (Fintype.piFinset (fun i : Fin k =>
        (Finset.Icc 1 (qvec i)).filter (fun a => Nat.Coprime a (qvec i)))).filter
        (fun a => (∑ i : Fin k, (a i : ℚ) / (qvec i : ℚ)).den = 1),
      ∏ i : Fin k, E_sum h ((avec i : ℝ) / (qvec i : ℝ))
```

*Note.* `Fintype.piFinset (fun _ : Fin k => S)` is the set of k-tuples with entries in `S`. The condition Σᵢ aᵢ/qᵢ ∈ ℤ is written "the rational number Σᵢ aᵢ/qᵢ has denominator 1".

**Vₖ(q;h) as a real number.** — [`Defs.lean:100`][V_moment]

```lean
noncomputable def V_moment (k q h : ℕ) : ℝ :=
  (V_moment_C k q h).re
```

*Note.* The sum (1.1) is a complex sum whose value is real, and `V_moment` is its real part. That the two are equal for all q > 1, k and h ≥ 1 is the theorem [`V_moment_C_eq_ofReal`][V_moment_C_eq_ofReal] (Section 6).

### Singular series

**ν\_p(D): the number of residue classes modulo p occupied by D.** — [`Defs.lean:106`][nu_p]

```lean
def nu_p (p : ℕ) (D : Finset ℤ) : ℕ :=
  (D.image (fun d : ℤ => (d : ZMod p))).card
```

**(1.4): 𝔖(D;q) = ∏\_{p|q} (1 − 1/p)^(−|D|) · (1 − ν\_p(D)/p).** — [`Defs.lean:110`][Sg_q]

```lean
noncomputable def Sg_q (D : Finset ℤ) (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors,
    (1 - (1 : ℝ) / (p : ℝ)) ^ (-(D.card : ℤ)) * (1 - (nu_p p D : ℝ) / (p : ℝ))
```

*Note.* The exponent −|D| is an integer power.

**(1.4): 𝔖₀(D;q) = Σ\_{J ⊆ D} (−1)^|D∖J| · 𝔖(J;q).** — [`Defs.lean:115`][Sg0_q]

```lean
noncomputable def Sg0_q (D : Finset ℤ) (q : ℕ) : ℝ :=
  ∑ J ∈ D.powerset, (-1 : ℝ) ^ (D.card - J.card) * Sg_q J q
```

*Note.* |D∖J| is written `D.card - J.card`; J ranges over the subsets of D.

**𝔖(D): the same product over all primes.** — [`Defs.lean:132`][Sg_full]

```lean
noncomputable def Sg_full (D : Finset ℤ) : ℝ :=
  ∏' p : Nat.Primes,
    (1 - (1 : ℝ) / ((p : ℕ) : ℝ)) ^ (-(D.card : ℤ)) * (1 - (nu_p p D : ℝ) / ((p : ℕ) : ℝ))
```

*Note.* `∏'` is the infinite product over the primes (Section 6).

**𝔖₀(D) = Σ\_{J ⊆ D} (−1)^|D∖J| · 𝔖(J).** — [`Defs.lean:137`][Sg0_full]

```lean
noncomputable def Sg0_full (D : Finset ℤ) : ℝ :=
  ∑ J ∈ D.powerset, (-1 : ℝ) ^ (D.card - J.card) * Sg_full J
```

### The sums Rₖ and Cⱼ

**The k-tuples (d₁,…,dₖ) of distinct integers in [1, h].** — [`Defs.lean:141`][distinctTuples]

```lean
def distinctTuples (k h : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) (h : ℤ))).filter Function.Injective
```

*Note.* A tuple of distinct integers is an injective map from `Fin k`.

**Rₖ(h;q) = Σ over the k-tuples of distinct integers in [1, h] of 𝔖₀({d₁,…,dₖ};q).** — [`Defs.lean:145`][R_q]

```lean
noncomputable def R_q (k h q : ℕ) : ℝ :=
  ∑ d ∈ distinctTuples k h, Sg0_q (Finset.univ.image d) q
```

*Note.* `Finset.univ.image d` is the set {d₁,…,dₖ}.

**Rₖ(h): the same sum with 𝔖₀({d₁,…,dₖ}).** — [`Defs.lean:149`][R_full]

```lean
noncomputable def R_full (k h : ℕ) : ℝ :=
  ∑ d ∈ distinctTuples k h, Sg0_full (Finset.univ.image d)
```

**(1.5): C₂(h;q) = R₂(h;q) − h.** — [`Defs.lean:153`][C2]

```lean
noncomputable def C2 (h q : ℕ) : ℝ :=
  R_q 2 h q - (h : ℝ)
```

**(1.5): C₃(h;q) = R₃(h;q) − 6R₂(h;q) + 2h.** — [`Defs.lean:156`][C3]

```lean
noncomputable def C3 (h q : ℕ) : ℝ :=
  R_q 3 h q - 6 * R_q 2 h q + 2 * (h : ℝ)
```

**(1.5): C₄(h;q) = R₄(h;q) − 3R₂(h;q)² − 12R₃(h;q) + 36R₂(h;q) − 6h.** — [`Defs.lean:159`][C4]

```lean
noncomputable def C4 (h q : ℕ) : ℝ :=
  R_q 4 h q - 3 * (R_q 2 h q) ^ 2 - 12 * R_q 3 h q + 36 * R_q 2 h q - 6 * (h : ℝ)
```

### Cayley's cubic surface and the two hypotheses

**The surface x₂x₃x₄ + x₁x₃x₄ + x₁x₂x₄ + x₁x₂x₃ = 0.** — [`Defs.lean:268`][cayleySurface]

```lean
def cayleySurface (x : Fin 4 → ℤ) : Prop :=
  x 1 * x 2 * x 3 + x 0 * x 2 * x 3 + x 0 * x 1 * x 3 + x 0 * x 1 * x 2 = 0
```

*Note.* The indices 0, 1, 2, 3 stand for the paper's 1, 2, 3, 4.

**U: the complement in the surface of its nine lines, xᵢ = xⱼ = 0 (six lines) and xᵢ + xⱼ = xₖ + xₗ = 0 (three lines).** — [`Defs.lean:272`][cayleyU]

```lean
def cayleyU (x : Fin 4 → ℤ) : Prop :=
  cayleySurface x ∧
  (∀ i j : Fin 4, i ≠ j → ¬(x i = 0 ∧ x j = 0)) ∧
  (∀ i j : Fin 4, i ≠ j → x i + x j ≠ 0)
```

*Note.* The definition excludes every point with xᵢ + xⱼ = 0 for some i ≠ j, not only the points of the three lines. On the surface this is the same set: [`cayleyU_iff_paperU`][cayleyU_iff_paperU], where [`paperU`][paperU] is the paper's wording, word for word.

**N\*(B) = #{x ∈ ℤ⁴ : x ∈ U, max |xᵢ| ≤ B}.** — [`Defs.lean:284`][cayleyCountAll]

```lean
noncomputable def cayleyCountAll (B : ℝ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin 4 =>
      Finset.Icc (-(Int.floor B)) (Int.floor B))).filter cayleyU).card
```

*Note.* For integers, max |xᵢ| ≤ B is |xᵢ| ≤ ⌊B⌋.

**(5.1): N\*(B) ≪ B(log 2B)⁷ for B ≥ 1.** — [`Defs.lean:291`][HeathBrownBound]

```lean
def HeathBrownBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
    (cayleyCountAll B : ℝ) ≤ C * B * (Real.log (2 * B)) ^ 7
```

**(1.6), second formula: R₂(h) = −h log h + Ah + O(h^(1/2+ε)), A = 2 − C₀ − log 2π.** — [`Defs.lean:297`][MS04R2Asymptotic]

```lean
def MS04R2Asymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
    |R_full 2 h - (-(h : ℝ) * Real.log h +
      (2 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) * (h : ℝ))| ≤
      C * (h : ℝ) ^ ((1 : ℝ) / 2 + ε)
```

## 5. The two cited theorems

### 5.1 Heath-Brown: rational points on Cayley's cubic surface

**Published statement.** D. R. Heath-Brown, *The density of rational points on Cayley's cubic surface*, Proceedings of the Session in Analytic Number Theory and Diophantine Equations, Bonner Math. Schriften 360, Univ. Bonn, 2003; quoted here from arXiv:math/0210333, Introduction. With U the complement of the nine lines in the surface,

> N\*(B) = #{x ∈ ℤ⁴ : x ∈ U, max |xᵢ| ≤ B}, &nbsp; N(B) = #{x ∈ ℤ⁴ : x ∈ U, max |xᵢ| ≤ B, x primitive},
>
> where x is primitive if h.c.f.(x₁, x₂, x₃, x₄) = 1; N\*(B) = Σ\_{h ≤ B} N(B/h); and
>
> **Theorem.** B(log B)⁶ ≪ N(B) ≪ B(log B)⁶.

**In the paper (Section 5).** The same U, N and N\*. The upper bound is used in the form N(B) ≪ B(log 2B)⁶ for B ≥ 1, and with N\*(B) = Σ\_{d ≤ B} N(B/d) it gives (5.1), N\*(B) ≪ B(log 2B)⁷ for B ≥ 1.

**In Lean.**

| Declaration | Location | Content |
|---|---|---|
| `cayleyU` | [`Defs.lean:272`][cayleyU] | U, as used in the statements |
| `paperU` | [`HeathBrown.lean:96`][paperU] | U, in the wording of the paper and of Heath-Brown |
| `cayleyU_iff_paperU` | [`HeathBrown.lean:130`][cayleyU_iff_paperU] | the two are the same set |
| `cayleyPrimitive` | [`HeathBrown.lean:195`][cayleyPrimitive] | primitive: the greatest common divisor of the four coordinates is 1 |
| `cayleyCountPrim` | [`HeathBrown.lean:203`][cayleyCountPrim] | N(B) |
| `cayleyCountPrim_eq_paper` | [`HeathBrown.lean:210`][cayleyCountPrim_eq_paper] | N(B) is the same with `paperU` in place of `cayleyU` |
| `cayleyCountAll` | [`Defs.lean:284`][cayleyCountAll] | N\*(B) |
| `cayleyCountAll_eq_sum_prim` | [`HeathBrown.lean:311`][cayleyCountAll_eq_sum_prim] | N\*(B) = Σ\_{1 ≤ d ≤ B} N(B/d), proved |
| `HeathBrownPrimitiveBound` | [`HeathBrown.lean:431`][HeathBrownPrimitiveBound] | the hypothesis N(B) ≤ C·B·(log 2B)⁶ for B ≥ 1 |
| `HeathBrownBound_of_primitive` | [`HeathBrown.lean:439`][HeathBrownBound_of_primitive] | it implies `HeathBrownBound`, that is (5.1), proved |
| `thm_fractions_of_primitive` | [`HeathBrown.lean:517`][thm_fractions_of_primitive] | Theorem 1.4 under `HeathBrownPrimitiveBound` |
| `prop_D_of_primitive` | [`HeathBrown.lean:534`][prop_D_of_primitive] | Proposition 7.1 under `HeathBrownPrimitiveBound` |
| `thm_main_of_primitive` | [`HeathBrown.lean:542`][thm_main_of_primitive] | Theorem 1.1 under `HeathBrownPrimitiveBound` |
| `cor_moments_of_primitive` | [`HeathBrown.lean:559`][cor_moments_of_primitive] | Corollary 1.2 under `HeathBrownPrimitiveBound` |
| `cor_R4_of_primitive` | [`HeathBrown.lean:570`][cor_R4_of_primitive] | Corollary 1.3 under `HeathBrownPrimitiveBound`; the second formula also under `MS04R2Asymptotic` |

```lean
def HeathBrownPrimitiveBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
    (cayleyCountPrim B : ℝ) ≤ C * B * (Real.log (2 * B)) ^ 6
```

Each theorem "under `HeathBrownPrimitiveBound`" in the table has, word for word, the statement of the theorem with `HeathBrownBound` (Sections 3 and 7), with that one hypothesis replaced.

**Left to the reader.** One step is not in Lean. From the published bound to `HeathBrownPrimitiveBound`. The counting function is the same. The published bound N(B) ≪ B(log B)⁶ is a statement for large B; the hypothesis is stated for every B ≥ 1 with log 2B. On a bounded range of B the count N(B) is bounded and B(log 2B)⁶ ≥ (log 2)⁶ > 0, so the two forms differ only in the constant. This is the remark "for bounded B this is trivial, after enlarging the constant" of Section 5 of the paper.

### 5.2 Montgomery and Soundararajan: the sum R₂(h)

**Published statement.** H. L. Montgomery and K. Soundararajan, *Primes in short intervals*, Comm. Math. Phys. 252 (2004), 589–617; quoted here from arXiv:math/0409258, with its numbering. There Rₖ(h) is defined by (8) as the sum of 𝔖₀(D) over the k-tuples of distinct integers in [1, h], and for an integer h > 1

> (16) &nbsp; R₂(h) = −h log h + Ah + O(h^(1/2+ε)), &nbsp; with A = 2 − C₀ − log 2π and C₀ Euler's constant.

**In the paper.** The second formula of (1.6). It is used only for the second formula of Corollary 1.3.

**In Lean.** [`MS04R2Asymptotic`][MS04R2Asymptotic] (`Defs.lean`, line 297); it occurs only as the premise of the second clause of [`cor_R4`][cor_R4].

```lean
def MS04R2Asymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
    |R_full 2 h - (-(h : ℝ) * Real.log h +
      (2 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) * (h : ℝ))| ≤
      C * (h : ℝ) ^ ((1 : ℝ) / 2 + ε)
```

**Left to the reader.** That `R_full 2 h` is the R₂(h) of the cited paper. The definitions of Section 4 are those of the paper; the cited paper prints the sign in its definition (5) of 𝔖₀ as (−1)^|J|, where the paper has (−1)^|D∖J| (see the remark before (1.6) in the paper). For a set D of two elements the two signs agree, so R₂(h) is the same.

## 6. Lean conventions that could hide a difference

In Lean every expression has a value, including some that are undefined on paper. The cases that occur in Sections 3 and 4:

| Convention | Where it occurs | Why it changes nothing here |
|---|---|---|
| `∏'` of a family whose product does not converge is 1 | [`Sg_full`][Sg_full] | The product converges: theorem [`Sg_full_multipliable`][Sg_full_multipliable], for every J ⊆ [1, h] with at most 4 elements, which are the sets that occur in `R_full k h` for k ≤ 4. The limit of the products over the primes up to y is `Sg_full J`: theorem [`Sg_q_primorial_tendsto_Sg_full`][Sg_q_primorial_tendsto_Sg_full]. |
| `Set.ncard` of an infinite set is 0 | [`thm_fractions`][thm_fractions] | The set is finite, for all real nᵢ and Qᵢ: theorem [`thm_fractions_set_finite`][thm_fractions_set_finite]. |
| `x / 0 = 0` | the quotients by φ(qᵢ), qᵢ, q, p, y and P | None of these is 0: qᵢ ≥ 2 in (1.1), φ(n) ≥ 1 for n ≥ 1, q > 1, p is prime, y ≥ 2, P ≥ 1; in Theorem 1.4 the condition `1 ≤ p.2 i` is part of the set. |
| subtraction of natural numbers stops at 0 | `D.card - J.card` in [`Sg0_q`][Sg0_q] and [`Sg0_full`][Sg0_full] | J is a subset of D. |
| `Real.log x` is defined for x ≤ 0, and `x ^ y` for real y and x ≤ 0 | `Real.log h`, `Real.log (2 * B)`, `(h : ℝ) ^ (1 + ε)`, `B ^ (1 + ε)` | h ≥ 2 and B ≥ 1 in every statement. |
| `V_moment` is a real part | every statement with Vₖ | The sum (1.1) is equal to its real part for all q > 1, k and h ≥ 1: theorem [`V_moment_C_eq_ofReal`][V_moment_C_eq_ofReal]. |

The theorems named in the table are stated as follows.

[`Sg_full_multipliable`][Sg_full_multipliable] (`SingularSeriesR4.lean`, line 2971)

```lean
theorem Sg_full_multipliable {J : Finset ℤ} {h : ℕ}
    (hJ : J ⊆ Finset.Icc (1 : ℤ) (h : ℤ)) (hcard : J.card ≤ 4) :
    Multipliable (fun p : Nat.Primes =>
      (1 - (1 : ℝ) / ((p : ℕ) : ℝ)) ^ (-(J.card : ℤ)) * (1 - (nu_p p J : ℝ) / ((p : ℕ) : ℝ)))
```

[`Sg_q_primorial_tendsto_Sg_full`][Sg_q_primorial_tendsto_Sg_full] (`SingularSeriesR4.lean`, line 2980)

```lean
theorem Sg_q_primorial_tendsto_Sg_full {J : Finset ℤ} {h : ℕ}
    (hJ : J ⊆ Finset.Icc (1 : ℤ) (h : ℤ)) (hcard : J.card ≤ 4) :
    Filter.Tendsto (fun y : ℕ => Sg_q J (primorial y)) Filter.atTop (nhds (Sg_full J))
```

[`V_moment_C_eq_ofReal`][V_moment_C_eq_ofReal] (`Main.lean`, line 3132)

```lean
theorem V_moment_C_eq_ofReal {q : ℕ} (hq : 1 < q) (k : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    V_moment_C k q h = ((V_moment k q h : ℝ) : ℂ)
```

[`thm_fractions_set_finite`][thm_fractions_set_finite] (`Lattice.lean`, line 1848)

```lean
theorem thm_fractions_set_finite (nvec Qvec : Fin 4 → ℝ) :
    {p : (Fin 4 → ℤ) × (Fin 4 → ℕ) |
        (∀ i, 0 < |(p.1 i : ℝ)| ∧ |(p.1 i : ℝ)| ≤ nvec i) ∧
        (∀ i, 1 ≤ p.2 i ∧ (p.2 i : ℝ) ≤ Qvec i) ∧
        (∑ i : Fin 4, (p.1 i : ℚ) / (p.2 i : ℚ) = 0) ∧
        (∀ i j : Fin 4, i ≠ j →
          (p.1 i : ℚ) / (p.2 i : ℚ) + (p.1 j : ℚ) / (p.2 j : ℚ) ≠ 0)}.Finite
```

The same conventions occur in the intermediate statements of Section 7: `Set.ncard` in Lemma 3.1, Corollary 3.2 and Lemma 4.1 (bounded sets of lattice points, hence finite).

## 7. Intermediate results and the other definitions

In Sections 2 to 8 of the paper q > 1 is a fixed squarefree integer and h ≥ 2; in Section 9, h ≥ 1. The Lean statements carry these as hypotheses where they are used (`1 < q`, `Squarefree q`, `2 ≤ h` or `1 ≤ h`).

| Paper | Lean declaration | Location | Note |
|---|---|---|---|
| Lemma 2.1 | `lem_dec` | [`Prelim.lean:342`][lem_dec] | "x is determined by (α, y)" is written `x i = α i + y i`. |
| Lemma 2.2 | `lem_F` | [`Prelim.lean:1470`][lem_F] | Four clauses, (i) to (iv). |
| Lemma 2.3 | `lem_peel` | [`Prelim.lean:1493`][lem_peel] |  |
| Lemma 2.4 | `lem_euler` | [`Prelim.lean:2271`][lem_euler] | Five clauses, (i) to (v). |
| Lemma 2.5 | `lem_rho` | [`Prelim.lean:2564`][lem_rho] |  |
| Lemma 3.1 | `lem_lattice` | [`Lattice.lean:50`][lem_lattice] | The number of lattice points is `Set.ncard`. |
| Corollary 3.2 | `cor_box` | [`Lattice.lean:645`][cor_box] | The tree is a `SimpleGraph (Fin k)` with `IsTree`. |
| Lemma 4.1 | `lem_three` | [`ThreeFractions.lean:1212`][lem_three] | The intervals are closed, `[aL i, aR i]`; this contains the case of any interval with the same end points. log₂ is written `Real.log _ / Real.log 2`. |
| Lemma 4.2 | `lem_U3flat` | [`ThreeFractions.lean:2311`][lem_U3flat] |  |
| Proposition 6.1 | `prop_U3` | [`ThreeFractions.lean:4775`][prop_U3] |  |
| Proposition 7.1 | `prop_D` | [`DistinctFour.lean:5911`][prop_D] | Hypothesis `HeathBrownBound`. |
| Lemma 8.1 | `lem_coinc` | [`Coincident.lean:1577`][lem_coinc] | Two clauses: the explicit bound, then the bound with ≪. |
| Lemma 8.2 | `lem_22` | [`Coincident.lean:3207`][lem_22] | Stated with the complex sum `V_moment_C` and the complex absolute value. |
| Proposition 8.3 | `prop_old` | [`Coincident.lean:3627`][prop_old] | Hypothesis `HeathBrownBound`. For every q > 1, squarefree or not. |
| Lemma 9.1 | `lem_Y` | [`SingularSeriesR4.lean:1335`][lem_Y] | Five clauses: the two equalities of the display, the two of "Consequently", and (1.2). |
| Lemma 9.2 | `lem_identity` | [`SingularSeriesR4.lean:2011`][lem_identity] | Three clauses. |
| Lemma 9.3 | `lem_cumulant` | [`SingularSeriesR4.lean:2028`][lem_cumulant] | Four clauses. |
| Lemma 9.5 | `lem_trunc` | [`SingularSeriesR4.lean:2946`][lem_trunc] | Three clauses, for k ∈ {2, 3, 4}; one constant for all of them. |

The definitions of `Defs.lean` not shown in Section 4:

| Paper | Lean definition |
|---|---|
| ω(n) | [`omega`][omega] |
| E on ℝ/ℤ | [`E_circle`][E_circle] |
| ν\_p(D\_J), 𝔖(D\_J;q), 𝔖₀(D;q) for tuples (Section 9) | [`nu_p_tuple`][nu_p_tuple], [`Sg_tuple_q`][Sg_tuple_q], [`Sg0_tuple_q`][Sg0_tuple_q] |
| q₀ = ∏\_{p ≤ X} p | [`primorial`][primorial] |
| q̃ (Lemma 9.5) | [`truncMod`][truncMod] |
| ‖x‖ for real x, and on ℝ/ℤ | [`distToInt`][distToInt], [`normCircle`][normCircle] |
| F(x) = min(h, 1/‖x‖), F(0) = h | [`F_weight`][F_weight] |
| the inclusion of 𝔾 = (1/q)ℤ/ℤ in ℝ/ℤ | [`zmodToCircle`][zmodToCircle] |
| den(x), ν(x), ℱ(d), x\_p | [`den`][den], [`nu`][nu], [`Fset`][Fset], [`primeComp`][primeComp] |
| admissible vector | [`Admissible`][Admissible] |
| Sol(𝐪), S(𝐪), λ(𝐪), L(𝐪) | [`Sol`][Sol], [`S_weight`][S_weight], [`lambda_vec`][lambda_vec], [`L_vec`][L_vec] |
| the graph Γ(𝐪) | [`gammaGraph`][gammaGraph] |
| ρ(t) (Lemma 2.5) | [`rho`][rho] |
| U₃♭(Y) (Section 4) | [`U3_flat`][U3_flat] |
| U₃(q) (Section 6) | [`U3`][U3] |
| T\_D(q), (1.7) | [`D_set`][D_set], [`T_D`][T_D] |
| type 22; types 4, 31, 211 | [`isType22`][isType22], [`isType4_31_211`][isType4_31_211] |
| the sum of Lemma 8.1; Σ₂₂ (Lemma 8.2) | [`coincSum`][coincSum], [`Sigma22`][Sigma22] |
| Y\_d(n) and the expectation over ℤ/qℤ (Section 9) | [`Y_rv`][Y_rv], [`E_unif`][E_unif] |

The group 𝔾 = (1/q)ℤ/ℤ is represented by `ZMod q`, the class of a modulo q standing for a/q, and ℝ/ℤ by `AddCircle (1 : ℝ)`.

## 8. What is not formalized

Not formalized:

- Remark 9.4, which the paper states is not used in the proofs. There is no declaration for it. The number X of reduced residues in an interval and its factorial moments are private helpers in `Remarks.lean` ([`rmX`][rmX], [`rmF`][rmF]), used in the proofs of that file.
- Remark 10.4 (an open question) and Remark 10.5 (numerical observations, not used in the proofs).

Sentences of the paper that are consequences or commentary and have no declaration of their own: the closing sentences "In particular …" of Theorem 1.4 and of Propositions 10.1 and 10.2, and the last sentence of Remark 10.3 (see the reading notes in Section 3).

## 9. Checking again

- **Build.** `lake exe cache get && lake build` in a checkout of the commit above. The repository's GitHub Actions workflow runs the build on every push; its runs are public on the Actions page of the repository.
- **No `sorry`.** A proof left open with `sorry` gives a warning, not a build failure. The text search `grep -rnE '\b(sorry|admit|native_decide)\b|^(private |protected )?(axiom|unsafe|opaque) ' FourthMomentZ FourthMomentZ.lean` returns no line.
- **Axioms.** The workflow also runs `lake env lean AxiomCheck.lean`. That file fails unless each theorem listed in it depends on no axiom other than `propext`, `Classical.choice` and `Quot.sound`, and it prints the axioms of each in the log of the build.
- **This document.** It is produced by `build_map.py` from the Lean source: every statement, line number and link is read from the source by the name of the declaration. `build_map.py REPO --check FILE` fails if the document and the source differ.

[thm_main]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Main.lean#L2558
[cor_moments]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Main.lean#L2698
[cor_R4]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Main.lean#L2760
[thm_fractions]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Lattice.lean#L1571
[prop_P3]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Remarks.lean#L992
[prop_sharph]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Remarks.lean#L1982
[rem_prime]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Remarks.lean#L2231
[rem_prime_m_periodic]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Remarks.lean#L2374
[rem_prime_V_periodic]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Remarks.lean#L2391
[rem_prime_bound_all]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Remarks.lean#L2427
[P]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L38
[reducedResiduesCount]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L46
[m_moment]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L50
[eExp]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L55
[E_sum]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L67
[V_moment_C]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L91
[V_moment]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L100
[V_moment_C_eq_ofReal]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Main.lean#L3132
[nu_p]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L106
[Sg_q]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L110
[Sg0_q]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L115
[Sg_full]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L132
[Sg0_full]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L137
[distinctTuples]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L141
[R_q]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L145
[R_full]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L149
[C2]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L153
[C3]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L156
[C4]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L159
[cayleySurface]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L268
[cayleyU]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L272
[cayleyU_iff_paperU]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L130
[paperU]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L96
[cayleyCountAll]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L284
[HeathBrownBound]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L291
[MS04R2Asymptotic]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L297
[cayleyPrimitive]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L195
[cayleyCountPrim]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L203
[cayleyCountPrim_eq_paper]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L210
[cayleyCountAll_eq_sum_prim]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L311
[HeathBrownPrimitiveBound]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L431
[HeathBrownBound_of_primitive]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L439
[thm_fractions_of_primitive]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L517
[prop_D_of_primitive]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L534
[thm_main_of_primitive]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L542
[cor_moments_of_primitive]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L559
[cor_R4_of_primitive]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/HeathBrown.lean#L570
[Sg_full_multipliable]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/SingularSeriesR4.lean#L2971
[Sg_q_primorial_tendsto_Sg_full]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/SingularSeriesR4.lean#L2980
[thm_fractions_set_finite]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Lattice.lean#L1848
[lem_dec]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Prelim.lean#L342
[lem_F]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Prelim.lean#L1470
[lem_peel]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Prelim.lean#L1493
[lem_euler]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Prelim.lean#L2271
[lem_rho]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Prelim.lean#L2564
[lem_lattice]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Lattice.lean#L50
[cor_box]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Lattice.lean#L645
[lem_three]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/ThreeFractions.lean#L1212
[lem_U3flat]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/ThreeFractions.lean#L2311
[prop_U3]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/ThreeFractions.lean#L4775
[prop_D]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/DistinctFour.lean#L5911
[lem_coinc]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Coincident.lean#L1577
[lem_22]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Coincident.lean#L3207
[prop_old]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Coincident.lean#L3627
[lem_Y]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/SingularSeriesR4.lean#L1335
[lem_identity]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/SingularSeriesR4.lean#L2011
[lem_cumulant]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/SingularSeriesR4.lean#L2028
[lem_trunc]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/SingularSeriesR4.lean#L2946
[omega]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L42
[E_circle]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L80
[nu_p_tuple]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L119
[Sg_tuple_q]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L123
[Sg0_tuple_q]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L128
[primorial]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L163
[truncMod]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L167
[distToInt]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L173
[normCircle]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L183
[F_weight]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L194
[zmodToCircle]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L198
[den]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L202
[nu]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L206
[Fset]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L210
[primeComp]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L214
[Admissible]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L220
[Sol]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L228
[S_weight]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L232
[lambda_vec]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L236
[L_vec]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L240
[gammaGraph]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L244
[rho]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L250
[U3_flat]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L258
[U3]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L304
[D_set]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L309
[T_D]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L313
[isType22]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L317
[isType4_31_211]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L325
[coincSum]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L332
[Sigma22]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L337
[Y_rv]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L345
[E_unif]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Defs.lean#L349
[rmX]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Remarks.lean#L287
[rmF]: https://github.com/nouar-nour-eddine/fourth-moment-lean4/blob/07eac1d915223009b133d89655018adc5c595270/FourthMomentZ/Remarks.lean#L291
