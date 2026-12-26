The fourth moment of reduced residues in short intervals — Lean 4 formalization
A Lean 4 / Mathlib formalization of Nour Eddine Nouar's paper The fourth moment of reduced residues in short intervals (Zenodo: https://doi.org/10.5281/zenodo.25109588), prepared for the Palomar Registry. This README describes the advertised theorem surface and the exact conditionality of the results; nothing is hidden in the statements.
Status: Palomar package assembled. The library builds cleanly with zero sorry outside Challenge.lean (whose six statements carry sorry by design); the self-contained Challenge.lean / Solution.lean pair, comparator.json, the module keyword in every Lean file, and the full formalization.yaml are included. Local unsandboxed lake comparator acceptance is verified (lake comparator --inadvisably-no-sandbox --config comparator.json exited 0 on 2026-12-26; both the nanoda and Lean default kernels accepted: "Your solution is okay!", Solution export 474,250,788 bytes; sandboxed Landrun verification remains for Palomar CI). Nothing has been submitted to Palomar or published to GitHub from this package.
Statement
For a modulus q > 1 and interval length h ≥ 2, let m_k(q; h) be the k-th centred moment, over shifts n = 1, …, q, of the number of reduced residues modulo q in {n+1, …, n+h}, let V_k(q; h) be the normalized moment of equation (1.1) of the paper, P(q) = q/φ(q), and C_2, C_3, C_4 the connected sums of equation (1.5). The main theorem is the exact identity
V_4 − 3V_2² = h·P³ + 7P²·C_2 + 6P·C_3 + C_4
together with the bounds |C_2| ≪ h(1+log h)², |C_3| ≪ h(1+log h)^48, |C_4| ≪_ε h^{1+ε}, and consequently |V_4 − 3V_2²| ≪_ε hP³ + h^{1+ε} — i.e. the fourth centred moment is Gaussian to leading order, with the stated error terms.
Advertised theorems
All names are in namespace FourthMomentZ. Conditionality is by explicit hypothesis arguments only — never axioms. The two cited external inputs are:
HeathBrownBound — equation (5.1) of the paper, N*(B) ≪ B(log 2B)^7 for B ≥ 1, where N*(B) counts integer points of height at most B on Cayley's cubic surface off its nine lines. This is derived in the paper from Heath-Brown's cited primitive bound N(B) ≪ B(log 2B)^6; in the library, HeathBrownPrimitiveBound states that cited bound verbatim and HeathBrownBound_of_primitive proves the derivation, so the only external input is Heath-Brown's bound itself.
MS04R2Asymptotic — Montgomery–Soundararajan's cited asymptotic R_2(h) = −h log h + (2 − γ − log 2π)h + O(h^{1/2+ε}). It is used only for the second assertion of cor_R4, exactly as in the paper; the first assertion does not involve it.
Lean name
Paper
Statement
Conditional on
thm_main
Theorem (thm:main), §1
Identity V_4−3V_2² = hP³+7P²C_2+6PC_3+C_4 for q>1, h≥2, bounds |C_2|≤C·h(1+log h)², |C_3|≤C·h(1+log h)^48, ∀ε>0, |C_4|≤C_ε·h^{1+ε}, and |V_4−3V_2²|≤C_ε·(hP³+h^{1+ε}), as a five-fold conjunction. The identity component is unconditional mathematics; the bundled statement takes the Heath–Brown hypothesis as an argument.
HeathBrownBound
cor_moments
Corollary (cor:moments), §1
|m_4 − 3m_2²/q| ≤ C_ε·(φ(q)h + q(φ(q)/q)^4 h^{1+ε}) for q>1, h≥2.
HeathBrownBound
cor_R4
Corollary (cor:R4), §1
(1) |R_4(h) − 3R_2(h)²| ≤ C_ε·h^{1+ε} for h≥2; (2) under MS04, |R_4(h) − 3(−h log h + (2−γ−log 2π)h)²| ≤ C_ε·h^{3/2+ε}. The MS04 hypothesis sits inside the second conjunct only.
(1) HeathBrownBound; (2) HeathBrownBound + MS04R2Asymptotic
prop_P3
Proposition 10.1 (prop:P3), §10
For h≥1 and squarefree q>1: |(V_4−3V_2²) − hP³| ≤ C_h·P². The paper's "in particular" optimality clause (no uniform O(P^c), c<3) is not formalized.
—
prop_sharph
Proposition 10.2 (prop:sharph), §10
For h≥1, y≥2, squarefree q>1 with all prime factors > max(h,y), π=1/P: |(V_4−3V_2²) − hP³(1−π)(1−6π(1−π))| ≤ 556·P⁴h⁴/y; and such a q exists with 2≤P<2+4/y, and V_4−3V_2²≤−h if y≥10⁶h⁴. The paper's "in particular" clause (no bound Ch^ϑP^c, ϑ<1) is not formalized.
—
rem_prime
Remark 10.3 (rem:prime), §10
For prime p, h<p, u=(h/p)(1−h/p): m_2/p=u, m_4/p=u(1−3u), V_4−3V_2²=(1−1/p)^{-4}u(1−6u), |V_4−3V_2²|≤2.
—
rem_prime_m_periodic, rem_prime_V_periodic, rem_prime_bound_all
Remark 10.3, §10
Period p in h for m_k (all k) and for V_k (k≥1); |V_4−3V_2²|≤2 for prime p and all h. The two-value distribution clause of the remark ("h−1 with probability h/p") is not a surface theorem.
—
Remarks 10.4 (an open problem: "we have not been able to prove…") and 10.5 (numerical observations, explicitly not used in the proofs) are not formalized, by declaration. The paper's Theorem 1.4 (thm:fractions) and internal propositions (prop:old, prop:U3, prop:D) exist in the library but are not part of the advertised Challenge surface.
Definitions, disclosed exactly
The Challenge surface uses these definitions verbatim from FourthMomentZ/Defs.lean (same names, same argument order). Three formulation choices are disclosed here so a line-by-line audit is not surprised by them; all three are mathematically exact on the domain where the theorems apply, with the equalities proved in the library:
V_moment k q h is defined as the real part of the complex sum V_moment_C k q h of equation (1.1). The imaginary part vanishes on the relevant domain (proved via lem_Y and radical reduction), so this equals the paper's V_k(q; h).
Sg_full D, the full singular series 𝔖(D), is the tprod over all primes of the local factor. Lean's tprod is 0 if not multipliable; multipliability and convergence of the truncated series to it are proved in SingularSeriesR4.lean.
cayleyU x excludes every vanishing pair sum x_i + x_j = 0, which looks stronger than the paper's complement U of the nine lines of Cayley's cubic; cayleyU_iff_paperU proves it equivalent to the literal transcription of the paper's U.
Argument-order note: m_moment and V_moment take k q h; R_q takes k h q; C2/C3/C4 take h q.
Layout
FourthMomentZ.lean            -- root module, imports the library
FourthMomentZ/Defs.lean       -- core definitions, cited-input hypotheses
FourthMomentZ/Prelim.lean
FourthMomentZ/Lattice.lean
FourthMomentZ/ThreeFractions.lean
FourthMomentZ/DistinctFour.lean
FourthMomentZ/Coincident.lean
FourthMomentZ/SingularSeriesR4.lean
FourthMomentZ/Main.lean       -- thm_main, cor_moments, cor_R4
FourthMomentZ/Remarks.lean    -- Propositions 10.1, 10.2, Remark 10.3
FourthMomentZ/HeathBrown.lean -- primitive Cayley bound ⇒ HeathBrownBound
lakefile.toml / lake-manifest.json / lean-toolchain
LICENSE                       -- Apache License 2.0
Library: 11 Lean files, 28,367 lines, plus Challenge.lean (self-contained, definitions inlined and documented, six statements with sorry by design), Solution.lean with the same declaration names and types and no suffixes, comparator.json, lean_lib targets for Challenge/Solution, the module keyword in every Lean file, and formalization.yaml (Palomar v0.4).
Build
Toolchain: leanprover/lean4:v4.37.0-rc1 (see lean-toolchain); Mathlib pinned at v4.37.0-rc1.
lake exe cache get
lake build
Verified independently on the v0.1.1 package (fourth_moment_lean_v011.zip, MD5 8d0085f1da4d8b5bd9a5e8ea3e11ff72): lake build exits 0 (7,423 jobs), with zero errors and zero "declaration uses sorry" warnings.
Axioms
The library contains 0 sorry, 0 admit, 0 axiom declarations, and no native_decide/unsafe/opaque in code. #print axioms for thm_main, cor_moments, cor_R4, prop_P3, prop_sharph, rem_prime, rem_prime_m_periodic, rem_prime_V_periodic, rem_prime_bound_all, HeathBrownBound_of_primitive, thm_fractions_of_primitive, and prop_D_of_primitive each report exactly:
[propext, Classical.choice, Quot.sound]
All conditionality is through the explicit hypothesis arguments HeathBrownBound / HeathBrownPrimitiveBound and MS04R2Asymptotic described above.
Source and authorship
Paper: Nour Eddine Nouar, The fourth moment of reduced residues in short intervals, https://doi.org/10.5281/zenodo.25109588.
Formalization deposit: https://doi.org/10.5281/zenodo.25560929 (v0.1.1, the version converted to this Palomar package; concept DOI 10.5281/zenodo.25427025).
Responsible human author: Nour Eddine Nouar.
License: Apache License 2.0 (see LICENSE).
Automation disclosure
The formalization was produced with AI-agent assistance under human direction; the exact models, automation level, and review status are declared in formalization.yaml. No independent human peer review of the Lean code is claimed beyond what that file states.
Remaining before submission
Push to a public GitHub repository at a pinned 40-character commit SHA (without Git LFS, submodules, or .lean symlinks), then submit to Palomar — both only on the author's explicit order. (Local unsandboxed lake comparator acceptance passed on 2026-12-26, and fourth_moment.tex MD5 c551cc9e97663f9dc1002d755a505720 was verified byte-for-byte identical to Zenodo 25109588.)
