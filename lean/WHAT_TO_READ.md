# What to Read (Partial Formalization of Theorem H)

**Status: PARTIAL FORMALIZATION.** This folder formalizes in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) the foundational automorphic, Galois, monodromy, and adelic projective objects (`P102_1D/*`) and **Theorem H** (§§17–19) of *Trace Zero Decides Strong Irreducibility and Full Adelic Image for Non-Self-Dual GL(3) and GL(4)* (version 1, December 17, 2026; https://doi.org/10.5281/zenodo.25327849), using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom Lean axioms.

Because 17 paper-proof bridges across §§17–19 remain packaged inside the typed input structures `PublishedDichotomyInputs` (3 bridges in §17.2) and `PublishedAdelicInputs` (14 bridges in §§17.3–19.2) alongside cited external theorems rather than proved in Lean, the formalization of Theorem H is honestly classified as **partial**.

What is proved is the Lean statement; comments in the library are short summaries and do not repeat every hypothesis. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps every formalized headline and supporting declaration as well as unformalized remarks.

## 1. Shared Foundational Objects (`P102_1D/`)

1. **[P102_1D/AutomorphicGL.lean](P102_1D/AutomorphicGL.lean):** Adelic `GL_n(𝔸_F)`, Hecke characters (`HeckeChar`), cuspidal and unitary automorphic representations (`IsCuspidalAutomorphicRep`, `IsUnitaryAutomorphicRep`), regular algebraicity (`IsRegularAlgebraic`), spherical Satake parameters (`SatakeAt`), ordinary multipliers (`IsOrdinaryMultiplier`), totally real and CM fields (`IsTotallyRealOrCM`, `IsCMField`).
2. **[P102_1D/GaloisReps.lean](P102_1D/GaloisReps.lean):** Continuous `p`-adic Galois representations (`AlgClGaloisRep`), irreducibility, strong irreducibility, semisimplicity, decomposition and inertia groups, geometric Frobenius (`IsGeomFrobenius`), attached automorphic members (`IsAttachedMember`), Fontaine period rings (`TiltRing`, `CanonicalBdR`, `CanonicalBcris`, `CanonicalLocalFontaineData`), covariant admissibility (`IsDeRhamAt`, `IsCrystallineAt`), nonparallel labelled Hodge–Tate weights (`HasLabelledHodgeTateWeightsAt`, isolating each local embedding `τ : F_v →ₐ[ℚ_p] \bar{ℚ}_p` via `(F_v ⊗_{ℚ_p} E) →ₐ[ℚ_p] \bar{ℚ}_p`), and weakly compatible systems (`WeaklyCompatibleSystem`).
3. **[P102_1D/MonodromyAndLie.lean](P102_1D/MonodromyAndLie.lean):** Zariski algebraic monodromy groups (`algebraicMonodromyGroup`), Zariski identity component (`zariskiIdentityComponent`), connected derived monodromy (`connectedDerivedMonodromy`), `SLSubgroup`, `OSubgroup`, and the adjoint representation `adjointGL`.
4. **[P102_1D/AdelicProjectiveImage.lean](P102_1D/AdelicProjectiveImage.lean):** Natural place density (`HasPlaceDensity`), good trace-zero places (`IsGoodTraceZeroPlace`), scalar semisimple inertia (`HasScalarSemisimpleInertiaAt`), induction from a proper open subgroup of index dividing `n` (`IsInducedFromProperOpenSubgroup`), adjoint trace field `K_ad = ℚ(a_v : v good)` (`adjointTraceField`, eq. `(17.1)`), `Aut(PGL_n) = PGL_n ⋊ {1, τ}` (`AutPGL`), local `K_u`-forms (`PGLForm`), smooth reductive integral models (`IntegralPGLModel`), `P_u^+` (`IntegralPGLModel.PuPlus`), closed commutator subgroup `Δ_F` (`closedCommutatorSubgroup`), simultaneous adelic projective image (`simultaneousCommutatorProjImage`), complete splitting (`SplitsCompletelyIn`), and concrete compiled split `SL_3(ℤ_5)` and non-split unitary `PSU_3(𝔽_3)` witnesses.

## 2. Headline Declarations in `RegistryChallenge.lean`

All four headline declarations live in [TraceZeroAdelic/Paper/Statements.lean](TraceZeroAdelic/Paper/Statements.lean) (exposed in [RegistryChallenge.lean](RegistryChallenge.lean) against [RegistrySolution.lean](RegistrySolution.lean)):

- **`TraceZeroAdelic.Paper.theorem_H_dichotomy`** (Theorem H Part A, §17.2 — **partial**): proves `Xor (TheoremHAlt1 π) (TheoremHAlt2 π)` given `PublishedDichotomyInputs` (cited external theorems plus the 3 §17.2 packaged bridges in Section 4 below).
- **`TraceZeroAdelic.Paper.theorem_H_cm_class_number_one`** (Theorem H Part B, §17.2 — **partial**): proves that for a CM field of class number `1` with `HasScalarSemisimpleInertiaEverywhere π`, `TheoremHAlt2 π` holds given `PublishedDichotomyInputs`.
- **`TraceZeroAdelic.Paper.theorem_H_adelic`** (Theorem H Parts C–F, §§17.3, 18, 19 — **partial**): proves omission invariance of `K_ad`, simultaneous openness at every prime `ℓ`, residual commutator image eq. `(18.2)`, simultaneous adelic projective commutator image eq. `(17.2)`, and split-prime standard `ℤ_ℓ`-lattice image `SL_n(ℤ_ℓ)` given `PublishedAdelicInputs` (cited external theorems plus the 14 §§17.3–19.2 packaged bridges in Section 4 below).
- **`TraceZeroAdelic.Paper.theorem_H`** (Master Theorem H, §17.1 — **partial**): combines Parts (A), (B), and (C)–(F) into `TheoremHConclusion π` under `PublishedInputs`.

## 3. Standalone Unconditional Cores Proved Across §§17–19

- **§17.2 ([TraceZeroAdelic/Proofs/Dichotomy.lean](TraceZeroAdelic/Proofs/Dichotomy.lean)):** Jordan's derangement lemma, trace-zero block derangement, imprimitivity and open trace-zero coset, member-independence of trace zero, bilinear form preservation for `O_n` and `Sp_4`, scalar semisimple inertia `⇒` adjoint unipotency, characteristic-zero unipotents lie in `zariskiIdentityComponent` via one-parameter polynomial curve, and solvability of `S_k` for `k ≤ 4`.
- **§17.3 ([TraceZeroAdelic/Proofs/Openness.lean](TraceZeroAdelic/Proofs/Openness.lean) & [TraceZeroAdelic/Paper/Statements.lean](TraceZeroAdelic/Paper/Statements.lean)):** omission invariance of `K_ad` from unomitted-generator agreement (`adjointTraceField_omission_invariant`), centerlessness of `PGL_n(K)` (`center_pgl_eq_bot`), self-normalization of graphs (`graph_self_normalizing_of_center_eq_bot`), `Aut(PGL_n)`-invariance of adjoint traces (`pglAdjointTrace_actPGL`), Frobenius adjoint trace identification (`pglAdjointTrace_of_charpoly_scaled_prod`, `pglAdjointTrace_proj_frob_eq`), elimination of normalized graphs between distinct embeddings of `K_ad` into `\bar{ℚ}_ℓ` (`exists_unomitted_generator_ne_of_algHom_ne`, `no_graph_of_adjoint_trace_ne`, `no_graph_between_distinct_embeddings`), and the perfect-factor Lie-ideal openness theorem (`lie_ideal_eq_top_of_surj_perfect_factors`).
- **§18 ([TraceZeroAdelic/Proofs/ResidualImage.lean](TraceZeroAdelic/Proofs/ResidualImage.lean)):** adjoint-to-standard irreducibility, uniqueness of Lie intertwiners, `[sl_n(R), sl_n(R)] = sl_n(R)` (`n ≥ 3`), normalizer of `sl_n(R)` normalizes `M_n(R)`, infinite adjoint exponent on the diagonal torus, polynomial divisibility modulo infinitely many primes, fiber double-counting, bounded index `< ℓ`, order-`ℓ` containment, and eq. `(18.2)` from the assumed residual-group and Bézout bounds.
- **§19.1 ([TraceZeroAdelic/Proofs/CongruenceLift.lean](TraceZeroAdelic/Proofs/CongruenceLift.lean)):** binomial congruence `C(ℓ, j)/ℓ ≡ (-1)^{j-1}/j (mod ℓ)`, first-layer lift `(g^ℓ - 1)/ℓ ≡ log y (mod ℓ)` from the congruence chart and residual adjoint nilpotence, higher-layer `ℓ`-th power induction, closedness lift to `P_ℓ^+`, Hensel `n`-th roots of principal units in `ℤ_ℓ`, Steinberg commutator generation and perfection of `SL_n(ℤ_ℓ)` (`n ≥ 3`), and the split-prime lattice image `SL_n(ℤ_ℓ)` from the compatible split-model identification.
- **§19.2 ([TraceZeroAdelic/Proofs/PrimeSeparation.lean](TraceZeroAdelic/Proofs/PrimeSeparation.lean)):** annihilation of an assumed pro-`ℓ` normal subgroup in nonabelian simple quotients, embedded `SL_2(𝔽_ℓ)` square-multiplier normalizers in both split `PSL_n` and unitary `PSU_n`, square-count and eigenvalue-ratio separation bounds from the projective-conjugacy eigenvalue relation, single-factor factoring of nonabelian simple quotients, and profinite Goursat product surjectivity.

## 4. Complete List of Packaged Paper-Proof Bridges (17 Items — Why This Release Is Partial)

All 17 paper-proof steps packaged in [TraceZeroAdelic/Defs/TheoremHDefs.lean](TraceZeroAdelic/Defs/TheoremHDefs.lean) rather than proved in Lean:

### In `PublishedDichotomyInputs` (§17.2, 3 items)
1. **`blggt_proj_component_field` (second clause, §17.2):** Clifford-theory block decomposition over `N_proj` when a member is not strongly irreducible.
2. **`goI_pos_density_of_trace_zero_coset` (§17.2):** existence of the positive natural density of good trace-zero places from an open trace-zero coset.
3. **`reductive_rank34_classification` (§17.2):** reduction from strong irreducibility to the special linear, orthogonal, or symplectic matrix-group cases.

### In `PublishedAdelicInputs` (§§17.3, 18, 19, 14 items)
4. **`chebotarev_adjoint` (§17.3):** agreement on unomitted adjoint trace generators implies agreement on omitted generators (Lean then proves field equality `K_0 = K`).
5. **`goII_lie_openness` (§17.3):** construction of the simultaneous `ℚ_ℓ`-Lie ideal `M` with surjective projections onto perfect local Lie algebras and the openness criterion `M = ⊤ → IsOpen` (Lean proves distinct-embedding non-graph elimination and `M = ⊤`).
6. **`integral_model_props.isModel` (§18.2):** finite unramified descent producing smooth reductive integral models `M_u / 𝓞_u` realizing `G_u`.
7. **`integral_model_props.splitOrUnitary` (§§18.2, 19.2):** split or unitary residual-group realization (including Hermitian matrices for the unitary case).
8. **`integral_model_props.genOrderL` (§18.4):** generation of each residual plus subgroup `G_u(κ_u)^+` by its elements of order `ℓ`.
9. **`integral_model_props.commLePlus` (§18.4):** commutator containment `[G_u(κ_u), G_u(κ_u)] ≤ G_u(κ_u)^+`.
10. **`bezout_residual_bounds` (first conjunct, §18.4):** construction of the polynomial map `(18.1)` with nonsingular Jacobian locus `≥ ℓ^d - C_jac ℓ^{d-1}` and affine Bézout fiber bound `≤ B^d`.
11. **`bezout_residual_bounds` (second conjunct, §18.4):** uniform ambient finite-group order bound `|∏_{u | ℓ} G_u(κ_u)| ≤ C_ord ℓ^d`.
12. **`smooth_congruence_filtration` — layer identifications (§19.1):** additive isomorphism `C_i / C_{i+1} ≃ 𝔤` sending `1 + ℓ^i X ↦ modL X`.
13. **`smooth_congruence_filtration` — pro-`ℓ` property of `C_1` (§§19.1–19.2):** every continuous finite quotient of `C_1` is an `ℓ`-group.
14. **`smooth_congruence_filtration` — residual adjoint nilpotence (§19.1):** `((ρ_adj g) - 1)^{n^2 - 1} ≡ 0 (mod ℓ)` for lifts of residual order-`ℓ` elements.
15. **`smooth_congruence_filtration` — truncated-logarithm span (§18.3):** residual order divisibility by `ℓ`, multiplicity one over `\bar{𝔽}_ℓ`, and full `𝔽_ℓ`-span of truncated logarithms of residual order-`ℓ` unipotents in `𝔤`.
16. **`semisimple_pgl_eigenvalues` (§19.2):** projective-conjugacy eigenvalue normalization and permutation-up-to-scalar relation for prime-order `ℓ` elements in `PGL_n(\bar{𝔽}_r)` (`r ≠ ℓ`).
17. **`split_prime_lattice` (§§18.1, 18.2, 19.1):** compatible identification of the split integral projective model `M_u` and `P_u^+` with `splitIntegralPGLModel ℤ_[ℓ] n` and a standard lattice representation `ρ_lat`.

## 5. Cited External Theorems (Published Results and Preprints) Passed as Typed Hypotheses

Alongside the 17 packaged paper-proof bridges above, the remaining fields of `PublishedDichotomyInputs`, `PublishedAdelicInputs`, and `PublishedInputs` encode cited external theorems (published results and preprints) and standard textbook results:

- **`[GoI]`** (D. Goel, *Exterior Cubes Break the Rank-Six Galois Irreducibility Barrier*): `goI_exists_member` (§1), `goI_irred` (Lemma 3.1 & Cor. 3.3), `goI_form_gives_ordinary_multiplier` (§2.2), and residual adjoint irreducibility input (§9.3).
- **`[GoII]`** (D. Goel, *One Symplectic Member Forces Strong Irreducibility at Almost Every Prime in Rank Six*): `goII_zero_density_of_strongly_irred` (§12.3) and `[GoII, §13.1]` background for `goII_lie_openness`.
- **`[BLGGT]`** (Barnet-Lamb–Gee–Geraghty–Taylor, *Ann. of Math.* 179, 2014): `blggt_proj_component_field` first clause (Lemma 5.3.1(1)), Galois coefficient field `E / ℚ` and realizations inducing `u | ℓ` (Lemma 5.3.1(3)).
- **`[Pi]`** (Pink, *J. Algebra* 206, 1998): `G_u`, `proj_u`, `pink_realizes_open` (Prop. 0.6(a) & Thm. 0.7).
- **`[Hu]`** (Hui, arXiv:2208.04002v2, 2023), **`[La]`** (Lang, *Amer. J. Math.* 78, 1956), **`[BCGNT]`** (Boxer–Calegari–Gee–Newton–Thorne, arXiv:2309.15880v3, 2025), **`[Jo]`** (Collins / Jordan, *J. Group Theory* 10, 2007): external inputs to `integral_model_props` and `bezout_residual_bounds`.
- **Standard textbook results:** Clozel rationality (`PublishedInputs.adelic`), Neukirch Ch. I §9 Prop. 9.4 existence of geometric Frobenius lifts (`neukirch_exists_frob`), Class Field Theory / Hilbert class field (`cft_cm_class_number_one`), and Bass–Milnor elementary generation of `SL_n(ℤ_ℓ)` (`sl_transvection_gen_padicInt`).

## 6. Differences from the Printed Text

1. **`HasScalarSemisimpleInertiaEverywhere` vs `[Va]` (Varma):** The printed paper states that the finite semisimple Weil inertia of `π` is scalar at every finite place and invokes `[Va]` (Varma, *Forum Math. Sigma* 12, 2024, Theorem (1ss)) in §17.2 to transfer this condition to an attached Galois member `ρ` at a coefficient prime away from the residue characteristic of `v`. In Lean (`TraceZeroAdelic/Defs/TheoremHDefs.lean`), `HasScalarSemisimpleInertiaEverywhere` is stated directly on an attached Galois member `ρ` at a coefficient prime `p` with `(p : 𝓞 F) ∉ v.asIdeal`, absorbing `[Va]` into the hypothesis formulation.
2. **`PublishedAdelicInputs.split_prime_lattice`:** Packages the §§18.1, 18.2, 19.1 compatible identification of `M_u` and `P_u^+` with `splitIntegralPGLModel ℤ_[ℓ] n` and a standard `ℤ_ℓ`-lattice representation `ρ_lat` (listed as item 17 in Section 4 above); from this identification, Lean proves Hensel `n`-th root extraction of principal units, Steinberg commutator generation and perfection of `SL_n(ℤ_ℓ)`, and central-scalar absorption (`adelic_split_lattice` / `split_prime_commutator_eq_SL`).
3. **Unformalized remarks:** The rank-5 extension remark and literature comparisons (`[ShT]`, `[Sv]`, `[KKW]`) following Theorem H in §17.1 are remarks rather than numbered theorems and are not formalized.

## 7. How This Release Was Checked

- `bash scripts/check.sh` verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans every `.lean` file for forbidden constructs, runs `lake --no-cache build`, and checks the kernel axioms of every mapped declaration in `CLAIM_MAP.tsv`.
- `lake env lean PrintAxioms.lean` prints the kernel axioms of all four headline Theorem H declarations and the compiled joint-consistency witness.
- `lake --no-cache comparator --config=comparator.json` verifies [RegistryChallenge.lean](RegistryChallenge.lean) against [RegistrySolution.lean](RegistrySolution.lean) (NanoDa enabled).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [LICENSE](../LICENSE).
