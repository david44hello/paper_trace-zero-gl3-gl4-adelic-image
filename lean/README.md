<!-- LIVE-LINKS-START -->
**Partial formalization — checked with Lean 4 and lake comparator.**

This is a **partial** Lean 4 formalization (`v4.35.0`, Mathlib `v4.35.0`) from Lean's three standard axioms, with cited external theorems (published results and preprints) and 17 steps of this paper's own proof across §§17–19 passed as explicit typed inputs rather than proved in Lean. It proves the algebraic, group-theoretic, Lie-theoretic, congruence-lifting, and prime-separation cores of Theorem H (Parts A–F) together with a compiled joint-consistency witness. **Partial-scope boundary:** beyond cited external theorems (published results and preprints), `PublishedDichotomyInputs` packages three §17.2 steps of this paper's own proof (Clifford block decomposition, existence of positive natural density, and reduction from strong irreducibility to `SL_n`/orthogonal/symplectic matrix groups), and `PublishedAdelicInputs` packages fourteen §§17.3–19.2 steps of this paper's own proof (unomitted-to-omitted adjoint trace agreement in `chebotarev_adjoint`; simultaneous Lie-ideal construction in `goII_lie_openness`; finite unramified descent, split/unitary residual realization, order-`ℓ` generation, and commutator containment in `integral_model_props`; polynomial map `(18.1)` / affine Bézout bound and uniform ambient group-order bound in `bezout_residual_bounds`; congruence-layer identifications, pro-`ℓ` kernel `C_1`, residual adjoint nilpotence, and truncated-logarithm span in `smooth_congruence_filtration`; projective-conjugacy eigenvalue permutations in `semisimple_pgl_eigenvalues`; and compatible split-lattice identification in `split_prime_lattice`).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Type-checks all 46 mapped declarations in `P102_1D` and `TraceZeroAdelic` with no `sorry` or custom axioms (subject to the partial-scope boundary above) | Pass |
| lake Comparator | Checks that the four headline Theorem H declarations in `RegistryChallenge.lean` match `RegistrySolution.lean` (`comparator.json`) | Configured |

**Blog & proof news:** https://mathpreprints.org/u/davegoel/lean/repo/paper_trace-zero-gl3-gl4-adelic-image/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization (Partial): Trace Zero Decides Strong Irreducibility and Full Adelic Image for Non-Self-Dual GL(3) and GL(4)

Theorem numbers as in version 1 of the paper.

The paper link stands on the [front page of this repository](https://github.com/david44hello/paper_trace-zero-gl3-gl4-adelic-image) ( https://doi.org/10.5281/zenodo.25327849 ).

Lean 4 source: https://github.com/david44hello/paper_trace-zero-gl3-gl4-adelic-image/tree/main/lean (checked with Lean 4 and `lake comparator`). **Status: PARTIAL.** This formalization is proved from Lean's three standard axioms with cited external theorems (published results and preprints) and the 17 steps of this paper's own proof listed below passed as explicit typed inputs in `PublishedDichotomyInputs`, `PublishedAdelicInputs`, and `PublishedInputs`, never as Lean axioms.

## Partial Scope & Explicit Assumption Accounting

- **Proved in Lean (given the typed inputs below):**
  - **§17.2 (Parts A–B):** `theorem_H_dichotomy` and `theorem_H_cm_class_number_one`, backed by `Dichotomy.lean` (Jordan derangement, trace-zero block derangement, imprimitivity and open trace-zero coset, member-independence of trace zero, `O_n`/`Sp_4` form preservation, scalar semisimple inertia to adjoint unipotency, characteristic-zero unipotents in `zariskiIdentityComponent`, and solvability of `S_k` for `k ≤ 4`).
  - **§17.3 (Openness):** omission invariance of `K_ad` from unomitted-generator agreement, centerlessness of `PGL_n`, self-normalization of graphs, `Aut(PGL_n)`-invariance of adjoint traces, Frobenius adjoint trace identification, elimination of normalized graphs between distinct embeddings of `K_ad` into `\bar{ℚ}_ℓ`, and the perfect-factor Lie-ideal openness theorem (`Openness.lean` and `Statements.lean`).
  - **§18 (Residual image):** adjoint-to-standard irreducibility, uniqueness of Lie intertwiners, `[sl_n(R), sl_n(R)] = sl_n(R)` (`n ≥ 3`), normalizer of `sl_n(R)`, infinite diagonal-torus adjoint exponent, mod-infinitely-many-primes polynomial divisibility, fiber double-counting, bounded index `< ℓ`, order-`ℓ` containment, and eq. `(18.2)` from the assumed residual-group and Bézout bounds (`ResidualImage.lean` and `Statements.lean`).
  - **§19.1 (Congruence lifting & split-prime lattice):** binomial congruence, first-layer lift `(g^ℓ - 1)/ℓ ≡ log y (mod ℓ)` assuming the congruence chart and residual adjoint nilpotence, higher-layer `ℓ`-th power induction, closedness lift to `P_ℓ^+`, Hensel `n`-th roots of principal units in `ℤ_ℓ`, Steinberg commutators and perfection of `SL_n(ℤ_ℓ)` (`n ≥ 3`), and the split-prime lattice image `SL_n(ℤ_ℓ)` assuming the compatible split-model identification (`CongruenceLift.lean` and `Statements.lean`).
  - **§19.2 (Prime separation & eq. 17.2):** annihilation of the assumed pro-`ℓ` kernel `C_1` in nonabelian simple quotients, embedded `SL_2(𝔽_ℓ)` square-multiplier normalizers in split `PSL_n` and unitary `PSU_n`, square-count and eigenvalue-ratio separation bounds assuming the projective-conjugacy eigenvalue relation, single-factor factoring, and profinite Goursat product surjectivity yielding eq. `(17.2)` (`PrimeSeparation.lean` and `Statements.lean`).
  - **Compiled joint-consistency witness** (`TraceZeroAdelic.Paper.theorem_H_interfaces_jointly_consistent`): exercises natural density `0`, split `SL_3(ℤ_5)` and non-split unitary `PSU_3(𝔽_3)` models, `Sp_4`/`O_3` form preservation, `5`-adic cube roots, and `SL_3(ℤ_5)` Steinberg commutators.
- **Packaged paper-proof bridges remaining as typed hypotheses (`partial` boundary, 17 items):**
  - **§17.2 (`PublishedDichotomyInputs`, 3 items):** (1) Clifford block decomposition when imprimitive (`blggt_proj_component_field`, second clause), (2) existence of positive natural density from a trace-zero coset (`goI_pos_density_of_trace_zero_coset`), and (3) reduction from strong irreducibility to the `SL_n`, orthogonal, or symplectic matrix-group cases (`reductive_rank34_classification`).
  - **§17.3 (`PublishedAdelicInputs`, 2 items):** (4) agreement on unomitted adjoint traces implying agreement on omitted ones (`chebotarev_adjoint`), and (5) construction of the simultaneous Lie ideal with surjective projections and openness criterion (`goII_lie_openness`).
  - **§§18.2–18.4, 19.2 (`integral_model_props` & `bezout_residual_bounds`, 6 items):** (6) finite unramified descent producing smooth reductive integral models (`isModel`), (7) split/unitary residual-group realization (`splitOrUnitary`), (8) generation of `G_u(κ_u)^+` by order-`ℓ` elements (`genOrderL`), (9) commutator containment in `G_u(κ_u)^+` (`commLePlus`), (10) polynomial map `(18.1)` nonsingular locus and affine Bézout fiber bound, and (11) uniform ambient finite-group order bound `O(ℓ^d)` (`bezout_residual_bounds`).
  - **§§18.3, 19.1, 19.2 (`smooth_congruence_filtration`, `semisimple_pgl_eigenvalues`, `split_prime_lattice`, 6 items):** (12) congruence-layer identifications `C_i/C_{i+1} ≃ 𝔤`, (13) pro-`ℓ` property of `C_1`, (14) residual adjoint nilpotence `N^D ≡ 0 (mod ℓ)`, (15) full truncated-logarithm span in `𝔤`, (16) projective-conjugacy eigenvalue normalization and permutation-up-to-scalar relation (`semisimple_pgl_eigenvalues`), and (17) compatible identification of the split integral model and `P_u^+` with the standard `ℤ_ℓ`-lattice representation (`split_prime_lattice`).

Detailed theorem-by-theorem mapping, complete list of cited external theorems, all 17 packaged paper-proof bridges, and minor formulation differences from the printed text: [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How to Verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans every Lean source file for forbidden constructs, builds the library (`P102_1D`, `TraceZeroAdelic`, `RegistrySolution`), and verifies the kernel axioms of every mapped declaration in `CLAIM_MAP.tsv`.
3. To verify all four headline Theorem H declarations in [RegistryChallenge.lean](RegistryChallenge.lean) against [RegistrySolution.lean](RegistrySolution.lean) with `lake comparator`:

       lake --no-cache comparator --config=comparator.json

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [LICENSE](../LICENSE).
