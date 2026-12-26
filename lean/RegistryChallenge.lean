-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TraceZeroAdelic.Defs.TheoremHDefs

/-!
# Comparator Challenge: Theorem H (Partial Formalization)

States the four headline Theorem H declarations of *Trace Zero Decides Strong Irreducibility and
Full Adelic Image for Non-Self-Dual GL(3) and GL(4)* (version 1, §§17–19) on the foundational
automorphic, Galois, monodromy, and adelic projective objects (`P102_1D.*` and
`TraceZeroAdelic.Defs.TheoremHDefs`), with proofs left open for verification against
`RegistrySolution` by `lake comparator`.

**Partial formalization notice (complete list of packaged paper-proof bridges):**
Beyond cited external theorems (published results and preprints), the input structures
`PublishedDichotomyInputs`, `PublishedAdelicInputs`, and `PublishedInputs` package 17 steps of this
paper's own proof across §§17–19:
- In `PublishedDichotomyInputs` (§17.2): (1) Clifford block decomposition when imprimitive
  (`blggt_proj_component_field`, second clause), (2) existence of positive natural density from a
  trace-zero coset (`goI_pos_density_of_trace_zero_coset`), and (3) reduction from strong
  irreducibility to the `SL_n`, orthogonal, or symplectic matrix-group cases
  (`reductive_rank34_classification`).
- In `PublishedAdelicInputs` (§§17.3, 18, 19): (4) agreement on unomitted adjoint traces implying
  agreement on omitted ones (`chebotarev_adjoint`), (5) simultaneous Lie-ideal construction with
  surjective projections and openness criterion (`goII_lie_openness`), (6) finite unramified
  descent, split/unitary residual realization, order-`ℓ` generation, and commutator containment in
  the residual plus subgroup (`integral_model_props`: `isModel`, `splitOrUnitary`, `genOrderL`,
  `commLePlus`), (7) polynomial-map `(18.1)` nonsingular locus / affine Bézout fiber bound and
  uniform ambient group-order bound (`bezout_residual_bounds`), (8) congruence-layer identifications
  `C_i/C_{i+1} ≃ 𝔤`, pro-`ℓ` property of `C_1`, residual adjoint nilpotence `N^D ≡ 0 (mod ℓ)`, and
  full truncated-logarithm span in `𝔤` (`smooth_congruence_filtration`), (9) projective-conjugacy
  eigenvalue normalization and permutation-up-to-scalar relation (`semisimple_pgl_eigenvalues`),
  and (10) compatible identification of the split integral model and `P_u^+` with the standard
  `ℤ_ℓ`-lattice representation (`split_prime_lattice`).
-/

public section

open NumberField P102_1D.Automorphic P102_1D.AdelicProjective TraceZeroAdelic.Defs

namespace TraceZeroAdelic.Paper

/-- **Theorem H, Part (A) (§17.2 — Zero-trace dichotomy and connected derived group `SL_n`, partial):**
For a regular algebraic cuspidal automorphic representation `π` of `GL_n(𝔸_F)` (`n = 3` or `4`)
over a totally real or CM field `F` without an ordinary multiplier, given `PublishedDichotomyInputs`
(cited external theorems plus the three §17.2 packaged paper bridges noted above), exactly one of
`TheoremHAlt1 π` or `TheoremHAlt2 π` holds. -/
theorem theorem_H_dichotomy
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : NonSelfDualRank34Cusp F n)
    (pub : PublishedDichotomyInputs F n π) :
    Xor (TheoremHAlt1 π) (TheoremHAlt2 π) := by
  sorry

/-- **Theorem H, Part (B) (§17.2 — CM class-number-one criterion, partial):**
If `F` is a CM field of class number `1` and the finite semisimple Weil inertia of `π` is scalar
at every finite place (tested on an attached Galois member away from the residue characteristic),
then `TheoremHAlt2 π` holds given `PublishedDichotomyInputs`. -/
theorem theorem_H_cm_class_number_one
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : NonSelfDualRank34Cusp F n)
    (pub : PublishedDichotomyInputs F n π)
    (hcm : P102_1D.Automorphic.IsCMField F)
    (hcl : NumberField.classNumber F = 1)
    (hinert : HasScalarSemisimpleInertiaEverywhere π) :
    TheoremHAlt2 π := by
  sorry

/-- **Theorem H, Parts (C)–(F) (§17.3, §18, §19 — Adelic projective image, partial):**
Under `PublishedAdelicInputs` (cited external theorems plus the §§17.3, 18, 19 packaged paper
bridges listed in the header), proves omission invariance of `K_ad`, simultaneous openness at
every prime `ℓ`, integral models outside finite `S_bad` with residual commutator image eq. (18.2),
simultaneous adelic projective commutator image eq. (17.2), and split-prime standard `ℤ_ℓ`-lattice
image `SL_n(ℤ_ℓ)`. -/
theorem theorem_H_adelic
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : NonSelfDualRank34Cusp F n)
    [hfinK : FiniteDimensional ℚ (adjointTraceField F n π.V_R π.W_R)]
    (pubA : letI : NumberField (adjointTraceField F n π.V_R π.W_R) := ⟨⟩
      PublishedAdelicInputs F n π (adjointTraceField F n π.V_R π.W_R)) :
    letI : NumberField (adjointTraceField F n π.V_R π.W_R) := ⟨⟩
    TheoremHAdelicConclusionOver π (adjointTraceField F n π.V_R π.W_R) := by
  sorry

/-- **Master Theorem H (§17.1 — Combined Parts (A)–(F), partial):**
Combines Parts (A), (B), and (C)–(F) of Theorem H into `TheoremHConclusion π` under
`PublishedInputs` (combining `PublishedDichotomyInputs`, Clozel rationality, and
`PublishedAdelicInputs`, including all packaged paper-proof bridges listed in the header). -/
theorem theorem_H
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : NonSelfDualRank34Cusp F n)
    (pub : PublishedInputs F n π) :
    TheoremHConclusion π := by
  sorry

end TraceZeroAdelic.Paper
