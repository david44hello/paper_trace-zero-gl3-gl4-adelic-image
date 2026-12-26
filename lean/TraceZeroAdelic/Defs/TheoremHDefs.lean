-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.AdelicProjectiveImage
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TraceZeroAdelic.Proofs.Dichotomy
public import TraceZeroAdelic.Proofs.Openness
public import TraceZeroAdelic.Proofs.ResidualImage
public import TraceZeroAdelic.Proofs.CongruenceLift
public import TraceZeroAdelic.Proofs.PrimeSeparation

@[expose] public section

/-!
# Definitions, Cited External Inputs, and Theorem H Conclusion (the paper)

All definitions used in `TraceZeroAdelic/Paper/Statements.lean` live in `P102_1D.*` and this single
module:
1. `NonSelfDualRank34Cusp`, `goodTraceZeroPlaces`, `HasScalarSemisimpleInertiaEverywhere`:
   standing hypotheses of Theorem H.
2. `RetainedPrime`, `PlacesAbove`, `RetainedPlace`, `finite_placesAbove`, `adjointGLFin`,
   `unitarySubgroupSL`: canonical index types, `Fin`-indexed adjoint representation, and unitary
   subgroups.
3. `InducesAdjointPlace`, `RealizesProjectiveRep`, `IsIntegralModelOf`,
   `RealizesStandardLatticeRep`: binding interfaces tying local `K_u`-forms `G_u`, smooth
   reductive integral models `M_u`, and split-prime standard `ℤ_ℓ`-lattices directly to the
   attached Galois representations `ρ_u`.
4. `TheoremHAlt1`, `TheoremHAlt2`, `TheoremHAdelicConclusion`, `TheoremHConclusion`: the exact
   6-part conclusion of Theorem H (Parts (A)–(F), including eq. (17.1), eq. (18.2), eq. (17.2),
   and the split-prime `SL_n(ℤ_ℓ)` lattice image).
5. `PublishedDichotomyInputs`, `PublishedAdelicInputs`, and `PublishedInputs`: typed interfaces
   combining cited external theorems (published results and preprints) with the explicitly
   documented packaged paper-proof bridges across §§17–19 (partial formalization; see
   `lean/README.md` and `lean/WHAT_TO_READ.md`). -/

noncomputable section

open Matrix Finset IsDedekindDomain NumberField P102_1D.Automorphic P102_1D.Galois P102_1D.Monodromy
  P102_1D.AdelicProjective
open scoped MatrixGroups TraceZeroAdelic.Openness

namespace TraceZeroAdelic.Defs

/-! ### 1. Standing Hypothesis on the Automorphic Representation `π` -/

/-- A regular algebraic cuspidal automorphic representation `π` of rank `n = 3` or `4` over a
totally real or CM field `F`, with unitary normalization `(V_R, W_R)` and real shift `t`,
without an ordinary multiplier (the paper, Theorem H). -/
structure NonSelfDualRank34Cusp (F : Type) [Field F] [NumberField F] (n : ℕ) where
  rank_three_or_four : n = 3 ∨ n = 4
  field_tr_or_cm : IsTotallyRealOrCM F
  V_R : Submodule ℂ (AdelicGL F n → ℂ)
  W_R : Submodule ℂ (AdelicGL F n → ℂ)
  shift : ℝ
  isCuspidal : IsCuspidalAutomorphicRep F n V_R W_R
  isUnitary : IsUnitaryAutomorphicRep F n V_R W_R
  isRegularAlgebraic : IsRegularAlgebraic F n V_R W_R
  no_ordinary_multiplier : ¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F n V_R W_R d

/-- The set of good places of `F` where the Frobenius trace of `π` vanishes. -/
def goodTraceZeroPlaces {F : Type} [Field F] [NumberField F] {n : ℕ}
    (π : NonSelfDualRank34Cusp F n) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v : HeightOneSpectrum (𝓞 F) | IsGoodTraceZeroPlace F n π.V_R π.W_R v}

/-- Scalar semisimple Weil inertia at every finite place `v` of `F`, tested at a coefficient prime
`p` away from the residue characteristic of `v` (`(p : 𝓞 F) ∉ v.asIdeal`). -/
def HasScalarSemisimpleInertiaEverywhere {F : Type} [Field F] [NumberField F] {n : ℕ}
    (π : NonSelfDualRank34Cusp F n) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F),
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (ρ : AlgClGaloisRep F p n),
      ((p : 𝓞 F) ∉ v.asIdeal) ∧
      IsAttachedMember F n π.V_R π.W_R π.shift p ι ρ ∧
      HasScalarSemisimpleInertiaAt ρ v

/-! ### 2. Index Types for Places Above `ℓ`, Retained Primes, `adjointGLFin`, and `unitarySubgroupSL` -/

/-- Rational primes `ℓ` retained outside a finite exceptional set `S`. -/
abbrev RetainedPrime (S : Finset ℕ) : Type :=
  {ℓ : ℕ // ℓ.Prime ∧ ℓ ∉ S}

instance instFactPrimeRetained {S : Finset ℕ} (ℓ : RetainedPrime S) : Fact ℓ.1.Prime :=
  ⟨ℓ.2.1⟩

/-- Finite places `u` of a number field `K` lying above a rational prime `ℓ`. -/
abbrev PlacesAbove (K : Type) [Field K] [NumberField K] (ℓ : ℕ) : Type :=
  {u : HeightOneSpectrum (𝓞 K) // (ℓ : 𝓞 K) ∈ u.asIdeal}

/-- All finite places `u | ℓ` of `K` lying over retained primes `ℓ ∉ S`. -/
abbrev RetainedPlace (K : Type) [Field K] [NumberField K] (S : Finset ℕ) : Type :=
  Σ ℓ : RetainedPrime S, PlacesAbove K ℓ.1

/-- `PlacesAbove K ℓ` is finite for every prime `ℓ` in a number field `K` (only finitely many
prime ideals divide the nonzero principal ideal `(ℓ)` in the Dedekind domain `𝓞 K`). -/
theorem finite_placesAbove (K : Type) [Field K] [NumberField K]
    (ℓ : ℕ) [Fact ℓ.Prime] : Finite (PlacesAbove K ℓ) := by
  classical
  have hℓne : (ℓ : 𝓞 K) ≠ 0 := by
    exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have hIdeal_ne : Ideal.span {(ℓ : 𝓞 K)} ≠ ⊥ := by
    intro h
    apply hℓne
    have hmem : (ℓ : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := h ▸ Ideal.subset_span (Set.mem_singleton _)
    exact Ideal.mem_bot.mp hmem
  let S : Finset (Ideal (𝓞 K)) :=
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(ℓ : 𝓞 K)})).toFinset
  refine Finite.of_injective (fun u : PlacesAbove K ℓ =>
    (⟨u.1.asIdeal, ?_⟩ : S)) (fun u₁ u₂ h => Subtype.ext (HeightOneSpectrum.ext (congr_arg Subtype.val h)))
  have hdvd : u.1.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact u.2
  have hirr : Irreducible u.1.asIdeal :=
    (Ideal.prime_of_isPrime u.1.ne_bot u.1.isPrime).irreducible
  rcases UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hIdeal_ne hirr hdvd with
    ⟨q, hqmem, hqass⟩
  have hqeq : q = u.1.asIdeal := by
    rcases hqass with ⟨e, he⟩
    have hetop : (e : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp e.isUnit
    have he1 : (e : Ideal (𝓞 K)) = 1 := hetop.trans Ideal.one_eq_top.symm
    rw [he1, mul_one] at he
    exact he.symm
  rw [← hqeq]
  exact Multiset.mem_toFinset.mpr hqmem

private lemma matrix_reindex_one {α β R : Type*} [DecidableEq α] [DecidableEq β]
    [Zero R] [One R] (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α R) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma matrix_reindex_mul {α β R : Type*} [Fintype α] [Fintype β]
    [Mul R] [AddCommMonoid R] (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm (fun k => A (e.symm i) k * B k (e.symm j))).symm

/-- Reindexing of `adjointGL : GL (Fin n) K →* GL (SlIndex n) K` to `GL (Fin D) K`
(with `D = Fintype.card (SlIndex n)`) so it composes directly with `algebraicMonodromyGroup`. -/
def adjointGLFin {n : ℕ} [NeZero n] {R : Type*} [CommRing R] :
    GL (Fin n) R →* GL (Fin (Fintype.card (SlIndex n))) R :=
  let e : SlIndex n ≃ Fin (Fintype.card (SlIndex n)) := Fintype.equivFin (SlIndex n)
  let reidx : GL (SlIndex n) R →* GL (Fin (Fintype.card (SlIndex n))) R :=
    { toFun := fun g =>
        ⟨Matrix.reindex e e g.val, Matrix.reindex e e (g⁻¹ : GL (SlIndex n) R).val,
          by rw [← matrix_reindex_mul, Units.mul_inv, matrix_reindex_one],
          by rw [← matrix_reindex_mul, Units.inv_mul, matrix_reindex_one]⟩
      map_one' := by apply Units.ext; exact matrix_reindex_one e
      map_mul' := fun a b => by apply Units.ext; exact matrix_reindex_mul e a.val b.val }
  reidx.comp adjointGL

theorem adjointGLFin_sub_one_pow {n m : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (g : GL (Fin n) R)
    (h : ((adjointGL g).val - (1 : Matrix (SlIndex n) (SlIndex n) R)) ^ m = 0) :
    ((adjointGLFin g).val -
      (1 : Matrix (Fin (Fintype.card (SlIndex n))) (Fin (Fintype.card (SlIndex n))) R)) ^ m = 0 := by
  let e : SlIndex n ≃ Fin (Fintype.card (SlIndex n)) := Fintype.equivFin (SlIndex n)
  let f : Matrix (SlIndex n) (SlIndex n) R →+*
      Matrix (Fin (Fintype.card (SlIndex n))) (Fin (Fintype.card (SlIndex n))) R :=
    { toFun := Matrix.reindex e e
      map_one' := matrix_reindex_one e
      map_mul' := matrix_reindex_mul e
      map_zero' := by ext i j; simp [Matrix.reindex_apply]
      map_add' := fun A B => by ext i j; simp [Matrix.reindex_apply] }
  have heq : (adjointGLFin g).val - 1 = f ((adjointGL g).val - 1) := by
    rw [map_sub, map_one]; rfl
  rw [heq, ← map_pow, h, map_zero]

/-- Special unitary subgroup `SU(H) = {g ∈ SL_n(κ₂) | (σ g)ᵀ H g = H}` attached to an
involution `σ : κ₂ ≃+* κ₂` and a Hermitian matrix `H`. -/
def unitarySubgroupSL {n : ℕ} {κ₂ : Type*} [Field κ₂]
    (σ : κ₂ ≃+* κ₂) (H : Matrix (Fin n) (Fin n) κ₂) : Subgroup (SL(n, κ₂)) where
  carrier := {g | (g.1.map σ.toRingHom).transpose * H * g.1 = H}
  one_mem' := by
    change ((1 : Matrix (Fin n) (Fin n) κ₂).map σ.toRingHom).transpose * H * 1 = H
    have h1 : (1 : Matrix (Fin n) (Fin n) κ₂).map σ.toRingHom = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  mul_mem' {a b} ha hb := by
    change (((a * b : SL(n, κ₂)).1).map σ.toRingHom).transpose * H * (a * b : SL(n, κ₂)).1 = H
    have hmul : ((a * b : SL(n, κ₂)).1).map σ.toRingHom =
        a.1.map σ.toRingHom * b.1.map σ.toRingHom := by
      simp [Matrix.map_mul]
    rw [hmul, Matrix.transpose_mul]
    calc (b.1.map σ.toRingHom)ᵀ * (a.1.map σ.toRingHom)ᵀ * H * (a.1 * b.1)
        = (b.1.map σ.toRingHom)ᵀ * ((a.1.map σ.toRingHom)ᵀ * H * a.1) * b.1 := by
            simp only [Matrix.mul_assoc]
      _ = (b.1.map σ.toRingHom)ᵀ * H * b.1 := by rw [ha]
      _ = H := hb
  inv_mem' {a} ha := by
    change (((a⁻¹ : SL(n, κ₂)).1).map σ.toRingHom).transpose * H * (a⁻¹ : SL(n, κ₂)).1 = H
    have hmul_id : (a.1.map σ.toRingHom) * ((a⁻¹ : SL(n, κ₂)).1.map σ.toRingHom) = 1 := by
      rw [← Matrix.map_mul]
      have h1 : a.1 * (a⁻¹ : SL(n, κ₂)).1 = 1 := congr_arg Subtype.val (mul_inv_cancel a)
      rw [h1]; ext i j; simp [Matrix.one_apply]
    have htr_id : ((a⁻¹ : SL(n, κ₂)).1.map σ.toRingHom)ᵀ * (a.1.map σ.toRingHom)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hmul_id, Matrix.transpose_one]
    have ha_inv : a.1 * (a⁻¹ : SL(n, κ₂)).1 = 1 := congr_arg Subtype.val (mul_inv_cancel a)
    calc ((a⁻¹ : SL(n, κ₂)).1.map σ.toRingHom)ᵀ * H * (a⁻¹ : SL(n, κ₂)).1
        = ((a⁻¹ : SL(n, κ₂)).1.map σ.toRingHom)ᵀ * ((a.1.map σ.toRingHom)ᵀ * H * a.1) *
            (a⁻¹ : SL(n, κ₂)).1 := by rw [ha]
      _ = (((a⁻¹ : SL(n, κ₂)).1.map σ.toRingHom)ᵀ * (a.1.map σ.toRingHom)ᵀ) * H *
            (a.1 * (a⁻¹ : SL(n, κ₂)).1) := by simp only [Matrix.mul_assoc]
      _ = 1 * H * 1 := by rw [htr_id, ha_inv]
      _ = H := by rw [Matrix.one_mul, Matrix.mul_one]

/-! ### 3. Binding Local Forms `G_u`, Integral Models `M_u`, and Split-Prime Lattices to `ρ_u` -/

/-- A coefficient isomorphism `ι : \bar{ℚ}_ℓ ≃+* ℂ` induces a finite place `u` of the adjoint
trace field `K` (over `ℓ`), witnessed by a field embedding `emb_u : K_u →+* \bar{ℚ}_ℓ`
compatible with `ι.symm` on `K ⊆ ℂ`. -/
def InducesAdjointPlace (K : IntermediateField ℚ ℂ) [NumberField K]
    (ℓ : ℕ) [Fact ℓ.Prime] (u : HeightOneSpectrum (𝓞 K))
    (ι : AlgebraicClosure ℚ_[ℓ] ≃+* ℂ) : Prop :=
  ((ℓ : 𝓞 K) ∈ u.asIdeal) ∧
    ∃ emb_u : u.adicCompletion K →+* AlgebraicClosure ℚ_[ℓ],
      ∀ x : K, emb_u (algebraMap K (u.adicCompletion K) x) = ι.symm (x : ℂ)

/-- A continuous homomorphism `proj_u : AbsGal F →* G_u.points` (into the `K_u`-points of a
`K_u`-form `G_u` of `PGL_n`) genuinely realizes `ProjGenLinGroup.mk ∘ ρ_u.toGL` over `\bar{ℚ}_ℓ`. -/
def RealizesProjectiveRep {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (ℓ : ℕ) [Fact ℓ.Prime] (u : HeightOneSpectrum (𝓞 K))
    (ι_u : AlgebraicClosure ℚ_[ℓ] ≃+* ℂ) (ρ_u : AlgClGaloisRep F ℓ n)
    (G_u : PGLForm (u.adicCompletion K) n)
    (proj_u : AbsGal F →* G_u.points) : Prop :=
  letI : TopologicalSpace G_u.points := G_u.pointsTopology
  Continuous proj_u ∧
    ∃ (emb : G_u.splitField →+* AlgebraicClosure ℚ_[ℓ])
      (α : AutPGL n (AlgebraicClosure ℚ_[ℓ])),
      (∀ x : K, emb (algebraMap (u.adicCompletion K) G_u.splitField
        (algebraMap K (u.adicCompletion K) x)) = ι_u.symm (x : ℂ)) ∧
      ∀ g : AbsGal F,
        actPGL α (mapPGL emb (proj_u g).1) = Matrix.ProjGenLinGroup.mk (ρ_u.toGL g)

/-- A smooth reductive integral model `M_u : IntegralPGLModel 𝓞_u n` is genuinely an integral
model OF the `K_u`-form `G_u : PGLForm K_u n` containing `proj_u(G_F)`. -/
def IsIntegralModelOf {F : Type} [Field F] [NumberField F] {n : ℕ}
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (u : HeightOneSpectrum (𝓞 K))
    (G_u : PGLForm (u.adicCompletion K) n)
    (proj_u : AbsGal F →* G_u.points)
    (M_u : IntegralPGLModel (u.adicCompletionIntegers K) n)
    (projInt_u : AbsGal F →* M_u.intPoints) : Prop :=
  ∃ (inc : M_u.splitRing →+* G_u.splitField)
    (φ : M_u.galGroup →* (G_u.splitField ≃ₐ[u.adicCompletion K] G_u.splitField)),
    Function.Injective inc ∧
    (∀ x : u.adicCompletionIntegers K,
      inc (algebraMap (u.adicCompletionIntegers K) M_u.splitRing x) =
        algebraMap (u.adicCompletion K) G_u.splitField x.1) ∧
    (∀ (σ : M_u.galGroup) (x : M_u.splitRing), inc (M_u.galAct σ x) = φ σ (inc x)) ∧
    (∀ σ : M_u.galGroup, mapAutPGL inc (M_u.cocycle σ) = G_u.cocycle (φ σ)) ∧
    (∀ g : AbsGal F, mapPGL inc (projInt_u g).1 = (proj_u g).1)

/-- An integral `ℤ_ℓ`-lattice representation `ρ_lat : AbsGal F →* GL_n(ℤ_ℓ)` genuinely realizes
`ρ_u : AlgClGaloisRep F ℓ n` over `\bar{ℚ}_ℓ` via conjugation in `GL_n(\bar{ℚ}_ℓ)`. -/
def RealizesStandardLatticeRep {F : Type} [Field F] {n ℓ : ℕ} [Fact ℓ.Prime]
    (ρ_u : AlgClGaloisRep F ℓ n) (ρ_lat : AbsGal F →* GL (Fin n) ℤ_[ℓ]) : Prop :=
  Continuous ρ_lat ∧
    ∃ C : GL (Fin n) (AlgebraicClosure ℚ_[ℓ]),
      ∀ g : AbsGal F,
        C * Matrix.GeneralLinearGroup.map
          ((algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ]))
          (ρ_lat g) * C⁻¹ = ρ_u.toGL g

/-! ### 4. The Two Alternatives and Full 6-Part Conclusion of Theorem H -/

/-- Alternative (1) of Theorem H: the good trace-zero places have positive natural density, and
every attached member is induced from a proper open subgroup of index dividing `n`. -/
def TheoremHAlt1 {F : Type} [Field F] [NumberField F] {n : ℕ}
    (π : NonSelfDualRank34Cusp F n) : Prop :=
  (∃ d : ℝ, 0 < d ∧ HasPlaceDensity F (goodTraceZeroPlaces π) d) ∧
  ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p n),
    IsAttachedMember F n π.V_R π.W_R π.shift p ι ρ →
    IsInducedFromProperOpenSubgroup ρ

/-- Alternative (2) of Theorem H: the good trace-zero places have density `0`, and every attached
member is strongly irreducible with connected derived monodromy group `SL_n`. -/
def TheoremHAlt2 {F : Type} [Field F] [NumberField F] {n : ℕ}
    (π : NonSelfDualRank34Cusp F n) : Prop :=
  HasPlaceDensity F (goodTraceZeroPlaces π) 0 ∧
  ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p n),
    IsAttachedMember F n π.V_R π.W_R π.shift p ι ρ →
    IsStronglyIrreducible ρ ∧
    connectedDerivedMonodromy ρ.toGL = SLSubgroup (AlgebraicClosure ℚ_[p]) n

/-- The adelic projective image conclusion of Theorem H (Parts (C)–(F)) over a number-field
adjoint trace field `K = adjointTraceField F n π.V_R π.W_R`. -/
def TheoremHAdelicConclusionOver {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : NonSelfDualRank34Cusp F n)
    (K : IntermediateField ℚ ℂ) [NumberField K] : Prop :=
  -- (C.1) Omission invariance of K_ad (§17.3)
  (∀ T : Finset (HeightOneSpectrum (𝓞 F)),
    TraceZeroAdelic.Openness.adjointTraceFieldOutside F n π.V_R π.W_R T = K) ∧
  -- Galois coefficient field E / ℚ containing K and finite exceptional set S_bad (Σ in paper)
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
    (_ : K →+* E) (S_bad : Finset ℕ)
    (ι_u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], PlacesAbove K ℓ → (AlgebraicClosure ℚ_[ℓ] ≃+* ℂ))
    (ρ_u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], PlacesAbove K ℓ → AlgClGaloisRep F ℓ n)
    (G_u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (u : PlacesAbove K ℓ), PGLForm (u.1.adicCompletion K) n)
    (proj_u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (u : PlacesAbove K ℓ), AbsGal F →* (G_u ℓ u).points)
    (M_u : ∀ (p : RetainedPlace K S_bad), IntegralPGLModel (p.2.1.adicCompletionIntegers K) n)
    (projInt_u : ∀ (p : RetainedPlace K S_bad), AbsGal F →* (M_u p).intPoints),
    -- Binding of (ι_u, ρ_u, G_u, proj_u) and (C.2) simultaneous openness at every prime ℓ
    (∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (∀ u : PlacesAbove K ℓ,
        IsAttachedMember F n π.V_R π.W_R π.shift ℓ (ι_u ℓ u) (ρ_u ℓ u) ∧
        InducesAdjointPlace K ℓ u.1 (ι_u ℓ u) ∧
        RealizesProjectiveRep K ℓ u.1 (ι_u ℓ u) (ρ_u ℓ u) (G_u ℓ u) (proj_u ℓ u)) ∧
      (letI : ∀ u : PlacesAbove K ℓ, TopologicalSpace (G_u ℓ u).points :=
          fun u => (G_u ℓ u).pointsTopology
       IsOpen ((simultaneousProjHom (fun u : PlacesAbove K ℓ => proj_u ℓ u)).range :
         Set (∀ u : PlacesAbove K ℓ, (G_u ℓ u).points)))) ∧
    -- (D) Integral models M_u of G_u outside S_bad and residual commutator eq. (18.2)
    (∀ (ℓ : RetainedPrime S_bad),
      (∀ u : PlacesAbove K ℓ.1,
        IsIntegralModelOf K u.1 (G_u ℓ.1 u) (proj_u ℓ.1 u)
          (M_u ⟨ℓ, u⟩) (projInt_u ⟨ℓ, u⟩)) ∧
      let H_ℓ :=
        (simultaneousProjHom (fun u : PlacesAbove K ℓ.1 =>
          (M_u ⟨ℓ, u⟩).redHom.comp (projInt_u ⟨ℓ, u⟩))).range
      (commutator H_ℓ).map H_ℓ.subtype =
        Subgroup.pi Set.univ (fun u : PlacesAbove K ℓ.1 => (M_u ⟨ℓ, u⟩).resPlusSubgroup)) ∧
    -- (E) Eq. (17.2): Simultaneous adelic projective commutator image
    (simultaneousCommutatorProjImage F projInt_u =
      Subgroup.pi Set.univ (fun p : RetainedPlace K S_bad => (M_u p).PuPlus)) ∧
    -- (F) Split-prime standard ℤ_ℓ-lattice commutator image = SL_n(ℤ_ℓ)
    (∀ (ℓ : RetainedPrime S_bad),
      SplitsCompletelyIn E ℓ.1 →
      ∀ u : PlacesAbove K ℓ.1,
        ∃ ρ_lat : AbsGal F →* GL (Fin n) ℤ_[ℓ.1],
          RealizesStandardLatticeRep (ρ_u ℓ.1 u) ρ_lat ∧
          (closedCommutatorSubgroup F).map ρ_lat = SLSubgroupZ ℓ.1 n)

/-- The adelic projective image conclusion of Theorem H (Parts (C)–(F)) under Alternative (2),
over the adjoint trace field `K_ad = ℚ(a_v : v good)` (eq. (17.1)). -/
def TheoremHAdelicConclusion {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : NonSelfDualRank34Cusp F n) : Prop :=
  ∃ (_ : FiniteDimensional ℚ (adjointTraceField F n π.V_R π.W_R)),
    letI : NumberField (adjointTraceField F n π.V_R π.W_R) := ⟨⟩
    TheoremHAdelicConclusionOver π (adjointTraceField F n π.V_R π.W_R)

/-- Full 6-part conclusion of Theorem H (the paper, §17.1). -/
def TheoremHConclusion {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : NonSelfDualRank34Cusp F n) : Prop :=
  Xor (TheoremHAlt1 π) (TheoremHAlt2 π) ∧
  (P102_1D.Automorphic.IsCMField F → NumberField.classNumber F = 1 →
    HasScalarSemisimpleInertiaEverywhere π → TheoremHAlt2 π) ∧
  (TheoremHAlt2 π → TheoremHAdelicConclusion π)

/-! ### 5. Typed External Theorems and Packaged Paper-Proof Bridges (§§17–19) -/

/-- Structural properties of a smooth reductive integral model `M_u / 𝓞_u` at a retained place
`p = ⟨ℓ, u⟩` outside `S₀`, combining cited external inputs (published results and preprints:
`[Hu, Thm 3.12(v)]`, `[GoI, §9.3]`, `[La, Thm 1]`, `[BCGNT, Lemma 5.2.3]`) with packaged
paper-proof bridges of §§18.2, 18.4, and 19.2 (finite unramified descent `isModel`, split/unitary
residual realization `splitOrUnitary`, order-`ℓ` generation `genOrderL`, and commutator containment
`commLePlus`). -/
structure IsGoodIntegralModel {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (ℓ : ℕ) [Fact ℓ.Prime] (u : PlacesAbove K ℓ)
    (G_u : PGLForm (u.1.adicCompletion K) n) (proj_u : AbsGal F →* G_u.points)
    (M_u : IntegralPGLModel (u.1.adicCompletionIntegers K) n)
    (projInt_u : AbsGal F →* M_u.intPoints)
    (topInt : TopologicalSpace M_u.intPoints) : Prop where
  isModel : IsIntegralModelOf K u.1 G_u proj_u M_u projInt_u
  topGroup : @IsTopologicalGroup M_u.intPoints topInt _
  compact : @CompactSpace M_u.intPoints topInt
  t2 : @T2Space M_u.intPoints topInt
  contProj : @Continuous (AbsGal F) M_u.intPoints _ topInt projInt_u
  contRed : @Continuous M_u.intPoints M_u.resPoints topInt ⊥ M_u.redHom
  finiteRes : Finite M_u.resPoints
  simplePlus : IsSimpleGroup M_u.resPlusSubgroup
  nonabPlus : ¬ ∀ a b : M_u.resPlusSubgroup, a * b = b * a
  genOrderL : M_u.resPlusSubgroup ≤
    Subgroup.closure {x : M_u.resPoints | x ∈ M_u.resPlusSubgroup ∧ x ^ ℓ = 1}
  commLePlus : commutator M_u.resPoints ≤ M_u.resPlusSubgroup
  splitOrUnitary :
    (∃ (κ : Type) (_ : Field κ) (_ : CharP κ ℓ)
      (_ : (Matrix.SpecialLinearGroup.toPGL (n := Fin n) (R := κ)).range ≃*
        M_u.resPlusSubgroup), True) ∨
    (∃ (κ₂ : Type) (_ : Field κ₂) (_ : CharP κ₂ ℓ) (σ : κ₂ ≃+* κ₂),
      σ ≠ RingEquiv.refl κ₂ ∧ (∀ x, σ (σ x) = x) ∧
      ∀ H : Matrix (Fin n) (Fin n) κ₂,
        IsUnit H.det → (H.map σ.toRingHom).transpose = H →
        ∃ φ : unitarySubgroupSL σ H →* M_u.resPlusSubgroup,
          ∀ g : unitarySubgroupSL σ H,
            φ g = 1 ↔ Matrix.SpecialLinearGroup.toPGL g.1 = 1)
  embedAlgCl :
    ∃ (Kbar : Type) (_ : Field Kbar) (_ : IsAlgClosed Kbar) (_ : CharP Kbar ℓ)
      (emb : M_u.resPlusSubgroup →* PGL(n, Kbar)), Function.Injective emb

/-- Congruence filtration (`C_i`, `C_i / C_{i+1} ≃ 𝔤`) on `P_ℓ^+ = ∏_{u | ℓ} P_u^+` at an
unramified prime `ℓ` with `2(n^2 - 1) ≤ ℓ` (§§18.3, 19.1, 19.2): packages the congruence-layer
identifications `C_i / C_{i+1} ≃ 𝔤`, the pro-`ℓ` property of `C_1`, residual adjoint nilpotence
`N^D ≡ 0 (mod ℓ)` of order-`ℓ` unipotents, and the full `𝔽_ℓ`-span of their truncated logarithms
in `𝔤`. From this chart, Lean proves the first-layer lift `(g^ℓ - 1)/ℓ ≡ log y (mod ℓ)`,
higher-layer `ℓ`-th power induction, closedness lifting to `P_ℓ^+`, and annihilation of `C_1` in
nonabelian finite simple quotients (`CongruenceLift.lean`, `PrimeSeparation.lean`). -/
def HasSmoothCongruenceFiltration {n : ℕ}
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (S₀ : Finset ℕ) (ℓ : RetainedPrime S₀)
    (M_u : ∀ (p : RetainedPlace K S₀), IntegralPGLModel (p.2.1.adicCompletionIntegers K) n)
    (topInt_u : ∀ (p : RetainedPlace K S₀), TopologicalSpace (M_u p).intPoints) : Prop :=
  letI : ∀ u : PlacesAbove K ℓ.1, TopologicalSpace (M_u ⟨ℓ, u⟩).intPoints :=
    fun u => topInt_u ⟨ℓ, u⟩
  let P_ℓ := ∀ u : PlacesAbove K ℓ.1, (M_u ⟨ℓ, u⟩).PuPlus
  let red_ℓ : P_ℓ →* (∀ u : PlacesAbove K ℓ.1, (M_u ⟨ℓ, u⟩).resPlusSubgroup) :=
    { toFun := fun g u => ⟨(M_u ⟨ℓ, u⟩).redHom (g u).1, (g u).2⟩
      map_one' := by ext u; exact congr_arg Subtype.val (map_one _)
      map_mul' := fun a b => by ext u; exact congr_arg Subtype.val (map_mul _ _ _) }
  ∃ (C : ℕ → Subgroup P_ℓ) (𝔤 : Type) (instG : AddCommGroup 𝔤)
    (A : Type) (instA : Ring A),
    letI : AddCommGroup 𝔤 := instG
    letI : Ring A := instA
    ∃ (φ : ∀ (i : ℕ), 1 ≤ i → (C i →* Multiplicative 𝔤))
      (ρ_adj : P_ℓ →* Aˣ) (modL : A →+ 𝔤),
      let truncLog : A → A := fun N =>
        ∑ j ∈ Finset.Ico 1 (n * n - 1), ((Nat.choose ℓ.1 j / ℓ.1 : ℕ) : A) * N ^ j
      (∀ i, C (i + 1) ≤ C i) ∧
      (C 1).Normal ∧
      C 1 = red_ℓ.ker ∧
      (∀ U : Set P_ℓ, IsOpen U → (1 : P_ℓ) ∈ U → ∃ i : ℕ, (C i : Set P_ℓ) ⊆ U) ∧
      (∀ (Q : Type) [Group Q] [Finite Q] (ψ : P_ℓ →* Q),
        @Continuous P_ℓ Q _ ⊥ ψ → IsPGroup ℓ.1 ((C 1).map ψ)) ∧
      (∀ N : Subgroup P_ℓ, N.Normal → IsClosed (N : Set P_ℓ) → N < ⊤ →
        ∃ U : Subgroup P_ℓ, U.Normal ∧ IsOpen (U : Set P_ℓ) ∧ N ≤ U ∧ U < ⊤) ∧
      (∀ (i : ℕ) (hi : 1 ≤ i),
        Function.Surjective (φ i hi) ∧
        ∀ x : C i, φ i hi x = 1 ↔ x.1 ∈ C (i + 1)) ∧
      (∀ X R : A, modL (X + (ℓ.1 : A) * R) = modL X) ∧
      (∀ (i : ℕ) (hi : 1 ≤ i) (g : P_ℓ),
        g ∈ C i ↔ ∃ X : A, (ρ_adj g : A) = 1 + (ℓ.1 : A) ^ i * X) ∧
      (∀ (i : ℕ) (hi : 1 ≤ i) (g : C i) (X : A),
        (ρ_adj g.1 : A) = 1 + (ℓ.1 : A) ^ i * X →
        φ i hi g = Multiplicative.ofAdd (modL X)) ∧
      (∀ g : P_ℓ, (red_ℓ g) ^ ℓ.1 = 1 →
        ∃ M : A, ((ρ_adj g : A) - 1) ^ (n * n - 1) = (ℓ.1 : A) * M) ∧
      (∀ g₁ g₂ : P_ℓ, red_ℓ g₁ = red_ℓ g₂ →
        modL (truncLog ((ρ_adj g₁ : A) - 1)) = modL (truncLog ((ρ_adj g₂ : A) - 1))) ∧
      (Subgroup.closure {z : Multiplicative 𝔤 |
        ∃ g : P_ℓ, (red_ℓ g) ^ ℓ.1 = 1 ∧
          z = Multiplicative.ofAdd (modL (truncLog ((ρ_adj g : A) - 1)))} = ⊤)

/-- Typed inputs for Parts (C)–(F) over the adjoint trace field `K` (assumed a number field by
Clozel rationality / `[BLGGT, Lemma 5.3.1(3)]`), combining cited external theorems (published
results and preprints) with explicitly documented packaged paper-proof bridges across §§17.3,
18.2–18.4, 19.1, and 19.2 (partial formalization; see `lean/README.md` and `lean/WHAT_TO_READ.md`). -/
structure PublishedAdelicInputs (F : Type) [Field F] [NumberField F]
    (n : ℕ) [NeZero n] (π : NonSelfDualRank34Cusp F n)
    (K : IntermediateField ℚ ℂ) [NumberField K] where
  /-- Identification `K = adjointTraceField F n π.V_R π.W_R`. -/
  eq_adjointTraceField : K = adjointTraceField F n π.V_R π.W_R
  /-- Chebotarev + Brauer–Nesbitt for the adjoint compatible system. -/
  chebotarev_adjoint :
    ∀ (T : Finset (HeightOneSpectrum (𝓞 F)))
      (σ₁ σ₂ : (adjointTraceField F n π.V_R π.W_R) →ₐ[ℚ] ℂ),
      (∀ (v : HeightOneSpectrum (𝓞 F)) (α : Fin n → ℂ) (_ : v ∉ T)
        (hsat : SatakeAt F n π.V_R π.W_R v α) (hne : ∀ i : Fin n, α i ≠ 0),
        σ₁ ⟨satakeAdjointTrace α,
          IntermediateField.subset_adjoin ℚ _ ⟨v, α, hsat, hne, rfl⟩⟩ =
        σ₂ ⟨satakeAdjointTrace α,
          IntermediateField.subset_adjoin ℚ _ ⟨v, α, hsat, hne, rfl⟩⟩) →
      ∀ (v : HeightOneSpectrum (𝓞 F)) (α : Fin n → ℂ)
        (hsat : SatakeAt F n π.V_R π.W_R v α) (hne : ∀ i : Fin n, α i ≠ 0),
        σ₁ ⟨satakeAdjointTrace α,
          IntermediateField.subset_adjoin ℚ _ ⟨v, α, hsat, hne, rfl⟩⟩ =
        σ₂ ⟨satakeAdjointTrace α,
          IntermediateField.subset_adjoin ℚ _ ⟨v, α, hsat, hne, rfl⟩⟩
  /-- `[BLGGT, Lemma 5.3.1(3)]`: finite Galois number field `E / ℚ` containing `K`. -/
  E : Type
  [fieldE : Field E]
  [numFieldE : NumberField E]
  [galoisE : IsGalois ℚ E]
  embedKE : K →+* E
  /-- Choice of one attached member `(ι_u, ρ_u)` inducing each place `u | ℓ` of `K`. -/
  ι_u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], PlacesAbove K ℓ → (AlgebraicClosure ℚ_[ℓ] ≃+* ℂ)
  ρ_u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], PlacesAbove K ℓ → AlgClGaloisRep F ℓ n
  member_valid :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (u : PlacesAbove K ℓ),
      IsAttachedMember F n π.V_R π.W_R π.shift ℓ (ι_u ℓ u) (ρ_u ℓ u) ∧
      InducesAdjointPlace K ℓ u.1 (ι_u ℓ u)
  /-- `[Pi, Proposition 0.6(a) & Theorem 0.7]` (Pink): `K_u`-form `G_u` of `PGL_n` and
  continuous `proj_u : G_F →* G_u(K_u)` realizing `ρ_u` with open image. -/
  G_u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (u : PlacesAbove K ℓ), PGLForm (u.1.adicCompletion K) n
  proj_u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (u : PlacesAbove K ℓ), AbsGal F →* (G_u ℓ u).points
  pink_realizes_open :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (u : PlacesAbove K ℓ),
      RealizesProjectiveRep K ℓ u.1 (ι_u ℓ u) (ρ_u ℓ u) (G_u ℓ u) (proj_u ℓ u) ∧
      (letI : TopologicalSpace (G_u ℓ u).points := (G_u ℓ u).pointsTopology
       IsOpen ((proj_u ℓ u).range : Set (G_u ℓ u).points))
  /-- Textbook algebraic number theory (Neukirch, *Algebraic Number Theory*, Ch. I §9,
  Proposition 9.4): every finite place `v` of a number field `F` admits a place `w` of `\bar{F}`
  above `v` and a geometric Frobenius element `σ ∈ D_w`. -/
  neukirch_exists_frob :
    ∀ v : HeightOneSpectrum (𝓞 F),
      ∃ (w : Ideal (AlgClosureIntegers F)) (σ : AbsGal F),
        LiesOverPlace F v w ∧ IsGeomFrobenius F v w σ
  /-- `[GoII, §13.1]` + Cartan–Bourbaki `ℓ`-adic Lie openness: given that no pair of distinct
  embeddings of `K` into `\bar{ℚ}_ℓ` (arising from places `u₁, u₂ | ℓ` and field embeddings
  `(G_u ℓ u_i).splitField →+* \bar{ℚ}_ℓ`) is linked by a normalized graph `Γ_φ` (`φ ∈ AutPGL`),
  and given individual openness of each `proj_u ℓ u` (`[Pi, Thm 0.7]`), the joint Zariski closure
  is the full product and the `ℚ_ℓ`-Lie algebra `M` of the compact simultaneous image is a Lie
  ideal in the product of perfect local Lie algebras `L u` surjecting onto each factor, with
  `M = ⊤` implying simultaneous openness. -/
  goII_lie_openness :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (∀ (u₁ u₂ : PlacesAbove K ℓ)
        (emb₁ : (G_u ℓ u₁).splitField →+* AlgebraicClosure ℚ_[ℓ])
        (emb₂ : (G_u ℓ u₂).splitField →+* AlgebraicClosure ℚ_[ℓ]),
        (∃ x : K,
          emb₁ (algebraMap (u₁.1.adicCompletion K) (G_u ℓ u₁).splitField
            (algebraMap K (u₁.1.adicCompletion K) x)) ≠
          emb₂ (algebraMap (u₂.1.adicCompletion K) (G_u ℓ u₂).splitField
            (algebraMap K (u₂.1.adicCompletion K) x))) →
        ∀ (α : AutPGL n (AlgebraicClosure ℚ_[ℓ])),
          ¬ ∀ g : AbsGal F,
            (mapPGL emb₁ (proj_u ℓ u₁ g).1, mapPGL emb₂ (proj_u ℓ u₂ g).1) ∈
              Subgroup.normalizer
                (TraceZeroAdelic.Openness.graphSubgroup (actPGL α) : Set _)) →
      (∀ u : PlacesAbove K ℓ,
        letI : TopologicalSpace (G_u ℓ u).points := (G_u ℓ u).pointsTopology
        IsOpen ((proj_u ℓ u).range : Set (G_u ℓ u).points)) →
      ∃ (L : PlacesAbove K ℓ → Type)
        (instR : ∀ u, LieRing (L u))
        (instA : ∀ u, @LieAlgebra ℚ_[ℓ] (L u) _ (instR u)),
        letI : ∀ u, LieRing (L u) := instR
        letI : ∀ u, LieAlgebra ℚ_[ℓ] (L u) := instA
        ∃ (M : LieIdeal ℚ_[ℓ] (∀ u, L u)),
          (∀ u (z : L u), z ∈ Submodule.span ℚ_[ℓ] {w : L u | ∃ x y : L u, w = ⁅x, y⁆}) ∧
          (∀ u (x : L u), ∃ m ∈ M, m u = x) ∧
          (M = ⊤ →
            letI : ∀ u : PlacesAbove K ℓ, TopologicalSpace (G_u ℓ u).points :=
              fun u => (G_u ℓ u).pointsTopology
            IsOpen ((simultaneousProjHom (fun u => proj_u ℓ u)).range :
              Set (∀ u : PlacesAbove K ℓ, (G_u ℓ u).points)))
  /-- `[Hu, Thm 3.12(v)]`, `[GoI, §9.3]`, `[La, Thm 1]`, `[BCGNT, Lemma 5.2.3]`, and Finite
  Unramified Descent: smooth reductive integral models `M_u / 𝓞_u` outside finite `S₀`. -/
  S₀ : Finset ℕ
  M_u : ∀ (p : RetainedPlace K S₀), IntegralPGLModel (p.2.1.adicCompletionIntegers K) n
  projInt_u : ∀ (p : RetainedPlace K S₀), AbsGal F →* (M_u p).intPoints
  topInt_u : ∀ (p : RetainedPlace K S₀), TopologicalSpace (M_u p).intPoints
  integral_model_props :
    ∀ (p : RetainedPlace K S₀),
      IsGoodIntegralModel K p.1.1 p.2 (G_u p.1.1 p.2) (proj_u p.1.1 p.2)
        (M_u p) (projInt_u p) (topInt_u p)
  /-- `[Jo]` (Jordan's theorem) + Affine Bézout fiber bound on (18.1) + finite group order bound. -/
  bezout_B : ℕ
  bezout_B_pos : 0 < bezout_B
  bezout_C_jac : ℕ
  bezout_C_ord : ℕ
  bezout_residual_bounds :
    ∀ (ℓ : RetainedPrime S₀),
      let d := Module.finrank ℚ K * (n * n - 1)
      let H_ℓ :=
        (simultaneousProjHom (fun u : PlacesAbove K ℓ.1 =>
          (M_u ⟨ℓ, u⟩).redHom.comp (projInt_u ⟨ℓ, u⟩))).range
      (∃ (Φ : (Fin d → ZMod ℓ.1) → H_ℓ) (U : Finset (Fin d → ZMod ℓ.1)),
        ℓ.1 ^ d - bezout_C_jac * ℓ.1 ^ (d - 1) ≤ U.card ∧
        ∀ h : H_ℓ, Nat.card {t : U // Φ t.1 = h} ≤ bezout_B ^ d) ∧
      Nat.card (∀ u : PlacesAbove K ℓ.1, (M_u ⟨ℓ, u⟩).resPoints) ≤ bezout_C_ord * ℓ.1 ^ d
  /-- Smoothness & Infinitesimal Lifting of `M_u / 𝓞_u` at unramified `ℓ ∉ S₀` (§19.1). -/
  smooth_congruence_filtration :
    ∀ (ℓ : RetainedPrime S₀),
      2 * (n * n - 1) ≤ ℓ.1 →
      HasSmoothCongruenceFiltration K S₀ ℓ M_u topInt_u
  /-- §19.2 packaged bridge: projective-conjugacy eigenvalue normalization and
  permutation-up-to-scalar relation for prime-order `ℓ` elements in `PGL_n(\bar{𝔽}_r)` (`r ≠ ℓ`). -/
  semisimple_pgl_eigenvalues :
    ∀ {ℓ r : ℕ} [Fact ℓ.Prime] [Fact r.Prime], ℓ ≠ r → ℓ ≠ 2 →
      ∀ (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [CharP Kbar r]
        (q : PGL(n, Kbar)),
        q ≠ 1 → q ^ ℓ = 1 →
        (∀ a : (ZMod ℓ)ˣ, ∃ y : PGL(n, Kbar),
          y * q * y⁻¹ = q ^ ((a * a : (ZMod ℓ)ˣ).val.val)) →
        ∃ lam : Fin n → Kbarˣ,
          (∀ i : Fin n, (lam i) ^ ℓ = 1) ∧
          (∃ i j : Fin n, lam i ≠ lam j) ∧
          (∀ a : (ZMod ℓ)ˣ, ∃ (μ : Kbarˣ) (σ : Equiv.Perm (Fin n)),
            ∀ i : Fin n, (lam i) ^ ((a * a : (ZMod ℓ)ˣ).val.val) = μ * lam (σ i))
  /-- Bass–Milnor elementary generation of `SL_n(ℤ_ℓ)` over the local ring `ℤ_ℓ`. -/
  sl_transvection_gen_padicInt :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      Subgroup.closure {g : SL(n, ℤ_[ℓ]) |
        ∃ (i j : Fin n) (hij : i ≠ j) (a : ℤ_[ℓ]),
          g = TraceZeroAdelic.CongruenceLift.transvectionSL i j hij a} = ⊤
  /-- §§18.1, 18.2, 19.1 packaged bridge (`[BLGGT, Lemma 5.3.1(3)]`): at completely split primes
  `ℓ ∉ S₀`, compatible identification of the integral model `M_u` and `P_u^+` with the standard
  split `ℤ_ℓ`-lattice model `splitIntegralPGLModel ℤ_[ℓ] n`. -/
  split_prime_lattice :
    ∀ (ℓ : RetainedPrime S₀),
      SplitsCompletelyIn E ℓ.1 →
      ∀ u : PlacesAbove K ℓ.1,
        ∃ (ρ_lat : AbsGal F →* GL (Fin n) ℤ_[ℓ.1])
          (e_u : (M_u ⟨ℓ, u⟩).intPoints ≃* (splitIntegralPGLModel ℤ_[ℓ.1] n).intPoints),
          RealizesStandardLatticeRep (ρ_u ℓ.1 u) ρ_lat ∧
          (∀ x : (M_u ⟨ℓ, u⟩).intPoints,
            x ∈ (M_u ⟨ℓ, u⟩).PuPlus ↔ e_u x ∈ (splitIntegralPGLModel ℤ_[ℓ.1] n).PuPlus) ∧
          (∀ g : AbsGal F,
            (e_u (projInt_u ⟨ℓ, u⟩ g)).1 = Matrix.ProjGenLinGroup.mk (ρ_lat g))

attribute [instance] PublishedAdelicInputs.fieldE
  PublishedAdelicInputs.numFieldE PublishedAdelicInputs.galoisE

/-- Typed inputs for Theorem H Parts (A)–(B) (§17.2 dichotomy and CM class-number-one criterion),
combining cited external theorems (published results and preprints) with three packaged §17.2
paper-proof bridges (`blggt_proj_component_field` Clifford block-decomposition clause,
`goI_pos_density_of_trace_zero_coset` existence of the positive natural density, and
`reductive_rank34_classification` reduction from strong irreducibility to the `SL_n` / orthogonal /
symplectic matrix-group cases). -/
structure PublishedDichotomyInputs (F : Type) [Field F] [NumberField F]
    (n : ℕ) [NeZero n] (π : NonSelfDualRank34Cusp F n) where
  goI_exists_member :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p n),
      IsAttachedMember F n π.V_R π.W_R π.shift p ι ρ
  goI_irred :
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p n),
      IsAttachedMember F n π.V_R π.W_R π.shift p ι ρ → IsIrreducible ρ
  blggt_proj_component_field :
    ∃ N_proj : Subgroup (AbsGal F),
      N_proj.Normal ∧ IsOpen (N_proj : Set (AbsGal F)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p n),
        IsAttachedMember F n π.V_R π.W_R π.shift p ι ρ →
        ∀ σ : AbsGal F,
          σ ∈ N_proj ↔
            adjointGLFin (ρ.toGL σ) ∈
              zariskiIdentityComponent (algebraicMonodromyGroup (adjointGLFin.comp ρ.toGL))) ∧
      (∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p n),
        IsAttachedMember F n π.V_R π.W_R π.shift p ι ρ →
        ¬ IsStronglyIrreducible ρ →
        ∃ (k : ℕ) (W : Fin k →
            Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p])),
          2 ≤ k ∧
          (∀ i, W i ≠ ⊥) ∧
          (∀ i, IsSubrep ρ.toGL N_proj (W i)) ∧
          iSupIndep W ∧
          (⨆ i, W i) = ⊤ ∧
          ∀ (g : AbsGal F) (i : Fin k), ∃ j : Fin k,
            (W i).map (Matrix.mulVecLin (ρ.toGL g).val) = W j)
  goI_pos_density_of_trace_zero_coset :
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p n),
      IsAttachedMember F n π.V_R π.W_R π.shift p ι ρ →
      (∃ (N : Subgroup (AbsGal F)), IsOpen (N : Set (AbsGal F)) ∧
        ∃ g₀ : AbsGal F, ∀ x ∈ N, Matrix.trace (ρ.toGL (g₀ * x)).val = 0) →
      ∃ d : ℝ, 0 < d ∧ HasPlaceDensity F (goodTraceZeroPlaces π) d
  goII_zero_density_of_strongly_irred :
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p n),
      IsAttachedMember F n π.V_R π.W_R π.shift p ι ρ →
      IsStronglyIrreducible ρ →
      HasPlaceDensity F (goodTraceZeroPlaces π) 0
  reductive_rank34_classification :
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p n),
      IsAttachedMember F n π.V_R π.W_R π.shift p ι ρ →
      IsStronglyIrreducible ρ →
      connectedDerivedMonodromy ρ.toGL = SLSubgroup (AlgebraicClosure ℚ_[p]) n ∨
      (∃ C : GL (Fin n) (AlgebraicClosure ℚ_[p]),
        ∀ g ∈ connectedDerivedMonodromy ρ.toGL,
          C * g * C⁻¹ ∈ OSubgroup (AlgebraicClosure ℚ_[p]) n 1) ∨
      (∃ (h4 : n = 4) (C : GL (Fin 4) (AlgebraicClosure ℚ_[p])),
        ∀ g ∈ connectedDerivedMonodromy ρ.toGL,
          C * (Matrix.GeneralLinearGroup.map (RingHom.id _)
            (h4 ▸ g : GL (Fin 4) (AlgebraicClosure ℚ_[p]))) * C⁻¹ ∈
            TraceZeroAdelic.Dichotomy.Sp4Subgroup (AlgebraicClosure ℚ_[p]))
  goI_form_gives_ordinary_multiplier :
    ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p n),
      IsAttachedMember F n π.V_R π.W_R π.shift p ι ρ →
      IsStronglyIrreducible ρ →
      TraceZeroAdelic.Dichotomy.PreservesNondegenForm (connectedDerivedMonodromy ρ.toGL) →
      ∃ d : HeckeChar F, IsOrdinaryMultiplier F n π.V_R π.W_R d
  cft_cm_class_number_one :
    P102_1D.Automorphic.IsCMField F → NumberField.classNumber F = 1 →
    ∀ M : Subgroup (AbsGal F),
      M.Normal → IsOpen (M : Set (AbsGal F)) →
      commutator (AbsGal F) ≤ M →
      (∀ (v : HeightOneSpectrum (𝓞 F)) (w : Ideal (AlgClosureIntegers F)),
        LiesOverPlace F v w → inertiaGroup F w ≤ M) →
      M = ⊤

/-- Full typed inputs for master Theorem H (`PublishedDichotomyInputs` for Parts (A)–(B) plus
Clozel rationality + `PublishedAdelicInputs` for Parts (C)–(F) under Alternative (2)). -/
structure PublishedInputs (F : Type) [Field F] [NumberField F]
    (n : ℕ) [NeZero n] (π : NonSelfDualRank34Cusp F n)
    extends PublishedDichotomyInputs F n π where
  /-- Clozel rationality + `[BLGGT, Lemma 5.3.1(3)]` + adelic typed inputs under Alt (2). -/
  adelic : TheoremHAlt2 π →
    ∃ (_ : FiniteDimensional ℚ (adjointTraceField F n π.V_R π.W_R)),
      letI : NumberField (adjointTraceField F n π.V_R π.W_R) := ⟨⟩
      Nonempty (PublishedAdelicInputs F n π (adjointTraceField F n π.V_R π.W_R))

end TraceZeroAdelic.Defs
