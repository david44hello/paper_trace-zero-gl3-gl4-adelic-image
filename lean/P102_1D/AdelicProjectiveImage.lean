-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.AutomorphicGL
public import P102_1D.GaloisReps
public import P102_1D.MonodromyAndLie
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.GroupTheory.Goursat

@[expose] public section

/-!
# Object 5: Simultaneous Integral Projective ℓ-adic Commutator Image, Forms & Integral Models of PGL_n,
Adjoint Trace Field, Place Density, and Induced Galois Representations

Textbook-faithful definitions on real Mathlib objects (zero stand-ins, zero custom axioms,
Textbook-faithful definitions of the adelic projective image foundations (Theorem H, §§17–19):

1. **Place density & zero-trace places**: natural density of finite places of a number field `F`
   (`HasPlaceDensity`), good trace-zero places via Satake parameters (`IsGoodTraceZeroPlace`),
   induced Galois representations from proper open subgroups (`IsInducedFromProperOpenSubgroup`),
   and scalar semisimple inertia (`HasScalarSemisimpleInertiaAt`).
2. **Adjoint representation & adjoint trace field**: traceless matrices `slSubmodule n R`, explicit
   basis `SlIndex n`, faithful adjoint homomorphism `adjointPGL : PGL(n, R) →* GL (SlIndex n) R`,
   proved trace formula `tr(Ad g) = tr(g) tr(g⁻¹) - 1`, proved injectivity for `n ≥ 2`, and the
   adjoint trace field `K_ad = ℚ(a_v : v good) ⊆ ℂ` (`adjointTraceField`, eq. (17.1)).
3. **Automorphisms, Galois-descent forms, and smooth reductive integral models of `PGL_n`**:
   - Genuine semidirect product `AutPGL n R = PGL(n, R) ⋊ {1, g ↦ g⁻ᵀ}` with compatible actions
     `actPGL`, `actSL`, `actLie` and ring-homomorphism functoriality;
   - `K`-forms `PGLForm K n` via 1-cocycles `Gal(L/K) → AutPGL n L`, giving `G_u(K)` with the
     canonical topology induced from `GL (SlIndex n) L`;
   - Smooth reductive integral `𝓞_u`-models `IntegralPGLModel` via integral 1-cocycles
     `Γ → AutPGL n 𝓞`, giving `G_u(𝓞_u)`, `G_u(κ_u)`, simply connected cover residue points
     `\tilde{G}_u(κ_u)`, residue image `G_u(κ_u)^+ = im(\tilde{G}_u(κ_u) → G_u(κ_u))`, reduction
     homomorphism `red : G_u(𝓞_u) →* G_u(κ_u)`, and `P_u^+ = {g ∈ G_u(𝓞_u) | red g ∈ G_u(κ_u)^+}`.
4. **Closed commutator subgroup `Δ_F` & simultaneous projective image**:
   - `closedCommutatorSubgroup F = \overline{[G_F, G_F]} ≤ G_F`;
   - Simultaneous projective image at a single prime `ℓ` in `∏_{u | ℓ} G_u(K_u)` and adelically
     outside a finite prime set `Σ` in `∏_{ℓ ∉ Σ} ∏_{u | ℓ} G_u(𝓞_u)` (eq. (17.2));
   - Image of `Δ_F` on a standard `ℤ_ℓ`-lattice matching `SL_n(ℤ_ℓ)` at split primes.
5. **Concrete compiled examples**:
   - `HasPlaceDensity ℚ ∅ 0`;
   - `adjointGL_trace` and `adjointPGL_injective` proved in full generality;
   - Split integral model over `ℤ_[5]` (`n = 3`) with nontrivial unipotent in `P_u^+`;
   - Non-split unitary residue model over `𝔽_3` (split over `𝔽_9 = 𝔽_3[i]`, `n = 3`) with a
     proved 1-cocycle and concrete nontrivial unipotent in `PSU_3(𝔽_3) = G_u(𝔽_3)^+`.
-/

noncomputable section

universe u

open Matrix Finset Filter NumberField IsDedekindDomain
open P102_1D.Automorphic P102_1D.Galois P102_1D.Monodromy
open scoped MatrixGroups

namespace P102_1D.AdelicProjective

private lemma gl_mul_inv_val {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    g.val * (g⁻¹ : GL (Fin n) R).val = 1 :=
  congr_arg Units.val (mul_inv_cancel g)

private lemma gl_inv_mul_val {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    (g⁻¹ : GL (Fin n) R).val * g.val = 1 :=
  congr_arg Units.val (inv_mul_cancel g)

private lemma gl_mul_inv_rev_val {n : ℕ} {R : Type*} [CommRing R] (a b : GL (Fin n) R) :
    ((a * b)⁻¹ : GL (Fin n) R).val = (b⁻¹ : GL (Fin n) R).val * (a⁻¹ : GL (Fin n) R).val := by
  rw [_root_.mul_inv_rev]; rfl

private lemma gl_scalar_val {n : ℕ} {R : Type*} [CommRing R] (u : Rˣ) :
    (Matrix.GeneralLinearGroup.scalar (Fin n) u : GL (Fin n) R).val =
      (u : R) • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.one_apply]

private lemma gl_scalar_inv_val {n : ℕ} {R : Type*} [CommRing R] (u : Rˣ) :
    ((Matrix.GeneralLinearGroup.scalar (Fin n) u)⁻¹ : GL (Fin n) R).val =
      ((u⁻¹ : Rˣ) : R) • (1 : Matrix (Fin n) (Fin n) R) := by
  rw [← map_inv]
  exact gl_scalar_val u⁻¹

/-! ### 1. Natural Density of Finite Places, Trace-Zero Places, Induction, and Scalar Inertia -/

/-- Natural density of a set `A` of finite places of a number field `F`:
`lim_{X → ∞} #{v ∈ A | q_v ≤ X} / #{v | q_v ≤ X} = d`. -/
def HasPlaceDensity (F : Type*) [Field F] [NumberField F]
    (A : Set (HeightOneSpectrum (𝓞 F))) (d : ℝ) : Prop :=
  Tendsto
    (fun X : ℕ =>
      (Nat.card {v : HeightOneSpectrum (𝓞 F) | v ∈ A ∧ placeNorm F v ≤ X} : ℝ) /
      (Nat.card {v : HeightOneSpectrum (𝓞 F) | placeNorm F v ≤ X} : ℝ))
    atTop (nhds d)

/-- Good place of Frobenius trace zero for an automorphic representation with unitary normalization
`V_R / W_R`: `v` is unramified with Satake parameters `α` satisfying `∑_i α_i = 0`
(equivalently `tr(ρ(Frob_v)) = 0` for every attached member `ρ` at any allowed normalization). -/
def IsGoodTraceZeroPlace (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V_R W_R : Submodule ℂ (AdelicGL F n → ℂ)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ α : Fin n → ℂ, SatakeAt F n V_R W_R v α ∧ ∑ i : Fin n, α i = 0

/-- `ρ : AlgClGaloisRep F p n` is induced from a proper open subgroup `H < G_F` of index dividing `n`:
there is a nonzero `H`-invariant subspace `W ≤ (\bar{ℚ}_p)^n` and a complete system of left coset
representatives `reps : Fin H.index → G_F` of `H` in `G_F` such that
`(\bar{ℚ}_p)^n = ⨁_i ρ(reps i) W`. -/
def IsInducedFromProperOpenSubgroup {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) : Prop :=
  ∃ (H : Subgroup (AbsGal F)),
    IsOpen (H : Set (AbsGal F)) ∧ H < ⊤ ∧ H.index ∣ n ∧
    ∃ (W : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p])),
      IsSubrep ρ.toGL H W ∧ W ≠ ⊥ ∧
      ∃ (reps : Fin H.index → AbsGal F),
        Function.Bijective (fun i : Fin H.index => (reps i : AbsGal F ⧸ H)) ∧
        let summand : Fin H.index →
            Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]) :=
          fun i => W.map (Matrix.mulVecLin (ρ.toGL (reps i)).val)
        iSupIndep summand ∧ (⨆ i, summand i) = ⊤

/-- Semisimple inertia of `ρ` at a finite place `v` (away from `p`) is scalar:
every `σ ∈ I_w` (`w | v`) has a single eigenvalue `λ ∈ (\bar{ℚ}_p)^×` (equivalently, its
Jordan–Chevalley semisimple part is scalar `λ I_n`, so `Ad(ρ(σ))` is unipotent). -/
def HasScalarSemisimpleInertiaAt {F : Type*} [Field F] [NumberField F] {p n : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p n) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ w : Ideal (AlgClosureIntegers F), LiesOverPlace F v w →
    ∀ σ ∈ inertiaGroup F w,
      ∃ lam : (AlgebraicClosure ℚ_[p])ˣ,
        ((ρ.toGL σ).val - (lam : AlgebraicClosure ℚ_[p]) • (1 : Matrix (Fin n) (Fin n) _)) ^ n = 0

/-! ### 2. Traceless Endomorphisms, Adjoint Representation of PGL_n, and Adjoint Trace Field -/

/-- Index set of cardinality `n^2 - 1` for the standard `R`-basis of `sl_n(R)` (for `n ≥ 1`):
all pairs `(i, j) ≠ (0, 0)` in `Fin n × Fin n`. -/
abbrev SlIndex (n : ℕ) [NeZero n] := {p : Fin n × Fin n // p ≠ (0, 0)}

/-- Traceless `n × n` matrices `sl_n(R) = {X ∈ M_n(R) | tr(X) = 0}` as an `R`-submodule. -/
def slSubmodule (n : ℕ) (R : Type*) [CommRing R] : Submodule R (Matrix (Fin n) (Fin n) R) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) R R)

private lemma slSubmodule_trace_zero {n : ℕ} {R : Type*} [CommRing R] (X : slSubmodule n R) :
    Matrix.trace X.1 = 0 := X.2

/-- Helper embedding nonzero indices `k : {k : Fin n // k ≠ 0}` into `SlIndex n` as `(k, k)`. -/
def diagSlIndex {n : ℕ} [NeZero n] (k : {k : Fin n // k ≠ 0}) : SlIndex n :=
  ⟨(k.1, k.1), fun h => k.2 (congr_arg Prod.fst h)⟩

/-- Canonical `R`-linear equivalence `sl_n(R) ≃ₗ[R] (SlIndex n → R)` valid over EVERY commutative
ring `R` (no division by `n` needed): sends `X` to `(X_{i,j})_{(i,j) ≠ (0,0)}` and reconstructs
`X_{0,0} = -∑_{k ≠ 0} X_{k,k}`. -/
def slCoordEquiv (n : ℕ) [NeZero n] (R : Type*) [CommRing R] :
    slSubmodule n R ≃ₗ[R] (SlIndex n → R) where
  toFun X p := X.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨Matrix.of fun i j =>
      if h : (i, j) = (0, 0) then
        - ∑ k : {k : Fin n // k ≠ 0}, v (diagSlIndex k)
      else v ⟨(i, j), h⟩,
    by
      rw [slSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply]
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
      simp only [↓reduceDIte]
      have hrest : ∑ x ∈ Finset.univ.erase (0 : Fin n),
          (if h : (x, x) = (0, 0) then -∑ k : {k : Fin n // k ≠ 0}, v (diagSlIndex k)
           else v ⟨(x, x), h⟩) =
          ∑ k : {k : Fin n // k ≠ 0}, v (diagSlIndex k) := by
        symm
        refine Finset.sum_bij (fun (k : {k : Fin n // k ≠ 0}) _ => k.1) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩
        · intro k₁ _ k₂ _ h; exact Subtype.ext h
        · intro x hx
          exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩
        · intro k _
          have hk : (k.1, k.1) ≠ (0, 0) := fun h => k.2 (congr_arg Prod.fst h)
          simp [hk, diagSlIndex]
      rw [hrest, neg_add_cancel]⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    by_cases h : (i, j) = (0, 0)
    · have hi : i = 0 := congr_arg Prod.fst h
      have hj : j = 0 := congr_arg Prod.snd h
      subst hi; subst hj
      simp only [↓reduceDIte]
      have htr : Matrix.trace X.1 = 0 := slSubmodule_trace_zero X
      unfold Matrix.trace Matrix.diag at htr
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))] at htr
      have hsub : ∑ k : {k : Fin n // k ≠ 0}, X.1 k.1 k.1 =
          ∑ k ∈ Finset.univ.erase (0 : Fin n), X.1 k k := by
        refine Finset.sum_bij (fun (k : {k : Fin n // k ≠ 0}) _ => k.1) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩
        · intro k₁ _ k₂ _ h; exact Subtype.ext h
        · intro x hx; exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩
        · intro k _; rfl
      change -(∑ k : {k : Fin n // k ≠ 0}, X.1 k.1 k.1) = X.1 0 0
      rw [hsub]
      exact (eq_neg_of_add_eq_zero_left (add_comm (X.1 0 0) _ ▸ htr)).symm
    · simp [h]
  right_inv v := by
    funext p
    change (if h : (p.1.1, p.1.2) = (0, 0) then
      - ∑ k : {k : Fin n // k ≠ 0}, v (diagSlIndex k)
      else v ⟨(p.1.1, p.1.2), h⟩) = v p
    have hp : (p.1.1, p.1.2) ≠ (0, 0) := p.2
    simp [hp]

/-- Conjugation `X ↦ g X g⁻¹` as an `R`-linear automorphism of `sl_n(R)`. -/
def adjointOnSl {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    slSubmodule n R ≃ₗ[R] slSubmodule n R where
  toFun X := ⟨g.val * X.1 * (g⁻¹ : GL (Fin n) R).val, by
    show Matrix.trace (g.val * X.1 * (g⁻¹ : GL (Fin n) R).val) = 0
    rw [Matrix.trace_mul_cycle, gl_inv_mul_val, Matrix.one_mul]
    exact slSubmodule_trace_zero X⟩
  map_add' X Y := by
    apply Subtype.ext
    change g.val * (X.1 + Y.1) * (g⁻¹ : GL (Fin n) R).val =
      g.val * X.1 * (g⁻¹ : GL (Fin n) R).val + g.val * Y.1 * (g⁻¹ : GL (Fin n) R).val
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    apply Subtype.ext
    change g.val * (c • X.1) * (g⁻¹ : GL (Fin n) R).val =
      c • (g.val * X.1 * (g⁻¹ : GL (Fin n) R).val)
    simp
  invFun X := ⟨(g⁻¹ : GL (Fin n) R).val * X.1 * g.val, by
    show Matrix.trace ((g⁻¹ : GL (Fin n) R).val * X.1 * g.val) = 0
    rw [Matrix.trace_mul_cycle, gl_mul_inv_val, Matrix.one_mul]
    exact slSubmodule_trace_zero X⟩
  left_inv X := by
    apply Subtype.ext
    change (g⁻¹ : GL (Fin n) R).val * (g.val * X.1 * (g⁻¹ : GL (Fin n) R).val) * g.val = X.1
    calc (g⁻¹ : GL (Fin n) R).val * (g.val * X.1 * (g⁻¹ : GL (Fin n) R).val) * g.val
        = ((g⁻¹ : GL (Fin n) R).val * g.val) * X.1 * ((g⁻¹ : GL (Fin n) R).val * g.val) := by
            simp [Matrix.mul_assoc]
      _ = X.1 := by rw [gl_inv_mul_val]; simp
  right_inv X := by
    apply Subtype.ext
    change g.val * ((g⁻¹ : GL (Fin n) R).val * X.1 * g.val) * (g⁻¹ : GL (Fin n) R).val = X.1
    calc g.val * ((g⁻¹ : GL (Fin n) R).val * X.1 * g.val) * (g⁻¹ : GL (Fin n) R).val
        = (g.val * (g⁻¹ : GL (Fin n) R).val) * X.1 * (g.val * (g⁻¹ : GL (Fin n) R).val) := by
            simp [Matrix.mul_assoc]
      _ = X.1 := by rw [gl_mul_inv_val]; simp

@[simp]
theorem adjointOnSl_val {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) (X : slSubmodule n R) :
    (adjointOnSl g X).1 = g.val * X.1 * (g⁻¹ : GL (Fin n) R).val := rfl

/-- Adjoint matrix representation `Ad : GL_n(R) →* GL_{n^2 - 1}(R)` in the basis `SlIndex n`. -/
def adjointGL {n : ℕ} [NeZero n] {R : Type*} [CommRing R] :
    GL (Fin n) R →* GL (SlIndex n) R where
  toFun g :=
    let e : (SlIndex n → R) ≃ₗ[R] (SlIndex n → R) :=
      (slCoordEquiv n R).symm.trans ((adjointOnSl g).trans (slCoordEquiv n R))
    ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp]; simp,
      by rw [← LinearMap.toMatrix'_comp]; simp⟩
  map_one' := by
    apply Units.ext
    change LinearMap.toMatrix' _ = 1
    rw [← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext; intro v; funext p
    have h1 : adjointOnSl (1 : GL (Fin n) R) ((slCoordEquiv n R).symm v) = (slCoordEquiv n R).symm v := by
      apply Subtype.ext
      rw [adjointOnSl_val]
      simp
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearMap.id_apply, h1]
    exact congr_fun ((slCoordEquiv n R).apply_symm_apply v) p
  map_mul' a b := by
    apply Units.ext
    change LinearMap.toMatrix' _ = LinearMap.toMatrix' _ * LinearMap.toMatrix' _
    rw [← LinearMap.toMatrix'_comp]
    congr 1
    apply LinearMap.ext; intro v; funext p
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
    change (adjointOnSl (a * b) ((slCoordEquiv n R).symm v)).1 p.1.1 p.1.2 =
      (adjointOnSl a (adjointOnSl b ((slCoordEquiv n R).symm v))).1 p.1.1 p.1.2
    simp only [adjointOnSl_val, Units.val_mul, gl_mul_inv_rev_val, Matrix.mul_assoc]

theorem adjointGL_scalar {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (u : Rˣ) :
    adjointGL (Matrix.GeneralLinearGroup.scalar (Fin n) u) = 1 := by
  apply Units.ext
  change LinearMap.toMatrix' _ = 1
  rw [← LinearMap.toMatrix'_id]
  congr 1
  apply LinearMap.ext; intro v; funext p
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearMap.id_apply]
  have hact : adjointOnSl (Matrix.GeneralLinearGroup.scalar (Fin n) u) ((slCoordEquiv n R).symm v) =
      (slCoordEquiv n R).symm v := by
    apply Subtype.ext
    rw [adjointOnSl_val, gl_scalar_val, gl_scalar_inv_val]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      Units.inv_mul, one_smul]
  rw [hact]
  exact congr_fun ((slCoordEquiv n R).apply_symm_apply v) p

/-- Faithful adjoint matrix representation `Ad : PGL(n, R) →* GL_{n^2 - 1}(R)` lifted from `GL_n(R)`. -/
def adjointPGL {n : ℕ} [NeZero n] {R : Type*} [CommRing R] :
    PGL(n, R) →* GL (SlIndex n) R :=
  Matrix.ProjGenLinGroup.lift (adjointGL (n := n) (R := R)) (by
    apply MonoidHom.ext
    intro u
    exact adjointGL_scalar (n := n) u)

/-- Exact adjoint trace identity valid over EVERY commutative ring `R` and every `n ≥ 1`
(the paper, eq. (17.1)): `tr(Ad(g)) = tr(g) tr(g⁻¹) - 1`. -/
theorem adjointGL_trace {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    (adjointGL g).val.trace = g.val.trace * (g⁻¹ : GL (Fin n) R).val.trace - 1 := by
  have hdiag : ∀ p : SlIndex n,
      (adjointGL g).val p p =
        g.val p.1.1 p.1.1 * (g⁻¹ : GL (Fin n) R).val p.1.2 p.1.2 -
          (if p.1.1 = p.1.2 then g.val p.1.1 0 * (g⁻¹ : GL (Fin n) R).val 0 p.1.1 else 0) := by
    intro p
    change (LinearMap.toMatrix' ((slCoordEquiv n R).symm.trans ((adjointOnSl g).trans (slCoordEquiv n R))).toLinearMap) p p = _
    rw [LinearMap.toMatrix'_apply]
    have heval : ((slCoordEquiv n R).symm.trans ((adjointOnSl g).trans (slCoordEquiv n R))).toLinearMap
        (Pi.single p 1) p =
        (g.val * ((slCoordEquiv n R).symm (Pi.single p 1)).1 *
          (g⁻¹ : GL (Fin n) R).val) p.1.1 p.1.2 := by
      simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply]
      exact congr_fun (congr_fun (adjointOnSl_val g ((slCoordEquiv n R).symm (Pi.single p 1))) p.1.1) p.1.2
    rw [heval]
    have hbasis : ((slCoordEquiv n R).symm (Pi.single p 1)).1 =
        Matrix.single p.1.1 p.1.2 (1 : R) -
          (if p.1.1 = p.1.2 then Matrix.single (0 : Fin n) (0 : Fin n) (1 : R) else 0) := by
      ext i j
      rw [Matrix.sub_apply]
      change (if h : (i, j) = (0, 0) then
        - ∑ k : {k : Fin n // k ≠ 0}, (Pi.single p (1 : R) : SlIndex n → R) (diagSlIndex k)
        else (Pi.single p (1 : R) : SlIndex n → R) ⟨(i, j), h⟩) = _
      by_cases hij : (i, j) = (0, 0)
      · have hi : i = 0 := congr_arg Prod.fst hij
        have hj : j = 0 := congr_arg Prod.snd hij
        subst hi; subst hj
        simp only [↓reduceDIte]
        have hp0 : ¬ (p.1.1 = 0 ∧ p.1.2 = 0) := fun ⟨h1, h2⟩ => p.2 (Prod.ext h1 h2)
        have hsum : ∑ k : {k : Fin n // k ≠ 0},
            (Pi.single p (1 : R) : SlIndex n → R) (diagSlIndex k) =
            if p.1.1 = p.1.2 then (1 : R) else 0 := by
          by_cases hpeq : p.1.1 = p.1.2
          · simp only [hpeq, ↓reduceIte]
            have hpne : p.1.2 ≠ 0 := fun h => hp0 ⟨hpeq.trans h, h⟩
            let k0 : {k : Fin n // k ≠ 0} := ⟨p.1.2, hpne⟩
            rw [Finset.sum_eq_single k0]
            · have hpe : diagSlIndex k0 = p := by
                apply Subtype.ext; exact Prod.ext hpeq.symm rfl
              rw [hpe, Pi.single_eq_same]
            · intro k _ hk
              have hne : diagSlIndex k ≠ p := by
                intro h
                exact hk (Subtype.ext (congr_arg (fun q : SlIndex n => q.1.2) h))
              rw [Pi.single_eq_of_ne hne]
            · intro hmem; exact absurd (Finset.mem_univ k0) hmem
          · simp only [hpeq, ↓reduceIte]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hne : diagSlIndex k ≠ p := by
              intro h
              have h1 := congr_arg (fun q : SlIndex n => q.1.1) h
              have h2 := congr_arg (fun q : SlIndex n => q.1.2) h
              exact hpeq (h1.symm.trans h2)
            rw [Pi.single_eq_of_ne hne]
        rw [hsum]
        have hsing0 : Matrix.single p.1.1 p.1.2 (1 : R) 0 0 = 0 := by
          rw [Matrix.single_apply]
          simp [hp0]
        rw [hsing0]
        split_ifs with h1
        · rw [Matrix.single_apply]; simp
        · simp
      · simp only [hij, ↓reduceDIte]
        have hpeq : (⟨(i, j), hij⟩ : SlIndex n) = p ↔ p.1.1 = i ∧ p.1.2 = j := by
          constructor
          · intro h; rw [← h]; exact ⟨rfl, rfl⟩
          · rintro ⟨h1, h2⟩; apply Subtype.ext; exact Prod.ext h1.symm h2.symm
        have hnot00 : ¬ ((0 : Fin n) = i ∧ (0 : Fin n) = j) := fun ⟨h1, h2⟩ =>
          hij (Prod.ext h1.symm h2.symm)
        have hsing0 : Matrix.single (0 : Fin n) (0 : Fin n) (1 : R) i j = 0 := by
          rw [Matrix.single_apply]; simp [hnot00]
        by_cases hmatch : (⟨(i, j), hij⟩ : SlIndex n) = p
        · rw [hmatch, Pi.single_eq_same]
          have ⟨h1, h2⟩ := hpeq.mp hmatch
          rw [Matrix.single_apply]
          split_ifs <;> simp_all
        · rw [Pi.single_eq_of_ne hmatch]
          have hnm : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => hmatch (hpeq.mpr h)
          rw [Matrix.single_apply]
          split_ifs <;> simp_all
    rw [hbasis]
    have hsingle : ∀ (a b r c : Fin n),
        (g.val * Matrix.single a b (1 : R) * (g⁻¹ : GL (Fin n) R).val) r c =
          g.val r a * (g⁻¹ : GL (Fin n) R).val b c := fun a b r c => by
      simp only [Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hka; simp [Ne.symm hka]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro l _ hlb
        have : ∑ k : Fin n, g.val r k * (if a = k ∧ b = l then (1 : R) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [Ne.symm hlb]
        rw [this, zero_mul]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    split_ifs with heq
    · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hsingle, hsingle, heq]
    · rw [sub_zero, hsingle, sub_zero]
  unfold Matrix.trace Matrix.diag
  simp_rw [hdiag]
  rw [Finset.sum_sub_distrib]
  have hsum1 : ∑ p : SlIndex n, g.val p.1.1 p.1.1 * (g⁻¹ : GL (Fin n) R).val p.1.2 p.1.2 =
      (∑ i : Fin n, g.val i i) * (∑ j : Fin n, (g⁻¹ : GL (Fin n) R).val j j) -
        g.val 0 0 * (g⁻¹ : GL (Fin n) R).val 0 0 := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hprod : Finset.univ ×ˢ Finset.univ = (Finset.univ : Finset (Fin n × Fin n)) := rfl
    rw [hprod, ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : Fin n), (0 : Fin n)))]
    have hbij : ∑ p : SlIndex n, g.val p.1.1 p.1.1 * (g⁻¹ : GL (Fin n) R).val p.1.2 p.1.2 =
        ∑ q ∈ Finset.univ.erase ((0 : Fin n), (0 : Fin n)),
          g.val q.1 q.1 * (g⁻¹ : GL (Fin n) R).val q.2 q.2 := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩
      · intro p₁ _ p₂ _ h; exact Subtype.ext h
      · intro q hq; exact ⟨⟨q, (Finset.mem_erase.mp hq).1⟩, Finset.mem_univ _, rfl⟩
      · intro p _; rfl
    rw [hbij]
    ring
  have hsum2 : ∑ p : SlIndex n,
      (if p.1.1 = p.1.2 then g.val p.1.1 0 * (g⁻¹ : GL (Fin n) R).val 0 p.1.1 else 0) =
      1 - g.val 0 0 * (g⁻¹ : GL (Fin n) R).val 0 0 := by
    have hbij : ∑ p : SlIndex n,
        (if p.1.1 = p.1.2 then g.val p.1.1 0 * (g⁻¹ : GL (Fin n) R).val 0 p.1.1 else 0) =
        ∑ i ∈ Finset.univ.erase (0 : Fin n), g.val i 0 * (g⁻¹ : GL (Fin n) R).val 0 i := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ => p.1.1) ?_ ?_ ?_ ?_
      · intro p hp
        have heq : p.1.1 = p.1.2 := (Finset.mem_filter.mp hp).2
        have hne : p.1.1 ≠ 0 := fun h => p.2 (Prod.ext h (heq.symm.trans h))
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁.1.1 = p₁.1.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1.1 = p₂.1.2 := (Finset.mem_filter.mp hp₂).2
        apply Subtype.ext
        exact Prod.ext h (h1.symm.trans (h.trans h2))
      · intro i hi
        have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
        refine ⟨⟨(i, i), fun h => hne (congr_arg Prod.fst h)⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro p _; rfl
    rw [hbij]
    have hinvg : ∑ i : Fin n, (g⁻¹ : GL (Fin n) R).val 0 i * g.val i 0 = 1 := by
      have h1 : ((g⁻¹ : GL (Fin n) R).val * g.val) 0 0 = 1 := by
        rw [gl_inv_mul_val]; simp
      simpa [Matrix.mul_apply] using h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))] at hinvg
    have hcomm : ∑ i ∈ Finset.univ.erase (0 : Fin n), g.val i 0 * (g⁻¹ : GL (Fin n) R).val 0 i =
        ∑ i ∈ Finset.univ.erase (0 : Fin n), (g⁻¹ : GL (Fin n) R).val 0 i * g.val i 0 :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    have h00 : g.val 0 0 * (g⁻¹ : GL (Fin n) R).val 0 0 =
        (g⁻¹ : GL (Fin n) R).val 0 0 * g.val 0 0 := mul_comm _ _
    rw [h00]
    exact eq_sub_of_add_eq' hinvg
  rw [hsum1, hsum2]
  ring

/-- Faithfulness of the adjoint representation `adjointPGL : PGL(n, R) →* GL_{n^2 - 1}(R)`
for every `n ≥ 2` and EVERY commutative ring `R`! -/
theorem adjointPGL_injective {n : ℕ} [NeZero n] (_hn : 2 ≤ n) {R : Type*} [CommRing R] :
    Function.Injective (adjointPGL (n := n) (R := R)) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar]
  have hq' : adjointGL g = 1 := hq
  have hfix : ∀ X : slSubmodule n R, g.val * X.1 = X.1 * g.val := by
    intro X
    have hadj : adjointOnSl g X = X := by
      apply (slCoordEquiv n R).injective
      have hmat : (adjointGL g).val = 1 := congr_arg Units.val hq'
      have hv := congr_arg (fun M => Matrix.mulVec M (slCoordEquiv n R X)) hmat
      simp only [Matrix.one_mulVec] at hv
      have hmul : Matrix.mulVec (adjointGL g).val (slCoordEquiv n R X) =
          slCoordEquiv n R (adjointOnSl g X) := by
        change LinearMap.toMatrix' _ *ᵥ slCoordEquiv n R X = _
        rw [LinearMap.toMatrix'_mulVec]
        simp
      rw [← hmul, hv]
    have hX : g.val * X.1 * (g⁻¹ : GL (Fin n) R).val = X.1 := by
      simpa [adjointOnSl_val] using congr_arg Subtype.val hadj
    calc g.val * X.1 = (g.val * X.1 * (g⁻¹ : GL (Fin n) R).val) * g.val := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, gl_inv_mul_val, Matrix.mul_one]
      _ = X.1 * g.val := by rw [hX]
  have hoff : ∀ i j : Fin n, i ≠ j → g.val i j = 0 := by
    intro i j hij
    have hE : (Matrix.single j i (1 : R)) ∈ slSubmodule n R := by
      show Matrix.trace (Matrix.single j i (1 : R)) = 0
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.single_apply]
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hij.symm
      · rfl
    have hc := congr_fun (congr_fun (hfix ⟨Matrix.single j i 1, hE⟩) i) i
    simp only [Matrix.mul_apply, Matrix.single_apply] at hc
    rw [Finset.sum_eq_single j, Finset.sum_eq_single i] at hc
    · simp only [and_self, ↓reduceIte, mul_one, Ne.symm hij, false_and, zero_mul] at hc
      exact hc
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro k _ hkj; simp [hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdiag : ∀ i j : Fin n, g.val i i = g.val j j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · have hE : (Matrix.single i j (1 : R)) ∈ slSubmodule n R := by
        show Matrix.trace (Matrix.single i j (1 : R)) = 0
        unfold Matrix.trace Matrix.diag
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Matrix.single_apply]
        split_ifs with h
        · exact absurd (h.1.trans h.2.symm) hij
        · rfl
      have hc := congr_fun (congr_fun (hfix ⟨Matrix.single i j 1, hE⟩) i) j
      simp only [Matrix.mul_apply, Matrix.single_apply] at hc
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j] at hc
      · simp at hc; exact hc
      · intro k _ hkj; simp [hkj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hu : IsUnit (g.val 0 0) := by
    have hmul : (g.val * (g⁻¹ : GL (Fin n) R).val) 0 0 = 1 := by
      rw [gl_mul_inv_val]; simp
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin n)] at hmul
    · exact isUnit_iff_exists_inv.mpr ⟨(g⁻¹ : GL (Fin n) R).val 0 0, hmul⟩
    · intro k _ hk0
      rw [hoff 0 k hk0.symm, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin n)) h0
  refine ⟨hu.unit, ?_⟩
  apply Units.ext
  ext i j
  rw [gl_scalar_val]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    IsUnit.unit_spec]
  by_cases hij : i = j
  · subst hij; simp [hdiag i 0]
  · simp [hij, hoff i j hij]

/-- Adjoint Frobenius trace `a_v = (∑ α_i)(∑ α_i⁻¹) - 1 = tr(g_v) tr(g_v⁻¹) - 1`
(the paper eq. (17.1)). Independent of the normalization shift `q_v^{-h}`. -/
def satakeAdjointTrace {n : ℕ} (α : Fin n → ℂ) : ℂ :=
  (∑ i : Fin n, α i) * (∑ i : Fin n, (α i)⁻¹) - 1

/-- Adjoint trace field `K_ad = ℚ(a_v : v good) ⊆ ℂ` generated by the adjoint Frobenius traces
at all good (unramified) places of the unitary normalization `V_R / W_R` (eq. (17.1)). -/
def adjointTraceField (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V_R W_R : Submodule ℂ (AdelicGL F n → ℂ)) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    {a : ℂ | ∃ (v : HeightOneSpectrum (𝓞 F)) (α : Fin n → ℂ),
      SatakeAt F n V_R W_R v α ∧ (∀ i, α i ≠ 0) ∧ a = satakeAdjointTrace α}

/-! ### 3. Automorphisms `Aut(PGL_n) = PGL_n ⋊ {1, τ}`, Forms `G_u`, and Integral Models over `𝓞_u` -/

theorem invTransposeGL_val {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    (invTransposeGL g).val = (g⁻¹ : GL (Fin n) R).val.transpose := by
  have h1 : (invTransposeGL g).val * g.val.transpose = 1 := (invTransposeGL g).val_inv
  have h2 : g.val.transpose * (g⁻¹ : GL (Fin n) R).val.transpose = 1 := by
    rw [← Matrix.transpose_mul, gl_inv_mul_val, Matrix.transpose_one]
  calc (invTransposeGL g).val
      = (invTransposeGL g).val * 1 := (Matrix.mul_one _).symm
    _ = (invTransposeGL g).val * (g.val.transpose * (g⁻¹ : GL (Fin n) R).val.transpose) := by rw [h2]
    _ = ((invTransposeGL g).val * g.val.transpose) * (g⁻¹ : GL (Fin n) R).val.transpose := by
          rw [Matrix.mul_assoc]
    _ = (g⁻¹ : GL (Fin n) R).val.transpose := by rw [h1, Matrix.one_mul]

theorem invTransposeGL_inv_val {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    ((invTransposeGL g)⁻¹ : GL (Fin n) R).val = g.val.transpose := by
  unfold invTransposeGL
  rfl

theorem invTransposeGL_invol {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    invTransposeGL (invTransposeGL g) = g := by
  apply Units.ext
  rw [invTransposeGL_val, invTransposeGL_inv_val, Matrix.transpose_transpose]

/-- Inverse-transpose automorphism `g ↦ g⁻ᵀ` on `GL_n(R)`. -/
def invTransposeGLEquiv {n : ℕ} {R : Type*} [CommRing R] :
    GL (Fin n) R ≃* GL (Fin n) R where
  toFun := invTransposeGL
  invFun := invTransposeGL
  left_inv := invTransposeGL_invol
  right_inv := invTransposeGL_invol
  map_mul' a b := by
    apply Units.ext
    rw [invTransposeGL_val, Units.val_mul, invTransposeGL_val, invTransposeGL_val,
      gl_mul_inv_rev_val, Matrix.transpose_mul]

/-- Inverse-transpose automorphism `g ↦ g⁻ᵀ` on `PGL(n, R)`. -/
def invTransposePGL {n : ℕ} {R : Type*} [CommRing R] :
    PGL(n, R) ≃* PGL(n, R) :=
  let fwd : PGL(n, R) →* PGL(n, R) :=
    Matrix.ProjGenLinGroup.lift (Matrix.ProjGenLinGroup.mk.comp invTransposeGLEquiv.toMonoidHom) (by
      ext u
      change Matrix.ProjGenLinGroup.mk (invTransposeGL (Matrix.GeneralLinearGroup.scalar (Fin n) u)) = 1
      have hsc : invTransposeGL (Matrix.GeneralLinearGroup.scalar (Fin n) u) =
          Matrix.GeneralLinearGroup.scalar (Fin n) u⁻¹ := by
        apply Units.ext
        rw [invTransposeGL_val, gl_scalar_inv_val, gl_scalar_val]
        simp
      rw [hsc, Matrix.ProjGenLinGroup.mk_scalar])
  { toFun := fwd
    invFun := fwd
    left_inv := fun q => by
      induction q using Matrix.ProjGenLinGroup.induction_on with | mk g =>
      change Matrix.ProjGenLinGroup.mk (invTransposeGL (invTransposeGL g)) =
        Matrix.ProjGenLinGroup.mk g
      rw [invTransposeGL_invol]
    right_inv := fun q => by
      induction q using Matrix.ProjGenLinGroup.induction_on with | mk g =>
      change Matrix.ProjGenLinGroup.mk (invTransposeGL (invTransposeGL g)) =
        Matrix.ProjGenLinGroup.mk g
      rw [invTransposeGL_invol]
    map_mul' := fwd.map_mul }

@[simp]
theorem invTransposePGL_invTransposePGL {n : ℕ} {R : Type*} [CommRing R] (g : PGL(n, R)) :
    invTransposePGL (invTransposePGL g) = g :=
  invTransposePGL.left_inv g

/-- Inverse-transpose automorphism `g ↦ g⁻ᵀ` on `SL(n, R)`. -/
def invTransposeSL {n : ℕ} {R : Type*} [CommRing R] :
    SL(n, R) ≃* SL(n, R) where
  toFun g := ⟨(g⁻¹ : SL(n, R)).1.transpose, by rw [Matrix.det_transpose]; exact (g⁻¹ : SL(n, R)).2⟩
  invFun g := ⟨(g⁻¹ : SL(n, R)).1.transpose, by rw [Matrix.det_transpose]; exact (g⁻¹ : SL(n, R)).2⟩
  left_inv g := by
    apply Subtype.ext
    let a : SL(n, R) := ⟨(g⁻¹ : SL(n, R)).1.transpose, by rw [Matrix.det_transpose]; exact (g⁻¹ : SL(n, R)).2⟩
    let b : SL(n, R) := ⟨g.1.transpose, by rw [Matrix.det_transpose]; exact g.2⟩
    have hmul : a * b = (1 : SL(n, R)) := by
      apply Subtype.ext
      change (g⁻¹ : SL(n, R)).1.transpose * g.1.transpose = 1
      rw [← Matrix.transpose_mul]
      have hg : g.1 * (g⁻¹ : SL(n, R)).1 = 1 := congr_arg Subtype.val (mul_inv_cancel g)
      rw [hg, Matrix.transpose_one]
    have hinv : a⁻¹ = b := (eq_inv_of_mul_eq_one_right hmul).symm
    change (a⁻¹ : SL(n, R)).1.transpose = g.1
    rw [hinv]
    exact Matrix.transpose_transpose g.1
  right_inv g := by
    apply Subtype.ext
    let a : SL(n, R) := ⟨(g⁻¹ : SL(n, R)).1.transpose, by rw [Matrix.det_transpose]; exact (g⁻¹ : SL(n, R)).2⟩
    let b : SL(n, R) := ⟨g.1.transpose, by rw [Matrix.det_transpose]; exact g.2⟩
    have hmul : a * b = (1 : SL(n, R)) := by
      apply Subtype.ext
      change (g⁻¹ : SL(n, R)).1.transpose * g.1.transpose = 1
      rw [← Matrix.transpose_mul]
      have hg : g.1 * (g⁻¹ : SL(n, R)).1 = 1 := congr_arg Subtype.val (mul_inv_cancel g)
      rw [hg, Matrix.transpose_one]
    have hinv : a⁻¹ = b := (eq_inv_of_mul_eq_one_right hmul).symm
    change (a⁻¹ : SL(n, R)).1.transpose = g.1
    rw [hinv]
    exact Matrix.transpose_transpose g.1
  map_mul' a b := by
    apply Subtype.ext
    change ((a * b)⁻¹ : SL(n, R)).1.transpose =
      (a⁻¹ : SL(n, R)).1.transpose * (b⁻¹ : SL(n, R)).1.transpose
    have hinv : ((a * b)⁻¹ : SL(n, R)).1 = (b⁻¹ : SL(n, R)).1 * (a⁻¹ : SL(n, R)).1 := by
      rw [_root_.mul_inv_rev]; rfl
    rw [hinv, Matrix.transpose_mul]

@[simp]
theorem invTransposeSL_invTransposeSL {n : ℕ} {R : Type*} [CommRing R] (g : SL(n, R)) :
    invTransposeSL (invTransposeSL g) = g :=
  invTransposeSL.left_inv g

/-- Negative-transpose Lie algebra automorphism `X ↦ -Xᵀ` on `sl_n(R)`. -/
def negTransposeLie {n : ℕ} {R : Type*} [CommRing R] :
    slSubmodule n R ≃ₗ[R] slSubmodule n R where
  toFun X := ⟨-X.1.transpose, by
    show Matrix.trace (-X.1.transpose) = 0
    rw [Matrix.trace_neg, Matrix.trace_transpose, slSubmodule_trace_zero X, neg_zero]⟩
  invFun X := ⟨-X.1.transpose, by
    show Matrix.trace (-X.1.transpose) = 0
    rw [Matrix.trace_neg, Matrix.trace_transpose, slSubmodule_trace_zero X, neg_zero]⟩
  left_inv X := by apply Subtype.ext; simp
  right_inv X := by apply Subtype.ext; simp
  map_add' X Y := by apply Subtype.ext; simp [Matrix.transpose_add, add_comm]
  map_smul' c X := by apply Subtype.ext; simp [Matrix.transpose_smul]

/-- Functorial map `PGL(n, R) →* PGL(n, S)` induced by a ring homomorphism `f : R →+* S`. -/
def mapPGL {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PGL(n, R) →* PGL(n, S) :=
  Matrix.ProjGenLinGroup.lift
    (Matrix.ProjGenLinGroup.mk.comp (Matrix.GeneralLinearGroup.map f))
    (by
      apply MonoidHom.ext
      intro u
      change Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.scalar (Fin n) u)) = 1
      have hsc : Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.scalar (Fin n) u) =
          Matrix.GeneralLinearGroup.scalar (Fin n) (Units.map f.toMonoidHom u) := by
        apply Units.ext
        change (Matrix.GeneralLinearGroup.scalar (Fin n) u : GL (Fin n) R).val.map f =
          (Matrix.GeneralLinearGroup.scalar (Fin n) (Units.map f.toMonoidHom u) : GL (Fin n) S).val
        rw [gl_scalar_val, gl_scalar_val]
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero, Units.coe_map]
        split_ifs <;> simp
      rw [hsc, Matrix.ProjGenLinGroup.mk_scalar])

/-- Functorial map `sl_n(R) → sl_n(S)` induced by a ring homomorphism `f : R →+* S`. -/
def mapSl {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (X : slSubmodule n R) : slSubmodule n S :=
  ⟨X.1.map f, by
    show Matrix.trace (X.1.map f) = 0
    unfold Matrix.trace Matrix.diag
    have h : ∑ i : Fin n, (X.1.map f) i i = f (Matrix.trace X.1) := by
      simp [Matrix.trace, Matrix.diag, map_sum]
    rw [h, slSubmodule_trace_zero X, map_zero]⟩

/-- The automorphism group `Aut(PGL_n)(R) = PGL(n, R) ⋊ {1, τ}` (type `A_{n-1}`, `n ≥ 3`):
`(h, false)` acts by inner conjugation `g ↦ h g h⁻¹`; `(h, true)` acts by `g ↦ h g⁻ᵀ h⁻¹`. -/
@[ext]
structure AutPGL (n : ℕ) (R : Type*) [CommRing R] where
  inner : PGL(n, R)
  outer : Bool

instance instGroupAutPGL (n : ℕ) (R : Type*) [CommRing R] : Group (AutPGL n R) where
  one := ⟨1, false⟩
  mul a b := ⟨a.inner * (if a.outer then invTransposePGL b.inner else b.inner), xor a.outer b.outer⟩
  inv a := ⟨if a.outer then invTransposePGL a.inner⁻¹ else a.inner⁻¹, a.outer⟩
  mul_assoc a b c := by
    apply AutPGL.ext
    · change (a.inner * (if a.outer then invTransposePGL b.inner else b.inner)) *
          (if xor a.outer b.outer then invTransposePGL c.inner else c.inner) =
        a.inner * (if a.outer then invTransposePGL (b.inner * (if b.outer then invTransposePGL c.inner else c.inner))
          else b.inner * (if b.outer then invTransposePGL c.inner else c.inner))
      cases a.outer <;> cases b.outer <;> simp [mul_assoc, map_mul]
    · change xor (xor a.outer b.outer) c.outer = xor a.outer (xor b.outer c.outer)
      cases a.outer <;> cases b.outer <;> cases c.outer <;> rfl
  one_mul a := by
    apply AutPGL.ext
    · change (1 : PGL(n, R)) * (if false = true then invTransposePGL a.inner else a.inner) = a.inner
      simp
    · change xor false a.outer = a.outer
      cases a.outer <;> rfl
  mul_one a := by
    apply AutPGL.ext
    · change a.inner * (if a.outer then invTransposePGL (1 : PGL(n, R)) else 1) = a.inner
      cases a.outer <;> simp
    · change xor a.outer false = a.outer
      cases a.outer <;> rfl
  inv_mul_cancel a := by
    apply AutPGL.ext
    · change (if a.outer then invTransposePGL a.inner⁻¹ else a.inner⁻¹) *
          (if a.outer then invTransposePGL a.inner else a.inner) = 1
      cases a.outer
      · simp
      · simp
    · change xor a.outer a.outer = false
      cases a.outer <;> rfl

@[simp] theorem AutPGL.one_inner {n : ℕ} {R : Type*} [CommRing R] :
    (1 : AutPGL n R).inner = 1 := rfl

@[simp] theorem AutPGL.one_outer {n : ℕ} {R : Type*} [CommRing R] :
    (1 : AutPGL n R).outer = false := rfl

@[simp] theorem AutPGL.mul_inner {n : ℕ} {R : Type*} [CommRing R] (a b : AutPGL n R) :
    (a * b).inner = a.inner * (if a.outer then invTransposePGL b.inner else b.inner) := rfl

@[simp] theorem AutPGL.mul_outer {n : ℕ} {R : Type*} [CommRing R] (a b : AutPGL n R) :
    (a * b).outer = xor a.outer b.outer := rfl

private theorem mapPGL_invTranspose {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q : PGL(n, R)) : mapPGL f (invTransposePGL q) = invTransposePGL (mapPGL f q) := by
  induction q using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map f (invTransposeGL g)) =
    Matrix.ProjGenLinGroup.mk (invTransposeGL (Matrix.GeneralLinearGroup.map f g))
  congr 1; apply Units.ext
  change (invTransposeGL g).val.map f = (invTransposeGL (Matrix.GeneralLinearGroup.map f g)).val
  rw [invTransposeGL_val, invTransposeGL_val]
  have hinv : ((Matrix.GeneralLinearGroup.map f g)⁻¹ : GL (Fin n) S).val =
      (g⁻¹ : GL (Fin n) R).val.map f := by
    rw [← map_inv]; rfl
  rw [hinv]
  ext i j; rfl

/-- Functorial map `AutPGL n R →* AutPGL n S` induced by a ring homomorphism `f : R →+* S`. -/
def mapAutPGL {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    AutPGL n R →* AutPGL n S where
  toFun a := ⟨mapPGL f a.inner, a.outer⟩
  map_one' := by apply AutPGL.ext <;> simp
  map_mul' a b := by
    apply AutPGL.ext
    · cases ha : a.outer <;> simp [ha, map_mul, mapPGL_invTranspose]
    · simp

/-- Action of `α ∈ AutPGL n R` on `PGL(n, R)`. -/
def actPGL {n : ℕ} {R : Type*} [CommRing R] (α : AutPGL n R) :
    PGL(n, R) ≃* PGL(n, R) where
  toFun g := α.inner * (if α.outer then invTransposePGL g else g) * α.inner⁻¹
  invFun g :=
    let h := α.inner⁻¹ * g * α.inner
    if α.outer then invTransposePGL h else h
  left_inv g := by
    cases ha : α.outer <;> simp [mul_assoc]
  right_inv g := by
    cases ha : α.outer <;> simp [mul_assoc]
  map_mul' a b := by
    cases ha : α.outer <;> simp [mul_assoc]

/-- Conjugation of `SL(n, R)` by `PGL(n, R)` (independent of scalar lifts). -/
def conjSLByPGL {n : ℕ} {R : Type*} [CommRing R] (h : PGL(n, R)) (g : SL(n, R)) : SL(n, R) :=
  Quotient.liftOn h
    (fun u : GL (Fin n) R =>
      (⟨u.val * g.1 * (u⁻¹ : GL (Fin n) R).val, by
        rw [Matrix.det_mul, Matrix.det_mul, g.2, mul_one, ← Matrix.det_mul, gl_mul_inv_val,
          Matrix.det_one]⟩ : SL(n, R)))
    (fun u₁ u₂ heq => by
      have hrel : Matrix.ProjGenLinGroup.mk u₁ = Matrix.ProjGenLinGroup.mk u₂ := Quotient.sound heq
      rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hrel
      rcases hrel with ⟨c, rfl⟩
      apply Subtype.ext
      change u₁.val * g.1 * (u₁⁻¹ : GL (Fin n) R).val =
        (u₁ * Matrix.GeneralLinearGroup.scalar (Fin n) c).val * g.1 *
          ((u₁ * Matrix.GeneralLinearGroup.scalar (Fin n) c)⁻¹ : GL (Fin n) R).val
      rw [Units.val_mul, gl_mul_inv_rev_val, gl_scalar_val, gl_scalar_inv_val]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul,
        Units.inv_mul, one_smul, Matrix.mul_assoc])

private lemma conjSLByPGL_mk {n : ℕ} {R : Type*} [CommRing R] (u : GL (Fin n) R) (g : SL(n, R)) :
    (conjSLByPGL (Matrix.ProjGenLinGroup.mk u) g).1 = u.val * g.1 * (u⁻¹ : GL (Fin n) R).val := rfl

/-- Action of `α ∈ AutPGL n R` on the simply connected cover `SL(n, R)`. -/
def actSL {n : ℕ} {R : Type*} [CommRing R] (α : AutPGL n R) :
    SL(n, R) ≃* SL(n, R) where
  toFun g := conjSLByPGL α.inner (if α.outer then invTransposeSL g else g)
  invFun g :=
    let h := conjSLByPGL α.inner⁻¹ g
    if α.outer then invTransposeSL h else h
  left_inv g := by
    induction α.inner using Matrix.ProjGenLinGroup.induction_on with | mk u =>
    have hconj : ∀ x : SL(n, R),
        conjSLByPGL (Matrix.ProjGenLinGroup.mk u)⁻¹ (conjSLByPGL (Matrix.ProjGenLinGroup.mk u) x) = x := by
      intro x
      rw [← map_inv]
      apply Subtype.ext
      rw [conjSLByPGL_mk, conjSLByPGL_mk, inv_inv]
      calc (u⁻¹ : GL (Fin n) R).val * (u.val * x.1 * (u⁻¹ : GL (Fin n) R).val) * u.val
          = ((u⁻¹ : GL (Fin n) R).val * u.val) * x.1 * ((u⁻¹ : GL (Fin n) R).val * u.val) := by
              simp [Matrix.mul_assoc]
        _ = x.1 := by rw [gl_inv_mul_val]; simp
    cases ha : α.outer <;> simp [hconj]
  right_inv g := by
    induction α.inner using Matrix.ProjGenLinGroup.induction_on with | mk u =>
    have hconj : ∀ x : SL(n, R),
        conjSLByPGL (Matrix.ProjGenLinGroup.mk u) (conjSLByPGL (Matrix.ProjGenLinGroup.mk u)⁻¹ x) = x := by
      intro x
      rw [← map_inv]
      apply Subtype.ext
      rw [conjSLByPGL_mk, conjSLByPGL_mk, inv_inv]
      calc u.val * ((u⁻¹ : GL (Fin n) R).val * x.1 * u.val) * (u⁻¹ : GL (Fin n) R).val
          = (u.val * (u⁻¹ : GL (Fin n) R).val) * x.1 * (u.val * (u⁻¹ : GL (Fin n) R).val) := by
              simp [Matrix.mul_assoc]
        _ = x.1 := by rw [gl_mul_inv_val]; simp
    cases ha : α.outer <;> simp [hconj]
  map_mul' a b := by
    induction α.inner using Matrix.ProjGenLinGroup.induction_on with | mk u =>
    have hconj_mul : ∀ x y : SL(n, R),
        conjSLByPGL (Matrix.ProjGenLinGroup.mk u) (x * y) =
          conjSLByPGL (Matrix.ProjGenLinGroup.mk u) x * conjSLByPGL (Matrix.ProjGenLinGroup.mk u) y := by
      intro x y
      apply Subtype.ext
      rw [conjSLByPGL_mk]
      change u.val * (x.1 * y.1) * (u⁻¹ : GL (Fin n) R).val =
        (u.val * x.1 * (u⁻¹ : GL (Fin n) R).val) * (u.val * y.1 * (u⁻¹ : GL (Fin n) R).val)
      calc u.val * (x.1 * y.1) * (u⁻¹ : GL (Fin n) R).val
          = u.val * x.1 * ((u⁻¹ : GL (Fin n) R).val * u.val) * y.1 * (u⁻¹ : GL (Fin n) R).val := by
              rw [gl_inv_mul_val]; simp [Matrix.mul_assoc]
        _ = (u.val * x.1 * (u⁻¹ : GL (Fin n) R).val) * (u.val * y.1 * (u⁻¹ : GL (Fin n) R).val) := by
              simp [Matrix.mul_assoc]
    cases ha : α.outer <;> simp [hconj_mul]

/-- Compatibility of `SL(n, R) → PGL(n, R)` with `AutPGL n R`. -/
theorem toPGL_actSL {n : ℕ} {R : Type*} [CommRing R] (α : AutPGL n R) (g : SL(n, R)) :
    Matrix.SpecialLinearGroup.toPGL (actSL α g) = actPGL α (Matrix.SpecialLinearGroup.toPGL g) := by
  rcases α with ⟨h, out⟩
  induction h using Matrix.ProjGenLinGroup.induction_on with | mk u =>
  cases out
  · simp only [actSL, actPGL, MulEquiv.coe_mk, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
    rw [Matrix.SpecialLinearGroup.toPGL, MonoidHom.comp_apply, MonoidHom.comp_apply,
      ← map_inv, ← map_mul, ← map_mul]
    congr 1; apply Units.ext
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, conjSLByPGL_mk]
    rfl
  · simp only [actSL, actPGL, MulEquiv.coe_mk, Equiv.coe_fn_mk, ↓reduceIte]
    have htr : invTransposePGL (Matrix.SpecialLinearGroup.toPGL g) =
        Matrix.SpecialLinearGroup.toPGL (invTransposeSL g) := by
      change Matrix.ProjGenLinGroup.mk (invTransposeGL (Matrix.SpecialLinearGroup.toGL g)) =
        Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL (invTransposeSL g))
      congr 1; apply Units.ext
      rw [invTransposeGL_val]
      have hinv : ((Matrix.SpecialLinearGroup.toGL g)⁻¹ : GL (Fin n) R).val = (g⁻¹ : SL(n, R)).1 := by
        rw [← map_inv]; rfl
      rw [hinv]; rfl
    rw [htr, Matrix.SpecialLinearGroup.toPGL, MonoidHom.comp_apply, MonoidHom.comp_apply,
      ← map_inv, ← map_mul, ← map_mul]
    congr 1; apply Units.ext
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, conjSLByPGL_mk]
    rfl

/-- Compatibility of `mapPGL f` with `actPGL`. -/
theorem mapPGL_actPGL {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (α : AutPGL n R) (g : PGL(n, R)) :
    mapPGL f (actPGL α g) = actPGL (mapAutPGL f α) (mapPGL f g) := by
  cases ha : α.outer
  · simp [actPGL, mapAutPGL, map_mul, map_inv, ha]
  · simp [actPGL, mapAutPGL, map_mul, map_inv, ha, mapPGL_invTranspose]

/-- Compatibility of `SpecialLinearGroup.map f` with `actSL`. -/
theorem mapSL_actSL {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (α : AutPGL n R) (g : SL(n, R)) :
    Matrix.SpecialLinearGroup.map f (actSL α g) =
      actSL (mapAutPGL f α) (Matrix.SpecialLinearGroup.map f g) := by
  rcases α with ⟨h, out⟩
  induction h using Matrix.ProjGenLinGroup.induction_on with | mk u =>
  have hinv_u : ((Matrix.GeneralLinearGroup.map f u)⁻¹ : GL (Fin n) S).val =
      (u⁻¹ : GL (Fin n) R).val.map f := by
    rw [← map_inv]; rfl
  have hmap_mk : mapPGL f (Matrix.ProjGenLinGroup.mk u) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map f u) := rfl
  cases out
  · apply Subtype.ext
    simp only [actSL, mapAutPGL, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      Bool.false_eq_true, ↓reduceIte, hmap_mk, Matrix.SpecialLinearGroup.map_apply_coe,
      conjSLByPGL_mk]
    rw [hinv_u, map_mul, map_mul]; rfl
  · apply Subtype.ext
    have hinv_g : ((Matrix.SpecialLinearGroup.map f g)⁻¹ : SL(n, S)).1 =
        (g⁻¹ : SL(n, R)).1.map f := by
      rw [← map_inv]; rfl
    simp only [actSL, mapAutPGL, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      ↓reduceIte, hmap_mk, Matrix.SpecialLinearGroup.map_apply_coe, conjSLByPGL_mk]
    change (u.val * (g⁻¹ : SL(n, R)).1.transpose * (u⁻¹ : GL (Fin n) R).val).map f =
      (Matrix.GeneralLinearGroup.map f u).val *
        ((Matrix.SpecialLinearGroup.map f g)⁻¹ : SL(n, S)).1.transpose *
        ((Matrix.GeneralLinearGroup.map f u)⁻¹ : GL (Fin n) S).val
    rw [hinv_u, hinv_g, Matrix.map_mul, Matrix.map_mul]
    rfl

/-- Action of `α ∈ AutPGL n R` on the Lie algebra `sl_n(R)` (via adjoint differential). -/
def actLie {n : ℕ} {R : Type*} [CommRing R] (α : AutPGL n R) (X : slSubmodule n R) :
    slSubmodule n R :=
  Quotient.liftOn α.inner
    (fun u : GL (Fin n) R => adjointOnSl u (if α.outer then negTransposeLie X else X))
    (fun u₁ u₂ heq => by
      have hrel : Matrix.ProjGenLinGroup.mk u₁ = Matrix.ProjGenLinGroup.mk u₂ := Quotient.sound heq
      rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hrel
      rcases hrel with ⟨c, rfl⟩
      apply Subtype.ext
      rw [adjointOnSl_val, adjointOnSl_val, Units.val_mul, gl_mul_inv_rev_val, gl_scalar_val,
        gl_scalar_inv_val]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul,
        Units.inv_mul, one_smul, Matrix.mul_assoc])

/-- A 1-cocycle condition for `c : Γ → AutPGL n R` with respect to a group action `gal : Γ →* (R ≃+* R)`. -/
def IsAutPGLCocycle {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*} [CommRing R]
    (gal : Γ →* (R ≃+* R)) (c : Γ → AutPGL n R) : Prop :=
  ∀ σ τ : Γ, c (σ * τ) = c σ * mapAutPGL (gal σ).toRingHom (c τ)

/-- A `K`-form `G_u` of `PGL_n` over a field `K` (the paper §17.1 & §17.3):
split over a finite Galois extension `L / K` via a Galois 1-cocycle `c : Gal(L/K) → AutPGL n L`. -/
structure PGLForm (K : Type u) [Field K] (n : ℕ) where
  splitField : Type u
  [fieldInst : Field splitField]
  [algInst : Algebra K splitField]
  [finDimInst : FiniteDimensional K splitField]
  [galoisInst : IsGalois K splitField]
  cocycle : (splitField ≃ₐ[K] splitField) → AutPGL n splitField
  isCocycle : IsAutPGLCocycle
    ({ toFun := fun σ => σ.toRingEquiv
       map_one' := by ext x; rfl
       map_mul' := fun σ τ => by ext x; rfl } : (splitField ≃ₐ[K] splitField) →* (splitField ≃+* splitField))
    cocycle

attribute [instance] PGLForm.fieldInst PGLForm.algInst PGLForm.finDimInst PGLForm.galoisInst

/-- The group `G_u(K)` of `K`-rational points of a `K`-form `G_u` of `PGL_n`, realized as the
Galois-fixed subgroup `{g ∈ PGL(n, L) | ∀ σ ∈ Gal(L/K), c(σ)(σ(g)) = g}`. -/
def PGLForm.points {K : Type u} [Field K] {n : ℕ} (G : PGLForm K n) :
    Subgroup PGL(n, G.splitField) where
  carrier := {g | ∀ σ : G.splitField ≃ₐ[K] G.splitField,
    actPGL (G.cocycle σ) (mapPGL σ.toRingHom g) = g}
  one_mem' σ := by simp [actPGL, map_one]
  mul_mem' {a b} ha hb σ := by
    rw [map_mul, map_mul, ha σ, hb σ]
  inv_mem' {a} ha σ := by
    rw [map_inv, map_inv, ha σ]

/-- Canonical topology on `PGL(n, L)` induced by the faithful adjoint embedding
`adjointPGL : PGL(n, L) ↪ GL (SlIndex n) L` when `L` is a topological field. -/
@[instance_reducible]
def pglAdjointTopology {n : ℕ} [NeZero n] (L : Type*) [Field L] [TopologicalSpace L] :
    TopologicalSpace PGL(n, L) :=
  TopologicalSpace.induced (adjointPGL (n := n) (R := L)) inferInstance

/-- Canonical topology on `G_u(K)` inherited from `pglAdjointTopology` on `PGL(n, L)`
with `L = G.splitField` endowed with the canonical `K`-module topology `moduleTopology K L`
(the unique Hausdorff `K`-vector-space topology when `K` is a complete local field). -/
@[instance_reducible]
def PGLForm.pointsTopology {K : Type u} [Field K] [TopologicalSpace K] {n : ℕ} [NeZero n]
    (G : PGLForm K n) : TopologicalSpace G.points :=
  letI : TopologicalSpace G.splitField := moduleTopology K G.splitField
  @instTopologicalSpaceSubtype PGL(n, G.splitField) (fun g => g ∈ G.points)
    (pglAdjointTopology G.splitField)

/-- Smooth reductive integral model `G_u` of `PGL_n` over a local ring `𝓞_u` (the paper
Theorem H & §18.2), obtained by finite unramified Galois descent from a local ring `𝓞` over `𝓞_u`
with Galois group `Γ` and integral 1-cocycle `c : Γ → AutPGL n 𝓞`. -/
structure IntegralPGLModel (𝓞_u : Type u) [CommRing 𝓞_u] [IsLocalRing 𝓞_u] (n : ℕ) where
  splitRing : Type u
  [commRingInst : CommRing splitRing]
  [localRingInst : IsLocalRing splitRing]
  [algInst : Algebra 𝓞_u splitRing]
  [moduleFiniteInst : Module.Finite 𝓞_u splitRing]
  algMap_injective : Function.Injective (algebraMap 𝓞_u splitRing)
  [isLocalHomInst : IsLocalHom (algebraMap 𝓞_u splitRing)]
  unramified : Ideal.map (algebraMap 𝓞_u splitRing) (IsLocalRing.maximalIdeal 𝓞_u) =
    IsLocalRing.maximalIdeal splitRing
  galGroup : Type u
  [groupInst : Group galGroup]
  [finiteGal : Finite galGroup]
  galAct : galGroup →* (splitRing ≃+* splitRing)
  galAct_fix : ∀ (σ : galGroup) (x : 𝓞_u), galAct σ (algebraMap 𝓞_u splitRing x) = algebraMap 𝓞_u splitRing x
  fixedRing : ∀ x : splitRing, (∀ σ : galGroup, galAct σ x = x) →
    x ∈ Set.range (algebraMap 𝓞_u splitRing)
  galRes_injective : Function.Injective (fun σ : galGroup => IsLocalRing.ResidueField.mapEquiv (galAct σ))
  galRes_fixed : ∀ y : IsLocalRing.ResidueField splitRing,
    (∀ σ : galGroup, IsLocalRing.ResidueField.mapEquiv (galAct σ) y = y) →
    y ∈ Set.range (IsLocalRing.ResidueField.map (algebraMap 𝓞_u splitRing))
  cocycle : galGroup → AutPGL n splitRing
  isCocycle : IsAutPGLCocycle galAct cocycle

attribute [instance] IntegralPGLModel.commRingInst IntegralPGLModel.localRingInst
  IntegralPGLModel.algInst IntegralPGLModel.moduleFiniteInst IntegralPGLModel.isLocalHomInst
  IntegralPGLModel.groupInst IntegralPGLModel.finiteGal

/-- Residue field `κ_L` of the splitting local ring `𝓞`. -/
abbrev IntegralPGLModel.splitResidueField {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) :=
  IsLocalRing.ResidueField M.splitRing

/-- Residue reduction homomorphism `𝓞 →+* κ_L`. -/
def IntegralPGLModel.resHom {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) : M.splitRing →+* M.splitResidueField :=
  IsLocalRing.residue M.splitRing

/-- Induced Galois action on the residue field `κ_L` (since every ring automorphism of a local ring
preserves its unique maximal ideal). -/
def IntegralPGLModel.galRes {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) (σ : M.galGroup) :
    M.splitResidueField ≃+* M.splitResidueField :=
  IsLocalRing.ResidueField.mapEquiv (M.galAct σ)

theorem IntegralPGLModel.resHom_galAct {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) (σ : M.galGroup) (x : M.splitRing) :
    M.resHom (M.galAct σ x) = M.galRes σ (M.resHom x) := rfl

/-- Integral points `G_u(𝓞_u) ≤ PGL(n, 𝓞)` of the smooth reductive model `M`. -/
def IntegralPGLModel.intPoints {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) : Subgroup PGL(n, M.splitRing) where
  carrier := {g | ∀ σ : M.galGroup, actPGL (M.cocycle σ) (mapPGL (M.galAct σ).toRingHom g) = g}
  one_mem' σ := by simp [actPGL, map_one]
  mul_mem' {a b} ha hb σ := by
    rw [map_mul, map_mul, ha σ, hb σ]
  inv_mem' {a} ha σ := by
    rw [map_inv, map_inv, ha σ]

/-- Residue cocycle `\bar{c}(σ) ∈ AutPGL n κ_L`. -/
def IntegralPGLModel.resCocycle {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) (σ : M.galGroup) : AutPGL n M.splitResidueField :=
  mapAutPGL M.resHom (M.cocycle σ)

/-- Residue points `G_u(κ_u) ≤ PGL(n, κ_L)` of the smooth reductive model `M`. -/
def IntegralPGLModel.resPoints {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) : Subgroup PGL(n, M.splitResidueField) where
  carrier := {g | ∀ σ : M.galGroup, actPGL (M.resCocycle σ) (mapPGL (M.galRes σ).toRingHom g) = g}
  one_mem' σ := by simp [actPGL, map_one]
  mul_mem' {a b} ha hb σ := by
    rw [map_mul, map_mul, ha σ, hb σ]
  inv_mem' {a} ha σ := by
    rw [map_inv, map_inv, ha σ]

/-- Simply connected cover residue points `\tilde{G}_u(κ_u) ≤ SL(n, κ_L)`
(`SL_n(κ_u)` in the split case, `SU_n(κ_u)` in the unitary case). -/
def IntegralPGLModel.scResPoints {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) : Subgroup SL(n, M.splitResidueField) where
  carrier := {g | ∀ σ : M.galGroup,
    actSL (M.resCocycle σ) (Matrix.SpecialLinearGroup.map (M.galRes σ).toRingHom g) = g}
  one_mem' σ := by simp [map_one]
  mul_mem' {a b} ha hb σ := by
    rw [map_mul, map_mul, ha σ, hb σ]
  inv_mem' {a} ha σ := by
    rw [map_inv, map_inv, ha σ]

/-- Canonical simply-connected covering homomorphism `\tilde{G}_u(κ_u) →* G_u(κ_u)`. -/
def IntegralPGLModel.scCoverRes {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) : M.scResPoints →* M.resPoints where
  toFun g := ⟨Matrix.SpecialLinearGroup.toPGL g.1, fun σ => by
    have h1 : Matrix.SpecialLinearGroup.toPGL
        (actSL (M.resCocycle σ) (Matrix.SpecialLinearGroup.map (M.galRes σ).toRingHom g.1)) =
        Matrix.SpecialLinearGroup.toPGL g.1 := congr_arg Matrix.SpecialLinearGroup.toPGL (g.2 σ)
    rw [toPGL_actSL] at h1
    have hmap : Matrix.SpecialLinearGroup.toPGL
        (Matrix.SpecialLinearGroup.map (M.galRes σ).toRingHom g.1) =
        mapPGL (M.galRes σ).toRingHom (Matrix.SpecialLinearGroup.toPGL g.1) := by
      change Matrix.ProjGenLinGroup.mk _ = Matrix.ProjGenLinGroup.mk _
      congr 1; apply Units.ext; rfl
    rwa [hmap] at h1⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' a b := by apply Subtype.ext; exact map_mul _ a.1 b.1

/-- The residue plus subgroup `G_u(κ_u)^+ = im(\tilde{G}_u(κ_u) → G_u(κ_u))`
(`PSL_n(κ_u)` in the split case, `PSU_n(κ_u)` in the unitary case, Theorem H). -/
def IntegralPGLModel.resPlusSubgroup {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) : Subgroup M.resPoints :=
  M.scCoverRes.range

/-- Reduction modulo the maximal ideal `red : G_u(𝓞_u) →* G_u(κ_u)`. -/
def IntegralPGLModel.redHom {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) : M.intPoints →* M.resPoints where
  toFun g := ⟨mapPGL M.resHom g.1, fun σ => by
    have hcomp : ∀ x : PGL(n, M.splitRing),
        mapPGL (M.galRes σ).toRingHom (mapPGL M.resHom x) =
        mapPGL M.resHom (mapPGL (M.galAct σ).toRingHom x) := by
      intro x
      induction x using Matrix.ProjGenLinGroup.induction_on with | mk u =>
      rfl
    change actPGL (mapAutPGL M.resHom (M.cocycle σ))
      (mapPGL (M.galRes σ).toRingHom (mapPGL M.resHom g.1)) = mapPGL M.resHom g.1
    rw [hcomp, ← mapPGL_actPGL M.resHom (M.cocycle σ), g.2 σ]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' a b := by apply Subtype.ext; exact map_mul _ a.1 b.1

/-- The integral subgroup `P_u^+ = {g ∈ G_u(𝓞_u) | \bar{g} ∈ G_u(κ_u)^+}` (the paper Theorem H). -/
def IntegralPGLModel.PuPlus {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) : Subgroup M.intPoints :=
  M.resPlusSubgroup.comap M.redHom

/-- Integral Lie algebra `Lie(G_u)(𝓞_u) = {X ∈ sl_n(𝓞) | ∀ σ ∈ Γ, d(c(σ))(σ(X)) = X}` (§18.2). -/
def IntegralPGLModel.intLieAlgebra {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) : Set (slSubmodule n M.splitRing) :=
  {X | ∀ σ : M.galGroup, actLie (M.cocycle σ) (mapSl (M.galAct σ).toRingHom X) = X}

/-- Residue Lie algebra `Lie(G_u)(κ_u) = {X ∈ sl_n(κ_L) | ∀ σ ∈ Γ, d(\bar{c}(σ))(\bar{σ}(X)) = X}` (§18.3). -/
def IntegralPGLModel.resLieAlgebra {𝓞_u : Type u} [CommRing 𝓞_u] [IsLocalRing 𝓞_u] {n : ℕ}
    (M : IntegralPGLModel 𝓞_u n) : Set (slSubmodule n M.splitResidueField) :=
  {X | ∀ σ : M.galGroup, actLie (M.resCocycle σ) (mapSl (M.galRes σ).toRingHom X) = X}

/-! ### 4. Closed Commutator Subgroup `Δ_F`, Simultaneous Projective Image, and Split-Prime Lattice Image -/

/-- The closed commutator subgroup `Δ_F = \overline{[G_F, G_F]} ≤ G_F` in the Krull topology
(the paper Theorem H). -/
def closedCommutatorSubgroup (F : Type*) [Field F] : Subgroup (AbsGal F) :=
  (commutator (AbsGal F)).topologicalClosure

/-- Simultaneous projective homomorphism into a product of local/integral projective groups
`∏_{i ∈ I} H_i`. -/
def simultaneousProjHom {F : Type*} [Field F] {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    (proj : ∀ i : I, AbsGal F →* H i) : AbsGal F →* (∀ i : I, H i) :=
  MonoidHom.pi proj

/-- Simultaneous projective image `im_proj(Δ_F)` of the closed commutator subgroup `Δ_F ≤ G_F`
(the paper eq. (17.2)). -/
def simultaneousCommutatorProjImage (F : Type*) [Field F] {I : Type*} {H : I → Type*}
    [∀ i, Group (H i)] (proj : ∀ i : I, AbsGal F →* H i) : Subgroup (∀ i : I, H i) :=
  (closedCommutatorSubgroup F).map (simultaneousProjHom proj)

/-- The `SL_n(ℤ_ℓ)` subgroup inside `GL_n(ℤ_ℓ)` (for the split-prime lattice assertion of Theorem H). -/
def SLSubgroupZ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) : Subgroup (GL (Fin n) ℤ_[ℓ]) where
  carrier := {g | Matrix.GeneralLinearGroup.det g = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_inv, ha, inv_one]

/-- A rational prime `ℓ` splits completely in a Galois number field `E / ℚ`:
for every finite place `λ` of `E` over `ℓ`, `N(λ) = ℓ` and `ℓ` is a local uniformizer at `λ`
(so `E_λ ≃ ℚ_ℓ` and `𝓞_{E_λ} ≃ ℤ_ℓ`). -/
def SplitsCompletelyIn (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ lam : HeightOneSpectrum (𝓞 E), ((ℓ : 𝓞 E) ∈ lam.asIdeal) →
    placeNorm E lam = ℓ ∧
      Valued.v (algebraMap ℚ (lam.adicCompletion E) ℓ) = Multiplicative.ofAdd (-1 : ℤ)

/-! ### 5. Concrete Compiled Examples -/

/-- Example 5.1: Natural density of `∅` is `0` over `ℚ`. -/
theorem hasPlaceDensity_empty_rat : HasPlaceDensity ℚ ∅ 0 := by
  unfold HasPlaceDensity
  have hzero : ∀ X : ℕ,
      (Nat.card {v : HeightOneSpectrum (𝓞 ℚ) | v ∈ (∅ : Set _) ∧ placeNorm ℚ v ≤ X} : ℝ) /
      (Nat.card {v : HeightOneSpectrum (𝓞 ℚ) | placeNorm ℚ v ≤ X} : ℝ) = 0 := by
    intro X
    have hempty : IsEmpty {v : HeightOneSpectrum (𝓞 ℚ) | v ∈ (∅ : Set _) ∧ placeNorm ℚ v ≤ X} :=
      ⟨fun ⟨_, h, _⟩ => h⟩
    simp
  simp_rw [hzero]
  exact tendsto_const_nhds

/-- Example 5.2: `closedCommutatorSubgroup F` is closed and contains `commutator (AbsGal F)`. -/
theorem commutator_le_closedCommutatorSubgroup (F : Type*) [Field F] :
    commutator (AbsGal F) ≤ closedCommutatorSubgroup F :=
  Subgroup.le_topologicalClosure _

theorem closedCommutatorSubgroup_isClosed (F : Type*) [Field F] :
    IsClosed (closedCommutatorSubgroup F : Set (AbsGal F)) :=
  Subgroup.isClosed_topologicalClosure _

/-- Example 5.3: Split smooth reductive integral model of `PGL_n` over ANY local ring `𝓞_u`
(trivial Galois group `PUnit`, trivial cocycle `1`). -/
def splitIntegralPGLModel (𝓞_u : Type u) [CommRing 𝓞_u] [IsLocalRing 𝓞_u] (n : ℕ) :
    IntegralPGLModel 𝓞_u n where
  splitRing := 𝓞_u
  algMap_injective := Function.injective_id
  unramified := Ideal.map_id _
  galGroup := PUnit
  galAct := 1
  galAct_fix _ _ := rfl
  fixedRing x _ := ⟨x, rfl⟩
  galRes_injective := fun ⟨⟩ ⟨⟩ _ => rfl
  galRes_fixed y _ := ⟨y, by
    change IsLocalRing.ResidueField.map (RingHom.id 𝓞_u) y = y
    rw [IsLocalRing.ResidueField.map_id_apply]⟩
  cocycle _ := 1
  isCocycle _ _ := by apply AutPGL.ext <;> simp

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Concrete nontrivial unipotent matrix `I_3 + E_{0,1} ∈ SL(3, ℤ_5)`. -/
def sampleUnipSL3Z5 : SL(3, ℤ_[5]) :=
  ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], by
    rw [Matrix.det_fin_three]; norm_num⟩

/-- In the split integral model over `ℤ_5` (`n = 3`), the image of `sampleUnipSL3Z5` lies in
`P_u^+` and is genuinely nontrivial (`≠ 1`). -/
theorem sampleUnipSL3Z5_mem_PuPlus :
    let g : (splitIntegralPGLModel ℤ_[5] 3).intPoints :=
      ⟨Matrix.SpecialLinearGroup.toPGL sampleUnipSL3Z5, fun _ => by
        change actPGL (1 : AutPGL 3 ℤ_[5])
          (mapPGL (RingHom.id ℤ_[5]) (Matrix.SpecialLinearGroup.toPGL sampleUnipSL3Z5)) =
          Matrix.SpecialLinearGroup.toPGL sampleUnipSL3Z5
        have hid : mapPGL (RingHom.id ℤ_[5]) (Matrix.SpecialLinearGroup.toPGL sampleUnipSL3Z5) =
            Matrix.SpecialLinearGroup.toPGL sampleUnipSL3Z5 := rfl
        rw [hid]; simp [actPGL]⟩
    g ∈ (splitIntegralPGLModel ℤ_[5] 3).PuPlus ∧ g ≠ 1 := by
  dsimp only
  constructor
  · have hres_mem : Matrix.SpecialLinearGroup.map (splitIntegralPGLModel ℤ_[5] 3).resHom sampleUnipSL3Z5 ∈
        (splitIntegralPGLModel ℤ_[5] 3).scResPoints := by
      intro _
      have hcoc : (splitIntegralPGLModel ℤ_[5] 3).resCocycle PUnit.unit = 1 := map_one _
      change actSL ((splitIntegralPGLModel ℤ_[5] 3).resCocycle PUnit.unit)
        (Matrix.SpecialLinearGroup.map ((splitIntegralPGLModel ℤ_[5] 3).galRes PUnit.unit).toRingHom
          (Matrix.SpecialLinearGroup.map (splitIntegralPGLModel ℤ_[5] 3).resHom sampleUnipSL3Z5)) = _
      rw [hcoc]
      apply Subtype.ext
      change (conjSLByPGL (1 : PGL(3, (splitIntegralPGLModel ℤ_[5] 3).splitResidueField)) _).1 = _
      change (1 : GL (Fin 3) (splitIntegralPGLModel ℤ_[5] 3).splitResidueField).val * _ *
        ((1 : GL (Fin 3) (splitIntegralPGLModel ℤ_[5] 3).splitResidueField)⁻¹).val = _
      simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
      ext i j
      exact ((splitIntegralPGLModel ℤ_[5] 3).resHom_galAct PUnit.unit (sampleUnipSL3Z5.1 i j)).symm
    refine ⟨⟨Matrix.SpecialLinearGroup.map (splitIntegralPGLModel ℤ_[5] 3).resHom sampleUnipSL3Z5, hres_mem⟩, ?_⟩
    apply Subtype.ext
    change Matrix.ProjGenLinGroup.mk _ = Matrix.ProjGenLinGroup.mk _
    congr 1; apply Units.ext; rfl
  · intro h1
    have hmk : Matrix.SpecialLinearGroup.toPGL sampleUnipSL3Z5 = 1 := congr_arg Subtype.val h1
    rw [Matrix.SpecialLinearGroup.toPGL, MonoidHom.comp_apply, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.center_eq_range_scalar] at hmk
    rcases hmk with ⟨u, hu⟩
    have h01 : (Matrix.GeneralLinearGroup.scalar (Fin 3) u : GL (Fin 3) ℤ_[5]).val 0 1 =
        (Matrix.SpecialLinearGroup.toGL sampleUnipSL3Z5).val 0 1 :=
      congr_arg (fun g : GL (Fin 3) ℤ_[5] => g.val 0 1) hu
    have hzero : (Matrix.GeneralLinearGroup.scalar (Fin 3) u : GL (Fin 3) ℤ_[5]).val 0 1 = 0 := by
      rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1)]
    have hone : (Matrix.SpecialLinearGroup.toGL sampleUnipSL3Z5).val 0 1 = 1 := rfl
    rw [hzero, hone] at h01
    exact zero_ne_one h01

/-- Example 5.4: Concrete NON-SPLIT UNITARY integral/residue model of `PGL_3` over `𝔽_3`
split over `𝔽_9 = QuadraticAlgebra (ZMod 3) (-1) 0` (with Frobenius involution `star (a + b i) = a - b i`
and outer cocycle `c(true) = (1, true)`, i.e., `g ↦ (star g)⁻ᵀ`). -/
abbrev F9 := QuadraticAlgebra (ZMod 3) (-1) 0

/-- Frobenius involution `star : F9 ≃+* F9` (`a + b i ↦ a - b i`). -/
def frobF9 : F9 ≃+* F9 where
  toFun x := ⟨x.re, -x.im⟩
  invFun x := ⟨x.re, -x.im⟩
  left_inv x := by cases x; simp
  right_inv x := by cases x; simp
  map_mul' x y := by
    cases x; cases y
    ext <;> simp; ring
  map_add' x y := by
    cases x; cases y
    ext <;> simp [add_comm]

/-- `F9` is a field (hence a local ring): every nonzero `a + b i ∈ F9` has nonzero norm `a^2 + b^2 ∈ ZMod 3`. -/
theorem f9_norm_ne_zero {x : F9} (hx : x ≠ 0) : x.re * x.re + x.im * x.im ≠ 0 := by
  rcases x with ⟨a, b⟩
  intro h
  dsimp only at h
  apply hx
  have h0 : ∀ u v : ZMod 3, u * u + v * v = 0 → u = 0 ∧ v = 0 := by decide
  have hab : a = 0 ∧ b = 0 := h0 a b h
  ext
  · exact hab.1
  · exact hab.2

instance instFieldF9 : Field F9 :=
  Field.ofIsUnitOrEqZero fun x => by
    by_cases hx : x = 0
    · exact Or.inr hx
    · left
      have hd : x.re * x.re + x.im * x.im ≠ 0 := f9_norm_ne_zero hx
      refine isUnit_iff_exists_inv.mpr ⟨⟨x.re * (x.re * x.re + x.im * x.im)⁻¹,
        -x.im * (x.re * x.re + x.im * x.im)⁻¹⟩, ?_⟩
      ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
        calc x.re * (x.re * (x.re * x.re + x.im * x.im)⁻¹) +
              (-1) * x.im * (-x.im * (x.re * x.re + x.im * x.im)⁻¹)
            = (x.re * x.re + x.im * x.im) * (x.re * x.re + x.im * x.im)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ hd
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
        ring

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact h x

/-- Group action of `ZMod 2` on `F9` via `{0 ↦ id, 1 ↦ frobF9}`. -/
def galActF9 : Multiplicative (ZMod 2) →* (F9 ≃+* F9) where
  toFun s := if Multiplicative.toAdd s = 0 then RingEquiv.refl F9 else frobF9
  map_one' := by
    apply RingEquiv.ext; intro x
    change (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then RingEquiv.refl F9 else frobF9) x = x
    simp
  map_mul' a b := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb <;>
      ext x <;> cases x <;> simp [toAdd_mul, ha, hb, h11, frobF9]

/-- The outer unitary 1-cocycle `c : Gal(F9/F3) → AutPGL 3 F9` sending the nontrivial element
to `(1, true)` (`g ↦ g⁻ᵀ`), defining the unitary group `PGU_3(𝔽_3)` and `PSU_3(𝔽_3)`! -/
def unitaryCocycleF3 : Multiplicative (ZMod 2) → AutPGL 3 F9 :=
  fun s => ⟨1, decide (Multiplicative.toAdd s ≠ 0)⟩

theorem unitaryCocycleF3_isCocycle : IsAutPGLCocycle galActF9 unitaryCocycleF3 := by
  intro σ τ
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd σ) with hσ | hσ <;>
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd τ) with hτ | hτ <;>
    (apply AutPGL.ext <;> simp [unitaryCocycleF3, toAdd_mul, hσ, hτ, h11, mapAutPGL, map_one])

instance instFiniteF9 : Finite F9 :=
  Finite.of_injective (fun x : F9 => (x.re, x.im)) (fun a b h => by
    cases a; cases b; cases h; rfl)

/-- Concrete non-split unitary model `PGU_3` over `𝔽_3 = ZMod 3` split over `𝔽_9`. -/
def unitaryModelF3 : IntegralPGLModel (ZMod 3) 3 where
  splitRing := F9
  moduleFiniteInst := Module.Finite.of_finite
  algMap_injective := fun a b h => by
    have := congr_arg QuadraticAlgebra.re h
    simpa using this
  unramified := by
    rw [IsLocalRing.maximalIdeal_eq_bot, IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot]
  galGroup := Multiplicative (ZMod 2)
  galAct := galActF9
  galAct_fix σ x := by
    change (if Multiplicative.toAdd σ = 0 then RingEquiv.refl F9 else frobF9) ⟨x, 0⟩ = ⟨x, 0⟩
    split_ifs <;> simp [frobF9]
  fixedRing x hx := by
    have h1 := hx (Multiplicative.ofAdd (1 : ZMod 2))
    have hne : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 := by decide
    change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then
      RingEquiv.refl F9 else frobF9) x = x at h1
    simp only [hne, ↓reduceIte] at h1
    have him : -x.im = x.im := congr_arg QuadraticAlgebra.im h1
    have hb0 : ∀ b : ZMod 3, -b = b → b = 0 := by decide
    refine ⟨x.re, ?_⟩
    cases x with | mk a b =>
    ext
    · rfl
    · exact (hb0 b him).symm
  galRes_injective := by
    intro σ τ h
    have h1 : IsLocalRing.ResidueField.mapEquiv (galActF9 σ) (IsLocalRing.residue F9 ⟨0, 1⟩) =
        IsLocalRing.ResidueField.mapEquiv (galActF9 τ) (IsLocalRing.residue F9 ⟨0, 1⟩) :=
      congr_arg (fun e => e (IsLocalRing.residue F9 ⟨0, 1⟩)) h
    change IsLocalRing.residue F9 (galActF9 σ ⟨0, 1⟩) =
      IsLocalRing.residue F9 (galActF9 τ ⟨0, 1⟩) at h1
    have hact : galActF9 σ ⟨0, 1⟩ = galActF9 τ ⟨0, 1⟩ :=
      RingHom.injective (IsLocalRing.residue F9) h1
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd σ) with hσ | hσ <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd τ) with hτ | hτ
    · exact Multiplicative.toAdd.injective (hσ.trans hτ.symm)
    · exfalso
      have hne : Multiplicative.toAdd τ ≠ 0 := by rw [hτ]; decide
      change (if Multiplicative.toAdd σ = 0 then RingEquiv.refl F9 else frobF9) ⟨0, 1⟩ =
        (if Multiplicative.toAdd τ = 0 then RingEquiv.refl F9 else frobF9) ⟨0, 1⟩ at hact
      simp only [hσ, ↓reduceIte, hne, RingEquiv.refl_apply, frobF9] at hact
      have him := congr_arg QuadraticAlgebra.im hact
      exact (by decide : (1 : ZMod 3) ≠ -1) him
    · exfalso
      have hne : Multiplicative.toAdd σ ≠ 0 := by rw [hσ]; decide
      change (if Multiplicative.toAdd σ = 0 then RingEquiv.refl F9 else frobF9) ⟨0, 1⟩ =
        (if Multiplicative.toAdd τ = 0 then RingEquiv.refl F9 else frobF9) ⟨0, 1⟩ at hact
      simp only [hτ, ↓reduceIte, hne, RingEquiv.refl_apply, frobF9] at hact
      have him := congr_arg QuadraticAlgebra.im hact
      exact (by decide : (-1 : ZMod 3) ≠ 1) him
    · exact Multiplicative.toAdd.injective (hσ.trans hτ.symm)
  galRes_fixed y hy := by
    rcases IsLocalRing.residue_surjective y with ⟨x, rfl⟩
    have hfix : ∀ σ : Multiplicative (ZMod 2), galActF9 σ x = x := fun σ => by
      have hσ := hy σ
      change IsLocalRing.residue F9 (galActF9 σ x) = IsLocalRing.residue F9 x at hσ
      exact RingHom.injective (IsLocalRing.residue F9) hσ
    have h1 := hfix (Multiplicative.ofAdd (1 : ZMod 2))
    have hne : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 := by decide
    change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then
      RingEquiv.refl F9 else frobF9) x = x at h1
    simp only [hne, ↓reduceIte] at h1
    have him : -x.im = x.im := congr_arg QuadraticAlgebra.im h1
    have hb0 : ∀ b : ZMod 3, -b = b → b = 0 := by decide
    refine ⟨IsLocalRing.residue (ZMod 3) x.re, ?_⟩
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    cases x with | mk a b =>
    ext
    · rfl
    · exact (hb0 b him).symm
  cocycle := unitaryCocycleF3
  isCocycle := unitaryCocycleF3_isCocycle

/-- Concrete nontrivial unipotent matrix `I_3 + i J_3 ∈ SU_3(𝔽_3) ≤ SL_3(𝔽_9)` (where `J_3` is the
all-ones matrix, `J_3^2 = 3 J_3 = 0` over `𝔽_9` and `frobF9(i) = -i`). -/
def sampleUnipSU3F3 : SL(3, F9) :=
  let i : F9 := ⟨0, 1⟩
  let M : Matrix (Fin 3) (Fin 3) F9 := !![1 + i, i, i; i, 1 + i, i; i, i, 1 + i]
  ⟨M, by
    rw [Matrix.det_fin_three]
    ext <;> simp [M, i] <;> decide⟩

/-- `sampleUnipSU3F3` genuinely lies in the unitary subgroup `\tilde{G}_u(𝔽_3) = SU_3(𝔽_3)`. -/
theorem sampleUnipSU3F3_mem_scResPoints :
    Matrix.SpecialLinearGroup.map unitaryModelF3.resHom sampleUnipSU3F3 ∈
      unitaryModelF3.scResPoints := by
  intro σ
  have hcompat :
      Matrix.SpecialLinearGroup.map (unitaryModelF3.galRes σ).toRingHom
        (Matrix.SpecialLinearGroup.map unitaryModelF3.resHom sampleUnipSU3F3) =
      Matrix.SpecialLinearGroup.map unitaryModelF3.resHom
        (Matrix.SpecialLinearGroup.map (unitaryModelF3.galAct σ).toRingHom sampleUnipSU3F3) := by
    apply Subtype.ext; ext r c
    exact (unitaryModelF3.resHom_galAct σ (sampleUnipSU3F3.1 r c)).symm
  change actSL (mapAutPGL unitaryModelF3.resHom (unitaryModelF3.cocycle σ)) _ = _
  rw [hcompat, ← mapSL_actSL unitaryModelF3.resHom (unitaryModelF3.cocycle σ)]
  congr 1
  let s : Multiplicative (ZMod 2) := σ
  change actSL (unitaryCocycleF3 s) (Matrix.SpecialLinearGroup.map (galActF9 s).toRingHom sampleUnipSU3F3) =
    sampleUnipSU3F3
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd s) with hs | hs
  · have hgal : galActF9 s = RingEquiv.refl F9 := by
      change (if Multiplicative.toAdd s = 0 then RingEquiv.refl F9 else frobF9) = _
      simp [hs]
    have hcoc : unitaryCocycleF3 s = 1 := by
      apply AutPGL.ext <;> simp [unitaryCocycleF3, hs]
    rw [hgal, hcoc]
    apply Subtype.ext
    change (conjSLByPGL (1 : PGL(3, F9)) (if false = true then _ else _)).1 = sampleUnipSU3F3.1
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (1 : GL (Fin 3) F9).val * _ * ((1 : GL (Fin 3) F9)⁻¹).val = sampleUnipSU3F3.1
    simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
    apply Matrix.ext; intro r c; rfl
  · have hne : Multiplicative.toAdd s ≠ 0 := by rw [hs]; decide
    have hgal : galActF9 s = frobF9 := by
      change (if Multiplicative.toAdd s = 0 then RingEquiv.refl F9 else frobF9) = _
      simp [hne]
    have hcoc : unitaryCocycleF3 s = ⟨1, true⟩ := by
      apply AutPGL.ext <;> simp [unitaryCocycleF3, hne]
    rw [hgal, hcoc]
    have hact : actSL (⟨1, true⟩ : AutPGL 3 F9)
        (Matrix.SpecialLinearGroup.map frobF9.toRingHom sampleUnipSU3F3) =
        invTransposeSL (Matrix.SpecialLinearGroup.map frobF9.toRingHom sampleUnipSU3F3) := by
      apply Subtype.ext
      change (conjSLByPGL (1 : PGL(3, F9)) _).1 = _
      change (1 : GL (Fin 3) F9).val * _ * ((1 : GL (Fin 3) F9)⁻¹).val = _
      simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one, ↓reduceIte]
    rw [hact]
    let B : SL(3, F9) := ⟨sampleUnipSU3F3.1.transpose, by rw [Matrix.det_transpose]; exact sampleUnipSU3F3.2⟩
    have hmul : Matrix.SpecialLinearGroup.map frobF9.toRingHom sampleUnipSU3F3 * B = (1 : SL(3, F9)) := by
      apply Subtype.ext
      apply Matrix.ext; intro r c
      change ((Matrix.SpecialLinearGroup.map frobF9.toRingHom sampleUnipSU3F3).1 * B.1) r c =
        (1 : Matrix (Fin 3) (Fin 3) F9) r c
      fin_cases r <;> fin_cases c <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.transpose_apply, Matrix.one_apply, sampleUnipSU3F3, B, frobF9];
         ext <;> simp <;> decide)
    have hinv : (Matrix.SpecialLinearGroup.map frobF9.toRingHom sampleUnipSU3F3)⁻¹ = B :=
      (eq_inv_of_mul_eq_one_right hmul).symm
    apply Subtype.ext
    change ((Matrix.SpecialLinearGroup.map frobF9.toRingHom sampleUnipSU3F3)⁻¹ : SL(3, F9)).1.transpose =
      sampleUnipSU3F3.1
    rw [hinv]
    exact Matrix.transpose_transpose sampleUnipSU3F3.1

/-- `sampleUnipSU3F3` maps to a NONTRIVIAL element of `G_u(𝔽_3)^+ = PSU_3(𝔽_3)`. -/
theorem sampleUnipSU3F3_coverRes_ne_one :
    unitaryModelF3.scCoverRes
      ⟨Matrix.SpecialLinearGroup.map unitaryModelF3.resHom sampleUnipSU3F3,
        sampleUnipSU3F3_mem_scResPoints⟩ ≠ 1 := by
  intro h1
  have hmk : Matrix.SpecialLinearGroup.toPGL
      (Matrix.SpecialLinearGroup.map unitaryModelF3.resHom sampleUnipSU3F3) = 1 :=
    congr_arg Subtype.val h1
  rw [Matrix.SpecialLinearGroup.toPGL, MonoidHom.comp_apply, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar] at hmk
  rcases hmk with ⟨u, hu⟩
  have h01 : (Matrix.GeneralLinearGroup.scalar (Fin 3) u : GL (Fin 3) unitaryModelF3.splitResidueField).val 0 1 =
      (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map unitaryModelF3.resHom sampleUnipSU3F3)).val 0 1 :=
    congr_arg (fun g : GL (Fin 3) unitaryModelF3.splitResidueField => g.val 0 1) hu
  have hzero : (Matrix.GeneralLinearGroup.scalar (Fin 3) u : GL (Fin 3) unitaryModelF3.splitResidueField).val 0 1 = 0 := by
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1)]
  have hval : (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map unitaryModelF3.resHom sampleUnipSU3F3)).val 0 1 =
      IsLocalRing.residue F9 (⟨0, 1⟩ : F9) := rfl
  rw [hzero, hval] at h01
  have hinj : Function.Injective (IsLocalRing.residue F9) := RingHom.injective (IsLocalRing.residue F9)
  have hi0 : (⟨0, 1⟩ : F9) = 0 := hinj (by rw [map_zero]; exact h01.symm)
  have := congr_arg QuadraticAlgebra.im hi0
  simp at this

end P102_1D.AdelicProjective
