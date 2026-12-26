-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import P102_1D.AutomorphicGL
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.WittVector.Basic
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Object 3: Attached p-adic Galois Representations, Fontaine Period Rings (B_HT, B_dR, B_cris),
De Rham / Crystalline / Hodge–Tate Weights, and Weakly Compatible Systems

Textbook-faithful definitions of:
- Continuous `p`-adic Galois representations `G_F → GL_n(E)` (`PadicGaloisRep`) over finite
  extensions `E / ℚ_p` and over `AlgebraicClosure ℚ_[p]` (`AlgClGaloisRep`, `[HLTT]`, `[BLGGT]`);
- Irreducibility, absolute irreducibility, strong irreducibility, semisimplicity, partitions,
  lines, planes, and total oddness of planes over totally real fields;
- Decomposition group, inertia subgroup, geometric Frobenius `Frob_v`, unramifiedness at `v ∤ p`,
  Frobenius characteristic polynomial, and attached automorphic members `r_{π, ι}`
  (`IsAttachedMember`, the companion paper [GoI] §2.1, `[HLTT, Thm A]`);
- Fontaine tilt ring `R^♭ = lim_{x ↦ x^p} (R / pR)`, Witt vector ring `W(R^♭)`,
  Fontaine's `θ`-map (with inverse Frobenius `tiltFrobInv`), `B_dR^+`, `B_dR`, `B_HT`, `A_cris`,
  `B_cris`, proved nontriviality of `CanonicalBdRPlus` and `CanonicalAcris`, `IsDeRhamAt`,
  `IsCrystallineAt`, embedding-labelled Hodge–Tate weights via `(F_v ⊗_{ℚ_p} E)` base change
  (`[BLGGT, §1.4]`), and weakly compatible systems (modeling `[BLGGT, §5.1]` via pairs `(p, ι)`);
  note that constructing a full inhabitant of `CanonicalLocalFontaineData F p v` remains an
  unformalized foundational obligation;
- Concrete compiled examples (trivial Galois rep partition, admissibility, and unipotence;
  reducible 2D rep with a line; concrete tilt ring `TiltRing ℤ p`; non-abelian `S_3`
  `fontaineInvariants` witness).
-/

noncomputable section

open NumberField IsDedekindDomain P102_1D.Automorphic

namespace P102_1D.Galois

/-! ### 1. Continuous p-adic Galois Representations of G_F -/

/-- The absolute Galois group `G_F = Gal(\bar{F}/F)` with its Krull topology. -/
abbrev AbsGal (F : Type*) [Field F] := Field.absoluteGaloisGroup F

/-- View an element of `AbsGal F` as an `F`-algebra automorphism of `AlgebraicClosure F`. -/
def galEquiv {F : Type*} [Field F] (σ : AbsGal F) :
    AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := σ

/-- A continuous `p`-adic Galois representation `ρ : G_F → GL_n(E)` over a finite extension
`E / ℚ_p`. -/
structure PadicGaloisRep (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    (E : Type*) [NormedField E] [CompleteSpace E]
    [NormedAlgebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] (n : ℕ) where
  toMonoidHom : AbsGal F →* GL (Fin n) E
  continuous_toFun : Continuous toMonoidHom

instance {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    {E : Type*} [NormedField E] [CompleteSpace E]
    [NormedAlgebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] {n : ℕ} :
    CoeFun (PadicGaloisRep F p E n) (fun _ => AbsGal F → GL (Fin n) E) :=
  ⟨fun ρ => ρ.toMonoidHom⟩

/-- A continuous representation `ρ : G_F → GL_n(\bar{ℚ}_p)` realized over some finite extension
`E / ℚ_p` embedded into `AlgebraicClosure ℚ_[p]` (`[BLGGT, §1]`, `[HLTT]`, Paper §1.1). -/
structure AlgClGaloisRep (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] (n : ℕ) where
  coeffField : Type
  [normedFieldInst : NormedField coeffField]
  [completeInst : CompleteSpace coeffField]
  [normedAlgInst : NormedAlgebra ℚ_[p] coeffField]
  [finDimInst : FiniteDimensional ℚ_[p] coeffField]
  rep : @PadicGaloisRep F _ p _ coeffField normedFieldInst completeInst normedAlgInst finDimInst n
  embed : coeffField →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]

attribute [instance] AlgClGaloisRep.normedFieldInst
  AlgClGaloisRep.completeInst AlgClGaloisRep.normedAlgInst AlgClGaloisRep.finDimInst

/-- Evaluation of an `AlgClGaloisRep` into `GL_n(\bar{ℚ}_p)`. -/
def AlgClGaloisRep.toGL {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) : AbsGal F →* GL (Fin n) (AlgebraicClosure ℚ_[p]) :=
  (Matrix.GeneralLinearGroup.map ρ.embed.toRingHom).comp ρ.rep.toMonoidHom

/-! ### 2. Subrepresentations, Irreducibility, Semisimplicity, Partitions, and Total Oddness -/

/-- A subspace `W ≤ (Fin n → K)` is `H`-invariant under `ρ : Γ →* GL_n(K)`. -/
def IsSubrep {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ) (W : Submodule K (Fin n → K)) : Prop :=
  ∀ g ∈ H, ∀ v ∈ W, Matrix.mulVec (ρ g).val v ∈ W

/-- Irreducibility of `ρ` restricted to `H` over the coefficient field `K`. -/
def IsIrreducibleOn {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ) : Prop :=
  0 < n ∧ ∀ W : Submodule K (Fin n → K), IsSubrep ρ H W → W = ⊥ ∨ W = ⊤

/-- Absolute irreducibility of `ρ : AlgClGaloisRep F p n` on `G_F`. -/
def IsIrreducible {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) : Prop :=
  IsIrreducibleOn ρ.toGL ⊤

/-- Strong irreducibility: irreducible on every open subgroup `H ≤ G_F` (Paper §1.1). -/
def IsStronglyIrreducible {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) : Prop :=
  ∀ H : Subgroup (AbsGal F), IsOpen (H : Set (AbsGal F)) → IsIrreducibleOn ρ.toGL H

/-- Semisimplicity: every `G_F`-invariant subspace has a `G_F`-invariant complement. -/
def IsSemisimple {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) : Prop :=
  ∀ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
    IsSubrep ρ.toGL ⊤ W →
    ∃ W' : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
      IsSubrep ρ.toGL ⊤ W' ∧ IsCompl W W'

/-- An irreducible `H`-invariant subrepresentation `W`. -/
def IsIrreducibleSubrep {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ) (W : Submodule K (Fin n → K)) : Prop :=
  IsSubrep ρ H W ∧ W ≠ ⊥ ∧
    ∀ U : Submodule K (Fin n → K), IsSubrep ρ H U → U ≤ W → U = ⊥ ∨ U = W

/-- Partition of a semisimple representation `ρ`: unordered multiset of dimensions of the
irreducible summands in an internal direct-sum decomposition of `(\bar{ℚ}_p)^n` (Paper §1.1). -/
def HasPartition {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (P : Multiset ℕ) : Prop :=
  ∃ (k : ℕ) (W : Fin k → Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p])),
    (∀ i, IsIrreducibleSubrep ρ.toGL ⊤ (W i)) ∧
    iSupIndep W ∧
    (⨆ i, W i) = ⊤ ∧
    P = Multiset.ofList (List.ofFn fun i => Module.finrank (AlgebraicClosure ℚ_[p]) (W i))

/-- `ρ` has a 1-dimensional invariant subrepresentation (line) on an open subgroup `H`. -/
def HasLineOn {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (H : Subgroup (AbsGal F)) : Prop :=
  ∃ L : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
    IsSubrep ρ.toGL H L ∧ Module.finrank (AlgebraicClosure ℚ_[p]) L = 1

/-- `ρ` contains an irreducible 2-dimensional subrepresentation (plane) on `H`. -/
def HasPlaneOn {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (H : Subgroup (AbsGal F)) : Prop :=
  ∃ A : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
    IsIrreducibleSubrep ρ.toGL H A ∧ Module.finrank (AlgebraicClosure ℚ_[p]) A = 2

/-- Action of `ρ(g)` restricted to an invariant subspace `A` as a linear endomorphism `A →ₗ A`. -/
def restrictEnd {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ)
    (A : Submodule K (Fin n → K)) (hA : IsSubrep ρ H A)
    (g : Γ) (hg : g ∈ H) : A →ₗ[K] A where
  toFun v := ⟨Matrix.mulVec (ρ g).val v.1, hA g hg v.1 v.2⟩
  map_add' u v := by ext i; simp [Matrix.mulVec_add]
  map_smul' a v := by ext i; simp [Matrix.mulVec_smul]

/-- Adjoint trace `tr Ad(A)(g) = (tr A(g))^2 / det A(g) - 1` of a 2-dimensional subrepresentation
`A` at `g ∈ H` (the companion paper [GoI] Theorem D). -/
def planeAdjointTrace {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ)
    (A : Submodule K (Fin n → K)) (hA : IsSubrep ρ H A)
    (g : Γ) (hg : g ∈ H) : K :=
  let f := restrictEnd ρ H A hA g hg
  (LinearMap.trace K A f) ^ 2 / LinearMap.det f - 1

/-- A complex conjugation in `G_F` associated to an embedding `σ_∞ : \bar{F} →+* ℂ`. -/
def IsComplexConjugation {F : Type*} [Field F] [NumberField F] (c : AbsGal F) : Prop :=
  ∃ emb : AlgebraicClosure F →+* ℂ,
    ∀ x : AlgebraicClosure F, emb (galEquiv c x) = starRingEnd ℂ (emb x)

/-- Total oddness of a `G_F`-invariant plane `A` (the companion paper [GoI] Theorem D & §11.1):
for every complex conjugation `c_v ∈ G_F`, `det(A(c_v)) = -1`. -/
def IsTotallyOddPlane {F : Type*} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n)
    (A : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]))
    (hA : IsSubrep ρ.toGL ⊤ A) : Prop :=
  Module.finrank (AlgebraicClosure ℚ_[p]) A = 2 ∧
  ∀ c : AbsGal F, IsComplexConjugation c →
    LinearMap.det (restrictEnd ρ.toGL ⊤ A hA c trivial) = -1

/-! ### 3. Decomposition Group, Inertia, Geometric Frobenius, and Attached Members -/

/-- Integral closure `𝓞_{\bar{F}}` of `𝓞_F` inside `AlgebraicClosure F`. -/
abbrev AlgClosureIntegers (F : Type*) [Field F] [NumberField F] :=
  integralClosure (𝓞 F) (AlgebraicClosure F)

/-- A maximal ideal `w` of `𝓞_{\bar{F}}` lying over a finite place `v` of `F`. -/
def LiesOverPlace (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (w : Ideal (AlgClosureIntegers F)) : Prop :=
  w.IsMaximal ∧
    ∀ x : 𝓞 F, x ∈ v.asIdeal ↔
      (⟨algebraMap (𝓞 F) (AlgebraicClosure F) x, isIntegral_algebraMap⟩ :
        AlgClosureIntegers F) ∈ w

/-- Action of `σ ∈ G_F` on `𝓞_{\bar{F}}`. -/
def galActInt {F : Type*} [Field F] [NumberField F] (σ : AbsGal F) :
    AlgClosureIntegers F →+* AlgClosureIntegers F where
  toFun x := ⟨galEquiv σ x.1, by
    have hx : IsIntegral (𝓞 F) x.1 := x.2
    exact hx.map ((galEquiv σ).toAlgHom.restrictScalars (𝓞 F))⟩
  map_one' := by ext; exact map_one (galEquiv σ)
  map_mul' a b := by ext; exact map_mul (galEquiv σ) a.1 b.1
  map_zero' := by ext; exact map_zero (galEquiv σ)
  map_add' a b := by ext; exact map_add (galEquiv σ) a.1 b.1

/-- Decomposition group `D_w = {σ ∈ G_F | σ(w) = w}` at a maximal ideal `w` above `v`. -/
def decompositionGroup (F : Type*) [Field F] [NumberField F]
    (w : Ideal (AlgClosureIntegers F)) : Subgroup (AbsGal F) where
  carrier := {σ | ∀ x : AlgClosureIntegers F, galActInt σ x ∈ w ↔ x ∈ w}
  one_mem' x := by
    have h1 : galActInt (1 : AbsGal F) x = x := by ext; rfl
    rw [h1]
  mul_mem' {a b} ha hb x := by
    have hmul : galActInt (a * b) x = galActInt a (galActInt b x) := by ext; rfl
    rw [hmul, ha, hb]
  inv_mem' {a} ha x := by
    have hinv : galActInt a (galActInt a⁻¹ x) = x := by
      ext
      exact AlgEquiv.apply_symm_apply (galEquiv a) x.1
    simpa [hinv] using (ha (galActInt a⁻¹ x)).symm

/-- Inertia subgroup `I_w = {σ ∈ D_w | ∀ x ∈ 𝓞_{\bar{F}}, σ(x) - x ∈ w}`. -/
def inertiaGroup (F : Type*) [Field F] [NumberField F]
    (w : Ideal (AlgClosureIntegers F)) : Subgroup (AbsGal F) where
  carrier := {σ | σ ∈ decompositionGroup F w ∧ ∀ x : AlgClosureIntegers F, galActInt σ x - x ∈ w}
  one_mem' := ⟨(decompositionGroup F w).one_mem, fun x => by
    have : galActInt (1 : AbsGal F) x - x = 0 := by
      ext; exact sub_self x.1
    rw [this]; exact w.zero_mem⟩
  mul_mem' {a b} ha hb := by
    refine ⟨(decompositionGroup F w).mul_mem ha.1 hb.1, fun x => ?_⟩
    have h1 : galActInt (a * b) x - x =
        (galActInt a (galActInt b x) - galActInt b x) + (galActInt b x - x) := by
      ext
      change galEquiv a (galEquiv b x.1) - x.1 =
        (galEquiv a (galEquiv b x.1) - galEquiv b x.1) + (galEquiv b x.1 - x.1)
      ring
    rw [h1]
    exact w.add_mem (ha.2 (galActInt b x)) (hb.2 x)
  inv_mem' {a} ha := by
    refine ⟨(decompositionGroup F w).inv_mem ha.1, fun x => ?_⟩
    have hmem : galActInt a (galActInt a⁻¹ x - x) ∈ w := by
      have h : galActInt a (galActInt a⁻¹ x - x) = -(galActInt a x - x) := by
        ext
        change galEquiv a ((galEquiv a).symm x.1 - x.1) = -(galEquiv a x.1 - x.1)
        rw [map_sub, AlgEquiv.apply_symm_apply]
        ring
      rw [h]
      exact w.neg_mem (ha.2 x)
    exact (ha.1 (galActInt a⁻¹ x - x)).mp hmem

/-- Geometric Frobenius element `Frob_w ∈ D_w` (the companion paper [GoI] §2.1):
`σ ∈ D_w` such that `σ(x^{q_v}) ≡ x (mod w)` for all `x ∈ 𝓞_{\bar{F}}`. -/
def IsGeomFrobenius (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (w : Ideal (AlgClosureIntegers F)) (σ : AbsGal F) : Prop :=
  σ ∈ decompositionGroup F w ∧
    ∀ x : AlgClosureIntegers F, galActInt σ (x ^ (placeNorm F v)) - x ∈ w

/-- `ρ` is unramified at a finite place `v` of `F` if every inertia subgroup above `v` acts trivially. -/
def IsUnramifiedAt {F : Type*} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ w : Ideal (AlgClosureIntegers F), LiesOverPlace F v w →
    ∀ σ ∈ inertiaGroup F w, ρ.toGL σ = 1

/-- Attached automorphic Galois representation `r_{π, ι}` (`[HLTT, Thm A]`; the companion paper [GoI] §2.1):
`ρ` is continuous and semisimple, and outside a finite set `S` of finite places (containing all
places dividing `p`), `ρ` is unramified at every `v ∉ S` and for every Satake parameter tuple `α`
of the unitary normalization `R` at `v` and every geometric Frobenius `Frob_v`,
`ι(charpoly(ρ(Frob_v))) = ∏_{i=1}^n (X - q_v^{-h} α_i)` where `h = t + (1 - n)/2`. -/
def IsAttachedMember (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V_R W_R : Submodule ℂ (AdelicGL F n → ℂ)) (t : ℝ)
    (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
    (ρ : AlgClGaloisRep F p n) : Prop :=
  IsSemisimple ρ ∧
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v : HeightOneSpectrum (𝓞 F), ((p : 𝓞 F) ∈ v.asIdeal) → v ∈ S) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        IsUnramifiedAt ρ v ∧
        (∃ α : Fin n → ℂ, SatakeAt F n V_R W_R v α) ∧
        ∀ (α : Fin n → ℂ), SatakeAt F n V_R W_R v α →
          ∀ (w : Ideal (AlgClosureIntegers F)), LiesOverPlace F v w →
            ∀ (σ : AbsGal F), IsGeomFrobenius F v w σ →
              let h : ℝ := t + (1 - (n : ℝ)) / 2
              (Matrix.charpoly (ρ.toGL σ).val).map ι.toRingHom =
                ∏ i : Fin n,
                  (Polynomial.X - Polynomial.C (((placeNorm F v : ℂ) ^ (-h : ℂ)) * α i))

/-! ### 4. Fontaine Period Rings (Tilt, B_HT, B_dR, B_cris), De Rham, Crystalline, Compatible Systems -/

/-- Helper: in `R ⧸ (p)` for prime `p`, `(x + y)^p = x^p + y^p`. -/
theorem add_pow_prime_mod_p {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (x y : R ⧸ Ideal.span {(p : R)}) : (x + y) ^ p = x ^ p + y ^ p := by
  have hp : p.Prime := Fact.out
  have hp_zero : (p : R ⧸ Ideal.span {(p : R)}) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {(p : R)}) (p : R) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  cases p with
  | zero => exact absurd hp Nat.not_prime_zero
  | succ q =>
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
      Nat.sub_self, Nat.sub_zero, one_mul]
    have hmid : ∑ k ∈ Finset.range q,
        x ^ (k + 1) * y ^ (q + 1 - (k + 1)) * ((q + 1).choose (k + 1) : R ⧸ Ideal.span {((q + 1 : ℕ) : R)}) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hdvd : (q + 1) ∣ (q + 1).choose (k + 1) :=
        hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega)
      rcases hdvd with ⟨m, hm⟩
      have hzero : ((q + 1).choose (k + 1) : R ⧸ Ideal.span {((q + 1 : ℕ) : R)}) = 0 := by
        rw [hm, Nat.cast_mul, hp_zero, zero_mul]
      rw [hzero, mul_zero]
    rw [hmid, zero_add]
    exact add_comm _ _

/-- Fontaine's tilt ring `R^♭ = lim_{x ↦ x^p} (R / pR)` for a commutative ring `R` and prime `p`,
defined genuinely as a `Subring` of `ℕ → R ⧸ (p)` (Brinon–Conrad §4.1). -/
def TiltRing (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] :
    Subring (ℕ → R ⧸ Ideal.span {(p : R)}) where
  carrier := {a | ∀ k : ℕ, a (k + 1) ^ p = a k}
  zero_mem' k := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
  one_mem' k := by simp
  mul_mem' {a b} ha hb k := by simp [mul_pow, ha k, hb k]
  add_mem' {a b} ha hb k := by
    change (a (k + 1) + b (k + 1)) ^ p = a k + b k
    rw [add_pow_prime_mod_p, ha k, hb k]
  neg_mem' {a} ha k := by
    change (-a (k + 1)) ^ p = -a k
    rw [neg_pow, ha k]
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
    · have h2 : (2 : R ⧸ Ideal.span {(2 : R)}) = 0 := by
        change Ideal.Quotient.mk (Ideal.span {(2 : R)}) (2 : R) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      have hadd : a k + a k = 0 := by
        rw [← two_mul, h2, zero_mul]
      rw [neg_one_sq, one_mul]
      exact eq_neg_of_add_eq_zero_left hadd
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr hodd), neg_one_mul]

/-- The `p`-adic cyclotomic character `χ_cyc : G_F →* ℤ_p^×` defined from a compatible system
`ε = (ζ_{p^k})` of primitive `p^k`-th roots of unity in `\bar{F}`: `σ(ζ_{p^k}) = ζ_{p^k}^{χ_cyc(σ)}`. -/
def IsPadicCyclotomicChar (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    (χ : AbsGal F →* ℤ_[p]ˣ) : Prop :=
  ∃ ζ : ℕ → AlgebraicClosure F,
    (∀ k, IsPrimitiveRoot (ζ k) (p ^ k)) ∧
    (∀ k, (ζ (k + 1)) ^ p = ζ k) ∧
    ∀ (σ : AbsGal F) (k : ℕ),
      galEquiv σ (ζ k) = (ζ k) ^ (PadicInt.toZModPow k (χ σ : ℤ_[p])).val

/-- Fontaine's Hodge–Tate period ring `B_HT = ℂ_p[t, t⁻¹]` (Laurent polynomials over a complete
algebraically closed `p`-adic field `ℂ_p`, with `G_K` acting via `σ(c t^m) = σ(c) χ_cyc(σ)^m t^m`). -/
abbrev FontaineBHT (Cp : Type*) [Field Cp] := LaurentPolynomial Cp

/-- Action of `σ ∈ G_K` on `B_HT = ℂ_p[t, t⁻¹]` given its action on `ℂ_p` and `χ_cyc(σ) ∈ ℤ_p^×`:
`σ(∑ c_m t^m) = ∑ σ(c_m) χ_cyc(σ)^m t^m`. -/
def bhtAction {p : ℕ} [Fact p.Prime] {Cp : Type*} [Field Cp] [Algebra ℚ_[p] Cp]
    (σ_cp : Cp ≃+* Cp) (c : ℤ_[p]ˣ) : FontaineBHT Cp →+* FontaineBHT Cp :=
  let u : (FontaineBHT Cp)ˣ :=
    Units.map LaurentPolynomial.C.toMonoidHom
      (Units.map (algebraMap ℚ_[p] Cp).toMonoidHom
        (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom c)) *
    (LaurentPolynomial.isUnit_T (R := Cp) 1).unit
  let g : Multiplicative ℤ →* FontaineBHT Cp :=
    { toFun := fun m => ((u ^ (Multiplicative.toAdd m) : (FontaineBHT Cp)ˣ) : FontaineBHT Cp)
      map_one' := by simp
      map_mul' := fun x y => by
        change ((u ^ (Multiplicative.toAdd x + Multiplicative.toAdd y) : (FontaineBHT Cp)ˣ) : FontaineBHT Cp) = _
        rw [zpow_add, Units.val_mul] }
  ((AddMonoidAlgebra.lift (R := Cp) (M := ℤ) (A := FontaineBHT Cp) g).toRingHom).comp
    (AddMonoidAlgebra.mapRingHom (M := ℤ) σ_cp.toRingHom)

/-- Valuation ring `𝓞_{ℂ_p} = {x ∈ ℂ_p | ‖x‖ ≤ 1}` of an ultrametric normed field `ℂ_p`. -/
def unitBallSubring (Cp : Type*) [NormedField Cp] [IsUltrametricDist Cp] : Subring Cp where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    calc ‖a‖ * ‖b‖ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg b) zero_le_one
      _ = 1 := one_mul 1
  add_mem' {a b} ha hb := by
    change ‖a + b‖ ≤ 1
    exact le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha hb)
  neg_mem' {a} ha := by
    change ‖-a‖ ≤ 1
    simpa using ha

/-- Inverse Frobenius `a ↦ a^{p^{-n}}` on `TiltRing R p`: since `a (k + 1)^p = a k`, shifting
coordinates by `n` is the unique `p^n`-th root `a^{p^{-n}}` in the perfect ring `R^♭`. -/
def tiltFrobInv {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (a : TiltRing R p) (n : ℕ) : TiltRing R p :=
  ⟨fun k => a.1 (k + n), fun k => by simpa [Nat.add_right_comm] using a.2 (k + n)⟩

/-- `tiltFrobInv · n` as a ring homomorphism `TiltRing R p →+* TiltRing R p`. -/
def tiltFrobInvHom (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    TiltRing R p →+* TiltRing R p where
  toFun a := tiltFrobInv a n
  map_one' := by apply Subtype.ext; funext k; rfl
  map_mul' _ _ := by apply Subtype.ext; funext k; rfl
  map_zero' := by apply Subtype.ext; funext k; rfl
  map_add' _ _ := by apply Subtype.ext; funext k; rfl

/-- Fontaine's sharp map `a^♯ = lim_{m → ∞} (lift(a_m))^{p^m}` on the tilt `𝓞_{ℂ_p}^♭`. -/
def tiltSharp {Cp : Type*} [NormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    (p : ℕ) [Fact p.Prime] (a : TiltRing (unitBallSubring Cp) p) : Cp :=
  Filter.limUnder Filter.atTop fun m : ℕ =>
    ((Quotient.out (a.1 m)).1 : Cp) ^ (p ^ m)

/-- Fontaine's map `θ : W(𝓞_{ℂ_p}^♭) → ℂ_p`, `θ(x) = ∑_{n=0}^∞ p^n (x_n^{p^{-n}})^♯`
using Teichmüller coordinates `a_n = x_n^{p^{-n}}` (Brinon–Conrad §4.4). -/
def fontaineTheta {Cp : Type*} [NormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    (p : ℕ) [Fact p.Prime] (x : WittVector p (TiltRing (unitBallSubring Cp) p)) : Cp :=
  ∑' n : ℕ, (p : Cp) ^ n * tiltSharp p (tiltFrobInv (x.coeff n) n)

/-- Fontaine's `B_dR^+` as the `I`-adic completion `lim_m (W(𝓞_{ℂ_p}^♭)[1/p] / I^m)` where `I` is
the ideal generated by `ker(θ)` in `W(𝓞_{ℂ_p}^♭)[1/p]`, genuinely constructed as a `Subring` of the
product over `m : ℕ` (Brinon–Conrad §4.4). -/
def FontaineBdRPlusRing {R : Type*} [CommRing R] (I : Ideal R) :
    Subring (∀ m : ℕ, R ⧸ I ^ m) where
  carrier := {x | ∀ m : ℕ, Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) (x (m + 1)) = x m}
  zero_mem' m := by simp
  one_mem' m := by simp
  add_mem' {a b} ha hb m := by
    change Ideal.Quotient.factor _ (a (m + 1) + b (m + 1)) = a m + b m
    rw [map_add, ha m, hb m]
  mul_mem' {a b} ha hb m := by
    change Ideal.Quotient.factor _ (a (m + 1) * b (m + 1)) = a m * b m
    rw [map_mul, ha m, hb m]
  neg_mem' {a} ha m := by
    change Ideal.Quotient.factor _ (-a (m + 1)) = -a m
    rw [map_neg, ha m]

/-- `i`-th step of the canonical filtration `Fil^i B_dR^+ = {x | x_i = 0}` (`i : ℕ`). -/
def filBdRPlus {R : Type*} [CommRing R] (I : Ideal R) (i : ℕ) :
    Ideal (FontaineBdRPlusRing I) where
  carrier := {x | x.1 i = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.1 i + b.1 i = 0
    rw [ha, hb, add_zero]
  smul_mem' c {x} hx := by
    change c.1 i * x.1 i = 0
    rw [hx, mul_zero]

/-- Fontaine's `B_dR = B_dR^+[1/t]` obtained by inverting a generator `t ∈ Fil^1 B_dR^+ \ Fil^2 B_dR^+`. -/
abbrev FontaineBdR {R : Type*} [CommRing R] (I : Ideal R) (t : FontaineBdRPlusRing I) :=
  Localization.Away t

/-- Fontaine's `A_cris^pre` inside `B_dR^+`: the `Subring` generated by the image `W_img` of the
**integral** Witt ring `W(𝓞_{ℂ_p}^♭)` and all divided powers `ξ^m / m!` for `ξ ∈ W_img ∩ Fil^1`
(the **integral** Witt-kernel ideal `ker(θ : W(𝓞_{ℂ_p}^♭) → 𝒪_{ℂ_p})`, Brinon–Conrad §9.1). -/
def AcrisPreSubring {R : Type*} [CommRing R] (I : Ideal R)
    (W_img : Subring (FontaineBdRPlusRing I)) :
    Subring (FontaineBdRPlusRing I) :=
  Subring.closure
    ((W_img : Set (FontaineBdRPlusRing I)) ∪
      {y | ∃ (ξ : FontaineBdRPlusRing I) (m : ℕ),
        ξ ∈ W_img ∧ ξ ∈ filBdRPlus I 1 ∧
        ((m.factorial : ℕ) : FontaineBdRPlusRing I) * y = ξ ^ m})

/-- Fontaine's `A_cris`: the genuine `p`-adic completion `lim_m (A_cris^pre / p^m)` (Brinon–Conrad §9.1). -/
abbrev AcrisRing {R : Type*} [CommRing R] (I : Ideal R)
    (W_img : Subring (FontaineBdRPlusRing I)) (p : ℕ) :=
  FontaineBdRPlusRing (Ideal.span {(p : AcrisPreSubring I W_img)})

/-- Fontaine's `B_cris = A_cris[1/t]` (Brinon–Conrad §9.1). -/
abbrev FontaineBcris {R : Type*} [CommRing R] (I : Ideal R)
    (W_img : Subring (FontaineBdRPlusRing I)) (p : ℕ)
    (t : AcrisRing I W_img p) :=
  Localization.Away t

/-- Helper: the `K`-submodule `D_B(ρ) = (B ⊗_{ℚ_p} E^n)^Γ` of `Γ`-invariant vectors in the
covariant Fontaine convention for an `E`-valued representation `ρ : Γ →* GL_n(E)` and a period
ring `B` with `K = B^Γ`.
Explicitly, `g · (∑_j v_j ⊗ e_j) = ∑_i (∑_j ρ(g)_{i j} g(v_j)) ⊗ e_i = ∑_i v_i ⊗ e_i` iff
`g(v_i) = ∑_j (ρ(g⁻¹))_{i j} v_j`, which satisfies the left-action cocycle law for non-abelian `ρ`
and sends `ℚ_p(1)` to `t⁻¹ ⊗ e` with `φ^f`-eigenvalue `q⁻¹` (Paper §1.2). -/
def fontaineInvariants {Γ K E B : Type*} [Group Γ] [Field K] [Field E] [CommRing B]
    {p n : ℕ} [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [Algebra ℚ_[p] B] [Algebra K B] [IsScalarTower ℚ_[p] K B]
    (actB : Γ →* (B ≃+* B))
    (hK : ∀ (g : Γ) (c : K), actB g (algebraMap K B c) = algebraMap K B c)
    (hQp : ∀ (g : Γ) (q : ℚ_[p]), actB g (algebraMap ℚ_[p] B q) = algebraMap ℚ_[p] B q)
    (ρ : Γ →* GL (Fin n) E) : Submodule K (Fin n → TensorProduct ℚ_[p] B E) :=
  let actBE (g : Γ) : TensorProduct ℚ_[p] B E →ₗ[ℚ_[p]] TensorProduct ℚ_[p] B E :=
    TensorProduct.map
      ({ toFun := actB g
         map_add' := map_add (actB g)
         map_smul' := fun q b => by
           simp only [Algebra.smul_def, map_mul, hQp g q, RingHom.id_apply] } : B →ₗ[ℚ_[p]] B)
      LinearMap.id
  let mulE (a : E) : TensorProduct ℚ_[p] B E →ₗ[ℚ_[p]] TensorProduct ℚ_[p] B E :=
    TensorProduct.map LinearMap.id (LinearMap.mulLeft ℚ_[p] a)
  { carrier := {v | ∀ g : Γ, ∀ i : Fin n,
      actBE g (v i) = ∑ j : Fin n, mulE ((ρ g⁻¹).val i j) (v j)}
    zero_mem' := fun g i => by simp
    add_mem' := fun {u v} hu hv g i => by
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, hu g i, hv g i]
    smul_mem' := fun c {v} hv g i => by
      have hcomm : ∀ x : TensorProduct ℚ_[p] B E, actBE g (c • x) = c • actBE g x := fun x => by
        induction x using TensorProduct.inductionOn with
        | tmul b e =>
          rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
            TensorProduct.smul_tmul']
          congr 1
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, map_mul, hK g c]
        | add x y hx hy => simp [map_add, smul_add, hx, hy]
      have hmulc : ∀ (a : E) (x : TensorProduct ℚ_[p] B E),
          mulE a (c • x) = c • mulE a x := fun a x => by
        induction x using TensorProduct.inductionOn with
        | tmul b e => rfl
        | add x y hx hy => simp [map_add, smul_add, hx, hy]
      change actBE g (c • v i) = ∑ j : Fin n, mulE ((ρ g⁻¹).val i j) (c • v j)
      rw [hcomm, hv g i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => (hmulc _ _).symm }

/-- Local `G_K`-invariant period-ring admissibility for an `E`-valued representation
`ρ : Γ →* GL_n(E)` (`[E : ℚ_p] < ∞`):
`D_B(V) = (B ⊗_{ℚ_p} V)^{Γ}` has `K`-dimension `n · [E : ℚ_p] = dim_{ℚ_p}(V)`
(Brinon–Conrad §5.1; `[BLGGT, §1.4 & §5.1]`). -/
def IsFontaineAdmissible {Γ K E B : Type*} [Group Γ] [Field K] [Field E] [CommRing B]
    {p n : ℕ} [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [Algebra ℚ_[p] B] [Algebra K B] [IsScalarTower ℚ_[p] K B]
    (actB : Γ →* (B ≃+* B))
    (hK : ∀ (g : Γ) (c : K), actB g (algebraMap K B c) = algebraMap K B c)
    (hQp : ∀ (g : Γ) (q : ℚ_[p]), actB g (algebraMap ℚ_[p] B q) = algebraMap ℚ_[p] B q)
    (ρ : Γ →* GL (Fin n) E) : Prop :=
  FiniteDimensional K (fontaineInvariants actB hK hQp ρ) ∧
    Module.finrank K (fontaineInvariants actB hK hQp ρ) = n * Module.finrank ℚ_[p] E

/-- Canonical sharp map `a^♯ = lim_{m → ∞} (lift(a_m))^{p^m}` on `TiltRing 𝓞_ℂ_[p] p`. -/
def canonicalTiltSharp (p : ℕ) [Fact p.Prime] (a : TiltRing 𝓞_ℂ_[p] p) : ℂ_[p] :=
  Filter.limUnder Filter.atTop (fun m : ℕ => ((Quotient.out (a.1 m)).1 : ℂ_[p]) ^ (p ^ m))

/-- Canonical Fontaine `θ`-map on Mathlib's `ℂ_[p]` (`PadicComplex p`) and `𝓞_ℂ_[p]`:
`θ : W(𝓞_ℂ_[p]^♭) → ℂ_[p]`, `θ(x) = ∑_{n=0}^∞ p^n (x_n^{p^{-n}})^♯` using Teichmüller
coordinates `x_n^{p^{-n}}` (Brinon–Conrad §4.4). -/
def canonicalThetaCp (p : ℕ) [Fact p.Prime] :
    WittVector p (TiltRing 𝓞_ℂ_[p] p) → ℂ_[p] :=
  fun x => ∑' n : ℕ, (p : ℂ_[p]) ^ n * canonicalTiltSharp p (tiltFrobInv (x.coeff n) n)

/-! #### Non-vacuity and Ring-Homomorphism Proofs for Fontaine's `θ`, `B_dR^+`, `B_dR`, `A_cris` -/

private theorem cp_norm_p (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h1 : (p : ℂ_[p]) = ((p : ℚ_[p]) : ℂ_[p]) := by simp
  rw [h1, PadicComplex.norm_extends', Padic.norm_p]

private theorem cp_norm_le_one_iff {p : ℕ} [Fact p.Prime] (x : ℂ_[p]) :
    ‖x‖ ≤ 1 ↔ x ∈ 𝓞_ℂ_[p] := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def]
  change ((Valuation.RankOne.hom (PadicComplex.valued p).v)
    ((PadicComplex.valued p).v.restrict x) : ℝ) ≤ 1 ↔ (PadicComplex.valued p).v x ≤ 1
  rw [← map_one (PadicComplex.valued p).v, ← (PadicComplex.valued p).v.restrict_le_iff]
  have hst := (Valuation.RankOne.strictMono (PadicComplex.valued p).v).le_iff_le
    (a := (PadicComplex.valued p).v.restrict x) (b := 1)
  simpa only [map_one, NNReal.coe_le_one] using hst

private theorem cp_int_norm_le_one {p : ℕ} [Fact p.Prime] (x : 𝓞_ℂ_[p]) : ‖(x.1 : ℂ_[p])‖ ≤ 1 :=
  (cp_norm_le_one_iff x.1).mpr x.2

private theorem cp_mem_int_of_norm_le_one {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    x ∈ 𝓞_ℂ_[p] :=
  (cp_norm_le_one_iff x).mp hx

private theorem cp_norm_natCast_le_one {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ih (by simp))

private theorem cp_norm_dvd_p_le {p : ℕ} [Fact p.Prime] {n : ℕ} (h : p ∣ n) :
    ‖(n : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  rcases h with ⟨k, rfl⟩
  rw [Nat.cast_mul, norm_mul, cp_norm_p]
  calc (p : ℝ)⁻¹ * ‖(k : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (cp_norm_natCast_le_one k) (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = (p : ℝ)⁻¹ := mul_one _

private theorem cp_norm_pow_prime_sub_le {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]} {r : ℕ}
    (hr : 1 ≤ r) (_hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ‖x - y‖ ≤ (p : ℝ)⁻¹ ^ r) :
    ‖x ^ p - y ^ p‖ ≤ (p : ℝ)⁻¹ ^ (r + 1) := by
  set d := x - y
  have hx_eq : x = y + d := by simp [d]
  rw [hx_eq, add_pow]
  have hsplit : (∑ j ∈ Finset.range (p + 1), y ^ j * d ^ (p - j) * (p.choose j : ℂ_[p])) - y ^ p =
      ∑ j ∈ Finset.range p, y ^ j * d ^ (p - j) * (p.choose j : ℂ_[p]) := by
    rw [Finset.sum_range_succ]
    simp
  rw [hsplit]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hp_inv_le_one : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hterm : ∀ j ∈ Finset.range p,
      ‖y ^ j * d ^ (p - j) * (p.choose j : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ ^ (r + 1) := by
    intro j hj
    have hjp : j < p := Finset.mem_range.mp hj
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have hyj : ‖y‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
    by_cases hj0 : j = 0
    · subst hj0
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, norm_one, mul_one]
      have hd_pow : ‖d‖ ^ p ≤ ((p : ℝ)⁻¹ ^ r) ^ p := pow_le_pow_left₀ (norm_nonneg d) hxy p
      rw [← pow_mul] at hd_pow
      have hexp : r + 1 ≤ r * p := by
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        nlinarith
      exact hd_pow.trans (pow_le_pow_of_le_one hp_inv_nonneg hp_inv_le_one hexp)
    · have hchoose : ‖(p.choose j : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ :=
        cp_norm_dvd_p_le ((Fact.out : p.Prime).dvd_choose_self hj0 hjp)
      have hpmj_pos : 1 ≤ p - j := by omega
      have hd_pow : ‖d‖ ^ (p - j) ≤ (p : ℝ)⁻¹ ^ r := by
        calc ‖d‖ ^ (p - j) ≤ ((p : ℝ)⁻¹ ^ r) ^ (p - j) :=
              pow_le_pow_left₀ (norm_nonneg d) hxy (p - j)
          _ = (p : ℝ)⁻¹ ^ (r * (p - j)) := (pow_mul _ _ _).symm
          _ ≤ (p : ℝ)⁻¹ ^ r :=
              pow_le_pow_of_le_one hp_inv_nonneg hp_inv_le_one (Nat.le_mul_of_pos_right r hpmj_pos)
      calc ‖y‖ ^ j * ‖d‖ ^ (p - j) * ‖(p.choose j : ℂ_[p])‖
          ≤ 1 * (p : ℝ)⁻¹ ^ r * (p : ℝ)⁻¹ := by
            have h1 : ‖y‖ ^ j * ‖d‖ ^ (p - j) ≤ 1 * (p : ℝ)⁻¹ ^ r :=
              mul_le_mul hyj hd_pow (pow_nonneg (norm_nonneg d) _) zero_le_one
            exact mul_le_mul h1 hchoose (norm_nonneg _) (by positivity)
        _ = (p : ℝ)⁻¹ ^ (r + 1) := by rw [one_mul, pow_succ]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hp_inv_nonneg _) hterm

private theorem cp_norm_pow_prime_pow_sub_le {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ‖x - y‖ ≤ (p : ℝ)⁻¹) (m : ℕ) :
    ‖x ^ (p ^ m) - y ^ (p ^ m)‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := by
  induction m with
  | zero => simpa using hxy
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul]
    exact cp_norm_pow_prime_sub_le (Nat.succ_le_succ (Nat.zero_le k))
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg y) hy)
      ih

private theorem cp_norm_sub_le_inv_p_of_mk_eq {p : ℕ} [Fact p.Prime] {a b : 𝓞_ℂ_[p]}
    (h : Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) a =
         Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) b) :
    ‖(a.1 : ℂ_[p]) - (b.1 : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hmem : a - b ∈ Ideal.span {(p : 𝓞_ℂ_[p])} := Ideal.Quotient.eq.mp h
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have hc_cp : (a.1 : ℂ_[p]) - (b.1 : ℂ_[p]) = (p : ℂ_[p]) * (c.1 : ℂ_[p]) := by
    have := congr_arg (fun z : 𝓞_ℂ_[p] => (z.1 : ℂ_[p])) hc
    simpa using this
  rw [hc_cp, norm_mul, cp_norm_p]
  calc (p : ℝ)⁻¹ * ‖(c.1 : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (cp_int_norm_le_one c) (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = (p : ℝ)⁻¹ := mul_one _

private theorem canonicalTiltSharp_tendsto {p : ℕ} [Fact p.Prime] (a : TiltRing 𝓞_ℂ_[p] p) :
    Filter.Tendsto (fun m : ℕ => ((Quotient.out (a.1 m)).1 : ℂ_[p]) ^ (p ^ m))
      Filter.atTop (nhds (canonicalTiltSharp p a)) := by
  set u : ℕ → ℂ_[p] := fun m => ((Quotient.out (a.1 m)).1 : ℂ_[p]) ^ (p ^ m)
  have hstep : ∀ m : ℕ, ‖u (m + 1) - u m‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := by
    intro m
    have hmk : Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) ((Quotient.out (a.1 (m + 1))) ^ p) =
        Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) (Quotient.out (a.1 m)) := by
      rw [map_pow, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, a.2 m]
    have hdiff := cp_norm_sub_le_inv_p_of_mk_eq hmk
    have hpow := cp_norm_pow_prime_pow_sub_le
      (by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) (cp_int_norm_le_one (Quotient.out (a.1 (m + 1)))))
      (cp_int_norm_le_one (Quotient.out (a.1 m)))
      hdiff m
    have heq : (((Quotient.out (a.1 (m + 1))) ^ p : 𝓞_ℂ_[p]).1 : ℂ_[p]) ^ (p ^ m) = u (m + 1) := by
      simp only [u, SubmonoidClass.coe_pow, ← pow_mul, ← pow_succ']
    rwa [heq] at hpow
  have hp_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hcauchy : CauchySeq u := by
    refine cauchySeq_of_le_geometric (p : ℝ)⁻¹ (p : ℝ)⁻¹ hp_lt_one fun m => ?_
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖u (m + 1) - u m‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := hstep m
      _ = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ m := pow_succ' _ _
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  have hlim : canonicalTiltSharp p a = L := Filter.Tendsto.limUnder_eq hL
  rw [hlim]
  exact hL

private theorem canonicalTiltSharp_norm_sub_le {p : ℕ} [Fact p.Prime] (a : TiltRing 𝓞_ℂ_[p] p)
    (m : ℕ) :
    ‖((Quotient.out (a.1 m)).1 : ℂ_[p]) ^ (p ^ m) - canonicalTiltSharp p a‖ ≤
      (p : ℝ)⁻¹ ^ (m + 1) := by
  set u : ℕ → ℂ_[p] := fun k => ((Quotient.out (a.1 k)).1 : ℂ_[p]) ^ (p ^ k)
  have hstep : ∀ k : ℕ, ‖u (k + 1) - u k‖ ≤ (p : ℝ)⁻¹ ^ (k + 1) := by
    intro k
    have hmk : Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) ((Quotient.out (a.1 (k + 1))) ^ p) =
        Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) (Quotient.out (a.1 k)) := by
      rw [map_pow, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, a.2 k]
    have hdiff := cp_norm_sub_le_inv_p_of_mk_eq hmk
    have hpow := cp_norm_pow_prime_pow_sub_le
      (by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) (cp_int_norm_le_one (Quotient.out (a.1 (k + 1)))))
      (cp_int_norm_le_one (Quotient.out (a.1 k)))
      hdiff k
    have heq : (((Quotient.out (a.1 (k + 1))) ^ p : 𝓞_ℂ_[p]).1 : ℂ_[p]) ^ (p ^ k) = u (k + 1) := by
      simp only [u, SubmonoidClass.coe_pow, ← pow_mul, ← pow_succ']
    rwa [heq] at hpow
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hp_inv_le_one : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have htail : ∀ k : ℕ, m ≤ k → ‖u m - u k‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ j hmj ih =>
      have h1 : u m - u (j + 1) = (u m - u j) + (-(u (j + 1) - u j)) := by ring
      rw [h1]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ih ?_)
      rw [norm_neg]
      exact (hstep j).trans (pow_le_pow_of_le_one hp_inv_nonneg hp_inv_le_one (by omega))
  have htend : Filter.Tendsto (fun k => ‖u m - u k‖) Filter.atTop (nhds ‖u m - canonicalTiltSharp p a‖) :=
    ((tendsto_const_nhds.sub (canonicalTiltSharp_tendsto a)).norm)
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨m, htail⟩)

private theorem canonicalTiltSharp_norm_le_one {p : ℕ} [Fact p.Prime] (a : TiltRing 𝓞_ℂ_[p] p) :
    ‖canonicalTiltSharp p a‖ ≤ 1 := by
  have htend : Filter.Tendsto (fun k => ‖((Quotient.out (a.1 k)).1 : ℂ_[p]) ^ (p ^ k)‖)
      Filter.atTop (nhds ‖canonicalTiltSharp p a‖) := (canonicalTiltSharp_tendsto a).norm
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun k => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (cp_int_norm_le_one _))

private theorem canonicalTiltSharp_eq_of_lifts {p : ℕ} [Fact p.Prime] (a : TiltRing 𝓞_ℂ_[p] p)
    (v : ℕ → 𝓞_ℂ_[p]) (hv : ∀ m, Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) (v m) = a.1 m) :
    Filter.Tendsto (fun m : ℕ => ((v m).1 : ℂ_[p]) ^ (p ^ m))
      Filter.atTop (nhds (canonicalTiltSharp p a)) := by
  set u : ℕ → ℂ_[p] := fun m => ((Quotient.out (a.1 m)).1 : ℂ_[p]) ^ (p ^ m)
  have hdiff : ∀ m, ‖((v m).1 : ℂ_[p]) ^ (p ^ m) - u m‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := fun m => by
    have hmk : Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) (v m) =
        Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) (Quotient.out (a.1 m)) := by
      rw [hv m, Ideal.Quotient.mk_out]
    exact cp_norm_pow_prime_pow_sub_le (cp_int_norm_le_one _) (cp_int_norm_le_one _)
      (cp_norm_sub_le_inv_p_of_mk_eq hmk) m
  have hp_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hzero : Filter.Tendsto (fun m : ℕ => ((v m).1 : ℂ_[p]) ^ (p ^ m) - u m) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hdiff ?_
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p)) hp_lt_one
    exact h1.comp (Filter.tendsto_add_atTop_nat 1)
  have hsum := hzero.add (canonicalTiltSharp_tendsto a)
  simpa only [u, sub_add_cancel, zero_add] using hsum

private def ghostLiftWitt (p : ℕ) [Fact p.Prime] (x : WittVector p (TiltRing 𝓞_ℂ_[p] p)) (m : ℕ) :
    WittVector p 𝓞_ℂ_[p] :=
  WittVector.mk p (fun i => Quotient.out ((x.coeff i).1 m))

private def ghostApproxCp (p : ℕ) [Fact p.Prime] (x : WittVector p (TiltRing 𝓞_ℂ_[p] p)) (m : ℕ) :
    ℂ_[p] :=
  ((WittVector.ghostComponent m (ghostLiftWitt p x m)).1 : ℂ_[p])

private theorem ghostComponent_sub_norm_le {p : ℕ} [Fact p.Prime] (m : ℕ)
    (w₁ w₂ : WittVector p 𝓞_ℂ_[p])
    (h : WittVector.map (Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])})) w₁ =
         WittVector.map (Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])})) w₂) :
    ‖((WittVector.ghostComponent m w₁).1 : ℂ_[p]) - ((WittVector.ghostComponent m w₂).1 : ℂ_[p])‖ ≤
      (p : ℝ)⁻¹ ^ (m + 1) := by
  have hcoeff : ∀ i, Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) (w₁.coeff i) =
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) (w₂.coeff i) := fun i => by
    have := congr_arg (fun z => WittVector.coeff z i) h
    simpa [WittVector.map_coeff] using this
  have hgc : ∀ w : WittVector p 𝓞_ℂ_[p],
      ((WittVector.ghostComponent m w).1 : ℂ_[p]) =
        ∑ i ∈ Finset.range (m + 1), (p : ℂ_[p]) ^ i * ((w.coeff i).1 : ℂ_[p]) ^ (p ^ (m - i)) := by
    intro w
    rw [WittVector.ghostComponent_apply, _root_.aeval_wittPolynomial]
    push_cast
    rfl
  rw [hgc w₁, hgc w₂, ← Finset.sum_sub_distrib]
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hp_inv_nonneg _) fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← mul_sub, norm_mul, norm_pow, cp_norm_p]
  have hpow := cp_norm_pow_prime_pow_sub_le (cp_int_norm_le_one (w₁.coeff i))
    (cp_int_norm_le_one (w₂.coeff i)) (cp_norm_sub_le_inv_p_of_mk_eq (hcoeff i)) (m - i)
  calc (p : ℝ)⁻¹ ^ i * ‖((w₁.coeff i).1 : ℂ_[p]) ^ (p ^ (m - i)) - ((w₂.coeff i).1 : ℂ_[p]) ^ (p ^ (m - i))‖
      ≤ (p : ℝ)⁻¹ ^ i * (p : ℝ)⁻¹ ^ (m - i + 1) :=
        mul_le_mul_of_nonneg_left hpow (pow_nonneg hp_inv_nonneg _)
    _ = (p : ℝ)⁻¹ ^ (i + (m - i + 1)) := (pow_add _ _ _).symm
    _ = (p : ℝ)⁻¹ ^ (m + 1) := by congr 1; omega

private theorem ghostApproxCp_tendsto {p : ℕ} [Fact p.Prime]
    (x : WittVector p (TiltRing 𝓞_ℂ_[p] p)) :
    Filter.Tendsto (ghostApproxCp p x) Filter.atTop (nhds (canonicalThetaCp p x)) := by
  set f : ℕ → ℂ_[p] := fun n => (p : ℂ_[p]) ^ n * canonicalTiltSharp p (tiltFrobInv (x.coeff n) n)
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hp_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hsumm : Summable f := by
    refine Summable.of_norm_bounded (g := fun n => (p : ℝ)⁻¹ ^ n)
      (summable_geometric_of_lt_one hp_inv_nonneg hp_lt_one) fun n => ?_
    rw [norm_mul, norm_pow, cp_norm_p]
    calc (p : ℝ)⁻¹ ^ n * ‖canonicalTiltSharp p (tiltFrobInv (x.coeff n) n)‖
        ≤ (p : ℝ)⁻¹ ^ n * 1 :=
          mul_le_mul_of_nonneg_left (canonicalTiltSharp_norm_le_one _) (pow_nonneg hp_inv_nonneg _)
      _ = (p : ℝ)⁻¹ ^ n := mul_one _
  have hpartial : Filter.Tendsto (fun m => ∑ i ∈ Finset.range (m + 1), f i)
      Filter.atTop (nhds (canonicalThetaCp p x)) :=
    (hsumm.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have hdiff : ∀ m : ℕ, ‖ghostApproxCp p x m - ∑ i ∈ Finset.range (m + 1), f i‖ ≤
      (p : ℝ)⁻¹ ^ (m + 1) := by
    intro m
    have hgc : ghostApproxCp p x m =
        ∑ i ∈ Finset.range (m + 1), (p : ℂ_[p]) ^ i *
          ((Quotient.out ((x.coeff i).1 m)).1 : ℂ_[p]) ^ (p ^ (m - i)) := by
      unfold ghostApproxCp ghostLiftWitt
      rw [WittVector.ghostComponent_apply, _root_.aeval_wittPolynomial]
      push_cast
      simp only [WittVector.coeff_mk]
    rw [hgc, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hp_inv_nonneg _) fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp only [f]
    rw [← mul_sub, norm_mul, norm_pow, cp_norm_p]
    have hidx : (m - i) + i = m := Nat.sub_add_cancel him
    have hsharp := canonicalTiltSharp_norm_sub_le (tiltFrobInv (x.coeff i) i) (m - i)
    have hterm_eq : ((Quotient.out ((tiltFrobInv (x.coeff i) i).1 (m - i))).1 : ℂ_[p]) ^ (p ^ (m - i)) =
        ((Quotient.out ((x.coeff i).1 m)).1 : ℂ_[p]) ^ (p ^ (m - i)) := by
      simp only [tiltFrobInv, hidx]
    rw [hterm_eq] at hsharp
    calc (p : ℝ)⁻¹ ^ i *
            ‖((Quotient.out ((x.coeff i).1 m)).1 : ℂ_[p]) ^ (p ^ (m - i)) -
              canonicalTiltSharp p (tiltFrobInv (x.coeff i) i)‖
        ≤ (p : ℝ)⁻¹ ^ i * (p : ℝ)⁻¹ ^ (m - i + 1) :=
          mul_le_mul_of_nonneg_left hsharp (pow_nonneg hp_inv_nonneg _)
      _ = (p : ℝ)⁻¹ ^ (i + (m - i + 1)) := (pow_add _ _ _).symm
      _ = (p : ℝ)⁻¹ ^ (m + 1) := by congr 1; omega
  have hzero : Filter.Tendsto (fun m => ghostApproxCp p x m - ∑ i ∈ Finset.range (m + 1), f i)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hdiff ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hp_inv_nonneg hp_lt_one).comp
      (Filter.tendsto_add_atTop_nat 1)
  simpa using hzero.add hpartial

private theorem ghostLiftWitt_map_eq (p : ℕ) [Fact p.Prime] (m : ℕ)
    (x : WittVector p (TiltRing 𝓞_ℂ_[p] p)) :
    WittVector.map (Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])})) (ghostLiftWitt p x m) =
      WittVector.map
        ({ toFun := fun a : TiltRing 𝓞_ℂ_[p] p => a.1 m
           map_one' := rfl
           map_mul' := fun _ _ => rfl
           map_zero' := rfl
           map_add' := fun _ _ => rfl } :
          TiltRing 𝓞_ℂ_[p] p →+* (𝓞_ℂ_[p] ⧸ Ideal.span {(p : 𝓞_ℂ_[p])})) x := by
  ext i
  simp [WittVector.map_coeff, ghostLiftWitt, Ideal.Quotient.mk_out]

theorem canonicalThetaCp_map_one (p : ℕ) [Fact p.Prime] :
    canonicalThetaCp p 1 = 1 := by
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hp_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hpow0 : Filter.Tendsto (fun m : ℕ => (p : ℝ)⁻¹ ^ (m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp_inv_nonneg hp_lt_one).comp
      (Filter.tendsto_add_atTop_nat 1)
  have h1 : ∀ m, ‖ghostApproxCp p 1 m - 1‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := fun m => by
    have hEq : WittVector.map (Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])})) (ghostLiftWitt p 1 m) =
        WittVector.map (Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])})) 1 := by
      rw [ghostLiftWitt_map_eq, map_one, map_one]
    have hsub := ghostComponent_sub_norm_le m (ghostLiftWitt p 1 m) 1 hEq
    rw [map_one (WittVector.ghostComponent m), OneMemClass.coe_one] at hsub
    exact hsub
  have ht1 : Filter.Tendsto (ghostApproxCp p 1) Filter.atTop (nhds 1) := by
    have hz : Filter.Tendsto (fun m => ghostApproxCp p 1 m - 1) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) h1 hpow0
    have hsum := hz.add (tendsto_const_nhds (x := (1 : ℂ_[p])))
    simpa only [sub_add_cancel, zero_add] using hsum
  exact tendsto_nhds_unique (ghostApproxCp_tendsto 1) ht1

theorem canonicalThetaCp_map_zero (p : ℕ) [Fact p.Prime] :
    canonicalThetaCp p 0 = 0 := by
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hp_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hpow0 : Filter.Tendsto (fun m : ℕ => (p : ℝ)⁻¹ ^ (m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp_inv_nonneg hp_lt_one).comp
      (Filter.tendsto_add_atTop_nat 1)
  have h0 : ∀ m, ‖ghostApproxCp p 0 m‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := fun m => by
    have hEq : WittVector.map (Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])})) (ghostLiftWitt p 0 m) =
        WittVector.map (Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])})) 0 := by
      rw [ghostLiftWitt_map_eq, map_zero, map_zero]
    have hsub := ghostComponent_sub_norm_le m (ghostLiftWitt p 0 m) 0 hEq
    rw [map_zero (WittVector.ghostComponent m), ZeroMemClass.coe_zero, sub_zero] at hsub
    exact hsub
  have ht0 : Filter.Tendsto (ghostApproxCp p 0) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) h0 hpow0
  exact tendsto_nhds_unique (ghostApproxCp_tendsto 0) ht0

private theorem wittMap_add_eq {p : ℕ} [Fact p.Prime] {A B C : Type*}
    [CommRing A] [CommRing B] [CommRing C]
    (π : A →+* C) (e : B →+* C) (x y : WittVector p B) (lx ly lxy : WittVector p A)
    (hx : WittVector.map π lx = WittVector.map e x)
    (hy : WittVector.map π ly = WittVector.map e y)
    (hxy : WittVector.map π lxy = WittVector.map e (x + y)) :
    WittVector.map π lxy = WittVector.map π (lx + ly) := by
  rw [hxy, map_add, ← hx, ← hy, map_add]

private theorem wittMap_mul_eq {p : ℕ} [Fact p.Prime] {A B C : Type*}
    [CommRing A] [CommRing B] [CommRing C]
    (π : A →+* C) (e : B →+* C) (x y : WittVector p B) (lx ly lxy : WittVector p A)
    (hx : WittVector.map π lx = WittVector.map e x)
    (hy : WittVector.map π ly = WittVector.map e y)
    (hxy : WittVector.map π lxy = WittVector.map e (x * y)) :
    WittVector.map π lxy = WittVector.map π (lx * ly) := by
  rw [hxy, map_mul, ← hx, ← hy, map_mul]

theorem canonicalThetaCp_map_add (p : ℕ) [Fact p.Prime]
    (x y : WittVector p (TiltRing 𝓞_ℂ_[p] p)) :
    canonicalThetaCp p (x + y) = canonicalThetaCp p x + canonicalThetaCp p y := by
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hp_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hpow0 : Filter.Tendsto (fun m : ℕ => (p : ℝ)⁻¹ ^ (m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp_inv_nonneg hp_lt_one).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hadd : ∀ m, ‖ghostApproxCp p (x + y) m - (ghostApproxCp p x m + ghostApproxCp p y m)‖ ≤
      (p : ℝ)⁻¹ ^ (m + 1) := fun m => by
    have hEq := wittMap_add_eq
      (Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}))
      ({ toFun := fun a : TiltRing 𝓞_ℂ_[p] p => a.1 m
         map_one' := rfl, map_mul' := fun _ _ => rfl,
         map_zero' := rfl, map_add' := fun _ _ => rfl } :
        TiltRing 𝓞_ℂ_[p] p →+* (𝓞_ℂ_[p] ⧸ Ideal.span {(p : 𝓞_ℂ_[p])}))
      x y (ghostLiftWitt p x m) (ghostLiftWitt p y m) (ghostLiftWitt p (x + y) m)
      (ghostLiftWitt_map_eq p m x) (ghostLiftWitt_map_eq p m y) (ghostLiftWitt_map_eq p m (x + y))
    have hsub := ghostComponent_sub_norm_le m (ghostLiftWitt p (x + y) m)
      (ghostLiftWitt p x m + ghostLiftWitt p y m) hEq
    rw [map_add (WittVector.ghostComponent m)] at hsub
    simpa [ghostApproxCp] using hsub
  have hz : Filter.Tendsto
      (fun m => ghostApproxCp p (x + y) m - (ghostApproxCp p x m + ghostApproxCp p y m))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hadd hpow0
  have ht := hz.add ((ghostApproxCp_tendsto x).add (ghostApproxCp_tendsto y))
  have ht' : Filter.Tendsto (ghostApproxCp p (x + y)) Filter.atTop
      (nhds (canonicalThetaCp p x + canonicalThetaCp p y)) := by
    simpa only [sub_add_cancel, zero_add] using ht
  exact tendsto_nhds_unique (ghostApproxCp_tendsto (x + y)) ht'

theorem canonicalThetaCp_map_mul (p : ℕ) [Fact p.Prime]
    (x y : WittVector p (TiltRing 𝓞_ℂ_[p] p)) :
    canonicalThetaCp p (x * y) = canonicalThetaCp p x * canonicalThetaCp p y := by
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hp_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hpow0 : Filter.Tendsto (fun m : ℕ => (p : ℝ)⁻¹ ^ (m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp_inv_nonneg hp_lt_one).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hmul : ∀ m, ‖ghostApproxCp p (x * y) m - ghostApproxCp p x m * ghostApproxCp p y m‖ ≤
      (p : ℝ)⁻¹ ^ (m + 1) := fun m => by
    have hEq := wittMap_mul_eq
      (Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}))
      ({ toFun := fun a : TiltRing 𝓞_ℂ_[p] p => a.1 m
         map_one' := rfl, map_mul' := fun _ _ => rfl,
         map_zero' := rfl, map_add' := fun _ _ => rfl } :
        TiltRing 𝓞_ℂ_[p] p →+* (𝓞_ℂ_[p] ⧸ Ideal.span {(p : 𝓞_ℂ_[p])}))
      x y (ghostLiftWitt p x m) (ghostLiftWitt p y m) (ghostLiftWitt p (x * y) m)
      (ghostLiftWitt_map_eq p m x) (ghostLiftWitt_map_eq p m y) (ghostLiftWitt_map_eq p m (x * y))
    have hsub := ghostComponent_sub_norm_le m (ghostLiftWitt p (x * y) m)
      (ghostLiftWitt p x m * ghostLiftWitt p y m) hEq
    rw [map_mul (WittVector.ghostComponent m)] at hsub
    simpa [ghostApproxCp] using hsub
  have hz : Filter.Tendsto
      (fun m => ghostApproxCp p (x * y) m - ghostApproxCp p x m * ghostApproxCp p y m)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hmul hpow0
  have ht := hz.add ((ghostApproxCp_tendsto x).mul (ghostApproxCp_tendsto y))
  have ht' : Filter.Tendsto (ghostApproxCp p (x * y)) Filter.atTop
      (nhds (canonicalThetaCp p x * canonicalThetaCp p y)) := by
    simpa only [sub_add_cancel, zero_add] using ht
  exact tendsto_nhds_unique (ghostApproxCp_tendsto (x * y)) ht'

/-- Fontaine's canonical `θ : W(𝓞_ℂ_[p]^♭) →+* ℂ_[p]` as a genuine **ring homomorphism**
(proved from ultrametric ghost-polynomial approximation, zero sorries). -/
def canonicalThetaCpHom (p : ℕ) [Fact p.Prime] :
    WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* ℂ_[p] where
  toFun := canonicalThetaCp p
  map_one' := canonicalThetaCp_map_one p
  map_zero' := canonicalThetaCp_map_zero p
  map_add' := canonicalThetaCp_map_add p
  map_mul' := canonicalThetaCp_map_mul p

/-- `‖canonicalThetaCpHom p x‖ ≤ 1` for every integral Witt vector `x ∈ W(𝓞_ℂ_[p]^♭)`. -/
theorem canonicalThetaCpHom_norm_le_one (p : ℕ) [Fact p.Prime]
    (x : WittVector p (TiltRing 𝓞_ℂ_[p] p)) :
    ‖canonicalThetaCpHom p x‖ ≤ 1 := by
  have ht : Filter.Tendsto (fun m => ‖ghostApproxCp p x m‖) Filter.atTop
      (nhds ‖canonicalThetaCpHom p x‖) := (ghostApproxCp_tendsto x).norm
  exact le_of_tendsto ht (Filter.Eventually.of_forall fun m =>
    cp_int_norm_le_one (WittVector.ghostComponent m (ghostLiftWitt p x m)))

/-- Canonical ring `W(𝓞_ℂ_[p]^♭)[1/p]` over Mathlib's `ℂ_[p]` (1-field structure wrapping
`Localization.Away p` so `whnf` never unfolds the nested `WittVector`/`TiltRing` tower). -/
structure CanonicalWittQp (p : ℕ) [Fact p.Prime] where
  val : Localization.Away (p : WittVector p (TiltRing 𝓞_ℂ_[p] p))

def canonicalWittQpEquiv (p : ℕ) [Fact p.Prime] :
    CanonicalWittQp p ≃ Localization.Away (p : WittVector p (TiltRing 𝓞_ℂ_[p] p)) where
  toFun := CanonicalWittQp.val
  invFun := CanonicalWittQp.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingCanonicalWittQp (p : ℕ) [Fact p.Prime] : CommRing (CanonicalWittQp p) :=
  (canonicalWittQpEquiv p).commRing

def canonicalWittQpRingEquiv (p : ℕ) [Fact p.Prime] :
    CanonicalWittQp p ≃+* Localization.Away (p : WittVector p (TiltRing 𝓞_ℂ_[p] p)) :=
  (canonicalWittQpEquiv p).ringEquiv

def canonicalWittToQp (p : ℕ) [Fact p.Prime] :
    WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* CanonicalWittQp p :=
  (canonicalWittQpRingEquiv p).symm.toRingHom.comp
    (algebraMap (WittVector p (TiltRing 𝓞_ℂ_[p] p))
      (Localization.Away (p : WittVector p (TiltRing 𝓞_ℂ_[p] p))))

/-- Canonical localized Fontaine homomorphism `θ[1/p] : W(𝓞_ℂ_[p]^♭)[1/p] →+* ℂ_[p]`. -/
def canonicalThetaQpHom (p : ℕ) [Fact p.Prime] : CanonicalWittQp p →+* ℂ_[p] :=
  (IsLocalization.Away.lift (x := (p : WittVector p (TiltRing 𝓞_ℂ_[p] p)))
    (g := canonicalThetaCpHom p) (by
      have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      simpa [map_natCast] using isUnit_iff_ne_zero.mpr hp0)).comp
    (canonicalWittQpRingEquiv p).toRingHom

theorem canonicalThetaQpHom_comp_witt (p : ℕ) [Fact p.Prime]
    (x : WittVector p (TiltRing 𝓞_ℂ_[p] p)) :
    canonicalThetaQpHom p (canonicalWittToQp p x) = canonicalThetaCpHom p x := by
  unfold canonicalThetaQpHom canonicalWittToQp
  simp only [RingHom.comp_apply]
  exact IsLocalization.Away.lift_eq (x := (p : WittVector p (TiltRing 𝓞_ℂ_[p] p)))
    (g := canonicalThetaCpHom p) _ x

/-- Canonical kernel ideal `I_θ = ker(θ[1/p]) ⊆ W(𝓞_ℂ_[p]^♭)[1/p]`. -/
def canonicalKerThetaIdeal (p : ℕ) [Fact p.Prime] : Ideal (CanonicalWittQp p) :=
  RingHom.ker (canonicalThetaQpHom p)

/-- Non-vacuity witness 1: `canonicalKerThetaIdeal p` is a proper ideal (`≠ ⊤`). -/
theorem canonicalKerThetaIdeal_ne_top (p : ℕ) [Fact p.Prime] :
    canonicalKerThetaIdeal p ≠ ⊤ := by
  intro htop
  have h1 : (1 : CanonicalWittQp p) ∈ canonicalKerThetaIdeal p := htop ▸ Submodule.mem_top
  change canonicalThetaQpHom p 1 = 0 at h1
  rw [map_one] at h1
  exact one_ne_zero h1

/-- Canonical Fontaine ring `B_dR^+` constructed directly from Mathlib's `ℂ_[p]` and `𝓞_ℂ_[p]`
(no free/existential carrier type!). -/
structure CanonicalBdRPlus (p : ℕ) [Fact p.Prime] where
  val : FontaineBdRPlusRing (canonicalKerThetaIdeal p)

def canonicalBdRPlusEquiv (p : ℕ) [Fact p.Prime] :
    CanonicalBdRPlus p ≃ FontaineBdRPlusRing (canonicalKerThetaIdeal p) where
  toFun := CanonicalBdRPlus.val
  invFun := CanonicalBdRPlus.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingCanonicalBdRPlus (p : ℕ) [Fact p.Prime] : CommRing (CanonicalBdRPlus p) :=
  (canonicalBdRPlusEquiv p).commRing

def canonicalBdRPlusRingEquiv (p : ℕ) [Fact p.Prime] :
    CanonicalBdRPlus p ≃+* FontaineBdRPlusRing (canonicalKerThetaIdeal p) :=
  (canonicalBdRPlusEquiv p).ringEquiv

/-- Canonical map `W(𝓞_ℂ_[p]^♭) →+* FontaineBdRPlusRing (canonicalKerThetaIdeal p)`. -/
def canonicalWittToBdRPlusRaw (p : ℕ) [Fact p.Prime] :
    WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* FontaineBdRPlusRing (canonicalKerThetaIdeal p) where
  toFun x :=
    ⟨fun m => Ideal.Quotient.mk (canonicalKerThetaIdeal p ^ m) (canonicalWittToQp p x),
     fun m => Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (Nat.le_succ m)) _⟩
  map_one' := by apply Subtype.ext; funext m; simp [map_one]
  map_mul' a b := by apply Subtype.ext; funext m; simp [map_mul]
  map_zero' := by apply Subtype.ext; funext m; simp [map_zero]
  map_add' a b := by apply Subtype.ext; funext m; simp [map_add]

/-- Canonical map `W(𝓞_ℂ_[p]^♭) →+* CanonicalBdRPlus p`. -/
def canonicalWittToBdRPlus (p : ℕ) [Fact p.Prime] :
    WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* CanonicalBdRPlus p :=
  (canonicalBdRPlusRingEquiv p).symm.toRingHom.comp (canonicalWittToBdRPlusRaw p)

/-- Canonical image of `W(𝓞_ℂ_[p]^♭)` inside `FontaineBdRPlusRing (canonicalKerThetaIdeal p)`. -/
def canonicalWittInBdRPlus (p : ℕ) [Fact p.Prime] :
    Subring (FontaineBdRPlusRing (canonicalKerThetaIdeal p)) :=
  RingHom.range (canonicalWittToBdRPlusRaw p)

/-- Canonical `Fil^i B_dR^+` as an ideal of `CanonicalBdRPlus p`. -/
def canonicalFilBdRPlus (p : ℕ) [Fact p.Prime] (i : ℕ) : Ideal (CanonicalBdRPlus p) :=
  (filBdRPlus (canonicalKerThetaIdeal p) i).comap (canonicalBdRPlusRingEquiv p).toRingHom

/-- Non-vacuity witness 2: `CanonicalBdRPlus p` is genuinely nontrivial (`1 ≠ 0`). -/
theorem canonicalBdRPlus_nontrivial (p : ℕ) [Fact p.Prime] :
    Nontrivial (CanonicalBdRPlus p) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 : (canonicalBdRPlusRingEquiv p 1).1 1 = (canonicalBdRPlusRingEquiv p 0).1 1 :=
    congr_fun (congr_arg Subtype.val (congr_arg (canonicalBdRPlusRingEquiv p) h)) 1
  simp only [map_one, map_zero] at h1
  change Ideal.Quotient.mk (canonicalKerThetaIdeal p ^ 1) (1 : CanonicalWittQp p) = 0 at h1
  rw [pow_one, Ideal.Quotient.eq_zero_iff_mem] at h1
  change canonicalThetaQpHom p 1 = 0 at h1
  rw [map_one] at h1
  exact one_ne_zero h1

set_option maxHeartbeats 1600000 in
/-- Canonical Fontaine ring `A_cris` constructed directly as the `p`-adic completion of the
divided-power subring `AcrisPreSubring` for the **integral** kernel `W_img ∩ Fil^1`
inside `CanonicalBdRPlus p`. -/
structure CanonicalAcris (p : ℕ) [Fact p.Prime] where
  val : AcrisRing (canonicalKerThetaIdeal p) (canonicalWittInBdRPlus p) p

def canonicalAcrisEquiv (p : ℕ) [Fact p.Prime] :
    CanonicalAcris p ≃ AcrisRing (canonicalKerThetaIdeal p) (canonicalWittInBdRPlus p) p where
  toFun := CanonicalAcris.val
  invFun := CanonicalAcris.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingCanonicalAcris (p : ℕ) [Fact p.Prime] : CommRing (CanonicalAcris p) :=
  (canonicalAcrisEquiv p).commRing

/-- Canonical Fontaine ring `B_dR = B_dR^+[1/t]` for a uniformizer `t ∈ Fil^1 B_dR^+ \ Fil^2 B_dR^+`. -/
structure CanonicalBdR (p : ℕ) [Fact p.Prime] (t : CanonicalBdRPlus p) where
  val : Localization.Away t

def canonicalBdREquiv (p : ℕ) [Fact p.Prime] (t : CanonicalBdRPlus p) :
    CanonicalBdR p t ≃ Localization.Away t where
  toFun := CanonicalBdR.val
  invFun := CanonicalBdR.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingCanonicalBdR (p : ℕ) [Fact p.Prime] (t : CanonicalBdRPlus p) :
    CommRing (CanonicalBdR p t) :=
  (canonicalBdREquiv p t).commRing

def canonicalBdRRingEquiv (p : ℕ) [Fact p.Prime] (t : CanonicalBdRPlus p) :
    CanonicalBdR p t ≃+* Localization.Away t :=
  (canonicalBdREquiv p t).ringEquiv

def canonicalBdRPlusToBdR (p : ℕ) [Fact p.Prime] (t : CanonicalBdRPlus p) :
    CanonicalBdRPlus p →+* CanonicalBdR p t :=
  (canonicalBdRRingEquiv p t).symm.toRingHom.comp
    (algebraMap (CanonicalBdRPlus p) (Localization.Away t))

/-- Canonical Fontaine ring `B_cris = A_cris[1/t]`. -/
structure CanonicalBcris (p : ℕ) [Fact p.Prime] (t : CanonicalAcris p) where
  val : Localization.Away t

def canonicalBcrisEquiv (p : ℕ) [Fact p.Prime] (t : CanonicalAcris p) :
    CanonicalBcris p t ≃ Localization.Away t where
  toFun := CanonicalBcris.val
  invFun := CanonicalBcris.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingCanonicalBcris (p : ℕ) [Fact p.Prime] (t : CanonicalAcris p) :
    CommRing (CanonicalBcris p t) :=
  (canonicalBcrisEquiv p t).commRing

def canonicalAcrisToBcris (p : ℕ) [Fact p.Prime] (t : CanonicalAcris p) :
    CanonicalAcris p →+* CanonicalBcris p t :=
  (canonicalBcrisEquiv p t).ringEquiv.symm.toRingHom.comp
    (algebraMap (CanonicalAcris p) (Localization.Away t))

/-- Canonical homomorphism from any ring `R` to its `I`-adic completion `FontaineBdRPlusRing I`. -/
def toBdRPlusRing {R : Type*} [CommRing R] (I : Ideal R) : R →+* FontaineBdRPlusRing I where
  toFun y :=
    ⟨fun m => Ideal.Quotient.mk (I ^ m) y,
     fun m => Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (Nat.le_succ m)) y⟩
  map_one' := Subtype.ext (funext fun m => map_one (Ideal.Quotient.mk (I ^ m)))
  map_mul' a b := Subtype.ext (funext fun m => map_mul (Ideal.Quotient.mk (I ^ m)) a b)
  map_zero' := Subtype.ext (funext fun m => map_zero (Ideal.Quotient.mk (I ^ m)))
  map_add' a b := Subtype.ext (funext fun m => map_add (Ideal.Quotient.mk (I ^ m)) a b)

set_option maxHeartbeats 1600000 in
/-- Canonical map `W(𝓞_ℂ_[p]^♭) →+* CanonicalAcris p` via `AcrisPreSubring`. -/
def canonicalWittToAcris (p : ℕ) [Fact p.Prime] :
    WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* CanonicalAcris p :=
  let Apre := AcrisPreSubring (canonicalKerThetaIdeal p) (canonicalWittInBdRPlus p)
  let I : Ideal Apre := Ideal.span {(p : Apre)}
  let toPre : WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* Apre :=
    { toFun := fun x => ⟨canonicalWittToBdRPlusRaw p x, Subring.subset_closure (Or.inl ⟨x, rfl⟩)⟩
      map_one' := Subtype.ext (map_one (canonicalWittToBdRPlusRaw p))
      map_mul' := fun a b => Subtype.ext (map_mul (canonicalWittToBdRPlusRaw p) a b)
      map_zero' := Subtype.ext (map_zero (canonicalWittToBdRPlusRaw p))
      map_add' := fun a b => Subtype.ext (map_add (canonicalWittToBdRPlusRaw p) a b) }
  (canonicalAcrisEquiv p).ringEquiv.symm.toRingHom.comp ((toBdRPlusRing I).comp toPre)

/-- Generic nontriviality of the `I`-adic completion `FontaineBdRPlusRing I` whenever `I ≠ ⊤`. -/
theorem fontaineBdRPlusRing_nontrivial_of_ne_top {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ≠ ⊤) : Nontrivial (FontaineBdRPlusRing I) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 : (1 : FontaineBdRPlusRing I).1 1 = (0 : FontaineBdRPlusRing I).1 1 :=
    congr_fun (congr_arg Subtype.val h) 1
  change Ideal.Quotient.mk (I ^ 1) (1 : R) = 0 at h1
  rw [pow_one, Ideal.Quotient.eq_zero_iff_mem] at h1
  exact hI (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)

/-- Generic properness of `(p)` in `AcrisPreSubring I W_img` whenever a ring hom `θ` to `ℂ_[p]`
maps `W_img` into the unit ball `𝓞_ℂ_[p]` and vanishes on `Fil^1`. -/
theorem acrisPreSubring_span_p_ne_top {R : Type*} [CommRing R] {I : Ideal R}
    {W_img : Subring (FontaineBdRPlusRing I)} {p : ℕ} [Fact p.Prime]
    (θ : FontaineBdRPlusRing I →+* ℂ_[p])
    (hW : ∀ y ∈ W_img, ‖θ y‖ ≤ 1)
    (hFil : ∀ y ∈ filBdRPlus I 1, θ y = 0) :
    Ideal.span {(p : AcrisPreSubring I W_img)} ≠ ⊤ := by
  have hθ_int : ∀ y : FontaineBdRPlusRing I, y ∈ AcrisPreSubring I W_img → ‖θ y‖ ≤ 1 := by
    intro y hy
    refine Subring.closure_induction (p := fun y _ => ‖θ y‖ ≤ 1) ?_ ?_ ?_ ?_ ?_ ?_ hy
    · rintro z (hzW | ⟨ξ, m, _, hξ_fil, hm⟩)
      · exact hW z hzW
      · have hθξ : θ ξ = 0 := hFil ξ hξ_fil
        have hmul := congr_arg θ hm
        rw [map_mul, map_natCast, map_pow, hθξ] at hmul
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero] at hmul
          rw [hmul, norm_one]
        · rw [zero_pow hm0] at hmul
          have hfac_ne : ((m.factorial : ℕ) : ℂ_[p]) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hz0 : θ z = 0 := (mul_eq_zero.mp hmul).resolve_left hfac_ne
          rw [hz0, norm_zero]
          exact zero_le_one
    · rw [map_zero, norm_zero]; exact zero_le_one
    · rw [map_one, norm_one]
    · intro a b _ _ ha hb
      rw [map_add]
      exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ha hb)
    · intro a _ ha
      rw [map_neg, norm_neg]; exact ha
    · intro a b _ _ ha hb
      rw [map_mul, norm_mul]
      calc ‖θ a‖ * ‖θ b‖ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  intro htop
  have h1 : (1 : AcrisPreSubring I W_img) ∈ Ideal.span {(p : AcrisPreSubring I W_img)} :=
    htop ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at h1
  rcases h1 with ⟨c, hc⟩
  have hval := congr_arg (fun z : AcrisPreSubring I W_img => θ z.1) hc
  simp only [Subring.coe_one, Subring.coe_mul, Subring.coe_natCast, map_one, map_mul,
    map_natCast] at hval
  have hnorm : (1 : ℝ) ≤ (p : ℝ)⁻¹ := by
    calc (1 : ℝ) = ‖(1 : ℂ_[p])‖ := norm_one.symm
      _ = ‖(p : ℂ_[p]) * θ c.1‖ := by rw [hval]
      _ = (p : ℝ)⁻¹ * ‖θ c.1‖ := by rw [norm_mul, cp_norm_p]
      _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hθ_int c.1 c.2) (inv_nonneg.mpr (Nat.cast_nonneg p))
      _ = (p : ℝ)⁻¹ := mul_one _
  have hp_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  exact not_lt_of_ge hnorm hp_lt_one

set_option maxHeartbeats 1600000 in
/-- Non-vacuity witness 3: `CanonicalAcris p` is genuinely nontrivial (`1 ≠ 0`), because
`θ : B_dR^+ →+* ℂ_[p]` maps `A_cris^pre` into `𝓞_ℂ_[p]` so `1 ∉ p · A_cris^pre`. -/
theorem canonicalAcris_nontrivial (p : ℕ) [Fact p.Prime] :
    Nontrivial (CanonicalAcris p) := by
  let eval1 : FontaineBdRPlusRing (canonicalKerThetaIdeal p) →+*
      (CanonicalWittQp p ⧸ canonicalKerThetaIdeal p ^ 1) :=
    { toFun := fun x => x.1 1
      map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let liftTheta : (CanonicalWittQp p ⧸ canonicalKerThetaIdeal p ^ 1) →+* ℂ_[p] :=
    Ideal.Quotient.lift (canonicalKerThetaIdeal p ^ 1) (canonicalThetaQpHom p) (fun a ha => by
      rw [pow_one] at ha; exact ha)
  let θ_BdR : FontaineBdRPlusRing (canonicalKerThetaIdeal p) →+* ℂ_[p] := liftTheta.comp eval1
  have hne : Ideal.span {(p : AcrisPreSubring (canonicalKerThetaIdeal p) (canonicalWittInBdRPlus p))} ≠ ⊤ :=
    acrisPreSubring_span_p_ne_top θ_BdR
      (fun y hy => by
        rcases hy with ⟨w, rfl⟩
        have heq : θ_BdR (canonicalWittToBdRPlusRaw p w) = canonicalThetaCpHom p w :=
          canonicalThetaQpHom_comp_witt p w
        rw [heq]
        exact canonicalThetaCpHom_norm_le_one p w)
      (fun y hy => by
        change liftTheta (y.1 1) = 0
        rw [hy, map_zero])
  obtain ⟨a, b, hab⟩ := (fontaineBdRPlusRing_nontrivial_of_ne_top hne).exists_pair_ne
  exact ⟨⟨(canonicalAcrisEquiv p).symm a, (canonicalAcrisEquiv p).symm b,
    fun h => hab ((canonicalAcrisEquiv p).symm.injective h)⟩⟩

/-- Functorial action of a continuous `ℚ_[p]`-automorphism `g : ℂ_[p] ≃+* ℂ_[p]` (preserving
`𝓞_ℂ_[p]`) on the tilt ring `TiltRing 𝓞_ℂ_[p] p`. -/
def tiltActOfCp {p : ℕ} [Fact p.Prime] (g : ℂ_[p] ≃+* ℂ_[p])
    (hg : ∀ x : ℂ_[p], x ∈ 𝓞_ℂ_[p] ↔ g x ∈ 𝓞_ℂ_[p]) :
    TiltRing 𝓞_ℂ_[p] p ≃+* TiltRing 𝓞_ℂ_[p] p :=
  let gO : 𝓞_ℂ_[p] ≃+* 𝓞_ℂ_[p] :=
    { toFun := fun x => ⟨g x.1, (hg x.1).mp x.2⟩
      invFun := fun y => ⟨g.symm y.1, (hg (g.symm y.1)).mpr (by simp)⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun a b => by ext; exact map_mul g a.1 b.1
      map_add' := fun a b => by ext; exact map_add g a.1 b.1 }
  let gMod : (𝓞_ℂ_[p] ⧸ Ideal.span {(p : 𝓞_ℂ_[p])}) ≃+* (𝓞_ℂ_[p] ⧸ Ideal.span {(p : 𝓞_ℂ_[p])}) :=
    Ideal.quotientEquiv (Ideal.span {(p : 𝓞_ℂ_[p])}) (Ideal.span {(p : 𝓞_ℂ_[p])}) gO
      (by
        rw [Ideal.map_span, Set.image_singleton]
        have hp : (gO.toRingHom) (p : 𝓞_ℂ_[p]) = (p : 𝓞_ℂ_[p]) := map_natCast gO.toRingHom p
        exact congr_arg (fun z => Ideal.span ({z} : Set 𝓞_ℂ_[p])) hp.symm)
  { toFun := fun a =>
      ⟨fun k => gMod (a.1 k), fun k => by rw [← map_pow, a.2 k]⟩
    invFun := fun a =>
      ⟨fun k => gMod.symm (a.1 k), fun k => by rw [← map_pow, a.2 k]⟩
    left_inv := fun a => by ext k; exact gMod.symm_apply_apply (a.1 k)
    right_inv := fun a => by ext k; exact gMod.apply_symm_apply (a.1 k)
    map_mul' := fun a b => by ext k; exact map_mul gMod (a.1 k) (b.1 k)
    map_add' := fun a b => by ext k; exact map_add gMod (a.1 k) (b.1 k) }

/-- Canonical maximal unramified subextension `K_0 ⊆ v.adicCompletion F` over `ℚ_[p]` (generated
by roots of unity of order coprime to `p` in `v.adicCompletion F`). -/
def maxUnramifiedSubfield {F : Type*} [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) [Algebra ℚ_[p] (v.adicCompletion F)] :
    IntermediateField ℚ_[p] (v.adicCompletion F) :=
  IntermediateField.adjoin ℚ_[p]
    {x : v.adicCompletion F | ∃ m : ℕ, Nat.Coprime m p ∧ m ≠ 0 ∧ x ^ m = 1}

/-- Canonical local `p`-adic Hodge setup at a place `v | p` of `F`:
NO free/existential period ring types! Every carrier is pinned canonically:
- `K = v.adicCompletion F` (Mathlib's local completion `F_v`),
- `K_0 = maxUnramifiedSubfield p v ⊆ F_v`,
- `ℂ_p = ℂ_[p]` (Mathlib's `PadicComplex p`),
- `B_dR = CanonicalBdR p t_dR` (constructed from `TiltRing 𝓞_ℂ_[p] p` and `canonicalKerThetaIdeal p`),
- `B_cris = CanonicalBcris p t_cris` (constructed from `CanonicalAcris p`),
- `actCp : D_w →* (ℂ_[p] ≃+* ℂ_[p])` is continuous, preserves `𝓞_ℂ_[p]`, fixes `F_v`, and agrees
  with `galEquiv` on `AlgebraicClosure F` under a fixed embedding `embBar : AlgebraicClosure F →+* ℂ_[p]`.
- `actBdR` and `actBcris` are constrained to agree with the functorial `WittVector.map (tiltActOfCp ...)`
  action on the canonical image of `W(𝓞_ℂ_[p]^♭)`. -/
structure CanonicalLocalFontaineData (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) where
  w : Ideal (AlgClosureIntegers F)
  hw : LiesOverPlace F v w
  [algQpFv : Algebra ℚ_[p] (v.adicCompletion F)]
  embFv : v.adicCompletion F →ₐ[ℚ_[p]] ℂ_[p]
  embAlgCl : AlgebraicClosure ℚ_[p] →ₐ[ℚ_[p]] ℂ_[p]
  embFvAlgCl : v.adicCompletion F →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]
  embFv_eq : ∀ x : v.adicCompletion F, embAlgCl (embFvAlgCl x) = embFv x
  embBar : AlgebraicClosure F →+* ℂ_[p]
  embBar_compat : ∀ x : F, embBar (algebraMap F (AlgebraicClosure F) x) =
    embFv (algebraMap F (v.adicCompletion F) x)
  t_dR : CanonicalBdRPlus p
  ht_dR_mem : t_dR ∈ canonicalFilBdRPlus p 1
  ht_dR_nmem : t_dR ∉ canonicalFilBdRPlus p 2
  nontrivial_BdR : Nontrivial (CanonicalBdR p t_dR)
  t_cris : CanonicalAcris p
  nontrivial_Bcris : Nontrivial (CanonicalBcris p t_cris)
  acrisToBdR : CanonicalAcris p →+* CanonicalBdR p t_dR
  acrisToBdR_inj : Function.Injective acrisToBdR
  acrisToBdR_witt : ∀ x : WittVector p (TiltRing 𝓞_ℂ_[p] p),
    acrisToBdR (canonicalWittToAcris p x) = canonicalBdRPlusToBdR p t_dR (canonicalWittToBdRPlus p x)
  acrisToBdR_t : acrisToBdR t_cris = canonicalBdRPlusToBdR p t_dR t_dR
  [algFvBdR : Algebra (v.adicCompletion F) (CanonicalBdR p t_dR)]
  [algK0Bcris : Algebra (maxUnramifiedSubfield p v) (CanonicalBcris p t_cris)]
  [algQpBdR : Algebra ℚ_[p] (CanonicalBdR p t_dR)]
  [algQpBcris : Algebra ℚ_[p] (CanonicalBcris p t_cris)]
  [towerFvBdR : IsScalarTower ℚ_[p] (v.adicCompletion F) (CanonicalBdR p t_dR)]
  [towerK0Bcris : IsScalarTower ℚ_[p] (maxUnramifiedSubfield p v) (CanonicalBcris p t_cris)]
  actCp : decompositionGroup F w →* (ℂ_[p] ≃+* ℂ_[p])
  actCp_cont : ∀ g, Continuous (actCp g)
  actCp_int : ∀ g (x : ℂ_[p]), x ∈ 𝓞_ℂ_[p] ↔ actCp g x ∈ 𝓞_ℂ_[p]
  actCp_gal : ∀ (g : decompositionGroup F w) (x : AlgebraicClosure F),
    actCp g (embBar x) = embBar (galEquiv g.1 x)
  actCp_fixFv : ∀ (g : decompositionGroup F w) (x : v.adicCompletion F),
    actCp g (embFv x) = embFv x
  actBdR : decompositionGroup F w →* (CanonicalBdR p t_dR ≃+* CanonicalBdR p t_dR)
  actBdR_fixFv : ∀ (g : decompositionGroup F w) (x : v.adicCompletion F),
    actBdR g (algebraMap (v.adicCompletion F) (CanonicalBdR p t_dR) x) =
      algebraMap (v.adicCompletion F) (CanonicalBdR p t_dR) x
  actBdR_fixQp : ∀ (g : decompositionGroup F w) (q : ℚ_[p]),
    actBdR g (algebraMap ℚ_[p] (CanonicalBdR p t_dR) q) =
      algebraMap ℚ_[p] (CanonicalBdR p t_dR) q
  actBdR_witt : ∀ (g : decompositionGroup F w) (x : WittVector p (TiltRing 𝓞_ℂ_[p] p)),
    let fwd : WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* CanonicalBdR p t_dR :=
      (canonicalBdRPlusToBdR p t_dR).comp (canonicalWittToBdRPlus p)
    actBdR g (fwd x) = fwd (WittVector.map (tiltActOfCp (actCp g) (actCp_int g)).toRingHom x)
  actBcris : decompositionGroup F w →* (CanonicalBcris p t_cris ≃+* CanonicalBcris p t_cris)
  actBcris_fixK0 : ∀ (g : decompositionGroup F w) (x : maxUnramifiedSubfield p v),
    actBcris g (algebraMap (maxUnramifiedSubfield p v) (CanonicalBcris p t_cris) x) =
      algebraMap (maxUnramifiedSubfield p v) (CanonicalBcris p t_cris) x
  actBcris_fixQp : ∀ (g : decompositionGroup F w) (q : ℚ_[p]),
    actBcris g (algebraMap ℚ_[p] (CanonicalBcris p t_cris) q) =
      algebraMap ℚ_[p] (CanonicalBcris p t_cris) q
  actBcris_witt : ∀ (g : decompositionGroup F w) (x : WittVector p (TiltRing 𝓞_ℂ_[p] p)),
    let fwd : WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* CanonicalBcris p t_cris :=
      (canonicalAcrisToBcris p t_cris).comp (canonicalWittToAcris p)
    actBcris g (fwd x) = fwd (WittVector.map (tiltActOfCp (actCp g) (actCp_int g)).toRingHom x)
  χ_cyc : AbsGal F →* ℤ_[p]ˣ
  hχ_cyc : IsPadicCyclotomicChar F p χ_cyc
  actBcris_t : ∀ g : decompositionGroup F w,
    actBcris g (canonicalAcrisToBcris p t_cris t_cris) =
      algebraMap ℚ_[p] (CanonicalBcris p t_cris) (χ_cyc g.1 : ℤ_[p]) *
        canonicalAcrisToBcris p t_cris t_cris

/-- `ρ : AlgClGaloisRep F p n` is de Rham at `v | p`:
`dim_{F_v} (CanonicalBdR p t_dR ⊗_{ℚ_p} E^n)^{D_w} = n · [E : ℚ_p]`. -/
def IsDeRhamAt {F : Type*} [Field F] [NumberField F] {p n : ℕ} [Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 F)} (data : CanonicalLocalFontaineData F p v)
    (ρ : AlgClGaloisRep F p n) : Prop :=
  letI := data.algQpFv
  letI := data.algFvBdR
  letI := data.algQpBdR
  letI := data.towerFvBdR
  IsFontaineAdmissible data.actBdR data.actBdR_fixFv data.actBdR_fixQp
    (ρ.rep.toMonoidHom.comp (decompositionGroup F data.w).subtype)

/-- `ρ : AlgClGaloisRep F p n` is crystalline at `v | p`:
`dim_{K_0} (CanonicalBcris p t_cris ⊗_{ℚ_p} E^n)^{D_w} = n · [E : ℚ_p]`. -/
def IsCrystallineAt {F : Type*} [Field F] [NumberField F] {p n : ℕ} [Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 F)} (data : CanonicalLocalFontaineData F p v)
    (ρ : AlgClGaloisRep F p n) : Prop :=
  letI := data.algQpFv
  letI := data.algK0Bcris
  letI := data.algQpBcris
  letI := data.towerK0Bcris
  IsFontaineAdmissible data.actBcris data.actBcris_fixK0 data.actBcris_fixQp
    (ρ.rep.toMonoidHom.comp (decompositionGroup F data.w).subtype)

/-- Labelled Hodge–Tate weights (filtration indices) at `v | p` for the embedding
`τ = data.embFvAlgCl : F_v →ₐ[ℚ_p] \bar{ℚ}_p` (`[BLGGT, §1.4, p. 8]`):
using the coefficient-trivial tensor product `CE = ℂ_[p] ⊗_{ℚ_p} E` (`E = ρ.coeffField`, where
`D_w` acts on `ℂ_[p]` fixing `data.embFv(F_v)` and trivially on `E`), the `m`-th covariant
Hodge–Tate graded piece `grM = (ℂ_[p](m) ⊗_{ℚ_p} E^n)^{D_w}` is an `R`-submodule of `Fin n → CE`
over `R = F_v ⊗_{ℚ_p} E` on which `g ∈ D_w` satisfies
`(g ⊗ id)(u_i) = (χ_cyc(g)^{-m} ⊗ 1) * ∑_j (1 ⊗ ρ(g⁻¹)_{i j}) * u_j`
(giving `HT(ε) = -1` and `HT(ℚ_p(-j)) = +j`). Base-changing `grM` along the `ℚ_p`-algebra map
`φ_τ : F_v ⊗_{ℚ_p} E →ₐ[ℚ_p] \bar{ℚ}_p` (`x ⊗ a ↦ data.embFvAlgCl x * ρ.embed a`) isolates the
exact `τ`-labelled component `grM_τ = \bar{ℚ}_p ⊗_{R, φ_τ} grM`, whose `\bar{ℚ}_p`-dimension
must equal `H.count m`. -/
def HasLabelledHodgeTateWeightsAt {F : Type*} [Field F] [NumberField F] {p n : ℕ} [Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 F)} (data : CanonicalLocalFontaineData F p v)
    (ρ : AlgClGaloisRep F p n) (H : Multiset ℤ) : Prop :=
  letI := data.algQpFv
  let R := TensorProduct ℚ_[p] (v.adicCompletion F) ρ.coeffField
  let CE := TensorProduct ℚ_[p] ℂ_[p] ρ.coeffField
  let mapR : R →ₐ[ℚ_[p]] CE :=
    Algebra.TensorProduct.map data.embFv (AlgHom.id ℚ_[p] ρ.coeffField)
  letI : Algebra R CE := mapR.toRingHom.toAlgebra
  let φ_τ : R →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] :=
    Algebra.TensorProduct.lift data.embFvAlgCl ρ.embed (fun _ _ => Commute.all _ _)
  letI : Algebra R (AlgebraicClosure ℚ_[p]) := φ_τ.toRingHom.toAlgebra
  let actCpAlg (g : decompositionGroup F data.w) : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p] :=
    { toRingHom := (data.actCp g).toRingHom
      commutes' := fun q => by
        have h1 : algebraMap ℚ_[p] ℂ_[p] q = data.embFv (algebraMap ℚ_[p] (v.adicCompletion F) q) :=
          (data.embFv.commutes q).symm
        rw [h1]
        exact data.actCp_fixFv g (algebraMap ℚ_[p] (v.adicCompletion F) q) }
  let actCE (g : decompositionGroup F data.w) : CE →ₐ[ℚ_[p]] CE :=
    Algebra.TensorProduct.map (actCpAlg g) (AlgHom.id ℚ_[p] ρ.coeffField)
  have hact_fixR : ∀ (g : decompositionGroup F data.w) (r : R), actCE g (mapR r) = mapR r := by
    intro g r
    have hcomp : (actCE g).comp mapR = mapR := by
      apply Algebra.TensorProduct.ext'
      intro x a
      rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      simp only [AlgHom.id_apply]
      congr 1
      exact data.actCp_fixFv g x
    exact AlgHom.congr_fun hcomp r
  ∀ m : ℤ,
    let grM : Submodule R (Fin n → CE) :=
      { carrier := {u | ∀ (g : decompositionGroup F data.w) (i : Fin n),
          actCE g (u i) =
            (((algebraMap ℚ_[p] ℂ_[p] (data.χ_cyc g.1 : ℤ_[p])) ^ (-m)) ⊗ₜ[ℚ_[p]] (1 : ρ.coeffField)) *
              (∑ j : Fin n, ((1 : ℂ_[p]) ⊗ₜ[ℚ_[p]] (ρ.rep g.1⁻¹).val i j) * u j)}
        zero_mem' := fun g i => by simp
        add_mem' := fun {u₁ u₂} h₁ h₂ g i => by
          simp only [Pi.add_apply, map_add, h₁ g i, h₂ g i, mul_add, Finset.sum_add_distrib]
        smul_mem' := fun r {u} hu g i => by
          change actCE g (mapR r * u i) = _
          rw [map_mul, hact_fixR g r, hu g i]
          simp only [Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
          have hmr : algebraMap R CE r = mapR r := rfl
          rw [hmr]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring }
    let grM_τ := TensorProduct R (AlgebraicClosure ℚ_[p]) grM
    FiniteDimensional (AlgebraicClosure ℚ_[p]) grM_τ ∧
      Module.finrank (AlgebraicClosure ℚ_[p]) grM_τ = H.count m

/-- Regular weakly compatible system of `n`-dimensional `ℓ`-adic Galois representations of `G_F`
(modeling `[BLGGT, §5.1]` via pairs `(p, ι)` plus the companion paper [GoI] §9 uniform unipotent bad inertia):
- Coefficient number field `M` with fixed complex embedding `coeffEmbed : M →+* ℂ`, finite bad set
  `badPlaces`, and common algebraic Frobenius polynomials `P_v ∈ M[X]` outside `badPlaces`;
- Members `member p ι` indexed by `(p, ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)`, matching
  `(goodPoly v).map (ι.symm ∘ coeffEmbed)` at all `v ∉ badPlaces`, `v ∤ p`;
- At every place `v | p` and every `data : CanonicalLocalFontaineData F p v`, `member p ι` is de Rham,
  crystalline if `v ∉ badPlaces`, and has labelled Hodge–Tate weights at `data.embFvAlgCl` equal to
  `htWeights ((ι ∘ data.embFvAlgCl) ∘ algebraMap F F_v)` (note: constructing a full inhabitant of
  `CanonicalLocalFontaineData F p v` remains an unformalized foundational obligation);
- Paper §9 uniform unipotent bad-inertia condition on a single open subgroup `unipInertiaSubgroup ≤ G_F`. -/
structure WeaklyCompatibleSystem (F : Type*) [Field F] [NumberField F] (n : ℕ) where
  coeffNumberField : Type
  [coeffFieldInst : Field coeffNumberField]
  [coeffNumFieldInst : NumberField coeffNumberField]
  coeffEmbed : coeffNumberField →+* ℂ
  badPlaces : Finset (HeightOneSpectrum (𝓞 F))
  goodPoly : HeightOneSpectrum (𝓞 F) → Polynomial coeffNumberField
  htWeights : (F →+* ℂ) → Multiset ℤ
  htWeights_card : ∀ τ, (htWeights τ).card = n
  htWeights_nodup : ∀ τ, (htWeights τ).Nodup
  unipInertiaSubgroup : Subgroup (AbsGal F)
  unipInertiaSubgroup_open : IsOpen (unipInertiaSubgroup : Set (AbsGal F))
  member : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicClosure ℚ_[p] ≃+* ℂ) → AlgClGaloisRep F p n
  member_semisimple : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
    IsSemisimple (member p ι)
  member_unramified_and_frob : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (v : HeightOneSpectrum (𝓞 F)), v ∉ badPlaces → ((p : 𝓞 F) ∉ v.asIdeal) →
      IsUnramifiedAt (member p ι) v ∧
      ∀ (w : Ideal (AlgClosureIntegers F)), LiesOverPlace F v w →
        ∀ (σ : AbsGal F), IsGeomFrobenius F v w σ →
          Matrix.charpoly ((member p ι).toGL σ).val =
            (goodPoly v).map (ι.symm.toRingHom.comp coeffEmbed)
  member_deRham_and_crys : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (v : HeightOneSpectrum (𝓞 F)), ((p : 𝓞 F) ∈ v.asIdeal) →
      ∀ (data : CanonicalLocalFontaineData F p v),
        letI := data.algQpFv
        IsDeRhamAt data (member p ι) ∧
        HasLabelledHodgeTateWeightsAt data (member p ι)
          (htWeights ((ι.toRingHom.comp data.embFvAlgCl.toRingHom).comp
            (algebraMap F (v.adicCompletion F)))) ∧
        (v ∉ badPlaces → IsCrystallineAt data (member p ι))
  member_bad_inertia_unipotent : ∀ (p : ℕ) [Fact p.Prime]
      (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (v : HeightOneSpectrum (𝓞 F)), v ∈ badPlaces → ((p : 𝓞 F) ∉ v.asIdeal) →
      ∀ (w : Ideal (AlgClosureIntegers F)), LiesOverPlace F v w →
        ∀ (σ : AbsGal F), σ ∈ inertiaGroup F w → σ ∈ unipInertiaSubgroup →
          (((member p ι).toGL σ).val - 1) ^ n = 0

attribute [instance] WeaklyCompatibleSystem.coeffFieldInst WeaklyCompatibleSystem.coeffNumFieldInst

/-! ### 5. Concrete Compiled Examples -/

/-- Example 3.1: The trivial `n`-dimensional `p`-adic Galois representation `G_F → GL_n(ℚ_p)`. -/
def trivialPadicRep (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PadicGaloisRep F p ℚ_[p] n where
  toMonoidHom := 1
  continuous_toFun := continuous_const

/-- The trivial `n`-dimensional Galois representation over `\bar{ℚ}_p`. -/
def trivialAlgClRep (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    AlgClGaloisRep F p n where
  coeffField := ℚ_[p]
  rep := trivialPadicRep F p n
  embed := Algebra.ofId ℚ_[p] (AlgebraicClosure ℚ_[p])

/-- The trivial representation is unramified at EVERY finite place `v` of `F`. -/
theorem trivialAlgClRep_isUnramified (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    IsUnramifiedAt (trivialAlgClRep F p n) v := by
  intro w _ σ _
  change (Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))) 1 = 1
  exact map_one _

/-- The 1-dimensional trivial Galois representation is irreducible and semisimple. -/
theorem trivialAlgClRep_one_isIrreducible (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] :
    IsIrreducible (trivialAlgClRep F p 1) := by
  refine ⟨by omega, fun W _ => ?_⟩
  have hdim : Module.finrank (AlgebraicClosure ℚ_[p]) (Fin 1 → AlgebraicClosure ℚ_[p]) = 1 := by
    simp
  have hle : Module.finrank (AlgebraicClosure ℚ_[p]) W ≤ 1 :=
    (Submodule.finrank_le W).trans_eq hdim
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left
    exact Submodule.finrank_eq_zero.mp h0
  · right
    exact Submodule.eq_top_of_finrank_eq (h1.trans hdim.symm)

theorem trivialAlgClRep_one_isSemisimple (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] :
    IsSemisimple (trivialAlgClRep F p 1) := by
  intro W hW
  rcases (trivialAlgClRep_one_isIrreducible F p).2 W hW with rfl | rfl
  · exact ⟨⊤, fun _ _ _ _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun g _ v hv => by
      rw [Submodule.mem_bot] at hv
      subst hv
      simp, isCompl_top_bot⟩

/-- Example 3.2: The 2-dimensional trivial representation has a 1-dimensional line subrep. -/
theorem trivialAlgClRep_two_hasLine (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] :
    HasLineOn (trivialAlgClRep F p 2) ⊤ := by
  let e0 : Fin 2 → AlgebraicClosure ℚ_[p] := ![1, 0]
  refine ⟨Submodule.span (AlgebraicClosure ℚ_[p]) {e0}, ?_, ?_⟩
  · intro g _ v hv
    have h1 : (trivialAlgClRep F p 2).toGL g = 1 := by
      change (Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))) 1 = 1
      exact map_one _
    rw [h1]
    simpa using hv
  · have hne : e0 ≠ 0 := by
      intro h
      have := congr_fun h 0
      simp [e0] at this
    exact finrank_span_singleton hne

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Example 3.3: Concrete compiled witnesses exercising `TiltRing`, `FontaineBHT`, `bhtAction`,
`FontaineBdRPlusRing`, and `filBdRPlus`. -/
example : (1 : ℕ → ℤ ⧸ Ideal.span {(5 : ℤ)}) ∈ TiltRing ℤ 5 :=
  (TiltRing ℤ 5).one_mem

theorem bhtAction_id_C (c : ℚ_[5]) :
    bhtAction (p := 5) (RingEquiv.refl ℚ_[5]) 1 (LaurentPolynomial.C c) = LaurentPolynomial.C c := by
  unfold bhtAction
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hmap : AddMonoidAlgebra.mapRingHom (M := ℤ) (RingEquiv.refl ℚ_[5]).toRingHom
      (LaurentPolynomial.C c) = LaurentPolynomial.C c := by
    change AddMonoidAlgebra.mapRingHom (M := ℤ) (RingEquiv.refl ℚ_[5]).toRingHom
      (AddMonoidAlgebra.single (0 : ℤ) c) = AddMonoidAlgebra.single (0 : ℤ) c
    exact AddMonoidAlgebra.mapRingHom_single (M := ℤ) (RingEquiv.refl ℚ_[5]).toRingHom 0 c
  rw [hmap]
  change (AddMonoidAlgebra.lift (R := ℚ_[5]) (M := ℤ) (A := FontaineBHT ℚ_[5]) _)
    (algebraMap ℚ_[5] (FontaineBHT ℚ_[5]) c) = algebraMap ℚ_[5] (FontaineBHT ℚ_[5]) c
  exact AlgHom.commutes _ c

theorem five_mem_filBdRPlus_one :
    (⟨fun m => Ideal.Quotient.mk (Ideal.span {(5 : ℤ)} ^ m) (5 : ℤ), fun m =>
      Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (Nat.le_succ m)) (5 : ℤ)⟩ :
      FontaineBdRPlusRing (Ideal.span {(5 : ℤ)})) ∈
    filBdRPlus (Ideal.span {(5 : ℤ)}) 1 := by
  change Ideal.Quotient.mk (Ideal.span {(5 : ℤ)} ^ 1) (5 : ℤ) = 0
  rw [pow_one, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Example 3.4: Concrete `IsFontaineAdmissible` witness for `E = ℚ_5`, `K = B = ℚ_5` (trivial
1-dimensional representation): `dim_K D_B = 1 * [ℚ_5 : ℚ_5] = 1`. -/
theorem trivialRep_isFontaineAdmissible (Γ : Type*) [Group Γ] :
    IsFontaineAdmissible (K := ℚ_[5]) (E := ℚ_[5]) (B := ℚ_[5]) (p := 5) (n := 1)
      (1 : Γ →* (ℚ_[5] ≃+* ℚ_[5])) (fun _ _ => rfl) (fun _ _ => rfl)
      (1 : Γ →* GL (Fin 1) ℚ_[5]) := by
  unfold IsFontaineAdmissible
  have htop : fontaineInvariants (K := ℚ_[5]) (E := ℚ_[5]) (B := ℚ_[5]) (p := 5) (n := 1)
      (1 : Γ →* (ℚ_[5] ≃+* ℚ_[5])) (fun _ _ => rfl) (fun _ _ => rfl)
      (1 : Γ →* GL (Fin 1) ℚ_[5]) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v g i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, MonoidHom.one_apply,
      Units.val_one, Matrix.one_apply_eq]
    induction (v 0) using TensorProduct.inductionOn with
    | tmul b e => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [htop]
  refine ⟨inferInstance, ?_⟩
  rw [finrank_top, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, one_smul, Module.finrank_tensorProduct, Module.finrank_self, mul_one]

/-- Example 3.5: Concrete `HasPartition` witness for `trivialAlgClRep F p 1` with partition `{1}`. -/
theorem trivialAlgClRep_one_hasPartition (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] :
    HasPartition (trivialAlgClRep F p 1) {1} := by
  refine ⟨1, fun _ => ⊤, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨fun _ _ _ _ => trivial, ?_, fun U hU _ => (trivialAlgClRep_one_isIrreducible F p).2 U hU⟩
    intro hbot
    dsimp only at hbot
    have h1 : (![1] : Fin 1 → AlgebraicClosure ℚ_[p]) ∈
        (⊤ : Submodule (AlgebraicClosure ℚ_[p]) (Fin 1 → AlgebraicClosure ℚ_[p])) := trivial
    rw [hbot, Submodule.mem_bot] at h1
    have := congr_fun h1 0
    simp at this
  · intro i
    have hempty : (⨆ (j : Fin 1) (_ : j ≠ i),
        (⊤ : Submodule (AlgebraicClosure ℚ_[p]) (Fin 1 → AlgebraicClosure ℚ_[p]))) = ⊥ := by
      simp [Fin.eq_zero i]
    rw [hempty]
    exact disjoint_bot_right
  · simp
  · simp

/-- Example 3.6: Unipotence check on the 1-dimensional trivial representation
`trivialAlgClRep ℚ p 1` (verifies the unipotent-inertia identity `(ρ(σ) - 1)^1 = 0`). -/
theorem trivialAlgClRep_badInertia_unipotent (p : ℕ) [Fact p.Prime] (σ : AbsGal ℚ) :
    (((trivialAlgClRep ℚ p 1).toGL σ).val - 1) ^ 1 = 0 := by
  have h1 : (trivialAlgClRep ℚ p 1).toGL σ = 1 := by
    change (Matrix.GeneralLinearGroup.map (Algebra.ofId ℚ_[p] (AlgebraicClosure ℚ_[p])).toRingHom) 1 = 1
    exact map_one _
  rw [h1]
  simp

/-- Example 3.7 (non-abelian covariant `fontaineInvariants` witness):
For the non-abelian group `S_3 = Equiv.Perm (Fin 3)` acting on `B = (Fin 3 → ℚ_5)` by
`(actB σ f)(x) = f(σ⁻¹ x)` and via its 3-dimensional permutation representation
`ρ : S_3 →* GL_3(ℚ_5)` (`ρ(σ)_{i j} = δ_{i, σ j}`), `ρ` has non-commuting image matrices and
the nonzero vector `v i = (Pi.single i 1) ⊗ₜ 1` lies in `fontaineInvariants actB hK hQp ρ`
(confirming that the covariant `ρ(g⁻¹)` equation does not collapse on non-abelian representations). -/
theorem perm3_nonabelian_fontaineInvariants :
    let actB : Equiv.Perm (Fin 3) →* ((Fin 3 → ℚ_[5]) ≃+* (Fin 3 → ℚ_[5])) :=
      { toFun := fun σ =>
          { toFun := fun f x => f (σ⁻¹ x)
            invFun := fun f x => f (σ x)
            left_inv := fun f => by ext x; simp
            right_inv := fun f => by ext x; simp
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl }
        map_one' := by ext f x; rfl
        map_mul' := fun σ τ => by ext f x; simp [mul_inv_rev] }
    let ρ : Equiv.Perm (Fin 3) →* GL (Fin 3) ℚ_[5] :=
      { toFun := fun σ =>
          { val := Matrix.of fun i j => if i = σ j then (1 : ℚ_[5]) else 0
            inv := Matrix.of fun i j => if i = σ⁻¹ j then (1 : ℚ_[5]) else 0
            val_inv := by
              ext i j
              simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
                mul_zero]
              rw [Finset.sum_eq_single (σ⁻¹ i)]
              · simp
              · intro k _ hk
                have hne : i ≠ σ k := fun h => hk (by simp [h])
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            inv_val := by
              ext i j
              simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
                mul_zero]
              rw [Finset.sum_eq_single (σ i)]
              · simp
              · intro k _ hk
                have hne : i ≠ σ⁻¹ k := fun h => hk (by simp [h])
                rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
                simp
              · intro h; exact absurd (Finset.mem_univ _) h }
        map_one' := by
          apply Units.ext; ext i j
          change (if i = j then (1 : ℚ_[5]) else 0) = (1 : Matrix (Fin 3) (Fin 3) ℚ_[5]) i j
          simp [Matrix.one_apply]
        map_mul' := fun σ τ => by
          apply Units.ext; ext i j
          simp only [Units.val_mul, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single (τ j)]
          · simp only [Equiv.Perm.mul_apply, ↓reduceIte]
            rfl
          · intro k _ hk
            rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
          · intro h; exact absurd (Finset.mem_univ _) h }
    (∃ σ τ : Equiv.Perm (Fin 3), ρ σ * ρ τ ≠ ρ τ * ρ σ) ∧
    ∃ v : Fin 3 → TensorProduct ℚ_[5] (Fin 3 → ℚ_[5]) ℚ_[5],
      v ≠ 0 ∧
      v ∈ fontaineInvariants (K := ℚ_[5]) (E := ℚ_[5]) (B := Fin 3 → ℚ_[5]) (p := 5) (n := 3)
        actB (fun _ _ => rfl) (fun _ _ => rfl) ρ := by
  intro actB ρ
  constructor
  · refine ⟨Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2, fun h => ?_⟩
    have h02 := congr_arg (fun g : GL (Fin 3) ℚ_[5] => g.val 0 2) h
    have hlhs : (ρ (Equiv.swap (0 : Fin 3) 1) * ρ (Equiv.swap (1 : Fin 3) 2)).val 0 2 = 1 := by
      rw [← map_mul]
      change (if (0 : Fin 3) = (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 2
        then (1 : ℚ_[5]) else 0) = 1
      simp
    have hrhs : (ρ (Equiv.swap (1 : Fin 3) 2) * ρ (Equiv.swap (0 : Fin 3) 1)).val 0 2 = 0 := by
      rw [← map_mul]
      change (if (0 : Fin 3) = (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 2
        then (1 : ℚ_[5]) else 0) = 0
      have hne : (0 : Fin 3) ≠ (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 2 := by
        decide
      exact ite_eq_right_iff.mpr (fun h => absurd h hne)
    rw [hlhs, hrhs] at h02
    exact one_ne_zero h02
  · let v : Fin 3 → TensorProduct ℚ_[5] (Fin 3 → ℚ_[5]) ℚ_[5] :=
      fun i => Pi.single i (1 : ℚ_[5]) ⊗ₜ[ℚ_[5]] (1 : ℚ_[5])
    refine ⟨v, ?_, ?_⟩
    · intro hv0
      have h0 : v 0 = 0 := congr_fun hv0 0
      have hev := congr_arg (TensorProduct.rid ℚ_[5] (Fin 3 → ℚ_[5])) h0
      have hev0 := congr_fun hev 0
      simp [v] at hev0
    · intro σ i
      change (actB σ (Pi.single i (1 : ℚ_[5]))) ⊗ₜ[ℚ_[5]] (1 : ℚ_[5]) =
        ∑ j : Fin 3, (Pi.single j (1 : ℚ_[5])) ⊗ₜ[ℚ_[5]] (((ρ σ⁻¹).val i j) * 1)
      have hact : actB σ (Pi.single i (1 : ℚ_[5])) = Pi.single (σ i) (1 : ℚ_[5]) := by
        ext x
        change (Pi.single i (1 : ℚ_[5]) : Fin 3 → ℚ_[5]) (σ⁻¹ x) =
          (Pi.single (σ i) (1 : ℚ_[5]) : Fin 3 → ℚ_[5]) x
        by_cases hx : x = σ i
        · subst hx; simp
        · have hne : σ.symm x ≠ i := fun h => hx (by rw [← h, Equiv.apply_symm_apply])
          change (Pi.single i (1 : ℚ_[5]) : Fin 3 → ℚ_[5]) (σ.symm x) =
            (Pi.single (σ i) (1 : ℚ_[5]) : Fin 3 → ℚ_[5]) x
          rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hne]
      rw [hact, Finset.sum_eq_single (σ i)]
      · have h1 : (ρ σ⁻¹).val i (σ i) = 1 := by
          change (if i = σ⁻¹ (σ i) then (1 : ℚ_[5]) else 0) = 1
          simp
        rw [h1, one_mul]
      · intro j _ hj
        have h0 : (ρ σ⁻¹).val i j = 0 := by
          change (if i = σ⁻¹ j then (1 : ℚ_[5]) else 0) = 0
          have hne : i ≠ σ⁻¹ j := fun h => hj (by simp [h])
          exact ite_eq_right_iff.mpr (fun h => absurd h hne)
        rw [h0, zero_mul, TensorProduct.tmul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h

end P102_1D.Galois
