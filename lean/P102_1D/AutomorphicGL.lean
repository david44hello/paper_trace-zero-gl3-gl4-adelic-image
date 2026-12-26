-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Object 1: Regular Algebraic Polarized Cuspidal Automorphic Representations of GL_n(A_F)

Textbook-faithful definitions of:
- Totally real and CM number fields with canonical conjugation (`IsCMField`, `IsTotallyRealOrCM`);
- Adelic general linear group `AdelicGL F n` and idele group `IdeleGroup F` over an arbitrary
  number field `F` using Mathlib's `NumberField.InfiniteAdeleRing` and `NumberField.FiniteAdeleRing`;
- Continuous Hecke characters (`HeckeChar F`), unitarity, modulus exponent, and algebraicity;
- Automorphic forms (`IsAutomorphicForm`), cuspidality via constant-term Haar integrals over
  standard parabolic unipotent radicals (`IsCuspidalForm`), irreducible admissible subquotients
  (`IsAutomorphicRep`, `IsCuspidalAutomorphicRep`), unitarity, central characters, unramified
  spherical Hecke operators & Satake parameters (`UnramifiedAt`, `SatakeAt`), Harish-Chandra
  regularity & algebraicity (`IsRegularAlgebraic`), ordinary multipliers (`IsOrdinaryMultiplier`),
  polarization (`IsPolarized`, `[BLGGT, §2.1]`), and cyclic/finite base change (`IsBaseChange`, `[AC]`);
- Concrete compiled examples over `ℚ` (including the trivial `n = 1` regular algebraic cuspidal
  automorphic representation of `GL_1(A_ℚ)`).

Generalizes the `ℚ`-only `GL_n` automorphic interface of Apache-2.0 `SelbergDefinitions`
to arbitrary number fields `F`.
-/

noncomputable section

open Filter Finset IsDedekindDomain MeasureTheory NumberField
open scoped ContDiff Matrix

namespace P102_1D.Automorphic

/-! ### 1. Totally Real and CM Number Fields -/

/-- A CM number field: a totally imaginary quadratic extension of a totally real subfield `F⁺`
(the companion paper [GoI] §1.1; `[BLGGT, §2.1]`). -/
def IsCMField (F : Type*) [Field F] [NumberField F] : Prop :=
  NumberField.IsTotallyComplex F ∧
    ∃ Fplus : IntermediateField ℚ F,
      NumberField.IsTotallyReal Fplus ∧ Module.finrank Fplus F = 2

/-- A totally real or CM number field. -/
def IsTotallyRealOrCM (F : Type*) [Field F] [NumberField F] : Prop :=
  NumberField.IsTotallyReal F ∨ IsCMField F

/-- Complex conjugation on a totally real or CM field `F` relative to its maximal totally real
subfield `F⁺`: the identity when `F` is totally real, and the unique nontrivial involution of
`F / F⁺` when `F` is CM. -/
def IsFieldConjugation (F : Type*) [Field F] [NumberField F]
    (Fplus : IntermediateField ℚ F) (c : F ≃ₐ[Fplus] F) : Prop :=
  NumberField.IsTotallyReal Fplus ∧
    ((NumberField.IsTotallyReal F ∧ Fplus = ⊤ ∧ c = AlgEquiv.refl) ∨
     (NumberField.IsTotallyComplex F ∧ Module.finrank Fplus F = 2 ∧
       c ≠ AlgEquiv.refl ∧ c * c = AlgEquiv.refl))

/-! ### 2. Adelic GL_n(A_F), Idele Group, Idele Norm, and Hecke Characters -/

/-- Finite adele ring of a number field `F`. -/
abbrev FinAdeles (F : Type*) [Field F] [NumberField F] :=
  FiniteAdeleRing (𝓞 F) F

/-- Infinite adele ring of a number field `F`. -/
abbrev InfAdeles (F : Type*) [Field F] [NumberField F] :=
  InfiniteAdeleRing F

/-- Full adele ring `𝔸_F = F_∞ × 𝔸_F^f`. -/
abbrev FullAdeles (F : Type*) [Field F] [NumberField F] :=
  AdeleRing (𝓞 F) F

/-- Adelic general linear group `GL_n(𝔸_F) = GL_n(F_∞) × GL_n(𝔸_F^f)`. -/
abbrev AdelicGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :=
  GL (Fin n) (InfAdeles F) × GL (Fin n) (FinAdeles F)

/-- Idele group `𝔸_F^× = F_∞^× × (𝔸_F^f)^×`. -/
abbrev IdeleGroup (F : Type*) [Field F] [NumberField F] :=
  (InfAdeles F)ˣ × (FinAdeles F)ˣ

/-- Diagonal embedding `F^× → 𝔸_F^×` of principal ideles. -/
def principalIdele (F : Type*) [Field F] [NumberField F] : Fˣ →* IdeleGroup F where
  toFun x := (Units.map (algebraMap F (InfAdeles F)).toMonoidHom x,
              Units.map (algebraMap F (FinAdeles F)).toMonoidHom x)
  map_one' := by simp
  map_mul' x y := by simp

/-- Diagonal embedding `GL_n(F) → GL_n(𝔸_F)` of rational points. -/
def rationalPoint (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    GL (Fin n) F →* AdelicGL F n where
  toFun γ := (Matrix.GeneralLinearGroup.map (algebraMap F (InfAdeles F)) γ,
              Matrix.GeneralLinearGroup.map (algebraMap F (FinAdeles F)) γ)
  map_one' := by simp
  map_mul' a b := by simp

/-- Determinant homomorphism `det : GL_n(𝔸_F) → 𝔸_F^×`. -/
def detAdelic (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AdelicGL F n →* IdeleGroup F where
  toFun g := (Matrix.GeneralLinearGroup.det g.1, Matrix.GeneralLinearGroup.det g.2)
  map_one' := by simp
  map_mul' a b := by simp

/-- Center embedding `𝔸_F^× → GL_n(𝔸_F)` via scalar matrices. -/
def centralEmbed (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    IdeleGroup F →* AdelicGL F n where
  toFun z :=
    (⟨Matrix.scalar (Fin n) (z.1 : InfAdeles F), Matrix.scalar (Fin n) ((z.1⁻¹ : (InfAdeles F)ˣ) : InfAdeles F),
        by rw [← map_mul]; simp,
        by rw [← map_mul]; simp⟩,
     ⟨Matrix.scalar (Fin n) (z.2 : FinAdeles F), Matrix.scalar (Fin n) ((z.2⁻¹ : (FinAdeles F)ˣ) : FinAdeles F),
        by rw [← map_mul]; simp,
        by rw [← map_mul]; simp⟩)
  map_one' := by
    ext i j <;> simp [Matrix.scalar_apply, Matrix.one_apply]
  map_mul' a b := by
    apply Prod.ext
    · apply Units.ext
      change Matrix.scalar (Fin n) ((a.1 * b.1 : (InfAdeles F)ˣ) : InfAdeles F) =
        Matrix.scalar (Fin n) (a.1 : InfAdeles F) * Matrix.scalar (Fin n) (b.1 : InfAdeles F)
      rw [← map_mul]; rfl
    · apply Units.ext
      change Matrix.scalar (Fin n) ((a.2 * b.2 : (FinAdeles F)ˣ) : FinAdeles F) =
        Matrix.scalar (Fin n) (a.2 : FinAdeles F) * Matrix.scalar (Fin n) (b.2 : FinAdeles F)
      rw [← map_mul]; rfl

/-- Residue-field cardinality `q_v = N(v) = #(𝓞_F / v)` at a finite place `v`. -/
def placeNorm (F : Type*) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  Nat.card (𝓞 F ⧸ v.asIdeal)

open Classical in
/-- Normalized archimedean absolute value `|x|_v`: `|x|` at real places and `|z|^2 = z z̄`
at complex places (the companion paper [GoI] §2.1). -/
def infPlaceAbs (F : Type*) [Field F] [NumberField F]
    (v : InfinitePlace F) (x : v.Completion) : ℝ :=
  if v.IsReal then ‖x‖ else ‖x‖ ^ 2

/-- Normalized non-archimedean absolute value `|x|_v = q_v^{-v(x)}` on `F_v`. -/
def finPlaceAbs (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) : ℝ :=
  if h : Valued.v x = 0 then 0
  else (placeNorm F v : ℝ) ^ (Multiplicative.toAdd (WithZero.unzero h))

/-- Global idele norm `|x|_{𝔸_F} = ∏_{v | ∞} |x_v|_v · ∏_{v ∤ ∞} |x_v|_v`. -/
def ideleNorm (F : Type*) [Field F] [NumberField F] (x : IdeleGroup F) : ℝ :=
  (∏ v : InfinitePlace F, infPlaceAbs F v (x.1.val v)) *
    (∏' v : HeightOneSpectrum (𝓞 F), finPlaceAbs F v (x.2.val v))

/-- A continuous Hecke character (Größencharakter) `χ : 𝔸_F^× / F^× → ℂ^×`. -/
structure HeckeChar (F : Type*) [Field F] [NumberField F] where
  toMonoidHom : IdeleGroup F →* ℂˣ
  continuous_toFun : Continuous toMonoidHom
  trivial_on_principal : ∀ x : Fˣ, toMonoidHom (principalIdele F x) = 1

instance {F : Type*} [Field F] [NumberField F] :
    CoeFun (HeckeChar F) (fun _ => IdeleGroup F → ℂˣ) :=
  ⟨fun χ => χ.toMonoidHom⟩

/-- Trivial Hecke character `1 : 𝔸_F^× / F^× → ℂ^×`. -/
def trivialHeckeChar (F : Type*) [Field F] [NumberField F] : HeckeChar F where
  toMonoidHom := 1
  continuous_toFun := continuous_const
  trivial_on_principal _ := rfl

/-- Pointwise product of Hecke characters. -/
def HeckeChar.mul {F : Type*} [Field F] [NumberField F] (χ₁ χ₂ : HeckeChar F) : HeckeChar F where
  toMonoidHom := χ₁.toMonoidHom * χ₂.toMonoidHom
  continuous_toFun := χ₁.continuous_toFun.mul χ₂.continuous_toFun
  trivial_on_principal x := by
    change χ₁.toMonoidHom (principalIdele F x) * χ₂.toMonoidHom (principalIdele F x) = 1
    rw [χ₁.trivial_on_principal, χ₂.trivial_on_principal, one_mul]

/-- Inverse of a Hecke character. -/
def HeckeChar.inv {F : Type*} [Field F] [NumberField F] (χ : HeckeChar F) : HeckeChar F where
  toMonoidHom := χ.toMonoidHom⁻¹
  continuous_toFun := χ.continuous_toFun.inv
  trivial_on_principal x := by
    change (χ.toMonoidHom (principalIdele F x))⁻¹ = 1
    rw [χ.trivial_on_principal, inv_one]

/-- A Hecke character is unitary if it takes values on the unit circle `|χ(x)| = 1`. -/
def IsUnitaryHeckeChar {F : Type*} [Field F] [NumberField F] (χ : HeckeChar F) : Prop :=
  ∀ x : IdeleGroup F, ‖(χ x : ℂ)‖ = 1

/-- Real modulus exponent `e(χ) ∈ ℝ` in `χ = χ_0 |·|^{e(χ)}` with `χ_0` unitary (Paper §2.2). -/
def HasModulusExp {F : Type*} [Field F] [NumberField F] (χ : HeckeChar F) (e : ℝ) : Prop :=
  ∃ χ₀ : HeckeChar F, IsUnitaryHeckeChar χ₀ ∧
    ∀ x : IdeleGroup F, (χ x : ℂ) = (χ₀ x : ℂ) * (ideleNorm F x : ℂ) ^ (e : ℂ)

/-- Embed a single local archimedean unit `u ∈ F_v^×` into `𝔸_F^×` (with `1` at all other places). -/
def localInfIdele (F : Type*) [Field F] [NumberField F]
    (v : InfinitePlace F) (u : (v.Completion)ˣ) : IdeleGroup F :=
  letI := Classical.decEq (InfinitePlace F)
  (⟨fun w => if h : w = v then h ▸ (u : v.Completion) else 1,
    fun w => if h : w = v then h ▸ ((u⁻¹ : (v.Completion)ˣ) : v.Completion) else 1,
    by
      funext w
      change (if h : w = v then h ▸ (u : v.Completion) else 1) *
             (if h : w = v then h ▸ ((u⁻¹ : (v.Completion)ˣ) : v.Completion) else 1) = 1
      split_ifs with h <;> subst_vars <;> simp,
    by
      funext w
      change (if h : w = v then h ▸ ((u⁻¹ : (v.Completion)ˣ) : v.Completion) else 1) *
             (if h : w = v then h ▸ (u : v.Completion) else 1) = 1
      split_ifs with h <;> subst_vars <;> simp⟩,
   1)

/-- Embed a single local finite unit `u ∈ F_v^×` into `𝔸_F^×` (with `1` at all other places). -/
def localFinIdele (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (u : (v.adicCompletion F)ˣ) : IdeleGroup F :=
  letI := Classical.decEq (HeightOneSpectrum (𝓞 F))
  let hfin : ∀ᶠ w : HeightOneSpectrum (𝓞 F) in Filter.cofinite, w ≠ v :=
    Filter.eventually_cofinite.mpr (by simp)
  let fwd : FinAdeles F :=
    ⟨fun w => if h : w = v then h ▸ (u : v.adicCompletion F) else 1, by
      filter_upwards [hfin] with w hw
      simp only [hw, ↓reduceDIte]
      exact one_mem _⟩
  let bwd : FinAdeles F :=
    ⟨fun w => if h : w = v then h ▸ ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1, by
      filter_upwards [hfin] with w hw
      simp only [hw, ↓reduceDIte]
      exact one_mem _⟩
  (1, ⟨fwd, bwd,
    by
      apply RestrictedProduct.ext
      intro w
      change (if h : w = v then h ▸ (u : v.adicCompletion F) else 1) *
             (if h : w = v then h ▸ ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1) = 1
      split_ifs with h <;> subst_vars <;> simp,
    by
      apply RestrictedProduct.ext
      intro w
      change (if h : w = v then h ▸ ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) else 1) *
             (if h : w = v then h ▸ (u : v.adicCompletion F) else 1) = 1
      split_ifs with h <;> subst_vars <;> simp⟩)

/-- A Hecke character `χ` is algebraic (of type `A_0`) if at every real place `v`,
`χ_v(x) = sgn(x)^{ε_v} |x|^{m_v}` (`m_v ∈ ℤ`, `ε_v ∈ {0, 1}`), and at every complex place `v`,
`χ_v(z) = z^{p_v} z̄^{q_v}` with `p_v, q_v ∈ ℤ`. -/
def IsAlgebraicHeckeChar {F : Type*} [Field F] [NumberField F] (χ : HeckeChar F) : Prop :=
  ∀ v : InfinitePlace F,
    (∀ hv : v.IsReal, ∃ (ε : Fin 2) (m : ℤ), ∀ u : (v.Completion)ˣ,
      let x : ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hv u.val
      (χ (localInfIdele F v u) : ℂ) =
        (if x < 0 then (-1 : ℂ) ^ (ε : ℕ) else 1) * ((|x| : ℝ) : ℂ) ^ m) ∧
    (∀ hv : v.IsComplex, ∃ (p q : ℤ), ∀ u : (v.Completion)ˣ,
      let z : ℂ := InfinitePlace.Completion.ringEquivComplexOfIsComplex hv u.val
      (χ (localInfIdele F v u) : ℂ) = z ^ p * (starRingEnd ℂ z) ^ q)

/-- A Hecke character `χ` is unramified at a finite place `v` if `χ_v` is trivial on `𝓞_{F_v}^×`. -/
def IsHeckeCharUnramifiedAt {F : Type*} [Field F] [NumberField F]
    (χ : HeckeChar F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ u : (v.adicCompletion F)ˣ,
    (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F →
    (u⁻¹ : v.adicCompletion F) ∈ v.adicCompletionIntegers F →
    χ (localFinIdele F v u) = 1

/-- A local uniformizer `ϖ ∈ F_v^×` at a finite place `v`: valuation `Valued.v ϖ = exp(-1)`. -/
def IsLocalUniformizer {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) : Prop :=
  Valued.v (ϖ : v.adicCompletion F) = Multiplicative.ofAdd (-1 : ℤ)

/-- `χ_v(ϖ_v)` equals `c` for some (hence every, when unramified) uniformizer `ϖ_v` at `v`. -/
def HeckeCharAtPlace {F : Type*} [Field F] [NumberField F]
    (χ : HeckeChar F) (v : HeightOneSpectrum (𝓞 F)) (c : ℂ) : Prop :=
  IsHeckeCharUnramifiedAt χ v ∧
    ∀ ϖ : (v.adicCompletion F)ˣ, IsLocalUniformizer v ϖ → (χ (localFinIdele F v ϖ) : ℂ) = c

/-! ### 3. Automorphic Forms, Cuspidality, and Automorphic Representations of GL_n(A_F) -/

/-- Right translation by `h ∈ GL_n(𝔸_F^f)`. -/
def rightFin {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (h : GL (Fin n) (FinAdeles F)) (φ : AdelicGL F n → ℂ) : AdelicGL F n → ℂ :=
  fun g => φ (g.1, g.2 * h)

/-- Right translation by `k ∈ GL_n(F_∞)`. -/
def rightInf {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (k : GL (Fin n) (InfAdeles F)) (φ : AdelicGL F n → ℂ) : AdelicGL F n → ℂ :=
  fun g => φ (g.1 * k, g.2)

/-- Extract the matrix at an archimedean place `v` from `g ∈ GL_n(F_∞)`. -/
def infComponent {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : InfinitePlace F) (g : GL (Fin n) (InfAdeles F)) : Matrix (Fin n) (Fin n) v.Completion :=
  (g : Matrix (Fin n) (Fin n) (InfAdeles F)).map (fun x => x v)

/-- Maximal compact subgroup `K_∞ = ∏_{v real} O(n) × ∏_{v complex} U(n) ≤ GL_n(F_∞)`. -/
def IsMaximalCompactInf {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (k : GL (Fin n) (InfAdeles F)) : Prop :=
  ∀ v : InfinitePlace F,
    (∀ hv : v.IsReal,
      let M := (infComponent v k).map (InfinitePlace.Completion.ringEquivRealOfIsReal hv)
      M.transpose * M = 1) ∧
    (∀ hv : v.IsComplex,
      let M := (infComponent v k).map (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)
      M.conjTranspose * M = 1)

/-- Real coordinate isomorphism `ℝ ≃+* v.Completion` at a real infinite place `v`. -/
def realToCompletion {F : Type*} [Field F] [NumberField F]
    {v : InfinitePlace F} (hv : v.IsReal) : ℝ ≃+* v.Completion :=
  (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm

/-- Complex coordinate isomorphism `ℂ ≃+* v.Completion` at a complex infinite place `v`. -/
def complexToCompletion {F : Type*} [Field F] [NumberField F]
    {v : InfinitePlace F} (hv : v.IsComplex) : ℂ ≃+* v.Completion :=
  (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm

/-- Matrix exponential at a single archimedean place `v`, extended by `1` at all other infinite
places, producing an element of `GL_n(F_∞)` via the real/complex coordinate isomorphism on `F_v`. -/
def expInfAt {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : InfinitePlace F) (X : Matrix (Fin n) (Fin n) v.Completion) : GL (Fin n) (InfAdeles F) :=
  letI := Classical.decEq (InfinitePlace F)
  letI := Classical.dec (v.IsReal)
  let u : GL (Fin n) v.Completion :=
    if hv : v.IsReal then
      let XR := X.map (InfinitePlace.Completion.ringEquivRealOfIsReal hv)
      Matrix.GeneralLinearGroup.map (realToCompletion hv).toRingHom (Matrix.isUnit_exp XR).unit
    else
      let hv' : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
      let XC := X.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv')
      Matrix.GeneralLinearGroup.map (complexToCompletion hv').toRingHom (Matrix.isUnit_exp XC).unit
  let fwd : Matrix (Fin n) (Fin n) (InfAdeles F) :=
    Matrix.of fun i j w => if h : w = v then h ▸ u.val i j else (1 : Matrix (Fin n) (Fin n) w.Completion) i j
  let bwd : Matrix (Fin n) (Fin n) (InfAdeles F) :=
    Matrix.of fun i j w => if h : w = v then h ▸ u.inv i j else (1 : Matrix (Fin n) (Fin n) w.Completion) i j
  ⟨fwd, bwd,
   by
     ext i j
     funext w
     have hmul : (fwd * bwd) i j w = ∑ k : Fin n, fwd i k w * bwd k j w := by
       rw [Matrix.mul_apply]
       change (Finset.sum Finset.univ (fun k : Fin n => fwd i k * bwd k j)) w = _
       rw [Finset.sum_apply]
       rfl
     rw [hmul]
     by_cases h : w = v
     · subst h
       have hij : (u.val * u.inv) i j = (1 : Matrix (Fin n) (Fin n) w.Completion) i j := by
         rw [u.val_inv]
       have h1 : (1 : Matrix (Fin n) (Fin n) (InfAdeles F)) i j w =
           (1 : Matrix (Fin n) (Fin n) w.Completion) i j := by
         by_cases hij' : i = j <;> simp only [Matrix.one_apply, hij', ↓reduceIte] <;> rfl
       rw [h1, ← hij, Matrix.mul_apply]
       refine Finset.sum_congr rfl fun k _ => ?_
       simp [fwd, bwd]
     · have h1 : (1 : Matrix (Fin n) (Fin n) (InfAdeles F)) i j w =
           (1 : Matrix (Fin n) (Fin n) w.Completion) i j := by
         by_cases hij' : i = j <;> simp only [Matrix.one_apply, hij', ↓reduceIte] <;> rfl
       have hmul1 : ((1 : Matrix (Fin n) (Fin n) w.Completion) *
           (1 : Matrix (Fin n) (Fin n) w.Completion)) i j =
           (1 : Matrix (Fin n) (Fin n) w.Completion) i j := by rw [mul_one]
       rw [h1, ← hmul1, Matrix.mul_apply]
       refine Finset.sum_congr rfl fun k _ => ?_
       simp [fwd, bwd, h],
   by
     ext i j
     funext w
     have hmul : (bwd * fwd) i j w = ∑ k : Fin n, bwd i k w * fwd k j w := by
       rw [Matrix.mul_apply]
       change (Finset.sum Finset.univ (fun k : Fin n => bwd i k * fwd k j)) w = _
       rw [Finset.sum_apply]
       rfl
     rw [hmul]
     by_cases h : w = v
     · subst h
       have hij : (u.inv * u.val) i j = (1 : Matrix (Fin n) (Fin n) w.Completion) i j := by
         rw [u.inv_val]
       have h1 : (1 : Matrix (Fin n) (Fin n) (InfAdeles F)) i j w =
           (1 : Matrix (Fin n) (Fin n) w.Completion) i j := by
         by_cases hij' : i = j <;> simp only [Matrix.one_apply, hij', ↓reduceIte] <;> rfl
       rw [h1, ← hij, Matrix.mul_apply]
       refine Finset.sum_congr rfl fun k _ => ?_
       simp [fwd, bwd]
     · have h1 : (1 : Matrix (Fin n) (Fin n) (InfAdeles F)) i j w =
           (1 : Matrix (Fin n) (Fin n) w.Completion) i j := by
         by_cases hij' : i = j <;> simp only [Matrix.one_apply, hij', ↓reduceIte] <;> rfl
       have hmul1 : ((1 : Matrix (Fin n) (Fin n) w.Completion) *
           (1 : Matrix (Fin n) (Fin n) w.Completion)) i j =
           (1 : Matrix (Fin n) (Fin n) w.Completion) i j := by rw [mul_one]
       rw [h1, ← hmul1, Matrix.mul_apply]
       refine Finset.sum_congr rfl fun k _ => ?_
       simp [fwd, bwd, h]⟩

/-- Embed a real scalar `t ∈ ℝ` into `v.Completion` at any archimedean place `v`. -/
def realScalarInCompletion {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) (t : ℝ) : v.Completion :=
  letI := Classical.dec (v.IsReal)
  if hv : v.IsReal then realToCompletion hv t
  else complexToCompletion (InfinitePlace.not_isReal_iff_isComplex.mp hv) (t : ℂ)

/-- Right Lie derivative `R(X) φ` at an archimedean place `v` along `X ∈ M_n(F_v)`. -/
def lieDerivInf {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : InfinitePlace F) (X : Matrix (Fin n) (Fin n) v.Completion)
    (φ : AdelicGL F n → ℂ) : AdelicGL F n → ℂ :=
  fun g => deriv (fun t : ℝ => φ (g.1 * expInfAt v ((realScalarInCompletion v t) • X), g.2)) 0

/-- The `k`-th Capelli/Casimir element in `Z(U(gl_n(F_v)))` for a **real** archimedean place `v`
(used exclusively under `v.IsReal` in `IsAutomorphicForm.zFinite` and `IsRegularAlgebraic`;
complex places use the separated holomorphic/antiholomorphic operators `holCasimirInf` and
`antiHolCasimirInf` below). -/
def casimirInf {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : InfinitePlace F) (k : ℕ) (φ : AdelicGL F n → ℂ) : AdelicGL F n → ℂ :=
  ∑ idx : Fin k → Fin n,
    (List.ofFn fun r : Fin k =>
        lieDerivInf v (Matrix.single (idx r) (idx (finRotate k r)) (1 : v.Completion))).foldr
      (fun D acc => D ∘ acc) id φ

/-- Holomorphic Lie derivative `∂_z(X) = (1/2)(R(X) - i R(i X))` at a complex infinite place `v`. -/
def holLieDerivInf {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : InfinitePlace F) (hv : v.IsComplex) (X : Matrix (Fin n) (Fin n) v.Completion)
    (φ : AdelicGL F n → ℂ) : AdelicGL F n → ℂ :=
  let iC : v.Completion := complexToCompletion hv Complex.I
  fun g => (1 / 2 : ℂ) * (lieDerivInf v X φ g - Complex.I * lieDerivInf v (iC • X) φ g)

/-- Anti-holomorphic Lie derivative `∂_{z̄}(X) = (1/2)(R(X) + i R(i X))` at a complex place `v`. -/
def antiHolLieDerivInf {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : InfinitePlace F) (hv : v.IsComplex) (X : Matrix (Fin n) (Fin n) v.Completion)
    (φ : AdelicGL F n → ℂ) : AdelicGL F n → ℂ :=
  let iC : v.Completion := complexToCompletion hv Complex.I
  fun g => (1 / 2 : ℂ) * (lieDerivInf v X φ g + Complex.I * lieDerivInf v (iC • X) φ g)

/-- Holomorphic `k`-th Capelli/Casimir operator at a complex infinite place `v`. -/
def holCasimirInf {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : InfinitePlace F) (hv : v.IsComplex) (k : ℕ) (φ : AdelicGL F n → ℂ) : AdelicGL F n → ℂ :=
  ∑ idx : Fin k → Fin n,
    (List.ofFn fun r : Fin k =>
        holLieDerivInf v hv (Matrix.single (idx r) (idx (finRotate k r)) (1 : v.Completion))).foldr
      (fun D acc => D ∘ acc) id φ

/-- Anti-holomorphic `k`-th Capelli/Casimir operator at a complex infinite place `v`. -/
def antiHolCasimirInf {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : InfinitePlace F) (hv : v.IsComplex) (k : ℕ) (φ : AdelicGL F n → ℂ) : AdelicGL F n → ℂ :=
  ∑ idx : Fin k → Fin n,
    (List.ofFn fun r : Fin k =>
        antiHolLieDerivInf v hv (Matrix.single (idx r) (idx (finRotate k r)) (1 : v.Completion))).foldr
      (fun D acc => D ∘ acc) id φ

/-- Archimedean height function `‖g_∞‖` for moderate growth. -/
def infHeight {F : Type*} [Field F] [NumberField F] {n : ℕ} (g : GL (Fin n) (InfAdeles F)) : ℝ :=
  1 + ∑ v : InfinitePlace F, ∑ i : Fin n, ∑ j : Fin n,
    (‖infComponent v g i j‖ + ‖infComponent v g⁻¹ i j‖)

/-- Real/complex archimedean coordinate space for `M_n(F_∞)` (reading `M.1 v` at real places
and `M.2 v` at complex places). -/
abbrev ArchCoordSpace (F : Type*) [Field F] [NumberField F] (n : ℕ) :=
  ((InfinitePlace F → Fin n → Fin n → ℝ) × (InfinitePlace F → Fin n → Fin n → ℂ))

/-- Reassemble archimedean real/complex coordinates into a matrix over `InfAdeles F`. -/
def infMatOfCoords {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (M : ArchCoordSpace F n) : Matrix (Fin n) (Fin n) (InfAdeles F) :=
  letI := Classical.decPred (fun v : InfinitePlace F => v.IsReal)
  Matrix.of fun i j v =>
    if hv : v.IsReal then realToCompletion hv (M.1 v i j)
    else complexToCompletion (InfinitePlace.not_isReal_iff_isComplex.mp hv) (M.2 v i j)

open Classical in
/-- Smooth automorphic form on `GL_n(𝔸_F)` (Borel–Jacquet / Cogdell / Paper §2.1):
left `GL_n(F)`-invariant, `C^∞` at `∞`, locally constant at finite places, `K_∞`-finite,
`Z(g_∞)`-finite, and of moderate growth. -/
structure IsAutomorphicForm (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (φ : AdelicGL F n → ℂ) : Prop where
  rational : ∀ (γ : GL (Fin n) F) (g : AdelicGL F n), φ (rationalPoint F n γ * g) = φ g
  smooth : ∀ h : GL (Fin n) (FinAdeles F),
    ContDiffOn ℝ ∞
      (fun M : ArchCoordSpace F n =>
        if hM : IsUnit (infMatOfCoords M) then φ (hM.unit, h) else 0)
      {M | IsUnit (infMatOfCoords M)}
  locallyConstant : ∃ U : Subgroup (GL (Fin n) (FinAdeles F)),
    IsOpen (U : Set (GL (Fin n) (FinAdeles F))) ∧ ∀ h ∈ U, rightFin h φ = φ
  kFinite : FiniteDimensional ℂ
    (Submodule.span ℂ {ψ | ∃ k : GL (Fin n) (InfAdeles F), IsMaximalCompactInf k ∧ ψ = rightInf k φ})
  zFinite : ∃ W : Submodule ℂ (AdelicGL F n → ℂ), FiniteDimensional ℂ W ∧ φ ∈ W ∧
    (∀ (v : InfinitePlace F) (_hv : v.IsReal) (k : ℕ), 1 ≤ k → k ≤ n → ∀ ψ ∈ W, casimirInf v k ψ ∈ W) ∧
    (∀ (v : InfinitePlace F) (hv : v.IsComplex) (k : ℕ), 1 ≤ k → k ≤ n → ∀ ψ ∈ W,
      holCasimirInf v hv k ψ ∈ W ∧ antiHolCasimirInf v hv k ψ ∈ W)
  moderate : ∀ h : GL (Fin n) (FinAdeles F), ∃ (C : ℝ) (N : ℕ), ∀ g : GL (Fin n) (InfAdeles F),
    ‖φ (g, h)‖ ≤ C * infHeight g ^ N

/-- Helper for `blockUnipGL`: block upper-unitriangular matrix `I + E_{12}(M)`. -/
def blockUnipMat {R : Type*} [CommRing R] (n r : ℕ) (M : Matrix (Fin r) (Fin (n - r)) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if hi : i.val < r then
      if hj : r ≤ j.val then M ⟨i.val, hi⟩ ⟨j.val - r, by omega⟩
      else if i = j then 1 else 0
    else if i = j then 1 else 0

theorem blockUnipMat_mul {R : Type*} [CommRing R] (n r : ℕ)
    (M N : Matrix (Fin r) (Fin (n - r)) R) :
    blockUnipMat n r M * blockUnipMat n r N = blockUnipMat n r (M + N) := by
  ext i j
  simp only [blockUnipMat, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply]
  by_cases hi : i.val < r
  · by_cases hj : r ≤ j.val
    · have hij : i ≠ j := fun h => by subst h; omega
      simp only [hi, hj, ↓reduceDIte]
      have hterm : ∀ k : Fin n,
          (if hk : r ≤ k.val then M ⟨i.val, hi⟩ ⟨k.val - r, by omega⟩ else if i = k then 1 else 0) *
          (if hk' : k.val < r then N ⟨k.val, hk'⟩ ⟨j.val - r, by omega⟩ else if k = j then 1 else 0) =
          (if k = i then N ⟨i.val, hi⟩ ⟨j.val - r, by omega⟩ else 0) +
          (if k = j then M ⟨i.val, hi⟩ ⟨j.val - r, by omega⟩ else 0) := by
        intro k
        by_cases hki : k = i
        · subst k
          have hnr : ¬ r ≤ i.val := by omega
          simp [hnr, hi, hij]
        · by_cases hkj : k = j
          · subst k
            have hnr : ¬ j.val < r := by omega
            simp [hki, hj, hnr]
          · by_cases hkr : r ≤ k.val
            · have hkn : ¬ k.val < r := by omega
              simp [hki, hkj, hkr, hkn]
            · have hkl : k.val < r := by omega
              have hik : i ≠ k := fun h => hki h.symm
              simp [hki, hkj, hkr, hkl, hik]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp [add_comm]
    · simp only [hi, hj, ↓reduceDIte]
      trans ∑ k : Fin n, if k = i then (if i = j then (1 : R) else 0) else 0
      · refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hki : k = i
        · subst k
          have hnr : ¬ r ≤ i.val := by omega
          simp [hnr, hi]
        · by_cases hkr : r ≤ k.val
          · have hkn : ¬ k.val < r := by omega
            have hkj : k ≠ j := fun h => by subst k; omega
            simp [hki, hkr, hkn, hkj]
          · have hik : i ≠ k := fun h => hki h.symm
            simp [hki, hkr, hik]
      · simp
  · simp only [hi, ↓reduceDIte]
    trans ∑ k : Fin n, if k = i then (if i = j then (1 : R) else 0) else 0
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k = i
      · subst k
        simp [hi]
      · have hik : i ≠ k := fun h => hki h.symm
        simp [hki, hik]
    · simp

theorem blockUnipMat_zero {R : Type*} [CommRing R] (n r : ℕ) :
    blockUnipMat n r (0 : Matrix (Fin r) (Fin (n - r)) R) = 1 := by
  ext i j
  simp only [blockUnipMat, Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply]
  by_cases hi : i.val < r
  · by_cases hj : r ≤ j.val
    · have hij : i ≠ j := fun h => by subst h; omega
      simp [hi, hj, hij]
    · simp [hi, hj]
  · simp [hi]

/-- Block upper-unitriangular unipotent element `u(X) ∈ GL_n(R)` for `X ∈ M_{r × (n-r)}(R)`. -/
def blockUnipGL {R : Type*} [CommRing R] (n r : ℕ)
    (M : Matrix (Fin r) (Fin (n - r)) R) : GL (Fin n) R :=
  ⟨blockUnipMat n r M, blockUnipMat n r (-M),
    by rw [blockUnipMat_mul, add_neg_cancel, blockUnipMat_zero],
    by rw [blockUnipMat_mul, neg_add_cancel, blockUnipMat_zero]⟩

/-- Block upper-unitriangular unipotent element `u(X) ∈ GL_n(𝔸_F)` for `X ∈ M_{r × (n-r)}(𝔸_F)`. -/
def parabolicUnip (F : Type*) [Field F] [NumberField F] (n r : ℕ)
    (X : Matrix (Fin r) (Fin (n - r)) (FullAdeles F)) : AdelicGL F n :=
  (blockUnipGL n r (X.map Prod.fst), blockUnipGL n r (X.map Prod.snd))

/-- The rational lattice `M_{r × (n-r)}(F)` inside `M_{r × (n-r)}(𝔸_F)`. -/
def parabolicRationalLattice (F : Type*) [Field F] [NumberField F] (n r : ℕ) :
    AddSubgroup (Matrix (Fin r) (Fin (n - r)) (FullAdeles F)) :=
  AddMonoidHom.range
    { toFun := fun M : Matrix (Fin r) (Fin (n - r)) F => M.map (algebraMap F (FullAdeles F))
      map_zero' := by ext i j; simp
      map_add' := fun A B => by ext i j; simp }

/-- Cuspidality of an automorphic form `φ` on `GL_n(𝔸_F)`: for every proper standard parabolic
`P_{r, n-r}` (`1 ≤ r < n`) and every `g ∈ GL_n(𝔸_F)`, the constant-term integral of
`u ↦ φ(u g)` over the compact abelian group `N_{r,n-r}(F) \ N_{r,n-r}(𝔸_F)` vanishes for every
Borel additive Haar measure `μ` (for `n = 1`, the condition is vacuously satisfied). -/
def IsCuspidalForm (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (φ : AdelicGL F n → ℂ) : Prop :=
  IsAutomorphicForm F n φ ∧
    ∀ (r : ℕ), 1 ≤ r → r < n → ∀ (g : AdelicGL F n)
      (f : (Matrix (Fin r) (Fin (n - r)) (FullAdeles F) ⧸ parabolicRationalLattice F n r) → ℂ),
      (∀ X, f (QuotientAddGroup.mk X) = φ (parabolicUnip F n r X * g)) →
      letI : MeasurableSpace
        (Matrix (Fin r) (Fin (n - r)) (FullAdeles F) ⧸ parabolicRationalLattice F n r) := borel _
      ∀ (μ : Measure (Matrix (Fin r) (Fin (n - r)) (FullAdeles F) ⧸ parabolicRationalLattice F n r)),
        [μ.IsAddHaarMeasure] →
        Integrable f μ ∧ ∫ q, f q ∂μ = 0

/-- Stability of a subspace `V ⊆ (GL_n(𝔸_F) → ℂ)` under the `(g_∞, K_∞) × GL_n(𝔸_F^f)`-action. -/
def IsStable (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V : Submodule ℂ (AdelicGL F n → ℂ)) : Prop :=
  (∀ φ ∈ V, ∀ h, rightFin h φ ∈ V) ∧
  (∀ φ ∈ V, ∀ k, IsMaximalCompactInf k → rightInf k φ ∈ V) ∧
  (∀ φ ∈ V, ∀ (v : InfinitePlace F) (X : Matrix (Fin n) (Fin n) v.Completion),
    lieDerivInf v X φ ∈ V)

/-- Irreducible automorphic representation of `GL_n(𝔸_F)` realized as a subquotient `V / W`
of automorphic forms. -/
def IsAutomorphicRep (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V W : Submodule ℂ (AdelicGL F n → ℂ)) : Prop :=
  (∀ φ ∈ V, IsAutomorphicForm F n φ) ∧ IsStable F n V ∧ IsStable F n W ∧ W < V ∧
    ∀ U : Submodule ℂ (AdelicGL F n → ℂ), IsStable F n U → W ≤ U → U ≤ V → U = W ∨ U = V

/-- `(g_∞, K_∞) × GL_n(𝔸_F^f)`-module isomorphism between stable subquotients `V₁ / W₁ ≃ V₂ / W₂`. -/
def IsAutomorphicIso (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V₁ W₁ V₂ W₂ : Submodule ℂ (AdelicGL F n → ℂ)) : Prop :=
  IsStable F n V₁ ∧ IsStable F n W₁ ∧ W₁ ≤ V₁ ∧
  IsStable F n V₂ ∧ IsStable F n W₂ ∧ W₂ ≤ V₂ ∧
  ∃ f : (V₁ ⧸ W₁.comap V₁.subtype) ≃ₗ[ℂ] (V₂ ⧸ W₂.comap V₂.subtype),
    (∀ (h : GL (Fin n) (FinAdeles F)) (φ : V₁) (hφ : rightFin h φ.1 ∈ V₁)
       (ψ : V₂) (hψ : rightFin h ψ.1 ∈ V₂),
      f (Submodule.Quotient.mk φ) = Submodule.Quotient.mk ψ →
      f (Submodule.Quotient.mk ⟨rightFin h φ.1, hφ⟩) =
        Submodule.Quotient.mk ⟨rightFin h ψ.1, hψ⟩) ∧
    (∀ (k : GL (Fin n) (InfAdeles F)) (_ : IsMaximalCompactInf k)
       (φ : V₁) (hφ : rightInf k φ.1 ∈ V₁) (ψ : V₂) (hψ : rightInf k ψ.1 ∈ V₂),
      f (Submodule.Quotient.mk φ) = Submodule.Quotient.mk ψ →
      f (Submodule.Quotient.mk ⟨rightInf k φ.1, hφ⟩) =
        Submodule.Quotient.mk ⟨rightInf k ψ.1, hψ⟩) ∧
    (∀ (v : InfinitePlace F) (X : Matrix (Fin n) (Fin n) v.Completion)
       (φ : V₁) (hφ : lieDerivInf v X φ.1 ∈ V₁) (ψ : V₂) (hψ : lieDerivInf v X ψ.1 ∈ V₂),
      f (Submodule.Quotient.mk φ) = Submodule.Quotient.mk ψ →
      f (Submodule.Quotient.mk ⟨lieDerivInf v X φ.1, hφ⟩) =
        Submodule.Quotient.mk ⟨lieDerivInf v X ψ.1, hψ⟩)

/-- Irreducible cuspidal automorphic representation of `GL_n(𝔸_F)` (Borel–Jacquet; presentation-
invariant): an irreducible automorphic subquotient `V / W` isomorphic as a
`(g_∞, K_∞) × GL_n(𝔸_F^f)`-module to an irreducible subrepresentation `V₀ / ⊥` of cuspidal
automorphic forms. -/
def IsCuspidalAutomorphicRep (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V W : Submodule ℂ (AdelicGL F n → ℂ)) : Prop :=
  IsAutomorphicRep F n V W ∧
    ∃ V₀ : Submodule ℂ (AdelicGL F n → ℂ),
      IsAutomorphicRep F n V₀ ⊥ ∧ (∀ φ ∈ V₀, IsCuspidalForm F n φ) ∧
      IsAutomorphicIso F n V W V₀ ⊥

/-- Central character `ω_c` of an automorphic representation `V / W`. -/
def HasCentralCharacter (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V W : Submodule ℂ (AdelicGL F n → ℂ)) (ω_c : HeckeChar F) : Prop :=
  ∀ (z : IdeleGroup F) (φ : AdelicGL F n → ℂ), φ ∈ V →
    (fun g => φ (centralEmbed F n z * g) - (ω_c z : ℂ) * φ g) ∈ W

/-- Unitarity of an automorphic representation `V / W`: `(V, W)` is a genuine automorphic
representation together with a positive-definite `(g_∞, K_∞) × GL_n(𝔸_F^f)`-invariant Hermitian
sesquilinear form on `V / W` (`ℂ`-linear in arg 1, conjugate-symmetric hence conjugate-linear in arg 2). -/
def IsUnitaryAutomorphicRep (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V W : Submodule ℂ (AdelicGL F n → ℂ)) : Prop :=
  IsAutomorphicRep F n V W ∧
  ∃ H : V → V → ℂ,
    (∀ φ₁ φ₂ ψ, H (φ₁ + φ₂) ψ = H φ₁ ψ + H φ₂ ψ) ∧
    (∀ (c : ℂ) φ ψ, H (c • φ) ψ = c * H φ ψ) ∧
    (∀ φ ψ, φ.1 ∈ W → H φ ψ = 0) ∧
    (∀ φ, φ.1 ∉ W → 0 < (H φ φ).re ∧ (H φ φ).im = 0) ∧
    (∀ φ ψ, H ψ φ = starRingEnd ℂ (H φ ψ)) ∧
    (∀ (h : GL (Fin n) (FinAdeles F)) (φ ψ : V) (hφ : rightFin h φ.1 ∈ V) (hψ : rightFin h ψ.1 ∈ V),
      H ⟨rightFin h φ.1, hφ⟩ ⟨rightFin h ψ.1, hψ⟩ = H φ ψ) ∧
    (∀ (k : GL (Fin n) (InfAdeles F)) (_ : IsMaximalCompactInf k)
       (φ ψ : V) (hφ : rightInf k φ.1 ∈ V) (hψ : rightInf k ψ.1 ∈ V),
      H ⟨rightInf k φ.1, hφ⟩ ⟨rightInf k ψ.1, hψ⟩ = H φ ψ) ∧
    (∀ (v : InfinitePlace F) (X : Matrix (Fin n) (Fin n) v.Completion)
       (φ ψ : V) (hφ : lieDerivInf v X φ.1 ∈ V) (hψ : lieDerivInf v X ψ.1 ∈ V),
      H ⟨lieDerivInf v X φ.1, hφ⟩ ψ + H φ ⟨lieDerivInf v X ψ.1, hψ⟩ = 0)

/-! ### 4. Local Unramified Spherical Hecke Operators and Satake Parameters -/

/-- Local component at a finite place `v` of `h ∈ GL_n(𝔸_F^f)`. -/
def finComponent {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (h : GL (Fin n) (FinAdeles F)) :
    Matrix (Fin n) (Fin n) (v.adicCompletion F) :=
  (h : Matrix (Fin n) (Fin n) (FinAdeles F)).map fun x => x v

/-- Local maximal compact subgroup `K_v = GL_n(𝓞_{F_v}) ≤ GL_n(𝔸_F^f)` supported at `v`. -/
def localMaximalCompact {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) : Set (GL (Fin n) (FinAdeles F)) :=
  {h | (∀ w, w ≠ v → finComponent w h = 1) ∧
       (∀ i j, finComponent v h i j ∈ v.adicCompletionIntegers F) ∧
       (∀ i j, finComponent v h⁻¹ i j ∈ v.adicCompletionIntegers F)}

/-- Diagonal Hecke element `diag(ϖ_v, ..., ϖ_v, 1, ..., 1)` (`k` copies of `ϖ_v`) at place `v`. -/
def heckeDiagPoint {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) (k : ℕ) :
    Set (GL (Fin n) (FinAdeles F)) :=
  {h | (∀ w, w ≠ v → finComponent w h = 1) ∧
       finComponent v h = Matrix.diagonal fun i : Fin n =>
         if (i : ℕ) < k then (ϖ : v.adicCompletion F) else 1}

/-- Spherical Hecke double coset `K_v diag(ϖ_v^{(k)}, 1^{(n-k)}) K_v`. -/
def heckeDoubleCoset {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) (k : ℕ) :
    Set (GL (Fin n) (FinAdeles F)) :=
  {h | ∃ κ₁ ∈ localMaximalCompact v, ∃ κ₂ ∈ localMaximalCompact v,
       ∃ t ∈ heckeDiagPoint v ϖ k, h = κ₁ * t * κ₂}

/-- Complete set of left `K_v`-coset representatives for the `k`-th Hecke double coset at `v`. -/
def IsHeckeCosetReps {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) (k : ℕ)
    (R : Finset (GL (Fin n) (FinAdeles F))) : Prop :=
  (∀ r ∈ R, r ∈ heckeDoubleCoset v ϖ k) ∧
    ∀ h ∈ heckeDoubleCoset v ϖ k, ∃! r, r ∈ R ∧ r⁻¹ * h ∈ localMaximalCompact v

/-- `φ` is right `S`-invariant modulo `W`. -/
def InvariantModulo {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (W : Submodule ℂ (AdelicGL F n → ℂ)) (S : Set (GL (Fin n) (FinAdeles F)))
    (φ : AdelicGL F n → ℂ) : Prop :=
  ∀ h ∈ S, rightFin h φ - φ ∈ W

/-- `V / W` is unramified (spherical) at a finite place `v`. -/
def UnramifiedAt (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V W : Submodule ℂ (AdelicGL F n → ℂ)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ φ ∈ V, φ ∉ W ∧ InvariantModulo W (localMaximalCompact v) φ

/-- `α : Fin n → ℂ` are the Satake parameters of `V / W` at an unramified place `v`:
for every `1 ≤ k ≤ n`, the `k`-th spherical Hecke operator `T_{v, k}` acts on every spherical
vector in `V / W` by the eigenvalue `q_v^{k(n-k)/2} e_k(α_1, ..., α_n)`. -/
def SatakeAt (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V W : Submodule ℂ (AdelicGL F n → ℂ)) (v : HeightOneSpectrum (𝓞 F))
    (α : Fin n → ℂ) : Prop :=
  UnramifiedAt F n V W v ∧
    ∀ (ϖ : (v.adicCompletion F)ˣ), IsLocalUniformizer v ϖ →
      ∀ (k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (R : Finset (GL (Fin n) (FinAdeles F))), IsHeckeCosetReps v ϖ k R →
          ∀ φ ∈ V, InvariantModulo W (localMaximalCompact v) φ →
            (∑ r ∈ R, rightFin r φ) -
              (((placeNorm F v : ℂ) ^ ((k * (n - k) : ℂ) / 2)) *
                (MvPolynomial.eval α (MvPolynomial.esymm (Fin n) ℂ k))) • φ ∈ W

/-! ### 5. Regularity, Algebraicity, Contragredient, Twists, Polarization, and Base Change -/

/-- Exact Perelomov–Popov / Harish-Chandra Casimir eigenvalue series (adapted from Apache-2.0
`SelbergDefinitions/Induction/ArchCasimir.lean`): for Harish-Chandra parameter multiset `μ` of
size `n`, `hcScalar n k μ` is the `(k + 1)`-th power-series coefficient of
`1 - ∏_{w ∈ μ} (1 - (w + (n-1)/2 + 1) X) / ∏_{w ∈ μ} (1 - (w + (n-1)/2) X)`.
On the trivial representation `μ = {(n-1)/2, ..., -(n-1)/2}`, `hcScalar n k μ = 0` for all `k ≥ 1`. -/
def hcShift (n : ℕ) (w : ℂ) : ℂ := w + ((n : ℂ) - 1) / 2

def hcDenom (n : ℕ) (μ : Multiset ℂ) : PowerSeries ℂ :=
  (μ.map fun w => 1 - PowerSeries.C (hcShift n w) * PowerSeries.X).prod

def hcNumer (n : ℕ) (μ : Multiset ℂ) : PowerSeries ℂ :=
  (μ.map fun w => 1 - PowerSeries.C (hcShift n w + 1) * PowerSeries.X).prod

def hcSeries (n : ℕ) (μ : Multiset ℂ) : PowerSeries ℂ :=
  1 - hcNumer n μ * (hcDenom n μ)⁻¹

def hcScalar (n k : ℕ) (μ : Multiset ℂ) : ℂ :=
  PowerSeries.coeff (k + 1) (hcSeries n μ)

/-- Regular algebraic automorphic representation of `GL_n(𝔸_F)` (Clozel; `[BLGGT, §2.1]`;
the companion paper [GoI] §2.1):
- At every real place `v`, the infinitesimal character `μ_v` has `n` distinct exponents in
  `(n - 1)/2 + ℤ`, matching the eigenvalues of `casimirInf v k` via `hcScalar n k μ_v`.
- At every complex place `v`, both holomorphic (`μ_v`) and anti-holomorphic (`ν_v`) infinitesimal
  characters have `n` distinct exponents in `(n - 1)/2 + ℤ`, matching `holCasimirInf` and
  `antiHolCasimirInf` via `hcScalar`. -/
def IsRegularAlgebraic (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V W : Submodule ℂ (AdelicGL F n → ℂ)) : Prop :=
  ∀ v : InfinitePlace F,
    (∀ _hv : v.IsReal, ∃ μ : Multiset ℂ,
      Multiset.card μ = n ∧ μ.Nodup ∧
      (∀ w ∈ μ, ∃ m : ℤ, w = ((n : ℂ) - 1) / 2 + m) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ φ ∈ V,
        casimirInf v k φ - hcScalar n k μ • φ ∈ W) ∧
    (∀ hv : v.IsComplex, ∃ μ ν : Multiset ℂ,
      Multiset.card μ = n ∧ μ.Nodup ∧
      Multiset.card ν = n ∧ ν.Nodup ∧
      (∀ w ∈ μ, ∃ m : ℤ, w = ((n : ℂ) - 1) / 2 + m) ∧
      (∀ w ∈ ν, ∃ m : ℤ, w = ((n : ℂ) - 1) / 2 + m) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ φ ∈ V,
        holCasimirInf v hv k φ - hcScalar n k μ • φ ∈ W) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ φ ∈ V,
        antiHolCasimirInf v hv k φ - hcScalar n k ν • φ ∈ W))

/-- Contragredient involution `g ↦ g^{-T}` on `GL_n(𝔸_F)`. -/
def invTransposeGL {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) : GL (Fin n) R :=
  ⟨(g⁻¹ : Matrix (Fin n) (Fin n) R).transpose, (g : Matrix (Fin n) (Fin n) R).transpose,
    by rw [← Matrix.transpose_mul]; simp,
    by rw [← Matrix.transpose_mul]; simp⟩

/-- Contragredient action on automorphic functions: `φ^∨(g) = φ(g^{-T})`. -/
def contragredientForm {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (φ : AdelicGL F n → ℂ) : AdelicGL F n → ℂ :=
  fun g => φ (invTransposeGL g.1, invTransposeGL g.2)

/-- Twist of an automorphic function by a Hecke character `χ`: `(χ ⊗ φ)(g) = χ(det g) φ(g)`. -/
def twistForm {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (χ : HeckeChar F) (φ : AdelicGL F n → ℂ) : AdelicGL F n → ℂ :=
  fun g => (χ (detAdelic F n g) : ℂ) * φ g

/-- Real norm twist `φ(g) |det g|^t`. -/
def normTwistForm {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (t : ℝ) (φ : AdelicGL F n → ℂ) : AdelicGL F n → ℂ :=
  fun g => ((ideleNorm F (detAdelic F n g) : ℂ) ^ (t : ℂ)) * φ g

/-- Image submodule under `contragredientForm`. -/
def contragredientSubmodule {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (V : Submodule ℂ (AdelicGL F n → ℂ)) : Submodule ℂ (AdelicGL F n → ℂ) :=
  V.map
    ({ toFun := contragredientForm
       map_add' := fun _ _ => by ext g; rfl
       map_smul' := fun _ _ => by ext g; rfl } : (AdelicGL F n → ℂ) →ₗ[ℂ] (AdelicGL F n → ℂ))

/-- Image submodule under `twistForm χ`. -/
def twistSubmodule {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (χ : HeckeChar F) (V : Submodule ℂ (AdelicGL F n → ℂ)) : Submodule ℂ (AdelicGL F n → ℂ) :=
  V.map
    ({ toFun := twistForm χ
       map_add' := fun _ _ => by ext g; simp [twistForm, mul_add]
       map_smul' := fun _ _ => by ext g; simp [twistForm]; ring } :
      (AdelicGL F n → ℂ) →ₗ[ℂ] (AdelicGL F n → ℂ))

/-- Image submodule under `normTwistForm t`. -/
def normTwistSubmodule {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (t : ℝ) (V : Submodule ℂ (AdelicGL F n → ℂ)) : Submodule ℂ (AdelicGL F n → ℂ) :=
  V.map
    ({ toFun := normTwistForm t
       map_add' := fun _ _ => by ext g; simp [normTwistForm, mul_add]
       map_smul' := fun _ _ => by ext g; simp [normTwistForm]; ring } :
      (AdelicGL F n → ℂ) →ₗ[ℂ] (AdelicGL F n → ℂ))

/-- `R` is the unitary normalization of `π = R |det|^t` (`t ∈ ℝ`) (Paper §2.1). -/
def IsUnitaryNormalization (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F n → ℂ)) (t : ℝ) : Prop :=
  IsUnitaryAutomorphicRep F n V_R W_R ∧
    IsAutomorphicIso F n V_pi W_pi (normTwistSubmodule t V_R) (normTwistSubmodule t W_R)

/-- Ordinary multiplier `d` of `R`: a Hecke character with `R^∨ ⊗ d ≃ R` (Paper §1.1). -/
def IsOrdinaryMultiplier (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V W : Submodule ℂ (AdelicGL F n → ℂ)) (d : HeckeChar F) : Prop :=
  IsAutomorphicIso F n
    (twistSubmodule d (contragredientSubmodule V))
    (twistSubmodule d (contragredientSubmodule W))
    V W

/-- Polarization of an automorphic representation `π` over a totally real or CM field `F`
(`[BLGGT, §2.1]`; Paper §1.1): there exists a totally real subfield `F⁺` with conjugation `c`
and an algebraic Hecke character `χ` of `F⁺` whose real sign `χ_v(-1)` is independent of the
real place `v` of `F⁺`, such that at all sufficiently large finite places `v` unramified for `π`
and `π^c`, the Satake multisets satisfy `(π^c)_v = (π_v)^∨ · χ(N_{F/F⁺}(v))`.
(For `F` totally real, `c = id`, `F⁺ = F`, so this reduces to `π^∨ ⊗ χ ≃ π` with constant
real sign of `χ`.) -/
def IsPolarized (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V W : Submodule ℂ (AdelicGL F n → ℂ)) : Prop :=
  ∃ (Fplus : IntermediateField ℚ F) (c : F ≃ₐ[Fplus] F),
    IsFieldConjugation F Fplus c ∧
    ∃ (χ : HeckeChar Fplus),
      IsAlgebraicHeckeChar χ ∧
      (∃ sgn : ℂ, (sgn = 1 ∨ sgn = -1) ∧
        ∀ (v : InfinitePlace Fplus),
          (χ (localInfIdele Fplus v (-1)) : ℂ) = sgn) ∧
      ∃ (S : Finset (HeightOneSpectrum (𝓞 F))),
        ∀ (v : HeightOneSpectrum (𝓞 F)), v ∉ S →
          (∃ α : Fin n → ℂ, SatakeAt F n V W v α) ∧
          ∀ (α : Fin n → ℂ), SatakeAt F n V W v α →
            ∃ (v_conj : HeightOneSpectrum (𝓞 F)) (v_plus : HeightOneSpectrum (𝓞 Fplus))
              (β : Fin n → ℂ) (χ_val : ℂ),
              (∀ x : 𝓞 F, x ∈ v_conj.asIdeal ↔
                (⟨c x.1, x.2.map (c.toAlgHom.restrictScalars ℤ)⟩ : 𝓞 F) ∈ v.asIdeal) ∧
              (∀ x : 𝓞 Fplus, x ∈ v_plus.asIdeal ↔
                (⟨x.1.1, x.2.map (Fplus.val.restrictScalars ℤ)⟩ : 𝓞 F) ∈ v.asIdeal) ∧
              SatakeAt F n V W v_conj β ∧
              HeckeCharAtPlace χ v_plus χ_val ∧
              let f_deg : ℕ :=
                if placeNorm F v = placeNorm Fplus v_plus then 1 else 2
              Multiset.ofList (List.ofFn β) =
                (Multiset.ofList (List.ofFn α)).map (fun a => (χ_val ^ f_deg) * a⁻¹)

/-- Base change of an automorphic representation `π` of `GL_n(𝔸_F)` to a finite extension `L / F`
(`[AC]`, Paper §2.3): at all finite places `w` of `L` lying over `v` of `F` outside a finite set
`S`, the Satake multiset of `π_L` at `w` is obtained by raising every root of `π` at `v` to the
residue degree `f(w/v)`. -/
def IsBaseChange (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (n : ℕ)
    (V_L W_L : Submodule ℂ (AdelicGL L n → ℂ))
    (V_F W_F : Submodule ℂ (AdelicGL F n → ℂ)) : Prop :=
  ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
    ∀ (v : HeightOneSpectrum (𝓞 F)), v ∉ S →
      ∀ (w : HeightOneSpectrum (𝓞 L)),
        (∀ x : 𝓞 F, x ∈ v.asIdeal ↔
          (⟨algebraMap F L x.1,
            x.2.map ((IsScalarTower.toAlgHom ℚ F L).restrictScalars ℤ)⟩ : 𝓞 L) ∈ w.asIdeal) →
        (∃ α : Fin n → ℂ, SatakeAt F n V_F W_F v α) ∧
        ∀ (α : Fin n → ℂ), SatakeAt F n V_F W_F v α →
          ∃ f_deg : ℕ, (placeNorm F v) ^ f_deg = placeNorm L w ∧
            SatakeAt L n V_L W_L w (fun i => (α i) ^ f_deg)

/-! ### 6. Concrete Compiled Examples -/

/-- Example 1.1: `ℚ` is totally real (hence totally real or CM). -/
theorem rat_isTotallyRealOrCM : IsTotallyRealOrCM ℚ :=
  Or.inl inferInstance

/-- Example 1.2: The trivial Hecke character on any number field `F` is unitary and unramified
everywhere. -/
theorem trivialHeckeChar_isUnitary (F : Type*) [Field F] [NumberField F] :
    IsUnitaryHeckeChar (trivialHeckeChar F) := by
  intro x
  simp [trivialHeckeChar]

theorem trivialHeckeChar_unramified (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    IsHeckeCharUnramifiedAt (trivialHeckeChar F) v := by
  intro u _ _
  rfl

/-- Example 1.3: The constant function `φ ≡ 1` on `GL_1(𝔸_ℚ)` is a genuine automorphic form
and vacuously cuspidal (`IsCuspidalForm ℚ 1 (fun _ => 1)`). -/
def constOneForm : AdelicGL ℚ 1 → ℂ := fun _ => 1

theorem lieDerivInf_const (v : InfinitePlace ℚ) (X : Matrix (Fin 1) (Fin 1) v.Completion) (c : ℂ) :
    lieDerivInf v X (fun _ : AdelicGL ℚ 1 => c) = 0 := by
  ext g
  simp [lieDerivInf, deriv_const]

theorem casimirInf_const (v : InfinitePlace ℚ) (k : ℕ) (hk : 1 ≤ k) (c : ℂ) :
    casimirInf v k (fun _ : AdelicGL ℚ 1 => c) = 0 := by
  have hstep : ∀ (L : List (Matrix (Fin 1) (Fin 1) v.Completion)),
      L ≠ [] →
      (L.map (fun M => lieDerivInf v M)).foldr (fun D acc => D ∘ acc) id
        (fun _ : AdelicGL ℚ 1 => c) = 0 := by
    intro L hL
    induction L with
    | nil => exact absurd rfl hL
    | cons M ms ih =>
      cases ms with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Function.comp_apply, id_eq]
        exact lieDerivInf_const v M c
      | cons M' ms' =>
        have hsub : List.foldr (fun D acc => D ∘ acc) id
            (lieDerivInf v M' :: List.map (fun M => lieDerivInf v M) ms')
            (fun _ : AdelicGL ℚ 1 => c) = 0 := by
          simpa [List.map_cons] using ih (List.cons_ne_nil M' ms')
        change lieDerivInf v M (List.foldr (fun D acc => D ∘ acc) id
            (lieDerivInf v M' :: List.map (fun M => lieDerivInf v M) ms')
            (fun _ : AdelicGL ℚ 1 => c)) = 0
        rw [hsub]
        exact lieDerivInf_const v M 0
  ext g
  unfold casimirInf
  simp only [Finset.sum_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun idx _ => ?_
  cases k with
  | zero => omega
  | succ m =>
    have hrew : (List.ofFn fun r : Fin (m + 1) =>
        lieDerivInf v (Matrix.single (idx r) (idx (finRotate (m + 1) r)) (1 : v.Completion))) =
        (List.ofFn fun r : Fin (m + 1) =>
          Matrix.single (idx r) (idx (finRotate (m + 1) r)) (1 : v.Completion)).map
          (fun M => lieDerivInf v M) := by
      rw [List.map_ofFn]; rfl
    rw [hrew, hstep _ (by simp)]
    rfl

theorem constOneForm_isAutomorphic : IsAutomorphicForm ℚ 1 constOneForm where
  rational _ _ := rfl
  smooth _ := by
    refine ContDiffOn.congr (f := fun _ => (1 : ℂ)) (contDiffOn_const (c := (1 : ℂ))) ?_
    intro M hM
    simp only [Set.mem_ofPred_eq] at hM
    simp [hM, constOneForm]
  locallyConstant := ⟨⊤, isOpen_univ, fun _ _ => rfl⟩
  kFinite := by
    have hle : Submodule.span ℂ {ψ | ∃ k : GL (Fin 1) (InfAdeles ℚ),
        IsMaximalCompactInf k ∧ ψ = rightInf k constOneForm} ≤
        Submodule.span ℂ ({constOneForm} : Set (AdelicGL ℚ 1 → ℂ)) := by
      rw [Submodule.span_le]
      rintro ψ ⟨k, _, rfl⟩
      exact Submodule.subset_span (Set.mem_singleton constOneForm)
    have : FiniteDimensional ℂ (Submodule.span ℂ ({constOneForm} : Set (AdelicGL ℚ 1 → ℂ))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton constOneForm)
    exact Submodule.finiteDimensional_of_le hle
  zFinite := by
    refine ⟨Submodule.span ℂ ({constOneForm} : Set (AdelicGL ℚ 1 → ℂ)),
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton constOneForm),
      Submodule.subset_span (Set.mem_singleton _), ?_, ?_⟩
    · intro v _ k hk _ ψ hψ
      rw [Submodule.mem_span_singleton] at hψ
      rcases hψ with ⟨c, rfl⟩
      have hconst : c • constOneForm = fun _ : AdelicGL ℚ 1 => c := by ext g; simp [constOneForm]
      rw [hconst, casimirInf_const v k hk c]
      exact Submodule.zero_mem _
    · intro v hv
      exact absurd (NumberField.IsTotallyReal.isReal v) (InfinitePlace.not_isReal_iff_isComplex.mpr hv)
  moderate _ := ⟨1, 0, fun _ => by simp [constOneForm]⟩

theorem constOneForm_isCuspidal : IsCuspidalForm ℚ 1 constOneForm :=
  ⟨constOneForm_isAutomorphic, fun _ hr1 hrn => by omega⟩

/-- The trivial `n = 1` cuspidal automorphic representation of `GL_1(𝔸_ℚ)`: `V = ℂ · 1`, `W = ⊥`. -/
def trivialGL1Submodule : Submodule ℂ (AdelicGL ℚ 1 → ℂ) :=
  Submodule.span ℂ ({constOneForm} : Set (AdelicGL ℚ 1 → ℂ))

theorem trivialGL1_isCuspidalAutomorphicRep :
    IsCuspidalAutomorphicRep ℚ 1 trivialGL1Submodule ⊥ := by
  have hmem_form : ∀ φ ∈ trivialGL1Submodule, IsCuspidalForm ℚ 1 φ := by
    intro φ hφ
    rw [trivialGL1Submodule, Submodule.mem_span_singleton] at hφ
    rcases hφ with ⟨c, rfl⟩
    refine ⟨?_, fun _ hr1 hrn => by omega⟩
    exact
      { rational := fun _ _ => rfl
        smooth := fun _ => by
          refine ContDiffOn.congr (f := fun _ => c) (contDiffOn_const (c := c)) ?_
          intro M hM
          simp only [Set.mem_ofPred_eq] at hM
          simp [hM, constOneForm]
        locallyConstant := ⟨⊤, isOpen_univ, fun _ _ => rfl⟩
        kFinite := by
          have hle : Submodule.span ℂ {ψ | ∃ k : GL (Fin 1) (InfAdeles ℚ),
              IsMaximalCompactInf k ∧ ψ = rightInf k (c • constOneForm)} ≤
              Submodule.span ℂ ({c • constOneForm} : Set (AdelicGL ℚ 1 → ℂ)) := by
            rw [Submodule.span_le]
            rintro ψ ⟨k, _, rfl⟩
            exact Submodule.subset_span (Set.mem_singleton _)
          have : FiniteDimensional ℂ (Submodule.span ℂ ({c • constOneForm} : Set (AdelicGL ℚ 1 → ℂ))) :=
            FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
          exact Submodule.finiteDimensional_of_le hle
        zFinite := by
          refine ⟨trivialGL1Submodule, FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _),
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), ?_, ?_⟩
          · intro v _ k hk _ ψ hψ
            rw [trivialGL1Submodule, Submodule.mem_span_singleton] at hψ
            rcases hψ with ⟨c', rfl⟩
            have hconst : c' • constOneForm = fun _ : AdelicGL ℚ 1 => c' := by ext g; simp [constOneForm]
            rw [hconst, casimirInf_const v k hk c']
            exact Submodule.zero_mem _
          · intro v hv
            exact absurd (NumberField.IsTotallyReal.isReal v) (InfinitePlace.not_isReal_iff_isComplex.mpr hv)
        moderate := fun _ => ⟨‖c‖, 0, fun _ => by simp [constOneForm]⟩ }
  have hstable : IsStable ℚ 1 trivialGL1Submodule := by
    refine ⟨?_, ?_, ?_⟩
    · intro φ hφ h
      rw [trivialGL1Submodule, Submodule.mem_span_singleton] at hφ ⊢
      rcases hφ with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    · intro φ hφ k _
      rw [trivialGL1Submodule, Submodule.mem_span_singleton] at hφ ⊢
      rcases hφ with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    · intro φ hφ v X
      rw [trivialGL1Submodule, Submodule.mem_span_singleton] at hφ ⊢
      rcases hφ with ⟨c, rfl⟩
      refine ⟨0, ?_⟩
      ext g
      simp [lieDerivInf, constOneForm, deriv_const]
  have hbot_stable : IsStable ℚ 1 ⊥ := by
    refine ⟨?_, ?_, ?_⟩ <;> intro φ hφ <;> rw [Submodule.mem_bot] at hφ <;> subst hφ
    · intro h; ext g; rfl
    · intro k _; ext g; rfl
    · intro v X; ext g; simp [lieDerivInf, deriv_const]
  have hne : (⊥ : Submodule ℂ (AdelicGL ℚ 1 → ℂ)) < trivialGL1Submodule := by
    rw [bot_lt_iff_ne_bot]
    intro h
    have h1 : constOneForm ∈ trivialGL1Submodule :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [h, Submodule.mem_bot] at h1
    have := congr_fun h1 1
    simp [constOneForm] at this
  have hrep : IsAutomorphicRep ℚ 1 trivialGL1Submodule ⊥ := by
    refine ⟨fun φ hφ => (hmem_form φ hφ).1, hstable, hbot_stable, hne, ?_⟩
    intro U _ _ hUle
    by_cases hU : U = ⊥
    · exact Or.inl hU
    · right
      refine le_antisymm hUle ?_
      rw [trivialGL1Submodule, Submodule.span_singleton_le_iff_mem]
      obtain ⟨φ, hφU, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      have hφV := hUle hφU
      rw [trivialGL1Submodule, Submodule.mem_span_singleton] at hφV
      rcases hφV with ⟨c, rfl⟩
      have hc : c ≠ 0 := fun hc0 => hφ0 (by simp [hc0])
      have := U.smul_mem c⁻¹ hφU
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hqeq : ∀ {φ ψ : trivialGL1Submodule},
      (LinearEquiv.refl ℂ (↥trivialGL1Submodule ⧸ Submodule.comap trivialGL1Submodule.subtype ⊥))
        (Submodule.Quotient.mk φ) = Submodule.Quotient.mk ψ → φ = ψ := by
    intro φ ψ heq
    rw [LinearEquiv.refl_apply, Submodule.Quotient.eq] at heq
    exact sub_eq_zero.mp (by simpa using heq)
  exact ⟨hrep, trivialGL1Submodule, hrep, hmem_form,
    hstable, hbot_stable, bot_le, hstable, hbot_stable, bot_le,
    LinearEquiv.refl ℂ _,
    fun _ _ _ _ _ heq => by cases hqeq heq; rfl,
    fun _ _ _ _ _ _ heq => by cases hqeq heq; rfl,
    fun _ _ _ _ _ _ heq => by cases hqeq heq; rfl⟩

theorem hcScalar_one_zero (k : ℕ) (hk : 1 ≤ k) : hcScalar 1 k {(0 : ℂ)} = 0 := by
  unfold hcScalar hcSeries hcNumer hcDenom hcShift
  simp only [Nat.cast_one, sub_self, zero_div, add_zero, zero_add, Multiset.map_singleton,
    Multiset.prod_singleton, map_zero, zero_mul, sub_zero, inv_one, mul_one, map_one, one_mul,
    sub_sub_cancel]
  rw [PowerSeries.coeff_X]
  simp only [Nat.add_eq_right, ite_eq_right_iff]
  omega

theorem trivialGL1_isRegularAlgebraic :
    IsRegularAlgebraic ℚ 1 trivialGL1Submodule ⊥ := by
  intro v
  refine ⟨fun _ => ?_, fun hv => ?_⟩
  · refine ⟨{(0 : ℂ)}, by simp, by simp, ?_, ?_⟩
    · intro w hw
      simp only [Multiset.mem_singleton] at hw
      exact ⟨0, by simp [hw]⟩
    · intro k hk1 hkn φ hφ
      have hk : k = 1 := by omega
      subst hk
      rw [trivialGL1Submodule, Submodule.mem_span_singleton] at hφ
      rcases hφ with ⟨c, rfl⟩
      rw [Submodule.mem_bot]
      have hconst : c • constOneForm = fun _ : AdelicGL ℚ 1 => c := by ext g; simp [constOneForm]
      rw [hconst, casimirInf_const v 1 (le_refl 1) c, hcScalar_one_zero 1 (le_refl 1)]
      ext g
      simp
  · exfalso
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr hv) (NumberField.IsTotallyReal.isReal v)

theorem trivialGL1_hasCentralCharacter :
    HasCentralCharacter ℚ 1 trivialGL1Submodule ⊥ (trivialHeckeChar ℚ) := by
  intro z φ hφ
  rw [trivialGL1Submodule, Submodule.mem_span_singleton] at hφ
  rcases hφ with ⟨c, rfl⟩
  rw [Submodule.mem_bot]
  ext g
  simp [constOneForm, trivialHeckeChar]

theorem trivialGL1_isUnitary :
    IsUnitaryAutomorphicRep ℚ 1 trivialGL1Submodule ⊥ := by
  refine ⟨trivialGL1_isCuspidalAutomorphicRep.1,
    fun φ ψ => φ.1 1 * starRingEnd ℂ (ψ.1 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ₁ φ₂ ψ; simp [add_mul]
  · intro c φ ψ; simp [mul_assoc]
  · intro φ ψ hφ; rw [Submodule.mem_bot] at hφ; simp [hφ]
  · intro φ hφ
    have hmem : φ.1 ∈ trivialGL1Submodule := φ.2
    unfold trivialGL1Submodule at hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      intro h0; apply hφ; rw [Submodule.mem_bot, ← hc, h0, zero_smul]
    have hval : φ.1 1 = c := by
      have := congr_fun hc 1; simpa [constOneForm] using this.symm
    dsimp only
    rw [hval]
    have hmul : c * starRingEnd ℂ c = ((Complex.normSq c : ℝ) : ℂ) := by
      rw [Complex.mul_conj]
    rw [hmul]
    exact ⟨Complex.normSq_pos.mpr hc0, by simp⟩
  · intro φ ψ; simp [mul_comm]
  · intro h φ ψ hφ hψ
    have h1 : φ.1 ∈ trivialGL1Submodule := φ.2
    have h2 : ψ.1 ∈ trivialGL1Submodule := ψ.2
    unfold trivialGL1Submodule at h1 h2
    rw [Submodule.mem_span_singleton] at h1 h2
    rcases h1 with ⟨c₁, hc₁⟩; rcases h2 with ⟨c₂, hc₂⟩
    have hv1 : ∀ g, φ.1 g = c₁ := fun g => by
      have := congr_fun hc₁ g; simpa [constOneForm] using this.symm
    have hv2 : ∀ g, ψ.1 g = c₂ := fun g => by
      have := congr_fun hc₂ g; simpa [constOneForm] using this.symm
    simp [rightFin, hv1, hv2]
  · intro k _ φ ψ hφ hψ
    have h1 : φ.1 ∈ trivialGL1Submodule := φ.2
    have h2 : ψ.1 ∈ trivialGL1Submodule := ψ.2
    unfold trivialGL1Submodule at h1 h2
    rw [Submodule.mem_span_singleton] at h1 h2
    rcases h1 with ⟨c₁, hc₁⟩; rcases h2 with ⟨c₂, hc₂⟩
    have hv1 : ∀ g, φ.1 g = c₁ := fun g => by
      have := congr_fun hc₁ g; simpa [constOneForm] using this.symm
    have hv2 : ∀ g, ψ.1 g = c₂ := fun g => by
      have := congr_fun hc₂ g; simpa [constOneForm] using this.symm
    simp [rightInf, hv1, hv2]
  · intro v X φ ψ hφ hψ
    have h1 : φ.1 ∈ trivialGL1Submodule := φ.2
    have h2 : ψ.1 ∈ trivialGL1Submodule := ψ.2
    unfold trivialGL1Submodule at h1 h2
    rw [Submodule.mem_span_singleton] at h1 h2
    rcases h1 with ⟨c₁, hc₁⟩; rcases h2 with ⟨c₂, hc₂⟩
    have hd1 : lieDerivInf v X φ.1 = 0 := by
      rw [← hc₁]
      have : c₁ • constOneForm = fun _ : AdelicGL ℚ 1 => c₁ := by ext g; simp [constOneForm]
      rw [this]; exact lieDerivInf_const v X c₁
    have hd2 : lieDerivInf v X ψ.1 = 0 := by
      rw [← hc₂]
      have : c₂ • constOneForm = fun _ : AdelicGL ℚ 1 => c₂ := by ext g; simp [constOneForm]
      rw [this]; exact lieDerivInf_const v X c₂
    simp [hd1, hd2]

theorem trivialGL1_unramifiedAt (v : HeightOneSpectrum (𝓞 ℚ)) :
    UnramifiedAt ℚ 1 trivialGL1Submodule ⊥ v := by
  refine ⟨constOneForm, Submodule.subset_span (Set.mem_singleton _), ?_, ?_⟩
  · intro h
    rw [Submodule.mem_bot] at h
    have := congr_fun h 1
    simp [constOneForm] at this
  · intro h _
    rw [Submodule.mem_bot]
    ext g
    simp [rightFin, constOneForm]

end P102_1D.Automorphic
