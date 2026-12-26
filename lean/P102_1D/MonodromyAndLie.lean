-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Object 4 (Pruned): Algebraic Monodromy Groups (Zariski Closure in GL_n) and Rank-6 Actions

Minimal pruned definitions shared with companion paper `[GoI]`, containing the declarations used
by `SympRank6`:
- Zariski topology on `GL_n(K)` via the coordinate ring `K[X_{i,j}, det⁻¹]` (`MvPolynomial`),
  Zariski closure (`zariskiClosureGL`), proved algebraic subgroup closure (`zariskiClosureSubgroup`),
  Zariski irreducibility, Zariski identity component `G^∘` (`zariskiIdentityComponent`),
  and connected derived subgroup `[G^∘, G^∘]` (`connectedDerivedGroup`, `connectedDerivedMonodromy`);
- The standard rank-6 connected derived group actions used in the companion paper [GoII]:
  `SLSubgroup`, `Sp6Subgroup`, `SOSubgroup`, and `tensorSL2SO3Subgroup`.
-/

noncomputable section

open Matrix Finset

namespace P102_1D.Monodromy

/-! ### 1. Zariski Topology and Algebraic Subgroups of GL_n(K) -/

/-- Coordinate algebra evaluation `K[X_{i,j}, Y] → K` at `g ∈ GL_n(K)`, sending
`X_{i,j} ↦ g_{i,j}` and `Y ↦ (det g)⁻¹`. -/
def glCoordEval {K : Type*} [Field K] {n : ℕ} (g : GL (Fin n) K) :
    MvPolynomial (Option (Fin n × Fin n)) K →ₐ[K] K :=
  MvPolynomial.aeval fun
    | some (i, j) => (g : Matrix (Fin n) (Fin n) K) i j
    | none => (Matrix.GeneralLinearGroup.det g : K)⁻¹

/-- A subset `Z ⊆ GL_n(K)` is Zariski-closed if it is the common zero locus of a set of
regular functions in `K[GL_n] = K[X_{i,j}, det⁻¹]`. -/
def IsZariskiClosedGL {K : Type*} [Field K] {n : ℕ} (Z : Set (GL (Fin n) K)) : Prop :=
  ∃ S : Set (MvPolynomial (Option (Fin n × Fin n)) K),
    Z = {g | ∀ f ∈ S, glCoordEval g f = 0}

/-- Zariski closure of a subset `X ⊆ GL_n(K)`: the common zero locus of all regular functions
vanishing on `X`. -/
def zariskiClosureGL {K : Type*} [Field K] {n : ℕ} (X : Set (GL (Fin n) K)) :
    Set (GL (Fin n) K) :=
  {g | ∀ f : MvPolynomial (Option (Fin n × Fin n)) K,
    (∀ x ∈ X, glCoordEval x f = 0) → glCoordEval g f = 0}

theorem subset_zariskiClosureGL {K : Type*} [Field K] {n : ℕ} (X : Set (GL (Fin n) K)) :
    X ⊆ zariskiClosureGL X :=
  fun _ hx _ hf => hf _ hx

theorem isZariskiClosedGL_zariskiClosureGL {K : Type*} [Field K] {n : ℕ}
    (X : Set (GL (Fin n) K)) : IsZariskiClosedGL (zariskiClosureGL X) :=
  ⟨{f | ∀ x ∈ X, glCoordEval x f = 0}, rfl⟩

/-- Left-translation comorphism `L_a^* : K[GL_n] → K[GL_n]` satisfying
`glCoordEval g (L_a^* f) = glCoordEval (a * g) f`. -/
def glLeftMulPoly {K : Type*} [Field K] {n : ℕ} (a : GL (Fin n) K) :
    MvPolynomial (Option (Fin n × Fin n)) K →ₐ[K] MvPolynomial (Option (Fin n × Fin n)) K :=
  MvPolynomial.aeval fun
    | some (i, j) =>
        ∑ k : Fin n, MvPolynomial.C ((a : Matrix (Fin n) (Fin n) K) i k) *
          MvPolynomial.X (some (k, j))
    | none =>
        MvPolynomial.C ((Matrix.GeneralLinearGroup.det a : K)⁻¹) * MvPolynomial.X none

theorem glCoordEval_leftMul {K : Type*} [Field K] {n : ℕ} (a g : GL (Fin n) K)
    (f : MvPolynomial (Option (Fin n × Fin n)) K) :
    glCoordEval g (glLeftMulPoly a f) = glCoordEval (a * g) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [glCoordEval, glLeftMulPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    cases v with
    | none =>
      simp only [glLeftMulPoly, glCoordEval, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C]
      simp [mul_comm]
    | some ij =>
      rcases ij with ⟨i, j⟩
      simp only [glLeftMulPoly, glCoordEval, MvPolynomial.aeval_X, map_sum, map_mul,
        MvPolynomial.aeval_C]
      simp [Matrix.mul_apply]

/-- Right-translation comorphism `R_b^* : K[GL_n] → K[GL_n]` satisfying
`glCoordEval g (R_b^* f) = glCoordEval (g * b) f`. -/
def glRightMulPoly {K : Type*} [Field K] {n : ℕ} (b : GL (Fin n) K) :
    MvPolynomial (Option (Fin n × Fin n)) K →ₐ[K] MvPolynomial (Option (Fin n × Fin n)) K :=
  MvPolynomial.aeval fun
    | some (i, j) =>
        ∑ k : Fin n, MvPolynomial.X (some (i, k)) *
          MvPolynomial.C ((b : Matrix (Fin n) (Fin n) K) k j)
    | none =>
        MvPolynomial.X none * MvPolynomial.C ((Matrix.GeneralLinearGroup.det b : K)⁻¹)

theorem glCoordEval_rightMul {K : Type*} [Field K] {n : ℕ} (g b : GL (Fin n) K)
    (f : MvPolynomial (Option (Fin n × Fin n)) K) :
    glCoordEval g (glRightMulPoly b f) = glCoordEval (g * b) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [glCoordEval, glRightMulPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    cases v with
    | none =>
      simp only [glRightMulPoly, glCoordEval, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C]
      simp [mul_comm]
    | some ij =>
      rcases ij with ⟨i, j⟩
      simp only [glRightMulPoly, glCoordEval, MvPolynomial.aeval_X, map_sum, map_mul,
        MvPolynomial.aeval_C]
      simp [Matrix.mul_apply]

/-- Generic `n × n` matrix of coordinate indeterminates `X_{i,j}`. -/
def genericMatrix (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n × Fin n)) K) :=
  Matrix.of fun i j => MvPolynomial.X (some (i, j))

/-- Inversion comorphism `inv^* : K[GL_n] → K[GL_n]` via Cramer's rule `g⁻¹ = (det g)⁻¹ · adj(g)`,
satisfying `glCoordEval g (inv^* f) = glCoordEval g⁻¹ f`. -/
def glInvPoly {K : Type*} [Field K] {n : ℕ} :
    MvPolynomial (Option (Fin n × Fin n)) K →ₐ[K] MvPolynomial (Option (Fin n × Fin n)) K :=
  MvPolynomial.aeval fun
    | some (i, j) => MvPolynomial.X none * (genericMatrix K n).adjugate i j
    | none => (genericMatrix K n).det

theorem glCoordEval_inv {K : Type*} [Field K] {n : ℕ} (g : GL (Fin n) K)
    (f : MvPolynomial (Option (Fin n × Fin n)) K) :
    glCoordEval g (glInvPoly f) = glCoordEval g⁻¹ f := by
  have hmap : (genericMatrix K n).map (glCoordEval g).toRingHom = (g : Matrix (Fin n) (Fin n) K) := by
    ext i j
    simp [genericMatrix, glCoordEval]
  have hdet_eval : glCoordEval g (genericMatrix K n).det =
      (g : Matrix (Fin n) (Fin n) K).det := by
    change (glCoordEval g).toRingHom (genericMatrix K n).det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
  have hadj_eval : ∀ i j : Fin n, glCoordEval g ((genericMatrix K n).adjugate i j) =
      (g : Matrix (Fin n) (Fin n) K).adjugate i j := by
    intro i j
    change (glCoordEval g).toRingHom ((genericMatrix K n).adjugate i j) = _
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext r c
    by_cases hr : r = j
    · subst hr
      simp [Matrix.updateRow_apply, Pi.single_apply, genericMatrix, glCoordEval]
    · simp [Matrix.updateRow_apply, hr, genericMatrix, glCoordEval]
  induction f using MvPolynomial.induction_on with
  | C c => simp [glCoordEval, glInvPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    cases v with
    | none =>
      simp only [glInvPoly, MvPolynomial.aeval_X]
      rw [hdet_eval]
      simp [glCoordEval, Matrix.GeneralLinearGroup.det]
    | some ij =>
      rcases ij with ⟨i, j⟩
      simp only [glInvPoly, MvPolynomial.aeval_X, map_mul]
      rw [hadj_eval]
      have hinv : (g⁻¹ : GL (Fin n) K).val =
          ((g : Matrix (Fin n) (Fin n) K).det)⁻¹ • (g : Matrix (Fin n) (Fin n) K).adjugate := by
        have hdet : IsUnit (g : Matrix (Fin n) (Fin n) K).det :=
          (Matrix.GeneralLinearGroup.det g).isUnit
        have hmul : (g : Matrix (Fin n) (Fin n) K) *
            (((g : Matrix (Fin n) (Fin n) K).det)⁻¹ • (g : Matrix (Fin n) (Fin n) K).adjugate) = 1 := by
          rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet.ne_zero, one_smul]
        have hleft := congr_arg (fun M => (g⁻¹ : GL (Fin n) K).val * M) hmul
        simpa [Matrix.mul_assoc] using hleft.symm
      have hij := congr_fun (congr_fun hinv i) j
      simpa [glCoordEval, Matrix.smul_apply, smul_eq_mul, Matrix.GeneralLinearGroup.det] using hij.symm

/-- The Zariski closure of any subgroup `H ≤ GL_n(K)` is an algebraic subgroup of `GL_n(K)`. -/
def zariskiClosureSubgroup {K : Type*} [Field K] {n : ℕ} (H : Subgroup (GL (Fin n) K)) :
    Subgroup (GL (Fin n) K) where
  carrier := zariskiClosureGL (H : Set (GL (Fin n) K))
  one_mem' _ hf := hf 1 H.one_mem
  mul_mem' {a b} ha hb f hf := by
    -- First show `h * b ∈ zariskiClosureGL H` for all `h ∈ H`
    have hHb : ∀ h ∈ H, glCoordEval (h * b) f = 0 := fun h hh => by
      rw [← glCoordEval_leftMul h b f]
      exact hb (glLeftMulPoly h f) (fun x hx => by
        rw [glCoordEval_leftMul]
        exact hf (h * x) (H.mul_mem hh hx))
    -- Now vary the left factor from `H` to `a ∈ zariskiClosureGL H`
    rw [← glCoordEval_rightMul a b f]
    exact ha (glRightMulPoly b f) (fun x hx => by
      rw [glCoordEval_rightMul]
      exact hHb x hx)
  inv_mem' {a} ha f hf := by
    rw [← glCoordEval_inv a f]
    exact ha (glInvPoly f) (fun x hx => by
      rw [glCoordEval_inv]
      exact hf x⁻¹ (H.inv_mem hx))

/-- A subset `Z ⊆ GL_n(K)` is Zariski-irreducible if it is nonempty and cannot be written as a
union of two proper Zariski-closed subsets. -/
def IsZariskiIrreducibleGL {K : Type*} [Field K] {n : ℕ} (Z : Set (GL (Fin n) K)) : Prop :=
  Z.Nonempty ∧ ∀ A B : Set (GL (Fin n) K),
    IsZariskiClosedGL A → IsZariskiClosedGL B → Z ⊆ A ∪ B → Z ⊆ A ∨ Z ⊆ B

/-- Zariski identity component `G^∘` of an algebraic subgroup `G ≤ GL_n(K)`: the intersection of
all Zariski-closed subgroups `H ≤ G` of finite index in `G` (`[G : H] < ∞`). -/
def zariskiIdentityComponent {K : Type*} [Field K] {n : ℕ} (G : Subgroup (GL (Fin n) K)) :
    Subgroup (GL (Fin n) K) :=
  G ⊓ ⨅ (H : Subgroup (GL (Fin n) K)) (_ : H ≤ G) (_ : IsZariskiClosedGL (H : Set (GL (Fin n) K)))
    (_ : (H.subgroupOf G).FiniteIndex), H

theorem zariskiIdentityComponent_le {K : Type*} [Field K] {n : ℕ} (G : Subgroup (GL (Fin n) K)) :
    zariskiIdentityComponent G ≤ G :=
  inf_le_left

/-- Orthogonal group `O_n(K, Q) = {g ∈ GL_n(K) | g^T Q g = Q}` for a symmetric matrix `Q`. -/
def OSubgroup (K : Type*) [Field K] (n : ℕ) (Q : Matrix (Fin n) (Fin n) K) :
    Subgroup (GL (Fin n) K) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) K).transpose * Q * g = Q}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.val * b.val).transpose * Q * (a.val * b.val) = Q
    rw [Matrix.transpose_mul]
    calc b.val.transpose * a.val.transpose * Q * (a.val * b.val)
        = b.val.transpose * (a.val.transpose * Q * a.val) * b.val := by simp [Matrix.mul_assoc]
      _ = b.val.transpose * Q * b.val := by rw [ha]
      _ = Q := hb
  inv_mem' {a} ha := by
    change (a⁻¹ : GL (Fin n) K).val.transpose * Q * (a⁻¹ : GL (Fin n) K).val = Q
    calc (a⁻¹ : GL (Fin n) K).val.transpose * Q * (a⁻¹ : GL (Fin n) K).val
        = (a⁻¹ : GL (Fin n) K).val.transpose * (a.val.transpose * Q * a.val) *
            (a⁻¹ : GL (Fin n) K).val := by rw [ha]
      _ = (a.val * (a⁻¹ : GL (Fin n) K).val).transpose * Q *
            (a.val * (a⁻¹ : GL (Fin n) K).val) := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = Q := by simp

/-- Connected derived group `[G^∘, G^∘]` (Zariski closure of the commutator subgroup of `G^∘`)
(the companion paper [GoI] §1.1 & §6.2). -/
def connectedDerivedGroup {K : Type*} [Field K] {n : ℕ} (G : Subgroup (GL (Fin n) K)) :
    Subgroup (GL (Fin n) K) :=
  zariskiClosureSubgroup ((commutator (zariskiIdentityComponent G)).map (zariskiIdentityComponent G).subtype)

/-- Algebraic monodromy group `G_ρ = \overline{ρ(G_F)}^{Zar} ≤ GL_n(K)` of a representation `ρ`. -/
def algebraicMonodromyGroup {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) : Subgroup (GL (Fin n) K) :=
  zariskiClosureSubgroup ρ.range

/-- Connected derived monodromy group `(G_ρ^∘)^{der}` of a representation `ρ`. -/
def connectedDerivedMonodromy {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) : Subgroup (GL (Fin n) K) :=
  connectedDerivedGroup (algebraicMonodromyGroup ρ)

/-! ### 2. Standard Connected Irreducible Dim-6 Derived Actions Used by `SympRank6` -/

/-- Special linear group `SL_n(K) ≤ GL_n(K)`. -/
def SLSubgroup (K : Type*) [Field K] (n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {g | Matrix.GeneralLinearGroup.det g = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_inv, ha, inv_one]

/-- Standard `6 × 6` skew-symmetric symplectic form `J_6 = [[0, I_3], [-I_3, 0]]`. -/
def standardJ6 (K : Type*) [CommRing K] : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun i j =>
    if i.val + 3 = j.val then 1
    else if j.val + 3 = i.val then -1
    else 0

/-- Symplectic group `Sp_6(K) = {g ∈ GL_6(K) | g^T J_6 g = J_6}`. -/
def Sp6Subgroup (K : Type*) [Field K] : Subgroup (GL (Fin 6) K) where
  carrier := {g | (g : Matrix (Fin 6) (Fin 6) K).transpose * standardJ6 K * g = standardJ6 K}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.val * b.val).transpose * standardJ6 K * (a.val * b.val) = standardJ6 K
    rw [Matrix.transpose_mul]
    calc b.val.transpose * a.val.transpose * standardJ6 K * (a.val * b.val)
        = b.val.transpose * (a.val.transpose * standardJ6 K * a.val) * b.val := by
            simp [Matrix.mul_assoc]
      _ = b.val.transpose * standardJ6 K * b.val := by rw [ha]
      _ = standardJ6 K := hb
  inv_mem' {a} ha := by
    change (a⁻¹ : GL (Fin 6) K).val.transpose * standardJ6 K * (a⁻¹ : GL (Fin 6) K).val = standardJ6 K
    have h1 : a.val.transpose * standardJ6 K * a.val = standardJ6 K := ha
    calc (a⁻¹ : GL (Fin 6) K).val.transpose * standardJ6 K * (a⁻¹ : GL (Fin 6) K).val
        = (a⁻¹ : GL (Fin 6) K).val.transpose * (a.val.transpose * standardJ6 K * a.val) *
            (a⁻¹ : GL (Fin 6) K).val := by rw [h1]
      _ = (a.val * (a⁻¹ : GL (Fin 6) K).val).transpose * standardJ6 K *
            (a.val * (a⁻¹ : GL (Fin 6) K).val) := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = standardJ6 K := by simp

/-- Special orthogonal group `SO_n(K, Q) = {g ∈ SL_n(K) | g^T Q g = Q}` for a symmetric matrix `Q`. -/
def SOSubgroup (K : Type*) [Field K] (n : ℕ) (Q : Matrix (Fin n) (Fin n) K) :
    Subgroup (GL (Fin n) K) where
  carrier := {g | Matrix.GeneralLinearGroup.det g = 1 ∧
                  (g : Matrix (Fin n) (Fin n) K).transpose * Q * g = Q}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    change (a.val * b.val).transpose * Q * (a.val * b.val) = Q
    rw [Matrix.transpose_mul]
    calc b.val.transpose * a.val.transpose * Q * (a.val * b.val)
        = b.val.transpose * (a.val.transpose * Q * a.val) * b.val := by simp [Matrix.mul_assoc]
      _ = b.val.transpose * Q * b.val := by rw [ha.2]
      _ = Q := hb.2
  inv_mem' {a} ha := by
    refine ⟨by simp [ha.1], ?_⟩
    change (a⁻¹ : GL (Fin n) K).val.transpose * Q * (a⁻¹ : GL (Fin n) K).val = Q
    calc (a⁻¹ : GL (Fin n) K).val.transpose * Q * (a⁻¹ : GL (Fin n) K).val
        = (a⁻¹ : GL (Fin n) K).val.transpose * (a.val.transpose * Q * a.val) *
            (a⁻¹ : GL (Fin n) K).val := by rw [ha.2]
      _ = (a.val * (a⁻¹ : GL (Fin n) K).val).transpose * Q *
            (a.val * (a⁻¹ : GL (Fin n) K).val) := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = Q := by simp


/-- Kronecker tensor product `GL_2(K) × GL_3(K) →* GL_6(K)` via `Fin 6 ≃ Fin 2 × Fin 3`
(giving `SL_2 ⊗ SL_3` and `SL_2 ⊗ SO_3` in (6.2)). -/
def fin6To23 (r : Fin 6) : Fin 2 × Fin 3 :=
  (⟨r.val / 3, by omega⟩, ⟨r.val % 3, by omega⟩)

def tensorMat23 {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun r c => A (fin6To23 r).1 (fin6To23 c).1 * B (fin6To23 r).2 (fin6To23 c).2

theorem tensorMat23_one {R : Type*} [CommRing R] :
    tensorMat23 (1 : Matrix (Fin 2) (Fin 2) R) (1 : Matrix (Fin 3) (Fin 3) R) = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [tensorMat23, fin6To23, Matrix.one_apply]

theorem tensorMat23_mul {R : Type*} [CommRing R]
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) (B₁ B₂ : Matrix (Fin 3) (Fin 3) R) :
    tensorMat23 (A₁ * A₂) (B₁ * B₂) = tensorMat23 A₁ B₁ * tensorMat23 A₂ B₂ := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [tensorMat23, fin6To23, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_six,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num <;> ring

def tensorGL2GL3 {K : Type*} [Field K] : GL (Fin 2) K × GL (Fin 3) K →* GL (Fin 6) K where
  toFun p :=
    ⟨tensorMat23 p.1.val p.2.val, tensorMat23 (p.1⁻¹ : GL (Fin 2) K).val (p.2⁻¹ : GL (Fin 3) K).val,
      by rw [← tensorMat23_mul]; simp [tensorMat23_one],
      by rw [← tensorMat23_mul]; simp [tensorMat23_one]⟩
  map_one' := by ext i j; simp [tensorMat23_one]
  map_mul' a b := by ext i j; simp [tensorMat23_mul]

/-- Conjugate-type predicate: two subgroups of `GL_n(K)` are conjugate in `GL_n(K)`. -/
def IsConjugateSubgroup {K : Type*} [Field K] {n : ℕ}
    (G₁ G₂ : Subgroup (GL (Fin n) K)) : Prop :=
  ∃ g : GL (Fin n) K, ∀ x, x ∈ G₁ ↔ g * x * g⁻¹ ∈ G₂

/-- The `SL_2 ⊗ SO_3` subgroup of `GL_6(K)` (with standard diagonal form `I_3` on `SO_3`). -/
def tensorSL2SO3Subgroup (K : Type*) [Field K] : Subgroup (GL (Fin 6) K) :=
  (SLSubgroup K 2 |>.prod (SOSubgroup K 3 1)).map tensorGL2GL3


end P102_1D.Monodromy
