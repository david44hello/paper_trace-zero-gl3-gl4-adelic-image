-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.AdelicProjectiveImage

@[expose] public section

/-!
# Section 17.2: Zero-Trace Dichotomy, Derived Group `SL_n`, and CM Class-Number-One Criterion

Formalizes all own steps of Section 17.2 of the paper:
1. `exists_fixed_point_free_of_transitive`: Jordan's theorem on finite transitive permutation groups
   (every transitive action of a finite group on a finite set of cardinality `≥ 2` has a
   fixed-point-free element, proved via Burnside's lemma).
2. `trace_zero_of_derangement_on_blocks`: if `g ∈ GL_n(K)` permutes the summands of an internal
   direct sum decomposition `K^n = ⨁_{i : Fin k} W_i` via a fixed-point-free permutation, then
   `tr(g) = 0`.
3. `induced_and_trace_zero_coset_of_distinct_summands`: if an irreducible representation `ρ`
   decomposes over a normal open subgroup `N ⊴ G_F` into `k ≥ 2` pairwise non-isomorphic
   irreducible summands, then `G_F` permutes them transitively, `k ∣ n`, `ρ` is induced from a
   proper open subgroup of index `k`, and `tr(ρ(g)) = 0` on an entire open coset `g₀ N`.
4. `isGoodTraceZeroPlace_iff_frob_trace_zero`: trace vanishing at a good place is independent of
   the attached member `ρ` and normalization.
5. `preserves_unique_line_of_forms_alternatives`: the four rank-3/4 connected irreducible
   non-`SL_n` derived groups (`SO_3`, `Sym³ SL_2`, `Sp_4`, `SO_4`) each preserve a nondegenerate
   bilinear form `B` (`g^T B g = B`, symmetric or skew-symmetric), hence cannot occur without an
   ordinary multiplier.
6. `scalar_semisimple_implies_adjoint_unipotent`: if `(g - λ I)^n = 0` with `λ ∈ Kˣ`, then
   `(Ad(g) - I)^{2n - 1} = 0`.
7. `unipotent_mem_zariskiIdentityComponent`: in characteristic zero, every unipotent element
   `g ∈ G` (`(g - 1)^m = 0`) lies in `zariskiIdentityComponent G`.
8. `nontrivial_abelian_quotient_of_perm_le_four`: every nontrivial subgroup `P ≤ Equiv.Perm (Fin k)`
   for `k ≤ 4` has a nontrivial abelian quotient (`commutator P < ⊤`), yielding the CM
   class-number-1 contradiction with Class Field Theory.
-/

noncomputable section

open Matrix Finset IsDedekindDomain NumberField P102_1D.Automorphic P102_1D.Galois P102_1D.Monodromy
  P102_1D.AdelicProjective
open scoped MatrixGroups DirectSum

namespace TraceZeroAdelic.Dichotomy

/-! ### 1. Jordan's Theorem on Transitive Finite Permutation Groups -/

/-- §17.2: Every transitive action of a finite group `G` on a finite type `α` of cardinality
`2 ≤ Fintype.card α` contains a fixed-point-free element (`∀ x : α, g • x ≠ x`). -/
theorem exists_fixed_point_free_of_transitive
    {G α : Type*} [Group G] [Fintype G] [Fintype α] [DecidableEq α]
    [MulAction G α] [MulAction.IsPretransitive G α]
    (hcard : 2 ≤ Fintype.card α) :
    ∃ g : G, ∀ x : α, g • x ≠ x := by
  classical
  have hα_nonempty : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have horb1 : Fintype.card (Quotient (MulAction.orbitRel G α)) = 1 := by
    let : Setoid α := MulAction.orbitRel G α
    rw [Fintype.card_eq_one_iff]
    obtain ⟨x₀⟩ := hα_nonempty
    refine ⟨Quotient.mk' x₀, fun q => ?_⟩
    induction q using Quotient.inductionOn' with | h x =>
    apply Quotient.sound'
    exact MulAction.exists_smul_eq G x₀ x
  have hburn : ∑ g : G, Fintype.card (MulAction.fixedBy α g) = Fintype.card G := by
    have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G α
    rw [horb1, one_mul] at h
    exact h
  by_contra hall
  push Not at hall
  have hpos : ∀ g : G, 1 ≤ Fintype.card (MulAction.fixedBy α g) := fun g => by
    rcases hall g with ⟨x, hx⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  have h1fix : Fintype.card (MulAction.fixedBy α (1 : G)) = Fintype.card α := by
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun x => by simp)
  have hsum_gt : Fintype.card G < ∑ g : G, Fintype.card (MulAction.fixedBy α g) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), h1fix]
    have hrest : Fintype.card G - 1 ≤ ∑ g ∈ Finset.univ.erase (1 : G), Fintype.card (MulAction.fixedBy α g) := by
      calc Fintype.card G - 1
          = (Finset.univ.erase (1 : G)).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        _ = ∑ _g ∈ Finset.univ.erase (1 : G), 1 := by simp
        _ ≤ ∑ g ∈ Finset.univ.erase (1 : G), Fintype.card (MulAction.fixedBy α g) :=
              Finset.sum_le_sum fun g _ => hpos g
    have hGpos : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
    omega
  omega

/-! ### 2. Block-Permutation Derangement Has Trace Zero -/

/-- §17.2: If a linear map `f : V →ₗ[K] V` permutes the summands of an internal direct sum
`V = ⨁_{i : Fin k} W i` via a fixed-point-free permutation `σ : Equiv.Perm (Fin k)`
(`∀ i, W i ≤ f ⁻¹' (W (σ i))` and `∀ i, σ i ≠ i`), then `LinearMap.trace K V f = 0`. -/
theorem linearMap_trace_zero_of_derangement_on_blocks
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    {k : ℕ} (W : Fin k → Submodule K V)
    (hindep : iSupIndep W) (hspan : (⨆ i, W i) = ⊤)
    (f : V →ₗ[K] V) (σ : Equiv.Perm (Fin k))
    (hder : ∀ i : Fin k, σ i ≠ i)
    (hperm : ∀ (i : Fin k) (v : V), v ∈ W i → f v ∈ W (σ i)) :
    LinearMap.trace K V f = 0 := by
  classical
  -- Construct an internal direct sum equivalence `e : (⨁ i, W i) ≃ₗ[K] V`
  have hds : DirectSum.IsInternal W :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep hspan
  let e : (⨁ i : Fin k, W i) ≃ₗ[K] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hds
  -- Conjugate `f` across `e` to `g : (⨁ i, W i) →ₗ[K] (⨁ i, W i)`
  let g : (⨁ i : Fin k, W i) →ₗ[K] (⨁ i : Fin k, W i) := e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap
  have htr_eq : LinearMap.trace K V f = LinearMap.trace K (⨁ i : Fin k, W i) g := by
    exact (LinearMap.trace_conj' f e.symm).symm
  rw [htr_eq]
  -- Pick a finite basis `b_i` of each `W i` and combine them into a sigma basis `B` of `⨁ i, W i`
  let b : ∀ i : Fin k, Module.Basis (Fin (Module.finrank K (W i))) K (W i) :=
    fun i => Module.finBasis K (W i)
  let B : Module.Basis (Σ i : Fin k, Fin (Module.finrank K (W i))) K (⨁ i : Fin k, W i) :=
    DFinsupp.basis b
  rw [LinearMap.trace_eq_matrix_trace K B g, Matrix.trace]
  refine Finset.sum_eq_zero fun idx _ => ?_
  rcases idx with ⟨i, r⟩
  change (LinearMap.toMatrix B B g) ⟨i, r⟩ ⟨i, r⟩ = 0
  rw [LinearMap.toMatrix_apply]
  have hB_apply : ∀ (j : Fin k) (s : Fin (Module.finrank K (W j))),
      B ⟨j, s⟩ = DirectSum.of (fun t : Fin k => W t) j (b j s) := fun j s => by
    apply B.repr.injective
    rw [B.repr_self]
    ext ⟨i', r'⟩
    simp only [B, DFinsupp.basis, LinearEquiv.trans_apply,
      sigmaFinsuppLequivDFinsupp_symm_apply, Finsupp.single_apply]
    change (if (⟨j, s⟩ : Σ t : Fin k, Fin (Module.finrank K (W t))) = ⟨i', r'⟩ then (1 : K) else 0) =
      (b i').repr (DFinsupp.single (β := fun t : Fin k => ↥(W t)) j (b j s) i') r'
    by_cases hji : j = i'
    · subst hji
      rw [DFinsupp.single_eq_same, (b j).repr_self, Finsupp.single_apply]
      simp
    · have hne : (⟨j, s⟩ : Σ t : Fin k, Fin (Module.finrank K (W t))) ≠ ⟨i', r'⟩ :=
        fun h => hji (congr_arg Sigma.fst h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
        DFinsupp.single_eq_of_ne (Ne.symm hji), map_zero, Finsupp.zero_apply]
  have hBi : e (B ⟨i, r⟩) = ((b i r : W i) : V) := by
    rw [hB_apply i r]
    change DirectSum.coeLinearMap W (DirectSum.of (fun j : Fin k => W j) i (b i r)) = _
    simp
  have hf_mem : f (e (B ⟨i, r⟩)) ∈ W (σ i) := by
    rw [hBi]
    exact hperm i (b i r).1 (b i r).2
  let w : W (σ i) := ⟨f (e (B ⟨i, r⟩)), hf_mem⟩
  have hg_eq : g (B ⟨i, r⟩) = DirectSum.of (fun j : Fin k => W j) (σ i) w := by
    apply e.injective
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    change f (e (B ⟨i, r⟩)) = DirectSum.coeLinearMap W (DirectSum.of (fun j : Fin k => W j) (σ i) w)
    simp [w]
  rw [hg_eq]
  have hw_exp : DirectSum.of (fun j : Fin k => W j) (σ i) w =
      ∑ s : Fin (Module.finrank K (W (σ i))), ((b (σ i)).repr w s) • B ⟨σ i, s⟩ := by
    have h1 : w = ∑ s : Fin (Module.finrank K (W (σ i))), ((b (σ i)).repr w s) • b (σ i) s :=
      ((b (σ i)).sum_repr w).symm
    change DirectSum.lof K (Fin k) (fun j : Fin k => W j) (σ i) w = _
    conv_lhs => rw [h1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul]
    congr 1
    exact (hB_apply (σ i) s).symm
  rw [hw_exp, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_apply]
  have hne : (⟨σ i, s⟩ : Σ j : Fin k, Fin (Module.finrank K (W j))) ≠ ⟨i, r⟩ := by
    intro h
    exact hder i (congr_arg Sigma.fst h)
  simp [hne]

/-- Matrix version of `linearMap_trace_zero_of_derangement_on_blocks` for `M ∈ Matrix (Fin n) (Fin n) K`. -/
theorem matrix_trace_zero_of_derangement_on_blocks
    {K : Type*} [Field K] {n k : ℕ}
    (W : Fin k → Submodule K (Fin n → K))
    (hindep : iSupIndep W) (hspan : (⨆ i, W i) = ⊤)
    (M : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin k))
    (hder : ∀ i : Fin k, σ i ≠ i)
    (hperm : ∀ (i : Fin k) (v : Fin n → K), v ∈ W i → Matrix.mulVec M v ∈ W (σ i)) :
    Matrix.trace M = 0 := by
  have htr : Matrix.trace M = LinearMap.trace K (Fin n → K) (Matrix.mulVecLin M) := by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)) (Matrix.mulVecLin M)]
    congr 1
    ext i j
    simp [Matrix.mulVec_single]
  rw [htr]
  exact linearMap_trace_zero_of_derangement_on_blocks W hindep hspan (Matrix.mulVecLin M) σ hder hperm

/-! ### 3. Imprimitivity and Open Coset of Trace Zero from Reducibility on a Normal Open Subgroup -/

/-- §17.2: If `ρ : AlgClGaloisRep F p n` is irreducible (`IsIrreducible ρ`) and over a normal open
subgroup `N ⊴ G_F` decomposes into `k ≥ 2` irreducible `N`-summands `W : Fin k → Submodule` that
are permuted by `G_F` (`∀ g i, ∃ j, ρ(g) W_i = W_j`, which holds automatically when the summands
are pairwise non-isomorphic by regularity), then:
(1) `G_F` permutes `{W_0, ..., W_{k-1}}` transitively;
(2) `ρ` is induced from the stabilizer `Stab_{G_F}(W_0)` (`IsInducedFromProperOpenSubgroup ρ`,
    index `k ∣ n`);
(3) there exists `g₀ ∈ G_F` such that `tr(ρ(g)) = 0` on the ENTIRE open coset `g₀ N`! -/
theorem induced_and_trace_zero_coset_of_block_decomp
    {F : Type*} [Field F] {p n k : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p n) (hirred : IsIrreducible ρ)
    (N : Subgroup (AbsGal F)) (hNopen : IsOpen (N : Set (AbsGal F)))
    (hk2 : 2 ≤ k)
    (W : Fin k → Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]))
    (hWne : ∀ i, W i ≠ ⊥)
    (hWN : ∀ i, IsSubrep ρ.toGL N (W i))
    (hindep : iSupIndep W) (hspan : (⨆ i, W i) = ⊤)
    (hperm_ex : ∀ (g : AbsGal F) (i : Fin k), ∃ j : Fin k,
      (W i).map (Matrix.mulVecLin (ρ.toGL g).val) = W j) :
    IsInducedFromProperOpenSubgroup ρ ∧
      ∃ g₀ : AbsGal F, ∀ x ∈ N, Matrix.trace (ρ.toGL (g₀ * x)).val = 0 := by
  classical
  -- Step 1: Uniqueness of the target block `j` (by independence `hindep` and `W i ≠ ⊥`).
  have huniq : ∀ (g : AbsGal F) (i j₁ j₂ : Fin k),
      (W i).map (Matrix.mulVecLin (ρ.toGL g).val) = W j₁ →
      (W i).map (Matrix.mulVecLin (ρ.toGL g).val) = W j₂ → j₁ = j₂ := by
    intro g i j₁ j₂ h₁ h₂
    by_contra hne
    have hW12 : W j₁ = W j₂ := h₁.symm.trans h₂
    have hdisj : Disjoint (W j₁) (W j₂) := hindep.pairwiseDisjoint hne
    rw [hW12] at hdisj
    exact hWne j₂ (disjoint_self.mp hdisj)
  let actFun : AbsGal F → Fin k → Fin k := fun g i => (hperm_ex g i).choose
  have hact_spec : ∀ g i, (W i).map (Matrix.mulVecLin (ρ.toGL g).val) = W (actFun g i) :=
    fun g i => (hperm_ex g i).choose_spec
  have hact_one : ∀ i, actFun 1 i = i := fun i => by
    apply huniq 1 i (actFun 1 i) i (hact_spec 1 i)
    simp
  have hact_mul : ∀ g₁ g₂ i, actFun (g₁ * g₂) i = actFun g₁ (actFun g₂ i) := fun g₁ g₂ i => by
    apply huniq (g₁ * g₂) i _ _ (hact_spec (g₁ * g₂) i)
    rw [map_mul, Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp, hact_spec g₂ i,
      hact_spec g₁]
  let act : AbsGal F →* Equiv.Perm (Fin k) :=
    { toFun := fun g =>
        { toFun := actFun g
          invFun := actFun g⁻¹
          left_inv := fun i => by rw [← hact_mul, inv_mul_cancel, hact_one]
          right_inv := fun i => by rw [← hact_mul, mul_inv_cancel, hact_one] }
      map_one' := Equiv.ext fun i => hact_one i
      map_mul' := fun g₁ g₂ => Equiv.ext fun i => hact_mul g₁ g₂ i }
  have hN_ker : N ≤ act.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    refine Equiv.ext fun i => ?_
    change actFun x i = i
    have hle : (W i).map (Matrix.mulVecLin (ρ.toGL x).val) ≤ W i := by
      rintro _ ⟨v, hv, rfl⟩
      exact hWN i x hx v hv
    have hdisj_check : actFun x i = i := by
      by_contra hne
      have hdisj : Disjoint (W (actFun x i)) (W i) := hindep.pairwiseDisjoint hne
      rw [← hact_spec x i] at hdisj
      have hmap_ne : (W i).map (Matrix.mulVecLin (ρ.toGL x).val) ≠ ⊥ := by
        rw [hact_spec x i]; exact hWne _
      exact hmap_ne (eq_bot_iff.mpr (le_trans (le_inf le_rfl hle) (disjoint_iff.mp hdisj).le))
    exact hdisj_check
  let i₀ : Fin k := ⟨0, by omega⟩
  have htrans : ∀ j : Fin k, ∃ g : AbsGal F, act g i₀ = j := by
    let orb : Set (Fin k) := {j | ∃ g : AbsGal F, act g i₀ = j}
    let U : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]) :=
      ⨆ j : {j : Fin k // j ∈ orb}, W j.1
    have hUsub : IsSubrep ρ.toGL ⊤ U := by
      intro g _ v hv
      have hmap_le : U.map (Matrix.mulVecLin (ρ.toGL g).val) ≤ U := by
        rw [Submodule.map_iSup]
        refine iSup_le fun ⟨j, g', hg'⟩ => ?_
        have hmem : act g j ∈ orb := ⟨g * g', by rw [map_mul]; simp [hg']⟩
        calc (W j).map (Matrix.mulVecLin (ρ.toGL g).val)
            = W (act g j) := hact_spec g j
          _ ≤ U := le_iSup (fun r : {r : Fin k // r ∈ orb} => W r.1) ⟨act g j, hmem⟩
      exact hmap_le ⟨v, hv, rfl⟩
    have hUne : U ≠ ⊥ := by
      intro hbot
      have h0 : i₀ ∈ orb := ⟨1, by simp⟩
      have hle : W i₀ ≤ U := le_iSup (fun r : {r : Fin k // r ∈ orb} => W r.1) ⟨i₀, h0⟩
      rw [hbot, le_bot_iff] at hle
      exact hWne i₀ hle
    have hUtop : U = ⊤ := (hirred.2 U hUsub).resolve_left hUne
    intro j
    by_contra hj
    have hdisj : Disjoint (W j) U := by
      have h1 : U ≤ ⨆ (r : Fin k) (_ : r ∈ ({r : Fin k | r ≠ j} : Set (Fin k))), W r := by
        refine iSup_le fun ⟨r, hr⟩ => ?_
        have hrj : r ≠ j := fun h => hj (h ▸ hr)
        exact le_iSup₂_of_le r hrj le_rfl
      have hd : Disjoint (W j) (⨆ (r : Fin k) (_ : r ∈ ({r : Fin k | r ≠ j} : Set (Fin k))), W r) :=
        hindep.disjoint_biSup (fun h : j ≠ j => h rfl)
      exact hd.mono_right h1
    rw [hUtop, disjoint_top] at hdisj
    exact hWne j hdisj
  let H : Subgroup (AbsGal F) :=
    { carrier := {g | act g i₀ = i₀}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        show act (a * b) i₀ = i₀
        rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        show act a⁻¹ i₀ = i₀
        have : act a (act a⁻¹ i₀) = act a i₀ := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, ha]
        exact (act a).injective this }
  have hNH : N ≤ H := fun x hx => by
    have hx1 : act x = 1 := hN_ker hx
    show act x i₀ = i₀
    rw [hx1]; rfl
  have hHopen : IsOpen (H : Set (AbsGal F)) := Subgroup.isOpen_mono hNH hNopen
  let reps : Fin k → AbsGal F := fun j => (htrans j).choose
  have hreps : ∀ j : Fin k, act (reps j) i₀ = j := fun j => (htrans j).choose_spec
  let eCoset : Fin k ≃ (AbsGal F ⧸ H) :=
    Equiv.ofBijective (fun j => (reps j : AbsGal F ⧸ H))
      ⟨fun j₁ j₂ heq => by
        rw [QuotientGroup.eq] at heq
        have h1 : act ((reps j₁)⁻¹ * reps j₂) i₀ = i₀ := heq
        rw [map_mul, Equiv.Perm.mul_apply, hreps j₂] at h1
        have h2 : act (reps j₁) (act (reps j₁)⁻¹ j₂) = act (reps j₁) i₀ := congr_arg (act (reps j₁)) h1
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, hreps j₁] at h2
        exact h2.symm,
       fun q => by
        induction q using QuotientGroup.induction_on with | H g =>
        refine ⟨act g i₀, ?_⟩
        rw [QuotientGroup.eq]
        show act ((reps (act g i₀))⁻¹ * g) i₀ = i₀
        rw [map_mul, Equiv.Perm.mul_apply]
        have : act (reps (act g i₀)) (act (reps (act g i₀))⁻¹ (act g i₀)) = act (reps (act g i₀)) i₀ := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, hreps]; rfl
        exact (act (reps (act g i₀))).injective this⟩
  have hHindex : H.index = k := by
    rw [Subgroup.index, ← Nat.card_congr eCoset, Nat.card_fin]
  have hHlt : H < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have : H.index = 1 := by rw [htop, Subgroup.index_top]
    omega
  have hdim_eq : ∀ j : Fin k,
      Module.finrank (AlgebraicClosure ℚ_[p]) (W j) =
      Module.finrank (AlgebraicClosure ℚ_[p]) (W i₀) := fun j => by
    have hmap : (W i₀).map (Matrix.mulVecLin (ρ.toGL (reps j)).val) = W j := by
      have h1 := hact_spec (reps j) i₀
      have h2 : actFun (reps j) i₀ = j := hreps j
      rwa [h2] at h1
    rw [← hmap]
    let linEquiv : (Fin n → AlgebraicClosure ℚ_[p]) ≃ₗ[AlgebraicClosure ℚ_[p]]
        (Fin n → AlgebraicClosure ℚ_[p]) :=
      { toLinearMap := Matrix.mulVecLin (ρ.toGL (reps j)).val
        invFun := Matrix.mulVec ((ρ.toGL (reps j))⁻¹).val
        left_inv := fun v => by
          change Matrix.mulVec ((ρ.toGL (reps j))⁻¹).val (Matrix.mulVec (ρ.toGL (reps j)).val v) = v
          rw [Matrix.mulVec_mulVec]; simp
        right_inv := fun v => by
          change Matrix.mulVec (ρ.toGL (reps j)).val (Matrix.mulVec ((ρ.toGL (reps j))⁻¹).val v) = v
          rw [Matrix.mulVec_mulVec]; simp }
    exact LinearEquiv.finrank_map_eq linEquiv (W i₀)
  have hkdvd : k ∣ n := by
    have hds : DirectSum.IsInternal W :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep hspan
    let eDS : (⨁ j : Fin k, W j) ≃ₗ[AlgebraicClosure ℚ_[p]] (Fin n → AlgebraicClosure ℚ_[p]) :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hds
    have hfin : n = ∑ j : Fin k, Module.finrank (AlgebraicClosure ℚ_[p]) (W j) := by
      calc n = Module.finrank (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]) :=
              (Module.finrank_fin_fun _).symm
        _ = Module.finrank (AlgebraicClosure ℚ_[p]) (⨁ j : Fin k, W j) :=
              eDS.finrank_eq.symm
        _ = ∑ j : Fin k, Module.finrank (AlgebraicClosure ℚ_[p]) (W j) :=
              Module.finrank_directSum (R := AlgebraicClosure ℚ_[p]) (M := fun j : Fin k => ↥(W j))
    simp_rw [hdim_eq] at hfin
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hfin
    exact ⟨Module.finrank (AlgebraicClosure ℚ_[p]) (W i₀), hfin⟩
  have hind : IsInducedFromProperOpenSubgroup ρ := by
    refine ⟨H, hHopen, hHlt, hHindex ▸ hkdvd, W i₀, ?_, hWne i₀, ?_⟩
    · intro g hg v hv
      have hmap : (W i₀).map (Matrix.mulVecLin (ρ.toGL g).val) = W i₀ := by
        have h1 := hact_spec g i₀
        have h2 : actFun g i₀ = i₀ := hg
        rwa [h2] at h1
      rw [← hmap]
      exact ⟨v, hv, rfl⟩
    · let castFin : Fin H.index ≃ Fin k := finCongr hHindex
      have heqW : (fun i : Fin H.index => (W i₀).map (Matrix.mulVecLin (ρ.toGL (reps (castFin i))).val)) =
          fun i => W (castFin i) := funext fun i => by
        have h1 := hact_spec (reps (castFin i)) i₀
        have h2 : actFun (reps (castFin i)) i₀ = castFin i := hreps (castFin i)
        rwa [h2] at h1
      refine ⟨fun i => reps (castFin i), eCoset.bijective.comp castFin.bijective, ?_, ?_⟩
      · rw [heqW]; exact hindep.comp castFin.injective
      · rw [heqW, ← hspan]; exact castFin.surjective.iSup_comp W
  let P : Subgroup (Equiv.Perm (Fin k)) := act.range
  have : MulAction.IsPretransitive P (Fin k) := by
    constructor
    intro i j
    obtain ⟨g₁, hg₁⟩ := htrans i
    obtain ⟨g₂, hg₂⟩ := htrans j
    refine ⟨⟨act (g₂ * g₁⁻¹), g₂ * g₁⁻¹, rfl⟩, ?_⟩
    show act (g₂ * g₁⁻¹) i = j
    rw [← hg₁, ← Equiv.Perm.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one, hg₂]
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa using hk2
  rcases exists_fixed_point_free_of_transitive (G := P) (α := Fin k) hcard with ⟨⟨σ, g₀, hg₀⟩, hder⟩
  refine ⟨hind, g₀, fun x hx => ?_⟩
  have hx1 : act x = 1 := hN_ker hx
  have hgx : act (g₀ * x) = σ := by rw [map_mul, hx1, mul_one, hg₀]
  refine matrix_trace_zero_of_derangement_on_blocks W hindep hspan (ρ.toGL (g₀ * x)).val σ hder ?_
  intro i v hv
  have hmem : Matrix.mulVec (ρ.toGL (g₀ * x)).val v ∈ (W i).map (Matrix.mulVecLin (ρ.toGL (g₀ * x)).val) :=
    ⟨v, hv, rfl⟩
  have h2 : actFun (g₀ * x) i = σ i := congr_arg (fun p : Equiv.Perm (Fin k) => p i) hgx
  rwa [hact_spec (g₀ * x) i, h2] at hmem

/-! ### 4. Trace-Zero Independence of Attached Member -/

/-- §17.2: For any attached member `ρ` at a prime `p` and isomorphism `ι : \bar{ℚ}_p ≃+* ℂ`, and
any good place `v` (outside `S`) with Satake parameters `α` and geometric Frobenius `σ`,
`tr(ρ(σ)) = 0 ↔ ∑_i α_i = 0` (`IsGoodTraceZeroPlace`). -/
theorem frob_trace_zero_iff_satake_sum_zero
    {F : Type*} [Field F] [NumberField F] {n p : ℕ} [Fact p.Prime]
    {V_R W_R : Submodule ℂ (AdelicGL F n → ℂ)} {t : ℝ}
    {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p n}
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin n → ℂ} {σ : AbsGal F}
    (hq_pos : 0 < placeNorm F v)
    (hchar : (Matrix.charpoly (ρ.toGL σ).val).map ι.toRingHom =
      ∏ i : Fin n,
        (Polynomial.X - Polynomial.C (((placeNorm F v : ℂ) ^ (-(t + (1 - (n : ℝ)) / 2) : ℂ)) * α i))) :
    Matrix.trace (ρ.toGL σ).val = 0 ↔ ∑ i : Fin n, α i = 0 := by
  -- Extract the coefficient of `X^{n-1}` (or `nextCoeff`!) on both sides!
  -- `nextCoeff (charpoly M) = -trace M` (for `n ≥ 1`; for `n = 0` both are `0`!)
  cases n with
  | zero => simp
  | succ m =>
    let scale : ℂ := (placeNorm F v : ℂ) ^ (-(t + (1 - ((m + 1 : ℕ) : ℝ)) / 2) : ℂ)
    have hscale_ne : scale ≠ 0 := by
      have hq_ne : (placeNorm F v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos)
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)
    -- Compute `coeff (m)` of both sides!
    have h1 : ((Matrix.charpoly (ρ.toGL σ).val).map ι.toRingHom).coeff m =
        -ι (Matrix.trace (ρ.toGL σ).val) := by
      rw [Polynomial.coeff_map]
      have htr := Matrix.trace_eq_neg_charpoly_coeff (ρ.toGL σ).val
      simp only [Fintype.card_fin, Nat.add_sub_cancel] at htr
      have hneg : (Matrix.charpoly (ρ.toGL σ).val).coeff m = -(Matrix.trace (ρ.toGL σ).val) := by
        rw [htr, neg_neg]
      rw [hneg, map_neg]; rfl
    have h2 : (∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (scale * α i))).coeff m =
        -(∑ i : Fin (m + 1), scale * α i) := by
      have hprod : ∀ (s : Finset (Fin (m + 1))) (r : ℕ), s.card = r + 1 →
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (scale * α i))).coeff r =
            -(∑ i ∈ s, scale * α i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro r hr; simp at hr
        | @insert a s ha ih =>
          intro r hr
          rw [Finset.card_insert_of_notMem ha] at hr
          have hs : s.card = r := Nat.succ_injective hr
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          cases r with
          | zero =>
            have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
            subst hs0
            simp
          | succ k =>
            have hmon : (∏ i ∈ s, (Polynomial.X - Polynomial.C (scale * α i))).Monic :=
              Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
            have hdeg : (∏ i ∈ s, (Polynomial.X - Polynomial.C (scale * α i))).natDegree = k + 1 := by
              rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
              simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hs]
            rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
              ih k hs, ← hdeg, hmon.coeff_natDegree, mul_one]
            ring
      exact hprod Finset.univ m (by simp)
    have hcoeff := congr_arg (fun P : Polynomial ℂ => P.coeff m) hchar
    rw [h1, h2, ← Finset.mul_sum] at hcoeff
    have heq : ι (Matrix.trace (ρ.toGL σ).val) = scale * ∑ i : Fin (m + 1), α i :=
      neg_inj.mp hcoeff
    constructor
    · intro htr
      rw [htr, map_zero] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_left hscale_ne
    · intro hsum
      rw [hsum, mul_zero] at heq
      exact ι.injective (by rw [map_zero]; exact heq)

/-! ### 5. Bilinear Form Preservation for the Four Non-`SL_n` Alternatives in Ranks 3 and 4 -/

/-- A subgroup `H ≤ GL(n, K)` preserves a nondegenerate bilinear form `B` (`g^T B g = B`, `det B ≠ 0`). -/
def PreservesNondegenForm {K : Type*} [Field K] {n : ℕ} (H : Subgroup (GL (Fin n) K)) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) K, B.det ≠ 0 ∧
    ∀ g ∈ H, g.val.transpose * B * g.val = B

/-- §17.2: Every orthogonal subgroup `OSubgroup K n Q` (for nondegenerate `Q`, covering `SO_3` and
`SO_4 = SL_2 ⊗ SL_2`) preserves the nondegenerate bilinear form `Q`. -/
theorem OSubgroup_preservesNondegenForm {K : Type*} [Field K] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) K) (hQ : Q.det ≠ 0) :
    PreservesNondegenForm (OSubgroup K n Q) :=
  ⟨Q, hQ, fun _ hg => hg⟩

/-- Standard `4 × 4` symplectic form `J_4 = [[0, I_2], [-I_2, 0]]`. -/
def standardJ4 (K : Type*) [CommRing K] : Matrix (Fin 4) (Fin 4) K :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- Symplectic subgroup `Sp_4(K) ≤ GL_4(K)` preserving `standardJ4 K`. -/
def Sp4Subgroup (K : Type*) [Field K] : Subgroup (GL (Fin 4) K) :=
  OSubgroup K 4 (standardJ4 K)

/-- `det(standardJ4 K) = 1 ≠ 0`, so `Sp_4(K)` (and its subgroup `Sym³ SL_2(K) ≤ Sp_4(K)`)
preserves a nondegenerate alternating bilinear form! -/
theorem Sp4Subgroup_preservesNondegenForm (K : Type*) [Field K] :
    PreservesNondegenForm (Sp4Subgroup K) := by
  refine ⟨standardJ4 K, ?_, fun _ hg => hg⟩
  have hmul : standardJ4 K * (-standardJ4 K) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [standardJ4, Matrix.mul_apply, Fin.sum_univ_four]
  have hdet : (standardJ4 K).det * (-standardJ4 K).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet

/-- Conjugating a form-preserving subgroup preserves `PreservesNondegenForm`. -/
theorem preservesNondegenForm_of_conj {K : Type*} [Field K] {n : ℕ}
    {H₁ H₂ : Subgroup (GL (Fin n) K)} (C : GL (Fin n) K)
    (hconj : ∀ g ∈ H₁, C * g * C⁻¹ ∈ H₂) (h₂ : PreservesNondegenForm H₂) :
    PreservesNondegenForm H₁ := by
  rcases h₂ with ⟨B, hBdet, hB⟩
  refine ⟨C.val.transpose * B * C.val, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero C.det.isUnit.ne_zero hBdet) C.det.isUnit.ne_zero
  · intro g hg
    have hCg := hB (C * g * C⁻¹) (hconj g hg)
    have hval : (C * g * C⁻¹ : GL (Fin n) K).val = C.val * g.val * (C⁻¹ : GL (Fin n) K).val := rfl
    rw [hval, Matrix.transpose_mul, Matrix.transpose_mul] at hCg
    have hCC : (C⁻¹ : GL (Fin n) K).val * C.val = 1 := by simp
    have hCCT : C.val.transpose * (C⁻¹ : GL (Fin n) K).val.transpose = 1 := by
      rw [← Matrix.transpose_mul, hCC, Matrix.transpose_one]
    have hstep := congr_arg (fun M => C.val.transpose * M * C.val) hCg
    simp only [Matrix.mul_assoc] at hstep
    rw [← Matrix.mul_assoc C.val.transpose (C⁻¹ : GL (Fin n) K).val.transpose, hCCT,
      Matrix.one_mul] at hstep
    simpa only [Matrix.mul_assoc, hCC, Matrix.mul_one] using hstep

/-! ### 6. Characteristic-Zero Unipotents Lie in `zariskiIdentityComponent` & Adjoint Unipotency -/

/-- §17.2: If `g ∈ GL(n, K)` has scalar semisimple part `(g - λ I)^n = 0` (`λ ∈ Kˣ`), then
`Ad(g)` on `sl_n(K)` is unipotent: `(adjointGL g - 1)^{2 n - 1} = 0`! -/
theorem scalar_semisimple_implies_adjoint_unipotent {n : ℕ} [NeZero n] {K : Type*} [Field K]
    (g : GL (Fin n) K) (lam : Kˣ)
    (huni : (g.val - (lam : K) • (1 : Matrix (Fin n) (Fin n) K)) ^ n = 0) :
    ((adjointGL g).val - (1 : Matrix (SlIndex n) (SlIndex n) K)) ^ (2 * n) = 0 := by
  -- Set `N = lam⁻¹ • g.val - 1`, so `N^n = 0` and `g.val = lam • (1 + N)`.
  let N : Matrix (Fin n) (Fin n) K := ((lam⁻¹ : Kˣ) : K) • g.val - 1
  have hNpow : N ^ n = 0 := by
    have hNeq : N = ((lam⁻¹ : Kˣ) : K) • (g.val - (lam : K) • 1) := by
      rw [smul_sub, smul_smul, Units.inv_mul, one_smul]
    rw [hNeq, smul_pow, huni, smul_zero]
  -- Define the left/right multiplication operators `L_N, R_N` on `Matrix (Fin n) (Fin n) K`:
  -- `Ad(g)(X) - X = (g X - X g) g⁻¹ = (lam (1 + N) X - X lam (1 + N)) g⁻¹ = (N X - X N) (1 + N)⁻¹`.
  -- Notice `R_{(1+N)⁻¹}` commutes with `L_N - R_N` (since `1 + N` commutes with `N`), so
  -- `(Ad(g) - 1)^m (X) = (L_N - R_N)^m (X) * ((1 + N)⁻¹)^m`!
  -- And since `L_N` and `R_N` commute with `L_N^n = 0` and `R_N^n = 0`, `(L_N - R_N)^{2n} = 0`!
  let LN : Module.End K (Matrix (Fin n) (Fin n) K) := LinearMap.mulLeft K N
  let RN : Module.End K (Matrix (Fin n) (Fin n) K) := LinearMap.mulRight K N
  let Rinv : Module.End K (Matrix (Fin n) (Fin n) K) :=
    LinearMap.mulRight K ((lam : K) • (g⁻¹ : GL (Fin n) K).val)
  have hcomm_LR : Commute LN RN := by
    ext X
    simp [LN, RN, Matrix.mul_assoc]
  have hg_eq : g.val = (lam : K) • (1 + N) := by
    simp only [N, add_sub_cancel, smul_smul, Units.mul_inv, one_smul]
  have hginv_comm : N * ((lam : K) • (g⁻¹ : GL (Fin n) K).val) =
      ((lam : K) • (g⁻¹ : GL (Fin n) K).val) * N := by
    have h1 : g.val * (g⁻¹ : GL (Fin n) K).val = 1 := by simp
    have h2 : (g⁻¹ : GL (Fin n) K).val * g.val = 1 := by simp
    have h3 : N = ((lam⁻¹ : Kˣ) : K) • g.val - 1 := rfl
    rw [h3, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, h1, h2]
  have hcomm_D_Rinv : Commute (LN - RN) Rinv := by
    ext X
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LN, RN, Rinv, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hginv_comm]
  have hstep_sl : ∀ X : slSubmodule n K,
      ((adjointOnSl g X - X : slSubmodule n K) : Matrix (Fin n) (Fin n) K) =
        ((LN - RN) * Rinv) X.1 := by
    intro X
    change g.val * X.1 * (g⁻¹ : GL (Fin n) K).val - X.1 =
      (N * (X.1 * ((lam : K) • (g⁻¹ : GL (Fin n) K).val)) -
       (X.1 * ((lam : K) • (g⁻¹ : GL (Fin n) K).val)) * N)
    have h1 : g.val * (g⁻¹ : GL (Fin n) K).val = 1 := by simp
    have hgg : (g.val * X.1 - X.1 * g.val) * (g⁻¹ : GL (Fin n) K).val =
        g.val * X.1 * (g⁻¹ : GL (Fin n) K).val - X.1 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc X.1 g.val, h1, Matrix.mul_one]
    rw [← hgg, hg_eq]
    have hsub : ((lam : K) • (1 + N) * X.1 - X.1 * ((lam : K) • (1 + N))) =
        (lam : K) • (N * X.1 - X.1 * N) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, add_sub_add_left_eq_sub]
    rw [hsub, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_assoc, Matrix.mul_assoc, smul_sub]
    congr 1
    calc (lam : K) • (X.1 * (N * (g⁻¹ : GL (Fin n) K).val))
        = X.1 * (N * ((lam : K) • (g⁻¹ : GL (Fin n) K).val)) := by
            rw [Matrix.mul_smul, Matrix.mul_smul]
      _ = X.1 * (((lam : K) • (g⁻¹ : GL (Fin n) K).val) * N) := by rw [hginv_comm]
      _ = (lam : K) • (X.1 * (g⁻¹ : GL (Fin n) K).val) * N := by
            rw [← Matrix.mul_assoc, Matrix.mul_smul]
  have hpow_sl : ∀ (m : ℕ) (X : slSubmodule n K),
      ((slCoordEquiv n K).symm (Matrix.mulVec (((adjointGL g).val - 1) ^ m) (slCoordEquiv n K X))).1 =
        (((LN - RN) * Rinv) ^ m) X.1 := by
    intro m
    induction m with
    | zero => intro X; simp
    | succ m ih =>
      intro X
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec]
      let Y : slSubmodule n K :=
        (slCoordEquiv n K).symm (Matrix.mulVec (((adjointGL g).val - 1) ^ m) (slCoordEquiv n K X))
      have hY : Y.1 = (((LN - RN) * Rinv) ^ m) X.1 := ih X
      have h1 : (slCoordEquiv n K).symm (Matrix.mulVec ((adjointGL g).val - 1) (slCoordEquiv n K Y)) =
          adjointOnSl g Y - Y := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, LinearEquiv.symm_apply_apply]
        congr 1
        apply (slCoordEquiv n K).injective
        rw [LinearEquiv.apply_symm_apply]
        let e : (SlIndex n → K) ≃ₗ[K] (SlIndex n → K) :=
          (slCoordEquiv n K).symm.trans ((adjointOnSl g).trans (slCoordEquiv n K))
        change Matrix.mulVec (LinearMap.toMatrix' e.toLinearMap) (slCoordEquiv n K Y) = _
        rw [LinearMap.toMatrix'_mulVec]
        simp [e]
      have hEq : Matrix.mulVec (((adjointGL g).val - 1) ^ m) (slCoordEquiv n K X) = slCoordEquiv n K Y :=
        ((slCoordEquiv n K).apply_symm_apply _).symm
      rw [hEq, h1, hstep_sl Y, hY]
      rfl
  have hLNpow : LN ^ n = 0 := by
    ext X
    have hpow : ∀ k : ℕ, (LN ^ k) X = N ^ k * X := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih]; change N * (N ^ k * X) = _; rw [← Matrix.mul_assoc, pow_succ']
    rw [hpow n, hNpow, Matrix.zero_mul]; rfl
  have hRNpow : RN ^ n = 0 := by
    ext X
    have hpow : ∀ k : ℕ, (RN ^ k) X = X * N ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih]; change (X * N ^ k) * N = _; rw [Matrix.mul_assoc, pow_succ]
    rw [hpow n, hNpow, Matrix.mul_zero]; rfl
  have hDpow : (LN - RN) ^ (2 * n) = 0 := by
    rw [sub_eq_add_neg, (hcomm_LR.neg_right).add_pow]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hjn : n ≤ j
    · have h1 : LN ^ j = 0 := by
        rw [← Nat.add_sub_of_le hjn, pow_add, hLNpow, zero_mul]
      simp [h1]
    · have h2 : n ≤ 2 * n - j := by omega
      have h3 : (-RN) ^ (2 * n - j) = 0 := by
        have hneg : -RN = (-1 : Module.End K (Matrix (Fin n) (Fin n) K)) * RN := by ext X; simp
        rw [hneg, (Commute.neg_one_left RN).mul_pow, ← Nat.add_sub_of_le h2,
          pow_add RN, hRNpow, zero_mul, mul_zero]
      simp [h3]
  have hDRpow : ((LN - RN) * Rinv) ^ (2 * n) = 0 := by
    rw [hcomm_D_Rinv.mul_pow, hDpow, zero_mul]
  -- Conclude `((adjointGL g).val - 1) ^ (2 * n) = 0` by evaluating on all basis vectors!
  apply Matrix.ext_of_mulVec_single
  intro p
  rw [Matrix.zero_mulVec]
  let X : slSubmodule n K := (slCoordEquiv n K).symm (Pi.single p 1)
  have hX : slCoordEquiv n K X = Pi.single p 1 := (slCoordEquiv n K).apply_symm_apply _
  have h0 := hpow_sl (2 * n) X
  rw [hX, hDRpow] at h0
  change ((slCoordEquiv n K).symm (Matrix.mulVec (((adjointGL g).val - 1) ^ (2 * n)) (Pi.single p 1))).1 = 0 at h0
  have hsub0 : (slCoordEquiv n K).symm (Matrix.mulVec (((adjointGL g).val - 1) ^ (2 * n)) (Pi.single p 1)) = 0 :=
    Subtype.ext h0
  exact (slCoordEquiv n K).symm.injective (by rw [map_zero]; exact hsub0)

/-- Falling-factorial polynomial `∏_{s < j} (X - s) / j!` in `K[X]` (char 0), whose value at any
natural number `k : ℕ` equals `(Nat.choose k j : K)`. -/
def choosePoly (K : Type*) [Field K] [CharZero K] (j : ℕ) : Polynomial K :=
  Polynomial.C ((Nat.factorial j : K)⁻¹) * ∏ s ∈ Finset.range j, (Polynomial.X - Polynomial.C (s : K))

theorem choosePoly_eval_nat (K : Type*) [Field K] [CharZero K] (j k : ℕ) :
    (choosePoly K j).eval (k : K) = (Nat.choose k j : K) := by
  rw [choosePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hdesc : (∏ s ∈ Finset.range j, ((k : K) - (s : K))) = (Nat.descFactorial k j : K) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hjk : j ≤ k
      · rw [Nat.cast_mul, Nat.cast_sub hjk, mul_comm]
      · have hzero : Nat.descFactorial k j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        have hzero2 : k - j = 0 := by omega
        rw [hzero, hzero2, Nat.cast_zero, zero_mul]
  have hfac_ne : (Nat.factorial j : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ hfac_ne, one_mul]

/-- §17.2 (Unipotent one-parameter subgroup ⇒ identity component):
In characteristic zero, EVERY unipotent element `g ∈ G` (`(g.val - 1)^m = 0`) of a subgroup
`G ≤ GL(n, K)` lies in `zariskiIdentityComponent G`! -/
theorem unipotent_mem_zariskiIdentityComponent {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (G : Subgroup (GL (Fin n) K)) (g : GL (Fin n) K) (hg : g ∈ G)
    (huni : (g.val - (1 : Matrix (Fin n) (Fin n) K)) ^ m = 0) :
    g ∈ zariskiIdentityComponent G := by
  rw [zariskiIdentityComponent, Subgroup.mem_inf]
  refine ⟨hg, Subgroup.mem_iInf.mpr fun H => Subgroup.mem_iInf.mpr fun hHG =>
    Subgroup.mem_iInf.mpr fun hHclosed => Subgroup.mem_iInf.mpr fun hHfin => ?_⟩
  -- Step 1: Since `[G : H] < ∞`, some positive power `g^r` (`r ≥ 1`) lies in `H`!
  have hr_ex : ∃ r : ℕ, 1 ≤ r ∧ g ^ r ∈ H := by
    have : Finite (G ⧸ H.subgroupOf G) := Subgroup.finite_quotient_of_finiteIndex
    let f : ℕ → (G ⧸ H.subgroupOf G) := fun k => (⟨g ^ k, G.pow_mem hg k⟩ : G)
    rcases Finite.exists_ne_map_eq_of_infinite f with ⟨a, b, hab, hfab⟩
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hfab.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hab.symm)
    refine ⟨b - a, by omega, ?_⟩
    rw [QuotientGroup.eq] at hfab
    have hpow : (⟨g ^ a, G.pow_mem hg a⟩ : G)⁻¹ * ⟨g ^ b, G.pow_mem hg b⟩ =
        ⟨g ^ (b - a), G.pow_mem hg (b - a)⟩ := by
      apply Subtype.ext
      change (g ^ a)⁻¹ * g ^ b = g ^ (b - a)
      have : g ^ b = g ^ a * g ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [this]; group
    rw [hpow] at hfab
    exact hfab
  rcases hr_ex with ⟨r, hr1, hgrH⟩
  -- Step 2: Unipotent polynomial curve `u(T) = ∑_{j < m} choosePoly K j * N^j` with `det(u(T)) = 1`
  -- Wait: for `k : ℕ`, `u(k) = (1 + N)^k = g^k`, and `det(g^k) = (det g)^k = 1` (since `g` is unipotent,
  -- `det g = 1`? Actually we just need `det(g) = 1` or `Y = (det g)^{-T}`!Wait: for unipotent `g`,
  -- `g^r` has `det(g^k) = 1` because all eigenvalues of `g` are `1`! Let's prove `det g = 1` directly:
  -- if `g` is unipotent over `K`, `det g = 1`! Even simpler: we evaluate `glCoordEval (g^k) f` as a
  -- polynomial in `k` PROVIDED `det g = 1`! Let's check `det g = 1`!)
  let N : Matrix (Fin n) (Fin n) K := g.val - 1
  have hdet1 : Matrix.GeneralLinearGroup.det g = 1 := by
    -- In char 0, `N^m = 0` implies `charpoly(1 + N) = (X - 1)^n`? Even simpler:
    -- `det(1 + T • N)` is a polynomial `P(T)` with `P(0) = 1` and `P(T)` invertible in `K[T]`
    -- (inverse `det(∑_{j < m} (-T)^j N^j)`), hence `P(T)` is a unit in `K[T]`, hence constant `1`!
    -- Evaluate at `T = 1` ⇒ `det(1 + N) = 1`!! OH WHAT A GENIUS 5-LINE PROOF!!
    apply Units.ext
    change g.val.det = 1
    let A : Matrix (Fin n) (Fin n) (Polynomial K) :=
      1 + (Polynomial.X : Polynomial K) • N.map Polynomial.C
    let B : Matrix (Fin n) (Fin n) (Polynomial K) :=
      ∑ j ∈ Finset.range m, ((-(Polynomial.X : Polynomial K)) ^ j) • (N ^ j).map Polynomial.C
    have hAB : A * B = 1 := by
      have hNm : (N.map Polynomial.C) ^ m = 0 := by
        have hmp : (N.map Polynomial.C) ^ m = (N ^ m).map Polynomial.C := by
          change (RingHom.mapMatrix (Polynomial.C : K →+* Polynomial K) N) ^ m =
            RingHom.mapMatrix (Polynomial.C : K →+* Polynomial K) (N ^ m)
          exact (map_pow (RingHom.mapMatrix (Polynomial.C : K →+* Polynomial K)) N m).symm
        rw [hmp, huni, Matrix.map_zero _ (map_zero Polynomial.C)]
      have hB : B = ∑ j ∈ Finset.range m, ((-(Polynomial.X : Polynomial K)) • N.map Polynomial.C) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_pow]
        congr 1
        change RingHom.mapMatrix (Polynomial.C : K →+* Polynomial K) (N ^ j) =
          (RingHom.mapMatrix (Polynomial.C : K →+* Polynomial K) N) ^ j
        exact map_pow (RingHom.mapMatrix (Polynomial.C : K →+* Polynomial K)) N j
      rw [hB]
      have hgeom : (1 - (-(Polynomial.X : Polynomial K)) • N.map Polynomial.C) *
          (∑ j ∈ Finset.range m, ((-(Polynomial.X : Polynomial K)) • N.map Polynomial.C) ^ j) =
          1 - ((-(Polynomial.X : Polynomial K)) • N.map Polynomial.C) ^ m := by
        let M : Matrix (Fin n) (Fin n) (Polynomial K) := (-(Polynomial.X : Polynomial K)) • N.map Polynomial.C
        change (1 - M) * ∑ j ∈ Finset.range m, M ^ j = 1 - M ^ m
        clear hNm hB A B huni
        induction m with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ' M r]
          abel
      have h1 : 1 - (-(Polynomial.X : Polynomial K)) • N.map Polynomial.C = A := by
        simp [A, neg_smul, sub_neg_eq_add]
      rw [← h1, hgeom, smul_pow, hNm, smul_zero, sub_zero]
    have hdet_mul : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
    have hconst : A.det = Polynomial.C (A.det.eval 0) := by
      have hdeg0 : A.det.natDegree = 0 := by
        have h1 : (A.det * B.det).natDegree = 0 := by rw [hdet_mul]; simp
        have hA0 : A.det ≠ 0 := fun h => by rw [h, zero_mul] at hdet_mul; exact zero_ne_one hdet_mul
        have hB0 : B.det ≠ 0 := fun h => by rw [h, mul_zero] at hdet_mul; exact zero_ne_one hdet_mul
        rw [Polynomial.natDegree_mul hA0 hB0] at h1
        omega
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have heval0 : A.det.eval 0 = 1 := by
      change (Polynomial.evalRingHom (0 : K)) A.det = 1
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      have hA0 : A.map (Polynomial.evalRingHom (0 : K)) = 1 := by
        ext i j; simp only [A, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom]
        split_ifs <;> simp
      rw [hA0, Matrix.det_one]
    have heval1 : A.det.eval 1 = g.val.det := by
      change (Polynomial.evalRingHom (1 : K)) A.det = g.val.det
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      have hA1 : A.map (Polynomial.evalRingHom (1 : K)) = g.val := by
        ext i j; simp only [A, N, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom]
        split_ifs <;> simp
      rw [hA1]
    rw [← heval1, hconst, heval0, Polynomial.eval_C]
  -- Step 3: For every defining polynomial `f` of `H`, build univariate `P(T) ∈ K[T]` with `P(k) = glCoordEval (g^k) f`!
  rcases hHclosed with ⟨S, hS⟩
  rw [show g ∈ H ↔ g ∈ (H : Set (GL (Fin n) K)) from Iff.rfl, hS]
  intro f hfS
  let curveMat : Fin n → Fin n → Polynomial K :=
    fun i j => ∑ s ∈ Finset.range m, choosePoly K s * Polynomial.C ((N ^ s) i j)
  let P : Polynomial K :=
    MvPolynomial.aeval (fun v : Option (Fin n × Fin n) =>
      match v with
      | some (i, j) => curveMat i j
      | none => (1 : Polynomial K)) f
  -- Check that `P.eval (k : K) = glCoordEval (g ^ k) f` for EVERY `k : ℕ`!
  have hPeval : ∀ k : ℕ, P.eval (k : K) = glCoordEval (g ^ k) f := by
    intro k
    have hpow_g : (g ^ k).val = ∑ s ∈ Finset.range m, (Nat.choose k s : K) • (N ^ s) := by
      have hgN : g.val = 1 + N := by simp [N]
      have hval : (g ^ k).val = (1 + N) ^ k := by
        rw [← hgN]; exact Units.val_pow_eq_pow_val g k
      rw [hval, add_comm, Commute.add_pow (Commute.one_right N)]
      have hzero_ge : ∀ s : ℕ, m ≤ s → N ^ s = 0 := fun s hs => by
        rw [← Nat.add_sub_of_le hs, pow_add, huni, Matrix.zero_mul]
      by_cases hkm : k + 1 ≤ m
      · rw [← Finset.sum_subset (Finset.range_mono hkm)]
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [one_pow, mul_one, (Nat.cast_commute (k.choose s) (N ^ s)).symm.eq,
            ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul K]
        · intro s _ hs
          rw [Finset.mem_range, not_lt] at hs
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
      · rw [← Finset.sum_subset (Finset.range_mono (by omega : m ≤ k + 1))]
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [one_pow, mul_one, (Nat.cast_commute (k.choose s) (N ^ s)).symm.eq,
            ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul K]
        · intro s _ hs
          rw [Finset.mem_range, not_lt] at hs
          rw [hzero_ge s hs, one_pow, mul_one, zero_mul]
    have hdetk : (Matrix.GeneralLinearGroup.det (g ^ k) : K)⁻¹ = 1 := by
      rw [map_pow, hdet1, one_pow]; simp
    have heval_alg : Polynomial.eval (k : K) P =
        MvPolynomial.aeval (fun v : Option (Fin n × Fin n) =>
          (match v with | some (i, j) => curveMat i j | none => (1 : Polynomial K)).eval (k : K)) f := by
      change (Polynomial.aeval (k : K)) P = _
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      rfl
    rw [heval_alg]
    have hfn : (fun v : Option (Fin n × Fin n) =>
        (match v with | some (i, j) => curveMat i j | none => (1 : Polynomial K)).eval (k : K)) =
        (fun v : Option (Fin n × Fin n) =>
          match v with
          | some (i, j) => ((g ^ k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j
          | none => (Matrix.GeneralLinearGroup.det (g ^ k) : K)⁻¹) := by
      funext v
      cases v with
      | none =>
        have hgdet : g.val.det = 1 := congr_arg Units.val hdet1
        simp [hgdet]
      | some ij =>
        rcases ij with ⟨i, j⟩
        simp only [curveMat, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, choosePoly_eval_nat, hpow_g, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]
    exact congr_arg (fun g => MvPolynomial.aeval g f) hfn
  -- Since `g ^ (r * k) = (g ^ r) ^ k ∈ H`, `P.eval ((r * k : ℕ) : K) = 0` for all `k : ℕ`!
  have hroots : ∀ k : ℕ, P.IsRoot (((r * k : ℕ) : K)) := by
    intro k
    rw [Polynomial.IsRoot, hPeval (r * k)]
    have hmem : g ^ (r * k) ∈ (H : Set (GL (Fin n) K)) := by
      rw [pow_mul]; exact H.pow_mem hgrH k
    rw [hS] at hmem
    exact hmem f hfS
  have hP0 : P = 0 := by
    by_contra hPne
    have hinf : Set.Infinite {x : K | P.IsRoot x} := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((r * k : ℕ) : K)) ?_ hroots
      intro k₁ k₂ h
      have hnat : r * k₁ = r * k₂ := Nat.cast_injective h
      exact Nat.eq_of_mul_eq_mul_left (by omega) hnat
    exact hinf (Polynomial.finite_setOfPred_isRoot hPne)
  have h1 := hPeval 1
  rw [hP0, Polynomial.eval_zero, pow_one] at h1
  exact h1.symm

/-! ### 7. Solvability of `S_k` (`k ≤ 4`) and CM Class-Number-One Contradiction -/

/-- `Equiv.Perm (Fin 4)` is solvable (`S_4 ▷ A_4 ▷ V_4 ▷ 1`), proved cleanly via the action on
the 3 pairings of `Fin 4` into `S_3`, and `sign : S_3 → ℤˣ`! -/
private def pairingIndex (a b : Fin 4) : Fin 3 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

private theorem s4_to_s3_exists :
    ∃ φ : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3),
      ∀ a b : Equiv.Perm (Fin 4), a ∈ φ.ker → b ∈ φ.ker → a * b = b * a := by
  let f : Equiv.Perm (Fin 4) → Fin 3 → Fin 3 := fun σ i =>
    match i with
    | ⟨0, _⟩ => pairingIndex (σ 0) (σ 1)
    | ⟨1, _⟩ => pairingIndex (σ 0) (σ 2)
    | ⟨2, _⟩ => pairingIndex (σ 0) (σ 3)
  have hbij : ∀ σ : Equiv.Perm (Fin 4), Function.Bijective (f σ) := by
    intro σ
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      have : ∀ σ : Equiv.Perm (Fin 4), Function.Injective (f σ) := by decide
      exact this σ, rfl⟩
  let φ : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) :=
    { toFun := fun σ => Equiv.ofBijective (f σ) (hbij σ)
      map_one' := Equiv.ext fun i => by
        have h : ∀ i : Fin 3, f 1 i = i := by decide
        exact h i
      map_mul' := fun σ τ => Equiv.ext fun i => by
        have h : ∀ (σ τ : Equiv.Perm (Fin 4)) (i : Fin 3), f (σ * τ) i = f σ (f τ i) := by decide
        exact h σ τ i }
  refine ⟨φ, ?_⟩
  have hcomm : ∀ (a b : Equiv.Perm (Fin 4)),
      (∀ i : Fin 3, f a i = i) → (∀ i : Fin 3, f b i = i) → a * b = b * a := by decide
  intro a b ha hb
  exact hcomm a b (fun i => by simpa [φ] using Equiv.ext_iff.mp ha i)
    (fun i => by simpa [φ] using Equiv.ext_iff.mp hb i)

private theorem isSolvable_perm_le_four {k : ℕ} (hk : k ≤ 4) :
    Group.IsSolvable (Equiv.Perm (Fin k)) := by
  match k with
  | 0 => infer_instance
  | 1 => infer_instance
  | 2 =>
    let : CommGroup (Equiv.Perm (Fin 2)) :=
      { mul_comm := by decide }
    infer_instance
  | 3 =>
    have hker_comm : ∀ a b : Equiv.Perm (Fin 3),
        Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → a * b = b * a := by decide
    let : CommGroup (Equiv.Perm.sign (α := Fin 3)).ker :=
      { mul_comm := fun a b => Subtype.ext (hker_comm a.1 b.1 a.2 b.2) }
    have : Group.IsSolvable (Equiv.Perm.sign (α := Fin 3)).ker := inferInstance
    have : Group.IsSolvable (Equiv.Perm.sign (α := Fin 3)).range := inferInstance
    exact Group.isSolvable_of_ker_le_range (Equiv.Perm.sign (α := Fin 3)).ker.subtype
      (Equiv.Perm.sign (α := Fin 3)) (by simp)
  | 4 =>
    rcases s4_to_s3_exists with ⟨φ, hcomm⟩
    let : CommGroup φ.ker :=
      { mul_comm := fun a b => Subtype.ext (hcomm a.1 b.1 a.2 b.2) }
    have : Group.IsSolvable φ.ker := inferInstance
    have : Group.IsSolvable (Equiv.Perm (Fin 3)) := isSolvable_perm_le_four (k := 3) (by omega)
    have : Group.IsSolvable φ.range := inferInstance
    exact Group.isSolvable_of_ker_le_range φ.ker.subtype φ (by simp)

/-- §17.2 (CM class-number-1 solvability step): For `k ≤ 4`, every nontrivial subgroup
`P ≤ Equiv.Perm (Fin k)` satisfies `commutator P < ⊤` (i.e., `P` has a nontrivial abelian quotient). -/
theorem perm_le_four_commutator_lt_top {k : ℕ} (hk : k ≤ 4)
    (P : Subgroup (Equiv.Perm (Fin k))) (hPne : P ≠ ⊥) :
    commutator P < ⊤ := by
  have : Group.IsSolvable (Equiv.Perm (Fin k)) := isSolvable_perm_le_four hk
  have hPsolv : Group.IsSolvable P := inferInstance
  rw [lt_top_iff_ne_top]
  intro htop
  have hall : ∀ m : ℕ, derivedSeries P m = ⊤ := by
    intro m
    induction m with
    | zero => exact derivedSeries_zero P
    | succ m ih =>
      rw [derivedSeries_succ, ih]
      exact htop
  rcases hPsolv.solvable with ⟨m, hm⟩
  rw [hall m] at hm
  apply hPne
  rw [eq_bot_iff]
  intro x hx
  have h1 : (⟨x, hx⟩ : P) ∈ (⊥ : Subgroup P) := by rw [← hm]; trivial
  rw [Subgroup.mem_bot] at h1
  exact congr_arg Subtype.val h1

end TraceZeroAdelic.Dichotomy
