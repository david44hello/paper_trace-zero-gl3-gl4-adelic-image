-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import TraceZeroAdelic.Defs.TheoremHDefs
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import TraceZeroAdelic.Proofs.Dichotomy
public import TraceZeroAdelic.Proofs.Openness
public import TraceZeroAdelic.Proofs.ResidualImage
public import TraceZeroAdelic.Proofs.CongruenceLift
public import TraceZeroAdelic.Proofs.PrimeSeparation

@[expose] public section

/-!
# the paper: Main Theorem Statement & End-to-End Proof (`Theorem H`)

*Trace Zero Decides Strong Irreducibility and Full Adelic Image for Non-Self-Dual GL(3) and GL(4)*
(public v1, Zenodo `25327849`, §§17–19).

This file contains:
1. `theorem_H_dichotomy` — Part (A): zero-trace dichotomy (`Xor (TheoremHAlt1 π) (TheoremHAlt2 π)`).
2. `theorem_H_cm_class_number_one` — Part (B): CM class-number-1 scalar-inertia criterion forcing
   Alternative (2).
3. `theorem_H_adelic` — Parts (C)–(F): under Alternative (2), omission invariance of `K_ad`,
   simultaneous openness at every prime `ℓ`, smooth reductive integral models outside a finite set
   `S_bad`, residual commutator image eq. (18.2), simultaneous adelic projective commutator image
   eq. (17.2), and split-prime standard lattice image `SL_n(ℤ_ℓ)`.
4. `theorem_H` — Master Theorem H assembling Parts (A)–(F) in full.
5. `theorem_H_interfaces_jointly_consistent` — Compiled non-vacuity / joint-consistency witness.
-/

noncomputable section

open Filter Matrix Finset IsDedekindDomain NumberField
  P102_1D.Automorphic P102_1D.Galois P102_1D.Monodromy P102_1D.AdelicProjective
  TraceZeroAdelic.Defs
  TraceZeroAdelic.Dichotomy
  TraceZeroAdelic.Openness
  TraceZeroAdelic.ResidualImage
  TraceZeroAdelic.CongruenceLift
  TraceZeroAdelic.PrimeSeparation
open scoped MatrixGroups TraceZeroAdelic.Openness commutatorElement

namespace TraceZeroAdelic.Paper

/-! ### Helper Lemmas -/

private lemma place_density_pos_not_zero {F : Type} [Field F] [NumberField F]
    {A : Set (HeightOneSpectrum (𝓞 F))} {d : ℝ}
    (hd : 0 < d) (hpos : HasPlaceDensity F A d) (hzero : HasPlaceDensity F A 0) : False := by
  have heq : d = 0 := tendsto_nhds_unique hpos hzero
  linarith

private lemma finrank_le_of_iSupIndep_ne_bot {K : Type*} [Field K] {n k : ℕ}
    (W : Fin k → Submodule K (Fin n → K))
    (hWne : ∀ i, W i ≠ ⊥) (hindep : iSupIndep W) : k ≤ n := by
  have hex : ∀ i : Fin k, ∃ v : Fin n → K, v ∈ W i ∧ v ≠ 0 := fun i =>
    Submodule.exists_mem_ne_zero_of_ne_bot (hWne i)
  let v : Fin k → (Fin n → K) := fun i => Classical.choose (hex i)
  have hv_mem : ∀ i, v i ∈ W i := fun i => (Classical.choose_spec (hex i)).1
  have hv_ne : ∀ i, v i ≠ 0 := fun i => (Classical.choose_spec (hex i)).2
  have hli : LinearIndependent K v :=
    iSupIndep.linearIndependent W hindep hv_mem hv_ne
  have hcard := hli.fintype_card_le_finrank
  simpa using hcard

/-- Every nontrivial finite group admits a surjective homomorphism onto a finite simple group. -/
private lemma exists_finite_simple_quotient {G : Type} [Group G] [Finite G]
    (hnt : Nontrivial G) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q)
      (ψ : G →* Q), Function.Surjective ψ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  suffices ∀ m : ℕ, ∀ (H : Type) [Group H] [Fintype H],
      Fintype.card H ≤ m → Nontrivial H →
      ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q)
        (ψ : H →* Q), Function.Surjective ψ by
    exact this (Fintype.card G) G le_rfl hnt
  intro m
  induction m with
  | zero =>
    intro H _ _ hle hH
    have hgt : 1 < Fintype.card H := Fintype.one_lt_card
    omega
  | succ m ih =>
    intro H _ _ hle hH
    by_cases hsimp : IsSimpleGroup H
    · exact ⟨H, inferInstance, inferInstance, hsimp, MonoidHom.id H, Function.surjective_id⟩
    · have hexN : ∃ N : Subgroup H, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra hno
        push Not at hno
        apply hsimp
        exact ⟨fun N hN => by
          by_cases hbot : N = ⊥
          · exact Or.inl hbot
          · exact Or.inr (hno N hN hbot)⟩
      rcases hexN with ⟨N, hN, hNbot, hNtop⟩
      have : N.Normal := hN
      have hNcard : 1 < Fintype.card N := by
        have : Nontrivial N := by
          have hex : ∃ x ∈ N, x ≠ 1 := by
            by_contra hall
            push Not at hall
            apply hNbot
            ext x
            simp only [Subgroup.mem_bot]
            exact ⟨fun hx => hall x hx, fun hx => hx ▸ N.one_mem⟩
          rcases hex with ⟨x, hx, hx1⟩
          exact ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congr_arg Subtype.val h)⟩⟩
        exact Fintype.one_lt_card
      have hQnt : Nontrivial (H ⧸ N) := by
        have hex : ∃ x : H, x ∉ N := by
          by_contra hall
          push Not at hall
          apply hNtop
          ext x
          exact ⟨fun _ => trivial, fun _ => hall x⟩
        rcases hex with ⟨x, hx⟩
        refine ⟨⟨QuotientGroup.mk x, 1, fun h => hx ?_⟩⟩
        exact (QuotientGroup.eq_one_iff x).mp h
      have hmul : Fintype.card H = Fintype.card (H ⧸ N) * Fintype.card N := by
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_eq_card_quotient_mul_card_subgroup N
      have hQpos : 0 < Fintype.card (H ⧸ N) := Fintype.card_pos
      have hQlt : Fintype.card (H ⧸ N) < Fintype.card H := by
        calc Fintype.card (H ⧸ N)
            = Fintype.card (H ⧸ N) * 1 := (mul_one _).symm
          _ < Fintype.card (H ⧸ N) * Fintype.card N :=
              Nat.mul_lt_mul_of_pos_left hNcard hQpos
          _ = Fintype.card H := hmul.symm
      rcases ih (H ⧸ N) (by omega) hQnt with ⟨Q, hQgrp, hQfin, hQsimp, ψ, hψsurj⟩
      exact ⟨Q, hQgrp, hQfin, hQsimp, ψ.comp (QuotientGroup.mk' N),
        hψsurj.comp (QuotientGroup.mk'_surjective N)⟩

/-- A nonabelian simple group is perfect (`commutator G = ⊤`). -/
private lemma commutator_eq_top_of_nonabelian_simple {G : Type*} [Group G] [IsSimpleGroup G]
    (hnonab : ¬ ∀ a b : G, a * b = b * a) : commutator G = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with hbot | htop
  · exfalso
    apply hnonab
    intro a b
    have hmem : ⁅a, b⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [hbot, Subgroup.mem_bot, commutatorElement_def] at hmem
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [hmem]
      _ = b * a := one_mul _
  · exact htop

/-- An open normal subgroup of a compact topological group has finite quotient. -/
private lemma finite_quotient_of_isOpen_normal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : Subgroup G) [U.Normal]
    (hUopen : IsOpen (U : Set G)) : Finite (G ⧸ U) := by
  have h1open : IsOpen ({(1 : G ⧸ U)} : Set (G ⧸ U)) := by
    have himg : (QuotientGroup.mk : G → G ⧸ U) '' (U : Set G) = {1} := by
      ext q
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact Set.mem_singleton_iff.mpr ((QuotientGroup.eq_one_iff u).mpr hu)
      · intro hq
        rw [Set.mem_singleton_iff.mp hq]
        exact ⟨1, U.one_mem, rfl⟩
    rw [← himg]
    exact QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ hUopen
  have : DiscreteTopology (G ⧸ U) :=
    discreteTopology_iff_isOpen_singleton_one.mpr h1open
  have hcomp : IsCompact (Set.univ : Set (G ⧸ U)) := by
    rw [← Set.range_eq_univ.mpr QuotientGroup.mk_surjective]
    exact isCompact_range QuotientGroup.isOpenQuotientMap_mk.continuous
  exact Set.finite_univ_iff.mp hcomp.finite_of_discrete

/-- Any surjective homomorphism from a simple group onto a nonabelian group is an isomorphism. -/
private def mulEquiv_of_surjective_simple {G Q : Type*} [Group G] [Group Q] [IsSimpleGroup G]
    (hQnonab : ¬ ∀ a b : Q, a * b = b * a) (ψ : G →* Q) (hsurj : Function.Surjective ψ) :
    G ≃* Q :=
  MulEquiv.ofBijective ψ ⟨by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker with hbot | htop
    · exact hbot
    · exfalso
      apply hQnonab
      intro a b
      rcases hsurj a with ⟨ga, rfl⟩
      rcases hsurj b with ⟨gb, rfl⟩
      have ha : ψ ga = 1 := MonoidHom.mem_ker.mp (htop ▸ trivial)
      have hb : ψ gb = 1 := MonoidHom.mem_ker.mp (htop ▸ trivial)
      rw [ha, hb], hsurj⟩

/-- In a finite product of (possibly nonabelian) groups `∀ i : I, G i`, any element `x` lies in
any subgroup `S` that contains every single-coordinate component `Pi.mulSingle i (x i)`. -/
private lemma mem_of_mulSingle_mem_finite {I : Type*} [Fintype I] [DecidableEq I]
    {G : I → Type*} [∀ i, Group (G i)]
    (S : Subgroup (∀ i, G i)) (x : ∀ i, G i)
    (hsingle : ∀ i : I, Pi.mulSingle i (x i) ∈ S) : x ∈ S := by
  suffices ∀ (L : List I) (y : ∀ i, G i),
      (∀ i, i ∉ L → y i = 1) → (∀ i ∈ L, Pi.mulSingle i (y i) ∈ S) → y ∈ S by
    exact this (Finset.univ : Finset I).toList x
      (fun i hi => absurd (Finset.mem_toList.mpr (Finset.mem_univ i)) hi)
      (fun i _ => hsingle i)
  intro L
  induction L with
  | nil =>
    intro y hy _
    have hy1 : y = 1 := funext fun i => hy i (by simp)
    rw [hy1]; exact S.one_mem
  | cons a t ih =>
    intro y hy hsin
    let y' : ∀ i, G i := fun i => if i = a then 1 else y i
    have hy_eq : y = Pi.mulSingle a (y a) * y' := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [y']
      · simp [y', hia]
    rw [hy_eq]
    refine S.mul_mem (hsin a (by simp)) ?_
    refine ih y' ?_ ?_
    · intro i hi
      by_cases hia : i = a
      · simp [y', hia]
      · simp only [y', hia, ↓reduceIte]
        exact hy i (by intro h; cases h with
          | head => exact hia rfl
          | tail _ ht => exact hi ht)
    · intro i hi
      by_cases hia : i = a
      · subst hia
        have h1 : Pi.mulSingle i (y' i) = 1 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [y']
          · simp [Pi.mulSingle_eq_of_ne hji]
        rw [h1]; exact S.one_mem
      · have heq : y' i = y i := by simp [y', hia]
        rw [heq]
        exact hsin i (List.mem_cons_of_mem a hi)

/-- Abstract fiber double-counting (§18.4): if every fiber `Φ⁻¹(h) ∩ U` has size `≤ k`, then
`U.card ≤ Nat.card β * k`. -/
private lemma card_le_mul_of_fiber_bound {α β : Type*} [Finite β]
    (Φ : α → β) (U : Finset α) {k : ℕ}
    (hfib : ∀ h : β, Nat.card {t : U // Φ t.1 = h} ≤ k) :
    U.card ≤ Nat.card β * k := by
  classical
  have : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card]
  calc U.card
      = ∑ h : β, (U.filter (fun t => Φ t = h)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext t
            simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
            exact ⟨fun ht => ⟨Φ t, ht, rfl⟩, fun ⟨_, ht, _⟩ => ht⟩
          · intro h₁ _ h₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro t ht₁ ht₂
            exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
    _ ≤ ∑ _h : β, k :=
          Finset.sum_le_sum fun h _ => by
            have hcard : (U.filter (fun t => Φ t = h)).card =
                Nat.card {t : U // Φ t.1 = h} := by
              rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
              exact Fintype.card_congr
                { toFun := fun x =>
                    ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩, (Finset.mem_filter.mp x.2).2⟩
                  invFun := fun y => ⟨y.1.1, Finset.mem_filter.mpr ⟨y.1.2, y.2⟩⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [hcard]
            exact hfib h
    _ = Fintype.card β * k := by simp [Finset.sum_const]

/-- Abstract product version of eq. (18.2): for a finite product `G = ∀ i, G_i` of finite groups
and nonabelian simple subgroups `N_i ≤ G_i` generated by order-`ℓ` elements with `[G_i, G_i] ≤ N_i`,
any subgroup `H ≤ G` satisfying the Bézout/order bounds has `[H, H] = ∏ N_i`. -/
private lemma commutator_eq_pi_plus_of_bounds
    {I : Type*} [Fintype I] [DecidableEq I]
    {G : I → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (N : ∀ i, Subgroup (G i))
    {ℓ d B C_jac C_ord : ℕ} [Fact ℓ.Prime]
    (hB_pos : 0 < B)
    (H : Subgroup (∀ i, G i))
    (hH_lb : ℓ ^ d - C_jac * ℓ ^ (d - 1) ≤ Nat.card H * B ^ d)
    (hG_ub : Nat.card (∀ i, G i) ≤ C_ord * ℓ ^ d)
    (hbig1 : 2 * C_jac ≤ ℓ)
    (hbig2 : 2 * C_ord * B ^ d < ℓ)
    (hsimp : ∀ i, IsSimpleGroup (N i))
    (hnonab : ∀ i, ¬ ∀ a b : N i, a * b = b * a)
    (hgen : ∀ i, N i ≤ Subgroup.closure {x : G i | x ∈ N i ∧ x ^ ℓ = 1})
    (hab : ∀ i, commutator (G i) ≤ N i) :
    (commutator H).map H.subtype = Subgroup.pi Set.univ N := by
  classical
  have : Fintype (∀ i, G i) := Fintype.ofFinite _
  have hℓ_pos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hH_lb' : ℓ ^ d - C_jac * ℓ ^ (d - 1) ≤ Fintype.card H * B ^ d := by
    simpa [Nat.card_eq_fintype_card] using hH_lb
  have hG_ub' : Fintype.card (∀ i, G i) ≤ C_ord * ℓ ^ d := by
    simpa [Nat.card_eq_fintype_card] using hG_ub
  have hidx_lt : H.index < ℓ :=
    index_lt_prime_of_bezout_bound H hℓ_pos hB_pos hH_lb' hG_ub' hbig1 hbig2
  have hidx_pos : 0 < H.index := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  let N_pi : Subgroup (∀ i, G i) := Subgroup.pi Set.univ N
  have hN_gen : N_pi ≤ Subgroup.closure {x : ∀ i, G i | x ∈ N_pi ∧ x ^ ℓ = 1} := by
    intro x hx
    refine mem_of_mulSingle_mem_finite _ x fun u => ?_
    have hgen_u := hgen u (hx u trivial)
    let emb_u : G u →* (∀ i, G i) := MonoidHom.mulSingle G u
    have hle : (Subgroup.closure {y : G u | y ∈ N u ∧ y ^ ℓ = 1}).map emb_u ≤
        Subgroup.closure {z : ∀ i, G i | z ∈ N_pi ∧ z ^ ℓ = 1} := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨y, ⟨hyN, hypow⟩, rfl⟩
      refine Subgroup.subset_closure ⟨fun v _ => ?_, by rw [← map_pow, hypow, map_one]⟩
      by_cases hvu : v = u
      · subst hvu
        change Pi.mulSingle v y v ∈ N v
        rw [Pi.mulSingle_eq_same]; exact hyN
      · change Pi.mulSingle u y v ∈ N v
        rw [Pi.mulSingle_eq_of_ne hvu]; exact (N v).one_mem
    exact hle ⟨x u, hgen_u, rfl⟩
  have hN_perf : N_pi ≤ (commutator N_pi).map N_pi.subtype := by
    intro x hx
    refine mem_of_mulSingle_mem_finite _ x fun u => ?_
    have : IsSimpleGroup (N u) := hsimp u
    have hperf_u := commutator_eq_top_of_nonabelian_simple (hnonab u)
    let embN : N u →* N_pi :=
      { toFun := fun y => ⟨Pi.mulSingle u y.1, fun v _ => by
          by_cases hvu : v = u
          · subst hvu; rw [Pi.mulSingle_eq_same]; exact y.2
          · rw [Pi.mulSingle_eq_of_ne hvu]; exact (N v).one_mem⟩
        map_one' := by apply Subtype.ext; ext v; simp
        map_mul' := fun a b => by
          apply Subtype.ext; ext v
          by_cases hvu : v = u
          · subst hvu; simp
          · simp [Pi.mulSingle_eq_of_ne hvu] }
    have hmem : (⟨x u, hx u trivial⟩ : N u) ∈ commutator (N u) := hperf_u ▸ trivial
    have hmap_le : (commutator (N u)).map embN ≤ commutator N_pi := by
      rw [Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.commutator_le]
      intro a _ b _
      change embN ⁅a, b⁆ ∈ commutator N_pi
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact ⟨embN ⟨x u, hx u trivial⟩, hmap_le ⟨_, hmem, rfl⟩, rfl⟩
  have hG_ab : commutator (∀ i, G i) ≤ N_pi := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _ u _
    exact hab u (Subgroup.commutator_mem_commutator (Subgroup.mem_top (a u)) (Subgroup.mem_top (b u)))
  exact commutator_eq_plus_of_index_lt N_pi H hidx_pos hidx_lt hN_gen hN_perf hG_ab

/-- For any group homomorphism `f : G →* H`, `[f(G), f(G)] ≤ f([G, G])`. -/
private lemma map_commutator_range_le {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (commutator f.range).map f.range.subtype ≤ (commutator G).map f := by
  rw [Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rcases a.2 with ⟨ga, hga⟩
  rcases b.2 with ⟨gb, hgb⟩
  exact ⟨⁅ga, gb⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), by
    rw [map_commutatorElement, hga, hgb]; rfl⟩

/-- For any continuous `f : G →* H` and continuous reduction `r : H →* R` (discrete `R`) with
`commutator R ≤ N`, the closed commutator subgroup of `G` maps into `N.comap r`. -/
private lemma mem_comap_of_closedCommutator {G H R : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [Group R]
    (f : G →* H) (r : H →* R) (N : Subgroup R)
    (hf : Continuous f) (hr : @Continuous H R _ ⊥ r)
    (hcomm : commutator R ≤ N) :
    ∀ g ∈ (commutator G).topologicalClosure, f g ∈ N.comap r := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hcl : IsClosed (((N.comap r).comap f) : Set G) :=
    ((isClosed_discrete (N : Set R)).preimage hr).preimage hf
  have hsub : (commutator G : Set G) ⊆ (((N.comap r).comap f) : Set G) := by
    change commutator G ≤ (N.comap r).comap f
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    change r (f ⁅a, b⁆) ∈ N
    rw [map_commutatorElement, map_commutatorElement]
    exact hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  exact fun g hg => closure_minimal hsub hcl hg

/-- Abstract congruence-layer lifting lemma (§19.1): any closed subgroup `J ≤ P` projecting onto
the residue group covers every congruence layer `C_i / C_{i+1}`, hence equals `⊤`. -/
private lemma abstract_layer_lift_eq_top
    {P R 𝔤 : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group R] [AddCommGroup 𝔤]
    (ℓ : ℕ) (red : P →* R)
    (C : ℕ → Subgroup P)
    (φ : ∀ (i : ℕ), 1 ≤ i → (C i →* Multiplicative 𝔤))
    (hanti : ∀ i, C (i + 1) ≤ C i)
    (hC1ker : C 1 = red.ker)
    (hbasis : ∀ U : Set P, IsOpen U → (1 : P) ∈ U → ∃ i : ℕ, (C i : Set P) ⊆ U)
    (hφ_surj_ker : ∀ (i : ℕ) (hi : 1 ≤ i),
      Function.Surjective (φ i hi) ∧ ∀ x : C i, φ i hi x = 1 ↔ x.1 ∈ C (i + 1))
    (hfirst : ∀ J : Subgroup P, (∀ y, ∃ j ∈ J, red j = y) →
      Subgroup.closure {z : Multiplicative 𝔤 |
        ∃ (g : P) (_ : g ∈ J) (hgC : g ^ ℓ ∈ C 1), z = φ 1 le_rfl ⟨g ^ ℓ, hgC⟩} = ⊤)
    (hpow : ∀ (i : ℕ) (hi : 1 ≤ i) (h : C i),
      ∃ hpow : h.1 ^ ℓ ∈ C (i + 1),
        φ (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) ⟨h.1 ^ ℓ, hpow⟩ = φ i hi h)
    (J : Subgroup P) (hJclosed : IsClosed (J : Set P))
    (hJred : ∀ y : R, ∃ j ∈ J, red j = y) :
    J = ⊤ := by
  have hlayer_surj : ∀ (i : ℕ) (hi : 1 ≤ i) (z : Multiplicative 𝔤),
      ∃ j ∈ J, ∃ hjC : j ∈ C i, φ i hi ⟨j, hjC⟩ = z := by
    intro i hi
    induction i with
    | zero => omega
    | succ m ihm =>
      cases m with
      | zero =>
        intro z
        have hgen := hfirst J hJred
        have hz : z ∈ Subgroup.closure {w : Multiplicative 𝔤 |
            ∃ (g : P) (_ : g ∈ J) (hgC : g ^ ℓ ∈ C 1),
              w = φ 1 le_rfl ⟨g ^ ℓ, hgC⟩} := hgen ▸ trivial
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨g, hgJ, hgC, rfl⟩
          exact ⟨g ^ ℓ, J.pow_mem hgJ ℓ, hgC, rfl⟩
        · exact ⟨1, J.one_mem, (C 1).one_mem, map_one (φ 1 le_rfl)⟩
        · rintro _ _ _ _ ⟨j₁, hj₁J, hj₁C, rfl⟩ ⟨j₂, hj₂J, hj₂C, rfl⟩
          refine ⟨j₁ * j₂, J.mul_mem hj₁J hj₂J, (C 1).mul_mem hj₁C hj₂C, ?_⟩
          exact map_mul (φ 1 le_rfl) ⟨j₁, hj₁C⟩ ⟨j₂, hj₂C⟩
        · rintro _ _ ⟨j, hjJ, hjC, rfl⟩
          refine ⟨j⁻¹, J.inv_mem hjJ, (C 1).inv_mem hjC, ?_⟩
          exact map_inv (φ 1 le_rfl) ⟨j, hjC⟩
      | succ k =>
        intro z
        rcases ihm (by omega) z with ⟨j, hjJ, hjC, hjφ⟩
        rcases hpow (k + 1) (by omega) ⟨j, hjC⟩ with ⟨hpowC, hpowφ⟩
        exact ⟨j ^ ℓ, J.pow_mem hjJ ℓ, hpowC, hpowφ.trans hjφ⟩
  refine closed_subgroup_eq_top_of_layers C hanti hbasis J hJclosed ?_ ?_
  · intro g
    rcases hJred (red g) with ⟨j, hjJ, hjy⟩
    refine ⟨j, hjJ, ?_⟩
    rw [hC1ker, MonoidHom.mem_ker, map_mul, map_inv, hjy, inv_mul_cancel]
  · intro i hi c hc
    rcases hlayer_surj i hi (φ i hi ⟨c, hc⟩) with ⟨j, hjJ, hjC, hjφ⟩
    refine ⟨j, hjJ, hjC, ?_⟩
    have hker : φ i hi ⟨j⁻¹ * c, (C i).mul_mem ((C i).inv_mem hjC) hc⟩ = 1 := by
      have hm : (⟨j⁻¹ * c, (C i).mul_mem ((C i).inv_mem hjC) hc⟩ : C i) =
          (⟨j, hjC⟩ : C i)⁻¹ * ⟨c, hc⟩ := rfl
      rw [hm, map_mul, map_inv, hjφ, inv_mul_cancel]
    exact ((hφ_surj_ker i hi).2 _).mp hker

/-! ### Part (A): The Zero-Trace Dichotomy (§17.2) -/

/-- **Theorem H, Part (A) (Zero-trace dichotomy, §17.2):**
For a regular algebraic cusp `π` of rank `n = 3` or `4` over a totally real or CM field `F`
without an ordinary multiplier, `Xor (TheoremHAlt1 π) (TheoremHAlt2 π)` holds. -/
theorem theorem_H_dichotomy
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : NonSelfDualRank34Cusp F n)
    (pub : PublishedDichotomyInputs F n π) :
    Xor (TheoremHAlt1 π) (TheoremHAlt2 π) := by
  rcases pub.goI_exists_member with ⟨p₀, hp₀, ι₀, ρ₀, hatt₀⟩
  rcases pub.blggt_proj_component_field with ⟨N_proj, _hNnorm, hNopen, _hNchar, hNdecomp⟩
  by_cases hstr₀ : IsStronglyIrreducible ρ₀
  · have hdens0 : HasPlaceDensity F (goodTraceZeroPlaces π) 0 :=
      pub.goII_zero_density_of_strongly_irred p₀ ι₀ ρ₀ hatt₀ hstr₀
    have halt2 : TheoremHAlt2 π := by
      refine ⟨hdens0, fun p _ ι ρ hatt => ?_⟩
      have hstr : IsStronglyIrreducible ρ := by
        by_contra hnot
        rcases hNdecomp p ι ρ hatt hnot with ⟨k, W, hk2, hWne, hWN, hindep, hspan, hperm⟩
        have hirred : IsIrreducible ρ := pub.goI_irred p ι ρ hatt
        have hcoset := (induced_and_trace_zero_coset_of_block_decomp ρ hirred N_proj hNopen
          hk2 W hWne hWN hindep hspan hperm).2
        rcases pub.goI_pos_density_of_trace_zero_coset p ι ρ hatt ⟨N_proj, hNopen, hcoset⟩ with
          ⟨d, hd, hdensd⟩
        exact place_density_pos_not_zero hd hdensd hdens0
      refine ⟨hstr, ?_⟩
      rcases pub.reductive_rank34_classification p ι ρ hatt hstr with hSL | hO | hSp
      · exact hSL
      · exfalso
        rcases hO with ⟨C, hC⟩
        have hdet1 : (1 : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ_[p])).det ≠ 0 := by
          rw [Matrix.det_one]; exact one_ne_zero
        have hform : PreservesNondegenForm (connectedDerivedMonodromy ρ.toGL) :=
          preservesNondegenForm_of_conj C hC
            (OSubgroup_preservesNondegenForm
              (1 : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ_[p])) hdet1)
        exact π.no_ordinary_multiplier (pub.goI_form_gives_ordinary_multiplier p ι ρ hatt hstr hform)
      · exfalso
        rcases hSp with ⟨h4, C, hC⟩
        subst h4
        have hform : PreservesNondegenForm (connectedDerivedMonodromy ρ.toGL) :=
          preservesNondegenForm_of_conj C (by
            intro g hg
            simpa using hC g hg)
            (Sp4Subgroup_preservesNondegenForm (AlgebraicClosure ℚ_[p]))
        exact π.no_ordinary_multiplier (pub.goI_form_gives_ordinary_multiplier p ι ρ hatt hstr hform)
    refine Or.inr ⟨halt2, fun halt1 => ?_⟩
    rcases halt1.1 with ⟨d, hd, hdensd⟩
    exact place_density_pos_not_zero hd hdensd hdens0
  · rcases hNdecomp p₀ ι₀ ρ₀ hatt₀ hstr₀ with ⟨k₀, W₀, hk₀2, hW₀ne, hW₀N, hindep₀, hspan₀, hperm₀⟩
    have hirred₀ : IsIrreducible ρ₀ := pub.goI_irred p₀ ι₀ ρ₀ hatt₀
    have hcoset₀ := (induced_and_trace_zero_coset_of_block_decomp ρ₀ hirred₀ N_proj hNopen
      hk₀2 W₀ hW₀ne hW₀N hindep₀ hspan₀ hperm₀).2
    rcases pub.goI_pos_density_of_trace_zero_coset p₀ ι₀ ρ₀ hatt₀ ⟨N_proj, hNopen, hcoset₀⟩ with
      ⟨d, hd, hdensd⟩
    have halt1 : TheoremHAlt1 π := by
      refine ⟨⟨d, hd, hdensd⟩, fun p _ ι ρ hatt => ?_⟩
      have hnot : ¬ IsStronglyIrreducible ρ := fun hstr =>
        place_density_pos_not_zero hd hdensd
          (pub.goII_zero_density_of_strongly_irred p ι ρ hatt hstr)
      rcases hNdecomp p ι ρ hatt hnot with ⟨k, W, hk2, hWne, hWN, hindep, hspan, hperm⟩
      exact (induced_and_trace_zero_coset_of_block_decomp ρ (pub.goI_irred p ι ρ hatt)
        N_proj hNopen hk2 W hWne hWN hindep hspan hperm).1
    refine Or.inl ⟨halt1, fun halt2 => ?_⟩
    exact place_density_pos_not_zero hd hdensd halt2.1

/-! ### Part (B): CM Field of Class Number One Criterion (§17.2) -/

/-- **Theorem H, Part (B) (CM class-number-1 criterion, §17.2):**
Over a CM field `F` of class number `1`, if the finite semisimple Weil inertia of `π` is scalar at
every finite place, then Alternative (2) (`TheoremHAlt2 π`) holds. -/
theorem theorem_H_cm_class_number_one
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : NonSelfDualRank34Cusp F n)
    (pub : PublishedDichotomyInputs F n π)
    (hcm : P102_1D.Automorphic.IsCMField F)
    (hcl : NumberField.classNumber F = 1)
    (hinert : HasScalarSemisimpleInertiaEverywhere π) :
    TheoremHAlt2 π := by
  rcases theorem_H_dichotomy π pub with ⟨halt1, _⟩ | ⟨halt2, _⟩
  · exfalso
    rcases pub.blggt_proj_component_field with ⟨N_proj, _hNnorm, hNopen, hNchar, hNdecomp⟩
    have hinert_le : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : Ideal (AlgClosureIntegers F)),
        LiesOverPlace F v w → inertiaGroup F w ≤ N_proj := by
      intro v w hw σ hσ
      rcases hinert v with ⟨p, hp, ι, ρ, _hpv, hatt, hscal⟩
      rcases hscal w hw σ hσ with ⟨lam, huni⟩
      have hadj_uni : ((adjointGLFin (ρ.toGL σ)).val -
          (1 : Matrix (Fin (Fintype.card (SlIndex n))) (Fin (Fintype.card (SlIndex n)))
            (AlgebraicClosure ℚ_[p]))) ^ (2 * n) = 0 :=
        adjointGLFin_sub_one_pow (ρ.toGL σ)
          (scalar_semisimple_implies_adjoint_unipotent (ρ.toGL σ) lam huni)
      have hmem_mon : adjointGLFin (ρ.toGL σ) ∈
          algebraicMonodromyGroup (adjointGLFin.comp ρ.toGL) := by
        intro P hP
        exact hP (adjointGLFin (ρ.toGL σ)) ⟨σ, rfl⟩
      have hmem_conn : adjointGLFin (ρ.toGL σ) ∈
          zariskiIdentityComponent (algebraicMonodromyGroup (adjointGLFin.comp ρ.toGL)) :=
        unipotent_mem_zariskiIdentityComponent _ _ hmem_mon hadj_uni
      exact (hNchar p ι ρ hatt σ).mpr hmem_conn
    rcases pub.goI_exists_member with ⟨p₀, hp₀, ι₀, ρ₀, hatt₀⟩
    have hnot_str : ¬ IsStronglyIrreducible ρ₀ := fun hstr => by
      rcases halt1.1 with ⟨d, hd, hdensd⟩
      exact place_density_pos_not_zero hd hdensd
        (pub.goII_zero_density_of_strongly_irred p₀ ι₀ ρ₀ hatt₀ hstr)
    rcases hNdecomp p₀ ι₀ ρ₀ hatt₀ hnot_str with
      ⟨k, W, hk2, hWne, hWN, hindep, _hspan, hperm_ex⟩
    have hk_le_n : k ≤ n := finrank_le_of_iSupIndep_ne_bot W hWne hindep
    have hk4 : k ≤ 4 := by
      rcases π.rank_three_or_four with rfl | rfl <;> omega
    have hW_disj : ∀ {i j : Fin k}, i ≠ j → W i ≠ W j := fun {i j} hij hEq => by
      have hdisj : Disjoint (W i) (W j) := hindep.pairwiseDisjoint hij
      have hle : W i ≤ W i ⊓ W j := le_inf le_rfl (le_of_eq hEq)
      rw [hdisj.eq_bot] at hle
      exact hWne i (le_bot_iff.mp hle)
    let actIdx : AbsGal F → Fin k → Fin k := fun g i => Classical.choose (hperm_ex g i)
    have hactIdx : ∀ (g : AbsGal F) (i : Fin k),
        (W i).map (Matrix.mulVecLin (ρ₀.toGL g).val) = W (actIdx g i) :=
      fun g i => Classical.choose_spec (hperm_ex g i)
    have hact_unique : ∀ (g : AbsGal F) (i j : Fin k),
        (W i).map (Matrix.mulVecLin (ρ₀.toGL g).val) = W j → actIdx g i = j := by
      intro g i j hEq
      by_contra hne
      exact hW_disj hne ((hactIdx g i).symm.trans hEq)
    have hact_one : ∀ i : Fin k, actIdx 1 i = i := fun i => by
      apply hact_unique 1 i i
      have h1 : Matrix.mulVecLin (ρ₀.toGL 1).val = LinearMap.id := by
        ext v; simp [map_one]
      rw [h1, Submodule.map_id]
    have hact_mul : ∀ (g₁ g₂ : AbsGal F) (i : Fin k),
        actIdx (g₁ * g₂) i = actIdx g₁ (actIdx g₂ i) := by
      intro g₁ g₂ i
      apply hact_unique (g₁ * g₂) i (actIdx g₁ (actIdx g₂ i))
      have hcomp : Matrix.mulVecLin (ρ₀.toGL (g₁ * g₂)).val =
          (Matrix.mulVecLin (ρ₀.toGL g₁).val).comp (Matrix.mulVecLin (ρ₀.toGL g₂).val) := by
        ext v; simp [map_mul]
      rw [hcomp, Submodule.map_comp, hactIdx g₂ i, hactIdx g₁]
    let φ : AbsGal F →* Equiv.Perm (Fin k) :=
      { toFun := fun g =>
          { toFun := actIdx g
            invFun := actIdx g⁻¹
            left_inv := fun i => by rw [← hact_mul, inv_mul_cancel, hact_one]
            right_inv := fun i => by rw [← hact_mul, mul_inv_cancel, hact_one] }
        map_one' := Equiv.ext fun i => hact_one i
        map_mul' := fun g₁ g₂ => Equiv.ext fun i => hact_mul g₁ g₂ i }
    have hN_le_ker : N_proj ≤ φ.ker := by
      intro g hg
      rw [MonoidHom.mem_ker]
      refine Equiv.ext fun i => ?_
      change actIdx g i = i
      apply hact_unique g i i
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨v, hv, rfl⟩
        exact hWN i g hg v hv
      · have hinj : Function.Injective (Matrix.mulVecLin (ρ₀.toGL g).val) := by
          intro u v huv
          have h1 := congr_arg (Matrix.mulVec (ρ₀.toGL g⁻¹).val) huv
          simpa [Matrix.mulVec_mulVec, ← map_mul] using h1
        exact (Submodule.equivMapOfInjective _ hinj (W i)).finrank_eq.symm
    have hrange_ne : φ.range ≠ ⊥ := by
      intro hbot
      have hirred₀ := pub.goI_irred p₀ ι₀ ρ₀ hatt₀
      let i0 : Fin k := ⟨0, by omega⟩
      have hinv0 : IsSubrep ρ₀.toGL ⊤ (W i0) := by
        intro g _ v hv
        have h1 : φ g = 1 := by
          have hm : φ g ∈ φ.range := ⟨g, rfl⟩
          rwa [hbot, Subgroup.mem_bot] at hm
        have hfix : actIdx g i0 = i0 := congr_arg (fun e : Equiv.Perm (Fin k) => e i0) h1
        have hmap := hactIdx g i0
        rw [hfix] at hmap
        have hmem : Matrix.mulVec (ρ₀.toGL g).val v ∈ (W i0).map (Matrix.mulVecLin (ρ₀.toGL g).val) :=
          ⟨v, hv, rfl⟩
        rwa [hmap] at hmem
      rcases hirred₀.2 (W i0) hinv0 with hbot0 | htop0
      · exact hWne i0 hbot0
      · let i1 : Fin k := ⟨1, by omega⟩
        have hne01 : i0 ≠ i1 := by simp [i0, i1]
        have hdisj : Disjoint (W i0) (W i1) := hindep.pairwiseDisjoint hne01
        rw [htop0, top_disjoint] at hdisj
        exact hWne i1 hdisj
    have hcomm_lt : commutator φ.range < ⊤ :=
      perm_le_four_commutator_lt_top hk4 φ.range hrange_ne
    let M : Subgroup (AbsGal F) := (commutator φ.range).comap φ.rangeRestrict
    have hMnorm : M.Normal := Subgroup.Normal.comap inferInstance φ.rangeRestrict
    have hN_le_M : N_proj ≤ M := fun g hg => by
      change φ.rangeRestrict g ∈ commutator φ.range
      have h1 : φ.rangeRestrict g = 1 := by
        apply Subtype.ext
        exact MonoidHom.mem_ker.mp (hN_le_ker hg)
      rw [h1]
      exact (commutator φ.range).one_mem
    have hMopen : IsOpen (M : Set (AbsGal F)) :=
      Subgroup.isOpen_mono hN_le_M hNopen
    have hcomm_le_M : commutator (AbsGal F) ≤ M := by
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      change φ.rangeRestrict ⁅a, b⁆ ∈ commutator φ.range
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hM_lt : M < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro hMtop
      apply hcomm_lt.ne
      rw [eq_top_iff]
      intro y _
      rcases y.2 with ⟨g, hg⟩
      have hgM : g ∈ M := hMtop ▸ Subgroup.mem_top g
      have hEq : φ.rangeRestrict g = y := Subtype.ext hg
      rwa [← hEq]
    have hMtop := pub.cft_cm_class_number_one hcm hcl M hMnorm hMopen hcomm_le_M
      (fun v w hw => (hinert_le v w hw).trans hN_le_M)
    exact hM_lt.ne hMtop
  · exact halt2

/-! ### Modular Stages of Parts (C)–(F) -/

/-- Stage D (§18): Residual commutator image eq. (18.2) at every retained prime `ℓ` above the
explicit Bézout threshold. -/
private lemma adelic_eq182
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    {π : NonSelfDualRank34Cusp F n}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (pubA : PublishedAdelicInputs F n π K)
    (ℓ : RetainedPrime pubA.S₀)
    (hbig1 : 2 * pubA.bezout_C_jac ≤ ℓ.1)
    (hbig2 : 2 * pubA.bezout_C_ord *
      pubA.bezout_B ^ (Module.finrank ℚ K * (n * n - 1)) < ℓ.1) :
    let H_ℓ :=
      (simultaneousProjHom (fun u : PlacesAbove K ℓ.1 =>
        (pubA.M_u ⟨ℓ, u⟩).redHom.comp (pubA.projInt_u ⟨ℓ, u⟩))).range
    (commutator H_ℓ).map H_ℓ.subtype =
      Subgroup.pi Set.univ (fun u : PlacesAbove K ℓ.1 => (pubA.M_u ⟨ℓ, u⟩).resPlusSubgroup) := by
  classical
  have : Finite (PlacesAbove K ℓ.1) := finite_placesAbove K ℓ.1
  have : Fintype (PlacesAbove K ℓ.1) := Fintype.ofFinite _
  have : ∀ u : PlacesAbove K ℓ.1, Finite (pubA.M_u ⟨ℓ, u⟩).resPoints :=
    fun u => (pubA.integral_model_props ⟨ℓ, u⟩).finiteRes
  have hbounds := pubA.bezout_residual_bounds ℓ
  have hH_lb : ℓ.1 ^ (Module.finrank ℚ K * (n * n - 1)) -
      pubA.bezout_C_jac * ℓ.1 ^ (Module.finrank ℚ K * (n * n - 1) - 1) ≤
      Nat.card (simultaneousProjHom (fun u : PlacesAbove K ℓ.1 =>
        (pubA.M_u ⟨ℓ, u⟩).redHom.comp (pubA.projInt_u ⟨ℓ, u⟩))).range *
        pubA.bezout_B ^ (Module.finrank ℚ K * (n * n - 1)) := by
    rcases hbounds.1 with ⟨Φ, U, hU_lb, hfib⟩
    exact hU_lb.trans (card_le_mul_of_fiber_bound Φ U hfib)
  exact commutator_eq_pi_plus_of_bounds
    (fun u : PlacesAbove K ℓ.1 => (pubA.M_u ⟨ℓ, u⟩).resPlusSubgroup)
    pubA.bezout_B_pos _ hH_lb hbounds.2 hbig1 hbig2
    (fun u => (pubA.integral_model_props ⟨ℓ, u⟩).simplePlus)
    (fun u => (pubA.integral_model_props ⟨ℓ, u⟩).nonabPlus)
    (fun u => (pubA.integral_model_props ⟨ℓ, u⟩).genOrderL)
    (fun u => (pubA.integral_model_props ⟨ℓ, u⟩).commLePlus)

/-- Abstract corollary of eq. (18.2): if `[H, H] = ∏ N_i` for `H = (simultaneousProjHom f).range`,
then `Δ_F = closedCommutatorSubgroup F` surjects onto `∏ N_i` via `f`. -/
private lemma abstract_red_Δ_surj
    {F : Type} [Field F] {I : Type*} {G_res : I → Type*} [∀ i, Group (G_res i)]
    (N : ∀ i, Subgroup (G_res i))
    (f : ∀ i, AbsGal F →* G_res i)
    (h182 : (commutator (simultaneousProjHom f).range).map (simultaneousProjHom f).range.subtype =
      Subgroup.pi Set.univ N)
    (y : ∀ i, N i) :
    ∃ g : closedCommutatorSubgroup F, ∀ i, f i g.1 = (y i).1 := by
  have hyN : (fun i => (y i).1) ∈
      (commutator (simultaneousProjHom f).range).map (simultaneousProjHom f).range.subtype := by
    rw [h182]
    intro i _; exact (y i).2
  rcases map_commutator_range_le (simultaneousProjHom f) hyN with ⟨g, hgcomm, hgy⟩
  exact ⟨⟨g, commutator_le_closedCommutatorSubgroup F hgcomm⟩, fun i => congr_fun hgy i⟩

/-- Direct corollary of `adelic_eq182`: reduction of `Δ_F` surjects onto `∏_{u | ℓ} G_u(κ_u)^+`. -/
private lemma adelic_red_Δ_surj
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    {π : NonSelfDualRank34Cusp F n}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (pubA : PublishedAdelicInputs F n π K)
    (ℓ : RetainedPrime pubA.S₀)
    (hbig1 : 2 * pubA.bezout_C_jac ≤ ℓ.1)
    (hbig2 : 2 * pubA.bezout_C_ord *
      pubA.bezout_B ^ (Module.finrank ℚ K * (n * n - 1)) < ℓ.1)
    (y : ∀ u : PlacesAbove K ℓ.1, (pubA.M_u ⟨ℓ, u⟩).resPlusSubgroup) :
    ∃ g : closedCommutatorSubgroup F,
      ∀ u : PlacesAbove K ℓ.1, (pubA.M_u ⟨ℓ, u⟩).redHom (pubA.projInt_u ⟨ℓ, u⟩ g.1) = (y u).1 :=
  abstract_red_Δ_surj
    (fun u : PlacesAbove K ℓ.1 => (pubA.M_u ⟨ℓ, u⟩).resPlusSubgroup)
    (fun u : PlacesAbove K ℓ.1 => (pubA.M_u ⟨ℓ, u⟩).redHom.comp (pubA.projInt_u ⟨ℓ, u⟩))
    (adelic_eq182 pubA ℓ hbig1 hbig2) y

/-- Abstract topological perfectness (§19.1): if `red : P →* ∏ R_i` is surjective onto a finite
product of nonabelian simple groups and any closed subgroup of `P` with full reduction equals `⊤`,
then `(commutator P).topologicalClosure = ⊤`. -/
private lemma abstract_local_perf
    {I : Type*} [Fintype I] [DecidableEq I]
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    {R : I → Type*} [∀ i, Group (R i)] [∀ i, IsSimpleGroup (R i)]
    (hnonab : ∀ i, ¬ ∀ a b : R i, a * b = b * a)
    (red : P →* (∀ i, R i)) (hred_onto : Function.Surjective red)
    (hlift : ∀ J : Subgroup P, IsClosed (J : Set P) →
      (∀ y : ∀ i, R i, ∃ j ∈ J, red j = y) → J = ⊤) :
    (commutator P).topologicalClosure = ⊤ := by
  refine hlift (commutator P).topologicalClosure (Subgroup.isClosed_topologicalClosure _) ?_
  intro y
  have hy_comm : y ∈ commutator (∀ i, R i) := by
    refine mem_of_mulSingle_mem_finite _ y fun i => ?_
    have hperf_i := commutator_eq_top_of_nonabelian_simple (hnonab i)
    let emb := MonoidHom.mulSingle R i
    have hmap_le : (commutator (R i)).map emb ≤ commutator (∀ j, R j) := by
      rw [Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.commutator_le]
      intro a _ b _
      change emb ⁅a, b⁆ ∈ commutator _
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact hmap_le ⟨y i, hperf_i ▸ trivial, rfl⟩
  have hsurj_comm : commutator (∀ i, R i) ≤ (commutator P).map red := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rcases hred_onto a with ⟨pa, rfl⟩
    rcases hred_onto b with ⟨pb, rfl⟩
    exact ⟨⁅pa, pb⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
      map_commutatorElement red pa pb⟩
  rcases hsurj_comm hy_comm with ⟨j, hjcomm, hjy⟩
  exact ⟨j, Subgroup.le_topologicalClosure _ hjcomm, hjy⟩

/-- Abstract nonabelian finite simple quotient existence for proper closed normal subgroups of
a topologically perfect compact profinite group. -/
private lemma abstract_simple_quot
    {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    {ℓ : ℕ} [Fact ℓ.Prime]
    (hperf : (commutator P).topologicalClosure = ⊤)
    (C₁ : Subgroup P) [C₁.Normal]
    (hC₁p : ∀ (Q : Type) [Group Q] [Finite Q] (ψ : P →* Q),
      @Continuous P Q _ ⊥ ψ → IsPGroup ℓ (C₁.map ψ))
    (hprof : ∀ N : Subgroup P, N.Normal → IsClosed (N : Set P) → N < ⊤ →
      ∃ U : Subgroup P, U.Normal ∧ IsOpen (U : Set P) ∧ N ≤ U ∧ U < ⊤)
    (N : Subgroup P) (hNnorm : N.Normal) (hNclosed : IsClosed (N : Set P)) (hNlt : N < ⊤) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q),
      (¬ ∀ a b : Q, a * b = b * a) ∧
      ∃ φ : P →* Q, @Continuous P Q _ ⊥ φ ∧ Function.Surjective φ ∧ N ≤ φ.ker := by
  rcases hprof N hNnorm hNclosed hNlt with ⟨U, hUnorm, hUopen, hNU, hUlt⟩
  have : U.Normal := hUnorm
  have : Finite (P ⧸ U) := finite_quotient_of_isOpen_normal U hUopen
  have hUnt : Nontrivial (P ⧸ U) := by
    have hex : ∃ x : P, x ∉ U := by
      by_contra hall
      push Not at hall
      exact hUlt.ne (eq_top_iff.mpr fun x _ => hall x)
    rcases hex with ⟨x, hx⟩
    exact ⟨⟨QuotientGroup.mk x, 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  rcases exists_finite_simple_quotient hUnt with ⟨Q, hQgrp, hQfin, hQsimp, ψ, hψsurj⟩
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  let φ : P →* Q := ψ.comp (QuotientGroup.mk' U)
  have hφsurj : Function.Surjective φ := hψsurj.comp (QuotientGroup.mk'_surjective U)
  have hφcont : @Continuous P Q _ ⊥ φ := by
    rw [continuous_discrete_rng]
    intro q
    have hker_open : IsOpen (φ.ker : Set P) := by
      have hU_le_ker : U ≤ φ.ker := fun u hu => by
        change ψ (QuotientGroup.mk' U u) = 1
        have h1 : QuotientGroup.mk' U u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
        rw [h1, map_one]
      exact Subgroup.isOpen_mono hU_le_ker hUopen
    by_cases hne : (φ ⁻¹' {q}).Nonempty
    · rcases hne with ⟨g₀, hg₀⟩
      have hcoset : φ ⁻¹' {q} = (fun g => g₀ * g) '' (φ.ker : Set P) := by
        ext g
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe,
          MonoidHom.mem_ker]
        constructor
        · intro hg
          refine ⟨g₀⁻¹ * g, ?_, by group⟩
          rw [map_mul, map_inv, hg, hg₀, inv_mul_cancel]
        · rintro ⟨k, hk, rfl⟩
          rw [map_mul, hk, mul_one]; exact hg₀
      rw [hcoset]
      exact (Homeomorph.mulLeft g₀).isOpenMap _ hker_open
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact isOpen_empty
  have hnonab := (finite_simple_quotient_kills_pro_p hperf C₁ φ hφcont hφsurj (hC₁p Q φ hφcont)).1
  have hN_le_ker : N ≤ φ.ker := fun x hx => by
    change ψ (QuotientGroup.mk' U x) = 1
    have h1 : QuotientGroup.mk' U x = 1 := (QuotientGroup.eq_one_iff x).mpr (hNU hx)
    rw [h1, map_one]
  exact ⟨Q, hQgrp, hQfin, hQsimp, hnonab, φ, hφcont, hφsurj, hN_le_ker⟩

/-- Abstract factorization of a nonabelian finite simple continuous quotient of `P` through a
single simple coordinate factor `R i₀` (§19.2). -/
private lemma abstract_factor_iso
    {I : Type*} [Fintype I] [DecidableEq I]
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    {R : I → Type*} [∀ i, Group (R i)] [∀ i, IsSimpleGroup (R i)]
    {ℓ : ℕ} [Fact ℓ.Prime]
    (red : P →* (∀ i, R i)) (hred_onto : Function.Surjective red)
    (hperf : (commutator P).topologicalClosure = ⊤)
    (C₁ : Subgroup P) [C₁.Normal] (hC₁ker : C₁ = red.ker)
    (Q : Type) [Group Q] [Finite Q] [IsSimpleGroup Q]
    (hQnonab : ¬ ∀ a b : Q, a * b = b * a)
    (φ : P →* Q) (hφcont : @Continuous P Q _ ⊥ φ) (hφsurj : Function.Surjective φ)
    (hC₁p : IsPGroup ℓ (C₁.map φ)) :
    ∃ i₀ : I, Nonempty (R i₀ ≃* Q) := by
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have hC₁_le_ker : C₁ ≤ φ.ker :=
    (finite_simple_quotient_kills_pro_p hperf C₁ φ hφcont hφsurj hC₁p).2
  have hred_ker_le : red.ker ≤ φ.ker := hC₁ker ▸ hC₁_le_ker
  let lift_y : (∀ i, R i) → P := fun y => Classical.choose (hred_onto y)
  have hlift_y : ∀ y, red (lift_y y) = y := fun y => Classical.choose_spec (hred_onto y)
  have hwell : ∀ g₁ g₂ : P, red g₁ = red g₂ → φ g₁ = φ g₂ := fun g₁ g₂ hEq => by
    have hker : g₁⁻¹ * g₂ ∈ red.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hEq, inv_mul_cancel]
    have hφ1 : φ (g₁⁻¹ * g₂) = 1 := MonoidHom.mem_ker.mp (hred_ker_le hker)
    rw [map_mul, map_inv] at hφ1
    exact eq_of_inv_mul_eq_one hφ1
  let ψ : (∀ i : (Finset.univ : Finset I), R i.1) →* Q :=
    { toFun := fun y => φ (lift_y (fun i => y ⟨i, Finset.mem_univ i⟩))
      map_one' := by
        have h1 := hwell (lift_y 1) 1 (by rw [hlift_y, map_one])
        simpa using h1.trans (map_one φ)
      map_mul' := fun a b => by
        have hm := hwell
          (lift_y (fun i => a ⟨i, Finset.mem_univ i⟩ * b ⟨i, Finset.mem_univ i⟩))
          (lift_y (fun i => a ⟨i, Finset.mem_univ i⟩) * lift_y (fun i => b ⟨i, Finset.mem_univ i⟩))
          (by rw [hlift_y, map_mul, hlift_y, hlift_y]; rfl)
        exact hm.trans (map_mul φ _ _) }
  have hψsurj : Function.Surjective ψ := fun q => by
    rcases hφsurj q with ⟨g, rfl⟩
    refine ⟨fun i => red g i.1, ?_⟩
    exact hwell (lift_y (red g)) g (hlift_y _)
  rcases nonabelian_simple_quotient_factors_through_coord
    (Finset.univ : Finset I) hQnonab ψ hψsurj with ⟨i₀, hi₀surj⟩
  exact ⟨i₀.1, ⟨mulEquiv_of_surjective_simple hQnonab _ hi₀surj⟩⟩

/-- Abstract prime-separation lemma (§19.2): a split (`PSL_n`) or unitary (`PSU_n`) group in
characteristic `ℓ₁ > 2 n (n - 1) + 1` cannot be isomorphic to a subgroup of `PGL_n(\bar{𝔽}_{ℓ₂})`
in a different prime characteristic `ℓ₂ ≠ ℓ₁`. -/
private lemma abstract_separate_primes
    {n ℓ₁ ℓ₂ : ℕ} [NeZero n] (hn2 : 2 ≤ n) [Fact ℓ₁.Prime] [Fact ℓ₂.Prime]
    (_hne : ℓ₁ ≠ ℓ₂) (hℓ₁_ne2 : ℓ₁ ≠ 2) (hℓ₁_big : 2 * n * (n - 1) + 2 < ℓ₁)
    {R₁ R₂ : Type} [Group R₁] [Group R₂]
    (θ : R₁ ≃* R₂)
    (hform :
      (∃ (κ : Type) (_ : Field κ) (_ : CharP κ ℓ₁)
        (_ : (Matrix.SpecialLinearGroup.toPGL (n := Fin n) (R := κ)).range ≃* R₁), True) ∨
      (∃ (κ₂ : Type) (_ : Field κ₂) (_ : CharP κ₂ ℓ₁) (σ : κ₂ ≃+* κ₂),
        σ ≠ RingEquiv.refl κ₂ ∧ (∀ x, σ (σ x) = x) ∧
        ∀ H : Matrix (Fin n) (Fin n) κ₂,
          IsUnit H.det → (H.map σ.toRingHom).transpose = H →
          ∃ φ : unitarySubgroupSL σ H →* R₁,
            ∀ g : unitarySubgroupSL σ H, φ g = 1 ↔ Matrix.SpecialLinearGroup.toPGL g.1 = 1))
    (hemb : ∃ (Kbar : Type) (_ : Field Kbar) (_ : IsAlgClosed Kbar) (_ : CharP Kbar ℓ₂)
      (emb : R₂ →* PGL(n, Kbar)), Function.Injective emb)
    (hsemi :
      ∀ (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [CharP Kbar ℓ₂]
        (q : PGL(n, Kbar)),
        q ≠ 1 → q ^ ℓ₁ = 1 →
        (∀ a : (ZMod ℓ₁)ˣ, ∃ y : PGL(n, Kbar),
          y * q * y⁻¹ = q ^ ((a * a : (ZMod ℓ₁)ˣ).val.val)) →
        ∃ lam : Fin n → Kbarˣ,
          (∀ i : Fin n, (lam i) ^ ℓ₁ = 1) ∧
          (∃ i j : Fin n, lam i ≠ lam j) ∧
          (∀ a : (ZMod ℓ₁)ˣ, ∃ (μ : Kbarˣ) (σ : Equiv.Perm (Fin n)),
            ∀ i : Fin n, (lam i) ^ ((a * a : (ZMod ℓ₁)ˣ).val.val) = μ * lam (σ i))) : False := by
  classical
  have hex_sq : ∃ x : R₁, x ≠ 1 ∧ x ^ ℓ₁ = 1 ∧
      ∀ a : (ZMod ℓ₁)ˣ, ∃ y : R₁, y * x * y⁻¹ = x ^ ((a * a : (ZMod ℓ₁)ˣ).val.val) := by
    rcases hform with hsplit | hunitary
    · rcases hsplit with ⟨κ, hκF, hκC, ePSL, _⟩
      have hsq := sl2_normalizer_squares_PSL (n := n) (ℓ := ℓ₁) (κ := κ) hn2
      dsimp only at hsq
      let u : (Matrix.SpecialLinearGroup.toPGL (n := Fin n) (R := κ)).range :=
        ⟨Matrix.SpecialLinearGroup.toPGL (sl2Unip hn2 κ), ⟨sl2Unip hn2 κ, rfl⟩⟩
      refine ⟨ePSL u, ?_, ?_, ?_⟩
      · intro h1
        apply hsq.2.1
        have hu1 : u = 1 := ePSL.injective (h1.trans (map_one ePSL).symm)
        exact congr_arg Subtype.val hu1
      · rw [← map_pow]
        have hpow : u ^ ℓ₁ = 1 := Subtype.ext hsq.1
        rw [hpow, map_one]
      · intro a
        rcases hsq.2.2 a with ⟨d, hd⟩
        let y : (Matrix.SpecialLinearGroup.toPGL (n := Fin n) (R := κ)).range :=
          ⟨Matrix.SpecialLinearGroup.toPGL d, ⟨d, rfl⟩⟩
        refine ⟨ePSL y, ?_⟩
        rw [← map_inv, ← map_mul, ← map_mul, ← map_pow]
        congr 1
        exact Subtype.ext hd
    · rcases hunitary with ⟨κ₂, hκ₂F, hκ₂C, σ, hσne, hσinv, hSU⟩
      rcases sl2_normalizer_squares_PSU (n := n) (ℓ := ℓ₁) hn2 hℓ₁_ne2 σ hσne hσinv with
        ⟨H, hHdet, hHherm, hUnipH, hDiag⟩
      rcases hSU H hHdet hHherm with ⟨φU, hφU_ker⟩
      have hsq₂ := sl2_normalizer_squares_PSL (n := n) (ℓ := ℓ₁) (κ := κ₂) hn2
      dsimp only at hsq₂
      let uSL : unitarySubgroupSL σ H := ⟨sl2Unip hn2 κ₂, hUnipH⟩
      refine ⟨φU uSL, ?_, ?_, ?_⟩
      · intro h1
        exact hsq₂.2.1 ((hφU_ker uSL).mp h1)
      · rw [← map_pow, hφU_ker]
        have hpow : Matrix.SpecialLinearGroup.toPGL ((uSL ^ ℓ₁ : unitarySubgroupSL σ H).1) =
            (Matrix.SpecialLinearGroup.toPGL (sl2Unip hn2 κ₂)) ^ ℓ₁ := by
          change Matrix.SpecialLinearGroup.toPGL ((sl2Unip hn2 κ₂) ^ ℓ₁) = _
          exact map_pow _ _ _
        rw [hpow]
        exact hsq₂.1
      · intro a
        have hdiagH := hDiag a
        let f : ZMod ℓ₁ →+* κ₂ := ZMod.castHom (dvd_refl ℓ₁) κ₂
        let aκ : κ₂ˣ := Units.map f.toMonoidHom a
        let dSL : unitarySubgroupSL σ H := ⟨sl2Diag hn2 aκ, hdiagH⟩
        refine ⟨φU dSL, ?_⟩
        rw [← map_inv, ← map_mul, ← map_mul, ← map_pow]
        congr 1
        apply Subtype.ext
        apply Subtype.ext
        change (sl2Diag hn2 aκ * sl2Unip hn2 κ₂ * (sl2Diag hn2 aκ)⁻¹).1 =
          ((sl2Unip hn2 κ₂) ^ ((a * a : (ZMod ℓ₁)ˣ).val.val)).1
        rw [sl2Diag_conj_sl2Unip, sl2Unip_pow]
        have hcast : ((a * a : (ZMod ℓ₁)ˣ).val.val : κ₂) = (aκ : κ₂) * (aκ : κ₂) := by
          have h1 : ((a * a : (ZMod ℓ₁)ˣ).val.val : κ₂) = f (a * a : (ZMod ℓ₁)ˣ).val := by
            rw [← map_natCast f, ZMod.natCast_zmod_val]
          rw [h1, Units.val_mul, map_mul]
          rfl
        rw [hcast]
  rcases hex_sq with ⟨x, hxne, hxpow, hxconj⟩
  rcases hemb with ⟨Kbar, hKF, hKAC, hKC, emb, hemb_inj⟩
  let q : PGL(n, Kbar) := emb (θ x)
  have hqne : q ≠ 1 := fun h1 =>
    hxne (θ.injective (hemb_inj (h1.trans (map_one emb).symm) |>.trans (map_one θ).symm))
  have hqpow : q ^ ℓ₁ = 1 := by
    dsimp only [q]
    rw [← map_pow, ← map_pow, hxpow, map_one, map_one]
  have hqconj : ∀ a : (ZMod ℓ₁)ˣ, ∃ y : PGL(n, Kbar),
      y * q * y⁻¹ = q ^ ((a * a : (ZMod ℓ₁)ˣ).val.val) := by
    intro a
    rcases hxconj a with ⟨y, hy⟩
    refine ⟨emb (θ y), ?_⟩
    dsimp only [q]
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul, hy,
      map_pow, map_pow]
  rcases hsemi Kbar q hqne hqpow hqconj with ⟨lam, hpow, hnonscalar, hsq_conj⟩
  have hbound : (ℓ₁ - 1) / 2 ≤ n * (n - 1) :=
    eigenvalue_ratio_bound_of_square_conj hℓ₁_ne2 lam hpow hnonscalar hsq_conj
  have hbig : 2 * (n * (n - 1)) + 2 < ℓ₁ := by
    rw [← mul_assoc]; exact hℓ₁_big
  omega

/-- Stage E2b (§19.2): Separating residue characteristics across distinct retained primes. -/
private lemma adelic_separate_primes
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (hn2 : 2 ≤ n)
    {π : NonSelfDualRank34Cusp F n}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (pubA : PublishedAdelicInputs F n π K)
    (ℓ₁ ℓ₂ : RetainedPrime pubA.S₀) (hne : ℓ₁.1 ≠ ℓ₂.1)
    (hℓ₁_ne2 : ℓ₁.1 ≠ 2) (hℓ₁_big : 2 * n * (n - 1) + 2 < ℓ₁.1)
    (u₁ : PlacesAbove K ℓ₁.1) (u₂ : PlacesAbove K ℓ₂.1)
    (θ : (pubA.M_u ⟨ℓ₁, u₁⟩).resPlusSubgroup ≃* (pubA.M_u ⟨ℓ₂, u₂⟩).resPlusSubgroup) : False :=
  abstract_separate_primes hn2 hne hℓ₁_ne2 hℓ₁_big θ
    (pubA.integral_model_props ⟨ℓ₁, u₁⟩).splitOrUnitary
    (pubA.integral_model_props ⟨ℓ₂, u₂⟩).embedAlgCl
    (fun Kbar _ _ _ q => pubA.semisimple_pgl_eigenvalues hne hℓ₁_ne2 Kbar q)

/-- Abstract assembly of eq. (17.2) over an opaque family of compact Hausdorff topological groups
`G_int i j` with reductions `red i j : G_int i j →* G_res i j` and simple plus subgroups
`N_res i j ≤ G_res i j`: eliminates dependent unfolding of `adicCompletionIntegers` during
typeclass search and `goursat_profinite_product_surjective`. -/
private lemma abstract_eq172
    {F : Type} [Field F] [NumberField F]
    {I : Type} [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {G_int : ∀ i, J i → Type}
    [∀ i j, Group (G_int i j)]
    [∀ i j, TopologicalSpace (G_int i j)]
    [∀ i j, IsTopologicalGroup (G_int i j)]
    [∀ i j, CompactSpace (G_int i j)]
    [∀ i j, T2Space (G_int i j)]
    {G_res : ∀ i, J i → Type}
    [∀ i j, Group (G_res i j)]
    (red : ∀ i j, G_int i j →* G_res i j)
    (N_res : ∀ i j, Subgroup (G_res i j))
    [∀ i j, IsSimpleGroup (N_res i j)]
    (hnonab : ∀ i j, ¬ ∀ a b : N_res i j, a * b = b * a)
    (hcomm : ∀ i j, commutator (G_res i j) ≤ N_res i j)
    (f : ∀ i j, AbsGal F →* G_int i j)
    (hf_cont : ∀ i j, Continuous (f i j))
    (hred_cont : ∀ i j, @Continuous (G_int i j) (G_res i j) _ ⊥ (red i j))
    (primeOf : I → ℕ) [∀ i, Fact (primeOf i).Prime]
    (D : ℕ) (hD1 : 1 ≤ D) (hℓD : ∀ i, 2 * D ≤ primeOf i) (hℓ3 : ∀ i, 3 ≤ primeOf i)
    (hred_Δ : ∀ (i : I) (y : ∀ j : J i, N_res i j),
      ∃ g : closedCommutatorSubgroup F, ∀ j : J i, red i j (f i j g.1) = (y j).1)
    (hfilt : ∀ i : I,
      let P_i := ∀ j : J i, (N_res i j).comap (red i j)
      let red_i : P_i →* (∀ j : J i, N_res i j) :=
        { toFun := fun g j => ⟨red i j (g j).1, (g j).2⟩
          map_one' := funext fun j => Subtype.ext (map_one (red i j))
          map_mul' := fun a b => funext fun j => Subtype.ext (map_mul (red i j) (a j).1 (b j).1) }
      ∃ (C : ℕ → Subgroup P_i) (𝔤 : Type) (instG : AddCommGroup 𝔤)
        (A : Type) (instA : Ring A),
        letI : AddCommGroup 𝔤 := instG
        letI : Ring A := instA
        ∃ (φ : ∀ (k : ℕ), 1 ≤ k → (C k →* Multiplicative 𝔤))
          (ρ_adj : P_i →* Aˣ) (modL : A →+ 𝔤),
          let truncLog : A → A := fun N =>
            ∑ j ∈ Finset.Ico 1 D, ((Nat.choose (primeOf i) j / (primeOf i) : ℕ) : A) * N ^ j
          (∀ k, C (k + 1) ≤ C k) ∧
          (C 1).Normal ∧
          C 1 = red_i.ker ∧
          (∀ U : Set P_i, IsOpen U → (1 : P_i) ∈ U → ∃ k : ℕ, (C k : Set P_i) ⊆ U) ∧
          (∀ (Q : Type) [Group Q] [Finite Q] (ψ : P_i →* Q),
            @Continuous P_i Q _ ⊥ ψ → IsPGroup (primeOf i) ((C 1).map ψ)) ∧
          (∀ N : Subgroup P_i, N.Normal → IsClosed (N : Set P_i) → N < ⊤ →
            ∃ U : Subgroup P_i, U.Normal ∧ IsOpen (U : Set P_i) ∧ N ≤ U ∧ U < ⊤) ∧
          (∀ (k : ℕ) (hk : 1 ≤ k),
            Function.Surjective (φ k hk) ∧
            ∀ x : C k, φ k hk x = 1 ↔ x.1 ∈ C (k + 1)) ∧
          (∀ X R : A, modL (X + (primeOf i : A) * R) = modL X) ∧
          (∀ (k : ℕ) (_hk : 1 ≤ k) (g : P_i),
            g ∈ C k ↔ ∃ X : A, (ρ_adj g : A) = 1 + (primeOf i : A) ^ k * X) ∧
          (∀ (k : ℕ) (hk : 1 ≤ k) (g : C k) (X : A),
            (ρ_adj g.1 : A) = 1 + (primeOf i : A) ^ k * X →
            φ k hk g = Multiplicative.ofAdd (modL X)) ∧
          (∀ g : P_i, (red_i g) ^ (primeOf i) = 1 →
            ∃ M : A, ((ρ_adj g : A) - 1) ^ D = (primeOf i : A) * M) ∧
          (∀ g₁ g₂ : P_i, red_i g₁ = red_i g₂ →
            modL (truncLog ((ρ_adj g₁ : A) - 1)) = modL (truncLog ((ρ_adj g₂ : A) - 1))) ∧
          (Subgroup.closure {z : Multiplicative 𝔤 |
            ∃ g : P_i, (red_i g) ^ (primeOf i) = 1 ∧
              z = Multiplicative.ofAdd (modL (truncLog ((ρ_adj g : A) - 1)))} = ⊤))
    (hsep : ∀ (i₁ i₂ : I), i₁ ≠ i₂ →
      ∀ (j₁ : J i₁) (j₂ : J i₂), (N_res i₁ j₁ ≃* N_res i₂ j₂) → False) :
    simultaneousCommutatorProjImage F (fun p : Σ i : I, J i => f p.1 p.2) =
      Subgroup.pi Set.univ (fun p : Σ i : I, J i => (N_res p.1 p.2).comap (red p.1 p.2)) := by
  have hPu_closed : ∀ i j, IsClosed (((N_res i j).comap (red i j)) : Set (G_int i j)) := by
    intro i j
    let : TopologicalSpace (G_res i j) := ⊥
    have : DiscreteTopology (G_res i j) := ⟨rfl⟩
    exact (isClosed_discrete (N_res i j : Set (G_res i j))).preimage (hred_cont i j)
  have hle_Pu : ∀ (i : I) (j : J i) (g : AbsGal F),
      g ∈ closedCommutatorSubgroup F → f i j g ∈ (N_res i j).comap (red i j) :=
    fun i j g hg => mem_comap_of_closedCommutator (f i j) (red i j) (N_res i j)
      (hf_cont i j) (hred_cont i j) (hcomm i j) g hg
  let P_grp : I → Type := fun i => ∀ j : J i, (N_res i j).comap (red i j)
  have : ∀ i j, CompactSpace ((N_res i j).comap (red i j)) :=
    fun i j => isCompact_iff_compactSpace.mp (hPu_closed i j).isCompact
  let Φ : closedCommutatorSubgroup F →* (∀ i : I, P_grp i) :=
    { toFun := fun g i j => ⟨f i j g.1, hle_Pu i j g.1 g.2⟩
      map_one' := funext fun i => funext fun j => Subtype.ext (map_one (f i j))
      map_mul' := fun a b => funext fun i => funext fun j =>
        Subtype.ext (map_mul (f i j) a.1 b.1) }
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun i => continuous_pi fun j =>
      Continuous.subtype_mk ((hf_cont i j).comp continuous_subtype_val) _
  have : IsGalois F (AlgebraicClosure F) := ⟨⟩
  have : CompactSpace (AbsGal F) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  have : CompactSpace (closedCommutatorSubgroup F) :=
    isCompact_iff_compactSpace.mp (closedCommutatorSubgroup_isClosed F).isCompact
  have hHclosed : IsClosed (Φ.range : Set (∀ i : I, P_grp i)) :=
    (isCompact_range hΦ_cont).isClosed
  let red_i : ∀ i : I, P_grp i →* (∀ j : J i, N_res i j) := fun i =>
    { toFun := fun g j => ⟨red i j (g j).1, (g j).2⟩
      map_one' := funext fun j => Subtype.ext (map_one (red i j))
      map_mul' := fun a b => funext fun j => Subtype.ext (map_mul (red i j) (a j).1 (b j).1) }
  have hlift : ∀ (i : I) (Ksub : Subgroup (P_grp i)),
      IsClosed (Ksub : Set (P_grp i)) →
      (∀ y, ∃ x ∈ Ksub, red_i i x = y) → Ksub = ⊤ := by
    intro i Ksub hKcl hKred
    rcases hfilt i with
      ⟨C, 𝔤, h𝔤, A, hA, φ, ρ_adj, modL, hanti, _hC1norm, hC1ker, hbasis, _hC1p, _hprof,
        hφ_surj_ker, hmodL, hC_char, hφ_chart, hnilp, hlog_dep, hlog_span⟩
    let : AddCommGroup 𝔤 := h𝔤
    let : Ring A := hA
    have hfirst : ∀ K' : Subgroup (P_grp i), (∀ y, ∃ j ∈ K', red_i i j = y) →
        Subgroup.closure {z : Multiplicative 𝔤 |
          ∃ (g : P_grp i) (_ : g ∈ K') (hgC : g ^ (primeOf i) ∈ C 1),
            z = φ 1 le_rfl ⟨g ^ (primeOf i), hgC⟩} = ⊤ := by
      intro K' hK'red
      rw [eq_top_iff, ← hlog_span]
      refine Subgroup.closure_mono ?_
      rintro z ⟨g₀, hg₀ord, rfl⟩
      rcases hK'red (red_i i g₀) with ⟨g, hgK', hred_eq⟩
      have hgord : (red_i i g) ^ (primeOf i) = 1 := hred_eq ▸ hg₀ord
      rcases hnilp g hgord with ⟨M, hM⟩
      let N : A := (ρ_adj g : A) - 1
      rcases pow_prime_sub_one_eq_sum_mod_sq hD1 (hℓD i) N M hM with ⟨R, hR⟩
      have hg_val : (ρ_adj (g ^ (primeOf i)) : A) =
          1 + (primeOf i : A) ^ 1 *
            (∑ j ∈ Finset.Ico 1 D, ((Nat.choose (primeOf i) j / (primeOf i) : ℕ) : A) * N ^ j +
              (primeOf i : A) * R) := by
        rw [map_pow, Units.val_pow_eq_pow_val, pow_one]
        have h1N : (ρ_adj g : A) = 1 + N := (add_sub_cancel 1 (ρ_adj g : A)).symm
        rw [h1N]
        exact eq_add_of_sub_eq' hR
      have hgC : g ^ (primeOf i) ∈ C 1 := (hC_char 1 le_rfl (g ^ (primeOf i))).mpr ⟨_, hg_val⟩
      refine ⟨g, hgK', hgC, ?_⟩
      rw [hφ_chart 1 le_rfl ⟨g ^ (primeOf i), hgC⟩ _ hg_val, hmodL]
      exact congr_arg Multiplicative.ofAdd (hlog_dep g g₀ hred_eq).symm
    have hpow : ∀ (k : ℕ) (hk : 1 ≤ k) (h : C k),
        ∃ hpowC : h.1 ^ (primeOf i) ∈ C (k + 1),
          φ (k + 1) (by omega) ⟨h.1 ^ (primeOf i), hpowC⟩ = φ k hk h := by
      intro k hk h
      rcases (hC_char k hk h.1).mp h.2 with ⟨X, hX⟩
      rcases layer_induction_pow_prime (hℓ3 i) hk X with ⟨R, hR⟩
      have hpow_val : (ρ_adj (h.1 ^ (primeOf i)) : A) =
          1 + (primeOf i : A) ^ (k + 1) * (X + (primeOf i : A) * R) := by
        rw [map_pow, Units.val_pow_eq_pow_val, hX, hR]
        have hpow_succ : (primeOf i : A) ^ (k + 2) = (primeOf i : A) ^ (k + 1) * (primeOf i : A) :=
          pow_succ (primeOf i : A) (k + 1)
        rw [hpow_succ, mul_add, ← mul_assoc, add_assoc]
      have hpowC : h.1 ^ (primeOf i) ∈ C (k + 1) :=
        (hC_char (k + 1) (by omega) (h.1 ^ (primeOf i))).mpr ⟨X + (primeOf i : A) * R, hpow_val⟩
      refine ⟨hpowC, ?_⟩
      rw [hφ_chart (k + 1) (by omega) ⟨h.1 ^ (primeOf i), hpowC⟩ _ hpow_val,
        hφ_chart k hk h X hX, hmodL]
    exact abstract_layer_lift_eq_top (primeOf i) (red_i i) C φ hanti hC1ker hbasis
      hφ_surj_ker hfirst hpow Ksub hKcl hKred
  have hsurj_single : ∀ i : I, Function.Surjective (fun h : Φ.range => h.1 i) := by
    intro i
    let proj_i : closedCommutatorSubgroup F →* P_grp i := (Pi.evalMonoidHom P_grp i).comp Φ
    have htop : proj_i.range = ⊤ :=
      hlift i proj_i.range (isCompact_range ((continuous_apply i).comp hΦ_cont)).isClosed (fun y => by
        rcases hred_Δ i y with ⟨g, hgy⟩
        exact ⟨proj_i g, ⟨g, rfl⟩, funext fun j => Subtype.ext (hgy j)⟩)
    intro x
    rcases (htop ▸ trivial : x ∈ proj_i.range) with ⟨g, rfl⟩
    exact ⟨⟨Φ g, ⟨g, rfl⟩⟩, rfl⟩
  have hperf_top : ∀ i : I, (commutator (P_grp i)).topologicalClosure = ⊤ := fun i =>
    abstract_local_perf (hnonab i) (red_i i)
      (fun y => by rcases hred_Δ i y with ⟨g, hgy⟩; exact ⟨Φ g i, funext fun j => Subtype.ext (hgy j)⟩)
      (hlift i)
  have hsimple_quot : ∀ (i : I) (N : Subgroup (P_grp i)),
      N.Normal → IsClosed (N : Set (P_grp i)) → N < ⊤ →
      ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q),
        (¬ ∀ a b : Q, a * b = b * a) ∧
        ∃ φ : P_grp i →* Q, @Continuous (P_grp i) Q _ ⊥ φ ∧ Function.Surjective φ ∧ N ≤ φ.ker := by
    intro i N hNnorm hNcl hNlt
    rcases hfilt i with
      ⟨C, _𝔤, _h𝔤, _A, _hA, _φ, _ρ_adj, _modL, _hanti, hC1norm, _hC1ker, _hbasis, hC1p, hprof, _⟩
    have : (C 1).Normal := hC1norm
    exact abstract_simple_quot (hperf_top i) (C 1) hC1p hprof N hNnorm hNcl hNlt
  have hdisjoint : ∀ (i₁ i₂ : I), i₁ ≠ i₂ →
      ∀ (Q : Type) [Group Q] [Finite Q] [IsSimpleGroup Q],
        (¬ ∀ a b : Q, a * b = b * a) →
        ∀ (φ₁ : P_grp i₁ →* Q) (φ₂ : P_grp i₂ →* Q),
          @Continuous (P_grp i₁) Q _ ⊥ φ₁ → Function.Surjective φ₁ →
          @Continuous (P_grp i₂) Q _ ⊥ φ₂ → Function.Surjective φ₂ → False := by
    intro i₁ i₂ hne Q _ _ _ hQnonab φ₁ φ₂ hφ₁cont hφ₁surj hφ₂cont hφ₂surj
    have hfac : ∀ (i : I) (φ : P_grp i →* Q),
        @Continuous (P_grp i) Q _ ⊥ φ → Function.Surjective φ →
        ∃ j₀ : J i, Nonempty (N_res i j₀ ≃* Q) := by
      intro i φ hφcont hφsurj
      rcases hfilt i with
        ⟨C, _𝔤, _h𝔤, _A, _hA, _φL, _ρ_adj, _modL, _hanti, hC1norm, hC1ker, _hbasis, hC1p, _⟩
      have : (C 1).Normal := hC1norm
      exact abstract_factor_iso (red_i i)
        (fun y => by rcases hred_Δ i y with ⟨g, hgy⟩; exact ⟨Φ g i, funext fun j => Subtype.ext (hgy j)⟩)
        (hperf_top i) (C 1) hC1ker Q hQnonab φ hφcont hφsurj (hC1p Q φ hφcont)
    rcases hfac i₁ φ₁ hφ₁cont hφ₁surj with ⟨j₁, ⟨e₁⟩⟩
    rcases hfac i₂ φ₂ hφ₂cont hφ₂surj with ⟨j₂, ⟨e₂⟩⟩
    exact hsep i₁ i₂ hne j₁ j₂ (e₁.trans e₂.symm)
  have hΦ_range_top : Φ.range = ⊤ :=
    goursat_profinite_product_surjective Φ.range hHclosed hsurj_single hsimple_quot hdisjoint
  ext x
  constructor
  · rintro ⟨g, hgΔ, rfl⟩ ⟨i, j⟩ _
    exact hle_Pu i j g hgΔ
  · intro hx
    let y : ∀ i : I, P_grp i := fun i j => ⟨x ⟨i, j⟩, hx ⟨i, j⟩ trivial⟩
    rcases (hΦ_range_top ▸ trivial : y ∈ Φ.range) with ⟨g, hg⟩
    refine ⟨g.1, g.2, ?_⟩
    ext ⟨i, j⟩
    exact congr_arg Subtype.val (congr_fun (congr_fun hg i) j)

/-- Stage E2 (§19.2): Prime separation + Goursat profinite product surjectivity ⇒ eq. (17.2). -/
private lemma adelic_eq172
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (hn2 : 2 ≤ n)
    {π : NonSelfDualRank34Cusp F n}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (pubA : PublishedAdelicInputs F n π K)
    (S_bad : Finset ℕ)
    (hS_sub : pubA.S₀ ⊆ S_bad)
    (hbounds_gt : ∀ ℓ : RetainedPrime S_bad,
      2 * pubA.bezout_C_jac ≤ ℓ.1 ∧
      2 * pubA.bezout_C_ord * pubA.bezout_B ^ (Module.finrank ℚ K * (n * n - 1)) < ℓ.1 ∧
      2 * (n * n - 1) ≤ ℓ.1 ∧
      2 * n * (n - 1) + 2 < ℓ.1 ∧
      ℓ.1 ≠ 2) :
    let liftPrime : RetainedPrime S_bad → RetainedPrime pubA.S₀ :=
      fun ℓ => ⟨ℓ.1, ℓ.2.1, fun h => ℓ.2.2 (hS_sub h)⟩
    let liftPlace : RetainedPlace K S_bad → RetainedPlace K pubA.S₀ :=
      fun p => ⟨liftPrime p.1, p.2⟩
    simultaneousCommutatorProjImage F (fun p : RetainedPlace K S_bad => pubA.projInt_u (liftPlace p)) =
      Subgroup.pi Set.univ (fun p : RetainedPlace K S_bad => (pubA.M_u (liftPlace p)).PuPlus) := by
  classical
  let liftPrime : RetainedPrime S_bad → RetainedPrime pubA.S₀ :=
    fun ℓ => ⟨ℓ.1, ℓ.2.1, fun h => ℓ.2.2 (hS_sub h)⟩
  have : ∀ ℓ : RetainedPrime S_bad, Finite (PlacesAbove K ℓ.1) := fun ℓ => finite_placesAbove K ℓ.1
  have : ∀ ℓ : RetainedPrime S_bad, Fintype (PlacesAbove K ℓ.1) := fun _ => Fintype.ofFinite _
  let : ∀ (ℓ : RetainedPrime S_bad) (u : PlacesAbove K ℓ.1),
      TopologicalSpace (pubA.M_u ⟨liftPrime ℓ, u⟩).intPoints :=
    fun ℓ u => pubA.topInt_u ⟨liftPrime ℓ, u⟩
  have : ∀ (ℓ : RetainedPrime S_bad) (u : PlacesAbove K ℓ.1),
      IsTopologicalGroup (pubA.M_u ⟨liftPrime ℓ, u⟩).intPoints :=
    fun ℓ u => (pubA.integral_model_props ⟨liftPrime ℓ, u⟩).topGroup
  have : ∀ (ℓ : RetainedPrime S_bad) (u : PlacesAbove K ℓ.1),
      CompactSpace (pubA.M_u ⟨liftPrime ℓ, u⟩).intPoints :=
    fun ℓ u => (pubA.integral_model_props ⟨liftPrime ℓ, u⟩).compact
  have : ∀ (ℓ : RetainedPrime S_bad) (u : PlacesAbove K ℓ.1),
      T2Space (pubA.M_u ⟨liftPrime ℓ, u⟩).intPoints :=
    fun ℓ u => (pubA.integral_model_props ⟨liftPrime ℓ, u⟩).t2
  have : ∀ (ℓ : RetainedPrime S_bad) (u : PlacesAbove K ℓ.1),
      IsSimpleGroup (pubA.M_u ⟨liftPrime ℓ, u⟩).resPlusSubgroup :=
    fun ℓ u => (pubA.integral_model_props ⟨liftPrime ℓ, u⟩).simplePlus
  exact abstract_eq172
    (fun ℓ u => (pubA.M_u ⟨liftPrime ℓ, u⟩).redHom)
    (fun ℓ u => (pubA.M_u ⟨liftPrime ℓ, u⟩).resPlusSubgroup)
    (fun ℓ u => (pubA.integral_model_props ⟨liftPrime ℓ, u⟩).nonabPlus)
    (fun ℓ u => (pubA.integral_model_props ⟨liftPrime ℓ, u⟩).commLePlus)
    (fun ℓ u => pubA.projInt_u ⟨liftPrime ℓ, u⟩)
    (fun ℓ u => (pubA.integral_model_props ⟨liftPrime ℓ, u⟩).contProj)
    (fun ℓ u => (pubA.integral_model_props ⟨liftPrime ℓ, u⟩).contRed)
    (fun ℓ => ℓ.1)
    (n * n - 1)
    (by have : 4 ≤ n * n := by nlinarith
        omega)
    (fun ℓ => (hbounds_gt ℓ).2.2.1)
    (fun ℓ => by
      have h1 := (hbounds_gt ℓ).2.2.1
      have : 4 ≤ n * n := by nlinarith
      omega)
    (fun ℓ y => adelic_red_Δ_surj pubA (liftPrime ℓ) (hbounds_gt ℓ).1 (hbounds_gt ℓ).2.1 y)
    (fun ℓ => pubA.smooth_congruence_filtration (liftPrime ℓ) (hbounds_gt ℓ).2.2.1)
    (fun ℓ₁ ℓ₂ hne u₁ u₂ θ =>
      adelic_separate_primes hn2 pubA (liftPrime ℓ₁) (liftPrime ℓ₂)
        (fun h => hne (Subtype.ext h)) (hbounds_gt ℓ₁).2.2.2.2 (hbounds_gt ℓ₁).2.2.2.1 u₁ u₂ θ)

/-- Stage F (§19.1): Split-prime standard `ℤ_ℓ`-lattice commutator image equals `SL_n(ℤ_ℓ)`. -/
private lemma adelic_split_lattice
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (hn3 : 3 ≤ n)
    {π : NonSelfDualRank34Cusp F n}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (pubA : PublishedAdelicInputs F n π K)
    (S_bad : Finset ℕ)
    (hS_sub : pubA.S₀ ⊆ S_bad)
    (heq172 :
      let liftPrime : RetainedPrime S_bad → RetainedPrime pubA.S₀ :=
        fun ℓ => ⟨ℓ.1, ℓ.2.1, fun h => ℓ.2.2 (hS_sub h)⟩
      let liftPlace : RetainedPlace K S_bad → RetainedPlace K pubA.S₀ :=
        fun p => ⟨liftPrime p.1, p.2⟩
      simultaneousCommutatorProjImage F (fun p : RetainedPlace K S_bad => pubA.projInt_u (liftPlace p)) =
        Subgroup.pi Set.univ (fun p : RetainedPlace K S_bad => (pubA.M_u (liftPlace p)).PuPlus))
    (ℓ : RetainedPrime S_bad)
    (hndvd : ¬ ℓ.1 ∣ n)
    (hsplit : SplitsCompletelyIn pubA.E ℓ.1)
    (u : PlacesAbove K ℓ.1) :
    ∃ ρ_lat : AbsGal F →* GL (Fin n) ℤ_[ℓ.1],
      RealizesStandardLatticeRep (pubA.ρ_u ℓ.1 u) ρ_lat ∧
      (closedCommutatorSubgroup F).map ρ_lat = SLSubgroupZ ℓ.1 n := by
  classical
  let liftPrime : RetainedPrime S_bad → RetainedPrime pubA.S₀ :=
    fun ℓ => ⟨ℓ.1, ℓ.2.1, fun h => ℓ.2.2 (hS_sub h)⟩
  let liftPlace : RetainedPlace K S_bad → RetainedPlace K pubA.S₀ :=
    fun p => ⟨liftPrime p.1, p.2⟩
  rcases pubA.split_prime_lattice (liftPrime ℓ) hsplit u with
    ⟨ρ_lat, e_u, hreal, he_Pu, he_proj⟩
  refine ⟨ρ_lat, hreal, ?_⟩
  -- Continuity of Matrix.det on GL (Fin n) ℤ_[ℓ.1]
  have hcont_det : Continuous (fun M : Matrix (Fin n) (Fin n) ℤ_[ℓ.1] => Matrix.det M) := by
    have heq : (fun M : Matrix (Fin n) (Fin n) ℤ_[ℓ.1] => Matrix.det M) =
        fun M => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℤ_[ℓ.1]) * ∏ i : Fin n, M (σ i) i := by
      funext M; exact Matrix.det_apply' M
    rw [heq]
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
    exact continuous_finsetProd _ fun i _ => (continuous_apply i).comp (continuous_apply (σ i))
  -- Step 1: Δ_F maps into SLSubgroupZ ℓ.1 n
  have hdet_one : ∀ g ∈ closedCommutatorSubgroup F,
      Matrix.GeneralLinearGroup.det (ρ_lat g) = 1 := by
    let detHom : AbsGal F →* ℤ_[ℓ.1]ˣ := Matrix.GeneralLinearGroup.det.comp ρ_lat
    have hdet_cont : Continuous detHom := by
      refine Units.continuous_iff.mpr ⟨?_, ?_⟩
      · exact hcont_det.comp (Units.continuous_val.comp hreal.1)
      · have heq : (fun g : AbsGal F => (((detHom g)⁻¹ : ℤ_[ℓ.1]ˣ) : ℤ_[ℓ.1])) =
            (fun g : AbsGal F => Matrix.det (ρ_lat g⁻¹).val) := by
          funext g
          change ((Matrix.GeneralLinearGroup.det (ρ_lat g))⁻¹ : ℤ_[ℓ.1]ˣ).val = _
          rw [← map_inv, ← map_inv]; rfl
        rw [heq]
        exact hcont_det.comp (Units.continuous_val.comp (hreal.1.comp continuous_inv))
    have hcomm_ker : (commutator (AbsGal F) : Set (AbsGal F)) ⊆ (detHom.ker : Set (AbsGal F)) := by
      change commutator (AbsGal F) ≤ detHom.ker
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def]
      rw [mul_comm (detHom a) (detHom b)]
      group
    have hker_closed : IsClosed (detHom.ker : Set (AbsGal F)) :=
      isClosed_singleton.preimage hdet_cont
    intro g hg
    exact MonoidHom.mem_ker.mp (closure_minimal hcomm_ker hker_closed hg)
  -- Step 2: Lift (closedCommutatorSubgroup F).map ρ_lat to K_lat ≤ SL(n, ℤ_[ℓ.1])
  let K_lat : Subgroup (SL(n, ℤ_[ℓ.1])) :=
    { carrier := {k | Matrix.SpecialLinearGroup.toGL k ∈ (closedCommutatorSubgroup F).map ρ_lat}
      one_mem' := ⟨1, (closedCommutatorSubgroup F).one_mem, by simp [map_one]⟩
      mul_mem' := by
        rintro a b ⟨ga, hga, ha⟩ ⟨gb, hgb, hb⟩
        refine ⟨ga * gb, (closedCommutatorSubgroup F).mul_mem hga hgb, ?_⟩
        rw [map_mul, ha, hb, map_mul]
      inv_mem' := by
        rintro a ⟨ga, hga, ha⟩
        refine ⟨ga⁻¹, (closedCommutatorSubgroup F).inv_mem hga, ?_⟩
        rw [map_inv, ha, map_inv] }
  -- Step 3: K_lat projects onto (splitIntegralPGLModel ℤ_[ℓ.1] n).PuPlus via heq172
  have hK_proj : ∀ g : (splitIntegralPGLModel ℤ_[ℓ.1] n).intPoints,
      g ∈ (splitIntegralPGLModel ℤ_[ℓ.1] n).PuPlus →
      ∃ k ∈ K_lat, Matrix.SpecialLinearGroup.toPGL k = g.1 := by
    intro g hg
    have he_mem : e_u.symm g ∈ (pubA.M_u ⟨liftPrime ℓ, u⟩).PuPlus := by
      rw [he_Pu, MulEquiv.apply_symm_apply]
      exact hg
    let target : ∀ p : RetainedPlace K S_bad, (pubA.M_u (liftPlace p)).intPoints := fun p =>
      if hp : p = ⟨ℓ, u⟩ then hp ▸ e_u.symm g else 1
    have htarget_mem : target ∈
        Subgroup.pi Set.univ (fun p : RetainedPlace K S_bad => (pubA.M_u (liftPlace p)).PuPlus) := by
      intro p _
      by_cases hp : p = ⟨ℓ, u⟩
      · subst hp; simpa [target] using he_mem
      · simp [target, hp]
    rw [← heq172] at htarget_mem
    rcases htarget_mem with ⟨d, hdΔ, hd_eq⟩
    have hdu : pubA.projInt_u ⟨liftPrime ℓ, u⟩ d = e_u.symm g := by
      have h1 := congr_fun hd_eq ⟨ℓ, u⟩
      simpa [target, simultaneousProjHom, liftPlace] using h1
    have hdet_d : Matrix.det (ρ_lat d).val = 1 := by
      have := congr_arg Units.val (hdet_one d hdΔ)
      simpa using this
    let k : SL(n, ℤ_[ℓ.1]) := ⟨(ρ_lat d).val, hdet_d⟩
    refine ⟨k, ⟨d, hdΔ, Units.ext rfl⟩, ?_⟩
    have hproj_eq : Matrix.SpecialLinearGroup.toPGL k =
        (e_u (pubA.projInt_u ⟨liftPrime ℓ, u⟩ d)).1 := by
      rw [he_proj d]
      change Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL k) =
        Matrix.ProjGenLinGroup.mk (ρ_lat d)
      congr 1
      exact Units.ext rfl
    rw [hproj_eq, hdu, MulEquiv.apply_symm_apply]
  -- Step 4: Apply CongruenceLift.sl_perfect_of_transvection_gen & split_prime_commutator_eq_SL!
  have hSL_perf : commutator (SL(n, ℤ_[ℓ.1])) = ⊤ :=
    sl_perfect_of_transvection_gen hn3 (pubA.sl_transvection_gen_padicInt ℓ.1)
  have hK_top : K_lat = ⊤ :=
    split_prime_commutator_eq_SL hn3 hndvd hSL_perf K_lat hK_proj
  ext M
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hdet_one g hg
  · intro hM
    have hdetM : Matrix.det M.val = 1 := by
      have := congr_arg Units.val hM
      simpa using this
    let k : SL(n, ℤ_[ℓ.1]) := ⟨M.val, hdetM⟩
    rcases (hK_top ▸ trivial : k ∈ K_lat) with ⟨g, hg, hgk⟩
    exact ⟨g, hg, hgk.trans (Units.ext rfl)⟩

/-! ### Section 17.3 Distinct-Embedding Graph Elimination -/

/-- §17.3: For any good place `v` outside the finite bad set of `(ι_u, ρ_u)` with nonzero Satake
tuple `α` and any geometric Frobenius `σ` above `v`, the adjoint trace of `proj_u(σ)` in
`G_u.splitField` equals the embedded adjoint trace generator `a_v ∈ K`. -/
private theorem pglAdjointTrace_proj_frob_eq
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : NonSelfDualRank34Cusp F n)
    [NumberField (adjointTraceField F n π.V_R π.W_R)]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (u : PlacesAbove (adjointTraceField F n π.V_R π.W_R) ℓ)
    (ι_u : AlgebraicClosure ℚ_[ℓ] ≃+* ℂ)
    (ρ_u : AlgClGaloisRep F ℓ n)
    (G_u : PGLForm (u.1.adicCompletion (adjointTraceField F n π.V_R π.W_R)) n)
    (proj_u : AbsGal F →* G_u.points)
    (hreal : RealizesProjectiveRep (adjointTraceField F n π.V_R π.W_R) ℓ u.1 ι_u ρ_u G_u proj_u)
    (v : HeightOneSpectrum (𝓞 F)) (α : Fin n → ℂ)
    (hα : ∀ i : Fin n, α i ≠ 0)
    (σ : AbsGal F)
    (hcp_map :
      let h : ℝ := π.shift + (1 - (n : ℝ)) / 2
      (Matrix.charpoly (ρ_u.toGL σ).val).map ι_u.toRingHom =
        ∏ i : Fin n,
          (Polynomial.X - Polynomial.C (((placeNorm F v : ℂ) ^ (-h : ℂ)) * α i)))
    (ha_mem : satakeAdjointTrace α ∈ adjointTraceField F n π.V_R π.W_R) :
    pglAdjointTrace (proj_u σ).1 =
      algebraMap (u.1.adicCompletion (adjointTraceField F n π.V_R π.W_R)) G_u.splitField
        (algebraMap (adjointTraceField F n π.V_R π.W_R)
          (u.1.adicCompletion (adjointTraceField F n π.V_R π.W_R))
          ⟨satakeAdjointTrace α, ha_mem⟩) := by
  rcases hreal.2 with ⟨emb, α₀, hemb_K, hact⟩
  apply emb.injective
  rw [← pglAdjointTrace_mapPGL, ← pglAdjointTrace_actPGL α₀, hact σ, hemb_K]
  let h : ℝ := π.shift + (1 - (n : ℝ)) / 2
  have hcp : (Matrix.charpoly (ρ_u.toGL σ).val) =
      ∏ i : Fin n,
        (Polynomial.X -
          Polynomial.C (ι_u.symm ((placeNorm F v : ℂ) ^ (-h : ℂ)) * ι_u.symm (α i))) := by
    have h1 := congr_arg (Polynomial.map ι_u.symm.toRingHom) hcp_map
    rw [Polynomial.map_map] at h1
    have hcomp : ι_u.symm.toRingHom.comp ι_u.toRingHom = RingHom.id _ := by
      ext x; exact ι_u.symm_apply_apply x
    rw [hcomp, Polynomial.map_id] at h1
    rw [h1, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact congrArg (Polynomial.X - Polynomial.C ·) (map_mul ι_u.symm _ (α i))
  have hqn_pos : 0 < placeNorm F v := by
    unfold placeNorm
    have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    exact Nat.card_pos
  have hqc_ne : (placeNorm F v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqn_pos)
  have hcpow_ne : ((placeNorm F v : ℂ) ^ (-h : ℂ)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h0 => hqc_ne h0.1
  have hc_ne : ι_u.symm ((placeNorm F v : ℂ) ^ (-h : ℂ)) ≠ 0 :=
    (map_ne_zero_iff ι_u.symm.toRingHom ι_u.symm.injective).mpr hcpow_ne
  have hα_ne : ∀ i : Fin n, ι_u.symm (α i) ≠ 0 := fun i =>
    (map_ne_zero_iff ι_u.symm.toRingHom ι_u.symm.injective).mpr (hα i)
  rw [pglAdjointTrace_of_charpoly_scaled_prod (ρ_u.toGL σ) _ hc_ne _ hα_ne hcp]
  change (∑ i : Fin n, ι_u.symm (α i)) * (∑ i : Fin n, (ι_u.symm (α i))⁻¹) - 1 =
    ι_u.symm ((∑ i : Fin n, α i) * (∑ i : Fin n, (α i)⁻¹) - 1)
  rw [map_sub, map_mul, map_one, map_sum, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => (map_inv₀ ι_u.symm (α i)).symm

/-- §17.3: No pair of distinct embeddings of `K_ad` into `\bar{ℚ}_ℓ` arising from
`((u₁, emb₁), (u₂, emb₂))` can be linked by a normalized graph `Γ_φ` (`φ = actPGL α`) under the
simultaneous projective Galois action. Proved in Lean from omission invariance of `K_ad`,
Frobenius adjoint traces of attached members, and `no_graph_of_adjoint_trace_ne`. -/
private theorem no_graph_between_distinct_embeddings
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    (π : NonSelfDualRank34Cusp F n)
    [NumberField (adjointTraceField F n π.V_R π.W_R)]
    (pubA : PublishedAdelicInputs F n π (adjointTraceField F n π.V_R π.W_R))
    (ℓ : ℕ) [Fact ℓ.Prime]
    (u₁ u₂ : PlacesAbove (adjointTraceField F n π.V_R π.W_R) ℓ)
    (emb₁ : (pubA.G_u ℓ u₁).splitField →+* AlgebraicClosure ℚ_[ℓ])
    (emb₂ : (pubA.G_u ℓ u₂).splitField →+* AlgebraicClosure ℚ_[ℓ])
    (hdiff :
      ∃ x : adjointTraceField F n π.V_R π.W_R,
        emb₁ (algebraMap (u₁.1.adicCompletion (adjointTraceField F n π.V_R π.W_R))
          (pubA.G_u ℓ u₁).splitField
          (algebraMap (adjointTraceField F n π.V_R π.W_R)
            (u₁.1.adicCompletion (adjointTraceField F n π.V_R π.W_R)) x)) ≠
        emb₂ (algebraMap (u₂.1.adicCompletion (adjointTraceField F n π.V_R π.W_R))
          (pubA.G_u ℓ u₂).splitField
          (algebraMap (adjointTraceField F n π.V_R π.W_R)
            (u₂.1.adicCompletion (adjointTraceField F n π.V_R π.W_R)) x)))
    (α : AutPGL n (AlgebraicClosure ℚ_[ℓ])) :
    ¬ ∀ g : AbsGal F,
      (mapPGL emb₁ (pubA.proj_u ℓ u₁ g).1, mapPGL emb₂ (pubA.proj_u ℓ u₂ g).1) ∈
        Subgroup.normalizer (graphSubgroup (actPGL α) : Set _) := by
  classical
  let K : IntermediateField ℚ ℂ := adjointTraceField F n π.V_R π.W_R
  rcases (pubA.member_valid ℓ u₁).1.2 with ⟨S₁, _, hS₁⟩
  rcases (pubA.member_valid ℓ u₂).1.2 with ⟨S₂, _, hS₂⟩
  let T : Finset (HeightOneSpectrum (𝓞 F)) := S₁ ∪ S₂
  have homit : adjointTraceFieldOutside F n π.V_R π.W_R T = K :=
    adjointTraceField_omission_invariant F n π.V_R π.W_R T (pubA.chebotarev_adjoint T)
  let f₁ : K →+* AlgebraicClosure ℚ_[ℓ] :=
    (emb₁.comp (algebraMap (u₁.1.adicCompletion K) (pubA.G_u ℓ u₁).splitField)).comp
      (algebraMap K (u₁.1.adicCompletion K))
  let f₂ : K →+* AlgebraicClosure ℚ_[ℓ] :=
    (emb₂.comp (algebraMap (u₂.1.adicCompletion K) (pubA.G_u ℓ u₂).splitField)).comp
      (algebraMap K (u₂.1.adicCompletion K))
  let σ₁ : K →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ] := RingHom.toRatAlgHom f₁
  let σ₂ : K →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ] := RingHom.toRatAlgHom f₂
  have hσne : σ₁ ≠ σ₂ := by
    intro heq
    rcases hdiff with ⟨x, hx⟩
    exact hx (congr_arg (fun φ : K →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ] => φ x) heq)
  rcases exists_unomitted_generator_ne_of_algHom_ne π.V_R π.W_R T homit σ₁ σ₂ hσne with
    ⟨v, β, hvT, hsat, hβne, hσ_beta⟩
  have hv₁ : v ∉ S₁ := fun h => hvT (Finset.mem_union_left S₂ h)
  have hv₂ : v ∉ S₂ := fun h => hvT (Finset.mem_union_right S₁ h)
  rcases pubA.neukirch_exists_frob v with ⟨w, g₀, hvw, hg₀⟩
  have ha_mem : satakeAdjointTrace β ∈ K :=
    IntermediateField.subset_adjoin ℚ _ ⟨v, β, hsat, hβne, rfl⟩
  have htr₁ : pglAdjointTrace (pubA.proj_u ℓ u₁ g₀).1 =
      algebraMap (u₁.1.adicCompletion K) (pubA.G_u ℓ u₁).splitField
        (algebraMap K (u₁.1.adicCompletion K) ⟨satakeAdjointTrace β, ha_mem⟩) :=
    pglAdjointTrace_proj_frob_eq π ℓ u₁ (pubA.ι_u ℓ u₁) (pubA.ρ_u ℓ u₁) (pubA.G_u ℓ u₁)
      (pubA.proj_u ℓ u₁) (pubA.pink_realizes_open ℓ u₁).1 v β hβne g₀
      ((hS₁ v hv₁).2.2 β hsat w hvw g₀ hg₀) ha_mem
  have htr₂ : pglAdjointTrace (pubA.proj_u ℓ u₂ g₀).1 =
      algebraMap (u₂.1.adicCompletion K) (pubA.G_u ℓ u₂).splitField
        (algebraMap K (u₂.1.adicCompletion K) ⟨satakeAdjointTrace β, ha_mem⟩) :=
    pglAdjointTrace_proj_frob_eq π ℓ u₂ (pubA.ι_u ℓ u₂) (pubA.ρ_u ℓ u₂) (pubA.G_u ℓ u₂)
      (pubA.proj_u ℓ u₂) (pubA.pink_realizes_open ℓ u₂).1 v β hβne g₀
      ((hS₂ v hv₂).2.2 β hsat w hvw g₀ hg₀) ha_mem
  let π₁ : AbsGal F →* PGL(n, AlgebraicClosure ℚ_[ℓ]) :=
    (mapPGL emb₁).comp ((pubA.G_u ℓ u₁).points.subtype.comp (pubA.proj_u ℓ u₁))
  let π₂ : AbsGal F →* PGL(n, AlgebraicClosure ℚ_[ℓ]) :=
    (mapPGL emb₂).comp ((pubA.G_u ℓ u₂).points.subtype.comp (pubA.proj_u ℓ u₂))
  have hne_tr : pglAdjointTrace (π₁ g₀) ≠ pglAdjointTrace (π₂ g₀) := by
    change pglAdjointTrace (mapPGL emb₁ (pubA.proj_u ℓ u₁ g₀).1) ≠
      pglAdjointTrace (mapPGL emb₂ (pubA.proj_u ℓ u₂ g₀).1)
    rw [pglAdjointTrace_mapPGL, pglAdjointTrace_mapPGL, htr₁, htr₂]
    exact hσ_beta
  intro hnorm
  exact no_graph_of_adjoint_trace_ne hn2 π₁ π₂ α hnorm g₀ hne_tr

/-! ### Parts (C)–(F) Assembled -/

/-- **Theorem H, Parts (C)–(F) (§17.3, §18, §19):**
Under Alternative (2) (`TheoremHAlt2 π`), establishes omission invariance of `K_ad`, simultaneous
openness at every prime `ℓ`, smooth reductive integral models outside a finite set `S_bad`,
residual commutator image eq. (18.2), simultaneous adelic projective commutator image eq. (17.2),
and split-prime standard lattice image `SL_n(ℤ_ℓ)`. -/
theorem theorem_H_adelic
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : NonSelfDualRank34Cusp F n)
    [hfinK : FiniteDimensional ℚ (adjointTraceField F n π.V_R π.W_R)]
    (pubA : letI : NumberField (adjointTraceField F n π.V_R π.W_R) := ⟨⟩
      PublishedAdelicInputs F n π (adjointTraceField F n π.V_R π.W_R)) :
    letI : NumberField (adjointTraceField F n π.V_R π.W_R) := ⟨⟩
    TheoremHAdelicConclusionOver π (adjointTraceField F n π.V_R π.W_R) := by
  classical
  have hn3 : 3 ≤ n := by
    rcases π.rank_three_or_four with rfl | rfl <;> omega
  have hn2 : 2 ≤ n := by omega
  let : NumberField (adjointTraceField F n π.V_R π.W_R) := ⟨⟩
  let K : IntermediateField ℚ ℂ := adjointTraceField F n π.V_R π.W_R
  let D : ℕ := n * n - 1
  let d_dim : ℕ := Module.finrank ℚ K * D
  let N_bound : ℕ :=
    max (max (2 * pubA.bezout_C_jac) (2 * pubA.bezout_C_ord * pubA.bezout_B ^ d_dim + 1))
      (max (2 * D) (max (2 * n * (n - 1) + 2) (max (2 * n + 1) 2)))
  let S_bad : Finset ℕ := pubA.S₀ ∪ Finset.range (N_bound + 1)
  have hS_sub : pubA.S₀ ⊆ S_bad := Finset.subset_union_left
  have hret_gt : ∀ ℓ : RetainedPrime S_bad, N_bound < ℓ.1 := fun ℓ => by
    by_contra hle
    exact ℓ.2.2 (Finset.mem_union_right _ (Finset.mem_range.mpr (by omega)))
  have hbounds_gt : ∀ ℓ : RetainedPrime S_bad,
      2 * pubA.bezout_C_jac ≤ ℓ.1 ∧
      2 * pubA.bezout_C_ord * pubA.bezout_B ^ (Module.finrank ℚ K * (n * n - 1)) < ℓ.1 ∧
      2 * (n * n - 1) ≤ ℓ.1 ∧
      2 * n * (n - 1) + 2 < ℓ.1 ∧
      ℓ.1 ≠ 2 := by
    intro ℓ
    have hgt := hret_gt ℓ
    dsimp only [N_bound, d_dim, D] at hgt
    omega
  let liftPrime : RetainedPrime S_bad → RetainedPrime pubA.S₀ :=
    fun ℓ => ⟨ℓ.1, ℓ.2.1, fun h => ℓ.2.2 (hS_sub h)⟩
  let liftPlace : RetainedPlace K S_bad → RetainedPlace K pubA.S₀ :=
    fun p => ⟨liftPrime p.1, p.2⟩
  have heq172 := adelic_eq172 hn2 pubA S_bad hS_sub hbounds_gt
  refine ⟨?_, pubA.E, pubA.fieldE, pubA.numFieldE, pubA.galoisE, pubA.embedKE, S_bad,
    pubA.ι_u, pubA.ρ_u, pubA.G_u, pubA.proj_u,
    (fun p => pubA.M_u (liftPlace p)),
    (fun p => pubA.projInt_u (liftPlace p)),
    ?_, ?_, heq172, ?_⟩
  · intro T
    exact adjointTraceField_omission_invariant F n π.V_R π.W_R T (pubA.chebotarev_adjoint T)
  · intro ℓ _
    refine ⟨fun u => ⟨(pubA.member_valid ℓ u).1, (pubA.member_valid ℓ u).2,
        (pubA.pink_realizes_open ℓ u).1⟩, ?_⟩
    have hno_graph_emb :
        ∀ (u₁ u₂ : PlacesAbove K ℓ)
          (emb₁ : (pubA.G_u ℓ u₁).splitField →+* AlgebraicClosure ℚ_[ℓ])
          (emb₂ : (pubA.G_u ℓ u₂).splitField →+* AlgebraicClosure ℚ_[ℓ]),
          (∃ x : K,
            emb₁ (algebraMap (u₁.1.adicCompletion K) (pubA.G_u ℓ u₁).splitField
              (algebraMap K (u₁.1.adicCompletion K) x)) ≠
            emb₂ (algebraMap (u₂.1.adicCompletion K) (pubA.G_u ℓ u₂).splitField
              (algebraMap K (u₂.1.adicCompletion K) x))) →
          ∀ (α : AutPGL n (AlgebraicClosure ℚ_[ℓ])),
            ¬ ∀ g : AbsGal F,
              (mapPGL emb₁ (pubA.proj_u ℓ u₁ g).1, mapPGL emb₂ (pubA.proj_u ℓ u₂ g).1) ∈
                Subgroup.normalizer (graphSubgroup (actPGL α) : Set _) :=
      fun u₁ u₂ emb₁ emb₂ hdiff α =>
        no_graph_between_distinct_embeddings hn2 π pubA ℓ u₁ u₂ emb₁ emb₂ hdiff α
    have hindiv_open : ∀ u : PlacesAbove K ℓ,
        letI : TopologicalSpace (pubA.G_u ℓ u).points := (pubA.G_u ℓ u).pointsTopology
        IsOpen ((pubA.proj_u ℓ u).range : Set (pubA.G_u ℓ u).points) :=
      fun u => (pubA.pink_realizes_open ℓ u).2
    rcases pubA.goII_lie_openness ℓ hno_graph_emb hindiv_open with
      ⟨L, instR, instA, M, hperf, hsurj, hopen⟩
    let : ∀ u, LieRing (L u) := instR
    let : ∀ u, LieAlgebra ℚ_[ℓ] (L u) := instA
    have : Finite (PlacesAbove K ℓ) := finite_placesAbove K ℓ
    have : Fintype (PlacesAbove K ℓ) := Fintype.ofFinite _
    have hMtop : M = ⊤ :=
      lie_ideal_eq_top_of_surj_perfect_factors hperf M hsurj
    exact hopen hMtop
  · intro ℓ
    exact ⟨fun u => (pubA.integral_model_props ⟨liftPrime ℓ, u⟩).isModel,
      adelic_eq182 pubA (liftPrime ℓ) (hbounds_gt ℓ).1 (hbounds_gt ℓ).2.1⟩
  · intro ℓ hsplit u
    have hndvd : ¬ ℓ.1 ∣ n := by
      intro hdvd
      have hle : ℓ.1 ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hgt := hret_gt ℓ
      dsimp only [N_bound] at hgt
      omega
    exact adelic_split_lattice hn3 pubA S_bad hS_sub heq172 ℓ hndvd hsplit u

/-! ### Master Theorem H (the paper, §17.1) -/

/-- **Theorem H (the paper, §17.1):**
Let `π` be a regular algebraic cuspidal automorphic representation of `GL_n(𝔸_F)` (`n = 3` or `4`)
over a totally real or CM field `F` without an ordinary multiplier. Then:
- **(A)** Exactly one of `TheoremHAlt1 π` (positive density of good trace-zero places and every
  member induced from a proper open subgroup of index dividing `n`) or `TheoremHAlt2 π` (density `0`
  and every member strongly irreducible with connected derived monodromy `SL_n`) holds;
- **(B)** If `F` is a CM field of class number `1` and the finite semisimple Weil inertia of `π`
  is scalar at every finite place, then `TheoremHAlt2 π` holds;
- **(C)–(F)** Under `TheoremHAlt2 π`, over the adjoint trace field `K_ad = ℚ(a_v : v good)`
  (omission-invariant): at every prime `ℓ` the simultaneous projective image is open in
  `∏_{u | ℓ} G_u(K_u)`; outside a finite set `S_bad` of rational primes smooth reductive integral
  models `M_u` exist with residual commutator image eq. (18.2); the simultaneous adelic projective
  image of the closed commutator subgroup `Δ_F` satisfies eq. (17.2)
  (`im_proj(Δ_F) = ∏_{ℓ ∉ S_bad} ∏_{u | ℓ} P_u^+`); and at retained primes split completely in a
  fixed Galois coefficient field `E`, the image of `Δ_F` on each standard `ℤ_ℓ`-lattice equals
  `SL_n(ℤ_ℓ)`. -/
theorem theorem_H
    {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : NonSelfDualRank34Cusp F n)
    (pub : PublishedInputs F n π) :
    TheoremHConclusion π :=
  ⟨theorem_H_dichotomy π pub.toPublishedDichotomyInputs,
   fun hcm hcl hinert => theorem_H_cm_class_number_one π pub.toPublishedDichotomyInputs hcm hcl hinert,
   fun h2 => by
     rcases pub.adelic h2 with ⟨hfinK, hpubA⟩
     have : FiniteDimensional ℚ (adjointTraceField F n π.V_R π.W_R) := hfinK
     let : NumberField (adjointTraceField F n π.V_R π.W_R) := ⟨⟩
     exact ⟨hfinK, theorem_H_adelic π (Classical.choice hpubA)⟩⟩

/-! ### Compiled Non-Vacuity / Joint-Consistency Witness -/

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Compiled non-vacuity and joint-consistency witness for Theorem H's interfaces and core
machinery: simultaneously exhibits:
1. Natural density `0` on `ℚ` (`hasPlaceDensity_empty_rat`);
2. A concrete split smooth reductive integral model over `ℤ_5` (`n = 3`) with a nontrivial
   element in `P_u^+` (`sampleUnipSL3Z5_mem_PuPlus`);
3. A concrete non-split unitary model `PGU_3 / PSU_3` over `𝔽_3` (split over `𝔽_9`) with a
   nontrivial element in `G_u(𝔽_3)^+` (`sampleUnipSU3F3_coverRes_ne_one`);
4. Non-vacuity of `PreservesNondegenForm` on `Sp4Subgroup ℚ` and `OSubgroup ℚ 3 1`;
5. Non-vacuity of the `5`-adic `3`-rd root of principal units (`exists_nth_root_principal_unit_padicInt`);
6. Non-vacuity of the `SL_3(ℤ_5)` Steinberg commutator (`transvectionSL_mem_commutator`). -/
theorem theorem_H_interfaces_jointly_consistent :
    HasPlaceDensity ℚ ∅ 0 ∧
    (∃ g : (splitIntegralPGLModel ℤ_[5] 3).intPoints,
      g ∈ (splitIntegralPGLModel ℤ_[5] 3).PuPlus ∧ g ≠ 1) ∧
    (∃ x : unitaryModelF3.scResPoints, unitaryModelF3.scCoverRes x ≠ 1) ∧
    PreservesNondegenForm (Sp4Subgroup ℚ) ∧
    PreservesNondegenForm (OSubgroup ℚ 3 1) ∧
    (∃ v : ℤ_[5], v ^ 3 = (1 + 5 : ℤ_[5]) ∧ IsUnit v) ∧
    (transvectionSL (n := 3) (R := ℤ_[5]) 0 1 Fin.zero_ne_one 1 ∈ commutator (SL(3, ℤ_[5]))) := by
  have hdet1 : (1 : Matrix (Fin 3) (Fin 3) ℚ).det ≠ 0 := by
    rw [Matrix.det_one]; exact one_ne_zero
  refine ⟨hasPlaceDensity_empty_rat, ?_, ?_,
    Sp4Subgroup_preservesNondegenForm ℚ,
    OSubgroup_preservesNondegenForm (1 : Matrix (Fin 3) (Fin 3) ℚ) hdet1,
    ?_,
    transvectionSL_mem_commutator (by omega : 3 ≤ 3) 0 1 Fin.zero_ne_one 1⟩
  · exact ⟨_, sampleUnipSL3Z5_mem_PuPlus⟩
  · exact ⟨⟨Matrix.SpecialLinearGroup.map unitaryModelF3.resHom sampleUnipSU3F3,
      sampleUnipSU3F3_mem_scResPoints⟩, sampleUnipSU3F3_coverRes_ne_one⟩
  · have hnorm : ‖((1 + 5 : ℤ_[5]) - 1 : ℤ_[5])‖ < 1 := by
      have hsub : ((1 + 5 : ℤ_[5]) - 1 : ℤ_[5]) = (5 : ℤ_[5]) := by ring
      rw [hsub]
      have h5 : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := PadicInt.norm_p
      rw [h5]
      norm_num
    exact exists_nth_root_principal_unit_padicInt (by decide : ¬ 5 ∣ 3) (1 + 5 : ℤ_[5]) hnorm

end TraceZeroAdelic.Paper
