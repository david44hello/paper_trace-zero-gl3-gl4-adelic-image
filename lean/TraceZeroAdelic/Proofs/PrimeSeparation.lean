-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.AdelicProjectiveImage

@[expose] public section

/-!
# Section 19.2: Separating Residue Characteristics, `SL_2(𝔽_ℓ)` Normalizer Squares, Eigenvalue Ratios, and Goursat Profinite Product Surjectivity

Formalizes all own steps of Section 19.2 of the paper:
1. `finite_simple_quotient_kills_pro_p`: every continuous surjection from a topologically perfect
   group `P` onto a nontrivial finite simple group `Q` is nonabelian and kills any normal pro-`ℓ`
   subgroup `C₁ ⊴ P`.
2. `sl2_normalizer_squares_PSL` and `sl2_normalizer_squares_PSU`: both `PSL_n(κ)` and `PSU_n(κ)`
   (in odd prime characteristic `ℓ`, `n ≥ 2`) contain an element `u` of order `ℓ` whose normalizer
   induces all square powers `u^{a^2}` (`a ∈ (ZMod ℓ)ˣ`), via an embedded `SL_2(𝔽_ℓ)` (preserving a
   hyperbolic Hermitian plane `δ · [[0, 1], [-1, 0]]` with `σ(δ) = -δ` in the unitary case).
3. `eigenvalue_ratio_bound_of_square_conj`: in `PGL(n, K)` over an algebraically closed field `K`
   with `(ℓ : K) ≠ 0` (`ℓ` odd prime, `n ≥ 2`), an element of order `ℓ` whose projective conjugacy
   class contains all its square powers forces `(ℓ - 1) / 2 ≤ n * (n - 1)`; hence for
   `2 * n * (n - 1) + 1 < ℓ`, no such element exists (separating distinct residue characteristics
   `ℓ ≠ r` without a catalogue of exceptional isomorphisms).
4. `nonabelian_simple_quotient_factors_through_coord`: a surjection from a finite product
   `∏_{j ∈ S} P_j` onto a nonabelian simple group `Q` factors through a single coordinate `P_j`.
5. `goursat_profinite_product_surjective`: a closed subgroup `H ≤ ∏_{i ∈ I} P_i` surjecting onto
   each factor `P_i`, where distinct factors share no nontrivial finite nonabelian simple continuous
   quotient and every nontrivial finite continuous quotient of `P_i` maps onto a finite nonabelian
   simple group, equals the full product `⊤` (eq. (17.2)).
-/

noncomputable section

open Matrix Finset P102_1D.AdelicProjective
open scoped MatrixGroups

namespace TraceZeroAdelic.PrimeSeparation

/-! ### 1. Finite Simple Quotients of Topologically Perfect Groups Kill Pro-`ℓ` Subgroups -/

/-- §19.2: Every continuous surjection `φ : P →* Q` from a topologically perfect topological group
`P` (`(commutator P).topologicalClosure = ⊤`) onto a nontrivial finite discrete simple group `Q`
has `Q` nonabelian and kills every normal pro-`ℓ` subgroup `C₁ ⊴ P`. -/
theorem finite_simple_quotient_kills_pro_p
    {P Q : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [IsSimpleGroup Q]
    (hperf : (commutator P).topologicalClosure = ⊤)
    {ℓ : ℕ} [Fact ℓ.Prime]
    (C₁ : Subgroup P) [C₁.Normal]
    (φ : P →* Q) (hcont : Continuous φ) (hsurj : Function.Surjective φ)
    (hC₁p : IsPGroup ℓ (C₁.map φ)) :
    (¬ ∀ a b : Q, a * b = b * a) ∧ C₁ ≤ φ.ker := by
  have hnonab : ¬ ∀ a b : Q, a * b = b * a := by
    intro hab
    have hcomm_le : commutator P ≤ φ.ker := by
      rw [commutator, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
      rw [hab (φ a) (φ b)]
      group
    have hker_closed : IsClosed (φ.ker : Set P) := by
      have h1 : (φ.ker : Set P) = φ ⁻¹' {(1 : Q)} := rfl
      rw [h1]
      exact (isClosed_discrete {(1 : Q)}).preimage hcont
    have htop_le : (commutator P).topologicalClosure ≤ φ.ker :=
      Subgroup.topologicalClosure_minimal _ hcomm_le hker_closed
    rw [hperf] at htop_le
    obtain ⟨x, y, hxy⟩ := exists_pair_ne Q
    obtain ⟨px, rfl⟩ := hsurj x
    obtain ⟨py, rfl⟩ := hsurj y
    have hx1 : φ px = 1 := htop_le (Subgroup.mem_top px)
    have hy1 : φ py = 1 := htop_le (Subgroup.mem_top py)
    exact hxy (hx1.trans hy1.symm)
  refine ⟨hnonab, ?_⟩
  have : (C₁.map φ).Normal := Subgroup.Normal.map ‹C₁.Normal› φ hsurj
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (C₁.map φ) with hbot | htop
  · intro c hc
    rw [MonoidHom.mem_ker]
    have hmem : φ c ∈ C₁.map φ := ⟨c, hc, rfl⟩
    rwa [hbot, Subgroup.mem_bot] at hmem
  · exfalso
    -- `C₁.map φ = ⊤`, so `Q` itself is a finite `ℓ`-group, hence has nontrivial center!
    have hQp : IsPGroup ℓ Q := by
      intro q
      have hq : q ∈ C₁.map φ := by rw [htop]; trivial
      rcases hC₁p ⟨q, hq⟩ with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simpa using congr_arg Subtype.val hk
    have : Fintype Q := Fintype.ofFinite Q
    have hZnt : Nontrivial (Subgroup.center Q) := IsPGroup.center_nontrivial hQp
    have hZne : Subgroup.center Q ≠ ⊥ := by
      intro hbotZ
      obtain ⟨a, b, hab⟩ := exists_pair_ne (Subgroup.center Q)
      apply hab
      apply Subtype.ext
      have ha : (a : Q) = 1 := by simpa [hbotZ] using a.2
      have hb : (b : Q) = 1 := by simpa [hbotZ] using b.2
      exact ha.trans hb.symm
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with hZb | hZt
    · exact hZne hZb
    · apply hnonab
      intro a b
      have ha : a ∈ Subgroup.center Q := by rw [hZt]; trivial
      exact (Subgroup.mem_center_iff.mp ha b).symm

/-! ### 2. `SL_2(𝔽_ℓ)` Unipotent Normalizer Squares in `PSL_n` and `PSU_n` -/

/-- Upper-triangular unipotent `u = E_{0, 1}(1) ∈ SL(n, R)` (`n ≥ 2`). -/
def sl2Unip {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] : SL(n, R) :=
  ⟨Matrix.transvection (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) (1 : R),
    Matrix.det_transvection_of_ne (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n)
      (by simp [Fin.ext_iff]) (1 : R)⟩

/-- Diagonal torus element `d(a) = diag(a, a⁻¹, 1, ..., 1) ∈ SL(n, R)` (`n ≥ 2`, `a : Rˣ`). -/
def sl2Diag {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (a : Rˣ) : SL(n, R) :=
  let v : Fin n → R := fun i =>
    if i.val = 0 then (a : R) else if i.val = 1 then ((a⁻¹ : Rˣ) : R) else 1
  ⟨Matrix.diagonal v, by
    rw [Matrix.det_diagonal]
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hsplit : ∏ i : Fin n, v i =
        v ⟨0, by omega⟩ * (v ⟨1, by omega⟩ * ∏ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, v i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, by omega⟩)]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
    rw [hsplit]
    have hrest : ∏ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, v i = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      have h1 : i.val ≠ 1 := fun h => hi.1 (Fin.ext h)
      have h0 : i.val ≠ 0 := fun h => hi.2.1 (Fin.ext h)
      simp [v, h0, h1]
    rw [hrest, mul_one]
    simp [v]⟩

/-- Powers of `sl2Unip`: `(sl2Unip hn R)^k = transvection 0 1 k`. -/
theorem sl2Unip_pow {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] (k : ℕ) :
    ((sl2Unip hn R) ^ k).1 = Matrix.transvection ⟨0, by omega⟩ ⟨1, by omega⟩ (k : R) := by
  induction k with
  | zero =>
    simp [Matrix.transvection_zero]
  | succ k ih =>
    rw [pow_succ]
    change ((sl2Unip hn R) ^ k).1 * (sl2Unip hn R).1 = _
    rw [ih]
    change Matrix.transvection (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) (k : R) *
      Matrix.transvection (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) (1 : R) = _
    rw [Matrix.transvection_mul_transvection_same _ _ (by simp [Fin.ext_iff]), Nat.cast_succ]

/-- Conjugating `sl2Unip` by `sl2Diag a` scales the off-diagonal entry by `a^2`. -/
theorem sl2Diag_conj_sl2Unip {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (a : Rˣ) :
    (sl2Diag hn a * sl2Unip hn R * (sl2Diag hn a)⁻¹).1 =
      Matrix.transvection ⟨0, by omega⟩ ⟨1, by omega⟩ ((a : R) * (a : R)) := by
  have hinv : ((sl2Diag hn a)⁻¹ : SL(n, R)) = sl2Diag hn a⁻¹ := by
    apply (eq_inv_of_mul_eq_one_right _).symm
    apply Subtype.ext
    change (sl2Diag hn a).1 * (sl2Diag hn a⁻¹).1 = 1
    ext i j
    simp only [sl2Diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i.val = 0
      · simp [h0]
      · by_cases h1 : i.val = 1
        · simp [h1]
        · simp [h0, h1]
    · simp [hij]
  change (sl2Diag hn a).1 * (sl2Unip hn R).1 * ((sl2Diag hn a)⁻¹ : SL(n, R)).1 = _
  rw [hinv]
  ext i j
  simp only [sl2Diag, sl2Unip, Matrix.transvection, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.ext_iff]
  split_ifs <;> try omega
  all_goals simp [Units.mul_inv, Units.inv_mul]

/-- §19.2 (Split case `PSL_n(κ)`): In any field `κ` of prime characteristic `ℓ` and `n ≥ 2`,
the image `u` of `sl2Unip` in `PGL(n, κ)` lies in `im(SL_n(κ) → PGL_n(κ))`, has exact order `ℓ`,
and for every `a : (ZMod ℓ)ˣ` is conjugate by `toPGL (sl2Diag a)` to `u ^ ((a * a : ZMod ℓ).val)`. -/
theorem sl2_normalizer_squares_PSL {n ℓ : ℕ} (hn : 2 ≤ n) [Fact ℓ.Prime]
    {κ : Type*} [Field κ] [CharP κ ℓ] :
    let u : PGL(n, κ) := Matrix.SpecialLinearGroup.toPGL (sl2Unip hn κ)
    u ^ ℓ = 1 ∧ u ≠ 1 ∧
      ∀ a : (ZMod ℓ)ˣ, ∃ d : SL(n, κ),
        Matrix.SpecialLinearGroup.toPGL d * u * (Matrix.SpecialLinearGroup.toPGL d)⁻¹ =
          u ^ ((a * a : (ZMod ℓ)ˣ).val.val) := by
  have hℓ : ℓ.Prime := Fact.out
  intro u
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_pow]
    have hpow : (sl2Unip hn κ) ^ ℓ = 1 := by
      apply Subtype.ext
      rw [sl2Unip_pow, CharP.cast_eq_zero, Matrix.transvection_zero]
      rfl
    rw [hpow, map_one]
  · intro hu1
    change Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL (sl2Unip hn κ)) = 1 at hu1
    rw [Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.center_eq_range_scalar] at hu1
    rcases hu1 with ⟨c, hc⟩
    have h01 := congr_arg (fun g : GL (Fin n) κ => g.val ⟨0, by omega⟩ ⟨1, by omega⟩) hc
    have hsc : (Matrix.GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) κ).val
        ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
      rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_apply_ne _ (by simp [Fin.ext_iff])]
    have hu01 : (Matrix.SpecialLinearGroup.toGL (sl2Unip hn κ)).val
        ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
      change (Matrix.transvection (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) (1 : κ))
        ⟨0, by omega⟩ ⟨1, by omega⟩ = 1
      simp [Matrix.transvection, Fin.ext_iff]
    rw [hsc, hu01] at h01
    exact zero_ne_one h01
  · intro a
    -- Map `a : (ZMod ℓ)ˣ` into `κˣ` via `ZMod.castHom`
    let f : ZMod ℓ →+* κ := ZMod.castHom (dvd_refl ℓ) κ
    let aκ : κˣ := Units.map f.toMonoidHom a
    refine ⟨sl2Diag hn aκ, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow]
    congr 1
    apply Subtype.ext
    rw [sl2Diag_conj_sl2Unip, sl2Unip_pow]
    congr 1
    have hcast : ((a * a : (ZMod ℓ)ˣ).val.val : κ) = f (a.val * a.val) := by
      change ((ZMod.val (a.val * a.val) : ℕ) : κ) = f (a.val * a.val)
      rw [← map_natCast f, ZMod.natCast_zmod_val]
    rw [hcast, map_mul]
    rfl

/-- §19.2 (Unitary case `PSU_n(κ)`): Over a field `κ₂` of odd prime characteristic `ℓ` with an
involution `σ : κ₂ ≃+* κ₂` (`σ ≠ id`, `σ ∘ σ = id`), there exists a nonzero trace-zero element
`δ ∈ κ₂ˣ` (`σ δ = -δ`), and the nondegenerate Hermitian matrix `H = (δ · [[0, 1], [-1, 0]]) ⊕ I_{n-2}`
is preserved by the entire embedded `SL_2(𝔽_ℓ)` (in particular BOTH `sl2Unip` and `sl2Diag a` for
`a ∈ (ZMod ℓ)ˣ`), giving an order-`ℓ` unipotent in `PSU(H)` normalized with all square powers! -/
theorem sl2_normalizer_squares_PSU {n ℓ : ℕ} (hn : 2 ≤ n) [Fact ℓ.Prime] (_hℓ2 : ℓ ≠ 2)
    {κ₂ : Type*} [Field κ₂] [CharP κ₂ ℓ]
    (σ : κ₂ ≃+* κ₂) (hσ_ne : σ ≠ RingEquiv.refl κ₂) (hσ_inv : ∀ x, σ (σ x) = x) :
    ∃ H : Matrix (Fin n) (Fin n) κ₂,
      IsUnit H.det ∧ (H.map σ.toRingHom).transpose = H ∧
      ((sl2Unip hn κ₂).1.map σ.toRingHom).transpose * H * (sl2Unip hn κ₂).1 = H ∧
      ∀ a : (ZMod ℓ)ˣ,
        let f : ZMod ℓ →+* κ₂ := ZMod.castHom (dvd_refl ℓ) κ₂
        let aκ : κ₂ˣ := Units.map f.toMonoidHom a
        ((sl2Diag hn aκ).1.map σ.toRingHom).transpose * H * (sl2Diag hn aκ).1 = H := by
  -- Step 1: Construct nonzero `δ ∈ κ₂` with `σ δ = -δ`.
  have hδ_ex : ∃ δ : κ₂, δ ≠ 0 ∧ σ δ = -δ := by
    have hx_ex : ∃ x : κ₂, σ x ≠ x := by
      by_contra h
      push Not at h
      exact hσ_ne (RingEquiv.ext h)
    rcases hx_ex with ⟨x, hx⟩
    refine ⟨x - σ x, sub_ne_zero.mpr hx.symm, ?_⟩
    rw [map_sub, hσ_inv]
    ring
  rcases hδ_ex with ⟨δ, hδ0, hσδ⟩
  -- Step 2: Define `H = (δ · [[0, 1], [-1, 0]]) ⊕ I_{n-2}`.
  let H : Matrix (Fin n) (Fin n) κ₂ := Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 1 then δ
    else if i.val = 1 ∧ j.val = 0 then -δ
    else if 2 ≤ i.val ∧ i = j then 1
    else 0
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · -- `det H` is a unit (`H` is invertible with explicit inverse `H⁻¹ = (-δ⁻¹ · [[0, 1], [-1, 0]]) ⊕ I_{n-2}`)
    let Hinv : Matrix (Fin n) (Fin n) κ₂ := Matrix.of fun i j =>
      if i.val = 0 ∧ j.val = 1 then -δ⁻¹
      else if i.val = 1 ∧ j.val = 0 then δ⁻¹
      else if 2 ≤ i.val ∧ i = j then 1
      else 0
    have hmul : H * Hinv = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hi0 : i.val = 0
      · rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · by_cases hj0 : j.val = 0
          · have hij : i = j := Fin.ext (hi0.trans hj0.symm)
            simp [H, Hinv, hj0, hij, mul_inv_cancel₀ hδ0]
          · have hij : i ≠ j := fun h => hj0 (h ▸ hi0)
            simp [H, Hinv, hi0, hj0, hij]
        · intro k _ hk1
          have hk : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
          simp [H, hi0, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hi1 : i.val = 1
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · by_cases hj1 : j.val = 1
            · have hij : i = j := Fin.ext (hi1.trans hj1.symm)
              simp [H, Hinv, hj1, hij, mul_inv_cancel₀ hδ0]
            · have hij : i ≠ j := fun h => hj1 (h ▸ hi1)
              simp [H, Hinv, hi1, hj1, hij]
          · intro k _ hk0
            have hk : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
            simp [H, hi1, hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hi2 : 2 ≤ i.val := by omega
          rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij; simp [H, Hinv, hi0, hi1, hi2]
            · simp [H, Hinv, hi0, hi1, hi2, hij]
          · intro k _ hki
            simp [H, hi0, hi1, hi2, Ne.symm hki]
          · intro h; exact absurd (Finset.mem_univ _) h
    have hdet : H.det * Hinv.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Hinv.det, hdet⟩
  · -- `H` is Hermitian: `(H.map σ)ᵀ = H`
    ext i j
    simp only [H, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
    by_cases h1 : j.val = 0 ∧ i.val = 1
    · rcases h1 with ⟨hj0, hi1⟩
      simp [hj0, hi1, hσδ]
    · by_cases h2 : j.val = 1 ∧ i.val = 0
      · rcases h2 with ⟨hj1, hi0⟩
        simp [hj1, hi0, map_neg, hσδ]
      · by_cases h3 : 2 ≤ j.val ∧ j = i
        · rcases h3 with ⟨hj2, rfl⟩
          have hj0 : j.val ≠ 0 := by omega
          have hj1 : j.val ≠ 1 := by omega
          simp [hj0, hj1, hj2]
        · have h1' : ¬ (i.val = 0 ∧ j.val = 1) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
          have h2' : ¬ (i.val = 1 ∧ j.val = 0) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
          have h3' : ¬ (2 ≤ i.val ∧ i = j) := fun ⟨a, b⟩ => h3 ⟨b ▸ a, b.symm⟩
          simp [h1, h2, h3, h1', h2', h3']
  · -- `sl2Unip` preserves `H`! (Entries of `sl2Unip` are `0, 1`, fixed by `σ`!)
    have hfix : (sl2Unip hn κ₂).1.map σ.toRingHom = (sl2Unip hn κ₂).1 := by
      ext i j
      simp only [sl2Unip, Matrix.map_apply, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply]
      split_ifs <;> simp
    rw [hfix]
    ext i j
    rw [Matrix.mul_apply]
    have hrow : ∀ k : Fin n, ((sl2Unip hn κ₂).1.transpose * H) i k =
        H i k + (if i.val = 1 then H ⟨0, by omega⟩ k else 0) := by
      intro k
      rw [Matrix.mul_apply]
      have hT : ∀ r : Fin n, (sl2Unip hn κ₂).1.transpose i r =
          (if r = i then 1 else 0) + (if r.val = 0 ∧ i.val = 1 then 1 else 0) := by
        intro r
        change (Matrix.transvection (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) (1 : κ₂)) r i = _
        simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
          Fin.ext_iff]
        split_ifs <;> try omega
        all_goals rfl
      simp_rw [hT, add_mul]
      rw [Finset.sum_add_distrib]
      have s1 : ∑ r : Fin n, (if r = i then (1 : κ₂) else 0) * H r k = H i k := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hri; simp [hri]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s2 : ∑ r : Fin n, (if r.val = 0 ∧ i.val = 1 then (1 : κ₂) else 0) * H r k =
          if i.val = 1 then H ⟨0, by omega⟩ k else 0 := by
        by_cases hi1 : i.val = 1
        · rw [ite_eq_left_iff.mpr (fun h => absurd hi1 h), Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [hi1]
          · intro r _ hr0
            have : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hi1)]
          exact Finset.sum_eq_zero fun r _ => by simp [hi1]
      rw [s1, s2]
    have hcol : ∀ k : Fin n, (sl2Unip hn κ₂).1 k j =
        (if k = j then 1 else 0) + (if k.val = 0 ∧ j.val = 1 then 1 else 0) := by
      intro k
      change (Matrix.transvection (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) (1 : κ₂)) k j = _
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        Fin.ext_iff]
      split_ifs <;> try omega
      all_goals rfl
    simp_rw [hrow, hcol, mul_add]
    rw [Finset.sum_add_distrib]
    have t1 : ∑ k : Fin n, (H i k + if i.val = 1 then H ⟨0, by omega⟩ k else 0) *
        (if k = j then (1 : κ₂) else 0) =
        H i j + (if i.val = 1 then H ⟨0, by omega⟩ j else 0) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have t2 : ∑ k : Fin n, (H i k + if i.val = 1 then H ⟨0, by omega⟩ k else 0) *
        (if k.val = 0 ∧ j.val = 1 then (1 : κ₂) else 0) =
        if j.val = 1 then H i ⟨0, by omega⟩ + (if i.val = 1 then H ⟨0, by omega⟩ ⟨0, by omega⟩ else 0) else 0 := by
      by_cases hj1 : j.val = 1
      · rw [ite_eq_left hj1, Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [hj1]
        · intro k _ hk0
          have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hj1]
        exact Finset.sum_eq_zero fun k _ => by simp [hj1]
    rw [t1, t2]
    -- Check `H ⟨0, _⟩ ⟨0, _⟩ = 0` and `(if i = 1 then H 0 j) + (if j = 1 then H i 0) = 0`!
    by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
    · simp [H, hi1, hj1]
    · have hij : i ≠ j := fun h => hj1 (h ▸ hi1)
      by_cases hj0 : j.val = 0 <;> simp [H, hi1, hj1, hj0, hij]
    · have hij : i ≠ j := fun h => hi1 (h.symm ▸ hj1)
      by_cases hi0 : i.val = 0
      · simp [H, hj1, hi0]
      · have hne0 : i ≠ ⟨0, by omega⟩ := fun h => hi0 (congr_arg Fin.val h)
        simp [H, hi1, hj1, hi0, hij, hne0]
    · simp [hi1, hj1]
  · -- `sl2Diag aκ` preserves `H`! (Entries of `sl2Diag aκ` lie in the prime subfield, fixed by `σ`!)
    intro a f aκ
    have hσ_fix_f : ∀ x : ZMod ℓ, σ (f x) = f x := by
      intro x
      have hx : x = ((ZMod.val x : ℕ) : ZMod ℓ) := (ZMod.natCast_zmod_val x).symm
      rw [hx, map_natCast, map_natCast]
    have hfix : (sl2Diag hn aκ).1.map σ.toRingHom = (sl2Diag hn aκ).1 := by
      ext i j
      simp only [sl2Diag, Matrix.map_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceIte]; exact hσ_fix_f a.val
        · by_cases h1 : i.val = 1
          · simp only [h1, ↓reduceIte]; exact hσ_fix_f (a⁻¹).val
          · simp [h0, h1]
      · simp [hij]
    rw [hfix]
    ext i j
    simp only [sl2Diag, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h01 : i.val = 0 ∧ j.val = 1
    · rcases h01 with ⟨hi0, hj1⟩
      simp only [H, Matrix.of_apply, hi0, hj1, ↓reduceIte, and_self]
      calc (aκ : κ₂) * δ * ((aκ⁻¹ : κ₂ˣ) : κ₂)
          = ((aκ : κ₂) * ((aκ⁻¹ : κ₂ˣ) : κ₂)) * δ := by ring
        _ = δ := by simp
    · by_cases h10 : i.val = 1 ∧ j.val = 0
      · rcases h10 with ⟨hi1, hj0⟩
        simp only [H, Matrix.of_apply, hi1, hj0, ↓reduceIte, and_self]
        calc ((aκ⁻¹ : κ₂ˣ) : κ₂) * (-δ) * (aκ : κ₂)
            = -(((aκ⁻¹ : κ₂ˣ) : κ₂) * (aκ : κ₂)) * δ := by ring
          _ = -δ := by simp
      · by_cases h2 : 2 ≤ i.val ∧ i = j
        · rcases h2 with ⟨hi2, rfl⟩
          have hi0 : i.val ≠ 0 := by omega
          have hi1 : i.val ≠ 1 := by omega
          simp [H, hi0, hi1, hi2]
        · simp [H, h01, h10, h2]

/-! ### 3. Eigenvalue-Ratio Bound Separating Distinct Residue Characteristics (`ℓ ≠ r`) -/

/-- Number of nonzero squares in `(ZMod ℓ)ˣ` for an odd prime `ℓ` is at least `(ℓ - 1) / 2`. -/
theorem card_squares_zmod_ge {ℓ : ℕ} [Fact ℓ.Prime] (_hℓ2 : ℓ ≠ 2) :
    (ℓ - 1) / 2 ≤ (Finset.univ.image (fun a : (ZMod ℓ)ˣ => a * a)).card := by
  have hℓ : ℓ.Prime := Fact.out
  let sq : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ :=
    { toFun := fun a => a * a
      map_one' := mul_one 1
      map_mul' := fun a b => mul_mul_mul_comm a b a b }
  -- Every fibre of `sq` has size at most `2` (solutions to `x^2 = c` in field `ZMod ℓ`).
  have hfib : ∀ y ∈ Finset.univ.image (fun a : (ZMod ℓ)ˣ => a * a),
      (Finset.univ.filter (fun a : (ZMod ℓ)ˣ => a * a = y)).card ≤ 2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a₀, _, rfl⟩
    have hsub : Finset.univ.filter (fun a : (ZMod ℓ)ˣ => a * a = a₀ * a₀) ⊆ {a₀, -a₀} := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have hval : (a : ZMod ℓ) * (a : ZMod ℓ) = (a₀ : ZMod ℓ) * (a₀ : ZMod ℓ) :=
        congr_arg Units.val ha.2
      have hfac : ((a : ZMod ℓ) - (a₀ : ZMod ℓ)) * ((a : ZMod ℓ) + (a₀ : ZMod ℓ)) = 0 := by
        linear_combination hval
      rcases mul_eq_zero.mp hfac with h1 | h2
      · have : a = a₀ := Units.ext (sub_eq_zero.mp h1)
        simp [this]
      · have : a = -a₀ := Units.ext (eq_neg_of_add_eq_zero_left h2)
        simp [this]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have htot : Fintype.card (ZMod ℓ)ˣ ≤ 2 * (Finset.univ.image (fun a : (ZMod ℓ)ˣ => a * a)).card := by
    calc Fintype.card (ZMod ℓ)ˣ
        = (Finset.univ : Finset (ZMod ℓ)ˣ).card := rfl
      _ = ∑ y ∈ Finset.univ.image (fun a : (ZMod ℓ)ˣ => a * a),
            (Finset.univ.filter (fun a : (ZMod ℓ)ˣ => a * a = y)).card := by
            rw [Finset.card_eq_sum_card_image (f := fun a : (ZMod ℓ)ˣ => a * a)]
      _ ≤ ∑ _y ∈ Finset.univ.image (fun a : (ZMod ℓ)ˣ => a * a), 2 :=
            Finset.sum_le_sum hfib
      _ = 2 * (Finset.univ.image (fun a : (ZMod ℓ)ˣ => a * a)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hcu : Fintype.card (ZMod ℓ)ˣ = Nat.totient ℓ := ZMod.card_units_eq_totient ℓ
  rw [hcu, Nat.totient_prime hℓ] at htot
  omega

/-- §19.2 (Eigenvalue-ratio separation): Let `K` be a field and `B ∈ GL(n, K)` (`n ≥ 2`) be a
diagonalizable matrix (witnessed by eigenvalues `λ : Fin n → Kˣ`) such that:
- `B` is not scalar (`∃ i j, λ i ≠ λ j`);
- `B^ℓ = 1` (so every eigenvalue satisfies `(λ i)^ℓ = 1`, where `ℓ` is an odd prime);
- for every square `s = a * a` (`a : (ZMod ℓ)ˣ`), `B^(s.val)` is projectively conjugate to `B`
  (equivalently, the multiset of eigenvalues of `B^(s.val)` is a nonzero scalar multiple of the
  multiset of eigenvalues of `B`).
Then `(ℓ - 1) / 2 ≤ n * (n - 1)`! -/
theorem eigenvalue_ratio_bound_of_square_conj {n ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {K : Type*} [Field K] [DecidableEq K]
    (lam : Fin n → Kˣ)
    (hpow : ∀ i : Fin n, (lam i) ^ ℓ = 1)
    (hnonscalar : ∃ i j : Fin n, lam i ≠ lam j)
    (hsq_conj : ∀ a : (ZMod ℓ)ˣ, ∃ (μ : Kˣ) (π : Equiv.Perm (Fin n)),
      ∀ i : Fin n, (lam i) ^ ((a * a : (ZMod ℓ)ˣ).val.val) = μ * lam (π i)) :
    (ℓ - 1) / 2 ≤ n * (n - 1) := by
  have hℓ : ℓ.Prime := Fact.out
  -- Define the finite set `R` of nonidentity eigenvalue ratios `{λ i * (λ j)⁻¹ | i ≠ j}`
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  let R : Finset Kˣ := pairs.image (fun p => lam p.1 * (lam p.2)⁻¹)
  -- Bound `R.card ≤ pairs.card = n * (n - 1)`
  have hRcard : R.card ≤ n * (n - 1) := by
    calc R.card ≤ pairs.card := Finset.card_image_le
      _ = n * (n - 1) := by
        have hcompl : pairs = Finset.univ \ (Finset.univ.image (fun i : Fin n => (i, i))) := by
          ext ⟨i, j⟩
          simp [pairs]
        rw [hcompl, Finset.card_sdiff, Finset.inter_univ]
        have hdiag : (Finset.univ.image (fun i : Fin n => (i, i))).card = n := by
          rw [Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h),
            Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag]
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_sub_one]
          have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
            rw [Nat.mul_succ, Nat.add_sub_cancel]
          exact this
  -- Pick a nonidentity ratio `ρ₀ = lam i₀ * (lam j₀)⁻¹ ≠ 1` with `ρ₀^ℓ = 1` (hence `orderOf ρ₀ = ℓ`)
  rcases hnonscalar with ⟨i₀, j₀, hij₀⟩
  let ρ₀ : Kˣ := lam i₀ * (lam j₀)⁻¹
  have hρ₀_ne1 : ρ₀ ≠ 1 := by
    intro h1
    apply hij₀
    exact mul_inv_eq_one.mp h1
  have hρ₀_pow : ρ₀ ^ ℓ = 1 := by
    simp [ρ₀, mul_pow, inv_pow, hpow i₀, hpow j₀]
  have hord : orderOf ρ₀ = ℓ := by
    have hdvd : orderOf ρ₀ ∣ ℓ := orderOf_dvd_of_pow_eq_one hρ₀_pow
    rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | hEq
    · exact absurd (orderOf_eq_one_iff.mp h1) hρ₀_ne1
    · exact hEq
  -- Map each square `s ∈ Squares` to `ρ₀ ^ (s.val)` inside `R`!
  let Sq : Finset (ZMod ℓ)ˣ := Finset.univ.image (fun a : (ZMod ℓ)ˣ => a * a)
  have hmaps : ∀ s ∈ Sq, ρ₀ ^ (s.val.val) ∈ R := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨a, _, rfl⟩
    rcases hsq_conj a with ⟨μ, π, hπ⟩
    have hi₀_ne_j₀ : i₀ ≠ j₀ := fun h => hij₀ (by rw [h])
    have hπne : π i₀ ≠ π j₀ := fun h => hi₀_ne_j₀ (π.injective h)
    refine Finset.mem_image.mpr ⟨(π i₀, π j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπne⟩, ?_⟩
    have h1 := hπ i₀
    have h2 := hπ j₀
    calc lam (π i₀) * (lam (π j₀))⁻¹
        = (μ * lam (π i₀)) * (μ * lam (π j₀))⁻¹ := by
            rw [_root_.mul_inv_rev]; simp [mul_comm, mul_left_comm, mul_assoc]
      _ = (lam i₀) ^ ((a * a : (ZMod ℓ)ˣ).val.val) *
            ((lam j₀) ^ ((a * a : (ZMod ℓ)ˣ).val.val))⁻¹ := by rw [← h1, ← h2]
      _ = ρ₀ ^ ((a * a : (ZMod ℓ)ˣ).val.val) := by
            simp [ρ₀, mul_pow, inv_pow]
  have hinj : Set.InjOn (fun s : (ZMod ℓ)ˣ => ρ₀ ^ (s.val.val)) (Sq : Set (ZMod ℓ)ˣ) := by
    intro s₁ _ s₂ _ heq
    have hmod : s₁.val.val ≡ s₂.val.val [MOD orderOf ρ₀] :=
      pow_eq_pow_iff_modEq.mp heq
    rw [hord] at hmod
    have hval : s₁.val.val = s₂.val.val := by
      have h1 : s₁.val.val < ℓ := ZMod.val_lt s₁.val
      have h2 : s₂.val.val < ℓ := ZMod.val_lt s₂.val
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      exact hmod
    apply Units.ext
    exact ZMod.val_injective ℓ hval
  have hle : Sq.card ≤ R.card := by
    calc Sq.card
        = (Sq.image (fun s : (ZMod ℓ)ˣ => ρ₀ ^ (s.val.val))).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ R.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  exact (card_squares_zmod_ge hℓ2).trans (hle.trans hRcard)

/-! ### 4. Goursat + Compactness ⇒ Simultaneous Profinite Product Surjectivity (eq. (17.2)) -/

/-- Coordinate inclusion `P j₀ →* ∀ j : S, P j` sending `x` to `Pi.mulSingle j₀ x`. -/
def coordSingle {I : Type*} [DecidableEq I] {S : Finset I}
    {P : I → Type*} [∀ i, Group (P i)] (j₀ : S) : P j₀.1 →* (∀ j : S, P j.1) where
  toFun x := Pi.mulSingle (M := fun j : S => P j.1) j₀ x
  map_one' := by ext k; by_cases hk : k = j₀ <;> simp [hk]
  map_mul' a b := by
    ext k
    change Pi.mulSingle (M := fun j : S => P j.1) j₀ (a * b) k =
      Pi.mulSingle (M := fun j : S => P j.1) j₀ a k *
      Pi.mulSingle (M := fun j : S => P j.1) j₀ b k
    by_cases hk : k = j₀
    · subst hk; simp
    · simp [hk]

/-- §19.2: A surjection `ψ : (∀ j : S, P j) →* Q` from a finite product of groups onto a
nonabelian simple group `Q` must factor through a single coordinate `j₀ : S` (i.e., `ψ` is trivial
on all other coordinates, and `P j₀ →* Q` is surjective). -/
theorem nonabelian_simple_quotient_factors_through_coord
    {I : Type*} [DecidableEq I] (S : Finset I)
    {P : I → Type*} [∀ i, Group (P i)]
    {Q : Type*} [Group Q] [IsSimpleGroup Q]
    (hnonab : ¬ ∀ a b : Q, a * b = b * a)
    (ψ : (∀ j : S, P j.1) →* Q) (hsurj : Function.Surjective ψ) :
    ∃ j₀ : S, Function.Surjective (ψ.comp (coordSingle j₀)) := by
  -- For each `j : S`, the image of the `j`-th coordinate `im_j` is a normal subgroup of `Q`!
  have hnorm : ∀ j : S, ((ψ.comp (coordSingle j)).range).Normal := by
    intro j
    constructor
    rintro q ⟨x, rfl⟩ g
    obtain ⟨y, rfl⟩ := hsurj g
    refine ⟨y j * x * (y j)⁻¹, ?_⟩
    have hcomm : y * Pi.mulSingle j x * y⁻¹ = Pi.mulSingle j (y j * x * (y j)⁻¹) := by
      ext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    change ψ (Pi.mulSingle j (y j * x * (y j)⁻¹)) = ψ y * ψ (Pi.mulSingle j x) * (ψ y)⁻¹
    rw [← hcomm, map_mul, map_mul, map_inv]
  by_contra hall
  push Not at hall
  have hbot : ∀ j : S, (ψ.comp (coordSingle j)).range = ⊥ := by
    intro j
    have : ((ψ.comp (coordSingle j)).range).Normal := hnorm j
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (ψ.comp (coordSingle j)).range with hb | ht
    · exact hb
    · exfalso
      apply hall j
      intro q
      have hq : q ∈ (ψ.comp (coordSingle j)).range := by
        rw [ht]; trivial
      exact hq
  have htriv : ∀ y : ∀ j : S, P j.1, ψ y = 1 := by
    intro y
    have hgen : ∀ (T : Finset S) (z : ∀ j : S, P j.1),
        (∀ j : S, j ∉ T → z j = 1) → ψ z = 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro z hz
        have hz1 : z = 1 := funext fun j => hz j (Finset.notMem_empty j)
        rw [hz1, map_one]
      | @insert a T ha ih =>
        intro z hz
        let z' : ∀ j : S, P j.1 := fun j => if j = a then 1 else z j
        have hprod : z = Pi.mulSingle a (z a) * z' := by
          ext j
          by_cases hj : j = a
          · subst hj; simp [z']
          · simp [z', hj]
        have hz' : ∀ j : S, j ∉ T → z' j = 1 := by
          intro j hj
          by_cases hja : j = a
          · simp [z', hja]
          · simp [z', hja, hz j (by simp [hja, hj])]
        rw [hprod, map_mul, ih z' hz', mul_one]
        have hmem : ψ (Pi.mulSingle a (z a)) ∈ (ψ.comp (coordSingle a)).range := ⟨z a, rfl⟩
        rw [hbot a, Subgroup.mem_bot] at hmem
        exact hmem
    exact hgen Finset.univ y (fun j hj => absurd (Finset.mem_univ j) hj)
  apply hnonab
  intro a b
  obtain ⟨xa, rfl⟩ := hsurj a
  obtain ⟨xb, rfl⟩ := hsurj b
  rw [htriv xa, htriv xb]

/-- §19.2 (Profinite Goursat + compactness ⇒ eq. (17.2)):
Let `P : I → Type*` be topological groups and `H ≤ ∀ i : I, P i` a closed subgroup such that:
1. `H` surjects onto each factor `P i`;
2. Every nontrivial quotient `P i ⧸ N` by a closed proper normal subgroup `N < ⊤` admits a
   continuous surjection `P i →* Q` (factoring through `N`, i.e., `N ≤ ker`) onto a finite
   discrete nonabelian simple group `Q` (valid for topologically perfect profinite groups `P_ℓ^+`);
3. For every `i ≠ j`, NO finite discrete nonabelian simple group `Q` admits continuous surjections
   from both `P i` and `P j`.
Then `H = ⊤`! -/
theorem goursat_profinite_product_surjective
    {I : Type*} [DecidableEq I]
    {P : I → Type*} [∀ i, Group (P i)] [∀ i, TopologicalSpace (P i)]
    [∀ i, IsTopologicalGroup (P i)] [∀ i, CompactSpace (P i)] [∀ i, T2Space (P i)]
    (H : Subgroup (∀ i : I, P i)) (hHclosed : IsClosed (H : Set (∀ i : I, P i)))
    (hsurj_single : ∀ i : I, Function.Surjective (fun h : H => h.1 i))
    (hsimple_quot : ∀ (i : I) (N : Subgroup (P i)),
      N.Normal → IsClosed (N : Set (P i)) → N < ⊤ →
      ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q),
        (¬ ∀ a b : Q, a * b = b * a) ∧
        ∃ φ : P i →* Q, @Continuous (P i) Q _ ⊥ φ ∧ Function.Surjective φ ∧ N ≤ φ.ker)
    (hdisjoint : ∀ (i j : I), i ≠ j →
      ∀ (Q : Type) [Group Q] [Finite Q] [IsSimpleGroup Q],
        (¬ ∀ a b : Q, a * b = b * a) →
        ∀ (φ₁ : P i →* Q) (φ₂ : P j →* Q),
          @Continuous (P i) Q _ ⊥ φ₁ → Function.Surjective φ₁ →
          @Continuous (P j) Q _ ⊥ φ₂ → Function.Surjective φ₂ → False) :
    H = ⊤ := by
  -- Step 1: Prove by induction on `S : Finset I` that `H` surjects onto `∀ j : S, P j`.
  have hfin_surj : ∀ S : Finset I, Function.Surjective (fun h : H => fun j : S => h.1 j.1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y
      refine ⟨1, funext fun j => absurd j.2 (Finset.notMem_empty _)⟩
    | @insert i S hi ih =>
      -- Consider the subgroup `I_sub ≤ P i × (∀ j : S, P j)` equal to the image of `H`!
      let π₁ : H →* P i :=
        { toFun := fun h => h.1 i
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      let π₂ : H →* (∀ j : S, P j) :=
        { toFun := fun h j => h.1 j.1
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      let π₁₂ : H →* P i × (∀ j : S, P j) := π₁.prod π₂
      let J : Subgroup (P i × (∀ j : S, P j)) := π₁₂.range
      have hJ₁ : Function.Surjective (Prod.fst ∘ J.subtype) := by
        intro x
        obtain ⟨h, hh⟩ := hsurj_single i x
        exact ⟨⟨π₁₂ h, h, rfl⟩, hh⟩
      have hJ₂ : Function.Surjective (Prod.snd ∘ J.subtype) := by
        intro y
        obtain ⟨h, hh⟩ := ih y
        exact ⟨⟨π₁₂ h, h, rfl⟩, hh⟩
      -- By Goursat's lemma (`Subgroup.goursat_surjective`), if `J < ⊤` then `J.goursatFst < ⊤`!
      have hJtop : J = ⊤ := by
        by_contra hne
        -- Show `J.goursatFst < ⊤` (if `J.goursatFst = ⊤`, then `(x, 1) ∈ J` for all `x`, and
        -- since `hJ₂` is surjective, `J = ⊤`!)
        have hFst_lt : J.goursatFst < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro hFtop
          apply hne
          rw [eq_top_iff]
          rintro ⟨x, y⟩ _
          obtain ⟨⟨⟨x', y'⟩, hmem⟩, hy'⟩ := hJ₂ y
          dsimp at hy'
          subst hy'
          have hx1 : x * x'⁻¹ ∈ J.goursatFst := by rw [hFtop]; trivial
          have hpair : (x * x'⁻¹, (1 : ∀ j : S, P j.1)) ∈ J := by
            simpa [Subgroup.mem_goursatFst] using hx1
          have hmul : (x * x'⁻¹, (1 : ∀ j : S, P j.1)) * (x', y') ∈ J := J.mul_mem hpair hmem
          simpa using hmul
        have : CompactSpace H := isCompact_iff_compactSpace.mp hHclosed.isCompact
        have hπ₁₂_cont : Continuous π₁₂ :=
          (continuous_apply i |>.comp continuous_subtype_val).prodMk
            (continuous_pi fun j => (continuous_apply j.1).comp continuous_subtype_val)
        have hJclosed : IsClosed (J : Set (P i × (∀ j : S, P j.1))) :=
          (isCompact_range hπ₁₂_cont).isClosed
        have hFst_closed : IsClosed (J.goursatFst : Set (P i)) := by
          have hset : (J.goursatFst : Set (P i)) =
              (fun x : P i => (x, (1 : ∀ j : S, P j.1))) ⁻¹' (J : Set _) := by
            ext x; simp [Subgroup.mem_goursatFst]
          rw [hset]
          exact hJclosed.preimage (continuous_id.prodMk continuous_const)
        have : J.goursatFst.Normal := Subgroup.normal_goursatFst hJ₁
        have : J.goursatSnd.Normal := Subgroup.normal_goursatSnd hJ₂
        rcases hsimple_quot i J.goursatFst inferInstance hFst_closed hFst_lt with
          ⟨Q, hGrpQ, hFinQ, hSimpQ, hNonabQ, φ₁, hφ₁_cont, hφ₁_surj, hFst_le⟩
        rcases Subgroup.goursat_surjective hJ₁ hJ₂ with ⟨e, he⟩
        let φ₁_bar : (P i ⧸ J.goursatFst) →* Q := QuotientGroup.lift J.goursatFst φ₁ hFst_le
        let ψ : (∀ j : S, P j.1) →* Q :=
          φ₁_bar.comp (e.symm.toMonoidHom.comp (QuotientGroup.mk' J.goursatSnd))
        have hψ_surj : Function.Surjective ψ := by
          intro q
          obtain ⟨x, rfl⟩ := hφ₁_surj q
          let barx : P i ⧸ J.goursatFst := QuotientGroup.mk' J.goursatFst x
          obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective J.goursatSnd (e barx)
          refine ⟨y, ?_⟩
          change φ₁_bar (e.symm (QuotientGroup.mk' J.goursatSnd y)) = φ₁ x
          rw [hy, MulEquiv.symm_apply_apply]
          rfl
        have hcompat : ∀ h : H, ψ (π₂ h) = φ₁ (π₁ h) := by
          intro h
          have hmem : (((QuotientGroup.mk' J.goursatFst).prodMap (QuotientGroup.mk' J.goursatSnd)).comp
              J.subtype) ⟨π₁₂ h, h, rfl⟩ ∈ e.toMonoidHom.graph := by
            rw [← he]; exact ⟨⟨π₁₂ h, h, rfl⟩, rfl⟩
          have heq : QuotientGroup.mk' J.goursatSnd (π₂ h) = e (QuotientGroup.mk' J.goursatFst (π₁ h)) := by
            exact (MonoidHom.mem_graph.mp hmem).symm
          change φ₁_bar (e.symm (QuotientGroup.mk' J.goursatSnd (π₂ h))) = φ₁ (π₁ h)
          rw [heq, MulEquiv.symm_apply_apply]
          rfl
        have hπ₂_cont : Continuous π₂ :=
          continuous_pi fun j => (continuous_apply j.1).comp continuous_subtype_val
        have hπ₂_quot : Topology.IsQuotientMap π₂ :=
          hπ₂_cont.isClosedMap.isQuotientMap hπ₂_cont ih
        have hψ_cont : @Continuous (∀ j : S, P j.1) Q _ ⊥ ψ := by
          let : TopologicalSpace Q := ⊥
          refine hπ₂_quot.continuous_iff.mpr ?_
          have heqfun : (ψ : (∀ j : S, P j.1) → Q) ∘ π₂ = (φ₁ : P i → Q) ∘ π₁ := funext hcompat
          rw [heqfun]
          exact hφ₁_cont.comp ((continuous_apply i).comp continuous_subtype_val)
        rcases nonabelian_simple_quotient_factors_through_coord S hNonabQ ψ hψ_surj with ⟨j₀, hj₀_surj⟩
        have hj₀_ne : i ≠ j₀.1 := fun h => hi (h ▸ j₀.2)
        let φ₂ : P j₀.1 →* Q := ψ.comp (coordSingle j₀)
        have hsingle_cont : Continuous (coordSingle j₀ : P j₀.1 → ∀ k : S, P k.1) := by
          refine continuous_pi fun k => ?_
          change Continuous (fun x : P j₀.1 => Pi.mulSingle (M := fun j : S => P j.1) j₀ x k)
          by_cases hk : k = j₀
          · subst hk
            have heq : (fun x : P k.1 => Pi.mulSingle (M := fun j : S => P j.1) k x k) = id :=
              funext fun x => by simp
            rw [heq]; exact continuous_id
          · have heq : (fun x : P j₀.1 => Pi.mulSingle (M := fun j : S => P j.1) j₀ x k) = fun _ => 1 :=
              funext fun x => by simp [hk]
            rw [heq]; exact continuous_const
        have hφ₂_cont : @Continuous (P j₀.1) Q _ ⊥ φ₂ := by
          let : TopologicalSpace Q := ⊥
          exact hψ_cont.comp hsingle_cont
        exact hdisjoint i j₀.1 hj₀_ne Q hNonabQ φ₁ φ₂ hφ₁_cont hφ₁_surj hφ₂_cont hj₀_surj
      -- From `J = ⊤`, deduce `H` surjects onto `∀ k : insert i S, P k`!
      intro y
      have hmem : (y ⟨i, Finset.mem_insert_self i S⟩,
          fun j : S => y ⟨j.1, Finset.mem_insert_of_mem j.2⟩) ∈ J := by
        rw [hJtop]; trivial
      rcases hmem with ⟨h, hh⟩
      refine ⟨h, funext fun k => ?_⟩
      by_cases hki : k.1 = i
      · have hk_eq : k = ⟨i, Finset.mem_insert_self i S⟩ := Subtype.ext hki
        rw [hk_eq]
        exact congr_arg Prod.fst hh
      · have hkS : k.1 ∈ S := (Finset.mem_insert.mp k.2).resolve_left hki
        have h2 := congr_fun (congr_arg Prod.snd hh) ⟨k.1, hkS⟩
        exact h2
  -- Step 2: By product topology + closedness of `H`, surjectivity onto every finite product gives `H = ⊤`!
  rw [eq_top_iff]
  intro x _
  show x ∈ (H : Set (∀ i : I, P i))
  rw [← hHclosed.closure_eq, mem_closure_iff]
  intro U hUopen hxU
  -- Write `U` as containing a basic product open set `Set.pi S t` around `x`
  rw [isOpen_pi_iff] at hUopen
  rcases hUopen x hxU with ⟨S, t, ht, hsub⟩
  rcases hfin_surj S (fun j : S => x j.1) with ⟨h, hh⟩
  refine ⟨h.1, hsub ?_, h.2⟩
  intro k hk
  have hhk : h.1 k = x k := congr_fun hh ⟨k, hk⟩
  rw [hhk]
  exact (ht k hk).2

end TraceZeroAdelic.PrimeSeparation
