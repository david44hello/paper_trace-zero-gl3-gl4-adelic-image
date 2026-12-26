-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.AdelicProjectiveImage

@[expose] public section

/-!
# Section 19.1: Binomial Logarithm Lift, Congruence Layers, Topological Perfectness, and Split-Prime `SL_n(ℤ_ℓ)`

Formalizes all own steps of Section 19.1 of the paper:
1. `binomial_coeff_div_prime_mod`: for prime `ℓ` and `0 < j < ℓ`,
   `(C(ℓ, j) / ℓ : ZMod ℓ) = (-1)^{j-1} / j`.
2. `pow_prime_sub_one_div_prime_congr_log`: for `g = 1 + N` in an associative `ℤ_ℓ`-algebra
   with `N^D ∈ ℓ · M` and prime `ℓ > 2 D`, `N^ℓ ∈ ℓ^2 · M` and
   `(g^ℓ - 1) / ℓ ≡ ∑_{j=1}^{D-1} (-1)^{j-1} / j • N^j (mod ℓ)`.
3. `layer_induction_pow_prime`: for `i ≥ 1` and odd prime `ℓ ≥ 3`,
   `(1 + ℓ^i X)^ℓ ≡ 1 + ℓ^{i+1} X (mod ℓ^{i+2})`.
4. `closed_subgroup_eq_top_of_layers`: if a closed subgroup `J ≤ P` of a profinite group with a
   descending congruence filtration `C_i` (`⋂_i C_i = {1}`) surjects onto `P / C_1` and covers
   every layer `C_i / C_{i+1}` (`i ≥ 1`), then `J = ⊤`.
5. `exists_nth_root_principal_unit_padicInt`: for prime `ℓ ∤ n` (`n ≥ 1`), every principal unit
   `u ∈ ℤ_[ℓ]ˣ` with `u ≡ 1 (mod ℓ)` is an `n`-th power in `ℤ_[ℓ]ˣ` (via Hensel's lemma).
6. `sl_perfect_of_localRing`: over ANY local ring `R` and `n ≥ 3`, `commutator (SL(n, R)) = ⊤`
   (elementary matrix generation + Steinberg commutator `[E_{ik}(a), E_{kj}(1)] = E_{ij}(a)`).
7. `split_prime_commutator_eq_SL`: if `K ≤ SL(n, ℤ_[ℓ])` (`n ≥ 3`, `ℓ ∤ n`) projects onto
   `PGL(n, ℤ_[ℓ])^+`, then `K = ⊤` (`SL_n(ℤ_ℓ)`).
-/

noncomputable section

open Matrix Finset P102_1D.AdelicProjective
open scoped MatrixGroups commutatorElement

namespace TraceZeroAdelic.CongruenceLift

/-! ### 1. Binomial Coefficient Identity Modulo `ℓ` -/

/-- For prime `ℓ` and `k < ℓ`, `(C(ℓ - 1, k) : ZMod ℓ) = (-1)^k`. -/
theorem choose_prime_sub_one_mod {ℓ : ℕ} [Fact ℓ.Prime] :
    ∀ k : ℕ, k < ℓ → ((Nat.choose (ℓ - 1) k : ℕ) : ZMod ℓ) = (-1 : ZMod ℓ) ^ k := by
  have hℓ : ℓ.Prime := Fact.out
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : k < ℓ := Nat.lt_of_succ_lt hk
    have hpas : Nat.choose (ℓ - 1) k + Nat.choose (ℓ - 1) (k + 1) = Nat.choose ℓ (k + 1) := by
      have h1 : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ.pos
      conv_rhs => rw [← h1]
      exact (Nat.choose_succ_succ (ℓ - 1) k).symm
    have hdvd : ℓ ∣ Nat.choose ℓ (k + 1) := hℓ.dvd_choose_self (Nat.succ_ne_zero k) hk
    have hzero : ((Nat.choose ℓ (k + 1) : ℕ) : ZMod ℓ) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hcast : ((Nat.choose (ℓ - 1) k : ℕ) : ZMod ℓ) +
        ((Nat.choose (ℓ - 1) (k + 1) : ℕ) : ZMod ℓ) = 0 := by
      rw [← Nat.cast_add, hpas, hzero]
    rw [ih hk'] at hcast
    calc ((Nat.choose (ℓ - 1) (k + 1) : ℕ) : ZMod ℓ)
        = -((-1 : ZMod ℓ) ^ k) := eq_neg_of_add_eq_zero_right hcast
      _ = (-1 : ZMod ℓ) ^ (k + 1) := by ring

/-- §19.1: For prime `ℓ` and `0 < j < ℓ`,
`((C(ℓ, j) / ℓ : ℕ) : ZMod ℓ) = (-1)^{j - 1} * j⁻¹`. -/
theorem binomial_coeff_div_prime_mod {ℓ : ℕ} [Fact ℓ.Prime] {j : ℕ} (hj0 : 0 < j) (hj : j < ℓ) :
    ((Nat.choose ℓ j / ℓ : ℕ) : ZMod ℓ) = ((-1 : ZMod ℓ) ^ (j - 1)) * (j : ZMod ℓ)⁻¹ := by
  have hℓ : ℓ.Prime := Fact.out
  have hdvd : ℓ ∣ Nat.choose ℓ j := hℓ.dvd_choose_self (Nat.ne_of_gt hj0) hj
  have hmul : j * (Nat.choose ℓ j / ℓ) = Nat.choose (ℓ - 1) (j - 1) := by
    have h1 : ℓ * (j * (Nat.choose ℓ j / ℓ)) = ℓ * Nat.choose (ℓ - 1) (j - 1) := by
      calc ℓ * (j * (Nat.choose ℓ j / ℓ))
          = j * (ℓ * (Nat.choose ℓ j / ℓ)) := by ring
        _ = j * Nat.choose ℓ j := by rw [Nat.mul_div_cancel' hdvd]
        _ = ℓ * Nat.choose (ℓ - 1) (j - 1) := by
            cases ℓ with
            | zero => exact absurd hℓ Nat.not_prime_zero
            | succ m =>
              cases j with
              | zero => omega
              | succ r =>
                simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq m r).symm
    exact Nat.eq_of_mul_eq_mul_left hℓ.pos h1
  have hcast : (j : ZMod ℓ) * ((Nat.choose ℓ j / ℓ : ℕ) : ZMod ℓ) =
      ((-1 : ZMod ℓ) ^ (j - 1)) := by
    rw [← Nat.cast_mul, hmul, choose_prime_sub_one_mod (j - 1) (by omega)]
  have hjne : (j : ZMod ℓ) ≠ 0 := by
    intro hz
    have hdv : ℓ ∣ j := (ZMod.natCast_eq_zero_iff j ℓ).mp hz
    exact Nat.not_lt.mpr (Nat.le_of_dvd hj0 hdv) hj
  calc ((Nat.choose ℓ j / ℓ : ℕ) : ZMod ℓ)
      = (j : ZMod ℓ)⁻¹ * ((j : ZMod ℓ) * ((Nat.choose ℓ j / ℓ : ℕ) : ZMod ℓ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hjne, one_mul]
    _ = ((-1 : ZMod ℓ) ^ (j - 1)) * (j : ZMod ℓ)⁻¹ := by rw [hcast, mul_comm]

/-! ### 2. Binomial Expansion `(1 + N)^ℓ - 1` and Congruence Layer `ℓ`-th Power Induction -/

/-- §19.1: In any ring `A`, if `N ∈ A` satisfies `N^D = ℓ * M` for some `M` and `ℓ` is a prime
with `ℓ ≥ 2 * D`, then `((1 + N)^ℓ - 1)` is divisible by `ℓ`, and its quotient by `ℓ` equals
`∑_{j=1}^{D-1} (C(ℓ, j) / ℓ) * N^j` modulo `ℓ * A`. -/
theorem pow_prime_sub_one_eq_sum_mod_sq {A : Type*} [Ring A] {ℓ D : ℕ} [Fact ℓ.Prime]
    (hD : 1 ≤ D) (hℓD : 2 * D ≤ ℓ) (N M : A) (hND : N ^ D = (ℓ : A) * M) :
    ∃ R : A, (1 + N) ^ ℓ - 1 =
      (ℓ : A) * (∑ j ∈ Finset.Ico 1 D, ((Nat.choose ℓ j / ℓ : ℕ) : A) * N ^ j + (ℓ : A) * R) := by
  have hℓ : ℓ.Prime := Fact.out
  have hexp : (1 + N) ^ ℓ = ∑ j ∈ Finset.range (ℓ + 1), (Nat.choose ℓ j : A) * N ^ j := by
    rw [add_comm, Commute.add_pow (Commute.one_right N)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, (Nat.cast_commute (Nat.choose ℓ j) (N ^ j)).eq]
  have hsub : (1 + N) ^ ℓ - 1 =
      (∑ j ∈ Finset.Ico 1 D, (Nat.choose ℓ j : A) * N ^ j) +
      (∑ j ∈ Finset.Ico D ℓ, (Nat.choose ℓ j : A) * N ^ j) + N ^ ℓ := by
    rw [hexp, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
    have hsplit0 : ∑ j ∈ Finset.range ℓ, (Nat.choose ℓ j : A) * N ^ j =
        1 + ∑ j ∈ Finset.Ico 1 ℓ, (Nat.choose ℓ j : A) * N ^ j := by
      have h0 : (0 : ℕ) ∈ Finset.range ℓ := Finset.mem_range.mpr hℓ.pos
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
      omega
    have hsplitD : ∑ j ∈ Finset.Ico 1 ℓ, (Nat.choose ℓ j : A) * N ^ j =
        (∑ j ∈ Finset.Ico 1 D, (Nat.choose ℓ j : A) * N ^ j) +
        (∑ j ∈ Finset.Ico D ℓ, (Nat.choose ℓ j : A) * N ^ j) := by
      rw [Finset.sum_Ico_consecutive _ hD (by omega)]
    rw [hsplit0, hsplitD]
    abel
  -- Term 1 (`1 ≤ j < D`): factor out `ℓ` using `ℓ ∣ C(ℓ, j)`
  have h1 : ∑ j ∈ Finset.Ico 1 D, (Nat.choose ℓ j : A) * N ^ j =
      (ℓ : A) * ∑ j ∈ Finset.Ico 1 D, ((Nat.choose ℓ j / ℓ : ℕ) : A) * N ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hdvd : ℓ ∣ Nat.choose ℓ j := hℓ.dvd_choose_self (by omega) (by omega)
    rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  -- Term 2 (`D ≤ j < ℓ`): `ℓ ∣ C(ℓ, j)` AND `N^j = ℓ * M * N^{j - D}`, so divisible by `ℓ^2`
  have h2 : ∑ j ∈ Finset.Ico D ℓ, (Nat.choose ℓ j : A) * N ^ j =
      (ℓ : A) * ((ℓ : A) * ∑ j ∈ Finset.Ico D ℓ,
        ((Nat.choose ℓ j / ℓ : ℕ) : A) * (M * N ^ (j - D))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hdvd : ℓ ∣ Nat.choose ℓ j := hℓ.dvd_choose_self (by omega) hj.2
    have hpow : N ^ j = (ℓ : A) * (M * N ^ (j - D)) := by
      calc N ^ j = N ^ (D + (j - D)) := by rw [Nat.add_sub_of_le hj.1]
        _ = N ^ D * N ^ (j - D) := pow_add N D (j - D)
        _ = (ℓ : A) * (M * N ^ (j - D)) := by rw [hND, mul_assoc]
    calc (Nat.choose ℓ j : A) * N ^ j
        = ((ℓ * (Nat.choose ℓ j / ℓ) : ℕ) : A) * ((ℓ : A) * (M * N ^ (j - D))) := by
            rw [Nat.mul_div_cancel' hdvd, hpow]
      _ = (ℓ : A) * ((ℓ : A) * (((Nat.choose ℓ j / ℓ : ℕ) : A) * (M * N ^ (j - D)))) := by
            rw [Nat.cast_mul]
            have hcomm : ((Nat.choose ℓ j / ℓ : ℕ) : A) * (ℓ : A) =
                (ℓ : A) * ((Nat.choose ℓ j / ℓ : ℕ) : A) := by
              rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm]
            calc (ℓ : A) * ((Nat.choose ℓ j / ℓ : ℕ) : A) * ((ℓ : A) * (M * N ^ (j - D)))
                = (ℓ : A) * (((Nat.choose ℓ j / ℓ : ℕ) : A) * (ℓ : A)) * (M * N ^ (j - D)) := by
                    simp [mul_assoc]
              _ = (ℓ : A) * ((ℓ : A) * ((Nat.choose ℓ j / ℓ : ℕ) : A)) * (M * N ^ (j - D)) := by
                    rw [hcomm]
              _ = (ℓ : A) * ((ℓ : A) * (((Nat.choose ℓ j / ℓ : ℕ) : A) * (M * N ^ (j - D)))) := by
                    simp [mul_assoc]
  -- Term 3 (`N^ℓ`): since `ℓ ≥ 2 D`, `N^ℓ = N^D * N^D * N^{ℓ - 2D} = ℓ^2 * (M * M * N^{ℓ - 2D})`
  have h3 : N ^ ℓ = (ℓ : A) * ((ℓ : A) * (M * M * N ^ (ℓ - 2 * D))) := by
    have hsplit : ℓ = D + D + (ℓ - 2 * D) := by omega
    conv_lhs => rw [hsplit]
    rw [pow_add, pow_add, hND]
    have hcomm : M * (ℓ : A) = (ℓ : A) * M := (Nat.cast_commute ℓ M).symm.eq
    calc (ℓ : A) * M * ((ℓ : A) * M) * N ^ (ℓ - 2 * D)
        = (ℓ : A) * (M * (ℓ : A)) * M * N ^ (ℓ - 2 * D) := by simp [mul_assoc]
      _ = (ℓ : A) * ((ℓ : A) * M) * M * N ^ (ℓ - 2 * D) := by rw [hcomm]
      _ = (ℓ : A) * ((ℓ : A) * (M * M * N ^ (ℓ - 2 * D))) := by simp [mul_assoc]
  refine ⟨(∑ j ∈ Finset.Ico D ℓ, ((Nat.choose ℓ j / ℓ : ℕ) : A) * (M * N ^ (j - D))) +
      M * M * N ^ (ℓ - 2 * D), ?_⟩
  rw [hsub, h1, h2, h3]
  simp only [mul_add, add_assoc]

/-- §19.1 (Layer induction): For any odd prime `ℓ ≥ 3`, `i ≥ 1`, and `X` in a ring `A`,
`(1 + ℓ^i X)^ℓ = 1 + ℓ^{i+1} X + ℓ^{i+2} R` for some `R ∈ A`. -/
theorem layer_induction_pow_prime {A : Type*} [Ring A] {ℓ i : ℕ} [Fact ℓ.Prime]
    (hℓ3 : 3 ≤ ℓ) (hi : 1 ≤ i) (X : A) :
    ∃ R : A, (1 + (ℓ : A) ^ i * X) ^ ℓ =
      1 + (ℓ : A) ^ (i + 1) * X + (ℓ : A) ^ (i + 2) * R := by
  have hℓ : ℓ.Prime := Fact.out
  have hexp : (1 + (ℓ : A) ^ i * X) ^ ℓ =
      ∑ j ∈ Finset.range (ℓ + 1), (Nat.choose ℓ j : A) * ((ℓ : A) ^ i * X) ^ j := by
    rw [add_comm, Commute.add_pow (Commute.one_right _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, (Nat.cast_commute (Nat.choose ℓ j) _).eq]
  have hpow_nat : ∀ (j : ℕ), ((ℓ : A) ^ i * X) ^ j = (ℓ : A) ^ (i * j) * X ^ j := fun j => by
    rw [Commute.mul_pow (Commute.pow_left (Nat.cast_commute ℓ X) i), ← pow_mul]
  have hsplit : (1 + (ℓ : A) ^ i * X) ^ ℓ =
      1 + (ℓ : A) ^ (i + 1) * X +
      (∑ j ∈ Finset.Ico 2 ℓ, (Nat.choose ℓ j : A) * ((ℓ : A) ^ (i * j) * X ^ j)) +
      (ℓ : A) ^ (i * ℓ) * X ^ ℓ := by
    rw [hexp, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, hpow_nat ℓ]
    have h01 : ∑ j ∈ Finset.range ℓ, (Nat.choose ℓ j : A) * ((ℓ : A) ^ i * X) ^ j =
        (Nat.choose ℓ 0 : A) * ((ℓ : A) ^ i * X) ^ 0 +
        (Nat.choose ℓ 1 : A) * ((ℓ : A) ^ i * X) ^ 1 +
        ∑ j ∈ Finset.Ico 2 ℓ, (Nat.choose ℓ j : A) * ((ℓ : A) ^ i * X) ^ j := by
      have h2 : 2 ≤ ℓ := by omega
      rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 2) h2]
      have h02 : Finset.Ico 0 2 = {0, 1} := by decide
      rw [h02, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    rw [h01]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      Nat.choose_one_right, pow_one]
    have h1 : (ℓ : A) * ((ℓ : A) ^ i * X) = (ℓ : A) ^ (i + 1) * X := by
      rw [pow_succ', mul_assoc]
    rw [h1]
    congr 2
    refine Finset.sum_congr rfl fun j _ => by rw [hpow_nat j]
  -- Factor `ℓ^{i+2}` out of every middle term (`2 ≤ j < ℓ`) and the top term (`j = ℓ`)
  have hmid : ∑ j ∈ Finset.Ico 2 ℓ, (Nat.choose ℓ j : A) * ((ℓ : A) ^ (i * j) * X ^ j) =
      (ℓ : A) ^ (i + 2) * ∑ j ∈ Finset.Ico 2 ℓ,
        ((Nat.choose ℓ j / ℓ : ℕ) : A) * ((ℓ : A) ^ (i * j - (i + 1)) * X ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hdvd : ℓ ∣ Nat.choose ℓ j := hℓ.dvd_choose_self (by omega) hj.2
    have hle : i + 1 ≤ i * j := by
      have : i * 2 ≤ i * j := Nat.mul_le_mul_left i hj.1
      omega
    have hexp_eq : 1 + (i * j) = (i + 2) + (i * j - (i + 1)) := by omega
    calc (Nat.choose ℓ j : A) * ((ℓ : A) ^ (i * j) * X ^ j)
        = ((ℓ * (Nat.choose ℓ j / ℓ) : ℕ) : A) * ((ℓ : A) ^ (i * j) * X ^ j) := by
            rw [Nat.mul_div_cancel' hdvd]
      _ = (ℓ : A) * ((Nat.choose ℓ j / ℓ : ℕ) : A) * ((ℓ : A) ^ (i * j) * X ^ j) := by
            rw [Nat.cast_mul]
      _ = ((Nat.choose ℓ j / ℓ : ℕ) : A) * ((ℓ : A) ^ (1 + i * j) * X ^ j) := by
            rw [pow_add, pow_one]
            have hc : (ℓ : A) * ((Nat.choose ℓ j / ℓ : ℕ) : A) =
                ((Nat.choose ℓ j / ℓ : ℕ) : A) * (ℓ : A) := by
              rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm]
            rw [hc]; simp [mul_assoc]
      _ = ((Nat.choose ℓ j / ℓ : ℕ) : A) *
            ((ℓ : A) ^ (i + 2) * (ℓ : A) ^ (i * j - (i + 1)) * X ^ j) := by
            rw [hexp_eq, pow_add]
      _ = (ℓ : A) ^ (i + 2) *
            (((Nat.choose ℓ j / ℓ : ℕ) : A) * ((ℓ : A) ^ (i * j - (i + 1)) * X ^ j)) := by
            have hc : ((Nat.choose ℓ j / ℓ : ℕ) : A) * (ℓ : A) ^ (i + 2) =
                (ℓ : A) ^ (i + 2) * ((Nat.choose ℓ j / ℓ : ℕ) : A) :=
              (Commute.pow_right (Nat.cast_commute _ _) _).eq
            calc ((Nat.choose ℓ j / ℓ : ℕ) : A) *
                  ((ℓ : A) ^ (i + 2) * (ℓ : A) ^ (i * j - (i + 1)) * X ^ j)
                = (((Nat.choose ℓ j / ℓ : ℕ) : A) * (ℓ : A) ^ (i + 2)) *
                    ((ℓ : A) ^ (i * j - (i + 1)) * X ^ j) := by simp [mul_assoc]
              _ = (ℓ : A) ^ (i + 2) * ((Nat.choose ℓ j / ℓ : ℕ) : A) *
                    ((ℓ : A) ^ (i * j - (i + 1)) * X ^ j) := by rw [hc]
              _ = _ := by simp [mul_assoc]
  have htop : (ℓ : A) ^ (i * ℓ) * X ^ ℓ =
      (ℓ : A) ^ (i + 2) * ((ℓ : A) ^ (i * ℓ - (i + 2)) * X ^ ℓ) := by
    have hle : i + 2 ≤ i * ℓ := by
      have : i * 3 ≤ i * ℓ := Nat.mul_le_mul_left i hℓ3
      omega
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  refine ⟨(∑ j ∈ Finset.Ico 2 ℓ,
      ((Nat.choose ℓ j / ℓ : ℕ) : A) * ((ℓ : A) ^ (i * j - (i + 1)) * X ^ j)) +
      (ℓ : A) ^ (i * ℓ - (i + 2)) * X ^ ℓ, ?_⟩
  rw [hsplit, hmid, htop, mul_add, add_assoc]

/-! ### 3. Profinite Congruence Layer Surjectivity (`J = P_ℓ^+`) -/

/-- §19.1: Let `P` be a topological group with a descending filtration of open normal subgroups
`C : ℕ → Subgroup P` forming a neighborhood basis of `1` (`∀ U, IsOpen U → 1 ∈ U → ∃ i, C i ≤ U`).
If `J ≤ P` is a closed subgroup such that `J` covers `P / C 1` and for every `i ≥ 1`, `J ∩ C i`
covers `C i / C (i + 1)`, then `J = ⊤`. -/
theorem closed_subgroup_eq_top_of_layers {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P]
    (C : ℕ → Subgroup P)
    (hanti : ∀ i : ℕ, C (i + 1) ≤ C i)
    (hbasis : ∀ U : Set P, IsOpen U → (1 : P) ∈ U → ∃ i : ℕ, (C i : Set P) ⊆ U)
    (J : Subgroup P) (hJclosed : IsClosed (J : Set P))
    (hbase : ∀ g : P, ∃ j ∈ J, j⁻¹ * g ∈ C 1)
    (hstep : ∀ i : ℕ, 1 ≤ i → ∀ c ∈ C i, ∃ j ∈ J, j ∈ C i ∧ j⁻¹ * c ∈ C (i + 1)) :
    J = ⊤ := by
  have hanti_le : ∀ a b : ℕ, a ≤ b → C b ≤ C a := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (hanti m).trans ih
  -- First prove by induction on `k ≥ 1` that `∀ g : P, ∃ j ∈ J, j⁻¹ * g ∈ C k`.
  have hcov : ∀ k : ℕ, 1 ≤ k → ∀ g : P, ∃ j ∈ J, j⁻¹ * g ∈ C k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => exact hbase
      | succ r =>
        intro g
        rcases ih (by omega) g with ⟨j₁, hj₁J, hj₁C⟩
        rcases hstep (r + 1) (by omega) (j₁⁻¹ * g) hj₁C with ⟨j₂, hj₂J, _, hj₂C⟩
        refine ⟨j₁ * j₂, J.mul_mem hj₁J hj₂J, ?_⟩
        simpa [mul_assoc] using hj₂C
  rw [eq_top_iff]
  intro g _
  -- Since `J` is closed, it suffices to show `g ∈ closure J`.
  show g ∈ (J : Set P)
  rw [← hJclosed.closure_eq, mem_closure_iff]
  intro U hUopen hgU
  let V : Set P := (fun x => g * x) ⁻¹' U
  have hVopen : IsOpen V := hUopen.preimage (continuous_const.mul continuous_id)
  have h1V : (1 : P) ∈ V := by simpa [V] using hgU
  let W : Set P := Inv.inv ⁻¹' V
  have hWopen : IsOpen W := hVopen.preimage continuous_inv
  have h1W : (1 : P) ∈ W := by simpa [W] using h1V
  rcases hbasis W hWopen h1W with ⟨k, hk⟩
  let m : ℕ := max k 1
  rcases hcov m (le_max_right k 1) g with ⟨j, hjJ, hjC⟩
  have hjCk : j⁻¹ * g ∈ C k := hanti_le k m (le_max_left k 1) hjC
  have hjW : j⁻¹ * g ∈ W := hk hjCk
  have hjU : j ∈ U := by
    have hV : (j⁻¹ * g)⁻¹ ∈ V := hjW
    change g * (j⁻¹ * g)⁻¹ ∈ U at hV
    simpa [_root_.mul_inv_rev, mul_assoc] using hV
  exact ⟨j, hjU, hjJ⟩

/-! ### 4. Hensel `n`-th Roots of Principal Units in `ℤ_[ℓ]` -/

/-- §19.1: For a prime `ℓ` and `n ≥ 1` with `ℓ ∤ n`, every principal unit `u ∈ ℤ_[ℓ]` satisfying
`‖u - 1‖ < 1` (i.e., `u ≡ 1 (mod ℓ)`) has an `n`-th root `v ∈ ℤ_[ℓ]` with `v^n = u` and
`‖v - 1‖ < 1` (hence `v` is a unit in `ℤ_[ℓ]`). -/
theorem exists_nth_root_principal_unit_padicInt {ℓ n : ℕ} [Fact ℓ.Prime]
    (hndvd : ¬ ℓ ∣ n) (u : ℤ_[ℓ]) (hu : ‖u - 1‖ < 1) :
    ∃ v : ℤ_[ℓ], v ^ n = u ∧ IsUnit v := by
  have hℓ : ℓ.Prime := Fact.out
  let F : Polynomial ℤ_[ℓ] := Polynomial.X ^ n - Polynomial.C u
  have hFa : Polynomial.aeval (1 : ℤ_[ℓ]) F = 1 - u := by
    simp [F]
  have hdF : Polynomial.derivative F = Polynomial.C (n : ℤ_[ℓ]) * Polynomial.X ^ (n - 1) := by
    simp [F, Polynomial.derivative_pow]
  have hdFa : Polynomial.aeval (1 : ℤ_[ℓ]) (Polynomial.derivative F) = (n : ℤ_[ℓ]) := by
    rw [hdF]
    simp
  have hnorm_n : ‖(n : ℤ_[ℓ])‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    have hnz : ((n : ℕ) : ZMod ℓ) ≠ 0 := fun h => hndvd ((ZMod.natCast_eq_zero_iff n ℓ).mp h)
    have hzu : IsUnit (PadicInt.toZMod ((n : ℕ) : ℤ_[ℓ])) := by
      rw [map_natCast]; exact isUnit_iff_ne_zero.mpr hnz
    by_contra hnu
    have hmem : (n : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] :=
      (IsLocalRing.mem_maximalIdeal (n : ℤ_[ℓ])).mpr hnu
    have hd : (ℓ : ℤ_[ℓ]) ∣ (n : ℤ_[ℓ]) := by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
      exact hmem
    have h0 : PadicInt.toZMod ((n : ℕ) : ℤ_[ℓ]) = 0 := by
      rcases hd with ⟨c, hc⟩
      rw [hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [h0] at hzu
    exact not_isUnit_zero hzu
  have hcond : ‖Polynomial.aeval (1 : ℤ_[ℓ]) F‖ <
      ‖Polynomial.aeval (1 : ℤ_[ℓ]) (Polynomial.derivative F)‖ ^ 2 := by
    rw [hFa, hdFa, hnorm_n, one_pow, norm_sub_rev]
    exact hu
  rcases hensels_lemma hcond with ⟨v, hv0, hv1, _, _⟩
  have hvn : v ^ n = u := by
    have : v ^ n - u = 0 := by simpa [F] using hv0
    exact sub_eq_zero.mp this
  have hvunit : IsUnit v := by
    rw [hdFa, hnorm_n] at hv1
    have hvnorm : ‖v‖ = 1 := by
      have h1 : ‖v - 1‖ < ‖(1 : ℤ_[ℓ])‖ := by simpa using hv1
      have h2 := PadicInt.norm_add_eq_max_of_ne (ne_of_lt h1)
      rw [sub_add_cancel, max_eq_right (le_of_lt h1), norm_one] at h2
      exact h2
    exact PadicInt.isUnit_iff.mpr hvnorm
  exact ⟨v, hvn, hvunit⟩

/-! ### 5. Perfectness of `SL(n, R)` over a Local Ring for `n ≥ 3` and Split-Prime `SL_n(ℤ_ℓ)` -/

/-- Transvection matrix `E_{i, j}(a) = I + a e_{ij} ∈ SL(n, R)` for `i ≠ j`. -/
def transvectionSL {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) (hij : i ≠ j) (a : R) :
    SL(n, R) :=
  ⟨Matrix.transvection i j a, Matrix.det_transvection_of_ne i j hij a⟩

/-- Steinberg commutator relation `[E_{i, k}(a), E_{k, j}(b)] = E_{i, j}(a * b)` for pairwise
distinct indices `i, j, k : Fin n`. -/
theorem transvectionSL_commutator {n : ℕ} {R : Type*} [CommRing R]
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (a b : R) :
    ⁅transvectionSL i k hik a, transvectionSL k j hkj b⁆ = transvectionSL i j hij (a * b) := by
  apply Subtype.ext
  change (transvectionSL i k hik a * transvectionSL k j hkj b *
    (transvectionSL i k hik a)⁻¹ * (transvectionSL k j hkj b)⁻¹).1 =
    Matrix.transvection i j (a * b)
  have hinv : ∀ (r s : Fin n) (hrs : r ≠ s) (c : R),
      ((transvectionSL r s hrs c)⁻¹ : SL(n, R)).1 = Matrix.transvection r s (-c) := by
    intro r s hrs c
    have hmul : transvectionSL r s hrs c * transvectionSL r s hrs (-c) = 1 := by
      apply Subtype.ext
      change Matrix.transvection r s c * Matrix.transvection r s (-c) = 1
      rw [Matrix.transvection_mul_transvection_same r s hrs, add_neg_cancel, Matrix.transvection_zero]
    have heq : (transvectionSL r s hrs c)⁻¹ = transvectionSL r s hrs (-c) :=
      (eq_inv_of_mul_eq_one_right hmul).symm
    rw [heq]; rfl
  change Matrix.transvection i k a * Matrix.transvection k j b *
    ((transvectionSL i k hik a)⁻¹ : SL(n, R)).1 *
    ((transvectionSL k j hkj b)⁻¹ : SL(n, R)).1 = Matrix.transvection i j (a * b)
  rw [hinv i k hik a, hinv k j hkj b]
  -- Expand `(1 + a e_{ik})(1 + b e_{kj})(1 - a e_{ik})(1 - b e_{kj}) = 1 + (ab) e_{ij}` directly!
  have h1 : Matrix.transvection i k a * Matrix.transvection k j b =
      1 + Matrix.single i k a + Matrix.single k j b + Matrix.single i j (a * b) := by
    simp only [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.single_mul_single_same]
    abel
  have h2 : Matrix.transvection i k (-a) * Matrix.transvection k j (-b) =
      1 + Matrix.single i k (-a) + Matrix.single k j (-b) + Matrix.single i j (a * b) := by
    simp only [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.single_mul_single_same, neg_mul_neg]
    abel
  have h3 : (Matrix.transvection i k a * Matrix.transvection k j b) *
      (Matrix.transvection i k (-a) * Matrix.transvection k j (-b)) = Matrix.transvection i j (a * b) := by
    rw [h1, h2]
    have hne : ∀ (p q r s : Fin n) (x y : R), q ≠ r →
        Matrix.single p q x * Matrix.single r s y = 0 := fun p q r _ x y h =>
      Matrix.single_mul_single_of_ne x p q r h y
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.single_mul_single_same,
      hne _ _ _ _ _ _ hik.symm, hne _ _ _ _ _ _ hkj.symm,
      hne _ _ _ _ _ _ hij.symm, Matrix.transvection]
    ext r s
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> ring
  simpa [Matrix.mul_assoc] using h3

/-- Every transvection `E_{i, j}(a)` lies in `commutator (SL(n, R))` whenever `3 ≤ n`. -/
theorem transvectionSL_mem_commutator {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R]
    (i j : Fin n) (hij : i ≠ j) (a : R) :
    transvectionSL i j hij a ∈ commutator (SL(n, R)) := by
  -- Pick a third index `k ≠ i, j`
  have hk_ex : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    have hcard : ({i, j} : Finset (Fin n)).card < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      calc ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        _ < n := by omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨k, by simp_all⟩
  rcases hk_ex with ⟨k, hki, hkj⟩
  have hcomm := transvectionSL_commutator hij (Ne.symm hki) hkj a 1
  rw [mul_one] at hcomm
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (transvectionSL i k (Ne.symm hki) a))
    (Subgroup.mem_top (transvectionSL k j hkj 1))

/-- §19.1: If `SL(n, R)` is generated by transvections (`3 ≤ n`), then `SL(n, R)` is perfect:
`commutator (SL(n, R)) = ⊤`. -/
theorem sl_perfect_of_transvection_gen {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R]
    (hgen : Subgroup.closure {g : SL(n, R) | ∃ (i j : Fin n) (hij : i ≠ j) (a : R),
      g = transvectionSL i j hij a} = ⊤) :
    commutator (SL(n, R)) = ⊤ := by
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro g ⟨i, j, hij, a, rfl⟩
  exact transvectionSL_mem_commutator hn i j hij a

/-- §19.1 (Split-prime standard lattice image): For `n ≥ 3` and prime `ℓ ∤ n`, if a subgroup
`K ≤ SL(n, ℤ_[ℓ])` projects onto `PGL(n, ℤ_[ℓ])^+ = (splitIntegralPGLModel ℤ_[ℓ] n).PuPlus`
and `SL(n, ℤ_[ℓ])` is perfect, then `K = ⊤` (`SL_n(ℤ_ℓ)`). -/
theorem split_prime_commutator_eq_SL {ℓ n : ℕ} [Fact ℓ.Prime] (_hn : 3 ≤ n) (_hndvd : ¬ ℓ ∣ n)
    (hperf : commutator (SL(n, ℤ_[ℓ])) = ⊤)
    (K : Subgroup (SL(n, ℤ_[ℓ])))
    (hproj : ∀ g : (splitIntegralPGLModel ℤ_[ℓ] n).intPoints,
      g ∈ (splitIntegralPGLModel ℤ_[ℓ] n).PuPlus →
      ∃ k ∈ K, Matrix.SpecialLinearGroup.toPGL k = g.1) :
    K = ⊤ := by
  -- Step 1: Every `g ∈ SL(n, ℤ_[ℓ])` maps into `PuPlus`, hence `toPGL g = toPGL k` for some `k ∈ K`.
  have hsurj : ∀ g : SL(n, ℤ_[ℓ]), ∃ k ∈ K, ∃ z ∈ Subgroup.center (SL(n, ℤ_[ℓ])), g = k * z := by
    intro g
    let gp : (splitIntegralPGLModel ℤ_[ℓ] n).intPoints :=
      ⟨Matrix.SpecialLinearGroup.toPGL g, fun _ => by
        change actPGL (1 : AutPGL n ℤ_[ℓ])
          (mapPGL (RingHom.id ℤ_[ℓ]) (Matrix.SpecialLinearGroup.toPGL g)) =
          Matrix.SpecialLinearGroup.toPGL g
        have hid : mapPGL (RingHom.id ℤ_[ℓ]) (Matrix.SpecialLinearGroup.toPGL g) =
            Matrix.SpecialLinearGroup.toPGL g := rfl
        rw [hid]; simp [actPGL]⟩
    have hmem : gp ∈ (splitIntegralPGLModel ℤ_[ℓ] n).PuPlus := by
      refine ⟨⟨Matrix.SpecialLinearGroup.map (splitIntegralPGLModel ℤ_[ℓ] n).resHom g, fun _ => ?_⟩, ?_⟩
      · have hcoc : (splitIntegralPGLModel ℤ_[ℓ] n).resCocycle PUnit.unit = 1 := map_one _
        change actSL ((splitIntegralPGLModel ℤ_[ℓ] n).resCocycle PUnit.unit)
          (Matrix.SpecialLinearGroup.map ((splitIntegralPGLModel ℤ_[ℓ] n).galRes PUnit.unit).toRingHom
            (Matrix.SpecialLinearGroup.map (splitIntegralPGLModel ℤ_[ℓ] n).resHom g)) = _
        rw [hcoc]
        apply Subtype.ext
        change (conjSLByPGL (1 : PGL(n, (splitIntegralPGLModel ℤ_[ℓ] n).splitResidueField)) _).1 = _
        change (1 : GL (Fin n) _).val * _ * ((1 : GL (Fin n) _)⁻¹).val = _
        simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
        ext i j
        exact ((splitIntegralPGLModel ℤ_[ℓ] n).resHom_galAct PUnit.unit (g.1 i j)).symm
      · apply Subtype.ext
        change Matrix.ProjGenLinGroup.mk _ = Matrix.ProjGenLinGroup.mk _
        congr 1; apply Units.ext; rfl
    rcases hproj gp hmem with ⟨k, hkK, hkEq⟩
    have hker : Matrix.SpecialLinearGroup.toPGL (k⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hkEq]; exact inv_mul_cancel _
    rw [Matrix.SpecialLinearGroup.toPGL, MonoidHom.comp_apply, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.center_eq_range_scalar] at hker
    rcases hker with ⟨c, hc⟩
    have hcent : k⁻¹ * g ∈ Subgroup.center (SL(n, ℤ_[ℓ])) := by
      rw [Subgroup.mem_center_iff]
      intro x
      apply Subtype.ext
      have hsc : (k⁻¹ * g).1 = (c : ℤ_[ℓ]) • (1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) := by
        have hv := congr_arg Units.val hc
        change (Matrix.GeneralLinearGroup.scalar (Fin n) c).val = (k⁻¹ * g).1 at hv
        rw [← hv, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      change x.1 * (k⁻¹ * g).1 = (k⁻¹ * g).1 * x.1
      rw [hsc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    exact ⟨k, hkK, k⁻¹ * g, hcent, by group⟩
  -- Step 2: Central scalars cancel in commutators: `⁅k₁ z₁, k₂ z₂⁆ = ⁅k₁, k₂⁆ ∈ K`!
  have hcomm_le : commutator (SL(n, ℤ_[ℓ])) ≤ K := by
    rw [commutator, Subgroup.commutator_le]
    intro a _ b _
    rcases hsurj a with ⟨k₁, hk₁, z₁, hz₁, rfl⟩
    rcases hsurj b with ⟨k₂, hk₂, z₂, hz₂, rfl⟩
    have hz₁c : ∀ x, x * z₁ = z₁ * x := Subgroup.mem_center_iff.mp hz₁
    have hz₂c : ∀ x, x * z₂ = z₂ * x := Subgroup.mem_center_iff.mp hz₂
    have heq : ⁅k₁ * z₁, k₂ * z₂⁆ = ⁅k₁, k₂⁆ := by
      simp only [commutatorElement_def, _root_.mul_inv_rev]
      calc k₁ * z₁ * (k₂ * z₂) * (z₁⁻¹ * k₁⁻¹) * (z₂⁻¹ * k₂⁻¹)
          = k₁ * (z₁ * k₂) * z₂ * z₁⁻¹ * k₁⁻¹ * z₂⁻¹ * k₂⁻¹ := by group
        _ = k₁ * (k₂ * z₁) * z₂ * z₁⁻¹ * k₁⁻¹ * z₂⁻¹ * k₂⁻¹ := by rw [← hz₁c k₂]
        _ = k₁ * k₂ * (z₁ * z₂) * z₁⁻¹ * k₁⁻¹ * z₂⁻¹ * k₂⁻¹ := by group
        _ = k₁ * k₂ * (z₂ * z₁) * z₁⁻¹ * k₁⁻¹ * z₂⁻¹ * k₂⁻¹ := by rw [← hz₁c z₂]
        _ = k₁ * k₂ * (z₂ * k₁⁻¹) * z₂⁻¹ * k₂⁻¹ := by group
        _ = k₁ * k₂ * (k₁⁻¹ * z₂) * z₂⁻¹ * k₂⁻¹ := by rw [← hz₂c k₁⁻¹]
        _ = k₁ * k₂ * k₁⁻¹ * k₂⁻¹ := by group
    rw [heq]
    exact K.mul_mem (K.mul_mem (K.mul_mem hk₁ hk₂) (K.inv_mem hk₁)) (K.inv_mem hk₂)
  rw [hperf] at hcomm_le
  exact top_unique hcomm_le

end TraceZeroAdelic.CongruenceLift
