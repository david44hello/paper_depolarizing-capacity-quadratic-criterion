-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.BinomialMoments
public import Mathlib.Tactic

/-!
# Moments of the level inside the blocks with index `r` (Section 7)

The sums of `(2 b - l)^s`, `s ≤ 4`, over the weights of a block are explicit polynomials in `L = l + 1` times
the total weight of the block, up to an exponentially small error. The same holds for the two sums that belong to
the transition entries.
-/

@[expose] public section

open scoped BigOperators

namespace DepolarizingCriterion

/-- The sum of `(2 b - l)^s` over the weights of the blocks with index `r`. -/
noncomputable def levelPower (n k : ℕ) (t : ℝ) (r s : ℕ) : ℝ :=
  ∑ b ∈ Finset.range (n - 2 * r + 1), ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
    hiddenWeight n k t r b g h * (2 * (b : ℝ) - (n - 2 * r)) ^ s

/-- The sum of `(b + 1) h / (g + 1)`, times `(2 b + 1 - l)^s`, over the weights of the blocks with index `r`. -/
noncomputable def transitionPower (n k : ℕ) (t : ℝ) (r s : ℕ) : ℝ :=
  ∑ b ∈ Finset.range (n - 2 * r + 1), ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
    hiddenWeight n k t r b g h * (((b : ℝ) + 1) * (h / (g + 1)) * (2 * b + 1 - (n - 2 * r)) ^ s)

/-- The main part of the total weight of the blocks with index `r`. -/
noncomputable def blockMass (n : ℕ) (t : ℝ) (r : ℕ) : ℝ :=
  indexWeight n t r * (((n : ℝ) + 1 - 2 * r) / ((n + 1) * t))

/-- The exponentially small comparison weight. -/
noncomputable def lowWeight (n : ℕ) (t : ℝ) (r : ℕ) : ℝ :=
  (n.choose r : ℝ) * ((1 + t) / 2) ^ r * ((1 - t) / 2) ^ (n - r)

/-- The mean of `2 b - l`, with `m = k - n / 2`. -/
noncomputable def levelMeanOne (n t m L : ℝ) : ℝ := 2 * m * (L * t - 1) / (n * t)

/-- The mean of `(2 b - l)²`. -/
noncomputable def levelMeanTwo (n t m L : ℝ) : ℝ :=
  (L ^ 2 * t ^ 2 * (4 * m ^ 2 - n) - L * t * (12 * m ^ 2 - n ^ 2 - 2 * n) - 4 * m ^ 2 * t ^ 2 + 12 * m ^ 2 - n ^ 2 +
    n * t ^ 2 - 2 * n) / (n * t ^ 2 * (n - 1))

/-- The mean of `(2 b - l)³`. -/
noncomputable def levelMeanThree (n t m L : ℝ) : ℝ :=
  (2 * L ^ 3 * m * t ^ 3 * (4 * m ^ 2 - 3 * n + 2) - 6 * L ^ 2 * m * t ^ 2 * (8 * m ^ 2 - n ^ 2 - 3 * n + 2) -
    2 * L * m * t * (16 * m ^ 2 * t ^ 2 - 60 * m ^ 2 - n ^ 2 * t ^ 2 + 9 * n ^ 2 - 9 * n * t ^ 2 + 18 * n +
      6 * t ^ 2 - 12) +
    2 * m * (36 * m ^ 2 * t ^ 2 - 60 * m ^ 2 - 4 * n ^ 2 * t ^ 2 + 9 * n ^ 2 - 15 * n * t ^ 2 + 18 * n +
      10 * t ^ 2 - 12)) / (n * t ^ 3 * (n - 2) * (n - 1))

/-- The mean of `(2 b - l)⁴`. -/
noncomputable def levelMeanFour (n t m L : ℝ) : ℝ :=
  (L ^ 4 * t ^ 4 * (16 * m ^ 4 - 24 * m ^ 2 * n + 32 * m ^ 2 + 3 * n ^ 2 - 6 * n) -
    2 * L ^ 3 * t ^ 3 * (80 * m ^ 4 - 12 * m ^ 2 * n ^ 2 - 60 * m ^ 2 * n + 88 * m ^ 2 + 3 * n ^ 3 - 12 * n) -
    L ^ 2 * t ^ 2 * (160 * m ^ 4 * t ^ 2 - 720 * m ^ 4 - 16 * m ^ 2 * n ^ 2 * t ^ 2 + 144 * m ^ 2 * n ^ 2 -
      160 * m ^ 2 * n * t ^ 2 + 360 * m ^ 2 * n + 224 * m ^ 2 * t ^ 2 - 576 * m ^ 2 - 3 * n ^ 4 + 4 * n ^ 3 * t ^ 2 -
      18 * n ^ 3 + 10 * n ^ 2 * t ^ 2 + 12 * n ^ 2 - 36 * n * t ^ 2 + 72 * n) +
    L * t * (880 * m ^ 4 * t ^ 2 - 1680 * m ^ 4 - 144 * m ^ 2 * n ^ 2 * t ^ 2 + 360 * m ^ 2 * n ^ 2 -
      600 * m ^ 2 * n * t ^ 2 + 720 * m ^ 2 * n + 896 * m ^ 2 * t ^ 2 - 1200 * m ^ 2 + n ^ 4 * t ^ 2 - 9 * n ^ 4 +
      30 * n ^ 3 * t ^ 2 - 36 * n ^ 3 - 4 * n ^ 2 * t ^ 2 + 36 * n ^ 2 - 120 * n * t ^ 2 + 144 * n) +
    144 * m ^ 4 * t ^ 4 - 1440 * m ^ 4 * t ^ 2 + 1680 * m ^ 4 - 16 * m ^ 2 * n ^ 2 * t ^ 4 +
    264 * m ^ 2 * n ^ 2 * t ^ 2 - 360 * m ^ 2 * n ^ 2 - 136 * m ^ 2 * n * t ^ 4 + 840 * m ^ 2 * n * t ^ 2 -
    720 * m ^ 2 * n + 192 * m ^ 2 * t ^ 4 - 1296 * m ^ 2 * t ^ 2 + 1200 * m ^ 2 - 4 * n ^ 4 * t ^ 2 + 9 * n ^ 4 +
    4 * n ^ 3 * t ^ 4 - 42 * n ^ 3 * t ^ 2 + 36 * n ^ 3 + 7 * n ^ 2 * t ^ 4 + 16 * n ^ 2 * t ^ 2 - 36 * n ^ 2 -
    30 * n * t ^ 4 + 168 * n * t ^ 2 - 144 * n) / (n * t ^ 4 * (n - 3) * (n - 2) * (n - 1))

/-! ### Shifted binomial sums -/

private noncomputable def levelRising (n k : ℕ) (t : ℝ) (r i : ℕ) : ℝ :=
  ∑ b ∈ Finset.range (n - 2 * r + 1), ∑ g ∈ Finset.range (n + 1),
    ∑ h ∈ Finset.range (n + 1),
      hiddenWeight n k t r b g h * ((b + 1).ascFactorial i : ℝ)

/-- Removing the first `d` terms from a binomial sum, without dividing by `t`. -/
private theorem shifted_binomial_sum_level
    (l d : ℕ) (t q : ℝ) (φ : ℕ → ℝ) :
    t ^ d *
        (∑ j ∈ Finset.range (l + 1),
          q ^ (l - j) * t ^ j * ((l + d).choose (j + d) : ℝ) * φ (j + d)) =
      binomialSum (l + d) t q φ -
        ∑ J ∈ Finset.range d,
          ((l + d).choose J : ℝ) * t ^ J * q ^ (l + d - J) * φ J := by
  have hsplit :
      binomialSum (l + d) t q φ =
        (∑ J ∈ Finset.range d,
          ((l + d).choose J : ℝ) * t ^ J * q ^ (l + d - J) * φ J) +
        ∑ j ∈ Finset.range (l + 1),
          ((l + d).choose (j + d) : ℝ) * t ^ (j + d) *
            q ^ (l - j) * φ (j + d) := by
    unfold binomialSum
    rw [show l + d + 1 = d + (l + 1) by omega, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hindex : d + j = j + d := Nat.add_comm _ _
    have hexp : l + d - (j + d) = l - j := by omega
    simp only [hindex, hexp]
  have hmul :
      t ^ d *
          (∑ j ∈ Finset.range (l + 1),
            q ^ (l - j) * t ^ j * ((l + d).choose (j + d) : ℝ) * φ (j + d)) =
        ∑ j ∈ Finset.range (l + 1),
          ((l + d).choose (j + d) : ℝ) * t ^ (j + d) *
            q ^ (l - j) * φ (j + d) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_add]
    ring
  rw [hmul]
  linear_combination -hsplit

private theorem choose_balance_level (n r : ℕ) :
    ((n : ℝ) + 1 - r) * ((n + 1).choose r : ℝ) =
      ((n : ℝ) + 1) * (n.choose r : ℝ) := by
  induction n generalizing r with
  | zero =>
      cases r with
      | zero => norm_num
      | succ r =>
          cases r with
          | zero => norm_num
          | succ r => simp [Nat.choose_succ_succ]
  | succ n ih =>
      cases r with
      | zero => simp
      | succ r =>
          have h₀ := ih r
          have h₁ := ih (r + 1)
          have hp : ((n + 1).choose (r + 1) : ℝ) =
              (n.choose r : ℝ) + (n.choose (r + 1) : ℝ) := by
            exact_mod_cast (Nat.choose_succ_succ n r)
          rw [Nat.choose_succ_succ (n + 1) r]
          simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] at h₀ h₁ ⊢
          simp only [hp] at h₁ ⊢
          nlinarith

private theorem blockMult_le_choose_level (n r : ℕ) :
    blockMult n r ≤ (n.choose r : ℝ) := by
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hC : 0 ≤ ((n + 1).choose r : ℝ) := by positivity
  have hr : 0 ≤ (r : ℝ) := by positivity
  have hbal := choose_balance_level n r
  unfold blockMult
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hN).2
  nlinarith [mul_nonneg hr hC]

private theorem blockMult_nonneg_level {n r : ℕ} (hr : 2 * r ≤ n) :
    0 ≤ blockMult n r := by
  have hrR : (2 : ℝ) * r ≤ n := by exact_mod_cast hr
  unfold blockMult
  apply mul_nonneg
  · apply div_nonneg
    · linarith
    · positivity
  · positivity

private theorem lowWeight_nonneg_level (n r : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ lowWeight n t r := by
  have hp : 0 ≤ (1 + t) / 2 := by linarith
  have hq : 0 ≤ (1 - t) / 2 := by linarith
  unfold lowWeight
  positivity

private theorem blockMass_mul_t_level {n r : ℕ} {t : ℝ}
    (hr : 2 * r ≤ n) (ht : t ≠ 0) :
    blockMass n t r * t =
      blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
        ((1 + t) / 2) ^ (n - 2 * r + 1) := by
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have he : n + 1 - r = r + (n - 2 * r + 1) := by omega
  unfold blockMass indexWeight blockMult
  rw [he, pow_add _ r (n - 2 * r + 1), mul_pow]
  generalize ((1 + t) / 2 : ℝ) = p
  generalize ((1 - t) / 2 : ℝ) = q
  field_simp [hN, ht] <;> ring

private theorem zero_error_le_lowWeight {n r : ℕ} {t : ℝ}
    (hr : 2 * r ≤ n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
        ((1 - t) / 2) ^ (n - 2 * r + 1) ≤
      lowWeight n t r := by
  have hp0 : 0 ≤ (1 + t) / 2 := by linarith
  have hq0 : 0 ≤ (1 - t) / 2 := by linarith
  have hq1 : (1 - t) / 2 ≤ 1 := by linarith
  have hbm := blockMult_nonneg_level hr
  have hcoef :
      blockMult n r * ((1 - t) / 2) ≤ (n.choose r : ℝ) := by
    calc
      blockMult n r * ((1 - t) / 2) ≤ blockMult n r * 1 :=
        mul_le_mul_of_nonneg_left hq1 hbm
      _ = blockMult n r := mul_one _
      _ ≤ (n.choose r : ℝ) := blockMult_le_choose_level n r
  have he : n - r = r + (n - 2 * r) := by omega
  have hprod :
      ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
          ((1 - t) / 2) ^ (n - 2 * r + 1) =
        ((1 + t) / 2) ^ r * ((1 - t) / 2) ^ (n - r) * ((1 - t) / 2) := by
    rw [mul_pow, he, pow_add _ r (n - 2 * r), pow_succ]
    ring
  calc
    blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
        ((1 - t) / 2) ^ (n - 2 * r + 1) =
        blockMult n r *
          (((1 + t) / 2 * ((1 - t) / 2)) ^ r *
            ((1 - t) / 2) ^ (n - 2 * r + 1)) := by ring
    _ = (blockMult n r * ((1 - t) / 2)) *
        (((1 + t) / 2) ^ r * ((1 - t) / 2) ^ (n - r)) := by
      rw [hprod]
      ring
    _ ≤ (n.choose r : ℝ) *
        (((1 + t) / 2) ^ r * ((1 - t) / 2) ^ (n - r)) :=
      mul_le_mul_of_nonneg_right hcoef
        (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq0 _))
    _ = lowWeight n t r := by
      unfold lowWeight
      ring

private theorem levelRising_zero (n k : ℕ) (t : ℝ) (r : ℕ) :
    levelRising n k t r 0 = levelPower n k t r 0 := by
  simp [levelRising, levelPower]

private theorem levelPower_one_rising (n k : ℕ) (t : ℝ) (r : ℕ) :
    let D : ℝ := (n : ℝ) - 2 * r + 2
    levelPower n k t r 1 =
      2 * levelRising n k t r 1 - D * levelRising n k t r 0 := by
  dsimp only
  simp only [levelPower, levelRising, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro g hg
  apply Finset.sum_congr rfl
  intro h hh
  simp [Nat.ascFactorial_succ] <;> ring

private theorem levelPower_two_rising (n k : ℕ) (t : ℝ) (r : ℕ) :
    let D : ℝ := (n : ℝ) - 2 * r + 2
    levelPower n k t r 2 =
      4 * levelRising n k t r 2 -
        4 * (D + 1) * levelRising n k t r 1 +
          D ^ 2 * levelRising n k t r 0 := by
  dsimp only
  simp only [levelPower, levelRising, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro g hg
  apply Finset.sum_congr rfl
  intro h hh
  simp [Nat.ascFactorial_succ] <;> ring

private theorem levelPower_three_rising (n k : ℕ) (t : ℝ) (r : ℕ) :
    let D : ℝ := (n : ℝ) - 2 * r + 2
    levelPower n k t r 3 =
      8 * levelRising n k t r 3 -
        (12 * D + 24) * levelRising n k t r 2 +
          (6 * D ^ 2 + 12 * D + 8) * levelRising n k t r 1 -
            D ^ 3 * levelRising n k t r 0 := by
  dsimp only
  simp only [levelPower, levelRising, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro g hg
  apply Finset.sum_congr rfl
  intro h hh
  simp [Nat.ascFactorial_succ] <;> ring

private theorem levelPower_four_rising (n k : ℕ) (t : ℝ) (r : ℕ) :
    let D : ℝ := (n : ℝ) - 2 * r + 2
    levelPower n k t r 4 =
      16 * levelRising n k t r 4 -
        (32 * D + 96) * levelRising n k t r 3 +
          (24 * D ^ 2 + 96 * D + 112) * levelRising n k t r 2 -
            (8 * D ^ 3 + 24 * D ^ 2 + 32 * D + 16) * levelRising n k t r 1 +
              D ^ 4 * levelRising n k t r 0 := by
  dsimp only
  simp only [levelPower, levelRising, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro g hg
  apply Finset.sum_congr rfl
  intro h hh
  simp [Nat.ascFactorial_succ] <;> ring

private theorem transitionPower_one_rising (n k : ℕ) (t : ℝ) (r : ℕ) :
    transitionPower n k t r 1 =
      2 * (∑ b ∈ Finset.range (n - 2 * r + 1),
        ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
          hiddenWeight n k t r b g h *
            (((b : ℝ) + 1) * ((b : ℝ) + 2) * (h / (g + 1)))) -
        ((n : ℝ) - 2 * r + 3) * transitionPower n k t r 0 := by
  simp only [transitionPower, pow_zero, pow_one, mul_one, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro g hg
  apply Finset.sum_congr rfl
  intro h hh
  ring

/-! ### One estimate for all block sums -/

/-- The sum over the marked letters that occurs in every block sum, with `d - 1` marks more than letters. -/
private noncomputable def blockSum (n r d : ℕ) (t : ℝ) (φ : ℕ → ℝ) : ℝ :=
  blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r * ∑ j ∈ Finset.range (n - 2 * r + 1),
    ((1 - t) / 2) ^ (n - 2 * r - j) * t ^ j * ((n - 2 * r + d).choose (j + d) : ℝ) * φ (j + d)

/-- The mean that belongs to `φ = ∑ a c * fallR c`. -/
private noncomputable def riseMean (d : ℕ) (a : ℕ → ℝ) (M t : ℝ) : ℝ :=
  (∑ c ∈ Finset.range d, a c * fallR c M * t ^ c * ((1 + t) / 2) ^ (d - 1 - c)) / t ^ (d - 1)

private theorem abs_fallR_le {c J : ℕ} (hc : c < 5) (hJ : J < 5) : |fallR c (J : ℝ)| ≤ 256 := by
  rw [fallR_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have h : J.descFactorial c ≤ 256 := by
    interval_cases c <;> interval_cases J <;> decide
  exact_mod_cast h

private theorem abs_shift_error_le {n r d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 5) (hr : 2 * r ≤ n) {t K : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {a : ℕ → ℝ} (ha : ∀ c, |a c| ≤ K) {φ : ℕ → ℝ} (hφ : ∀ J, φ J = ∑ c ∈ Finset.range d, a c * fallR c (J : ℝ)) :
    |blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r * ∑ J ∈ Finset.range d,
        ((n - 2 * r + d).choose J : ℝ) * t ^ J * ((1 - t) / 2) ^ (n - 2 * r + d - J) * φ J| ≤
      4000000 * K * ((n : ℝ) + 1) ^ 4 * lowWeight n t r := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (ha 0)
  have hq0 : 0 ≤ (1 - t) / 2 := by linarith
  have hq1 : (1 - t) / 2 ≤ 1 := by linarith
  have hw0 : 0 ≤ blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r :=
    mul_nonneg (blockMult_nonneg_level hr) (by positivity)
  have hlow := zero_error_le_lowWeight hr ht0 ht1
  have hlow0 := lowWeight_nonneg_level n r ht0 ht1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hφle : ∀ J, J < d → |φ J| ≤ 1280 * K := by
    intro J hJ
    rw [hφ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _c ∈ Finset.range d, K * 256 := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [abs_mul]
          exact mul_le_mul (ha c) (abs_fallR_le (by have := Finset.mem_range.mp hc; omega) (by omega)) (abs_nonneg _) hK
      _ = d * (K * 256) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 5 * (K * 256) := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
      _ = 1280 * K := by ring
  have hchoose : ∀ J, J < d → ((n - 2 * r + d).choose J : ℝ) ≤ 625 * ((n : ℝ) + 1) ^ 4 := by
    intro J hJ
    have h1 : (n - 2 * r + d).choose J ≤ (5 * (n + 1)) ^ 4 := by
      calc
        _ ≤ (n - 2 * r + d) ^ J := Nat.choose_le_pow _ _
        _ ≤ (5 * (n + 1)) ^ J := Nat.pow_le_pow_left (by omega) J
        _ ≤ (5 * (n + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : ((n - 2 * r + d).choose J : ℝ) ≤ (5 * ((n : ℝ) + 1)) ^ 4 := by exact_mod_cast h1
    calc
      _ ≤ (5 * ((n : ℝ) + 1)) ^ 4 := h2
      _ = 625 * ((n : ℝ) + 1) ^ 4 := by ring
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _J ∈ Finset.range d, 800000 * K * ((n : ℝ) + 1) ^ 4 * lowWeight n t r := by
        refine Finset.sum_le_sum fun J hJ => ?_
        have hJd := Finset.mem_range.mp hJ
        have hpow : ((1 - t) / 2) ^ (n - 2 * r + d - J) ≤ ((1 - t) / 2) ^ (n - 2 * r + 1) :=
          pow_le_pow_of_le_one hq0 hq1 (by omega)
        have htJ : t ^ J ≤ 1 := pow_le_one₀ ht0 ht1
        have hsplit : blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
            (((n - 2 * r + d).choose J : ℝ) * t ^ J * ((1 - t) / 2) ^ (n - 2 * r + d - J) * φ J) =
            (blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r * ((1 - t) / 2) ^ (n - 2 * r + d - J)) *
              (((n - 2 * r + d).choose J : ℝ) * t ^ J) * φ J := by ring
        rw [hsplit, abs_mul, abs_of_nonneg (by positivity)]
        have h1 : blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r * ((1 - t) / 2) ^ (n - 2 * r + d - J) ≤ lowWeight n t r :=
          (mul_le_mul_of_nonneg_left hpow hw0).trans hlow
        have h2 : ((n - 2 * r + d).choose J : ℝ) * t ^ J ≤ 625 * ((n : ℝ) + 1) ^ 4 := by
          calc
            _ ≤ ((n - 2 * r + d).choose J : ℝ) * 1 := mul_le_mul_of_nonneg_left htJ (Nat.cast_nonneg _)
            _ ≤ _ := by rw [mul_one]; exact hchoose J hJd
        calc
          _ ≤ lowWeight n t r * (625 * ((n : ℝ) + 1) ^ 4) * (1280 * K) :=
              mul_le_mul (mul_le_mul h1 h2 (by positivity) hlow0) (hφle J hJd) (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ = d * (800000 * K * ((n : ℝ) + 1) ^ 4 * lowWeight n t r) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 5 * (800000 * K * ((n : ℝ) + 1) ^ 4 * lowWeight n t r) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
    _ = _ := by ring

private theorem blockSum_scaled {n r d : ℕ} (hd1 : 1 ≤ d) (hr : 2 * r ≤ n) {t : ℝ} (ht : t ≠ 0) {a : ℕ → ℝ} {φ : ℕ → ℝ}
    (hφ : ∀ J, φ J = ∑ c ∈ Finset.range d, a c * fallR c (J : ℝ)) :
    t ^ d * (blockSum n r d t φ - blockMass n t r * riseMean d a ((n - 2 * r + d : ℕ) : ℝ) t) =
      -(blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r * ∑ J ∈ Finset.range d,
        ((n - 2 * r + d).choose J : ℝ) * t ^ J * ((1 - t) / 2) ^ (n - 2 * r + d - J) * φ J) := by
  have hs := shifted_binomial_sum_level (n - 2 * r) d t ((1 - t) / 2) φ
  have hm := blockMass_mul_t_level hr ht
  have hbin : binomialSum (n - 2 * r + d) t ((1 - t) / 2) φ = ((1 + t) / 2) ^ (n - 2 * r + 1) *
      ∑ c ∈ Finset.range d, a c * fallR c ((n - 2 * r + d : ℕ) : ℝ) * t ^ c * ((1 + t) / 2) ^ (d - 1 - c) := by
    rw [binomialSum_congr hφ, binomialSum_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' := Finset.mem_range.mp hc
    rw [binomialSum_mul_left, binomialSum_fallR (by omega), show t + (1 - t) / 2 = (1 + t) / 2 by ring,
      show n - 2 * r + d - c = (n - 2 * r + 1) + (d - 1 - c) by omega, pow_add]
    ring
  have hmean : t ^ d * (blockMass n t r * riseMean d a ((n - 2 * r + d : ℕ) : ℝ) t) = blockMass n t r * t *
      ∑ c ∈ Finset.range d, a c * fallR c ((n - 2 * r + d : ℕ) : ℝ) * t ^ c * ((1 + t) / 2) ^ (d - 1 - c) := by
    unfold riseMean
    have h1 : t ^ d = t ^ (d - 1) * t := by rw [← pow_succ]; congr 1; omega
    have h2 : t ^ (d - 1) ≠ 0 := pow_ne_zero _ ht
    rw [h1]
    field_simp
  rw [mul_sub, hmean, hm]
  unfold blockSum
  rw [hbin] at hs
  linear_combination (blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r) * hs

/-- **The estimate.** A block sum is the block mass times its mean, up to an exponentially small error. -/
private theorem abs_blockSum_sub_le {n r d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 5) (hr : 2 * r ≤ n) {t t₀ K : ℝ} (ht₀ : 0 < t₀)
    (ht0 : t₀ ≤ t) (ht1 : t < 1) {a : ℕ → ℝ} (ha : ∀ c, |a c| ≤ K) {φ : ℕ → ℝ}
    (hφ : ∀ J, φ J = ∑ c ∈ Finset.range d, a c * fallR c (J : ℝ)) :
    |blockSum n r d t φ - blockMass n t r * riseMean d a ((n - 2 * r + d : ℕ) : ℝ) t| ≤
      4000000 * K / t₀ ^ 5 * (((n : ℝ) + 1) ^ 4 * lowWeight n t r) := by
  have ht : 0 < t := ht₀.trans_le ht0
  have h1 := abs_shift_error_le hd1 hd hr ht.le ht1.le ha hφ
  have h2 := congrArg abs (blockSum_scaled hd1 hr ht.ne' hφ)
  rw [abs_mul, abs_neg, abs_of_pos (pow_pos ht d)] at h2
  rw [← h2] at h1
  have h3 : t₀ ^ 5 ≤ t ^ d :=
    (pow_le_pow_left₀ ht₀.le ht0 5).trans (pow_le_pow_of_le_one ht.le ht1.le hd)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ |blockSum n r d t φ - blockMass n t r * riseMean d a ((n - 2 * r + d : ℕ) : ℝ) t| * t ^ d :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ ≤ _ := by linarith

/-! ### The coefficients -/

/-- The quotients of falling factorials `k (k - 1) ... / (n (n - 1) ...)` lie between 0 and 1. -/
private theorem fallingQuotient_mem {n k : ℕ} (hk : k ≤ n) (a : ℕ) :
    0 ≤ (k.descFactorial a : ℝ) / n.descFactorial a ∧ (k.descFactorial a : ℝ) / n.descFactorial a ≤ 1 := by
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  exact_mod_cast Nat.descFactorial_le a hk

private noncomputable def coef1 (x1 : ℝ) : ℕ → ℝ
  | 0 => 1 - 2 * x1
  | 1 => x1
  | _ => 0
private noncomputable def coef2 (x1 x2 : ℝ) : ℕ → ℝ
  | 0 => -12 * x1 + 12 * x2 + 2
  | 1 => 4 * x1 - 6 * x2
  | 2 => x2
  | _ => 0
private noncomputable def coef3 (x1 x2 x3 : ℝ) : ℕ → ℝ
  | 0 => -72 * x1 + 180 * x2 - 120 * x3 + 6
  | 1 => 18 * x1 - 72 * x2 + 60 * x3
  | 2 => 9 * x2 - 12 * x3
  | 3 => x3
  | _ => 0
private noncomputable def coef4 (x1 x2 x3 x4 : ℝ) : ℕ → ℝ
  | 0 => -480 * x1 + 2160 * x2 - 3360 * x3 + 1680 * x4 + 24
  | 1 => 96 * x1 - 720 * x2 + 1440 * x3 - 840 * x4
  | 2 => 72 * x2 - 240 * x3 + 180 * x4
  | 3 => 16 * x3 - 20 * x4
  | 4 => x4
  | _ => 0

private theorem rising_bound {n k r : ℕ} (hk : k ≤ n) (hr : 2 * r ≤ n) {t t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht0 : t₀ ≤ t) (ht1 : t < 1) {i : ℕ} (hi : i ≤ 4) {a : ℕ → ℝ} (ha : ∀ c, |a c| ≤ 10000)
    (hφ : ∀ J : ℕ, ∑ s ∈ Finset.range (i + 1), (i.choose s : ℝ) * ((i.factorial : ℝ) / s.factorial) *
      ((k.descFactorial s : ℝ) / n.descFactorial s) * fallR s ((J : ℝ) - (i + 1)) =
        ∑ c ∈ Finset.range (i + 1), a c * fallR c (J : ℝ)) :
    |levelRising n k t r i - blockMass n t r * riseMean (i + 1) a ((n - 2 * r + (i + 1) : ℕ) : ℝ) t| ≤
      40000000000 / t₀ ^ 5 * (((n : ℝ) + 1) ^ 4 * lowWeight n t r) := by
  have h := abs_blockSum_sub_le (d := i + 1) (by omega) (by omega) hr ht₀ ht0 ht1 ha
    (φ := fun J => ∑ s ∈ Finset.range (i + 1), (i.choose s : ℝ) * ((i.factorial : ℝ) / s.factorial) *
      ((k.descFactorial s : ℝ) / n.descFactorial s) * fallR s ((J : ℝ) - (i + 1))) hφ
  have hsum : levelRising n k t r i = blockSum n r (i + 1) t (fun J => ∑ s ∈ Finset.range (i + 1), (i.choose s : ℝ) *
      ((i.factorial : ℝ) / s.factorial) * ((k.descFactorial s : ℝ) / n.descFactorial s) *
        fallR s ((J : ℝ) - (i + 1))) := by
    unfold levelRising blockSum
    rw [sum_hiddenWeight_ascFactorial hk hr t i]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show n - 2 * r + 1 + i = n - 2 * r + (i + 1) by omega, show j + 1 + i = j + (i + 1) by omega]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show ((j + (i + 1) : ℕ) : ℝ) - ((i : ℝ) + 1) = (j : ℝ) by push_cast; ring, fallR_natCast]
    ring
  rw [hsum]
  refine h.trans (le_of_eq ?_)
  ring

private theorem level_cast {n r : ℕ} (hr : 2 * r ≤ n) (d : ℕ) : ((n - 2 * r + d : ℕ) : ℝ) = (n : ℝ) - 2 * r + d := by
  rw [Nat.cast_add, Nat.cast_sub hr]; push_cast; ring

private theorem quotient_values (n k : ℕ) :
    (k.descFactorial 1 : ℝ) / n.descFactorial 1 = (k : ℝ) / n ∧
    (k.descFactorial 2 : ℝ) / n.descFactorial 2 = (k : ℝ) * (k - 1) / (n * (n - 1)) ∧
    (k.descFactorial 3 : ℝ) / n.descFactorial 3 = (k : ℝ) * (k - 1) * (k - 2) / (n * (n - 1) * (n - 2)) ∧
    (k.descFactorial 4 : ℝ) / n.descFactorial 4 =
      (k : ℝ) * (k - 1) * (k - 2) * (k - 3) / (n * (n - 1) * (n - 2) * (n - 3)) := by
  simp only [← fallR_natCast]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fallR, Finset.prod_range_succ]

private theorem abs_combination_le {B E N : ℝ} (hN : 1 ≤ N) (hE : 0 ≤ E) {q0 q1 q2 q3 q4 R0 R1 R2 R3 R4 m0 m1 m2 m3 m4 : ℝ}
    (h0 : |R0 - B * m0| ≤ E) (h1 : |R1 - B * m1| ≤ E) (h2 : |R2 - B * m2| ≤ E) (h3 : |R3 - B * m3| ≤ E)
    (h4 : |R4 - B * m4| ≤ E) (k0 : |q0| ≤ 400 * N ^ 4) (k1 : |q1| ≤ 400 * N ^ 4) (k2 : |q2| ≤ 400 * N ^ 4)
    (k3 : |q3| ≤ 400 * N ^ 4) (k4 : |q4| ≤ 400 * N ^ 4) :
    |q0 * R0 + q1 * R1 + q2 * R2 + q3 * R3 + q4 * R4 - B * (q0 * m0 + q1 * m1 + q2 * m2 + q3 * m3 + q4 * m4)| ≤
      2000 * N ^ 4 * E := by
  have key : ∀ {q R m : ℝ}, |R - B * m| ≤ E → |q| ≤ 400 * N ^ 4 → |q * (R - B * m)| ≤ 400 * N ^ 4 * E := by
    intro q R m h k
    rw [abs_mul]
    exact mul_le_mul k h (abs_nonneg _) (by positivity)
  have e0 := abs_le.mp (key h0 k0)
  have e1 := abs_le.mp (key h1 k1)
  have e2 := abs_le.mp (key h2 k2)
  have e3 := abs_le.mp (key h3 k3)
  have e4 := abs_le.mp (key h4 k4)
  rw [abs_le]
  constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

private theorem coefficient_sizes {D N : ℝ} (hN : 1 ≤ N) (hD0 : 0 ≤ D) (hD : D ≤ 2 * N) :
    |D| ≤ 400 * N ^ 4 ∧ |D ^ 2| ≤ 400 * N ^ 4 ∧ |4 * (D + 1)| ≤ 400 * N ^ 4 ∧ |D ^ 3| ≤ 400 * N ^ 4 ∧
    |6 * D ^ 2 + 12 * D + 8| ≤ 400 * N ^ 4 ∧ |12 * D + 24| ≤ 400 * N ^ 4 ∧ |D ^ 4| ≤ 400 * N ^ 4 ∧
    |8 * D ^ 3 + 24 * D ^ 2 + 32 * D + 16| ≤ 400 * N ^ 4 ∧ |24 * D ^ 2 + 96 * D + 112| ≤ 400 * N ^ 4 ∧
    |32 * D + 96| ≤ 400 * N ^ 4 ∧ (16 : ℝ) ≤ 400 * N ^ 4 ∧ |D + 1| ≤ 400 * N ^ 4 := by
  have hN0 : 0 ≤ N := by linarith
  have n1 : N ≤ N ^ 4 := le_self_pow₀ hN (by norm_num)
  have n2 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
  have n3 : N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
  have n0 : 1 ≤ N ^ 4 := one_le_pow₀ hN
  have d2 : D ^ 2 ≤ 4 * N ^ 2 := by
    calc
      D ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hD0 hD 2
      _ = _ := by ring
  have d3 : D ^ 3 ≤ 8 * N ^ 3 := by
    calc
      D ^ 3 ≤ (2 * N) ^ 3 := pow_le_pow_left₀ hD0 hD 3
      _ = _ := by ring
  have d4 : D ^ 4 ≤ 16 * N ^ 4 := by
    calc
      D ^ 4 ≤ (2 * N) ^ 4 := pow_le_pow_left₀ hD0 hD 4
      _ = _ := by ring
  have p2 : 0 ≤ D ^ 2 := by positivity
  have p3 : 0 ≤ D ^ 3 := by positivity
  have p4 : 0 ≤ D ^ 4 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (rw [abs_of_nonneg (by positivity)]; linarith) | linarith

/-! ### The five level means -/

/-- The five bounds for the rising factorials. -/
private theorem rising_bounds {n k r : ℕ} (hk : k ≤ n) (hr : 2 * r ≤ n) {t t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht0 : t₀ ≤ t) (ht1 : t < 1) {x1 x2 x3 x4 : ℝ} (h1 : (k.descFactorial 1 : ℝ) / n.descFactorial 1 = x1)
    (h2 : (k.descFactorial 2 : ℝ) / n.descFactorial 2 = x2) (h3 : (k.descFactorial 3 : ℝ) / n.descFactorial 3 = x3)
    (h4 : (k.descFactorial 4 : ℝ) / n.descFactorial 4 = x4) :
    let E : ℝ := 40000000000 / t₀ ^ 5 * (((n : ℝ) + 1) ^ 4 * lowWeight n t r)
    |levelRising n k t r 0 - blockMass n t r * riseMean 1 (fun _ => 1) ((n - 2 * r + 1 : ℕ) : ℝ) t| ≤ E ∧
    |levelRising n k t r 1 - blockMass n t r * riseMean 2 (coef1 x1) ((n - 2 * r + 2 : ℕ) : ℝ) t| ≤ E ∧
    |levelRising n k t r 2 - blockMass n t r * riseMean 3 (coef2 x1 x2) ((n - 2 * r + 3 : ℕ) : ℝ) t| ≤ E ∧
    |levelRising n k t r 3 - blockMass n t r * riseMean 4 (coef3 x1 x2 x3) ((n - 2 * r + 4 : ℕ) : ℝ) t| ≤ E ∧
    |levelRising n k t r 4 - blockMass n t r * riseMean 5 (coef4 x1 x2 x3 x4) ((n - 2 * r + 5 : ℕ) : ℝ) t| ≤ E := by
  obtain ⟨y1, z1⟩ := fallingQuotient_mem hk 1
  obtain ⟨y2, z2⟩ := fallingQuotient_mem hk 2
  obtain ⟨y3, z3⟩ := fallingQuotient_mem hk 3
  obtain ⟨y4, z4⟩ := fallingQuotient_mem hk 4
  have hzero : (k.descFactorial 0 : ℝ) / n.descFactorial 0 = 1 := by simp
  rw [h1] at y1 z1
  rw [h2] at y2 z2
  rw [h3] at y3 z3
  rw [h4] at y4 z4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine rising_bound hk hr ht₀ ht0 ht1 (i := 0) (by norm_num) (fun c => by norm_num) fun J => ?_
    simp [fallR]
  · refine rising_bound hk hr ht₀ ht0 ht1 (i := 1) (by norm_num) (fun c => ?_) fun J => ?_
    · rcases c with _ | _ | c <;> simp only [coef1] <;> rw [abs_le] <;> constructor <;> linarith
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, hzero, coef1, fallR, Finset.prod_range_succ,
        Finset.prod_range_zero, Nat.choose, Nat.factorial]
      push_cast
      ring
  · refine rising_bound hk hr ht₀ ht0 ht1 (i := 2) (by norm_num) (fun c => ?_) fun J => ?_
    · rcases c with _ | _ | _ | c <;> simp only [coef2] <;> rw [abs_le] <;> constructor <;> linarith
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, h2, hzero, coef2, fallR, Finset.prod_range_succ,
        Finset.prod_range_zero, Nat.choose, Nat.factorial]
      push_cast
      ring
  · refine rising_bound hk hr ht₀ ht0 ht1 (i := 3) (by norm_num) (fun c => ?_) fun J => ?_
    · rcases c with _ | _ | _ | _ | c <;> simp only [coef3] <;> rw [abs_le] <;> constructor <;> linarith
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, h2, h3, hzero, coef3, fallR, Finset.prod_range_succ,
        Finset.prod_range_zero, Nat.choose, Nat.factorial]
      push_cast
      ring
  · refine rising_bound hk hr ht₀ ht0 ht1 (i := 4) (by norm_num) (fun c => ?_) fun J => ?_
    · rcases c with _ | _ | _ | _ | _ | c <;> simp only [coef4] <;> rw [abs_le] <;> constructor <;> linarith
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, h2, h3, h4, hzero, coef4, fallR, Finset.prod_range_succ,
        Finset.prod_range_zero, Nat.choose, Nat.factorial]
      push_cast
      ring

private theorem riseMean_one (M t : ℝ) : riseMean 1 (fun _ => 1) M t = 1 := by
  simp [riseMean, fallR]

private theorem mean_one {n k L t : ℝ} (hn : n ≠ 0) (ht : t ≠ 0) :
    -(L + 1) * 1 + 2 * riseMean 2 (coef1 (k / n)) (L + 1) t = levelMeanOne n t (k - n / 2) L := by
  simp only [riseMean, coef1, fallR, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    levelMeanOne]
  norm_num
  field_simp
  ring

private theorem mean_two {n k L t : ℝ} (hn : n ≠ 0) (ht : t ≠ 0) (hn1 : n - 1 ≠ 0) :
    (L + 1) ^ 2 * 1 + -(4 * ((L + 1) + 1)) * riseMean 2 (coef1 (k / n)) (L + 1) t +
      4 * riseMean 3 (coef2 (k / n) (k * (k - 1) / (n * (n - 1)))) (L + 2) t = levelMeanTwo n t (k - n / 2) L := by
  simp only [riseMean, coef1, coef2, fallR, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    levelMeanTwo]
  norm_num
  field_simp
  ring

private theorem mean_three {n k L t : ℝ} (hn : n ≠ 0) (ht : t ≠ 0) (hn1 : n - 1 ≠ 0) (hn2 : n - 2 ≠ 0) :
    -(L + 1) ^ 3 * 1 + (6 * (L + 1) ^ 2 + 12 * (L + 1) + 8) * riseMean 2 (coef1 (k / n)) (L + 1) t +
      -(12 * (L + 1) + 24) * riseMean 3 (coef2 (k / n) (k * (k - 1) / (n * (n - 1)))) (L + 2) t +
      8 * riseMean 4 (coef3 (k / n) (k * (k - 1) / (n * (n - 1))) (k * (k - 1) * (k - 2) / (n * (n - 1) * (n - 2)))) (L + 3) t = levelMeanThree n t (k - n / 2) L := by
  simp only [riseMean, coef1, coef2, coef3, fallR, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    levelMeanThree]
  norm_num
  field_simp
  ring

private theorem mean_four {n k L t : ℝ} (hn : n ≠ 0) (ht : t ≠ 0) (hn1 : n - 1 ≠ 0) (hn2 : n - 2 ≠ 0) (hn3 : n - 3 ≠ 0) :
    (L + 1) ^ 4 * 1 + -(8 * (L + 1) ^ 3 + 24 * (L + 1) ^ 2 + 32 * (L + 1) + 16) * riseMean 2 (coef1 (k / n)) (L + 1) t +
      (24 * (L + 1) ^ 2 + 96 * (L + 1) + 112) * riseMean 3 (coef2 (k / n) (k * (k - 1) / (n * (n - 1)))) (L + 2) t +
      -(32 * (L + 1) + 96) * riseMean 4 (coef3 (k / n) (k * (k - 1) / (n * (n - 1))) (k * (k - 1) * (k - 2) / (n * (n - 1) * (n - 2)))) (L + 3) t +
      16 * riseMean 5 (coef4 (k / n) (k * (k - 1) / (n * (n - 1))) (k * (k - 1) * (k - 2) / (n * (n - 1) * (n - 2))) (k * (k - 1) * (k - 2) * (k - 3) / (n * (n - 1) * (n - 2) * (n - 3)))) (L + 4) t = levelMeanFour n t (k - n / 2) L := by
  simp only [riseMean, coef1, coef2, coef3, coef4, fallR, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero,
    levelMeanFour]
  norm_num
  field_simp
  ring

/-- **Moments of the level.** The error has the factor `lowWeight`, which is exponentially small. -/
theorem exists_levelPower_bound {t₀ : ℝ} (ht₀ : 0 < t₀) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n k r : ℕ) (t : ℝ), 4 ≤ n → k ≤ n → 2 * r ≤ n → t₀ ≤ t → t < 1 →
      |levelPower n k t r 0 - blockMass n t r| ≤ A * ((n : ℝ) + 1) ^ 8 * lowWeight n t r ∧
      |levelPower n k t r 1 - blockMass n t r * levelMeanOne n t (k - n / 2) (n + 1 - 2 * r)| ≤
        A * ((n : ℝ) + 1) ^ 8 * lowWeight n t r ∧
      |levelPower n k t r 2 - blockMass n t r * levelMeanTwo n t (k - n / 2) (n + 1 - 2 * r)| ≤
        A * ((n : ℝ) + 1) ^ 8 * lowWeight n t r ∧
      |levelPower n k t r 3 - blockMass n t r * levelMeanThree n t (k - n / 2) (n + 1 - 2 * r)| ≤
        A * ((n : ℝ) + 1) ^ 8 * lowWeight n t r ∧
      |levelPower n k t r 4 - blockMass n t r * levelMeanFour n t (k - n / 2) (n + 1 - 2 * r)| ≤
        A * ((n : ℝ) + 1) ^ 8 * lowWeight n t r := by
  refine ⟨80000000000000 / t₀ ^ 5, by positivity, fun n k r t hn hk hr ht0 ht1 => ?_⟩
  have ht : 0 < t := ht₀.trans_le ht0
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hrR : (2 * r : ℝ) ≤ n := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hlow := lowWeight_nonneg_level n r ht.le ht1.le
  obtain ⟨v1, v2, v3, v4⟩ := quotient_values n k
  obtain ⟨b0, b1, b2, b3, b4⟩ := rising_bounds hk hr ht₀ ht0 ht1 v1 v2 v3 v4
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  set E : ℝ := 40000000000 / t₀ ^ 5 * (((n : ℝ) + 1) ^ 4 * lowWeight n t r) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hfin : 2000 * ((n : ℝ) + 1) ^ 4 * E = 80000000000000 / t₀ ^ 5 * ((n : ℝ) + 1) ^ 8 * lowWeight n t r := by
    rw [hE]; ring
  have l2 : ((n - 2 * r + 2 : ℕ) : ℝ) = ((n : ℝ) + 1 - 2 * r) + 1 := by rw [level_cast hr]; push_cast; ring
  have l3 : ((n - 2 * r + 3 : ℕ) : ℝ) = ((n : ℝ) + 1 - 2 * r) + 2 := by rw [level_cast hr]; push_cast; ring
  have l4 : ((n - 2 * r + 4 : ℕ) : ℝ) = ((n : ℝ) + 1 - 2 * r) + 3 := by rw [level_cast hr]; push_cast; ring
  have l5 : ((n - 2 * r + 5 : ℕ) : ℝ) = ((n : ℝ) + 1 - 2 * r) + 4 := by rw [level_cast hr]; push_cast; ring
  rw [riseMean_one] at b0
  rw [l2] at b1
  rw [l3] at b2
  rw [l4] at b3
  rw [l5] at b4
  set L : ℝ := (n : ℝ) + 1 - 2 * r with hLdef
  have hD : (n : ℝ) - 2 * r + 2 = L + 1 := by rw [hLdef]; ring
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, -⟩ := coefficient_sizes (D := L + 1) hN (by linarith) (by linarith)
  have zeroR : |(0 : ℝ) - blockMass n t r * 0| ≤ E := by simpa using hE0
  have zeroq : |(0 : ℝ)| ≤ 400 * ((n : ℝ) + 1) ^ 4 := by rw [abs_zero]; positivity
  have neg : ∀ {q : ℝ}, |q| ≤ 400 * ((n : ℝ) + 1) ^ 4 → |(-q)| ≤ 400 * ((n : ℝ) + 1) ^ 4 := fun h => by rwa [abs_neg]
  have num : ∀ {q : ℝ}, 0 ≤ q → q ≤ 16 → |q| ≤ 400 * ((n : ℝ) + 1) ^ 4 := fun h h' => by
    rw [abs_of_nonneg h]; linarith
  have g0 : (n : ℝ) ≠ 0 := by linarith
  have g1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have g2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have g3 : (n : ℝ) - 3 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := abs_combination_le (B := blockMass n t r) hN hE0 b0 zeroR zeroR zeroR zeroR (num (q := 1) (by norm_num) (by norm_num))
      zeroq zeroq zeroq zeroq
    rw [← hfin, ← levelRising_zero]
    refine le_trans (le_of_eq ?_) h
    congr 1; ring
  · have h := abs_combination_le (B := blockMass n t r) hN hE0 b0 b1 zeroR zeroR zeroR (neg s1)
      (num (q := 2) (by norm_num) (by norm_num)) zeroq zeroq zeroq
    rw [← hfin, ← mean_one (k := (k : ℝ)) g0 ht.ne', levelPower_one_rising, hD]
    refine le_trans (le_of_eq ?_) h
    congr 1; ring
  · have h := abs_combination_le (B := blockMass n t r) hN hE0 b0 b1 b2 zeroR zeroR s2 (neg s3)
      (num (q := 4) (by norm_num) (by norm_num)) zeroq zeroq
    rw [← hfin, ← mean_two (k := (k : ℝ)) g0 ht.ne' g1, levelPower_two_rising, hD]
    refine le_trans (le_of_eq ?_) h
    congr 1; ring
  · have h := abs_combination_le (B := blockMass n t r) hN hE0 b0 b1 b2 b3 zeroR (neg s4) s5 (neg s6)
      (num (q := 8) (by norm_num) (by norm_num)) zeroq
    rw [← hfin, ← mean_three (k := (k : ℝ)) g0 ht.ne' g1 g2, levelPower_three_rising, hD]
    refine le_trans (le_of_eq ?_) h
    congr 1; ring
  · have h := abs_combination_le (B := blockMass n t r) hN hE0 b0 b1 b2 b3 b4 s7 (neg s8) s9 (neg s10)
      (num (q := 16) (by norm_num) (by norm_num))
    rw [← hfin, ← mean_four (k := (k : ℝ)) g0 ht.ne' g1 g2 g3, levelPower_four_rising, hD]
    refine le_trans (le_of_eq ?_) h
    congr 1; ring

/-! ### The transition entries -/

private noncomputable def coefT (s u : ℝ) : ℕ → ℝ
  | 0 => -6 * s + 12 * u
  | 1 => 2 * s - 6 * u
  | 2 => u
  | _ => 0

private noncomputable def coefS (s : ℝ) : ℕ → ℝ
  | 0 => -2 * s
  | 1 => s
  | _ => 0

private theorem mean_transition_zero {s L t : ℝ} (ht : t ≠ 0) : riseMean 2 (coefS s) (L + 1) t = s * (L - 1 / t) := by
  simp only [riseMean, coefS, fallR, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num
  field_simp
  ring

private theorem mean_transition_one {n k L t : ℝ} (hn : n ≠ 0) (hn1 : n - 1 ≠ 0) (ht : t ≠ 0) :
    -(L + 2) * riseMean 2 (coefS ((n - k) / n)) (L + 1) t +
      2 * riseMean 3 (coefT ((n - k) / n) (k * (n - k) / (n * (n - 1)))) (L + 2) t =
    (n - k) * (2 * k + 1 - n) * (L ^ 2 * t ^ 2 - 3 * L * t + 3 - t ^ 2) / (n * (n - 1) * t ^ 2) := by
  simp only [riseMean, coefS, coefT, fallR, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero]
  norm_num
  field_simp
  ring

/-- **Moments of the transition entries.** -/
theorem exists_transitionPower_bound {t₀ : ℝ} (ht₀ : 0 < t₀) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n k r : ℕ) (t : ℝ), 4 ≤ n → k ≤ n → 2 * r ≤ n → t₀ ≤ t → t < 1 →
      |transitionPower n k t r 0 - blockMass n t r * (((n : ℝ) - k) / n * (((n : ℝ) + 1 - 2 * r) - 1 / t))| ≤
        A * ((n : ℝ) + 1) ^ 8 * lowWeight n t r ∧
      |transitionPower n k t r 1 - blockMass n t r * (((n : ℝ) - k) * (2 * k + 1 - n) *
          (((n : ℝ) + 1 - 2 * r) ^ 2 * t ^ 2 - 3 * ((n : ℝ) + 1 - 2 * r) * t + 3 - t ^ 2) / (n * (n - 1) * t ^ 2))| ≤
        A * ((n : ℝ) + 1) ^ 8 * lowWeight n t r := by
  refine ⟨80000000000000 / t₀ ^ 5, by positivity, fun n k r t hn hk hr ht0 ht1 => ?_⟩
  have ht : 0 < t := ht₀.trans_le ht0
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hrR : (2 * r : ℝ) ≤ n := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hlow := lowWeight_nonneg_level n r ht.le ht1.le
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have g0 : (0 : ℝ) < n := by linarith
  have g1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs0 : 0 ≤ ((n : ℝ) - k) / n := div_nonneg (by linarith) g0.le
  have hs1 : ((n : ℝ) - k) / n ≤ 1 := by rw [div_le_one g0]; linarith
  have hu0 : 0 ≤ (k : ℝ) * (n - k) / (n * (n - 1)) := div_nonneg (mul_nonneg hk0 (by linarith)) (by positivity)
  have hu1 : (k : ℝ) * (n - k) / (n * (n - 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) - 2 * k)]
  set E : ℝ := 40000000000 / t₀ ^ 5 * (((n : ℝ) + 1) ^ 4 * lowWeight n t r) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hfin : 2000 * ((n : ℝ) + 1) ^ 4 * E = 80000000000000 / t₀ ^ 5 * ((n : ℝ) + 1) ^ 8 * lowWeight n t r := by
    rw [hE]; ring
  have l2 : ((n - 2 * r + 2 : ℕ) : ℝ) = ((n : ℝ) + 1 - 2 * r) + 1 := by rw [level_cast hr]; push_cast; ring
  have l3 : ((n - 2 * r + 3 : ℕ) : ℝ) = ((n : ℝ) + 1 - 2 * r) + 2 := by rw [level_cast hr]; push_cast; ring
  have b0 : |transitionPower n k t r 0 - blockMass n t r *
      riseMean 2 (coefS (((n : ℝ) - k) / n)) (((n : ℝ) + 1 - 2 * r) + 1) t| ≤ E := by
    have h := abs_blockSum_sub_le (d := 2) (K := 10000) (a := coefS (((n : ℝ) - k) / n)) (by norm_num) (by norm_num) hr ht₀ ht0 ht1
      (fun c => by rcases c with _ | _ | c <;> simp only [coefS] <;> rw [abs_le] <;> constructor <;> linarith)
      (φ := fun J => ((J : ℝ) - 2) * (((n : ℝ) - k) / n)) (fun J => by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, coefS, fallR, Finset.prod_range_succ, Finset.prod_range_zero]
        push_cast
        ring)
    rw [l2] at h
    have hsum : transitionPower n k t r 0 = blockSum n r 2 t (fun J => ((J : ℝ) - 2) * (((n : ℝ) - k) / n)) := by
      have h1 := sum_hiddenWeight_transition_one hk hr (by omega : 0 < n) t
      unfold transitionPower blockSum
      simp only [pow_zero, mul_one]
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hsum]
    refine h.trans (le_of_eq ?_)
    rw [hE]; ring
  have b1 : |(∑ b ∈ Finset.range (n - 2 * r + 1), ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
      hiddenWeight n k t r b g h * (((b : ℝ) + 1) * ((b : ℝ) + 2) * (h / (g + 1)))) - blockMass n t r *
      riseMean 3 (coefT (((n : ℝ) - k) / n) ((k : ℝ) * (n - k) / (n * (n - 1)))) (((n : ℝ) + 1 - 2 * r) + 2) t| ≤ E := by
    have h := abs_blockSum_sub_le (d := 3) (K := 10000) (a := coefT (((n : ℝ) - k) / n) ((k : ℝ) * (n - k) / (n * (n - 1))))
      (by norm_num) (by norm_num) hr ht₀ ht0 ht1
      (fun c => by rcases c with _ | _ | _ | c <;> simp only [coefT] <;> rw [abs_le] <;> constructor <;> linarith)
      (φ := fun J => ((J : ℝ) - 3) * ((J : ℝ) - 4) * ((k : ℝ) * (n - k) / (n * (n - 1))) +
        2 * (((J : ℝ) - 3) * (((n : ℝ) - k) / n))) (fun J => by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, coefT, fallR, Finset.prod_range_succ, Finset.prod_range_zero]
        push_cast
        ring)
    rw [l3] at h
    rw [sum_hiddenWeight_transition_two hk hr (by omega : 1 < n) t]
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · congr 2
      unfold blockSum
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    · rw [hE]; ring
  set L : ℝ := (n : ℝ) + 1 - 2 * r with hLdef
  obtain ⟨s1, -, -, -, -, -, -, -, -, -, s11, s12⟩ := coefficient_sizes (D := L + 1) hN (by linarith) (by linarith)
  have zeroR : |(0 : ℝ) - blockMass n t r * 0| ≤ E := by simpa using hE0
  have zeroq : |(0 : ℝ)| ≤ 400 * ((n : ℝ) + 1) ^ 4 := by rw [abs_zero]; positivity
  have num : ∀ {q : ℝ}, 0 ≤ q → q ≤ 16 → |q| ≤ 400 * ((n : ℝ) + 1) ^ 4 := fun h h' => by
    rw [abs_of_nonneg h]; linarith
  constructor
  · have h := abs_combination_le (B := blockMass n t r) hN hE0 b0 zeroR zeroR zeroR zeroR
      (num (q := 1) (by norm_num) (by norm_num)) zeroq zeroq zeroq zeroq
    rw [mean_transition_zero ht.ne'] at h
    rw [← hfin]
    refine le_trans (le_of_eq ?_) h
    congr 1; ring
  · have h := abs_combination_le (B := blockMass n t r) hN hE0 b0 b1 zeroR zeroR zeroR
      (q0 := -(L + 2)) (by rw [abs_neg, show L + 2 = L + 1 + 1 by ring]; exact s12)
      (num (q := 2) (by norm_num) (by norm_num)) zeroq zeroq zeroq
    rw [← hfin, ← mean_transition_one g0.ne' g1.ne' ht.ne', transitionPower_one_rising,
      show (n : ℝ) - 2 * r + 3 = L + 2 by rw [hLdef]; ring]
    refine le_trans (le_of_eq ?_) h
    congr 1; ring

end DepolarizingCriterion
