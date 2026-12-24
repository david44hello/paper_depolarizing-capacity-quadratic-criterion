-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.EdgeEstimate
public import DepolarizingCriterion.Capacity.HiddenSums
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The remainder of the completed square is negligible (Section 7)

The sum of `edgeSquare` over all blocks and levels is of order `δ⁴` for every visibility and `δ⁶` at
`1 / √2`, up to an exponentially small number, where `δ = n^(-2/5)`.
-/

@[expose] public section

open Filter Asymptotics Topology
open scoped BigOperators

namespace DepolarizingCriterion

/-- The sum of all weights is at most `1 / t`. (It is 1, but this is not needed.) -/
theorem hiddenMean_one_le {n k : ℕ} (hk : k ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    hiddenMean n k t (fun _ _ _ _ => 1) ≤ 1 / t := by
  have hp : 0 < (1 + t) / 2 := by linarith
  have hq : 0 < (1 - t) / 2 := by linarith
  have hblock : ∀ r ∈ Finset.range (n / 2 + 1), ∑ b ∈ Finset.range (n - 2 * r + 1),
      ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), hiddenWeight n k t r b g h * 1 ≤
      ((1 - t) / 2) ^ r * ((1 + t) / 2) ^ (n + 1 - r) * ((n + 1).choose r : ℝ) * (1 / t) := by
    intro r hr
    have hr' : 2 * r ≤ n := by have := Finset.mem_range.mp hr; omega
    have h := sum_hiddenWeight_ascFactorial hk hr' t 0
    simp only [Nat.ascFactorial_zero, Nat.cast_one] at h
    rw [h]
    simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.factorial_zero, Nat.cast_one,
      Nat.descFactorial_zero, div_one, mul_one, add_zero]
    set l := n - 2 * r with hl
    have hsum : (∑ j ∈ Finset.range (l + 1), ((1 - t) / 2) ^ (l - j) * t ^ j * ((l + 1).choose (j + 1) : ℝ)) * t ≤
        ((1 + t) / 2) ^ (l + 1) := by
      have hbin := add_pow t ((1 - t) / 2) (l + 1)
      rw [show t + (1 - t) / 2 = (1 + t) / 2 by ring, Finset.sum_range_succ'] at hbin
      rw [hbin, Finset.sum_mul]
      refine le_add_of_le_of_nonneg (le_of_eq ?_) (by positivity)
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show l + 1 - (j + 1) = l - j by omega, pow_succ]
      ring
    have hmult : blockMult n r ≤ ((n + 1).choose r : ℝ) := by
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hC : (0 : ℝ) ≤ ((n + 1).choose r : ℝ) := Nat.cast_nonneg _
      unfold blockMult
      have h1 : ((n : ℝ) + 1 - 2 * r) / (n + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc
        _ ≤ 1 * ((n + 1).choose r : ℝ) := mul_le_mul_of_nonneg_right h1 hC
        _ = _ := one_mul _
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range (l + 1), ((1 - t) / 2) ^ (l - j) * t ^ j * ((l + 1).choose (j + 1) : ℝ) :=
      Finset.sum_nonneg fun j _ => by positivity
    have hpow : ((1 + t) / 2) ^ (n + 1 - r) = ((1 + t) / 2) ^ r * ((1 + t) / 2) ^ (l + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_one_div, le_div_iff₀ ht0]
    calc
      _ = blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
            ((∑ j ∈ Finset.range (l + 1), ((1 - t) / 2) ^ (l - j) * t ^ j * ((l + 1).choose (j + 1) : ℝ)) * t) := by
          ring
      _ ≤ ((n + 1).choose r : ℝ) * ((1 + t) / 2 * ((1 - t) / 2)) ^ r * ((1 + t) / 2) ^ (l + 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hmult (by positivity)) hsum
            (mul_nonneg hsum0 ht0.le) (by positivity)
      _ = _ := by rw [hpow, mul_pow]; ring
  unfold hiddenMean
  refine (Finset.sum_le_sum hblock).trans ?_
  rw [← Finset.sum_mul]
  have hall : ∑ r ∈ Finset.range (n / 2 + 1), ((1 - t) / 2) ^ r * ((1 + t) / 2) ^ (n + 1 - r) *
      ((n + 1).choose r : ℝ) ≤ 1 := by
    have hbin := add_pow ((1 - t) / 2) ((1 + t) / 2) (n + 1)
    rw [show (1 - t) / 2 + (1 + t) / 2 = 1 by ring, one_pow] at hbin
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : n / 2 + 1 ≤ n + 1 + 1))
      fun r _ _ => by positivity) hbin.symm.le
  calc
    _ ≤ 1 * (1 / t) := mul_le_mul_of_nonneg_right hall (by positivity)
    _ = _ := one_mul _

/-! ### Rough bounds, used outside the window -/

theorem abs_edgeSlope_le {n k r b : ℕ} (hn : 0 < n) (hk : k ≤ n) (hr : 2 * r ≤ n) (hb : b ≤ n - 2 * r)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : |edgeSlope n k t r b| ≤ 4 / (1 - t) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hrR : (2 * r : ℝ) ≤ n := by exact_mod_cast hr
  have hbR : (b : ℝ) ≤ n - 2 * r := by
    have h : (b : ℝ) ≤ ((n - 2 * r : ℕ) : ℝ) := by exact_mod_cast hb
    rw [Nat.cast_sub hr] at h; push_cast at h; exact h
  have h1t : 0 < 1 - t := by linarith
  have h2 : 1 - t ≤ 1 - t ^ 2 := by nlinarith
  have h3 : 0 < 1 - t ^ 2 := lt_of_lt_of_le h1t h2
  unfold edgeSlope trialSlope
  have hA : |2 * ((n : ℝ) - k) / (n * (n - 2 * r + 1))| ≤ 2 / (1 - t) := by
    rw [abs_of_nonneg (div_nonneg (by linarith) (by nlinarith)), div_le_div_iff₀ (by nlinarith) h1t]
    nlinarith
  have hB : |(2 * (b : ℝ) + 1 - (n - 2 * r)) / ((1 - t ^ 2) * (n : ℝ) ^ 2)| ≤ 2 / (1 - t) := by
    rw [abs_div, abs_of_pos (mul_pos h3 (by positivity)), div_le_div_iff₀ (mul_pos h3 (by positivity)) h1t]
    have h4 : |2 * (b : ℝ) + 1 - (n - 2 * r)| ≤ 2 * n := by rw [abs_le]; constructor <;> linarith
    calc
      _ ≤ 2 * (n : ℝ) * (1 - t) := mul_le_mul_of_nonneg_right h4 h1t.le
      _ ≤ 2 * (n : ℝ) ^ 2 * (1 - t ^ 2) := by
          have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul (by linarith) h2 h1t.le (by positivity)
      _ = _ := by ring
  calc
    _ ≤ 2 / (1 - t) + 2 / (1 - t) := (abs_add_le _ _).trans (add_le_add hA hB)
    _ = _ := by ring

theorem abs_correction_le {n r b g h : ℕ} (hn : 0 < n) (hr : 2 * r ≤ n) (hb : b ≤ n) (hg : g ≤ n) (hh : h ≤ n)
    {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) (c cl cb cg ch : ℝ) :
    |correction T c cl cb cg ch n r b g h| ≤ (|c| + |cl| + |cb| + |cg| + |ch|) / (n : ℝ) ^ 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hunit : ∀ x y : ℝ, 0 ≤ x → x ≤ n → 0 ≤ y → y ≤ 1 → |x / n - y| ≤ 1 := by
    intro x y hx0 hx1 hy0 hy1
    have h1 : 0 ≤ x / n := by positivity
    have h2 : x / n ≤ 1 := by rw [div_le_one hnR]; exact hx1
    rw [abs_le]; constructor <;> linarith
  have hrR : (2 * r : ℝ) ≤ n := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hT2 : 0 ≤ T ^ 2 / (1 + T) := by positivity
  have hT3 : T ^ 2 / (1 + T) ≤ 1 := by rw [div_le_one (by linarith)]; nlinarith
  have h1 := hunit ((n : ℝ) - 2 * r) T (by linarith) (by linarith) hT0.le hT1.le
  have h2 := hunit (b : ℝ) (T / 2) (Nat.cast_nonneg b) (by exact_mod_cast hb) (by linarith) (by linarith)
  have h3 := hunit (g : ℝ) (T ^ 2 / (1 + T)) (Nat.cast_nonneg g) (by exact_mod_cast hg) hT2 hT3
  have h4 := hunit (h : ℝ) (T ^ 2 / (1 + T)) (Nat.cast_nonneg h) (by exact_mod_cast hh) hT2 hT3
  unfold correction
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 3)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hmul : ∀ x y : ℝ, |y| ≤ 1 → |x * y| ≤ |x| := by
    intro x y hy
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) hy
  calc
    _ ≤ |c| + |cl * (((n : ℝ) - 2 * r) / n - T)| + |cb * ((b : ℝ) / n - T / 2)| +
          |cg * ((g : ℝ) / n - T ^ 2 / (1 + T))| + |ch * ((h : ℝ) / n - T ^ 2 / (1 + T))| := by
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        exact abs_add_le _ _
    _ ≤ _ := by
        exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl (hmul _ _ h1)) (hmul _ _ h2)) (hmul _ _ h3))
          (hmul _ _ h4)

private theorem abs_step_le {n : ℕ} (hn : 0 < n) {t Q : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hQ : 0 ≤ Q)
    {X Y Z q' u v G Z' : ℝ} (hX : |X| ≤ n) (hY : |Y| ≤ n) (hZ : |Z| ≤ (n : ℝ) + 1) (hq0 : 0 ≤ q') (hq1 : q' ≤ 1)
    (hu : |u| ≤ Q / (n : ℝ) ^ 3) (hv : |v| ≤ Q / (n : ℝ) ^ 3) (hG : |G| ≤ n) (hZ' : |Z'| ≤ (n : ℝ) + 1) :
    |X * Y * Z * t * u - G ^ 2 * Z' * q' * v| ≤ 4 * Q := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcube : (n : ℝ) * n * (n + 1) * (Q / (n : ℝ) ^ 3) ≤ 2 * Q := by
    rw [show (n : ℝ) * n * (n + 1) * (Q / (n : ℝ) ^ 3) = ((n + 1) / n) * Q by field_simp]
    have h1 : ((n : ℝ) + 1) / n ≤ 2 := by rw [div_le_iff₀ hn0]; linarith
    exact mul_le_mul_of_nonneg_right h1 hQ
  have hQn : 0 ≤ Q / (n : ℝ) ^ 3 := by positivity
  have h1 : |X * Y * Z * t * u| ≤ 2 * Q := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ht0]
    have e1 : |X| * |Y| ≤ (n : ℝ) * n := mul_le_mul hX hY (abs_nonneg _) hn0.le
    have e2 : |X| * |Y| * |Z| ≤ (n : ℝ) * n * (n + 1) := mul_le_mul e1 hZ (abs_nonneg _) (by positivity)
    have e3 : |X| * |Y| * |Z| * t ≤ (n : ℝ) * n * (n + 1) * 1 := mul_le_mul e2 ht1.le ht0.le (by positivity)
    have e4 := mul_le_mul e3 hu (abs_nonneg _) (by positivity)
    rw [mul_one] at e4
    exact e4.trans hcube
  have h2 : |G ^ 2 * Z' * q' * v| ≤ 2 * Q := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hq0]
    have e1 : |G| ^ 2 ≤ (n : ℝ) * n := by rw [sq]; exact mul_le_mul hG hG (abs_nonneg _) hn0.le
    have e2 : |G| ^ 2 * |Z'| ≤ (n : ℝ) * n * (n + 1) := mul_le_mul e1 hZ' (abs_nonneg _) (by positivity)
    have e3 : |G| ^ 2 * |Z'| * q' ≤ (n : ℝ) * n * (n + 1) * 1 := mul_le_mul e2 hq1 hq0 (by positivity)
    have e4 := mul_le_mul e3 hv (abs_nonneg _) (by positivity)
    rw [mul_one] at e4
    exact e4.trans hcube
  calc
    _ ≤ |X * Y * Z * t * u| + |G ^ 2 * Z' * q' * v| := abs_sub _ _
    _ ≤ 4 * Q := by linarith

/-- On the support of the weights the defect is at most a constant times `(n + 1)²`. -/
theorem abs_edgeDefect_le {n k r b g h : ℕ} (hn : 0 < n) (hk : k < n) (hr : 2 * r ≤ n) (hb : b ≤ n - 2 * r)
    (hg : g ≤ b) (hh : h ≤ n - 2 * r - b) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1)
    (c cl cb cg ch c' cl' cb' cg' ch' : ℝ) :
    |edgeDefect n k t (correction T c cl cb cg ch n) (correction T c' cl' cb' cg' ch' n) r b g h| ≤
      (2 + 16 / (1 - t) + 4 * (|c| + |cl| + |cb| + |cg| + |ch|) +
        4 * (|c'| + |cl'| + |cb'| + |cg'| + |ch'|)) * ((n : ℝ) + 1) ^ 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hrR : (2 * r : ℝ) ≤ n := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkR : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hgR : (g : ℝ) ≤ b := by exact_mod_cast hg
  have hhR : (h : ℝ) ≤ (n : ℝ) - 2 * r - b := by
    have h1 : (h : ℝ) ≤ ((n - 2 * r - b : ℕ) : ℝ) := by exact_mod_cast hh
    rw [Nat.cast_sub hb, Nat.cast_sub hr] at h1; push_cast at h1; exact h1
  have h1t : 0 < 1 - t := by linarith
  set K := |c| + |cl| + |cb| + |cg| + |ch| with hK
  set K' := |c'| + |cl'| + |cb'| + |cg'| + |ch'| with hK'
  have hK0 : 0 ≤ K := by positivity
  have hK0' : 0 ≤ K' := by positivity
  have hsq : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hone : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  -- the four parts
  have hA : |2 * Real.sqrt (((k : ℝ) + 1) / (n - k)) * ((h : ℝ) / (g + 1))| ≤ 2 * ((n : ℝ) + 1) ^ 2 := by
    have h1 : Real.sqrt (((k : ℝ) + 1) / (n - k)) ≤ (n : ℝ) + 1 := by
      have h2 : ((k : ℝ) + 1) / (n - k) ≤ (n : ℝ) + 1 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      calc
        _ ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (h2.trans hsq)
        _ = _ := Real.sqrt_sq (by linarith)
    have h3 : (h : ℝ) / (g + 1) ≤ (n : ℝ) + 1 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [abs_of_nonneg (by positivity)]
    calc
      _ = 2 * (Real.sqrt (((k : ℝ) + 1) / (n - k)) * ((h : ℝ) / (g + 1))) := by ring
      _ ≤ 2 * (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 (by positivity) (by linarith)) (by norm_num)
      _ = _ := by ring
  have hB : |2 * edgeSlope n k t r b * (((n : ℝ) - 2 * r - b) +
      ((b : ℝ) + 1) * ((n : ℝ) - 2 * r - b - h) / ((b : ℝ) + 1 - g))| ≤ 16 / (1 - t) * ((n : ℝ) + 1) ^ 2 := by
    have h1 := abs_edgeSlope_le hn hk.le hr hb ht0 ht1
    have h2 : 0 ≤ ((b : ℝ) + 1) * ((n : ℝ) - 2 * r - b - h) / ((b : ℝ) + 1 - g) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h3 : ((b : ℝ) + 1) * ((n : ℝ) - 2 * r - b - h) / ((b : ℝ) + 1 - g) ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      calc
        _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        _ = ((n : ℝ) + 1) ^ 2 * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : |((n : ℝ) - 2 * r - b) + ((b : ℝ) + 1) * ((n : ℝ) - 2 * r - b - h) / ((b : ℝ) + 1 - g)| ≤
        2 * ((n : ℝ) + 1) ^ 2 := by
      rw [abs_of_nonneg (add_nonneg (by linarith) h2)]
      linarith
    rw [abs_mul, abs_mul, abs_two]
    calc
      _ ≤ 2 * (4 / (1 - t)) * (2 * ((n : ℝ) + 1) ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h4 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hbn : b ≤ n := by omega
  have hgn : g ≤ n := by omega
  have hhn : h ≤ n := by omega
  have habs : ∀ x : ℝ, -(n : ℝ) ≤ x → x ≤ n → |x| ≤ n := fun x h1 h2 => abs_le.mpr ⟨h1, h2⟩
  have hq0 : 0 ≤ (1 - t) / 2 := by linarith
  have hq1 : (1 - t) / 2 ≤ 1 := by linarith
  have a1 : |(b : ℝ) - g| ≤ n := habs _ (by linarith) (by linarith)
  have a2 : |(k : ℝ) - g| ≤ n := habs _ (by linarith) (by linarith)
  have a3 : |(g : ℝ) + h + 1| ≤ (n : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have a4 : |(g : ℝ)| ≤ n := habs _ (by linarith) (by linarith)
  have a5 : |(n : ℝ) - (g + h) + 1| ≤ (n : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have a6 : |(n : ℝ) - 2 * r - b - h| ≤ n := habs _ (by linarith) (by linarith)
  have a7 : |(n : ℝ) - k - h| ≤ n := habs _ (by linarith) (by linarith)
  have a8 : |(h : ℝ)| ≤ n := habs _ (by linarith) (by linarith)
  have hC := (abs_step_le hn ht0 ht1 hK0 a1 a2 a3 hq0 hq1
    (abs_correction_le hn hr hbn hgn hhn hT0 hT1 c cl cb cg ch)
    (abs_correction_le hn hr hbn (g := g - 1) (by omega) hhn hT0 hT1 c cl cb cg ch) a4 a5).trans
    (le_mul_of_one_le_right (by positivity) hone)
  have hD := (abs_step_le hn ht0 ht1 hK0' a6 a7 a3 hq0 hq1
    (abs_correction_le hn hr hbn hgn hhn hT0 hT1 c' cl' cb' cg' ch')
    (abs_correction_le hn hr hbn hgn (h := h - 1) (by omega) hT0 hT1 c' cl' cb' cg' ch') a8 a5).trans
    (le_mul_of_one_le_right (by positivity) hone)
  unfold edgeDefect
  calc
    _ ≤ 2 * ((n : ℝ) + 1) ^ 2 + 16 / (1 - t) * ((n : ℝ) + 1) ^ 2 + 4 * K * ((n : ℝ) + 1) ^ 2 +
          4 * K' * ((n : ℝ) + 1) ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ hD)
        refine (abs_add_le _ _).trans (add_le_add ?_ hC)
        exact (abs_sub _ _).trans (add_le_add hA hB)
    _ = _ := by ring

theorem edgeTrial_sq_le {n k r b : ℕ} (hn : 0 < n) (hk : k ≤ n) (hr : 2 * r ≤ n) (hb : b ≤ n - 2 * r)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    edgeTrial n k t r b ^ 2 ≤ 64 / (1 - t) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
  have h1 := abs_edgeSlope_le hn hk hr hb ht0 ht1
  have h1t : 0 < 1 - t := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hrR : (2 * r : ℝ) ≤ n := by exact_mod_cast hr
  have hbR : (b : ℝ) ≤ n - 2 * r := by
    have h : (b : ℝ) ≤ ((n - 2 * r : ℕ) : ℝ) := by exact_mod_cast hb
    rw [Nat.cast_sub hr] at h; push_cast at h; exact h
  have h2 : edgeSlope n k t r b ^ 2 ≤ (4 / (1 - t)) ^ 2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  have h3 : ((n : ℝ) - 2 * r - b) * (b + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h4 : 0 ≤ ((n : ℝ) - 2 * r - b) * (b + 1) := mul_nonneg (by linarith) (by linarith)
  unfold edgeTrial
  rw [mul_pow, mul_pow, Real.sq_sqrt h4]
  calc
    _ ≤ 2 ^ 2 * ((n : ℝ) + 1) ^ 2 * (4 / (1 - t)) ^ 2 := by gcongr
    _ = _ := by rw [div_pow]; ring

end DepolarizingCriterion
