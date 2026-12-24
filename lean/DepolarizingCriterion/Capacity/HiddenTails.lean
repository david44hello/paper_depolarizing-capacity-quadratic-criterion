-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.DickeWeights
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# The hidden weights are concentrated (Section 7)

Outside the window `l ≈ n t`, `b ≈ n t / 2`, `g ≈ h ≈ n t² / (1 + t)` every single weight is exponentially
small. The proof bounds the weight by a product of four binomial probabilities.
-/

@[expose] public section

open scoped BigOperators

namespace DepolarizingCriterion

/-- The central window: the four numbers `l = n - 2 r`, `b`, `g`, `h`, divided by `n`, are within `δ` of
`t`, `t / 2`, `t² / (1 + t)`, `t² / (1 + t)`. -/
def InWindow (n : ℕ) (t δ : ℝ) (r b g h : ℕ) : Prop :=
  |((n : ℝ) - 2 * r) / n - t| ≤ δ ∧ |(b : ℝ) / n - t / 2| ≤ δ ∧
    |(g : ℝ) / n - t ^ 2 / (1 + t)| ≤ δ ∧ |(h : ℝ) / n - t ^ 2 / (1 + t)| ≤ δ

/-- A binomial probability far from its mean is exponentially small. -/
theorem binomial_term_le_exp {N i n : ℕ} (hi : i ≤ N) (hN : N ≤ n) {x η : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hdev : η * n ≤ |(i : ℝ) - N * x|) :
    (N.choose i : ℝ) * x ^ i * (1 - x) ^ (N - i) ≤ Real.exp (-(n * η ^ 2 / 4)) := by
  -- the exponential moment bound for every parameter `s` in `[-1, 1]`
  have key : ∀ s : ℝ, |s| ≤ 1 → (N.choose i : ℝ) * x ^ i * (1 - x) ^ (N - i) ≤
      Real.exp (N * x * (s + s ^ 2) - i * s) := by
    intro s hs
    have h1x : 0 ≤ 1 - x := by linarith
    have hterm : (x * Real.exp s) ^ i * (1 - x) ^ (N - i) * (N.choose i : ℝ) ≤
        (x * Real.exp s + (1 - x)) ^ N := by
      rw [add_pow]
      exact Finset.single_le_sum (f := fun m => (x * Real.exp s) ^ m * (1 - x) ^ (N - m) * (N.choose m : ℝ))
        (fun m _ => by have := Real.exp_pos s; positivity) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))
    have hexp : Real.exp s ≤ 1 + s + s ^ 2 := by
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)).2
      linarith
    have hbase : x * Real.exp s + (1 - x) ≤ Real.exp (x * (s + s ^ 2)) := by
      have h := Real.add_one_le_exp (x * (s + s ^ 2))
      nlinarith
    have hpow : (x * Real.exp s + (1 - x)) ^ N ≤ Real.exp (N * (x * (s + s ^ 2))) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by have := Real.exp_pos s; positivity) hbase N
    have hsplit : (x * Real.exp s) ^ i = x ^ i * Real.exp (i * s) := by
      rw [mul_pow, Real.exp_nat_mul]
    rw [hsplit] at hterm
    have hfin : ((N.choose i : ℝ) * x ^ i * (1 - x) ^ (N - i)) * Real.exp (i * s) ≤
        Real.exp (N * (x * (s + s ^ 2))) := by
      refine le_trans (le_of_eq ?_) (hterm.trans hpow)
      ring
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_assoc (N : ℝ)]
    exact hfin
  have hN' : (N : ℝ) ≤ n := by exact_mod_cast hN
  have hNx : (N : ℝ) * x ≤ n := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hs1 : |η / 2| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hs2 : |-(η / 2)| ≤ 1 := by rw [abs_neg]; exact hs1
  rcases le_abs.mp hdev with h | h
  · refine (key (η / 2) hs1).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right hNx (sq_nonneg η), mul_le_mul_of_nonneg_left h hη0]
  · refine (key (-(η / 2)) hs2).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right hNx (sq_nonneg η), mul_le_mul_of_nonneg_left h hη0]

private theorem choose_add_le (n k : ℕ) : ∀ d : ℕ, n.choose (k + d) ≤ (n + 1) ^ d * n.choose k
  | 0 => by simp
  | d + 1 => by
    have ih := choose_add_le n k d
    have h := Nat.choose_succ_right_eq n (k + d)
    have h1 : n.choose (k + d + 1) ≤ n.choose (k + d) * (n - (k + d)) := by
      rw [← h]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    calc
      _ ≤ n.choose (k + d) * (n - (k + d)) := h1
      _ ≤ (n + 1) ^ d * n.choose k * (n + 1) := Nat.mul_le_mul ih (by omega)
      _ = _ := by ring

/-- The middle binomial coefficients are at least `2^n` divided by a power of `n + 1`. -/
theorem two_pow_le_choose_near_middle (D : ℕ) {n k : ℕ} (hk : k ≤ n) (hD : |(k : ℝ) - n / 2| ≤ D) :
    (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ (D + 2) * (n.choose k : ℝ) := by
  have h1 : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
    rw [← Nat.sum_range_choose]
    calc
      _ ≤ ∑ _m ∈ Finset.range (n + 1), n.choose (n / 2) :=
        Finset.sum_le_sum fun m _ => Nat.choose_le_middle m n
      _ = _ := by simp
  have hdiv : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n ∧ (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    constructor
    · exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
    · exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  have hD' := abs_le.mp hD
  have h2 : n.choose (n / 2) ≤ (n + 1) ^ (D + 1) * n.choose k := by
    rcases Nat.le_total k (n / 2) with hle | hle
    · have hd : n / 2 - k ≤ D + 1 := by
        have : ((n / 2 : ℕ) : ℝ) - k ≤ D := by linarith [hD'.1]
        have h3 : ((n / 2 : ℕ) : ℝ) ≤ D + k := by linarith
        have h4 : n / 2 ≤ D + k := by exact_mod_cast h3
        omega
      calc
        n.choose (n / 2) = n.choose (k + (n / 2 - k)) := by rw [Nat.add_sub_cancel' hle]
        _ ≤ (n + 1) ^ (n / 2 - k) * n.choose k := choose_add_le n k _
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos n) hd)
    · have hd : k - n / 2 ≤ D + 1 := by
        have h3 : (k : ℝ) ≤ D + (n / 2 : ℕ) + 1 := by linarith [hD'.2]
        have h4 : k ≤ D + n / 2 + 1 := by exact_mod_cast h3
        omega
      calc
        n.choose (n / 2) = n.choose (n - n / 2) := (Nat.choose_symm (Nat.div_le_self n 2)).symm
        _ = n.choose ((n - k) + (k - n / 2)) := by congr 1; omega
        _ ≤ (n + 1) ^ (k - n / 2) * n.choose (n - k) := choose_add_le n (n - k) _
        _ = (n + 1) ^ (k - n / 2) * n.choose k := by rw [Nat.choose_symm hk]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos n) hd)
  have h3 : 2 ^ n ≤ (n + 1) ^ (D + 2) * n.choose k := by
    calc
      _ ≤ (n + 1) * n.choose (n / 2) := h1
      _ ≤ (n + 1) * ((n + 1) ^ (D + 1) * n.choose k) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  exact_mod_cast h3

private theorem blockMult_le_choose {n r : ℕ} (hr : 2 * r ≤ n) : blockMult n r ≤ (n.choose r : ℝ) := by
  have h := Nat.choose_mul_succ_eq n r
  have hcast : ((n + 1 - r : ℕ) : ℝ) = (n : ℝ) + 1 - r := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h' : (n.choose r : ℝ) * ((n : ℝ) + 1) = ((n + 1).choose r : ℝ) * ((n : ℝ) + 1 - r) := by
    rw [← hcast]; exact_mod_cast h
  have hr' : (2 * r : ℝ) ≤ n := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hC : (0 : ℝ) ≤ ((n + 1).choose r : ℝ) := Nat.cast_nonneg _
  unfold blockMult
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), h']
  nlinarith

private theorem hyper_le (D : ℕ) {n k g h : ℕ} (hk : k ≤ n) (hD : |(k : ℝ) - n / 2| ≤ D) (hgh : g + h ≤ n) :
    (k.choose g : ℝ) * ((n - k).choose h : ℝ) / (n.choose (g + h) : ℝ) ≤
      ((n : ℝ) + 1) ^ (D + 2) * (((g + h).choose g : ℝ) * (1 / 2) ^ (g + h)) := by
  have hj : (0 : ℝ) < (n.choose (g + h) : ℝ) := by exact_mod_cast Nat.choose_pos hgh
  have hK : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rcases Nat.lt_or_ge k g with hlt | hgk
  · rw [Nat.choose_eq_zero_of_lt hlt]
    simp only [Nat.cast_zero, zero_mul, zero_div]
    positivity
  have h1 : (n.choose k : ℝ) * ((k.choose g : ℝ) * ((n - k).choose h : ℝ)) =
      (n.choose (g + h) : ℝ) * (((g + h).choose g : ℝ) * ((n - (g + h)).choose (k - g) : ℝ)) := by
    exact_mod_cast choose_mul_choose_mul_choose hk hgk hgh
  have h2 : ((n - (g + h)).choose (k - g) : ℝ) ≤ 2 ^ (n - (g + h)) := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have h3 := two_pow_le_choose_near_middle D hk hD
  have h4 : (2 : ℝ) ^ n = 2 ^ (n - (g + h)) * 2 ^ (g + h) := by
    rw [← pow_add]; congr 1; omega
  have h5 : (k.choose g : ℝ) * ((n - k).choose h : ℝ) / (n.choose (g + h) : ℝ) =
      ((g + h).choose g : ℝ) * ((n - (g + h)).choose (k - g) : ℝ) / (n.choose k : ℝ) := by
    rw [div_eq_div_iff hj.ne' hK.ne']; linear_combination h1
  rw [h5, div_le_iff₀ hK]
  have h6 : (2 : ℝ) ^ (n - (g + h)) ≤ ((n : ℝ) + 1) ^ (D + 2) * (n.choose k : ℝ) * (1 / 2) ^ (g + h) := by
    have hpos : (0 : ℝ) < 2 ^ (g + h) := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, ← h4]
    exact h3
  calc
    _ ≤ ((g + h).choose g : ℝ) * 2 ^ (n - (g + h)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ ≤ ((g + h).choose g : ℝ) * (((n : ℝ) + 1) ^ (D + 2) * (n.choose k : ℝ) * (1 / 2) ^ (g + h)) :=
      mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Each weight is at most a power of `n + 1` times a product of four binomial probabilities. -/
theorem hiddenWeight_le_binomials (D : ℕ) {n k r b g h : ℕ} (hk : k ≤ n) (hD : |(k : ℝ) - n / 2| ≤ D)
    (hr : 2 * r ≤ n) (hb : b ≤ n - 2 * r) (hg : g ≤ b) (hh : h ≤ n - 2 * r - b)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    hiddenWeight n k t r b g h ≤ ((n : ℝ) + 1) ^ (D + 3) *
      ((n.choose r : ℝ) * ((1 - t) / 2) ^ r * (1 - (1 - t) / 2) ^ (n - r)) *
      ((b.choose g : ℝ) * (2 * t / (1 + t)) ^ g * (1 - 2 * t / (1 + t)) ^ (b - g)) *
      (((n - 2 * r - b).choose h : ℝ) * (2 * t / (1 + t)) ^ h *
        (1 - 2 * t / (1 + t)) ^ (n - 2 * r - b - h)) *
      (((g + h).choose g : ℝ) * (1 / 2) ^ g * (1 - 1 / 2) ^ (g + h - g)) := by
  have hp : 0 < (1 + t) / 2 := by linarith
  have hq : 0 < (1 - t) / 2 := by linarith
  have h1t : (1 + t) ≠ 0 := by linarith
  set θ : ℝ := 2 * t / (1 + t) with hθ
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hpθ : (1 + t) / 2 * θ = t := by rw [hθ]; field_simp
  have hpθ' : (1 + t) / 2 * (1 - θ) = (1 - t) / 2 := by rw [mul_sub, hpθ]; ring
  have hθ1 : 0 < 1 - θ := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.mp hle)
    linarith
  have hpow : ((1 + t) / 2 * ((1 - t) / 2)) ^ r * ((1 - t) / 2) ^ (n - 2 * r - (g + h)) * t ^ (g + h) =
      ((1 - t) / 2) ^ r * ((1 + t) / 2) ^ (n - r) * (θ ^ g * (1 - θ) ^ (b - g)) *
        (θ ^ h * (1 - θ) ^ (n - 2 * r - b - h)) := by
    have h1 : ((1 - t) / 2) ^ (n - 2 * r - (g + h)) =
        ((1 + t) / 2) ^ (n - 2 * r - (g + h)) * (1 - θ) ^ (n - 2 * r - (g + h)) := by
      rw [← mul_pow, hpθ']
    have h2 : t ^ (g + h) = ((1 + t) / 2) ^ (g + h) * θ ^ (g + h) := by rw [← mul_pow, hpθ]
    have h3 : ((1 + t) / 2) ^ (n - r) =
        ((1 + t) / 2) ^ r * (((1 + t) / 2) ^ (n - 2 * r - (g + h)) * ((1 + t) / 2) ^ (g + h)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h4 : (1 - θ) ^ (n - 2 * r - (g + h)) = (1 - θ) ^ (b - g) * (1 - θ) ^ (n - 2 * r - b - h) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_pow, h1, h2, h3, h4, pow_add θ]
    ring
  have hmult := blockMult_le_choose hr
  have hhyp := hyper_le D (g := g) (h := h) hk hD (by omega)
  have hhalf : ((1 : ℝ) / 2) ^ g * (1 - 1 / 2) ^ (g + h - g) = (1 / 2) ^ (g + h) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add]; congr 1; omega
  have h1q : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
  rw [h1q, mul_assoc ((g + h).choose g : ℝ), hhalf]
  have hW : hiddenWeight n k t r b g h = blockMult n r *
      ((((1 - t) / 2) ^ r * ((1 + t) / 2) ^ (n - r) * (θ ^ g * (1 - θ) ^ (b - g)) *
        (θ ^ h * (1 - θ) ^ (n - 2 * r - b - h))) * ((b.choose g : ℝ) * ((n - 2 * r - b).choose h : ℝ))) *
      ((k.choose g : ℝ) * ((n - k).choose h : ℝ) / (n.choose (g + h) : ℝ)) := by
    unfold hiddenWeight
    rw [mul_assoc (blockMult n r), mul_assoc (blockMult n r), hpow]
    ring
  rw [hW]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  calc
    _ ≤ (n.choose r : ℝ) *
      ((((1 - t) / 2) ^ r * ((1 + t) / 2) ^ (n - r) * (θ ^ g * (1 - θ) ^ (b - g)) *
        (θ ^ h * (1 - θ) ^ (n - 2 * r - b - h))) * ((b.choose g : ℝ) * ((n - 2 * r - b).choose h : ℝ))) *
      (((n : ℝ) + 1) ^ (D + 2) * (((g + h).choose g : ℝ) * (1 / 2) ^ (g + h))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hmult (by positivity)) hhyp (by positivity) (by positivity)
    _ ≤ (n.choose r : ℝ) *
      ((((1 - t) / 2) ^ r * ((1 + t) / 2) ^ (n - r) * (θ ^ g * (1 - θ) ^ (b - g)) *
        (θ ^ h * (1 - θ) ^ (n - 2 * r - b - h))) * ((b.choose g : ℝ) * ((n - 2 * r - b).choose h : ℝ))) *
      (((n : ℝ) + 1) ^ (D + 3) * (((g + h).choose g : ℝ) * (1 / 2) ^ (g + h))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
        exact pow_le_pow_right₀ hn1 (by omega)
    _ = _ := by ring

private theorem binomial_term_le_one {N i : ℕ} (hi : i ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (N.choose i : ℝ) * x ^ i * (1 - x) ^ (N - i) ≤ 1 := by
  have h := binomial_term_le_exp hi le_rfl hx0 hx1 (le_refl (0 : ℝ)) zero_le_one
    (by rw [zero_mul]; exact abs_nonneg _)
  simpa using h

/-- If the four binomial variables are close to their means, the point lies in the window. -/
private theorem inWindow_of_deviations {n r b g h : ℕ} {t t₀ δ : ℝ} (hnR : (0 : ℝ) < n) (ht₀ : 0 < t₀)
    (htt₀ : t₀ ≤ t) (ht1 : t < 1) (hδ0 : 0 ≤ δ)
    (h1 : |(r : ℝ) - n * ((1 - t) / 2)| < t₀ / 8 * δ * n)
    (h2 : |(g : ℝ) - b * (2 * t / (1 + t))| < t₀ / 8 * δ * n)
    (h3 : |(h : ℝ) - ((n : ℝ) - 2 * r - b) * (2 * t / (1 + t))| < t₀ / 8 * δ * n)
    (h4 : |(g : ℝ) - ((g : ℝ) + h) * (1 / 2)| < t₀ / 8 * δ * n) : InWindow n t δ r b g h := by
  have ht0 : 0 < t := lt_of_lt_of_le ht₀ htt₀
  have h1t : 0 < 1 + t := by linarith
  have ht₀1 : t₀ < 1 := lt_of_le_of_lt htt₀ ht1
  set θ : ℝ := 2 * t / (1 + t) with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one h1t]; linarith
  have hθt : t₀ ≤ θ := by rw [hθ, le_div_iff₀ h1t]; nlinarith
  set η : ℝ := t₀ / 8 * δ with hη
  have k1 := abs_lt.mp h1
  have k2 := abs_lt.mp h2
  have k3 := abs_lt.mp h3
  have k4 := abs_lt.mp h4
  have hδn : 0 ≤ δ * n := by positivity
  have hηn : η * n = t₀ * (δ * n) / 8 := by rw [hη]; ring
  have hηn' : η * n ≤ δ * n / 8 := by rw [hηn]; nlinarith
  have hηn0 : 0 ≤ η * n := by positivity
  -- the level `b` is close to the middle of the block
  have hmid : |2 * (b : ℝ) - (n - 2 * r)| ≤ δ * n / 2 := by
    have h5 : |θ * (2 * (b : ℝ) - (n - 2 * r))| ≤ 4 * (η * n) := by
      rw [abs_le]
      have h7 : θ * (2 * (b : ℝ) - (n - 2 * r)) = b * θ - (n - 2 * r - b) * θ := by ring
      rw [h7]
      constructor <;> linarith [k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]
    rw [abs_mul, abs_of_nonneg hθ0] at h5
    have h6 : t₀ * |2 * (b : ℝ) - (n - 2 * r)| ≤ t₀ * (δ * n / 2) := by
      calc
        _ ≤ θ * |2 * (b : ℝ) - (n - 2 * r)| := mul_le_mul_of_nonneg_right hθt (abs_nonneg _)
        _ ≤ 4 * (η * n) := h5
        _ = _ := by rw [hηn]; ring
    exact le_of_mul_le_mul_left h6 ht₀
  have hmid' := abs_le.mp hmid
  have hbdev : |(b : ℝ) - n * (t / 2)| ≤ 3 * (δ * n) / 8 := by
    rw [abs_le]; constructor <;> linarith [k1.1, k1.2, hmid'.1, hmid'.2]
  have hθb : |θ * ((b : ℝ) - n * (t / 2))| ≤ 3 * (δ * n) / 8 := by
    rw [abs_mul, abs_of_nonneg hθ0]
    calc
      _ ≤ 1 * |(b : ℝ) - n * (t / 2)| := mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hbdev
  have hθb' := abs_le.mp hθb
  have hbdev' := abs_le.mp hbdev
  have hcenter : (n : ℝ) * (t ^ 2 / (1 + t)) = θ * (n * (t / 2)) := by rw [hθ]; field_simp
  have hdiv : ∀ x y : ℝ, |x - n * y| ≤ δ * n → |x / n - y| ≤ δ := by
    intro x y hxy
    have h7 : x / n - y = (x - n * y) / n := by field_simp
    rw [h7, abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
    exact hxy
  refine ⟨hdiv _ _ ?_, hdiv _ _ ?_, hdiv _ _ ?_, hdiv _ _ ?_⟩
  · rw [abs_le]; constructor <;> linarith [k1.1, k1.2]
  · rw [abs_le]; constructor <;> linarith [hbdev'.1, hbdev'.2]
  · rw [hcenter, abs_le]; constructor <;> linarith [k2.1, k2.2, hθb'.1, hθb'.2]
  · rw [hcenter, abs_le]; constructor <;> linarith [k2.1, k2.2, k4.1, k4.2, hθb'.1, hθb'.2]


/-- **Concentration.** Outside the window of radius `δ` the weight is at most
`(n + 1)^(D + 3) exp (-c n δ²)`, uniformly for `t` in `[t₀, 1)` and for `|k - n / 2| ≤ D`. -/
theorem exists_hiddenWeight_le_exp (D : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n k r b g h : ℕ) (t δ : ℝ), 0 < n → k ≤ n → |(k : ℝ) - n / 2| ≤ D →
      2 * r ≤ n → b ≤ n - 2 * r → t₀ ≤ t → t < 1 → 0 ≤ δ → δ ≤ 1 → ¬ InWindow n t δ r b g h →
      hiddenWeight n k t r b g h ≤ ((n : ℝ) + 1) ^ (D + 3) * Real.exp (-(c * (n * δ ^ 2))) := by
  refine ⟨t₀ ^ 2 / 256, by positivity, ?_⟩
  intro n k r b g h t δ hn hk hD hr hb htt₀ ht1 hδ0 hδ1 hwin
  have ht0 : 0 < t := lt_of_lt_of_le ht₀ htt₀
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrhs : 0 ≤ ((n : ℝ) + 1) ^ (D + 3) * Real.exp (-(t₀ ^ 2 / 256 * (n * δ ^ 2))) :=
    mul_nonneg (by positivity) (Real.exp_pos _).le
  rcases Nat.lt_or_ge b g with hgb | hgb
  · rw [hiddenWeight_eq_zero_of_lt_left hgb]; exact hrhs
  rcases Nat.lt_or_ge (n - 2 * r - b) h with hhb | hhb
  · rw [hiddenWeight_eq_zero_of_lt_right hhb]; exact hrhs
  have hmain := hiddenWeight_le_binomials D hk hD hr hb hgb hhb ht0 ht1
  set θ : ℝ := 2 * t / (1 + t) with hθ
  have h1t : 0 < 1 + t := by linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one h1t]; linarith
  have hθt : t₀ ≤ θ := by rw [hθ, le_div_iff₀ h1t]; nlinarith
  set η : ℝ := t₀ / 8 * δ with hη
  have ht₀1 : t₀ < 1 := lt_of_le_of_lt htt₀ ht1
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by rw [hη]; nlinarith
  have hexp : (n : ℝ) * η ^ 2 / 4 = t₀ ^ 2 / 256 * (n * δ ^ 2) := by rw [hη]; ring
  have hq0 : 0 ≤ (1 - t) / 2 := by linarith
  have hq1 : (1 - t) / 2 ≤ 1 := by linarith
  set A := (n.choose r : ℝ) * ((1 - t) / 2) ^ r * (1 - (1 - t) / 2) ^ (n - r) with hA
  set B := (b.choose g : ℝ) * θ ^ g * (1 - θ) ^ (b - g) with hB
  set C := ((n - 2 * r - b).choose h : ℝ) * θ ^ h * (1 - θ) ^ (n - 2 * r - b - h) with hC
  set E := ((g + h).choose g : ℝ) * (1 / 2) ^ g * (1 - 1 / 2) ^ (g + h - g) with hE
  have hθ1' : 0 ≤ 1 - θ := by linarith
  have hq1' : 0 ≤ 1 - (1 - t) / 2 := by linarith
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hE0 : 0 ≤ E := by rw [hE]; norm_num
  have hrn : r ≤ n := by omega
  have hA1 : A ≤ 1 := binomial_term_le_one hrn hq0 hq1
  have hB1 : B ≤ 1 := binomial_term_le_one hgb hθ0 hθ1
  have hC1 : C ≤ 1 := binomial_term_le_one hhb hθ0 hθ1
  have hE1 : E ≤ 1 := binomial_term_le_one (Nat.le_add_right g h) (by norm_num) (by norm_num)
  -- it is enough that one factor is small
  have hsmall : ∀ X : ℝ, X ≤ Real.exp (-(n * η ^ 2 / 4)) → A * B * C * E ≤ X →
      hiddenWeight n k t r b g h ≤ ((n : ℝ) + 1) ^ (D + 3) * Real.exp (-(t₀ ^ 2 / 256 * (n * δ ^ 2))) := by
    intro X hX hprod
    rw [← hexp]
    refine hmain.trans ?_
    calc
      _ = ((n : ℝ) + 1) ^ (D + 3) * (A * B * C * E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hprod.trans hX) (by positivity)
  have hBC : B * C ≤ 1 := mul_le_one₀ hB1 hC0 hC1
  by_cases h1 : η * n ≤ |(r : ℝ) - n * ((1 - t) / 2)|
  · refine hsmall A (binomial_term_le_exp hrn le_rfl hq0 hq1 hη0 hη1 h1) ?_
    calc
      _ = A * (B * C * E) := by ring
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left (mul_le_one₀ hBC hE0 hE1) hA0
      _ = A := mul_one A
  by_cases h2 : η * n ≤ |(g : ℝ) - b * θ|
  · refine hsmall B (binomial_term_le_exp hgb (by omega) hθ0 hθ1 hη0 hη1 h2) ?_
    calc
      _ = B * (A * C * E) := by ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (mul_le_one₀ (mul_le_one₀ hA1 hC0 hC1) hE0 hE1) hB0
      _ = B := mul_one B
  by_cases h3 : η * n ≤ |(h : ℝ) - ((n - 2 * r - b : ℕ) : ℝ) * θ|
  · refine hsmall C (binomial_term_le_exp hhb (by omega) hθ0 hθ1 hη0 hη1 h3) ?_
    calc
      _ = C * (A * B * E) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (mul_le_one₀ (mul_le_one₀ hA1 hB0 hB1) hE0 hE1) hC0
      _ = C := mul_one C
  by_cases h4 : η * n ≤ |(g : ℝ) - ((g + h : ℕ) : ℝ) * (1 / 2)|
  · refine hsmall E (binomial_term_le_exp (Nat.le_add_right g h) (by omega) (by norm_num) (by norm_num)
      hη0 hη1 h4) ?_
    calc
      _ = E * (A * B * C) := by ring
      _ ≤ E * 1 := mul_le_mul_of_nonneg_left (mul_le_one₀ (mul_le_one₀ hA1 hB0 hB1) hC0 hC1) hE0
      _ = E := mul_one E
  -- all four deviations are small: the point is in the window
  exfalso
  apply hwin
  have hl : ((n - 2 * r - b : ℕ) : ℝ) = (n : ℝ) - 2 * r - b := by
    rw [Nat.cast_sub hb, Nat.cast_sub hr]; push_cast; ring
  rw [hl] at h3
  push_cast at h4
  exact inWindow_of_deviations hnR ht₀ htt₀ ht1 hδ0 (not_le.mp h1) (not_le.mp h2) (not_le.mp h3) (not_le.mp h4)

end DepolarizingCriterion
