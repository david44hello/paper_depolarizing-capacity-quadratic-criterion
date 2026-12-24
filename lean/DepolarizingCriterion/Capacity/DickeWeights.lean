-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Paper.Definitions
public import DepolarizingCriterion.Foundations.WorkingDefinitions
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Weights of the spin blocks for adjacent Dicke states (Section 7)

`n` qubits split into spin blocks. The block with index `r` has the levels `b = 0, ..., l`, where
`l = n - 2 r`, and it occurs `blockMult n r` times. The output of the depolarizing channel on a Dicke
state is diagonal in the levels of the blocks. Its entries are sums of the positive numbers
`hiddenWeight n k t r b g h` over `g` and `h`.
-/

@[expose] public section

open scoped BigOperators

namespace DepolarizingCriterion

/-- The number of spin blocks with `n - 2 r + 1` levels, `(n + 1 - 2 r) / (n + 1) * (n + 1).choose r`. -/
noncomputable def blockMult (n r : ℕ) : ℝ :=
  ((n : ℝ) + 1 - 2 * r) / (n + 1) * ((n + 1).choose r : ℝ)

/-- The weight of level `b` in the blocks with index `r`, split by two hidden numbers `g` and `h`.
With `p = (1 + t) / 2`, `q = (1 - t) / 2`, `l = n - 2 r` it is
`blockMult n r * (p q)^r * q^(l - g - h) * t^(g + h) * C(b, g) C(l - b, h) C(k, g) C(n - k, h) / C(n, g + h)`. -/
noncomputable def hiddenWeight (n k : ℕ) (t : ℝ) (r b g h : ℕ) : ℝ :=
  blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r * ((1 - t) / 2) ^ (n - 2 * r - (g + h)) *
    t ^ (g + h) * (b.choose g : ℝ) * ((n - 2 * r - b).choose h : ℝ) * (k.choose g : ℝ) *
    ((n - k).choose h : ℝ) / (n.choose (g + h) : ℝ)

/-- The diagonal entry of the output on `|D_k⟩` at level `b`, summed over the blocks with index `r`. -/
noncomputable def blockBase (n k : ℕ) (t : ℝ) (r b : ℕ) : ℝ :=
  ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), hiddenWeight n k t r b g h

/-- The transition entry from level `b` to level `b + 1`, summed over the blocks with index `r`. -/
noncomputable def blockTransition (n k : ℕ) (t : ℝ) (r b : ℕ) : ℝ :=
  Real.sqrt (((b : ℝ) + 1) * (k + 1) / (((n : ℝ) - 2 * r - b) * (n - k))) *
    ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
      hiddenWeight n k t r b g h * ((h : ℝ) / (g + 1))

/-- The sum of `hiddenWeight` times a function of `(r, b, g, h)` over all blocks and levels. -/
noncomputable def hiddenMean (n k : ℕ) (t : ℝ) (φ : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (n / 2 + 1), ∑ b ∈ Finset.range (n - 2 * r + 1),
    ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), hiddenWeight n k t r b g h * φ r b g h

/-- The slope of the trial observable, a function of `L = l + 1` and of `x = 2 b + 1 - l`. The entry of
the trial observable between the levels `b` and `b + 1` is `2 √((l - b) (b + 1))` times this number. -/
noncomputable def trialSlope (n k : ℕ) (t L x : ℝ) : ℝ :=
  2 * ((n : ℝ) - k) / (n * L) + x / ((1 - t ^ 2) * (n : ℝ) ^ 2)

/-- The linear part `2 ∑ C w` of the completed square. -/
noncomputable def trialLinear (n k : ℕ) (t : ℝ) : ℝ :=
  4 * Real.sqrt (((k : ℝ) + 1) / (n - k)) * hiddenMean n k t (fun r b g h =>
    ((b : ℝ) + 1) * (h / (g + 1)) * trialSlope n k t (n - 2 * r + 1) (2 * b + 1 - (n - 2 * r)))

/-- The quadratic part `∑ B w²` of the completed square. Each edge gives half of its value to each of
its two levels. -/
noncomputable def trialQuadratic (n k : ℕ) (t : ℝ) : ℝ :=
  hiddenMean n k t (fun r b _ _ =>
    2 * (((n : ℝ) - 2 * r - b) * (b + 1) *
        trialSlope n k t (n - 2 * r + 1) (2 * b + 1 - (n - 2 * r)) ^ 2 +
      ((n : ℝ) - 2 * r - b + 1) * b *
        trialSlope n k t (n - 2 * r + 1) (2 * b - 1 - (n - 2 * r)) ^ 2))

/-- The two ways to split a word into marked letters. -/
theorem choose_mul_choose_mul_choose {n k g h : ℕ} (hk : k ≤ n) (hgk : g ≤ k) (hgh : g + h ≤ n) :
    n.choose k * (k.choose g * (n - k).choose h) =
      n.choose (g + h) * ((g + h).choose g * (n - (g + h)).choose (k - g)) := by
  have h1 : n.choose k * k.choose g = n.choose g * (n - g).choose (k - g) := Nat.choose_mul hgk
  have h2 : n.choose (g + h) * (g + h).choose g = n.choose g * (n - g).choose h := by
    have := Nat.choose_mul (n := n) (Nat.le_add_right g h)
    rwa [Nat.add_sub_cancel_left] at this
  have h3 : (n - g).choose (k - g) * (n - k).choose h = (n - g).choose h * (n - (g + h)).choose (k - g) := by
    rcases Nat.lt_or_ge (n - k) h with hlt | hle
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (show n - (g + h) < k - g by omega),
        mul_zero, mul_zero]
    · have h4 := Nat.choose_mul (n := n - g) (k := k - g + h) (s := k - g) (by omega)
      have h5 := Nat.choose_mul (n := n - g) (k := k - g + h) (s := h) (by omega)
      rw [Nat.add_sub_cancel_left, show n - g - (k - g) = n - k by omega] at h4
      rw [Nat.add_sub_cancel, show n - g - h = n - (g + h) by omega] at h5
      have h6 : (k - g + h).choose (k - g) = (k - g + h).choose h := by
        have := Nat.choose_symm (n := k - g + h) (k := h) (by omega)
        rwa [Nat.add_sub_cancel] at this
      rw [← h4, ← h5, h6]
  calc
    _ = n.choose k * k.choose g * (n - k).choose h := by ring
    _ = n.choose g * ((n - g).choose (k - g) * (n - k).choose h) := by rw [h1]; ring
    _ = n.choose g * (n - g).choose h * (n - (g + h)).choose (k - g) := by rw [h3]; ring
    _ = _ := by rw [← h2]; ring

theorem hiddenWeight_nonneg {n k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {r : ℕ} (hr : 2 * r ≤ n)
    (b g h : ℕ) : 0 ≤ hiddenWeight n k t r b g h := by
  have hq : 0 ≤ (1 - t) / 2 := by linarith
  have hp : 0 ≤ (1 + t) / 2 := by linarith
  have hr' : (2 * r : ℝ) ≤ n := by exact_mod_cast hr
  have hmult : 0 ≤ blockMult n r := by
    unfold blockMult
    have : 0 ≤ (n : ℝ) + 1 - 2 * r := by linarith
    positivity
  unfold hiddenWeight
  positivity

/-- The weight vanishes outside `g ≤ b`. -/
theorem hiddenWeight_eq_zero_of_lt_left {n k : ℕ} {t : ℝ} {r b g h : ℕ} (hg : b < g) :
    hiddenWeight n k t r b g h = 0 := by
  simp [hiddenWeight, Nat.choose_eq_zero_of_lt hg]

/-- The weight vanishes outside `h ≤ l - b`. -/
theorem hiddenWeight_eq_zero_of_lt_right {n k : ℕ} {t : ℝ} {r b g h : ℕ} (hh : n - 2 * r - b < h) :
    hiddenWeight n k t r b g h = 0 := by
  simp [hiddenWeight, Nat.choose_eq_zero_of_lt hh]

/-- The weight vanishes outside `g ≤ k`. -/
theorem hiddenWeight_eq_zero_of_lt_input {n k : ℕ} {t : ℝ} {r b g h : ℕ} (hg : k < g) :
    hiddenWeight n k t r b g h = 0 := by
  simp [hiddenWeight, Nat.choose_eq_zero_of_lt hg]

/-- The weight vanishes outside `h ≤ n - k`. -/
theorem hiddenWeight_eq_zero_of_lt_input' {n k : ℕ} {t : ℝ} {r b g h : ℕ} (hh : n - k < h) :
    hiddenWeight n k t r b g h = 0 := by
  simp [hiddenWeight, Nat.choose_eq_zero_of_lt hh]

end DepolarizingCriterion
