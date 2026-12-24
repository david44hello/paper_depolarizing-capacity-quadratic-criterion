-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.DickeBlocks

/-!
# The completed square and its remainder (Section 7)

`2 R = trialLinear - trialQuadratic + remainder`, and the remainder is a sum of squares. Two identities
between neighbouring weights (summation by parts) bound it by the mean square of `edgeDefect`, which
contains two functions `χ₁`, `χ₂` that may be chosen freely.
-/

@[expose] public section

open scoped BigOperators

namespace DepolarizingCriterion

private theorem cast_choose_succ_mul (n k : ℕ) :
    (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * ((n : ℝ) - k) := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [← Nat.cast_sub h]; exact_mod_cast Nat.choose_succ_right_eq n k

private theorem cast_choose_mul_succ (n k : ℕ) :
    (n.choose k : ℝ) * ((n : ℝ) + 1) = ((n + 1).choose k : ℝ) * ((n : ℝ) + 1 - k) := by
  rcases Nat.lt_or_ge (n + 1) k with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have h1 := Nat.choose_mul_succ_eq n k
    have h2 : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - k := by rw [Nat.cast_sub h]; push_cast; ring
    rw [← h2]; exact_mod_cast h1

private theorem inv_choose_succ {n j : ℕ} (hj : j < n) :
    ((n : ℝ) - j) / (n.choose (j + 1) : ℝ) = ((j : ℝ) + 1) / (n.choose j : ℝ) := by
  have h1 : (0 : ℝ) < (n.choose (j + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have h2 : (0 : ℝ) < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj.le
  rw [div_eq_div_iff h1.ne' h2.ne']
  linear_combination -cast_choose_succ_mul n j

/-- Neighbouring weights in the direction of `g`. -/
theorem hiddenWeight_step_left (n k : ℕ) (t : ℝ) {r b : ℕ} (hr : 2 * r ≤ n) (hb : b ≤ n - 2 * r) (g h : ℕ) :
    hiddenWeight n k t r b (g + 1) h * (((g : ℝ) + 1) ^ 2 * ((n : ℝ) - (g + h)) * ((1 - t) / 2)) =
      hiddenWeight n k t r b g h * (((b : ℝ) - g) * ((k : ℝ) - g) * ((g : ℝ) + h + 1) * t) := by
  rcases Nat.lt_or_ge (n - 2 * r - b) h with hh | hh
  · rw [hiddenWeight_eq_zero_of_lt_right hh, hiddenWeight_eq_zero_of_lt_right hh]; simp
  rcases Nat.lt_trichotomy g b with hg | rfl | hg
  · have hj : g + h < n := by omega
    have h1 := cast_choose_succ_mul b g
    have h2 := cast_choose_succ_mul k g
    have h3 := inv_choose_succ hj
    push_cast at h3
    have h4 : ((1 - t) / 2) ^ (n - 2 * r - (g + h)) = ((1 - t) / 2) * ((1 - t) / 2) ^ (n - 2 * r - (g + h + 1)) := by
      rw [← pow_succ']; congr 1; omega
    unfold hiddenWeight
    rw [show g + 1 + h = g + h + 1 by ring, h4]
    calc
      _ = blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
            ((1 - t) / 2 * ((1 - t) / 2) ^ (n - 2 * r - (g + h + 1))) * t ^ (g + h) * t *
            ((b.choose (g + 1) : ℝ) * ((g : ℝ) + 1)) * ((n - 2 * r - b).choose h : ℝ) *
            ((k.choose (g + 1) : ℝ) * ((g : ℝ) + 1)) * ((n - k).choose h : ℝ) *
            (((n : ℝ) - (g + h)) / (n.choose (g + h + 1) : ℝ)) := by rw [pow_succ t]; ring
      _ = _ := by rw [h1, h2, h3]; ring
  · rw [hiddenWeight_eq_zero_of_lt_left (Nat.lt_succ_self g)]; simp
  · rw [hiddenWeight_eq_zero_of_lt_left hg, hiddenWeight_eq_zero_of_lt_left (by omega)]; simp

/-- Neighbouring weights in the direction of `h`. -/
theorem hiddenWeight_step_right (n k : ℕ) (t : ℝ) {r b : ℕ} (hk : k ≤ n) (hr : 2 * r ≤ n)
    (hb : b ≤ n - 2 * r) (g h : ℕ) :
    hiddenWeight n k t r b g (h + 1) * (((h : ℝ) + 1) ^ 2 * ((n : ℝ) - (g + h)) * ((1 - t) / 2)) =
      hiddenWeight n k t r b g h *
        (((n : ℝ) - 2 * r - b - h) * ((n : ℝ) - k - h) * ((g : ℝ) + h + 1) * t) := by
  have hl : ((n - 2 * r - b : ℕ) : ℝ) = (n : ℝ) - 2 * r - b := by
    rw [Nat.cast_sub hb, Nat.cast_sub hr]; push_cast; ring
  rcases Nat.lt_or_ge b g with hg | hg
  · rw [hiddenWeight_eq_zero_of_lt_left hg, hiddenWeight_eq_zero_of_lt_left hg]; simp
  rcases Nat.lt_trichotomy h (n - 2 * r - b) with hh | hh | hh
  · have hj : g + h < n := by omega
    have h1 := cast_choose_succ_mul (n - 2 * r - b) h
    have h2 := cast_choose_succ_mul (n - k) h
    rw [hl] at h1
    rw [Nat.cast_sub hk] at h2
    have h3 := inv_choose_succ hj
    push_cast at h3
    have h4 : ((1 - t) / 2) ^ (n - 2 * r - (g + h)) = ((1 - t) / 2) * ((1 - t) / 2) ^ (n - 2 * r - (g + h + 1)) := by
      rw [← pow_succ']; congr 1; omega
    unfold hiddenWeight
    rw [show g + (h + 1) = g + h + 1 by ring, h4]
    calc
      _ = blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
            ((1 - t) / 2 * ((1 - t) / 2) ^ (n - 2 * r - (g + h + 1))) * t ^ (g + h) * t *
            (b.choose g : ℝ) * (((n - 2 * r - b).choose (h + 1) : ℝ) * ((h : ℝ) + 1)) *
            (k.choose g : ℝ) * (((n - k).choose (h + 1) : ℝ) * ((h : ℝ) + 1)) *
            (((n : ℝ) - (g + h)) / (n.choose (g + h + 1) : ℝ)) := by rw [pow_succ t]; ring
      _ = _ := by rw [h1, h2, h3]; ring
  · rw [hiddenWeight_eq_zero_of_lt_right (by omega : n - 2 * r - b < h + 1), ← hl, ← hh]; simp
  · rw [hiddenWeight_eq_zero_of_lt_right hh, hiddenWeight_eq_zero_of_lt_right (by omega)]; simp

/-- Neighbouring weights in the direction of `b`. -/
theorem hiddenWeight_step_level (n k : ℕ) (t : ℝ) {r b : ℕ} (hr : 2 * r ≤ n) (hb : b < n - 2 * r) (g h : ℕ) :
    hiddenWeight n k t r (b + 1) g h * (((b : ℝ) + 1 - g) * ((n : ℝ) - 2 * r - b)) =
      hiddenWeight n k t r b g h * (((b : ℝ) + 1) * ((n : ℝ) - 2 * r - b - h)) := by
  have h1 := cast_choose_mul_succ b g
  have h2 := cast_choose_mul_succ (n - 2 * r - (b + 1)) h
  have hl : ((n - 2 * r - (b + 1) : ℕ) : ℝ) + 1 = (n : ℝ) - 2 * r - b := by
    rw [Nat.cast_sub hb, Nat.cast_sub hr]; push_cast; ring
  rw [hl, show n - 2 * r - (b + 1) + 1 = n - 2 * r - b by omega] at h2
  unfold hiddenWeight
  calc
    _ = blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r * ((1 - t) / 2) ^ (n - 2 * r - (g + h)) *
          t ^ (g + h) * (((b + 1).choose g : ℝ) * ((b : ℝ) + 1 - g)) *
          (((n - 2 * r - (b + 1)).choose h : ℝ) * ((n : ℝ) - 2 * r - b)) * (k.choose g : ℝ) *
          ((n - k).choose h : ℝ) / (n.choose (g + h) : ℝ) := by ring
    _ = _ := by rw [← h1, h2]; ring

/-- Summation by parts in `g`. -/
theorem sum_step_left_eq_zero (n k : ℕ) (t : ℝ) {r b : ℕ} (hr : 2 * r ≤ n) (hb : b ≤ n - 2 * r)
    (χ : ℕ → ℕ → ℝ) :
    ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), hiddenWeight n k t r b g h *
      (((b : ℝ) - g) * ((k : ℝ) - g) * ((g : ℝ) + h + 1) * t * χ g h -
        (g : ℝ) ^ 2 * ((n : ℝ) - (g + h) + 1) * ((1 - t) / 2) * χ (g - 1) h) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun h _ => ?_
  let β : ℕ → ℝ := fun g => hiddenWeight n k t r b g h *
    ((g : ℝ) ^ 2 * ((n : ℝ) - (g + h) + 1) * ((1 - t) / 2) * χ (g - 1) h)
  have hstep : ∀ g, hiddenWeight n k t r b g h *
      (((b : ℝ) - g) * ((k : ℝ) - g) * ((g : ℝ) + h + 1) * t * χ g h) = β (g + 1) := by
    intro g
    have h1 := hiddenWeight_step_left n k t hr hb g h
    simp only [β, Nat.add_sub_cancel]
    push_cast
    calc
      _ = hiddenWeight n k t r b g h * (((b : ℝ) - g) * ((k : ℝ) - g) * ((g : ℝ) + h + 1) * t) * χ g h := by ring
      _ = _ := by rw [← h1]; ring
  have h0 : β 0 = 0 := by simp [β]
  have hlast : β (n + 1) = 0 := by
    simp only [β]
    rw [hiddenWeight_eq_zero_of_lt_left (by omega), zero_mul]
  have hsum : ∑ g ∈ Finset.range (n + 1), β (g + 1) = ∑ g ∈ Finset.range (n + 1), β g := by
    have h1 := Finset.sum_range_succ β (n + 1)
    have h2 := Finset.sum_range_succ' β (n + 1)
    rw [h0, add_zero] at h2
    rw [hlast, add_zero] at h1
    rw [← h2, h1]
  calc
    _ = ∑ g ∈ Finset.range (n + 1), (β (g + 1) - β g) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [mul_sub, hstep]
    _ = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]

/-- Summation by parts in `h`. -/
theorem sum_step_right_eq_zero (n k : ℕ) (t : ℝ) {r b : ℕ} (hk : k ≤ n) (hr : 2 * r ≤ n)
    (hb : b ≤ n - 2 * r) (χ : ℕ → ℕ → ℝ) :
    ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), hiddenWeight n k t r b g h *
      (((n : ℝ) - 2 * r - b - h) * ((n : ℝ) - k - h) * ((g : ℝ) + h + 1) * t * χ g h -
        (h : ℝ) ^ 2 * ((n : ℝ) - (g + h) + 1) * ((1 - t) / 2) * χ g (h - 1)) = 0 := by
  refine Finset.sum_eq_zero fun g _ => ?_
  let β : ℕ → ℝ := fun h => hiddenWeight n k t r b g h *
    ((h : ℝ) ^ 2 * ((n : ℝ) - (g + h) + 1) * ((1 - t) / 2) * χ g (h - 1))
  have hstep : ∀ h, hiddenWeight n k t r b g h *
      (((n : ℝ) - 2 * r - b - h) * ((n : ℝ) - k - h) * ((g : ℝ) + h + 1) * t * χ g h) = β (h + 1) := by
    intro h
    have h1 := hiddenWeight_step_right n k t hk hr hb g h
    simp only [β, Nat.add_sub_cancel]
    push_cast
    calc
      _ = hiddenWeight n k t r b g h *
            (((n : ℝ) - 2 * r - b - h) * ((n : ℝ) - k - h) * ((g : ℝ) + h + 1) * t) * χ g h := by ring
      _ = _ := by rw [← h1]; ring
  have h0 : β 0 = 0 := by simp [β]
  have hlast : β (n + 1) = 0 := by
    simp only [β]
    rw [hiddenWeight_eq_zero_of_lt_right (by omega), zero_mul]
  have hsum : ∑ h ∈ Finset.range (n + 1), β (h + 1) = ∑ h ∈ Finset.range (n + 1), β h := by
    have h1 := Finset.sum_range_succ β (n + 1)
    have h2 := Finset.sum_range_succ' β (n + 1)
    rw [h0, add_zero] at h2
    rw [hlast, add_zero] at h1
    rw [← h2, h1]
  calc
    _ = ∑ h ∈ Finset.range (n + 1), (β (h + 1) - β h) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [mul_sub, hstep]
    _ = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]

/-- The slope of the trial observable at the edge from `b` to `b + 1`. -/
noncomputable def edgeSlope (n k : ℕ) (t : ℝ) (r b : ℕ) : ℝ :=
  trialSlope n k t (n - 2 * r + 1) (2 * b + 1 - (n - 2 * r))

/-- The entry of the trial observable at the edge from `b` to `b + 1`. -/
noncomputable def edgeTrial (n k : ℕ) (t : ℝ) (r b : ℕ) : ℝ :=
  2 * Real.sqrt (((n : ℝ) - 2 * r - b) * (b + 1)) * edgeSlope n k t r b

/-- The defect of the trial observable, with two free functions from the summation by parts. -/
noncomputable def edgeDefect (n k : ℕ) (t : ℝ) (χ₁ χ₂ : ℕ → ℕ → ℕ → ℕ → ℝ) (r b g h : ℕ) : ℝ :=
  2 * Real.sqrt (((k : ℝ) + 1) / (n - k)) * ((h : ℝ) / (g + 1)) -
    2 * edgeSlope n k t r b * (((n : ℝ) - 2 * r - b) +
      ((b : ℝ) + 1) * ((n : ℝ) - 2 * r - b - h) / ((b : ℝ) + 1 - g)) +
    (((b : ℝ) - g) * ((k : ℝ) - g) * ((g : ℝ) + h + 1) * t * χ₁ r b g h -
      (g : ℝ) ^ 2 * ((n : ℝ) - (g + h) + 1) * ((1 - t) / 2) * χ₁ r b (g - 1) h) +
    (((n : ℝ) - 2 * r - b - h) * ((n : ℝ) - k - h) * ((g : ℝ) + h + 1) * t * χ₂ r b g h -
      (h : ℝ) ^ 2 * ((n : ℝ) - (g + h) + 1) * ((1 - t) / 2) * χ₂ r b g (h - 1))

/-- The weights of level `b + 1` that level `b` does not see: `g = b + 1`. -/
noncomputable def boundaryWeight (n k : ℕ) (t : ℝ) (r b : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (n + 1), hiddenWeight n k t r (b + 1) (b + 1) h

/-- The basic identity of the edge from `b` to `b + 1`. -/
theorem edge_identity {n k : ℕ} (hk : k < n) (t : ℝ) (χ₁ χ₂ : ℕ → ℕ → ℕ → ℕ → ℝ) {r b : ℕ} (hr : 2 * r ≤ n)
    (hb : b < n - 2 * r) :
    2 * blockTransition n k t r b - (blockBase n k t r b + blockBase n k t r (b + 1)) * edgeTrial n k t r b =
      Real.sqrt (((b : ℝ) + 1) / ((n : ℝ) - 2 * r - b)) *
          (∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
            hiddenWeight n k t r b g h * edgeDefect n k t χ₁ χ₂ r b g h) -
        edgeTrial n k t r b * boundaryWeight n k t r b := by
  have hl : ((n - 2 * r : ℕ) : ℝ) = (n : ℝ) - 2 * r := by rw [Nat.cast_sub hr]; push_cast; ring
  have hd : (0 : ℝ) < (n : ℝ) - 2 * r - b := by
    have : (b : ℝ) < ((n - 2 * r : ℕ) : ℝ) := by exact_mod_cast hb
    rw [hl] at this; linarith
  have hnk : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hk
    linarith
  set d : ℝ := (n : ℝ) - 2 * r - b with hdd
  set σ : ℝ := Real.sqrt (((b : ℝ) + 1) / d) with hσ
  set κ : ℝ := Real.sqrt (((k : ℝ) + 1) / (n - k)) with hκ
  set S : ℝ := edgeSlope n k t r b with hS
  have hG : blockTransition n k t r b = σ * ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
      hiddenWeight n k t r b g h * (κ * ((h : ℝ) / (g + 1))) := by
    unfold blockTransition
    rw [← hdd, show ((b : ℝ) + 1) * (k + 1) / (d * (n - k)) = ((b : ℝ) + 1) / d * (((k : ℝ) + 1) / (n - k)) by
      field_simp, Real.sqrt_mul (by positivity), ← hσ, ← hκ, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  have hw : edgeTrial n k t r b = σ * (2 * d * S) := by
    unfold edgeTrial
    rw [← hdd, ← hS]
    have h1 : Real.sqrt (d * ((b : ℝ) + 1)) = d * σ := by
      rw [hσ, show d * ((b : ℝ) + 1) = d ^ 2 * (((b : ℝ) + 1) / d) by field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hd.le]
    rw [h1]; ring
  have hlink : d * blockBase n k t r (b + 1) =
      (∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), hiddenWeight n k t r b g h *
        (((b : ℝ) + 1) * (d - h) / ((b : ℝ) + 1 - g))) + d * boundaryWeight n k t r b := by
    have hbound : d * boundaryWeight n k t r b = ∑ g ∈ Finset.range (n + 1),
        if b + 1 = g then d * boundaryWeight n k t r b else 0 := by
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
    unfold blockBase
    rw [hbound, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : b + 1 = g
    · subst hg
      have h0 : ∑ h ∈ Finset.range (n + 1), hiddenWeight n k t r b (b + 1) h *
          (((b : ℝ) + 1) * (d - h) / ((b : ℝ) + 1 - ((b + 1 : ℕ) : ℝ))) = 0 :=
        Finset.sum_eq_zero fun h _ => by
          rw [hiddenWeight_eq_zero_of_lt_left (Nat.lt_succ_self b), zero_mul]
      rw [if_pos rfl, h0, zero_add]
      rfl
    · rw [if_neg hg, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have h1 := hiddenWeight_step_level n k t hr hb g h
      have h2 : (b : ℝ) + 1 - g ≠ 0 := by
        intro h0
        apply hg
        have : ((b + 1 : ℕ) : ℝ) = g := by push_cast; linarith
        exact_mod_cast this
      rw [← hdd] at h1
      field_simp
      linear_combination h1
  have hY : ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
      hiddenWeight n k t r b g h * edgeDefect n k t χ₁ χ₂ r b g h =
      2 * (∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
        hiddenWeight n k t r b g h * (κ * ((h : ℝ) / (g + 1)))) -
      2 * S * (d * blockBase n k t r b) -
      2 * S * (∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), hiddenWeight n k t r b g h *
        (((b : ℝ) + 1) * (d - h) / ((b : ℝ) + 1 - g))) := by
    have h1 := sum_step_left_eq_zero n k t hr hb.le (χ₁ r b)
    have h2 := sum_step_right_eq_zero n k t hk.le hr hb.le (χ₂ r b)
    have hexp : ∀ g h : ℕ, hiddenWeight n k t r b g h * edgeDefect n k t χ₁ χ₂ r b g h =
        2 * (hiddenWeight n k t r b g h * (κ * ((h : ℝ) / (g + 1)))) -
        2 * S * (d * hiddenWeight n k t r b g h) -
        2 * S * (hiddenWeight n k t r b g h * (((b : ℝ) + 1) * (d - h) / ((b : ℝ) + 1 - g))) +
        hiddenWeight n k t r b g h * (((b : ℝ) - g) * ((k : ℝ) - g) * ((g : ℝ) + h + 1) * t * χ₁ r b g h -
          (g : ℝ) ^ 2 * ((n : ℝ) - (g + h) + 1) * ((1 - t) / 2) * χ₁ r b (g - 1) h) +
        hiddenWeight n k t r b g h *
          (((n : ℝ) - 2 * r - b - h) * ((n : ℝ) - k - h) * ((g : ℝ) + h + 1) * t * χ₂ r b g h -
          (h : ℝ) ^ 2 * ((n : ℝ) - (g + h) + 1) * ((1 - t) / 2) * χ₂ r b g (h - 1)) := by
      intro g h
      unfold edgeDefect
      rw [← hdd, ← hκ, ← hS]
      ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, add_zero]
    unfold blockBase
    simp only [Finset.mul_sum]
  rw [hY, hG, hw]
  linear_combination -(2 * S * σ) * hlink

/-- The remainder of the completed square at one edge. -/
noncomputable def edgeSquare (n k : ℕ) (t : ℝ) (r b : ℕ) : ℝ :=
  (2 * blockTransition n k t r b - (blockBase n k t r b + blockBase n k t r (b + 1)) * edgeTrial n k t r b) ^ 2 /
    (2 * (blockBase n k t r b + blockBase n k t r (b + 1)))

theorem blockBase_nonneg {n k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {r : ℕ} (hr : 2 * r ≤ n) (b : ℕ) :
    0 ≤ blockBase n k t r b :=
  Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun h _ => hiddenWeight_nonneg ht0 ht1 hr b g h

theorem blockMult_pos {n r : ℕ} (hr : 2 * r ≤ n) : 0 < blockMult n r := by
  have hr' : (2 * r : ℝ) ≤ n := by exact_mod_cast hr
  have h1 : 0 < (n : ℝ) + 1 - 2 * r := by linarith
  have h2 : (0 : ℝ) < ((n + 1).choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold blockMult
  positivity

theorem blockBase_pos {n k : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {r : ℕ} (hr : 2 * r ≤ n) (b : ℕ) :
    0 < blockBase n k t r b := by
  rw [blockBase_eq]; exact mul_pos (blockMult_pos hr) (unitBase_pos ht0 ht1 r b)

/-- The remainder at one edge is at most a mean square of the defect, up to the boundary weight. -/
theorem edgeSquare_le {n k : ℕ} (hk : k < n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (χ₁ χ₂ : ℕ → ℕ → ℕ → ℕ → ℝ) {r b : ℕ} (hr : 2 * r ≤ n) (hb : b < n - 2 * r) :
    edgeSquare n k t r b ≤
      ((b : ℝ) + 1) / ((n : ℝ) - 2 * r - b) * (∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
          hiddenWeight n k t r b g h * edgeDefect n k t χ₁ χ₂ r b g h ^ 2) +
        edgeTrial n k t r b ^ 2 * boundaryWeight n k t r b := by
  have hl : ((n - 2 * r : ℕ) : ℝ) = (n : ℝ) - 2 * r := by rw [Nat.cast_sub hr]; push_cast; ring
  have hd : (0 : ℝ) < (n : ℝ) - 2 * r - b := by
    have : (b : ℝ) < ((n - 2 * r : ℕ) : ℝ) := by exact_mod_cast hb
    rw [hl] at this; linarith
  have hF := blockBase_pos (k := k) ht0 ht1 hr b
  have hF' := blockBase_pos (k := k) ht0 ht1 hr (b + 1)
  set F := blockBase n k t r b
  set F' := blockBase n k t r (b + 1)
  set P := ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
    hiddenWeight n k t r b g h * edgeDefect n k t χ₁ χ₂ r b g h with hP
  set Q := ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
    hiddenWeight n k t r b g h * edgeDefect n k t χ₁ χ₂ r b g h ^ 2 with hQ
  set E := boundaryWeight n k t r b with hE
  set w := edgeTrial n k t r b
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun h _ => hiddenWeight_nonneg ht0.le ht1.le hr _ _ _
  have hEF : E ≤ F' := by
    have h1 : b + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    exact Finset.single_le_sum (f := fun g => ∑ h ∈ Finset.range (n + 1), hiddenWeight n k t r (b + 1) g h)
      (fun g _ => Finset.sum_nonneg fun h _ => hiddenWeight_nonneg ht0.le ht1.le hr _ _ _) h1
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun h _ =>
    mul_nonneg (hiddenWeight_nonneg ht0.le ht1.le hr _ _ _) (sq_nonneg _)
  have hCS : P ^ 2 ≤ F * Q := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1) ×ˢ Finset.range (n + 1))
      (fun x : ℕ × ℕ => Real.sqrt (hiddenWeight n k t r b x.1 x.2))
      (fun x : ℕ × ℕ => Real.sqrt (hiddenWeight n k t r b x.1 x.2) * edgeDefect n k t χ₁ χ₂ r b x.1 x.2)
    have h2 : ∀ x : ℕ × ℕ, Real.sqrt (hiddenWeight n k t r b x.1 x.2) ^ 2 = hiddenWeight n k t r b x.1 x.2 :=
      fun x => Real.sq_sqrt (hiddenWeight_nonneg ht0.le ht1.le hr _ _ _)
    simp only [mul_pow, h2, ← mul_assoc, ← sq] at h1
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at h1
    exact h1
  have hid := edge_identity hk t χ₁ χ₂ hr hb
  unfold edgeSquare
  rw [hid, div_le_iff₀ (by positivity)]
  have hσ : Real.sqrt (((b : ℝ) + 1) / ((n : ℝ) - 2 * r - b)) ^ 2 = ((b : ℝ) + 1) / ((n : ℝ) - 2 * r - b) :=
    Real.sq_sqrt (by positivity)
  set σ := Real.sqrt (((b : ℝ) + 1) / ((n : ℝ) - 2 * r - b))
  rw [← hσ]
  have h3 : (σ * P - w * E) ^ 2 ≤ 2 * (σ ^ 2 * P ^ 2) + 2 * (w ^ 2 * E ^ 2) := by
    nlinarith [sq_nonneg (σ * P + w * E)]
  have h4 : σ ^ 2 * P ^ 2 ≤ σ ^ 2 * Q * (F + F') := by
    calc
      _ ≤ σ ^ 2 * (F * Q) := mul_le_mul_of_nonneg_left hCS (sq_nonneg σ)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg σ) hQ0) hF'.le]
  have h5 : w ^ 2 * E ^ 2 ≤ w ^ 2 * E * (F + F') := by
    have h6 : E ^ 2 ≤ E * (F + F') := by nlinarith
    calc
      _ ≤ w ^ 2 * (E * (F + F')) := mul_le_mul_of_nonneg_left h6 (sq_nonneg w)
      _ = _ := by ring
  linarith

/-- **The completed square.** -/
theorem two_mul_dickeRatio_eq {n k : ℕ} (hk : k < n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * dickeRatio n k t ht0.le ht1.le = trialLinear n k t - trialQuadratic n k t +
      ∑ r ∈ Finset.range (n / 2 + 1), ∑ b ∈ Finset.range (n - 2 * r), edgeSquare n k t r b := by
  have hnk : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hk
    linarith
  have hlin : trialLinear n k t = ∑ r ∈ Finset.range (n / 2 + 1), ∑ b ∈ Finset.range (n - 2 * r),
      2 * blockTransition n k t r b * edgeTrial n k t r b := by
    unfold trialLinear hiddenMean
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : 2 * r ≤ n := by have := Finset.mem_range.mp hr; omega
    have hl : ((n - 2 * r : ℕ) : ℝ) = (n : ℝ) - 2 * r := by rw [Nat.cast_sub hr']; push_cast; ring
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hlast : ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), hiddenWeight n k t r (n - 2 * r) g h *
        ((((n - 2 * r : ℕ) : ℝ) + 1) * ((h : ℝ) / (g + 1)) *
          trialSlope n k t (n - 2 * r + 1) (2 * ((n - 2 * r : ℕ) : ℝ) + 1 - (n - 2 * r))) = 0 := by
      refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ => ?_
      rcases Nat.eq_zero_or_pos h with rfl | hh
      · simp
      · rw [hiddenWeight_eq_zero_of_lt_right (by omega), zero_mul]
    rw [hlast, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := Finset.mem_range.mp hb
    have hd : (0 : ℝ) < (n : ℝ) - 2 * r - b := by
      have : (b : ℝ) < ((n - 2 * r : ℕ) : ℝ) := by exact_mod_cast hb'
      rw [hl] at this; linarith
    have hroot : Real.sqrt (((b : ℝ) + 1) * (k + 1) / (((n : ℝ) - 2 * r - b) * (n - k))) *
        Real.sqrt (((n : ℝ) - 2 * r - b) * (b + 1)) = ((b : ℝ) + 1) * Real.sqrt (((k : ℝ) + 1) / (n - k)) := by
      rw [← Real.sqrt_mul (by positivity)]
      rw [show ((b : ℝ) + 1) * (k + 1) / (((n : ℝ) - 2 * r - b) * (n - k)) * (((n : ℝ) - 2 * r - b) * (b + 1)) =
        ((b : ℝ) + 1) ^ 2 * (((k : ℝ) + 1) / (n - k)) by field_simp, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    unfold blockTransition edgeTrial edgeSlope
    set A := Real.sqrt (((b : ℝ) + 1) * (k + 1) / (((n : ℝ) - 2 * r - b) * (n - k)))
    set A' := Real.sqrt (((n : ℝ) - 2 * r - b) * (b + 1))
    set S := trialSlope n k t (n - 2 * r + 1) (2 * b + 1 - (n - 2 * r))
    calc
      _ = 4 * (((b : ℝ) + 1) * Real.sqrt (((k : ℝ) + 1) / (n - k))) * S *
            ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
              hiddenWeight n k t r b g h * ((h : ℝ) / (g + 1)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
      _ = _ := by rw [← hroot]; ring
  have hquad : trialQuadratic n k t = ∑ r ∈ Finset.range (n / 2 + 1), ∑ b ∈ Finset.range (n - 2 * r),
      (blockBase n k t r b + blockBase n k t r (b + 1)) / 2 * edgeTrial n k t r b ^ 2 := by
    unfold trialQuadratic hiddenMean
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : 2 * r ≤ n := by have := Finset.mem_range.mp hr; omega
    have hl : ((n - 2 * r : ℕ) : ℝ) = (n : ℝ) - 2 * r := by rw [Nat.cast_sub hr']; push_cast; ring
    let u : ℕ → ℝ := fun b => 2 * (((n : ℝ) - 2 * r - b) * (b + 1) * edgeSlope n k t r b ^ 2)
    have hsq : ∀ b ∈ Finset.range (n - 2 * r), edgeTrial n k t r b ^ 2 = 2 * u b := by
      intro b hb
      have hb' := Finset.mem_range.mp hb
      have hd : (0 : ℝ) ≤ (n : ℝ) - 2 * r - b := by
        have : (b : ℝ) < ((n - 2 * r : ℕ) : ℝ) := by exact_mod_cast hb'
        rw [hl] at this; linarith
      unfold edgeTrial
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      simp only [u]; ring
    have hleft : ∀ b, ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), hiddenWeight n k t r b g h *
        (2 * (((n : ℝ) - 2 * r - b) * (b + 1) *
            trialSlope n k t (n - 2 * r + 1) (2 * b + 1 - (n - 2 * r)) ^ 2 +
          ((n : ℝ) - 2 * r - b + 1) * b *
            trialSlope n k t (n - 2 * r + 1) (2 * b - 1 - (n - 2 * r)) ^ 2)) =
        blockBase n k t r b * u b + blockBase n k t r b * (if b = 0 then 0 else u (b - 1)) := by
      intro b
      have hval : 2 * (((n : ℝ) - 2 * r - b) * (b + 1) *
            trialSlope n k t (n - 2 * r + 1) (2 * b + 1 - (n - 2 * r)) ^ 2 +
          ((n : ℝ) - 2 * r - b + 1) * b *
            trialSlope n k t (n - 2 * r + 1) (2 * b - 1 - (n - 2 * r)) ^ 2) =
          u b + (if b = 0 then 0 else u (b - 1)) := by
        cases b with
        | zero => simp [u, edgeSlope]
        | succ b =>
          simp only [u, edgeSlope, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
          push_cast
          rw [show (2 : ℝ) * (b + 1) - 1 - (n - 2 * r) = 2 * b + 1 - (n - 2 * r) by ring]
          ring
      rw [hval, ← mul_add]
      unfold blockBase
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun b _ => hleft b, Finset.sum_add_distrib, Finset.sum_range_succ,
      Finset.sum_range_succ' (fun b => blockBase n k t r b * (if b = 0 then 0 else u (b - 1)))]
    have htop : u (n - 2 * r) = 0 := by simp only [u]; rw [hl]; ring
    rw [htop, mul_zero, add_zero]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, mul_zero, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hsq b hb]; ring
  rw [dickeRatio_eq_blocks hk ht0 ht1, hlin, hquad, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : 2 * r ≤ n := by have := Finset.mem_range.mp hr; omega
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hF := blockBase_pos (k := k) ht0 ht1 hr' b
  have hF' := blockBase_pos (k := k) ht0 ht1 hr' (b + 1)
  unfold edgeSquare
  field_simp
  ring

theorem edgeSquare_nonneg {n k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {r : ℕ} (hr : 2 * r ≤ n) (b : ℕ) :
    0 ≤ edgeSquare n k t r b := by
  have h1 := blockBase_nonneg (k := k) ht0 ht1 hr b
  have h2 := blockBase_nonneg (k := k) ht0 ht1 hr (b + 1)
  unfold edgeSquare
  positivity

end DepolarizingCriterion
