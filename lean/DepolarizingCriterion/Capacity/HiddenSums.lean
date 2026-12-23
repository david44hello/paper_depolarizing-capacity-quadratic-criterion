-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.DickeWeights
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Exact sums over the hidden numbers of a spin block (Section 7)
-/

@[expose] public section

open scoped BigOperators

namespace DepolarizingCriterion

private theorem ascFactorial_mul_choose (b g : ℕ) : ∀ i : ℕ,
    b.choose g * (b + 1).ascFactorial i = (g + 1).ascFactorial i * (b + i).choose (g + i)
  | 0 => by simp
  | i + 1 => by
    have ih := ascFactorial_mul_choose b g i
    have h := Nat.add_one_mul_choose_eq (b + i) (g + i)
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, ← add_assoc, ← add_assoc]
    calc
      _ = (b + 1 + i) * (b.choose g * (b + 1).ascFactorial i) := by ring
      _ = (g + 1).ascFactorial i * ((b + i + 1) * (b + i).choose (g + i)) := by rw [ih]; ring
      _ = _ := by rw [h]; ring

private theorem sum_choose_mul_choose : ∀ (N G h : ℕ),
    ∑ m ∈ Finset.range (N + 1), m.choose G * (N - m).choose h = (N + 1).choose (G + h + 1)
  | 0, G, h => by
    rw [Finset.sum_range_one]
    cases G <;> cases h <;> simp [Nat.choose_eq_zero_of_lt]
  | N + 1, G, 0 => by
    have ih := sum_choose_mul_choose N G 0
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, mul_one, add_zero] at ih ⊢
    rw [ih, Nat.choose_succ_succ (N + 1) G, add_comm]
  | N + 1, G, h + 1 => by
    have ih := sum_choose_mul_choose N G h
    have ih' := sum_choose_mul_choose N G (h + 1)
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
    have hstep : ∀ m ∈ Finset.range (N + 1), m.choose G * (N + 1 - m).choose (h + 1) =
        m.choose G * (N - m).choose h + m.choose G * (N - m).choose (h + 1) := by
      intro m hm
      have hm' := Finset.mem_range.mp hm
      rw [show N + 1 - m = (N - m) + 1 by omega, Nat.choose_succ_succ, mul_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih, ih',
      show G + (h + 1) + 1 = (G + h + 1) + 1 by ring, Nat.choose_succ_succ (N + 1) (G + h + 1)]

/-- The sum over the levels `b` of a block, with a rising factorial of `b`. -/
theorem sum_choose_mul_choose_mul_ascFactorial (l g h i : ℕ) :
    ∑ b ∈ Finset.range (l + 1), b.choose g * (l - b).choose h * (b + 1).ascFactorial i =
      (g + 1).ascFactorial i * (l + 1 + i).choose (g + h + 1 + i) := by
  have h1 : ∀ b ∈ Finset.range (l + 1), b.choose g * (l - b).choose h * (b + 1).ascFactorial i =
      (g + 1).ascFactorial i * ((i + b).choose (g + i) * (i + l - (i + b)).choose h) := by
    intro b _
    rw [show i + l - (i + b) = l - b by omega, add_comm i b]
    calc
      _ = b.choose g * (b + 1).ascFactorial i * (l - b).choose h := by ring
      _ = _ := by rw [ascFactorial_mul_choose]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  have h2 := sum_choose_mul_choose (i + l) (g + i) h
  rw [show i + l + 1 = i + (l + 1) by ring, Finset.sum_range_add] at h2
  rw [Finset.sum_eq_zero (fun m hm => by
    rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hm; omega), zero_mul]), zero_add] at h2
  rw [h2]
  congr 1 <;> ring

private theorem choose_mul_descFactorial (k : ℕ) {g a : ℕ} (hag : a ≤ g) :
    k.choose g * g.descFactorial a = k.descFactorial a * (k - a).choose (g - a) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.choose_mul (n := k) hag
  calc
    _ = a.factorial * (k.choose g * g.choose a) := by ring
    _ = _ := by rw [h]; ring

/-- Moments of the hypergeometric weights: a falling factorial of `g`. -/
theorem sum_antidiagonal_choose_mul_descFactorial (k k' j a : ℕ) :
    ∑ x ∈ Finset.antidiagonal j, k.choose x.1 * k'.choose x.2 * x.1.descFactorial a =
      k.descFactorial a * if a ≤ j then (k + k' - a).choose (j - a) else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun g h => k.choose g * k'.choose h * g.descFactorial a) j]
  split_ifs with haj
  · rw [show j.succ = a + (j - a + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (fun g hg => by
        rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hg), mul_zero]), zero_add]
    have h1 : ∀ g ∈ Finset.range (j - a + 1), k.choose (a + g) * k'.choose (j - (a + g)) * (a + g).descFactorial a =
        k.descFactorial a * ((k - a).choose g * k'.choose (j - a - g)) := by
      intro g _
      have h := choose_mul_descFactorial k (Nat.le_add_right a g)
      rw [Nat.add_sub_cancel_left] at h
      rw [show j - (a + g) = j - a - g by omega]
      calc
        _ = k.choose (a + g) * (a + g).descFactorial a * k'.choose (j - a - g) := by ring
        _ = _ := by rw [h]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    rcases Nat.lt_or_ge k a with hk | hk
    · rw [Nat.descFactorial_of_lt hk, zero_mul, zero_mul]
    · congr 1
      rw [show k + k' - a = (k - a) + k' by omega, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun g h => (k - a).choose g * k'.choose h) (j - a)]
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun g hg => by
      rw [Nat.descFactorial_of_lt (by have := Finset.mem_range.mp hg; omega), mul_zero]

/-- A sum over a square of indices is a sum over antidiagonals. -/
theorem sum_square_eq_sum_antidiagonal {n l : ℕ} (hl : l ≤ n) (F : ℕ → ℕ → ℝ)
    (hF : ∀ g h, l < g + h → F g h = 0) :
    ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), F g h =
      ∑ j ∈ Finset.range (l + 1), ∑ x ∈ Finset.antidiagonal j, F x.1 x.2 := by
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 + x.2 ≤ l) (fun x _ hx => by
    by_contra hlt
    exact hx (hF x.1 x.2 (not_le.mp hlt)))]
  have hmaps : ∀ x ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun x : ℕ × ℕ => x.1 + x.2 ≤ l),
      x.1 + x.2 ∈ Finset.range (l + 1) := fun x hx =>
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hx).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr ?_ fun x _ => rfl
  ext x
  have hj' := Finset.mem_range.mp hj
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, h⟩

/-- The mean of a falling factorial of `g` under the hypergeometric weights. -/
theorem hypergeometric_mean {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n) (a : ℕ) :
    (∑ x ∈ Finset.antidiagonal j, (k.choose x.1 : ℝ) * ((n - k).choose x.2 : ℝ) * (x.1.descFactorial a : ℝ)) /
        (n.choose j : ℝ) = (k.descFactorial a : ℝ) * (j.descFactorial a : ℝ) / (n.descFactorial a : ℝ) := by
  have h := sum_antidiagonal_choose_mul_descFactorial k (n - k) j a
  have h' : (∑ x ∈ Finset.antidiagonal j, (k.choose x.1 : ℝ) * ((n - k).choose x.2 : ℝ) *
      (x.1.descFactorial a : ℝ)) = ((k.descFactorial a * if a ≤ j then (k + (n - k) - a).choose (j - a) else 0 : ℕ) : ℝ) := by
    rw [← h]; push_cast; rfl
  rw [h', Nat.add_sub_cancel' hk]
  have hpos : (0 : ℝ) < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  split_ifs with haj
  · have hpos' : (0 : ℝ) < (n.descFactorial a : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (fun h0 => by
        have := Nat.descFactorial_eq_zero_iff_lt.mp h0; omega)
    have h2 : (n.choose j : ℝ) * (j.descFactorial a : ℝ) = (n.descFactorial a : ℝ) * ((n - a).choose (j - a) : ℝ) := by
      exact_mod_cast choose_mul_descFactorial n haj
    rw [div_eq_div_iff hpos.ne' hpos'.ne']
    push_cast
    linear_combination -(k.descFactorial a : ℝ) * h2
  · rw [Nat.descFactorial_of_lt (not_le.mp haj)]
    simp

/-- The rising factorial of `g + 1` in terms of falling factorials of `g`. -/
theorem ascFactorial_eq_sum_descFactorial (g i : ℕ) :
    ((g + 1).ascFactorial i : ℝ) = ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) *
      ((i.factorial : ℝ) / a.factorial) * (g.descFactorial a : ℝ) := by
  have h : (g + 1).ascFactorial i = i.factorial * ∑ a ∈ Finset.range (i + 1), g.choose a * i.choose a := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => g.choose a * i.choose c) i]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
  rw [h]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  have : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  push_cast
  field_simp

/-- The sum over the levels of a block, for a factor `φ g h * (b + 1) ... (b + i)`. -/
theorem sum_hiddenWeight_eq_sum_antidiagonal {n k r : ℕ} (hr : 2 * r ≤ n) (t : ℝ) (i : ℕ) (φ : ℕ → ℕ → ℝ) :
    ∑ b ∈ Finset.range (n - 2 * r + 1), ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
        hiddenWeight n k t r b g h * (((b + 1).ascFactorial i : ℝ) * φ g h) =
      blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
        ∑ j ∈ Finset.range (n - 2 * r + 1),
          ((1 - t) / 2) ^ (n - 2 * r - j) * t ^ j * ((n - 2 * r + 1 + i).choose (j + 1 + i) : ℝ) *
            ((∑ x ∈ Finset.antidiagonal j, (k.choose x.1 : ℝ) * ((n - k).choose x.2 : ℝ) *
              (((x.1 + 1).ascFactorial i : ℝ) * φ x.1 x.2)) / (n.choose j : ℝ)) := by
  set l := n - 2 * r with hl
  rw [Finset.sum_comm]
  have h1 : ∀ g ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (l + 1), ∑ h ∈ Finset.range (n + 1),
      hiddenWeight n k t r b g h * (((b + 1).ascFactorial i : ℝ) * φ g h) =
      ∑ h ∈ Finset.range (n + 1), blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
        (((1 - t) / 2) ^ (l - (g + h)) * t ^ (g + h) * ((l + 1 + i).choose (g + h + 1 + i) : ℝ) *
          ((k.choose g : ℝ) * ((n - k).choose h : ℝ) * (((g + 1).ascFactorial i : ℝ) * φ g h) /
            (n.choose (g + h) : ℝ))) := by
    intro g _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    have h2 : ∑ b ∈ Finset.range (l + 1), (b.choose g : ℝ) * ((l - b).choose h : ℝ) *
        ((b + 1).ascFactorial i : ℝ) = ((g + 1).ascFactorial i : ℝ) * ((l + 1 + i).choose (g + h + 1 + i) : ℝ) := by
      exact_mod_cast sum_choose_mul_choose_mul_ascFactorial l g h i
    calc
      _ = ∑ b ∈ Finset.range (l + 1), blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
            (((1 - t) / 2) ^ (l - (g + h)) * t ^ (g + h) * ((k.choose g : ℝ) * ((n - k).choose h : ℝ) * φ g h /
              (n.choose (g + h) : ℝ))) *
            ((b.choose g : ℝ) * ((l - b).choose h : ℝ) * ((b + 1).ascFactorial i : ℝ)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          unfold hiddenWeight
          rw [← hl]
          ring
      _ = _ := by rw [← Finset.mul_sum, h2]; ring
  rw [Finset.sum_congr rfl h1, sum_square_eq_sum_antidiagonal (l := l) (by omega) _ (fun g h hgh => by
    rw [Nat.choose_eq_zero_of_lt (by omega : l + 1 + i < g + h + 1 + i)]; simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_antidiagonal.mp hx]

/-- The levels of the blocks with index `r`, weighted with `(b + 1) (b + 2) ... (b + i)`. -/
theorem sum_hiddenWeight_ascFactorial {n k r : ℕ} (hk : k ≤ n) (hr : 2 * r ≤ n) (t : ℝ) (i : ℕ) :
    ∑ b ∈ Finset.range (n - 2 * r + 1), ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
        hiddenWeight n k t r b g h * ((b + 1).ascFactorial i : ℝ) =
      blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
        ∑ j ∈ Finset.range (n - 2 * r + 1),
          ((1 - t) / 2) ^ (n - 2 * r - j) * t ^ j * ((n - 2 * r + 1 + i).choose (j + 1 + i) : ℝ) *
            ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * ((i.factorial : ℝ) / a.factorial) *
              (k.descFactorial a : ℝ) * (j.descFactorial a : ℝ) / (n.descFactorial a : ℝ) := by
  have h := sum_hiddenWeight_eq_sum_antidiagonal (k := k) hr t i (fun _ _ => 1)
  simp only [mul_one] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
  simp only [ascFactorial_eq_sum_descFactorial, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := hypergeometric_mean hk hj' a
  calc
    _ = (i.choose a : ℝ) * ((i.factorial : ℝ) / a.factorial) *
          ((∑ x ∈ Finset.antidiagonal j, (k.choose x.1 : ℝ) * ((n - k).choose x.2 : ℝ) *
            (x.1.descFactorial a : ℝ)) / (n.choose j : ℝ)) := by
        rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [h1]; ring

/-- The mean of `h` under the hypergeometric weights. -/
theorem hypergeometric_mean_right {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n) :
    (∑ x ∈ Finset.antidiagonal j, (k.choose x.1 : ℝ) * ((n - k).choose x.2 : ℝ) * (x.2 : ℝ)) /
        (n.choose j : ℝ) = (j : ℝ) * ((n : ℝ) - k) / n := by
  have h := hypergeometric_mean (k := n - k) (Nat.sub_le n k) hj 1
  rw [Nat.sub_sub_self hk] at h
  simp only [Nat.descFactorial_one] at h
  rw [Nat.cast_sub hk] at h
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  calc
    _ = (∑ x ∈ Finset.antidiagonal j, ((n - k).choose x.1 : ℝ) * (k.choose x.2 : ℝ) * (x.1 : ℝ)) /
          (n.choose j : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [h]; ring

/-- The mean of `g h` under the hypergeometric weights. -/
theorem hypergeometric_mean_mul {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n) (hn : 1 < n) :
    (∑ x ∈ Finset.antidiagonal j, (k.choose x.1 : ℝ) * ((n - k).choose x.2 : ℝ) * ((x.1 : ℝ) * x.2)) /
        (n.choose j : ℝ) = (j : ℝ) * ((j : ℝ) - 1) * k * ((n : ℝ) - k) / (n * ((n : ℝ) - 1)) := by
  have h1 := hypergeometric_mean hk hj 1
  have h2 := hypergeometric_mean hk hj 2
  have hdesc : ∀ x : ℕ, (x.descFactorial 2 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) := by
    intro x
    cases x with
    | zero => simp [Nat.descFactorial]
    | succ x => simp [Nat.descFactorial]; ring
  simp only [Nat.descFactorial_one, hdesc] at h1 h2
  have hn0 : (n : ℝ) ≠ 0 := by have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                               exact this.ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  calc
    _ = ((j : ℝ) - 1) * ((∑ x ∈ Finset.antidiagonal j, (k.choose x.1 : ℝ) * ((n - k).choose x.2 : ℝ) *
            (x.1 : ℝ)) / (n.choose j : ℝ)) -
          (∑ x ∈ Finset.antidiagonal j, (k.choose x.1 : ℝ) * ((n - k).choose x.2 : ℝ) *
            ((x.1 : ℝ) * ((x.1 : ℝ) - 1))) / (n.choose j : ℝ) := by
        rw [← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : (x.2 : ℝ) = (j : ℝ) - x.1 := by
          rw [← Finset.mem_antidiagonal.mp hx]; push_cast; ring
        rw [hx']; ring
    _ = _ := by rw [h1, h2]; field_simp; ring

/-- The same sum with the factor `h / (g + 1)` of the transition entry, first moment. -/
theorem sum_hiddenWeight_transition_one {n k r : ℕ} (hk : k ≤ n) (hr : 2 * r ≤ n) (hn : 0 < n) (t : ℝ) :
    ∑ b ∈ Finset.range (n - 2 * r + 1), ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
        hiddenWeight n k t r b g h * (((b : ℝ) + 1) * (h / (g + 1))) =
      blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
        ∑ j ∈ Finset.range (n - 2 * r + 1),
          ((1 - t) / 2) ^ (n - 2 * r - j) * t ^ j * ((n - 2 * r + 2).choose (j + 2) : ℝ) *
            ((j : ℝ) * ((n : ℝ) - k) / n) := by
  have h := sum_hiddenWeight_eq_sum_antidiagonal (k := k) hr t 1 (fun g h => (h : ℝ) / (g + 1))
  have hasc : ∀ x : ℕ, ((x + 1).ascFactorial 1 : ℝ) = (x : ℝ) + 1 := by
    intro x; simp [Nat.ascFactorial]
  simp only [hasc] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
  rw [← hypergeometric_mean_right hk hj']
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have : (x.1 : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The same sum with the factor `h / (g + 1)` of the transition entry, second moment. -/
theorem sum_hiddenWeight_transition_two {n k r : ℕ} (hk : k ≤ n) (hr : 2 * r ≤ n) (hn : 1 < n) (t : ℝ) :
    ∑ b ∈ Finset.range (n - 2 * r + 1), ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
        hiddenWeight n k t r b g h * (((b : ℝ) + 1) * ((b : ℝ) + 2) * (h / (g + 1))) =
      blockMult n r * ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
        ∑ j ∈ Finset.range (n - 2 * r + 1),
          ((1 - t) / 2) ^ (n - 2 * r - j) * t ^ j * ((n - 2 * r + 3).choose (j + 3) : ℝ) *
            ((j : ℝ) * ((j : ℝ) - 1) * k * ((n : ℝ) - k) / (n * ((n : ℝ) - 1)) +
              2 * (j * ((n : ℝ) - k) / n)) := by
  have h := sum_hiddenWeight_eq_sum_antidiagonal (k := k) hr t 2 (fun g h => (h : ℝ) / (g + 1))
  have hasc : ∀ x : ℕ, ((x + 1).ascFactorial 2 : ℝ) = ((x : ℝ) + 1) * ((x : ℝ) + 2) := by
    intro x; simp [Nat.ascFactorial]; ring
  simp only [hasc] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
  rw [← hypergeometric_mean_right hk hj', ← hypergeometric_mean_mul hk hj' hn, ← mul_div_assoc, ← add_div,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have : (x.1 : ℝ) + 1 ≠ 0 := by positivity
  field_simp

end DepolarizingCriterion
