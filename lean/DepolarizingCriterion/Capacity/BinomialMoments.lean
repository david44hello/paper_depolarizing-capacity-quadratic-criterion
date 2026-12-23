-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.HiddenSums
public import DepolarizingCriterion.Capacity.HiddenTails

/-!
# Moments of binomial weights (Section 7)
-/

@[expose] public section

open scoped BigOperators

namespace DepolarizingCriterion

/-- The falling factorial `x (x - 1) ... (x - a + 1)` of a real number. -/
def fallR (a : ℕ) (x : ℝ) : ℝ := ∏ s ∈ Finset.range a, (x - s)

theorem fallR_natCast (a j : ℕ) : fallR a (j : ℝ) = (j.descFactorial a : ℝ) := by
  induction a with
  | zero => simp [fallR]
  | succ a ih =>
    have h1 : fallR (a + 1) (j : ℝ) = fallR a (j : ℝ) * ((j : ℝ) - a) := by
      unfold fallR; rw [Finset.prod_range_succ]
    rw [h1, ih, Nat.descFactorial_succ]
    rcases Nat.lt_or_ge j a with h | h
    · rw [Nat.descFactorial_of_lt h]; simp
    · rw [Nat.cast_mul, Nat.cast_sub h]; ring

/-- The sum of `C(M, J) x^J y^(M - J) φ J`. -/
def binomialSum (M : ℕ) (x y : ℝ) (φ : ℕ → ℝ) : ℝ :=
  ∑ J ∈ Finset.range (M + 1), (M.choose J : ℝ) * x ^ J * y ^ (M - J) * φ J

theorem binomialSum_congr {M : ℕ} {x y : ℝ} {φ ψ : ℕ → ℝ} (h : ∀ J, φ J = ψ J) :
    binomialSum M x y φ = binomialSum M x y ψ := by
  unfold binomialSum; exact Finset.sum_congr rfl fun J _ => by rw [h]

theorem binomialSum_add (M : ℕ) (x y : ℝ) (φ ψ : ℕ → ℝ) :
    binomialSum M x y (fun J => φ J + ψ J) = binomialSum M x y φ + binomialSum M x y ψ := by
  unfold binomialSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun J _ => by ring

theorem binomialSum_mul_left (M : ℕ) (x y c : ℝ) (φ : ℕ → ℝ) :
    binomialSum M x y (fun J => c * φ J) = c * binomialSum M x y φ := by
  unfold binomialSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun J _ => by ring

theorem binomialSum_sum {κ : Type*} (M : ℕ) (x y : ℝ) (s : Finset κ) (φ : κ → ℕ → ℝ) :
    binomialSum M x y (fun J => ∑ i ∈ s, φ i J) = ∑ i ∈ s, binomialSum M x y (φ i) := by
  unfold binomialSum
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- The factorial moments of the binomial weights. -/
theorem binomialSum_fallR {M c : ℕ} (hc : c ≤ M) (x y : ℝ) :
    binomialSum M x y (fun J => fallR c (J : ℝ)) = fallR c (M : ℝ) * x ^ c * (x + y) ^ (M - c) := by
  unfold binomialSum
  simp only [fallR_natCast]
  rw [show M + 1 = c + (M - c + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun J hJ => by
      rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hJ)]; simp), zero_add, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h : M.choose (c + J) * (c + J).descFactorial c = M.descFactorial c * (M - c).choose J := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    have h1 := Nat.choose_mul (n := M) (Nat.le_add_right c J)
    rw [Nat.add_sub_cancel_left] at h1
    calc
      _ = c.factorial * (M.choose (c + J) * (c + J).choose c) := by ring
      _ = _ := by rw [h1]; ring
  have h' : (M.choose (c + J) : ℝ) * ((c + J).descFactorial c : ℝ) =
      (M.descFactorial c : ℝ) * ((M - c).choose J : ℝ) := by exact_mod_cast h
  rw [show M - (c + J) = M - c - J by omega, pow_add]
  linear_combination (x ^ c * x ^ J * y ^ (M - c - J)) * h'

/-! ### The law of the block index

With `N = n + 1`, `q = (1 - t) / 2` and `p = (1 + t) / 2` the block index `r` has binomial weights, up to the
factor `L / (N t)`, `L = N - 2 r`. -/

/-- The binomial weight `C(n + 1, r) q^r p^(n + 1 - r)`. -/
noncomputable def indexWeight (n : ℕ) (t : ℝ) (r : ℕ) : ℝ :=
  ((n + 1).choose r : ℝ) * ((1 - t) / 2) ^ r * ((1 + t) / 2) ^ (n + 1 - r)

/-- The moment of `L = n + 1 - 2 r` of order `s` under the binomial weights. -/
noncomputable def levelMoment (n : ℕ) (t : ℝ) (s : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (n + 2), indexWeight n t r * ((n : ℝ) + 1 - 2 * r) ^ s

private theorem levelMoment_eq (n : ℕ) (t : ℝ) (s : ℕ) :
    levelMoment n t s = binomialSum (n + 1) ((1 - t) / 2) ((1 + t) / 2) (fun r => ((n : ℝ) + 1 - 2 * r) ^ s) := rfl

theorem indexWeight_fallR {n c : ℕ} (hc : c ≤ n + 1) (t : ℝ) :
    binomialSum (n + 1) ((1 - t) / 2) ((1 + t) / 2) (fun r => fallR c (r : ℝ)) =
      fallR c ((n : ℝ) + 1) * ((1 - t) / 2) ^ c := by
  rw [binomialSum_fallR hc, show (1 - t) / 2 + (1 + t) / 2 = 1 by ring, one_pow, mul_one]
  push_cast; rfl

/-- The first six moments of `L`. -/
theorem levelMoment_values {n : ℕ} (hn : 4 ≤ n) (t : ℝ) :
    levelMoment n t 0 = 1 ∧ levelMoment n t 1 = ((n : ℝ) + 1) * t ∧
    levelMoment n t 2 = ((n : ℝ) + 1) ^ 2 * t ^ 2 + ((n : ℝ) + 1) * (1 - t ^ 2) ∧
    levelMoment n t 3 = ((n : ℝ) + 1) ^ 3 * t ^ 3 + 3 * ((n : ℝ) + 1) ^ 2 * t * (1 - t ^ 2) -
      2 * ((n : ℝ) + 1) * t * (1 - t ^ 2) ∧
    levelMoment n t 4 = ((n : ℝ) + 1) ^ 4 * t ^ 4 + 6 * ((n : ℝ) + 1) ^ 3 * t ^ 2 * (1 - t ^ 2) +
      ((n : ℝ) + 1) ^ 2 * (1 - t ^ 2) * (3 - 11 * t ^ 2) - 2 * ((n : ℝ) + 1) * (1 - t ^ 2) * (1 - 3 * t ^ 2) ∧
    levelMoment n t 5 = ((n : ℝ) + 1) ^ 5 * t ^ 5 + 10 * ((n : ℝ) + 1) ^ 4 * t ^ 3 * (1 - t ^ 2) +
      5 * ((n : ℝ) + 1) ^ 3 * t * (1 - t ^ 2) * (3 - 7 * t ^ 2) -
      10 * ((n : ℝ) + 1) ^ 2 * t * (1 - t ^ 2) * (3 - 5 * t ^ 2) +
      8 * ((n : ℝ) + 1) * t * (1 - t ^ 2) * (2 - 3 * t ^ 2) := by
  have h0 := indexWeight_fallR (n := n) (c := 0) (by omega) t
  have h1 := indexWeight_fallR (n := n) (c := 1) (by omega) t
  have h2 := indexWeight_fallR (n := n) (c := 2) (by omega) t
  have h3 := indexWeight_fallR (n := n) (c := 3) (by omega) t
  have h4 := indexWeight_fallR (n := n) (c := 4) (by omega) t
  have h5 := indexWeight_fallR (n := n) (c := 5) (by omega) t
  have key : ∀ (φ : ℕ → ℝ) (d0 d1 d2 d3 d4 d5 : ℝ),
      (∀ r : ℕ, φ r = d0 * fallR 0 (r : ℝ) + d1 * fallR 1 (r : ℝ) + d2 * fallR 2 (r : ℝ) + d3 * fallR 3 (r : ℝ) +
        d4 * fallR 4 (r : ℝ) + d5 * fallR 5 (r : ℝ)) →
      binomialSum (n + 1) ((1 - t) / 2) ((1 + t) / 2) φ =
        d0 * fallR 0 ((n : ℝ) + 1) + d1 * (fallR 1 ((n : ℝ) + 1) * ((1 - t) / 2)) +
          d2 * (fallR 2 ((n : ℝ) + 1) * ((1 - t) / 2) ^ 2) + d3 * (fallR 3 ((n : ℝ) + 1) * ((1 - t) / 2) ^ 3) +
          d4 * (fallR 4 ((n : ℝ) + 1) * ((1 - t) / 2) ^ 4) + d5 * (fallR 5 ((n : ℝ) + 1) * ((1 - t) / 2) ^ 5) := by
    intro φ d0 d1 d2 d3 d4 d5 hφ
    rw [binomialSum_congr hφ, binomialSum_add, binomialSum_add, binomialSum_add, binomialSum_add, binomialSum_add,
      binomialSum_mul_left, binomialSum_mul_left, binomialSum_mul_left, binomialSum_mul_left, binomialSum_mul_left,
      binomialSum_mul_left, h0, h1, h2, h3, h4, h5]
    ring
  set N : ℝ := (n : ℝ) + 1 with hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [levelMoment_eq, key _ 1 0 0 0 0 0 (fun r => by simp [fallR])]
    simp [fallR]
  · rw [levelMoment_eq, key _ N (-2) 0 0 0 0 (fun r => by simp [fallR]; ring)]
    simp [fallR, Finset.prod_range_succ]; ring
  · rw [levelMoment_eq, key _ (N ^ 2) (-4 * N + 4) 4 0 0 0 (fun r => by
      simp [fallR, Finset.prod_range_succ]; ring)]
    simp [fallR, Finset.prod_range_succ]; ring
  · rw [levelMoment_eq, key _ (N ^ 3) (-6 * N ^ 2 + 12 * N - 8) (12 * N - 24) (-8) 0 0 (fun r => by
      simp [fallR, Finset.prod_range_succ]; ring)]
    simp [fallR, Finset.prod_range_succ]; ring
  · rw [levelMoment_eq, key _ (N ^ 4) (-8 * N ^ 3 + 24 * N ^ 2 - 32 * N + 16) (24 * N ^ 2 - 96 * N + 112)
      (-32 * N + 96) 16 0 (fun r => by simp [fallR, Finset.prod_range_succ]; ring)]
    simp [fallR, Finset.prod_range_succ]; ring
  · rw [levelMoment_eq, key _ (N ^ 5) (-10 * N ^ 4 + 40 * N ^ 3 - 80 * N ^ 2 + 80 * N - 32)
      (40 * N ^ 3 - 240 * N ^ 2 + 560 * N - 480) (-80 * N ^ 2 + 480 * N - 800) (80 * N - 320) (-32)
      (fun r => by simp [fallR, Finset.prod_range_succ]; ring)]
    simp [fallR, Finset.prod_range_succ]; ring

end DepolarizingCriterion
