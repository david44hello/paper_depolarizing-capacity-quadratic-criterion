-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.BinomialMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic

/-!
# Tails and the inverse moment of the block index (Section 7)
-/

@[expose] public section

open Filter Asymptotics Topology
open scoped BigOperators

namespace DepolarizingCriterion

/-- The small half of a binomial law with success probability above 1/2 is exponentially small. -/
theorem sum_low_half_le {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ r ∈ Finset.range (n / 2 + 1), (n.choose r : ℝ) * ((1 + t) / 2) ^ r * ((1 - t) / 2) ^ (n - r) ≤
      ((n : ℝ) + 1) * Real.exp (-(n * t ^ 2 / 16)) := by
  have hterm : ∀ r ∈ Finset.range (n / 2 + 1),
      (n.choose r : ℝ) * ((1 + t) / 2) ^ r * ((1 - t) / 2) ^ (n - r) ≤
        Real.exp (-((n : ℝ) * t ^ 2 / 16)) := by
    intro r hr
    have hrhalf : 2 * r ≤ n := by
      have hr' := Finset.mem_range.mp hr
      omega
    have hrn : r ≤ n := by omega
    have hrR : 2 * (r : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hrhalf
    have hdev :
        t / 2 * (n : ℝ) ≤ |(r : ℝ) - (n : ℝ) * ((1 + t) / 2)| := by
      calc
        t / 2 * (n : ℝ) ≤ -((r : ℝ) - (n : ℝ) * ((1 + t) / 2)) := by
          nlinarith
        _ ≤ _ := neg_le_abs _
    have h := binomial_term_le_exp
      (N := n) (i := r) (n := n) (x := (1 + t) / 2) (η := t / 2)
      hrn (le_refl n) (by linarith) (by linarith)
      (by linarith) (by linarith) hdev
    have hcomp : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
    have hexp :
        -((n : ℝ) * (t / 2) ^ 2 / 4) = -((n : ℝ) * t ^ 2 / 16) := by
      ring
    simpa only [hcomp, hexp] using h
  calc
    _ ≤ ∑ _r ∈ Finset.range (n / 2 + 1),
        Real.exp (-((n : ℝ) * t ^ 2 / 16)) :=
      Finset.sum_le_sum hterm
    _ = ((n / 2 + 1 : ℕ) : ℝ) * Real.exp (-((n : ℝ) * t ^ 2 / 16)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * Real.exp (-((n : ℝ) * t ^ 2 / 16)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have hcount : n / 2 + 1 ≤ n + 1 := by omega
      exact_mod_cast hcount

/-- The index weights beyond the middle are exponentially small. -/
theorem indexWeight_le_of_middle_lt {n r : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr : n < 2 * r)
    (hrn : r ≤ n + 1) : indexWeight n t r ≤ Real.exp (-(n * t ^ 2 / 16)) := by
  have hnr : (n : ℝ) + 1 ≤ 2 * (r : ℝ) := by
    have hnrNat : n + 1 ≤ 2 * r := by omega
    exact_mod_cast hnrNat
  have hdev :
      t / 2 * ((n + 1 : ℕ) : ℝ) ≤
        |(r : ℝ) - ((n + 1 : ℕ) : ℝ) * ((1 - t) / 2)| := by
    simp only [Nat.cast_add, Nat.cast_one]
    calc
      t / 2 * ((n : ℝ) + 1) ≤
          (r : ℝ) - ((n : ℝ) + 1) * ((1 - t) / 2) := by
        nlinarith
      _ ≤ _ := le_abs_self _
  have h := binomial_term_le_exp
    (N := n + 1) (i := r) (n := n + 1) (x := (1 - t) / 2) (η := t / 2)
    hrn (le_refl (n + 1)) (by linarith) (by linarith)
    (by linarith) (by linarith) hdev
  have hcomp : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
  have hexp :
      -(((n + 1 : ℕ) : ℝ) * (t / 2) ^ 2 / 4) =
        -(((n : ℝ) + 1) * t ^ 2 / 16) := by
    push_cast
    ring
  have hweight :
      indexWeight n t r ≤ Real.exp (-(((n : ℝ) + 1) * t ^ 2 / 16)) := by
    simpa only [indexWeight, hcomp, hexp] using h
  refine hweight.trans (Real.exp_le_exp.mpr ?_)
  nlinarith [sq_nonneg t]

/-- The moments of `L = n + 1 - 2 r` over the indices `r ≤ n / 2` differ from the full moments by an exponentially
small number. -/
theorem abs_sum_index_sub_levelMoment_le {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : ℕ) :
    |(∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r * ((n : ℝ) + 1 - 2 * r) ^ s) - levelMoment n t s| ≤
      ((n : ℝ) + 2) ^ (s + 1) * Real.exp (-(n * t ^ 2 / 16)) := by
  classical
  let A : Finset ℕ := Finset.range (n / 2 + 1)
  let B : Finset ℕ := Finset.range (n + 2)
  let f : ℕ → ℝ := fun r => indexWeight n t r * ((n : ℝ) + 1 - 2 * r) ^ s
  have hAB : A ⊆ B := by
    intro r hr
    have hr' : r < n / 2 + 1 := Finset.mem_range.mp hr
    exact Finset.mem_range.mpr (by omega)
  have hlow :
      (∑ r ∈ A, f r) = ∑ r ∈ B, if r ∈ A then f r else 0 := by
    calc
      _ = ∑ r ∈ A, if r ∈ A then f r else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp only [if_pos hr]
      _ = _ := by
        apply Finset.sum_subset hAB
        intro r _ hrA
        simp only [if_neg hrA]
  have hdiff :
      ((∑ r ∈ Finset.range (n / 2 + 1),
          indexWeight n t r * ((n : ℝ) + 1 - 2 * r) ^ s) - levelMoment n t s) =
        ∑ r ∈ B, ((if r ∈ A then f r else 0) - f r) := by
    change (∑ r ∈ A, f r) - (∑ r ∈ B, f r) = _
    rw [hlow, Finset.sum_sub_distrib]
  have hterm : ∀ r ∈ B,
      |(if r ∈ A then f r else 0) - f r| ≤
        ((n : ℝ) + 2) ^ s * Real.exp (-((n : ℝ) * t ^ 2 / 16)) := by
    intro r hrB
    by_cases hrA : r ∈ A
    · simp only [if_pos hrA, sub_self, abs_zero]
      positivity
    · rw [if_neg hrA, zero_sub, abs_neg]
      have hrn : r ≤ n + 1 := by
        have hr' : r < n + 2 := Finset.mem_range.mp hrB
        omega
      have hr : n < 2 * r := by
        have hr' : ¬ r < n / 2 + 1 := by
          simpa only [A, Finset.mem_range] using hrA
        omega
      have hw := indexWeight_le_of_middle_lt ht0 ht1 hr hrn
      have hw0 : 0 ≤ indexWeight n t r := by
        have hp : 0 ≤ (1 + t) / 2 := by linarith
        have hq : 0 ≤ (1 - t) / 2 := by linarith
        unfold indexWeight
        exact mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))
          (pow_nonneg hp _)
      have hrR : (r : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast hrn
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hL : |(n : ℝ) + 1 - 2 * r| ≤ (n : ℝ) + 2 := by
        apply abs_le.mpr
        constructor <;> linarith
      have hLp :
          |((n : ℝ) + 1 - 2 * r) ^ s| ≤ ((n : ℝ) + 2) ^ s := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hL s
      calc
        |f r| = indexWeight n t r * |((n : ℝ) + 1 - 2 * r) ^ s| := by
          dsimp only [f]
          rw [abs_mul, abs_of_nonneg hw0]
        _ ≤ Real.exp (-((n : ℝ) * t ^ 2 / 16)) * ((n : ℝ) + 2) ^ s :=
          mul_le_mul hw hLp (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := mul_comm _ _
  calc
    _ = |∑ r ∈ B, ((if r ∈ A then f r else 0) - f r)| :=
      congrArg (fun x : ℝ => |x|) hdiff
    _ ≤ ∑ r ∈ B, |(if r ∈ A then f r else 0) - f r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ B,
        (((n : ℝ) + 2) ^ s * Real.exp (-((n : ℝ) * t ^ 2 / 16))) :=
      Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 2) ^ (s + 1) * Real.exp (-((n : ℝ) * t ^ 2 / 16)) := by
      simp only [B, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_ofNat]
      rw [pow_succ]
      ring

private theorem index_central_moments {n : ℕ} (hn : 4 ≤ n) (t : ℝ) :
    (∑ r ∈ Finset.range (n + 2),
      indexWeight n t r *
        (((n : ℝ) + 1 - 2 * r) - ((n : ℝ) + 1) * t)) = 0 ∧
    (∑ r ∈ Finset.range (n + 2),
      indexWeight n t r *
        (((n : ℝ) + 1 - 2 * r) - ((n : ℝ) + 1) * t) ^ 2) =
      ((n : ℝ) + 1) * (1 - t ^ 2) ∧
    (∑ r ∈ Finset.range (n + 2),
      indexWeight n t r *
        (((n : ℝ) + 1 - 2 * r) - ((n : ℝ) + 1) * t) ^ 4) =
      3 * ((n : ℝ) + 1) ^ 2 * (1 - t ^ 2) ^ 2 +
        ((n : ℝ) + 1) * (1 - t ^ 2) * (6 * t ^ 2 - 2) := by
  rcases levelMoment_values hn t with ⟨h0, h1, h2, h3, h4, h5⟩
  constructor
  · calc
      _ = levelMoment n t 1 -
          (((n : ℝ) + 1) * t) * levelMoment n t 0 := by
        simp only [levelMoment, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        ring
      _ = 0 := by rw [h0, h1]; ring
  constructor
  · calc
      _ = levelMoment n t 2 -
          2 * (((n : ℝ) + 1) * t) * levelMoment n t 1 +
          (((n : ℝ) + 1) * t) ^ 2 * levelMoment n t 0 := by
        simp only [levelMoment, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        ring
      _ = ((n : ℝ) + 1) * (1 - t ^ 2) := by
        rw [h0, h1, h2]
        ring
  · calc
      _ = levelMoment n t 4 -
          4 * (((n : ℝ) + 1) * t) * levelMoment n t 3 +
          6 * (((n : ℝ) + 1) * t) ^ 2 * levelMoment n t 2 -
          4 * (((n : ℝ) + 1) * t) ^ 3 * levelMoment n t 1 +
          (((n : ℝ) + 1) * t) ^ 4 * levelMoment n t 0 := by
        simp only [levelMoment, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        ring
      _ = 3 * ((n : ℝ) + 1) ^ 2 * (1 - t ^ 2) ^ 2 +
          ((n : ℝ) + 1) * (1 - t ^ 2) * (6 * t ^ 2 - 2) := by
        rw [h0, h1, h2, h3, h4]
        ring

/-- A fourth-order bound also controls the cutoff at nonpositive levels. -/
private theorem inverse_linear_error_bound {c L : ℝ} (hc : 0 < c)
    (hL : 1 ≤ L ∨ L ≤ 0) :
    |(if 1 ≤ L then 1 / L else 0) - (1 / c - (L - c) / c ^ 2)| ≤
      2 * (L - c) ^ 2 / c ^ 3 + (L - c) ^ 4 / c ^ 4 := by
  by_cases h1 : 1 ≤ L
  · have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one h1
    have hid :
        1 / L - (1 / c - (L - c) / c ^ 2) =
          (L - c) ^ 2 / (c ^ 2 * L) := by
      field_simp [ne_of_gt hc, ne_of_gt hL0] <;> ring
    rw [if_pos h1, hid, abs_of_nonneg (by positivity)]
    have hright :
        2 * (L - c) ^ 2 / c ^ 3 + (L - c) ^ 4 / c ^ 4 =
          (2 * (L - c) ^ 2 * c + (L - c) ^ 4) / c ^ 4 := by
      field_simp [ne_of_gt hc] <;> ring
    rw [hright]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hbase : c ^ 2 ≤ 2 * c * L + (L - c) ^ 2 * L := by
      have hpos := mul_nonneg (sq_nonneg (L - c)) (sub_nonneg.mpr h1)
      nlinarith [sq_nonneg L]
    have hmain := mul_le_mul_of_nonneg_left hbase
      (mul_nonneg (sq_nonneg (L - c)) (sq_nonneg c))
    nlinarith only [hmain]
  · have hL0 : L ≤ 0 := hL.resolve_left h1
    have hid :
        1 / c - (L - c) / c ^ 2 = (2 * c - L) / c ^ 2 := by
      field_simp [ne_of_gt hc] <;> ring
    have hp : 0 ≤ (2 * c - L) / c ^ 2 := by
      apply div_nonneg
      · linarith
      · positivity
    rw [if_neg h1, zero_sub, abs_neg, hid, abs_of_nonneg hp]
    calc
      _ ≤ 2 * (L - c) ^ 2 / c ^ 3 := by
        apply (div_le_div_iff₀ (pow_pos hc 2) (pow_pos hc 3)).2
        have hsign : 0 ≤ 2 * L ^ 2 - 3 * c * L := by
          have hprod := mul_nonpos_of_nonneg_of_nonpos hc.le hL0
          nlinarith [sq_nonneg L]
        have hmul := mul_nonneg (sq_nonneg c) hsign
        nlinarith only [hmul]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- The fourth centered moment gives a uniform inverse-moment estimate without
needing an asymptotic estimate for an exponential remainder. -/
private theorem inverse_index_bound {n : ℕ} {t : ℝ}
    (hn : 4 ≤ n) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |(∑ r ∈ Finset.range (n / 2 + 1),
        indexWeight n t r / ((n : ℝ) + 1 - 2 * r)) -
      1 / (((n : ℝ) + 1) * t)| ≤
      (2 / t ^ 3 + 7 / t ^ 4) / ((n : ℝ) + 1) ^ 2 := by
  classical
  let N : ℝ := (n : ℝ) + 1
  let c : ℝ := N * t
  let L : ℕ → ℝ := fun r => N - 2 * r
  let A : Finset ℕ := Finset.range (n / 2 + 1)
  let B : Finset ℕ := Finset.range (n + 2)
  let u : ℕ → ℝ := fun r => if r ∈ A then 1 / L r else 0
  have hN1 : 1 ≤ N := by
    dsimp only [N]
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hc : 0 < c := mul_pos hN0 ht0
  have hw : ∀ r, 0 ≤ indexWeight n t r := by
    intro r
    have hp : 0 ≤ (1 + t) / 2 := by linarith
    have hq : 0 ≤ (1 - t) / 2 := by linarith
    unfold indexWeight
    exact mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))
      (pow_nonneg hp _)
  have hAB : A ⊆ B := by
    intro r hr
    have hr' : r < n / 2 + 1 := Finset.mem_range.mp hr
    exact Finset.mem_range.mpr (by omega)
  have hlowL : ∀ r ∈ A, 1 ≤ L r := by
    intro r hr
    have hnat : 2 * r ≤ n := by
      have hr' := Finset.mem_range.mp hr
      omega
    have hreal : 2 * (r : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hnat
    dsimp only [L, N]
    linarith
  have hhighL : ∀ r, r ∉ A → L r ≤ 0 := by
    intro r hr
    have hr' : ¬ r < n / 2 + 1 := by
      simpa only [A, Finset.mem_range] using hr
    have hnat : n + 1 ≤ 2 * r := by omega
    have hreal : (n : ℝ) + 1 ≤ 2 * (r : ℝ) := by
      exact_mod_cast hnat
    dsimp only [L, N]
    linarith
  have hlow :
      (∑ r ∈ A, indexWeight n t r / L r) =
        ∑ r ∈ B, indexWeight n t r * u r := by
    calc
      _ = ∑ r ∈ A, indexWeight n t r * u r := by
        apply Finset.sum_congr rfl
        intro r hr
        simp only [u, if_pos hr, div_eq_mul_inv, one_mul]
      _ = _ := by
        apply Finset.sum_subset hAB
        intro r hrB hrA
        simp only [u, if_neg hrA, mul_zero]
  have hmass : (∑ r ∈ B, indexWeight n t r) = 1 := by
    simpa only [B, levelMoment, pow_zero, mul_one] using
      (levelMoment_values hn t).1
  have hm := index_central_moments hn t
  have hfirst :
      (∑ r ∈ B, indexWeight n t r * (L r - c)) = 0 := by
    simpa only [B, L, c, N] using hm.1
  have hsecond :
      (∑ r ∈ B, indexWeight n t r * (L r - c) ^ 2) =
        N * (1 - t ^ 2) := by
    simpa only [B, L, c, N] using hm.2.1
  have hfourth :
      (∑ r ∈ B, indexWeight n t r * (L r - c) ^ 4) =
        3 * N ^ 2 * (1 - t ^ 2) ^ 2 +
          N * (1 - t ^ 2) * (6 * t ^ 2 - 2) := by
    simpa only [B, L, c, N] using hm.2.2
  have hsecond_le :
      (∑ r ∈ B, indexWeight n t r * (L r - c) ^ 2) ≤ N := by
    rw [hsecond]
    nlinarith [mul_nonneg hN0.le (sq_nonneg t)]
  have hv0 : 0 ≤ 1 - t ^ 2 := by
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht1)]
  have hv1 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
  have hv2 : (1 - t ^ 2) ^ 2 ≤ 1 := by nlinarith
  have hfourth_le :
      (∑ r ∈ B, indexWeight n t r * (L r - c) ^ 4) ≤ 7 * N ^ 2 := by
    rw [hfourth]
    have hpart1 : 3 * N ^ 2 * (1 - t ^ 2) ^ 2 ≤ 3 * N ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hv2
        (show 0 ≤ 3 * N ^ 2 by positivity)
      simpa only [mul_one] using h
    have hpart2 : N * (1 - t ^ 2) * (6 * t ^ 2 - 2) ≤ 4 * N := by
      calc
        _ ≤ N * (1 - t ^ 2) * 4 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hv0]) (mul_nonneg hN0.le hv0)
        _ ≤ 4 * N := by
          have h := mul_le_mul_of_nonneg_left hv1 hN0.le
          nlinarith
    have hNsq : N ≤ N ^ 2 := by nlinarith
    nlinarith
  have hsumlin :
      (∑ r ∈ B,
        indexWeight n t r * (1 / c - (L r - c) / c ^ 2)) = 1 / c := by
    calc
      _ = (∑ r ∈ B, indexWeight n t r) / c -
          (∑ r ∈ B, indexWeight n t r * (L r - c)) / c ^ 2 := by
        simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        ring
      _ = 1 / c := by rw [hmass, hfirst]; ring
  have hterm : ∀ r ∈ B,
      |indexWeight n t r * u r -
        indexWeight n t r * (1 / c - (L r - c) / c ^ 2)| ≤
      indexWeight n t r *
        (2 * (L r - c) ^ 2 / c ^ 3 + (L r - c) ^ 4 / c ^ 4) := by
    intro r hrB
    have hpoint :
        |u r - (1 / c - (L r - c) / c ^ 2)| ≤
          2 * (L r - c) ^ 2 / c ^ 3 + (L r - c) ^ 4 / c ^ 4 := by
      by_cases hrA : r ∈ A
      · have hL := hlowL r hrA
        simpa only [u, if_pos hrA, if_pos hL] using
          (inverse_linear_error_bound hc (Or.inl hL))
      · have hL := hhighL r hrA
        have hnot : ¬ 1 ≤ L r := by linarith
        simpa only [u, if_neg hrA, if_neg hnot] using
          (inverse_linear_error_bound hc (Or.inr hL))
    calc
      _ = indexWeight n t r *
          |u r - (1 / c - (L r - c) / c ^ 2)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw r)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpoint (hw r)
  change |(∑ r ∈ A, indexWeight n t r / L r) - 1 / c| ≤
    (2 / t ^ 3 + 7 / t ^ 4) / N ^ 2
  calc
    _ = |∑ r ∈ B,
        (indexWeight n t r * u r -
          indexWeight n t r * (1 / c - (L r - c) / c ^ 2))| := by
      rw [Finset.sum_sub_distrib, hsumlin, ← hlow]
    _ ≤ ∑ r ∈ B,
        |indexWeight n t r * u r -
          indexWeight n t r * (1 / c - (L r - c) / c ^ 2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ B, indexWeight n t r *
        (2 * (L r - c) ^ 2 / c ^ 3 + (L r - c) ^ 4 / c ^ 4) :=
      Finset.sum_le_sum hterm
    _ = 2 * (∑ r ∈ B, indexWeight n t r * (L r - c) ^ 2) / c ^ 3 +
        (∑ r ∈ B, indexWeight n t r * (L r - c) ^ 4) / c ^ 4 := by
      simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ ≤ 2 * N / c ^ 3 + (7 * N ^ 2) / c ^ 4 := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsecond_le (by norm_num)) (by positivity)
      · exact div_le_div_of_nonneg_right hfourth_le (by positivity)
    _ = (2 / t ^ 3 + 7 / t ^ 4) / N ^ 2 := by
      dsimp only [c]
      field_simp [ne_of_gt ht0, ne_of_gt hN0] <;> ring

/-- The mean of `n / L` is `1 / T` up to an error of order `1 / n`. -/
theorem inverse_levelMoment_isBigO {t : ℕ → ℝ} {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1)
    (ht : (fun n => t n - T) =O[atTop] fun n : ℕ => 1 / (n : ℝ)) :
    (fun n : ℕ => (n : ℝ) * (∑ r ∈ Finset.range (n / 2 + 1), indexWeight n (t n) r / ((n : ℝ) + 1 - 2 * r)) - 1 / T)
      =O[atTop] fun n : ℕ => 1 / (n : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := isBigO_iff'.mp ht
  let a : ℝ := T / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < 1 - T := sub_pos.mpr hT1
  let C : ℝ := 2 / a ^ 3 + 7 / a ^ 4
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (max (K / a) (K / (1 - T)))
  refine IsBigO.of_bound (C + 1 / a + K / (a * T)) ?_
  filter_upwards [hbound, eventually_ge_atTop (max M 4)] with n herr hn
  have hn4 : 4 ≤ n := (le_max_right M 4).trans hn
  have hn0 : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hMn : (M : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_left M 4).trans hn)
  have hna : K / a ≤ (n : ℝ) :=
    (le_max_left _ _).trans ((le_of_lt hM).trans hMn)
  have hnb : K / (1 - T) ≤ (n : ℝ) :=
    (le_max_right _ _).trans ((le_of_lt hM).trans hMn)
  have hKa : K / (n : ℝ) ≤ a := by
    apply (div_le_iff₀ hn0).2
    have h := (div_le_iff₀ ha).1 hna
    nlinarith only [h]
  have hKb : K / (n : ℝ) ≤ 1 - T := by
    apply (div_le_iff₀ hn0).2
    have h := (div_le_iff₀ hb).1 hnb
    nlinarith only [h]
  have herr' : |t n - T| ≤ K / (n : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn0),
      mul_one_div] using herr
  have htLower : a ≤ t n := by
    have hlo := (abs_le.mp herr').1
    dsimp only [a] at hKa ⊢
    linarith
  have htUpper : t n ≤ 1 := by
    have hhi := (abs_le.mp herr').2
    linarith
  have htpos : 0 < t n := ha.trans_le htLower
  let N : ℝ := (n : ℝ) + 1
  let c : ℝ := N * t n
  let S : ℝ := ∑ r ∈ Finset.range (n / 2 + 1),
    indexWeight n (t n) r / ((n : ℝ) + 1 - 2 * r)
  have hN0 : 0 < N := by dsimp only [N]; positivity
  have hc : 0 < c := mul_pos hN0 htpos
  have hcoef : 2 / (t n) ^ 3 + 7 / (t n) ^ 4 ≤ C := by
    dsimp only [C]
    apply add_le_add
    · exact div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 3)
        (pow_le_pow_left₀ ha.le htLower 3)
    · exact div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 4)
        (pow_le_pow_left₀ ha.le htLower 4)
  have hrem : |S - 1 / c| ≤ C / N ^ 2 := by
    have h := inverse_index_bound hn4 htpos htUpper
    change |S - 1 / c| ≤ (2 / (t n) ^ 3 + 7 / (t n) ^ 4) / N ^ 2 at h
    exact h.trans (div_le_div_of_nonneg_right hcoef (sq_nonneg N))
  have hmain : (n : ℝ) * |S - 1 / c| ≤ C / (n : ℝ) := by
    apply (le_div_iff₀ hn0).2
    have hsq : (n : ℝ) ^ 2 ≤ N ^ 2 := by
      dsimp only [N]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      (n : ℝ) * |S - 1 / c| * n =
          (n : ℝ) ^ 2 * |S - 1 / c| := by ring
      _ ≤ (n : ℝ) ^ 2 * (C / N ^ 2) :=
        mul_le_mul_of_nonneg_left hrem (sq_nonneg (n : ℝ))
      _ = ((n : ℝ) ^ 2 * C) / N ^ 2 := by ring
      _ ≤ C := by
        apply (div_le_iff₀ (pow_pos hN0 2)).2
        nlinarith [mul_nonneg hC (sub_nonneg.mpr hsq)]
  have hsecond : |(n : ℝ) / c - 1 / t n| ≤ (1 / a) / (n : ℝ) := by
    have hid : (n : ℝ) / c - 1 / t n = -(1 / c) := by
      field_simp [c, ne_of_gt htpos, ne_of_gt hN0] <;>
        (try dsimp only [N]) <;> ring
    have hden : a * (n : ℝ) ≤ c := by
      dsimp only [c, N]
      have h := mul_le_mul_of_nonneg_right htLower hn0.le
      nlinarith only [h, htpos.le]
    rw [hid, abs_neg, abs_of_pos (one_div_pos.mpr hc)]
    calc
      1 / c ≤ 1 / (a * (n : ℝ)) := by
        apply (div_le_div_iff₀ hc (mul_pos ha hn0)).2
        simpa only [one_mul] using hden
      _ = (1 / a) / (n : ℝ) := by rw [div_div]
  have hthird : |1 / t n - 1 / T| ≤ (K / (a * T)) / (n : ℝ) := by
    have hid : 1 / t n - 1 / T = -(t n - T) / (t n * T) := by
      field_simp [ne_of_gt htpos, ne_of_gt hT0] <;> ring
    rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos htpos hT0)]
    calc
      |t n - T| / (t n * T) ≤ (K / (n : ℝ)) / (t n * T) :=
        div_le_div_of_nonneg_right herr' (mul_pos htpos hT0).le
      _ ≤ (K / (n : ℝ)) / (a * T) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos ha hT0)
          (mul_le_mul_of_nonneg_right htLower hT0.le)
      _ = (K / (a * T)) / (n : ℝ) := by
        field_simp [ne_of_gt ha, ne_of_gt hT0, ne_of_gt hn0] <;> ring
  have hdecomp :
      (n : ℝ) * S - 1 / T =
        ((n : ℝ) * (S - 1 / c) + ((n : ℝ) / c - 1 / t n)) +
          (1 / t n - 1 / T) := by ring
  change ‖(n : ℝ) * S - 1 / T‖ ≤
    (C + 1 / a + K / (a * T)) * ‖1 / (n : ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn0)]
  calc
    |(n : ℝ) * S - 1 / T| ≤
        |(n : ℝ) * (S - 1 / c)| + |(n : ℝ) / c - 1 / t n| +
          |1 / t n - 1 / T| := by
      rw [hdecomp]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ C / (n : ℝ) + (1 / a) / (n : ℝ) +
        (K / (a * T)) / (n : ℝ) := by
      rw [abs_mul, abs_of_pos hn0]
      exact add_le_add (add_le_add hmain hsecond) hthird
    _ = (C + 1 / a + K / (a * T)) * (1 / (n : ℝ)) := by ring

end DepolarizingCriterion
