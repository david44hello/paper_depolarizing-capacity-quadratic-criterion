-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.RemainderBound
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The remainder of the completed square tends to zero (Section 7)
-/

@[expose] public section

open Filter Asymptotics Topology
open scoped BigOperators

namespace DepolarizingCriterion

/-- The remainder of the completed square, summed over all blocks and levels. -/
noncomputable def remainderSum (n k : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (n / 2 + 1), ∑ b ∈ Finset.range (n - 2 * r), edgeSquare n k t r b

theorem remainderSum_nonneg {n k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ remainderSum n k t :=
  Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun b _ =>
    edgeSquare_nonneg ht0 ht1 (by have := Finset.mem_range.mp hr; omega) b

private theorem ratio_le_of_inWindow {n r b g h : ℕ} {t T δ : ℝ} (hn1 : (1 : ℝ) ≤ n) (hT0 : 0 < T)
    (ht0 : T / 2 ≤ t) (hδT : δ ≤ T / 64) (hwin : InWindow n t δ r b g h) (hbn : (b : ℝ) + 1 ≤ 2 * n) :
    ((b : ℝ) + 1) / ((n : ℝ) - 2 * r - b) ≤ 16 / T := by
  have hnR : (0 : ℝ) < n := by linarith
  have h1 := (abs_le.mp hwin.1).1
  have h2 := (abs_le.mp hwin.2.1).2
  have h3 : (t - δ) * n ≤ (n : ℝ) - 2 * r := by
    rw [← le_div_iff₀ hnR]; linarith
  have h4 : (b : ℝ) ≤ (t / 2 + δ) * n := by
    rw [← div_le_iff₀ hnR]; linarith
  have h5 : T / 8 * n ≤ (n : ℝ) - 2 * r - b := by
    have h6 : T / 8 * n ≤ (t / 2 - 2 * δ) * n := mul_le_mul_of_nonneg_right (by linarith) hnR.le
    linarith
  have h7 : 0 < T / 8 * n := by positivity
  rw [div_le_div_iff₀ (by linarith) hT0]
  calc
    _ ≤ 2 * (n : ℝ) * T := mul_le_mul_of_nonneg_right hbn hT0.le
    _ = 16 * (T / 8 * n) := by ring
    _ ≤ _ := by linarith

/-- A point with `g = b` is not in a small window. -/
private theorem not_inWindow_of_eq {n r b h : ℕ} {t T δ : ℝ} (hT0 : 0 < T) (hT1 : T < 1) (ht0 : T / 2 ≤ t)
    (ht1 : t ≤ (1 + T) / 2) (hδ0 : 0 ≤ δ) (hδ : δ ≤ T * (1 - T) / 64) : ¬ InWindow n t δ r b b h := by
  intro hwin
  have ht0' : 0 < t := by linarith
  have h4 := abs_le.mp hwin.2.1
  have h5 := abs_le.mp hwin.2.2.1
  have h6 : t / 2 - t ^ 2 / (1 + t) ≤ 2 * δ := by linarith [h4.1, h4.2, h5.1, h5.2]
  have h7 : t / 2 - t ^ 2 / (1 + t) = t * (1 - t) / (2 * (1 + t)) := by field_simp; ring
  rw [h7, div_le_iff₀ (by linarith)] at h6
  have h8 : T / 2 * ((1 - T) / 2) ≤ t * (1 - t) := mul_le_mul ht0 (by linarith) (by linarith) ht0'.le
  have h9 : 2 * δ * (2 * (1 + t)) ≤ 2 * δ * 4 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h10 : 0 < T * (1 - T) := mul_pos hT0 (by linarith)
  linarith

/-- One weight of one edge, with the factor of the edge. -/
private theorem edge_term_le {n k r b g h D : ℕ} {t T δ e Y K Z : ℝ} (hn1 : (1 : ℝ) ≤ n) (hr : 2 * r ≤ n)
    (hT0 : 0 < T) (ht0 : T / 2 ≤ t) (ht1 : t < 1) (hδT : δ ≤ T / 64) (he0 : 0 ≤ e)
    (hd : (1 : ℝ) ≤ (n : ℝ) - 2 * r - b) (hbW : (b : ℝ) + 1 ≤ (n : ℝ) + 1)
    (htail : ¬ InWindow n t δ r b g h → hiddenWeight n k t r b g h ≤ ((n : ℝ) + 1) ^ (D + 3) * e)
    (hY : InWindow n t δ r b g h → |Z| ≤ Y)
    (hZ : g ≤ b → h ≤ n - 2 * r - b → |Z| ≤ K * ((n : ℝ) + 1) ^ 2) :
    ((b : ℝ) + 1) / ((n : ℝ) - 2 * r - b) * (hiddenWeight n k t r b g h * Z ^ 2) ≤
      16 / T * Y ^ 2 * hiddenWeight n k t r b g h + K ^ 2 * ((n : ℝ) + 1) ^ (D + 8) * e := by
  have hw0 := hiddenWeight_nonneg (k := k) (by linarith : 0 ≤ t) ht1.le hr b g h
  have hW0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hE0 : 0 ≤ K ^ 2 * ((n : ℝ) + 1) ^ (D + 8) * e := by positivity
  have hCw : 0 ≤ 16 / T * Y ^ 2 * hiddenWeight n k t r b g h := by positivity
  by_cases hwin : InWindow n t δ r b g h
  · have hsq : Z ^ 2 ≤ Y ^ 2 := sq_le_sq' (abs_le.mp (hY hwin)).1 (abs_le.mp (hY hwin)).2
    have hratio := ratio_le_of_inWindow hn1 hT0 ht0 hδT hwin (by linarith)
    calc
      _ ≤ 16 / T * (hiddenWeight n k t r b g h * Y ^ 2) :=
        mul_le_mul hratio (mul_le_mul_of_nonneg_left hsq hw0) (mul_nonneg hw0 (sq_nonneg _)) (by positivity)
      _ = 16 / T * Y ^ 2 * hiddenWeight n k t r b g h := by ring
      _ ≤ _ := le_add_of_nonneg_right hE0
  · rcases Nat.lt_or_ge b g with hg | hg
    · rw [hiddenWeight_eq_zero_of_lt_left hg]; simpa using hE0
    rcases Nat.lt_or_ge (n - 2 * r - b) h with hh | hh
    · rw [hiddenWeight_eq_zero_of_lt_right hh]; simpa using hE0
    have h2 := hZ hg hh
    have h3 : Z ^ 2 ≤ (K * ((n : ℝ) + 1) ^ 2) ^ 2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
    have h4 := htail hwin
    have h5 : ((b : ℝ) + 1) / ((n : ℝ) - 2 * r - b) ≤ (n : ℝ) + 1 := (div_le_self (by positivity) hd).trans hbW
    have h6 := mul_le_mul h5 (mul_le_mul h4 h3 (sq_nonneg _) (by positivity))
      (mul_nonneg hw0 (sq_nonneg _)) hW0.le
    calc
      _ ≤ _ := h6
      _ = K ^ 2 * ((n : ℝ) + 1) ^ (D + 8) * e := by ring
      _ ≤ _ := le_add_of_nonneg_left hCw

/-- The boundary weight of one edge. -/
private theorem edge_boundary_le {n k r b D : ℕ} {t T e : ℝ} (hn : 0 < n) (hk : k ≤ n) (hr : 2 * r ≤ n)
    (hb : b ≤ n - 2 * r) (hT1 : T < 1) (ht0 : 0 < t) (ht1 : t ≤ (1 + T) / 2) (he0 : 0 ≤ e)
    (htail : ∀ h : ℕ, hiddenWeight n k t r (b + 1) (b + 1) h ≤ ((n : ℝ) + 1) ^ (D + 3) * e) :
    edgeTrial n k t r b ^ 2 * boundaryWeight n k t r b ≤ 256 / (1 - T) ^ 2 * ((n : ℝ) + 1) ^ (D + 10) * e := by
  have h1T : 0 < 1 - T := by linarith
  have ht1' : t < 1 := by linarith
  have h1t : 0 < 1 - t := by linarith
  have hW1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  have hinv : 1 / (1 - t) ≤ 2 / (1 - T) := by rw [div_le_div_iff₀ h1t h1T]; linarith
  have h1 := edgeTrial_sq_le hn hk hr hb ht0 ht1'
  have h2 : 64 / (1 - t) ^ 2 ≤ 256 / (1 - T) ^ 2 := by
    calc
      _ = 64 * (1 / (1 - t)) ^ 2 := by rw [div_pow, one_pow]; ring
      _ ≤ 64 * (2 / (1 - T)) ^ 2 := by gcongr
      _ = _ := by rw [div_pow]; ring
  have h3 : boundaryWeight n k t r b ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (D + 3) * e) := by
    unfold boundaryWeight
    calc
      _ ≤ ∑ _h ∈ Finset.range (n + 1), ((n : ℝ) + 1) ^ (D + 3) * e := Finset.sum_le_sum fun h _ => htail h
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h4 : 0 ≤ boundaryWeight n k t r b :=
    Finset.sum_nonneg fun h _ => hiddenWeight_nonneg ht0.le ht1'.le hr _ _ _
  calc
    _ ≤ 256 / (1 - T) ^ 2 * ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (D + 3) * e)) :=
      mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) h3 h4 (by positivity)
    _ = 256 / (1 - T) ^ 2 * ((n : ℝ) + 1) ^ (D + 6) * e := by ring
    _ ≤ _ := by
      have h5 : ((n : ℝ) + 1) ^ (D + 6) ≤ ((n : ℝ) + 1) ^ (D + 10) := pow_le_pow_right₀ hW1 (by omega)
      gcongr

/-- The sum over all edges, from a bound for each edge. -/
private theorem remainderSum_le_of_edges {n k : ℕ} {t T C E : ℝ} (hk : k ≤ n) (hT0 : 0 < T) (ht0 : T / 2 ≤ t)
    (ht1 : t < 1) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hedge : ∀ r ∈ Finset.range (n / 2 + 1), ∀ b ∈ Finset.range (n - 2 * r),
      edgeSquare n k t r b ≤ C * blockBase n k t r b + E) :
    remainderSum n k t ≤ C * (2 / T) + ((n : ℝ) + 1) * (((n : ℝ) + 1) * E) := by
  have ht0' : 0 < t := by linarith
  have hrow : ∀ r ∈ Finset.range (n / 2 + 1), ∑ b ∈ Finset.range (n - 2 * r), edgeSquare n k t r b ≤
      C * (∑ b ∈ Finset.range (n - 2 * r + 1), blockBase n k t r b) + ((n : ℝ) + 1) * E := by
    intro r hr
    have hr' : 2 * r ≤ n := by have := Finset.mem_range.mp hr; omega
    calc
      _ ≤ ∑ b ∈ Finset.range (n - 2 * r), (C * blockBase n k t r b + E) :=
        Finset.sum_le_sum fun b hb => hedge r hr b hb
      _ = C * (∑ b ∈ Finset.range (n - 2 * r), blockBase n k t r b) + ((n - 2 * r : ℕ) : ℝ) * E := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC) (mul_le_mul_of_nonneg_right ?_ hE)
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
            fun b _ _ => blockBase_nonneg ht0'.le ht1.le hr' b
        · have : ((n - 2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (2 * r)
          linarith
  have hmean : ∑ r ∈ Finset.range (n / 2 + 1), ∑ b ∈ Finset.range (n - 2 * r + 1), blockBase n k t r b ≤ 2 / T := by
    have h1 := hiddenMean_one_le hk ht0' ht1
    unfold hiddenMean at h1
    simp only [mul_one] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ ht0' hT0]; linarith
  unfold remainderSum
  calc
    _ ≤ ∑ r ∈ Finset.range (n / 2 + 1),
          (C * (∑ b ∈ Finset.range (n - 2 * r + 1), blockBase n k t r b) + ((n : ℝ) + 1) * E) :=
        Finset.sum_le_sum hrow
    _ = C * (∑ r ∈ Finset.range (n / 2 + 1), ∑ b ∈ Finset.range (n - 2 * r + 1), blockBase n k t r b) +
          ((n / 2 + 1 : ℕ) : ℝ) * (((n : ℝ) + 1) * E) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine add_le_add (mul_le_mul_of_nonneg_left hmean hC) (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have : ((n / 2 + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n / 2 + 1 ≤ n + 1)
        push_cast at this ⊢; linarith

/-- The bound for one number `n`, from a bound `Y` of the defect in the window and a rough bound elsewhere. -/
private theorem remainderSum_le_of_defect {n k D : ℕ} {t T δ e Y K : ℝ} (hn : 0 < n) (hk : k < n)
    (hT0 : 0 < T) (hT1 : T < 1) (ht0 : T / 2 ≤ t) (ht1 : t ≤ (1 + T) / 2) (hδ0 : 0 ≤ δ) (hδ : δ ≤ T * (1 - T) / 64)
    (he0 : 0 ≤ e) (χ₁ χ₂ : ℕ → ℕ → ℕ → ℕ → ℝ)
    (htail : ∀ r b g h : ℕ, 2 * r ≤ n → b ≤ n - 2 * r → ¬ InWindow n t δ r b g h →
      hiddenWeight n k t r b g h ≤ ((n : ℝ) + 1) ^ (D + 3) * e)
    (hY : ∀ r b g h : ℕ, InWindow n t δ r b g h → |edgeDefect n k t χ₁ χ₂ r b g h| ≤ Y)
    (hK : ∀ r b g h : ℕ, 2 * r ≤ n → b ≤ n - 2 * r → g ≤ b → h ≤ n - 2 * r - b →
      |edgeDefect n k t χ₁ χ₂ r b g h| ≤ K * ((n : ℝ) + 1) ^ 2) :
    remainderSum n k t ≤ 32 / T ^ 2 * Y ^ 2 + (K ^ 2 + 256 / (1 - T) ^ 2) * ((n : ℝ) + 1) ^ (D + 12) * e := by
  have h1T : 0 < 1 - T := by linarith
  have ht0' : 0 < t := by linarith
  have ht1' : t < 1 := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδT : δ ≤ T / 64 := by nlinarith
  have hedge : ∀ r ∈ Finset.range (n / 2 + 1), ∀ b ∈ Finset.range (n - 2 * r), edgeSquare n k t r b ≤
      16 / T * Y ^ 2 * blockBase n k t r b + (K ^ 2 + 256 / (1 - T) ^ 2) * ((n : ℝ) + 1) ^ (D + 10) * e := by
    intro r hr b hb
    have hr' : 2 * r ≤ n := by have := Finset.mem_range.mp hr; omega
    have hb' : b < n - 2 * r := Finset.mem_range.mp hb
    have hd : (1 : ℝ) ≤ (n : ℝ) - 2 * r - b := by
      have h1 : ((b + 1 : ℕ) : ℝ) ≤ ((n - 2 * r : ℕ) : ℝ) := by exact_mod_cast hb'
      rw [Nat.cast_sub hr'] at h1; push_cast at h1; linarith
    have hbW : (b : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have h1 : (b : ℝ) ≤ n := by exact_mod_cast (by omega : b ≤ n)
      linarith
    have hsum : ((b : ℝ) + 1) / ((n : ℝ) - 2 * r - b) * (∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
        hiddenWeight n k t r b g h * edgeDefect n k t χ₁ χ₂ r b g h ^ 2) ≤
        16 / T * Y ^ 2 * blockBase n k t r b + K ^ 2 * ((n : ℝ) + 1) ^ (D + 10) * e := by
      calc
        _ = ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), ((b : ℝ) + 1) / ((n : ℝ) - 2 * r - b) *
              (hiddenWeight n k t r b g h * edgeDefect n k t χ₁ χ₂ r b g h ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => Finset.mul_sum _ _ _
        _ ≤ ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
              (16 / T * Y ^ 2 * hiddenWeight n k t r b g h + K ^ 2 * ((n : ℝ) + 1) ^ (D + 8) * e) :=
            Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun h _ =>
              edge_term_le hn1 hr' hT0 ht0 ht1' hδT he0 hd hbW (htail r b g h hr' hb'.le) (hY r b g h)
                (hK r b g h hr' hb'.le)
        _ = _ := by
            unfold blockBase
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
            push_cast
            ring
    have hbound := edge_boundary_le (D := D) hn hk.le hr' hb'.le hT1 ht0' ht1 he0 fun h =>
      htail r (b + 1) (b + 1) h hr' (by omega) (not_inWindow_of_eq hT0 hT1 ht0 ht1 hδ0 hδ)
    refine ((edgeSquare_le hk ht0' ht1' χ₁ χ₂ hr' hb').trans (add_le_add hsum hbound)).trans (le_of_eq ?_)
    ring
  refine (remainderSum_le_of_edges hk.le hT0 ht0 ht1' (by positivity) (by positivity) hedge).trans (le_of_eq ?_)
  field_simp
  ring

/-- The same bound for the free functions `correction`. -/
theorem remainderSum_le {n k D : ℕ} {t T δ c Y : ℝ} (hn : 0 < n) (hk : k < n)
    (hT0 : 0 < T) (hT1 : T < 1) (ht0 : T / 2 ≤ t) (ht1 : t ≤ (1 + T) / 2) (hδ0 : 0 ≤ δ) (hδ : δ ≤ T * (1 - T) / 64)
    (d dl db dg dh d' dl' db' dg' dh' : ℝ)
    (htail : ∀ r b g h : ℕ, 2 * r ≤ n → b ≤ n - 2 * r → ¬ InWindow n t δ r b g h →
      hiddenWeight n k t r b g h ≤ ((n : ℝ) + 1) ^ (D + 3) * Real.exp (-(c * (n * δ ^ 2))))
    (hY : ∀ r b g h : ℕ, InWindow n t δ r b g h → |edgeDefect n k t (correction T d dl db dg dh n)
      (correction T d' dl' db' dg' dh' n) r b g h| ≤ Y) :
    remainderSum n k t ≤ 32 / T ^ 2 * Y ^ 2 +
      ((2 + 32 / (1 - T) + 4 * (|d| + |dl| + |db| + |dg| + |dh|) +
        4 * (|d'| + |dl'| + |db'| + |dg'| + |dh'|)) ^ 2 + 256 / (1 - T) ^ 2) *
        ((n : ℝ) + 1) ^ (D + 12) * Real.exp (-(c * (n * δ ^ 2))) := by
  have h1T : 0 < 1 - T := by linarith
  have h1t : 0 < 1 - t := by linarith
  refine remainderSum_le_of_defect hn hk hT0 hT1 ht0 ht1 hδ0 hδ (Real.exp_pos _).le _ _ htail hY ?_
  intro r b g h hr hb hg hh
  refine (abs_edgeDefect_le hn hk hr hb hg hh (by linarith) (by linarith) hT0 hT1 d dl db dg dh
    d' dl' db' dg' dh').trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h3 : 16 / (1 - t) ≤ 32 / (1 - T) := by rw [div_le_div_iff₀ h1t h1T]; linarith
  linarith

/-- **The remainder is negligible**: `n` times it tends to zero for every visibility, `n²` times it at `1 / √2`. -/
theorem remainderSum_tendsto {k : ℕ → ℕ} {t : ℕ → ℝ} {T M : ℝ} (hT0 : 0 < T) (hT1 : T < 1)
    (hk : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - n / 2| ≤ M)
    (ht : (fun n => t n - T) =O[atTop] fun n : ℕ => 1 / (n : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * remainderSum n (k n) (t n)) atTop (𝓝 0) ∧
    (T ^ 2 = 1 / 2 → Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * remainderSum n (k n) (t n)) atTop (𝓝 0)) := by
  set δ : ℕ → ℝ := fun n => (n : ℝ) ^ (-(2 / 5) : ℝ) with hδdef
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hδlim : Tendsto δ atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp hcast
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hδpow : ∀ n : ℕ, 0 < n → ∀ m : ℕ, δ n ^ m = (n : ℝ) ^ (-(2 / 5) * m : ℝ) := by
    intro n hn m
    rw [hδdef]
    simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  have hδn : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ≤ δ n ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hδpow n hn 2, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  set D : ℕ := ⌈M⌉₊ with hD
  obtain ⟨c, hc, htail⟩ := exists_hiddenWeight_le_exp D (by linarith : 0 < T / 2)
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have htlim : Tendsto (fun n => t n - T) atTop (𝓝 0) := ht.trans_tendsto hinv
  have hthi : ∀ᶠ n in atTop, t n ≤ (1 + T) / 2 := by
    filter_upwards [htlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (1 - T) / 2))] with n hn
    linarith
  have htlo : ∀ᶠ n in atTop, T / 2 ≤ t n := by
    filter_upwards [htlim.eventually (lt_mem_nhds (by linarith : -(T / 2) < (0 : ℝ)))] with n hn
    linarith
  have hδsmall : ∀ᶠ n in atTop, δ n ≤ T * (1 - T) / 64 :=
    (hδlim.eventually (gt_mem_nhds (by have := mul_pos hT0 (by linarith : 0 < 1 - T); linarith))).mono
      fun n hn => hn.le
  have hkn : ∀ᶠ n : ℕ in atTop, 0 < n ∧ k n < n := by
    filter_upwards [hk, eventually_gt_atTop 0, eventually_gt_atTop (⌈2 * |M|⌉₊)] with n h1 h2 h3
    refine ⟨h2, ?_⟩
    have h4 : 2 * |M| < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast h3)
    have h5 := (abs_le.mp h1).2
    have h6 := le_abs_self M
    have h7 : (k n : ℝ) < n := by linarith
    exact_mod_cast h7
  -- the exponentially small part
  have hexp : ∀ A : ℝ, Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (A * ((n : ℝ) + 1) ^ (D + 12) *
      Real.exp (-(c * (n * δ n ^ 2))))) atTop (𝓝 0) := by
    intro A
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 * (D + 14)) c hc
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 5 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hcast
    have h3 := (h1.comp h2).const_mul (|A| * 2 ^ (D + 12))
    rw [mul_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h4 : (n : ℝ) * δ n ^ 2 = (n : ℝ) ^ (1 / 5 : ℝ) := by
      rw [hδpow n hn 2]
      nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0]; norm_num
    have h5 : ((n : ℝ) ^ (1 / 5 : ℝ)) ^ (5 * (D + 14) : ℝ) = (n : ℝ) ^ (D + 14) := by
      rw [← Real.rpow_mul hn0.le, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    rw [Function.comp_apply, h5, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (D + 12)), h4, neg_mul]
    have h6 : ((n : ℝ) + 1) ^ (D + 12) ≤ 2 ^ (D + 12) * (n : ℝ) ^ (D + 12) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
    calc
      _ ≤ (n : ℝ) ^ 2 * (|A| * (2 ^ (D + 12) * (n : ℝ) ^ (D + 12)) * Real.exp (-(c * (n : ℝ) ^ (1 / 5 : ℝ)))) := by
        have := Real.exp_pos (-(c * (n : ℝ) ^ (1 / 5 : ℝ)))
        gcongr
      _ = _ := by rw [show D + 14 = 2 + (D + 12) by ring, pow_add]; ring
  -- the general bound from a local estimate of order `δ^m`
  have hgeneral : ∀ (m : ℕ) (d dl db dg dh d' dl' db' dg' dh' : ℝ),
      ((fun x : HiddenPoint => edgeDefect x.1 (k x.1) (t x.1) (correction T d dl db dg dh x.1)
        (correction T d' dl' db' dg' dh' x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) =O[windowFilter t δ]
          fun x => δ x.1 ^ m) →
      ∃ C A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, remainderSum n (k n) (t n) ≤
        C * δ n ^ (2 * m) + A * ((n : ℝ) + 1) ^ (D + 12) * Real.exp (-(c * (n * δ n ^ 2))) := by
    intro m d dl db dg dh d' dl' db' dg' dh' hO
    obtain ⟨C, hC⟩ := hO.bound
    refine ⟨32 / T ^ 2 * C ^ 2, (2 + 32 / (1 - T) + 4 * (|d| + |dl| + |db| + |dg| + |dh|) +
        4 * (|d'| + |dl'| + |db'| + |dg'| + |dh'|)) ^ 2 + 256 / (1 - T) ^ 2, by positivity, ?_⟩
    filter_upwards [windowFilter_eventually hC, hthi, htlo, hδsmall, hkn, hk] with n h1 h2 h3 h4 h5 h6
    have hMD : |(k n : ℝ) - n / 2| ≤ D := h6.trans (Nat.le_ceil M)
    have hδ1 : δ n ≤ 1 := by nlinarith
    have h7 := remainderSum_le (Y := C * δ n ^ m) h5.1 h5.2 hT0 hT1 h3 h2 (hδ0 n) h4
      d dl db dg dh d' dl' db' dg' dh' (c := c)
      (fun r b g h hr hb hw => htail n (k n) r b g h (t n) (δ n) h5.1 h5.2.le hMD hr hb h3 (by linarith) (hδ0 n)
        hδ1 hw)
      (fun r b g h hw => by
        have h8 := h1 r b g h hw
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (hδ0 n) m)] at h8
        exact h8)
    refine h7.trans (le_of_eq ?_)
    ring
  have hnonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ remainderSum n (k n) (t n) := by
    filter_upwards [hthi, htlo] with n h1 h2
    exact remainderSum_nonneg (by linarith) (by linarith)
  have hpower : ∀ (j m : ℕ), (j : ℝ) < 4 / 5 * m → ∀ C : ℝ,
      Tendsto (fun n : ℕ => (n : ℝ) ^ j * (C * δ n ^ (2 * m))) atTop (𝓝 0) := by
    intro j m hjm C
    have h1 := ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 4 / 5 * m - j)).comp hcast).const_mul C
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hδpow n hn (2 * m), Function.comp_apply, ← Real.rpow_natCast (n : ℝ) j, mul_left_comm, ← Real.rpow_add hn0]
    congr 2; push_cast; ring
  constructor
  · obtain ⟨C, A, hA0, hCA⟩ := hgeneral 2 _ 0 0 0 0 _ 0 0 0 0
      (edgeDefect_isBigO hT0 hT1 hδlim hδn hk ht _ 0 0 0 0 _ 0 0 0 0 rfl rfl).1
    have h1 := (hpower 1 2 (by norm_num) C).add (hexp A)
    rw [add_zero] at h1
    refine squeeze_zero' (hnonneg.mono fun n hn => mul_nonneg (Nat.cast_nonneg n) hn) ?_ h1
    filter_upwards [hCA, eventually_gt_atTop 0, hnonneg] with n h2 h3 h4
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h3
    have hA : 0 ≤ A * ((n : ℝ) + 1) ^ (D + 12) * Real.exp (-(c * (n * δ n ^ 2))) :=
      mul_nonneg (mul_nonneg hA0 (by positivity)) (Real.exp_pos _).le
    have h5 : (n : ℝ) * (A * ((n : ℝ) + 1) ^ (D + 12) * Real.exp (-(c * (n * δ n ^ 2)))) ≤
        (n : ℝ) ^ 2 * (A * ((n : ℝ) + 1) ^ (D + 12) * Real.exp (-(c * (n * δ n ^ 2)))) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hA
    have h6 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ n)
    rw [mul_add] at h6
    rw [pow_one]
    linarith
  · intro hT2
    obtain ⟨C, A, hA0, hCA⟩ := hgeneral 3 _ _ _ _ _ _ _ _ _ _
      ((edgeDefect_isBigO hT0 hT1 hδlim hδn hk ht _ _ _ _ _ _ _ _ _ _ rfl rfl).2 hT2 rfl rfl rfl rfl rfl rfl rfl rfl)
    have h1 := (hpower 2 3 (by norm_num) C).add (hexp A)
    rw [add_zero] at h1
    refine squeeze_zero' (hnonneg.mono fun n hn => mul_nonneg (by positivity) hn) ?_ h1
    filter_upwards [hCA] with n h2
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
    rw [mul_add] at h6
    exact h6

end DepolarizingCriterion
