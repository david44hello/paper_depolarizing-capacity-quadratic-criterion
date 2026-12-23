-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.MainLimit
public import DepolarizingCriterion.Capacity.RemainderSum
public import DepolarizingCriterion.Capacity.DickeCrossing

/-!
# Asymptotics of adjacent Dicke pairs near the equator (Section 7)

`dickeRatio n k t` is the transition ratio `R_n(t)` of the pair `|D_k⟩`, `|D_{k+1}⟩` of `n` qubits through
`D_t^{⊗n}`. Here `k = k_n` is any sequence with bounded offset `k_n - n / 2`.

* `dickeRatio_first_order`: `2 R_n(t) = 1 + (t² / (1 - t²) - (1 - t²) / t²) / n + o(1 / n)` for fixed `0 < t < 1`.
* `dickeRatio_second_order`: `2 R_n(t) = 1 + (2 - 2 ν) / n - 2 / n² + o(1 / n²)`, `ν = t⁻² - 1`, for `t = 1 / √2 + O(1 / n)`.
* `dickeRatio_local_law`: `n² (2 R_n(t_n) - 1) → 8 √2 h - 2` if `n (t_n - 1 / √2) → h`.
* `dickeRatio_at_threshold`: the case `h = 0`, `2 R_n(1 / √2) = 1 - 2 / n² + o(1 / n²)`.
* `dicke_crossing_law`: every sequence of crossings, `2 R_n(t_n) = 1`, has `n (t_n - 1 / √2) → 1 / (4 √2)` and
  lies above `1 / √2` from some `n` on.
-/

@[expose] public section

open Filter Asymptotics Topology

namespace DepolarizingCriterion

private theorem half_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private theorem half_pos' : 0 < 1 / Real.sqrt 2 := by positivity

private theorem half_lt_one : 1 / Real.sqrt 2 < 1 := by
  rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

section Sequence

variable {k : ℕ → ℕ} {t : ℕ → ℝ} {T M : ℝ}

private theorem eventually_lt_of_offset (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) : ∀ᶠ n : ℕ in atTop, k n < n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * M)] with n hn
  have := (abs_le.mp (hk n)).2
  have h3 : (k n : ℝ) < n := by linarith
  exact_mod_cast h3

private theorem tendsto_of_isBigO (ht : (fun n => t n - T) =O[atTop] fun n : ℕ => 1 / (n : ℝ)) :
    Tendsto t atTop (𝓝 T) := by
  have h1 := (ht.trans_tendsto tendsto_one_div_atTop_nhds_zero_nat).add_const T
  simpa using h1

/-- The ratio is the completed square plus the remainder. -/
private theorem two_mul_dickeRatio_split (h0 : ∀ n, 0 ≤ t n) (h1 : ∀ n, t n ≤ 1) (hT0 : 0 < T) (hT1 : T < 1)
    (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) (htT : Tendsto t atTop (𝓝 T)) :
    ∀ᶠ n : ℕ in atTop, 2 * dickeRatio n (k n) (t n) (h0 n) (h1 n) =
      trialLinear n (k n) (t n) - trialQuadratic n (k n) (t n) + remainderSum n (k n) (t n) := by
  filter_upwards [eventually_lt_of_offset hk, htT.eventually (Ioo_mem_nhds hT0 hT1)] with n hkn hn
  exact two_mul_dickeRatio_eq hkn hn.1 hn.2

/-- **First order.** For every fixed visibility `0 < t < 1` and every bounded offset `k_n - n / 2`,
`2 R_n(t) = 1 + (t² / (1 - t²) - (1 - t²) / t²) / n + o(1 / n)`. -/
theorem dickeRatio_first_order (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * (2 * dickeRatio n (k n) τ h0.le h1.le - 1)) atTop
      (𝓝 (τ ^ 2 / (1 - τ ^ 2) - (1 - τ ^ 2) / τ ^ 2)) := by
  have ht : (fun n : ℕ => (fun _ : ℕ => τ) n - τ) =O[atTop] fun n : ℕ => 1 / (n : ℝ) := by
    simpa using isBigO_zero _ _
  have hk' := Eventually.of_forall (f := atTop) hk
  have h2 := (trial_tendsto h0 h1 hk' ht).1.add (remainderSum_tendsto h0 h1 hk' ht).1
  have hval : (2 * τ ^ 2 - 1) / (τ ^ 2 * (1 - τ ^ 2)) + 0 = τ ^ 2 / (1 - τ ^ 2) - (1 - τ ^ 2) / τ ^ 2 := by
    have h3 : 1 - τ ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  rw [hval] at h2
  refine h2.congr' ?_
  filter_upwards [two_mul_dickeRatio_split (t := fun _ => τ) (fun _ => h0.le) (fun _ => h1.le) h0 h1 hk
    tendsto_const_nhds] with n hn
  rw [hn]
  ring

/-- The number `n² (2 R_n(t_n) - 1) - n F(t_n)` tends to `-2` for `t_n = 1 / √2 + O(1 / n)`. -/
private theorem second_order_core (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) (h0 : ∀ n, 0 ≤ t n) (h1 : ∀ n, t n ≤ 1)
    (ht : (fun n => t n - 1 / Real.sqrt 2) =O[atTop] fun n : ℕ => 1 / (n : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 * dickeRatio n (k n) (t n) (h0 n) (h1 n) - 1) -
      n * ((2 * t n ^ 2 - 1) / (t n ^ 2 * (1 - t n ^ 2)))) atTop (𝓝 (-2)) := by
  have hk' := Eventually.of_forall (f := atTop) hk
  have h2 := ((trial_tendsto half_pos' half_lt_one hk' ht).2 half_sq).add
    ((remainderSum_tendsto half_pos' half_lt_one hk' ht).2 half_sq)
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [two_mul_dickeRatio_split h0 h1 half_pos' half_lt_one hk (tendsto_of_isBigO ht)] with n hn
  rw [hn]
  ring

private theorem denominator_tendsto (htT : Tendsto t atTop (𝓝 (1 / Real.sqrt 2))) :
    Tendsto (fun n => t n ^ 2 * (1 - t n ^ 2)) atTop (𝓝 (1 / 4)) := by
  have h := (htT.pow 2).mul ((htT.pow 2).const_sub 1)
  rw [half_sq] at h
  convert h using 2
  norm_num

/-- **Second order.** For every bounded offset `k_n - n / 2` and every sequence `t_n = 1 / √2 + O(1 / n)`,
`2 R_n(t_n) = 1 + (2 - 2 ν_n) / n - 2 / n² + o(1 / n²)` with `ν_n = t_n⁻² - 1`. -/
theorem dickeRatio_second_order (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) (h0 : ∀ n, 0 ≤ t n) (h1 : ∀ n, t n ≤ 1)
    (ht : (fun n => t n - 1 / Real.sqrt 2) =O[atTop] fun n : ℕ => 1 / (n : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 * dickeRatio n (k n) (t n) (h0 n) (h1 n) -
      (1 + (2 - 2 * ((t n ^ 2)⁻¹ - 1)) / n - 2 / (n : ℝ) ^ 2))) atTop (𝓝 0) := by
  have htT := tendsto_of_isBigO ht
  have hcore := second_order_core hk h0 h1 ht
  have hden := denominator_tendsto htT
  -- the difference of the two first-order terms is of order `(t_n - 1 / √2)²`
  have hquot : (fun n => (2 * (t n + 1 / Real.sqrt 2)) ^ 2 / (t n ^ 2 * (1 - t n ^ 2))) =O[atTop] fun _ => (1 : ℝ) :=
    ((((htT.add_const (1 / Real.sqrt 2)).const_mul 2).pow 2).div hden (by norm_num)).isBigO_one ℝ
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) * ((2 * t n ^ 2 - 1) / (t n ^ 2 * (1 - t n ^ 2)) -
      (2 - 2 * ((t n ^ 2)⁻¹ - 1)))) atTop (𝓝 0) := by
    have h2 := (((isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul (ht.mul ht)).mul hquot)
    refine IsBigO.trans_tendsto (h2.congr' ?_ ?_) tendsto_one_div_atTop_nhds_zero_nat
    · filter_upwards [htT.eventually (Ioo_mem_nhds half_pos' half_lt_one)] with n hn
      have h3 : t n ≠ 0 := hn.1.ne'
      have h4 : 1 - t n ^ 2 ≠ 0 := by nlinarith [hn.1, hn.2]
      have h5 : 2 * t n ^ 2 - 1 = 2 * (t n - 1 / Real.sqrt 2) * (t n + 1 / Real.sqrt 2) := by
        linear_combination 2 * half_sq
      have h6 : (2 * t n ^ 2 - 1) / (t n ^ 2 * (1 - t n ^ 2)) - (2 - 2 * ((t n ^ 2)⁻¹ - 1)) =
          (2 * t n ^ 2 - 1) ^ 2 / (t n ^ 2 * (1 - t n ^ 2)) := by
        field_simp
        ring
      rw [h6, h5]
      ring
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
  have htot := (hcore.add hsmall).add_const 2
  rw [add_zero, show (-2 : ℝ) + 2 = 0 by norm_num] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  generalize (2 * t n ^ 2 - 1) / (t n ^ 2 * (1 - t n ^ 2)) = z
  generalize (t n ^ 2)⁻¹ = y
  field_simp
  ring

/-- **The local law at the crossing.** If `n (t_n - 1 / √2) → h` then `n² (2 R_n(t_n) - 1) → 8 √2 h - 2`, for every
bounded offset `k_n - n / 2`. -/
theorem dickeRatio_local_law (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) (h0 : ∀ n, 0 ≤ t n) (h1 : ∀ n, t n ≤ 1) {h : ℝ}
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * (t n - 1 / Real.sqrt 2)) atTop (𝓝 h)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 * dickeRatio n (k n) (t n) (h0 n) (h1 n) - 1)) atTop
      (𝓝 (8 * Real.sqrt 2 * h - 2)) := by
  have hO : (fun n => t n - 1 / Real.sqrt 2) =O[atTop] fun n : ℕ => 1 / (n : ℝ) := by
    refine ((isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) atTop).mul (ht.isBigO_one ℝ)).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    · exact Eventually.of_forall fun n => mul_one _
  have htT := tendsto_of_isBigO hO
  have hrate : Tendsto (fun n : ℕ => (n : ℝ) * ((2 * t n ^ 2 - 1) / (t n ^ 2 * (1 - t n ^ 2)))) atTop
      (𝓝 (8 * Real.sqrt 2 * h)) := by
    have h2 := ((ht.const_mul 2).mul (htT.add_const (1 / Real.sqrt 2))).div (denominator_tendsto htT) (by norm_num)
    have h3 : 2 * h * (1 / Real.sqrt 2 + 1 / Real.sqrt 2) / (1 / 4) = 8 * Real.sqrt 2 * h := by
      have h4 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
        rw [div_eq_div_iff (by positivity) (by norm_num), one_mul, Real.mul_self_sqrt (by norm_num)]
      rw [h4]; ring
    rw [h3] at h2
    refine h2.congr fun n => ?_
    change 2 * ((n : ℝ) * (t n - 1 / Real.sqrt 2)) * (t n + 1 / Real.sqrt 2) / (t n ^ 2 * (1 - t n ^ 2)) = _
    have h5 : 2 * t n ^ 2 - 1 = 2 * (t n - 1 / Real.sqrt 2) * (t n + 1 / Real.sqrt 2) := by
      linear_combination 2 * half_sq
    rw [h5]
    ring
  have h2 := (second_order_core hk h0 h1 hO).add hrate
  rw [show (-2 : ℝ) + 8 * Real.sqrt 2 * h = 8 * Real.sqrt 2 * h - 2 by ring] at h2
  exact h2.congr fun n => by ring

/-- **The ratio at the limiting threshold**, `2 R_n(1 / √2) = 1 - 2 / n² + o(1 / n²)`, for every bounded offset `k_n - n / 2`. -/
theorem dickeRatio_at_threshold (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 * dickeRatio n (k n) (1 / Real.sqrt 2) inv_sqrt_two_nonneg inv_sqrt_two_le_one - 1))
      atTop (𝓝 (-2)) := by
  have h := dickeRatio_local_law (t := fun _ => 1 / Real.sqrt 2) (h := 0) hk (fun _ => inv_sqrt_two_nonneg)
    (fun _ => inv_sqrt_two_le_one) (by simp)
  rwa [mul_zero, zero_sub] at h

/-- The visibility `1 / √2 + h / n`, cut to the interval `[0, 1]`. -/
private noncomputable def localPoint (h : ℝ) (n : ℕ) : ℝ := max 0 (min 1 (1 / Real.sqrt 2 + h / n))

private theorem localPoint_nonneg (h : ℝ) (n : ℕ) : 0 ≤ localPoint h n := le_max_left _ _

private theorem localPoint_le_one (h : ℝ) (n : ℕ) : localPoint h n ≤ 1 := max_le zero_le_one (min_le_left _ _)

private theorem localPoint_eventually_eq (h : ℝ) : ∀ᶠ n : ℕ in atTop, localPoint h n = 1 / Real.sqrt 2 + h / n := by
  have h1 : Tendsto (fun n : ℕ => 1 / Real.sqrt 2 + h / (n : ℝ)) atTop (𝓝 (1 / Real.sqrt 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat h)
  rw [add_zero] at h1
  filter_upwards [h1.eventually (Ioo_mem_nhds half_pos' half_lt_one)] with n hn
  unfold localPoint
  rw [min_eq_right hn.2.le, max_eq_right hn.1.le]

private theorem localPoint_law (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) (h : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 * dickeRatio n (k n) (localPoint h n) (localPoint_nonneg h n)
      (localPoint_le_one h n) - 1)) atTop (𝓝 (8 * Real.sqrt 2 * h - 2)) := by
  refine dickeRatio_local_law hk (localPoint_nonneg h) (localPoint_le_one h) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [localPoint_eventually_eq h, eventually_gt_atTop 0] with n h1 hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change h = (n : ℝ) * (localPoint h n - 1 / Real.sqrt 2)
  rw [h1]
  field_simp
  ring

/-- **The crossing law.** Let `t_n` be crossings of the adjacent pairs, `2 R_n(t_n) = 1`, with bounded offset
`k_n - n / 2`. Then `t_n → 1 / √2`, `n (t_n - 1 / √2) → 1 / (4 √2)`, and `t_n > 1 / √2` from some `n` on.
For every `n` and `k < n` there is exactly one crossing (`exists_unique_dicke_crossing`). -/
theorem dicke_crossing_law (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M)
    (hcross : ∀ᶠ n : ℕ in atTop, ∃ (h0 : 0 < t n) (h1 : t n < 1), 2 * dickeRatio n (k n) (t n) h0.le h1.le = 1) :
    Tendsto t atTop (𝓝 (1 / Real.sqrt 2)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (t n - 1 / Real.sqrt 2)) atTop (𝓝 (1 / (4 * Real.sqrt 2))) ∧
    ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt 2 < t n := by
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hstar : 8 * Real.sqrt 2 * (1 / (4 * Real.sqrt 2)) = 2 := by field_simp; norm_num
  have hlow : ∀ h : ℝ, h < 1 / (4 * Real.sqrt 2) → ∀ᶠ n : ℕ in atTop, h < (n : ℝ) * (t n - 1 / Real.sqrt 2) := by
    intro h hh
    have hneg : 8 * Real.sqrt 2 * h - 2 < 0 := by
      have := mul_lt_mul_of_pos_left hh (show 0 < 8 * Real.sqrt 2 by positivity)
      linarith
    filter_upwards [(localPoint_law hk h).eventually (Iio_mem_nhds hneg), localPoint_eventually_eq h, hcross,
      eventually_gt_atTop 0] with n h1 h2 h3 hn
    obtain ⟨g0, g1, g2⟩ := h3
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : 2 * dickeRatio n (k n) (localPoint h n) (localPoint_nonneg h n) (localPoint_le_one h n) - 1 < 0 := by
      by_contra hc
      exact absurd h1 (not_lt.mpr (mul_nonneg (by positivity) (not_lt.mp hc)))
    have h5 : localPoint h n < t n := by
      by_contra hc
      have := dickeRatio_mono n (k n) g0.le (not_lt.mp hc) (localPoint_le_one h n)
      linarith
    rw [h2] at h5
    have h6 := mul_lt_mul_of_pos_left (show h / n < t n - 1 / Real.sqrt 2 by linarith) hn'
    rwa [mul_div_cancel₀ h hn'.ne'] at h6
  have hhigh : ∀ h : ℝ, 1 / (4 * Real.sqrt 2) < h → ∀ᶠ n : ℕ in atTop, (n : ℝ) * (t n - 1 / Real.sqrt 2) < h := by
    intro h hh
    have hpos : 0 < 8 * Real.sqrt 2 * h - 2 := by
      have := mul_lt_mul_of_pos_left hh (show 0 < 8 * Real.sqrt 2 by positivity)
      linarith
    filter_upwards [(localPoint_law hk h).eventually (Ioi_mem_nhds hpos), localPoint_eventually_eq h, hcross,
      eventually_gt_atTop 0] with n h1 h2 h3 hn
    obtain ⟨g0, g1, g2⟩ := h3
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : 0 < 2 * dickeRatio n (k n) (localPoint h n) (localPoint_nonneg h n) (localPoint_le_one h n) - 1 := by
      by_contra hc
      exact absurd h1 (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hc)))
    have h5 : t n < localPoint h n := by
      by_contra hc
      have := dickeRatio_mono n (k n) (localPoint_nonneg h n) (not_lt.mp hc) g1.le
      linarith
    rw [h2] at h5
    have h6 := mul_lt_mul_of_pos_left (show t n - 1 / Real.sqrt 2 < h / n by linarith) hn'
    rwa [mul_div_cancel₀ h hn'.ne'] at h6
  have hscaled : Tendsto (fun n : ℕ => (n : ℝ) * (t n - 1 / Real.sqrt 2)) atTop (𝓝 (1 / (4 * Real.sqrt 2))) :=
    tendsto_order.mpr ⟨hlow, hhigh⟩
  refine ⟨?_, hscaled, ?_⟩
  · have h1 := (hscaled.mul tendsto_one_div_atTop_nhds_zero_nat).add_const (1 / Real.sqrt 2)
    rw [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  · filter_upwards [hlow 0 (by positivity), eventually_gt_atTop 0] with n h1 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := (mul_pos_iff_of_pos_left hn').mp h1
    linarith

end Sequence

/-- The offset of the equatorial pair `k = ⌊n / 2⌋` is at most `1 / 2`. -/
theorem abs_equatorial_offset_le (n : ℕ) : |((n / 2 : ℕ) : ℝ) - n / 2| ≤ 1 / 2 := by
  have h1 : 2 * (n / 2) ≤ n := by omega
  have h2 : n ≤ 2 * (n / 2) + 1 := by omega
  have h1' : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

end DepolarizingCriterion
