-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.Interfaces
public import DepolarizingCriterion.LaneB.Sec6Obstructions

/-!
# Lane B — Section 7: Adjacent Equatorial Dicke Exact Algebra & Second-Order Crossing Law (`c12`)
-/

@[expose] public section

open Filter
open scoped BigOperators Matrix Topology

namespace DepolarizingCriterion

private theorem dicke_det_identity (t z w : ℂ) :
    let p := (1 + t) / 2
    let q := (1 - t) / 2
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![p + q * z * w, t * w; t * z, q + p * z * w]
    M.det = p * q * (1 + z * w) ^ 2 := by
  dsimp only
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem dicke_cov_precision (t n l : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hn : 0 < n) (hl : 0 < l) (htl : t * l < n) :
    let cov : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 4 : ℝ) • !![n - l * t / (1 + t), l * t / (1 + t); l * t / (1 + t), l / (1 + t)]
    let Mr : Matrix (Fin 2) (Fin 2) ℝ :=
      (4 * t * n / (l * (n - t * l))) • !![(l / n) ^ 2, -(l / n); -(l / n), 1]
    cov * (Mr + Matrix.diagonal ![4 / n, 4 / l]) = 1 ∧
    (1 + t) / (l * t) - 1 / n - 1 / l = 1 / (t * l) - 1 / n := by
  intro cov Mr
  have ht_ne : t ≠ 0 := ne_of_gt ht0
  have h1t_ne : 1 + t ≠ 0 := by linarith
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have hl_ne : l ≠ 0 := ne_of_gt hl
  have hntl_ne : n - t * l ≠ 0 := by linarith
  set d : ℝ := n - t * l with hd
  have hd_ne : d ≠ 0 := by simp only [d]; linarith
  have h1 : cov * (Mr + Matrix.diagonal ![4 / n, 4 / l]) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cov, Mr, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    · rw [← hd]
      have hcalc : (4 : ℝ)⁻¹ * (n - l * t / (1 + t)) * (4 * t * n / (l * d) * (l / n) ^ 2 + 4 / n) +
          -((4 : ℝ)⁻¹ * (l * t / (1 + t)) * (4 * t * n / (l * d) * (l / n))) =
          ((1 + t) * d + t * l * (n - t * l - d)) / ((1 + t) * d) := by
        field_simp [ht_ne, h1t_ne, hn_ne, hl_ne, hd_ne]; ring
      rw [hcalc, hd]; field_simp [h1t_ne, hntl_ne]; ring
    · rw [← hd]
      have hcalc : -((4 : ℝ)⁻¹ * (n - l * t / (1 + t)) * (4 * t * n / (l * d) * (l / n))) +
          (4 : ℝ)⁻¹ * (l * t / (1 + t)) * (4 * t * n / (l * d) + 4 / l) =
          t * (d - (n - t * l)) / ((1 + t) * d) := by
        field_simp [ht_ne, h1t_ne, hn_ne, hl_ne, hd_ne]; ring
      rw [hcalc, hd]; ring
    · rw [← hd]
      have hcalc : (4 : ℝ)⁻¹ * (l * t / (1 + t)) * (4 * t * n / (l * d) * (l / n) ^ 2 + 4 / n) +
          -((4 : ℝ)⁻¹ * (l / (1 + t)) * (4 * t * n / (l * d) * (l / n))) =
          l * t * (d - (n - t * l)) / (n * (1 + t) * d) := by
        field_simp [ht_ne, h1t_ne, hn_ne, hl_ne, hd_ne]; ring
      rw [hcalc, hd]; ring
    · rw [← hd]
      have hcalc : -((4 : ℝ)⁻¹ * (l * t / (1 + t)) * (4 * t * n / (l * d) * (l / n))) +
          (4 : ℝ)⁻¹ * (l / (1 + t)) * (4 * t * n / (l * d) + 4 / l) =
          (d + t * (n - t * l)) / ((1 + t) * d) := by
        field_simp [ht_ne, h1t_ne, hn_ne, hl_ne, hd_ne]; ring
      rw [hcalc, hd]; field_simp [h1t_ne, hntl_ne]
  constructor
  · exact h1
  · field_simp [ht_ne, hn_ne, hl_ne]
    ring

private theorem dicke_trial_sq (n U V : ℝ) (hn : n ≠ 0) :
    ((1 + U / n) ^ 2 - (V / n) ^ 2) * (1 - U / n + V / n) ^ 2 =
      1 + 2 * V / n + (-2 * U ^ 2 + 2 * U * V) / n ^ 2 +
        (-2 * U ^ 2 * V + 4 * U * V ^ 2 - 2 * V ^ 3) / n ^ 3 +
        (U ^ 4 - 2 * U ^ 3 * V + 2 * U * V ^ 3 - V ^ 4) / n ^ 4 := by
  field_simp [hn]
  ring

private theorem dicke_m_cancel (n m ν : ℝ) (hn : n ≠ 0) :
    let c := m + 1 / 2
    (2 + (4 * c - 4 * ν) / n + (-4 * c ^ 2 + 4 * c - 2) / n ^ 2) -
      (1 + (4 * m - 2 * ν) / n + (4 - 4 * m) / n ^ 2) +
      (3 - 4 * m + 4 * m ^ 2) / n ^ 2 =
      1 + (2 - 2 * ν) / n - 2 / n ^ 2 := by
  dsimp only
  field_simp [hn]
  ring

private theorem dicke_slope_limit (h : ℝ) :
    Tendsto
      (fun n : ℕ =>
        (n : ℝ) ^ 2 *
          ((2 - 2 * ((1 / Real.sqrt 2 + h / (n : ℝ)) ^ (-2 : ℤ) - 1)) / (n : ℝ) -
            2 / (n : ℝ) ^ 2))
      atTop (nhds (8 * Real.sqrt 2 * h - 2)) := by
  have hinv_tendsto : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have htn_tendsto : Tendsto (fun n : ℕ => 1 / Real.sqrt 2 + h / (n : ℝ)) atTop
      (nhds (1 / Real.sqrt 2)) := by
    have h1 : Tendsto (fun n : ℕ => h / (n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv_tendsto.const_mul h
    simpa using tendsto_const_nhds.add h1
  have hsq_tendsto : Tendsto (fun n : ℕ => (1 / Real.sqrt 2 + h / (n : ℝ)) ^ 2) atTop
      (nhds ((1 / Real.sqrt 2) ^ 2)) := htn_tendsto.pow 2
  have hsq_val : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq_val] at hsq_tendsto
  have hnum_tendsto : Tendsto (fun n : ℕ => 4 * Real.sqrt 2 * h + 4 * h ^ 2 / (n : ℝ)) atTop
      (nhds (4 * Real.sqrt 2 * h)) := by
    have h1 : Tendsto (fun n : ℕ => 4 * h ^ 2 / (n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv_tendsto.const_mul (4 * h ^ 2)
    simpa using tendsto_const_nhds.add h1
  have hquot : Tendsto
      (fun n : ℕ =>
        (4 * Real.sqrt 2 * h + 4 * h ^ 2 / (n : ℝ)) / (1 / Real.sqrt 2 + h / (n : ℝ)) ^ 2 - 2)
      atTop (nhds (4 * Real.sqrt 2 * h / (1 / 2 : ℝ) - 2)) :=
    (hnum_tendsto.div hsq_tendsto (by norm_num)).sub tendsto_const_nhds
  have hlim_eq : 4 * Real.sqrt 2 * h / (1 / 2 : ℝ) - 2 = 8 * Real.sqrt 2 * h - 2 := by ring
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < 1 / Real.sqrt 2 + h / (n : ℝ) :=
    htn_tendsto.eventually (Ioi_mem_nhds (by positivity))
  filter_upwards [hev_pos, eventually_ge_atTop 1] with n hpos hn1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn1)
  have hx_ne : 1 / Real.sqrt 2 + h / (n : ℝ) ≠ 0 := ne_of_gt hpos
  have hzpow : (1 / Real.sqrt 2 + h / (n : ℝ)) ^ (-2 : ℤ) =
      ((1 / Real.sqrt 2 + h / (n : ℝ)) ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  rw [hzpow]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2]
  have hrt2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hden_ne : (n : ℝ) + Real.sqrt 2 * h ≠ 0 := by
    have h1 : 1 / Real.sqrt 2 + h / (n : ℝ) = ((n : ℝ) + Real.sqrt 2 * h) / (Real.sqrt 2 * (n : ℝ)) := by
      field_simp [hn_ne, hrt2_ne]
    intro h0
    rw [h1, h0, zero_div] at hx_ne
    exact hx_ne rfl
  field_simp [hn_ne, hx_ne, hrt2_ne, hden_ne]
  ring_nf
  simp only [hsq3, hsq2]
  ring

private theorem dicke_second_order_from_moments (B : DickeMomentInput) (h : ℝ) :
    Tendsto
      (fun n : ℕ =>
        let tn := 1 / Real.sqrt 2 + h / (n : ℝ)
        if htn : 0 ≤ tn ∧ tn ≤ 1 then
          (n : ℝ) ^ 2 * (2 * equatorialDickeRatio n tn htn.1 htn.2 - 1)
        else 0)
      atTop (nhds (8 * Real.sqrt 2 * h - 2)) := by
  have hinv_tendsto : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have htn_tendsto : Tendsto (fun n : ℕ => 1 / Real.sqrt 2 + h / (n : ℝ)) atTop
      (nhds (1 / Real.sqrt 2)) := by
    have h1 : Tendsto (fun n : ℕ => h / (n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv_tendsto.const_mul h
    simpa using tendsto_const_nhds.add h1
  have h0_lt : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have h1_lt : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hev_in : ∀ᶠ n : ℕ in atTop,
      0 ≤ 1 / Real.sqrt 2 + h / (n : ℝ) ∧ 1 / Real.sqrt 2 + h / (n : ℝ) ≤ 1 := by
    filter_upwards [htn_tendsto.eventually (Ioo_mem_nhds h0_lt h1_lt)] with n ⟨hlo, hhi⟩
    exact ⟨le_of_lt hlo, le_of_lt hhi⟩
  have hcomb :
      Tendsto
        (fun n : ℕ =>
          let m := dickeOffset n
          let c := m + 1 / 2
          let ν := (1 / Real.sqrt 2 + h / (n : ℝ)) ^ (-2 : ℤ) - 1
          (n : ℝ) ^ 2 *
              (B.linTerm n h -
                (2 + (4 * c - 4 * ν) / (n : ℝ) + (-4 * c ^ 2 + 4 * c - 2) / (n : ℝ) ^ 2)) -
            (n : ℝ) ^ 2 *
              (B.quadTerm n h -
                (1 + (4 * m - 2 * ν) / (n : ℝ) + (4 - 4 * m) / (n : ℝ) ^ 2)) +
            (n : ℝ) ^ 2 *
              (B.remTerm n h - (3 - 4 * m + 4 * m ^ 2) / (n : ℝ) ^ 2) +
            (n : ℝ) ^ 2 * ((2 - 2 * ν) / (n : ℝ) - 2 / (n : ℝ) ^ 2))
        atTop (nhds (0 - 0 + 0 + (8 * Real.sqrt 2 * h - 2))) :=
    (((B.lin_asymptotic h).sub (B.quad_asymptotic h)).add (B.rem_asymptotic h)).add
      (dicke_slope_limit h)
  have hlim_simp : (0 : ℝ) - 0 + 0 + (8 * Real.sqrt 2 * h - 2) = 8 * Real.sqrt 2 * h - 2 := by
    ring
  rw [hlim_simp] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hev_in, B.completed_square h, eventually_ge_atTop 1] with n htn hcs hn1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn1)
  dsimp only
  simp only [htn, and_self, ↓reduceDIte]
  rw [hcs htn.1 htn.2]
  have hcan := dicke_m_cancel (n : ℝ) (dickeOffset n) ((1 / Real.sqrt 2 + h / (n : ℝ)) ^ (-2 : ℤ) - 1) hn_ne
  dsimp only at hcan
  linear_combination -(n : ℝ) ^ 2 * hcan

theorem c12_equatorial_dicke_algebra_and_asymptotics :
    (∀ t z w : ℂ,
      let p := (1 + t) / 2
      let q := (1 - t) / 2
      let M : Matrix (Fin 2) (Fin 2) ℂ := !![p + q * z * w, t * w; t * z, q + p * z * w]
      M.det = p * q * (1 + z * w) ^ 2) ∧
    (∀ t n l : ℝ, 0 < t → t < 1 → 0 < n → 0 < l → t * l < n →
      let cov : Matrix (Fin 2) (Fin 2) ℝ :=
        (1 / 4 : ℝ) • !![n - l * t / (1 + t), l * t / (1 + t); l * t / (1 + t), l / (1 + t)]
      let Mr : Matrix (Fin 2) (Fin 2) ℝ :=
        (4 * t * n / (l * (n - t * l))) • !![(l / n) ^ 2, -(l / n); -(l / n), 1]
      cov * (Mr + Matrix.diagonal ![4 / n, 4 / l]) = 1 ∧
      (1 + t) / (l * t) - 1 / n - 1 / l = 1 / (t * l) - 1 / n) ∧
    (∀ n U V : ℝ, n ≠ 0 →
      ((1 + U / n) ^ 2 - (V / n) ^ 2) * (1 - U / n + V / n) ^ 2 =
        1 + 2 * V / n + (-2 * U ^ 2 + 2 * U * V) / n ^ 2 +
          (-2 * U ^ 2 * V + 4 * U * V ^ 2 - 2 * V ^ 3) / n ^ 3 +
          (U ^ 4 - 2 * U ^ 3 * V + 2 * U * V ^ 3 - V ^ 4) / n ^ 4) ∧
    (∀ n m ν : ℝ, n ≠ 0 →
      let c := m + 1 / 2
      (2 + (4 * c - 4 * ν) / n + (-4 * c ^ 2 + 4 * c - 2) / n ^ 2) -
        (1 + (4 * m - 2 * ν) / n + (4 - 4 * m) / n ^ 2) +
        (3 - 4 * m + 4 * m ^ 2) / n ^ 2 =
        1 + (2 - 2 * ν) / n - 2 / n ^ 2) ∧
    (∀ h : ℝ,
      Tendsto
        (fun n : ℕ =>
          (n : ℝ) ^ 2 *
            ((2 - 2 * ((1 / Real.sqrt 2 + h / (n : ℝ)) ^ (-2 : ℤ) - 1)) / (n : ℝ) -
              2 / (n : ℝ) ^ 2))
        atTop (nhds (8 * Real.sqrt 2 * h - 2))) ∧
    (∀ (n : ℕ) (t₁ t₂ : ℝ) (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h1 : t₂ ≤ 1),
      equatorialDickeRatio n t₁ h0 (le_trans h12 h1) ≤
        equatorialDickeRatio n t₂ (le_trans h0 h12) h1) ∧
    (∀ (B : DickeMomentInput) (h : ℝ),
      Tendsto
        (fun n : ℕ =>
          let tn := 1 / Real.sqrt 2 + h / (n : ℝ)
          if htn : 0 ≤ tn ∧ tn ≤ 1 then
            (n : ℝ) ^ 2 * (2 * equatorialDickeRatio n tn htn.1 htn.2 - 1)
          else 0)
        atTop (nhds (8 * Real.sqrt 2 * h - 2))) ∧
    (∀ (B : DickeMomentInput) (tn : ℕ → ℝ),
      (∀ᶠ n in atTop, ∃ (h0 : 0 < tn n) (h1 : tn n < 1),
        2 * equatorialDickeRatio n (tn n) (le_of_lt h0) (le_of_lt h1) = 1) →
      Tendsto tn atTop (nhds (1 / Real.sqrt 2)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (tn n - 1 / Real.sqrt 2))
        atTop (nhds (1 / (4 * Real.sqrt 2))) ∧
      (∀ᶠ n in atTop, 1 / Real.sqrt 2 < tn n)) := by
  have hmono : ∀ (n : ℕ) (t₁ t₂ : ℝ) (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h1 : t₂ ≤ 1),
      equatorialDickeRatio n t₁ h0 (le_trans h12 h1) ≤
        equatorialDickeRatio n t₂ (le_trans h0 h12) h1 := by
    intro n t₁ t₂ h0 h12 h1
    exact sldRatio_depol_tensorPow_mono n t₁ t₂ h0 h12 h1 _ _
  refine ⟨dicke_det_identity, dicke_cov_precision, dicke_trial_sq, dicke_m_cancel,
    dicke_slope_limit, hmono, dicke_second_order_from_moments, ?_⟩
  intro B tn hcross
  set hStar : ℝ := 1 / (4 * Real.sqrt 2)
  have hStar_pos : 0 < hStar := by positivity
  have hscaled : Tendsto (fun n : ℕ => (n : ℝ) * (tn n - 1 / Real.sqrt 2)) atTop (nhds hStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set h₁ : ℝ := hStar - ε / 2
    set h₂ : ℝ := hStar + ε / 2
    have hlim1 : 8 * Real.sqrt 2 * h₁ - 2 < 0 := by
      have hrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have h1 : 8 * Real.sqrt 2 * hStar = 2 := by
        simp only [hStar]; field_simp [hrt]; ring
      have : 8 * Real.sqrt 2 * h₁ - 2 = -(4 * Real.sqrt 2 * ε) := by
        simp only [h₁]; linarith [h1]
      rw [this]; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have hlim2 : 0 < 8 * Real.sqrt 2 * h₂ - 2 := by
      have hrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have h1 : 8 * Real.sqrt 2 * hStar = 2 := by
        simp only [hStar]; field_simp [hrt]; ring
      have : 8 * Real.sqrt 2 * h₂ - 2 = 4 * Real.sqrt 2 * ε := by
        simp only [h₂]; linarith [h1]
      rw [this]; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have hinv_tendsto : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h0_lt : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    have h1_lt : (1 / Real.sqrt 2 : ℝ) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have hev1_in : ∀ᶠ n : ℕ in atTop,
        0 ≤ 1 / Real.sqrt 2 + h₁ / (n : ℝ) ∧ 1 / Real.sqrt 2 + h₁ / (n : ℝ) ≤ 1 := by
      have ht : Tendsto (fun n : ℕ => 1 / Real.sqrt 2 + h₁ / (n : ℝ)) atTop (nhds (1 / Real.sqrt 2)) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add (hinv_tendsto.const_mul h₁)
      filter_upwards [ht.eventually (Ioo_mem_nhds h0_lt h1_lt)] with n ⟨a, b⟩
      exact ⟨le_of_lt a, le_of_lt b⟩
    have hev2_in : ∀ᶠ n : ℕ in atTop,
        0 ≤ 1 / Real.sqrt 2 + h₂ / (n : ℝ) ∧ 1 / Real.sqrt 2 + h₂ / (n : ℝ) ≤ 1 := by
      have ht : Tendsto (fun n : ℕ => 1 / Real.sqrt 2 + h₂ / (n : ℝ)) atTop (nhds (1 / Real.sqrt 2)) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add (hinv_tendsto.const_mul h₂)
      filter_upwards [ht.eventually (Ioo_mem_nhds h0_lt h1_lt)] with n ⟨a, b⟩
      exact ⟨le_of_lt a, le_of_lt b⟩
    have hev1_neg := (dicke_second_order_from_moments B h₁).eventually (Iio_mem_nhds hlim1)
    have hev2_pos := (dicke_second_order_from_moments B h₂).eventually (Ioi_mem_nhds hlim2)
    have hall : ∀ᶠ n : ℕ in atTop, dist ((n : ℝ) * (tn n - 1 / Real.sqrt 2)) hStar < ε := by
      filter_upwards [hcross, hev1_in, hev2_in, hev1_neg, hev2_pos, eventually_ge_atTop 1]
        with n ⟨h0, h1, hcr⟩ hin1 hin2 hneg1 hpos2 hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn_pos 2
      dsimp only at hneg1 hpos2
      simp only [hin1, and_self, ↓reduceDIte] at hneg1
      simp only [hin2, and_self, ↓reduceDIte] at hpos2
      have hlt1 : 2 * equatorialDickeRatio n (1 / Real.sqrt 2 + h₁ / (n : ℝ)) hin1.1 hin1.2 < 1 := by
        nlinarith
      have hgt2 : 1 < 2 * equatorialDickeRatio n (1 / Real.sqrt 2 + h₂ / (n : ℝ)) hin2.1 hin2.2 := by
        nlinarith
      have hlo : 1 / Real.sqrt 2 + h₁ / (n : ℝ) < tn n := by
        by_contra hle; push Not at hle
        have hm := hmono n (tn n) (1 / Real.sqrt 2 + h₁ / (n : ℝ)) (le_of_lt h0) hle hin1.2
        linarith
      have hhi : tn n < 1 / Real.sqrt 2 + h₂ / (n : ℝ) := by
        by_contra hle; push Not at hle
        have hm := hmono n (1 / Real.sqrt 2 + h₂ / (n : ℝ)) (tn n) hin2.1 hle (le_of_lt h1)
        linarith
      have hlo' : h₁ < (n : ℝ) * (tn n - 1 / Real.sqrt 2) := by
        have := mul_lt_mul_of_pos_left (sub_lt_sub_right hlo (1 / Real.sqrt 2)) hn_pos
        have hmul : (n : ℝ) * (1 / Real.sqrt 2 + h₁ / (n : ℝ) - 1 / Real.sqrt 2) = h₁ := by
          field_simp [ne_of_gt hn_pos]; ring
        linarith
      have hhi' : (n : ℝ) * (tn n - 1 / Real.sqrt 2) < h₂ := by
        have := mul_lt_mul_of_pos_left (sub_lt_sub_right hhi (1 / Real.sqrt 2)) hn_pos
        have hmul : (n : ℝ) * (1 / Real.sqrt 2 + h₂ / (n : ℝ) - 1 / Real.sqrt 2) = h₂ := by
          field_simp [ne_of_gt hn_pos]; ring
        linarith
      rw [Real.dist_eq, abs_lt]
      simp only [h₁, h₂] at hlo' hhi'
      constructor <;> linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp hall
    exact ⟨N, hN⟩
  have htn_lim : Tendsto tn atTop (nhds (1 / Real.sqrt 2)) := by
    have hdiv : Tendsto (fun n : ℕ => ((n : ℝ) * (tn n - 1 / Real.sqrt 2)) * ((1 : ℝ) / (n : ℝ)))
        atTop (nhds (hStar * 0)) :=
      hscaled.mul tendsto_one_div_atTop_nhds_zero_nat
    rw [mul_zero] at hdiv
    have hsub : Tendsto (fun n : ℕ => tn n - 1 / Real.sqrt 2) atTop (nhds 0) := by
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn1)
      field_simp [hn_ne]
    simpa using hsub.add (tendsto_const_nhds (x := 1 / Real.sqrt 2))
  have habove : ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt 2 < tn n := by
    filter_upwards [hscaled.eventually (Ioi_mem_nhds hStar_pos), eventually_ge_atTop 1]
      with n hpos hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    nlinarith
  exact ⟨htn_lim, hscaled, habove⟩

end DepolarizingCriterion
