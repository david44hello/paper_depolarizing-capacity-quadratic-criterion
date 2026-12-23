-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.MainTerm
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The limit of the completed square (Section 7)

Let `F(t) = (2 t ^ 2 - 1) / (t ^ 2 (1 - t ^ 2))` and `t_n = T + O(1 / n)`. Then `n (trialLinear - trialQuadratic - 1)`
tends to `F(T)`. At `T ^ 2 = 1 / 2` the numbers `n ^ 2 (trialLinear - trialQuadratic - 1) - n F(t_n)` tend to `-2`.
-/

@[expose] public section

open Filter Asymptotics Topology
open scoped BigOperators

namespace DepolarizingCriterion

open MainPart

private theorem tail_tendsto {c : ℝ} (hc : 0 < c) (D : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ D * Real.exp (-(c * n))) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D : ℝ) c hc
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).mul_const (Real.exp (2 * c))
  rw [zero_mul] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [Real.rpow_natCast, mul_assoc, ← Real.exp_add]
  congr 2
  ring

section Sequence

variable {k : ℕ → ℕ} {t : ℕ → ℝ} {T M : ℝ}

/-- The parameters are in the region from some `n` on. -/
private theorem eventually_params (hT0 : 0 < T) (hT1 : T < 1) (hk : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - n / 2| ≤ M)
    (htT : Tendsto t atTop (𝓝 T)) : ∀ᶠ n : ℕ in atTop, 8 ≤ n ∧ k n < n ∧ |(k n : ℝ) - n / 2| ≤ M ∧
      T / 2 ≤ t n ∧ t n ≤ (1 + T) / 2 := by
  have h1 : ∀ᶠ n : ℕ in atTop, 2 * M < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have h2 := htT.eventually (Ioo_mem_nhds (show T / 2 < T by linarith) (show T < (1 + T) / 2 by linarith))
  filter_upwards [hk, h1, h2, eventually_ge_atTop 8] with n g1 g2 g3 g4
  refine ⟨g4, ?_, g1, g3.1.le, g3.2.le⟩
  have := (abs_le.mp g1).2
  have h3 : (k n : ℝ) < n := by linarith
  exact_mod_cast h3

private theorem bounded_of_cont {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (region T M))
    (hev : ∀ᶠ n : ℕ in atTop, 8 ≤ n ∧ k n < n ∧ |(k n : ℝ) - n / 2| ≤ M ∧ T / 2 ≤ t n ∧ t n ≤ (1 + T) / 2) :
    (fun n : ℕ => f (1 / (n : ℝ)) ((k n : ℝ) - n / 2) (t n)) =O[atTop] fun _ => (1 : ℝ) := by
  obtain ⟨C, -, hC⟩ := region_bound hf
  refine IsBigO.of_bound C (hev.mono fun n hn => ?_)
  obtain ⟨h1, -, h2, h3, h4⟩ := hn
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast h1
  rw [Real.norm_eq_abs, norm_one, mul_one]
  exact hC _ _ _ (by positivity) (one_div_le_one_div_of_le (by norm_num) hnR) h2 h3 h4

/-- The main part of the completed square. -/
private noncomputable def mainPart (n k : ℕ) (t : ℝ) : ℝ :=
  4 * Real.sqrt ((1 + 2 * (1 / (n : ℝ)) + 2 * (1 / (n : ℝ)) * ((k : ℝ) - n / 2)) *
    (1 - 2 * (1 / (n : ℝ)) * ((k : ℝ) - n / 2))) * mainLinear n k t - mainQuadratic n k t

/-- The exact form of the main part. -/
private theorem mainPart_eq {n k : ℕ} {t T M : ℝ} (hT0 : 0 < T) (hT1 : T < 1) (hn : 8 ≤ n)
    (ht0 : T / 2 ≤ t) (ht1 : t ≤ (1 + T) / 2) :
    mainPart n k t - (1 + rate t * (1 / (n : ℝ)) + second ((k : ℝ) - n / 2) t * (1 / (n : ℝ)) ^ 2) =
      4 * ((Real.sqrt ((1 + 2 * (1 / (n : ℝ)) + 2 * (1 / (n : ℝ)) * ((k : ℝ) - n / 2)) *
        (1 - 2 * (1 / (n : ℝ)) * ((k : ℝ) - n / 2))) - rootPoly (1 / (n : ℝ)) ((k : ℝ) - n / 2)) *
          linValue (1 / (n : ℝ)) ((k : ℝ) - n / 2) t) -
        (1 / (n : ℝ)) ^ 2 * (quadInv (1 / (n : ℝ)) ((k : ℝ) - n / 2) t * (n * inverseMoment n t - 1 / t)) +
        (1 / (n : ℝ)) ^ 3 * remAll (1 / (n : ℝ)) ((k : ℝ) - n / 2) t := by
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hv1 : 1 / (n : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hnR
  have hv0 : 0 < 1 / (n : ℝ) := by positivity
  have ht0' : 0 < t := by linarith
  have ht1' : t < 1 := by linarith
  have hs : 1 - t ^ 2 ≠ 0 := by nlinarith
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := levelMoment_values (n := n) (by omega) t
  have hNv : (n : ℝ) = 1 / (1 / (n : ℝ)) := by rw [one_div_one_div]
  have hJ : 1 / (n : ℝ) * inverseMoment n t = (1 / (n : ℝ)) ^ 2 * (n * inverseMoment n t) := by
    field_simp
  unfold mainPart mainLinear mainQuadratic
  rw [h0]
  generalize levelMoment n t 1 = l1 at *
  generalize levelMoment n t 2 = l2 at *
  generalize levelMoment n t 3 = l3 at *
  generalize levelMoment n t 4 = l4 at *
  generalize levelMoment n t 5 = l5 at *
  generalize inverseMoment n t = J at *
  generalize (k : ℝ) - n / 2 = m at *
  generalize Real.sqrt ((1 + 2 * (1 / (n : ℝ)) + 2 * (1 / (n : ℝ)) * m) * (1 - 2 * (1 / (n : ℝ)) * m)) = X at *
  generalize hv : 1 / (n : ℝ) = v at *
  rw [hNv] at h1 h2 h3 h4 h5
  have e1 := value_all (m := m) hv0.ne' ht0'.ne' hs (by linarith) (by linarith) (by linarith) (by linarith) h1 h2 h3 h4 h5
  have e2 := lin_eq_linValue (m := m) hv0.ne' ht0'.ne' hs (by linarith) (by linarith) (by linarith) (by linarith) h1 h2 h3
  rw [e2] at e1
  linear_combination e1 + 4 * X * e2 - quadInv v m t * hJ

private theorem mainPart_isBigO (hT0 : 0 < T) (hT1 : T < 1) (hk : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - n / 2| ≤ M)
    (ht : (fun n => t n - T) =O[atTop] fun n : ℕ => 1 / (n : ℝ)) (htT : Tendsto t atTop (𝓝 T)) :
    (fun n : ℕ => mainPart n (k n) (t n) - (1 + rate (t n) * (1 / (n : ℝ)) +
      second ((k n : ℝ) - n / 2) (t n) * (1 / (n : ℝ)) ^ 2)) =O[atTop] fun n : ℕ => (1 / (n : ℝ)) ^ 3 := by
  have hev := eventually_params hT0 hT1 hk htT
  have hv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hM : 0 ≤ M := by
    obtain ⟨n, hn⟩ := hk.exists
    exact (abs_nonneg _).trans hn
  obtain ⟨C, v₀, hC, hv₀, hroot⟩ := abs_sqrt_sub_rootPoly_le M hM
  have b1 := bounded_of_cont (linValue_cont (M := M) hT0 hT1) hev
  have b2 := bounded_of_cont (quadInv_cont (M := M) hT0 hT1) hev
  have b3 := bounded_of_cont (remAll_cont (M := M) hT0 hT1) hev
  have r1 : (fun n : ℕ => Real.sqrt ((1 + 2 * (1 / (n : ℝ)) + 2 * (1 / (n : ℝ)) * ((k n : ℝ) - n / 2)) *
      (1 - 2 * (1 / (n : ℝ)) * ((k n : ℝ) - n / 2))) - rootPoly (1 / (n : ℝ)) ((k n : ℝ) - n / 2)) =O[atTop]
      fun n : ℕ => (1 / (n : ℝ)) ^ 3 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hk, hv.eventually (Iio_mem_nhds hv₀)] with n h1 h2
    have h3 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / (n : ℝ)) ^ 3)]
    exact hroot _ _ h3 (le_of_lt h2) h1
  have hinvT : (fun n : ℕ => 1 / T - 1 / t n) =O[atTop] fun n : ℕ => 1 / (n : ℝ) := by
    have h1 : (fun n : ℕ => (T * t n)⁻¹) =O[atTop] fun _ => (1 : ℝ) :=
      ((tendsto_const_nhds.mul htT).inv₀ (mul_ne_zero hT0.ne' hT0.ne')).isBigO_one ℝ
    refine ((h1.mul ht).congr' ?_ (Eventually.of_forall fun n => one_mul _))
    filter_upwards [hev] with n hn
    have h2 : t n ≠ 0 := by have := hn.2.2.2.1; linarith
    field_simp
  have r2 : (fun n : ℕ => (n : ℝ) * inverseMoment n (t n) - 1 / t n) =O[atTop] fun n : ℕ => 1 / (n : ℝ) :=
    ((inverse_levelMoment_isBigO hT0 hT1 ht).add hinvT).congr_left fun n => by unfold inverseMoment; ring
  have hv2 := isBigO_refl (fun n : ℕ => (1 / (n : ℝ)) ^ 2) atTop
  have hv3 := isBigO_refl (fun n : ℕ => (1 / (n : ℝ)) ^ 3) atTop
  have s1 := ((r1.mul b1).const_mul_left 4).congr_right fun n => mul_one _
  have s2 := (hv2.mul (b2.mul r2)).congr_right (g₂ := fun n : ℕ => (1 / (n : ℝ)) ^ 3) fun n => by ring
  have s3 := (hv3.mul b3).congr_right fun n => mul_one _
  refine ((s1.sub s2).add s3).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev] with n hn
  exact (mainPart_eq (M := M) hT0 hT1 hn.1 hn.2.2.2.1 hn.2.2.2.2).symm

/-- The difference between the completed square and its main part is negligible. -/
private theorem trial_sub_mainPart_tendsto (hT0 : 0 < T) (hT1 : T < 1)
    (hk : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - n / 2| ≤ M) (htT : Tendsto t atTop (𝓝 T)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (trialLinear n (k n) (t n) - trialQuadratic n (k n) (t n) -
      mainPart n (k n) (t n))) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_trialQuadratic_bound (M := M) hT0 hT1
  obtain ⟨C₂, hC₂, h₂⟩ := exists_trialLinear_bound (M := M) hT0 hT1
  have hc : 0 < T ^ 2 / 64 := by positivity
  have hlim := (tail_tendsto hc 14).const_mul (C₁ + C₂)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_params hT0 hT1 hk htT] with n hn
  obtain ⟨g1, g2, g3, g4, g5⟩ := hn
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have k1 := h₁ n (k n) (t n) g1 g2.le g3 g4 g5
  have k2 := h₂ n (k n) (t n) g1 g2 g3 g4 g5
  set e : ℝ := Real.exp (-(n * t n ^ 2 / 16)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hee : e ≤ Real.exp (-(T ^ 2 / 64 * n)) := by
    rw [he]
    refine Real.exp_le_exp.mpr ?_
    have h3 : (T / 2) ^ 2 ≤ t n ^ 2 := pow_le_pow_left₀ (by linarith) g4 2
    have h4 := mul_le_mul_of_nonneg_left h3 hnR
    linarith
  have h5 : |trialLinear n (k n) (t n) - trialQuadratic n (k n) (t n) - mainPart n (k n) (t n)| ≤
      (C₁ + C₂) * (((n : ℝ) + 2) ^ 12 * e) := by
    have h6 : ((n : ℝ) + 2) ^ 11 * e ≤ ((n : ℝ) + 2) ^ 12 * e :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) he0
    have h7 := mul_le_mul_of_nonneg_left h6 hC₁
    unfold mainPart
    obtain ⟨a1, a2⟩ := abs_le.mp k1
    obtain ⟨a3, a4⟩ := abs_le.mp k2
    rw [abs_le]
    constructor <;> linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
  calc
    _ ≤ ((n : ℝ) + 2) ^ 2 * ((C₁ + C₂) * (((n : ℝ) + 2) ^ 12 * Real.exp (-(T ^ 2 / 64 * n)))) := by
        refine mul_le_mul (pow_le_pow_left₀ hnR (by linarith) 2) (h5.trans ?_) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hee (by positivity)) (by positivity)
    _ = _ := by ring

/-- **The limit of the completed square.** -/
theorem trial_tendsto (hT0 : 0 < T) (hT1 : T < 1) (hk : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - n / 2| ≤ M)
    (ht : (fun n => t n - T) =O[atTop] fun n : ℕ => 1 / (n : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (trialLinear n (k n) (t n) - trialQuadratic n (k n) (t n) - 1)) atTop
      (𝓝 ((2 * T ^ 2 - 1) / (T ^ 2 * (1 - T ^ 2)))) ∧
    (T ^ 2 = 1 / 2 → Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (trialLinear n (k n) (t n) - trialQuadratic n (k n) (t n) - 1) -
      n * ((2 * t n ^ 2 - 1) / (t n ^ 2 * (1 - t n ^ 2)))) atTop (𝓝 (-2))) := by
  have hv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have htT : Tendsto t atTop (𝓝 T) := by
    have h1 := (ht.trans_tendsto hv).add_const T
    simpa using h1
  have hev := eventually_params hT0 hT1 hk htT
  have hmain := mainPart_isBigO hT0 hT1 hk ht htT
  have hneg := trial_sub_mainPart_tendsto hT0 hT1 hk htT
  have hsT : 1 - T ^ 2 ≠ 0 := by nlinarith
  have hden : T ^ 2 * (1 - T ^ 2) ≠ 0 := mul_ne_zero (by positivity) hsT
  have hdenlim : Tendsto (fun n => t n ^ 2 * (1 - t n ^ 2)) atTop (𝓝 (T ^ 2 * (1 - T ^ 2))) :=
    (htT.pow 2).mul (tendsto_const_nhds.sub (htT.pow 2))
  have hrate : Tendsto (fun n => rate (t n)) atTop (𝓝 ((2 * T ^ 2 - 1) / (T ^ 2 * (1 - T ^ 2)))) :=
    (((htT.pow 2).const_mul 2).sub_const 1).div hdenlim hden
  have hsec := bounded_of_cont (f := fun _ m t => second m t) (second_cont (M := M) hT0 hT1) hev
  have hn0 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 := (eventually_gt_atTop 0).mono fun n hn => by exact_mod_cast hn.ne'
  -- the error of the main part, times `n ^ 2`
  have herr : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (mainPart n (k n) (t n) - (1 + rate (t n) * (1 / (n : ℝ)) +
      second ((k n : ℝ) - n / 2) (t n) * (1 / (n : ℝ)) ^ 2))) atTop (𝓝 0) := by
    refine IsBigO.trans_tendsto ?_ hv
    refine ((isBigO_refl (fun n : ℕ => (n : ℝ) ^ 2) atTop).mul hmain).congr' EventuallyEq.rfl ?_
    filter_upwards [hn0] with n hn
    field_simp
  have htot := hneg.add herr
  rw [add_zero] at htot
  constructor
  · have h1 := (htot.mul hv).add (hrate.add (IsBigO.trans_tendsto ((hsec.mul (isBigO_refl _ atTop)).congr_right
      fun n => one_mul _) hv))
    rw [zero_mul, zero_add, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hn0] with n hn
    field_simp
    ring
  · intro hT2
    have h4 : Tendsto (fun n : ℕ => second ((k n : ℝ) - n / 2) (t n)) atTop (𝓝 (-2)) := by
      have h5 := bounded_of_cont (f := fun _ m t => (4 * m ^ 2 * t ^ 4 + t ^ 4 - t ^ 2 + 1) / (t ^ 4 * (1 - t ^ 2) ^ 2))
        (T := T) (M := M) (k := k) (t := t) (by
          refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
          obtain ⟨q0, q1, q2, q3, q4, q5⟩ := region_pos hT0 hT1 hp
          positivity) hev
      have h6 : Tendsto (fun n => (2 * t n ^ 2 - 1) ^ 2) atTop (𝓝 0) := by
        have := (((htT.pow 2).const_mul 2).sub_const 1).pow 2
        rw [hT2] at this
        simpa using this
      have h7 := IsBigO.trans_tendsto (((isBigO_refl (fun n => (2 * t n ^ 2 - 1) ^ 2) atTop).mul h5).congr_right
        fun n => mul_one _) h6
      have h8 := h7.const_sub (-2)
      rw [sub_zero] at h8
      refine h8.congr fun n => ?_
      unfold second
      ring
    have h9 := htot.add h4
    rw [zero_add] at h9
    refine h9.congr' ?_
    filter_upwards [hn0] with n hn
    change _ = (n : ℝ) ^ 2 * (trialLinear n (k n) (t n) - trialQuadratic n (k n) (t n) - 1) - n * rate (t n)
    generalize rate (t n) = z
    generalize second ((k n : ℝ) - n / 2) (t n) = y
    field_simp
    ring

end Sequence

end DepolarizingCriterion
