-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.MainCoefficients

/-!
# Bounds for the coefficients of the main part (Section 7)
-/

@[expose] public section

namespace DepolarizingCriterion

namespace MainPart

/-! ### Bounds on the region -/

/-- The region of the parameters `(v, m, t)`. -/
def region (T M : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc 0 (1 / 8) ×ˢ Set.Icc (-M) M ×ˢ Set.Icc (T / 2) ((1 + T) / 2)

theorem region_isCompact (T M : ℝ) : IsCompact (region T M) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem region_pos {T M : ℝ} (hT0 : 0 < T) (hT1 : T < 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ region T M) :
    0 < p.2.2 ∧ 0 < 1 - p.1 ∧ 0 < 1 - 2 * p.1 ∧ 0 < 1 - 3 * p.1 ∧ 0 < 1 + p.1 ∧ 0 < 1 - p.2.2 ^ 2 := by
  obtain ⟨⟨h1, h2⟩, -, h3, h4⟩ := hp
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have h5 : p.2.2 < 1 := by linarith
  have h6 : 0 < p.2.2 := by linarith
  nlinarith

/-- A function that is continuous on the region is bounded there. -/
theorem region_bound {T M : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (region T M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v m t : ℝ, 0 ≤ v → v ≤ 1 / 8 → |m| ≤ M → T / 2 ≤ t → t ≤ (1 + T) / 2 → |f v m t| ≤ C := by
  obtain ⟨C, hC⟩ := (region_isCompact T M).exists_bound_of_continuousOn hf
  refine ⟨max C 0, le_max_right _ _, fun v m t h1 h2 h3 h4 h5 => ?_⟩
  have := hC (v, m, t) ⟨⟨h1, h2⟩, ⟨(abs_le.mp h3).1, (abs_le.mp h3).2⟩, h4, h5⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

section Continuity

variable {T M : ℝ}

/-- The proof that a quotient with a positive denominator is continuous on the region. -/
macro "region_div" : tactic => `(tactic|
  (refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
   obtain ⟨q0, q1, q2, q3, q4, q5⟩ := region_pos (by assumption) (by assumption) hp
   positivity))

theorem c10_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c10 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c10; region_div

theorem c11_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c11 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c11; fun_prop

theorem c20_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c20 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c20; region_div

theorem c21_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c21 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c21; region_div

theorem c22_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c22 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c22; region_div

theorem c30_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c30 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c30; region_div

theorem c31_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c31 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c31; region_div

theorem c32_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c32 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c32; region_div

theorem c33_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c33 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c33; region_div

theorem c40_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c40 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c40; region_div

theorem c41_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c41 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c41; region_div

theorem c42_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c42 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c42; region_div

theorem c43_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c43 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c43; region_div

theorem c44_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => c44 p.1 p.2.1 p.2.2) (region T M) := by
  unfold c44; region_div

theorem al_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => al p.1 p.2.1) (region T M) := by
  unfold al; fun_prop

theorem be_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => be p.1 p.2.2) (region T M) := by
  unfold be; region_div

theorem wt_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => wt p.1 p.2.2) (region T M) := by
  unfold wt; region_div

theorem ga_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => ga p.1 p.2.1 p.2.2) (region T M) := by
  have := be_cont (M := M) hT0 hT1
  unfold ga
  region_div

theorem quad0_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => quad0 p.1 p.2.1 p.2.2) (region T M) := by
  have := al_cont (M := M) hT0 hT1
  have := be_cont (M := M) hT0 hT1
  have := wt_cont (M := M) hT0 hT1
  have := c21_cont (M := M) hT0 hT1
  have := c30_cont (M := M) hT0 hT1
  have := c10_cont (M := M) hT0 hT1
  unfold quad0
  fun_prop

theorem quad1_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => quad1 p.1 p.2.1 p.2.2) (region T M) := by
  have := al_cont (M := M) hT0 hT1
  have := be_cont (M := M) hT0 hT1
  have := wt_cont (M := M) hT0 hT1
  have := c22_cont (M := M) hT0 hT1
  have := c31_cont (M := M) hT0 hT1
  have := c11_cont (M := M) hT0 hT1
  have := c40_cont (M := M) hT0 hT1
  have := c20_cont (M := M) hT0 hT1
  unfold quad1
  fun_prop

theorem quad2_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => quad2 p.1 p.2.1 p.2.2) (region T M) := by
  have := al_cont (M := M) hT0 hT1
  have := be_cont (M := M) hT0 hT1
  have := wt_cont (M := M) hT0 hT1
  have := c10_cont (M := M) hT0 hT1
  have := c32_cont (M := M) hT0 hT1
  have := c41_cont (M := M) hT0 hT1
  have := c21_cont (M := M) hT0 hT1
  unfold quad2
  fun_prop

theorem quad3_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => quad3 p.1 p.2.1 p.2.2) (region T M) := by
  have := al_cont (M := M) hT0 hT1
  have := be_cont (M := M) hT0 hT1
  have := wt_cont (M := M) hT0 hT1
  have := c11_cont (M := M) hT0 hT1
  have := c20_cont (M := M) hT0 hT1
  have := c33_cont (M := M) hT0 hT1
  have := c42_cont (M := M) hT0 hT1
  have := c22_cont (M := M) hT0 hT1
  unfold quad3
  fun_prop

theorem quad4_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => quad4 p.1 p.2.1 p.2.2) (region T M) := by
  have := al_cont (M := M) hT0 hT1
  have := be_cont (M := M) hT0 hT1
  have := wt_cont (M := M) hT0 hT1
  have := c21_cont (M := M) hT0 hT1
  have := c43_cont (M := M) hT0 hT1
  unfold quad4
  fun_prop

theorem quad5_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => quad5 p.1 p.2.1 p.2.2) (region T M) := by
  have := al_cont (M := M) hT0 hT1
  have := be_cont (M := M) hT0 hT1
  have := wt_cont (M := M) hT0 hT1
  have := c22_cont (M := M) hT0 hT1
  have := c44_cont (M := M) hT0 hT1
  unfold quad5
  fun_prop

theorem lin1_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => lin1 p.1 p.2.1 p.2.2) (region T M) := by
  have := al_cont (M := M) hT0 hT1
  have := be_cont (M := M) hT0 hT1
  have := wt_cont (M := M) hT0 hT1
  have := ga_cont (M := M) hT0 hT1
  unfold lin1
  fun_prop

theorem lin2_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => lin2 p.1 p.2.1 p.2.2) (region T M) := by
  have := al_cont (M := M) hT0 hT1
  have := be_cont (M := M) hT0 hT1
  have := wt_cont (M := M) hT0 hT1
  have := ga_cont (M := M) hT0 hT1
  unfold lin2
  fun_prop

theorem lin3_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => lin3 p.1 p.2.1 p.2.2) (region T M) := by
  have := al_cont (M := M) hT0 hT1
  have := be_cont (M := M) hT0 hT1
  have := wt_cont (M := M) hT0 hT1
  have := ga_cont (M := M) hT0 hT1
  unfold lin3
  fun_prop

theorem lin0_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => lin0 p.1 p.2.1 p.2.2) (region T M) := by
  have := al_cont (M := M) hT0 hT1
  have := be_cont (M := M) hT0 hT1
  have := wt_cont (M := M) hT0 hT1
  unfold lin0
  refine ContinuousOn.neg ?_
  region_div

theorem quadInv_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => quadInv p.1 p.2.1 p.2.2) (region T M) := by
  have := al_cont (M := M) hT0 hT1
  have := c20_cont (M := M) hT0 hT1
  unfold quadInv
  region_div

theorem remTwo_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => remTwo p.1 p.2.1 p.2.2) (region T M) := by
  unfold remTwo; region_div

theorem remThree_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => remThree p.1 p.2.1 p.2.2) (region T M) := by
  unfold remThree; region_div

theorem remFour_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => remFour p.1 p.2.1 p.2.2) (region T M) := by
  unfold remFour; region_div

theorem remFive_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => remFive p.1 p.2.1 p.2.2) (region T M) := by
  unfold remFive; region_div

theorem remSix_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => remSix p.1 p.2.1 p.2.2) (region T M) := by
  unfold remSix; region_div

theorem remLin_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => remLin p.1 p.2.1 p.2.2) (region T M) := by
  unfold remLin; region_div

theorem remInv_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => remInv p.1 p.2.1 p.2.2) (region T M) := by
  unfold remInv; region_div

theorem remAll_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => remAll p.1 p.2.1 p.2.2) (region T M) := by
  have := remTwo_cont (M := M) hT0 hT1
  have := remThree_cont (M := M) hT0 hT1
  have := remFour_cont (M := M) hT0 hT1
  have := remFive_cont (M := M) hT0 hT1
  have := remSix_cont (M := M) hT0 hT1
  have := remLin_cont (M := M) hT0 hT1
  have := remInv_cont (M := M) hT0 hT1
  unfold remAll
  fun_prop

theorem linValue_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => linValue p.1 p.2.1 p.2.2) (region T M) := by
  unfold linValue; region_div

theorem second_cont (hT0 : 0 < T) (hT1 : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => second p.2.1 p.2.2) (region T M) := by
  unfold second
  refine ContinuousOn.sub (by fun_prop) ?_
  region_div

end Continuity

private theorem rootRemainder_le {M K m v : ℝ} (hM : 0 ≤ M) (hK : K = 2 + 4 * M + 4 * M ^ 2) (hm1 : -M ≤ m) (hm2 : m ≤ M)
    (hmm : m ^ 2 ≤ M ^ 2) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 4) :
    |2 * m + 2 * m ^ 2 - 2 * (m + m ^ 2) ^ 2 * v| ≤ K ^ 3 := by
  have hK2 : 2 ≤ K := by rw [hK]; nlinarith [mul_nonneg hM hM]
  have hu : |m + m ^ 2| ≤ K / 4 := by
    rw [abs_le]; constructor <;> rw [hK] <;> nlinarith [sq_nonneg m, sq_nonneg M]
  generalize hz : m + m ^ 2 = u at hu
  have hexp : 2 * m + 2 * m ^ 2 - 2 * u ^ 2 * v = 2 * u - 2 * (u ^ 2 * v) := by rw [← hz]; ring
  rw [hexp]
  clear hexp hz hmm hm1 hm2 hK
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  have h3 : u ^ 2 ≤ (K / 4) ^ 2 := sq_le_sq' (by linarith) h2
  have h4 : 0 ≤ u ^ 2 * v := by positivity
  have h5 : u ^ 2 * v ≤ (K / 4) ^ 2 * (1 / 4) := mul_le_mul h3 hv1 hv0 (by positivity)
  have h6 : 2 * K ^ 2 ≤ K ^ 3 := by
    have : K ^ 3 = K * K ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hK2 (by positivity)
  have h7 : 2 * K ≤ K ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hK2 (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-- The square root of `(1 + 2 v + 2 v m) (1 - 2 v m)` to second order. -/
theorem abs_sqrt_sub_rootPoly_le (M : ℝ) (hM : 0 ≤ M) : ∃ C v₀ : ℝ, 0 ≤ C ∧ 0 < v₀ ∧ ∀ v m : ℝ, 0 ≤ v → v ≤ v₀ → |m| ≤ M →
    |Real.sqrt ((1 + 2 * v + 2 * v * m) * (1 - 2 * v * m)) - rootPoly v m| ≤ C * v ^ 3 := by
  set K : ℝ := 2 + 4 * M + 4 * M ^ 2 with hK
  have hK2 : 2 ≤ K := by nlinarith [mul_nonneg hM hM]
  refine ⟨K ^ 3 + K ^ 3, 1 / (2 * K), by positivity, by positivity, fun v m hv0 hv hm => ?_⟩
  have hvK : v * K ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hv; linarith
  have hv1 : v ≤ 1 / 4 := by nlinarith
  obtain ⟨hm1, hm2⟩ := abs_le.mp hm
  have hmm : m ^ 2 ≤ M ^ 2 := sq_le_sq' hm1 hm2
  set w : ℝ := 2 * v - 4 * m * v ^ 2 - 4 * m ^ 2 * v ^ 2 with hw
  have hvv : v ^ 2 ≤ v := by nlinarith
  have hvv0 : 0 ≤ v ^ 2 := sq_nonneg v
  have hwabs : |w| ≤ K * v := by
    rw [abs_le]
    constructor
    · have h1 : m * v ^ 2 ≤ M * v := by nlinarith [mul_le_mul hm2 hvv hvv0 hM]
      have h2 : m ^ 2 * v ^ 2 ≤ M ^ 2 * v := mul_le_mul hmm hvv hvv0 (sq_nonneg M)
      rw [hw, hK]; nlinarith
    · have h1 : -(M * v) ≤ m * v ^ 2 := by
        have : -m * v ^ 2 ≤ M * v := mul_le_mul (by linarith) hvv hvv0 hM
        linarith
      have h2 : 0 ≤ m ^ 2 * v ^ 2 := by positivity
      rw [hw, hK]; nlinarith [mul_nonneg (mul_nonneg hM hM) hv0]
  have hw2 : |w| ≤ 1 / 2 := hwabs.trans (by linarith)
  obtain ⟨hwa, hwb⟩ := abs_le.mp hw2
  have hprod : (1 + 2 * v + 2 * v * m) * (1 - 2 * v * m) = 1 + w := by rw [hw]; ring
  rw [hprod]
  set s : ℝ := Real.sqrt (1 + w) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + w := Real.sq_sqrt (by linarith)
  set p : ℝ := 1 + w / 2 - w ^ 2 / 8 with hp
  have hp1 : 1 / 2 ≤ p := by rw [hp]; nlinarith
  have h3 : (s - p) * (s + p) = w ^ 3 * (1 / 8 - w / 64) := by
    have : (s - p) * (s + p) = s ^ 2 - p ^ 2 := by ring
    rw [this, hs2, hp]; ring
  have h4 : |s - p| ≤ |w| ^ 3 := by
    have h5 : |s - p| * (1 / 2) ≤ |w| ^ 3 * (1 / 4) := by
      calc
        _ ≤ |s - p| * |s + p| := mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith) (abs_nonneg _)
        _ = |w| ^ 3 * |1 / 8 - w / 64| := by rw [← abs_mul, h3, abs_mul, abs_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith) (by positivity)
    nlinarith [pow_nonneg (abs_nonneg w) 3]
  have h6 : |w| ^ 3 ≤ K ^ 3 * v ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hwabs 3
  have h7 : p - rootPoly v m = v ^ 3 * (2 * m + 2 * m ^ 2 - 2 * (m + m ^ 2) ^ 2 * v) := by
    rw [hp, hw]; unfold rootPoly; ring
  have h8 : |p - rootPoly v m| ≤ K ^ 3 * v ^ 3 := by
    rw [h7, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ v ^ 3), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact rootRemainder_le hM hK hm1 hm2 hmm hv0 hv1
  calc
    |s - rootPoly v m| = |(s - p) + (p - rootPoly v m)| := by ring_nf
    _ ≤ |s - p| + |p - rootPoly v m| := abs_add_le _ _
    _ ≤ (K ^ 3 + K ^ 3) * v ^ 3 := by linarith [h4.trans h6]

end MainPart

end DepolarizingCriterion
