-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.EdgeRemainder
public import DepolarizingCriterion.Foundations.TwoUseObstruction
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The crossing of an adjacent Dicke pair exists and is unique (Section 7)
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace DepolarizingCriterion

/-- The ratio as a function of the visibility, by the block formula. -/
noncomputable def dickeCurve (n k : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (n / 2 + 1), ∑ b ∈ Finset.range (n - 2 * r),
    blockTransition n k t r b ^ 2 / (blockBase n k t r b + blockBase n k t r (b + 1))

theorem dickeRatio_eq_dickeCurve {n k : ℕ} (hk : k < n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    dickeRatio n k t ht0.le ht1.le = dickeCurve n k t := dickeRatio_eq_blocks hk ht0 ht1

theorem dickeRatio_mono (n k : ℕ) {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h1 : t₂ ≤ 1) :
    dickeRatio n k t₁ h0 (h12.trans h1) ≤ dickeRatio n k t₂ (h0.trans h12) h1 :=
  sldRatio_depol_tensorPow_mono n t₁ t₂ h0 h12 h1 _ _

private theorem crossing_unitWeight_analyticAt
    (n k r b g h : ℕ) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => unitWeight n k t r b g h) x := by
  have hid : AnalyticAt ℝ (fun t : ℝ => t) x := analyticAt_id
  have hp : AnalyticAt ℝ (fun t : ℝ => (1 + t) / 2) x :=
    (analyticAt_const.add hid).div_const
  have hq : AnalyticAt ℝ (fun t : ℝ => (1 - t) / 2) x :=
    (analyticAt_const.sub hid).div_const
  have hcore :
      AnalyticAt ℝ
        (fun t : ℝ =>
          ((1 + t) / 2 * ((1 - t) / 2)) ^ r *
            ((1 - t) / 2) ^ (n - 2 * r - (g + h)) * t ^ (g + h)) x :=
    (((hp.mul hq).pow r).mul (hq.pow (n - 2 * r - (g + h)))).mul
      (hid.pow (g + h))
  unfold unitWeight
  exact ((((hcore.mul analyticAt_const).mul analyticAt_const).mul
    analyticAt_const).mul analyticAt_const).div_const

private theorem crossing_unitBase_analyticAt
    (n k r b : ℕ) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => unitBase n k t r b) x := by
  unfold unitBase
  apply Finset.analyticAt_fun_sum
  intro g _hg
  apply Finset.analyticAt_fun_sum
  intro h _hh
  exact crossing_unitWeight_analyticAt n k r b g h x

private theorem crossing_unitTransition_analyticAt
    (n k r b : ℕ) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => unitTransition n k t r b) x := by
  have hs :
      AnalyticAt ℝ
        (fun t : ℝ =>
          ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
            unitWeight n k t r b g h * ((h : ℝ) / (g + 1))) x := by
    apply Finset.analyticAt_fun_sum
    intro g _hg
    apply Finset.analyticAt_fun_sum
    intro h _hh
    exact (crossing_unitWeight_analyticAt n k r b g h x).mul analyticAt_const
  unfold unitTransition
  exact analyticAt_const.mul hs

private theorem crossing_blockBase_analyticAt
    (n k r b : ℕ) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => blockBase n k t r b) x := by
  have hc : AnalyticAt ℝ (fun _ : ℝ => blockMult n r) x := analyticAt_const
  simp only [blockBase_eq]
  exact hc.mul (crossing_unitBase_analyticAt n k r b x)

private theorem crossing_blockTransition_analyticAt
    (n k r b : ℕ) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => blockTransition n k t r b) x := by
  have hc : AnalyticAt ℝ (fun _ : ℝ => blockMult n r) x := analyticAt_const
  simp only [blockTransition_eq]
  exact hc.mul (crossing_unitTransition_analyticAt n k r b x)

private theorem crossing_curve_analyticAt_of_base_pos
    (n k : ℕ) (t : ℝ)
    (hpos : ∀ r, 2 * r ≤ n → ∀ b, 0 < blockBase n k t r b) :
    AnalyticAt ℝ (dickeCurve n k) t := by
  unfold dickeCurve
  apply Finset.analyticAt_fun_sum
  intro r hr
  have hr' : 2 * r ≤ n := by
    have hrange : r < n / 2 + 1 := Finset.mem_range.mp hr
    omega
  apply Finset.analyticAt_fun_sum
  intro b _hb
  exact ((crossing_blockTransition_analyticAt n k r b t).pow 2).div
    ((crossing_blockBase_analyticAt n k r b t).add
      (crossing_blockBase_analyticAt n k r (b + 1) t))
    (ne_of_gt (add_pos (hpos r hr' b) (hpos r hr' (b + 1))))

/-- The ratio is an analytic function of the visibility. -/
theorem dickeCurve_analyticOnNhd (n k : ℕ) : AnalyticOnNhd ℝ (dickeCurve n k) (Set.Ioo 0 1) := by
  intro t ht
  apply crossing_curve_analyticAt_of_base_pos n k t
  intro r hr b
  exact blockBase_pos ht.1 ht.2 hr b

private theorem crossing_unitTransition_zero (n k r b : ℕ) :
    unitTransition n k 0 r b = 0 := by
  have hs :
      (∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
        unitWeight n k 0 r b g h * ((h : ℝ) / (g + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro g _hg
    apply Finset.sum_eq_zero
    intro h _hh
    by_cases hh0 : h = 0
    · simp [hh0]
    · have hgh : g + h ≠ 0 := by omega
      have hw : unitWeight n k 0 r b g h = 0 := by
        unfold unitWeight
        rw [zero_pow hgh]
        simp
      rw [hw, zero_mul]
  unfold unitTransition
  rw [hs, mul_zero]

private theorem crossing_unitBase_pos_zero (n k r b : ℕ) :
    0 < unitBase n k 0 r b := by
  unfold unitBase
  apply Finset.sum_pos'
  · intro g _hg
    exact Finset.sum_nonneg fun h _hh =>
      unitWeight_nonneg (by norm_num) (by norm_num) r b g h
  · refine ⟨0, by simp, ?_⟩
    apply Finset.sum_pos'
    · intro h _hh
      exact unitWeight_nonneg (by norm_num) (by norm_num) r b 0 h
    · refine ⟨0, by simp, ?_⟩
      simp only [unitWeight, add_zero, sub_zero, zero_add, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, mul_one, div_one]
      positivity

private theorem crossing_blockBase_pos_zero
    (n k : ℕ) {r : ℕ} (hr : 2 * r ≤ n) (b : ℕ) :
    0 < blockBase n k 0 r b := by
  rw [blockBase_eq]
  exact mul_pos (blockMult_pos hr) (crossing_unitBase_pos_zero n k r b)

private theorem crossing_curve_zero (n k : ℕ) :
    dickeCurve n k 0 = 0 := by
  simp [dickeCurve, blockTransition_eq, crossing_unitTransition_zero]

/-- The ratio tends to 0 at visibility 0. -/
theorem dickeCurve_tendsto_zero {n k : ℕ} (hk : k < n) :
    Tendsto (dickeCurve n k) (𝓝[>] 0) (𝓝 0) := by
  have ha : AnalyticAt ℝ (dickeCurve n k) (0 : ℝ) := by
    apply crossing_curve_analyticAt_of_base_pos n k 0
    intro r hr b
    exact crossing_blockBase_pos_zero n k hr b
  have hlim :
      Tendsto (dickeCurve n k) (𝓝 (0 : ℝ)) (𝓝 (dickeCurve n k 0)) :=
    ha.continuousAt
  rw [crossing_curve_zero n k] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

private theorem crossing_blockMult_zero (n : ℕ) :
    blockMult n 0 = 1 := by
  simp only [blockMult, Nat.cast_zero, mul_zero, sub_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one]
  exact div_self (by positivity)

private theorem crossing_unitWeight_one
    {n k b g h : ℕ} (hk : k ≤ n) (hb : b ≤ n) :
    unitWeight n k 1 0 b g h =
      if b = k ∧ g = k ∧ h = n - k then 1 else 0 := by
  by_cases he : b = k ∧ g = k ∧ h = n - k
  · rcases he with ⟨rfl, rfl, rfl⟩
    simp [unitWeight, Nat.add_sub_of_le hk]
  · rw [if_neg he]
    by_cases hbg : b < g
    · simp [unitWeight, Nat.choose_eq_zero_of_lt hbg]
    by_cases hkg : k < g
    · simp [unitWeight, Nat.choose_eq_zero_of_lt hkg]
    by_cases hbh : n - b < h
    · simp [unitWeight, Nat.choose_eq_zero_of_lt hbh]
    by_cases hkh : n - k < h
    · simp [unitWeight, Nat.choose_eq_zero_of_lt hkh]
    have hexp : n - (g + h) ≠ 0 := by omega
    simp [unitWeight, hexp]

private theorem crossing_blockBase_one
    {n k b : ℕ} (hk : k ≤ n) (hb : b ≤ n) :
    blockBase n k 1 0 b = if b = k then 1 else 0 := by
  have hkmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hhmem : n - k ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (by omega)
  rw [blockBase_eq, crossing_blockMult_zero, one_mul]
  unfold unitBase
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single (n - k)]
    · simp [crossing_unitWeight_one hk hb]
    · intro h _hh hne
      simp [crossing_unitWeight_one hk hb, hne]
    · intro hn
      exact False.elim (hn hhmem)
  · intro g _hg hne
    apply Finset.sum_eq_zero
    intro h _hh
    simp [crossing_unitWeight_one hk hb, hne]
  · intro hn
    exact False.elim (hn hkmem)

private theorem crossing_blockTransition_one
    {n k : ℕ} (hk : k < n) :
    blockTransition n k 1 0 k = 1 := by
  have hkmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hhmem : n - k ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (by omega)
  have hsum :
      (∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
        unitWeight n k 1 0 k g h * ((h : ℝ) / (g + 1))) =
      ((n - k : ℕ) : ℝ) / ((k : ℝ) + 1) := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single (n - k)]
      · simp [crossing_unitWeight_one hk.le hk.le]
      · intro h _hh hne
        simp [crossing_unitWeight_one hk.le hk.le, hne]
      · intro hn
        exact False.elim (hn hhmem)
    · intro g _hg hne
      apply Finset.sum_eq_zero
      intro h _hh
      simp [crossing_unitWeight_one hk.le hk.le, hne]
    · intro hn
      exact False.elim (hn hkmem)
  have hkn : 0 < (n : ℝ) - k := by
    have hcast : (k : ℝ) < n := by exact_mod_cast hk
    linarith
  have hkp : 0 < (k : ℝ) + 1 := by positivity
  have hsqrt :
      Real.sqrt (((k : ℝ) + 1) * (k + 1) /
        (((n : ℝ) - k) * (n - k))) =
      ((k : ℝ) + 1) / ((n : ℝ) - k) := by
    have harg :
        ((k : ℝ) + 1) * (k + 1) / (((n : ℝ) - k) * (n - k)) =
          (((k : ℝ) + 1) / ((n : ℝ) - k)) ^ 2 := by
      rw [div_pow]
      ring
    rw [harg, Real.sqrt_sq (div_pos hkp hkn).le]
  rw [blockTransition_eq, crossing_blockMult_zero, one_mul]
  unfold unitTransition
  rw [hsum]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  rw [hsqrt, Nat.cast_sub hk.le]
  field_simp [ne_of_gt hkn, ne_of_gt hkp] <;> ring

private theorem crossing_edge_le_curve
    {n k : ℕ} (hk : k < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blockTransition n k t 0 k ^ 2 /
        (blockBase n k t 0 k + blockBase n k t 0 (k + 1)) ≤
      dickeCurve n k t := by
  have hnonneg (r : ℕ) (hr : r ∈ Finset.range (n / 2 + 1)) (b : ℕ) :
      0 ≤ blockTransition n k t r b ^ 2 /
        (blockBase n k t r b + blockBase n k t r (b + 1)) := by
    have hr' : 2 * r ≤ n := by
      have hrange : r < n / 2 + 1 := Finset.mem_range.mp hr
      omega
    exact div_nonneg (sq_nonneg _)
      (add_nonneg (blockBase_nonneg ht0 ht1 hr' b)
        (blockBase_nonneg ht0 ht1 hr' (b + 1)))
  have hzero : (0 : ℕ) ∈ Finset.range (n / 2 + 1) := by simp
  unfold dickeCurve
  calc
    _ ≤ ∑ b ∈ Finset.range (n - 2 * 0),
        blockTransition n k t 0 b ^ 2 /
          (blockBase n k t 0 b + blockBase n k t 0 (b + 1)) := by
      exact Finset.single_le_sum (fun b _hb => hnonneg 0 hzero b)
        (by simpa using hk)
    _ ≤ _ := by
      exact Finset.single_le_sum
        (f := fun r : ℕ =>
          ∑ b ∈ Finset.range (n - 2 * r),
            blockTransition n k t r b ^ 2 /
              (blockBase n k t r b + blockBase n k t r (b + 1)))
        (fun r hr => Finset.sum_nonneg fun b _hb => hnonneg r hr b) hzero

/-- The ratio is above every number below 1 near visibility 1. -/
theorem dickeCurve_eventually_gt {n k : ℕ} (hk : k < n) {c : ℝ} (hc : c < 1) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), c < dickeCurve n k t := by
  have hbase : blockBase n k 1 0 k = 1 := by
    simpa using crossing_blockBase_one hk.le hk.le
  have hnext : blockBase n k 1 0 (k + 1) = 0 := by
    simpa [show k + 1 ≠ k by omega] using
      crossing_blockBase_one hk.le (Nat.succ_le_of_lt hk)
  have htrans : blockTransition n k 1 0 k = 1 :=
    crossing_blockTransition_one hk
  let f : ℝ → ℝ := fun t =>
    blockTransition n k t 0 k ^ 2 /
      (blockBase n k t 0 k + blockBase n k t 0 (k + 1))
  have hf : ContinuousAt f 1 := by
    dsimp only [f]
    exact ((crossing_blockTransition_analyticAt n k 0 k 1).continuousAt.pow 2).div
      ((crossing_blockBase_analyticAt n k 0 k 1).continuousAt.add
        (crossing_blockBase_analyticAt n k 0 (k + 1) 1).continuousAt)
      (by rw [hbase, hnext]; norm_num)
  have hf1 : f 1 = 1 := by
    dsimp only [f]
    rw [htrans, hbase, hnext]
    norm_num
  have hnear : ∀ᶠ t in 𝓝 (1 : ℝ), c < f t := by
    exact hf.eventually (lt_mem_nhds (by simpa only [hf1] using hc))
  have hnear' : ∀ᶠ t in 𝓝[<] (1 : ℝ), c < f t :=
    hnear.filter_mono nhdsWithin_le_nhds
  have hzero : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear', hzero, self_mem_nhdsWithin] with t hct ht0 ht1
  exact hct.trans_le (crossing_edge_le_curve hk ht0.le (show t < 1 from ht1).le)

private theorem crossing_curve_exists_small {n k : ℕ} (hk : k < n) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ dickeCurve n k t < 1 / 2 := by
  have hsmall :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), dickeCurve n k t < (1 / 2 : ℝ) :=
    (dickeCurve_tendsto_zero hk).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hltone : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hevent :
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 < t ∧ t < 1 ∧ dickeCurve n k t < (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, hltone, hsmall] with t ht0 ht1 hct
    exact ⟨ht0, ht1, hct⟩
  exact hevent.exists

private theorem crossing_curve_monoOn {n k : ℕ} (hk : k < n) :
    MonotoneOn (dickeCurve n k) (Set.Ioo 0 1) := by
  intro s hs t ht hst
  calc
    dickeCurve n k s = dickeRatio n k s hs.1.le hs.2.le :=
      (dickeRatio_eq_dickeCurve hk hs.1 hs.2).symm
    _ ≤ dickeRatio n k t ht.1.le ht.2.le :=
      dickeRatio_mono n k hs.1.le hst ht.2.le
    _ = dickeCurve n k t := dickeRatio_eq_dickeCurve hk ht.1 ht.2

private theorem crossing_curve_no_flat
    {n k : ℕ} (hk : k < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hab : a < b)
    (hfa : dickeCurve n k a = 1 / 2)
    (hfb : dickeCurve n k b = 1 / 2) : False := by
  have hm : MonotoneOn (dickeCurve n k) (Set.Ioo 0 1) :=
    crossing_curve_monoOn hk
  have ham : a < (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 < b := by linarith
  have hmid : (a + b) / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨ha.1.trans ham, hmb.trans hb.2⟩
  have hlocal :
      dickeCurve n k =ᶠ[𝓝 ((a + b) / 2)] (fun _ : ℝ => (1 / 2 : ℝ)) := by
    have hleft : ∀ᶠ x in 𝓝 ((a + b) / 2), a < x :=
      lt_mem_nhds ham
    have hright : ∀ᶠ x in 𝓝 ((a + b) / 2), x < b :=
      gt_mem_nhds hmb
    filter_upwards [hleft, hright] with x hax hxb
    have hx : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨ha.1.trans hax, hxb.trans hb.2⟩
    apply le_antisymm
    · calc
        dickeCurve n k x ≤ dickeCurve n k b := hm hx hb hxb.le
        _ = 1 / 2 := hfb
    · calc
        (1 / 2 : ℝ) = dickeCurve n k a := hfa.symm
        _ ≤ dickeCurve n k x := hm ha hx hax.le
  have hconst :
      AnalyticOnNhd ℝ (fun _ : ℝ => (1 / 2 : ℝ)) (Set.Ioo 0 1) := by
    intro x _hx
    exact analyticAt_const
  have hall :
      Set.EqOn (dickeCurve n k) (fun _ : ℝ => (1 / 2 : ℝ)) (Set.Ioo 0 1) :=
    (dickeCurve_analyticOnNhd n k).eqOn_of_preconnected_of_eventuallyEq
      hconst isPreconnected_Ioo hmid hlocal
  obtain ⟨s, hs0, hs1, hsmall⟩ := crossing_curve_exists_small hk
  have heq : dickeCurve n k s = 1 / 2 := hall ⟨hs0, hs1⟩
  linarith

/-- **For every adjacent Dicke pair the ratio takes the value 1/2 at exactly one visibility.** -/
theorem exists_unique_dicke_crossing {n k : ℕ} (hk : k < n) :
    ∃! t : ℝ, ∃ (h0 : 0 < t) (h1 : t < 1), 2 * dickeRatio n k t h0.le h1.le = 1 := by
  obtain ⟨a, ha0, ha1, haval⟩ := crossing_curve_exists_small hk
  have hlarge :
      ∀ᶠ t in 𝓝[<] (1 : ℝ), (1 / 2 : ℝ) < dickeCurve n k t :=
    dickeCurve_eventually_gt hk (by norm_num)
  have hafter : ∀ᶠ t in 𝓝[<] (1 : ℝ), a < t :=
    (lt_mem_nhds ha1).filter_mono nhdsWithin_le_nhds
  have hbex :
      ∃ b : ℝ, a < b ∧ b < 1 ∧ (1 / 2 : ℝ) < dickeCurve n k b := by
    have hevent :
        ∀ᶠ b in 𝓝[<] (1 : ℝ),
          a < b ∧ b < 1 ∧ (1 / 2 : ℝ) < dickeCurve n k b := by
      filter_upwards [hafter, self_mem_nhdsWithin, hlarge] with b hab hb1 hbval
      exact ⟨hab, hb1, hbval⟩
    exact hevent.exists
  obtain ⟨b, hab, hb1, hbval⟩ := hbex
  have hcont : ContinuousOn (dickeCurve n k) (Set.Icc a b) := by
    intro x hx
    exact ((dickeCurve_analyticOnNhd n k) x
      ⟨ha0.trans_le hx.1, hx.2.trans_lt hb1⟩).continuousAt.continuousWithinAt
  have htarget :
      (1 / 2 : ℝ) ∈ Set.Icc (dickeCurve n k a) (dickeCurve n k b) :=
    ⟨haval.le, hbval.le⟩
  obtain ⟨t, ht, htval⟩ := intermediate_value_Icc hab.le hcont htarget
  have ht0 : 0 < t := ha0.trans_le ht.1
  have ht1 : t < 1 := ht.2.trans_lt hb1
  refine ⟨t, ?_, ?_⟩
  · refine ⟨ht0, ht1, ?_⟩
    rw [dickeRatio_eq_dickeCurve hk ht0 ht1]
    linarith
  · intro s hs
    obtain ⟨hs0, hs1, hsval⟩ := hs
    have hsval' : dickeCurve n k s = 1 / 2 := by
      rw [dickeRatio_eq_dickeCurve hk hs0 hs1] at hsval
      linarith
    rcases lt_trichotomy s t with hst | hst | hts
    · exact False.elim
        (crossing_curve_no_flat hk ⟨hs0, hs1⟩ ⟨ht0, ht1⟩ hst hsval' htval)
    · exact hst
    · exact False.elim
        (crossing_curve_no_flat hk ⟨ht0, ht1⟩ ⟨hs0, hs1⟩ hts htval hsval')

end DepolarizingCriterion
