-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Typical words

For independent letters with the entropy `H` nearly all words of length `m` have a probability between
`exp (-m (H + δ))` and `exp (-m (H - δ))`.
-/

@[expose] public section

open Filter Topology

namespace DepolarizingCriterion

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

private theorem word_weight_sum (f : Ω → ℝ) (m : ℕ) :
    (∑ w : Fin m → Ω, ∏ i, f (w i)) = (∑ x, f x) ^ m := by
  classical
  first
  | simpa [Fintype.piFinset_univ] using
      (Finset.prod_univ_sum
        (fun _ : Fin m => (Finset.univ : Finset Ω))
        (fun (_ : Fin m) (x : Ω) => f x)).symm
  | simpa [Fintype.piFinset_univ] using
      (Finset.sum_pow' (Finset.univ : Finset Ω) f m).symm

private theorem word_prob_sum {p : Ω → ℝ} (hsum : ∑ x, p x = 1) (m : ℕ) :
    (∑ w : Fin m → Ω, ∏ i, p (w i)) = 1 := by
  simpa [hsum] using word_weight_sum p m

private theorem word_exp_log {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    {m : ℕ} (w : Fin m → Ω) (hw : 0 < ∏ i, p (w i)) :
    Real.exp (∑ i, Real.log (p (w i))) = ∏ i, p (w i) := by
  classical
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  apply Real.exp_log
  have hne : p (w i) ≠ 0 := by
    intro hi
    exact (ne_of_gt hw) (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  rcases lt_or_eq_of_le (hp (w i)) with hi | hi
  · exact hi
  · exact (hne hi.symm).elim

private theorem sum_filter_le_of_pos_imp
    {α : Type*} [Fintype α] {a : α → ℝ} (ha : ∀ x, 0 ≤ a x)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, 0 < a x → P x → Q x) :
    (∑ x with P x, a x) ≤ ∑ x with Q x, a x := by
  classical
  simp only [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x _
  by_cases hP : P x
  · by_cases hQ : Q x
    · simp [hP, hQ]
    · have hn : ¬0 < a x := fun hx => hQ (hPQ x hx hP)
      have hz : a x = 0 := le_antisymm (le_of_not_gt hn) (ha x)
      simp [hP, hQ, hz]
  · by_cases hQ : Q x
    · simpa [hP, hQ] using ha x
    · simp [hP, hQ]

/-- The analytic input: a negative mean gives a strictly contracting exponential moment. -/
private theorem exists_exp_moment_lt_one {p f : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hf : (∑ x, p x * f x) < 0) :
    ∃ s : ℝ, 0 < s ∧ (∑ x, p x * Real.exp (s * f x)) < 1 := by
  classical
  let M : ℝ → ℝ := fun s => ∑ x, p x * Real.exp (s * f x)
  have hM0 : M 0 = 1 := by
    simpa [M] using hsum
  have hderiv : HasDerivAt M (∑ x, p x * f x) 0 := by
    dsimp only [M]
    apply HasDerivAt.fun_sum
    intro x _
    simpa using
      ((((hasDerivAt_id (0 : ℝ)).mul_const (f x)).exp).const_mul (p x))
  have hlim :
      Tendsto (fun s : ℝ => s⁻¹ * (M s - 1)) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ x, p x * f x)) := by
    simpa [hM0, smul_eq_mul] using hderiv.tendsto_slope_zero_right
  have hneg : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s⁻¹ * (M s - 1) < 0 :=
    hlim.eventually (gt_mem_nhds hf)
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s :=
    self_mem_nhdsWithin
  obtain ⟨s, hs, hsn⟩ := (hpos.and hneg).exists
  refine ⟨s, hs, ?_⟩
  change M s < 1
  by_contra h
  have hnonneg : 0 ≤ s⁻¹ * (M s - 1) :=
    mul_nonneg (inv_nonneg.mpr hs.le)
      (sub_nonneg.mpr (le_of_not_gt h))
  exact (not_lt_of_ge hnonneg) hsn

private theorem eventually_sum_nonneg_le {p f : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hf : (∑ x, p x * f x) < 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (∑ w : Fin m → Ω with 0 ≤ (∑ i, f (w i)), ∏ i, p (w i)) ≤ ε := by
  classical
  obtain ⟨s, hs, hs1⟩ := exists_exp_moment_lt_one hp hsum hf
  let a : ℝ := ∑ x, p x * Real.exp (s * f x)
  have ha0 : 0 ≤ a := by
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (Real.exp_nonneg _)
  have ha1 : a < 1 := hs1
  have hpow : ∀ᶠ m : ℕ in atTop, a ^ m < ε :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).eventually (gt_mem_nhds hε)
  filter_upwards [hpow] with m hm
  have hword (w : Fin m → Ω) (hw : 0 ≤ (∑ i, f (w i))) :
      (∏ i, p (w i)) ≤ ∏ i, p (w i) * Real.exp (s * f (w i)) := by
    have hexp : 1 ≤ Real.exp (s * (∑ i, f (w i))) := by
      calc
        1 = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (s * (∑ i, f (w i))) :=
          Real.exp_le_exp.mpr (mul_nonneg hs.le hw)
    calc
      (∏ i, p (w i)) ≤
          (∏ i, p (w i)) * Real.exp (s * (∑ i, f (w i))) :=
        le_mul_of_one_le_right
          (Finset.prod_nonneg fun i _ => hp (w i)) hexp
      _ = ∏ i, p (w i) * Real.exp (s * f (w i)) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
  calc
    (∑ w : Fin m → Ω with 0 ≤ (∑ i, f (w i)), ∏ i, p (w i)) ≤
        ∑ w : Fin m → Ω with 0 ≤ (∑ i, f (w i)),
          ∏ i, p (w i) * Real.exp (s * f (w i)) := by
      apply Finset.sum_le_sum
      intro w hw
      exact hword w (Finset.mem_filter.mp hw).2
    _ ≤ ∑ w : Fin m → Ω, ∏ i, p (w i) * Real.exp (s * f (w i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro w _ _
      exact Finset.prod_nonneg fun i _ =>
        mul_nonneg (hp (w i)) (Real.exp_nonneg _)
    _ = a ^ m := word_weight_sum (fun x => p x * Real.exp (s * f x)) m
    _ ≤ ε := hm.le

private theorem eventually_sum_neg_ge {p f : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hf : (∑ x, p x * f x) < 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      1 - ε ≤ ∑ w : Fin m → Ω with (∑ i, f (w i)) < 0, ∏ i, p (w i) := by
  classical
  filter_upwards [eventually_sum_nonneg_le hp hsum hf hε] with m hm
  have htotal :
      (∑ w : Fin m → Ω with 0 ≤ (∑ i, f (w i)), ∏ i, p (w i)) +
        (∑ w : Fin m → Ω with (∑ i, f (w i)) < 0, ∏ i, p (w i)) = 1 := by
    calc
      _ = ∑ w : Fin m → Ω, ∏ i, p (w i) := by
        simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : 0 ≤ (∑ i, f (w i))
        · simp [hw, not_lt.mpr hw]
        · simp [hw, lt_of_not_ge hw]
      _ = 1 := word_prob_sum hsum m
  linarith

theorem eventually_prob_le {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, 1 - ε ≤ ∑ w : Fin m → Ω with
      ∏ i, p (w i) ≤ Real.exp (-(m * (∑ x, Real.negMulLog (p x) - δ))), ∏ i, p (w i) := by
  classical
  let H : ℝ := ∑ x, Real.negMulLog (p x)
  let f : Ω → ℝ := fun x => Real.log (p x) + (H - δ)
  have hlog : (∑ x, p x * Real.log (p x)) = -H := by
    simp [H, Real.negMulLog, Finset.sum_neg_distrib]
  have hf : (∑ x, p x * f x) < 0 := by
    dsimp [f]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hsum, one_mul, hlog]
    linarith
  filter_upwards [eventually_sum_neg_ge hp hsum hf hε] with m hm
  change 1 - ε ≤ ∑ w : Fin m → Ω with
    ∏ i, p (w i) ≤ Real.exp (-((m : ℝ) * (H - δ))), ∏ i, p (w i)
  apply le_trans hm
  apply sum_filter_le_of_pos_imp
    (fun w => Finset.prod_nonneg fun i _ => hp (w i))
  intro w hw hfw
  have hfsum :
      (∑ i, f (w i)) =
        (∑ i, Real.log (p (w i))) + (m : ℝ) * (H - δ) := by
    simp [f, Finset.sum_add_distrib, nsmul_eq_mul, mul_sub]
  have hlogle :
      (∑ i, Real.log (p (w i))) ≤ -((m : ℝ) * (H - δ)) := by
    rw [hfsum] at hfw
    linarith
  calc
    (∏ i, p (w i)) = Real.exp (∑ i, Real.log (p (w i))) :=
      (word_exp_log hp w hw).symm
    _ ≤ Real.exp (-((m : ℝ) * (H - δ))) := Real.exp_le_exp.mpr hlogle

theorem eventually_le_prob {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, 1 - ε ≤ ∑ w : Fin m → Ω with
      Real.exp (-(m * (∑ x, Real.negMulLog (p x) + δ))) ≤ ∏ i, p (w i), ∏ i, p (w i) := by
  classical
  let H : ℝ := ∑ x, Real.negMulLog (p x)
  let f : Ω → ℝ := fun x => -Real.log (p x) - (H + δ)
  have hlog : (∑ x, p x * Real.log (p x)) = -H := by
    simp [H, Real.negMulLog, Finset.sum_neg_distrib]
  have hf : (∑ x, p x * f x) < 0 := by
    dsimp [f]
    simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, hsum, one_mul, hlog]
    linarith
  filter_upwards [eventually_sum_neg_ge hp hsum hf hε] with m hm
  change 1 - ε ≤ ∑ w : Fin m → Ω with
    Real.exp (-((m : ℝ) * (H + δ))) ≤ ∏ i, p (w i), ∏ i, p (w i)
  apply le_trans hm
  apply sum_filter_le_of_pos_imp
    (fun w => Finset.prod_nonneg fun i _ => hp (w i))
  intro w hw hfw
  have hfsum :
      (∑ i, f (w i)) =
        -(∑ i, Real.log (p (w i))) - (m : ℝ) * (H + δ) := by
    simp [f, Finset.sum_sub_distrib, Finset.sum_neg_distrib, nsmul_eq_mul, mul_add]
  have hlogle :
      -((m : ℝ) * (H + δ)) ≤ ∑ i, Real.log (p (w i)) := by
    rw [hfsum] at hfw
    linarith
  calc
    Real.exp (-((m : ℝ) * (H + δ))) ≤
        Real.exp (∑ i, Real.log (p (w i))) := Real.exp_le_exp.mpr hlogle
    _ = ∏ i, p (w i) := word_exp_log hp w hw

theorem card_le_prob {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) (m : ℕ) (h : ℝ) :
    ((Finset.univ.filter fun w : Fin m → Ω => Real.exp (-h) ≤ ∏ i, p (w i)).card : ℝ) ≤ Real.exp h := by
  classical
  let S : Finset (Fin m → Ω) :=
    Finset.univ.filter fun w => Real.exp (-h) ≤ ∏ i, p (w i)
  have hcard :
      (S.card : ℝ) * Real.exp (-h) ≤ ∑ w ∈ S, ∏ i, p (w i) := by
    calc
      (S.card : ℝ) * Real.exp (-h) = ∑ _w ∈ S, Real.exp (-h) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ S, ∏ i, p (w i) := by
        apply Finset.sum_le_sum
        intro w hw
        exact (Finset.mem_filter.mp hw).2
  have hmass : (∑ w ∈ S, ∏ i, p (w i)) ≤ 1 := by
    calc
      (∑ w ∈ S, ∏ i, p (w i)) ≤
          ∑ w : Fin m → Ω, ∏ i, p (w i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (show S ⊆ Finset.univ from Finset.subset_univ S)
        intro w _ _
        exact Finset.prod_nonneg fun i _ => hp (w i)
      _ = 1 := word_prob_sum hsum m
  have hbound : (S.card : ℝ) * Real.exp (-h) ≤ 1 :=
    hcard.trans hmass
  change (S.card : ℝ) ≤ Real.exp h
  calc
    (S.card : ℝ) = ((S.card : ℝ) * Real.exp (-h)) * Real.exp h := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ ≤ 1 * Real.exp h :=
      mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg h)
    _ = Real.exp h := one_mul _

end DepolarizingCriterion
