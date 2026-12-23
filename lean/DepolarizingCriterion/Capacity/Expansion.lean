-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Expansions up to third order

`Expansion L δ f a a₁ a₂` says that `f = a + a₁ + a₂` up to an error of order `δ³` along the filter `L`, where
`a` is a number, `a₁` is of order `δ` and `a₂` of order `δ²`.
-/

@[expose] public section

open Filter Asymptotics Topology

namespace DepolarizingCriterion

variable {ι : Type*}

/-- `f = a + a₁ + a₂ + O(δ³)` with `a₁ = O(δ)` and `a₂ = O(δ²)`. -/
structure Expansion (L : Filter ι) (δ f : ι → ℝ) (a : ℝ) (a₁ a₂ : ι → ℝ) : Prop where
  one : a₁ =O[L] δ
  two : a₂ =O[L] fun x => δ x ^ 2
  rem : (fun x => f x - (a + a₁ x + a₂ x)) =O[L] fun x => δ x ^ 3

namespace Expansion

variable {L : Filter ι} {δ f g : ι → ℝ} {a b : ℝ} {a₁ a₂ b₁ b₂ : ι → ℝ}

theorem small_one (hδ : Tendsto δ L (𝓝 0)) : δ =O[L] fun _ => (1 : ℝ) :=
  hδ.isBigO_one ℝ

theorem small_pow (hδ : Tendsto δ L (𝓝 0)) (m : ℕ) : (fun x => δ x ^ m) =O[L] fun _ => (1 : ℝ) := by
  have h := (small_one hδ).pow m
  simpa using h

theorem pow_le_pow_order (hδ : Tendsto δ L (𝓝 0)) (m j : ℕ) :
    (fun x => δ x ^ (m + j)) =O[L] fun x => δ x ^ m := by
  have h := (isBigO_refl (fun x => δ x ^ m) L).mul (small_pow hδ j)
  simpa [pow_add] using h

theorem const (c : ℝ) : Expansion L δ (fun _ => c) c (fun _ => 0) (fun _ => 0) :=
  ⟨isBigO_zero _ _, isBigO_zero _ _, by simpa using isBigO_zero _ _⟩

theorem first (h : f =O[L] δ) : Expansion L δ f 0 f (fun _ => 0) :=
  ⟨h, isBigO_zero _ _, by simpa using isBigO_zero _ _⟩

theorem second (h : f =O[L] fun x => δ x ^ 2) : Expansion L δ f 0 (fun _ => 0) f :=
  ⟨isBigO_zero _ _, h, by simpa using isBigO_zero _ _⟩

theorem add (hf : Expansion L δ f a a₁ a₂) (hg : Expansion L δ g b b₁ b₂) :
    Expansion L δ (fun x => f x + g x) (a + b) (fun x => a₁ x + b₁ x) (fun x => a₂ x + b₂ x) :=
  ⟨hf.one.add hg.one, hf.two.add hg.two, (hf.rem.add hg.rem).congr_left fun x => by ring⟩

theorem neg (hf : Expansion L δ f a a₁ a₂) :
    Expansion L δ (fun x => -f x) (-a) (fun x => -a₁ x) (fun x => -a₂ x) :=
  ⟨hf.one.neg_left, hf.two.neg_left, hf.rem.neg_left.congr_left fun x => by ring⟩

theorem sub (hf : Expansion L δ f a a₁ a₂) (hg : Expansion L δ g b b₁ b₂) :
    Expansion L δ (fun x => f x - g x) (a - b) (fun x => a₁ x - b₁ x) (fun x => a₂ x - b₂ x) :=
  ⟨hf.one.sub hg.one, hf.two.sub hg.two, (hf.rem.sub hg.rem).congr_left fun x => by ring⟩

theorem const_mul (c : ℝ) (hf : Expansion L δ f a a₁ a₂) :
    Expansion L δ (fun x => c * f x) (c * a) (fun x => c * a₁ x) (fun x => c * a₂ x) :=
  ⟨hf.one.const_mul_left c, hf.two.const_mul_left c, (hf.rem.const_mul_left c).congr_left fun x => by ring⟩

theorem bounded (hδ : Tendsto δ L (𝓝 0)) (hf : Expansion L δ f a a₁ a₂) : f =O[L] fun _ => (1 : ℝ) := by
  have h1 := hf.rem.trans (small_pow hδ 3)
  have h2 := hf.one.trans (small_one hδ)
  have h3 := hf.two.trans (small_pow hδ 2)
  have h4 : (fun _ : ι => a) =O[L] fun _ => (1 : ℝ) := isBigO_const_const a one_ne_zero L
  exact (h1.add ((h4.add h2).add h3)).congr_left fun x => by ring

theorem mul (hδ : Tendsto δ L (𝓝 0)) (hf : Expansion L δ f a a₁ a₂) (hg : Expansion L δ g b b₁ b₂) :
    Expansion L δ (fun x => f x * g x) (a * b) (fun x => a * b₁ x + a₁ x * b)
      (fun x => a * b₂ x + a₁ x * b₁ x + a₂ x * b) := by
  have h11 : (fun x => a₁ x * b₁ x) =O[L] fun x => δ x ^ 2 := (hf.one.mul hg.one).congr_right fun x => by ring
  have h12 : (fun x => a₁ x * b₂ x) =O[L] fun x => δ x ^ 3 := (hf.one.mul hg.two).congr_right fun x => by ring
  have h21 : (fun x => a₂ x * b₁ x) =O[L] fun x => δ x ^ 3 := (hf.two.mul hg.one).congr_right fun x => by ring
  have h22 : (fun x => a₂ x * b₂ x) =O[L] fun x => δ x ^ 3 :=
    ((hf.two.mul hg.two).congr_right fun x => by ring).trans (pow_le_pow_order hδ 3 1)
  have hr1 : (fun x => (f x - (a + a₁ x + a₂ x)) * g x) =O[L] fun x => δ x ^ 3 :=
    (hf.rem.mul (hg.bounded hδ)).congr_right fun x => by ring
  have hb : (fun x => a + a₁ x + a₂ x) =O[L] fun _ => (1 : ℝ) :=
    ((isBigO_const_const a one_ne_zero L).add (hf.one.trans (small_one hδ))).add (hf.two.trans (small_pow hδ 2))
  have hr2 : (fun x => (a + a₁ x + a₂ x) * (g x - (b + b₁ x + b₂ x))) =O[L] fun x => δ x ^ 3 :=
    (hb.mul hg.rem).congr_right fun x => by ring
  refine ⟨?_, ?_, ?_⟩
  · exact (hg.one.const_mul_left a).add ((hf.one.const_mul_left b).congr_left fun x => by ring)
  · exact ((hg.two.const_mul_left a).add h11).add ((hf.two.const_mul_left b).congr_left fun x => by ring)
  · exact ((((hr1.add hr2).add h12).add h21).add h22).congr_left fun x => by ring

theorem congr (hf : Expansion L δ f a a₁ a₂) (h : ∀ᶠ x in L, f x = g x) : Expansion L δ g a a₁ a₂ :=
  ⟨hf.one, hf.two, hf.rem.congr' (h.mono fun x hx => by simp only [hx]) EventuallyEq.rfl⟩

theorem tendsto (hδ : Tendsto δ L (𝓝 0)) (hf : Expansion L δ f a a₁ a₂) : Tendsto f L (𝓝 a) := by
  have h1 : Tendsto a₁ L (𝓝 0) := hf.one.trans_tendsto hδ
  have h2 : Tendsto a₂ L (𝓝 0) := hf.two.trans_tendsto (by simpa using hδ.pow 2)
  have h3 : Tendsto (fun x => f x - (a + a₁ x + a₂ x)) L (𝓝 0) := hf.rem.trans_tendsto (by simpa using hδ.pow 3)
  have h4 := h3.add ((tendsto_const_nhds (x := a)).add h1 |>.add h2)
  simpa using h4

/-- The inverse, with the inverse `e` of the leading number given. -/
theorem inv (hδ : Tendsto δ L (𝓝 0)) (hf : Expansion L δ f a a₁ a₂) (e : ℝ) (he : a * e = 1) :
    Expansion L δ (fun x => (f x)⁻¹) e (fun x => -(e ^ 2 * a₁ x))
      (fun x => e ^ 3 * a₁ x ^ 2 - e ^ 2 * a₂ x) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one he
  have hE : Expansion L δ (fun x => e + -(e ^ 2 * a₁ x) + (e ^ 3 * a₁ x ^ 2 - e ^ 2 * a₂ x)) e
      (fun x => -(e ^ 2 * a₁ x)) (fun x => e ^ 3 * a₁ x ^ 2 - e ^ 2 * a₂ x) := by
    refine ⟨(hf.one.const_mul_left _).neg_left, ?_, ?_⟩
    · have h11 : (fun x => a₁ x ^ 2) =O[L] fun x => δ x ^ 2 := hf.one.pow 2
      exact (h11.const_mul_left _).sub (hf.two.const_mul_left _)
    · simpa using isBigO_zero _ _
  have hprod := (hf.mul hδ hE).rem
  have hlim := hf.tendsto hδ
  have hinv : (fun x => (f x)⁻¹) =O[L] fun _ => (1 : ℝ) := (hlim.inv₀ ha).isBigO_one ℝ
  have hne : ∀ᶠ x in L, f x ≠ 0 := hlim.eventually_ne ha
  refine ⟨hE.one, hE.two, ?_⟩
  have h1 := (hinv.mul hprod).neg_left.congr_right (g₂ := fun x => δ x ^ 3) (fun x => by ring)
  refine h1.congr' (hne.mono fun x hx => ?_) EventuallyEq.rfl
  have h2 : a * (e ^ 3 * a₁ x ^ 2 - e ^ 2 * a₂ x) + a₁ x * -(e ^ 2 * a₁ x) + a₂ x * e = 0 := by
    linear_combination (e ^ 2 * a₁ x ^ 2 - e * a₂ x) * he
  have h3 : a * -(e ^ 2 * a₁ x) + a₁ x * e = 0 := by linear_combination -(e * a₁ x) * he
  simp only
  rw [h2, h3, he]
  field_simp
  ring

/-- The square root near 1. -/
theorem sqrt_one (hδ : Tendsto δ L (𝓝 0)) (hf : Expansion L δ f 1 a₁ a₂) :
    Expansion L δ (fun x => Real.sqrt (f x)) 1 (fun x => a₁ x / 2) (fun x => a₂ x / 2 - a₁ x ^ 2 / 8) := by
  have hE : Expansion L δ (fun x => 1 + a₁ x / 2 + (a₂ x / 2 - a₁ x ^ 2 / 8)) 1 (fun x => a₁ x / 2)
      (fun x => a₂ x / 2 - a₁ x ^ 2 / 8) := by
    refine ⟨(hf.one.const_mul_left (1 / 2)).congr_left fun x => by ring, ?_, ?_⟩
    · have h11 : (fun x => a₁ x ^ 2) =O[L] fun x => δ x ^ 2 := hf.one.pow 2
      exact ((hf.two.const_mul_left (1 / 2)).sub (h11.const_mul_left (1 / 8))).congr_left fun x => by ring
    · simpa using isBigO_zero _ _
  have hsq := (hE.mul hδ hE).rem
  have hdiff : (fun x => f x - (1 + a₁ x / 2 + (a₂ x / 2 - a₁ x ^ 2 / 8)) ^ 2) =O[L] fun x => δ x ^ 3 :=
    (hf.rem.sub hsq).congr_left fun x => by ring
  have hlimE := hE.tendsto hδ
  have hlimf := (hf.tendsto hδ).sqrt
  rw [Real.sqrt_one] at hlimf
  have hsum : Tendsto (fun x => Real.sqrt (f x) + (1 + a₁ x / 2 + (a₂ x / 2 - a₁ x ^ 2 / 8))) L (𝓝 (1 + 1)) :=
    hlimf.add hlimE
  have hinv := (hsum.inv₀ (by norm_num)).isBigO_one ℝ
  have hne := hsum.eventually_ne (by norm_num : (1 : ℝ) + 1 ≠ 0)
  have hpos : ∀ᶠ x in L, 0 ≤ f x := ((hf.tendsto hδ).eventually (lt_mem_nhds zero_lt_one)).mono fun x hx => hx.le
  refine ⟨hE.one, hE.two, ?_⟩
  have h1 := (hinv.mul hdiff).congr_right (g₂ := fun x => δ x ^ 3) (fun x => by ring)
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [hne, hpos] with x hx hx0
  have h2 := Real.sq_sqrt hx0
  rw [inv_mul_eq_div, div_eq_iff hx]
  linear_combination -h2

theorem isBigO_two (hδ : Tendsto δ L (𝓝 0)) (hf : Expansion L δ f a a₁ a₂) (h0 : a = 0) (h1 : ∀ x, a₁ x = 0) :
    f =O[L] fun x => δ x ^ 2 := by
  have h := (hf.rem.trans (pow_le_pow_order hδ 2 1)).add hf.two
  exact h.congr_left fun x => by rw [h0, h1]; ring

theorem isBigO_three (hf : Expansion L δ f a a₁ a₂) (h0 : a = 0) (h1 : ∀ x, a₁ x = 0) (h2 : ∀ x, a₂ x = 0) :
    f =O[L] fun x => δ x ^ 3 :=
  hf.rem.congr_left fun x => by rw [h0, h1, h2]; ring

end Expansion

end DepolarizingCriterion
