-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Foundations.WorkingDefinitions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic

/-!
# Random phases

Independent uniform phases `1, i, -1, -i` decouple a code system from the environment on average. This is
the only random choice in the proofs of the coding bounds.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-- The phases `1, i, -1, -i`. -/
noncomputable def phase (c : ZMod 4) : ℂ := Complex.I ^ c.val

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma phase_add_one (c : ZMod 4) :
    phase (c + 1) = Complex.I * phase c := by
  fin_cases c
  · change Complex.I ^ 1 = Complex.I * Complex.I ^ 0
    norm_num
  · change Complex.I ^ 2 = Complex.I * Complex.I ^ 1
    norm_num [pow_succ, Complex.I_mul_I]
  · change Complex.I ^ 3 = Complex.I * Complex.I ^ 2
    norm_num [pow_succ, Complex.I_mul_I]
  · change Complex.I ^ 0 = Complex.I * Complex.I ^ 3
    norm_num [pow_succ, Complex.I_mul_I]

private lemma star_phase_mul_phase (c : ZMod 4) :
    star (phase c) * phase c = 1 := by
  fin_cases c
  · change star (Complex.I ^ 0) * Complex.I ^ 0 = 1
    norm_num
  · change star (Complex.I ^ 1) * Complex.I ^ 1 = 1
    norm_num [pow_succ, Complex.star_def, Complex.I_mul_I]
  · change star (Complex.I ^ 2) * Complex.I ^ 2 = 1
    norm_num [pow_succ, Complex.star_def, Complex.I_mul_I]
  · change star (Complex.I ^ 3) * Complex.I ^ 3 = 1
    norm_num [pow_succ, Complex.star_def, Complex.I_mul_I]

private lemma phase_mul_star_phase (c : ZMod 4) :
    phase c * star (phase c) = 1 := by
  rw [mul_comm, star_phase_mul_phase]

private lemma phase_shift (g : X → ZMod 4) (z x : X) :
    phase ((g + (Pi.single z (1 : ZMod 4) : X → ZMod 4)) x) =
      (if x = z then Complex.I else 1) * phase (g x) := by
  by_cases h : x = z
  · subst x
    simpa [Pi.add_apply, Pi.single_apply] using phase_add_one (g z)
  · simp [Pi.add_apply, Pi.single_apply, h, Ne.symm h]

private lemma sum_eq_zero_of_shift
    (F : (X → ZMod 4) → ℂ) (z : X) (c : ℂ) (hc : c ≠ 1)
    (hF : ∀ g,
      F (g + (Pi.single z (1 : ZMod 4) : X → ZMod 4)) = c * F g) :
    ∑ g, F g = 0 := by
  let e : (X → ZMod 4) ≃ (X → ZMod 4) :=
    { toFun := fun g =>
        g + (Pi.single z (1 : ZMod 4) : X → ZMod 4)
      invFun := fun g =>
        g - (Pi.single z (1 : ZMod 4) : X → ZMod 4)
      left_inv := by
        intro g
        simp
      right_inv := by
        intro g
        simp }
  have hs : (∑ g, F g) = c * ∑ g, F g := by
    calc
      (∑ g, F g) =
          ∑ g, F (g + (Pi.single z (1 : ZMod 4) : X → ZMod 4)) :=
        (Equiv.sum_comp e F).symm
      _ = c * ∑ g, F g := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g hg
        exact hF g
  have hz : (c - 1) * (∑ g, F g) = 0 := by
    rw [sub_mul, one_mul, ← hs, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

theorem sum_star_phase_mul_phase (x y : X) :
    ∑ g : X → ZMod 4, star (phase (g x)) * phase (g y) =
      if x = y then (Fintype.card (X → ZMod 4) : ℂ) else 0 := by
  classical
  by_cases hxy : x = y
  · subst y
    rw [if_pos rfl]
    calc
      _ = ∑ _g : X → ZMod 4, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro g hg
        exact star_phase_mul_phase (g x)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [if_neg hxy]
    apply sum_eq_zero_of_shift (z := y) (c := Complex.I)
    · intro hI
      have him := congrArg Complex.im hI
      norm_num at him
    · intro g
      rw [phase_shift, phase_shift]
      simp [hxy, mul_assoc, mul_left_comm, mul_comm]

private lemma sum_normSq_phase_sum {Y : Type*} [Fintype Y]
    (ι : Y → X) (hι : Function.Injective ι) (a : Y → ℂ) :
    ∑ g : X → ZMod 4, Complex.normSq (∑ y, phase (g (ι y)) * a y) =
      (Fintype.card (X → ZMod 4) : ℝ) * ∑ y, Complex.normSq (a y) := by
  classical
  have hn (z : ℂ) :
      (Complex.normSq z : ℂ) = star z * z := by
    simpa only [Complex.star_def, mul_comm] using (Complex.mul_conj z).symm
  have hmoment :
      (∑ g : X → ZMod 4,
        star (∑ y, phase (g (ι y)) * a y) *
          (∑ y, phase (g (ι y)) * a y)) =
        (Fintype.card (X → ZMod 4) : ℂ) * ∑ y, star (a y) * a y := by
    calc
      _ = ∑ g : X → ZMod 4, ∑ y, ∑ z,
          (star (a y) * a z) *
            (star (phase (g (ι y))) * phase (g (ι z))) := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [star_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        simp only [star_mul]
        ring
      _ = ∑ y, ∑ z, (star (a y) * a z) *
          ∑ g : X → ZMod 4,
            star (phase (g (ι y))) * phase (g (ι z)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z hz
        rw [Finset.mul_sum]
      _ = (Fintype.card (X → ZMod 4) : ℂ) *
          ∑ y, star (a y) * a y := by
        simp_rw [sum_star_phase_mul_phase, hι.eq_iff]
        simp [mul_ite, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  apply Complex.ofReal_injective
  push_cast
  simpa only [hn] using hmoment

private lemma phase_pair_mul_star_self (g : X → ZMod 4) (x y : X) :
    (phase (g x) * star (phase (g y))) *
      star (phase (g x) * star (phase (g y))) = 1 := by
  simp only [star_mul, star_star]
  calc
    _ = (phase (g x) * star (phase (g x))) *
        (star (phase (g y)) * phase (g y)) := by ring
    _ = 1 := by
      rw [phase_mul_star_phase, star_phase_mul_phase, mul_one]

private lemma phase_pair_shift
    (g : X → ZMod 4) (z x y x' y' : X) :
    (phase ((g + (Pi.single z (1 : ZMod 4) : X → ZMod 4)) x) *
        star (phase ((g + (Pi.single z (1 : ZMod 4) : X → ZMod 4)) y))) *
      star
        (phase ((g + (Pi.single z (1 : ZMod 4) : X → ZMod 4)) x') *
          star (phase ((g + (Pi.single z (1 : ZMod 4) : X → ZMod 4)) y'))) =
      ((if x = z then Complex.I else 1) *
          star (if y = z then Complex.I else 1) *
          star (if x' = z then Complex.I else 1) *
          (if y' = z then Complex.I else 1)) *
        ((phase (g x) * star (phase (g y))) *
          star (phase (g x') * star (phase (g y')))) := by
  simp only [phase_shift, star_mul, star_star]
  ring

private lemma sum_phase_pair_mul_star
    (x y x' y' : X) (hxy : x ≠ y) :
    (∑ g : X → ZMod 4,
      (phase (g x) * star (phase (g y))) *
        star (phase (g x') * star (phase (g y')))) =
      if x = x' ∧ y = y' then (Fintype.card (X → ZMod 4) : ℂ) else 0 := by
  classical
  by_cases hxx' : x = x'
  · subst x'
    by_cases hyy' : y = y'
    · subst y'
      rw [if_pos ⟨rfl, rfl⟩]
      simp only [phase_pair_mul_star_self, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
    · rw [if_neg (by
        rintro ⟨_, h⟩
        exact hyy' h)]
      apply sum_eq_zero_of_shift (z := y) (c := -Complex.I)
      · intro hI
        have him := congrArg Complex.im hI
        norm_num at him
      · intro g
        rw [phase_pair_shift]
        simp [hxy, Ne.symm hyy', Complex.star_def]
  · rw [if_neg (by
      rintro ⟨h, _⟩
      exact hxx' h)]
    by_cases hy'x : y' = x
    · apply sum_eq_zero_of_shift (z := x) (c := -1)
      · intro h
        have hre := congrArg Complex.re h
        norm_num at hre
      · intro g
        rw [phase_pair_shift]
        simp [Ne.symm hxy, Ne.symm hxx', hy'x, Complex.I_mul_I]
    · apply sum_eq_zero_of_shift (z := x) (c := Complex.I)
      · intro hI
        have him := congrArg Complex.im hI
        norm_num at him
      · intro g
        rw [phase_pair_shift]
        simp [Ne.symm hxy, Ne.symm hxx', hy'x]

private noncomputable def centeredPhase (g : X → ZMod 4) (x y : X) : ℂ :=
  phase (g x) * star (phase (g y)) - if x = y then 1 else 0

private lemma centeredPhase_diag (g : X → ZMod 4) (x : X) :
    centeredPhase g x x = 0 := by
  unfold centeredPhase
  rw [if_pos rfl, phase_mul_star_phase, sub_self]

private lemma sum_centeredPhase_mul_star (p q : X × X) :
    (∑ g : X → ZMod 4,
      centeredPhase g p.1 p.2 * star (centeredPhase g q.1 q.2)) =
      if p = q then
        (if p.1 = p.2 then 0 else (Fintype.card (X → ZMod 4) : ℂ))
      else 0 := by
  classical
  by_cases hp : p.1 = p.2
  · have hz (g : X → ZMod 4) : centeredPhase g p.1 p.2 = 0 := by
      rw [hp, centeredPhase_diag]
    simp only [hz, zero_mul, Finset.sum_const_zero, if_pos hp, ite_self]
  by_cases hq : q.1 = q.2
  · have hpq : p ≠ q := by
      intro h
      apply hp
      simpa only [h] using hq
    have hz (g : X → ZMod 4) : centeredPhase g q.1 q.2 = 0 := by
      rw [hq, centeredPhase_diag]
    simp only [hz, star_zero, mul_zero, Finset.sum_const_zero, if_neg hpq]
  simp only [centeredPhase, if_neg hp, if_neg hq, sub_zero]
  rw [sum_phase_pair_mul_star p.1 p.2 q.1 q.2 hp]
  by_cases hpq : p = q
  · subst q
    simp [hp]
  · have hcoord : ¬(p.1 = q.1 ∧ p.2 = q.2) := by
      intro h
      exact hpq (Prod.ext h.1 h.2)
    rw [if_neg hcoord, if_neg hpq]

theorem sum_normSq_phases_le (c : X → X → ℂ) :
    ∑ g : X → ZMod 4, Complex.normSq
        (∑ x, ∑ y, c x y * (phase (g x) * star (phase (g y)) - if x = y then 1 else 0)) ≤
      Fintype.card (X → ZMod 4) * ∑ x, ∑ y, Complex.normSq (c x y) := by
  classical
  let a : X × X → ℂ := fun p => c p.1 p.2
  have hn (z : ℂ) :
      (Complex.normSq z : ℂ) = z * star z := by
    simpa only [Complex.star_def] using (Complex.mul_conj z).symm
  have hmoment :
      (∑ g : X → ZMod 4,
        (∑ p : X × X, a p * centeredPhase g p.1 p.2) *
          star (∑ p : X × X, a p * centeredPhase g p.1 p.2)) =
        (Fintype.card (X → ZMod 4) : ℂ) *
          ∑ p : X × X,
            if p.1 = p.2 then 0 else (Complex.normSq (a p) : ℂ) := by
    calc
      _ = ∑ g : X → ZMod 4, ∑ p : X × X, ∑ q : X × X,
          (a p * star (a q)) *
            (centeredPhase g p.1 p.2 * star (centeredPhase g q.1 q.2)) := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [star_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        simp only [star_mul]
        ring
      _ = ∑ p : X × X, ∑ q : X × X,
          (a p * star (a q)) *
            ∑ g : X → ZMod 4,
              centeredPhase g p.1 p.2 * star (centeredPhase g q.1 q.2) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.mul_sum]
      _ = ∑ p : X × X, (a p * star (a p)) *
          (if p.1 = p.2 then 0 else (Fintype.card (X → ZMod 4) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [sum_centeredPhase_mul_star]
        simp [mul_ite]
      _ = (Fintype.card (X → ZMod 4) : ℂ) *
          ∑ p : X × X,
            if p.1 = p.2 then 0 else (Complex.normSq (a p) : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hd : p.1 = p.2
        · simp [hd]
        · simp only [if_neg hd]
          rw [← hn (a p)]
          ring
  have hm :
      (∑ g : X → ZMod 4,
        Complex.normSq (∑ p : X × X, a p * centeredPhase g p.1 p.2)) =
        (Fintype.card (X → ZMod 4) : ℝ) *
          ∑ p : X × X, if p.1 = p.2 then 0 else Complex.normSq (a p) := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [hn, apply_ite, Complex.ofReal_zero] using hmoment
  have hbound :
      (∑ p : X × X, if p.1 = p.2 then 0 else Complex.normSq (a p)) ≤
        ∑ p : X × X, Complex.normSq (a p) := by
    apply Finset.sum_le_sum
    intro p hp
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  have hle :
      (∑ g : X → ZMod 4,
        Complex.normSq (∑ p : X × X, a p * centeredPhase g p.1 p.2)) ≤
        (Fintype.card (X → ZMod 4) : ℝ) *
          ∑ p : X × X, Complex.normSq (a p) := by
    rw [hm]
    exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
  simpa only [Fintype.sum_prod_type, Fintype.sum_prod_type', a, centeredPhase] using hle

/-- The amplitude after the random measurement `(1 / √K) ∑ r, u(k, r) |k⟩⟨r|` on the first system. -/
noncomputable def phaseAmplitude {K R B E : Type*} [Fintype K] [Fintype R] (f : R → B → E → ℂ)
    (g : K × R → ZMod 4) (k : K) (b : B) (e : E) : ℂ :=
  (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) * ∑ r, phase (g (k, r)) * f r b e

variable {K R B E : Type*} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype R] [DecidableEq R]
  [Fintype B] [Fintype E]

theorem sum_normSq_phaseAmplitude (f : R → B → E → ℂ) :
    ∑ g : K × R → ZMod 4, ∑ k, ∑ b, ∑ e, Complex.normSq (phaseAmplitude f g k b e) =
      Fintype.card (K × R → ZMod 4) * ∑ r, ∑ b, ∑ e, Complex.normSq (f r b e) := by
  classical
  have hKne : (Fintype.card K : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  have hscale :
      Complex.normSq (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) =
        (Fintype.card K : ℝ)⁻¹ := by
    simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, add_zero]
    rw [← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hentry (k : K) (b : B) (e : E) :
      (∑ g : K × R → ZMod 4, Complex.normSq (phaseAmplitude f g k b e)) =
        (Fintype.card K : ℝ)⁻¹ *
          (Fintype.card (K × R → ZMod 4) : ℝ) *
            ∑ r, Complex.normSq (f r b e) := by
    simp only [phaseAmplitude, map_mul, hscale]
    rw [← Finset.mul_sum]
    rw [sum_normSq_phase_sum (fun r : R => (k, r))
      (by
        intro r s h
        exact congrArg Prod.snd h)
      (fun r => f r b e)]
    ring
  have hsum :
      (∑ b, ∑ e, ∑ r, Complex.normSq (f r b e)) =
        ∑ r, ∑ b, ∑ e, Complex.normSq (f r b e) := by
    calc
      _ = ∑ b, ∑ r, ∑ e, Complex.normSq (f r b e) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.sum_comm]
  calc
    _ = ∑ k, ∑ b, ∑ e, ∑ g : K × R → ZMod 4,
        Complex.normSq (phaseAmplitude f g k b e) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_comm]
    _ = ∑ _k : K, ∑ b, ∑ e,
        (Fintype.card K : ℝ)⁻¹ *
          (Fintype.card (K × R → ZMod 4) : ℝ) *
            ∑ r, Complex.normSq (f r b e) := by
      simp_rw [hentry]
    _ = ∑ _k : K,
        ((Fintype.card K : ℝ)⁻¹ *
          (Fintype.card (K × R → ZMod 4) : ℝ)) *
            (∑ b, ∑ e, ∑ r, Complex.normSq (f r b e)) := by
      simp only [Finset.mul_sum]
    _ = (Fintype.card K : ℝ) *
        ((Fintype.card K : ℝ)⁻¹ *
          (Fintype.card (K × R → ZMod 4) : ℝ) *
            (∑ b, ∑ e, ∑ r, Complex.normSq (f r b e))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by
      rw [hsum]
      simp only [← mul_assoc, mul_inv_cancel₀ hKne, one_mul]

private lemma sum_block {A : Type*} [AddCommMonoid A]
    (k k' : K) (H : (K × R) → (K × R) → A) :
    (∑ x : K × R, ∑ y : K × R,
      if x.1 = k ∧ y.1 = k' then H x y else 0) =
      ∑ r : R, ∑ r' : R, H (k, r) (k', r') := by
  classical
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · apply Finset.sum_congr rfl
    intro r hr
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k']
    · simp
    · intro j hj hne
      simp [hne]
    · simp
  · intro i hi hne
    simp [hne]
  · simp

private lemma sum_decoupling_entry_le (f : R → B → E → ℂ) (p q : K × E) :
    (∑ g : K × R → ZMod 4, Complex.normSq
      (∑ b, phaseAmplitude f g p.1 b p.2 * star (phaseAmplitude f g q.1 b q.2) -
        if p.1 = q.1 then
          (Fintype.card K : ℂ)⁻¹ * ∑ r, ∑ b, f r b p.2 * star (f r b q.2)
        else 0)) ≤
      (Fintype.card (K × R → ZMod 4) : ℝ) * (Fintype.card K : ℝ)⁻¹ ^ 2 *
        ∑ r, ∑ r', Complex.normSq (∑ b, f r b p.2 * star (f r' b q.2)) := by
  classical
  let s : ℂ := (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ)
  let a : ℂ := (((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ)
  let M : R → R → ℂ := fun r r' =>
    ∑ b, f r b p.2 * star (f r' b q.2)
  let c : (K × R) → (K × R) → ℂ := fun x y =>
    if x.1 = p.1 ∧ y.1 = q.1 then a * M x.2 y.2 else 0
  have ha_cast : a = (Fintype.card K : ℂ)⁻¹ := by
    simp [a]
  have ha_norm :
      Complex.normSq a = (Fintype.card K : ℝ)⁻¹ ^ 2 := by
    dsimp only [a]
    simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, add_zero, pow_two]
  have hs_norm :
      Complex.normSq s = (Fintype.card K : ℝ)⁻¹ := by
    dsimp only [s]
    simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, add_zero]
    rw [← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hs : s * star s = a := by
    calc
      _ = (Complex.normSq s : ℂ) := by
        simpa only [Complex.star_def] using (Complex.mul_conj s)
      _ = a := congrArg (fun t : ℝ => (t : ℂ)) hs_norm
  have hprod (g : K × R → ZMod 4) (b : B) :
      phaseAmplitude f g p.1 b p.2 * star (phaseAmplitude f g q.1 b q.2) =
        a * ∑ r, ∑ r',
          (f r b p.2 * star (f r' b q.2)) *
            (phase (g (p.1, r)) * star (phase (g (q.1, r')))) := by
    change
      (s * ∑ r, phase (g (p.1, r)) * f r b p.2) *
        star (s * ∑ r, phase (g (q.1, r)) * f r b q.2) = _
    calc
      _ = (s * star s) *
          ((∑ r, phase (g (p.1, r)) * f r b p.2) *
            star (∑ r, phase (g (q.1, r)) * f r b q.2)) := by
        rw [star_mul]
        ring
      _ = a * ∑ r, ∑ r',
          (f r b p.2 * star (f r' b q.2)) *
            (phase (g (p.1, r)) * star (phase (g (q.1, r')))) := by
        rw [hs, star_sum, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r' hr'
        simp only [star_mul]
        ring
  have hproducts (g : K × R → ZMod 4) :
      (∑ b, phaseAmplitude f g p.1 b p.2 *
        star (phaseAmplitude f g q.1 b q.2)) =
        a * ∑ r, ∑ r', M r r' *
          (phase (g (p.1, r)) * star (phase (g (q.1, r')))) := by
    simp_rw [hprod]
    rw [← Finset.mul_sum]
    congr 1
    calc
      _ = ∑ r, ∑ b, ∑ r',
          (f r b p.2 * star (f r' b q.2)) *
            (phase (g (p.1, r)) * star (phase (g (q.1, r')))) := by
        apply Finset.sum_comm
      _ = ∑ r, ∑ r', ∑ b,
          (f r b p.2 * star (f r' b q.2)) *
            (phase (g (p.1, r)) * star (phase (g (q.1, r')))) := by
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_comm
      _ = _ := by
        simp only [M, Finset.sum_mul]
  have hdiag :
      (∑ r : R, ∑ r' : R,
        M r r' * (if (p.1, r) = (q.1, r') then (1 : ℂ) else 0)) =
        if p.1 = q.1 then ∑ r, M r r else 0 := by
    by_cases h : p.1 = q.1 <;>
      simp [Prod.mk.injEq, h, mul_ite]
  have hcenter (g : K × R → ZMod 4) :
      (∑ x : K × R, ∑ y : K × R, c x y * centeredPhase g x y) =
        a * ∑ r, ∑ r', M r r' *
          centeredPhase g (p.1, r) (q.1, r') := by
    calc
      _ = ∑ x : K × R, ∑ y : K × R,
          if x.1 = p.1 ∧ y.1 = q.1 then
            a * M x.2 y.2 * centeredPhase g x y
          else 0 := by
        simp only [c, ite_mul, zero_mul]
      _ = ∑ r, ∑ r',
          a * M r r' * centeredPhase g (p.1, r) (q.1, r') :=
        sum_block p.1 q.1
          (fun x y => a * M x.2 y.2 * centeredPhase g x y)
      _ = _ := by
        simp only [Finset.mul_sum, mul_assoc]
  have hentry_eq (g : K × R → ZMod 4) :
      (∑ b, phaseAmplitude f g p.1 b p.2 *
          star (phaseAmplitude f g q.1 b q.2) -
        if p.1 = q.1 then
          (Fintype.card K : ℂ)⁻¹ * ∑ r, ∑ b,
            f r b p.2 * star (f r b q.2)
        else 0) =
        ∑ x : K × R, ∑ y : K × R, c x y * centeredPhase g x y := by
    rw [hproducts, hcenter]
    simp only [centeredPhase, mul_sub, Finset.sum_sub_distrib]
    rw [hdiag]
    by_cases hpq : p.1 = q.1 <;> simp [hpq, ha_cast, M]
  have hcoeff :
      (∑ x : K × R, ∑ y : K × R, Complex.normSq (c x y)) =
        (Fintype.card K : ℝ)⁻¹ ^ 2 *
          ∑ r, ∑ r', Complex.normSq (M r r') := by
    calc
      _ = ∑ x : K × R, ∑ y : K × R,
          if x.1 = p.1 ∧ y.1 = q.1 then
            Complex.normSq a * Complex.normSq (M x.2 y.2)
          else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        by_cases h : x.1 = p.1 ∧ y.1 = q.1 <;>
          simp [c, h, map_mul]
      _ = ∑ r, ∑ r', Complex.normSq a * Complex.normSq (M r r') :=
        sum_block p.1 q.1
          (fun x y => Complex.normSq a * Complex.normSq (M x.2 y.2))
      _ = _ := by
        simp only [ha_norm, Finset.mul_sum]
  have hbound := sum_normSq_phases_le c
  change
    (∑ g : K × R → ZMod 4,
      Complex.normSq (∑ x, ∑ y, c x y * centeredPhase g x y)) ≤
        (Fintype.card (K × R → ZMod 4) : ℝ) *
          ∑ x, ∑ y, Complex.normSq (c x y) at hbound
  rw [hcoeff] at hbound
  calc
    _ = ∑ g : K × R → ZMod 4,
        Complex.normSq (∑ x, ∑ y, c x y * centeredPhase g x y) := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [hentry_eq]
    _ ≤ _ := by
      simpa only [mul_assoc, M] using hbound

/-- **Decoupling.** On average the state of the code system and the environment is close to the product of
the maximally mixed state and the state of the environment. -/
theorem sum_decoupling_le (f : R → B → E → ℂ) :
    ∑ g : K × R → ZMod 4, ∑ p : K × E, ∑ q : K × E, Complex.normSq
        (∑ b, phaseAmplitude f g p.1 b p.2 * star (phaseAmplitude f g q.1 b q.2) -
          if p.1 = q.1 then (Fintype.card K : ℂ)⁻¹ * ∑ r, ∑ b, f r b p.2 * star (f r b q.2) else 0) ≤
      Fintype.card (K × R → ZMod 4) *
        ∑ r, ∑ e, ∑ r', ∑ e', Complex.normSq (∑ b, f r b e * star (f r' b e')) := by
  classical
  let N : ℝ := Fintype.card (K × R → ZMod 4)
  let t : ℝ := Fintype.card K
  let D : E → E → ℝ := fun e e' =>
    ∑ r, ∑ r', Complex.normSq (∑ b, f r b e * star (f r' b e'))
  let T : (K × R → ZMod 4) → (K × E) → (K × E) → ℝ := fun g p q =>
    Complex.normSq
      (∑ b, phaseAmplitude f g p.1 b p.2 * star (phaseAmplitude f g q.1 b q.2) -
        if p.1 = q.1 then
          (Fintype.card K : ℂ)⁻¹ * ∑ r, ∑ b, f r b p.2 * star (f r b q.2)
        else 0)
  have hentry (p q : K × E) :
      (∑ g : K × R → ZMod 4, T g p q) ≤
        (N * t⁻¹ ^ 2) * D p.2 q.2 := by
    exact sum_decoupling_entry_le f p q
  have ht : t ≠ 0 := by
    dsimp [t]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  have hcancel : t * (t * (N * t⁻¹ ^ 2)) = N := by
    calc
      _ = N * ((t * t⁻¹) * (t * t⁻¹)) := by ring
      _ = N := by
        simp only [mul_inv_cancel₀ ht, one_mul, mul_one]
  have horder :
      (∑ e, ∑ e', D e e') =
        ∑ r, ∑ e, ∑ r', ∑ e',
          Complex.normSq (∑ b, f r b e * star (f r' b e')) := by
    change
      (∑ e, ∑ e', ∑ r, ∑ r',
        Complex.normSq (∑ b, f r b e * star (f r' b e'))) =
        ∑ r, ∑ e, ∑ r', ∑ e',
          Complex.normSq (∑ b, f r b e * star (f r' b e'))
    calc
      _ = ∑ e, ∑ r, ∑ e', ∑ r',
          Complex.normSq (∑ b, f r b e * star (f r' b e')) := by
        apply Finset.sum_congr rfl
        intro e he
        apply Finset.sum_comm
      _ = ∑ r, ∑ e, ∑ e', ∑ r',
          Complex.normSq (∑ b, f r b e * star (f r' b e')) := by
        apply Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro e he
        apply Finset.sum_comm
  change
    (∑ g : K × R → ZMod 4, ∑ p : K × E, ∑ q : K × E, T g p q) ≤
      N * ∑ r, ∑ e, ∑ r', ∑ e',
        Complex.normSq (∑ b, f r b e * star (f r' b e'))
  calc
    _ = ∑ p : K × E, ∑ q : K × E, ∑ g : K × R → ZMod 4, T g p q := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ ≤ ∑ p : K × E, ∑ q : K × E, (N * t⁻¹ ^ 2) * D p.2 q.2 := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      exact hentry p q
    _ = t * (t * ((N * t⁻¹ ^ 2) * (∑ e, ∑ e', D e e'))) := by
      dsimp [t]
      simp only [Fintype.sum_prod_type, Prod.snd, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] <;> ring
    _ = N * (∑ e, ∑ e', D e e') := by
      calc
        _ = (t * (t * (N * t⁻¹ ^ 2))) * (∑ e, ∑ e', D e e') := by ring
        _ = _ := by rw [hcancel]
    _ = _ := by rw [horder]

end DepolarizingCriterion
