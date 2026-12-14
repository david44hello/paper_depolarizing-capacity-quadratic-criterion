-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.Interfaces
public import DepolarizingCriterion.LaneA.Sec4CHSH
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Matrix.Normed

/-!
# Lane A — Sections 4.2–4.4: Dimension-Free CHSH Distillation Constants, Compactness Subcover & Rate Floors (`c05`)

Proves:
1. Unconditional Markov fraction `chshMarkovP δ > 0` and weighted-tail bound on `(-∞, 2√2]`.
2. Unconditional positivity of the twirled hashing floor `twirledHashingC0 = 1 - h_2(0.02) - 0.02 log_2 3 > 0`.
3. Unconditional Choi-state preparation identity `(ℱ ⊗ id_d)(|Ω_d⟩⟨Ω_d|) = (1/d) σ`.
4. Unconditional `2 × dB` mixed-state Alice spectral floor `δ² / 512 ≤ lam` whenever `chshScore ω ≥ 2 + δ/4`.
5. Unconditional compactness of `{ ω : Mat (2 * dB_red) | IsDensityMatrix ω ∧ 2 + δ/4 ≤ chshScore ω }`.
6. Finite-subcover derivation of the dimension-free rate floor `∃ f > 0, ∀ dA dB ω, ...`
   from `OneWayDistillationInterface`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-! ### Part 1: Markov Fraction `p_δ` -/

theorem sec4_markov_bound (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 2 * Real.sqrt 2 - 2) :
    0 < chshMarkovP δ ∧
    ∀ (k : ℕ) (q s : Fin k → ℝ),
      (∀ i, 0 ≤ q i) → (∑ i, q i = 1) →
      (∀ i, s i ≤ 2 * Real.sqrt 2) → 2 + δ ≤ ∑ i, q i * s i →
      chshMarkovP δ ≤ ∑ i : Fin k, if 2 + δ / 2 ≤ s i then q i else 0 := by
  have hden : 0 < 2 * Real.sqrt 2 - 2 - δ / 2 := by linarith
  refine ⟨div_pos (by linarith) hden, fun k q s hq hq1 hs havg => ?_⟩
  set p : ℝ := ∑ i : Fin k, if 2 + δ / 2 ≤ s i then q i else 0
  have hsplit : ∑ i : Fin k, q i * s i ≤ (2 * Real.sqrt 2) * p + (2 + δ / 2) * (1 - p) := by
    have hp_comp : 1 - p = ∑ i : Fin k, if 2 + δ / 2 ≤ s i then 0 else q i := by
      have hsum : p + (∑ i : Fin k, if 2 + δ / 2 ≤ s i then 0 else q i) = ∑ i : Fin k, q i := by
        dsimp only [p]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      linarith
    rw [hp_comp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hsi : 2 + δ / 2 ≤ s i
    · simp only [hsi, ↓reduceIte, mul_zero, add_zero]
      have := mul_le_mul_of_nonneg_left (hs i) (hq i)
      linarith
    · simp only [hsi, ↓reduceIte, mul_zero, zero_add]
      have hlt : s i ≤ 2 + δ / 2 := le_of_lt (not_le.mp hsi)
      have := mul_le_mul_of_nonneg_left hlt (hq i)
      linarith
  unfold chshMarkovP
  rw [div_le_iff₀ hden]
  nlinarith

/-! ### Part 2: Positivity of `twirledHashingC0` -/

theorem twirledHashingC0_pos : 0 < twirledHashingC0 := by
  unfold twirledHashingC0 binaryEntropyBits
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrew :
      1 - -((1 / 50 : ℝ) * (Real.log (1 / 50) / Real.log 2) +
            (1 - 1 / 50) * (Real.log (1 - 1 / 50) / Real.log 2)) -
          (1 / 50) * (Real.log 3 / Real.log 2) =
      (Real.log (2 ^ 50) - Real.log (150 * (50 / 49 : ℝ) ^ 49)) / (50 * Real.log 2) := by
    have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
    have hpow2 : Real.log ((2 : ℝ) ^ 50) = 50 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    have h150 : Real.log (150 * (50 / 49 : ℝ) ^ 49) =
        Real.log 3 + Real.log 50 + 49 * (Real.log 50 - Real.log 49) := by
      rw [Real.log_mul (by norm_num) (by positivity),
        show (150 : ℝ) = 3 * 50 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have h1_50 : Real.log (1 / 50 : ℝ) = -Real.log 50 := by
      rw [one_div, Real.log_inv]
    have h49_50 : Real.log (1 - (1 / 50 : ℝ)) = Real.log 49 - Real.log 50 := by
      rw [show (1 : ℝ) - 1 / 50 = 49 / 50 by norm_num,
        Real.log_div (by norm_num) (by norm_num)]
    rw [hpow2, h150, h1_50, h49_50]
    field_simp [hlog2ne]
    ring
  rw [hrew]
  refine div_pos ?_ (by positivity)
  rw [sub_pos]
  apply Real.log_lt_log (by positivity)
  norm_num

/-! ### Part 3: Choi-State Preparation Identity (`§4.2`) -/

theorem sec4_choi_preparation (d : ℕ) (hd : 0 < d) (σ : Mat (2 * d)) :
    let ωd : Fin (d * d) → ℂ := fun idx =>
      let p := finProdFinEquiv.symm idx
      if p.1 = p.2 then ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0
    let F_apply : Mat d → Mat 2 := fun E =>
      Matrix.of fun a b =>
        ∑ i : Fin d, ∑ j : Fin d,
          E i j * σ (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j))
    let res : Mat (2 * d) :=
      Matrix.of fun r c =>
        let pr := finProdFinEquiv.symm r
        let pc := finProdFinEquiv.symm c
        ∑ i : Fin d, ∑ j : Fin d,
          (ketBra ωd ωd) (finProdFinEquiv (i, pr.2)) (finProdFinEquiv (j, pc.2)) *
            (F_apply (Matrix.single i j 1)) pr.1 pc.1
    res = ((1 / (d : ℝ) : ℝ) : ℂ) • σ := by
  dsimp only
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq : ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) =
      ((1 / (d : ℝ) : ℝ) : ℂ) := by
    have hR : (1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt (d : ℝ)) = 1 / (d : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hd_pos)]
    exact_mod_cast hR
  ext r c
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  set pr := finProdFinEquiv.symm r
  set pc := finProdFinEquiv.symm c
  have hr_eq : finProdFinEquiv pr = r := finProdFinEquiv.apply_symm_apply r
  have hc_eq : finProdFinEquiv pc = c := finProdFinEquiv.apply_symm_apply c
  rw [Finset.sum_eq_single pr.2]
  · rw [Finset.sum_eq_single pc.2]
    · simp only [ketBra, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
        Complex.star_def, Complex.conj_ofReal, hsq]
      congr 1
      rw [Finset.sum_eq_single pr.2]
      · rw [Finset.sum_eq_single pc.2]
        · simp only [Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, one_mul]
          exact congrArg₂ σ hr_eq hc_eq
        · intro j _ hj; simp [Matrix.single, Ne.symm hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hi
        apply Finset.sum_eq_zero; intro j _; simp [Matrix.single, Ne.symm hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hj
      simp only [ketBra, Matrix.of_apply, Equiv.symm_apply_apply, hj, ↓reduceIte,
        star_zero, mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hi
    apply Finset.sum_eq_zero; intro j _
    simp only [ketBra, Matrix.of_apply, Equiv.symm_apply_apply, hi, ↓reduceIte,
      zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Part 4: Unconditional `2 × dB` Alice Spectral Floor `δ² / 512 ≤ lam` (`§4.4`) -/

theorem chshOp_abs_quad_le {dA dB : ℕ}
    (A0 A1 : Mat dA) (B0 B1 : Mat dB)
    (hA0 : IsHermContraction A0) (hA1 : IsHermContraction A1)
    (hB0 : IsHermContraction B0) (hB1 : IsHermContraction B1)
    (u : Fin (dA * dB) → ℂ) (hu : IsUnitVec u) :
    |(innerC u ((chshOp A0 A1 B0 B1).mulVec u)).re| ≤ 2 * Real.sqrt 2 := by
  have hupper : (innerC u ((chshOp A0 A1 B0 B1).mulVec u)).re ≤ 2 * Real.sqrt 2 := by
    have hρ : IsDensityMatrix (ketBra u u) := by
      refine ⟨ketBra_self_posSemidef u, ?_⟩
      rw [show (ketBra u u).trace = ((1 : Mat (dA * dB)) * ketBra u u).trace by rw [Matrix.one_mul],
        trace_mul_ketBra, Matrix.one_mulVec, innerC_self_eq_normSq, hu, Complex.ofReal_one]
    have h := trace_mul_le_of_sub_posSemidef hρ (chshOp_tsirelson_psd A0 A1 B0 B1 hA0 hA1 hB0 hB1)
    rwa [trace_ketBra_mul] at h
  have hlower : -(2 * Real.sqrt 2) ≤ (innerC u ((chshOp A0 A1 B0 B1).mulVec u)).re := by
    have hB0neg : IsHermContraction (-B0) := ⟨by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hB0.1.eq], by
      simpa using hB0.2⟩
    have hB1neg : IsHermContraction (-B1) := ⟨by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hB1.1.eq], by
      simpa using hB1.2⟩
    have hρ : IsDensityMatrix (ketBra u u) := by
      refine ⟨ketBra_self_posSemidef u, ?_⟩
      rw [show (ketBra u u).trace = ((1 : Mat (dA * dB)) * ketBra u u).trace by rw [Matrix.one_mul],
        trace_mul_ketBra, Matrix.one_mulVec, innerC_self_eq_normSq, hu, Complex.ofReal_one]
    have h := trace_mul_le_of_sub_posSemidef hρ
      (chshOp_tsirelson_psd A0 A1 (-B0) (-B1) hA0 hA1 hB0neg hB1neg)
    have hneg_op : chshOp A0 A1 (-B0) (-B1) = -chshOp A0 A1 B0 B1 := by
      ext i j; simp [chshOp, kronMat, kronRect, Matrix.kroneckerMap_apply]; ring
    rw [hneg_op, trace_ketBra_mul, Matrix.neg_mulVec] at h
    have hneg_in : innerC u (-((chshOp A0 A1 B0 B1).mulVec u)) =
        -innerC u ((chshOp A0 A1 B0 B1).mulVec u) := by
      unfold innerC; simp [Finset.sum_neg_distrib]
    rw [hneg_in, Complex.neg_re] at h
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

theorem product_state_chsh_le_two {dA dB : ℕ}
    (A0 A1 : Mat dA) (B0 B1 : Mat dB)
    (hA0 : IsHermContraction A0) (hA1 : IsHermContraction A1)
    (hB0 : IsHermContraction B0) (hB1 : IsHermContraction B1)
    (w : Fin dA → ℂ) (φ : Fin dB → ℂ) (hw : IsUnitVec w) (hφ : IsUnitVec φ) :
    (innerC (kronVec w φ) ((chshOp A0 A1 B0 B1).mulVec (kronVec w φ))).re ≤ 2 := by
  have hfactor : ∀ (X : Mat dA) (Y : Mat dB),
      innerC (kronVec w φ) ((kronMat X Y).mulVec (kronVec w φ)) =
      innerC w (X.mulVec w) * innerC φ (Y.mulVec φ) := by
    intro X Y
    unfold innerC kronVec
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have hlhs :
        (∑ a : Fin dA, ∑ b : Fin dB,
          star (w a * φ b) * ((kronMat X Y).mulVec fun idx =>
            w (finProdFinEquiv.symm idx).1 * φ (finProdFinEquiv.symm idx).2)
            (finProdFinEquiv (a, b))) =
        ∑ a : Fin dA, ∑ b : Fin dB,
          (star (w a) * (X.mulVec w) a) * (star (φ b) * (Y.mulVec φ) b) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.mulVec, dotProduct, star_mul']
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [kronMat, kronRect, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.kroneckerMap_apply]
      calc
        star (w a) * star (φ b) * ∑ a' : Fin dA, ∑ b' : Fin dB, X a a' * Y b b' * (w a' * φ b')
          = ∑ a' : Fin dA, ∑ b' : Fin dB, star (w a) * star (φ b) * (X a a' * Y b b' * (w a' * φ b')) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => Finset.mul_sum _ _ _
        _ = (∑ a' : Fin dA, star (w a) * (X a a' * w a')) *
              (∑ b' : Fin dB, star (φ b) * (Y b b' * φ b')) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b' _ => by ring
        _ = (star (w a) * ∑ a' : Fin dA, X a a' * w a') *
              (star (φ b) * ∑ b' : Fin dB, Y b b' * φ b') := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlhs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hreal_bound : ∀ {d : ℕ} (X : Mat d) (u : Fin d → ℂ),
      IsHermContraction X → IsUnitVec u →
      (innerC u (X.mulVec u)).im = 0 ∧ |(innerC u (X.mulVec u)).re| ≤ 1 := by
    intro d X u hX hu
    have him : (innerC u (X.mulVec u)).im = 0 := by
      have hc : star (innerC u (X.mulVec u)) = innerC u (X.mulVec u) := by
        rw [innerC_conj_symm, innerC_mulVec_left, hX.1.eq]
      have := congrArg Complex.im hc
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hnorm := (posSemidef_iff_innerC _).mp hX.2 |>.2 u
    have hsq_le : normSq (X.mulVec u) ≤ 1 := by
      have hs : innerC u ((1 - X * X).mulVec u) = innerC u u - innerC (X.mulVec u) (X.mulVec u) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        have h1 : innerC u (u - (X * X).mulVec u) = innerC u u - innerC u ((X * X).mulVec u) := by
          unfold innerC; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [h1, ← Matrix.mulVec_mulVec, innerC_mulVec_conjTranspose, hX.1.eq]
      rw [hs, innerC_self_eq_normSq, innerC_self_eq_normSq, hu, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_re] at hnorm
      linarith
    have hcs := innerC_cauchy_schwarz u (X.mulVec u)
    rw [hu, one_mul] at hcs
    have hre2 : ((innerC u (X.mulVec u)).re) ^ 2 ≤ 1 := by
      have : Complex.normSq (innerC u (X.mulVec u)) = ((innerC u (X.mulVec u)).re) ^ 2 := by
        simp [Complex.normSq_apply, him, sq]
      linarith
    exact ⟨him, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  obtain ⟨hA0i, hA0r⟩ := hreal_bound A0 w hA0 hw
  obtain ⟨hA1i, hA1r⟩ := hreal_bound A1 w hA1 hw
  obtain ⟨hB0i, hB0r⟩ := hreal_bound B0 φ hB0 hφ
  obtain ⟨hB1i, hB1r⟩ := hreal_bound B1 φ hB1 hφ
  set a0 := (innerC w (A0.mulVec w)).re
  set a1 := (innerC w (A1.mulVec w)).re
  set b0 := (innerC φ (B0.mulVec φ)).re
  set b1 := (innerC φ (B1.mulVec φ)).re
  have hval : (innerC (kronVec w φ) ((chshOp A0 A1 B0 B1).mulVec (kronVec w φ))).re =
      (a0 + a1) * b0 + (a0 - a1) * b1 := by
    unfold chshOp
    rw [Matrix.add_mulVec, innerC_add_right, hfactor, hfactor,
      Matrix.add_mulVec, Matrix.sub_mulVec, innerC_add_right]
    have hsub : innerC w (A0.mulVec w - A1.mulVec w) =
        innerC w (A0.mulVec w) - innerC w (A1.mulVec w) := by
      unfold innerC; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hsub, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, hA0i, hA1i, hB0i, hB1i]
    ring
  rw [hval]
  have ha0 : -1 ≤ a0 ∧ a0 ≤ 1 := abs_le.mp hA0r
  have ha1 : -1 ≤ a1 ∧ a1 ≤ 1 := abs_le.mp hA1r
  have hb0 : -1 ≤ b0 ∧ b0 ≤ 1 := abs_le.mp hB0r
  have hb1 : -1 ≤ b1 ∧ b1 ≤ 1 := abs_le.mp hB1r
  have h1 : (a0 + a1) * b0 ≤ |a0 + a1| := by
    calc (a0 + a1) * b0 ≤ |(a0 + a1) * b0| := le_abs_self _
    _ = |a0 + a1| * |b0| := abs_mul _ _
    _ ≤ |a0 + a1| * 1 := mul_le_mul_of_nonneg_left hB0r (abs_nonneg _)
    _ = |a0 + a1| := mul_one _
  have h2 : (a0 - a1) * b1 ≤ |a0 - a1| := by
    calc (a0 - a1) * b1 ≤ |(a0 - a1) * b1| := le_abs_self _
    _ = |a0 - a1| * |b1| := abs_mul _ _
    _ ≤ |a0 - a1| * 1 := mul_le_mul_of_nonneg_left hB1r (abs_nonneg _)
    _ = |a0 - a1| := mul_one _
  have hsum : |a0 + a1| + |a0 - a1| ≤ 2 := by
    rcases le_or_gt 0 (a0 + a1) with h1' | h1' <;>
      rcases le_or_gt 0 (a0 - a1) with h2' | h2' <;>
      simp only [abs_of_nonneg, abs_of_neg, h1', h2'] <;> linarith
  linarith

/-- Pure-state perturbation bound on `ℂ² ⊗ ℂ^{dB}`: if `ψ = c (w ⊗ e) + s (v ⊗ f)` (`c² + s² = 1`,
`c, s ≥ 0`, `w ⊥ v` orthonormal in `ℂ²`, `e, f` unit in `ℂ^{dB}`), then
`Re ⟨ψ, M ψ⟩ ≤ 2 + 4√2 s` for any CHSH operator `M = chshOp A0 A1 B0 B1`. -/
theorem pure_state_chsh_perturbation {dB : ℕ}
    (A0 A1 : Mat 2) (B0 B1 : Mat dB)
    (hA0 : IsHermContraction A0) (hA1 : IsHermContraction A1)
    (hB0 : IsHermContraction B0) (hB1 : IsHermContraction B1)
    (w v : Fin 2 → ℂ) (hwv : IsOrthonormalPair w v)
    (ψ : Fin (2 * dB) → ℂ) (hψ : IsUnitVec ψ) :
    let ψv : Fin dB → ℂ := fun j => ∑ a : Fin 2, star (v a) * ψ (finProdFinEquiv (a, j))
    (innerC ψ ((chshOp A0 A1 B0 B1).mulVec ψ)).re ≤
      2 + 4 * Real.sqrt 2 * Real.sqrt (normSq ψv) := by
  dsimp only
  set M : Mat (2 * dB) := chshOp A0 A1 B0 B1
  have hMH : M.IsHermitian := by
    dsimp only [M, chshOp]
    exact (kronMat_isHermitian (hA0.1.add hA1.1) hB0.1).add
      (kronMat_isHermitian (hA0.1.sub hA1.1) hB1.1)
  set ψw : Fin dB → ℂ := fun j => ∑ a : Fin 2, star (w a) * ψ (finProdFinEquiv (a, j))
  set ψv : Fin dB → ℂ := fun j => ∑ a : Fin 2, star (v a) * ψ (finProdFinEquiv (a, j))
  -- Completeness of orthonormal basis `{w, v}` in `ℂ²`: `|w⟩⟨w| + |v⟩⟨v| = I₂`
  have hcomplete : ketBra w w + ketBra v v = 1 := by
    let U : Mat 2 := Matrix.of fun a b => if b = 0 then w a else v a
    have hU : Uᴴ * U = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
          Fin.isValue, ↓reduceIte, Matrix.one_apply]
      · have := innerC_self_eq_normSq w; rw [hwv.1, Complex.ofReal_one] at this; exact this
      · exact hwv.2.2
      · change innerC v w = 0
        rw [← innerC_conj_symm w v, hwv.2.2, star_zero]
      · have := innerC_self_eq_normSq v; rw [hwv.2.1, Complex.ofReal_one] at this; exact this
    have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
    ext a b
    have := congrFun (congrFun hU' a) b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, U, ketBra, Fin.sum_univ_two] using this
  have hψ_decomp : ψ = kronVec w ψw + kronVec v ψv := by
    funext idx
    set p := finProdFinEquiv.symm idx
    have hidx : idx = finProdFinEquiv p := (finProdFinEquiv.apply_symm_apply idx).symm
    rw [hidx]
    simp only [Pi.add_apply, kronVec, Equiv.symm_apply_apply, ψw, ψv]
    have hrow : ∑ a : Fin 2, (ketBra w w + ketBra v v) p.1 a * ψ (finProdFinEquiv (a, p.2)) =
        ψ (finProdFinEquiv p) := by
      rw [hcomplete]
      simp [Matrix.one_apply]
    rw [← hrow]
    simp only [Matrix.add_apply, ketBra, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hnorm_split : normSq ψw + normSq ψv = 1 := by
    have horth : innerC (kronVec w ψw) (kronVec v ψv) = 0 := by
      unfold innerC kronVec
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, star_mul']
      have hfac : (∑ a : Fin 2, ∑ b : Fin dB, star (w a) * star (ψw b) * (v a * ψv b)) =
          innerC w v * innerC ψw ψv := by
        unfold innerC
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hfac, hwv.2.2, zero_mul]
    have hnw : normSq (kronVec w ψw) = normSq ψw := by
      unfold normSq kronVec
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, map_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      change normSq w * normSq ψw = normSq ψw
      rw [hwv.1, one_mul]
    have hnv : normSq (kronVec v ψv) = normSq ψv := by
      unfold normSq kronVec
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, map_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      change normSq v * normSq ψv = normSq ψv
      rw [hwv.2.1, one_mul]
    have h1 : (normSq ψ : ℂ) = (normSq (kronVec w ψw) : ℂ) + (normSq (kronVec v ψv) : ℂ) := by
      rw [← innerC_self_eq_normSq, ← innerC_self_eq_normSq, ← innerC_self_eq_normSq, hψ_decomp]
      have hexp : innerC (kronVec w ψw + kronVec v ψv) (kronVec w ψw + kronVec v ψv) =
          innerC (kronVec w ψw) (kronVec w ψw) + innerC (kronVec w ψw) (kronVec v ψv) +
          innerC (kronVec v ψv) (kronVec w ψw) + innerC (kronVec v ψv) (kronVec v ψv) := by
        unfold innerC; simp only [Pi.add_apply, star_add]
        have hf : ∀ i, (star (kronVec w ψw i) + star (kronVec v ψv i)) *
            (kronVec w ψw i + kronVec v ψv i) =
            star (kronVec w ψw i) * kronVec w ψw i + star (kronVec w ψw i) * kronVec v ψv i +
            star (kronVec v ψv i) * kronVec w ψw i + star (kronVec v ψv i) * kronVec v ψv i :=
          fun i => by ring
        simp_rw [hf, Finset.sum_add_distrib]
      rw [hexp, horth, ← innerC_conj_symm (kronVec w ψw) (kronVec v ψv), horth, star_zero]; ring
    have h1R : normSq ψ = normSq (kronVec w ψw) + normSq (kronVec v ψv) := by exact_mod_cast h1
    rw [hψ, hnw, hnv] at h1R
    linarith
  set s : ℝ := Real.sqrt (normSq ψv)
  set c : ℝ := Real.sqrt (normSq ψw)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = normSq ψv := Real.sq_sqrt (normSq_nonneg ψv)
  have hc2 : c ^ 2 = normSq ψw := Real.sq_sqrt (normSq_nonneg ψw)
  have hcs1 : c ^ 2 + s ^ 2 = 1 := by linarith
  have hs1 : s ≤ 1 := by nlinarith
  by_cases hc_zero : c = 0
  · have hs_eq : s = 1 := by nlinarith
    have hts := (abs_le.mp (chshOp_abs_quad_le A0 A1 B0 B1 hA0 hA1 hB0 hB1 ψ hψ)).2
    rw [hs_eq, mul_one]
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · by_cases hs_zero : s = 0
    · have hψv0 : ψv = 0 := (normSq_eq_zero_iff ψv).mp (by nlinarith)
      have hc_eq : c = 1 := by nlinarith
      have hψw_unit : IsUnitVec ψw := by unfold IsUnitVec; nlinarith
      have hψ_eq : ψ = kronVec w ψw := by
        rw [hψ_decomp, hψv0]
        have : kronVec v (0 : Fin dB → ℂ) = 0 := by funext i; simp [kronVec]
        rw [this, add_zero]
      rw [hψ_eq, hs_zero, mul_zero, add_zero]
      exact product_state_chsh_le_two A0 A1 B0 B1 hA0 hA1 hB0 hB1 w ψw hwv.1 hψw_unit
    · -- Both `c > 0` and `s > 0`: use the exact rank-2 eigendecomposition `|ψ⟩⟨ψ| - |e⟩⟨e| = s(|u+⟩⟨u+| - |u-⟩⟨u-|)`
      have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
      have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      let eB : Fin dB → ℂ := ((1 / c : ℝ) : ℂ) • ψw
      let fB : Fin dB → ℂ := ((1 / s : ℝ) : ℂ) • ψv
      have heB : IsUnitVec eB := by
        unfold IsUnitVec normSq eB
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        change (1 / c) * (1 / c) * normSq ψw = 1
        field_simp [ne_of_gt hc_pos]; linarith
      have hfB : IsUnitVec fB := by
        unfold IsUnitVec normSq fB
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        change (1 / s) * (1 / s) * normSq ψv = 1
        field_simp [ne_of_gt hs_pos]; linarith
      let e : Fin (2 * dB) → ℂ := kronVec w eB
      let f : Fin (2 * dB) → ℂ := kronVec v fB
      have he_unit : IsUnitVec e := by
        unfold IsUnitVec normSq e kronVec
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply, map_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        change normSq w * normSq eB = 1
        rw [hwv.1, heB, mul_one]
      have hf_unit : IsUnitVec f := by
        unfold IsUnitVec normSq f kronVec
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply, map_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        change normSq v * normSq fB = 1
        rw [hwv.2.1, hfB, mul_one]
      have hef_orth : innerC e f = 0 := by
        unfold innerC e f kronVec
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply, star_mul']
        have hfac : (∑ a : Fin 2, ∑ b : Fin dB, star (w a) * star (eB b) * (v a * fB b)) =
            innerC w v * innerC eB fB := by
          unfold innerC; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [hfac, hwv.2.2, zero_mul]
      have hψ_ef : ψ = (c : ℂ) • e + (s : ℂ) • f := by
        rw [hψ_decomp]
        funext idx
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, f, eB, fB, kronVec]
        have h1 : (c : ℂ) * (w (finProdFinEquiv.symm idx).1 * (((1 / c : ℝ) : ℂ) * ψw (finProdFinEquiv.symm idx).2)) =
            w (finProdFinEquiv.symm idx).1 * ψw (finProdFinEquiv.symm idx).2 := by
          have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
          push_cast; field_simp [hcC]
        have h2 : (s : ℂ) * (v (finProdFinEquiv.symm idx).1 * (((1 / s : ℝ) : ℂ) * ψv (finProdFinEquiv.symm idx).2)) =
            v (finProdFinEquiv.symm idx).1 * ψv (finProdFinEquiv.symm idx).2 := by
          have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
          push_cast; field_simp [hsC]
        rw [h1, h2]
      let p1 : ℝ := Real.sqrt ((1 - s) / 2)
      let p2 : ℝ := Real.sqrt ((1 + s) / 2)
      have hp1_sq : p1 ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
      have hp2_sq : p2 ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
      have hp1p2 : 2 * p1 * p2 = c := by
        have hnn : 0 ≤ 2 * p1 * p2 := by positivity
        have hsq : (2 * p1 * p2) ^ 2 = c ^ 2 := by
          calc
            (2 * p1 * p2) ^ 2 = 4 * p1 ^ 2 * p2 ^ 2 := by ring
            _ = 4 * ((1 - s) / 2) * ((1 + s) / 2) := by rw [hp1_sq, hp2_sq]
            _ = 1 - s ^ 2 := by ring
            _ = c ^ 2 := by linarith
        nlinarith
      let up : Fin (2 * dB) → ℂ := (p1 : ℂ) • e + (p2 : ℂ) • f
      let um : Fin (2 * dB) → ℂ := (p2 : ℂ) • e - (p1 : ℂ) • f
      have hquad_lin : ∀ (α β : ℝ),
          (innerC ((α : ℂ) • e + (β : ℂ) • f) (M.mulVec ((α : ℂ) • e + (β : ℂ) • f))).re =
          α ^ 2 * (innerC e (M.mulVec e)).re + β ^ 2 * (innerC f (M.mulVec f)).re +
          2 * α * β * (innerC e (M.mulVec f)).re := by
        intro α β
        have hsym : (innerC f (M.mulVec e)).re = (innerC e (M.mulVec f)).re := by
          have hc : star (innerC e (M.mulVec f)) = innerC f (M.mulVec e) := by
            rw [innerC_conj_symm, innerC_mulVec_left, hMH.eq]
          have := congrArg Complex.re hc
          simpa [Complex.star_def] using this.symm
        have hexp : innerC ((α : ℂ) • e + (β : ℂ) • f) (M.mulVec ((α : ℂ) • e + (β : ℂ) • f)) =
            ((α ^ 2 : ℝ) : ℂ) * innerC e (M.mulVec e) +
            ((β ^ 2 : ℝ) : ℂ) * innerC f (M.mulVec f) +
            ((α * β : ℝ) : ℂ) * (innerC e (M.mulVec f) + innerC f (M.mulVec e)) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          unfold innerC
          calc
            ∑ i, star (((α : ℂ) • e + (β : ℂ) • f) i) *
                (((α : ℂ) • M.mulVec e + (β : ℂ) • M.mulVec f) i)
              = ∑ i, (↑(α ^ 2) * (star (e i) * M.mulVec e i) +
                  ↑(β ^ 2) * (star (f i) * M.mulVec f i) +
                  ↑(α * β) * (star (e i) * M.mulVec f i + star (f i) * M.mulVec e i)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul',
                  Complex.star_def, Complex.conj_ofReal]
                push_cast; ring
            _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hexp]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hsym]
        ring
      have hup_unit : IsUnitVec up := by
        unfold IsUnitVec
        have h1 : (normSq up : ℂ) = 1 := by
          rw [← innerC_self_eq_normSq]
          dsimp only [up]
          have hexp : innerC ((p1 : ℂ) • e + (p2 : ℂ) • f) ((p1 : ℂ) • e + (p2 : ℂ) • f) =
              ((p1 ^ 2 : ℝ) : ℂ) * innerC e e + ((p2 ^ 2 : ℝ) : ℂ) * innerC f f +
              ((p1 * p2 : ℝ) : ℂ) * (innerC e f + innerC f e) := by
            unfold innerC
            calc
              ∑ i, star (((p1 : ℂ) • e + (p2 : ℂ) • f) i) * (((p1 : ℂ) • e + (p2 : ℂ) • f) i)
                = ∑ i, (↑(p1 ^ 2) * (star (e i) * e i) + ↑(p2 ^ 2) * (star (f i) * f i) +
                    ↑(p1 * p2) * (star (e i) * f i + star (f i) * e i)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul',
                    Complex.star_def, Complex.conj_ofReal]
                  push_cast; ring
              _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hexp, innerC_self_eq_normSq, innerC_self_eq_normSq, he_unit, hf_unit, hef_orth,
            ← innerC_conj_symm e f, hef_orth, star_zero, Complex.ofReal_one, mul_one, mul_one,
            add_zero, mul_zero, add_zero, ← Complex.ofReal_add, hp1_sq, hp2_sq]
          push_cast; ring
        exact_mod_cast h1
      have hum_unit : IsUnitVec um := by
        unfold IsUnitVec
        have h1 : (normSq um : ℂ) = 1 := by
          rw [← innerC_self_eq_normSq]
          have hum_eq : um = (p2 : ℂ) • e + ((-p1 : ℝ) : ℂ) • f := by
            funext idx; simp [um, sub_eq_add_neg]
          rw [hum_eq]
          have hexp : innerC ((p2 : ℂ) • e + ((-p1 : ℝ) : ℂ) • f) ((p2 : ℂ) • e + ((-p1 : ℝ) : ℂ) • f) =
              ((p2 ^ 2 : ℝ) : ℂ) * innerC e e + (((-p1) ^ 2 : ℝ) : ℂ) * innerC f f +
              ((p2 * (-p1) : ℝ) : ℂ) * (innerC e f + innerC f e) := by
            unfold innerC
            calc
              ∑ i, star (((p2 : ℂ) • e + ((-p1 : ℝ) : ℂ) • f) i) *
                  (((p2 : ℂ) • e + ((-p1 : ℝ) : ℂ) • f) i)
                = ∑ i, (↑(p2 ^ 2) * (star (e i) * e i) + ↑((-p1) ^ 2) * (star (f i) * f i) +
                    ↑(p2 * (-p1)) * (star (e i) * f i + star (f i) * e i)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul',
                    Complex.star_def, Complex.conj_ofReal]
                  push_cast; ring
              _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hexp, innerC_self_eq_normSq, innerC_self_eq_normSq, he_unit, hf_unit, hef_orth,
            ← innerC_conj_symm e f, hef_orth, star_zero, Complex.ofReal_one, mul_one, mul_one,
            add_zero, mul_zero, add_zero, ← Complex.ofReal_add, neg_sq, hp1_sq, hp2_sq]
          push_cast; ring
        exact_mod_cast h1
      have hdiff_eq :
          (innerC ψ (M.mulVec ψ)).re - (innerC e (M.mulVec e)).re =
          s * ((innerC up (M.mulVec up)).re - (innerC um (M.mulVec um)).re) := by
        have hψ_q := hquad_lin c s
        rw [← hψ_ef] at hψ_q
        have hup_q := hquad_lin p1 p2
        have hum_q := hquad_lin p2 (-p1)
        have hum_eq : um = (p2 : ℂ) • e + ((-p1 : ℝ) : ℂ) • f := by
          funext idx; simp [um, sub_eq_add_neg]
        rw [← hum_eq] at hum_q
        rw [hψ_q, hup_q, hum_q]
        linear_combination
          (innerC e (M.mulVec e)).re * (hcs1 + s * (hp2_sq - hp1_sq)) +
          (innerC f (M.mulVec f)).re * (s * (hp1_sq - hp2_sq)) +
          (2 * s * (innerC e (M.mulVec f)).re) * hp1p2.symm
      have he_le : (innerC e (M.mulVec e)).re ≤ 2 :=
        product_state_chsh_le_two A0 A1 B0 B1 hA0 hA1 hB0 hB1 w eB hwv.1 heB
      have hup_le := (abs_le.mp (chshOp_abs_quad_le A0 A1 B0 B1 hA0 hA1 hB0 hB1 up hup_unit)).2
      have hum_ge := (abs_le.mp (chshOp_abs_quad_le A0 A1 B0 B1 hA0 hA1 hB0 hB1 um hum_unit)).1
      have hdiff_le : s * ((innerC up (M.mulVec up)).re - (innerC um (M.mulVec um)).re) ≤
          4 * Real.sqrt 2 * s := by
        have hsub : (innerC up (M.mulVec up)).re - (innerC um (M.mulVec um)).re ≤ 4 * Real.sqrt 2 := by
          linarith
        nlinarith
      linarith

theorem sec4_alice_spectral_floor (dB : ℕ) (ω : Mat (2 * dB)) (δ : ℝ)
    (hω : IsDensityMatrix ω) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 2 * Real.sqrt 2 - 2)
    (hscore : 2 + δ / 4 ≤ chshScore ω) :
    let ωA : Mat 2 := Matrix.of fun a b =>
      ∑ j : Fin dB, ω (finProdFinEquiv (a, j)) (finProdFinEquiv (b, j))
    ∀ (lam : ℝ) (v : Fin 2 → ℂ),
      IsUnitVec v → ωA.mulVec v = (lam : ℂ) • v →
      δ ^ 2 / 512 ≤ lam := by
  dsimp only
  set ωA : Mat 2 := Matrix.of fun a b =>
    ∑ j : Fin dB, ω (finProdFinEquiv (a, j)) (finProdFinEquiv (b, j))
  intro lam v hv heig
  -- Construct orthogonal partner `w = ![-star (v 1), star (v 0)]` of `v` in `ℂ²`
  let w : Fin 2 → ℂ := ![-star (v 1), star (v 0)]
  have hwv : IsOrthonormalPair w v := by
    refine ⟨?_, hv, ?_⟩
    · unfold IsUnitVec normSq w
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.normSq_neg, normSq_star]
      have := hv; unfold IsUnitVec normSq at this; simp only [Fin.sum_univ_two] at this; linarith
    · unfold innerC w
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_neg, star_star]
      ring
  -- Spectral decomposition of `ω = ∑ k, p_k |ψ_k⟩⟨ψ_k|`
  have hωH : ω.IsHermitian := hω.1.1
  let U : Mat (2 * dB) := (hωH.eigenvectorUnitary : Mat (2 * dB))
  have hU : Uᴴ * U = 1 := eigenvectorUnitary_unitary hωH
  have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hdiag : Uᴴ * ω * U = Matrix.diagonal (fun k => (hωH.eigenvalues k : ℂ)) :=
    eigenvectorUnitary_diag hωH
  let ψ : Fin (2 * dB) → Fin (2 * dB) → ℂ := fun k => U.mulVec (Pi.single k 1)
  have hψ_unit : ∀ k, IsUnitVec (ψ k) := fun k => by
    unfold IsUnitVec
    have h1 : (normSq (ψ k) : ℂ) = 1 := by
      rw [← innerC_self_eq_normSq]
      dsimp only [ψ]
      rw [innerC_mulVec_left, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      unfold innerC; simp [Pi.single_apply]
    exact_mod_cast h1
  have hp_nonneg : ∀ k, 0 ≤ hωH.eigenvalues k := fun k => by
    have hcol := (posSemidef_iff_innerC _).mp hω.1 |>.2 (ψ k)
    have heq : innerC (ψ k) (ω.mulVec (ψ k)) = (hωH.eigenvalues k : ℂ) := by
      dsimp only [ψ]
      rw [innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag]
      unfold innerC; simp [Matrix.mulVec_diagonal, Pi.single_apply]
    rw [heq, Complex.ofReal_re] at hcol
    exact hcol
  have hp_sum : ∑ k : Fin (2 * dB), hωH.eigenvalues k = 1 := by
    have htr : (Uᴴ * ω * U).trace = ω.trace := by
      calc
        (Uᴴ * ω * U).trace = (U * (Uᴴ * ω)).trace := Matrix.trace_mul_comm _ _
        _ = ((U * Uᴴ) * ω).trace := by simp [Matrix.mul_assoc]
        _ = ω.trace := by rw [hU', Matrix.one_mul]
    rw [hdiag, hω.2] at htr
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq] at htr
    exact_mod_cast htr
  have htr_ω : ∀ M : Mat (2 * dB),
      (ω * M).trace = ∑ k : Fin (2 * dB), (hωH.eigenvalues k : ℂ) * innerC (ψ k) (M.mulVec (ψ k)) := by
    intro M
    have h1 : (ω * M).trace = (Matrix.diagonal (fun k => (hωH.eigenvalues k : ℂ)) * (Uᴴ * M * U)).trace := by
      have heq : Uᴴ * (ω * M) * U =
          Matrix.diagonal (fun k => (hωH.eigenvalues k : ℂ)) * (Uᴴ * M * U) := by
        rw [← hdiag]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
      calc
        (ω * M).trace = ((U * Uᴴ) * (ω * M)).trace := by rw [hU', Matrix.one_mul]
        _ = (Uᴴ * (ω * M) * U).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm U, Matrix.mul_assoc]
        _ = _ := by rw [heq]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    dsimp only [ψ]
    rw [innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    unfold innerC; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  -- Compute `lam = Tr(ω * (|v⟩⟨v| ⊗ I)) = ∑ k, p_k * normSq (ψv k)`
  let s_k : Fin (2 * dB) → ℝ := fun k =>
    Real.sqrt (normSq (fun j : Fin dB => ∑ a : Fin 2, star (v a) * ψ k (finProdFinEquiv (a, j))))
  have hlam_eq : lam = ∑ k : Fin (2 * dB), hωH.eigenvalues k * (s_k k) ^ 2 := by
    have hlamC : (lam : ℂ) = innerC v (ωA.mulVec v) := by
      rw [heig, innerC_smul_right, innerC_self_eq_normSq, hv, Complex.ofReal_one, mul_one]
    have htrPv : (ω * kronMat (ketBra v v) (1 : Mat dB)).trace = innerC v (ωA.mulVec v) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hlhs :
          (∑ a : Fin 2, ∑ j : Fin dB, ∑ x : Fin (2 * dB),
            ω (finProdFinEquiv (a, j)) x *
              kronMat (ketBra v v) (1 : Mat dB) x (finProdFinEquiv (a, j))) =
          ∑ a : Fin 2, ∑ b : Fin 2, ∑ j : Fin dB,
            ω (finProdFinEquiv (a, j)) (finProdFinEquiv (b, j)) * (v b * star (v a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hstep :
            (∑ j : Fin dB, ∑ x : Fin (2 * dB),
              ω (finProdFinEquiv (a, j)) x *
                kronMat (ketBra v v) (1 : Mat dB) x (finProdFinEquiv (a, j))) =
            ∑ j : Fin dB, ∑ b : Fin 2,
              ω (finProdFinEquiv (a, j)) (finProdFinEquiv (b, j)) * (v b * star (v a)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single j]
          · simp [kronMat, kronRect, Matrix.kroneckerMap_apply, ketBra]
          · intro j' _ hj'
            simp [kronMat, kronRect, Matrix.kroneckerMap_apply, hj']
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hstep, Finset.sum_comm]
      rw [hlhs]
      unfold innerC ωA
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hPv_k : ∀ k, innerC (ψ k) ((kronMat (ketBra v v) (1 : Mat dB)).mulVec (ψ k)) =
        (((s_k k) ^ 2 : ℝ) : ℂ) := by
      intro k
      have hs2 : (s_k k) ^ 2 =
          normSq (fun j : Fin dB => ∑ a : Fin 2, star (v a) * ψ k (finProdFinEquiv (a, j))) :=
        Real.sq_sqrt (normSq_nonneg _)
      rw [hs2]
      unfold normSq innerC
      push_cast
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← star_mul_self_eq_normSq]
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', star_star]
      have hlhs :
          (∑ a : Fin 2, star (ψ k (finProdFinEquiv (a, j))) *
            ∑ x : Fin (2 * dB), kronMat (ketBra v v) (1 : Mat dB) (finProdFinEquiv (a, j)) x * ψ k x) =
          ∑ a : Fin 2, ∑ b : Fin 2,
            star (ψ k (finProdFinEquiv (a, j))) * (v a * star (v b) * ψ k (finProdFinEquiv (b, j))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single j]
        · simp [kronMat, kronRect, Matrix.kroneckerMap_apply, ketBra]
        · intro j' _ hj'
          simp [kronMat, kronRect, Matrix.kroneckerMap_apply, Ne.symm hj']
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hrhs :
          (∑ a : Fin 2, v a * star (ψ k (finProdFinEquiv (a, j)))) *
            (∑ b : Fin 2, star (v b) * ψ k (finProdFinEquiv (b, j))) =
          ∑ a : Fin 2, ∑ b : Fin 2,
            star (ψ k (finProdFinEquiv (a, j))) * (v a * star (v b) * ψ k (finProdFinEquiv (b, j))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hlhs, hrhs]
    have hcomb := htr_ω (kronMat (ketBra v v) (1 : Mat dB))
    rw [htrPv, ← hlamC] at hcomb
    simp_rw [hPv_k] at hcomb
    have hre := congrArg Complex.re hcomb
    simpa [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  have hlam_nn : 0 ≤ lam := by
    rw [hlam_eq]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp_nonneg k) (sq_nonneg _)
  -- Cauchy–Schwarz: `(∑ p_k s_k)² ≤ (∑ p_k) * (∑ p_k s_k²) = lam`
  have hcs_s : ∑ k : Fin (2 * dB), hωH.eigenvalues k * s_k k ≤ Real.sqrt lam := by
    have hsq : (∑ k : Fin (2 * dB), hωH.eigenvalues k * s_k k) ^ 2 ≤ lam := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k => Real.sqrt (hωH.eigenvalues k))
        (fun k => Real.sqrt (hωH.eigenvalues k) * s_k k)
      have hlhs : (∑ k : Fin (2 * dB), Real.sqrt (hωH.eigenvalues k) *
          (Real.sqrt (hωH.eigenvalues k) * s_k k)) =
          ∑ k : Fin (2 * dB), hωH.eigenvalues k * s_k k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hp_nonneg k)]
      have hrhs1 : (∑ k : Fin (2 * dB), Real.sqrt (hωH.eigenvalues k) ^ 2) = 1 := by
        calc
          (∑ k : Fin (2 * dB), Real.sqrt (hωH.eigenvalues k) ^ 2)
            = ∑ k : Fin (2 * dB), hωH.eigenvalues k :=
              Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hp_nonneg k)
          _ = 1 := hp_sum
      have hrhs2 : (∑ k : Fin (2 * dB), (Real.sqrt (hωH.eigenvalues k) * s_k k) ^ 2) = lam := by
        rw [hlam_eq]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, Real.sq_sqrt (hp_nonneg k)]
      rw [hlhs, hrhs1, hrhs2, one_mul] at h1
      exact h1
    have hnn : 0 ≤ ∑ k : Fin (2 * dB), hωH.eigenvalues k * s_k k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hp_nonneg k) (Real.sqrt_nonneg _)
    exact Real.le_sqrt_of_sq_le hsq
  -- Bound `chshScore ω ≤ 2 + 4√2 √lam`
  have hscore_le : chshScore ω ≤ 2 + 4 * Real.sqrt 2 * Real.sqrt lam := by
    unfold chshScore
    apply Real.sSup_le _ (by positivity)
    rintro _ ⟨A0, A1, B0, B1, hA0, hA1, hB0, hB1, rfl⟩
    rw [htr_ω (chshOp A0 A1 B0 B1), Complex.re_sum]
    calc
      ∑ k : Fin (2 * dB), ((hωH.eigenvalues k : ℂ) * innerC (ψ k) ((chshOp A0 A1 B0 B1).mulVec (ψ k))).re
        = ∑ k : Fin (2 * dB), hωH.eigenvalues k * (innerC (ψ k) ((chshOp A0 A1 B0 B1).mulVec (ψ k))).re := by
          refine Finset.sum_congr rfl fun k _ => by
            simp [Complex.mul_re]
      _ ≤ ∑ k : Fin (2 * dB), hωH.eigenvalues k * (2 + 4 * Real.sqrt 2 * s_k k) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (pure_state_chsh_perturbation A0 A1 B0 B1 hA0 hA1 hB0 hB1 w v hwv (ψ k) (hψ_unit k))
            (hp_nonneg k)
      _ = 2 * (∑ k : Fin (2 * dB), hωH.eigenvalues k) +
          4 * Real.sqrt 2 * (∑ k : Fin (2 * dB), hωH.eigenvalues k * s_k k) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = 2 + 4 * Real.sqrt 2 * (∑ k : Fin (2 * dB), hωH.eigenvalues k * s_k k) := by
          rw [hp_sum, mul_one]
      _ ≤ 2 + 4 * Real.sqrt 2 * Real.sqrt lam := by
          have h4 : 0 ≤ 4 * Real.sqrt 2 := by positivity
          nlinarith
  -- Conclude `δ / 4 ≤ 4√2 √lam ⇒ δ² / 512 ≤ lam`
  have hgap : δ / 4 ≤ 4 * Real.sqrt 2 * Real.sqrt lam := by linarith
  have hsq : (δ / 4) ^ 2 ≤ (4 * Real.sqrt 2 * Real.sqrt lam) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hgap 2
  have hrhs_sq : (4 * Real.sqrt 2 * Real.sqrt lam) ^ 2 = 32 * lam := by
    calc
      (4 * Real.sqrt 2 * Real.sqrt lam) ^ 2 = 16 * (Real.sqrt 2) ^ 2 * (Real.sqrt lam) ^ 2 := by ring
      _ = 16 * 2 * lam := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hlam_nn]
      _ = 32 * lam := by ring
  rw [hrhs_sq] at hsq
  linarith

/-! ### Part 5 & 6: Compactness of Reduced CHSH Set & Finite-Subcover Dimension-Free Rate Floor -/

theorem chshOp_entry_bound {dA dB : ℕ}
    (A0 A1 : Mat dA) (B0 B1 : Mat dB)
    (hA0 : IsHermContraction A0) (hA1 : IsHermContraction A1)
    (hB0 : IsHermContraction B0) (hB1 : IsHermContraction B1)
    (i j : Fin (dA * dB)) :
    ‖chshOp A0 A1 B0 B1 i j‖ ≤ 4 * Real.sqrt 2 := by
  set M := chshOp A0 A1 B0 B1
  have hMH : M.IsHermitian := by
    dsimp only [M, chshOp]
    exact (kronMat_isHermitian (hA0.1.add hA1.1) hB0.1).add
      (kronMat_isHermitian (hA0.1.sub hA1.1) hB1.1)
  have hbound : ∀ u : Fin (dA * dB) → ℂ, IsUnitVec u → |(innerC u (M.mulVec u)).re| ≤ 2 * Real.sqrt 2 :=
    chshOp_abs_quad_le A0 A1 B0 B1 hA0 hA1 hB0 hB1
  have hquad_gen : ∀ x : Fin (dA * dB) → ℂ,
      |(innerC x (M.mulVec x)).re| ≤ 2 * Real.sqrt 2 * normSq x := by
    intro x
    by_cases hx : normSq x = 0
    · have hx0 := (normSq_eq_zero_iff x).mp hx; subst hx0; simp [innerC, normSq, Matrix.mulVec_zero]
    · have hx_pos : 0 < normSq x := lt_of_le_of_ne (normSq_nonneg x) (Ne.symm hx)
      let r := Real.sqrt (normSq x)
      have hr : 0 < r := Real.sqrt_pos.mpr hx_pos
      let u : Fin (dA * dB) → ℂ := ((1 / r : ℝ) : ℂ) • x
      have hu : IsUnitVec u := by
        unfold IsUnitVec normSq u
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        change (1 / r) * (1 / r) * normSq x = 1
        have hsq : r * r = normSq x := Real.mul_self_sqrt (le_of_lt hx_pos)
        field_simp [ne_of_gt hr]; linarith
      have hx_eq : x = (r : ℂ) • u := by
        dsimp only [u]; rw [smul_smul]
        have h1 : (r : ℂ) * ((1 / r : ℝ) : ℂ) = 1 := by norm_cast; field_simp [ne_of_gt hr]
        rw [h1, one_smul]
      rw [hx_eq, innerC_smul_quad_re, abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt hr) (le_of_lt hr))]
      have hsq : r * r = normSq x := Real.mul_self_sqrt (le_of_lt hx_pos)
      rw [hsq, ← hx_eq]
      nlinarith [hbound u hu]
  -- Polarization identity for `M i j = innerC (e i) (M *ᵥ e j)`
  let ei : Fin (dA * dB) → ℂ := Pi.single i 1
  let ej : Fin (dA * dB) → ℂ := Pi.single j 1
  have hei : normSq ei = 1 := by unfold normSq ei; simp [Pi.single_apply]
  have hej : normSq ej = 1 := by unfold normSq ej; simp [Pi.single_apply]
  have hMij : M i j = innerC ei (M.mulVec ej) := by
    unfold innerC ei ej; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  -- Real part from `ei + ej` and `ei - ej`; imaginary part from `ei + i ej` and `ei - i ej`
  have hre_bound : |(M i j).re| ≤ 2 * Real.sqrt 2 := by
    have hpol : 4 * (M i j).re =
        (innerC (ei + ej) (M.mulVec (ei + ej))).re - (innerC (ei - ej) (M.mulVec (ei - ej))).re := by
      have hsym : (innerC ej (M.mulVec ei)).re = (innerC ei (M.mulVec ej)).re := by
        have hc : star (innerC ei (M.mulVec ej)) = innerC ej (M.mulVec ei) := by
          rw [innerC_conj_symm, innerC_mulVec_left, hMH.eq]
        have := congrArg Complex.re hc; simpa [Complex.star_def] using this.symm
      have hexp : ∀ (s : ℂ), (s = 1 ∨ s = -1) →
          (innerC (ei + s • ej) (M.mulVec (ei + s • ej))).re =
          (innerC ei (M.mulVec ei)).re + (innerC ej (M.mulVec ej)).re +
          2 * s.re * (innerC ei (M.mulVec ej)).re := by
        intro s hs
        have hsi : s.im = 0 := by rcases hs with rfl | rfl <;> simp
        have hss : star s * s = 1 := by rcases hs with rfl | rfl <;> simp
        have hsconj : star s = s := by rcases hs with rfl | rfl <;> simp
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        have h1 : innerC (ei + s • ej) (M.mulVec ei + s • M.mulVec ej) =
            innerC ei (M.mulVec ei) + (star s * s) * innerC ej (M.mulVec ej) +
            s * innerC ei (M.mulVec ej) + star s * innerC ej (M.mulVec ei) := by
          unfold innerC; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul']
          have hf : ∀ k, (star (ei k) + star s * star (ej k)) * (M.mulVec ei k + s * M.mulVec ej k) =
              star (ei k) * M.mulVec ei k + (star s * s) * (star (ej k) * M.mulVec ej k) +
              s * (star (ei k) * M.mulVec ej k) + star s * (star (ej k) * M.mulVec ei k) :=
            fun k => by ring
          simp_rw [hf, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h1, hss, one_mul, hsconj]
        simp only [Complex.add_re, Complex.mul_re, hsi, zero_mul, sub_zero, hsym]
        ring
      have hp := hexp 1 (Or.inl rfl)
      have hm := hexp (-1) (Or.inr rfl)
      have hsub : ei + (-1 : ℂ) • ej = ei - ej := by funext k; simp [sub_eq_add_neg]
      rw [one_smul] at hp
      rw [hsub] at hm
      rw [hMij, hp, hm]
      simp; ring
    have hnp : normSq (ei + ej) + normSq (ei - ej) = 4 := by
      have h1 : (normSq (ei + ej) : ℂ) + (normSq (ei - ej) : ℂ) = 4 := by
        rw [← innerC_self_eq_normSq, ← innerC_self_eq_normSq]
        have hsum : innerC (ei + ej) (ei + ej) + innerC (ei - ej) (ei - ej) =
            2 * innerC ei ei + 2 * innerC ej ej := by
          unfold innerC; simp only [Pi.add_apply, Pi.sub_apply, star_add, star_sub]
          rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum, innerC_self_eq_normSq, innerC_self_eq_normSq, hei, hej]; norm_num
      exact_mod_cast h1
    have h1 := hquad_gen (ei + ej)
    have h2 := hquad_gen (ei - ej)
    have htri : |4 * (M i j).re| ≤ |(innerC (ei + ej) (M.mulVec (ei + ej))).re| +
        |(innerC (ei - ej) (M.mulVec (ei - ej))).re| := by
      rw [hpol]; exact abs_sub _ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
    have hsum_r : 2 * Real.sqrt 2 * normSq (ei + ej) + 2 * Real.sqrt 2 * normSq (ei - ej) =
        8 * Real.sqrt 2 := by rw [← mul_add, hnp]; ring
    linarith
  have him_bound : |(M i j).im| ≤ 2 * Real.sqrt 2 := by
    have hpol : 4 * (M i j).im =
        (innerC (ei - Complex.I • ej) (M.mulVec (ei - Complex.I • ej))).re -
        (innerC (ei + Complex.I • ej) (M.mulVec (ei + Complex.I • ej))).re := by
      have hsym : (innerC ej (M.mulVec ei)).im = -(innerC ei (M.mulVec ej)).im := by
        have hc : star (innerC ei (M.mulVec ej)) = innerC ej (M.mulVec ei) := by
          rw [innerC_conj_symm, innerC_mulVec_left, hMH.eq]
        have := congrArg Complex.im hc; simpa [Complex.star_def] using this.symm
      have hexp : ∀ (s : ℂ), (s = Complex.I ∨ s = -Complex.I) →
          (innerC (ei + s • ej) (M.mulVec (ei + s • ej))).re =
          (innerC ei (M.mulVec ei)).re + (innerC ej (M.mulVec ej)).re -
          2 * s.im * (innerC ei (M.mulVec ej)).im := by
        intro s hs
        have hsr : s.re = 0 := by rcases hs with rfl | rfl <;> simp
        have hss : star s * s = 1 := by rcases hs with rfl | rfl <;> simp
        have hsconj : star s = -s := by rcases hs with rfl | rfl <;> simp
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        have h1 : innerC (ei + s • ej) (M.mulVec ei + s • M.mulVec ej) =
            innerC ei (M.mulVec ei) + (star s * s) * innerC ej (M.mulVec ej) +
            s * innerC ei (M.mulVec ej) + star s * innerC ej (M.mulVec ei) := by
          unfold innerC; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul']
          have hf : ∀ k, (star (ei k) + star s * star (ej k)) * (M.mulVec ei k + s * M.mulVec ej k) =
              star (ei k) * M.mulVec ei k + (star s * s) * (star (ej k) * M.mulVec ej k) +
              s * (star (ei k) * M.mulVec ej k) + star s * (star (ej k) * M.mulVec ei k) :=
            fun k => by ring
          simp_rw [hf, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h1, hss, one_mul, hsconj]
        simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, hsr,
          zero_mul, zero_sub, neg_zero, hsym]
        ring
      have hp := hexp Complex.I (Or.inl rfl)
      have hm := hexp (-Complex.I) (Or.inr rfl)
      have hsub : ei + (-Complex.I) • ej = ei - Complex.I • ej := by
        funext k; simp [sub_eq_add_neg]
      rw [hsub] at hm
      rw [hMij, hp, hm]
      simp; ring
    have hnp : normSq (ei - Complex.I • ej) + normSq (ei + Complex.I • ej) = 4 := by
      have h1 : (normSq (ei - Complex.I • ej) : ℂ) + (normSq (ei + Complex.I • ej) : ℂ) = 4 := by
        rw [← innerC_self_eq_normSq, ← innerC_self_eq_normSq]
        have hsum : innerC (ei - Complex.I • ej) (ei - Complex.I • ej) +
            innerC (ei + Complex.I • ej) (ei + Complex.I • ej) =
            2 * innerC ei ei + 2 * innerC ej ej := by
          unfold innerC; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            star_add, star_sub, star_mul', Complex.star_def, Complex.conj_I]
          rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            ring_nf; rw [hI2]; ring
        rw [hsum, innerC_self_eq_normSq, innerC_self_eq_normSq, hei, hej]; norm_num
      exact_mod_cast h1
    have h1 := hquad_gen (ei - Complex.I • ej)
    have h2 := hquad_gen (ei + Complex.I • ej)
    have htri : |4 * (M i j).im| ≤
        |(innerC (ei - Complex.I • ej) (M.mulVec (ei - Complex.I • ej))).re| +
        |(innerC (ei + Complex.I • ej) (M.mulVec (ei + Complex.I • ej))).re| := by
      rw [hpol]; exact abs_sub _ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
    have hsum_i : 2 * Real.sqrt 2 * normSq (ei - Complex.I • ej) +
        2 * Real.sqrt 2 * normSq (ei + Complex.I • ej) = 8 * Real.sqrt 2 := by
      rw [← mul_add, hnp]; ring
    linarith
  have hnorm_le : ‖M i j‖ ≤ |(M i j).re| + |(M i j).im| := Complex.norm_le_abs_re_add_abs_im _
  linarith

theorem chshScore_continuous {dA dB : ℕ} :
    Continuous (chshScore : Mat (dA * dB) → ℝ) := by
  -- Entrywise bound: `|(ω₁ * M - ω₂ * M).trace.re| ≤ ∑ i j, ‖ω₁ i j - ω₂ i j‖ * (4 √2)`
  have hdiff : ∀ (ω₁ ω₂ : Mat (dA * dB)) (A0 A1 : Mat dA) (B0 B1 : Mat dB),
      IsHermContraction A0 → IsHermContraction A1 →
      IsHermContraction B0 → IsHermContraction B1 →
      |((ω₁ * chshOp A0 A1 B0 B1).trace.re) - ((ω₂ * chshOp A0 A1 B0 B1).trace.re)| ≤
        ∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB), ‖ω₁ i j - ω₂ i j‖ * (4 * Real.sqrt 2) := by
    intro ω₁ ω₂ A0 A1 B0 B1 hA0 hA1 hB0 hB1
    have hsub : ((ω₁ * chshOp A0 A1 B0 B1).trace.re) - ((ω₂ * chshOp A0 A1 B0 B1).trace.re) =
        (((ω₁ - ω₂) * chshOp A0 A1 B0 B1).trace).re := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    rw [hsub]
    calc
      |(((ω₁ - ω₂) * chshOp A0 A1 B0 B1).trace).re|
        ≤ ‖((ω₁ - ω₂) * chshOp A0 A1 B0 B1).trace‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB),
            (ω₁ i j - ω₂ i j) * chshOp A0 A1 B0 B1 j i‖ := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ ≤ ∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB),
            ‖(ω₁ i j - ω₂ i j) * chshOp A0 A1 B0 B1 j i‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB),
            ‖ω₁ i j - ω₂ i j‖ * (4 * Real.sqrt 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (chshOp_entry_bound A0 A1 B0 B1 hA0 hA1 hB0 hB1 j i) (norm_nonneg _)
  have hbdd : ∀ ω : Mat (dA * dB),
      BddAbove { s : ℝ | ∃ (A0 A1 : Mat dA) (B0 B1 : Mat dB),
        IsHermContraction A0 ∧ IsHermContraction A1 ∧
        IsHermContraction B0 ∧ IsHermContraction B1 ∧
        s = (ω * chshOp A0 A1 B0 B1).trace.re } := by
    intro ω
    refine ⟨∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB), ‖ω i j‖ * (4 * Real.sqrt 2), ?_⟩
    rintro _ ⟨A0, A1, B0, B1, hA0, hA1, hB0, hB1, rfl⟩
    have h := hdiff ω 0 A0 A1 B0 B1 hA0 hA1 hB0 hB1
    simp only [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, sub_zero, Matrix.zero_apply] at h
    exact le_trans (le_abs_self _) h
  have hnonempty : ∀ ω : Mat (dA * dB),
      { s : ℝ | ∃ (A0 A1 : Mat dA) (B0 B1 : Mat dB),
        IsHermContraction A0 ∧ IsHermContraction A1 ∧
        IsHermContraction B0 ∧ IsHermContraction B1 ∧
        s = (ω * chshOp A0 A1 B0 B1).trace.re }.Nonempty := by
    intro ω
    have h0 : IsHermContraction (0 : Mat dA) := ⟨by simp [Matrix.IsHermitian], by
      simpa using Matrix.PosSemidef.one⟩
    have h0' : IsHermContraction (0 : Mat dB) := ⟨by simp [Matrix.IsHermitian], by
      simpa using Matrix.PosSemidef.one⟩
    exact ⟨_, 0, 0, 0, 0, h0, h0, h0', h0', rfl⟩
  have hlip : ∀ ω₁ ω₂ : Mat (dA * dB),
      |chshScore ω₁ - chshScore ω₂| ≤
        ∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB), ‖ω₁ i j - ω₂ i j‖ * (4 * Real.sqrt 2) := by
    have hone : ∀ ω₁ ω₂ : Mat (dA * dB),
        chshScore ω₁ - chshScore ω₂ ≤
          ∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB), ‖ω₁ i j - ω₂ i j‖ * (4 * Real.sqrt 2) := by
      intro ω₁ ω₂
      have hle : chshScore ω₁ ≤ chshScore ω₂ +
          ∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB), ‖ω₁ i j - ω₂ i j‖ * (4 * Real.sqrt 2) := by
        unfold chshScore
        apply csSup_le (hnonempty ω₁)
        rintro _ ⟨A0, A1, B0, B1, hA0, hA1, hB0, hB1, rfl⟩
        have h1 : (ω₂ * chshOp A0 A1 B0 B1).trace.re ≤ chshScore ω₂ :=
          le_csSup (hbdd ω₂) ⟨A0, A1, B0, B1, hA0, hA1, hB0, hB1, rfl⟩
        unfold chshScore at h1
        have h2 := (abs_le.mp (hdiff ω₁ ω₂ A0 A1 B0 B1 hA0 hA1 hB0 hB1)).2
        linarith
      linarith
    intro ω₁ ω₂
    refine abs_le.mpr ⟨?_, hone ω₁ ω₂⟩
    have hrev := hone ω₂ ω₁
    have hsym : (∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB), ‖ω₂ i j - ω₁ i j‖ * (4 * Real.sqrt 2)) =
        ∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB), ‖ω₁ i j - ω₂ i j‖ * (4 * Real.sqrt 2) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [norm_sub_rev]
    rw [hsym] at hrev
    linarith
  rw [continuous_iff_continuousAt]
  intro ω
  rw [Metric.continuousAt_iff']
  intro ε hε
  let L : ℝ := ((dA * dB : ℕ) : ℝ) ^ 2 * (4 * Real.sqrt 2) + 1
  have hL : 0 < L := by positivity
  let U : Set (Mat (dA * dB)) :=
    ⋂ i : Fin (dA * dB), ⋂ j : Fin (dA * dB),
      { ω' : Mat (dA * dB) | ‖ω' i j - ω i j‖ < ε / L }
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => by
      have hcont_ij : Continuous (fun ω' : Mat (dA * dB) => ω' i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact isOpen_lt (continuous_norm.comp (hcont_ij.sub continuous_const)) continuous_const
  have hωU : ω ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, norm_zero]
    exact fun _ _ => div_pos hε hL
  filter_upwards [hU_open.mem_nhds hωU] with ω' hω'
  rw [Real.dist_eq]
  have hbound := hlip ω' ω
  have hsum_le : (∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB), ‖ω' i j - ω i j‖ * (4 * Real.sqrt 2)) ≤
      ((dA * dB : ℕ) : ℝ) ^ 2 * (4 * Real.sqrt 2) * (ε / L) := by
    calc
      ∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB), ‖ω' i j - ω i j‖ * (4 * Real.sqrt 2)
        ≤ ∑ _i : Fin (dA * dB), ∑ _j : Fin (dA * dB), (ε / L) * (4 * Real.sqrt 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hij : ‖ω' i j - ω i j‖ < ε / L := by
            simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hω'
            exact hω' i j
          exact mul_le_mul_of_nonneg_right (le_of_lt hij) (by positivity)
      _ = ((dA * dB : ℕ) : ℝ) ^ 2 * (4 * Real.sqrt 2) * (ε / L) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hlt : ((dA * dB : ℕ) : ℝ) ^ 2 * (4 * Real.sqrt 2) * (ε / L) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hL]
    dsimp only [L]
    nlinarith
  linarith

theorem isCompact_chsh_reduced_set (dB_red : ℕ) (δ : ℝ) :
    IsCompact { ω : Mat (2 * dB_red) | IsDensityMatrix ω ∧ 2 + δ / 4 ≤ chshScore ω } := by
  let S_ball : Set (Mat (2 * dB_red)) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hS_compact : IsCompact S_ball :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hS_compact.of_isClosed_subset ?_ ?_
  · -- Closedness: intersection of closed sets (`ωᴴ = ω`, `0 ≤ Re ⟨x, ω x⟩`, `Tr ω = 1`, `2 + δ/4 ≤ chshScore ω`)
    have hHerm : IsClosed { ω : Mat (2 * dB_red) | ω.IsHermitian } := by
      have heq : { ω : Mat (2 * dB_red) | ω.IsHermitian } =
          ⋂ i : Fin (2 * dB_red), ⋂ j : Fin (2 * dB_red),
            { ω : Mat (2 * dB_red) | star (ω j i) = ω i j } := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h i j => by rw [← Matrix.conjTranspose_apply, h.eq],
               fun h => by ext i j; rw [Matrix.conjTranspose_apply]; exact h i j⟩
      rw [heq]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      exact isClosed_eq (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
        ((continuous_apply j).comp (continuous_apply i))
    have hNonneg : IsClosed { ω : Mat (2 * dB_red) |
        ∀ x : Fin (2 * dB_red) → ℂ, 0 ≤ (innerC x (ω.mulVec x)).re } := by
      have heq : { ω : Mat (2 * dB_red) |
          ∀ x : Fin (2 * dB_red) → ℂ, 0 ≤ (innerC x (ω.mulVec x)).re } =
          ⋂ x : Fin (2 * dB_red) → ℂ,
            { ω : Mat (2 * dB_red) | 0 ≤ (innerC x (ω.mulVec x)).re } := by
        ext ω; simp
      rw [heq]
      refine isClosed_iInter fun x => isClosed_le continuous_const ?_
      have hcont : Continuous (fun ω : Mat (2 * dB_red) => innerC x (ω.mulVec x)) := by
        unfold innerC
        refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
        simp only [Matrix.mulVec, dotProduct]
        refine continuous_finsetSum _ fun j _ => ?_
        have hcont_ij : Continuous (fun ω : Mat (2 * dB_red) => ω i j) :=
          (continuous_apply j).comp (continuous_apply i)
        exact hcont_ij.mul continuous_const
      exact Complex.continuous_re.comp hcont
    have hTr : IsClosed { ω : Mat (2 * dB_red) | ω.trace = 1 } := by
      have hcont : Continuous (fun ω : Mat (2 * dB_red) => ω.trace) := by
        simp only [Matrix.trace, Matrix.diag_apply]
        exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
      exact isClosed_eq hcont continuous_const
    have hScore : IsClosed { ω : Mat (2 * dB_red) | 2 + δ / 4 ≤ chshScore ω } :=
      isClosed_le continuous_const chshScore_continuous
    have heq : { ω : Mat (2 * dB_red) | IsDensityMatrix ω ∧ 2 + δ / 4 ≤ chshScore ω } =
        ({ ω : Mat (2 * dB_red) | ω.IsHermitian } ∩
         { ω : Mat (2 * dB_red) | ∀ x, 0 ≤ (innerC x (ω.mulVec x)).re }) ∩
        { ω : Mat (2 * dB_red) | ω.trace = 1 } ∩
        { ω : Mat (2 * dB_red) | 2 + δ / 4 ≤ chshScore ω } := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, IsDensityMatrix, posSemidef_iff_innerC]
    rw [heq]
    exact ((hHerm.inter hNonneg).inter hTr).inter hScore
  · -- Subset of `S_ball`: every density matrix has `‖ω i j‖ ≤ 1`
    intro ω hω i _ j _
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hρ : IsDensityMatrix ω := hω.1
    have hdiag_nn : ∀ k : Fin (2 * dB_red), 0 ≤ (ω k k).re := fun k => by
      have h := (posSemidef_iff_innerC _).mp hρ.1 |>.2 (Pi.single k 1)
      have heq : innerC (Pi.single k 1) (ω.mulVec (Pi.single k 1)) = ω k k := by
        unfold innerC; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rwa [heq] at h
    have hdiag_le : ∀ k : Fin (2 * dB_red), (ω k k).re ≤ 1 := fun k => by
      have htr : ∑ l : Fin (2 * dB_red), (ω l l).re = 1 := by
        have := congrArg Complex.re hρ.2
        simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using this
      have hle := Finset.single_le_sum (fun l _ => hdiag_nn l) (Finset.mem_univ k)
      linarith
    have hdiag_im : ∀ k : Fin (2 * dB_red), (ω k k).im = 0 := fun k => by
      have hc := congrFun (congrFun hρ.1.1.eq k) k
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hc
      have := congrArg Complex.im hc; simp at this; linarith
    by_cases hij : i = j
    · subst hij
      have hrew : ω i i = ((ω i i).re : ℂ) := Complex.ext rfl (by simp [hdiag_im i])
      rw [hrew, Complex.norm_real, Real.norm_of_nonneg (hdiag_nn i)]
      exact hdiag_le i
    · by_cases h0 : ω i j = 0
      · rw [h0, norm_zero]; norm_num
      · let c : ℂ := star (ω i j) / (‖ω i j‖ : ℂ)
        let x : Fin (2 * dB_red) → ℂ := Pi.single i 1 - c • Pi.single j 1
        have hpsd := (posSemidef_iff_innerC _).mp hρ.1 |>.2 x
        have hωji : ω j i = star (ω i j) := by
          have hc := congrFun (congrFun hρ.1.1.eq j) i
          simpa [Matrix.conjTranspose_apply] using hc.symm
        have hnorm_pos : 0 < ‖ω i j‖ := norm_pos_iff.mpr h0
        have hc_norm : star c * c = 1 := by
          dsimp only [c]
          rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
          have hne : (‖ω i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
          field_simp [hne]
          rw [← Complex.star_def, mul_star_self_eq_normSq, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow, sq]
        have hquad : innerC x (ω.mulVec x) =
            ω i i + ω j j - ((2 * ‖ω i j‖ : ℝ) : ℂ) := by
          have hx_mv : ω.mulVec x = (fun k => ω k i - c * ω k j) := by
            funext k; simp [x, Matrix.mulVec, dotProduct, Pi.single_apply, mul_sub]; ring
          rw [hx_mv]
          unfold innerC
          have hsum : ∀ k : Fin (2 * dB_red),
              star (x k) * (ω k i - c * ω k j) =
              (if k = i then ω i i - c * ω i j else 0) +
              (if k = j then -star c * (ω j i - c * ω j j) else 0) := by
            intro k
            by_cases hki : k = i
            · subst hki; simp [x, hij]
            · by_cases hkj : k = j
              · subst hkj; simp [x, Ne.symm hij]
              · simp [x, hki, hkj]
          simp_rw [hsum, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hterm1 : c * ω i j = (‖ω i j‖ : ℂ) := by
            dsimp only [c]
            have hne : (‖ω i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
            rw [div_mul_eq_mul_div, star_mul_self_eq_normSq, Complex.normSq_eq_norm_sq,
              Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hne]
          have hterm2 : star c * ω j i = (‖ω i j‖ : ℂ) := by
            rw [hωji, ← star_mul', hterm1, Complex.star_def, Complex.conj_ofReal]
          have h2 : -star c * (ω j i - c * ω j j) = -(star c * ω j i) + (star c * c) * ω j j := by
            ring
          rw [h2, hc_norm, one_mul, hterm1, hterm2]
          push_cast; ring
        rw [hquad, Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hpsd
        linarith [hdiag_le i, hdiag_le j]

theorem sec4_compactness_rate_floor (I : OneWayDistillationInterface) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 2 * Real.sqrt 2 - 2) :
    ∃ f : ℝ, 0 < f ∧
      ∀ (dA dB : ℕ) (ω : Mat (dA * dB)),
        IsDensityMatrix ω → 2 + δ ≤ chshScore ω →
        f ≤ min (I.D_to dA dB ω) (I.D_from dA dB ω) := by
  let d_red : ℕ := 2 * (1 + Nat.ceil (8 * Real.pi / δ))
  let K : Set (Mat (2 * d_red)) :=
    { ω : Mat (2 * d_red) | IsDensityMatrix ω ∧ 2 + δ / 4 ≤ chshScore ω }
  have hK : IsCompact K := isCompact_chsh_reduced_set d_red δ
  have hcover : K ⊆ ⋃ m : ℕ, I.GoodFidelity98 d_red (m + 1) := by
    intro ω hω
    obtain ⟨m, hm0, hmem⟩ := I.pointwise_protocol d_red ω hω.1 δ hδ0 hω.2
    refine Set.mem_iUnion.mpr ⟨m - 1, ?_⟩
    rwa [Nat.sub_add_cancel hm0]
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun m : ℕ => I.GoodFidelity98 d_red (m + 1))
    (fun m => I.good_isOpen d_red (m + 1)) hcover
  let m_δ : ℕ := F.sup (fun m => m + 1) + 1
  have hm_pos : 0 < m_δ := Nat.succ_pos _
  have hunif : ∀ ω_red : Mat (2 * d_red),
      IsDensityMatrix ω_red → 2 + δ / 4 ≤ chshScore ω_red →
      ω_red ∈ I.GoodFidelity98 d_red m_δ := by
    intro ω_red h1 h2
    have hmem : ω_red ∈ ⋃ m ∈ F, I.GoodFidelity98 d_red (m + 1) := hF ⟨h1, h2⟩
    rcases Set.mem_iUnion₂.mp hmem with ⟨m, hmF, hωm⟩
    have hle : m + 1 ≤ m_δ := le_trans (Finset.le_sup (f := fun k => k + 1) hmF) (Nat.le_succ _)
    exact I.good_mono d_red hle hωm
  have hp_pos : 0 < chshMarkovP δ := (sec4_markov_bound δ hδ0 hδ1).1
  have hc0_pos : 0 < twirledHashingC0 := twirledHashingC0_pos
  refine ⟨chshMarkovP δ * (twirledHashingC0 / (2 * (m_δ : ℝ))), by positivity, ?_⟩
  intro dA dB ω hω hsc
  exact le_min
    (I.retained_hashing_to δ d_red m_δ hδ0 hδ1 hm_pos le_rfl hunif dA dB ω hω hsc)
    (I.retained_hashing_from δ d_red m_δ hδ0 hδ1 hm_pos le_rfl hunif dA dB ω hω hsc)

/-! ### Main Target `c05` -/

theorem c05_dimension_free_chsh_distillation_bounds :
    (∀ δ : ℝ, 0 < δ → δ ≤ 2 * Real.sqrt 2 - 2 →
      0 < chshMarkovP δ ∧
      ∀ (k : ℕ) (q s : Fin k → ℝ),
        (∀ i, 0 ≤ q i) → (∑ i, q i = 1) →
        (∀ i, s i ≤ 2 * Real.sqrt 2) → 2 + δ ≤ ∑ i, q i * s i →
        chshMarkovP δ ≤ ∑ i : Fin k, if 2 + δ / 2 ≤ s i then q i else 0) ∧
    (0 < twirledHashingC0) ∧
    (∀ (d : ℕ), 0 < d → ∀ (σ : Mat (2 * d)),
      let ωd : Fin (d * d) → ℂ := fun idx =>
        let p := finProdFinEquiv.symm idx
        if p.1 = p.2 then ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0
      let F_apply : Mat d → Mat 2 := fun E =>
        Matrix.of fun a b =>
          ∑ i : Fin d, ∑ j : Fin d,
            E i j * σ (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j))
      let res : Mat (2 * d) :=
        Matrix.of fun r c =>
          let pr := finProdFinEquiv.symm r
          let pc := finProdFinEquiv.symm c
          ∑ i : Fin d, ∑ j : Fin d,
            (ketBra ωd ωd) (finProdFinEquiv (i, pr.2)) (finProdFinEquiv (j, pc.2)) *
              (F_apply (Matrix.single i j 1)) pr.1 pc.1
      res = ((1 / (d : ℝ) : ℝ) : ℂ) • σ) ∧
    (∀ (dB : ℕ) (ω : Mat (2 * dB)) (δ : ℝ),
      IsDensityMatrix ω → 0 < δ → δ ≤ 2 * Real.sqrt 2 - 2 →
      2 + δ / 4 ≤ chshScore ω →
      let ωA : Mat 2 := Matrix.of fun a b =>
        ∑ j : Fin dB, ω (finProdFinEquiv (a, j)) (finProdFinEquiv (b, j))
      ∀ (lam : ℝ) (v : Fin 2 → ℂ),
        IsUnitVec v → ωA.mulVec v = (lam : ℂ) • v →
        δ ^ 2 / 512 ≤ lam) ∧
    (∀ (dB_red : ℕ) (δ : ℝ),
      IsCompact { ω : Mat (2 * dB_red) | IsDensityMatrix ω ∧ 2 + δ / 4 ≤ chshScore ω }) ∧
    (∀ (I : OneWayDistillationInterface) (δ : ℝ),
      0 < δ → δ ≤ 2 * Real.sqrt 2 - 2 →
      ∃ f : ℝ, 0 < f ∧
        ∀ (dA dB : ℕ) (ω : Mat (dA * dB)),
          IsDensityMatrix ω → 2 + δ ≤ chshScore ω →
          f ≤ min (I.D_to dA dB ω) (I.D_from dA dB ω)) :=
  ⟨sec4_markov_bound, twirledHashingC0_pos, sec4_choi_preparation, sec4_alice_spectral_floor,
   isCompact_chsh_reduced_set, sec4_compactness_rate_floor⟩

end DepolarizingCriterion
