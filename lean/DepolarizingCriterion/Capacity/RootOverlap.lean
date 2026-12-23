-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Foundations.WorkingDefinitions
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The overlap of two purifications

If `A Aᴴ` is close to `Q²` in the Hilbert-Schmidt norm, a contraction `D` turns the purification `A` nearly
into the purification `Q`. The estimate is the inequality of Powers and Størmer, and `D` is written down with
the spectral decomposition of `A Aᴴ`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace DepolarizingCriterion

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

private lemma posSemidef_spectral_decomposition
    {M : Matrix X X ℂ} (hM : M.PosSemidef) :
    ∃ (U : Matrix X X ℂ) (l : X → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i, 0 ≤ l i) ∧
        M = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ := by
  classical
  let hH : M.IsHermitian := hM.isHermitian
  refine ⟨(hH.eigenvectorUnitary : Matrix X X ℂ), hH.eigenvalues,
    ?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · simpa [Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · intro i
    exact hM.eigenvalues_nonneg i
  · simpa [Function.comp_def, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hH.spectral_theorem

private lemma real_diagonal_conjTranspose (d : X → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ =
      Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]

private lemma real_diagonal_mul (d e : X → ℝ) :
    Matrix.diagonal (fun i => (d i : ℂ)) *
        Matrix.diagonal (fun i => (e i : ℂ)) =
      Matrix.diagonal (fun i => ((d i * e i : ℝ) : ℂ)) := by
  simp only [Matrix.diagonal_mul_diagonal, Pi.mul_apply, Complex.ofReal_mul]

private def spectralConjugate (U : Matrix X X ℂ) (d : X → ℝ) :
    Matrix X X ℂ :=
  U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ

private lemma spectralConjugate_mul
    (U : Matrix X X ℂ) (hU : Uᴴ * U = 1) (d e : X → ℝ) :
    spectralConjugate U d * spectralConjugate U e =
      spectralConjugate U (fun i => d i * e i) := by
  unfold spectralConjugate
  calc
    (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ) =
        U * (Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (e i : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (d i : ℂ)) *
          Matrix.diagonal (fun i => (e i : ℂ))) * Uᴴ := by
            rw [hU, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => ((d i * e i : ℝ) : ℂ)) * Uᴴ := by
            rw [real_diagonal_mul]

private lemma spectralConjugate_conjTranspose
    (U : Matrix X X ℂ) (d : X → ℝ) :
    (spectralConjugate U d)ᴴ = spectralConjugate U d := by
  simp only [spectralConjugate, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, real_diagonal_conjTranspose,
    Matrix.mul_assoc]

private lemma spectralConjugate_posSemidef
    (U : Matrix X X ℂ) (d : X → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (spectralConjugate U d).PosSemidef := by
  let R : Matrix X X ℂ :=
    U * Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))
  have hdiag :
      Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) *
          Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) =
        Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [real_diagonal_mul]
    congr 1
    funext i
    exact congrArg (fun r : ℝ => (r : ℂ)) (Real.mul_self_sqrt (hd i))
  have hR : R * Rᴴ = spectralConjugate U d := by
    change
      (U * Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) *
          (U * Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))ᴴ =
        U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ
    rw [Matrix.conjTranspose_mul, real_diagonal_conjTranspose]
    calc
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
      _ = _ := by rw [hdiag]
  rw [← hR]
  exact Matrix.posSemidef_self_mul_conjTranspose R

/-- Every positive semidefinite matrix has a positive semidefinite root. -/
theorem exists_root {M : Matrix X X ℂ} (hM : M.PosSemidef) :
    ∃ Q : Matrix X X ℂ, Q.PosSemidef ∧ Q * Q = M := by
  obtain ⟨U, l, hU, _, hl, hdecomp⟩ := posSemidef_spectral_decomposition hM
  refine ⟨spectralConjugate U (fun i => Real.sqrt (l i)),
    spectralConjugate_posSemidef U _ (fun i => Real.sqrt_nonneg (l i)), ?_⟩
  rw [spectralConjugate_mul U hU]
  have hs : (fun i => Real.sqrt (l i) * Real.sqrt (l i)) = l := by
    funext i
    exact Real.mul_self_sqrt (hl i)
  rw [hs]
  exact hdecomp.symm

private lemma trace_self_mul_conjTranspose_re (A : Matrix X B ℂ) :
    (A * Aᴴ).trace.re = ∑ x, ∑ b, Complex.normSq (A x b) := by
  classical
  have hentry (z : ℂ) : (z * star z).re = Complex.normSq z := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply] <;> ring
  calc
    (A * Aᴴ).trace.re =
        ∑ x, ∑ b, (A x b * star (A x b)).re := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,
            Matrix.conjTranspose_apply]
    _ = ∑ x, ∑ b, Complex.normSq (A x b) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro b hb
      exact hentry (A x b)

private lemma sum_normSq_sub_eq
    {P Q : Matrix X X ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    ∑ x, ∑ y, Complex.normSq ((P - Q) x y) =
      (P * P).trace.re + (Q * Q).trace.re - 2 * (Q * P).trace.re := by
  have hPc : Pᴴ = P := hP
  have hQc : Qᴴ = Q := hQ
  have hmatrix :
      (P - Q) * (P - Q)ᴴ =
        P * P + Q * Q - (P * Q + Q * P) := by
    rw [Matrix.conjTranspose_sub, hPc, hQc]
    noncomm_ring
  rw [← trace_self_mul_conjTranspose_re (P - Q), hmatrix]
  simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
  rw [Matrix.trace_mul_comm P Q]
  ring

private lemma spectralConjugate_trace_re
    (U : Matrix X X ℂ) (hU : Uᴴ * U = 1) (d : X → ℝ) :
    (spectralConjugate U d).trace.re = ∑ i, d i := by
  unfold spectralConjugate
  rw [Matrix.trace_mul_comm (U * Matrix.diagonal (fun i => (d i : ℂ))) Uᴴ]
  rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

private lemma spectralConjugate_sum_normSq
    (U : Matrix X X ℂ) (hU : Uᴴ * U = 1) (d : X → ℝ) :
    (∑ x, ∑ y, Complex.normSq (spectralConjugate U d x y)) =
      ∑ i, d i * d i := by
  rw [← trace_self_mul_conjTranspose_re (spectralConjugate U d),
    spectralConjugate_conjTranspose, spectralConjugate_mul U hU,
    spectralConjugate_trace_re U hU]

private lemma spectralConjugate_mul_trace_re
    (U : Matrix X X ℂ) (d : X → ℝ) (T : Matrix X X ℂ) :
    (spectralConjugate U d * T).trace.re =
      ∑ i, d i * ((Uᴴ * T * U) i i).re := by
  have ht :
      (spectralConjugate U d * T).trace =
        ((Uᴴ * T * U) * Matrix.diagonal (fun i => (d i : ℂ))).trace := by
    unfold spectralConjugate
    calc
      ((U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) * T).trace =
          ((U * Matrix.diagonal (fun i => (d i : ℂ))) * (Uᴴ * T)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((Uᴴ * T) * (U * Matrix.diagonal (fun i => (d i : ℂ)))).trace :=
        Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [ht]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.mul_re, mul_comm]

private lemma trace_mul_re_le (G M : Matrix X X ℂ) :
    (G * M).trace.re ≤
      Real.sqrt (∑ x, ∑ y, Complex.normSq (G x y)) *
        Real.sqrt (∑ x, ∑ y, Complex.normSq (M x y)) := by
  classical
  have hsq (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := by
    first
    | exact (Complex.normSq_eq_norm_sq z).symm
    | exact Complex.sq_norm z
    | simpa only [Complex.norm_def] using
        Real.sq_sqrt (Complex.normSq_nonneg z)
  have hflip :
      (∑ p : X × X, Complex.normSq (M p.2 p.1)) =
        ∑ x, ∑ y, Complex.normSq (M x y) := by
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_comm
  calc
    (G * M).trace.re =
        ∑ p : X × X, (G p.1 p.2 * M p.2 p.1).re := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
    _ ≤ ∑ p : X × X, ‖G p.1 p.2‖ * ‖M p.2 p.1‖ := by
      apply Finset.sum_le_sum
      intro p hp
      calc
        (G p.1 p.2 * M p.2 p.1).re ≤ ‖G p.1 p.2 * M p.2 p.1‖ :=
          Complex.re_le_norm _
        _ = ‖G p.1 p.2‖ * ‖M p.2 p.1‖ := norm_mul _ _
    _ ≤ Real.sqrt (∑ p : X × X, ‖G p.1 p.2‖ ^ 2) *
          Real.sqrt (∑ p : X × X, ‖M p.2 p.1‖ ^ 2) := by
      exact Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (X × X))
        (fun p => ‖G p.1 p.2‖) (fun p => ‖M p.2 p.1‖)
    _ = Real.sqrt (∑ x, ∑ y, Complex.normSq (G x y)) *
          Real.sqrt (∑ x, ∑ y, Complex.normSq (M x y)) := by
      simp_rw [hsq]
      rw [hflip]
      simp only [Fintype.sum_prod_type]

private lemma posSemidef_conjugate_diag_re_nonneg
    {M : Matrix X X ℂ} (hM : M.PosSemidef) (U : Matrix X X ℂ) (i : X) :
    0 ≤ ((Uᴴ * M * U) i i).re := by
  obtain ⟨R, hR, hRR⟩ := exists_root hM
  have hRH : Rᴴ = R := hR.isHermitian
  have hmatrix : Uᴴ * M * U = (R * U)ᴴ * (R * U) := by
    rw [Matrix.conjTranspose_mul, hRH, ← hRR]
    simp only [Matrix.mul_assoc]
  have hentry (z : ℂ) : 0 ≤ (star z * z).re := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith only [sq_nonneg z.re, sq_nonneg z.im]
  calc
    0 ≤ ∑ j : X, (star ((R * U) j i) * (R * U) j i).re :=
      Finset.sum_nonneg (fun j _ => hentry ((R * U) j i))
    _ = ((Uᴴ * M * U) i i).re := by
      have hdiag (N : Matrix X X ℂ) :
          (∑ j : X, (star (N j i) * N j i).re) = ((Nᴴ * N) i i).re := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hmatrix]
      exact hdiag (R * U)

private lemma spectral_diagonal_abs_le
    {P Q : Matrix X X ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (U : Matrix X X ℂ) (hU : Uᴴ * U = 1) (s : X → ℝ)
    (hS : P - Q = spectralConjugate U s) (i : X) :
    |s i| ≤ ((Uᴴ * (P + Q) * U) i i).re := by
  have hconj :
      Uᴴ * (P - Q) * U = Matrix.diagonal (fun j => (s j : ℂ)) := by
    rw [hS]
    unfold spectralConjugate
    calc
      Uᴴ * (U * Matrix.diagonal (fun j => (s j : ℂ)) * Uᴴ) * U =
          (Uᴴ * U) * Matrix.diagonal (fun j => (s j : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hU, Matrix.one_mul, Matrix.mul_one]
  have hdiagS : ((Uᴴ * (P - Q) * U) i i).re = s i := by
    rw [hconj]
    simp
  have hp := posSemidef_conjugate_diag_re_nonneg hP U i
  have hq := posSemidef_conjugate_diag_re_nonneg hQ U i
  have hsub :
      ((Uᴴ * (P - Q) * U) i i).re =
        ((Uᴴ * P * U) i i).re - ((Uᴴ * Q * U) i i).re := by
    simp only [mul_sub, sub_mul, Matrix.sub_apply, Complex.sub_re]
  have hadd :
      ((Uᴴ * (P + Q) * U) i i).re =
        ((Uᴴ * P * U) i i).re + ((Uᴴ * Q * U) i i).re := by
    simp only [mul_add, add_mul, Matrix.add_apply, Complex.add_re]
  rw [hsub] at hdiagS
  rw [hadd]
  apply abs_le.mpr
  constructor <;> linarith only [hp, hq, hdiagS]

private lemma spectral_sign_trace_lower_bound
    {P Q : Matrix X X ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (U : Matrix X X ℂ) (hU : Uᴴ * U = 1) (s : X → ℝ)
    (hS : P - Q = spectralConjugate U s) :
    (∑ i, s i * s i) ≤
      (spectralConjugate U (fun i => if 0 ≤ s i then 1 else -1) *
        (P * P - Q * Q)).trace.re := by
  classical
  let S : Matrix X X ℂ := P - Q
  let T : Matrix X X ℂ := P + Q
  let e : X → ℝ := fun i => if 0 ≤ s i then 1 else -1
  let G : Matrix X X ℂ := spectralConjugate U e
  have hGS : G * S = spectralConjugate U (fun i => e i * s i) := by
    change spectralConjugate U e * (P - Q) =
      spectralConjugate U (fun i => e i * s i)
    rw [hS, spectralConjugate_mul U hU]
  have hSG : S * G = G * S := by
    change (P - Q) * spectralConjugate U e =
      spectralConjugate U e * (P - Q)
    simp only [hS, spectralConjugate_mul U hU]
    apply congrArg (spectralConjugate U)
    funext i
    exact mul_comm _ _
  have hM :
      (P * P - Q * Q) + (P * P - Q * Q) = S * T + T * S := by
    dsimp [S, T]
    noncomm_ring
  have hcyclic : ((G * T) * S).trace = ((G * S) * T).trace := by
    calc
      ((G * T) * S).trace = (S * (G * T)).trace :=
        Matrix.trace_mul_comm _ _
      _ = ((S * G) * T).trace := by simp only [Matrix.mul_assoc]
      _ = ((G * S) * T).trace := by rw [hSG]
  have ht :
      (G * (P * P - Q * Q)).trace + (G * (P * P - Q * Q)).trace =
        ((G * S) * T).trace + ((G * S) * T).trace := by
    calc
      (G * (P * P - Q * Q)).trace + (G * (P * P - Q * Q)).trace =
          (G * ((P * P - Q * Q) + (P * P - Q * Q))).trace := by
            rw [mul_add, Matrix.trace_add]
      _ = (G * (S * T + T * S)).trace := by rw [hM]
      _ = ((G * S) * T).trace + ((G * T) * S).trace := by
        simp only [mul_add, Matrix.trace_add, Matrix.mul_assoc]
      _ = ((G * S) * T).trace + ((G * S) * T).trace := by rw [hcyclic]
  have ht_re := congrArg Complex.re ht
  simp only [Complex.add_re] at ht_re
  have htrace_re :
      (G * (P * P - Q * Q)).trace.re = ((G * S) * T).trace.re := by
    linarith only [ht_re]
  have hformula :
      (G * (P * P - Q * Q)).trace.re =
        ∑ i, (e i * s i) * ((Uᴴ * T * U) i i).re := by
    rw [htrace_re, hGS, spectralConjugate_mul_trace_re]
  change (∑ i, s i * s i) ≤ (G * (P * P - Q * Q)).trace.re
  rw [hformula]
  apply Finset.sum_le_sum
  intro i hi
  have hdiag := spectral_diagonal_abs_le hP hQ U hU s hS i
  have hes : e i * s i = |s i| := by
    by_cases hs : 0 ≤ s i
    · simp [e, hs, abs_of_nonneg hs]
    · have hs' : s i < 0 := lt_of_not_ge hs
      simp [e, hs, abs_of_neg hs']
  rw [hes]
  have hmul := mul_le_mul_of_nonneg_left hdiag (abs_nonneg (s i))
  have habs : |s i| * |s i| = s i * s i := by
    simpa only [pow_two] using sq_abs (s i)
  rw [habs] at hmul
  exact hmul

/-- The inequality of Powers and Størmer, with the Hilbert-Schmidt norm on the right. -/
theorem sum_normSq_sub_le {P Q : Matrix X X ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ∑ x, ∑ y, Complex.normSq ((P - Q) x y) ≤
      Real.sqrt (Fintype.card X) * Real.sqrt (∑ x, ∑ y, Complex.normSq ((P * P - Q * Q) x y)) := by
  classical
  let hS : (P - Q).IsHermitian := hP.isHermitian.sub hQ.isHermitian
  let U : Matrix X X ℂ := (hS.eigenvectorUnitary : Matrix X X ℂ)
  let s : X → ℝ := hS.eigenvalues
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hdecomp : P - Q = spectralConjugate U s := by
    simpa [U, s, spectralConjugate, Function.comp_def,
      Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hS.spectral_theorem
  let e : X → ℝ := fun i => if 0 ≤ s i then 1 else -1
  have hnormG :
      (∑ x, ∑ y, Complex.normSq (spectralConjugate U e x y)) =
        (Fintype.card X : ℝ) := by
    rw [spectralConjugate_sum_normSq U hU]
    calc
      (∑ i, e i * e i) = ∑ _i : X, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [e]
        split_ifs <;> norm_num
      _ = _ := by simp
  calc
    (∑ x, ∑ y, Complex.normSq ((P - Q) x y)) = ∑ i, s i * s i := by
      rw [hdecomp, spectralConjugate_sum_normSq U hU]
    _ ≤ (spectralConjugate U e * (P * P - Q * Q)).trace.re :=
      spectral_sign_trace_lower_bound hP hQ U hU s hdecomp
    _ ≤ Real.sqrt (∑ x, ∑ y, Complex.normSq (spectralConjugate U e x y)) *
          Real.sqrt (∑ x, ∑ y, Complex.normSq ((P * P - Q * Q) x y)) :=
      trace_mul_re_le _ _
    _ = Real.sqrt (Fintype.card X) *
          Real.sqrt (∑ x, ∑ y, Complex.normSq ((P * P - Q * Q) x y)) := by
      rw [hnormG]

private lemma exists_root_contraction (A : Matrix X B ℂ) :
    ∃ (P : Matrix X X ℂ) (D : Matrix B X ℂ),
      P.PosSemidef ∧ P * P = A * Aᴴ ∧ A * D = P ∧
        (1 - D * Dᴴ).PosSemidef ∧
          (∀ b, (∀ x, A x b = 0) → ∀ x, D b x = 0) := by
  classical
  obtain ⟨U, l, hU, _, hl, hdecomp⟩ :=
    posSemidef_spectral_decomposition (Matrix.posSemidef_self_mul_conjTranspose A)
  have hM : A * Aᴴ = spectralConjugate U l := hdecomp
  let r : X → ℝ := fun i => Real.sqrt (l i)
  let P : Matrix X X ℂ := spectralConjugate U r
  let R : Matrix X X ℂ := spectralConjugate U (fun i => (r i)⁻¹)
  let D : Matrix B X ℂ := Aᴴ * R
  have hr : ∀ i, r i * r i = l i := by
    intro i
    exact Real.mul_self_sqrt (hl i)
  have hrr : (fun i => r i * r i) = l := funext hr
  have hlinv : (fun i => l i * (r i)⁻¹) = r := by
    funext i
    calc
      l i * (r i)⁻¹ = (r i * r i) * (r i)⁻¹ := by rw [hr i]
      _ = r i := by
        by_cases hi : r i = 0
        · simp [hi]
        · simp [mul_assoc, hi]
  have hP : P.PosSemidef :=
    spectralConjugate_posSemidef U r (fun i => Real.sqrt_nonneg (l i))
  have hPP : P * P = A * Aᴴ := by
    change spectralConjugate U r * spectralConjugate U r = A * Aᴴ
    rw [spectralConjugate_mul U hU, hrr]
    exact hM.symm
  have hAD : A * D = P := by
    calc
      A * D = (A * Aᴴ) * R := by
        change A * (Aᴴ * R) = (A * Aᴴ) * R
        simp only [Matrix.mul_assoc]
      _ = P := by
        change (A * Aᴴ) * spectralConjugate U (fun i => (r i)⁻¹) =
          spectralConjugate U r
        rw [hM, spectralConjugate_mul U hU, hlinv]
  have hR : Rᴴ = R :=
    spectralConjugate_conjTranspose U (fun i => (r i)⁻¹)
  have hDt : Dᴴ = R * A := by
    change (Aᴴ * R)ᴴ = R * A
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR]
  have hRMR : R * (A * Aᴴ) * R * R = R := by
    change
      spectralConjugate U (fun i => (r i)⁻¹) * (A * Aᴴ) *
          spectralConjugate U (fun i => (r i)⁻¹) *
          spectralConjugate U (fun i => (r i)⁻¹) =
        spectralConjugate U (fun i => (r i)⁻¹)
    rw [hM, spectralConjugate_mul U hU, spectralConjugate_mul U hU,
      spectralConjugate_mul U hU]
    apply congrArg (spectralConjugate U)
    funext i
    calc
      ((r i)⁻¹ * l i * (r i)⁻¹) * (r i)⁻¹ =
          ((r i)⁻¹ * (r i * r i) * (r i)⁻¹) * (r i)⁻¹ := by
            rw [hr i]
      _ = (r i)⁻¹ := by
        by_cases hi : r i = 0
        · simp [hi]
        · simp [← mul_assoc, hi]
  have hE : (D * Dᴴ) * (D * Dᴴ) = D * Dᴴ := by
    rw [hDt]
    change
      ((Aᴴ * R) * (R * A)) * ((Aᴴ * R) * (R * A)) =
        (Aᴴ * R) * (R * A)
    calc
      _ = Aᴴ * (R * (R * (A * Aᴴ) * R * R)) * A := by
        simp only [Matrix.mul_assoc]
      _ = Aᴴ * (R * R) * A := by rw [hRMR]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hH : (1 - D * Dᴴ)ᴴ = 1 - D * Dᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hHH : (1 - D * Dᴴ) * (1 - D * Dᴴ) = 1 - D * Dᴴ := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hE, sub_self, sub_zero]
  have hcontr : (1 - D * Dᴴ).PosSemidef := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self (1 - D * Dᴴ)
    simpa only [hH, hHH] using hh
  refine ⟨P, D, hP, hPP, hAD, hcontr, ?_⟩
  intro b hb x
  change (Aᴴ * R) b x = 0
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro y hy
  simp [Matrix.conjTranspose_apply, hb y]

theorem exists_contraction_overlap (A : Matrix X B ℂ) {Q : Matrix X X ℂ} (hQ : Q.PosSemidef) :
    ∃ D : Matrix B X ℂ, (1 - D * Dᴴ).PosSemidef ∧ (∀ b, (∀ x, A x b = 0) → ∀ x, D b x = 0) ∧
      (∑ x, ∑ b, Complex.normSq (A x b) + (Q * Q).trace.re - Real.sqrt (Fintype.card X) *
          Real.sqrt (∑ x, ∑ y, Complex.normSq ((A * Aᴴ - Q * Q) x y))) / 2 ≤
        (Q * A * D).trace.re := by
  obtain ⟨P, D, hP, hPP, hAD, hD, hzero⟩ := exists_root_contraction A
  refine ⟨D, hD, hzero, ?_⟩
  have htrace : (P * P).trace.re = ∑ x, ∑ b, Complex.normSq (A x b) := by
    rw [hPP]
    exact trace_self_mul_conjTranspose_re A
  have hbound := sum_normSq_sub_le hP hQ
  rw [hPP] at hbound
  rw [sum_normSq_sub_eq hP.isHermitian hQ.isHermitian, htrace] at hbound
  have hoverlap : (Q * A * D).trace.re = (Q * P).trace.re := by
    rw [Matrix.mul_assoc, hAD]
  rw [hoverlap]
  linarith only [hbound]

end DepolarizingCriterion
