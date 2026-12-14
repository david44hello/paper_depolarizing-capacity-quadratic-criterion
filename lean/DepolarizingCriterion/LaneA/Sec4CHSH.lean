-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.Depolarizing
public import DepolarizingCriterion.LaneA.Sec2Criterion

/-!
# Lane A — Section 4.1: Arbitrary-Dimension CHSH Violation Breaks the Quadratic Criterion (`c04`)

Proves unconditionally in pure Mathlib:
1. For any finite-dimensional channel `𝒯` obeying `SatisfiesQuadCriterion 𝒯`, any reference
   dimension `dA`, and any joint density matrix `ρ`, `chshScore ((id ⊗ 𝒯)(ρ)) ≤ 2`.
2. Tsirelson's bound `chshScore ω ≤ 2√2` for every finite-dimensional bipartite density matrix
   via the 6-term sum-of-squares decomposition of `8 I - 2√2 chshOp`.
3. Exact Bell-state attainment `chshScore |Φ⁺⟩⟨Φ⁺| = 2√2`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-! ### Kronecker Product & Density Matrix Trace Helpers -/

theorem kronMat_mul {d₁ d₂ : ℕ} (A₁ A₂ : Mat d₁) (B₁ B₂ : Mat d₂) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) :=
  QuantumChannel.kronRect_mul A₁ A₂ B₁ B₂

theorem kronMat_conjTranspose {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    (kronMat A B)ᴴ = kronMat Aᴴ Bᴴ :=
  QuantumChannel.kronRect_conjTranspose A B

theorem kronMat_one {d₁ d₂ : ℕ} : kronMat (1 : Mat d₁) (1 : Mat d₂) = 1 :=
  QuantumChannel.kronRect_one

theorem kronMat_add_left {d₁ d₂ : ℕ} (A₁ A₂ : Mat d₁) (B : Mat d₂) :
    kronMat (A₁ + A₂) B = kronMat A₁ B + kronMat A₂ B := by
  ext i j
  simp [kronMat, kronRect, Matrix.kroneckerMap_apply, add_mul]

theorem kronMat_add_right {d₁ d₂ : ℕ} (A : Mat d₁) (B₁ B₂ : Mat d₂) :
    kronMat A (B₁ + B₂) = kronMat A B₁ + kronMat A B₂ := by
  ext i j
  simp [kronMat, kronRect, Matrix.kroneckerMap_apply, mul_add]

theorem kronMat_sub_left {d₁ d₂ : ℕ} (A₁ A₂ : Mat d₁) (B : Mat d₂) :
    kronMat (A₁ - A₂) B = kronMat A₁ B - kronMat A₂ B := by
  ext i j
  simp [kronMat, kronRect, Matrix.kroneckerMap_apply, sub_mul]

theorem kronMat_sub_right {d₁ d₂ : ℕ} (A : Mat d₁) (B₁ B₂ : Mat d₂) :
    kronMat A (B₁ - B₂) = kronMat A B₁ - kronMat A B₂ := by
  ext i j
  simp [kronMat, kronRect, Matrix.kroneckerMap_apply, mul_sub]

theorem kronMat_smul_left {d₁ d₂ : ℕ} (c : ℂ) (A : Mat d₁) (B : Mat d₂) :
    kronMat (c • A) B = c • kronMat A B := by
  ext i j
  simp [kronMat, kronRect, Matrix.kroneckerMap_apply, mul_assoc]

theorem kronMat_smul_right {d₁ d₂ : ℕ} (c : ℂ) (A : Mat d₁) (B : Mat d₂) :
    kronMat A (c • B) = c • kronMat A B := by
  ext i j
  simp [kronMat, kronRect, Matrix.kroneckerMap_apply]; ring

theorem kronMat_isHermitian {d₁ d₂ : ℕ} {A : Mat d₁} {B : Mat d₂}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (kronMat A B).IsHermitian := by
  rw [Matrix.IsHermitian, kronMat_conjTranspose, hA.eq, hB.eq]

theorem kronMat_posSemidef_left {d₁ d₂ : ℕ} {A : Mat d₁} (hA : A.PosSemidef) :
    (kronMat A (1 : Mat d₂)).PosSemidef := by
  rw [posSemidef_iff_innerC] at hA ⊢
  refine ⟨kronMat_isHermitian hA.1 Matrix.isHermitian_one, fun x => ?_⟩
  have hsum : innerC x ((kronMat A (1 : Mat d₂)).mulVec x) =
      ∑ j : Fin d₂, innerC (fun i : Fin d₁ => x (finProdFinEquiv (i, j)))
        (A.mulVec (fun i : Fin d₁ => x (finProdFinEquiv (i, j)))) := by
    unfold innerC
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [kronMat, kronRect, Matrix.kroneckerMap_apply]
    · intro j' _ hj'
      simp [kronMat, kronRect, Matrix.kroneckerMap_apply, Ne.symm hj']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, Complex.re_sum]
  exact Finset.sum_nonneg fun j _ => hA.2 _

theorem kronMat_posSemidef_right {d₁ d₂ : ℕ} {B : Mat d₂} (hB : B.PosSemidef) :
    (kronMat (1 : Mat d₁) B).PosSemidef := by
  rw [posSemidef_iff_innerC] at hB ⊢
  refine ⟨kronMat_isHermitian Matrix.isHermitian_one hB.1, fun x => ?_⟩
  have hsum : innerC x ((kronMat (1 : Mat d₁) B).mulVec x) =
      ∑ i : Fin d₁, innerC (fun j : Fin d₂ => x (finProdFinEquiv (i, j)))
        (B.mulVec (fun j : Fin d₂ => x (finProdFinEquiv (i, j)))) := by
    unfold innerC
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j' _ => ?_
      simp [kronMat, kronRect, Matrix.kroneckerMap_apply]
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro j' _
      simp [kronMat, kronRect, Matrix.kroneckerMap_apply, Ne.symm hi']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => hB.2 _

theorem trace_mul_nonneg_of_posSemidef {d : ℕ} {ρ M : Mat d}
    (hρ : ρ.PosSemidef) (hM : M.PosSemidef) : 0 ≤ (ρ * M).trace.re := by
  have hρH : ρ.IsHermitian := hρ.1
  let U : Mat d := (hρH.eigenvectorUnitary : Mat d)
  have hU : Uᴴ * U = 1 := eigenvectorUnitary_unitary hρH
  have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hdiag : Uᴴ * ρ * U = Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) :=
    eigenvectorUnitary_diag hρH
  have htr : (ρ * M).trace = (Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * (Uᴴ * M * U)).trace := by
    have heq : Uᴴ * (ρ * M) * U = Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * (Uᴴ * M * U) := by
      rw [← hdiag]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
    calc
      (ρ * M).trace = ((U * Uᴴ) * (ρ * M)).trace := by rw [hU', Matrix.one_mul]
      _ = (Uᴴ * (ρ * M) * U).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm U, Matrix.mul_assoc]
      _ = _ := by rw [heq]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hlam : 0 ≤ hρH.eigenvalues i := by
    have hcol := (posSemidef_iff_innerC _).mp hρ |>.2 (U.mulVec (Pi.single i 1))
    have heq : innerC (U.mulVec (Pi.single i 1)) (ρ.mulVec (U.mulVec (Pi.single i 1))) =
        (hρH.eigenvalues i : ℂ) := by
      rw [innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag]
      unfold innerC; simp [Matrix.mulVec_diagonal, Pi.single_apply]
    rw [heq, Complex.ofReal_re] at hcol
    exact hcol
  have hMii : 0 ≤ ((Uᴴ * M * U) i i).re := by
    have hcol := (posSemidef_iff_innerC _).mp hM |>.2 (U.mulVec (Pi.single i 1))
    have heq : innerC (U.mulVec (Pi.single i 1)) (M.mulVec (U.mulVec (Pi.single i 1))) =
        (Uᴴ * M * U) i i := by
      rw [innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      unfold innerC; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heq] at hcol
    exact hcol
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hlam hMii

theorem trace_mul_le_of_sub_posSemidef {d : ℕ} {ρ M : Mat d} {c : ℝ}
    (hρ : IsDensityMatrix ρ) (hsub : ((c : ℂ) • (1 : Mat d) - M).PosSemidef) :
    (ρ * M).trace.re ≤ c := by
  have hnn := trace_mul_nonneg_of_posSemidef hρ.1 hsub
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    hρ.2, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at hnn
  linarith

theorem trace_mul_le_of_sq_le {d : ℕ} {ρ M : Mat d} {c : ℝ}
    (hc : 0 ≤ c) (hρ : IsDensityMatrix ρ) (hMH : M.IsHermitian)
    (hsq : (((c ^ 2 : ℝ) : ℂ) • (1 : Mat d) - M * M).PosSemidef) :
    (ρ * M).trace.re ≤ c := by
  apply trace_mul_le_of_sub_posSemidef hρ
  rw [posSemidef_iff_innerC]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hMH.eq]
  · have hnorm := (posSemidef_iff_innerC _).mp hsq |>.2 x
    have hre_sq : (innerC x ((((c ^ 2 : ℝ) : ℂ) • (1 : Mat d) - M * M).mulVec x)).re =
        c ^ 2 * normSq x - normSq (M.mulVec x) := by
      have hsub : innerC x ((((c ^ 2 : ℝ) : ℂ) • (1 : Mat d) - M * M).mulVec x) =
          ((c ^ 2 : ℝ) : ℂ) * innerC x x - innerC (M.mulVec x) (M.mulVec x) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        have h1 : innerC x (((c ^ 2 : ℝ) : ℂ) • x - (M * M).mulVec x) =
            ((c ^ 2 : ℝ) : ℂ) * innerC x x - innerC x ((M * M).mulVec x) := by
          unfold innerC
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
            Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, ← Matrix.mulVec_mulVec, innerC_mulVec_conjTranspose, hMH.eq]
      rw [hsub, innerC_self_eq_normSq, innerC_self_eq_normSq]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hre_sq] at hnorm
    have hcs := innerC_cauchy_schwarz x (M.mulVec x)
    have him : (innerC x (M.mulVec x)).im = 0 := by
      have hconj : star (innerC x (M.mulVec x)) = innerC x (M.mulVec x) := by
        rw [innerC_conj_symm, innerC_mulVec_left, hMH.eq]
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hre2 : ((innerC x (M.mulVec x)).re) ^ 2 = Complex.normSq (innerC x (M.mulVec x)) := by
      simp [Complex.normSq_apply, him, sq]
    have hbound : ((innerC x (M.mulVec x)).re) ^ 2 ≤ (c * normSq x) ^ 2 := by
      have hxnn := normSq_nonneg x
      nlinarith
    have hle : (innerC x (M.mulVec x)).re ≤ c * normSq x := by
      have hnn : 0 ≤ c * normSq x := mul_nonneg hc (normSq_nonneg x)
      nlinarith
    have hgoal_re : (innerC x (((c : ℂ) • (1 : Mat d) - M).mulVec x)).re =
        c * normSq x - (innerC x (M.mulVec x)).re := by
      have hsub : innerC x (((c : ℂ) • (1 : Mat d) - M).mulVec x) =
          (c : ℂ) * innerC x x - innerC x (M.mulVec x) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        unfold innerC
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, innerC_self_eq_normSq]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hgoal_re]
    linarith

/-! ### Part 2: Tsirelson's Bound via 6-Term Sum of Squares -/

theorem chshOp_tsirelson_psd {dA dB : ℕ}
    (A0 A1 : Mat dA) (B0 B1 : Mat dB)
    (hA0 : IsHermContraction A0) (hA1 : IsHermContraction A1)
    (hB0 : IsHermContraction B0) (hB1 : IsHermContraction B1) :
    (((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Mat (dA * dB)) - chshOp A0 A1 B0 B1).PosSemidef := by
  set X : Mat (dA * dB) := kronMat (A0 + A1) 1 - ((Real.sqrt 2 : ℝ) : ℂ) • kronMat 1 B0
  set Y : Mat (dA * dB) := kronMat (A0 - A1) 1 - ((Real.sqrt 2 : ℝ) : ℂ) • kronMat 1 B1
  have hXH : X.IsHermitian := by
    dsimp only [X]
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, kronMat_conjTranspose,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA0.1.eq, hA1.1.eq, hB0.1.eq]
  have hYH : Y.IsHermitian := by
    dsimp only [Y]
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, kronMat_conjTranspose,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA0.1.eq, hA1.1.eq, hB1.1.eq]
  have hX2 : (X * X).PosSemidef := by
    simpa [hXH.eq] using posSemidef_mul_conjTranspose_self X
  have hY2 : (Y * Y).PosSemidef := by
    simpa [hYH.eq] using posSemidef_mul_conjTranspose_self Y
  have hC1 : ((2 : ℂ) • kronMat (1 - A0 * A0) (1 : Mat dB)).PosSemidef :=
    posSemidef_smul_real (by norm_num) (kronMat_posSemidef_left hA0.2)
  have hC2 : ((2 : ℂ) • kronMat (1 - A1 * A1) (1 : Mat dB)).PosSemidef :=
    posSemidef_smul_real (by norm_num) (kronMat_posSemidef_left hA1.2)
  have hC3 : ((2 : ℂ) • kronMat (1 : Mat dA) (1 - B0 * B0)).PosSemidef :=
    posSemidef_smul_real (by norm_num) (kronMat_posSemidef_right hB0.2)
  have hC4 : ((2 : ℂ) • kronMat (1 : Mat dA) (1 - B1 * B1)).PosSemidef :=
    posSemidef_smul_real (by norm_num) (kronMat_posSemidef_right hB1.2)
  have hsum_psd : (X * X + Y * Y +
      (2 : ℂ) • kronMat (1 - A0 * A0) (1 : Mat dB) +
      (2 : ℂ) • kronMat (1 - A1 * A1) (1 : Mat dB) +
      (2 : ℂ) • kronMat (1 : Mat dA) (1 - B0 * B0) +
      (2 : ℂ) • kronMat (1 : Mat dA) (1 - B1 * B1)).PosSemidef :=
    ((((hX2.add hY2).add hC1).add hC2).add hC3).add hC4
  have hsqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  have hident : X * X + Y * Y +
      (2 : ℂ) • kronMat (1 - A0 * A0) (1 : Mat dB) +
      (2 : ℂ) • kronMat (1 - A1 * A1) (1 : Mat dB) +
      (2 : ℂ) • kronMat (1 : Mat dA) (1 - B0 * B0) +
      (2 : ℂ) • kronMat (1 : Mat dA) (1 - B1 * B1) =
      (((2 * Real.sqrt 2 : ℝ) : ℂ)) •
        ((((2 * Real.sqrt 2 : ℝ) : ℂ)) • (1 : Mat (dA * dB)) - chshOp A0 A1 B0 B1) := by
    dsimp only [X, Y, chshOp]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      kronMat_mul, Matrix.mul_one, Matrix.one_mul, smul_smul, hsqrt2_sq,
      Matrix.add_mul, Matrix.mul_add, kronMat_add_left, kronMat_sub_left,
      kronMat_sub_right, kronMat_one, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination (4 * (1 : Mat (dA * dB)) i j) * hsqrt2_sq.symm
  rw [hident] at hsum_psd
  have hc_pos : 0 < (1 / (2 * Real.sqrt 2) : ℝ) := by positivity
  have hscaled := posSemidef_smul_real (le_of_lt hc_pos) hsum_psd
  rw [smul_smul] at hscaled
  have hone : ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) * ((2 * Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    norm_cast
    have hne : 2 * Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
  rwa [hone, one_smul] at hscaled

theorem chshScore_le_tsirelson {dA dB : ℕ} (ω : Mat (dA * dB)) (hω : IsDensityMatrix ω) :
    chshScore ω ≤ 2 * Real.sqrt 2 := by
  unfold chshScore
  apply Real.sSup_le
  · rintro _ ⟨A0, A1, B0, B1, hA0, hA1, hB0, hB1, rfl⟩
    exact trace_mul_le_of_sub_posSemidef hω (chshOp_tsirelson_psd A0 A1 B0 B1 hA0 hA1 hB0 hB1)
  · positivity

/-! ### Part 3: Bell-State Attainment `2√2` -/

theorem bellPhiPlus_density : IsDensityMatrix (ketBra bellPhiPlus bellPhiPlus) := by
  refine ⟨ketBra_self_posSemidef bellPhiPlus, ?_⟩
  rw [show (ketBra bellPhiPlus bellPhiPlus).trace = ((1 : Mat (2 * 2)) * ketBra bellPhiPlus bellPhiPlus).trace
    by rw [Matrix.one_mul]]
  rw [trace_mul_ketBra, Matrix.one_mulVec, innerC_self_eq_normSq]
  have hsq : normSq bellPhiPlus = 1 := by
    unfold normSq bellPhiPlus
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq,
      Complex.normSq_ofReal, Complex.normSq_zero, add_zero, zero_add]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hne]
    linarith
  rw [hsq, Complex.ofReal_one]

theorem isHermContraction_of_reflection {d : ℕ} {A : Mat d} (hA : IsHermReflection A) :
    IsHermContraction A := by
  refine ⟨hA.1, ?_⟩
  rw [hA.2, sub_self]
  exact Matrix.PosSemidef.zero

theorem bellPhiPlus_chsh_eq : chshScore (ketBra bellPhiPlus bellPhiPlus) = 2 * Real.sqrt 2 := by
  apply le_antisymm (chshScore_le_tsirelson _ bellPhiPlus_density)
  let B0 : Mat 2 := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ + pauliX)
  let B1 : Mat 2 := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ - pauliX)
  have hA0 : IsHermContraction pauliZ := isHermContraction_of_reflection
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hA1 : IsHermContraction pauliX := isHermContraction_of_reflection
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hinv2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = (1 / 2 : ℝ) := by
      rw [one_div_mul_one_div, h2]
    rw [← Complex.ofReal_mul, hR]
    push_cast; rfl
  have hB0 : IsHermContraction B0 := isHermContraction_of_reflection ⟨by
    dsimp only [B0]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Complex.star_def, Complex.conj_ofReal, hA0.1.eq, hA1.1.eq], by
    dsimp only [B0]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX] <;> ring⟩
  have hB1 : IsHermContraction B1 := isHermContraction_of_reflection ⟨by
    dsimp only [B1]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Complex.star_def, Complex.conj_ofReal, hA0.1.eq, hA1.1.eq], by
    dsimp only [B1]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX] <;> ring⟩
  have hval : (ketBra bellPhiPlus bellPhiPlus * chshOp pauliZ pauliX B0 B1).trace.re =
      2 * Real.sqrt 2 := by
    rw [trace_ketBra_mul]
    have hcomp : innerC bellPhiPlus ((chshOp pauliZ pauliX B0 B1).mulVec bellPhiPlus) =
        ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
      unfold innerC chshOp
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Matrix.mulVec, dotProduct, bellPhiPlus, Equiv.symm_apply_apply]
      have hinner : ∀ a b : Fin 2,
          (∑ x : Fin (2 * 2),
            (kronMat (pauliZ + pauliX) B0 + kronMat (pauliZ - pauliX) B1)
              (finProdFinEquiv (a, b)) x *
            if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm x).2
            then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) =
          ∑ c : Fin 2,
            (kronMat (pauliZ + pauliX) B0 + kronMat (pauliZ - pauliX) B1)
              (finProdFinEquiv (a, b)) (finProdFinEquiv (c, c)) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        intro a b
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro d _ hdc
          simp [Ne.symm hdc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner]
      simp only [Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq, add_zero,
        zero_add, Matrix.add_apply, kronMat, kronRect, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, B0, B1, pauliZ, pauliX,
        Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        Complex.star_def, Complex.conj_ofReal]
      have h2C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        norm_cast; exact Real.sq_sqrt (by norm_num)
      have hneC : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
      push_cast
      simp only [map_zero]
      field_simp [hneC]
      linear_combination (2 * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 + 4) * h2C.symm
    rw [hcomp, Complex.ofReal_re]
  unfold chshScore
  apply le_csSup
  · refine ⟨2 * Real.sqrt 2, ?_⟩
    rintro _ ⟨A0, A1, B0', B1', hA0', hA1', hB0', hB1', rfl⟩
    exact trace_mul_le_of_sub_posSemidef bellPhiPlus_density
      (chshOp_tsirelson_psd A0 A1 B0' B1' hA0' hA1' hB0' hB1')
  · exact ⟨pauliZ, pauliX, B0, B1, hA0, hA1, hB0, hB1, hval.symm⟩

/-! ### Part 1: Arbitrary-Dimension `SatisfiesQuadCriterion 𝒯 → chshScore ((id ⊗ 𝒯)(ρ)) ≤ 2` -/

theorem id_tensor_adjoint_kron {dA dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (A : Mat dA) (B : Mat dOut) :
    ((QuantumChannel.id dA).tensor 𝒯).adjoint (kronMat A B) = kronMat A (𝒯.adjoint B) := by
  unfold QuantumChannel.tensor QuantumChannel.adjoint QuantumChannel.id
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Fin.sum_univ_one]
  simp only [QuantumChannel.kronRect_conjTranspose, Matrix.conjTranspose_one]
  have hterm : ∀ k : Fin 𝒯.numKraus,
      kronRect (1 : Mat dA) (𝒯.kraus k)ᴴ * kronMat A B * kronRect (1 : Mat dA) (𝒯.kraus k) =
      kronMat A ((𝒯.kraus k)ᴴ * B * 𝒯.kraus k) := fun k => by
    unfold kronMat
    rw [QuantumChannel.kronRect_mul, QuantumChannel.kronRect_mul, Matrix.one_mul, Matrix.mul_one]
  simp_rw [hterm]
  ext i j
  simp only [Matrix.sum_apply, kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Finset.mul_sum]

/-- Given a Hermitian contraction `A` and any Hermitian matrix `K`, there exists a Hermitian
reflection `R` with `Re Tr(A K) ≤ Re Tr(R K)`. -/
theorem exists_reflection_ge_trace {d : ℕ} (A K : Mat d)
    (hA : IsHermContraction A) (_hK : K.IsHermitian) :
    ∃ R : Mat d, IsHermReflection R ∧ (A * K).trace.re ≤ (R * K).trace.re := by
  have hAH : A.IsHermitian := hA.1
  let U : Mat d := (hAH.eigenvectorUnitary : Mat d)
  have hU : Uᴴ * U = 1 := eigenvectorUnitary_unitary hAH
  have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hdiag : Uᴴ * A * U = Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) :=
    eigenvectorUnitary_diag hAH
  let K' : Mat d := Uᴴ * K * U
  let s : Fin d → ℝ := fun i => if 0 ≤ (K' i i).re then 1 else -1
  let R : Mat d := U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ
  have hR_ref : IsHermReflection R := by
    refine ⟨?_, ?_⟩
    · dsimp only [R]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      congr 2
      ext i j
      simp [Matrix.diagonal_apply, Pi.star_apply, Complex.conj_ofReal]
    · dsimp only [R]
      calc
        U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i => (s i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (s i : ℂ))) * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((s i * s i : ℝ) : ℂ))) * Uᴴ := by
            rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; simp [Matrix.diagonal_apply]
        _ = U * 1 * Uᴴ := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, s]
              split_ifs <;> norm_num
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
        _ = 1 := by rw [Matrix.mul_one, hU']
  have hA_eq : A = U * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * Uᴴ := by
    calc
      A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hU', Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * A * U) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * Uᴴ := by rw [hdiag]
  have htr_diag : ∀ f : Fin d → ℝ,
      ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) * K).trace.re =
      ∑ i : Fin d, f i * (K' i i).re := by
    intro f
    have htr : ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) * K).trace =
        (Matrix.diagonal (fun i => (f i : ℂ)) * K').trace := by
      dsimp only [K']
      calc
        ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) * K).trace
          = (U * (Matrix.diagonal (fun i => (f i : ℂ)) * (Uᴴ * K))).trace := by
            simp [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (f i : ℂ)) * (Uᴴ * K) * U).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i => (f i : ℂ)) * (Uᴴ * K * U)).trace := by
            simp [Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨R, hR_ref, ?_⟩
  conv_lhs => rw [hA_eq]
  rw [htr_diag hAH.eigenvalues, htr_diag s]
  refine Finset.sum_le_sum fun i _ => ?_
  have hlam_sq : (hAH.eigenvalues i) ^ 2 ≤ 1 := by
    have hcol := (posSemidef_iff_innerC _).mp hA.2 |>.2 (U.mulVec (Pi.single i 1))
    have hA2_diag : Uᴴ * (1 - A * A) * U =
        Matrix.diagonal (fun j => ((1 - (hAH.eigenvalues j) ^ 2 : ℝ) : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
      have hAA : Uᴴ * (A * A) * U =
          Matrix.diagonal (fun j => (((hAH.eigenvalues j) ^ 2 : ℝ) : ℂ)) := by
        calc
          Uᴴ * (A * A) * U = (Uᴴ * A * U) * (Uᴴ * A * U) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
          _ = Matrix.diagonal (fun j => (hAH.eigenvalues j : ℂ)) *
              Matrix.diagonal (fun j => (hAH.eigenvalues j : ℂ)) := by rw [hdiag]
          _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            ext a b; by_cases hab : a = b <;> simp [hab, sq]
      rw [hAA]
      ext a b; by_cases hab : a = b <;> simp [hab]
    have heq : innerC (U.mulVec (Pi.single i 1)) ((1 - A * A).mulVec (U.mulVec (Pi.single i 1))) =
        ((1 - (hAH.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
      rw [innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA2_diag]
      unfold innerC; simp [Matrix.mulVec_diagonal, Pi.single_apply]
    rw [heq, Complex.ofReal_re] at hcol
    linarith
  have hlam_abs : -1 ≤ hAH.eigenvalues i ∧ hAH.eigenvalues i ≤ 1 := by
    constructor <;> nlinarith
  dsimp only [s]
  split_ifs with hKpos
  · nlinarith
  · nlinarith

theorem adjoint_contraction_sq {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    {B : Mat dOut} (hB : IsHermContraction B) :
    (1 - 𝒯.adjoint B * 𝒯.adjoint B).PosSemidef := by
  have hks := kadison_schwarz_left 𝒯 B
  rw [hB.1.eq, 𝒯.adjoint_conjTranspose, hB.1.eq] at hks
  have hpos : (1 - 𝒯.adjoint (B * B)).PosSemidef := by
    have := 𝒯.adjoint_posSemidef hB.2
    rwa [𝒯.adjoint_sub, 𝒯.adjoint_one] at this
  exact posSemidef_sub_trans hks hpos

/-- Generic eigenspace bound `0 < μ < 1`: Jordan-block splitting via `W0 = (i/(αβ)) Hp Hm`. -/
theorem pulled_chsh_eig_bound_generic {dA dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (h𝒯 : SatisfiesQuadCriterion 𝒯)
    (Hp Hm : Mat dA) (B0 B1 : Mat dOut)
    (hHpH : Hp.IsHermitian) (hHmH : Hm.IsHermitian)
    (hHp2_Hm2 : Hp * Hp + Hm * Hm = 1) (hHpHm : Hm * Hp = -(Hp * Hm))
    (hComm_Hm : Hm * (Hp * Hp) = (Hp * Hp) * Hm)
    (hB0 : IsHermContraction B0) (hB1 : IsHermContraction B1)
    (μ : ℝ) (ψ : Fin (dA * dIn) → ℂ)
    (hμ_pos : 0 < μ) (h1m_pos : 0 < 1 - μ)
    (hψ_eig : (kronMat (Hp * Hp) (1 : Mat dIn)).mulVec ψ = (μ : ℂ) • ψ) :
    normSq ((kronMat Hp (𝒯.adjoint B0) + kronMat Hm (𝒯.adjoint B1)).mulVec ψ) ≤ normSq ψ := by
  set B0' : Mat dIn := 𝒯.adjoint B0
  set B1' : Mat dIn := 𝒯.adjoint B1
  set M : Mat (dA * dIn) := kronMat Hp B0' + kronMat Hm B1'
  have hHm2_eig : (kronMat (Hm * Hm) (1 : Mat dIn)).mulVec ψ = ((1 - μ : ℝ) : ℂ) • ψ := by
    have hHm2_eq : Hm * Hm = 1 - Hp * Hp := eq_sub_of_add_eq' hHp2_Hm2
    rw [hHm2_eq, kronMat_sub_left, kronMat_one, Matrix.sub_mulVec, Matrix.one_mulVec, hψ_eig]
    funext idx; simp; ring
  set α : ℝ := Real.sqrt μ
  set β : ℝ := Real.sqrt (1 - μ)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hμ_pos
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr h1m_pos
  have hα2 : α * α = μ := Real.mul_self_sqrt (le_of_lt hμ_pos)
  have hβ2 : β * β = 1 - μ := Real.mul_self_sqrt (le_of_lt h1m_pos)
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα_pos)
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hβ_pos)
  let W0 : Mat dA := (Complex.I / ((α : ℂ) * (β : ℂ))) • (Hp * Hm)
  have hW0H : W0.IsHermitian := by
    dsimp only [W0]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hHpH.eq, hHmH.eq, hHpHm, smul_neg, star_div₀, star_mul',
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
      neg_div, neg_smul, neg_neg]
  have hW0_sq_ψ : (kronMat (W0 * W0) (1 : Mat dIn)).mulVec ψ = ψ := by
    have hW02 : W0 * W0 = (((1 / (μ * (1 - μ)) : ℝ) : ℂ)) • ((Hp * Hp) * (Hm * Hm)) := by
      dsimp only [W0]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hmat : Hp * Hm * (Hp * Hm) = -((Hp * Hp) * (Hm * Hm)) := by
        calc
          Hp * Hm * (Hp * Hm) = Hp * (Hm * Hp) * Hm := by simp [Matrix.mul_assoc]
          _ = Hp * (-(Hp * Hm)) * Hm := by rw [hHpHm]
          _ = -((Hp * Hp) * (Hm * Hm)) := by simp [Matrix.mul_assoc]
      rw [hmat, smul_neg, ← neg_smul]
      congr 1
      have hα2C : (α : ℂ) ^ 2 = (μ : ℂ) := by rw [sq]; exact_mod_cast hα2
      have hβ2C : (β : ℂ) ^ 2 = 1 - (μ : ℂ) := by
        rw [sq]; have : (β : ℂ) * (β : ℂ) = ((1 - μ : ℝ) : ℂ) := by exact_mod_cast hβ2
        simpa using this
      have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hμ_pos)
      have h1mC : (1 - (μ : ℂ)) ≠ 0 := by
        have : ((1 - μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1m_pos)
        simpa using this
      push_cast
      field_simp [hαC, hβC, hμC, h1mC]
      rw [Complex.I_sq, hα2C, hβ2C]; ring
    rw [hW02, kronMat_smul_left, Matrix.smul_mulVec,
      show kronMat ((Hp * Hp) * (Hm * Hm)) (1 : Mat dIn) =
        kronMat (Hp * Hp) 1 * kronMat (Hm * Hm) 1 by rw [kronMat_mul, Matrix.mul_one],
      ← Matrix.mulVec_mulVec, hHm2_eig, Matrix.mulVec_smul, hψ_eig, smul_smul, smul_smul]
    have h1 : ((1 / (μ * (1 - μ)) : ℝ) : ℂ) * ((1 - μ : ℝ) : ℂ) * (μ : ℂ) = 1 := by
      norm_cast
      field_simp [ne_of_gt hμ_pos, ne_of_gt h1m_pos]
    rw [h1, one_smul]
  let ψp : Fin (dA * dIn) → ℂ :=
    ((1 / 2 : ℂ)) • (ψ + (kronMat W0 (1 : Mat dIn)).mulVec ψ)
  let ψm : Fin (dA * dIn) → ℂ :=
    ((1 / 2 : ℂ)) • (ψ - (kronMat W0 (1 : Mat dIn)).mulVec ψ)
  have hψ_sum : ψ = ψp + ψm := by
    funext idx; simp only [ψp, ψm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hW0_p : (kronMat W0 (1 : Mat dIn)).mulVec ψp = ψp := by
    dsimp only [ψp]
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, kronMat_mul,
      Matrix.mul_one, hW0_sq_ψ, add_comm]
  have hW0_m : (kronMat W0 (1 : Mat dIn)).mulVec ψm = -ψm := by
    dsimp only [ψm]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, kronMat_mul,
      Matrix.mul_one, hW0_sq_ψ]
    funext idx; simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hcommW : (Hp * Hp) * W0 = W0 * (Hp * Hp) := by
    dsimp only [W0]
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      Hp * Hp * (Hp * Hm) = Hp * ((Hp * Hp) * Hm) := by simp [Matrix.mul_assoc]
      _ = Hp * (Hm * (Hp * Hp)) := by rw [hComm_Hm]
      _ = Hp * Hm * (Hp * Hp) := by simp [Matrix.mul_assoc]
  have hHp2_p : (kronMat (Hp * Hp) (1 : Mat dIn)).mulVec ψp = (μ : ℂ) • ψp := by
    dsimp only [ψp]
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, hψ_eig, Matrix.mulVec_mulVec, kronMat_mul,
      Matrix.mul_one, hcommW, ← Matrix.mul_one (1 : Mat dIn), ← kronMat_mul,
      ← Matrix.mulVec_mulVec, hψ_eig, Matrix.mulVec_smul, ← smul_add, smul_comm, Matrix.mul_one]
  have hHp2_m : (kronMat (Hp * Hp) (1 : Mat dIn)).mulVec ψm = (μ : ℂ) • ψm := by
    dsimp only [ψm]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hψ_eig, Matrix.mulVec_mulVec, kronMat_mul,
      Matrix.mul_one, hcommW, ← Matrix.mul_one (1 : Mat dIn), ← kronMat_mul,
      ← Matrix.mulVec_mulVec, hψ_eig, Matrix.mulVec_smul, ← smul_sub, smul_comm, Matrix.mul_one]
  have horth_pm : innerC ψp ψm = 0 := by
    have h1 : innerC ψp ψm = innerC ((kronMat W0 1).mulVec ψp) ψm := by rw [hW0_p]
    rw [innerC_mulVec_left, kronMat_conjTranspose, hW0H.eq, Matrix.conjTranspose_one,
      hW0_m] at h1
    have hneg : innerC ψp (-ψm) = -innerC ψp ψm := by
      unfold innerC; simp [Finset.sum_neg_distrib]
    rw [hneg] at h1
    linear_combination h1 / 2
  have hnorm_ψ : normSq ψ = normSq ψp + normSq ψm := by
    have h1 : (normSq ψ : ℂ) = (normSq ψp : ℂ) + (normSq ψm : ℂ) := by
      rw [← innerC_self_eq_normSq, ← innerC_self_eq_normSq, ← innerC_self_eq_normSq, hψ_sum]
      have hexp : innerC (ψp + ψm) (ψp + ψm) =
          innerC ψp ψp + innerC ψp ψm + innerC ψm ψp + innerC ψm ψm := by
        unfold innerC
        simp only [Pi.add_apply, star_add]
        have hf : ∀ i, (star (ψp i) + star (ψm i)) * (ψp i + ψm i) =
            star (ψp i) * ψp i + star (ψp i) * ψm i + star (ψm i) * ψp i +
            star (ψm i) * ψm i := fun i => by ring
        simp_rw [hf, Finset.sum_add_distrib]
      rw [hexp, horth_pm, ← innerC_conj_symm ψp ψm, horth_pm, star_zero]
      ring
    exact_mod_cast h1
  have hHpW0 : ∀ φ : Fin (dA * dIn) → ℂ,
      (kronMat (Hp * Hp) (1 : Mat dIn)).mulVec φ = (μ : ℂ) • φ →
      (kronMat Hm (1 : Mat dIn)).mulVec φ =
        (-Complex.I * ((β : ℂ) / (α : ℂ))) •
          (kronMat Hp (1 : Mat dIn)).mulVec ((kronMat W0 (1 : Mat dIn)).mulVec φ) := by
    intro φ hφ
    rw [Matrix.mulVec_mulVec, kronMat_mul, Matrix.mul_one]
    have hmat : Hp * W0 = (Complex.I / ((α : ℂ) * (β : ℂ))) • (Hm * (Hp * Hp)) := by
      dsimp only [W0]
      rw [Matrix.mul_smul]
      congr 1
      rw [← Matrix.mul_assoc, hComm_Hm]
    rw [hmat, kronMat_smul_left, Matrix.smul_mulVec,
      show kronMat (Hm * (Hp * Hp)) 1 = kronMat Hm 1 * kronMat (Hp * Hp) 1 by
        rw [kronMat_mul, Matrix.mul_one],
      ← Matrix.mulVec_mulVec, hφ, Matrix.mulVec_smul, smul_smul, smul_smul]
    have hc : (-Complex.I * ((β : ℂ) / (α : ℂ))) *
        (Complex.I / ((α : ℂ) * (β : ℂ))) * (μ : ℂ) = 1 := by
      have hα2C : (α : ℂ) ^ 2 = (μ : ℂ) := by rw [sq]; exact_mod_cast hα2
      field_simp [hαC, hβC]
      rw [Complex.I_sq, hα2C]; ring
    rw [hc, one_smul]
  let Z : Mat dOut := (α : ℂ) • B0 + (Complex.I * (β : ℂ)) • B1
  have hZH : Zᴴ = (α : ℂ) • B0 - (Complex.I * (β : ℂ)) • B1 := by
    dsimp only [Z]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hB0.1.eq, hB1.1.eq, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]
    ext i j; simp; ring
  have hMp : M.mulVec ψp =
      ((1 / (α : ℂ)) • kronMat Hp (𝒯.adjoint Zᴴ)).mulVec ψp := by
    dsimp only [M]
    rw [Matrix.add_mulVec]
    have hHm_p := hHpW0 ψp hHp2_p
    rw [hW0_p] at hHm_p
    have hterm2 : (kronMat Hm B1').mulVec ψp =
        (-Complex.I * ((β : ℂ) / (α : ℂ))) • (kronMat Hp B1').mulVec ψp := by
      rw [show kronMat Hm B1' = kronMat 1 B1' * kronMat Hm 1 by
        rw [kronMat_mul, Matrix.one_mul, Matrix.mul_one],
        ← Matrix.mulVec_mulVec, hHm_p, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        kronMat_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hterm2, hZH, 𝒯.adjoint_sub, 𝒯.adjoint_smul, 𝒯.adjoint_smul,
      kronMat_sub_right, kronMat_smul_right, kronMat_smul_right,
      smul_sub, smul_smul, smul_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec]
    have h1 : (1 / (α : ℂ)) * (α : ℂ) = 1 := one_div_mul_cancel hαC
    have h2 : (1 / (α : ℂ)) * (Complex.I * (β : ℂ)) = Complex.I * ((β : ℂ) / (α : ℂ)) := by
      ring
    rw [h1, one_smul, h2]
    funext idx; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hMm : M.mulVec ψm =
      ((1 / (α : ℂ)) • kronMat Hp (𝒯.adjoint Z)).mulVec ψm := by
    dsimp only [M]
    rw [Matrix.add_mulVec]
    have hHm_m := hHpW0 ψm hHp2_m
    rw [hW0_m, Matrix.mulVec_neg, smul_neg] at hHm_m
    have hterm2 : (kronMat Hm B1').mulVec ψm =
        (Complex.I * ((β : ℂ) / (α : ℂ))) • (kronMat Hp B1').mulVec ψm := by
      rw [show kronMat Hm B1' = kronMat 1 B1' * kronMat Hm 1 by
        rw [kronMat_mul, Matrix.one_mul, Matrix.mul_one],
        ← Matrix.mulVec_mulVec, hHm_m, Matrix.mulVec_neg, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, kronMat_mul, Matrix.one_mul, Matrix.mul_one]
      funext idx; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hterm2]
    dsimp only [Z]
    rw [𝒯.adjoint_add, 𝒯.adjoint_smul, 𝒯.adjoint_smul,
      kronMat_add_right, kronMat_smul_right, kronMat_smul_right,
      smul_add, smul_smul, smul_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec]
    have h1 : (1 / (α : ℂ)) * (α : ℂ) = 1 := one_div_mul_cancel hαC
    have h2 : (1 / (α : ℂ)) * (Complex.I * (β : ℂ)) = Complex.I * ((β : ℂ) / (α : ℂ)) := by
      ring
    rw [h1, one_smul, h2]
  have hW0_anti_Hp : W0 * Hp = -(Hp * W0) := by
    dsimp only [W0]
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_neg]
    congr 1
    calc
      Hp * Hm * Hp = Hp * (Hm * Hp) := by simp [Matrix.mul_assoc]
      _ = Hp * (-(Hp * Hm)) := by rw [hHpHm]
      _ = -(Hp * (Hp * Hm)) := by simp
  have horth_Mpm : innerC (M.mulVec ψp) (M.mulVec ψm) = 0 := by
    have hW0_Mp : (kronMat W0 1).mulVec (M.mulVec ψp) = -(M.mulVec ψp) := by
      rw [hMp, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, kronMat_mul,
        Matrix.one_mul, hW0_anti_Hp]
      have hneg : kronMat (-(Hp * W0)) (𝒯.adjoint Zᴴ) = -kronMat (Hp * W0) (𝒯.adjoint Zᴴ) := by
        ext i j; simp [kronMat, kronRect, Matrix.kroneckerMap_apply]
      rw [hneg, Matrix.neg_mulVec,
        show kronMat (Hp * W0) (𝒯.adjoint Zᴴ) = kronMat Hp (𝒯.adjoint Zᴴ) * kronMat W0 1 by
          rw [kronMat_mul, Matrix.mul_one],
        ← Matrix.mulVec_mulVec, hW0_p, smul_neg]
    have hW0_Mm : (kronMat W0 1).mulVec (M.mulVec ψm) = M.mulVec ψm := by
      rw [hMm, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, kronMat_mul,
        Matrix.one_mul, hW0_anti_Hp]
      have hneg : kronMat (-(Hp * W0)) (𝒯.adjoint Z) = -kronMat (Hp * W0) (𝒯.adjoint Z) := by
        ext i j; simp [kronMat, kronRect, Matrix.kroneckerMap_apply]
      rw [hneg, Matrix.neg_mulVec,
        show kronMat (Hp * W0) (𝒯.adjoint Z) = kronMat Hp (𝒯.adjoint Z) * kronMat W0 1 by
          rw [kronMat_mul, Matrix.mul_one],
        ← Matrix.mulVec_mulVec, hW0_m, Matrix.mulVec_neg, neg_neg]
    have h1 : innerC (M.mulVec ψp) (M.mulVec ψm) =
        innerC (M.mulVec ψp) ((kronMat W0 1).mulVec (M.mulVec ψm)) := by rw [hW0_Mm]
    conv_rhs at h1 =>
      rw [innerC_mulVec_conjTranspose, kronMat_conjTranspose, hW0H.eq, Matrix.conjTranspose_one,
        hW0_Mp]
    have hneg : innerC (-(M.mulVec ψp)) (M.mulVec ψm) = -innerC (M.mulVec ψp) (M.mulVec ψm) := by
      unfold innerC; simp [Finset.sum_neg_distrib]
    rw [hneg] at h1
    linear_combination h1 / 2
  have hnorm_Mψ : normSq (M.mulVec ψ) = normSq (M.mulVec ψp) + normSq (M.mulVec ψm) := by
    have h1 : (normSq (M.mulVec ψ) : ℂ) =
        (normSq (M.mulVec ψp) : ℂ) + (normSq (M.mulVec ψm) : ℂ) := by
      rw [← innerC_self_eq_normSq, ← innerC_self_eq_normSq, ← innerC_self_eq_normSq,
        hψ_sum, Matrix.mulVec_add]
      have hexp : innerC (M.mulVec ψp + M.mulVec ψm) (M.mulVec ψp + M.mulVec ψm) =
          innerC (M.mulVec ψp) (M.mulVec ψp) + innerC (M.mulVec ψp) (M.mulVec ψm) +
          innerC (M.mulVec ψm) (M.mulVec ψp) + innerC (M.mulVec ψm) (M.mulVec ψm) := by
        unfold innerC; simp only [Pi.add_apply, star_add]
        have hf : ∀ i, (star (M.mulVec ψp i) + star (M.mulVec ψm i)) *
            (M.mulVec ψp i + M.mulVec ψm i) =
            star (M.mulVec ψp i) * M.mulVec ψp i + star (M.mulVec ψp i) * M.mulVec ψm i +
            star (M.mulVec ψm i) * M.mulVec ψp i + star (M.mulVec ψm i) * M.mulVec ψm i :=
          fun i => by ring
        simp_rw [hf, Finset.sum_add_distrib]
      rw [hexp, horth_Mpm, ← innerC_conj_symm (M.mulVec ψp) (M.mulVec ψm), horth_Mpm,
        star_zero]
      ring
    exact_mod_cast h1
  have hZZ_le : (1 - ((1 / 2 : ℝ) : ℂ) • (Z * Zᴴ + Zᴴ * Z)).PosSemidef := by
    have hZZ_eq : ((1 / 2 : ℝ) : ℂ) • (Z * Zᴴ + Zᴴ * Z) =
        ((μ : ℝ) : ℂ) • (B0 * B0) + ((1 - μ : ℝ) : ℂ) • (B1 * B1) := by
      rw [hZH]
      dsimp only [Z]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, smul_sub]
      have hα2C : (α : ℂ) * (α : ℂ) = (μ : ℂ) := by exact_mod_cast hα2
      have hβ2C : (β : ℂ) * (β : ℂ) = ((1 - μ : ℝ) : ℂ) := by exact_mod_cast hβ2
      have hiβ : (Complex.I * (β : ℂ)) * (Complex.I * (β : ℂ)) = -((1 - μ : ℝ) : ℂ) := by
        calc
          (Complex.I * (β : ℂ)) * (Complex.I * (β : ℂ))
            = (Complex.I * Complex.I) * ((β : ℂ) * (β : ℂ)) := by ring
          _ = -((1 - μ : ℝ) : ℂ) := by rw [Complex.I_mul_I, hβ2C]; ring
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      push_cast at hβ2C hiβ ⊢
      linear_combination
        ((B0 * B0) i j) * hα2C + (-(B1 * B1) i j) * hiβ
    rw [hZZ_eq]
    have hsplit : (1 : Mat dOut) - (((μ : ℝ) : ℂ) • (B0 * B0) + ((1 - μ : ℝ) : ℂ) • (B1 * B1)) =
        ((μ : ℝ) : ℂ) • (1 - B0 * B0) + ((1 - μ : ℝ) : ℂ) • (1 - B1 * B1) := by
      rw [smul_sub, smul_sub]
      have h1 : ((μ : ℝ) : ℂ) • (1 : Mat dOut) + ((1 - μ : ℝ) : ℂ) • (1 : Mat dOut) = 1 := by
        rw [← add_smul]; push_cast; simp
      calc
        (1 : Mat dOut) - (((μ : ℝ) : ℂ) • (B0 * B0) + ((1 - μ : ℝ) : ℂ) • (B1 * B1))
          = (((μ : ℝ) : ℂ) • 1 + ((1 - μ : ℝ) : ℂ) • 1) -
              (((μ : ℝ) : ℂ) • (B0 * B0) + ((1 - μ : ℝ) : ℂ) • (B1 * B1)) := by rw [h1]
        _ = _ := by abel
    rw [hsplit]
    exact (posSemidef_smul_real (le_of_lt hμ_pos) hB0.2).add
      (posSemidef_smul_real (le_of_lt h1m_pos) hB1.2)
  have hΦZZ_le : (1 - ((1 / 2 : ℝ) : ℂ) • 𝒯.adjoint (Z * Zᴴ + Zᴴ * Z)).PosSemidef := by
    have := 𝒯.adjoint_posSemidef hZZ_le
    rwa [𝒯.adjoint_sub, 𝒯.adjoint_one, 𝒯.adjoint_smul] at this
  have hΦZ_left : (1 - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).PosSemidef :=
    posSemidef_sub_trans (h𝒯 Z) hΦZZ_le
  have hΦZ_right : (1 - (𝒯.adjoint Z)ᴴ * 𝒯.adjoint Z).PosSemidef := by
    have hZ' := h𝒯 Zᴴ
    rw [Matrix.conjTranspose_conjTranspose, add_comm (Zᴴ * Z) (Z * Zᴴ),
      ← 𝒯.adjoint_conjTranspose, Matrix.conjTranspose_conjTranspose] at hZ'
    exact posSemidef_sub_trans hZ' hΦZZ_le
  have hbound_p : normSq (M.mulVec ψp) ≤ normSq ψp := by
    have h1 : (normSq (M.mulVec ψp) : ℂ) =
        innerC ψp ((kronMat (1 : Mat dA) (𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ)).mulVec ψp) := by
      rw [← innerC_self_eq_normSq, hMp, Matrix.smul_mulVec, innerC_smul_left, innerC_smul_right,
        innerC_mulVec_left, kronMat_conjTranspose, hHpH.eq, 𝒯.adjoint_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, kronMat_mul,
        show kronMat (Hp * Hp) (𝒯.adjoint Z * 𝒯.adjoint Zᴴ) =
          kronMat 1 (𝒯.adjoint Z * 𝒯.adjoint Zᴴ) * kronMat (Hp * Hp) 1 by
          rw [kronMat_mul, Matrix.one_mul, Matrix.mul_one],
        ← Matrix.mulVec_mulVec, hHp2_p, Matrix.mulVec_smul, innerC_smul_right,
        ← 𝒯.adjoint_conjTranspose]
      have hc : star (1 / (α : ℂ)) * ((1 / (α : ℂ)) * (μ : ℂ)) = 1 := by
        rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
        have hα2C : (α : ℂ) * (α : ℂ) = (μ : ℂ) := by exact_mod_cast hα2
        field_simp [hαC]
        rw [sq, hα2C]
      rw [← mul_assoc, ← mul_assoc, show star (1 / (α : ℂ)) * (1 / (α : ℂ)) * (μ : ℂ) = 1 by
        simpa [mul_assoc] using hc, one_mul]
    have hle := (posSemidef_iff_innerC _).mp
      (kronMat_posSemidef_right (d₁ := dA) hΦZ_left) |>.2 ψp
    rw [kronMat_sub_right, kronMat_one, Matrix.sub_mulVec, Matrix.one_mulVec] at hle
    have hsub_re : (innerC ψp (ψp - (kronMat (1 : Mat dA) (𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ)).mulVec ψp)).re =
        normSq ψp - normSq (M.mulVec ψp) := by
      have hs : innerC ψp (ψp - (kronMat (1 : Mat dA) (𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ)).mulVec ψp) =
          innerC ψp ψp - innerC ψp ((kronMat (1 : Mat dA) (𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ)).mulVec ψp) := by
        unfold innerC; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hs, innerC_self_eq_normSq, ← h1]
      simp [Complex.sub_re, Complex.ofReal_re]
    rw [hsub_re] at hle
    linarith
  have hbound_m : normSq (M.mulVec ψm) ≤ normSq ψm := by
    have h1 : (normSq (M.mulVec ψm) : ℂ) =
        innerC ψm ((kronMat (1 : Mat dA) ((𝒯.adjoint Z)ᴴ * 𝒯.adjoint Z)).mulVec ψm) := by
      rw [← innerC_self_eq_normSq, hMm, Matrix.smul_mulVec, innerC_smul_left, innerC_smul_right,
        innerC_mulVec_left, kronMat_conjTranspose, hHpH.eq, Matrix.mulVec_mulVec, kronMat_mul,
        show kronMat (Hp * Hp) ((𝒯.adjoint Z)ᴴ * 𝒯.adjoint Z) =
          kronMat 1 ((𝒯.adjoint Z)ᴴ * 𝒯.adjoint Z) * kronMat (Hp * Hp) 1 by
          rw [kronMat_mul, Matrix.one_mul, Matrix.mul_one],
        ← Matrix.mulVec_mulVec, hHp2_m, Matrix.mulVec_smul, innerC_smul_right]
      have hc : star (1 / (α : ℂ)) * (1 / (α : ℂ)) * (μ : ℂ) = 1 := by
        rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
        have hα2C : (α : ℂ) * (α : ℂ) = (μ : ℂ) := by exact_mod_cast hα2
        field_simp [hαC]
        rw [sq, hα2C]
      rw [← mul_assoc, ← mul_assoc, hc, one_mul]
    have hle := (posSemidef_iff_innerC _).mp
      (kronMat_posSemidef_right (d₁ := dA) hΦZ_right) |>.2 ψm
    rw [kronMat_sub_right, kronMat_one, Matrix.sub_mulVec, Matrix.one_mulVec] at hle
    have hsub_re : (innerC ψm (ψm - (kronMat (1 : Mat dA) ((𝒯.adjoint Z)ᴴ * 𝒯.adjoint Z)).mulVec ψm)).re =
        normSq ψm - normSq (M.mulVec ψm) := by
      have hs : innerC ψm (ψm - (kronMat (1 : Mat dA) ((𝒯.adjoint Z)ᴴ * 𝒯.adjoint Z)).mulVec ψm) =
          innerC ψm ψm - innerC ψm ((kronMat (1 : Mat dA) ((𝒯.adjoint Z)ᴴ * 𝒯.adjoint Z)).mulVec ψm) := by
        unfold innerC; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hs, innerC_self_eq_normSq, ← h1]
      simp [Complex.sub_re, Complex.ofReal_re]
    rw [hsub_re] at hle
    linarith
  linarith

/-- Single-eigenspace operator bound: if `(Hp² ⊗ I) ψ = μ ψ` (`0 ≤ μ ≤ 1`), then
`‖(Hp ⊗ 𝒯*(B0) + Hm ⊗ 𝒯*(B1)) ψ‖² ≤ ‖ψ‖²`. -/
theorem pulled_chsh_eig_bound {dA dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (h𝒯 : SatisfiesQuadCriterion 𝒯)
    (Hp Hm : Mat dA) (B0 B1 : Mat dOut)
    (hHpH : Hp.IsHermitian) (hHmH : Hm.IsHermitian)
    (hHp2_Hm2 : Hp * Hp + Hm * Hm = 1) (hHpHm : Hm * Hp = -(Hp * Hm))
    (hComm_Hm : Hm * (Hp * Hp) = (Hp * Hp) * Hm)
    (hB0 : IsHermContraction B0) (hB1 : IsHermContraction B1)
    (μ : ℝ) (ψ : Fin (dA * dIn) → ℂ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hψ_eig : (kronMat (Hp * Hp) (1 : Mat dIn)).mulVec ψ = (μ : ℂ) • ψ) :
    normSq ((kronMat Hp (𝒯.adjoint B0) + kronMat Hm (𝒯.adjoint B1)).mulVec ψ) ≤ normSq ψ := by
  set B0' : Mat dIn := 𝒯.adjoint B0
  set B1' : Mat dIn := 𝒯.adjoint B1
  set M : Mat (dA * dIn) := kronMat Hp B0' + kronMat Hm B1'
  have hB0'H : B0'.IsHermitian := by
    dsimp only [B0']; rw [Matrix.IsHermitian, 𝒯.adjoint_conjTranspose, hB0.1.eq]
  have hB1'H : B1'.IsHermitian := by
    dsimp only [B1']; rw [Matrix.IsHermitian, 𝒯.adjoint_conjTranspose, hB1.1.eq]
  have hB0'_sq : (1 - B0' * B0').PosSemidef := adjoint_contraction_sq 𝒯 hB0
  have hB1'_sq : (1 - B1' * B1').PosSemidef := adjoint_contraction_sq 𝒯 hB1
  have hHm2_eig : (kronMat (Hm * Hm) (1 : Mat dIn)).mulVec ψ = ((1 - μ : ℝ) : ℂ) • ψ := by
    have hHm2_eq : Hm * Hm = 1 - Hp * Hp := eq_sub_of_add_eq' hHp2_Hm2
    rw [hHm2_eq, kronMat_sub_left, kronMat_one, Matrix.sub_mulVec, Matrix.one_mulVec, hψ_eig]
    funext idx; simp; ring
  by_cases hμ_zero : μ = 0
  · subst hμ_zero
    have hHpψ : (kronMat Hp (1 : Mat dIn)).mulVec ψ = 0 := by
      rw [← normSq_eq_zero_iff]
      have h1 : (normSq ((kronMat Hp (1 : Mat dIn)).mulVec ψ) : ℂ) = 0 := by
        rw [← innerC_self_eq_normSq, innerC_mulVec_left, kronMat_conjTranspose, hHpH.eq,
          Matrix.conjTranspose_one, Matrix.mulVec_mulVec, kronMat_mul, Matrix.mul_one, hψ_eig]
        simp [innerC]
      exact_mod_cast h1
    have hMψ : M.mulVec ψ = (kronMat Hm B1').mulVec ψ := by
      dsimp only [M]
      rw [Matrix.add_mulVec]
      have h0 : (kronMat Hp B0').mulVec ψ = 0 := by
        rw [show kronMat Hp B0' = kronMat 1 B0' * kronMat Hp 1 by
          rw [kronMat_mul, Matrix.one_mul, Matrix.mul_one], ← Matrix.mulVec_mulVec, hHpψ,
          Matrix.mulVec_zero]
      rw [h0, zero_add]
    rw [hMψ]
    have h1 : (normSq ((kronMat Hm B1').mulVec ψ) : ℂ) =
        innerC ψ ((kronMat (1 : Mat dA) (B1' * B1')).mulVec ψ) := by
      rw [← innerC_self_eq_normSq, innerC_mulVec_left, kronMat_conjTranspose, hHmH.eq, hB1'H.eq,
        Matrix.mulVec_mulVec, kronMat_mul]
      rw [show kronMat (Hm * Hm) (B1' * B1') = kronMat 1 (B1' * B1') * kronMat (Hm * Hm) 1 by
        rw [kronMat_mul, Matrix.one_mul, Matrix.mul_one], ← Matrix.mulVec_mulVec, hHm2_eig]
      simp
    have hle := (posSemidef_iff_innerC _).mp (kronMat_posSemidef_right (d₁ := dA) hB1'_sq) |>.2 ψ
    rw [kronMat_sub_right, kronMat_one, Matrix.sub_mulVec, Matrix.one_mulVec] at hle
    have hsub_re : (innerC ψ (ψ - (kronMat (1 : Mat dA) (B1' * B1')).mulVec ψ)).re =
        normSq ψ - normSq ((kronMat Hm B1').mulVec ψ) := by
      have hs : innerC ψ (ψ - (kronMat (1 : Mat dA) (B1' * B1')).mulVec ψ) =
          innerC ψ ψ - innerC ψ ((kronMat (1 : Mat dA) (B1' * B1')).mulVec ψ) := by
        unfold innerC
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hs, innerC_self_eq_normSq, ← h1]
      simp [Complex.sub_re, Complex.ofReal_re]
    rw [hsub_re] at hle
    linarith
  · by_cases hμ_one : μ = 1
    · subst hμ_one
      have hHmψ : (kronMat Hm (1 : Mat dIn)).mulVec ψ = 0 := by
        rw [← normSq_eq_zero_iff]
        have h1 : (normSq ((kronMat Hm (1 : Mat dIn)).mulVec ψ) : ℂ) = 0 := by
          rw [← innerC_self_eq_normSq, innerC_mulVec_left, kronMat_conjTranspose, hHmH.eq,
            Matrix.conjTranspose_one, Matrix.mulVec_mulVec, kronMat_mul, Matrix.mul_one, hHm2_eig]
          simp [innerC]
        exact_mod_cast h1
      have hMψ : M.mulVec ψ = (kronMat Hp B0').mulVec ψ := by
        dsimp only [M]
        rw [Matrix.add_mulVec]
        have h0 : (kronMat Hm B1').mulVec ψ = 0 := by
          rw [show kronMat Hm B1' = kronMat 1 B1' * kronMat Hm 1 by
            rw [kronMat_mul, Matrix.one_mul, Matrix.mul_one], ← Matrix.mulVec_mulVec, hHmψ,
            Matrix.mulVec_zero]
        rw [h0, add_zero]
      rw [hMψ]
      have h1 : (normSq ((kronMat Hp B0').mulVec ψ) : ℂ) =
          innerC ψ ((kronMat (1 : Mat dA) (B0' * B0')).mulVec ψ) := by
        rw [← innerC_self_eq_normSq, innerC_mulVec_left, kronMat_conjTranspose, hHpH.eq, hB0'H.eq,
          Matrix.mulVec_mulVec, kronMat_mul]
        rw [show kronMat (Hp * Hp) (B0' * B0') = kronMat 1 (B0' * B0') * kronMat (Hp * Hp) 1 by
          rw [kronMat_mul, Matrix.one_mul, Matrix.mul_one], ← Matrix.mulVec_mulVec, hψ_eig]
        simp
      have hle := (posSemidef_iff_innerC _).mp (kronMat_posSemidef_right (d₁ := dA) hB0'_sq) |>.2 ψ
      rw [kronMat_sub_right, kronMat_one, Matrix.sub_mulVec, Matrix.one_mulVec] at hle
      have hsub_re : (innerC ψ (ψ - (kronMat (1 : Mat dA) (B0' * B0')).mulVec ψ)).re =
          normSq ψ - normSq ((kronMat Hp B0').mulVec ψ) := by
        have hs : innerC ψ (ψ - (kronMat (1 : Mat dA) (B0' * B0')).mulVec ψ) =
            innerC ψ ψ - innerC ψ ((kronMat (1 : Mat dA) (B0' * B0')).mulVec ψ) := by
          unfold innerC
          simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [hs, innerC_self_eq_normSq, ← h1]
        simp [Complex.sub_re, Complex.ofReal_re]
      rw [hsub_re] at hle
      linarith
    · exact pulled_chsh_eig_bound_generic 𝒯 h𝒯 Hp Hm B0 B1 hHpH hHmH hHp2_Hm2 hHpHm hComm_Hm
        hB0 hB1 μ ψ (lt_of_le_of_ne hμ0 (Ne.symm hμ_zero))
        (sub_pos.mpr (lt_of_le_of_ne hμ1 hμ_one)) hψ_eig

/-- Core operator bound for reflections: if `𝒯` obeys `SatisfiesQuadCriterion 𝒯`, `R0, R1` are
Hermitian reflections, and `B0, B1` are Hermitian contractions, then
`M = ((R0 + R1)/2) ⊗ 𝒯*(B0) + ((R0 - R1)/2) ⊗ 𝒯*(B1)` satisfies `M^2 ≤ I`. -/
theorem pulled_chsh_sq_le_one {dA dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (h𝒯 : SatisfiesQuadCriterion 𝒯)
    (R0 R1 : Mat dA) (B0 B1 : Mat dOut)
    (hR0 : IsHermReflection R0) (hR1 : IsHermReflection R1)
    (hB0 : IsHermContraction B0) (hB1 : IsHermContraction B1) :
    let M : Mat (dA * dIn) :=
      kronMat (((1 / 2 : ℝ) : ℂ) • (R0 + R1)) (𝒯.adjoint B0) +
      kronMat (((1 / 2 : ℝ) : ℂ) • (R0 - R1)) (𝒯.adjoint B1)
    (1 - M * M).PosSemidef := by
  dsimp only
  set Hp : Mat dA := ((1 / 2 : ℝ) : ℂ) • (R0 + R1)
  set Hm : Mat dA := ((1 / 2 : ℝ) : ℂ) • (R0 - R1)
  set B0' : Mat dIn := 𝒯.adjoint B0
  set B1' : Mat dIn := 𝒯.adjoint B1
  set M : Mat (dA * dIn) := kronMat Hp B0' + kronMat Hm B1'
  have hHpH : Hp.IsHermitian := by
    dsimp only [Hp]; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Complex.star_def, Complex.conj_ofReal, hR0.1.eq, hR1.1.eq]
  have hHmH : Hm.IsHermitian := by
    dsimp only [Hm]; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Complex.star_def, Complex.conj_ofReal, hR0.1.eq, hR1.1.eq]
  have hB0'H : B0'.IsHermitian := by
    dsimp only [B0']; rw [Matrix.IsHermitian, 𝒯.adjoint_conjTranspose, hB0.1.eq]
  have hB1'H : B1'.IsHermitian := by
    dsimp only [B1']; rw [Matrix.IsHermitian, 𝒯.adjoint_conjTranspose, hB1.1.eq]
  have hMH : M.IsHermitian := by
    dsimp only [M]
    exact (kronMat_isHermitian hHpH hB0'H).add (kronMat_isHermitian hHmH hB1'H)
  have hHp2_Hm2 : Hp * Hp + Hm * Hm = 1 := by
    dsimp only [Hp, Hm]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hR0.2, hR1.2, ← smul_add]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    push_cast; ring
  have hAnti : Hp * Hm + Hm * Hp = 0 := by
    dsimp only [Hp, Hm]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
      hR0.2, hR1.2, ← smul_add]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]
    push_cast; ring
  have hHpHm : Hm * Hp = -(Hp * Hm) := eq_neg_of_add_eq_zero_right hAnti
  have hComm_Hp : Hp * (Hp * Hp) = (Hp * Hp) * Hp := by simp [Matrix.mul_assoc]
  have hComm_Hm : Hm * (Hp * Hp) = (Hp * Hp) * Hm := by
    calc
      Hm * (Hp * Hp) = (Hm * Hp) * Hp := by simp [Matrix.mul_assoc]
      _ = -(Hp * Hm) * Hp := by rw [hHpHm]
      _ = -(Hp * (Hm * Hp)) := by simp [Matrix.mul_assoc]
      _ = -(Hp * -(Hp * Hm)) := by rw [hHpHm]
      _ = (Hp * Hp) * Hm := by simp [Matrix.mul_assoc]
  -- Spectral decomposition of `Hp * Hp`
  have hHp2H : (Hp * Hp).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hHpH.eq]
  let U : Mat dA := (hHp2H.eigenvectorUnitary : Mat dA)
  have hU : Uᴴ * U = 1 := eigenvectorUnitary_unitary hHp2H
  have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hdiag : Uᴴ * (Hp * Hp) * U = Matrix.diagonal (fun i => (hHp2H.eigenvalues i : ℂ)) :=
    eigenvectorUnitary_diag hHp2H
  let P : ℝ → Mat dA := fun μ =>
    U * Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) * Uᴴ
  have hP_herm : ∀ μ, (P μ).IsHermitian := fun μ => by
    dsimp only [P]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]; split_ifs <;> simp
    · simp [Matrix.diagonal_apply_ne _ h]
  have hP_mul : ∀ μ ν, P μ * P ν = if μ = ν then P μ else 0 := fun μ ν => by
    dsimp only [P]
    calc
      U * Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) * Uᴴ *
          (U * Matrix.diagonal (fun i => if hHp2H.eigenvalues i = ν then (1 : ℂ) else 0) * Uᴴ)
        = U * (Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) *
            (Uᴴ * U) *
            Matrix.diagonal (fun i => if hHp2H.eigenvalues i = ν then (1 : ℂ) else 0)) * Uᴴ := by
          simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i =>
            (if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) *
            (if hHp2H.eigenvalues i = ν then (1 : ℂ) else 0)) * Uᴴ := by
          rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = if μ = ν then P μ else 0 := by
          split_ifs with hEq
          · subst hEq; dsimp only [P]; congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
            · simp [Matrix.diagonal_apply_ne _ hij]
          · have h0 : Matrix.diagonal (fun i =>
                (if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) *
                (if hHp2H.eigenvalues i = ν then (1 : ℂ) else 0)) = 0 := by
              ext i j
              by_cases hij : i = j
              · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
                split_ifs with h1 h2
                · exact (hEq (h1.symm.trans h2)).elim
                · simp
                · simp
                · simp
              · simp [Matrix.diagonal_apply_ne _ hij]
            rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hP_eig : ∀ μ, (Hp * Hp) * P μ = (μ : ℂ) • P μ := fun μ => by
    dsimp only [P]
    have hA : Hp * Hp = U * Matrix.diagonal (fun i => (hHp2H.eigenvalues i : ℂ)) * Uᴴ := by
      calc
        Hp * Hp = (U * Uᴴ) * (Hp * Hp) * (U * Uᴴ) := by rw [hU', Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * (Hp * Hp) * U) * Uᴴ := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hdiag]
    conv_lhs => arg 1; rw [hA]
    calc
      U * Matrix.diagonal (fun i => (hHp2H.eigenvalues i : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (hHp2H.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0)) * Uᴴ := by
          simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i =>
            (hHp2H.eigenvalues i : ℂ) * if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) * Uᴴ := by
          rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = (μ : ℂ) • (U * Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) * Uᴴ) := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
            split_ifs with h1 <;> simp [h1]
          · simp [Matrix.diagonal_apply_ne _ hij]
  have hP_comm : ∀ (K : Mat dA), K * (Hp * Hp) = (Hp * Hp) * K → ∀ μ, K * P μ = P μ * K := by
    intro K hK μ
    have hKU : (Uᴴ * K * U) * Matrix.diagonal (fun i => (hHp2H.eigenvalues i : ℂ)) =
        Matrix.diagonal (fun i => (hHp2H.eigenvalues i : ℂ)) * (Uᴴ * K * U) := by
      rw [← hdiag]
      calc
        Uᴴ * K * U * (Uᴴ * (Hp * Hp) * U)
          = Uᴴ * (K * (Hp * Hp)) * U := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
        _ = Uᴴ * ((Hp * Hp) * K) * U := by rw [hK]
        _ = Uᴴ * (Hp * Hp) * U * (Uᴴ * K * U) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
    have hK'_zero : ∀ i j : Fin dA, hHp2H.eigenvalues i ≠ hHp2H.eigenvalues j →
        (Uᴴ * K * U) i j = 0 := by
      intro i j hne
      have hent := congrFun (congrFun hKU i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
      have hsub : (Uᴴ * K * U) i j * ((hHp2H.eigenvalues j : ℂ) - (hHp2H.eigenvalues i : ℂ)) = 0 := by
        linear_combination hent
      rcases mul_eq_zero.mp hsub with h0 | hd
      · exact h0
      · exfalso; exact hne (Complex.ofReal_injective (sub_eq_zero.mp hd).symm)
    have hcomm' : (Uᴴ * K * U) *
        Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) =
        Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) *
        (Uᴴ * K * U) := by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hi : hHp2H.eigenvalues i = μ <;> by_cases hj : hHp2H.eigenvalues j = μ
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte, mul_zero, one_mul]
        exact (hK'_zero i j (by rw [hi]; exact Ne.symm hj)).symm
      · simp only [hi, hj, ↓reduceIte, mul_one, zero_mul]
        exact hK'_zero i j (by rw [hj]; exact hi)
      · simp [hi, hj]
    dsimp only [P]
    calc
      K * (U * Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) * Uᴴ)
        = (U * Uᴴ) * K * (U * Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) * Uᴴ) := by
          rw [hU', Matrix.one_mul]
      _ = U * ((Uᴴ * K * U) * Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0)) * Uᴴ := by
          simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) * (Uᴴ * K * U)) * Uᴴ := by
          rw [hcomm']
      _ = U * Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) * Uᴴ * (K * (U * Uᴴ)) := by
          simp [Matrix.mul_assoc]
      _ = _ := by rw [hU', Matrix.mul_one]
  -- Assemble across all distinct eigenvalues `μ ∈ S = Finset.image hHp2H.eigenvalues Finset.univ`
  rw [posSemidef_iff_innerC]
  refine ⟨?_, fun ψ => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, hMH.eq]
  · let S : Finset ℝ := Finset.image hHp2H.eigenvalues Finset.univ
    have hsumP : ∑ μ ∈ S, P μ = 1 := by
      dsimp only [P]
      have hdiag_sum : ∑ μ ∈ S, Matrix.diagonal (fun i : Fin dA =>
          if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) = 1 := by
        ext i j
        rw [Matrix.sum_apply]
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          rw [Finset.sum_eq_single (hHp2H.eigenvalues i)]
          · simp
          · intro μ _ hne; simp [Ne.symm hne]
          · intro hmem; exact (hmem (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      calc
        ∑ μ ∈ S, U * Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0) * Uᴴ
          = U * (∑ μ ∈ S, Matrix.diagonal (fun i => if hHp2H.eigenvalues i = μ then (1 : ℂ) else 0)) * Uᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
        _ = U * 1 * Uᴴ := by rw [hdiag_sum]
        _ = 1 := by rw [Matrix.mul_one, hU']
    have hP_comm_M : ∀ μ, kronMat (P μ) (1 : Mat dIn) * M = M * kronMat (P μ) (1 : Mat dIn) := by
      intro μ
      dsimp only [M]
      simp only [Matrix.mul_add, Matrix.add_mul, kronMat_mul, Matrix.one_mul, Matrix.mul_one,
        ← hP_comm Hp hComm_Hp μ, ← hP_comm Hm hComm_Hm μ]
    have hnorm_sum : ∀ (v : Fin (dA * dIn) → ℂ),
        normSq v = ∑ μ ∈ S, normSq ((kronMat (P μ) (1 : Mat dIn)).mulVec v) := by
      intro v
      have hv_decomp : v = ∑ μ ∈ S, (kronMat (P μ) (1 : Mat dIn)).mulVec v := by
        have hsumK : ∑ μ ∈ S, kronMat (P μ) (1 : Mat dIn) = 1 := by
          rw [← kronMat_one (d₁ := dA) (d₂ := dIn), ← hsumP]
          ext i j
          simp only [Matrix.sum_apply, kronMat, kronRect, Matrix.submatrix_apply,
            Matrix.kroneckerMap_apply, Finset.sum_mul]
        rw [← Matrix.sum_mulVec, hsumK, Matrix.one_mulVec]
      have h1 : (normSq v : ℂ) = ∑ μ ∈ S, (normSq ((kronMat (P μ) (1 : Mat dIn)).mulVec v) : ℂ) := by
        rw [← innerC_self_eq_normSq]
        conv_lhs => rw [hv_decomp]
        have hsum_left : ∀ (f g : ℝ → Fin (dA * dIn) → ℂ),
            innerC (∑ μ ∈ S, f μ) (∑ ν ∈ S, g ν) = ∑ μ ∈ S, ∑ ν ∈ S, innerC (f μ) (g ν) := by
          intro f g
          unfold innerC
          simp only [Finset.sum_apply, star_sum]
          calc
            ∑ i : Fin (dA * dIn), (∑ μ ∈ S, star (f μ i)) * (∑ ν ∈ S, g ν i)
              = ∑ i : Fin (dA * dIn), ∑ μ ∈ S, ∑ ν ∈ S, star (f μ i) * g ν i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun μ _ => Finset.mul_sum _ _ _
            _ = ∑ μ ∈ S, ∑ i : Fin (dA * dIn), ∑ ν ∈ S, star (f μ i) * g ν i := Finset.sum_comm
            _ = ∑ μ ∈ S, ∑ ν ∈ S, ∑ i : Fin (dA * dIn), star (f μ i) * g ν i :=
                Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        rw [hsum_left]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        rw [Finset.sum_eq_single μ]
        · exact innerC_self_eq_normSq _
        · intro ν _ hνμ
          rw [innerC_mulVec_left, kronMat_conjTranspose, (hP_herm μ).eq, Matrix.conjTranspose_one,
            Matrix.mulVec_mulVec, kronMat_mul, Matrix.mul_one, hP_mul μ ν,
            ite_eq_right_iff.mpr (fun h => (hνμ h.symm).elim)]
          have h0 : kronMat (0 : Mat dA) (1 : Mat dIn) = 0 := by
            ext i j; simp [kronMat, kronRect]
          rw [h0, Matrix.zero_mulVec]
          simp [innerC]
        · intro h; exact (h hμ).elim
      have hre := congrArg Complex.re h1
      simpa [Complex.re_sum, Complex.ofReal_re] using hre
    have hM_norm_le : normSq (M.mulVec ψ) ≤ normSq ψ := by
      rw [hnorm_sum (M.mulVec ψ), hnorm_sum ψ]
      refine Finset.sum_le_sum fun μ hμ => ?_
      rw [Matrix.mulVec_mulVec, hP_comm_M μ, ← Matrix.mulVec_mulVec]
      obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hμ
      have hμ0 : 0 ≤ hHp2H.eigenvalues i0 := by
        have hcol := (posSemidef_iff_innerC _).mp
          (by simpa [hHpH.eq] using posSemidef_mul_conjTranspose_self Hp) |>.2 (U.mulVec (Pi.single i0 1))
        have heq : innerC (U.mulVec (Pi.single i0 1)) ((Hp * Hp).mulVec (U.mulVec (Pi.single i0 1))) =
            (hHp2H.eigenvalues i0 : ℂ) := by
          rw [innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag]
          unfold innerC; simp [Matrix.mulVec_diagonal, Pi.single_apply]
        rw [heq, Complex.ofReal_re] at hcol
        exact hcol
      have hμ1 : hHp2H.eigenvalues i0 ≤ 1 := by
        have h1m : (1 - Hp * Hp).PosSemidef := by
          have : 1 - Hp * Hp = Hm * Hm := (eq_sub_of_add_eq' hHp2_Hm2).symm
          rw [this]; simpa [hHmH.eq] using posSemidef_mul_conjTranspose_self Hm
        have hcol := (posSemidef_iff_innerC _).mp h1m |>.2 (U.mulVec (Pi.single i0 1))
        have heq : innerC (U.mulVec (Pi.single i0 1)) ((1 - Hp * Hp).mulVec (U.mulVec (Pi.single i0 1))) =
            ((1 - hHp2H.eigenvalues i0 : ℝ) : ℂ) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec]
          have hs : innerC (U.mulVec (Pi.single i0 1))
              (U.mulVec (Pi.single i0 1) - (Hp * Hp).mulVec (U.mulVec (Pi.single i0 1))) =
              innerC (U.mulVec (Pi.single i0 1)) (U.mulVec (Pi.single i0 1)) -
              innerC (U.mulVec (Pi.single i0 1)) ((Hp * Hp).mulVec (U.mulVec (Pi.single i0 1))) := by
            unfold innerC; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          rw [hs, innerC_mulVec_left, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec,
            innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag]
          unfold innerC; simp [Matrix.mulVec_diagonal, Pi.single_apply]
        rw [heq, Complex.ofReal_re] at hcol
        linarith
      apply pulled_chsh_eig_bound 𝒯 h𝒯 Hp Hm B0 B1 hHpH hHmH hHp2_Hm2 hHpHm hComm_Hm hB0 hB1
        (hHp2H.eigenvalues i0) _ hμ0 hμ1
      rw [Matrix.mulVec_mulVec, kronMat_mul, Matrix.mul_one, hP_eig, kronMat_smul_left,
        Matrix.smul_mulVec]
    have hre : (innerC ψ ((1 - M * M).mulVec ψ)).re = normSq ψ - normSq (M.mulVec ψ) := by
      have hs : innerC ψ ((1 - M * M).mulVec ψ) =
          innerC ψ ψ - innerC (M.mulVec ψ) (M.mulVec ψ) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        have h1 : innerC ψ (ψ - (M * M).mulVec ψ) = innerC ψ ψ - innerC ψ ((M * M).mulVec ψ) := by
          unfold innerC; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [h1, ← Matrix.mulVec_mulVec, innerC_mulVec_conjTranspose, hMH.eq]
      rw [hs, innerC_self_eq_normSq, innerC_self_eq_normSq]
      simp [Complex.sub_re, Complex.ofReal_re]
    rw [hre]
    linarith

theorem chshScore_le_two_of_quadCriterion {dA dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (ρ : Mat (dA * dIn))
    (h𝒯 : SatisfiesQuadCriterion 𝒯) (hρ : IsDensityMatrix ρ) :
    chshScore (((QuantumChannel.id dA).tensor 𝒯).apply ρ) ≤ 2 := by
  unfold chshScore
  apply Real.sSup_le _ (by norm_num)
  rintro _ ⟨A0, A1, B0, B1, hA0, hA1, hB0, hB1, rfl⟩
  -- Pull back through `(id ⊗ 𝒯)*`
  have hpull : ((((QuantumChannel.id dA).tensor 𝒯).apply ρ) * chshOp A0 A1 B0 B1).trace =
      (ρ * (kronMat (A0 + A1) (𝒯.adjoint B0) + kronMat (A0 - A1) (𝒯.adjoint B1))).trace := by
    rw [QuantumChannel.trace_apply_mul]
    congr 1
    unfold chshOp
    rw [QuantumChannel.adjoint_add, id_tensor_adjoint_kron, id_tensor_adjoint_kron]
  rw [hpull]
  -- Helper: partial trace contraction `K_A(ρ, B) i j = ∑ k l, ρ (j, l) (i, k) * B k l`
  -- so `Tr(ρ * (A ⊗ B)) = Tr(A * K_A(ρ, B))` and `K_A(ρ, B)` is Hermitian when `ρ, B` are!
  let partialB : Mat dIn → Mat dA := fun B =>
    Matrix.of fun i j =>
      ∑ k : Fin dIn, ∑ l : Fin dIn,
        ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * B l k
  have hpart_tr : ∀ (A : Mat dA) (B : Mat dIn),
      (ρ * kronMat A B).trace = (A * partialB B).trace := by
    intro A B
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialB, Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hlhs :
        (∑ i : Fin dA, ∑ k : Fin dIn, ∑ x : Fin (dA * dIn),
          ρ (finProdFinEquiv (i, k)) x * kronMat A B x (finProdFinEquiv (i, k))) =
        ∑ i : Fin dA, ∑ k : Fin dIn, ∑ j : Fin dA, ∑ l : Fin dIn,
          ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * (A j i * B l k) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      simp [kronMat, kronRect, Matrix.kroneckerMap_apply]
    have hrhs :
        (∑ j : Fin dA, ∑ i : Fin dA,
          A j i * ∑ k : Fin dIn, ∑ l : Fin dIn,
            ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * B l k) =
        ∑ j : Fin dA, ∑ i : Fin dA, ∑ k : Fin dIn, ∑ l : Fin dIn,
          ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * (A j i * B l k) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hlhs, hrhs]
    calc
      ∑ i : Fin dA, ∑ k : Fin dIn, ∑ j : Fin dA, ∑ l : Fin dIn,
          ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * (A j i * B l k)
        = ∑ i : Fin dA, ∑ j : Fin dA, ∑ k : Fin dIn, ∑ l : Fin dIn,
            ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * (A j i * B l k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ j : Fin dA, ∑ i : Fin dA, ∑ k : Fin dIn, ∑ l : Fin dIn,
            ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * (A j i * B l k) :=
          Finset.sum_comm
  have hpart_herm : ∀ (B : Mat dIn), B.IsHermitian → (partialB B).IsHermitian := by
    intro B hBH
    ext i j
    simp only [partialB, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hρij : star (ρ (finProdFinEquiv (j, l)) (finProdFinEquiv (i, k))) =
        ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) := by
      have := congrFun (congrFun hρ.1.1.eq (finProdFinEquiv (i, k))) (finProdFinEquiv (j, l))
      simpa [Matrix.conjTranspose_apply] using this
    have hBkl : star (B k l) = B l k := by
      have := congrFun (congrFun hBH.eq l) k
      simpa [Matrix.conjTranspose_apply] using this
    rw [hρij, hBkl]
  have hB0'H : (𝒯.adjoint B0).IsHermitian := by
    rw [Matrix.IsHermitian, 𝒯.adjoint_conjTranspose, hB0.1.eq]
  have hB1'H : (𝒯.adjoint B1).IsHermitian := by
    rw [Matrix.IsHermitian, 𝒯.adjoint_conjTranspose, hB1.1.eq]
  -- Step 1: Replace `A0` by a Hermitian reflection `R0`
  have hsplit0 : ∀ X : Mat dA,
      (ρ * (kronMat (X + A1) (𝒯.adjoint B0) + kronMat (X - A1) (𝒯.adjoint B1))).trace.re =
      (X * (partialB (𝒯.adjoint B0) + partialB (𝒯.adjoint B1))).trace.re +
      (A1 * (partialB (𝒯.adjoint B0) - partialB (𝒯.adjoint B1))).trace.re := by
    intro X
    rw [kronMat_add_left, kronMat_sub_left]
    have h1 : ρ * (kronMat X (𝒯.adjoint B0) + kronMat A1 (𝒯.adjoint B0) +
        (kronMat X (𝒯.adjoint B1) - kronMat A1 (𝒯.adjoint B1))) =
        ρ * kronMat X (𝒯.adjoint B0) + ρ * kronMat X (𝒯.adjoint B1) +
        (ρ * kronMat A1 (𝒯.adjoint B0) - ρ * kronMat A1 (𝒯.adjoint B1)) := by
      simp only [Matrix.mul_add, Matrix.mul_sub]; abel
    rw [h1, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub,
      hpart_tr, hpart_tr, hpart_tr, hpart_tr, ← Matrix.trace_add, ← Matrix.mul_add,
      ← Matrix.trace_sub, ← Matrix.mul_sub, Complex.add_re]
  obtain ⟨R0, hR0, hle0⟩ := exists_reflection_ge_trace A0
    (partialB (𝒯.adjoint B0) + partialB (𝒯.adjoint B1)) hA0
    ((hpart_herm _ hB0'H).add (hpart_herm _ hB1'H))
  -- Step 2: Replace `A1` by a Hermitian reflection `R1`
  obtain ⟨R1, hR1, hle1⟩ := exists_reflection_ge_trace A1
    (partialB (𝒯.adjoint B0) - partialB (𝒯.adjoint B1)) hA1
    ((hpart_herm _ hB0'H).sub (hpart_herm _ hB1'H))
  have hstep12 :
      (ρ * (kronMat (A0 + A1) (𝒯.adjoint B0) + kronMat (A0 - A1) (𝒯.adjoint B1))).trace.re ≤
      (ρ * (kronMat (R0 + R1) (𝒯.adjoint B0) + kronMat (R0 - R1) (𝒯.adjoint B1))).trace.re := by
    rw [hsplit0 A0]
    have hsplitR : (ρ * (kronMat (R0 + R1) (𝒯.adjoint B0) + kronMat (R0 - R1) (𝒯.adjoint B1))).trace.re =
        (R0 * (partialB (𝒯.adjoint B0) + partialB (𝒯.adjoint B1))).trace.re +
        (R1 * (partialB (𝒯.adjoint B0) - partialB (𝒯.adjoint B1))).trace.re := by
      rw [kronMat_add_left, kronMat_sub_left]
      have h1 : ρ * (kronMat R0 (𝒯.adjoint B0) + kronMat R1 (𝒯.adjoint B0) +
          (kronMat R0 (𝒯.adjoint B1) - kronMat R1 (𝒯.adjoint B1))) =
          ρ * kronMat R0 (𝒯.adjoint B0) + ρ * kronMat R0 (𝒯.adjoint B1) +
          (ρ * kronMat R1 (𝒯.adjoint B0) - ρ * kronMat R1 (𝒯.adjoint B1)) := by
        simp only [Matrix.mul_add, Matrix.mul_sub]; abel
      rw [h1, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub,
        hpart_tr, hpart_tr, hpart_tr, hpart_tr, ← Matrix.trace_add, ← Matrix.mul_add,
        ← Matrix.trace_sub, ← Matrix.mul_sub, Complex.add_re]
    rw [hsplitR]
    linarith
  -- Step 3: Apply `pulled_chsh_sq_le_one` (`M² ≤ I ⇒ Re Tr(ρ * 2M) ≤ 2`)
  let M : Mat (dA * dIn) :=
    kronMat (((1 / 2 : ℝ) : ℂ) • (R0 + R1)) (𝒯.adjoint B0) +
    kronMat (((1 / 2 : ℝ) : ℂ) • (R0 - R1)) (𝒯.adjoint B1)
  have hM_sq : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Mat (dA * dIn)) - M * M).PosSemidef := by
    have h0 := pulled_chsh_sq_le_one 𝒯 h𝒯 R0 R1 B0 B1 hR0 hR1 hB0 hB1
    simpa only [one_pow, Complex.ofReal_one, one_smul] using h0
  have hMH : M.IsHermitian := by
    dsimp only [M]
    refine (kronMat_isHermitian ?_ hB0'H).add (kronMat_isHermitian ?_ hB1'H)
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Complex.star_def, Complex.conj_ofReal, hR0.1.eq, hR1.1.eq]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Complex.star_def, Complex.conj_ofReal, hR0.1.eq, hR1.1.eq]
  have hM_le : (ρ * M).trace.re ≤ 1 := trace_mul_le_of_sq_le (by norm_num) hρ hMH hM_sq
  have h2M : kronMat (R0 + R1) (𝒯.adjoint B0) + kronMat (R0 - R1) (𝒯.adjoint B1) =
      (2 : ℂ) • M := by
    dsimp only [M]
    rw [kronMat_smul_left, kronMat_smul_left, smul_add, smul_smul, smul_smul]
    norm_num
  rw [h2M, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hstep12
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hstep12
  linarith

/-! ### Main Target `c04` -/

theorem c04_chsh_violation_breaks_quadratic_criterion :
    (∀ {dA dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (ρ : Mat (dA * dIn)),
      SatisfiesQuadCriterion 𝒯 → IsDensityMatrix ρ →
      chshScore (((QuantumChannel.id dA).tensor 𝒯).apply ρ) ≤ 2) ∧
    (∀ {dA dB : ℕ} (ω : Mat (dA * dB)),
      IsDensityMatrix ω → chshScore ω ≤ 2 * Real.sqrt 2) ∧
    chshScore (ketBra bellPhiPlus bellPhiPlus) = 2 * Real.sqrt 2 :=
  ⟨fun 𝒯 ρ h𝒯 hρ => chshScore_le_two_of_quadCriterion 𝒯 ρ h𝒯 hρ,
   fun ω hω => chshScore_le_tsirelson ω hω,
   bellPhiPlus_chsh_eq⟩

end DepolarizingCriterion
