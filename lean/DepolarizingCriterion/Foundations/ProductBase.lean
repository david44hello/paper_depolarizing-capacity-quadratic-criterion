-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Foundations.WorkingDefinitions
public import DepolarizingCriterion.Foundations.RatioTest
public import DepolarizingCriterion.Foundations.TwoUseObstruction

/-!
# Section 6.3: pure factors on one and two qubits leave the ratio test
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-! ### Part 1: Scalar tangent-gap identity and antitone quotient -/

private theorem scalar_tangent_gap (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    let f : ℝ → ℝ := fun x => x / ((1 - x) * u + x * v)
    let f' : ℝ := 4 * u / (u + v) ^ 2
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      f (1 / 2) + (x - 1 / 2) * f' - f x =
        (x - 1 / 2) ^ 2 * (4 * u * (v - u)) / ((u + v) ^ 2 * ((1 - x) * u + x * v))) ∧
    AntitoneOn (fun x => 4 * u * (v - u) / ((u + v) ^ 2 * ((1 - x) * u + x * v)))
      (Set.Icc 0 1) := by
  dsimp only
  have hlin_pos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < (1 - x) * u + x * v := by
    intro x hx0 hx1
    have h1 : 0 ≤ 1 - x := by linarith
    by_cases h0 : x = 0
    · subst h0; linarith
    · have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
      nlinarith
  have huv_ne : u + v ≠ 0 := by positivity
  constructor
  · intro x hx0 hx1
    set d : ℝ := (1 - x) * u + x * v
    have hd_ne : d ≠ 0 := ne_of_gt (hlin_pos x hx0 hx1)
    have h1 : ((1 / 2 : ℝ) / ((1 - 1 / 2) * u + (1 / 2) * v)) = 1 / (u + v) := by
      field_simp [huv_ne]; ring
    rw [h1]
    have h2 : (1 / (u + v) + (x - 1 / 2) * (4 * u / (u + v) ^ 2) - x / d) =
        ((u + v) * d + (x - 1 / 2) * (4 * u) * d - x * (u + v) ^ 2) / ((u + v) ^ 2 * d) := by
      field_simp [huv_ne, hd_ne]
    rw [h2]
    congr 1
    simp only [d]; ring
  · intro x hx y hy hxy
    set dx : ℝ := (1 - x) * u + x * v
    set dy : ℝ := (1 - y) * u + y * v
    have hdx_pos : 0 < dx := hlin_pos x hx.1 hx.2
    have hdy_pos : 0 < dy := hlin_pos y hy.1 hy.2
    have hdiff :
        4 * u * (v - u) / ((u + v) ^ 2 * dx) -
        4 * u * (v - u) / ((u + v) ^ 2 * dy) =
        4 * u * (v - u) ^ 2 * (y - x) / ((u + v) ^ 2 * dx * dy) := by
      have hdx : dx ≠ 0 := ne_of_gt hdx_pos
      have hdy : dy ≠ 0 := ne_of_gt hdy_pos
      have h1 : 4 * u * (v - u) / ((u + v) ^ 2 * dx) - 4 * u * (v - u) / ((u + v) ^ 2 * dy) =
          4 * u * (v - u) * (dy - dx) / ((u + v) ^ 2 * dx * dy) := by
        field_simp [huv_ne, hdx, hdy]
      rw [h1]
      congr 1
      simp only [dx, dy]; ring
    have hnn : 0 ≤ 4 * u * (v - u) ^ 2 * (y - x) / ((u + v) ^ 2 * dx * dy) := by
      have hyx : 0 ≤ y - x := by linarith
      positivity
    linarith

/-! ### Traced Schur complement bound and `maxRatioAt` basics -/

private theorem schur_trace_bound {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (w z : Fin dIn → ℂ) :
    let hρ := apply_ketBra_self_isHermitian 𝒯 w
    let U : Mat dOut := (hρ.eigenvectorUnitary : Mat dOut)
    let lam := hρ.eigenvalues
    let C' := Uᴴ * 𝒯.apply (ketBra z w) * U
    (∀ i j : Fin dOut, lam j ≤ 0 → C' i j = 0) ∧
    (∑ i : Fin dOut, ∑ j : Fin dOut,
      if 0 < lam j then Complex.normSq (C' i j) / lam j else 0) ≤ normSq z := by
  set hρ := apply_ketBra_self_isHermitian 𝒯 w
  set U : Mat dOut := (hρ.eigenvectorUnitary : Mat dOut)
  set lam := hρ.eigenvalues
  set C' := Uᴴ * 𝒯.apply (ketBra z w) * U
  have hρ_psd : (𝒯.apply (ketBra w w)).PosSemidef := apply_ketBra_self_posSemidef 𝒯 w
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => hρ_psd.eigenvalues_nonneg i
  have hdiag : Uᴴ * 𝒯.apply (ketBra w w) * U = Matrix.diagonal (fun i => (lam i : ℂ)) :=
    isHermitian_spectral_diag hρ
  -- Define rectangular matrices V_mat, U_mat : Fin dOut × Fin numKraus
  let V_mat : Matrix (Fin dOut) (Fin 𝒯.numKraus) ℂ :=
    Matrix.of fun i k => ((Uᴴ * 𝒯.kraus k) *ᵥ z) i
  let U_mat : Matrix (Fin dOut) (Fin 𝒯.numKraus) ℂ :=
    Matrix.of fun i k => ((Uᴴ * 𝒯.kraus k) *ᵥ w) i
  have hUU : U_mat * U_matᴴ = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    rw [← hdiag]
    have hρ_form : Uᴴ * 𝒯.apply (ketBra w w) * U = ∑ k : Fin 𝒯.numKraus,
        ketBra ((Uᴴ * 𝒯.kraus k) *ᵥ w) ((Uᴴ * 𝒯.kraus k) *ᵥ w) := by
      unfold QuantumChannel.apply
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_ketBra_mul_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hρ_form]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_mat, Matrix.of_apply,
      Matrix.sum_apply, ketBra]
  have hVU : V_mat * U_matᴴ = C' := by
    have hC_form : C' = ∑ k : Fin 𝒯.numKraus,
        ketBra ((Uᴴ * 𝒯.kraus k) *ᵥ z) ((Uᴴ * 𝒯.kraus k) *ᵥ w) := by
      unfold C' QuantumChannel.apply
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_ketBra_mul_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hC_form]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V_mat, U_mat, Matrix.of_apply,
      Matrix.sum_apply, ketBra]
  have hcol_zero : ∀ i j : Fin dOut, lam j ≤ 0 → C' i j = 0 := by
    intro i j hlj
    have hlj0 : lam j = 0 := le_antisymm hlj (hlam_nn j)
    have hdiag_j : (U_mat * U_matᴴ) j j = 0 := by rw [hUU]; simp [hlj0]
    have hsum_re : ∑ k : Fin 𝒯.numKraus, Complex.normSq (U_mat j k) = 0 := by
      have h0 : ((U_mat * U_matᴴ) j j).re = 0 := by rw [hdiag_j]; rfl
      rw [Matrix.mul_apply, Complex.re_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hUk : ∀ k : Fin 𝒯.numKraus, U_mat j k = 0 := by
      intro k
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (fun k' _ => Complex.normSq_nonneg _)).mp hsum_re k (Finset.mem_univ k))
    rw [← hVU, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [Matrix.conjTranspose_apply, hUk k]
  refine ⟨hcol_zero, ?_⟩
  -- Define W_mat := diag(if lam j > 0 then 1/√(lam j) else 0) * U_mat
  let sInv : Fin dOut → ℝ := fun j => if 0 < lam j then 1 / Real.sqrt (lam j) else 0
  let W_mat : Matrix (Fin dOut) (Fin 𝒯.numKraus) ℂ :=
    Matrix.diagonal (fun j => (sInv j : ℂ)) * U_mat
  have hWW : W_mat * W_matᴴ = Matrix.diagonal (fun j => if 0 < lam j then (1 : ℂ) else 0) := by
    have hWh : W_matᴴ = U_matᴴ * Matrix.diagonal (fun j => (sInv j : ℂ)) := by
      simp only [W_mat, Matrix.conjTranspose_mul]
      congr 1
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      split_ifs <;> simp_all
    rw [hWh]
    calc
      Matrix.diagonal (fun j => (sInv j : ℂ)) * U_mat *
          (U_matᴴ * Matrix.diagonal (fun j => (sInv j : ℂ)))
        = Matrix.diagonal (fun j => (sInv j : ℂ)) * (U_mat * U_matᴴ) *
          Matrix.diagonal (fun j => (sInv j : ℂ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (sInv j : ℂ)) * Matrix.diagonal (fun i => (lam i : ℂ)) *
          Matrix.diagonal (fun j => (sInv j : ℂ)) := by rw [hUU]
      _ = Matrix.diagonal (fun j => if 0 < lam j then (1 : ℂ) else 0) := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; ext j
          simp only [sInv]
          split_ifs with h
          · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
            have h1 : 1 / Real.sqrt (lam j) * lam j * (1 / Real.sqrt (lam j)) = 1 := by
              have hrt : Real.sqrt (lam j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
              have hsq : Real.sqrt (lam j) * Real.sqrt (lam j) = lam j :=
                Real.mul_self_sqrt (le_of_lt h)
              field_simp [hrt]; linarith [hsq]
            rw [h1]; simp
          · simp
  -- P := W_matᴴ * W_mat is an orthogonal projection: Pᴴ = P and P * P = P
  let P : Mat 𝒯.numKraus := W_matᴴ * W_mat
  have hPh : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPP : P * P = P := by
    have hdiag_W : Matrix.diagonal (fun j => if 0 < lam j then (1 : ℂ) else 0) * W_mat = W_mat := by
      simp only [W_mat, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      congr 2; ext j; simp only [sInv]; split_ifs <;> simp
    calc
      W_matᴴ * W_mat * (W_matᴴ * W_mat)
        = W_matᴴ * ((W_mat * W_matᴴ) * W_mat) := by simp only [Matrix.mul_assoc]
      _ = W_matᴴ * (Matrix.diagonal (fun j => if 0 < lam j then (1 : ℂ) else 0) * W_mat) := by
          rw [hWW]
      _ = W_matᴴ * W_mat := by rw [hdiag_W]
  -- Tr(V * (I - P) * Vᴴ) ≥ 0 implies Tr(V * P * Vᴴ) ≤ Tr(V * Vᴴ)
  let Q : Matrix (Fin dOut) (Fin 𝒯.numKraus) ℂ := V_mat * (1 - P)
  have hQ_nn : 0 ≤ (Q * Qᴴ).trace.re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hQQ : Q * Qᴴ = V_mat * V_matᴴ - V_mat * P * V_matᴴ := by
    have h1P : (1 - P) * (1 - P)ᴴ = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh, Matrix.mul_sub,
        Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hPP]
      abel
    calc
      V_mat * (1 - P) * (V_mat * (1 - P))ᴴ
        = V_mat * ((1 - P) * (1 - P)ᴴ) * V_matᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = V_mat * (1 - P) * V_matᴴ := by rw [h1P]
      _ = V_mat * V_matᴴ - V_mat * P * V_matᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  -- Evaluate Tr(V * P * Vᴴ) = ∑_{i, j : lam j > 0} |C' i j|² / lam j
  have htr_P : (V_mat * P * V_matᴴ).trace.re =
      ∑ i : Fin dOut, ∑ j : Fin dOut, if 0 < lam j then Complex.normSq (C' i j) / lam j else 0 := by
    have hVW : V_mat * W_matᴴ = C' * Matrix.diagonal (fun j => (sInv j : ℂ)) := by
      have hWh : W_matᴴ = U_matᴴ * Matrix.diagonal (fun j => (sInv j : ℂ)) := by
        simp only [W_mat, Matrix.conjTranspose_mul]
        congr 1; ext i j; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        split_ifs <;> simp_all
      rw [hWh, ← Matrix.mul_assoc, hVU]
    have hprod : V_mat * P * V_matᴴ = (V_mat * W_matᴴ) * (V_mat * W_matᴴ)ᴴ := by
      simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hprod, hVW]
    have hCD : ∀ i j, (C' * Matrix.diagonal (fun j => (sInv j : ℂ))) i j = C' i j * (sInv j : ℂ) := by
      intro i j; simp [Matrix.mul_diagonal]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hCD]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hmul : C' i j * (sInv j : ℂ) * ((starRingEnd ℂ) (C' i j) * (sInv j : ℂ)) =
        ((Complex.normSq (C' i j) * (sInv j) ^ 2 : ℝ) : ℂ) := by
      have h1 : C' i j * (starRingEnd ℂ) (C' i j) = (Complex.normSq (C' i j) : ℂ) :=
        Complex.mul_conj _
      push_cast; linear_combination ((sInv j : ℂ) ^ 2) * h1
    rw [hmul, Complex.ofReal_re]
    simp only [sInv]
    split_ifs with h
    · rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt h), mul_one_div]
    · simp
  -- Evaluate Tr(V * Vᴴ) = normSq z
  have htr_V : (V_mat * V_matᴴ).trace.re = normSq z := by
    have hVV : V_mat * V_matᴴ = Uᴴ * 𝒯.apply (ketBra z z) * U := by
      have hform : Uᴴ * 𝒯.apply (ketBra z z) * U = ∑ k : Fin 𝒯.numKraus,
          ketBra ((Uᴴ * 𝒯.kraus k) *ᵥ z) ((Uᴴ * 𝒯.kraus k) *ᵥ z) := by
        unfold QuantumChannel.apply
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_ketBra_mul_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [hform]
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V_mat, Matrix.of_apply,
        Matrix.sum_apply, ketBra]
    have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ.eigenvectorUnitary.prop
    rw [hVV, trace_unitary_conj U _ hU_right, 𝒯.apply_trace, ketBra_trace_self, Complex.ofReal_re]
  rw [hQQ, Matrix.trace_sub, Complex.sub_re, htr_V, htr_P] at hQ_nn
  linarith

private theorem sldRatio_le_normSq {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (w z : Fin dIn → ℂ) :
    sldRatio 𝒯 w z ≤ normSq z := by
  obtain ⟨hcol_zero, hschur⟩ := schur_trace_bound 𝒯 w z
  set hρ := apply_ketBra_self_isHermitian 𝒯 w
  set U : Mat dOut := (hρ.eigenvectorUnitary : Mat dOut)
  set lam := hρ.eigenvalues
  set C' := Uᴴ * 𝒯.apply (ketBra z w) * U
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => (apply_ketBra_self_posSemidef 𝒯 w).eigenvalues_nonneg i
  refine le_trans ?_ hschur
  unfold sldRatio sldRatioAtBasis
  change (∑ i : Fin dOut, ∑ j : Fin dOut,
    if 0 < lam i + lam j then Complex.normSq (C' i j) / (lam i + lam j) else 0) ≤ _
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hlj : 0 < lam j
  · have hij : 0 < lam i + lam j := add_pos_of_nonneg_of_pos (hlam_nn i) hlj
    simp only [hij, hlj, ↓reduceIte]
    exact div_le_div_of_nonneg_left (Complex.normSq_nonneg _) hlj (by linarith [hlam_nn i])
  · simp only [hlj, ↓reduceIte]
    split_ifs with hij
    · rw [hcol_zero i j (not_lt.mp hlj), Complex.normSq_zero, zero_div]
    · exact le_rfl

private theorem sldRatio_self_eq_half {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (w : Fin dIn → ℂ) (hw : IsUnitVec w) :
    sldRatio 𝒯 w w = 1 / 2 := by
  set hρ := apply_ketBra_self_isHermitian 𝒯 w
  set U : Mat dOut := (hρ.eigenvectorUnitary : Mat dOut)
  set lam := hρ.eigenvalues
  have hdiag : Uᴴ * 𝒯.apply (ketBra w w) * U = Matrix.diagonal (fun i => (lam i : ℂ)) :=
    isHermitian_spectral_diag hρ
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => (apply_ketBra_self_posSemidef 𝒯 w).eigenvalues_nonneg i
  have htr : ∑ i : Fin dOut, lam i = 1 := by
    have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ.eigenvectorUnitary.prop
    have h1 : (Uᴴ * 𝒯.apply (ketBra w w) * U).trace = 1 := by
      rw [trace_unitary_conj U _ hU_right, 𝒯.apply_trace, ketBra_trace_self, hw]; simp
    rw [hdiag] at h1
    have h2 : (Matrix.diagonal (fun i => (lam i : ℂ))).trace = ((∑ i : Fin dOut, lam i : ℝ) : ℂ) := by
      simp [Matrix.trace, Matrix.diag]
    rw [h2] at h1
    exact Complex.ofReal_injective (by simpa using h1)
  unfold sldRatio sldRatioAtBasis
  change ∑ i : Fin dOut, ∑ j : Fin dOut,
    (if 0 < lam i + lam j then Complex.normSq ((Uᴴ * 𝒯.apply (ketBra w w) * U) i j) / (lam i + lam j) else 0) = 1 / 2
  rw [hdiag]
  have hterm : ∀ i : Fin dOut,
      ∑ j : Fin dOut,
        (if 0 < lam i + lam j then Complex.normSq (Matrix.diagonal (fun k => (lam k : ℂ)) i j) / (lam i + lam j) else 0) =
      lam i / 2 := by
    intro i
    have h1 : ∀ j : Fin dOut,
        (if 0 < lam i + lam j then Complex.normSq (Matrix.diagonal (fun k => (lam k : ℂ)) i j) / (lam i + lam j) else 0) =
        if j = i then lam i / 2 else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [Matrix.diagonal_apply, ↓reduceIte, Complex.normSq_ofReal]
        by_cases hpos : 0 < lam j
        · simp only [show 0 < lam j + lam j by linarith, ↓reduceIte]
          have hne : lam j ≠ 0 := ne_of_gt hpos
          field_simp [hne]; ring
        · have h0 : lam j = 0 := le_antisymm (not_lt.mp hpos) (hlam_nn j)
          simp [h0]
      · have hij : i ≠ j := fun h => hji h.symm
        simp [hij, hji]
    simp_rw [h1]; simp
  simp_rw [hterm]
  rw [← Finset.sum_div, htr]

private theorem maxRatioAt_bddAbove {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (w : Fin dIn → ℂ) :
    BddAbove { r : ℝ | ∃ v : Fin dIn → ℂ, IsUnitVec v ∧ r = sldRatio 𝒯 w v } := by
  refine ⟨1, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have := sldRatio_le_normSq 𝒯 w v
  rwa [hv] at this

private theorem half_le_maxRatioAt {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (w : Fin dIn → ℂ) (hw : IsUnitVec w) :
    (1 / 2 : ℝ) ≤ maxRatioAt 𝒯 w := by
  unfold maxRatioAt
  rw [← sldRatio_self_eq_half 𝒯 w hw]
  exact le_csSup (maxRatioAt_bddAbove 𝒯 w) ⟨w, hw, rfl⟩

private theorem sldRatio_le_maxRatioAt_mul_normSq {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (w z : Fin dIn → ℂ) (_hw : IsUnitVec w) :
    sldRatio 𝒯 w z ≤ maxRatioAt 𝒯 w * normSq z := by
  by_cases hz : normSq z = 0
  · have hz0 : z = 0 := by
      ext i
      have h0 : Complex.normSq (z i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (fun j _ => Complex.normSq_nonneg (z j))).mp hz i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp h0
    subst hz0
    have hC0 : 𝒯.apply (ketBra (0 : Fin dIn → ℂ) w) = 0 := by
      have : ketBra (0 : Fin dIn → ℂ) w = 0 := by ext i j; simp [ketBra]
      rw [this]; unfold QuantumChannel.apply; simp
    have hR0 : sldRatio 𝒯 w 0 = 0 := by unfold sldRatio sldRatioAtBasis; simp [hC0]
    rw [hR0, hz, mul_zero]
  · have hz_pos : 0 < normSq z :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) (Ne.symm hz)
    let r : ℝ := Real.sqrt (normSq z)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hz_pos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    let z' : Fin dIn → ℂ := ((1 / r : ℝ) : ℂ) • z
    have hz'_unit : IsUnitVec z' := by
      unfold IsUnitVec normSq z'
      simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
      rw [← Finset.mul_sum]
      have h1 : (1 / r) * (1 / r) = 1 / normSq z := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hz_pos)]
      rw [h1]
      change 1 / normSq z * normSq z = 1
      exact one_div_mul_cancel (ne_of_gt hz_pos)
    have hscale : sldRatio 𝒯 w z = normSq z * sldRatio 𝒯 w z' := by
      have hz_eq : z = (r : ℂ) • z' := by
        ext i; simp only [z', Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_one_div_cancel hr_ne, Complex.ofReal_one, one_mul]
      have hkb : ketBra z w = (r : ℂ) • ketBra z' w := by
        rw [hz_eq]; ext i j; simp [ketBra, mul_assoc]
      unfold sldRatio sldRatioAtBasis
      rw [hkb, QuantumChannel.apply_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
          Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (le_of_lt hz_pos),
          mul_div_assoc]
      · simp
    have hle : sldRatio 𝒯 w z' ≤ maxRatioAt 𝒯 w :=
      le_csSup (maxRatioAt_bddAbove 𝒯 w) ⟨z', hz'_unit, rfl⟩
    rw [hscale, mul_comm]
    exact mul_le_mul_of_nonneg_right hle (le_of_lt hz_pos)

/-! ### Tensor-product lower bound `M(ℬ, w) ≤ M(𝒜 ⊗ ℬ, a ⊗ w)` -/

private theorem kronVec_ketBra {d₁ d₂ : ℕ} (a₁ a₂ : Fin d₁ → ℂ) (b₁ b₂ : Fin d₂ → ℂ) :
    ketBra (kronVec a₁ b₁) (kronVec a₂ b₂) = kronMat (ketBra a₁ a₂) (ketBra b₁ b₂) := by
  ext r c
  simp only [ketBra, kronVec, kronMat, kronRect, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, star_mul']
  ring

private theorem isUnitVec_kronVec {d₁ d₂ : ℕ} {a : Fin d₁ → ℂ} {b : Fin d₂ → ℂ}
    (ha : IsUnitVec a) (hb : IsUnitVec b) : IsUnitVec (kronVec a b) := by
  unfold IsUnitVec normSq at ha hb ⊢
  unfold kronVec
  rw [← Equiv.sum_comp (finProdFinEquiv (m := d₁) (n := d₂)), Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Complex.normSq_mul, ← Finset.mul_sum, hb, mul_one, ha]

/-- A fixed first factor does not change the ratio (2). -/
theorem sldRatio_tensor_same_first {dAIn dAOut dBIn dBOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (ℬ : QuantumChannel dBIn dBOut)
    (a : Fin dAIn → ℂ) (w z : Fin dBIn → ℂ) (ha : IsUnitVec a) :
    sldRatio (𝒜.tensor ℬ) (kronVec a w) (kronVec a z) = sldRatio ℬ w z := by
  set hA := apply_ketBra_self_isHermitian 𝒜 a
  set hB := apply_ketBra_self_isHermitian ℬ w
  set UA : Mat dAOut := (hA.eigenvectorUnitary : Mat dAOut)
  set UB : Mat dBOut := (hB.eigenvectorUnitary : Mat dBOut)
  set nu := hA.eigenvalues
  set lam := hB.eigenvalues
  have hUA : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  have hUB : UBᴴ * UB = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.prop
  have hU_left : (kronMat UA UB)ᴴ * kronMat UA UB = 1 := by
    unfold kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul, hUA, hUB,
      QuantumChannel.kronRect_one]
  have hdiagA : UAᴴ * 𝒜.apply (ketBra a a) * UA = Matrix.diagonal (fun b => (nu b : ℂ)) :=
    isHermitian_spectral_diag hA
  have hdiagB : UBᴴ * ℬ.apply (ketBra w w) * UB = Matrix.diagonal (fun i => (lam i : ℂ)) :=
    isHermitian_spectral_diag hB
  let lamProd : Fin (dAOut * dBOut) → ℝ := fun idx =>
    let p := finProdFinEquiv.symm idx; nu p.1 * lam p.2
  have hdiag_prod :
      (kronMat UA UB)ᴴ * (𝒜.tensor ℬ).apply (ketBra (kronVec a w) (kronVec a w)) *
        kronMat UA UB = Matrix.diagonal (fun idx => (lamProd idx : ℂ)) := by
    rw [kronVec_ketBra, QuantumChannel.apply_tensor_kronMat]
    unfold kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul,
      QuantumChannel.kronRect_mul, hdiagA, hdiagB]
    ext r c
    rcases (finProdFinEquiv (m := dAOut) (n := dBOut)).surjective r with ⟨⟨r₁, r₂⟩, rfl⟩
    rcases (finProdFinEquiv (m := dAOut) (n := dBOut)).surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
    simp only [kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply,
      Matrix.diagonal_apply, lamProd]
    by_cases hrc : finProdFinEquiv (r₁, r₂) = finProdFinEquiv (c₁, c₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective hrc)
      simp [Complex.ofReal_mul]
    · simp only [hrc, ↓reduceIte]
      by_cases h1 : r₁ = c₁
      · subst h1; have h2 : r₂ ≠ c₂ := fun h => hrc (by rw [h]); simp [h2]
      · simp [h1]
  have hbasis := ratioTest_facts.2.2.2.2.1 (𝒜.tensor ℬ) (kronVec a w)
    (kronVec a z) (kronMat UA UB) lamProd hU_left hdiag_prod
  rw [← hbasis]
  have hC_prod :
      (kronMat UA UB)ᴴ * (𝒜.tensor ℬ).apply (ketBra (kronVec a z) (kronVec a w)) *
        kronMat UA UB =
      kronMat (Matrix.diagonal (fun b => (nu b : ℂ))) (UBᴴ * ℬ.apply (ketBra z w) * UB) := by
    rw [kronVec_ketBra, QuantumChannel.apply_tensor_kronMat]
    unfold kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul,
      QuantumChannel.kronRect_mul, hdiagA]
  have hnu_nn : ∀ b, 0 ≤ nu b := fun b => (apply_ketBra_self_posSemidef 𝒜 a).eigenvalues_nonneg b
  have hnu_sum : ∑ b : Fin dAOut, nu b = 1 := by
    have hUA' : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
    have h1 : (UAᴴ * 𝒜.apply (ketBra a a) * UA).trace = 1 := by
      rw [trace_unitary_conj UA _ hUA', 𝒜.apply_trace, ketBra_trace_self, ha]; simp
    rw [hdiagA] at h1
    have h2 : (Matrix.diagonal (fun b => (nu b : ℂ))).trace = ((∑ b : Fin dAOut, nu b : ℝ) : ℂ) := by
      simp [Matrix.trace, Matrix.diag]
    rw [h2] at h1
    exact Complex.ofReal_injective (by simpa using h1)
  unfold sldRatioAtBasis sldRatio
  simp only [hC_prod]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := dAOut) (n := dBOut))]
  conv_lhs =>
    arg 2; ext p1
    rw [← Equiv.sum_comp (finProdFinEquiv (m := dAOut) (n := dBOut))]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext b
    arg 2; ext i
    rw [Fintype.sum_prod_type]
  have hinner : ∀ (b : Fin dAOut) (i : Fin dBOut),
      ∑ c : Fin dAOut, ∑ j : Fin dBOut,
        (if 0 < lamProd (finProdFinEquiv (b, i)) + lamProd (finProdFinEquiv (c, j)) then
          Complex.normSq (kronMat (Matrix.diagonal (fun x => (nu x : ℂ)))
            (UBᴴ * ℬ.apply (ketBra z w) * UB) (finProdFinEquiv (b, i)) (finProdFinEquiv (c, j))) /
          (lamProd (finProdFinEquiv (b, i)) + lamProd (finProdFinEquiv (c, j))) else 0) =
      nu b * ∑ j : Fin dBOut,
        (if 0 < lam i + lam j then
          Complex.normSq ((UBᴴ * ℬ.apply (ketBra z w) * UB) i j) / (lam i + lam j) else 0) := by
    intro b i
    have hzero : ∀ c : Fin dAOut, c ≠ b →
        ∑ j : Fin dBOut,
          (if 0 < lamProd (finProdFinEquiv (b, i)) + lamProd (finProdFinEquiv (c, j)) then
            Complex.normSq (kronMat (Matrix.diagonal (fun x => (nu x : ℂ)))
              (UBᴴ * ℬ.apply (ketBra z w) * UB) (finProdFinEquiv (b, i)) (finProdFinEquiv (c, j))) /
            (lamProd (finProdFinEquiv (b, i)) + lamProd (finProdFinEquiv (c, j))) else 0) = 0 := by
      intro c hcb
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [kronMat, kronRect, hcb.symm]
    rw [Finset.sum_eq_single b (fun c _ hcb => hzero c hcb) (fun h => absurd (Finset.mem_univ b) h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Equiv.symm_apply_apply, Matrix.diagonal_apply, ↓reduceIte, lamProd,
      Complex.normSq_mul, Complex.normSq_ofReal]
    by_cases hnb : nu b = 0
    · simp [hnb]
    · have hnb_pos : 0 < nu b := lt_of_le_of_ne (hnu_nn b) (Ne.symm hnb)
      have hiff : 0 < nu b * lam i + nu b * lam j ↔ 0 < lam i + lam j := by
        rw [← mul_add]; exact mul_pos_iff_of_pos_left hnb_pos
      simp only [hiff]
      split_ifs with h
      · field_simp [ne_of_gt hnb_pos, ne_of_gt h]
      · simp
  simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, hnu_sum, one_mul]
  rfl

private theorem maxRatioAt_le_tensor {dAIn dAOut dBIn dBOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (ℬ : QuantumChannel dBIn dBOut)
    (a : Fin dAIn → ℂ) (w : Fin dBIn → ℂ) (ha : IsUnitVec a) (hw : IsUnitVec w) :
    maxRatioAt ℬ w ≤ maxRatioAt (𝒜.tensor ℬ) (kronVec a w) := by
  unfold maxRatioAt
  refine csSup_le ⟨sldRatio ℬ w w, w, hw, rfl⟩ ?_
  rintro r ⟨z, hz, rfl⟩
  rw [← sldRatio_tensor_same_first 𝒜 ℬ a w z ha]
  exact le_csSup (maxRatioAt_bddAbove (𝒜.tensor ℬ) (kronVec a w))
    ⟨kronVec a z, isUnitVec_kronVec ha hz, rfl⟩

/-! ### Abstract Endpoint Test Theorem (Section 6.3.1) -/

private noncomputable def endpointOpF {dAIn dAOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (a : Fin dAIn → ℂ) (x : ℝ) : Mat dAIn :=
  let hA := apply_ketBra_self_isHermitian 𝒜 a
  let UA : Mat dAOut := (hA.eigenvectorUnitary : Mat dAOut)
  let nu := hA.eigenvalues
  Matrix.of fun r s =>
    ∑ b : Fin dAOut, ∑ c : Fin dAOut,
      ((x / ((1 - x) * nu b + x * nu c) : ℝ) : ℂ) *
      star ((UAᴴ * 𝒜.apply (ketBra (Pi.single r 1) a) * UA) b c) *
      (UAᴴ * 𝒜.apply (ketBra (Pi.single s 1) a) * UA) b c

private noncomputable def endpointOpD {dAIn dAOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (a : Fin dAIn → ℂ) : Mat dAIn :=
  let hA := apply_ketBra_self_isHermitian 𝒜 a
  let UA : Mat dAOut := (hA.eigenvectorUnitary : Mat dAOut)
  let nu := hA.eigenvalues
  Matrix.of fun r s =>
    ∑ b : Fin dAOut, ∑ c : Fin dAOut,
      ((4 * nu b / (nu b + nu c) ^ 2 : ℝ) : ℂ) *
      star ((UAᴴ * 𝒜.apply (ketBra (Pi.single r 1) a) * UA) b c) *
      (UAᴴ * 𝒜.apply (ketBra (Pi.single s 1) a) * UA) b c

private theorem endpoint_quad_form {dAIn dAOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (a : Fin dAIn → ℂ) (w_wt : Fin dAOut → Fin dAOut → ℝ)
    (y : Fin dAIn → ℂ) :
    let hA := apply_ketBra_self_isHermitian 𝒜 a
    let UA : Mat dAOut := (hA.eigenvectorUnitary : Mat dAOut)
    let M : Mat dAIn := Matrix.of fun r s =>
      ∑ b : Fin dAOut, ∑ c : Fin dAOut,
        (w_wt b c : ℂ) *
        star ((UAᴴ * 𝒜.apply (ketBra (Pi.single r 1) a) * UA) b c) *
        (UAᴴ * 𝒜.apply (ketBra (Pi.single s 1) a) * UA) b c
    star y ⬝ᵥ (M *ᵥ y) =
      ((∑ b : Fin dAOut, ∑ c : Fin dAOut,
        w_wt b c * Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) : ℝ) : ℂ) := by
  set hA := apply_ketBra_self_isHermitian 𝒜 a
  set UA : Mat dAOut := (hA.eigenvectorUnitary : Mat dAOut)
  dsimp only
  have hlin : UAᴴ * 𝒜.apply (ketBra y a) * UA =
      ∑ s : Fin dAIn, y s • (UAᴴ * 𝒜.apply (ketBra (Pi.single s 1) a) * UA) := by
    have hy : ketBra y a = ∑ s : Fin dAIn, y s • ketBra (Pi.single s 1) a := by
      ext i j; simp [ketBra, Pi.single_apply, Matrix.sum_apply]
    rw [hy, QuantumChannel.apply_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [QuantumChannel.apply_smul, Matrix.mul_smul, Matrix.smul_mul]
  let A_s : Fin dAIn → Mat dAOut := fun s => UAᴴ * 𝒜.apply (ketBra (Pi.single s 1) a) * UA
  have hlin' : UAᴴ * 𝒜.apply (ketBra y a) * UA = ∑ s : Fin dAIn, y s • A_s s := hlin
  change ∑ r : Fin dAIn, star (y r) * ∑ s : Fin dAIn,
      (∑ b : Fin dAOut, ∑ c : Fin dAOut,
        (w_wt b c : ℂ) * star (A_s r b c) * A_s s b c) * y s =
    ((∑ b : Fin dAOut, ∑ c : Fin dAOut,
      w_wt b c * Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) : ℝ) : ℂ)
  rw [hlin', Complex.ofReal_sum]
  have hstep : ∀ b c : Fin dAOut,
      ((w_wt b c * Complex.normSq ((∑ s : Fin dAIn, y s • A_s s) b c) : ℝ) : ℂ) =
      ∑ r : Fin dAIn, ∑ s : Fin dAIn,
        star (y r) * ((w_wt b c : ℂ) * star (A_s r b c) * A_s s b c * y s) := by
    intro b c
    rw [Complex.ofReal_mul, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← Complex.mul_conj, ← Complex.star_def, star_sum, mul_comm (∑ s, _), Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [star_mul']; ring
  conv_rhs =>
    arg 2; ext b; rw [Complex.ofReal_sum]
    arg 2; ext c; rw [hstep b c]
  calc
    ∑ r : Fin dAIn, star (y r) * ∑ s : Fin dAIn,
        (∑ b : Fin dAOut, ∑ c : Fin dAOut,
          (w_wt b c : ℂ) * star (A_s r b c) * A_s s b c) * y s
      = ∑ r : Fin dAIn, ∑ s : Fin dAIn, ∑ b : Fin dAOut, ∑ c : Fin dAOut,
          star (y r) * ((w_wt b c : ℂ) * star (A_s r b c) * A_s s b c * y s) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ b : Fin dAOut, ∑ c : Fin dAOut, ∑ r : Fin dAIn, ∑ s : Fin dAIn,
          star (y r) * ((w_wt b c : ℂ) * star (A_s r b c) * A_s s b c * y s) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
        rw [Finset.sum_comm]

private theorem endpointOpF_quad_form {dAIn dAOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (a : Fin dAIn → ℂ) (x : ℝ) (y : Fin dAIn → ℂ) :
    let hA := apply_ketBra_self_isHermitian 𝒜 a
    let UA : Mat dAOut := (hA.eigenvectorUnitary : Mat dAOut)
    let nu := hA.eigenvalues
    (star y ⬝ᵥ (endpointOpF 𝒜 a x *ᵥ y)).re =
      ∑ b : Fin dAOut, ∑ c : Fin dAOut,
        (x / ((1 - x) * nu b + x * nu c)) *
          Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) := by
  dsimp only
  unfold endpointOpF
  dsimp only
  have h := endpoint_quad_form 𝒜 a
    (fun b c => x / ((1 - x) * (apply_ketBra_self_isHermitian 𝒜 a).eigenvalues b +
      x * (apply_ketBra_self_isHermitian 𝒜 a).eigenvalues c)) y
  dsimp only at h
  rw [h, Complex.ofReal_re]

private theorem endpointOpD_quad_form {dAIn dAOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (a : Fin dAIn → ℂ) (y : Fin dAIn → ℂ) :
    let hA := apply_ketBra_self_isHermitian 𝒜 a
    let UA : Mat dAOut := (hA.eigenvectorUnitary : Mat dAOut)
    let nu := hA.eigenvalues
    (star y ⬝ᵥ (endpointOpD 𝒜 a *ᵥ y)).re =
      ∑ b : Fin dAOut, ∑ c : Fin dAOut,
        (4 * nu b / (nu b + nu c) ^ 2) *
          Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) := by
  dsimp only
  unfold endpointOpD
  dsimp only
  have h := endpoint_quad_form 𝒜 a
    (fun b c => 4 * (apply_ketBra_self_isHermitian 𝒜 a).eigenvalues b /
      ((apply_ketBra_self_isHermitian 𝒜 a).eigenvalues b +
        (apply_ketBra_self_isHermitian 𝒜 a).eigenvalues c) ^ 2) y
  dsimp only at h
  rw [h, Complex.ofReal_re]

private theorem unitary_normSq_eq {d : ℕ} (U : Mat d) (hU : U * Uᴴ = 1) (y : Fin d → ℂ) :
    normSq y = ∑ r : Fin d, Complex.normSq (∑ s : Fin d, star (U s r) * y s) := by
  have h1 : (∑ r : Fin d, (Complex.normSq (∑ s : Fin d, star (U s r) * y s) : ℂ)) =
      ((normSq y : ℝ) : ℂ) := by
    have hterm : ∀ r : Fin d,
        (Complex.normSq (∑ s : Fin d, star (U s r) * y s) : ℂ) =
        ∑ s₁ : Fin d, ∑ s₂ : Fin d, star (y s₁) * U s₁ r * star (U s₂ r) * y s₂ := by
      intro r
      rw [← Complex.mul_conj, ← Complex.star_def, star_sum, mul_comm (∑ s, _), Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [star_mul', star_star]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    calc
      ∑ s₁ : Fin d, ∑ r : Fin d, ∑ s₂ : Fin d, star (y s₁) * U s₁ r * star (U s₂ r) * y s₂
        = ∑ s₁ : Fin d, ∑ s₂ : Fin d, star (y s₁) * (∑ r : Fin d, U s₁ r * star (U s₂ r)) * y s₂ := by
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₂ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_; ring
      _ = ∑ s₁ : Fin d, ∑ s₂ : Fin d, star (y s₁) * (1 : Mat d) s₁ s₂ * y s₂ := by
          refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
          have h := congrArg (fun M => M s₁ s₂) hU
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
          rw [h]
      _ = ∑ s₁ : Fin d, star (y s₁) * y s₁ := by
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          simp [Matrix.one_apply]
      _ = ((normSq y : ℝ) : ℂ) := by
          unfold normSq
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
  rw [← Complex.ofReal_sum] at h1
  exact (Complex.ofReal_injective h1).symm

private theorem hermitian_quad_diag_eq {d : ℕ} (M U : Mat d) (β : Fin d → ℝ)
    (hU : U * Uᴴ = 1) (hdiag : Uᴴ * M * U = Matrix.diagonal (fun r => (β r : ℂ)))
    (y : Fin d → ℂ) :
    (star y ⬝ᵥ (M *ᵥ y)).re =
      ∑ r : Fin d, β r * Complex.normSq (∑ s : Fin d, star (U s r) * y s) := by
  have hM : M = U * Matrix.diagonal (fun r => (β r : ℂ)) * Uᴴ := by
    calc
      M = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * M * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun r => (β r : ℂ)) * Uᴴ := by rw [hdiag]
  have hval : star y ⬝ᵥ (M *ᵥ y) =
      ((∑ r : Fin d, β r * Complex.normSq (∑ s : Fin d, star (U s r) * y s) : ℝ) : ℂ) := by
    rw [hM, Complex.ofReal_sum]
    have hterm : ∀ r : Fin d,
        ((β r * Complex.normSq (∑ s : Fin d, star (U s r) * y s) : ℝ) : ℂ) =
        ∑ s₁ : Fin d, ∑ s₂ : Fin d, star (y s₁) * (U s₁ r * (β r : ℂ) * star (U s₂ r)) * y s₂ := by
      intro r
      rw [Complex.ofReal_mul, ← Complex.mul_conj, ← Complex.star_def, star_sum,
        mul_comm (∑ s, _), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [star_mul', star_star]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hUD_mul : ∀ s₁ r, (U * Matrix.diagonal (fun r => (β r : ℂ))) s₁ r = U s₁ r * (β r : ℂ) := by
      intro s₁ r; simp [Matrix.mul_diagonal]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.mul_apply, hUD_mul,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_; ring
  rw [hval, Complex.ofReal_re]

private theorem maxRatioAt_tensor_le_of_endpoints {dAIn dAOut dBIn dBOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (ℬ : QuantumChannel dBIn dBOut)
    (a : Fin dAIn → ℂ) (w : Fin dBIn → ℂ)
    (ha : IsUnitVec a) (ha_pd : (𝒜.apply (ketBra a a)).PosDef) (hw : IsUnitVec w)
    (hEndHalf : ∀ y : Fin dAIn → ℂ, (star y ⬝ᵥ (endpointOpF 𝒜 a (1 / 2) *ᵥ y)).re ≤ normSq y / 2)
    (hEndOne : ∀ y : Fin dAIn → ℂ,
      (star y ⬝ᵥ (endpointOpF 𝒜 a 1 *ᵥ y)).re ≤
        (star y ⬝ᵥ (endpointOpF 𝒜 a (1 / 2) *ᵥ y)).re +
        (star y ⬝ᵥ (endpointOpD 𝒜 a *ᵥ y)).re / 2) :
    maxRatioAt (𝒜.tensor ℬ) (kronVec a w) ≤ maxRatioAt ℬ w := by
  set hA := apply_ketBra_self_isHermitian 𝒜 a
  set hB := apply_ketBra_self_isHermitian ℬ w
  set UA : Mat dAOut := (hA.eigenvectorUnitary : Mat dAOut)
  set UB : Mat dBOut := (hB.eigenvectorUnitary : Mat dBOut)
  set nu := hA.eigenvalues
  set lam := hB.eigenvalues
  have hnu_pos : ∀ b, 0 < nu b := fun b => ha_pd.eigenvalues_pos b
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => (apply_ketBra_self_posSemidef ℬ w).eigenvalues_nonneg i
  have hUA : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  have hUB : UBᴴ * UB = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.prop
  -- Step 1: F(x) ≤ (I - D)/2 + x D for all x ∈ [0, 1] and all y : Fin dAIn → ℂ
  have hF_le_aff : ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → ∀ (y : Fin dAIn → ℂ),
      (star y ⬝ᵥ (endpointOpF 𝒜 a x *ᵥ y)).re ≤
        (normSq y - (star y ⬝ᵥ (endpointOpD 𝒜 a *ᵥ y)).re) / 2 +
        x * (star y ⬝ᵥ (endpointOpD 𝒜 a *ᵥ y)).re := by
    intro x hx0 hx1 y
    have h1 : (star y ⬝ᵥ (endpointOpF 𝒜 a (1 / 2) *ᵥ y)).re +
        (x - 1 / 2) * (star y ⬝ᵥ (endpointOpD 𝒜 a *ᵥ y)).re -
        (star y ⬝ᵥ (endpointOpF 𝒜 a x *ᵥ y)).re =
        (x - 1 / 2) ^ 2 * ∑ b : Fin dAOut, ∑ c : Fin dAOut,
          (4 * nu b * (nu c - nu b) / ((nu b + nu c) ^ 2 * ((1 - x) * nu b + x * nu c))) *
            Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) := by
      rw [endpointOpF_quad_form, endpointOpF_quad_form, endpointOpD_quad_form]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hgap := (scalar_tangent_gap (nu b) (nu c) (hnu_pos b) (hnu_pos c)).1 x hx0 hx1
      dsimp only at hgap
      linear_combination (Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c)) * hgap
    have h2 : (star y ⬝ᵥ (endpointOpF 𝒜 a (1 / 2) *ᵥ y)).re +
        (1 / 2 : ℝ) * (star y ⬝ᵥ (endpointOpD 𝒜 a *ᵥ y)).re -
        (star y ⬝ᵥ (endpointOpF 𝒜 a 1 *ᵥ y)).re =
        (1 / 4 : ℝ) * ∑ b : Fin dAOut, ∑ c : Fin dAOut,
          (4 * nu b * (nu c - nu b) / ((nu b + nu c) ^ 2 * ((1 - 1) * nu b + 1 * nu c))) *
            Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) := by
      rw [endpointOpF_quad_form, endpointOpF_quad_form, endpointOpD_quad_form]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hgap := (scalar_tangent_gap (nu b) (nu c) (hnu_pos b) (hnu_pos c)).1 1 (by norm_num) le_rfl
      dsimp only at hgap
      norm_num at hgap
      linear_combination (Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c)) * hgap
    have hanti : ∑ b : Fin dAOut, ∑ c : Fin dAOut,
          (4 * nu b * (nu c - nu b) / ((nu b + nu c) ^ 2 * ((1 - 1) * nu b + 1 * nu c))) *
            Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) ≤
        ∑ b : Fin dAOut, ∑ c : Fin dAOut,
          (4 * nu b * (nu c - nu b) / ((nu b + nu c) ^ 2 * ((1 - x) * nu b + x * nu c))) *
            Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) := by
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
      have ha' := (scalar_tangent_gap (nu b) (nu c) (hnu_pos b) (hnu_pos c)).2
        ⟨hx0, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1
      exact mul_le_mul_of_nonneg_right ha' (Complex.normSq_nonneg _)
    have h2_nn : 0 ≤ ∑ b : Fin dAOut, ∑ c : Fin dAOut,
        (4 * nu b * (nu c - nu b) / ((nu b + nu c) ^ 2 * ((1 - 1) * nu b + 1 * nu c))) *
          Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) := by
      linarith [hEndOne y, h2]
    have h1_nn : 0 ≤ (star y ⬝ᵥ (endpointOpF 𝒜 a (1 / 2) *ᵥ y)).re +
        (x - 1 / 2) * (star y ⬝ᵥ (endpointOpD 𝒜 a *ᵥ y)).re -
        (star y ⬝ᵥ (endpointOpF 𝒜 a x *ᵥ y)).re := by
      rw [h1]; exact mul_nonneg (sq_nonneg _) (le_trans h2_nn hanti)
    linarith [hEndHalf y]
  -- Step 2: 0 ≤ D ≤ I (eigenvalues of D lie in [0, 1])
  have hD_herm : (endpointOpD 𝒜 a).IsHermitian := by
    ext r s
    simp only [endpointOpD, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have hD_bounds : ∀ y : Fin dAIn → ℂ,
      0 ≤ (star y ⬝ᵥ (endpointOpD 𝒜 a *ᵥ y)).re ∧
      (star y ⬝ᵥ (endpointOpD 𝒜 a *ᵥ y)).re ≤ normSq y := by
    intro y
    rw [endpointOpD_quad_form]
    change 0 ≤ ∑ b : Fin dAOut, ∑ c : Fin dAOut,
        4 * nu b / (nu b + nu c) ^ 2 * Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) ∧
      (∑ b : Fin dAOut, ∑ c : Fin dAOut,
        4 * nu b / (nu b + nu c) ^ 2 * Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c)) ≤
      normSq y
    constructor
    · refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
      have hb := hnu_pos b; have hc := hnu_pos c
      exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (Complex.normSq_nonneg _)
    · refine le_trans ?_ (schur_trace_bound 𝒜 a y).2
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
      change _ ≤ if 0 < nu c then Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) / nu c else 0
      simp only [hnu_pos c, ↓reduceIte]
      have hwt : 4 * nu b / (nu b + nu c) ^ 2 ≤ 1 / nu c := by
        rw [div_le_div_iff₀ (by have := hnu_pos b; have := hnu_pos c; positivity) (hnu_pos c)]
        nlinarith [sq_nonneg (nu b - nu c)]
      have hmul : 4 * nu b / (nu b + nu c) ^ 2 *
          Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) ≤
          (1 / nu c) * Complex.normSq ((UAᴴ * 𝒜.apply (ketBra y a) * UA) b c) :=
        mul_le_mul_of_nonneg_right hwt (Complex.normSq_nonneg _)
      rwa [one_div_mul_eq_div] at hmul
  -- Diagonalize D in orthonormal eigenbasis UD with eigenvalues β_r ∈ [0, 1]
  set UD : Mat dAIn := (hD_herm.eigenvectorUnitary : Mat dAIn)
  set β := hD_herm.eigenvalues
  have hUD_left : UDᴴ * UD = 1 := Matrix.mem_unitaryGroup_iff'.mp hD_herm.eigenvectorUnitary.prop
  have hUD_right : UD * UDᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD_herm.eigenvectorUnitary.prop
  have hUD_diag : UDᴴ * endpointOpD 𝒜 a * UD = Matrix.diagonal (fun r => (β r : ℂ)) :=
    isHermitian_spectral_diag hD_herm
  have hβ_bounds : ∀ r : Fin dAIn, 0 ≤ β r ∧ β r ≤ 1 := by
    intro r
    let hr : Fin dAIn → ℂ := fun s => UD s r
    have hhr_unit : normSq hr = 1 := by
      have h := congrArg (fun M => (M r r).re) hUD_left
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Complex.one_re, Complex.re_sum] at h
      unfold normSq hr
      rw [← h]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hhr_val : (star hr ⬝ᵥ (endpointOpD 𝒜 a *ᵥ hr)).re = β r := by
      have h := congrArg (fun M => (M r r).re) hUD_diag
      simp only [Matrix.diagonal_apply, ↓reduceIte, Complex.ofReal_re] at h
      rw [← h]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, hr, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_; ring
    have hb := hD_bounds hr
    rw [hhr_val, hhr_unit] at hb
    exact hb
  -- Step 3: Prove sldRatio (𝒜.tensor ℬ) (kronVec a w) v ≤ maxRatioAt ℬ w for every unit v
  have hU_left : (kronMat UA UB)ᴴ * kronMat UA UB = 1 := by
    unfold kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul, hUA, hUB,
      QuantumChannel.kronRect_one]
  have hdiagA : UAᴴ * 𝒜.apply (ketBra a a) * UA = Matrix.diagonal (fun b => (nu b : ℂ)) :=
    isHermitian_spectral_diag hA
  have hdiagB : UBᴴ * ℬ.apply (ketBra w w) * UB = Matrix.diagonal (fun i => (lam i : ℂ)) :=
    isHermitian_spectral_diag hB
  let lamProd : Fin (dAOut * dBOut) → ℝ := fun idx =>
    let p := finProdFinEquiv.symm idx; nu p.1 * lam p.2
  have hdiag_prod :
      (kronMat UA UB)ᴴ * (𝒜.tensor ℬ).apply (ketBra (kronVec a w) (kronVec a w)) *
        kronMat UA UB = Matrix.diagonal (fun idx => (lamProd idx : ℂ)) := by
    rw [kronVec_ketBra, QuantumChannel.apply_tensor_kronMat]
    unfold kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul,
      QuantumChannel.kronRect_mul, hdiagA, hdiagB]
    ext r c
    rcases (finProdFinEquiv (m := dAOut) (n := dBOut)).surjective r with ⟨⟨r₁, r₂⟩, rfl⟩
    rcases (finProdFinEquiv (m := dAOut) (n := dBOut)).surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
    simp only [kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply,
      Matrix.diagonal_apply, lamProd]
    by_cases hrc : finProdFinEquiv (r₁, r₂) = finProdFinEquiv (c₁, c₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective hrc)
      simp [Complex.ofReal_mul]
    · simp only [hrc, ↓reduceIte]
      by_cases h1 : r₁ = c₁
      · subst h1; have h2 : r₂ ≠ c₂ := fun h => hrc (by rw [h]); simp [h2]
      · simp [h1]
  have hM_ge_half : (1 / 2 : ℝ) ≤ maxRatioAt ℬ w := half_le_maxRatioAt ℬ w hw
  change sSup { r : ℝ | ∃ v : Fin (dAIn * dBIn) → ℂ, IsUnitVec v ∧
      r = sldRatio (𝒜.tensor ℬ) (kronVec a w) v } ≤ maxRatioAt ℬ w
  refine csSup_le ⟨sldRatio (𝒜.tensor ℬ) (kronVec a w) (kronVec a w),
    kronVec a w, isUnitVec_kronVec ha hw, rfl⟩ ?_
  rintro val ⟨v, hv, rfl⟩
  let z : Fin dAIn → (Fin dBIn → ℂ) := fun s t => v (finProdFinEquiv (s, t))
  have hkb_v : ketBra v (kronVec a w) =
      ∑ s : Fin dAIn, kronMat (ketBra (Pi.single s 1) a) (ketBra (z s) w) := by
    ext r c
    rcases (finProdFinEquiv (m := dAIn) (n := dBIn)).surjective r with ⟨⟨r₁, r₂⟩, rfl⟩
    rcases (finProdFinEquiv (m := dAIn) (n := dBIn)).surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
    simp only [ketBra, kronVec, kronMat, kronRect, Matrix.of_apply, Matrix.sum_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply, Pi.single_apply,
      z, star_mul']
    rw [Finset.sum_eq_single r₁]
    · simp; ring
    · intro s _ hs; simp [hs.symm]
    · intro h; exact absurd (Finset.mem_univ r₁) h
  let C_A : Fin dAIn → Mat dAOut := fun s => UAᴴ * 𝒜.apply (ketBra (Pi.single s 1) a) * UA
  let C_B : Fin dAIn → Mat dBOut := fun s => UBᴴ * ℬ.apply (ketBra (z s) w) * UB
  have hC_prod :
      (kronMat UA UB)ᴴ * (𝒜.tensor ℬ).apply (ketBra v (kronVec a w)) * kronMat UA UB =
      ∑ s : Fin dAIn, kronMat (C_A s) (C_B s) := by
    rw [hkb_v, QuantumChannel.apply_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [QuantumChannel.apply_tensor_kronMat]
    unfold kronMat C_A C_B
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul,
      QuantumChannel.kronRect_mul]
  let y : Fin dBOut → Fin dBOut → (Fin dAIn → ℂ) :=
    fun i j s => C_B s i j / (Real.sqrt (lam j) : ℂ)
  -- Express sldRatio (𝒜.tensor ℬ) (kronVec a w) v as sum over (i, j : lam j > 0) of ⟨y i j, F(x) y i j⟩
  have hbasis := ratioTest_facts.2.2.2.2.1 (𝒜.tensor ℬ) (kronVec a w) v
    (kronMat UA UB) lamProd hU_left hdiag_prod
  have hsld_eq : sldRatio (𝒜.tensor ℬ) (kronVec a w) v =
      ∑ i : Fin dBOut, ∑ j : Fin dBOut,
        if 0 < lam j then
          (star (y i j) ⬝ᵥ (endpointOpF 𝒜 a (lam j / (lam i + lam j)) *ᵥ y i j)).re
        else 0 := by
    rw [← hbasis]
    unfold sldRatioAtBasis
    simp only [hC_prod]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := dAOut) (n := dBOut))]
    conv_lhs =>
      arg 2; ext p1
      rw [← Equiv.sum_comp (finProdFinEquiv (m := dAOut) (n := dBOut))]
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext b; arg 2; ext i
      rw [Fintype.sum_prod_type]
    -- Reorder ∑ b, ∑ i, ∑ c, ∑ j to ∑ i, ∑ j, ∑ b, ∑ c
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlj : 0 < lam j
    · simp only [hlj, ↓reduceIte]
      have hlj_ne : lam j ≠ 0 := ne_of_gt hlj
      have hsum_ij_pos : 0 < lam i + lam j := add_pos_of_nonneg_of_pos (hlam_nn i) hlj
      rw [endpointOpF_quad_form]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      have hdenom_pos : 0 < nu b * lam i + nu c * lam j :=
        add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt (hnu_pos b)) (hlam_nn i))
          (mul_pos (hnu_pos c) hlj)
      have hlp : lamProd (finProdFinEquiv (b, i)) + lamProd (finProdFinEquiv (c, j)) =
          nu b * lam i + nu c * lam j := by
        dsimp only [lamProd]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rw [hlp]
      simp only [hdenom_pos, ↓reduceIte]
      have hlin_y : (UAᴴ * 𝒜.apply (ketBra (y i j) a) * UA) b c =
          (∑ s : Fin dAIn, C_A s b c * C_B s i j) / (Real.sqrt (lam j) : ℂ) := by
        have hy_kb : ketBra (y i j) a = ∑ s : Fin dAIn, (y i j s) • ketBra (Pi.single s 1) a := by
          ext r' c'; simp [ketBra, Pi.single_apply, Matrix.sum_apply]
        rw [hy_kb, QuantumChannel.apply_sum, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.sum_apply, Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [QuantumChannel.apply_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
          smul_eq_mul]
        simp only [y, C_A]; ring
      have hentry : (∑ s : Fin dAIn, kronMat (C_A s) (C_B s))
          (finProdFinEquiv (b, i)) (finProdFinEquiv (c, j)) =
          ∑ s : Fin dAIn, C_A s b c * C_B s i j := by
        simp [Matrix.sum_apply, kronMat, kronRect]
      rw [hentry]
      change Complex.normSq (∑ s : Fin dAIn, C_A s b c * C_B s i j) / (nu b * lam i + nu c * lam j) =
        (lam j / (lam i + lam j)) /
          ((1 - lam j / (lam i + lam j)) * nu b + (lam j / (lam i + lam j)) * nu c) *
        Complex.normSq ((UAᴴ * 𝒜.apply (ketBra (y i j) a) * UA) b c)
      rw [hlin_y, Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (le_of_lt hlj)]
      have hwt_eq : (lam j / (lam i + lam j)) /
          ((1 - lam j / (lam i + lam j)) * nu b + (lam j / (lam i + lam j)) * nu c) *
          (Complex.normSq (∑ s : Fin dAIn, C_A s b c * C_B s i j) / lam j) =
          Complex.normSq (∑ s : Fin dAIn, C_A s b c * C_B s i j) /
          (nu b * lam i + nu c * lam j) := by
        have h1 : (1 - lam j / (lam i + lam j)) * nu b + (lam j / (lam i + lam j)) * nu c =
            (nu b * lam i + nu c * lam j) / (lam i + lam j) := by
          field_simp [ne_of_gt hsum_ij_pos]; ring
        rw [h1]
        field_simp [ne_of_gt hsum_ij_pos, hlj_ne, ne_of_gt hdenom_pos]
      exact hwt_eq.symm
    · simp only [hlj, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      have hCB0 : ∀ s : Fin dAIn, C_B s i j = 0 :=
        fun s => (schur_trace_bound ℬ w (z s)).1 i j (not_lt.mp hlj)
      have hentry0 : (∑ s : Fin dAIn, kronMat (C_A s) (C_B s))
          (finProdFinEquiv (b, i)) (finProdFinEquiv (c, j)) = 0 := by
        simp only [Matrix.sum_apply, kronMat, kronRect, Matrix.submatrix_apply,
          Matrix.kroneckerMap_apply, Equiv.symm_apply_apply]
        refine Finset.sum_eq_zero fun s _ => by simp [hCB0 s]
      simp [hentry0]
  -- Apply hF_le_aff and expand in eigenbasis UD of D
  let u : Fin dAIn → (Fin dBIn → ℂ) := fun r => ∑ s : Fin dAIn, star (UD s r) • z s
  have hu_CB : ∀ (r : Fin dAIn) (i j : Fin dBOut),
      (UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j = ∑ s : Fin dAIn, star (UD s r) * C_B s i j := by
    intro r i j
    have hkb : ketBra (u r) w = ∑ s : Fin dAIn, star (UD s r) • ketBra (z s) w := by
      ext r' c'
      simp only [ketBra, u, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hkb, QuantumChannel.apply_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [QuantumChannel.apply_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have hstep1 : sldRatio (𝒜.tensor ℬ) (kronVec a w) v ≤
      ∑ r : Fin dAIn,
        (((1 - β r) / 2) * (∑ i : Fin dBOut, ∑ j : Fin dBOut,
            if 0 < lam j then Complex.normSq ((UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j) / lam j else 0) +
         β r * (∑ i : Fin dBOut, ∑ j : Fin dBOut,
            if 0 < lam j then Complex.normSq ((UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j) / (lam i + lam j) else 0)) := by
    rw [hsld_eq]
    have hle_ij : ∑ i : Fin dBOut, ∑ j : Fin dBOut,
          (if 0 < lam j then
            (star (y i j) ⬝ᵥ (endpointOpF 𝒜 a (lam j / (lam i + lam j)) *ᵥ y i j)).re else 0) ≤
        ∑ i : Fin dBOut, ∑ j : Fin dBOut, ∑ r : Fin dAIn,
          (if 0 < lam j then
            ((1 - β r) / 2) * (Complex.normSq ((UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j) / lam j) +
            β r * (Complex.normSq ((UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j) / (lam i + lam j))
          else 0) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hlj : 0 < lam j
      · simp only [hlj, ↓reduceIte]
        have hx0 : 0 ≤ lam j / (lam i + lam j) :=
          div_nonneg (le_of_lt hlj) (le_of_lt (add_pos_of_nonneg_of_pos (hlam_nn i) hlj))
        have hx1 : lam j / (lam i + lam j) ≤ 1 :=
          (div_le_one (add_pos_of_nonneg_of_pos (hlam_nn i) hlj)).mpr (by linarith [hlam_nn i])
        refine le_trans (hF_le_aff (lam j / (lam i + lam j)) hx0 hx1 (y i j)) ?_
        rw [unitary_normSq_eq UD hUD_right (y i j),
          hermitian_quad_diag_eq (endpointOpD 𝒜 a) UD β hUD_right hUD_diag (y i j)]
        have hrw : (∑ r : Fin dAIn, Complex.normSq (∑ s : Fin dAIn, star (UD s r) * y i j s) -
            ∑ r : Fin dAIn, β r * Complex.normSq (∑ s : Fin dAIn, star (UD s r) * y i j s)) / 2 +
            lam j / (lam i + lam j) *
            ∑ r : Fin dAIn, β r * Complex.normSq (∑ s : Fin dAIn, star (UD s r) * y i j s) =
            ∑ r : Fin dAIn,
              (((1 - β r) / 2) * Complex.normSq (∑ s : Fin dAIn, star (UD s r) * y i j s) +
               β r * (lam j / (lam i + lam j) * Complex.normSq (∑ s : Fin dAIn, star (UD s r) * y i j s))) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hrw]
        refine le_of_eq (Finset.sum_congr rfl fun r _ => ?_)
        have hcoeff : ∑ s : Fin dAIn, star (UD s r) * y i j s =
            (UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j / (Real.sqrt (lam j) : ℂ) := by
          rw [hu_CB r i j, Finset.sum_div]
          refine Finset.sum_congr rfl fun s _ => by simp only [y]; ring
        rw [hcoeff, Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (le_of_lt hlj)]
        have hlj_ne : lam j ≠ 0 := ne_of_gt hlj
        have hsum_ne : lam i + lam j ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (hlam_nn i) hlj)
        have hdiv : lam j / (lam i + lam j) *
            (Complex.normSq ((UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j) / lam j) =
            Complex.normSq ((UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j) / (lam i + lam j) := by
          field_simp [hlj_ne, hsum_ne]
        rw [hdiv]
      · simp [hlj]
    refine le_trans hle_ij (le_of_eq ?_)
    -- Swap ∑ i, ∑ j, ∑ r to ∑ r, ∑ i, ∑ j
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hstep2 : ∀ r : Fin dAIn,
      (((1 - β r) / 2) * (∑ i : Fin dBOut, ∑ j : Fin dBOut,
          if 0 < lam j then Complex.normSq ((UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j) / lam j else 0) +
       β r * (∑ i : Fin dBOut, ∑ j : Fin dBOut,
          if 0 < lam j then Complex.normSq ((UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j) / (lam i + lam j) else 0)) ≤
      maxRatioAt ℬ w * normSq (u r) := by
    intro r
    have hschur := (schur_trace_bound ℬ w (u r)).2
    have hsld_r : (∑ i : Fin dBOut, ∑ j : Fin dBOut,
        if 0 < lam j then Complex.normSq ((UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j) / (lam i + lam j) else 0) =
        sldRatio ℬ w (u r) := by
      unfold sldRatio sldRatioAtBasis
      change _ = ∑ i : Fin dBOut, ∑ j : Fin dBOut,
        if 0 < lam i + lam j then Complex.normSq ((UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j) / (lam i + lam j) else 0
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hlj : 0 < lam j
      · have hij := add_pos_of_nonneg_of_pos (hlam_nn i) hlj
        simp only [hlj, hij, ↓reduceIte]
      · simp only [hlj, ↓reduceIte]
        split_ifs with hij
        · rw [(schur_trace_bound ℬ w (u r)).1 i j (not_lt.mp hlj), Complex.normSq_zero, zero_div]
        · rfl
    have hM_r := sldRatio_le_maxRatioAt_mul_normSq ℬ w (u r) hw
    have hβ0 : 0 ≤ β r := (hβ_bounds r).1
    have hβ1 : 0 ≤ (1 - β r) / 2 := by linarith [(hβ_bounds r).2]
    have h1 : ((1 - β r) / 2) * (∑ i : Fin dBOut, ∑ j : Fin dBOut,
          if 0 < lam j then Complex.normSq ((UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j) / lam j else 0) ≤
        ((1 - β r) / 2) * normSq (u r) :=
      mul_le_mul_of_nonneg_left hschur hβ1
    have h2 : β r * (∑ i : Fin dBOut, ∑ j : Fin dBOut,
          if 0 < lam j then Complex.normSq ((UBᴴ * ℬ.apply (ketBra (u r) w) * UB) i j) / (lam i + lam j) else 0) ≤
        β r * (maxRatioAt ℬ w * normSq (u r)) := by
      rw [hsld_r]; exact mul_le_mul_of_nonneg_left hM_r hβ0
    have hnorm_nn : 0 ≤ normSq (u r) := Finset.sum_nonneg fun t _ => Complex.normSq_nonneg _
    have h3 : (1 - β r) / 2 + β r * maxRatioAt ℬ w ≤ maxRatioAt ℬ w := by
      have : 0 ≤ (1 - β r) * (maxRatioAt ℬ w - 1 / 2) :=
        mul_nonneg (by linarith [(hβ_bounds r).2]) (by linarith [hM_ge_half])
      linarith
    have h4 : ((1 - β r) / 2 + β r * maxRatioAt ℬ w) * normSq (u r) ≤ maxRatioAt ℬ w * normSq (u r) :=
      mul_le_mul_of_nonneg_right h3 hnorm_nn
    rw [add_mul, mul_assoc] at h4
    linarith
  have hparseval : ∑ r : Fin dAIn, normSq (u r) = 1 := by
    unfold normSq
    rw [Finset.sum_comm]
    have ht_eq : ∀ t : Fin dBIn,
        ∑ r : Fin dAIn, Complex.normSq (u r t) = ∑ s : Fin dAIn, Complex.normSq (z s t) := by
      intro t
      have hU_t : ∑ s : Fin dAIn, Complex.normSq (z s t) =
          ∑ r : Fin dAIn, Complex.normSq (∑ s : Fin dAIn, star (UD s r) * z s t) :=
        unitary_normSq_eq UD hUD_right (fun s => z s t)
      rw [hU_t]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [ht_eq]
    rw [Finset.sum_comm]
    have hv1 : normSq v = 1 := hv
    unfold normSq at hv1
    rw [← Equiv.sum_comp (finProdFinEquiv (m := dAIn) (n := dBIn)), Fintype.sum_prod_type] at hv1
    simpa [z] using hv1
  calc
    sldRatio (𝒜.tensor ℬ) (kronVec a w) v
      ≤ ∑ r : Fin dAIn, maxRatioAt ℬ w * normSq (u r) :=
        le_trans hstep1 (Finset.sum_le_sum fun r _ => hstep2 r)
    _ = maxRatioAt ℬ w * ∑ r : Fin dAIn, normSq (u r) := by rw [← Finset.mul_sum]
    _ = maxRatioAt ℬ w := by rw [hparseval, mul_one]

/-! ### Basis-free trace formulas for `endpointOpF` and `endpointOpD` -/

private theorem endpointOpF_half_eq_trace {dAIn dAOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (a y : Fin dAIn → ℂ) (X : Mat dAOut)
    (ha_pd : (𝒜.apply (ketBra a a)).PosDef)
    (hsylv : 𝒜.apply (ketBra a a) * X + X * 𝒜.apply (ketBra a a) = 𝒜.apply (ketBra y a)) :
    (star y ⬝ᵥ (endpointOpF 𝒜 a (1 / 2) *ᵥ y)).re =
      (Xᴴ * 𝒜.apply (ketBra y a)).trace.re := by
  set hA := apply_ketBra_self_isHermitian 𝒜 a
  set UA : Mat dAOut := (hA.eigenvectorUnitary : Mat dAOut)
  set nu := hA.eigenvalues
  have hnu_pos : ∀ b, 0 < nu b := fun b => ha_pd.eigenvalues_pos b
  have hdiag : UAᴴ * 𝒜.apply (ketBra a a) * UA = Matrix.diagonal (fun b => (nu b : ℂ)) :=
    isHermitian_spectral_diag hA
  have hUA_left : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  have hUA_right : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  set X' := UAᴴ * X * UA
  set C' := UAᴴ * 𝒜.apply (ketBra y a) * UA
  have hsylv' : Matrix.diagonal (fun b => (nu b : ℂ)) * X' +
      X' * Matrix.diagonal (fun b => (nu b : ℂ)) = C' := by
    rw [← hdiag]
    calc
      UAᴴ * 𝒜.apply (ketBra a a) * UA * (UAᴴ * X * UA) +
          (UAᴴ * X * UA) * (UAᴴ * 𝒜.apply (ketBra a a) * UA)
        = UAᴴ * 𝒜.apply (ketBra a a) * (UA * UAᴴ) * X * UA +
          UAᴴ * X * (UA * UAᴴ) * 𝒜.apply (ketBra a a) * UA := by simp only [Matrix.mul_assoc]
      _ = UAᴴ * (𝒜.apply (ketBra a a) * X + X * 𝒜.apply (ketBra a a)) * UA := by
          rw [hUA_right, Matrix.mul_one, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
      _ = C' := by rw [hsylv]
  have hX'_entry : ∀ b c : Fin dAOut, X' b c = C' b c / ((nu b + nu c : ℝ) : ℂ) := by
    intro b c
    have h := congrArg (fun M => M b c) hsylv'
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hne : ((nu b + nu c : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos (hnu_pos b) (hnu_pos c)))
    rw [eq_div_iff hne]
    push_cast; linear_combination h
  have htr : (Xᴴ * 𝒜.apply (ketBra y a)).trace = (X'ᴴ * C').trace := by
    have h1 : X'ᴴ * C' = UAᴴ * (Xᴴ * 𝒜.apply (ketBra y a)) * UA := by
      simp only [X', C', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc
        UAᴴ * (Xᴴ * (UA * (UAᴴ * (𝒜.apply (ketBra y a) * UA))))
          = UAᴴ * (Xᴴ * ((UA * UAᴴ) * (𝒜.apply (ketBra y a) * UA))) := by
            simp only [Matrix.mul_assoc]
        _ = UAᴴ * (Xᴴ * (𝒜.apply (ketBra y a) * UA)) := by rw [hUA_right, Matrix.one_mul]
    rw [h1, trace_unitary_conj UA _ hUA_right]
  rw [endpointOpF_quad_form]
  rw [htr, trace_mul_eq_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_apply, hX'_entry b c, star_div₀, Complex.star_def, Complex.conj_ofReal]
  have hmul : (starRingEnd ℂ) (C' b c) / ((nu b + nu c : ℝ) : ℂ) * C' b c =
      ((Complex.normSq (C' b c) / (nu b + nu c) : ℝ) : ℂ) := by
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.ofReal_div]
  rw [hmul, Complex.ofReal_re]
  change (1 / 2 : ℝ) / ((1 - 1 / 2) * nu b + (1 / 2) * nu c) * Complex.normSq (C' b c) =
    Complex.normSq (C' b c) / (nu b + nu c)
  have hne : nu b + nu c ≠ 0 := ne_of_gt (add_pos (hnu_pos b) (hnu_pos c))
  have hwt : (1 / 2 : ℝ) / ((1 - 1 / 2) * nu b + (1 / 2) * nu c) = 1 / (nu b + nu c) := by
    have h2 : (1 - 1 / 2 : ℝ) * nu b + (1 / 2) * nu c = (nu b + nu c) / 2 := by ring
    rw [h2]; field_simp [hne]
  rw [hwt, one_div_mul_eq_div]

private theorem endpointOpD_eq_trace {dAIn dAOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (a y : Fin dAIn → ℂ) (X : Mat dAOut)
    (ha_pd : (𝒜.apply (ketBra a a)).PosDef)
    (hsylv : 𝒜.apply (ketBra a a) * X + X * 𝒜.apply (ketBra a a) = 𝒜.apply (ketBra y a)) :
    (star y ⬝ᵥ (endpointOpD 𝒜 a *ᵥ y)).re =
      4 * (Xᴴ * 𝒜.apply (ketBra a a) * X).trace.re := by
  set hA := apply_ketBra_self_isHermitian 𝒜 a
  set UA : Mat dAOut := (hA.eigenvectorUnitary : Mat dAOut)
  set nu := hA.eigenvalues
  have hnu_pos : ∀ b, 0 < nu b := fun b => ha_pd.eigenvalues_pos b
  have hdiag : UAᴴ * 𝒜.apply (ketBra a a) * UA = Matrix.diagonal (fun b => (nu b : ℂ)) :=
    isHermitian_spectral_diag hA
  have hUA_right : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  set X' := UAᴴ * X * UA
  set C' := UAᴴ * 𝒜.apply (ketBra y a) * UA
  have hsylv' : Matrix.diagonal (fun b => (nu b : ℂ)) * X' +
      X' * Matrix.diagonal (fun b => (nu b : ℂ)) = C' := by
    rw [← hdiag]
    calc
      UAᴴ * 𝒜.apply (ketBra a a) * UA * (UAᴴ * X * UA) +
          (UAᴴ * X * UA) * (UAᴴ * 𝒜.apply (ketBra a a) * UA)
        = UAᴴ * 𝒜.apply (ketBra a a) * (UA * UAᴴ) * X * UA +
          UAᴴ * X * (UA * UAᴴ) * 𝒜.apply (ketBra a a) * UA := by simp only [Matrix.mul_assoc]
      _ = UAᴴ * (𝒜.apply (ketBra a a) * X + X * 𝒜.apply (ketBra a a)) * UA := by
          rw [hUA_right, Matrix.mul_one, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
      _ = C' := by rw [hsylv]
  have hX'_entry : ∀ b c : Fin dAOut, X' b c = C' b c / ((nu b + nu c : ℝ) : ℂ) := by
    intro b c
    have h := congrArg (fun M => M b c) hsylv'
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hne : ((nu b + nu c : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos (hnu_pos b) (hnu_pos c)))
    rw [eq_div_iff hne]
    push_cast; linear_combination h
  have htr : (Xᴴ * 𝒜.apply (ketBra a a) * X).trace =
      (X'ᴴ * Matrix.diagonal (fun b => (nu b : ℂ)) * X').trace := by
    have h1 : X'ᴴ * Matrix.diagonal (fun b => (nu b : ℂ)) * X' =
        UAᴴ * (Xᴴ * 𝒜.apply (ketBra a a) * X) * UA := by
      rw [← hdiag]
      simp only [X', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc
        UAᴴ * (Xᴴ * (UA * (UAᴴ * (𝒜.apply (ketBra a a) * (UA * (UAᴴ * (X * UA)))))))
          = UAᴴ * (Xᴴ * ((UA * UAᴴ) * (𝒜.apply (ketBra a a) * ((UA * UAᴴ) * (X * UA))))) := by
            simp only [Matrix.mul_assoc]
        _ = UAᴴ * (Xᴴ * (𝒜.apply (ketBra a a) * (X * UA))) := by
            rw [hUA_right, Matrix.one_mul, Matrix.one_mul]
    rw [h1, trace_unitary_conj UA _ hUA_right]
  rw [endpointOpD_quad_form]
  rw [htr, trace_mul_eq_sum, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hX'_entry b c, star_div₀,
    Complex.star_def, Complex.conj_ofReal]
  have hmul : (starRingEnd ℂ) (C' b c) / ((nu b + nu c : ℝ) : ℂ) * (nu b : ℂ) *
      (C' b c / ((nu b + nu c : ℝ) : ℂ)) =
      ((nu b / (nu b + nu c) ^ 2 * Complex.normSq (C' b c) : ℝ) : ℂ) := by
    have hmc : C' b c * (starRingEnd ℂ) (C' b c) = (Complex.normSq (C' b c) : ℂ) :=
      Complex.mul_conj _
    have hsq : (((nu b + nu c : ℝ) : ℂ)) ^ 2 = (((nu b + nu c) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_div, ← hsq]
    calc
      (starRingEnd ℂ) (C' b c) / ((nu b + nu c : ℝ) : ℂ) * (nu b : ℂ) *
          (C' b c / ((nu b + nu c : ℝ) : ℂ))
        = (nu b : ℂ) / ((nu b + nu c : ℝ) : ℂ) ^ 2 * (C' b c * (starRingEnd ℂ) (C' b c)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring
      _ = (nu b : ℂ) / ((nu b + nu c : ℝ) : ℂ) ^ 2 * (Complex.normSq (C' b c) : ℂ) := by rw [hmc]
  rw [hmul, Complex.ofReal_re]
  change 4 * nu b / (nu b + nu c) ^ 2 * Complex.normSq (C' b c) =
    4 * (nu b / (nu b + nu c) ^ 2 * Complex.normSq (C' b c))
  ring

private theorem endpointOpF_one_eq_trace {dAIn dAOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (a y : Fin dAIn → ℂ) (ρInv : Mat dAOut)
    (ha_pd : (𝒜.apply (ketBra a a)).PosDef)
    (hinv : 𝒜.apply (ketBra a a) * ρInv = 1) :
    (star y ⬝ᵥ (endpointOpF 𝒜 a 1 *ᵥ y)).re =
      (𝒜.apply (ketBra y a) * ρInv * (𝒜.apply (ketBra y a))ᴴ).trace.re := by
  set hA := apply_ketBra_self_isHermitian 𝒜 a
  set UA : Mat dAOut := (hA.eigenvectorUnitary : Mat dAOut)
  set nu := hA.eigenvalues
  have hnu_pos : ∀ b, 0 < nu b := fun b => ha_pd.eigenvalues_pos b
  have hdiag : UAᴴ * 𝒜.apply (ketBra a a) * UA = Matrix.diagonal (fun b => (nu b : ℂ)) :=
    isHermitian_spectral_diag hA
  have hUA_left : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  have hUA_right : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  set C' := UAᴴ * 𝒜.apply (ketBra y a) * UA
  have hInv' : UAᴴ * ρInv * UA = Matrix.diagonal (fun c => ((1 / nu c : ℝ) : ℂ)) := by
    have hmul : Matrix.diagonal (fun b => (nu b : ℂ)) * (UAᴴ * ρInv * UA) = 1 := by
      rw [← hdiag]
      calc
        UAᴴ * 𝒜.apply (ketBra a a) * UA * (UAᴴ * ρInv * UA)
          = UAᴴ * (𝒜.apply (ketBra a a) * (UA * UAᴴ) * ρInv) * UA := by
            simp only [Matrix.mul_assoc]
        _ = UAᴴ * (𝒜.apply (ketBra a a) * ρInv) * UA := by rw [hUA_right, Matrix.mul_one]
        _ = 1 := by rw [hinv, Matrix.mul_one, hUA_left]
    ext b c
    have h := congrArg (fun M => M b c) hmul
    simp only [Matrix.diagonal_mul, Matrix.one_apply] at h
    have hne : (nu b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hnu_pos b))
    rw [Matrix.diagonal_apply]
    by_cases hbc : b = c
    · subst hbc
      simp only [↓reduceIte] at h ⊢
      apply mul_left_cancel₀ hne
      rw [h, ← Complex.ofReal_mul, mul_one_div_cancel (ne_of_gt (hnu_pos b)), Complex.ofReal_one]
    · simp only [hbc, ↓reduceIte] at h ⊢
      exact (mul_eq_zero.mp h).resolve_left hne
  have htr : (𝒜.apply (ketBra y a) * ρInv * (𝒜.apply (ketBra y a))ᴴ).trace =
      (C' * Matrix.diagonal (fun c => ((1 / nu c : ℝ) : ℂ)) * C'ᴴ).trace := by
    have h1 : C' * Matrix.diagonal (fun c => ((1 / nu c : ℝ) : ℂ)) * C'ᴴ =
        UAᴴ * (𝒜.apply (ketBra y a) * ρInv * (𝒜.apply (ketBra y a))ᴴ) * UA := by
      rw [← hInv']
      simp only [C', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc
        UAᴴ * (𝒜.apply (ketBra y a) * (UA * (UAᴴ * (ρInv * (UA * (UAᴴ * ((𝒜.apply (ketBra y a))ᴴ * UA)))))))
          = UAᴴ * (𝒜.apply (ketBra y a) * ((UA * UAᴴ) * (ρInv * ((UA * UAᴴ) * ((𝒜.apply (ketBra y a))ᴴ * UA))))) := by
            simp only [Matrix.mul_assoc]
        _ = UAᴴ * (𝒜.apply (ketBra y a) * (ρInv * ((𝒜.apply (ketBra y a))ᴴ * UA))) := by
            rw [hUA_right, Matrix.one_mul, Matrix.one_mul]
    rw [h1, trace_unitary_conj UA _ hUA_right]
  rw [endpointOpF_quad_form]
  rw [htr, trace_mul_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
  have hmul : C' b c * ((1 / nu c : ℝ) : ℂ) * (starRingEnd ℂ) (C' b c) =
      ((1 / nu c * Complex.normSq (C' b c) : ℝ) : ℂ) := by
    have hmc : C' b c * (starRingEnd ℂ) (C' b c) = (Complex.normSq (C' b c) : ℂ) :=
      Complex.mul_conj _
    rw [Complex.ofReal_mul]; linear_combination ((1 / nu c : ℝ) : ℂ) * hmc
  rw [hmul, Complex.ofReal_re]
  change 1 / ((1 - 1) * nu b + 1 * nu c) * Complex.normSq (C' b c) = 1 / nu c * Complex.normSq (C' b c)
  simp

/-! ### Tensor-product matrix decomposition, unitary covariance, and postprocessing -/

/-- Every matrix on a product space is a sum of products of matrix units. -/
theorem mat_kron_decomp {dA dB : ℕ} (M : Mat (dA * dB)) :
    M = ∑ rA : Fin dA, ∑ cA : Fin dA, ∑ rB : Fin dB, ∑ cB : Fin dB,
      M (finProdFinEquiv (rA, rB)) (finProdFinEquiv (cA, cB)) •
      kronMat (Matrix.single rA cA (1 : ℂ)) (Matrix.single rB cB (1 : ℂ)) := by
  ext r c
  rcases (finProdFinEquiv (m := dA) (n := dB)).surjective r with ⟨⟨r₁, r₂⟩, rfl⟩
  rcases (finProdFinEquiv (m := dA) (n := dB)).surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronMat, kronRect,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single r₁]
  · rw [Finset.sum_eq_single c₁]
    · rw [Finset.sum_eq_single r₂]
      · rw [Finset.sum_eq_single c₂]
        · simp
        · intro cB _ h; simp [h]
        · intro h; exact absurd (Finset.mem_univ c₂) h
      · intro rB _ h
        refine Finset.sum_eq_zero fun cB _ => by simp [h]
      · intro h; exact absurd (Finset.mem_univ r₂) h
    · intro cA _ h
      refine Finset.sum_eq_zero fun rB _ => Finset.sum_eq_zero fun cB _ => by simp [h]
    · intro h; exact absurd (Finset.mem_univ c₁) h
  · intro rA _ h
    refine Finset.sum_eq_zero fun cA _ => Finset.sum_eq_zero fun rB _ =>
      Finset.sum_eq_zero fun cB _ => by simp [h]
  · intro h; exact absurd (Finset.mem_univ r₁) h

private theorem apply_tensor_comp_id {dAIn dAMid dAOut dBIn dBOut : ℕ}
    (𝒜₁ : QuantumChannel dAMid dAOut) (𝒜₂ : QuantumChannel dAIn dAMid)
    (ℬ : QuantumChannel dBIn dBOut) (M : Mat (dAIn * dBIn)) :
    ((𝒜₁.comp 𝒜₂).tensor ℬ).apply M =
      ((𝒜₁.tensor (QuantumChannel.id dBOut)).comp (𝒜₂.tensor ℬ)).apply M := by
  conv_lhs => rw [mat_kron_decomp M]
  conv_rhs => rw [mat_kron_decomp M]
  simp only [QuantumChannel.apply_sum, QuantumChannel.apply_smul, QuantumChannel.apply_comp,
    QuantumChannel.apply_tensor_kronMat, QuantumChannel.apply_id]

private theorem apply_tensor_congr_left {dAIn dAOut dBIn dBOut : ℕ}
    (𝒜₁ 𝒜₂ : QuantumChannel dAIn dAOut) (ℬ : QuantumChannel dBIn dBOut)
    (h : ∀ A : Mat dAIn, 𝒜₁.apply A = 𝒜₂.apply A) (M : Mat (dAIn * dBIn)) :
    (𝒜₁.tensor ℬ).apply M = (𝒜₂.tensor ℬ).apply M := by
  conv_lhs => rw [mat_kron_decomp M]
  conv_rhs => rw [mat_kron_decomp M]
  simp only [QuantumChannel.apply_sum, QuantumChannel.apply_smul,
    QuantumChannel.apply_tensor_kronMat, h]

private theorem unitary_mulVec_normSq {d : ℕ} (U : Mat d) (hU : Uᴴ * U = 1) (v : Fin d → ℂ) :
    normSq (U *ᵥ v) = normSq v := by
  have h1 : normSq (U *ᵥ v) = (star (U *ᵥ v) ⬝ᵥ (U *ᵥ v)).re := by
    unfold normSq; simp [dotProduct, Complex.re_sum, mul_comm, Complex.mul_conj]
  have h2 : normSq v = (star v ⬝ᵥ v).re := by
    unfold normSq; simp [dotProduct, Complex.re_sum, mul_comm, Complex.mul_conj]
  rw [h1, h2]
  congr 1
  have h3 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, star (U i j) * star (v j) * (U i k * v k)
        = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, star (U i j) * star (v j) * (U i k * v k) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ j : Fin d, ∑ i : Fin d, ∑ k : Fin d, star (U i j) * star (v j) * (U i k * v k) := by
          rw [Finset.sum_comm]
      _ = ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d, star (v j) * (star (U i j) * U i k * v k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h3, hU, Matrix.one_mulVec]

private theorem apply_tensor_unitary_first {dAIn dAOut dBIn dBOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (ℬ : QuantumChannel dBIn dBOut)
    (U : Mat dAIn) (V : Mat dAOut)
    (hcov : ∀ A : Mat dAIn, 𝒜.apply (U * A * Uᴴ) = V * 𝒜.apply A * Vᴴ)
    (M : Mat (dAIn * dBIn)) :
    (𝒜.tensor ℬ).apply (kronMat U (1 : Mat dBIn) * M * (kronMat U (1 : Mat dBIn))ᴴ) =
      kronMat V (1 : Mat dBOut) * (𝒜.tensor ℬ).apply M * (kronMat V (1 : Mat dBOut))ᴴ := by
  conv_lhs => rw [mat_kron_decomp M]
  conv_rhs => rw [mat_kron_decomp M]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    QuantumChannel.apply_sum, QuantumChannel.apply_smul]
  refine Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun cA _ =>
    Finset.sum_congr rfl fun rB _ => Finset.sum_congr rfl fun cB _ => ?_
  congr 1
  have hL : kronMat U (1 : Mat dBIn) *
        kronMat (Matrix.single rA cA (1 : ℂ)) (Matrix.single rB cB (1 : ℂ)) *
        (kronMat U (1 : Mat dBIn))ᴴ =
      kronMat (U * Matrix.single rA cA (1 : ℂ) * Uᴴ) (Matrix.single rB cB (1 : ℂ)) := by
    unfold kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul,
      QuantumChannel.kronRect_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hR : kronMat V (1 : Mat dBOut) *
        kronMat (𝒜.apply (Matrix.single rA cA (1 : ℂ))) (ℬ.apply (Matrix.single rB cB (1 : ℂ))) *
        (kronMat V (1 : Mat dBOut))ᴴ =
      kronMat (V * 𝒜.apply (Matrix.single rA cA (1 : ℂ)) * Vᴴ)
        (ℬ.apply (Matrix.single rB cB (1 : ℂ))) := by
    unfold kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul,
      QuantumChannel.kronRect_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [hL, QuantumChannel.apply_tensor_kronMat, QuantumChannel.apply_tensor_kronMat, hcov, hR]

private theorem maxRatioAt_tensor_unitary_first {dAIn dAOut dBIn dBOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (ℬ : QuantumChannel dBIn dBOut)
    (U : Mat dAIn) (V : Mat dAOut)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hcov : ∀ A : Mat dAIn, 𝒜.apply (U * A * Uᴴ) = V * 𝒜.apply A * Vᴴ)
    (a : Fin dAIn → ℂ) (w : Fin dBIn → ℂ) :
    maxRatioAt (𝒜.tensor ℬ) (kronVec (U *ᵥ a) w) = maxRatioAt (𝒜.tensor ℬ) (kronVec a w) := by
  let U1 : Mat (dAIn * dBIn) := kronMat U (1 : Mat dBIn)
  let V1 : Mat (dAOut * dBOut) := kronMat V (1 : Mat dBOut)
  have hU1 : U1ᴴ * U1 = 1 := by
    unfold U1 kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul, hU,
      Matrix.conjTranspose_one, Matrix.one_mul, QuantumChannel.kronRect_one]
  have hU1' : U1 * U1ᴴ = 1 := mul_eq_one_comm.mp hU1
  have hV1 : V1ᴴ * V1 = 1 := by
    unfold V1 kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul, hV,
      Matrix.conjTranspose_one, Matrix.one_mul, QuantumChannel.kronRect_one]
  have hcov1 : ∀ M : Mat (dAIn * dBIn),
      (𝒜.tensor ℬ).apply (U1 * M * U1ᴴ) = V1 * (𝒜.tensor ℬ).apply M * V1ᴴ :=
    apply_tensor_unitary_first 𝒜 ℬ U V hcov
  have hUa : U1 *ᵥ kronVec a w = kronVec (U *ᵥ a) w := by
    ext idx
    rcases (finProdFinEquiv (m := dAIn) (n := dBIn)).surjective idx with ⟨⟨rA, rB⟩, rfl⟩
    simp only [Matrix.mulVec, dotProduct, U1, kronVec, kronMat, kronRect, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := dAIn) (n := dBIn)), Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Matrix.one_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun cA _ => ?_
    rw [Finset.sum_eq_single rB]
    · simp [mul_assoc]
    · intro cB _ h; simp [h.symm]
    · intro h; exact absurd (Finset.mem_univ rB) h
  have hunit_map : ∀ v : Fin (dAIn * dBIn) → ℂ, IsUnitVec (U1 *ᵥ v) ↔ IsUnitVec v := by
    intro v; unfold IsUnitVec; rw [unitary_mulVec_normSq U1 hU1 v]
  unfold maxRatioAt
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨U1ᴴ *ᵥ v, ?_, ?_⟩
    · have : U1 *ᵥ (U1ᴴ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hU1', Matrix.one_mulVec]
      exact (hunit_map (U1ᴴ *ᵥ v)).mp (by rwa [this])
    · have h1 := sldRatio_unitary_conj (𝒜.tensor ℬ) U1 V1 hV1 hcov1 (kronVec a w) (U1ᴴ *ᵥ v)
      rw [hUa, Matrix.mulVec_mulVec, hU1', Matrix.one_mulVec] at h1
      exact h1
  · rintro ⟨v, hv, rfl⟩
    refine ⟨U1 *ᵥ v, (hunit_map v).mpr hv, ?_⟩
    rw [← hUa]
    exact (sldRatio_unitary_conj (𝒜.tensor ℬ) U1 V1 hV1 hcov1 (kronVec a w) v).symm

/-! ### One-qubit endpoint check (`k = 1`) at `t = 1 / √2` -/

private theorem depol_one_use_unitary_cov (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (U : Mat (2 ^ 1)) (hU : Uᴴ * U = 1) (M : Mat (2 ^ 1)) :
    ((depolChannel t ht0 ht1).tensorPow 1).apply (U * M * Uᴴ) =
      U * ((depolChannel t ht0 ht1).tensorPow 1).apply M * Uᴴ := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  rw [(depolChannel t ht0 ht1).apply_tensorPow_one_qubit,
    (depolChannel t ht0 ht1).apply_tensorPow_one_qubit,
    depolChannel_apply, depolChannel_apply]
  unfold depolApply
  have htr : (U * M * Uᴴ).trace = M.trace := by
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  rw [htr, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU']

private theorem depol_one_use_endpoint_canonical :
    let t : ℝ := 1 / Real.sqrt 2
    let 𝒜 := (depolChannel t inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow 1
    let a0 : Fin 2 → ℂ := ![1, 0]
    (∀ y : Fin 2 → ℂ, (star y ⬝ᵥ (endpointOpF 𝒜 a0 (1 / 2) *ᵥ y)).re ≤ normSq y / 2) ∧
    (∀ y : Fin 2 → ℂ,
      (star y ⬝ᵥ (endpointOpF 𝒜 a0 1 *ᵥ y)).re ≤
        (star y ⬝ᵥ (endpointOpF 𝒜 a0 (1 / 2) *ᵥ y)).re +
        (star y ⬝ᵥ (endpointOpD 𝒜 a0 *ᵥ y)).re / 2) := by
  set t : ℝ := 1 / Real.sqrt 2
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact (div_lt_one (by positivity)).mpr h1
  have ht2 : t ^ 2 = 1 / 2 := by
    simp only [t, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  set 𝒜 := (depolChannel t inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow 1
  set a0 : Fin 2 → ℂ := ![1, 0]
  have ha0 : IsUnitVec a0 := by simp [IsUnitVec, normSq, a0, Fin.sum_univ_two]
  have ha_pd : (𝒜.apply (ketBra a0 a0)).PosDef :=
    depolChannel_tensorPow_posDef 1 t inv_sqrt_two_nonneg ht1 a0 ha0
  set p : ℝ := (1 + t) / 2
  set q : ℝ := (1 - t) / 2
  have hp_pos : 0 < p := by simp only [p]; linarith
  have hq_pos : 0 < q := by simp only [q]; linarith
  let ρ2 : Mat 2 := ![![(p : ℂ), 0], ![0, (q : ℂ)]]
  let ρInv : Mat 2 := ![![((1 / p : ℝ) : ℂ), 0], ![0, ((1 / q : ℝ) : ℂ)]]
  have hρ : 𝒜.apply (ketBra a0 a0) = ρ2 := by
    rw [(depolChannel t inv_sqrt_two_nonneg inv_sqrt_two_le_one).apply_tensorPow_one_qubit,
      depolChannel_apply]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [depolApply, ketBra, a0, ρ2, Matrix.trace, Fin.sum_univ_two, p, q] <;> ring
  have hinv : 𝒜.apply (ketBra a0 a0) * ρInv = 1 := by
    rw [hρ]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [ρ2, ρInv, Matrix.one_apply]
    · exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hp_pos))
    · exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hq_pos))
  have hre_div2 : ∀ (z : ℂ) (r : ℝ), (star (z / 2) * (z * (r : ℂ))).re = r / 2 * Complex.normSq z := by
    intro z r
    have hmc : z * (starRingEnd ℂ) z = (Complex.normSq z : ℂ) := Complex.mul_conj _
    have heq : star (z / 2) * (z * (r : ℂ)) = ((r / 2 * Complex.normSq z : ℝ) : ℂ) := by
      rw [star_div₀, Complex.star_def, map_ofNat]; push_cast
      linear_combination ((r : ℂ) / 2) * hmc
    rw [heq, Complex.ofReal_re]
  have hre_div2_sq : ∀ (z : ℂ) (r : ℝ), (star (z / 2) * (r : ℂ) * (z / 2)).re = r / 4 * Complex.normSq z := by
    intro z r
    have hmc : z * (starRingEnd ℂ) z = (Complex.normSq z : ℂ) := Complex.mul_conj _
    have heq : star (z / 2) * (r : ℂ) * (z / 2) = ((r / 4 * Complex.normSq z : ℝ) : ℂ) := by
      rw [star_div₀, Complex.star_def, map_ofNat]; push_cast
      linear_combination ((r : ℂ) / 4) * hmc
    rw [heq, Complex.ofReal_re]
  have hre_mul_r : ∀ (z : ℂ) (r s : ℝ), (star (z * (r : ℂ)) * (s : ℂ) * (z * (r : ℂ))).re =
      s * r ^ 2 * Complex.normSq z := by
    intro z r s
    have hmc : z * (starRingEnd ℂ) z = (Complex.normSq z : ℂ) := Complex.mul_conj _
    have heq : star (z * (r : ℂ)) * (s : ℂ) * (z * (r : ℂ)) = ((s * r ^ 2 * Complex.normSq z : ℝ) : ℂ) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast
      linear_combination ((s : ℂ) * (r : ℂ) ^ 2) * hmc
    rw [heq, Complex.ofReal_re]
  have hre_mul_r1 : ∀ (z : ℂ) (r : ℝ), (star (z * (r : ℂ)) * (z * (r : ℂ))).re =
      r ^ 2 * Complex.normSq z := by
    intro z r
    have h := hre_mul_r z r 1
    simpa using h
  have hsetup : ∀ y : Fin 2 → ℂ,
      let C2 : Mat 2 := ![![y 0 * (p : ℂ), 0], ![y 1 * (t : ℂ), y 0 * (q : ℂ)]]
      let X : Mat 2 := ![![y 0 / 2, 0], ![y 1 * (t : ℂ), y 0 / 2]]
      𝒜.apply (ketBra y a0) = C2 ∧
      𝒜.apply (ketBra a0 a0) * X + X * 𝒜.apply (ketBra a0 a0) = C2 ∧
      (Xᴴ * C2).trace.re = (1 / 2) * Complex.normSq (y 0) + t ^ 2 * Complex.normSq (y 1) ∧
      4 * (Xᴴ * ρ2 * X).trace.re = Complex.normSq (y 0) + 4 * q * t ^ 2 * Complex.normSq (y 1) ∧
      (C2 * ρInv * C2ᴴ).trace.re = Complex.normSq (y 0) + (t ^ 2 / p) * Complex.normSq (y 1) := by
    intro y C2 X
    have hC : 𝒜.apply (ketBra y a0) = C2 := by
      rw [(depolChannel t inv_sqrt_two_nonneg inv_sqrt_two_le_one).apply_tensorPow_one_qubit,
        depolChannel_apply]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [depolApply, ketBra, a0, C2, Matrix.trace, Fin.sum_univ_two, p, q] <;> ring
    have hsylv : 𝒜.apply (ketBra a0 a0) * X + X * 𝒜.apply (ketBra a0 a0) = C2 := by
      rw [hρ]
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [ρ2, C2, X, p, q] <;> ring
    have hFhalf_val : (Xᴴ * C2).trace.re =
        (1 / 2) * Complex.normSq (y 0) + t ^ 2 * Complex.normSq (y 1) := by
      rw [trace_mul_eq_sum]
      simp only [Matrix.conjTranspose_apply, Fin.sum_univ_two]
      simp only [X, C2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, star_zero,
        zero_mul, mul_zero, add_zero, zero_add, Complex.add_re, hre_div2, hre_mul_r1]
      simp only [p, q]; ring
    have hD_val : 4 * (Xᴴ * ρ2 * X).trace.re =
        Complex.normSq (y 0) + 4 * q * t ^ 2 * Complex.normSq (y 1) := by
      have htr : (Xᴴ * ρ2 * X).trace =
          (star (y 0 / 2) * (p : ℂ) * (y 0 / 2) + star (y 1 * (t : ℂ)) * (q : ℂ) * (y 1 * (t : ℂ))) +
          star (y 0 / 2) * (q : ℂ) * (y 0 / 2) := by
        unfold Matrix.trace Matrix.diag
        rw [Fin.sum_univ_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
        simp [X, ρ2]
      rw [htr]
      simp only [Complex.add_re, hre_div2_sq, hre_mul_r]
      simp only [p, q]; ring
    have hF1_val : (C2 * ρInv * C2ᴴ).trace.re =
        Complex.normSq (y 0) + (t ^ 2 / p) * Complex.normSq (y 1) := by
      have htr : (C2 * ρInv * C2ᴴ).trace =
          (y 0 * (p : ℂ) * ((1 / p : ℝ) : ℂ) * star (y 0 * (p : ℂ))) +
          (y 1 * (t : ℂ) * ((1 / p : ℝ) : ℂ) * star (y 1 * (t : ℂ)) +
           y 0 * (q : ℂ) * ((1 / q : ℝ) : ℂ) * star (y 0 * (q : ℂ))) := by
        unfold Matrix.trace Matrix.diag
        rw [Fin.sum_univ_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
        simp [C2, ρInv]
      rw [htr, Complex.add_re, Complex.add_re]
      have h0 : (y 0 * (p : ℂ) * ((1 / p : ℝ) : ℂ) * star (y 0 * (p : ℂ))).re =
          p * Complex.normSq (y 0) := by
        have hmc : y 0 * (starRingEnd ℂ) (y 0) = (Complex.normSq (y 0) : ℂ) := Complex.mul_conj _
        have hpp : (p : ℂ) * ((1 / p : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_one_div_cancel (ne_of_gt hp_pos), Complex.ofReal_one]
        have heq : y 0 * (p : ℂ) * ((1 / p : ℝ) : ℂ) * star (y 0 * (p : ℂ)) =
            ((p * Complex.normSq (y 0) : ℝ) : ℂ) := by
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
          calc
            y 0 * (p : ℂ) * ((1 / p : ℝ) : ℂ) * ((starRingEnd ℂ) (y 0) * (p : ℂ))
              = ((p : ℂ) * ((1 / p : ℝ) : ℂ)) * (p : ℂ) * (y 0 * (starRingEnd ℂ) (y 0)) := by ring
            _ = (p : ℂ) * (Complex.normSq (y 0) : ℂ) := by rw [hpp, one_mul, hmc]
        rw [heq, Complex.ofReal_re]
      have h1 : (y 1 * (t : ℂ) * ((1 / p : ℝ) : ℂ) * star (y 1 * (t : ℂ))).re =
          (t ^ 2 / p) * Complex.normSq (y 1) := by
        have hmc : y 1 * (starRingEnd ℂ) (y 1) = (Complex.normSq (y 1) : ℂ) := Complex.mul_conj _
        have heq : y 1 * (t : ℂ) * ((1 / p : ℝ) : ℂ) * star (y 1 * (t : ℂ)) =
            (((t ^ 2 / p) * Complex.normSq (y 1) : ℝ) : ℂ) := by
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
          have htp : (t : ℂ) * ((1 / p : ℝ) : ℂ) * (t : ℂ) = ((t ^ 2 / p : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1; ring
          calc
            y 1 * (t : ℂ) * ((1 / p : ℝ) : ℂ) * ((starRingEnd ℂ) (y 1) * (t : ℂ))
              = ((t : ℂ) * ((1 / p : ℝ) : ℂ) * (t : ℂ)) * (y 1 * (starRingEnd ℂ) (y 1)) := by ring
            _ = ((t ^ 2 / p : ℝ) : ℂ) * (Complex.normSq (y 1) : ℂ) := by rw [htp, hmc]
        rw [heq, Complex.ofReal_re]
      have h2 : (y 0 * (q : ℂ) * ((1 / q : ℝ) : ℂ) * star (y 0 * (q : ℂ))).re =
          q * Complex.normSq (y 0) := by
        have hmc : y 0 * (starRingEnd ℂ) (y 0) = (Complex.normSq (y 0) : ℂ) := Complex.mul_conj _
        have hqq : (q : ℂ) * ((1 / q : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_one_div_cancel (ne_of_gt hq_pos), Complex.ofReal_one]
        have heq : y 0 * (q : ℂ) * ((1 / q : ℝ) : ℂ) * star (y 0 * (q : ℂ)) =
            ((q * Complex.normSq (y 0) : ℝ) : ℂ) := by
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
          calc
            y 0 * (q : ℂ) * ((1 / q : ℝ) : ℂ) * ((starRingEnd ℂ) (y 0) * (q : ℂ))
              = ((q : ℂ) * ((1 / q : ℝ) : ℂ)) * (q : ℂ) * (y 0 * (starRingEnd ℂ) (y 0)) := by ring
            _ = (q : ℂ) * (Complex.normSq (y 0) : ℂ) := by rw [hqq, one_mul, hmc]
        rw [heq, Complex.ofReal_re]
      rw [h0, h1, h2]; simp only [p, q]; ring
    exact ⟨hC, hsylv, hFhalf_val, hD_val, hF1_val⟩
  constructor
  · intro y
    obtain ⟨hC, hsylv, hFhalf_val, _, _⟩ := hsetup y
    rw [endpointOpF_half_eq_trace 𝒜 a0 y _ ha_pd (by rw [hC]; exact hsylv), hC, hFhalf_val]
    have hny : normSq y = Complex.normSq (y 0) + Complex.normSq (y 1) := by
      simp [normSq, Fin.sum_univ_two]
    rw [hny, ht2]; linarith
  · intro y
    obtain ⟨hC, hsylv, hFhalf_val, hD_val, hF1_val⟩ := hsetup y
    rw [endpointOpF_one_eq_trace 𝒜 a0 y ρInv ha_pd hinv,
      endpointOpF_half_eq_trace 𝒜 a0 y _ ha_pd (by rw [hC]; exact hsylv),
      endpointOpD_eq_trace 𝒜 a0 y _ ha_pd (by rw [hC]; exact hsylv), hρ, hC,
      hF1_val, hFhalf_val, hD_val]
    have hcoeff_nn : 0 ≤ t ^ 2 + 2 * q * t ^ 2 - t ^ 2 / p := by
      have hp_ne : p ≠ 0 := ne_of_gt hp_pos
      have h1 : t ^ 2 + 2 * q * t ^ 2 - t ^ 2 / p = t ^ 3 * (1 - t) / (1 + t) := by
        simp only [p, q]; field_simp [hp_ne, show (1 + t : ℝ) ≠ 0 by linarith]; ring
      rw [h1]
      have : 0 ≤ 1 - t := by linarith
      positivity
    nlinarith [Complex.normSq_nonneg (y 1)]

private theorem depol_one_use_endpoint_inv_sqrt_two
    {dBIn dBOut : ℕ} (ℬ : QuantumChannel dBIn dBOut)
    (a : Fin (2 ^ 1) → ℂ) (w : Fin dBIn → ℂ) (ha : IsUnitVec a) (hw : IsUnitVec w) :
    maxRatioAt
      (((depolChannel (1 / Real.sqrt 2) inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow 1).tensor ℬ)
      (kronVec a w) ≤ maxRatioAt ℬ w := by
  set t : ℝ := 1 / Real.sqrt 2
  have ht1 : t < 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact (div_lt_one (by positivity)).mpr h1
  set 𝒜 := (depolChannel t inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow 1
  let U : Mat 2 := ![![a 0, -star (a 1)], ![a 1, star (a 0)]]
  have ha_norm : Complex.normSq (a 0) + Complex.normSq (a 1) = 1 := by
    simpa [IsUnitVec, normSq, Fin.sum_univ_two] using ha
  have hU : Uᴴ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [U]
    · have h0 : (starRingEnd ℂ) (a 0) * a 0 = (Complex.normSq (a 0) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      have h1 : (starRingEnd ℂ) (a 1) * a 1 = (Complex.normSq (a 1) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      rw [h0, h1, ← Complex.ofReal_add, ha_norm]; simp
    · ring
    · ring
    · have h0 : a 1 * (starRingEnd ℂ) (a 1) = (Complex.normSq (a 1) : ℂ) := Complex.mul_conj _
      have h1 : a 0 * (starRingEnd ℂ) (a 0) = (Complex.normSq (a 0) : ℂ) := Complex.mul_conj _
      rw [h0, h1, ← Complex.ofReal_add, add_comm, ha_norm]; simp
  let a0 : Fin 2 → ℂ := ![1, 0]
  have ha0 : IsUnitVec a0 := by simp [IsUnitVec, normSq, a0, Fin.sum_univ_two]
  have hUa0 : U *ᵥ a0 = a := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, U, a0]
  rw [← hUa0, maxRatioAt_tensor_unitary_first 𝒜 ℬ U U hU hU
    (depol_one_use_unitary_cov t inv_sqrt_two_nonneg inv_sqrt_two_le_one U hU) a0 w]
  have ha_pd : (𝒜.apply (ketBra a0 a0)).PosDef :=
    depolChannel_tensorPow_posDef 1 t inv_sqrt_two_nonneg ht1 a0 ha0
  obtain ⟨hEndHalf, hEndOne⟩ := depol_one_use_endpoint_canonical
  exact maxRatioAt_tensor_le_of_endpoints 𝒜 ℬ a0 w ha0 ha_pd hw hEndHalf hEndOne

/-! ### Two-qubit endpoint check (`k = 2`) at `t = 1 / √2` -/

private theorem rho4_inv_mul (a00 a33 a03 d det : ℝ)
    (hdet : a00 * a33 - a03 ^ 2 = det) (hdet_ne : det ≠ 0) (hd_ne : d ≠ 0) :
    let R : Mat 4 :=
      ![![(a00 : ℂ), 0, 0, (a03 : ℂ)], ![0, (d : ℂ), 0, 0], ![0, 0, (d : ℂ), 0],
        ![(a03 : ℂ), 0, 0, (a33 : ℂ)]]
    let Rinv : Mat 4 :=
      ![![((a33 / det : ℝ) : ℂ), 0, 0, ((-a03 / det : ℝ) : ℂ)],
        ![0, ((1 / d : ℝ) : ℂ), 0, 0],
        ![0, 0, ((1 / d : ℝ) : ℂ), 0],
        ![((-a03 / det : ℝ) : ℂ), 0, 0, ((a00 / det : ℝ) : ℂ)]]
    R * Rinv = 1 := by
  intro R Rinv
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [R, Rinv, Matrix.one_apply]
  all_goals norm_cast
  · field_simp [hdet_ne]; linarith
  · field_simp [hdet_ne]; ring
  · field_simp [hd_ne]
  · field_simp [hd_ne]
  · field_simp [hdet_ne]; ring
  · field_simp [hdet_ne]; linarith

private theorem mul_block_odd1 (a00 a33 a03 d z02 z10 z13 z32 : ℝ) :
    let R : Mat 4 :=
      ![![(a00 : ℂ), 0, 0, (a03 : ℂ)], ![0, (d : ℂ), 0, 0], ![0, 0, (d : ℂ), 0],
        ![(a03 : ℂ), 0, 0, (a33 : ℂ)]]
    let Z : Mat 4 :=
      ![![0, 0, (z02 : ℂ), 0], ![(z10 : ℂ), 0, 0, (z13 : ℂ)], ![0, 0, 0, 0],
        ![0, 0, (z32 : ℂ), 0]]
    R * Z = ![![0, 0, ((a00 * z02 + a03 * z32 : ℝ) : ℂ), 0],
      ![((d * z10 : ℝ) : ℂ), 0, 0, ((d * z13 : ℝ) : ℂ)],
      ![0, 0, 0, 0],
      ![0, 0, ((a03 * z02 + a33 * z32 : ℝ) : ℂ), 0]] := by
  intro R Z
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [R, Z] <;> ring

private theorem mul_block_odd2 (a00 a33 a03 d z02 z10 z13 z32 : ℝ) :
    let R : Mat 4 :=
      ![![(a00 : ℂ), 0, 0, (a03 : ℂ)], ![0, (d : ℂ), 0, 0], ![0, 0, (d : ℂ), 0],
        ![(a03 : ℂ), 0, 0, (a33 : ℂ)]]
    let Z : Mat 4 :=
      ![![0, (z02 : ℂ), 0, 0], ![0, 0, 0, 0], ![(z10 : ℂ), 0, 0, (z13 : ℂ)],
        ![0, (z32 : ℂ), 0, 0]]
    R * Z = ![![0, ((a00 * z02 + a03 * z32 : ℝ) : ℂ), 0, 0],
      ![0, 0, 0, 0],
      ![((d * z10 : ℝ) : ℂ), 0, 0, ((d * z13 : ℝ) : ℂ)],
      ![0, ((a03 * z02 + a33 * z32 : ℝ) : ℂ), 0, 0]] := by
  intro R Z
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [R, Z] <;> ring

private theorem mul_block_even (a00 a33 a03 d z00 z03 z30 z33 : ℝ) :
    let R : Mat 4 :=
      ![![(a00 : ℂ), 0, 0, (a03 : ℂ)], ![0, (d : ℂ), 0, 0], ![0, 0, (d : ℂ), 0],
        ![(a03 : ℂ), 0, 0, (a33 : ℂ)]]
    let Z : Mat 4 :=
      ![![(z00 : ℂ), 0, 0, (z03 : ℂ)], ![0, 0, 0, 0], ![0, 0, 0, 0],
        ![(z30 : ℂ), 0, 0, (z33 : ℂ)]]
    R * Z = ![![((a00 * z00 + a03 * z30 : ℝ) : ℂ), 0, 0, ((a00 * z03 + a03 * z33 : ℝ) : ℂ)],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![((a03 * z00 + a33 * z30 : ℝ) : ℂ), 0, 0, ((a03 * z03 + a33 * z33 : ℝ) : ℂ)]] := by
  intro R Z
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [R, Z] <;> ring

private theorem odd1_mul_block (r00 r33 r03 d b1 b2 b3 b4 : ℝ) :
    let C : Mat 4 :=
      ![![0, 0, (b1 : ℂ), 0], ![(b2 : ℂ), 0, 0, (b3 : ℂ)], ![0, 0, 0, 0],
        ![0, 0, (b4 : ℂ), 0]]
    let R : Mat 4 :=
      ![![(r00 : ℂ), 0, 0, (r03 : ℂ)], ![0, (d : ℂ), 0, 0], ![0, 0, (d : ℂ), 0],
        ![(r03 : ℂ), 0, 0, (r33 : ℂ)]]
    C * R = ![![0, 0, ((b1 * d : ℝ) : ℂ), 0],
      ![((b2 * r00 + b3 * r03 : ℝ) : ℂ), 0, 0, ((b2 * r03 + b3 * r33 : ℝ) : ℂ)],
      ![0, 0, 0, 0],
      ![0, 0, ((b4 * d : ℝ) : ℂ), 0]] := by
  intro C R
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [C, R] <;> ring

private theorem odd2_mul_block (r00 r33 r03 d b1 b2 b3 b4 : ℝ) :
    let C : Mat 4 :=
      ![![0, (b1 : ℂ), 0, 0], ![0, 0, 0, 0], ![(b2 : ℂ), 0, 0, (b3 : ℂ)],
        ![0, (b4 : ℂ), 0, 0]]
    let R : Mat 4 :=
      ![![(r00 : ℂ), 0, 0, (r03 : ℂ)], ![0, (d : ℂ), 0, 0], ![0, 0, (d : ℂ), 0],
        ![(r03 : ℂ), 0, 0, (r33 : ℂ)]]
    C * R = ![![0, ((b1 * d : ℝ) : ℂ), 0, 0],
      ![0, 0, 0, 0],
      ![((b2 * r00 + b3 * r03 : ℝ) : ℂ), 0, 0, ((b2 * r03 + b3 * r33 : ℝ) : ℂ)],
      ![0, ((b4 * d : ℝ) : ℂ), 0, 0]] := by
  intro C R
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [C, R] <;> ring

private theorem even_mul_block (r00 r33 r03 d b1 b2 b3 b4 : ℝ) :
    let C : Mat 4 :=
      ![![(b1 : ℂ), 0, 0, (b2 : ℂ)], ![0, 0, 0, 0], ![0, 0, 0, 0],
        ![(b3 : ℂ), 0, 0, (b4 : ℂ)]]
    let R : Mat 4 :=
      ![![(r00 : ℂ), 0, 0, (r03 : ℂ)], ![0, (d : ℂ), 0, 0], ![0, 0, (d : ℂ), 0],
        ![(r03 : ℂ), 0, 0, (r33 : ℂ)]]
    C * R = ![![((b1 * r00 + b2 * r03 : ℝ) : ℂ), 0, 0, ((b1 * r03 + b2 * r33 : ℝ) : ℂ)],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![((b3 * r00 + b4 * r03 : ℝ) : ℂ), 0, 0, ((b3 * r03 + b4 * r33 : ℝ) : ℂ)]] := by
  intro C R
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [C, R] <;> ring

private theorem two_qubit_odd_endpoint_gap_id (t c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    let p : ℝ := (1 + t) / 2
    let q : ℝ := (1 - t) / 2
    let e00 : ℝ := p ^ 2 * c ^ 2 + q ^ 2 * s ^ 2
    let e33 : ℝ := q ^ 2 * c ^ 2 + p ^ 2 * s ^ 2
    let e03 : ℝ := t ^ 2 * c * s
    let detE : ℝ := (1 - t ^ 2) / 16 * (1 - t ^ 2 + 16 * t ^ 2 * c ^ 2 * s ^ 2)
    let detH : ℝ := p * q + t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2
    let h00 : ℝ := q + t * s ^ 2
    let h11 : ℝ := q + t * c ^ 2
    let h01 : ℝ := -t ^ 2 * c * s
    let x10 : ℝ := t * p * (c * h00 + s * h01) / detH
    let x13 : ℝ := t * p * (c * h01 + s * h11) / detH
    let x02 : ℝ := t * q * (h00 * s + h01 * c) / detH
    let x32 : ℝ := t * q * (h01 * s + h11 * c) / detH
    let F_half : ℝ := x02 * (t * q * s) + x10 * (t * p * c) + x13 * (t * p * s) + x32 * (t * q * c)
    let D_val : ℝ := 4 * (x02 * (e00 * x02 + e03 * x32) + x10 * (p * q * x10) +
      x13 * (p * q * x13) + x32 * (e03 * x02 + e33 * x32))
    let F_one : ℝ := (t * q * s) * ((t * q * s) * (1 / (p * q))) +
      (t * p * c) * ((t * p * c) * (e33 / detE) + (t * p * s) * (-e03 / detE)) +
      (t * p * s) * ((t * p * c) * (-e03 / detE) + (t * p * s) * (e00 / detE)) +
      (t * q * c) * ((t * q * c) * (1 / (p * q)))
    let B0 : ℝ := 4 * c ^ 2 * s ^ 2
    F_half + D_val / 2 - F_one =
      t ^ 3 * (1 - t) * (1 - t ^ 2 - B0 + 6 * B0 * t ^ 2 - 2 * B0 * t ^ 3 - 3 * B0 * t ^ 4 -
        B0 ^ 2 * t ^ 2 + 2 * B0 ^ 2 * t ^ 3 + 13 * B0 ^ 2 * t ^ 4 + 2 * B0 ^ 2 * t ^ 5 -
        6 * B0 ^ 3 * t ^ 4 - 10 * B0 ^ 3 * t ^ 5) /
      ((1 + t) * (1 + B0 * t ^ 2) ^ 2 * (1 - t ^ 2 + 4 * B0 * t ^ 2)) := by
  intro p q e00 e33 e03 detE detH h00 h11 h01 x10 x13 x02 x32 F_half D_val F_one B0
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hp_pos : 0 < p := by simp only [p]; linarith
  have hq_pos : 0 < q := by simp only [q]; linarith
  have hdetH_pos : 0 < detH := by
    simp only [detH]
    have : 0 ≤ t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2 := by positivity
    nlinarith [mul_pos hp_pos hq_pos]
  have hdetE_pos : 0 < detE := by
    simp only [detE]
    have : 0 ≤ 16 * t ^ 2 * c ^ 2 * s ^ 2 := by positivity
    positivity
  have hneH : detH ≠ 0 := ne_of_gt hdetH_pos
  have hneE : detE ≠ 0 := ne_of_gt hdetE_pos
  have hnePQ : p * q ≠ 0 := ne_of_gt (mul_pos hp_pos hq_pos)
  have hne4 : 1 + t ≠ 0 := by linarith
  have hne5 : 1 + B0 * t ^ 2 ≠ 0 := by simp only [B0]; positivity
  have hne6 : 1 - t ^ 2 + 4 * B0 * t ^ 2 ≠ 0 := by
    simp only [B0]
    have : 0 ≤ 4 * (4 * c ^ 2 * s ^ 2) * t ^ 2 := by positivity
    linarith
  let n10 : ℝ := t * p * (c * h00 + s * h01)
  let n13 : ℝ := t * p * (c * h01 + s * h11)
  let n02 : ℝ := t * q * (h00 * s + h01 * c)
  let n32 : ℝ := t * q * (h01 * s + h11 * c)
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
  have hs6 : s ^ 6 = (1 - c ^ 2) ^ 3 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs2]
  have hs8 : s ^ 8 = (1 - c ^ 2) ^ 4 := by rw [show s ^ 8 = (s ^ 2) ^ 4 by ring, hs2]
  have hFhalf_eq : F_half = t ^ 2 := odd_trace_val_identity t c s hcs ht0 ht1
  have hD_eq : D_val = 2 * t ^ 2 * (1 - t) * (1 + B0 * t + 3 * B0 * t ^ 2 - B0 ^ 2 * t ^ 3) /
      (1 + B0 * t ^ 2) ^ 2 := by
    have hD1 : D_val = 4 * (n02 * (e00 * n02 + e03 * n32) + n10 * (p * q * n10) +
        n13 * (p * q * n13) + n32 * (e03 * n02 + e33 * n32)) / detH ^ 2 := by
      simp only [D_val, x10, x13, x02, x32, n10, n13, n02, n32]; field_simp [hneH]
    have hdetH_B : detH = (1 - t ^ 2) / 4 * (1 + B0 * t ^ 2) := by
      simp only [detH, B0, p, q]; ring
    have hnum_D : 4 * (n02 * (e00 * n02 + e03 * n32) + n10 * (p * q * n10) +
        n13 * (p * q * n13) + n32 * (e03 * n02 + e33 * n32)) =
        2 * t ^ 2 * (1 - t) * (1 + B0 * t + 3 * B0 * t ^ 2 - B0 ^ 2 * t ^ 3) *
          ((1 - t ^ 2) / 4) ^ 2 := by
      have hA : n02 * (e00 * n02 + e03 * n32) + n32 * (e03 * n02 + e33 * n32) =
          t ^ 2 * q ^ 2 * (e00 * (h00 * s + h01 * c) ^ 2 +
            2 * e03 * (h00 * s + h01 * c) * (h01 * s + h11 * c) +
            e33 * (h01 * s + h11 * c) ^ 2) := by
        dsimp only [n02, n32]; ring
      have hB : n10 * (p * q * n10) + n13 * (p * q * n13) =
          t ^ 2 * p ^ 3 * q * ((c * h00 + s * h01) ^ 2 + (c * h01 + s * h11) ^ 2) := by
        dsimp only [n10, n13]; ring
      have hB_val : (c * h00 + s * h01) ^ 2 + (c * h01 + s * h11) ^ 2 =
          (t - 1) ^ 2 * (B0 * t ^ 2 + 2 * B0 * t + 1) / 4 := by
        dsimp only [h00, h11, h01, B0, q]; ring_nf; rw [hs4, hs2]; ring
      have hA_simp : e00 * (h00 * s + h01 * c) ^ 2 +
          2 * e03 * (h00 * s + h01 * c) * (h01 * s + h11 * c) +
          e33 * (h01 * s + h11 * c) ^ 2 =
          (t - 1) * (t + 1) ^ 2 * (2 * B0 ^ 2 * t ^ 3 + B0 * t ^ 3 - 3 * B0 * t ^ 2 + t - 1) / 16 := by
        dsimp only [e00, e33, e03, h00, h11, h01, B0, p, q]
        ring_nf; rw [hs8, hs6, hs4, hs2]; ring
      rw [show n02 * (e00 * n02 + e03 * n32) + n10 * (p * q * n10) +
          n13 * (p * q * n13) + n32 * (e03 * n02 + e33 * n32) =
          (n02 * (e00 * n02 + e03 * n32) + n32 * (e03 * n02 + e33 * n32)) +
          (n10 * (p * q * n10) + n13 * (p * q * n13)) by ring, hA, hB, hA_simp, hB_val]
      dsimp only [p, q]; ring
    rw [hD1, hdetH_B, hnum_D]
    have h1t_ne : (1 - t ^ 2) / 4 ≠ 0 := by linarith
    field_simp [hne5, h1t_ne]
  have hF1_eq : F_one = 2 * t ^ 2 * (1 - t ^ 2 + B0 * t + 4 * B0 * t ^ 2 - B0 * t ^ 3) /
      ((1 + t) * (1 - t ^ 2 + 4 * B0 * t ^ 2)) := by
    have hF1' : F_one = ((t * q * s) ^ 2 * detE + (t * q * c) ^ 2 * detE +
        ((t * p * c) * ((t * p * c) * e33 + (t * p * s) * (-e03)) +
         (t * p * s) * ((t * p * c) * (-e03) + (t * p * s) * e00)) * (p * q)) /
        ((p * q) * detE) := by
      simp only [F_one]; field_simp [hneE, hnePQ]; ring
    rw [hF1', div_eq_div_iff (mul_ne_zero hnePQ hneE) (mul_ne_zero hne4 hne6)]
    dsimp only [e00, e33, e03, detE, B0, p, q]
    ring_nf; rw [hs6, hs4, hs2]; ring
  rw [hFhalf_eq, hD_eq, hF1_eq]
  set d4 : ℝ := 1 + t
  set d5 : ℝ := 1 + B0 * t ^ 2
  set d6 : ℝ := 1 - t ^ 2 + 4 * B0 * t ^ 2
  have hL_rat :
      t ^ 2 + 2 * t ^ 2 * (1 - t) * (1 + B0 * t + 3 * B0 * t ^ 2 - B0 ^ 2 * t ^ 3) / d5 ^ 2 / 2 -
        2 * t ^ 2 * (1 - t ^ 2 + B0 * t + 4 * B0 * t ^ 2 - B0 * t ^ 3) / (d4 * d6) =
      (t ^ 2 * d4 * d5 ^ 2 * d6 + t ^ 2 * (1 - t) * (1 + B0 * t + 3 * B0 * t ^ 2 - B0 ^ 2 * t ^ 3) * d4 * d6 -
        2 * t ^ 2 * (1 - t ^ 2 + B0 * t + 4 * B0 * t ^ 2 - B0 * t ^ 3) * d5 ^ 2) /
      (d4 * d5 ^ 2 * d6) := by
    field_simp [hne4, hne5, hne6]
  rw [hL_rat]
  congr 1
  dsimp only [d4, d5, d6]; ring

private theorem two_qubit_odd_endpoint_gap_nonneg (t c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (ht0 : 0 < t) (ht1 : t < 1) (ht2 : t ^ 2 = 1 / 2) :
    let B0 : ℝ := 4 * c ^ 2 * s ^ 2
    0 ≤ t ^ 3 * (1 - t) * (1 - t ^ 2 - B0 + 6 * B0 * t ^ 2 - 2 * B0 * t ^ 3 - 3 * B0 * t ^ 4 -
        B0 ^ 2 * t ^ 2 + 2 * B0 ^ 2 * t ^ 3 + 13 * B0 ^ 2 * t ^ 4 + 2 * B0 ^ 2 * t ^ 5 -
        6 * B0 ^ 3 * t ^ 4 - 10 * B0 ^ 3 * t ^ 5) /
      ((1 + t) * (1 + B0 * t ^ 2) ^ 2 * (1 - t ^ 2 + 4 * B0 * t ^ 2)) := by
  dsimp only
  set B0 : ℝ := 4 * c ^ 2 * s ^ 2
  have hB0_nn : 0 ≤ B0 := by positivity
  have hB0_le : B0 ≤ 1 := by
    have : 1 - B0 = (c ^ 2 - s ^ 2) ^ 2 := by
      simp only [B0]; linear_combination (c ^ 2 + s ^ 2 + 1) * hcs.symm
    nlinarith [sq_nonneg (c ^ 2 - s ^ 2)]
  have ht3 : t ^ 3 = t / 2 := by rw [show t ^ 3 = t ^ 2 * t by ring, ht2]; ring
  have ht4 : t ^ 4 = 1 / 4 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2]; ring
  have ht5 : t ^ 5 = t / 4 := by rw [show t ^ 5 = (t ^ 2) ^ 2 * t by ring, ht2]; ring
  have hbracket :
      1 - t ^ 2 - B0 + 6 * B0 * t ^ 2 - 2 * B0 * t ^ 3 - 3 * B0 * t ^ 4 -
      B0 ^ 2 * t ^ 2 + 2 * B0 ^ 2 * t ^ 3 + 13 * B0 ^ 2 * t ^ 4 + 2 * B0 ^ 2 * t ^ 5 -
      6 * B0 ^ 3 * t ^ 4 - 10 * B0 ^ 3 * t ^ 5 =
      (2 + (5 - 4 * t) * B0 + (5 - 4 * t) * B0 ^ 2 + (6 + 10 * t) * B0 ^ 2 * (1 - B0)) / 4 := by
    rw [ht5, ht4, ht3, ht2]; ring
  rw [hbracket]
  have h54t : 0 ≤ 5 - 4 * t := by linarith
  have h1B0 : 0 ≤ 1 - B0 := by linarith
  have h610t : 0 ≤ 6 + 10 * t := by linarith
  have hnum_nn : 0 ≤ (2 + (5 - 4 * t) * B0 + (5 - 4 * t) * B0 ^ 2 +
      (6 + 10 * t) * B0 ^ 2 * (1 - B0)) / 4 := by positivity
  have h1t_nn : 0 ≤ 1 - t := by linarith
  have hden_pos : 0 < (1 + t) * (1 + B0 * t ^ 2) ^ 2 * (1 - t ^ 2 + 4 * B0 * t ^ 2) := by
    have : 0 < 1 - t ^ 2 := by nlinarith
    have : 0 ≤ 4 * B0 * t ^ 2 := by positivity
    positivity
  positivity

private theorem two_qubit_even_endpoint_gap_id (t c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    let p : ℝ := (1 + t) / 2
    let q : ℝ := (1 - t) / 2
    let wE : ℝ := (1 + t ^ 2) / 2
    let detE : ℝ := (1 - t ^ 2) / 16 * (1 - t ^ 2 + 16 * t ^ 2 * c ^ 2 * s ^ 2)
    let denomE : ℝ := 2 * wE * detE
    let e00 : ℝ := p ^ 2 * c ^ 2 + q ^ 2 * s ^ 2
    let e33 : ℝ := q ^ 2 * c ^ 2 + p ^ 2 * s ^ 2
    let e03 : ℝ := t ^ 2 * c * s
    let c00 : ℝ := t * c * s
    let c03 : ℝ := t ^ 2 * s ^ 2
    let c30 : ℝ := -(t ^ 2 * c ^ 2)
    let c33 : ℝ := -(t * c * s)
    let y00 : ℝ := (detE * c00 + (e33 * c00 - e03 * c30) * e33 + (e33 * c03 - e03 * c33) * (-e03)) / denomE
    let y03 : ℝ := (detE * c03 + (e33 * c00 - e03 * c30) * (-e03) + (e33 * c03 - e03 * c33) * e00) / denomE
    let y30 : ℝ := (detE * c30 + (-e03 * c00 + e00 * c30) * e33 + (-e03 * c03 + e00 * c33) * (-e03)) / denomE
    let y33 : ℝ := (detE * c33 + (-e03 * c00 + e00 * c30) * (-e03) + (-e03 * c03 + e00 * c33) * e00) / denomE
    let F_half : ℝ := y00 * c00 + y03 * c03 + y30 * c30 + y33 * c33
    let D_val : ℝ := 4 * (y00 * (e00 * y00 + e03 * y30) + y03 * (e00 * y03 + e03 * y33) +
      y30 * (e03 * y00 + e33 * y30) + y33 * (e03 * y03 + e33 * y33))
    let F_one : ℝ := c00 * (c00 * (e33 / detE) + c03 * (-e03 / detE)) +
      c03 * (c00 * (-e03 / detE) + c03 * (e00 / detE)) +
      c30 * (c30 * (e33 / detE) + c33 * (-e03 / detE)) +
      c33 * (c30 * (-e03 / detE) + c33 * (e00 / detE))
    let B0 : ℝ := 4 * c ^ 2 * s ^ 2
    F_half + D_val / 2 - F_one =
      4 * t ^ 5 * (1 - t) ^ 2 * ((1 - t) + 2 * B0 * t * (1 + t)) /
      ((1 + t) * (1 + t ^ 2) ^ 2 * (1 - t ^ 2 + 4 * B0 * t ^ 2)) := by
  intro p q wE detE denomE e00 e33 e03 c00 c03 c30 c33 y00 y03 y30 y33 F_half D_val F_one B0
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hdetE_pos : 0 < detE := by
    simp only [detE]
    have : 0 ≤ 16 * t ^ 2 * c ^ 2 * s ^ 2 := by positivity
    positivity
  have hwE_pos : 0 < wE := by simp only [wE]; positivity
  have hdenomE_pos : 0 < denomE := by simp only [denomE]; positivity
  have hneE : detE ≠ 0 := ne_of_gt hdetE_pos
  have hneD : denomE ≠ 0 := ne_of_gt hdenomE_pos
  have hne1 : 1 + t ^ 2 ≠ 0 := by positivity
  have hne3 : 1 + t ≠ 0 := by linarith
  have hne4 : 1 - t ^ 2 + 4 * B0 * t ^ 2 ≠ 0 := by
    simp only [B0]
    have : 0 ≤ 4 * (4 * c ^ 2 * s ^ 2) * t ^ 2 := by positivity
    linarith
  let n00 : ℝ := detE * c00 + (e33 * c00 - e03 * c30) * e33 + (e33 * c03 - e03 * c33) * (-e03)
  let n03 : ℝ := detE * c03 + (e33 * c00 - e03 * c30) * (-e03) + (e33 * c03 - e03 * c33) * e00
  let n30 : ℝ := detE * c30 + (-e03 * c00 + e00 * c30) * e33 + (-e03 * c03 + e00 * c33) * (-e03)
  let n33 : ℝ := detE * c33 + (-e03 * c00 + e00 * c30) * (-e03) + (-e03 * c03 + e00 * c33) * e00
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
  have hs6 : s ^ 6 = (1 - c ^ 2) ^ 3 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs2]
  have hs8 : s ^ 8 = (1 - c ^ 2) ^ 4 := by rw [show s ^ 8 = (s ^ 2) ^ 4 by ring, hs2]
  have hs10 : s ^ 10 = (1 - c ^ 2) ^ 5 := by rw [show s ^ 10 = (s ^ 2) ^ 5 by ring, hs2]
  have hs12 : s ^ 12 = (1 - c ^ 2) ^ 6 := by rw [show s ^ 12 = (s ^ 2) ^ 6 by ring, hs2]
  have hFhalf_eq : F_half = t ^ 2 - t ^ 2 * (1 - t ^ 2) ^ 2 * (1 - B0) /
      ((1 + t ^ 2) * (1 - t ^ 2 + 4 * B0 * t ^ 2)) := by
    have hgap := even_trace_gap_identity t c s hcs ht0 ht1
    dsimp only at hgap
    have hB0 : (c ^ 2 - s ^ 2) ^ 2 = 1 - B0 := by
      simp only [B0]; linear_combination (c ^ 2 + s ^ 2 + 1) * hcs
    have h1 : t ^ 2 * (1 - t ^ 2) ^ 3 * (c ^ 2 - s ^ 2) ^ 2 / (16 * (1 + t ^ 2) * detE) =
        t ^ 2 * (1 - t ^ 2) ^ 2 * (1 - B0) / ((1 + t ^ 2) * (1 - t ^ 2 + 4 * B0 * t ^ 2)) := by
      rw [hB0]; simp only [detE, B0]
      have hne1t : 1 - t ^ 2 ≠ 0 := ne_of_gt h1t
      field_simp [hne1, hne4, hne1t]; ring
    linarith [hgap, h1]
  have hD_eq : D_val = 2 * t ^ 2 * (1 - t) *
      (B0 + B0 * t + 4 * B0 * t ^ 2 + 4 * B0 * t ^ 3 + 11 * B0 * t ^ 4 - 5 * B0 * t ^ 5 +
        2 * t ^ 2 - 2 * t ^ 3 - 2 * t ^ 4 + 2 * t ^ 5) /
      ((1 + t ^ 2) ^ 2 * (1 - t ^ 2 + 4 * B0 * t ^ 2)) := by
    have hD1 : D_val = 4 * (n00 * (e00 * n00 + e03 * n30) + n03 * (e00 * n03 + e03 * n33) +
        n30 * (e03 * n00 + e33 * n30) + n33 * (e03 * n03 + e33 * n33)) / denomE ^ 2 := by
      simp only [D_val, y00, y03, y30, y33, n00, n03, n30, n33]; field_simp [hneD]
    let m00 : ℝ := c * s * t * (4 * c ^ 2 * t ^ 3 + 4 * c ^ 2 * t - 2 * t ^ 3 - 3 * t ^ 2 - 2 * t - 1)
    let m03 : ℝ := t ^ 2 * (c - 1) * (c + 1) * (8 * c ^ 2 * t ^ 2 - t ^ 2 + 1)
    let m30 : ℝ := -c ^ 2 * t ^ 2 * (8 * c ^ 2 * t ^ 2 - 7 * t ^ 2 - 1)
    let m33 : ℝ := c * s * t * (4 * c ^ 2 * t ^ 3 + 4 * c ^ 2 * t - 2 * t ^ 3 + 3 * t ^ 2 - 2 * t + 1)
    have hs3 : s ^ 3 = s * (1 - c ^ 2) := by rw [show s ^ 3 = s * s ^ 2 by ring, hs2]
    have hs5 : s ^ 5 = s * (1 - c ^ 2) ^ 2 := by rw [show s ^ 5 = s * (s ^ 2) ^ 2 by ring, hs2]
    have hn00 : n00 = -((1 - t ^ 2) / 8) * m00 := by
      dsimp only [n00, m00, c00, c03, c30, c33, e00, e33, e03, detE, p, q]
      ring_nf; rw [hs5, hs3]; ring
    have hn03 : n03 = -((1 - t ^ 2) / 8) * m03 := by
      dsimp only [n03, m03, c00, c03, c30, c33, e00, e33, e03, detE, p, q]
      ring_nf; rw [hs6, hs4, hs2]; ring
    have hn30 : n30 = -((1 - t ^ 2) / 8) * m30 := by
      dsimp only [n30, m30, c00, c03, c30, c33, e00, e33, e03, detE, p, q]
      ring_nf; rw [hs4, hs2]; ring
    have hn33 : n33 = -((1 - t ^ 2) / 8) * m33 := by
      dsimp only [n33, m33, c00, c03, c30, c33, e00, e33, e03, detE, p, q]
      ring_nf; rw [hs5, hs3]; ring
    have hdenomE_f : denomE = ((1 - t ^ 2) / 16) * ((1 + t ^ 2) * (1 - t ^ 2 + 4 * B0 * t ^ 2)) := by
      dsimp only [denomE, wE, detE, B0]; ring
    have hnum_m : 16 * (m00 * (e00 * m00 + e03 * m30) + m03 * (e00 * m03 + e03 * m33) +
        m30 * (e03 * m00 + e33 * m30) + m33 * (e03 * m03 + e33 * m33)) =
        2 * t ^ 2 * (1 - t) *
          (B0 + B0 * t + 4 * B0 * t ^ 2 + 4 * B0 * t ^ 3 + 11 * B0 * t ^ 4 - 5 * B0 * t ^ 5 +
            2 * t ^ 2 - 2 * t ^ 3 - 2 * t ^ 4 + 2 * t ^ 5) *
          (1 - t ^ 2 + 4 * B0 * t ^ 2) := by
      dsimp only [m00, m03, m30, m33, e00, e33, e03, B0, p, q]
      ring_nf; rw [hs4, hs2]; ring
    rw [hD1, hn00, hn03, hn30, hn33, hdenomE_f]
    have h1t_ne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1t
    calc
      4 * (-((1 - t ^ 2) / 8) * m00 * (e00 * (-((1 - t ^ 2) / 8) * m00) + e03 * (-((1 - t ^ 2) / 8) * m30)) +
          -((1 - t ^ 2) / 8) * m03 * (e00 * (-((1 - t ^ 2) / 8) * m03) + e03 * (-((1 - t ^ 2) / 8) * m33)) +
          -((1 - t ^ 2) / 8) * m30 * (e03 * (-((1 - t ^ 2) / 8) * m00) + e33 * (-((1 - t ^ 2) / 8) * m30)) +
          -((1 - t ^ 2) / 8) * m33 * (e03 * (-((1 - t ^ 2) / 8) * m03) + e33 * (-((1 - t ^ 2) / 8) * m33))) /
        ((1 - t ^ 2) / 16 * ((1 + t ^ 2) * (1 - t ^ 2 + 4 * B0 * t ^ 2))) ^ 2
        = 16 * (m00 * (e00 * m00 + e03 * m30) + m03 * (e00 * m03 + e03 * m33) +
            m30 * (e03 * m00 + e33 * m30) + m33 * (e03 * m03 + e33 * m33)) /
          ((1 + t ^ 2) ^ 2 * (1 - t ^ 2 + 4 * B0 * t ^ 2) ^ 2) := by
            field_simp [h1t_ne, hne1, hne4]; ring
      _ = 2 * t ^ 2 * (1 - t) *
          (B0 + B0 * t + 4 * B0 * t ^ 2 + 4 * B0 * t ^ 3 + 11 * B0 * t ^ 4 - 5 * B0 * t ^ 5 +
            2 * t ^ 2 - 2 * t ^ 3 - 2 * t ^ 4 + 2 * t ^ 5) /
          ((1 + t ^ 2) ^ 2 * (1 - t ^ 2 + 4 * B0 * t ^ 2)) := by
            rw [hnum_m]; field_simp [hne1, hne4]
  have hF1_eq : F_one = 2 * t ^ 2 * (B0 * (1 + t + t ^ 2 + t ^ 3) + 2 * t ^ 2 * (1 - t)) /
      ((1 + t) * (1 - t ^ 2 + 4 * B0 * t ^ 2)) := by
    have hF1' : F_one = (c00 * (c00 * e33 + c03 * (-e03)) + c03 * (c00 * (-e03) + c03 * e00) +
        c30 * (c30 * e33 + c33 * (-e03)) + c33 * (c30 * (-e03) + c33 * e00)) / detE := by
      simp only [F_one]; field_simp [hneE]
    rw [hF1', div_eq_div_iff hneE (mul_ne_zero hne3 hne4)]
    dsimp only [c00, c03, c30, c33, e00, e33, e03, detE, B0, p, q]
    ring_nf; rw [hs8, hs6, hs4, hs2]; ring
  rw [hFhalf_eq, hD_eq, hF1_eq]
  set d1 : ℝ := 1 + t ^ 2
  set d3 : ℝ := 1 + t
  set d4 : ℝ := 1 - t ^ 2 + 4 * B0 * t ^ 2
  have hL_rat :
      t ^ 2 - t ^ 2 * (1 - t ^ 2) ^ 2 * (1 - B0) / (d1 * d4) +
        2 * t ^ 2 * (1 - t) *
          (B0 + B0 * t + 4 * B0 * t ^ 2 + 4 * B0 * t ^ 3 + 11 * B0 * t ^ 4 - 5 * B0 * t ^ 5 +
            2 * t ^ 2 - 2 * t ^ 3 - 2 * t ^ 4 + 2 * t ^ 5) / (d1 ^ 2 * d4) / 2 -
        2 * t ^ 2 * (B0 * (1 + t + t ^ 2 + t ^ 3) + 2 * t ^ 2 * (1 - t)) / (d3 * d4) =
      (t ^ 2 * d3 * d1 ^ 2 * d4 - t ^ 2 * (1 - t ^ 2) ^ 2 * (1 - B0) * d3 * d1 +
        t ^ 2 * (1 - t) *
          (B0 + B0 * t + 4 * B0 * t ^ 2 + 4 * B0 * t ^ 3 + 11 * B0 * t ^ 4 - 5 * B0 * t ^ 5 +
            2 * t ^ 2 - 2 * t ^ 3 - 2 * t ^ 4 + 2 * t ^ 5) * d3 -
        2 * t ^ 2 * (B0 * (1 + t + t ^ 2 + t ^ 3) + 2 * t ^ 2 * (1 - t)) * d1 ^ 2) /
      (d3 * d1 ^ 2 * d4) := by
    field_simp [hne1, hne3, hne4]
  rw [hL_rat]
  congr 1
  dsimp only [d1, d3, d4]; ring

private theorem depol_two_use_endpoint_canonical
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    let t : ℝ := 1 / Real.sqrt 2
    let 𝒜 := (depolChannel t inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow 2
    let a : Fin (2 ^ 2) → ℂ := ![(c : ℂ), 0, 0, (s : ℂ)]
    (∀ y : Fin (2 ^ 2) → ℂ, (star y ⬝ᵥ (endpointOpF 𝒜 a (1 / 2) *ᵥ y)).re ≤ normSq y / 2) ∧
    (∀ y : Fin (2 ^ 2) → ℂ,
      (star y ⬝ᵥ (endpointOpF 𝒜 a 1 *ᵥ y)).re ≤
        (star y ⬝ᵥ (endpointOpF 𝒜 a (1 / 2) *ᵥ y)).re +
        (star y ⬝ᵥ (endpointOpD 𝒜 a *ᵥ y)).re / 2) := by
  set t : ℝ := 1 / Real.sqrt 2
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact (div_lt_one (by positivity)).mpr h1
  have ht2 : t ^ 2 = 1 / 2 := by
    simp only [t, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  set 𝒜 := (depolChannel t inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow 2
  set a : Fin (2 ^ 2) → ℂ := ![(c : ℂ), 0, 0, (s : ℂ)]
  have ha_unit : IsUnitVec a := by
    unfold IsUnitVec normSq
    simp [a, Fin.sum_univ_four, Complex.normSq_ofReal, ← sq, hcs]
  have ha_pd : (𝒜.apply (ketBra a a)).PosDef :=
    depolChannel_tensorPow_posDef 2 t inv_sqrt_two_nonneg ht1 a ha_unit
  set e1 : Fin (2 ^ 2) → ℂ := ![(0 : ℂ), 1, 0, 0]
  set e2 : Fin (2 ^ 2) → ℂ := ![(0 : ℂ), 0, 1, 0]
  set e3 : Fin (2 ^ 2) → ℂ := ![(s : ℂ), 0, 0, -(c : ℂ)]
  set p : ℝ := (1 + t) / 2
  set q : ℝ := (1 - t) / 2
  have hp_pos : 0 < p := by simp only [p]; linarith
  have hq_pos : 0 < q := by simp only [q]; linarith
  have hpq_ne : p * q ≠ 0 := ne_of_gt (mul_pos hp_pos hq_pos)
  set e00 : ℝ := p ^ 2 * c ^ 2 + q ^ 2 * s ^ 2
  set e33 : ℝ := q ^ 2 * c ^ 2 + p ^ 2 * s ^ 2
  set e03 : ℝ := t ^ 2 * c * s
  set detH : ℝ := p * q + t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2
  have hdetH_pos : 0 < detH := by
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have : 0 ≤ t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2 := by positivity
    linarith [mul_pos hp_pos hq_pos]
  set h00 : ℝ := q + t * s ^ 2
  set h11 : ℝ := q + t * c ^ 2
  set h01 : ℝ := -t ^ 2 * c * s
  let x10 : ℝ := t * p * (c * h00 + s * h01) / detH
  let x13 : ℝ := t * p * (c * h01 + s * h11) / detH
  let x02 : ℝ := t * q * (h00 * s + h01 * c) / detH
  let x32 : ℝ := t * q * (h01 * s + h11 * c) / detH
  set wE : ℝ := (1 + t ^ 2) / 2
  set detE : ℝ := (1 - t ^ 2) / 16 * (1 - t ^ 2 + 16 * t ^ 2 * c ^ 2 * s ^ 2)
  have hdetE_pos : 0 < detE := by
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have : 0 ≤ 16 * t ^ 2 * c ^ 2 * s ^ 2 := by positivity
    positivity
  set denomE : ℝ := 2 * wE * detE
  have hdenomE_pos : 0 < denomE := by
    have : 0 < wE := by simp only [wE]; positivity
    positivity
  let c00 : ℝ := t * c * s
  let c03 : ℝ := t ^ 2 * s ^ 2
  let c30 : ℝ := -(t ^ 2 * c ^ 2)
  let c33 : ℝ := -(t * c * s)
  let y00 : ℝ := (detE * c00 + (e33 * c00 - e03 * c30) * e33 + (e33 * c03 - e03 * c33) * (-e03)) / denomE
  let y03 : ℝ := (detE * c03 + (e33 * c00 - e03 * c30) * (-e03) + (e33 * c03 - e03 * c33) * e00) / denomE
  let y30 : ℝ := (detE * c30 + (-e03 * c00 + e00 * c30) * e33 + (-e03 * c03 + e00 * c33) * (-e03)) / denomE
  let y33 : ℝ := (detE * c33 + (-e03 * c00 + e00 * c30) * (-e03) + (-e03 * c03 + e00 * c33) * e00) / denomE
  let ρ_exp : Mat (2 ^ 2) :=
    ![![(e00 : ℂ), 0, 0, (e03 : ℂ)],
      ![0, ((p * q : ℝ) : ℂ), 0, 0],
      ![0, 0, ((p * q : ℝ) : ℂ), 0],
      ![(e03 : ℂ), 0, 0, (e33 : ℂ)]]
  let ρInv_exp : Mat (2 ^ 2) :=
    ![![((e33 / detE : ℝ) : ℂ), 0, 0, ((-e03 / detE : ℝ) : ℂ)],
      ![0, ((1 / (p * q) : ℝ) : ℂ), 0, 0],
      ![0, 0, ((1 / (p * q) : ℝ) : ℂ), 0],
      ![((-e03 / detE : ℝ) : ℂ), 0, 0, ((e00 / detE : ℝ) : ℂ)]]
  let C1_exp : Mat (2 ^ 2) :=
    ![![0, 0, ((t * q * s : ℝ) : ℂ), 0],
      ![((t * p * c : ℝ) : ℂ), 0, 0, ((t * p * s : ℝ) : ℂ)],
      ![0, 0, 0, 0],
      ![0, 0, ((t * q * c : ℝ) : ℂ), 0]]
  let C2_exp : Mat (2 ^ 2) :=
    ![![0, ((t * q * s : ℝ) : ℂ), 0, 0],
      ![0, 0, 0, 0],
      ![((t * p * c : ℝ) : ℂ), 0, 0, ((t * p * s : ℝ) : ℂ)],
      ![0, ((t * q * c : ℝ) : ℂ), 0, 0]]
  let C3_exp : Mat (2 ^ 2) :=
    ![![(c00 : ℂ), 0, 0, (c03 : ℂ)],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![(c30 : ℂ), 0, 0, (c33 : ℂ)]]
  let X0 : Mat (2 ^ 2) := ((1 / 2 : ℝ) : ℂ) • (1 : Mat (2 ^ 2))
  let X1 : Mat (2 ^ 2) :=
    ![![0, 0, (x02 : ℂ), 0], ![(x10 : ℂ), 0, 0, (x13 : ℂ)], ![0, 0, 0, 0], ![0, 0, (x32 : ℂ), 0]]
  let X2 : Mat (2 ^ 2) :=
    ![![0, (x02 : ℂ), 0, 0], ![0, 0, 0, 0], ![(x10 : ℂ), 0, 0, (x13 : ℂ)], ![0, (x32 : ℂ), 0, 0]]
  let X3 : Mat (2 ^ 2) :=
    ![![(y00 : ℂ), 0, 0, (y03 : ℂ)], ![0, 0, 0, 0], ![0, 0, 0, 0], ![(y30 : ℂ), 0, 0, (y33 : ℂ)]]
  obtain ⟨hρ_eq', hC1_eq', hC2_eq', hC3_eq'⟩ :=
    depol_two_use_canonical_apply t inv_sqrt_two_nonneg inv_sqrt_two_le_one c s hcs
  have hρ_eq : 𝒜.apply (ketBra a a) = ρ_exp := hρ_eq'
  have hC1_eq : 𝒜.apply (ketBra e1 a) = C1_exp := hC1_eq'
  have hC2_eq : 𝒜.apply (ketBra e2 a) = C2_exp := hC2_eq'
  have hC3_eq : 𝒜.apply (ketBra e3 a) = C3_exp := hC3_eq'
  have hdetE_eq : e00 * e33 - e03 ^ 2 = detE := by
    have hcs2 : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hcs]; ring
    simp only [e00, e33, e03, detE, p, q]
    linear_combination ((1 - t ^ 2) ^ 2 / 16) * hcs2
  have hinv_exp : ρ_exp * ρInv_exp = 1 :=
    rho4_inv_mul e00 e33 e03 (p * q) detE hdetE_eq (ne_of_gt hdetE_pos) hpq_ne
  have hinv_eq : 𝒜.apply (ketBra a a) * ρInv_exp = 1 := by rw [hρ_eq]; exact hinv_exp
  have hinv_comm : ρInv_exp * ρ_exp = 1 := mul_eq_one_comm.mp hinv_exp
  have hρ_herm : ρ_expᴴ = ρ_exp := by
    rw [← hρ_eq]; exact apply_ketBra_self_isHermitian 𝒜 a
  -- Verify Sylvester equations for X0, X1, X2, X3
  have hsylv0 : ρ_exp * X0 + X0 * ρ_exp = ρ_exp := by
    simp only [X0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, ← add_smul]
    norm_num
  have he00_pq : e00 + p * q = h11 := by
    simp only [e00, h11, p, q]; linear_combination ((1 - t) ^ 2 / 4) * hcs
  have he33_pq : e33 + p * q = h00 := by
    simp only [e33, h00, p, q]; linear_combination ((1 - t) ^ 2 / 4) * hcs
  have hdetH_eq : h11 * h00 - h01 ^ 2 = detH := by
    simp only [h11, h00, h01, detH, p, q]; linear_combination (t * (1 - t) / 2) * hcs
  have he03_neg : e03 = -h01 := by simp only [e03, h01]; ring
  have hH_eq1 : (e00 + p * q) * x10 + e03 * x13 = t * p * c := by
    rw [he00_pq, he03_neg]
    have h := inv2_sym_mul1 h11 h00 h01 detH (t * p * c) (t * p * s) hdetH_eq (ne_of_gt hdetH_pos)
    rw [← h]; simp only [x10, x13]; ring
  have hH_eq2 : e03 * x10 + (e33 + p * q) * x13 = t * p * s := by
    rw [he33_pq, he03_neg]
    have h := inv2_sym_mul2 h11 h00 h01 detH (t * p * c) (t * p * s) hdetH_eq (ne_of_gt hdetH_pos)
    rw [← h]; simp only [x10, x13]; ring
  have hH_eq3 : (e00 + p * q) * x02 + e03 * x32 = t * q * s := by
    rw [he00_pq, he03_neg]
    have h := inv2_sym_mul1 h11 h00 h01 detH (t * q * s) (t * q * c) hdetH_eq (ne_of_gt hdetH_pos)
    rw [← h]; simp only [x02, x32]; ring
  have hH_eq4 : e03 * x02 + (e33 + p * q) * x32 = t * q * c := by
    rw [he33_pq, he03_neg]
    have h := inv2_sym_mul2 h11 h00 h01 detH (t * q * s) (t * q * c) hdetH_eq (ne_of_gt hdetH_pos)
    rw [← h]; simp only [x02, x32]; ring
  have hsylv1 : ρ_exp * X1 + X1 * ρ_exp = C1_exp :=
    sylv4_odd1 e00 e33 e03 (p * q) x02 x10 x13 x32 (t * q * s) (t * p * c) (t * p * s) (t * q * c)
      hH_eq1 hH_eq2 hH_eq3 hH_eq4
  have hsylv2 : ρ_exp * X2 + X2 * ρ_exp = C2_exp :=
    sylv4_odd2 e00 e33 e03 (p * q) x02 x10 x13 x32 (t * q * s) (t * p * c) (t * p * s) (t * q * c)
      hH_eq1 hH_eq2 hH_eq3 hH_eq4
  have hsylv3 : ρ_exp * X3 + X3 * ρ_exp = C3_exp := by
    have he_tr : e00 + e33 = wE := by
      simp only [e00, e33, wE, p, q]; linear_combination ((1 + t ^ 2) / 2) * hcs
    obtain ⟨hs3_00, hs3_03, hs3_30, hs3_33⟩ :=
      sylv2_alg e00 e33 e03 wE detE c00 c03 c30 c33 hdetE_eq he_tr (ne_of_gt hdenomE_pos)
    exact sylv4_even e00 e33 e03 (p * q) y00 y03 y30 y33 c00 c03 c30 c33
      hs3_00 hs3_03 hs3_30 hs3_33
  -- Traces of C1, C2, C3 are 0, and Tr(ρ_exp) = 1
  have htr_ρ : ρ_exp.trace = 1 := by
    rw [← hρ_eq, 𝒜.apply_trace, ketBra_trace_self, ha_unit]; simp
  have htr_C1 : C1_exp.trace = 0 := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, C1_exp]
  have htr_C2 : C2_exp.trace = 0 := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, C2_exp]
  have htr_C3 : C3_exp.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, C3_exp, c00, c33]
  -- Helper: Tr(X_kᴴ * ρ_exp) = 0 and Tr(ρ_exp * X_k) = 0 for k = 1, 2, 3
  have htr_sylv_zero : ∀ (Xk Ck : Mat (2 ^ 2)),
      ρ_exp * Xk + Xk * ρ_exp = Ck → Ck.trace = 0 →
      (ρ_exp * Xk).trace = 0 ∧ (Xkᴴ * ρ_exp).trace = 0 ∧ Ckᴴ.trace = 0 := by
    intro Xk Ck hs htrC
    have h1 : (ρ_exp * Xk).trace = 0 := by
      have hsum : (ρ_exp * Xk + Xk * ρ_exp).trace = 0 := by rw [hs, htrC]
      rw [Matrix.trace_add, Matrix.trace_mul_comm Xk ρ_exp] at hsum
      linear_combination hsum / 2
    have hCh : Ckᴴ.trace = 0 := by rw [Matrix.trace_conjTranspose, htrC, star_zero]
    have h2 : (Xkᴴ * ρ_exp).trace = 0 := by
      have : (ρ_exp * Xk)ᴴ = Xkᴴ * ρ_exp := by rw [Matrix.conjTranspose_mul, hρ_herm]
      rw [← this, Matrix.trace_conjTranspose, h1, star_zero]
    exact ⟨h1, h2, hCh⟩
  obtain ⟨htr_ρX1, htr_X1ρ, htr_C1h⟩ := htr_sylv_zero X1 C1_exp hsylv1 htr_C1
  obtain ⟨htr_ρX2, htr_X2ρ, htr_C2h⟩ := htr_sylv_zero X2 C2_exp hsylv2 htr_C2
  obtain ⟨htr_ρX3, htr_X3ρ, htr_C3h⟩ := htr_sylv_zero X3 C3_exp hsylv3 htr_C3
  -- Block products ρ * X_k and C_k * ρInv
  have hρX1 := mul_block_odd1 e00 e33 e03 (p * q) x02 x10 x13 x32
  have hρX2 := mul_block_odd2 e00 e33 e03 (p * q) x02 x10 x13 x32
  have hρX3 := mul_block_even e00 e33 e03 (p * q) y00 y03 y30 y33
  have hC1Inv := odd1_mul_block (e33 / detE) (e00 / detE) (-e03 / detE) (1 / (p * q))
    (t * q * s) (t * p * c) (t * p * s) (t * q * c)
  have hC2Inv := odd2_mul_block (e33 / detE) (e00 / detE) (-e03 / detE) (1 / (p * q))
    (t * q * s) (t * p * c) (t * p * s) (t * q * c)
  have hC3Inv := even_mul_block (e33 / detE) (e00 / detE) (-e03 / detE) (1 / (p * q))
    c00 c03 c30 c33
  -- Diagonal values for F(1/2), D, F(1) on {a, e1, e2, e3}
  have hFhalf_0 : (X0ᴴ * ρ_exp).trace.re = 1 / 2 := by
    simp only [X0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, htr_ρ, smul_eq_mul, mul_one, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_re]
  have hD_0 : 4 * (X0ᴴ * ρ_exp * X0).trace.re = 1 := by
    simp only [X0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul, htr_ρ, smul_eq_mul,
      mul_one, Complex.star_def, Complex.conj_ofReal]
    norm_num
  have hF1_0 : (ρ_exp * ρInv_exp * ρ_expᴴ).trace.re = 1 := by
    rw [hinv_exp, Matrix.one_mul, hρ_herm, htr_ρ]; simp
  have hFhalf_1 : (X1ᴴ * C1_exp).trace.re = 1 / 2 := by
    rw [trace_odd1_real x02 x10 x13 x32 (t * q * s) (t * p * c) (t * p * s) (t * q * c),
      odd_trace_val_identity t c s hcs ht0 ht1, ht2]
  have hFhalf_2 : (X2ᴴ * C2_exp).trace.re = 1 / 2 := by
    rw [trace_odd2_real x02 x10 x13 x32 (t * q * s) (t * p * c) (t * p * s) (t * q * c),
      odd_trace_val_identity t c s hcs ht0 ht1, ht2]
  have hFhalf_3_le : (X3ᴴ * C3_exp).trace.re ≤ 1 / 2 := by
    have hval : t ^ 2 - (X3ᴴ * C3_exp).trace.re =
        t ^ 2 * (1 - t ^ 2) ^ 3 * (c ^ 2 - s ^ 2) ^ 2 / (16 * (1 + t ^ 2) * detE) := by
      rw [trace_even_real y00 y03 y30 y33 c00 c03 c30 c33]
      exact even_trace_gap_identity t c s hcs ht0 ht1
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht0, ht1]
    have hnum : 0 ≤ t ^ 2 * (1 - t ^ 2) ^ 3 * (c ^ 2 - s ^ 2) ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg t) (pow_nonneg h1t 3)) (sq_nonneg _)
    have hden : 0 < 16 * (1 + t ^ 2) * detE :=
      mul_pos (mul_pos (by norm_num) (add_pos zero_lt_one (sq_pos_of_pos ht0))) hdetE_pos
    have hnn := div_nonneg hnum (le_of_lt hden)
    linarith only [hval, hnn, ht2]
  have hgap_1 : 0 ≤ (X1ᴴ * C1_exp).trace.re + 4 * (X1ᴴ * ρ_exp * X1).trace.re / 2 -
      (C1_exp * ρInv_exp * C1_expᴴ).trace.re := by
    rw [Matrix.mul_assoc X1ᴴ ρ_exp X1, hρX1, Matrix.trace_mul_comm (C1_exp * ρInv_exp) C1_expᴴ, hC1Inv,
      trace_odd1_real x02 x10 x13 x32 (t * q * s) (t * p * c) (t * p * s) (t * q * c),
      trace_odd1_real x02 x10 x13 x32 (e00 * x02 + e03 * x32) (p * q * x10) (p * q * x13) (e03 * x02 + e33 * x32),
      trace_odd1_real (t * q * s) (t * p * c) (t * p * s) (t * q * c)
        ((t * q * s) * (1 / (p * q)))
        ((t * p * c) * (e33 / detE) + (t * p * s) * (-e03 / detE))
        ((t * p * c) * (-e03 / detE) + (t * p * s) * (e00 / detE))
        ((t * q * c) * (1 / (p * q)))]
    rw [two_qubit_odd_endpoint_gap_id t c s hcs ht0 ht1]
    exact two_qubit_odd_endpoint_gap_nonneg t c s hcs ht0 ht1 ht2
  have hgap_2 : 0 ≤ (X2ᴴ * C2_exp).trace.re + 4 * (X2ᴴ * ρ_exp * X2).trace.re / 2 -
      (C2_exp * ρInv_exp * C2_expᴴ).trace.re := by
    rw [Matrix.mul_assoc X2ᴴ ρ_exp X2, hρX2, Matrix.trace_mul_comm (C2_exp * ρInv_exp) C2_expᴴ, hC2Inv,
      trace_odd2_real x02 x10 x13 x32 (t * q * s) (t * p * c) (t * p * s) (t * q * c),
      trace_odd2_real x02 x10 x13 x32 (e00 * x02 + e03 * x32) (p * q * x10) (p * q * x13) (e03 * x02 + e33 * x32),
      trace_odd2_real (t * q * s) (t * p * c) (t * p * s) (t * q * c)
        ((t * q * s) * (1 / (p * q)))
        ((t * p * c) * (e33 / detE) + (t * p * s) * (-e03 / detE))
        ((t * p * c) * (-e03 / detE) + (t * p * s) * (e00 / detE))
        ((t * q * c) * (1 / (p * q)))]
    rw [two_qubit_odd_endpoint_gap_id t c s hcs ht0 ht1]
    exact two_qubit_odd_endpoint_gap_nonneg t c s hcs ht0 ht1 ht2
  have hgap_3 : 0 ≤ (X3ᴴ * C3_exp).trace.re + 4 * (X3ᴴ * ρ_exp * X3).trace.re / 2 -
      (C3_exp * ρInv_exp * C3_expᴴ).trace.re := by
    rw [Matrix.mul_assoc X3ᴴ ρ_exp X3, hρX3, Matrix.trace_mul_comm (C3_exp * ρInv_exp) C3_expᴴ, hC3Inv,
      trace_even_real y00 y03 y30 y33 c00 c03 c30 c33,
      trace_even_real y00 y03 y30 y33 (e00 * y00 + e03 * y30) (e00 * y03 + e03 * y33)
        (e03 * y00 + e33 * y30) (e03 * y03 + e33 * y33),
      trace_even_real c00 c03 c30 c33
        (c00 * (e33 / detE) + c03 * (-e03 / detE))
        (c00 * (-e03 / detE) + c03 * (e00 / detE))
        (c30 * (e33 / detE) + c33 * (-e03 / detE))
        (c30 * (-e03 / detE) + c33 * (e00 / detE))]
    rw [two_qubit_even_endpoint_gap_id t c s hcs ht0 ht1]
    have h1t : 0 ≤ 1 - t := by linarith only [ht1]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith only [ht0, ht1]
    have hB0_nn : 0 ≤ 4 * c ^ 2 * s ^ 2 := by positivity
    have hnum_nn : 0 ≤ 4 * t ^ 5 * (1 - t) ^ 2 * ((1 - t) + 2 * (4 * c ^ 2 * s ^ 2) * t * (1 + t)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt ht0) 5)) (sq_nonneg _))
        (add_nonneg h1t (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0_nn) (le_of_lt ht0)) (by linarith only [ht0])))
    have hden_pos : 0 < (1 + t) * (1 + t ^ 2) ^ 2 * (1 - t ^ 2 + 4 * (4 * c ^ 2 * s ^ 2) * t ^ 2) :=
      mul_pos (mul_pos (by linarith only [ht0]) (pow_pos (add_pos zero_lt_one (sq_pos_of_pos ht0)) 2))
        (add_pos_of_pos_of_nonneg h1t2 (mul_nonneg (mul_nonneg (by norm_num) hB0_nn) (sq_nonneg t)))
    exact div_nonneg hnum_nn (le_of_lt hden_pos)
  -- Helper: decompose any y : Fin (2^2) → ℂ in orthonormal basis {a, e1, e2, e3}
  have hdecomp : ∀ y : Fin (2 ^ 2) → ℂ,
      let α0 : ℂ := (c : ℂ) * y 0 + (s : ℂ) * y 3
      let α1 : ℂ := y 1
      let α2 : ℂ := y 2
      let α3 : ℂ := (s : ℂ) * y 0 - (c : ℂ) * y 3
      y = α0 • a + α1 • e1 + α2 • e2 + α3 • e3 ∧
      normSq y = Complex.normSq α0 + Complex.normSq α1 + Complex.normSq α2 + Complex.normSq α3 := by
    intro y α0 α1 α2 α3
    have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    constructor
    · ext i; fin_cases i <;> simp [α0, α1, α2, α3, a, e1, e2, e3]
      · linear_combination -y 0 * hcsC
      · linear_combination -y 3 * hcsC
    · have h03 : Complex.normSq α0 + Complex.normSq α3 =
          Complex.normSq (y 0) + Complex.normSq (y 3) := by
        have h1 : Complex.normSq ((c : ℂ) * y 0 + (s : ℂ) * y 3) +
            Complex.normSq ((s : ℂ) * y 0 - (c : ℂ) * y 3) =
            (c ^ 2 + s ^ 2) * (Complex.normSq (y 0) + Complex.normSq (y 3)) := by
          simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.mul_re,
            Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [hcs, one_mul] at h1; exact h1
      have hny : normSq y = Complex.normSq (y 0) + Complex.normSq (y 1) +
          Complex.normSq (y 2) + Complex.normSq (y 3) := by
        simp [normSq, Fin.sum_univ_four]
      linarith only [h03, hny]
  -- Cross-term vanishing helper for bilinear trace (Aᴴ * B).trace
  have hre_mul : ∀ (z x : ℂ), (z * (star z * x)).re = Complex.normSq z * x.re := by
    intro z x
    rw [← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hdiag_quad : ∀ (α0 α1 α2 α3 : ℂ) (A0 A1 A2 A3 B0 B1 B2 B3 : Mat (2 ^ 2)),
      (A0ᴴ * B1).trace = 0 → (A0ᴴ * B2).trace = 0 → (A0ᴴ * B3).trace = 0 →
      (A1ᴴ * B0).trace = 0 → (A1ᴴ * B2).trace = 0 → (A1ᴴ * B3).trace = 0 →
      (A2ᴴ * B0).trace = 0 → (A2ᴴ * B1).trace = 0 → (A2ᴴ * B3).trace = 0 →
      (A3ᴴ * B0).trace = 0 → (A3ᴴ * B1).trace = 0 → (A3ᴴ * B2).trace = 0 →
      ((α0 • A0 + α1 • A1 + α2 • A2 + α3 • A3)ᴴ *
       (α0 • B0 + α1 • B1 + α2 • B2 + α3 • B3)).trace.re =
        Complex.normSq α0 * (A0ᴴ * B0).trace.re +
        Complex.normSq α1 * (A1ᴴ * B1).trace.re +
        Complex.normSq α2 * (A2ᴴ * B2).trace.re +
        Complex.normSq α3 * (A3ᴴ * B3).trace.re := by
    intro α0 α1 α2 α3 A0 A1 A2 A3 B0 B1 B2 B3
      h01 h02 h03 h10 h12 h13 h20 h21 h23 h30 h31 h32
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, mul_add, add_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32,
      smul_eq_mul, mul_zero, add_zero, zero_add, Complex.add_re, hre_mul]
  -- Assemble zero cross terms for (Xᴴ * C), (Xᴴ * (ρ * X)), and (Cᴴ * (C * ρInv))
  have hXC_cross : (X0ᴴ * C1_exp).trace = 0 ∧ (X0ᴴ * C2_exp).trace = 0 ∧ (X0ᴴ * C3_exp).trace = 0 ∧
      (X1ᴴ * ρ_exp).trace = 0 ∧ (X1ᴴ * C2_exp).trace = 0 ∧ (X1ᴴ * C3_exp).trace = 0 ∧
      (X2ᴴ * ρ_exp).trace = 0 ∧ (X2ᴴ * C1_exp).trace = 0 ∧ (X2ᴴ * C3_exp).trace = 0 ∧
      (X3ᴴ * ρ_exp).trace = 0 ∧ (X3ᴴ * C1_exp).trace = 0 ∧ (X3ᴴ * C2_exp).trace = 0 := by
    have hX12 := trace_cross_zero_4 (x02 : ℂ) (x10 : ℂ) (x13 : ℂ) (x32 : ℂ)
      ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
      (c00 : ℂ) (c03 : ℂ) (c30 : ℂ) (c33 : ℂ)
      ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
    have hX23 := trace_cross_zero_4 ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
      (x02 : ℂ) (x10 : ℂ) (x13 : ℂ) (x32 : ℂ)
      (c00 : ℂ) (c03 : ℂ) (c30 : ℂ) (c33 : ℂ)
      ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
    have hX31 := trace_cross_zero_4 ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
      ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
      (y00 : ℂ) (y03 : ℂ) (y30 : ℂ) (y33 : ℂ)
      ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
    refine ⟨?_, ?_, ?_, htr_X1ρ, hX12.1, hX12.2.1, htr_X2ρ, hX23.2.2.1, hX23.2.2.2.1,
      htr_X3ρ, hX31.2.2.2.2.1, hX31.2.2.2.2.2⟩
    · simp [X0, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htr_C1]
    · simp [X0, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htr_C2]
    · simp [X0, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htr_C3]
  have hXρX_cross : (X0ᴴ * (ρ_exp * X1)).trace = 0 ∧ (X0ᴴ * (ρ_exp * X2)).trace = 0 ∧
      (X0ᴴ * (ρ_exp * X3)).trace = 0 ∧ (X1ᴴ * (ρ_exp * X0)).trace = 0 ∧
      (X1ᴴ * (ρ_exp * X2)).trace = 0 ∧ (X1ᴴ * (ρ_exp * X3)).trace = 0 ∧
      (X2ᴴ * (ρ_exp * X0)).trace = 0 ∧ (X2ᴴ * (ρ_exp * X1)).trace = 0 ∧
      (X2ᴴ * (ρ_exp * X3)).trace = 0 ∧ (X3ᴴ * (ρ_exp * X0)).trace = 0 ∧
      (X3ᴴ * (ρ_exp * X1)).trace = 0 ∧ (X3ᴴ * (ρ_exp * X2)).trace = 0 := by
    have hX12 := trace_cross_zero_4 (x02 : ℂ) (x10 : ℂ) (x13 : ℂ) (x32 : ℂ)
      ((e00 * x02 + e03 * x32 : ℝ) : ℂ) ((p * q * x10 : ℝ) : ℂ) ((p * q * x13 : ℝ) : ℂ) ((e03 * x02 + e33 * x32 : ℝ) : ℂ)
      ((e00 * y00 + e03 * y30 : ℝ) : ℂ) ((e00 * y03 + e03 * y33 : ℝ) : ℂ) ((e03 * y00 + e33 * y30 : ℝ) : ℂ) ((e03 * y03 + e33 * y33 : ℝ) : ℂ)
      ((e00 * x02 + e03 * x32 : ℝ) : ℂ) ((p * q * x10 : ℝ) : ℂ) ((p * q * x13 : ℝ) : ℂ) ((e03 * x02 + e33 * x32 : ℝ) : ℂ)
    have hX23 := trace_cross_zero_4 ((e00 * x02 + e03 * x32 : ℝ) : ℂ) ((p * q * x10 : ℝ) : ℂ) ((p * q * x13 : ℝ) : ℂ) ((e03 * x02 + e33 * x32 : ℝ) : ℂ)
      (x02 : ℂ) (x10 : ℂ) (x13 : ℂ) (x32 : ℂ)
      ((e00 * y00 + e03 * y30 : ℝ) : ℂ) ((e00 * y03 + e03 * y33 : ℝ) : ℂ) ((e03 * y00 + e33 * y30 : ℝ) : ℂ) ((e03 * y03 + e33 * y33 : ℝ) : ℂ)
      ((e00 * x02 + e03 * x32 : ℝ) : ℂ) ((p * q * x10 : ℝ) : ℂ) ((p * q * x13 : ℝ) : ℂ) ((e03 * x02 + e33 * x32 : ℝ) : ℂ)
    have hX31 := trace_cross_zero_4 ((e00 * x02 + e03 * x32 : ℝ) : ℂ) ((p * q * x10 : ℝ) : ℂ) ((p * q * x13 : ℝ) : ℂ) ((e03 * x02 + e33 * x32 : ℝ) : ℂ)
      ((e00 * x02 + e03 * x32 : ℝ) : ℂ) ((p * q * x10 : ℝ) : ℂ) ((p * q * x13 : ℝ) : ℂ) ((e03 * x02 + e33 * x32 : ℝ) : ℂ)
      (y00 : ℂ) (y03 : ℂ) (y30 : ℂ) (y33 : ℂ)
      ((e00 * x02 + e03 * x32 : ℝ) : ℂ) ((p * q * x10 : ℝ) : ℂ) ((p * q * x13 : ℝ) : ℂ) ((e03 * x02 + e33 * x32 : ℝ) : ℂ)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [X0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htr_ρX1, smul_zero]
    · simp only [X0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htr_ρX2, smul_zero]
    · simp only [X0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htr_ρX3, smul_zero]
    · simp only [X0, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htr_X1ρ, smul_zero]
    · rw [hρX2]; exact hX12.1
    · rw [hρX3]; exact hX12.2.1
    · simp only [X0, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htr_X2ρ, smul_zero]
    · rw [hρX1]; exact hX23.2.2.1
    · rw [hρX3]; exact hX23.2.2.2.1
    · simp only [X0, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htr_X3ρ, smul_zero]
    · rw [hρX1]; exact hX31.2.2.2.2.1
    · rw [hρX2]; exact hX31.2.2.2.2.2
  have hCInvC_cross : (ρ_expᴴ * (C1_exp * ρInv_exp)).trace = 0 ∧ (ρ_expᴴ * (C2_exp * ρInv_exp)).trace = 0 ∧
      (ρ_expᴴ * (C3_exp * ρInv_exp)).trace = 0 ∧ (C1_expᴴ * (ρ_exp * ρInv_exp)).trace = 0 ∧
      (C1_expᴴ * (C2_exp * ρInv_exp)).trace = 0 ∧ (C1_expᴴ * (C3_exp * ρInv_exp)).trace = 0 ∧
      (C2_expᴴ * (ρ_exp * ρInv_exp)).trace = 0 ∧ (C2_expᴴ * (C1_exp * ρInv_exp)).trace = 0 ∧
      (C2_expᴴ * (C3_exp * ρInv_exp)).trace = 0 ∧ (C3_expᴴ * (ρ_exp * ρInv_exp)).trace = 0 ∧
      (C3_expᴴ * (C1_exp * ρInv_exp)).trace = 0 ∧ (C3_expᴴ * (C2_exp * ρInv_exp)).trace = 0 := by
    have hX12 := trace_cross_zero_4 ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
      (((t * q * s) * (1 / (p * q)) : ℝ) : ℂ) (((t * p * c) * (e33 / detE) + (t * p * s) * (-e03 / detE) : ℝ) : ℂ)
      (((t * p * c) * (-e03 / detE) + (t * p * s) * (e00 / detE) : ℝ) : ℂ) (((t * q * c) * (1 / (p * q)) : ℝ) : ℂ)
      ((c00 * (e33 / detE) + c03 * (-e03 / detE) : ℝ) : ℂ) ((c00 * (-e03 / detE) + c03 * (e00 / detE) : ℝ) : ℂ)
      ((c30 * (e33 / detE) + c33 * (-e03 / detE) : ℝ) : ℂ) ((c30 * (-e03 / detE) + c33 * (e00 / detE) : ℝ) : ℂ)
      (((t * q * s) * (1 / (p * q)) : ℝ) : ℂ) (((t * p * c) * (e33 / detE) + (t * p * s) * (-e03 / detE) : ℝ) : ℂ)
      (((t * p * c) * (-e03 / detE) + (t * p * s) * (e00 / detE) : ℝ) : ℂ) (((t * q * c) * (1 / (p * q)) : ℝ) : ℂ)
    have hX23 := trace_cross_zero_4 (((t * q * s) * (1 / (p * q)) : ℝ) : ℂ) (((t * p * c) * (e33 / detE) + (t * p * s) * (-e03 / detE) : ℝ) : ℂ)
      (((t * p * c) * (-e03 / detE) + (t * p * s) * (e00 / detE) : ℝ) : ℂ) (((t * q * c) * (1 / (p * q)) : ℝ) : ℂ)
      ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
      ((c00 * (e33 / detE) + c03 * (-e03 / detE) : ℝ) : ℂ) ((c00 * (-e03 / detE) + c03 * (e00 / detE) : ℝ) : ℂ)
      ((c30 * (e33 / detE) + c33 * (-e03 / detE) : ℝ) : ℂ) ((c30 * (-e03 / detE) + c33 * (e00 / detE) : ℝ) : ℂ)
      (((t * q * s) * (1 / (p * q)) : ℝ) : ℂ) (((t * p * c) * (e33 / detE) + (t * p * s) * (-e03 / detE) : ℝ) : ℂ)
      (((t * p * c) * (-e03 / detE) + (t * p * s) * (e00 / detE) : ℝ) : ℂ) (((t * q * c) * (1 / (p * q)) : ℝ) : ℂ)
    have hX31 := trace_cross_zero_4 (((t * q * s) * (1 / (p * q)) : ℝ) : ℂ) (((t * p * c) * (e33 / detE) + (t * p * s) * (-e03 / detE) : ℝ) : ℂ)
      (((t * p * c) * (-e03 / detE) + (t * p * s) * (e00 / detE) : ℝ) : ℂ) (((t * q * c) * (1 / (p * q)) : ℝ) : ℂ)
      (((t * q * s) * (1 / (p * q)) : ℝ) : ℂ) (((t * p * c) * (e33 / detE) + (t * p * s) * (-e03 / detE) : ℝ) : ℂ)
      (((t * p * c) * (-e03 / detE) + (t * p * s) * (e00 / detE) : ℝ) : ℂ) (((t * q * c) * (1 / (p * q)) : ℝ) : ℂ)
      (c00 : ℂ) (c03 : ℂ) (c30 : ℂ) (c33 : ℂ)
      (((t * q * s) * (1 / (p * q)) : ℝ) : ℂ) (((t * p * c) * (e33 / detE) + (t * p * s) * (-e03 / detE) : ℝ) : ℂ)
      (((t * p * c) * (-e03 / detE) + (t * p * s) * (e00 / detE) : ℝ) : ℂ) (((t * q * c) * (1 / (p * q)) : ℝ) : ℂ)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hρ_herm, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, hinv_comm, Matrix.one_mul, htr_C1]
    · rw [hρ_herm, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, hinv_comm, Matrix.one_mul, htr_C2]
    · rw [hρ_herm, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, hinv_comm, Matrix.one_mul, htr_C3]
    · rw [hinv_exp, Matrix.mul_one, htr_C1h]
    · rw [hC2Inv]; exact hX12.1
    · rw [hC3Inv]; exact hX12.2.1
    · rw [hinv_exp, Matrix.mul_one, htr_C2h]
    · rw [hC1Inv]; exact hX23.2.2.1
    · rw [hC3Inv]; exact hX23.2.2.2.1
    · rw [hinv_exp, Matrix.mul_one, htr_C3h]
    · rw [hC1Inv]; exact hX31.2.2.2.2.1
    · rw [hC2Inv]; exact hX31.2.2.2.2.2
  -- Prove both endpoint inequalities for arbitrary y : Fin (2 ^ 2) → ℂ
  have hsetup : ∀ y : Fin (2 ^ 2) → ℂ,
      let α0 : ℂ := (c : ℂ) * y 0 + (s : ℂ) * y 3
      let α1 : ℂ := y 1
      let α2 : ℂ := y 2
      let α3 : ℂ := (s : ℂ) * y 0 - (c : ℂ) * y 3
      let C := α0 • ρ_exp + α1 • C1_exp + α2 • C2_exp + α3 • C3_exp
      let X := α0 • X0 + α1 • X1 + α2 • X2 + α3 • X3
      𝒜.apply (ketBra y a) = C ∧ 𝒜.apply (ketBra a a) * X + X * 𝒜.apply (ketBra a a) = C := by
    intro y α0 α1 α2 α3 C X
    obtain ⟨hy_eq, _⟩ := hdecomp y
    have hC : 𝒜.apply (ketBra y a) = C := by
      have hkb : ketBra y a = α0 • ketBra a a + α1 • ketBra e1 a +
          α2 • ketBra e2 a + α3 • ketBra e3 a := by
        rw [hy_eq]; ext i j; simp [ketBra]; ring
      rw [hkb, QuantumChannel.apply_add, QuantumChannel.apply_add, QuantumChannel.apply_add,
        QuantumChannel.apply_smul, QuantumChannel.apply_smul, QuantumChannel.apply_smul,
        QuantumChannel.apply_smul, hρ_eq, hC1_eq, hC2_eq, hC3_eq]
    refine ⟨hC, ?_⟩
    rw [hρ_eq]
    change ρ_exp * X + X * ρ_exp = C
    simp only [X, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    calc
      α0 • (ρ_exp * X0) + α1 • (ρ_exp * X1) + α2 • (ρ_exp * X2) + α3 • (ρ_exp * X3) +
          (α0 • (X0 * ρ_exp) + α1 • (X1 * ρ_exp) + α2 • (X2 * ρ_exp) + α3 • (X3 * ρ_exp))
        = α0 • (ρ_exp * X0 + X0 * ρ_exp) + α1 • (ρ_exp * X1 + X1 * ρ_exp) +
          α2 • (ρ_exp * X2 + X2 * ρ_exp) + α3 • (ρ_exp * X3 + X3 * ρ_exp) := by
          simp only [smul_add]; abel
      _ = C := by rw [hsylv0, hsylv1, hsylv2, hsylv3]
  constructor
  · -- Endpoint x = 1/2
    intro y
    set α0 : ℂ := (c : ℂ) * y 0 + (s : ℂ) * y 3
    set α1 : ℂ := y 1
    set α2 : ℂ := y 2
    set α3 : ℂ := (s : ℂ) * y 0 - (c : ℂ) * y 3
    set C := α0 • ρ_exp + α1 • C1_exp + α2 • C2_exp + α3 • C3_exp
    set X := α0 • X0 + α1 • X1 + α2 • X2 + α3 • X3
    obtain ⟨hC, hsylv⟩ := hsetup y
    obtain ⟨_, hny⟩ := hdecomp y
    rw [endpointOpF_half_eq_trace 𝒜 a y X ha_pd (by rw [hC]; exact hsylv), hC]
    have hdiag := hdiag_quad α0 α1 α2 α3 X0 X1 X2 X3 ρ_exp C1_exp C2_exp C3_exp
      hXC_cross.1 hXC_cross.2.1 hXC_cross.2.2.1 hXC_cross.2.2.2.1 hXC_cross.2.2.2.2.1
      hXC_cross.2.2.2.2.2.1 hXC_cross.2.2.2.2.2.2.1 hXC_cross.2.2.2.2.2.2.2.1
      hXC_cross.2.2.2.2.2.2.2.2.1 hXC_cross.2.2.2.2.2.2.2.2.2.1
      hXC_cross.2.2.2.2.2.2.2.2.2.2.1 hXC_cross.2.2.2.2.2.2.2.2.2.2.2
    rw [hdiag, hFhalf_0, hFhalf_1, hFhalf_2, hny]
    nlinarith only [hFhalf_3_le, Complex.normSq_nonneg α3]
  · -- Endpoint x = 1
    intro y
    set α0 : ℂ := (c : ℂ) * y 0 + (s : ℂ) * y 3
    set α1 : ℂ := y 1
    set α2 : ℂ := y 2
    set α3 : ℂ := (s : ℂ) * y 0 - (c : ℂ) * y 3
    set C := α0 • ρ_exp + α1 • C1_exp + α2 • C2_exp + α3 • C3_exp
    set X := α0 • X0 + α1 • X1 + α2 • X2 + α3 • X3
    obtain ⟨hC, hsylv⟩ := hsetup y
    rw [endpointOpF_one_eq_trace 𝒜 a y ρInv_exp ha_pd hinv_eq,
      endpointOpF_half_eq_trace 𝒜 a y X ha_pd (by rw [hC]; exact hsylv),
      endpointOpD_eq_trace 𝒜 a y X ha_pd (by rw [hC]; exact hsylv), hρ_eq, hC]
    have hFhalf := hdiag_quad α0 α1 α2 α3 X0 X1 X2 X3 ρ_exp C1_exp C2_exp C3_exp
      hXC_cross.1 hXC_cross.2.1 hXC_cross.2.2.1 hXC_cross.2.2.2.1 hXC_cross.2.2.2.2.1
      hXC_cross.2.2.2.2.2.1 hXC_cross.2.2.2.2.2.2.1 hXC_cross.2.2.2.2.2.2.2.1
      hXC_cross.2.2.2.2.2.2.2.2.1 hXC_cross.2.2.2.2.2.2.2.2.2.1
      hXC_cross.2.2.2.2.2.2.2.2.2.2.1 hXC_cross.2.2.2.2.2.2.2.2.2.2.2
    have hD : (Xᴴ * ρ_exp * X).trace.re =
        Complex.normSq α0 * (X0ᴴ * (ρ_exp * X0)).trace.re +
        Complex.normSq α1 * (X1ᴴ * (ρ_exp * X1)).trace.re +
        Complex.normSq α2 * (X2ᴴ * (ρ_exp * X2)).trace.re +
        Complex.normSq α3 * (X3ᴴ * (ρ_exp * X3)).trace.re := by
      have hmul : ρ_exp * X = α0 • (ρ_exp * X0) + α1 • (ρ_exp * X1) +
          α2 • (ρ_exp * X2) + α3 • (ρ_exp * X3) := by
        simp only [X, mul_add, Matrix.mul_smul]
      rw [Matrix.mul_assoc Xᴴ ρ_exp X, hmul]
      exact hdiag_quad α0 α1 α2 α3 X0 X1 X2 X3 (ρ_exp * X0) (ρ_exp * X1) (ρ_exp * X2) (ρ_exp * X3)
        hXρX_cross.1 hXρX_cross.2.1 hXρX_cross.2.2.1 hXρX_cross.2.2.2.1 hXρX_cross.2.2.2.2.1
        hXρX_cross.2.2.2.2.2.1 hXρX_cross.2.2.2.2.2.2.1 hXρX_cross.2.2.2.2.2.2.2.1
        hXρX_cross.2.2.2.2.2.2.2.2.1 hXρX_cross.2.2.2.2.2.2.2.2.2.1
        hXρX_cross.2.2.2.2.2.2.2.2.2.2.1 hXρX_cross.2.2.2.2.2.2.2.2.2.2.2
    have hF1 : (C * ρInv_exp * Cᴴ).trace.re =
        Complex.normSq α0 * (ρ_expᴴ * (ρ_exp * ρInv_exp)).trace.re +
        Complex.normSq α1 * (C1_expᴴ * (C1_exp * ρInv_exp)).trace.re +
        Complex.normSq α2 * (C2_expᴴ * (C2_exp * ρInv_exp)).trace.re +
        Complex.normSq α3 * (C3_expᴴ * (C3_exp * ρInv_exp)).trace.re := by
      have hmul : C * ρInv_exp = α0 • (ρ_exp * ρInv_exp) + α1 • (C1_exp * ρInv_exp) +
          α2 • (C2_exp * ρInv_exp) + α3 • (C3_exp * ρInv_exp) := by
        simp only [C, add_mul, Matrix.smul_mul]
      rw [Matrix.trace_mul_comm (C * ρInv_exp) Cᴴ, hmul]
      exact hdiag_quad α0 α1 α2 α3 ρ_exp C1_exp C2_exp C3_exp
        (ρ_exp * ρInv_exp) (C1_exp * ρInv_exp) (C2_exp * ρInv_exp) (C3_exp * ρInv_exp)
        hCInvC_cross.1 hCInvC_cross.2.1 hCInvC_cross.2.2.1 hCInvC_cross.2.2.2.1 hCInvC_cross.2.2.2.2.1
        hCInvC_cross.2.2.2.2.2.1 hCInvC_cross.2.2.2.2.2.2.1 hCInvC_cross.2.2.2.2.2.2.2.1
        hCInvC_cross.2.2.2.2.2.2.2.2.1 hCInvC_cross.2.2.2.2.2.2.2.2.2.1
        hCInvC_cross.2.2.2.2.2.2.2.2.2.2.1 hCInvC_cross.2.2.2.2.2.2.2.2.2.2.2
    rw [hFhalf, hD, hF1]
    have h0_eq : (ρ_expᴴ * (ρ_exp * ρInv_exp)).trace.re =
        (X0ᴴ * ρ_exp).trace.re + 4 * (X0ᴴ * (ρ_exp * X0)).trace.re / 2 := by
      rw [← Matrix.mul_assoc X0ᴴ ρ_exp X0, hFhalf_0, hD_0,
        ← Matrix.trace_mul_comm (ρ_exp * ρInv_exp) ρ_expᴴ, hF1_0]
      norm_num
    have hg1 : (C1_expᴴ * (C1_exp * ρInv_exp)).trace.re ≤
        (X1ᴴ * C1_exp).trace.re + 4 * (X1ᴴ * (ρ_exp * X1)).trace.re / 2 := by
      rw [← Matrix.mul_assoc X1ᴴ ρ_exp X1, ← Matrix.trace_mul_comm (C1_exp * ρInv_exp) C1_expᴴ]
      linarith only [hgap_1]
    have hg2 : (C2_expᴴ * (C2_exp * ρInv_exp)).trace.re ≤
        (X2ᴴ * C2_exp).trace.re + 4 * (X2ᴴ * (ρ_exp * X2)).trace.re / 2 := by
      rw [← Matrix.mul_assoc X2ᴴ ρ_exp X2, ← Matrix.trace_mul_comm (C2_exp * ρInv_exp) C2_expᴴ]
      linarith only [hgap_2]
    have hg3 : (C3_expᴴ * (C3_exp * ρInv_exp)).trace.re ≤
        (X3ᴴ * C3_exp).trace.re + 4 * (X3ᴴ * (ρ_exp * X3)).trace.re / 2 := by
      rw [← Matrix.mul_assoc X3ᴴ ρ_exp X3, ← Matrix.trace_mul_comm (C3_exp * ρInv_exp) C3_expᴴ]
      linarith only [hgap_3]
    nlinarith only [h0_eq, hg1, hg2, hg3, Complex.normSq_nonneg α0, Complex.normSq_nonneg α1,
      Complex.normSq_nonneg α2, Complex.normSq_nonneg α3]

private theorem depol_two_use_endpoint_inv_sqrt_two
    {dBIn dBOut : ℕ} (ℬ : QuantumChannel dBIn dBOut)
    (a : Fin (2 ^ 2) → ℂ) (w : Fin dBIn → ℂ) (ha : IsUnitVec a) (hw : IsUnitVec w) :
    maxRatioAt
      (((depolChannel (1 / Real.sqrt 2) inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow 2).tensor ℬ)
      (kronVec a w) ≤ maxRatioAt ℬ w := by
  set t : ℝ := 1 / Real.sqrt 2
  have ht1 : t < 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact (div_lt_one (by positivity)).mpr h1
  set 𝒜 := (depolChannel t inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow 2
  obtain ⟨U₁, U₂, c, s, hU₁, hU₂, _, _, hcs, ha_eq⟩ := schmidt_two_qubit a ha
  set U : Mat (2 ^ 2) := kronMat U₁ U₂
  have hU : Uᴴ * U = 1 := by
    unfold U kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul, hU₁, hU₂,
      QuantumChannel.kronRect_one]
  set a0 : Fin (2 ^ 2) → ℂ := ![(c : ℂ), 0, 0, (s : ℂ)]
  have ha0 : IsUnitVec a0 := by
    unfold IsUnitVec normSq
    simp [a0, Fin.sum_univ_four, Complex.normSq_ofReal, ← sq, hcs]
  rw [ha_eq, maxRatioAt_tensor_unitary_first 𝒜 ℬ U U hU hU
    (depol_two_use_unitary_cov t inv_sqrt_two_nonneg inv_sqrt_two_le_one U₁ U₂ hU₁ hU₂) a0 w]
  have ha_pd : (𝒜.apply (ketBra a0 a0)).PosDef :=
    depolChannel_tensorPow_posDef 2 t inv_sqrt_two_nonneg ht1 a0 ha0
  obtain ⟨hEndHalf, hEndOne⟩ := depol_two_use_endpoint_canonical c s hcs
  exact maxRatioAt_tensor_le_of_endpoints 𝒜 ℬ a0 w ha0 ha_pd hw hEndHalf hEndOne

/-! ### Postprocessing reduction (`0 ≤ t ≤ 1 / √2` → `t = 1 / √2`) -/

private theorem maxRatioAt_depol_tensor_le_inv_sqrt_two (k : ℕ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2)
    {dBIn dBOut : ℕ} (ℬ : QuantumChannel dBIn dBOut)
    (a : Fin (2 ^ k) → ℂ) (w : Fin dBIn → ℂ) (ha : IsUnitVec a) (hw : IsUnitVec w) :
    maxRatioAt
      (((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow k).tensor ℬ)
      (kronVec a w) ≤
    maxRatioAt
      (((depolChannel (1 / Real.sqrt 2) inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow k).tensor ℬ)
      (kronVec a w) := by
  set t0 : ℝ := 1 / Real.sqrt 2
  have ht0_pos : 0 < t0 := by positivity
  set s : ℝ := t / t0
  have hs0 : 0 ≤ s := div_nonneg ht0 (le_of_lt ht0_pos)
  have hs1 : s ≤ 1 := (div_le_one ht0_pos).mpr ht1
  set 𝒜t := (depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow k
  set 𝒜0 := (depolChannel t0 inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow k
  set 𝒜s := (depolChannel s hs0 hs1).tensorPow k
  have hcomp_eq : ∀ M : Mat (2 ^ k * dBIn),
      (𝒜t.tensor ℬ).apply M =
        ((𝒜s.tensor (QuantumChannel.id dBOut)).comp (𝒜0.tensor ℬ)).apply M := by
    intro M
    have hA : ∀ A : Mat (2 ^ k), 𝒜t.apply A = (𝒜s.comp 𝒜0).apply A := by
      intro A
      exact depolChannel_tensorPow_comp k t t0 ht0 ht1 ht0_pos inv_sqrt_two_le_one A
    rw [apply_tensor_congr_left 𝒜t (𝒜s.comp 𝒜0) ℬ hA M, apply_tensor_comp_id]
  unfold maxRatioAt
  refine csSup_le ⟨sldRatio (𝒜t.tensor ℬ) (kronVec a w) (kronVec a w),
    kronVec a w, isUnitVec_kronVec ha hw, rfl⟩ ?_
  rintro r ⟨v, hv, rfl⟩
  have hle1 : sldRatio (𝒜t.tensor ℬ) (kronVec a w) v ≤ sldRatio (𝒜0.tensor ℬ) (kronVec a w) v := by
    rw [sldRatio_eq_of_apply_eq hcomp_eq]
    exact sldRatio_comp_le (𝒜s.tensor (QuantumChannel.id dBOut)) (𝒜0.tensor ℬ) (kronVec a w) v
  exact le_trans hle1
    (le_csSup (maxRatioAt_bddAbove (𝒜0.tensor ℬ) (kronVec a w)) ⟨v, hv, rfl⟩)

theorem productBase_facts :
    (∀ (u v : ℝ), 0 < u → 0 < v →
      let f : ℝ → ℝ := fun x => x / ((1 - x) * u + x * v)
      let f' : ℝ := 4 * u / (u + v) ^ 2
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        f (1 / 2) + (x - 1 / 2) * f' - f x =
          (x - 1 / 2) ^ 2 * (4 * u * (v - u)) / ((u + v) ^ 2 * ((1 - x) * u + x * v))) ∧
      AntitoneOn (fun x => 4 * u * (v - u) / ((u + v) ^ 2 * ((1 - x) * u + x * v)))
        (Set.Icc 0 1)) ∧
    (∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2)
      {dIn dOut : ℕ} (ℬ : QuantumChannel dIn dOut) (w : Fin dIn → ℂ),
      IsUnitVec w →
      (∀ (a : Fin (2 ^ 1) → ℂ), IsUnitVec a →
        maxRatioAt
          (((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow 1).tensor ℬ)
          (kronVec a w) = maxRatioAt ℬ w) ∧
      (∀ (a : Fin (2 ^ 2) → ℂ), IsUnitVec a →
        maxRatioAt
          (((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow 2).tensor ℬ)
          (kronVec a w) = maxRatioAt ℬ w)) := by
  refine ⟨fun u v hu hv => scalar_tangent_gap u v hu hv, ?_⟩
  intro t ht0 ht1 dIn dOut ℬ w hw
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact le_antisymm
      (le_trans (maxRatioAt_depol_tensor_le_inv_sqrt_two 1 t ht0 ht1 ℬ a w ha hw)
        (depol_one_use_endpoint_inv_sqrt_two ℬ a w ha hw))
      (maxRatioAt_le_tensor _ ℬ a w ha hw)
  · exact le_antisymm
      (le_trans (maxRatioAt_depol_tensor_le_inv_sqrt_two 2 t ht0 ht1 ℬ a w ha hw)
        (depol_two_use_endpoint_inv_sqrt_two ℬ a w ha hw))
      (maxRatioAt_le_tensor _ ℬ a w ha hw)

end DepolarizingCriterion
