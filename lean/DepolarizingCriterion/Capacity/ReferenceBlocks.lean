-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.CoherentInformation
public import DepolarizingCriterion.Capacity.Reassociate

/-!
# The output state with a qubit reference, block by block

The joint state of a reference and the output of a channel consists of the outputs of the channel for the
parts of the input vector. This file also shows that a positive coherent information survives the
normalization of the input and a change of the names of the basis vectors.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace DepolarizingCriterion

/-- The part of a vector of `ℂʳ ⊗ ℂᵈ` that belongs to the label `i` of the first factor. -/
def labelPart {r d : ℕ} (ψ : Fin (r * d) → ℂ) (i : Fin r) : Fin d → ℂ :=
  fun a => ψ (finProdFinEquiv (i, a))

theorem mul_ketBra_mul_conjTranspose {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℂ) (v u : Fin n → ℂ) :
    K * ketBra v u * Kᴴ = ketBra (K *ᵥ v) (K *ᵥ u) := by
  have hket : ∀ {d : ℕ} (v u : Fin d → ℂ), ketBra v u = Matrix.vecMulVec v (star u) := fun _ _ => rfl
  rw [hket, hket, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem kronRect_one_mulVec {r m n : ℕ} (K : Matrix (Fin m) (Fin n) ℂ) (ψ : Fin (r * n) → ℂ) (i : Fin r)
    (a : Fin m) :
    (kronRect (1 : Mat r) K *ᵥ ψ) (finProdFinEquiv (i, a)) = (K *ᵥ labelPart ψ i) a := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [kronRect, labelPart, Matrix.one_apply]

/-- The entries of the joint output state. -/
theorem referenceOutput_apply {r dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (ψ : Fin (r * dIn) → ℂ)
    (i j : Fin r) (a b : Fin dOut) :
    referenceOutput 𝒯 ψ (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      𝒯.apply (ketBra (labelPart ψ i) (labelPart ψ j)) a b := by
  unfold referenceOutput QuantumChannel.apply
  change (∑ k : Fin (1 * 𝒯.numKraus),
    kronRect (1 : Mat r) (𝒯.kraus (finProdFinEquiv.symm k).2) * ketBra ψ ψ *
      (kronRect (1 : Mat r) (𝒯.kraus (finProdFinEquiv.symm k).2))ᴴ) _ _ = _
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.sum_apply,
    mul_ketBra_mul_conjTranspose]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ketBra, Matrix.of_apply, kronRect_one_mulVec]

/-- The joint output state with pairs as indices. -/
def labelledOutput {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (ψ : Fin (2 * dIn) → ℂ) :
    Matrix (Fin 2 × Fin dOut) (Fin 2 × Fin dOut) ℂ :=
  Matrix.of fun p q => 𝒯.apply (ketBra (labelPart ψ p.1) (labelPart ψ q.1)) p.2 q.2

theorem reindex_labelledOutput {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (ψ : Fin (2 * dIn) → ℂ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (labelledOutput 𝒯 ψ) = referenceOutput 𝒯 ψ := by
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [referenceOutput_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rfl

theorem referenceOutput_posSemidef {r dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (ψ : Fin (r * dIn) → ℂ) : (referenceOutput 𝒯 ψ).PosSemidef :=
  QuantumChannel.apply_posSemidef _ (ketBra_self_posSemidef ψ)

theorem labelledOutput_posSemidef {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (ψ : Fin (2 * dIn) → ℂ) :
    (labelledOutput 𝒯 ψ).PosSemidef := by
  have h := (referenceOutput_posSemidef 𝒯 ψ).submatrix finProdFinEquiv
  rw [← reindex_labelledOutput, Matrix.reindex_apply, Matrix.submatrix_submatrix] at h
  simpa using h

theorem traceFst_referenceOutput {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (ψ : Fin (2 * dIn) → ℂ) :
    traceFst (referenceOutput 𝒯 ψ) =
      qubitBlock (labelledOutput 𝒯 ψ) 0 0 + qubitBlock (labelledOutput 𝒯 ψ) 1 1 := by
  ext a b
  simp only [traceFst, Matrix.of_apply, Fin.sum_univ_two, referenceOutput_apply, Matrix.add_apply]
  rfl

/-- The coherent information in terms of the blocks. -/
theorem coherentInfo_referenceOutput {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (ψ : Fin (2 * dIn) → ℂ) :
    coherentInfo (referenceOutput 𝒯 ψ) =
      (vnEntropy (qubitBlock (labelledOutput 𝒯 ψ) 0 0 + qubitBlock (labelledOutput 𝒯 ψ) 1 1) -
        vnEntropy (labelledOutput 𝒯 ψ)) / Real.log 2 := by
  unfold coherentInfo
  rw [traceFst_referenceOutput, ← reindex_labelledOutput, vnEntropy_reindex]

/-! ## Normalization -/

/-- A Hermitian matrix in its eigenbasis. -/
theorem eq_conj_diagonal_eigenvalues {d : ℕ} {A : Mat d} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Mat d) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Mat d)ᴴ := by
  have hU' := unitary_mul_conjTranspose (eigenvectorUnitary_unitary hA)
  rw [← eigenvectorUnitary_diag hA]
  set W : Mat d := (hA.eigenvectorUnitary : Mat d)
  calc A = (W * Wᴴ) * A * (W * Wᴴ) := by rw [hU', Matrix.one_mul, Matrix.mul_one]
    _ = W * (Wᴴ * A * W) * Wᴴ := by simp only [Matrix.mul_assoc]

theorem trace_re_eq_sum_eigenvalues {d : ℕ} {A : Mat d} (hA : A.IsHermitian) :
    A.trace.re = ∑ i, hA.eigenvalues i := by
  rw [hA.trace_eq_sum_eigenvalues, Complex.re_sum]
  rfl

theorem vnEntropy_smul {d : ℕ} {A : Mat d} (hA : A.IsHermitian) (t : ℝ) :
    vnEntropy ((t : ℂ) • A) = t * vnEntropy A + Real.negMulLog t * A.trace.re := by
  have hU := eigenvectorUnitary_unitary hA
  have hAW := eq_conj_diagonal_eigenvalues hA
  set W : Mat d := (hA.eigenvectorUnitary : Mat d) with hW
  have htA : (t : ℂ) • A = W * Matrix.diagonal (fun i => ((t * hA.eigenvalues i : ℝ) : ℂ)) * Wᴴ := by
    have hdiagonal : Matrix.diagonal (fun i => ((t * hA.eigenvalues i : ℝ) : ℂ)) =
        (t : ℂ) • Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
      rw [← Matrix.diagonal_smul]
      congr 1
      funext i
      simp
    rw [hdiagonal, Matrix.mul_smul, Matrix.smul_mul, ← hAW]
  rw [vnEntropy_of_diagonal _ hU htA, vnEntropy_of_diagonal _ hU hAW, trace_re_eq_sum_eigenvalues hA,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.negMulLog_mul]
  ring

theorem trace_traceFst {r d : ℕ} (G : Mat (r * d)) : (traceFst G).trace = G.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, traceFst, Matrix.of_apply]
  rw [Finset.sum_comm, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]

theorem traceFst_isHermitian {r d : ℕ} {G : Mat (r * d)} (hG : G.IsHermitian) :
    (traceFst G).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, traceFst, Matrix.of_apply, star_sum]
  exact Finset.sum_congr rfl fun i _ => hG.apply _ _

theorem coherentInfo_smul {r d : ℕ} {G : Mat (r * d)} (hG : G.IsHermitian) (t : ℝ) :
    coherentInfo ((t : ℂ) • G) = t * coherentInfo G := by
  have htrace : traceFst ((t : ℂ) • G) = (t : ℂ) • traceFst G := by
    ext a b
    simp only [traceFst, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  unfold coherentInfo
  rw [htrace, vnEntropy_smul hG, vnEntropy_smul (traceFst_isHermitian hG), trace_traceFst]
  ring

theorem referenceOutput_smul {r dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (ψ : Fin (r * dIn) → ℂ)
    (t : ℝ) : referenceOutput 𝒯 ((t : ℂ) • ψ) = ((t ^ 2 : ℝ) : ℂ) • referenceOutput 𝒯 ψ := by
  have hket : ketBra ((t : ℂ) • ψ) ((t : ℂ) • ψ) = ((t ^ 2 : ℝ) : ℂ) • ketBra ψ ψ := by
    ext i j
    simp only [ketBra, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  unfold referenceOutput
  rw [hket, QuantumChannel.apply_smul]

/-- A positive coherent information does not need a normalized input. -/
theorem exists_isUnitVec_of_coherentInfo_pos {r dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (ψ : Fin (r * dIn) → ℂ) (hpos : 0 < coherentInfo (referenceOutput 𝒯 ψ)) :
    ∃ φ : Fin (r * dIn) → ℂ, IsUnitVec φ ∧ 0 < coherentInfo (referenceOutput 𝒯 φ) := by
  have hscale : ∀ t : ℝ, coherentInfo (referenceOutput 𝒯 ((t : ℂ) • ψ)) =
      t ^ 2 * coherentInfo (referenceOutput 𝒯 ψ) := fun t => by
    rw [referenceOutput_smul, coherentInfo_smul (referenceOutput_posSemidef 𝒯 ψ).1]
  have hψ : 0 < normSq ψ := by
    refine lt_of_le_of_ne (normSq_nonneg ψ) fun hzero => ?_
    have hψ0 : ψ = 0 := (normSq_eq_zero_iff ψ).mp hzero.symm
    have h := hscale 0
    rw [hψ0, smul_zero, ← hψ0] at h
    rw [h] at hpos
    simp at hpos
  have hsqrt : 0 < Real.sqrt (normSq ψ) := Real.sqrt_pos.mpr hψ
  refine ⟨(((Real.sqrt (normSq ψ))⁻¹ : ℝ) : ℂ) • ψ, ?_, ?_⟩
  · unfold IsUnitVec
    have hnorm : normSq ((((Real.sqrt (normSq ψ))⁻¹ : ℝ) : ℂ) • ψ) =
        (Real.sqrt (normSq ψ))⁻¹ * (Real.sqrt (normSq ψ))⁻¹ * normSq ψ := by
      unfold normSq
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
    rw [hnorm, ← mul_inv, Real.mul_self_sqrt hψ.le, inv_mul_cancel₀ hψ.ne']
  · rw [hscale]
    positivity

/-! ## A change of names -/

/-- The coherent information does not depend on the names of the basis vectors of the channel. -/
theorem SameUpToNames.exists_coherentInfo_eq {a b a' b' : ℕ} {𝒜 : QuantumChannel a b}
    {ℬ : QuantumChannel a' b'} (h : SameUpToNames 𝒜 ℬ) {r : ℕ} (ψ : Fin (r * a) → ℂ) :
    ∃ φ : Fin (r * a') → ℂ, normSq φ = normSq ψ ∧
      coherentInfo (referenceOutput ℬ φ) = coherentInfo (referenceOutput 𝒜 ψ) := by
  obtain ⟨e, f, hef⟩ := h
  set E : Fin (r * a) ≃ Fin (r * a') := prodIndexCongr (Equiv.refl _) e with hE
  set φ : Fin (r * a') → ℂ := fun idx => ψ (E.symm idx) with hφ
  have hpart : ∀ i, labelPart φ i = fun k => labelPart ψ i (e.symm k) := by
    intro i
    funext k
    have hindex : E.symm (finProdFinEquiv (i, k)) = finProdFinEquiv (i, e.symm k) := by
      rw [Equiv.symm_apply_eq, hE, prodIndexCongr_apply, Equiv.refl_apply, Equiv.apply_symm_apply]
    simp only [labelPart, hφ, hindex]
  have hblock : ∀ i j, ℬ.apply (ketBra (labelPart φ i) (labelPart φ j)) =
      Matrix.reindex f f (𝒜.apply (ketBra (labelPart ψ i) (labelPart ψ j))) := by
    intro i j
    rw [← hef, hpart, hpart]
    rfl
  have hstate : referenceOutput ℬ φ = Matrix.reindex (prodIndexCongr (Equiv.refl _) f)
      (prodIndexCongr (Equiv.refl _) f) (referenceOutput 𝒜 ψ) := by
    ext p q
    obtain ⟨p, rfl⟩ := (prodIndexCongr (Equiv.refl (Fin r)) f).surjective p
    obtain ⟨q, rfl⟩ := (prodIndexCongr (Equiv.refl (Fin r)) f).surjective q
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    obtain ⟨⟨i, p⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, q⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [prodIndexCongr_apply, prodIndexCongr_apply, referenceOutput_apply, referenceOutput_apply,
      Equiv.refl_apply, Equiv.refl_apply, hblock, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have htrace : traceFst (referenceOutput ℬ φ) =
      Matrix.reindex f f (traceFst (referenceOutput 𝒜 ψ)) := by
    ext p q
    simp only [traceFst, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      referenceOutput_apply, hblock]
  refine ⟨φ, ?_, ?_⟩
  · unfold normSq
    exact Equiv.sum_comp E.symm fun idx => Complex.normSq (ψ idx)
  · unfold coherentInfo
    rw [htrace, hstate, vnEntropy_reindex, vnEntropy_reindex]

end DepolarizingCriterion
