-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.Depolarizing
public import DepolarizingCriterion.LaneA.Sec2Criterion
public import DepolarizingCriterion.LaneA.Sec2Trichotomy
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Lane B — Sections 6.1 & 9.1: One- and Two-Use Qubit Depolarizing Obstructions & Antidegradability (`c07`)
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-! ### Basic channel linearity, composition, tensor, and PosSemidef helpers -/

theorem posSemidef_sum {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Mat d)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem posSemidef_add_posDef {d : ℕ} {A B : Mat d}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hB ⊢
  refine ⟨hA.1.add hB.1, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hA.2 x) (hB.2 hx)

theorem posSemidef_mul_conjTranspose_same {m n : ℕ} {A : Mat n}
    (hA : A.PosSemidef) (K : Matrix (Fin m) (Fin n) ℂ) :
    (K * A * Kᴴ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.1, Matrix.mul_assoc]
  · have h : star x ⬝ᵥ ((K * A * Kᴴ) *ᵥ x) = star (Kᴴ *ᵥ x) ⬝ᵥ (A *ᵥ (Kᴴ *ᵥ x)) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rw [h]
    exact hA.2 (Kᴴ *ᵥ x)

theorem isHermitian_spectral_diag {d : ℕ} {A : Mat d} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Mat d)ᴴ * A * (hA.eigenvectorUnitary : Mat d) =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
  set U : Mat d := (hA.eigenvectorUnitary : Mat d)
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  have hsp : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  calc
    Uᴴ * A * U
      = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ) * U := by
        rw [← hsp]
    _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
        rw [hU_left, Matrix.one_mul, Matrix.mul_one]; rfl

theorem trace_unitary_conj {d : ℕ} (U M : Mat d) (hU : U * Uᴴ = 1) :
    (Uᴴ * M * U).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]

theorem trace_unitary_conj_mul {d : ℕ} (U A B : Mat d) (hU : U * Uᴴ = 1) :
    ((Uᴴ * A * U) * (Uᴴ * B * U)).trace = (A * B).trace := by
  have h : (Uᴴ * A * U) * (Uᴴ * B * U) = Uᴴ * (A * B) * U := by
    calc
      (Uᴴ * A * U) * (Uᴴ * B * U) = Uᴴ * A * (U * Uᴴ) * B * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (A * B) * U := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h, trace_unitary_conj U (A * B) hU]

theorem trace_mul_eq_sum {d : ℕ} (A B : Mat d) :
    (A * B).trace = ∑ i : Fin d, ∑ j : Fin d, A i j * B j i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

theorem trace_diagonal_mul_conjTranspose_right {d : ℕ} (lam : Fin d → ℝ) (A : Mat d) :
    (Matrix.diagonal (fun i => (lam i : ℂ)) * (A * Aᴴ)).trace.re =
      ∑ i : Fin d, ∑ j : Fin d, lam j * Complex.normSq (A j i) := by
  have h1 : (Matrix.diagonal (fun i => (lam i : ℂ)) * (A * Aᴴ)).trace =
      ∑ j : Fin d, (lam j : ℂ) * (A * Aᴴ) j j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [h1, Complex.re_sum]
  have h2 : ∀ j : Fin d, ((lam j : ℂ) * (A * Aᴴ) j j).re =
      ∑ i : Fin d, lam j * Complex.normSq (A j i) := by
    intro j
    rw [Matrix.mul_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  simp_rw [h2]
  rw [Finset.sum_comm]

theorem trace_diagonal_mul_conjTranspose_left {d : ℕ} (lam : Fin d → ℝ) (A : Mat d) :
    (Matrix.diagonal (fun i => (lam i : ℂ)) * (Aᴴ * A)).trace.re =
      ∑ i : Fin d, ∑ j : Fin d, lam i * Complex.normSq (A j i) := by
  have h1 : (Matrix.diagonal (fun i => (lam i : ℂ)) * (Aᴴ * A)).trace =
      ∑ i : Fin d, (lam i : ℂ) * (Aᴴ * A) i i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, mul_comm (star (A j i)), Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re]

theorem QuantumChannel.apply_id (d : ℕ) (M : Mat d) : (QuantumChannel.id d).apply M = M := by
  unfold QuantumChannel.apply QuantumChannel.id
  simp

theorem QuantumChannel.apply_sum {ι : Type*} {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (s : Finset ι) (f : ι → Mat dIn) :
    𝒯.apply (∑ i ∈ s, f i) = ∑ i ∈ s, 𝒯.apply (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [QuantumChannel.apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, QuantumChannel.apply_add, ih, Finset.sum_insert ha]

theorem QuantumChannel.apply_comp {dIn dMid dOut : ℕ}
    (𝒯₂ : QuantumChannel dMid dOut) (𝒯₁ : QuantumChannel dIn dMid) (A : Mat dIn) :
    (𝒯₂.comp 𝒯₁).apply A = 𝒯₂.apply (𝒯₁.apply A) := by
  unfold QuantumChannel.apply QuantumChannel.comp
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_assoc]

theorem QuantumChannel.apply_tensor_kronMat {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ}
    (𝒯₁ : QuantumChannel dIn₁ dOut₁) (𝒯₂ : QuantumChannel dIn₂ dOut₂)
    (A : Mat dIn₁) (B : Mat dIn₂) :
    (𝒯₁.tensor 𝒯₂).apply (kronMat A B) = kronMat (𝒯₁.apply A) (𝒯₂.apply B) := by
  unfold QuantumChannel.apply QuantumChannel.tensor kronMat
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, QuantumChannel.kronRect_conjTranspose,
    QuantumChannel.kronRect_mul]
  rw [Fintype.sum_prod_type]
  ext r c
  simp only [Matrix.sum_apply, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

theorem mat_eq_sum_single_kron {d₁ d₂ : ℕ} (M : Mat (d₁ * d₂)) :
    M = ∑ i₁ : Fin d₁, ∑ j₁ : Fin d₁, ∑ i₂ : Fin d₂, ∑ j₂ : Fin d₂,
      M (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
        kronMat (Matrix.single i₁ j₁ (1 : ℂ)) (Matrix.single i₂ j₂ (1 : ℂ)) := by
  ext r c
  rcases finProdFinEquiv.surjective r with ⟨⟨r₁, r₂⟩, rfl⟩
  rcases finProdFinEquiv.surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronMat, kronRect,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply,
    Matrix.single_apply, mul_ite, mul_one, mul_zero]
  have h : ∀ (x₁ : Fin d₁) (x₂ : Fin d₁) (y₁ : Fin d₂) (y₂ : Fin d₂),
      (if x₁ = r₁ ∧ x₂ = c₁ then if y₁ = r₂ ∧ y₂ = c₂ then
        M (finProdFinEquiv (x₁, y₁)) (finProdFinEquiv (x₂, y₂)) else 0 else 0) =
      (if x₁ = r₁ then if x₂ = c₁ then if y₁ = r₂ then if y₂ = c₂ then
        M (finProdFinEquiv (x₁, y₁)) (finProdFinEquiv (x₂, y₂)) else 0 else 0 else 0 else 0) := by
    intro x₁ x₂ y₁ y₂; split_ifs <;> tauto
  calc
    M (finProdFinEquiv (r₁, r₂)) (finProdFinEquiv (c₁, c₂))
      = ∑ x₁ : Fin d₁, ∑ x₂ : Fin d₁, ∑ y₁ : Fin d₂, ∑ y₂ : Fin d₂,
          if x₁ = r₁ then if x₂ = c₁ then if y₁ = r₂ then if y₂ = c₂ then
            M (finProdFinEquiv (x₁, y₁)) (finProdFinEquiv (x₂, y₂)) else 0 else 0 else 0 else 0 := by
          simp
    _ = ∑ x₁ : Fin d₁, ∑ x₂ : Fin d₁, ∑ y₁ : Fin d₂, ∑ y₂ : Fin d₂,
          if x₁ = r₁ ∧ x₂ = c₁ then if y₁ = r₂ ∧ y₂ = c₂ then
            M (finProdFinEquiv (x₁, y₁)) (finProdFinEquiv (x₂, y₂)) else 0 else 0 := by
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
            Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => (h x₁ x₂ y₁ y₂).symm
    _ = _ := by
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
            Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          split_ifs <;> simp

theorem QuantumChannel.apply_tensor_congr {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ}
    {𝒜₁ 𝒜₂ : QuantumChannel dIn₁ dOut₁} {ℬ₁ ℬ₂ : QuantumChannel dIn₂ dOut₂}
    (h𝒜 : ∀ X, 𝒜₁.apply X = 𝒜₂.apply X) (hℬ : ∀ Y, ℬ₁.apply Y = ℬ₂.apply Y)
    (M : Mat (dIn₁ * dIn₂)) :
    (𝒜₁.tensor ℬ₁).apply M = (𝒜₂.tensor ℬ₂).apply M := by
  conv_lhs => rw [mat_eq_sum_single_kron M]
  conv_rhs => rw [mat_eq_sum_single_kron M]
  simp only [QuantumChannel.apply_sum, QuantumChannel.apply_smul,
    QuantumChannel.apply_tensor_kronMat, h𝒜, hℬ]

theorem QuantumChannel.apply_tensor_comp {dIn₁ dMid₁ dOut₁ dIn₂ dMid₂ dOut₂ : ℕ}
    (𝒜₂ : QuantumChannel dMid₁ dOut₁) (𝒜₁ : QuantumChannel dIn₁ dMid₁)
    (ℬ₂ : QuantumChannel dMid₂ dOut₂) (ℬ₁ : QuantumChannel dIn₂ dMid₂)
    (M : Mat (dIn₁ * dIn₂)) :
    ((𝒜₂.comp 𝒜₁).tensor (ℬ₂.comp ℬ₁)).apply M =
      ((𝒜₂.tensor ℬ₂).comp (𝒜₁.tensor ℬ₁)).apply M := by
  conv_lhs => rw [mat_eq_sum_single_kron M]
  conv_rhs => rw [mat_eq_sum_single_kron M]
  simp only [QuantumChannel.apply_sum, QuantumChannel.apply_smul,
    QuantumChannel.apply_comp, QuantumChannel.apply_tensor_kronMat]

theorem QuantumChannel.apply_tensorPow_one_qubit (𝒯 : QuantumChannel 2 2) (M : Mat 2) :
    (𝒯.tensorPow 1).apply M = 𝒯.apply M := by
  have h1 : ∀ (K : Mat 2), kronRect (1 : Mat 1) K = K := by
    intro K; ext i j
    fin_cases i <;> fin_cases j <;> simp [kronRect, finProdFinEquiv, Fin.divNat, Fin.modNat]
  change ∑ k : Fin (1 * 𝒯.numKraus),
      kronRect (1 : Mat 1) (𝒯.kraus (finProdFinEquiv.symm k).2) * M *
      (kronRect (1 : Mat 1) (𝒯.kraus (finProdFinEquiv.symm k).2))ᴴ = 𝒯.apply M
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_one]
  simp only [Equiv.symm_apply_apply, h1]
  rfl

theorem QuantumChannel.apply_tensorPow_two_qubit (𝒯 : QuantumChannel 2 2) (M : Mat (2 ^ 2)) :
    (𝒯.tensorPow 2).apply M = (𝒯.tensor 𝒯).apply M :=
  QuantumChannel.apply_tensor_congr (fun X => 𝒯.apply_tensorPow_one_qubit X) (fun _ => rfl) M

theorem QuantumChannel.apply_trace {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (A : Mat dIn) :
    (𝒯.apply A).trace = A.trace := by
  unfold QuantumChannel.apply
  rw [Matrix.trace_sum]
  calc
    ∑ k : Fin 𝒯.numKraus, (𝒯.kraus k * A * (𝒯.kraus k)ᴴ).trace
      = ∑ k : Fin 𝒯.numKraus, ((𝒯.kraus k)ᴴ * 𝒯.kraus k * A).trace := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ k : Fin 𝒯.numKraus, (𝒯.kraus k)ᴴ * 𝒯.kraus k) * A).trace := by
        rw [← Matrix.trace_sum, ← Matrix.sum_mul]
    _ = A.trace := by rw [𝒯.trace_preserving, Matrix.one_mul]

theorem QuantumChannel.trace_adjoint_mul {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (A : Mat dIn) (Z : Mat dOut) :
    (A * 𝒯.adjoint Z).trace = (𝒯.apply A * Z).trace := by
  unfold QuantumChannel.apply QuantumChannel.adjoint
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    (A * ((𝒯.kraus k)ᴴ * Z * 𝒯.kraus k)).trace
      = (𝒯.kraus k * A * ((𝒯.kraus k)ᴴ * Z)).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    _ = (𝒯.kraus k * A * (𝒯.kraus k)ᴴ * Z).trace := by
        simp only [Matrix.mul_assoc]

theorem QuantumChannel.trace_mul_adjoint {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (Z : Mat dOut) (A : Mat dIn) :
    (𝒯.adjoint Z * A).trace = (Z * 𝒯.apply A).trace := by
  rw [Matrix.trace_mul_comm, QuantumChannel.trace_adjoint_mul, Matrix.trace_mul_comm]

theorem mul_ketBra_mul_conjTranspose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (v u : Fin n → ℂ) :
    M * ketBra v u * Mᴴ = ketBra (M *ᵥ v) (M *ᵥ u) := by
  ext i j
  simp only [Matrix.mul_apply, ketBra, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem ketBra_posSemidef {d : ℕ} (u : Fin d → ℂ) : (ketBra u u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
  · have h : star x ⬝ᵥ (ketBra u u *ᵥ x) =
        star (∑ i : Fin d, star (u i) * x i) * (∑ j : Fin d, star (u j) * x j) := by
      simp only [dotProduct, Matrix.mulVec, ketBra, Matrix.of_apply, Pi.star_apply,
        star_sum, star_mul', star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h]
    exact star_mul_self_nonneg _

theorem ketBra_trace_self {d : ℕ} (u : Fin d → ℂ) :
    (ketBra u u).trace = (normSq u : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, ketBra, Matrix.of_apply, normSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

theorem apply_ketBra_self_posSemidef {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (u : Fin dIn → ℂ) : (𝒯.apply (ketBra u u)).PosSemidef :=
  𝒯.apply_posSemidef (ketBra_posSemidef u)

theorem posSemidef_trace_mul_nonneg {d : ℕ} {A B : Mat d}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  set U : Mat d := (hA.isHermitian.eigenvectorUnitary : Mat d)
  set lam := hA.isHermitian.eigenvalues
  have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.prop
  have hdiag : Uᴴ * A * U = Matrix.diagonal (fun i => (lam i : ℂ)) :=
    isHermitian_spectral_diag hA.isHermitian
  have htr : (A * B).trace = ∑ i : Fin d, (lam i : ℂ) * (Uᴴ * B * U) i i := by
    rw [← trace_unitary_conj_mul U A B hU_right, hdiag]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hlam : 0 ≤ lam i := hA.eigenvalues_nonneg i
  have hB' : (Uᴴ * B * U).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_mul_conjTranspose_same hB Uᴴ
  have hdiag_nn : 0 ≤ ((Uᴴ * B * U) i i).re := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB').2 (Pi.single i 1)
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ ((Uᴴ * B * U) *ᵥ Pi.single i 1) = (Uᴴ * B * U) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at h
    exact (Complex.le_def.mp h).1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hlam hdiag_nn

/-! ### Depolarizing channel action, semigroup, and positive definiteness -/

theorem pauli_twirl (A : Mat 2) :
    pauliI * A * pauliI + pauliX * A * pauliX + pauliY * A * pauliY + pauliZ * A * pauliZ =
      (2 : ℂ) • A.trace • (1 : Mat 2) := by
  have hI : pauliI = Matrix.of ![![(1 : ℂ), 0], ![0, 1]] := rfl
  have hX : pauliX = Matrix.of ![![(0 : ℂ), 1], ![1, 0]] := rfl
  have hY : pauliY = Matrix.of ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]] := rfl
  have hZ : pauliZ = Matrix.of ![![(1 : ℂ), 0], ![0, -1]] := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hI, hX, hY, hZ, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero] <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring

theorem depolChannel_apply (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (A : Mat 2) :
    (depolChannel t ht0 ht1).apply A = depolApply t A := by
  unfold QuantumChannel.apply depolChannel depolApply
  dsimp only
  rw [Fin.sum_univ_four]
  simp only [depolKraus]
  have h0 : 0 ≤ (1 + 3 * t) / 4 := by linarith
  have h1 : 0 ≤ (1 - t) / 4 := by linarith
  have hterm : ∀ (r : ℝ) (P : Mat 2), Pᴴ = P →
      ((r : ℂ) • P) * A * ((r : ℂ) • P)ᴴ = ((r * r : ℝ) : ℂ) • (P * A * P) := by
    intro r P hP
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hP,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_mul]
  have hI : pauliIᴴ = pauliI := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI]
  have hX : pauliXᴴ = pauliX := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
  have hY : pauliYᴴ = pauliY := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]
  have hZ : pauliZᴴ = pauliZ := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
  rw [hterm _ pauliI hI, hterm _ pauliX hX, hterm _ pauliY hY, hterm _ pauliZ hZ,
    Real.mul_self_sqrt h0, Real.mul_self_sqrt h1]
  have hIA : pauliI * A * pauliI = A := by
    have : pauliI = (1 : Mat 2) := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI]
    rw [this, Matrix.one_mul, Matrix.mul_one]
  have hxyz : pauliX * A * pauliX + (pauliY * A * pauliY + pauliZ * A * pauliZ) =
      (2 : ℂ) • A.trace • (1 : Mat 2) - A := by
    have htw := pauli_twirl A
    rw [hIA] at htw
    exact eq_sub_of_add_eq' (by simpa [add_assoc] using htw)
  rw [hIA, add_assoc, add_assoc, ← smul_add, ← smul_add, hxyz]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem depolChannel_adjoint (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (A : Mat 2) :
    (depolChannel t ht0 ht1).adjoint A = depolApply t A := by
  have heq : (depolChannel t ht0 ht1).adjoint A = (depolChannel t ht0 ht1).apply A := by
    unfold QuantumChannel.adjoint QuantumChannel.apply depolChannel
    dsimp only
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (depolKraus t k)ᴴ = depolKraus t k := by
      fin_cases k <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [depolKraus, pauliI, pauliX, pauliY, pauliZ])
    rw [hk]
  rw [heq, depolChannel_apply]

theorem depolApply_comp (t₁ t₂ : ℝ) (ht₂ : t₂ ≠ 0) (A : Mat 2) :
    depolApply t₁ A = depolApply (t₁ / t₂) (depolApply t₂ A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depolApply, Matrix.trace, Fin.sum_univ_two] <;>
    field_simp [ht₂] <;> ring

theorem depolChannel_tensorPow_comp (n : ℕ) (t₁ t₂ : ℝ)
    (ht₁0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂0 : 0 < t₂) (ht₂1 : t₂ ≤ 1)
    (M : Mat (2 ^ n)) :
    ((depolChannel t₁ ht₁0 (le_trans h12 ht₂1)).tensorPow n).apply M =
      (((depolChannel (t₁ / t₂) (div_nonneg ht₁0 (le_of_lt ht₂0))
        ((div_le_one ht₂0).mpr h12)).tensorPow n).comp
        ((depolChannel t₂ (le_of_lt ht₂0) ht₂1).tensorPow n)).apply M := by
  induction n with
  | zero =>
    rw [QuantumChannel.apply_comp]
    let M0 : Mat 1 := M
    change (QuantumChannel.id 1).apply M0 = (QuantumChannel.id 1).apply ((QuantumChannel.id 1).apply M0)
    simp only [QuantumChannel.apply_id]
  | succ n ih =>
    let M' : Mat (2 ^ n * 2) := M
    have hcomp := QuantumChannel.apply_tensor_comp
      ((depolChannel (t₁ / t₂) (div_nonneg ht₁0 (le_of_lt ht₂0))
        ((div_le_one ht₂0).mpr h12)).tensorPow n)
      ((depolChannel t₂ (le_of_lt ht₂0) ht₂1).tensorPow n)
      (depolChannel (t₁ / t₂) (div_nonneg ht₁0 (le_of_lt ht₂0)) ((div_le_one ht₂0).mpr h12))
      (depolChannel t₂ (le_of_lt ht₂0) ht₂1) M'
    change (((depolChannel t₁ ht₁0 (le_trans h12 ht₂1)).tensorPow n).tensor
        (depolChannel t₁ ht₁0 (le_trans h12 ht₂1))).apply M' =
      ((((depolChannel (t₁ / t₂) (div_nonneg ht₁0 (le_of_lt ht₂0))
        ((div_le_one ht₂0).mpr h12)).tensorPow n).tensor
        (depolChannel (t₁ / t₂) (div_nonneg ht₁0 (le_of_lt ht₂0))
          ((div_le_one ht₂0).mpr h12))).comp
        (((depolChannel t₂ (le_of_lt ht₂0) ht₂1).tensorPow n).tensor
          (depolChannel t₂ (le_of_lt ht₂0) ht₂1))).apply M'
    rw [← hcomp]
    refine QuantumChannel.apply_tensor_congr (fun X => ih X) (fun Y => ?_) M'
    rw [QuantumChannel.apply_comp, depolChannel_apply, depolChannel_apply, depolChannel_apply]
    exact depolApply_comp t₁ t₂ (ne_of_gt ht₂0) Y

private def partialTraceR {d : ℕ} (M : Mat (d * 2)) : Mat d :=
  Matrix.of fun i j => ∑ c : Fin 2, M (finProdFinEquiv (i, c)) (finProdFinEquiv (j, c))

private theorem partialTraceR_posSemidef {d : ℕ} {M : Mat (d * 2)} (hM : M.PosSemidef) :
    (partialTraceR M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [partialTraceR, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hh := congrArg (fun N => N (finProdFinEquiv (i, c)) (finProdFinEquiv (j, c))) hM.1
    simpa [Matrix.conjTranspose_apply] using hh
  · have hsum : star x ⬝ᵥ (partialTraceR M *ᵥ x) =
        ∑ c : Fin 2,
          star (fun idx : Fin (d * 2) => if (finProdFinEquiv.symm idx).2 = c
            then x (finProdFinEquiv.symm idx).1 else 0) ⬝ᵥ
          (M *ᵥ (fun idx : Fin (d * 2) => if (finProdFinEquiv.symm idx).2 = c
            then x (finProdFinEquiv.symm idx).1 else 0)) := by
      symm
      calc
        ∑ c : Fin 2,
            star (fun idx : Fin (d * 2) => if (finProdFinEquiv.symm idx).2 = c
              then x (finProdFinEquiv.symm idx).1 else 0) ⬝ᵥ
            (M *ᵥ (fun idx : Fin (d * 2) => if (finProdFinEquiv.symm idx).2 = c
              then x (finProdFinEquiv.symm idx).1 else 0))
          = ∑ c : Fin 2, ∑ i : Fin d, ∑ j : Fin d,
              star (x i) * (M (finProdFinEquiv (i, c)) (finProdFinEquiv (j, c)) * x j) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : ∀ a : Fin 2,
                star (if (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2 = c
                  then x (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1 else 0) =
                if a = c then star (x i) else 0 := by
              intro a; simp only [Equiv.symm_apply_apply]; split_ifs <;> simp
            simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [← Equiv.sum_comp finProdFinEquiv
              (fun idx => M (finProdFinEquiv (i, c)) idx *
                if (finProdFinEquiv.symm idx).2 = c then x (finProdFinEquiv.symm idx).1 else 0),
              Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Equiv.symm_apply_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
        _ = ∑ i : Fin d, star (x i) * ∑ j : Fin d,
              (∑ c : Fin 2, M (finProdFinEquiv (i, c)) (finProdFinEquiv (j, c))) * x j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
        _ = star x ⬝ᵥ (partialTraceR M *ᵥ x) := by
            simp only [dotProduct, Matrix.mulVec, partialTraceR, Matrix.of_apply, Pi.star_apply]
    rw [hsum]
    exact Finset.sum_nonneg fun c _ => hM.2 _

private theorem partialTraceR_trace {d : ℕ} (M : Mat (d * 2)) :
    (partialTraceR M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceR, Matrix.of_apply]
  have h1 : ∑ i : Fin d, ∑ c : Fin 2, M (finProdFinEquiv (i, c)) (finProdFinEquiv (i, c)) =
      ∑ p : Fin d × Fin 2, M (finProdFinEquiv p) (finProdFinEquiv p) :=
    (Fintype.sum_prod_type (fun p : Fin d × Fin 2 => M (finProdFinEquiv p) (finProdFinEquiv p))).symm
  rw [h1]
  exact Equiv.sum_comp finProdFinEquiv (fun idx => M idx idx)

private theorem kronMat_one_posSemidef {d : ℕ} {P : Mat d} (hP : P.PosSemidef) :
    (kronMat P (1 : Mat 2)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hP ⊢
  refine ⟨?_, fun x => ?_⟩
  · unfold kronMat Matrix.IsHermitian
    rw [QuantumChannel.kronRect_conjTranspose, hP.1, Matrix.conjTranspose_one]
  · have hsum : star x ⬝ᵥ (kronMat P (1 : Mat 2) *ᵥ x) =
        ∑ c : Fin 2,
          star (fun i : Fin d => x (finProdFinEquiv (i, c))) ⬝ᵥ
            (P *ᵥ (fun i : Fin d => x (finProdFinEquiv (i, c)))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [kronMat, kronRect, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [hsum]
    exact Finset.sum_nonneg fun c _ => hP.2 _

private theorem partialTraceR_single_kron {d : ℕ} (a b : Fin d) (c d' : Fin 2) :
    partialTraceR (kronMat (Matrix.single a b (1 : ℂ)) (Matrix.single c d' (1 : ℂ))) =
      (Matrix.single c d' (1 : ℂ)).trace • Matrix.single a b (1 : ℂ) := by
  ext i j
  simp only [partialTraceR, Matrix.of_apply, kronMat, kronRect, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Equiv.symm_apply_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Matrix.single_apply, Fin.sum_univ_two]
  fin_cases c <;> fin_cases d' <;> simp

private theorem partialTraceR_add {d : ℕ} (A B : Mat (d * 2)) :
    partialTraceR (A + B) = partialTraceR A + partialTraceR B := by
  ext i j; simp [partialTraceR, Finset.sum_add_distrib]

private theorem partialTraceR_smul {d : ℕ} (c : ℂ) (A : Mat (d * 2)) :
    partialTraceR (c • A) = c • partialTraceR A := by
  ext i j; simp only [partialTraceR, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem partialTraceR_sum {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Mat (d * 2)) :
    partialTraceR (∑ i ∈ s, f i) = ∑ i ∈ s, partialTraceR (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp [partialTraceR]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, partialTraceR_add, ih, Finset.sum_insert ha]

theorem depolChannel_tensorPow_ge_smul_one (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {M : Mat (2 ^ n)} (hM : M.PosSemidef) :
    (((depolChannel t ht0 ht1).tensorPow n).apply M -
      ((((1 - t) / 2) ^ n : ℝ) : ℂ) • M.trace • (1 : Mat (2 ^ n))).PosSemidef := by
  induction n with
  | zero =>
    let M0 : Mat 1 := M
    have hzero : (QuantumChannel.id 1).apply M0 -
        ((((1 - t) / 2) ^ 0 : ℝ) : ℂ) • M0.trace • (1 : Mat 1) = 0 := by
      rw [QuantumChannel.apply_id, pow_zero, Complex.ofReal_one, one_smul]
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.trace]
    change ((QuantumChannel.id 1).apply M0 -
        ((((1 - t) / 2) ^ 0 : ℝ) : ℂ) • M0.trace • (1 : Mat 1)).PosSemidef
    rw [hzero]
    exact Matrix.PosSemidef.zero
  | succ n ih =>
    let M' : Mat (2 ^ n * 2) := M
    have hM' : M'.PosSemidef := hM
    have hdecomp :
        (((depolChannel t ht0 ht1).tensorPow n).tensor (depolChannel t ht0 ht1)).apply M' =
          (t : ℂ) • (((depolChannel t ht0 ht1).tensorPow n).tensor (QuantumChannel.id 2)).apply M' +
          (((1 - t) / 2 : ℝ) : ℂ) •
            kronMat (((depolChannel t ht0 ht1).tensorPow n).apply (partialTraceR M')) (1 : Mat 2) := by
      have hkr_add : ∀ (X : Mat (2 ^ n)) (Y₁ Y₂ : Mat 2),
          kronMat X (Y₁ + Y₂) = kronMat X Y₁ + kronMat X Y₂ := by
        intro X Y₁ Y₂; ext r c; simp [kronMat, kronRect, mul_add]
      have hkr_smul : ∀ (c : ℂ) (X : Mat (2 ^ n)) (Y : Mat 2),
          kronMat X (c • Y) = c • kronMat X Y := by
        intro c X Y; ext r c'; simp [kronMat, kronRect]; ring
      have hM_eq := mat_eq_sum_single_kron (d₁ := 2 ^ n) (d₂ := 2) M'
      have hM_pt : partialTraceR M' =
          ∑ i₁ : Fin (2 ^ n), ∑ j₁ : Fin (2 ^ n), ∑ i₂ : Fin 2, ∑ j₂ : Fin 2,
            M' (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
              ((Matrix.single i₂ j₂ (1 : ℂ)).trace • Matrix.single i₁ j₁ (1 : ℂ)) := by
        conv_lhs => rw [hM_eq]
        simp only [partialTraceR_sum, partialTraceR_smul, partialTraceR_single_kron]
      have hL :
          (((depolChannel t ht0 ht1).tensorPow n).tensor (depolChannel t ht0 ht1)).apply M' =
            ∑ i₁ : Fin (2 ^ n), ∑ j₁ : Fin (2 ^ n), ∑ i₂ : Fin 2, ∑ j₂ : Fin 2,
              ((t : ℂ) • M' (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
                kronMat (((depolChannel t ht0 ht1).tensorPow n).apply (Matrix.single i₁ j₁ (1 : ℂ)))
                  (Matrix.single i₂ j₂ (1 : ℂ)) +
              (((1 - t) / 2 : ℝ) : ℂ) • M' (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
                (Matrix.single i₂ j₂ (1 : ℂ)).trace •
                  kronMat (((depolChannel t ht0 ht1).tensorPow n).apply (Matrix.single i₁ j₁ (1 : ℂ))) 1) := by
        conv_lhs => rw [hM_eq]
        simp only [QuantumChannel.apply_sum, QuantumChannel.apply_smul,
          QuantumChannel.apply_tensor_kronMat, depolChannel_apply, depolApply, hkr_add, hkr_smul,
          smul_add]
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
          Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
        congr 1
        · rw [smul_smul, smul_smul]; congr 1; ring
        · simp only [smul_smul]; congr 1; ring
      have hR1 :
          (t : ℂ) • (((depolChannel t ht0 ht1).tensorPow n).tensor (QuantumChannel.id 2)).apply M' =
            ∑ i₁ : Fin (2 ^ n), ∑ j₁ : Fin (2 ^ n), ∑ i₂ : Fin 2, ∑ j₂ : Fin 2,
              (t : ℂ) • M' (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
                kronMat (((depolChannel t ht0 ht1).tensorPow n).apply (Matrix.single i₁ j₁ (1 : ℂ)))
                  (Matrix.single i₂ j₂ (1 : ℂ)) := by
        conv_lhs => rw [hM_eq]
        simp only [QuantumChannel.apply_sum, QuantumChannel.apply_smul,
          QuantumChannel.apply_tensor_kronMat, QuantumChannel.apply_id, Finset.smul_sum]
      have hR2 :
          (((1 - t) / 2 : ℝ) : ℂ) •
              kronMat (((depolChannel t ht0 ht1).tensorPow n).apply (partialTraceR M')) (1 : Mat 2) =
            ∑ i₁ : Fin (2 ^ n), ∑ j₁ : Fin (2 ^ n), ∑ i₂ : Fin 2, ∑ j₂ : Fin 2,
              (((1 - t) / 2 : ℝ) : ℂ) • M' (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
                (Matrix.single i₂ j₂ (1 : ℂ)).trace •
                  kronMat (((depolChannel t ht0 ht1).tensorPow n).apply (Matrix.single i₁ j₁ (1 : ℂ))) 1 := by
        rw [hM_pt]
        simp only [QuantumChannel.apply_sum, QuantumChannel.apply_smul]
        ext r c
        simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
          Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
        ring
      rw [hL, hR1, hR2]
      simp only [Finset.sum_add_distrib]
    change ((((depolChannel t ht0 ht1).tensorPow n).tensor (depolChannel t ht0 ht1)).apply M' -
      ((((1 - t) / 2) ^ (n + 1) : ℝ) : ℂ) • M'.trace • (1 : Mat (2 ^ n * 2))).PosSemidef
    rw [hdecomp]
    have hterm1 : ((t : ℂ) • (((depolChannel t ht0 ht1).tensorPow n).tensor
        (QuantumChannel.id 2)).apply M').PosSemidef := by
      have hpsd := (((depolChannel t ht0 ht1).tensorPow n).tensor
        (QuantumChannel.id 2)).apply_posSemidef hM'
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd ⊢
      refine ⟨?_, fun x => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          hpsd.1]
      · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (Complex.zero_le_real.mpr ht0) (hpsd.2 x)
    have hpt_psd : (partialTraceR M').PosSemidef := partialTraceR_posSemidef hM'
    have hih := ih hpt_psd
    have htr_pt : (partialTraceR M').trace = M'.trace := partialTraceR_trace M'
    rw [htr_pt] at hih
    have hkr := kronMat_one_posSemidef hih
    have hkr_sub :
        kronMat (((depolChannel t ht0 ht1).tensorPow n).apply (partialTraceR M') -
          ((((1 - t) / 2) ^ n : ℝ) : ℂ) • M'.trace • (1 : Mat (2 ^ n))) (1 : Mat 2) =
        kronMat (((depolChannel t ht0 ht1).tensorPow n).apply (partialTraceR M')) (1 : Mat 2) -
          ((((1 - t) / 2) ^ n : ℝ) : ℂ) • M'.trace • (1 : Mat (2 ^ n * 2)) := by
      have h1 : kronMat (1 : Mat (2 ^ n)) (1 : Mat 2) = (1 : Mat (2 ^ n * 2)) :=
        QuantumChannel.kronRect_one
      rw [← h1]
      ext r c
      simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, mul_assoc]
    rw [hkr_sub] at hkr
    have hc : 0 ≤ (1 - t) / 2 := by linarith
    have hterm2 : ((((1 - t) / 2 : ℝ) : ℂ) •
        (kronMat (((depolChannel t ht0 ht1).tensorPow n).apply (partialTraceR M')) (1 : Mat 2) -
          ((((1 - t) / 2) ^ n : ℝ) : ℂ) • M'.trace • (1 : Mat (2 ^ n * 2)))).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hkr ⊢
      refine ⟨?_, fun x => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          hkr.1]
      · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (Complex.zero_le_real.mpr hc) (hkr.2 x)
    have heq :
        (t : ℂ) • (((depolChannel t ht0 ht1).tensorPow n).tensor (QuantumChannel.id 2)).apply M' +
        (((1 - t) / 2 : ℝ) : ℂ) •
          kronMat (((depolChannel t ht0 ht1).tensorPow n).apply (partialTraceR M')) (1 : Mat 2) -
        ((((1 - t) / 2) ^ (n + 1) : ℝ) : ℂ) • M'.trace • (1 : Mat (2 ^ n * 2)) =
        (t : ℂ) • (((depolChannel t ht0 ht1).tensorPow n).tensor (QuantumChannel.id 2)).apply M' +
        (((1 - t) / 2 : ℝ) : ℂ) •
          (kronMat (((depolChannel t ht0 ht1).tensorPow n).apply (partialTraceR M')) (1 : Mat 2) -
            ((((1 - t) / 2) ^ n : ℝ) : ℂ) • M'.trace • (1 : Mat (2 ^ n * 2))) := by
      have hpow : ((((1 - t) / 2) ^ (n + 1) : ℝ) : ℂ) =
          (((1 - t) / 2 : ℝ) : ℂ) * ((((1 - t) / 2) ^ n : ℝ) : ℂ) := by
        rw [pow_succ', Complex.ofReal_mul]
      ext r c
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hpow]
      ring
    rw [heq]
    exact hterm1.add hterm2

theorem depolChannel_tensorPow_posDef (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (u : Fin (2 ^ n) → ℂ) (hu : IsUnitVec u) :
    (((depolChannel t ht0 (le_of_lt ht1)).tensorPow n).apply (ketBra u u)).PosDef := by
  have hge := depolChannel_tensorPow_ge_smul_one n t ht0 (le_of_lt ht1) (ketBra_posSemidef u)
  rw [ketBra_trace_self, hu, Complex.ofReal_one, one_smul] at hge
  set c : ℝ := ((1 - t) / 2) ^ n
  have hc_pos : 0 < c := pow_pos (by linarith) n
  have h1_pd : ((c : ℂ) • (1 : Mat (2 ^ n))).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one]
    · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hx_pos : (0 : ℂ) < star x ⬝ᵥ x := by
        have hdot : star x ⬝ᵥ x = (normSq x : ℂ) := by
          simp only [dotProduct, Pi.star_apply, normSq, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        rw [hdot, Complex.zero_lt_real]
        by_contra hle
        push Not at hle
        have h0 : ∑ j : Fin (2 ^ n), Complex.normSq (x j) = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
        have hzero : ∀ i : Fin (2 ^ n), Complex.normSq (x i) = 0 := by
          intro i
          exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
            (fun j _ => Complex.normSq_nonneg (x j))).mp h0 i (Finset.mem_univ i)
        apply hx
        ext i
        exact Complex.normSq_eq_zero.mp (hzero i)
      exact mul_pos (Complex.zero_lt_real.mpr hc_pos) hx_pos
  have heq : ((depolChannel t ht0 (le_of_lt ht1)).tensorPow n).apply (ketBra u u) =
      (((depolChannel t ht0 (le_of_lt ht1)).tensorPow n).apply (ketBra u u) -
        (c : ℂ) • (1 : Mat (2 ^ n))) + (c : ℂ) • (1 : Mat (2 ^ n)) := by
    abel
  rw [heq]
  exact posSemidef_add_posDef hge h1_pd

/-! ### SLD ratio: Sylvester formula, unitary covariance, variational bound, and postprocessing -/

theorem sldRatio_eq_of_apply_eq {dIn dOut : ℕ}
    {𝒯₁ 𝒯₂ : QuantumChannel dIn dOut} (h : ∀ A, 𝒯₁.apply A = 𝒯₂.apply A)
    (u v : Fin dIn → ℂ) :
    sldRatio 𝒯₁ u v = sldRatio 𝒯₂ u v := by
  have h1 : 𝒯₁.apply (ketBra u u) = 𝒯₂.apply (ketBra u u) := h _
  have h2 : 𝒯₁.apply (ketBra v u) = 𝒯₂.apply (ketBra v u) := h _
  set hρ₁ := apply_ketBra_self_isHermitian 𝒯₁ u
  have hU1 : (hρ₁.eigenvectorUnitary : Mat dOut)ᴴ * (hρ₁.eigenvectorUnitary : Mat dOut) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hρ₁.eigenvectorUnitary.prop
  have hspec1 :
      (hρ₁.eigenvectorUnitary : Mat dOut)ᴴ * 𝒯₂.apply (ketBra u u) *
        (hρ₁.eigenvectorUnitary : Mat dOut) =
      Matrix.diagonal (fun i => (hρ₁.eigenvalues i : ℂ)) := by
    rw [← h1]
    exact isHermitian_spectral_diag hρ₁
  have hbasis := c01_quadratic_criterion_equivalence.2.2.2.2.1 𝒯₂ u v
    (hρ₁.eigenvectorUnitary : Mat dOut) hρ₁.eigenvalues hU1 hspec1
  change sldRatioAtBasis (hρ₁.eigenvectorUnitary : Mat dOut) hρ₁.eigenvalues (𝒯₁.apply (ketBra v u)) =
    sldRatio 𝒯₂ u v
  rw [h2]
  exact hbasis

theorem sldRatio_eq_trace_of_sylvester {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ) (X : Mat dOut)
    (hpd : (𝒯.apply (ketBra u u)).PosDef)
    (hsylv : 𝒯.apply (ketBra u u) * X + X * 𝒯.apply (ketBra u u) = 𝒯.apply (ketBra v u)) :
    sldRatio 𝒯 u v = (Xᴴ * 𝒯.apply (ketBra v u)).trace.re := by
  set ρ := 𝒯.apply (ketBra u u)
  set C := 𝒯.apply (ketBra v u)
  set hρ := apply_ketBra_self_isHermitian 𝒯 u
  set U : Mat dOut := (hρ.eigenvectorUnitary : Mat dOut)
  set lam := hρ.eigenvalues
  have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ.eigenvectorUnitary.prop
  have hdiag : Uᴴ * ρ * U = Matrix.diagonal (fun i => (lam i : ℂ)) :=
    isHermitian_spectral_diag hρ
  have hlam_pos : ∀ i : Fin dOut, 0 < lam i := fun i => hpd.eigenvalues_pos i
  set X' := Uᴴ * X * U
  set C' := Uᴴ * C * U
  have hsylv' : Matrix.diagonal (fun i => (lam i : ℂ)) * X' +
      X' * Matrix.diagonal (fun i => (lam i : ℂ)) = C' := by
    calc
      Matrix.diagonal (fun i => (lam i : ℂ)) * X' +
          X' * Matrix.diagonal (fun i => (lam i : ℂ))
        = (Uᴴ * ρ * U) * (Uᴴ * X * U) + (Uᴴ * X * U) * (Uᴴ * ρ * U) := by rw [hdiag]
      _ = Uᴴ * (ρ * (U * Uᴴ) * X + X * (U * Uᴴ) * ρ) * U := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Uᴴ * (ρ * X + X * ρ) * U := by rw [hU_right, Matrix.mul_one, Matrix.mul_one]
      _ = C' := by rw [hsylv]
  have hX'_entry : ∀ i j : Fin dOut, X' i j = C' i j / ((lam i + lam j : ℝ) : ℂ) := by
    intro i j
    have hij := congrArg (fun M => M i j) hsylv'
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hpos : ((lam i + lam j : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos (hlam_pos i) (hlam_pos j)))
    rw [eq_div_iff hpos]
    push_cast
    linear_combination hij
  have htr : (Xᴴ * C).trace = (X'ᴴ * C').trace := by
    have hX'h : X'ᴴ = Uᴴ * Xᴴ * U := by
      simp only [X', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hX'h, trace_unitary_conj_mul U Xᴴ C hU_right]
  rw [htr]
  have hcalc : (X'ᴴ * C').trace.re =
      ∑ i : Fin dOut, ∑ j : Fin dOut, Complex.normSq (C' i j) / (lam i + lam j) := by
    rw [trace_mul_eq_sum X'ᴴ C', Complex.re_sum]
    conv_lhs =>
      arg 2; ext j
      rw [Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, hX'_entry i j, star_div₀, Complex.star_def, Complex.conj_ofReal,
      div_mul_eq_mul_div]
    have hmul : (starRingEnd ℂ) (C' i j) * C' i j = (Complex.normSq (C' i j) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [hmul, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hcalc]
  unfold sldRatio sldRatioAtBasis
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ite_eq_left_iff]
  intro h; exact absurd (add_pos (hlam_pos i) (hlam_pos j)) h

theorem sldRatio_unitary_conj {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (U : Mat dIn) (V : Mat dOut) (hV : Vᴴ * V = 1)
    (hcov : ∀ A : Mat dIn, 𝒯.apply (U * A * Uᴴ) = V * 𝒯.apply A * Vᴴ)
    (u v : Fin dIn → ℂ) :
    sldRatio 𝒯 (U *ᵥ u) (U *ᵥ v) = sldRatio 𝒯 u v := by
  have hρ_eq : 𝒯.apply (ketBra (U *ᵥ u) (U *ᵥ u)) = V * 𝒯.apply (ketBra u u) * Vᴴ := by
    rw [← mul_ketBra_mul_conjTranspose, hcov]
  have hC_eq : 𝒯.apply (ketBra (U *ᵥ v) (U *ᵥ u)) = V * 𝒯.apply (ketBra v u) * Vᴴ := by
    rw [← mul_ketBra_mul_conjTranspose, hcov]
  set hρ := apply_ketBra_self_isHermitian 𝒯 u
  set W : Mat dOut := (hρ.eigenvectorUnitary : Mat dOut)
  set lam := hρ.eigenvalues
  have hW_left : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hρ.eigenvectorUnitary.prop
  have hVW_left : (V * W)ᴴ * (V * W) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V W, hV, Matrix.one_mul,
      hW_left]
  have hdiag : (V * W)ᴴ * 𝒯.apply (ketBra (U *ᵥ u) (U *ᵥ u)) * (V * W) =
      Matrix.diagonal (fun i => (lam i : ℂ)) := by
    rw [hρ_eq, Matrix.conjTranspose_mul]
    calc
      Wᴴ * Vᴴ * (V * 𝒯.apply (ketBra u u) * Vᴴ) * (V * W)
        = Wᴴ * (Vᴴ * V) * 𝒯.apply (ketBra u u) * (Vᴴ * V) * W := by
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * 𝒯.apply (ketBra u u) * W := by rw [hV, Matrix.mul_one, Matrix.mul_one]
      _ = Matrix.diagonal (fun i => (lam i : ℂ)) := isHermitian_spectral_diag hρ
  have hbasis := c01_quadratic_criterion_equivalence.2.2.2.2.1 𝒯 (U *ᵥ u) (U *ᵥ v)
    (V * W) lam hVW_left hdiag
  rw [← hbasis]
  have hC' : (V * W)ᴴ * 𝒯.apply (ketBra (U *ᵥ v) (U *ᵥ u)) * (V * W) =
      Wᴴ * 𝒯.apply (ketBra v u) * W := by
    rw [hC_eq, Matrix.conjTranspose_mul]
    calc
      Wᴴ * Vᴴ * (V * 𝒯.apply (ketBra v u) * Vᴴ) * (V * W)
        = Wᴴ * (Vᴴ * V) * 𝒯.apply (ketBra v u) * (Vᴴ * V) * W := by
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * 𝒯.apply (ketBra v u) * W := by rw [hV, Matrix.mul_one, Matrix.mul_one]
  change sldRatioAtBasis (V * W) lam (𝒯.apply (ketBra (U *ᵥ v) (U *ᵥ u))) =
    sldRatioAtBasis W lam (𝒯.apply (ketBra v u))
  unfold sldRatioAtBasis
  simp only [hC']

theorem variational_cauchy_schwarz_any {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ) (Z : Mat dOut) :
    Complex.normSq ((Z * 𝒯.apply (ketBra v u)).trace) ≤
      (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re * sldRatio 𝒯 u v := by
  set ρ := 𝒯.apply (ketBra u u)
  set C := 𝒯.apply (ketBra v u)
  set hρ := apply_ketBra_self_isHermitian 𝒯 u
  set U : Mat dOut := (hρ.eigenvectorUnitary : Mat dOut)
  set lam := hρ.eigenvalues
  have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ.eigenvectorUnitary.prop
  have hρ_psd : ρ.PosSemidef := apply_ketBra_self_posSemidef 𝒯 u
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i => hρ_psd.eigenvalues_nonneg i
  have hdiag : Uᴴ * ρ * U = Matrix.diagonal (fun i => (lam i : ℂ)) :=
    isHermitian_spectral_diag hρ
  set Z' := Uᴴ * Z * U
  set C' := Uᴴ * C * U
  have hC'_zero : ∀ i j : Fin dOut, lam i + lam j ≤ 0 → C' i j = 0 := by
    intro i j hij
    have hlj : lam j = 0 := by linarith [hlam_nonneg i, hlam_nonneg j]
    have hdiag_j : (Uᴴ * ρ * U) j j = 0 := by rw [hdiag]; simp [hlj]
    have hρ_form : Uᴴ * ρ * U = ∑ k : Fin 𝒯.numKraus,
        ketBra ((Uᴴ * 𝒯.kraus k) *ᵥ u) ((Uᴴ * 𝒯.kraus k) *ᵥ u) := by
      unfold ρ QuantumChannel.apply
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_ketBra_mul_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have hC_form : C' = ∑ k : Fin 𝒯.numKraus,
        ketBra ((Uᴴ * 𝒯.kraus k) *ᵥ v) ((Uᴴ * 𝒯.kraus k) *ᵥ u) := by
      unfold C' C QuantumChannel.apply
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_ketBra_mul_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have hsum_re : ∑ k : Fin 𝒯.numKraus, Complex.normSq (((Uᴴ * 𝒯.kraus k) *ᵥ u) j) = 0 := by
      have h0 : ((Uᴴ * ρ * U) j j).re = 0 := by rw [hdiag_j]; rfl
      rw [hρ_form, Matrix.sum_apply, Complex.re_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ketBra, Matrix.of_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hw_zero : ∀ k : Fin 𝒯.numKraus, ((Uᴴ * 𝒯.kraus k) *ᵥ u) j = 0 := by
      intro k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (fun k' _ => Complex.normSq_nonneg _)).mp hsum_re k (Finset.mem_univ k)
      exact Complex.normSq_eq_zero.mp hk
    rw [hC_form, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [ketBra, hw_zero k]
  have htrZC : (Z * C).trace = ∑ p : Fin dOut × Fin dOut,
      if 0 < lam p.1 + lam p.2 then Z' p.2 p.1 * C' p.1 p.2 else 0 := by
    rw [← trace_unitary_conj_mul U Z C hU_right, trace_mul_eq_sum Z' C', Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · rw [hC'_zero i j (not_lt.mp h), mul_zero]
  have htrDen : (ρ * (Z * Zᴴ + Zᴴ * Z)).trace.re =
      ∑ p : Fin dOut × Fin dOut, (lam p.1 + lam p.2) * Complex.normSq (Z' p.2 p.1) := by
    have hZZ : Uᴴ * (Z * Zᴴ) * U = Z' * Z'ᴴ := by
      have h1 : Z' * Z'ᴴ = Uᴴ * Z * (U * Uᴴ) * Zᴴ * U := by
        simp only [Z', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [h1, hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hZ'Z : Uᴴ * (Zᴴ * Z) * U = Z'ᴴ * Z' := by
      have h1 : Z'ᴴ * Z' = Uᴴ * Zᴴ * (U * Uᴴ) * Z * U := by
        simp only [Z', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [h1, hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htr : (ρ * (Z * Zᴴ + Zᴴ * Z)).trace =
        (Matrix.diagonal (fun i => (lam i : ℂ)) * (Z' * Z'ᴴ + Z'ᴴ * Z')).trace := by
      rw [← trace_unitary_conj_mul U ρ (Z * Zᴴ + Zᴴ * Z) hU_right, hdiag,
        Matrix.mul_add, Matrix.add_mul, hZZ, hZ'Z]
    rw [htr, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
      trace_diagonal_mul_conjTranspose_right lam Z',
      trace_diagonal_mul_conjTranspose_left lam Z',
      Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  let f : Fin dOut × Fin dOut → ℝ := fun p =>
    if 0 < lam p.1 + lam p.2 then Real.sqrt (lam p.1 + lam p.2) * ‖Z' p.2 p.1‖ else 0
  let g : Fin dOut × Fin dOut → ℝ := fun p =>
    if 0 < lam p.1 + lam p.2 then ‖C' p.1 p.2‖ / Real.sqrt (lam p.1 + lam p.2) else 0
  have hnorm_le : ‖(Z * C).trace‖ ≤ ∑ p : Fin dOut × Fin dOut, f p * g p := by
    rw [htrZC]
    calc
      ‖∑ p : Fin dOut × Fin dOut, if 0 < lam p.1 + lam p.2 then Z' p.2 p.1 * C' p.1 p.2 else 0‖
        ≤ ∑ p : Fin dOut × Fin dOut, ‖if 0 < lam p.1 + lam p.2 then Z' p.2 p.1 * C' p.1 p.2 else 0‖ :=
          norm_sum_le _ _
      _ = ∑ p : Fin dOut × Fin dOut, f p * g p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [f, g]
          split_ifs with h
          · rw [norm_mul]
            have hsq : Real.sqrt (lam p.1 + lam p.2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
            field_simp [hsq]
          · simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin dOut × Fin dOut)) f g
  have hfg_nonneg : 0 ≤ ‖(Z * C).trace‖ := norm_nonneg _
  have hsq_le : Complex.normSq ((Z * C).trace) ≤ (∑ p, f p ^ 2) * (∑ p, g p ^ 2) := by
    rw [Complex.normSq_eq_norm_sq]
    exact le_trans (pow_le_pow_left₀ hfg_nonneg hnorm_le 2) hcs
  have hf_le : ∑ p : Fin dOut × Fin dOut, f p ^ 2 ≤ (ρ * (Z * Zᴴ + Zᴴ * Z)).trace.re := by
    rw [htrDen]
    refine Finset.sum_le_sum fun p _ => ?_
    dsimp only [f]
    split_ifs with h
    · rw [mul_pow, Real.sq_sqrt (le_of_lt h), Complex.normSq_eq_norm_sq]
    · rw [zero_pow (by norm_num)]
      exact mul_nonneg (add_nonneg (hlam_nonneg p.1) (hlam_nonneg p.2)) (Complex.normSq_nonneg _)
  have hg_eq : ∑ p : Fin dOut × Fin dOut, g p ^ 2 = sldRatio 𝒯 u v := by
    unfold sldRatio sldRatioAtBasis
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    split_ifs with h
    · rw [div_pow, Real.sq_sqrt (le_of_lt h), Complex.normSq_eq_norm_sq]
    · simp
  rw [hg_eq] at hsq_le
  exact le_trans hsq_le (mul_le_mul_of_nonneg_right hf_le (sldRatio_nonneg 𝒯 u v))

theorem sldRatio_comp_le {dIn dMid dOut : ℕ}
    (𝒟 : QuantumChannel dMid dOut) (𝒯 : QuantumChannel dIn dMid) (u v : Fin dIn → ℂ) :
    sldRatio (𝒟.comp 𝒯) u v ≤ sldRatio 𝒯 u v := by
  by_cases hR0 : sldRatio (𝒟.comp 𝒯) u v = 0
  · rw [hR0]; exact sldRatio_nonneg 𝒯 u v
  have hR_pos : 0 < sldRatio (𝒟.comp 𝒯) u v := lt_of_le_of_ne (sldRatio_nonneg _ _ _) (Ne.symm hR0)
  set ρ := (𝒟.comp 𝒯).apply (ketBra u u)
  set C := (𝒟.comp 𝒯).apply (ketBra v u)
  set hρ := apply_ketBra_self_isHermitian (𝒟.comp 𝒯) u
  set U : Mat dOut := (hρ.eigenvectorUnitary : Mat dOut)
  set lam := hρ.eigenvalues
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hρ.eigenvectorUnitary.prop
  have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hρ.eigenvectorUnitary.prop
  have hdiag : Uᴴ * ρ * U = Matrix.diagonal (fun i => (lam i : ℂ)) :=
    isHermitian_spectral_diag hρ
  set C' := Uᴴ * C * U
  let Z' : Mat dOut := Matrix.of fun i j =>
    if 0 < lam i + lam j then star (C' j i) / ((lam i + lam j : ℝ) : ℂ) else 0
  let Z : Mat dOut := U * Z' * Uᴴ
  have hZ_conj : Uᴴ * Z * U = Z' := by
    calc
      Uᴴ * (U * Z' * Uᴴ) * U = (Uᴴ * U) * Z' * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = Z' := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  have htrZC : (Z * C).trace = (sldRatio (𝒟.comp 𝒯) u v : ℂ) := by
    rw [← trace_unitary_conj_mul U Z C hU_right, hZ_conj, trace_mul_eq_sum Z' C']
    unfold sldRatio sldRatioAtBasis
    rw [Complex.ofReal_sum]
    conv_rhs => arg 2; ext i; rw [Complex.ofReal_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Z', Matrix.of_apply]
    have hcomm : lam j + lam i = lam i + lam j := add_comm _ _
    rw [hcomm]
    split_ifs with h
    · rw [div_mul_eq_mul_div, mul_comm (star (C' i j)), Complex.star_def, Complex.mul_conj,
        ← Complex.ofReal_div]
    · simp
  have htrDen : (ρ * (Z * Zᴴ + Zᴴ * Z)).trace.re = sldRatio (𝒟.comp 𝒯) u v := by
    have hZh : Uᴴ * Zᴴ * U = Z'ᴴ := by
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        using congrArg Matrix.conjTranspose hZ_conj
    have hZZ : Uᴴ * (Z * Zᴴ) * U = Z' * Z'ᴴ := by
      calc
        Uᴴ * (Z * Zᴴ) * U = (Uᴴ * Z * U) * (Uᴴ * Zᴴ * U) := by
          calc
            Uᴴ * (Z * Zᴴ) * U = Uᴴ * Z * (U * Uᴴ) * Zᴴ * U := by
              rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (Uᴴ * Z * U) * (Uᴴ * Zᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Z' * Z'ᴴ := by rw [hZ_conj, hZh]
    have hZ'Z : Uᴴ * (Zᴴ * Z) * U = Z'ᴴ * Z' := by
      calc
        Uᴴ * (Zᴴ * Z) * U = (Uᴴ * Zᴴ * U) * (Uᴴ * Z * U) := by
          calc
            Uᴴ * (Zᴴ * Z) * U = Uᴴ * Zᴴ * (U * Uᴴ) * Z * U := by
              rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (Uᴴ * Zᴴ * U) * (Uᴴ * Z * U) := by simp only [Matrix.mul_assoc]
        _ = Z'ᴴ * Z' := by rw [hZ_conj, hZh]
    have h1 : (ρ * (Z * Zᴴ + Zᴴ * Z)).trace =
        (Matrix.diagonal (fun i => (lam i : ℂ)) * (Z' * Z'ᴴ + Z'ᴴ * Z')).trace := by
      rw [← trace_unitary_conj_mul U ρ (Z * Zᴴ + Zᴴ * Z) hU_right, hdiag,
        Matrix.mul_add, Matrix.add_mul, hZZ, hZ'Z]
    rw [h1, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
      trace_diagonal_mul_conjTranspose_right lam Z',
      trace_diagonal_mul_conjTranspose_left lam Z']
    change (∑ i : Fin dOut, ∑ j : Fin dOut, lam j * Complex.normSq (Z' j i)) +
      (∑ i : Fin dOut, ∑ j : Fin dOut, lam i * Complex.normSq (Z' j i)) =
      sldRatioAtBasis U lam C
    unfold sldRatioAtBasis
    change (∑ i : Fin dOut, ∑ j : Fin dOut, lam j * Complex.normSq (Z' j i)) +
      (∑ i : Fin dOut, ∑ j : Fin dOut, lam i * Complex.normSq (Z' j i)) =
      ∑ i : Fin dOut, ∑ j : Fin dOut,
        if 0 < lam i + lam j then Complex.normSq (C' i j) / (lam i + lam j) else 0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Z', Matrix.of_apply]
    have hcomm : lam j + lam i = lam i + lam j := add_comm _ _
    rw [hcomm]
    split_ifs with h
    · rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj]
      have hne : lam i + lam j ≠ 0 := ne_of_gt h
      field_simp [hne]
      ring
    · simp
  set W : Mat dMid := 𝒟.adjoint Z
  have hW_num : (W * 𝒯.apply (ketBra v u)).trace = (sldRatio (𝒟.comp 𝒯) u v : ℂ) := by
    rw [QuantumChannel.trace_mul_adjoint, ← QuantumChannel.apply_comp]
    exact htrZC
  have hks := c01_quadratic_criterion_equivalence.1 𝒟 Z
  have hdiff_psd : (𝒟.adjoint (Z * Zᴴ + Zᴴ * Z) - (W * Wᴴ + Wᴴ * W)).PosSemidef := by
    have hadd : 𝒟.adjoint (Z * Zᴴ + Zᴴ * Z) = 𝒟.adjoint (Z * Zᴴ) + 𝒟.adjoint (Zᴴ * Z) := by
      unfold QuantumChannel.adjoint
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_add, Matrix.add_mul]
    rw [hadd]
    have heq : 𝒟.adjoint (Z * Zᴴ) + 𝒟.adjoint (Zᴴ * Z) - (W * Wᴴ + Wᴴ * W) =
        (𝒟.adjoint (Z * Zᴴ) - W * Wᴴ) + (𝒟.adjoint (Zᴴ * Z) - Wᴴ * W) := by abel
    rw [heq]
    exact hks.1.add hks.2
  have hden_le : (𝒯.apply (ketBra u u) * (W * Wᴴ + Wᴴ * W)).trace.re ≤
      sldRatio (𝒟.comp 𝒯) u v := by
    have hnn := posSemidef_trace_mul_nonneg (apply_ketBra_self_posSemidef 𝒯 u) hdiff_psd
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
    have hpull : (𝒯.apply (ketBra u u) * 𝒟.adjoint (Z * Zᴴ + Zᴴ * Z)).trace.re =
        sldRatio (𝒟.comp 𝒯) u v := by
      rw [QuantumChannel.trace_adjoint_mul, ← QuantumChannel.apply_comp]
      exact htrDen
    linarith
  have hcs := variational_cauchy_schwarz_any 𝒯 u v W
  rw [hW_num, Complex.normSq_ofReal] at hcs
  have hle : sldRatio (𝒟.comp 𝒯) u v * sldRatio (𝒟.comp 𝒯) u v ≤
      sldRatio (𝒟.comp 𝒯) u v * sldRatio 𝒯 u v :=
    le_trans hcs (mul_le_mul_of_nonneg_right hden_le (sldRatio_nonneg 𝒯 u v))
  exact le_of_mul_le_mul_left hle hR_pos

theorem sldRatio_depol_tensorPow_mono (n : ℕ) (t₁ t₂ : ℝ)
    (ht₁0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂1 : t₂ ≤ 1)
    (u v : Fin (2 ^ n) → ℂ) :
    sldRatio ((depolChannel t₁ ht₁0 (le_trans h12 ht₂1)).tensorPow n) u v ≤
      sldRatio ((depolChannel t₂ (le_trans ht₁0 h12) ht₂1).tensorPow n) u v := by
  by_cases ht₂0 : t₂ = 0
  · have ht₁_eq : t₁ = 0 := le_antisymm (ht₂0 ▸ h12) ht₁0
    subst ht₁_eq; subst ht₂0; exact le_rfl
  · have ht₂_pos : 0 < t₂ := lt_of_le_of_ne (le_trans ht₁0 h12) (Ne.symm ht₂0)
    rw [sldRatio_eq_of_apply_eq (depolChannel_tensorPow_comp n t₁ t₂ ht₁0 h12 ht₂_pos ht₂1)]
    exact sldRatio_comp_le _ _ u v

/-! ### 1-use exact ratio `R = t²` -/

theorem depol_one_use_sldRatio (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (u v : Fin 2 → ℂ) (huv : IsOrthonormalPair u v) :
    sldRatio (depolChannel t (le_of_lt ht0) (le_of_lt ht1)) u v = t ^ 2 := by
  have hpd := depolChannel_tensorPow_posDef 1 t (le_of_lt ht0) ht1 u huv.1
  have hpd1 : ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).apply (ketBra u u)).PosDef := by
    rw [← (depolChannel t (le_of_lt ht0) (le_of_lt ht1)).apply_tensorPow_one_qubit]; exact hpd
  have htr_uu : (ketBra u u).trace = 1 := by rw [ketBra_trace_self, huv.1]; simp
  have htr_vu : (ketBra v u).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, ketBra, Matrix.of_apply]
    have := huv.2.2
    unfold innerC at this
    simpa [mul_comm] using this
  have hρ : (depolChannel t (le_of_lt ht0) (le_of_lt ht1)).apply (ketBra u u) =
      (t : ℂ) • ketBra u u + (((1 - t) / 2 : ℝ) : ℂ) • (1 : Mat 2) := by
    rw [depolChannel_apply, depolApply, htr_uu, one_smul]
  have hC : (depolChannel t (le_of_lt ht0) (le_of_lt ht1)).apply (ketBra v u) =
      (t : ℂ) • ketBra v u := by
    rw [depolChannel_apply, depolApply, htr_vu, zero_smul, smul_zero, add_zero]
  have hkb_uv : ketBra u u * ketBra v u = 0 := by
    ext i j
    simp only [Matrix.mul_apply, ketBra, Matrix.of_apply, Matrix.zero_apply]
    have hmul : ∑ k : Fin 2, u i * star (u k) * (v k * star (u j)) =
        u i * (∑ k : Fin 2, star (u k) * v k) * star (u j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [hmul, show ∑ k : Fin 2, star (u k) * v k = 0 from huv.2.2, mul_zero, zero_mul]
  have hkb_vu : ketBra v u * ketBra u u = ketBra v u := by
    ext i j
    simp only [Matrix.mul_apply, ketBra, Matrix.of_apply]
    have hmul : ∑ k : Fin 2, v i * star (u k) * (u k * star (u j)) =
        v i * (∑ k : Fin 2, star (u k) * u k) * star (u j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    have hu1 : ∑ k : Fin 2, star (u k) * u k = 1 := by
      have h := huv.1; unfold IsUnitVec normSq at h
      have h2 : ∑ k : Fin 2, star (u k) * u k = ((∑ k : Fin 2, Complex.normSq (u k) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [h2, h]; simp
    rw [hmul, hu1, mul_one]
  let X : Mat 2 := (t : ℂ) • ketBra v u
  have hsylv : (depolChannel t (le_of_lt ht0) (le_of_lt ht1)).apply (ketBra u u) * X +
      X * (depolChannel t (le_of_lt ht0) (le_of_lt ht1)).apply (ketBra u u) =
      (depolChannel t (le_of_lt ht0) (le_of_lt ht1)).apply (ketBra v u) := by
    rw [hρ, hC]
    simp only [X, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hkb_uv, hkb_vu, smul_zero, zero_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [sldRatio_eq_trace_of_sylvester _ _ _ X hpd1 hsylv, hC]
  have hXh : Xᴴ = (t : ℂ) • ketBra u v := by
    ext i j; simp [X, ketBra, Matrix.conjTranspose_apply, mul_comm]
  rw [hXh, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  have htr : (ketBra u v * ketBra v u).trace = 1 := by
    have hmul : ketBra u v * ketBra v u = ketBra u u := by
      ext i j
      simp only [Matrix.mul_apply, ketBra, Matrix.of_apply]
      have h1 : ∑ k : Fin 2, u i * star (v k) * (v k * star (u j)) =
          u i * (∑ k : Fin 2, star (v k) * v k) * star (u j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_; ring
      have hv1 : ∑ k : Fin 2, star (v k) * v k = 1 := by
        have h := huv.2.1; unfold IsUnitVec normSq at h
        have h2 : ∑ k : Fin 2, star (v k) * v k = ((∑ k : Fin 2, Complex.normSq (v k) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        rw [h2, h]; simp
      rw [h1, hv1, mul_one]
    rw [hmul, htr_uu]
  rw [htr]
  simp [pow_two]

/-! ### 2-use unitary covariance, Schmidt decomposition, and `R ≤ t²` -/

theorem depolApply_unitary_conj (t : ℝ) (U : Mat 2) (hU : Uᴴ * U = 1) (A : Mat 2) :
    depolApply t (U * A * Uᴴ) = U * depolApply t A * Uᴴ := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  unfold depolApply
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hU', Matrix.trace_mul_cycle, hU, Matrix.one_mul]

theorem depol_two_use_unitary_cov (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (U₁ U₂ : Mat 2) (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) (A : Mat (2 ^ 2)) :
    ((depolChannel t ht0 ht1).tensorPow 2).apply (kronMat U₁ U₂ * A * (kronMat U₁ U₂)ᴴ) =
      kronMat U₁ U₂ * ((depolChannel t ht0 ht1).tensorPow 2).apply A * (kronMat U₁ U₂)ᴴ := by
  rw [(depolChannel t ht0 ht1).apply_tensorPow_two_qubit,
    (depolChannel t ht0 ht1).apply_tensorPow_two_qubit]
  have hA := mat_eq_sum_single_kron (d₁ := 2) (d₂ := 2) A
  change ((depolChannel t ht0 ht1).tensor (depolChannel t ht0 ht1)).apply
      (kronMat U₁ U₂ * A * (kronMat U₁ U₂)ᴴ) =
    kronMat U₁ U₂ * ((depolChannel t ht0 ht1).tensor (depolChannel t ht0 ht1)).apply A *
      (kronMat U₁ U₂)ᴴ
  conv_lhs => rw [hA]
  conv_rhs => rw [hA]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    QuantumChannel.apply_sum, QuantumChannel.apply_smul]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
    Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  congr 1
  have h1 : kronMat U₁ U₂ * kronMat (Matrix.single i₁ j₁ (1 : ℂ)) (Matrix.single i₂ j₂ (1 : ℂ)) *
      (kronMat U₁ U₂)ᴴ =
      kronMat (U₁ * Matrix.single i₁ j₁ 1 * U₁ᴴ) (U₂ * Matrix.single i₂ j₂ 1 * U₂ᴴ) := by
    unfold kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul,
      QuantumChannel.kronRect_mul]
  have h2 : kronMat U₁ U₂ *
      kronMat (depolApply t (Matrix.single i₁ j₁ 1)) (depolApply t (Matrix.single i₂ j₂ 1)) *
      (kronMat U₁ U₂)ᴴ =
      kronMat (U₁ * depolApply t (Matrix.single i₁ j₁ 1) * U₁ᴴ)
        (U₂ * depolApply t (Matrix.single i₂ j₂ 1) * U₂ᴴ) := by
    unfold kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul,
      QuantumChannel.kronRect_mul]
  rw [h1, QuantumChannel.apply_tensor_kronMat, QuantumChannel.apply_tensor_kronMat,
    depolChannel_apply, depolChannel_apply, depolChannel_apply, depolChannel_apply,
    depolApply_unitary_conj t U₁ hU₁, depolApply_unitary_conj t U₂ hU₂, ← h2]

private theorem mat2_conjTranspose_mul_eq_one (a b c d : ℂ)
    (h00 : star a * a + star c * c = 1)
    (h01 : star a * b + star c * d = 0)
    (h11 : star b * b + star d * d = 1) :
    (!![a, b; c, d] : Mat 2)ᴴ * !![a, b; c, d] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
  · exact h00
  · exact h01
  · have h := congrArg star h01
    rw [star_add, star_mul', star_mul', star_star, star_star, star_zero] at h
    linear_combination h
  · exact h11

private theorem mat2_diag_mul_transpose (c s a b e f : ℂ) (N : Mat 2)
    (h00 : N 0 0 = c * a) (h01 : N 0 1 = c * e)
    (h10 : N 1 0 = s * b) (h11 : N 1 1 = s * f) :
    N = Matrix.diagonal ![c, s] * (!![a, b; e, f] : Mat 2)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val']
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem schmidt_two_qubit (u : Fin (2 ^ 2) → ℂ) (hu : IsUnitVec u) :
    ∃ (U₁ U₂ : Mat 2) (c s : ℝ),
      U₁ᴴ * U₁ = 1 ∧ U₂ᴴ * U₂ = 1 ∧ 0 ≤ c ∧ 0 ≤ s ∧ c ^ 2 + s ^ 2 = 1 ∧
      u = kronMat U₁ U₂ *ᵥ ![(c : ℂ), 0, 0, (s : ℂ)] := by
  let M : Mat 2 := Matrix.of fun a b => u (finProdFinEquiv (a, b))
  have hMM : (M * Mᴴ).PosSemidef := by
    simpa [Matrix.mul_one] using posSemidef_mul_conjTranspose_same (Matrix.PosSemidef.one (n := Fin 2)) M
  set U₁ : Mat 2 := (hMM.isHermitian.eigenvectorUnitary : Mat 2)
  set lam := hMM.isHermitian.eigenvalues
  have hU₁ : U₁ᴴ * U₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hMM.isHermitian.eigenvectorUnitary.prop
  have hU₁' : U₁ * U₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hMM.isHermitian.eigenvectorUnitary.prop
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => hMM.eigenvalues_nonneg i
  have hdiag : U₁ᴴ * (M * Mᴴ) * U₁ = Matrix.diagonal (fun i => (lam i : ℂ)) :=
    isHermitian_spectral_diag hMM.isHermitian
  let N : Mat 2 := U₁ᴴ * M
  have hNN : N * Nᴴ = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    simpa [N, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using hdiag
  have htr : lam 0 + lam 1 = 1 := by
    have h1 : (M * Mᴴ).trace = (lam 0 : ℂ) + (lam 1 : ℂ) := by
      have : (N * Nᴴ).trace = (M * Mᴴ).trace := by
        simpa [N, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          using trace_unitary_conj U₁ (M * Mᴴ) hU₁'
      rw [← this, hNN]
      simp [Matrix.trace, Fin.sum_univ_two]
    have h2 : (M * Mᴴ).trace = (normSq u : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, M,
        Matrix.of_apply, normSq, Complex.ofReal_sum]
      have hsum : ∑ i : Fin 2, ∑ j : Fin 2,
          u (finProdFinEquiv (i, j)) * star (u (finProdFinEquiv (i, j))) =
          ∑ p : Fin 2 × Fin 2, u (finProdFinEquiv p) * star (u (finProdFinEquiv p)) :=
        (Fintype.sum_prod_type (fun p : Fin 2 × Fin 2 =>
          u (finProdFinEquiv p) * star (u (finProdFinEquiv p)))).symm
      rw [hsum]
      have heq_rhs : ∑ idx : Fin (2 ^ 2), (Complex.normSq (u idx) : ℂ) =
          ∑ p : Fin 2 × Fin 2, (Complex.normSq (u (finProdFinEquiv p)) : ℂ) :=
        (Equiv.sum_comp (finProdFinEquiv (m := 2) (n := 2))
          (fun idx : Fin (2 * 2) => (Complex.normSq (u idx) : ℂ))).symm
      rw [heq_rhs]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.star_def, Complex.mul_conj]
    have h3 : ((lam 0 + lam 1 : ℝ) : ℂ) = 1 := by
      push_cast; rw [← h1, h2, hu]; simp
    exact Complex.ofReal_injective (by simpa using h3)
  let c : ℝ := Real.sqrt (lam 0)
  let s : ℝ := Real.sqrt (lam 1)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [Real.sq_sqrt (hlam_nn 0), Real.sq_sqrt (hlam_nn 1), htr]
  have hN00 : Complex.normSq (N 0 0) + Complex.normSq (N 0 1) = lam 0 := by
    have h := congrArg (fun X => (X 0 0).re) hNN
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, ↓reduceIte, Complex.add_re, Complex.ofReal_re] at h
    simpa [Complex.star_def, Complex.mul_conj] using h
  have hN11 : Complex.normSq (N 1 0) + Complex.normSq (N 1 1) = lam 1 := by
    have h := congrArg (fun X => (X 1 1).re) hNN
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, ↓reduceIte, Complex.add_re, Complex.ofReal_re] at h
    simpa [Complex.star_def, Complex.mul_conj] using h
  have hN01 : N 0 0 * star (N 1 0) + N 0 1 * star (N 1 1) = 0 := by
    have h := congrArg (fun X => X 0 1) hNN
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply] using h
  have hU₂_ex : ∃ U₂ : Mat 2, U₂ᴴ * U₂ = 1 ∧
      N = Matrix.diagonal ![(c : ℂ), (s : ℂ)] * U₂ᵀ := by
    by_cases hlam0 : lam 0 = 0
    · have hlam1 : lam 1 = 1 := by linarith
      have hc_eq : c = 0 := by simp [c, hlam0]
      have hs_eq : s = 1 := by simp [s, hlam1]
      have hN0_zero : N 0 0 = 0 ∧ N 0 1 = 0 := by
        rw [hlam0] at hN00
        have ha : Complex.normSq (N 0 0) = 0 := by
          linarith [Complex.normSq_nonneg (N 0 0), Complex.normSq_nonneg (N 0 1)]
        have hb : Complex.normSq (N 0 1) = 0 := by linarith
        exact ⟨Complex.normSq_eq_zero.mp ha, Complex.normSq_eq_zero.mp hb⟩
      have hnorm1 : star (N 1 0) * N 1 0 + star (N 1 1) * N 1 1 = 1 := by
        have h := congrArg Complex.ofReal hN11
        rw [hlam1, Complex.ofReal_add, Complex.ofReal_one] at h
        rw [mul_comm (star (N 1 0)), mul_comm (star (N 1 1)), Complex.star_def,
          Complex.mul_conj, Complex.mul_conj]
        exact h
      refine ⟨!![-star (N 1 1), N 1 0; star (N 1 0), N 1 1], ?_, ?_⟩
      · refine mat2_conjTranspose_mul_eq_one _ _ _ _ ?_ ?_ hnorm1
        · simp only [star_neg, star_star, neg_mul, mul_neg, neg_neg]
          linear_combination hnorm1
        · simp only [star_neg, star_star]; ring
      · exact mat2_diag_mul_transpose _ _ _ _ _ _ N
          (by simp [hc_eq, hN0_zero.1]) (by simp [hc_eq, hN0_zero.2])
          (by simp [hs_eq]) (by simp [hs_eq])
    · have hc_pos : 0 < c := Real.sqrt_pos.mpr (lt_of_le_of_ne (hlam_nn 0) (Ne.symm hlam0))
      have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
      let e00 : ℂ := N 0 0 / (c : ℂ)
      let e01 : ℂ := N 0 1 / (c : ℂ)
      have he0_norm : star e00 * e00 + star e01 * e01 = 1 := by
        have h : (Complex.normSq (N 0 0) : ℂ) + (Complex.normSq (N 0 1) : ℂ) = ((c : ℂ) * (c : ℂ)) := by
          rw [← Complex.ofReal_add, hN00, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn 0)]
        simp only [e00, e01, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_div_comm, div_mul_div_comm, ← add_div, mul_comm ((starRingEnd ℂ) (N 0 0)),
          mul_comm ((starRingEnd ℂ) (N 0 1)), Complex.mul_conj, Complex.mul_conj, h,
          div_self (mul_ne_zero hc_ne hc_ne)]
      by_cases hlam1 : lam 1 = 0
      · have hs_eq : s = 0 := by simp [s, hlam1]
        have hN1_zero : N 1 0 = 0 ∧ N 1 1 = 0 := by
          rw [hlam1] at hN11
          have ha : Complex.normSq (N 1 0) = 0 := by
            linarith [Complex.normSq_nonneg (N 1 0), Complex.normSq_nonneg (N 1 1)]
          have hb : Complex.normSq (N 1 1) = 0 := by linarith
          exact ⟨Complex.normSq_eq_zero.mp ha, Complex.normSq_eq_zero.mp hb⟩
        refine ⟨!![e00, -star e01; e01, star e00], ?_, ?_⟩
        · refine mat2_conjTranspose_mul_eq_one _ _ _ _ he0_norm ?_ ?_
          · ring
          · simp only [star_neg, star_star, neg_mul, mul_neg, neg_neg]
            linear_combination he0_norm
        · exact mat2_diag_mul_transpose _ _ _ _ _ _ N
            (by simp only [e00]; exact (mul_div_cancel₀ _ hc_ne).symm)
            (by simp only [e01]; exact (mul_div_cancel₀ _ hc_ne).symm)
            (by simp [hs_eq, hN1_zero.1]) (by simp [hs_eq, hN1_zero.2])
      · have hs_pos : 0 < s := Real.sqrt_pos.mpr (lt_of_le_of_ne (hlam_nn 1) (Ne.symm hlam1))
        have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
        let e10 : ℂ := N 1 0 / (s : ℂ)
        let e11 : ℂ := N 1 1 / (s : ℂ)
        have he1_norm : star e10 * e10 + star e11 * e11 = 1 := by
          have h : (Complex.normSq (N 1 0) : ℂ) + (Complex.normSq (N 1 1) : ℂ) = ((s : ℂ) * (s : ℂ)) := by
            rw [← Complex.ofReal_add, hN11, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn 1)]
          simp only [e10, e11, star_div₀, Complex.star_def, Complex.conj_ofReal]
          rw [div_mul_div_comm, div_mul_div_comm, ← add_div, mul_comm ((starRingEnd ℂ) (N 1 0)),
            mul_comm ((starRingEnd ℂ) (N 1 1)), Complex.mul_conj, Complex.mul_conj, h,
            div_self (mul_ne_zero hs_ne hs_ne)]
        have he01_orth : star e00 * e10 + star e01 * e11 = 0 := by
          have hstar : (starRingEnd ℂ) (N 0 0) * N 1 0 + (starRingEnd ℂ) (N 0 1) * N 1 1 = 0 := by
            have h := congrArg star hN01
            rw [star_add, star_mul', star_mul', star_star, star_star, star_zero] at h
            simp only [Complex.star_def] at h
            linear_combination h
          simp only [e00, e01, e10, e11, star_div₀, Complex.star_def, Complex.conj_ofReal]
          rw [div_mul_div_comm, div_mul_div_comm, ← add_div, hstar, zero_div]
        refine ⟨!![e00, e10; e01, e11], ?_, ?_⟩
        · exact mat2_conjTranspose_mul_eq_one _ _ _ _ he0_norm he01_orth he1_norm
        · exact mat2_diag_mul_transpose _ _ _ _ _ _ N
            (by simp only [e00]; exact (mul_div_cancel₀ _ hc_ne).symm)
            (by simp only [e01]; exact (mul_div_cancel₀ _ hc_ne).symm)
            (by simp only [e10]; exact (mul_div_cancel₀ _ hs_ne).symm)
            (by simp only [e11]; exact (mul_div_cancel₀ _ hs_ne).symm)
  obtain ⟨U₂, hU₂, hN_eq⟩ := hU₂_ex
  have hM_eq : M = U₁ * Matrix.diagonal ![(c : ℂ), (s : ℂ)] * U₂ᵀ := by
    calc
      M = (U₁ * U₁ᴴ) * M := by rw [hU₁', Matrix.one_mul]
      _ = U₁ * N := by simp only [N, Matrix.mul_assoc]
      _ = U₁ * Matrix.diagonal ![(c : ℂ), (s : ℂ)] * U₂ᵀ := by rw [hN_eq, Matrix.mul_assoc]
  refine ⟨U₁, U₂, c, s, hU₁, hU₂, hc0, hs0, hcs, ?_⟩
  ext idx
  rcases (finProdFinEquiv (m := 2) (n := 2)).surjective idx with ⟨⟨a, b⟩, rfl⟩
  have hMab : u (finProdFinEquiv (a, b)) = M a b := rfl
  rw [hMab, hM_eq]
  have hkv : ∀ (a b : Fin 2),
      (kronMat U₁ U₂ *ᵥ ![(c : ℂ), 0, 0, (s : ℂ)]) (finProdFinEquiv (a, b)) =
        U₁ a 0 * U₂ b 0 * (c : ℂ) + U₁ a 1 * U₂ b 1 * (s : ℂ) := by
    intro a b
    have hsum4 : ∀ f : Fin (2 * 2) → ℂ,
        ∑ x : Fin (2 * 2), f x = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ :=
      Fin.sum_univ_four
    rw [Matrix.mulVec, dotProduct, hsum4]
    have h0 : finProdFinEquiv.symm (⟨0, by decide⟩ : Fin (2 * 2)) = (0, 0) := by decide
    have h1 : finProdFinEquiv.symm (⟨1, by decide⟩ : Fin (2 * 2)) = (0, 1) := by decide
    have h2 : finProdFinEquiv.symm (⟨2, by decide⟩ : Fin (2 * 2)) = (1, 0) := by decide
    have h3 : finProdFinEquiv.symm (⟨3, by decide⟩ : Fin (2 * 2)) = (1, 1) := by decide
    have hv0 : (![(c : ℂ), 0, 0, (s : ℂ)] : Fin (2 * 2) → ℂ) ⟨0, by decide⟩ = (c : ℂ) := rfl
    have hv1 : (![(c : ℂ), 0, 0, (s : ℂ)] : Fin (2 * 2) → ℂ) ⟨1, by decide⟩ = 0 := rfl
    have hv2 : (![(c : ℂ), 0, 0, (s : ℂ)] : Fin (2 * 2) → ℂ) ⟨2, by decide⟩ = 0 := rfl
    have hv3 : (![(c : ℂ), 0, 0, (s : ℂ)] : Fin (2 * 2) → ℂ) ⟨3, by decide⟩ = (s : ℂ) := rfl
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Equiv.symm_apply_apply, h0, h1, h2, h3, hv0, hv1, hv2, hv3, mul_zero, add_zero]
  rw [hkv a b]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero]
  ring

private theorem depol_two_use_apply_explicit (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (A : Mat 2) (B : Mat 2) :
    ((depolChannel t ht0 ht1).tensorPow 2).apply (kronMat A B) =
      kronMat (depolApply t A) (depolApply t B) := by
  rw [(depolChannel t ht0 ht1).apply_tensorPow_two_qubit, QuantumChannel.apply_tensor_kronMat,
    depolChannel_apply, depolChannel_apply]

theorem sylv4_odd1 (a00 a33 a03 d z02 z10 z13 z32 r02 r10 r13 r32 : ℝ)
    (h1 : (a00 + d) * z10 + a03 * z13 = r10)
    (h2 : a03 * z10 + (a33 + d) * z13 = r13)
    (h3 : (a00 + d) * z02 + a03 * z32 = r02)
    (h4 : a03 * z02 + (a33 + d) * z32 = r32) :
    let R : Mat 4 := ![![(a00 : ℂ), 0, 0, (a03 : ℂ)], ![0, (d : ℂ), 0, 0], ![0, 0, (d : ℂ), 0],
      ![(a03 : ℂ), 0, 0, (a33 : ℂ)]]
    let Z : Mat 4 := ![![0, 0, (z02 : ℂ), 0], ![(z10 : ℂ), 0, 0, (z13 : ℂ)], ![0, 0, 0, 0],
      ![0, 0, (z32 : ℂ), 0]]
    let C : Mat 4 := ![![0, 0, (r02 : ℂ), 0], ![(r10 : ℂ), 0, 0, (r13 : ℂ)], ![0, 0, 0, 0],
      ![0, 0, (r32 : ℂ), 0]]
    R * Z + Z * R = C := by
  intro R Z C
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [R, Z, C] <;>
    (norm_cast; first | linear_combination h1 | linear_combination h2
                      | linear_combination h3 | linear_combination h4)

theorem sylv4_odd2 (a00 a33 a03 d z02 z10 z13 z32 r02 r10 r13 r32 : ℝ)
    (h1 : (a00 + d) * z10 + a03 * z13 = r10)
    (h2 : a03 * z10 + (a33 + d) * z13 = r13)
    (h3 : (a00 + d) * z02 + a03 * z32 = r02)
    (h4 : a03 * z02 + (a33 + d) * z32 = r32) :
    let R : Mat 4 := ![![(a00 : ℂ), 0, 0, (a03 : ℂ)], ![0, (d : ℂ), 0, 0], ![0, 0, (d : ℂ), 0],
      ![(a03 : ℂ), 0, 0, (a33 : ℂ)]]
    let Z : Mat 4 := ![![0, (z02 : ℂ), 0, 0], ![0, 0, 0, 0], ![(z10 : ℂ), 0, 0, (z13 : ℂ)],
      ![0, (z32 : ℂ), 0, 0]]
    let C : Mat 4 := ![![0, (r02 : ℂ), 0, 0], ![0, 0, 0, 0], ![(r10 : ℂ), 0, 0, (r13 : ℂ)],
      ![0, (r32 : ℂ), 0, 0]]
    R * Z + Z * R = C := by
  intro R Z C
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [R, Z, C] <;>
    (norm_cast; first | linear_combination h1 | linear_combination h2
                      | linear_combination h3 | linear_combination h4)

theorem sylv4_even (a00 a33 a03 d z00 z03 z30 z33 r00 r03 r30 r33 : ℝ)
    (h1 : 2 * a00 * z00 + a03 * z30 + z03 * a03 = r00)
    (h2 : (a00 + a33) * z03 + a03 * (z00 + z33) = r03)
    (h3 : (a00 + a33) * z30 + a03 * (z00 + z33) = r30)
    (h4 : 2 * a33 * z33 + a03 * z03 + z30 * a03 = r33) :
    let R : Mat 4 := ![![(a00 : ℂ), 0, 0, (a03 : ℂ)], ![0, (d : ℂ), 0, 0], ![0, 0, (d : ℂ), 0],
      ![(a03 : ℂ), 0, 0, (a33 : ℂ)]]
    let Z : Mat 4 := ![![(z00 : ℂ), 0, 0, (z03 : ℂ)], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![(z30 : ℂ), 0, 0, (z33 : ℂ)]]
    let C : Mat 4 := ![![(r00 : ℂ), 0, 0, (r03 : ℂ)], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![(r30 : ℂ), 0, 0, (r33 : ℂ)]]
    R * Z + Z * R = C := by
  intro R Z C
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [R, Z, C] <;>
    (norm_cast; first | linear_combination h1 | linear_combination h2
                      | linear_combination h3 | linear_combination h4)

theorem sylv2_alg (a b d w det c00 c01 c10 c11 : ℝ)
    (hdet : a * b - d ^ 2 = det) (htr : a + b = w) (hne : 2 * w * det ≠ 0) :
    let z00 := (det * c00 + (b * c00 - d * c10) * b + (b * c01 - d * c11) * (-d)) / (2 * w * det)
    let z01 := (det * c01 + (b * c00 - d * c10) * (-d) + (b * c01 - d * c11) * a) / (2 * w * det)
    let z10 := (det * c10 + (-d * c00 + a * c10) * b + (-d * c01 + a * c11) * (-d)) / (2 * w * det)
    let z11 := (det * c11 + (-d * c00 + a * c10) * (-d) + (-d * c01 + a * c11) * a) / (2 * w * det)
    (2 * a * z00 + d * z10 + z01 * d = c00) ∧
    ((a + b) * z01 + d * (z00 + z11) = c01) ∧
    ((a + b) * z10 + d * (z00 + z11) = c10) ∧
    (2 * b * z11 + d * z01 + z10 * d = c11) := by
  dsimp only
  have hw : w ≠ 0 := fun h => hne (by simp [h])
  have hdt : det ≠ 0 := fun h => hne (by simp [h])
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (field_simp [hw, hdt]; rw [← hdet, ← htr]; ring)

theorem trace_cross_zero_4 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 : ℂ) :
    let X1 : Mat 4 := ![![0, 0, a1, 0], ![a2, 0, 0, a3], ![0, 0, 0, 0], ![0, 0, a4, 0]]
    let X2 : Mat 4 := ![![0, b1, 0, 0], ![0, 0, 0, 0], ![b2, 0, 0, b3], ![0, b4, 0, 0]]
    let X3 : Mat 4 := ![![c1, 0, 0, c2], ![0, 0, 0, 0], ![0, 0, 0, 0], ![c3, 0, 0, c4]]
    let Y1 : Mat 4 := ![![0, 0, d1, 0], ![d2, 0, 0, d3], ![0, 0, 0, 0], ![0, 0, d4, 0]]
    (X1ᴴ * X2).trace = 0 ∧ (X1ᴴ * X3).trace = 0 ∧ (X2ᴴ * Y1).trace = 0 ∧
    (X2ᴴ * X3).trace = 0 ∧ (X3ᴴ * Y1).trace = 0 ∧ (X3ᴴ * X2).trace = 0 := by
  intro X1 X2 X3 Y1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [trace_mul_eq_sum]; simp only [Matrix.conjTranspose_apply]; simp [X1, X2, X3, Y1, Fin.sum_univ_four])

theorem trace_odd1_real (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) :
    let X : Mat 4 := ![![0, 0, (a1 : ℂ), 0], ![(a2 : ℂ), 0, 0, (a3 : ℂ)], ![0, 0, 0, 0], ![0, 0, (a4 : ℂ), 0]]
    let C : Mat 4 := ![![0, 0, (b1 : ℂ), 0], ![(b2 : ℂ), 0, 0, (b3 : ℂ)], ![0, 0, 0, 0], ![0, 0, (b4 : ℂ), 0]]
    (Xᴴ * C).trace.re = a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 := by
  intro X C
  rw [trace_mul_eq_sum]
  simp only [Matrix.conjTranspose_apply]
  simp [X, C, Fin.sum_univ_four]
  ring

theorem trace_odd2_real (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) :
    let X : Mat 4 := ![![0, (a1 : ℂ), 0, 0], ![0, 0, 0, 0], ![(a2 : ℂ), 0, 0, (a3 : ℂ)], ![0, (a4 : ℂ), 0, 0]]
    let C : Mat 4 := ![![0, (b1 : ℂ), 0, 0], ![0, 0, 0, 0], ![(b2 : ℂ), 0, 0, (b3 : ℂ)], ![0, (b4 : ℂ), 0, 0]]
    (Xᴴ * C).trace.re = a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 := by
  intro X C
  rw [trace_mul_eq_sum]
  simp only [Matrix.conjTranspose_apply]
  simp [X, C, Fin.sum_univ_four]
  ring

theorem trace_even_real (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) :
    let X : Mat 4 := ![![(a1 : ℂ), 0, 0, (a2 : ℂ)], ![0, 0, 0, 0], ![0, 0, 0, 0], ![(a3 : ℂ), 0, 0, (a4 : ℂ)]]
    let C : Mat 4 := ![![(b1 : ℂ), 0, 0, (b2 : ℂ)], ![0, 0, 0, 0], ![0, 0, 0, 0], ![(b3 : ℂ), 0, 0, (b4 : ℂ)]]
    (Xᴴ * C).trace.re = a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 := by
  intro X C
  rw [trace_mul_eq_sum]
  simp only [Matrix.conjTranspose_apply]
  simp [X, C, Fin.sum_univ_four]
  ring

theorem odd_trace_val_identity (t c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    let p : ℝ := (1 + t) / 2
    let q : ℝ := (1 - t) / 2
    let detH : ℝ := p * q + t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2
    let h00 : ℝ := q + t * s ^ 2
    let h11 : ℝ := q + t * c ^ 2
    let h01 : ℝ := -t ^ 2 * c * s
    let x10 : ℝ := t * p * (c * h00 + s * h01) / detH
    let x13 : ℝ := t * p * (c * h01 + s * h11) / detH
    let x02 : ℝ := t * q * (h00 * s + h01 * c) / detH
    let x32 : ℝ := t * q * (h01 * s + h11 * c) / detH
    x02 * (t * q * s) + x10 * (t * p * c) + x13 * (t * p * s) + x32 * (t * q * c) = t ^ 2 := by
  dsimp only
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hdet_pos : 0 < (1 + t) / 2 * ((1 - t) / 2) + t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2 := by
    have : 0 ≤ t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2 := by positivity
    nlinarith
  have hne : (1 + t) / 2 * ((1 - t) / 2) + t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2 ≠ 0 :=
    ne_of_gt hdet_pos
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
  field_simp [hne]
  ring_nf
  rw [hs4, hs2]
  ring

theorem even_trace_gap_identity (t c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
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
    t ^ 2 - (y00 * c00 + y03 * c03 + y30 * c30 + y33 * c33) =
      t ^ 2 * (1 - t ^ 2) ^ 3 * (c ^ 2 - s ^ 2) ^ 2 / (16 * (1 + t ^ 2) * detE) := by
  dsimp only
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hdet_pos : 0 < (1 - t ^ 2) / 16 * (1 - t ^ 2 + 16 * t ^ 2 * c ^ 2 * s ^ 2) := by
    have : 0 ≤ 16 * t ^ 2 * c ^ 2 * s ^ 2 := by positivity
    positivity
  have hne1 : 1 + t ^ 2 ≠ 0 := by positivity
  have hne2 : (1 - t ^ 2) / 16 * (1 - t ^ 2 + 16 * t ^ 2 * c ^ 2 * s ^ 2) ≠ 0 := ne_of_gt hdet_pos
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
  have hs6 : s ^ 6 = (1 - c ^ 2) ^ 3 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs2]
  have hs8 : s ^ 8 = (1 - c ^ 2) ^ 4 := by rw [show s ^ 8 = (s ^ 2) ^ 4 by ring, hs2]
  field_simp [hne1, hne2]
  ring_nf
  rw [hs8, hs6, hs4, hs2]
  ring

theorem inv2_sym_mul1 (a b d det u v : ℝ) (hdet : a * b - d ^ 2 = det) (hne : det ≠ 0) :
    a * ((u * b + v * d) / det) + (-d) * ((u * d + v * a) / det) = u := by
  field_simp [hne]; rw [← hdet]; ring

theorem inv2_sym_mul2 (a b d det u v : ℝ) (hdet : a * b - d ^ 2 = det) (hne : det ≠ 0) :
    (-d) * ((u * b + v * d) / det) + b * ((u * d + v * a) / det) = v := by
  field_simp [hne]; rw [← hdet]; ring

theorem depol_two_use_canonical_apply (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    let 𝒯 := (depolChannel t ht0 ht1).tensorPow 2
    let u : Fin (2 ^ 2) → ℂ := ![(c : ℂ), 0, 0, (s : ℂ)]
    let e1 : Fin (2 ^ 2) → ℂ := ![(0 : ℂ), 1, 0, 0]
    let e2 : Fin (2 ^ 2) → ℂ := ![(0 : ℂ), 0, 1, 0]
    let e3 : Fin (2 ^ 2) → ℂ := ![(s : ℂ), 0, 0, -(c : ℂ)]
    let p : ℝ := (1 + t) / 2
    let q : ℝ := (1 - t) / 2
    let ρ_exp : Mat (2 ^ 2) :=
      ![![((p ^ 2 * c ^ 2 + q ^ 2 * s ^ 2 : ℝ) : ℂ), 0, 0, ((t ^ 2 * c * s : ℝ) : ℂ)],
        ![0, ((p * q : ℝ) : ℂ), 0, 0],
        ![0, 0, ((p * q : ℝ) : ℂ), 0],
        ![((t ^ 2 * c * s : ℝ) : ℂ), 0, 0, ((q ^ 2 * c ^ 2 + p ^ 2 * s ^ 2 : ℝ) : ℂ)]]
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
      ![![((t * c * s : ℝ) : ℂ), 0, 0, ((t ^ 2 * s ^ 2 : ℝ) : ℂ)],
        ![0, 0, 0, 0],
        ![0, 0, 0, 0],
        ![(-(t ^ 2 * c ^ 2) : ℝ), 0, 0, (-(t * c * s) : ℝ)]]
    𝒯.apply (ketBra u u) = ρ_exp ∧
    𝒯.apply (ketBra e1 u) = C1_exp ∧
    𝒯.apply (ketBra e2 u) = C2_exp ∧
    𝒯.apply (ketBra e3 u) = C3_exp := by
  intro 𝒯 u e1 e2 e3 p q ρ_exp C1_exp C2_exp C3_exp
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hsingle2 : ∀ (a b : Fin 2) (x : Fin 2) (y : Fin 2),
      depolApply t (Matrix.single a b (1 : ℂ)) x y =
        if a = b then
          if x = y then (if x = a then (p : ℂ) else (q : ℂ)) else 0
        else
          if x = a ∧ y = b then (t : ℂ) else 0 := by
    intro a b x y
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
      simp [depolApply, Matrix.trace, p, q] <;>
      ring
  have hkron_apply : ∀ (A B : Mat 2) (r col : Fin (2 * 2)),
      𝒯.apply (kronMat A B) r col =
        depolApply t A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm col).1 *
        depolApply t B (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm col).2 := by
    intro A B r col
    rw [show 𝒯.apply (kronMat A B) = kronMat (depolApply t A) (depolApply t B) from
      depol_two_use_apply_explicit t ht0 ht1 A B]
    rfl
  let E00 : Mat 2 := Matrix.single 0 0 1
  let E01 : Mat 2 := Matrix.single 0 1 1
  let E10 : Mat 2 := Matrix.single 1 0 1
  let E11 : Mat 2 := Matrix.single 1 1 1
  have hsym0 : (finProdFinEquiv (m := 2) (n := 2)).symm 0 = (0, 0) := by decide
  have hsym1 : (finProdFinEquiv (m := 2) (n := 2)).symm 1 = (0, 1) := by decide
  have hsym2 : (finProdFinEquiv (m := 2) (n := 2)).symm 2 = (1, 0) := by decide
  have hsym3 : (finProdFinEquiv (m := 2) (n := 2)).symm 3 = (1, 1) := by decide
  have hkb_u : ketBra u u = ((c * c : ℝ) : ℂ) • kronMat E00 E00 +
      ((c * s : ℝ) : ℂ) • kronMat E01 E01 + ((c * s : ℝ) : ℂ) • kronMat E10 E10 +
      ((s * s : ℝ) : ℂ) • kronMat E11 E11 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [ketBra, u, E00, E01, E10, E11, kronMat, kronRect, hsym0, hsym1, hsym2, hsym3]; try ring)
  have hkb_e1 : ketBra e1 u = (c : ℂ) • kronMat E00 E10 + (s : ℂ) • kronMat E01 E11 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ketBra, u, e1, E00, E01, E10, E11, kronMat, kronRect, hsym0, hsym1, hsym2, hsym3]
  have hkb_e2 : ketBra e2 u = (c : ℂ) • kronMat E10 E00 + (s : ℂ) • kronMat E11 E01 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ketBra, u, e2, E00, E01, E10, E11, kronMat, kronRect, hsym0, hsym1, hsym2, hsym3]
  have hkb_e3 : ketBra e3 u = ((c * s : ℝ) : ℂ) • kronMat E00 E00 +
      ((s * s : ℝ) : ℂ) • kronMat E01 E01 + ((-(c * c) : ℝ) : ℂ) • kronMat E10 E10 +
      ((-(c * s) : ℝ) : ℂ) • kronMat E11 E11 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [ketBra, u, e3, E00, E01, E10, E11, kronMat, kronRect, hsym0, hsym1, hsym2, hsym3]; try ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hkb_u, QuantumChannel.apply_add, QuantumChannel.apply_add, QuantumChannel.apply_add,
      QuantumChannel.apply_smul, QuantumChannel.apply_smul, QuantumChannel.apply_smul,
      QuantumChannel.apply_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hkron_apply, E00, E01, E10, E11,
      hsingle2]
    fin_cases i <;> fin_cases j <;>
      simp [ρ_exp, hsym0, hsym1, hsym2, hsym3]
    all_goals
      (have hc2 : (c : ℂ) ^ 2 = 1 - (s : ℂ) ^ 2 := by linear_combination hcsC
       ring_nf; try rw [hc2]; ring)
  · rw [hkb_e1, QuantumChannel.apply_add, QuantumChannel.apply_smul, QuantumChannel.apply_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hkron_apply, E00, E01, E10, E11,
      hsingle2]
    fin_cases i <;> fin_cases j <;>
      simp [C1_exp, hsym0, hsym1, hsym2, hsym3] <;>
      ring
  · rw [hkb_e2, QuantumChannel.apply_add, QuantumChannel.apply_smul, QuantumChannel.apply_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hkron_apply, E00, E01, E10, E11,
      hsingle2]
    fin_cases i <;> fin_cases j <;>
      simp [C2_exp, hsym0, hsym1, hsym2, hsym3] <;>
      ring
  · rw [hkb_e3, QuantumChannel.apply_add, QuantumChannel.apply_add, QuantumChannel.apply_add,
      QuantumChannel.apply_smul, QuantumChannel.apply_smul, QuantumChannel.apply_smul,
      QuantumChannel.apply_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hkron_apply, E00, E01, E10, E11,
      hsingle2]
    fin_cases i <;> fin_cases j <;>
      simp [C3_exp, hsym0, hsym1, hsym2, hsym3, p, q] <;>
      ring

theorem depol_two_use_sldRatio_canonical (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (v : Fin (2 ^ 2) → ℂ)
    (hv : IsOrthonormalPair ![(c : ℂ), 0, 0, (s : ℂ)] v) :
    sldRatio ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow 2)
      ![(c : ℂ), 0, 0, (s : ℂ)] v ≤ t ^ 2 := by
  set 𝒯 := (depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow 2
  set u : Fin (2 ^ 2) → ℂ := ![(c : ℂ), 0, 0, (s : ℂ)]
  set e1 : Fin (2 ^ 2) → ℂ := ![(0 : ℂ), 1, 0, 0]
  set e2 : Fin (2 ^ 2) → ℂ := ![(0 : ℂ), 0, 1, 0]
  set e3 : Fin (2 ^ 2) → ℂ := ![(s : ℂ), 0, 0, -(c : ℂ)]
  set α1 : ℂ := v 1
  set α2 : ℂ := v 2
  set α3 : ℂ := (s : ℂ) * v 0 - (c : ℂ) * v 3
  have horth : (c : ℂ) * v 0 + (s : ℂ) * v 3 = 0 := by
    have := hv.2.2
    unfold innerC at this
    simpa [u, Fin.sum_univ_four] using this
  have hv_decomp : v = α1 • e1 + α2 • e2 + α3 • e3 := by
    ext i
    have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    fin_cases i <;> simp [α1, α2, α3, e1, e2, e3]
    · linear_combination (c : ℂ) * horth - v 0 * hcsC
    · linear_combination (s : ℂ) * horth - v 3 * hcsC
  have hα_norm : Complex.normSq α1 + Complex.normSq α2 + Complex.normSq α3 = 1 := by
    have hv1 : Complex.normSq (v 0) + Complex.normSq (v 1) +
        Complex.normSq (v 2) + Complex.normSq (v 3) = 1 := by
      simpa [IsUnitVec, normSq, Fin.sum_univ_four] using hv.2.1
    have h3 : Complex.normSq α3 = Complex.normSq (v 0) + Complex.normSq (v 3) := by
      have h0 : Complex.normSq ((c : ℂ) * v 0 + (s : ℂ) * v 3) = 0 := by rw [horth]; simp
      have h1 : Complex.normSq ((c : ℂ) * v 0 + (s : ℂ) * v 3) +
          Complex.normSq ((s : ℂ) * v 0 - (c : ℂ) * v 3) =
          (c ^ 2 + s ^ 2) * (Complex.normSq (v 0) + Complex.normSq (v 3)) := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.mul_re,
          Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h0, zero_add, hcs, one_mul] at h1
      exact h1
    linarith
  set p : ℝ := (1 + t) / 2
  set q : ℝ := (1 - t) / 2
  let ρ_exp : Mat (2 ^ 2) :=
    ![![((p ^ 2 * c ^ 2 + q ^ 2 * s ^ 2 : ℝ) : ℂ), 0, 0, ((t ^ 2 * c * s : ℝ) : ℂ)],
      ![0, ((p * q : ℝ) : ℂ), 0, 0],
      ![0, 0, ((p * q : ℝ) : ℂ), 0],
      ![((t ^ 2 * c * s : ℝ) : ℂ), 0, 0, ((q ^ 2 * c ^ 2 + p ^ 2 * s ^ 2 : ℝ) : ℂ)]]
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
    ![![((t * c * s : ℝ) : ℂ), 0, 0, ((t ^ 2 * s ^ 2 : ℝ) : ℂ)],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![(-(t ^ 2 * c ^ 2) : ℝ), 0, 0, (-(t * c * s) : ℝ)]]
  obtain ⟨hρ_eq, hC1_eq, hC2_eq, hC3_eq⟩ :=
    depol_two_use_canonical_apply t (le_of_lt ht0) (le_of_lt ht1) c s hcs
  set detH : ℝ := p * q + t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2
  have hdetH_pos : 0 < detH := by
    have hp_pos : 0 < p := by simp only [p]; linarith
    have hq_pos : 0 < q := by simp only [q]; linarith
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have : 0 ≤ t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2 := by positivity
    linarith [mul_pos hp_pos hq_pos]
  have hdetH_ne : (detH : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdetH_pos)
  set h00 : ℝ := q + t * s ^ 2
  set h11 : ℝ := q + t * c ^ 2
  set h01 : ℝ := -t ^ 2 * c * s
  let x10 : ℝ := t * p * (c * h00 + s * h01) / detH
  let x13 : ℝ := t * p * (c * h01 + s * h11) / detH
  let x02 : ℝ := t * q * (h00 * s + h01 * c) / detH
  let x32 : ℝ := t * q * (h01 * s + h11 * c) / detH
  let X1 : Mat (2 ^ 2) :=
    ![![0, 0, (x02 : ℂ), 0],
      ![(x10 : ℂ), 0, 0, (x13 : ℂ)],
      ![0, 0, 0, 0],
      ![0, 0, (x32 : ℂ), 0]]
  let X2 : Mat (2 ^ 2) :=
    ![![0, (x02 : ℂ), 0, 0],
      ![0, 0, 0, 0],
      ![(x10 : ℂ), 0, 0, (x13 : ℂ)],
      ![0, (x32 : ℂ), 0, 0]]
  set wE : ℝ := (1 + t ^ 2) / 2
  set detE : ℝ := (1 - t ^ 2) / 16 * (1 - t ^ 2 + 16 * t ^ 2 * c ^ 2 * s ^ 2)
  have hwE_pos : 0 < wE := by positivity
  have hdetE_pos : 0 < detE := by
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have : 0 ≤ 16 * t ^ 2 * c ^ 2 * s ^ 2 := by positivity
    positivity
  set denomE : ℝ := 2 * wE * detE
  have hdenomE_pos : 0 < denomE := by positivity
  set e00 : ℝ := p ^ 2 * c ^ 2 + q ^ 2 * s ^ 2
  set e33 : ℝ := q ^ 2 * c ^ 2 + p ^ 2 * s ^ 2
  set e03 : ℝ := t ^ 2 * c * s
  let c00 : ℝ := t * c * s
  let c03 : ℝ := t ^ 2 * s ^ 2
  let c30 : ℝ := -(t ^ 2 * c ^ 2)
  let c33 : ℝ := -(t * c * s)
  let y00 : ℝ := (detE * c00 + (e33 * c00 - e03 * c30) * e33 + (e33 * c03 - e03 * c33) * (-e03)) / denomE
  let y03 : ℝ := (detE * c03 + (e33 * c00 - e03 * c30) * (-e03) + (e33 * c03 - e03 * c33) * e00) / denomE
  let y30 : ℝ := (detE * c30 + (-e03 * c00 + e00 * c30) * e33 + (-e03 * c03 + e00 * c33) * (-e03)) / denomE
  let y33 : ℝ := (detE * c33 + (-e03 * c00 + e00 * c30) * (-e03) + (-e03 * c03 + e00 * c33) * e00) / denomE
  let X3 : Mat (2 ^ 2) :=
    ![![(y00 : ℂ), 0, 0, (y03 : ℂ)],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![(y30 : ℂ), 0, 0, (y33 : ℂ)]]
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hdetE_eq : e00 * e33 - e03 ^ 2 = detE := by
    have hcs2 : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hcs]; ring
    simp only [e00, e33, e03, detE, p, q]
    linear_combination ((1 - t ^ 2) ^ 2 / 16) * hcs2
  have he00_pq : e00 + p * q = h11 := by
    simp only [e00, h11, p, q]
    linear_combination ((1 - t) ^ 2 / 4) * hcs
  have he33_pq : e33 + p * q = h00 := by
    simp only [e33, h00, p, q]
    linear_combination ((1 - t) ^ 2 / 4) * hcs
  have hdetH_eq : h11 * h00 - h01 ^ 2 = detH := by
    simp only [h11, h00, h01, detH, p, q]
    linear_combination (t * (1 - t) / 2) * hcs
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
      simp only [e00, e33, wE, p, q]
      linear_combination ((1 + t ^ 2) / 2) * hcs
    have hne : 2 * wE * detE ≠ 0 := ne_of_gt hdenomE_pos
    obtain ⟨hs3_00, hs3_03, hs3_30, hs3_33⟩ :=
      sylv2_alg e00 e33 e03 wE detE c00 c03 c30 c33 hdetE_eq he_tr hne
    exact sylv4_even e00 e33 e03 (p * q) y00 y03 y30 y33 c00 c03 c30 c33
      hs3_00 hs3_03 hs3_30 hs3_33
  have hC_decomp : 𝒯.apply (ketBra v u) = α1 • C1_exp + α2 • C2_exp + α3 • C3_exp := by
    have hkb : ketBra v u = α1 • ketBra e1 u + α2 • ketBra e2 u + α3 • ketBra e3 u := by
      rw [hv_decomp]
      ext i j; simp [ketBra]; ring
    rw [hkb, QuantumChannel.apply_add, QuantumChannel.apply_add, QuantumChannel.apply_smul,
      QuantumChannel.apply_smul, QuantumChannel.apply_smul, hC1_eq, hC2_eq, hC3_eq]
  let X : Mat (2 ^ 2) := α1 • X1 + α2 • X2 + α3 • X3
  have hsylvX : 𝒯.apply (ketBra u u) * X + X * 𝒯.apply (ketBra u u) = 𝒯.apply (ketBra v u) := by
    rw [hρ_eq, hC_decomp]
    change ρ_exp * X + X * ρ_exp = α1 • C1_exp + α2 • C2_exp + α3 • C3_exp
    simp only [X, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    calc
      α1 • (ρ_exp * X1) + α2 • (ρ_exp * X2) + α3 • (ρ_exp * X3) +
          (α1 • (X1 * ρ_exp) + α2 • (X2 * ρ_exp) + α3 • (X3 * ρ_exp))
        = α1 • (ρ_exp * X1 + X1 * ρ_exp) + α2 • (ρ_exp * X2 + X2 * ρ_exp) +
          α3 • (ρ_exp * X3 + X3 * ρ_exp) := by
          simp only [smul_add]; abel
      _ = α1 • C1_exp + α2 • C2_exp + α3 • C3_exp := by rw [hsylv1, hsylv2, hsylv3]
  have hpd := depolChannel_tensorPow_posDef 2 t (le_of_lt ht0) ht1 u hv.1
  rw [sldRatio_eq_trace_of_sylvester 𝒯 u v X hpd hsylvX, hC_decomp]
  have htr_diag :
      (Xᴴ * (α1 • C1_exp + α2 • C2_exp + α3 • C3_exp)).trace.re =
        Complex.normSq α1 * (X1ᴴ * C1_exp).trace.re +
        Complex.normSq α2 * (X2ᴴ * C2_exp).trace.re +
        Complex.normSq α3 * (X3ᴴ * C3_exp).trace.re := by
    have hX12 := trace_cross_zero_4 (x02 : ℂ) (x10 : ℂ) (x13 : ℂ) (x32 : ℂ)
      ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
      ((t * c * s : ℝ) : ℂ) ((t ^ 2 * s ^ 2 : ℝ) : ℂ) ((-(t ^ 2 * c ^ 2) : ℝ) : ℂ) ((-(t * c * s) : ℝ) : ℂ)
      ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
    have hX23 := trace_cross_zero_4 ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
      (x02 : ℂ) (x10 : ℂ) (x13 : ℂ) (x32 : ℂ)
      ((t * c * s : ℝ) : ℂ) ((t ^ 2 * s ^ 2 : ℝ) : ℂ) ((-(t ^ 2 * c ^ 2) : ℝ) : ℂ) ((-(t * c * s) : ℝ) : ℂ)
      ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
    have hX31 := trace_cross_zero_4 ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
      ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
      (y00 : ℂ) (y03 : ℂ) (y30 : ℂ) (y33 : ℂ)
      ((t * q * s : ℝ) : ℂ) ((t * p * c : ℝ) : ℂ) ((t * p * s : ℝ) : ℂ) ((t * q * c : ℝ) : ℂ)
    have hX1C2 : (X1ᴴ * C2_exp).trace = 0 := hX12.1
    have hX1C3 : (X1ᴴ * C3_exp).trace = 0 := hX12.2.1
    have hX2C1 : (X2ᴴ * C1_exp).trace = 0 := hX23.2.2.1
    have hX2C3 : (X2ᴴ * C3_exp).trace = 0 := hX23.2.2.2.1
    have hX3C1 : (X3ᴴ * C1_exp).trace = 0 := hX31.2.2.2.2.1
    have hX3C2 : (X3ᴴ * C2_exp).trace = 0 := hX31.2.2.2.2.2
    have hXh : Xᴴ = star α1 • X1ᴴ + star α2 • X2ᴴ + star α3 • X3ᴴ := by
      simp [X, Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
    have hre_mul : ∀ (z x : ℂ), (z * (star z * x)).re = Complex.normSq z * x.re := by
      intro z x
      rw [← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hXh]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, hX1C2, hX1C3, hX2C1, hX2C3, hX3C1, hX3C2,
      smul_eq_mul, mul_zero, add_zero, zero_add, Complex.add_re, hre_mul]
  rw [htr_diag]
  have h1_val : (X1ᴴ * C1_exp).trace.re = t ^ 2 := by
    rw [trace_odd1_real x02 x10 x13 x32 (t * q * s) (t * p * c) (t * p * s) (t * q * c)]
    exact odd_trace_val_identity t c s hcs ht0 ht1
  have h2_val : (X2ᴴ * C2_exp).trace.re = t ^ 2 := by
    rw [trace_odd2_real x02 x10 x13 x32 (t * q * s) (t * p * c) (t * p * s) (t * q * c)]
    exact odd_trace_val_identity t c s hcs ht0 ht1
  have h3_le : (X3ᴴ * C3_exp).trace.re ≤ t ^ 2 := by
    have hval : t ^ 2 - (X3ᴴ * C3_exp).trace.re =
        t ^ 2 * (1 - t ^ 2) ^ 3 * (c ^ 2 - s ^ 2) ^ 2 / (16 * (1 + t ^ 2) * detE) := by
      rw [trace_even_real y00 y03 y30 y33 c00 c03 c30 c33]
      exact even_trace_gap_identity t c s hcs ht0 ht1
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht0, ht1]
    have hnum : 0 ≤ t ^ 2 * (1 - t ^ 2) ^ 3 * (c ^ 2 - s ^ 2) ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg t) (pow_nonneg h1t 3)) (sq_nonneg _)
    have hden : 0 < 16 * (1 + t ^ 2) * detE :=
      mul_pos (mul_pos (by norm_num) (add_pos zero_lt_one (sq_pos_of_pos ht0))) hdetE_pos
    have hnn : 0 ≤ t ^ 2 * (1 - t ^ 2) ^ 3 * (c ^ 2 - s ^ 2) ^ 2 / (16 * (1 + t ^ 2) * detE) :=
      div_nonneg hnum (le_of_lt hden)
    linarith only [hval, hnn]
  rw [h1_val, h2_val]
  nlinarith only [hα_norm, h3_le, Complex.normSq_nonneg α3]

theorem depol_two_use_sldRatio_le (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (u v : Fin (2 ^ 2) → ℂ) (huv : IsOrthonormalPair u v) :
    sldRatio ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow 2) u v ≤ t ^ 2 := by
  obtain ⟨U₁, U₂, c, s, hU₁, hU₂, _, _, hcs, hu_eq⟩ := schmidt_two_qubit u huv.1
  set U : Mat (2 ^ 2) := kronMat U₁ U₂
  have hU : Uᴴ * U = 1 := by
    unfold U kronMat
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul, hU₁, hU₂,
      QuantumChannel.kronRect_one]
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  set u0 : Fin (2 ^ 2) → ℂ := ![(c : ℂ), 0, 0, (s : ℂ)]
  set v0 : Fin (2 ^ 2) → ℂ := Uᴴ *ᵥ v
  have hv_eq : v = U *ᵥ v0 := by
    simp only [v0, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
  have huv0 : IsOrthonormalPair u0 v0 := by
    have hinner : ∀ x y : Fin (2 ^ 2) → ℂ, innerC (U *ᵥ x) (U *ᵥ y) = innerC x y := by
      intro x y
      have h1 : innerC (U *ᵥ x) (U *ᵥ y) = star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) := rfl
      rw [h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
        Matrix.vecMul_one]
      rfl
    have hnorm : ∀ x : Fin (2 ^ 2) → ℂ, normSq (U *ᵥ x) = normSq x := by
      intro x
      have h1 := hinner x x
      have h2 : ∀ z : Fin (2 ^ 2) → ℂ, innerC z z = (normSq z : ℂ) := by
        intro z; simp only [innerC, normSq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [h2, h2] at h1
      exact Complex.ofReal_injective h1
    refine ⟨?_, ?_, ?_⟩
    · unfold IsUnitVec; rw [← hnorm u0, ← hu_eq]; exact huv.1
    · unfold IsUnitVec; rw [← hnorm v0, ← hv_eq]; exact huv.2.1
    · rw [← hinner u0 v0, ← hu_eq, ← hv_eq]; exact huv.2.2
  rw [hu_eq, hv_eq,
    sldRatio_unitary_conj _ U U hU (depol_two_use_unitary_cov t (le_of_lt ht0) (le_of_lt ht1) U₁ U₂ hU₁ hU₂)]
  exact depol_two_use_sldRatio_canonical t ht0 ht1 c s hcs v0 huv0

/-! ### Antidegradability of `D_t` for `0 ≤ t ≤ 2/3` (Bužek–Hillery universal cloner) -/

private noncomputable def clonerKraus : Fin 2 → Matrix (Fin (2 * 2)) (Fin 2) ℂ
  | ⟨0, _⟩ =>
      Matrix.of fun r c =>
        match r.val, c.val with
        | 0, 0 => ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ)
        | 1, 1 => ((Real.sqrt (1 / 6 : ℝ) : ℝ) : ℂ)
        | 2, 1 => ((Real.sqrt (1 / 6 : ℝ) : ℝ) : ℂ)
        | _, _ => 0
  | ⟨1, _⟩ =>
      Matrix.of fun r c =>
        match r.val, c.val with
        | 1, 0 => ((Real.sqrt (1 / 6 : ℝ) : ℝ) : ℂ)
        | 2, 0 => ((Real.sqrt (1 / 6 : ℝ) : ℝ) : ℂ)
        | 3, 1 => ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ)
        | _, _ => 0

private theorem sum_fin_two_mul_two {α : Type*} [AddCommMonoid α] (f : Fin (2 * 2) → α) :
    ∑ x : Fin (2 * 2), f x = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ :=
  Fin.sum_univ_four f

private noncomputable def clonerChannel : QuantumChannel 2 (2 * 2) where
  numKraus := 2
  kraus := clonerKraus
  trace_preserving := by
    have h1 : ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ) = (2 / 3 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h2 : ((Real.sqrt (1 / 6 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (1 / 6 : ℝ) : ℝ) : ℂ) = (1 / 6 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    ext i j
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [clonerKraus, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply, sum_fin_two_mul_two, Complex.star_def, map_zero,
        Complex.conj_ofReal, zero_mul, mul_zero, add_zero, zero_add, ↓reduceIte, Fin.mk.injEq,
        Nat.zero_ne_one, Nat.one_ne_zero]
    · linear_combination h1 + 2 * h2
    · linear_combination h1 + 2 * h2

private theorem clonerChannel_marginal_left (X : Mat 2) :
    clonerChannel.adjoint (kronMat X 1) = depolApply (2 / 3) X := by
  have h1 : ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ) = (2 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2 : ((Real.sqrt (1 / 6 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (1 / 6 : ℝ) : ℝ) : ℂ) = (1 / 6 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h12 : ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (1 / 6 : ℝ) : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]
    have : (2 / 3 : ℝ) * (1 / 6 : ℝ) = (1 / 3 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]; norm_num
  have hkr : ∀ (a b : Fin (2 * 2)), kronMat X (1 : Mat 2) a b =
      if a.val % 2 = b.val % 2 then
        X ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨b.val / 2, Nat.div_lt_of_lt_mul b.isLt⟩
      else 0 := by
    intro a b
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> simp
  ext i j
  unfold QuantumChannel.adjoint clonerChannel
  dsimp only
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [clonerKraus, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, depolApply,
      Matrix.trace, Matrix.diag, sum_fin_two_mul_two, Fin.sum_univ_two, hkr, Complex.star_def,
      map_zero, Complex.conj_ofReal, zero_mul, mul_zero, add_zero, zero_add, ↓reduceIte,
      Fin.mk.injEq, Nat.reduceMod, Nat.reduceDiv, Nat.zero_ne_one, Nat.one_ne_zero]
  · push_cast; linear_combination X 0 0 * h1 + (X 0 0 + X 1 1) * h2
  · push_cast; linear_combination 2 * X 0 1 * h12
  · push_cast; linear_combination 2 * X 1 0 * h12
  · push_cast; linear_combination X 1 1 * h1 + (X 0 0 + X 1 1) * h2

private theorem clonerChannel_marginal_right (Y : Mat 2) :
    clonerChannel.adjoint (kronMat 1 Y) = depolApply (2 / 3) Y := by
  have h1 : ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ) = (2 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2 : ((Real.sqrt (1 / 6 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (1 / 6 : ℝ) : ℝ) : ℂ) = (1 / 6 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h12 : ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (1 / 6 : ℝ) : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]
    have : (2 / 3 : ℝ) * (1 / 6 : ℝ) = (1 / 3 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]; norm_num
  have hkr : ∀ (a b : Fin (2 * 2)), kronMat (1 : Mat 2) Y a b =
      if a.val / 2 = b.val / 2 then
        Y ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩
      else 0 := by
    intro a b
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> simp
  ext i j
  unfold QuantumChannel.adjoint clonerChannel
  dsimp only
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [clonerKraus, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, depolApply,
      Matrix.trace, Matrix.diag, sum_fin_two_mul_two, Fin.sum_univ_two, hkr, Complex.star_def,
      map_zero, Complex.conj_ofReal, zero_mul, mul_zero, add_zero, zero_add, ↓reduceIte,
      Fin.mk.injEq, Nat.reduceMod, Nat.reduceDiv, Nat.zero_ne_one, Nat.one_ne_zero]
  · push_cast; linear_combination Y 0 0 * h1 + (Y 0 0 + Y 1 1) * h2
  · push_cast; linear_combination 2 * Y 0 1 * h12
  · push_cast; linear_combination 2 * Y 1 0 * h12
  · push_cast; linear_combination Y 1 1 * h1 + (Y 0 0 + Y 1 1) * h2

theorem depol_antidegradable (t : ℝ) (ht0 : 0 ≤ t) (ht23 : t ≤ 2 / 3) :
    (depolChannel t ht0 (le_one_of_le_two_thirds ht23)).IsAntidegradable := by
  have hs0 : 0 ≤ 3 * t / 2 := by linarith
  have hs1 : 3 * t / 2 ≤ 1 := by linarith
  have hadj_comp : ∀ {d1 d2 d3 : ℕ} (𝒯₂ : QuantumChannel d2 d3) (𝒯₁ : QuantumChannel d1 d2) (Z : Mat d3),
      (𝒯₂.comp 𝒯₁).adjoint Z = 𝒯₁.adjoint (𝒯₂.adjoint Z) := by
    intro d1 d2 d3 𝒯₂ 𝒯₁ Z
    unfold QuantumChannel.adjoint QuantumChannel.comp
    dsimp only
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_assoc]
  refine ⟨clonerChannel.comp (depolChannel (3 * t / 2) hs0 hs1), ?_, ?_⟩
  · intro X
    rw [hadj_comp, clonerChannel_marginal_left, depolChannel_adjoint, depolChannel_adjoint]
    have heq : 3 * t / 2 = t / (2 / 3 : ℝ) := by ring
    rw [heq, ← depolApply_comp t (2 / 3) (by norm_num)]
  · intro Y
    rw [hadj_comp, clonerChannel_marginal_right, depolChannel_adjoint, depolChannel_adjoint]
    have heq : 3 * t / 2 = t / (2 / 3 : ℝ) := by ring
    rw [heq, ← depolApply_comp t (2 / 3) (by norm_num)]

/-! ### Main `c07` theorem -/

theorem c07_depolarizing_one_two_use_obstruction_and_antideg :
    (∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (A : Mat 2),
      (depolChannel t ht0 ht1).apply A = depolApply t A) ∧
    (∀ (t₁ t₂ : ℝ), 0 ≤ t₁ → t₁ ≤ t₂ → 0 < t₂ → t₂ ≤ 1 → ∀ A : Mat 2,
      depolApply t₁ A = depolApply (t₁ / t₂) (depolApply t₂ A)) ∧
    (∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (u v : Fin 2 → ℂ),
      IsOrthonormalPair u v →
      sldRatio (depolChannel t (le_of_lt ht0) (le_of_lt ht1)) u v = t ^ 2) ∧
    (∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (u v : Fin (2 ^ 2) → ℂ),
      IsOrthonormalPair u v →
      sldRatio ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow 2) u v ≤ t ^ 2) ∧
    (∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2),
      SatisfiesQuadCriterion (depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)) ∧
      SatisfiesQuadCriterion ((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow 2)) ∧
    (∀ (t : ℝ) (ht0 : 0 ≤ t) (ht23 : t ≤ 2 / 3),
      (depolChannel t ht0 (le_one_of_le_two_thirds ht23)).IsAntidegradable) := by
  refine ⟨depolChannel_apply,
    fun t₁ t₂ _ _ ht₂ _ A => depolApply_comp t₁ t₂ (ne_of_gt ht₂) A,
    depol_one_use_sldRatio,
    depol_two_use_sldRatio_le,
    ?_,
    depol_antidegradable⟩
  intro t ht0 ht1
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h1_lt : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhalf_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have h1 : SatisfiesQuadCriterion (depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)) := by
    rw [SatisfiesQuadCriterion, c01_quadratic_criterion_equivalence.2.2.2.1 _ (1 / 2) le_rfl]
    intro u v huv
    rw [← sldRatio_eq_of_apply_eq (depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).apply_tensorPow_one_qubit]
    calc
      sldRatio ((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow 1) u v
        ≤ sldRatio ((depolChannel (1 / Real.sqrt 2) inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow 1) u v :=
          sldRatio_depol_tensorPow_mono 1 t (1 / Real.sqrt 2) ht0 ht1 inv_sqrt_two_le_one u v
      _ = sldRatio (depolChannel (1 / Real.sqrt 2) inv_sqrt_two_nonneg inv_sqrt_two_le_one) u v :=
          sldRatio_eq_of_apply_eq (depolChannel _ _ _).apply_tensorPow_one_qubit u v
      _ = (1 / Real.sqrt 2) ^ 2 := depol_one_use_sldRatio (1 / Real.sqrt 2) hhalf_pos h1_lt u v huv
      _ = 1 / 2 := hsq
  have h2 : SatisfiesQuadCriterion ((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow 2) := by
    rw [SatisfiesQuadCriterion, c01_quadratic_criterion_equivalence.2.2.2.1 _ (1 / 2) le_rfl]
    intro u v huv
    calc
      sldRatio ((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow 2) u v
        ≤ sldRatio ((depolChannel (1 / Real.sqrt 2) inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow 2) u v :=
          sldRatio_depol_tensorPow_mono 2 t (1 / Real.sqrt 2) ht0 ht1 inv_sqrt_two_le_one u v
      _ ≤ (1 / Real.sqrt 2) ^ 2 :=
          depol_two_use_sldRatio_le (1 / Real.sqrt 2) hhalf_pos h1_lt u v huv
      _ = 1 / 2 := hsq
  exact ⟨h1, h2⟩

end DepolarizingCriterion
