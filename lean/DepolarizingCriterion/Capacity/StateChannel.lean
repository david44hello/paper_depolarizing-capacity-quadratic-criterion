-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Paper.Definitions
public import DepolarizingCriterion.Capacity.CoherentInformation
public import DepolarizingCriterion.Capacity.QubitReduction
public import DepolarizingCriterion.Capacity.ReferenceBlocks

/-!
# Every state of two parties comes from a channel (Section 4.2)

Alice restricts to the support of her marginal. There the state is the output of a channel to Bob whose
input is one half of a pure state with full Schmidt rank.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace DepolarizingCriterion

/-- **Every state has such a channel.** The input dimension is the rank of Alice's marginal. -/
theorem exists_isChannelOf {a b : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω) :
    ∃ (r : ℕ) (𝒯 : QuantumChannel r b) (ψ : Fin (a * r) → ℂ), 0 < r ∧ IsChannelOf ω 𝒯 ψ := by
  classical
  obtain ⟨B, hB⟩ := exists_eq_conjTranspose_mul_self hω.1
  -- the vectors of a decomposition of `ω`, as one matrix
  let Z : Matrix (Fin a) (Fin (a * b) × Fin b) ℂ :=
    Matrix.of fun α s => star (B s.1 (finProdFinEquiv (α, s.2)))
  have hωZ : ∀ α β x y, ω (finProdFinEquiv (α, x)) (finProdFinEquiv (β, y)) =
      ∑ k, Z α (k, x) * star (Z β (k, y)) := by
    intro α β x y
    rw [hB, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Z, Matrix.of_apply, star_star]
  -- Alice's marginal
  set M : Mat a := Z * Zᴴ with hM
  have hMpos : M.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Z
  have hMtrace : M.trace = 1 := by
    rw [← hω.2, Matrix.trace, Matrix.trace, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Matrix.diag_apply, hM, Matrix.mul_apply, Matrix.conjTranspose_apply, hωZ]
    rw [Fintype.sum_prod_type_right]
  -- the support
  set U : Mat a := (hMpos.1.eigenvectorUnitary : Mat a) with hU
  have hUU : Uᴴ * U = 1 := eigenvectorUnitary_unitary hMpos.1
  let l : Fin a → ℝ := hMpos.1.eigenvalues
  have hl : ∀ j, 0 ≤ l j := hMpos.eigenvalues_nonneg
  let J := { j : Fin a // 0 < l j }
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let S : Matrix (Fin a) (Fin (Fintype.card J)) ℂ := Matrix.of fun α i => U α (e i).1
  let root : Fin (Fintype.card J) → ℂ := fun i => ((Real.sqrt (l (e i).1) : ℝ) : ℂ)
  have hroot : ∀ i, root i ≠ 0 := fun i => by
    simp only [root]
    exact_mod_cast (Real.sqrt_pos.mpr (e i).2).ne'
  have hrootstar : ∀ i, star (root i) = root i := fun i => Complex.conj_ofReal _
  have hSS : Sᴴ * S = 1 := by
    ext i j
    have h := congrFun (congrFun hUU (e i).1) (e j).1
    rw [Matrix.mul_apply] at h ⊢
    simp only [Matrix.conjTranspose_apply, S, Matrix.of_apply] at h ⊢
    rw [h, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.val_injective.eq_iff, e.injective.eq_iff]
  have hMS : M = S * Matrix.diagonal (fun i => root i * root i) * Sᴴ := by
    ext α β
    have hsum : M α β = ∑ j, U α j * (l j : ℂ) * star (U β j) := by
      conv_lhs => rw [eq_conj_diagonal_eigenvalues hMpos.1]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have hrest : ∑ j : { j : Fin a // ¬ 0 < l j }, U α j * (l j : ℂ) * star (U β j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [show l j = 0 from le_antisymm (not_lt.mp j.2) (hl j), Complex.ofReal_zero, mul_zero, zero_mul]
    rw [hsum, ← Fintype.sum_subtype_add_sum_subtype (fun j => 0 < l j), hrest, add_zero, Matrix.mul_apply,
      ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp only [S, root, Matrix.of_apply]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hl _)]
  let C : Matrix (Fin a) (Fin (Fintype.card J)) ℂ := S * Matrix.diagonal root
  let N : Matrix (Fin (Fintype.card J)) (Fin a) ℂ := Matrix.diagonal (fun i => (root i)⁻¹) * Sᴴ
  have hNC : N * C = 1 := by
    calc N * C = Matrix.diagonal (fun i => (root i)⁻¹) * (Sᴴ * S) * Matrix.diagonal root := by
          simp only [N, C, Matrix.mul_assoc]
      _ = 1 := by
          rw [hSS, Matrix.mul_one, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          exact congrArg Matrix.diagonal (funext fun i => inv_mul_cancel₀ (hroot i))
  have hCN : C * N = S * Sᴴ := by
    calc C * N = S * (Matrix.diagonal root * Matrix.diagonal (fun i => (root i)⁻¹)) * Sᴴ := by
          simp only [N, C, Matrix.mul_assoc]
      _ = S * Sᴴ := by
          rw [Matrix.diagonal_mul_diagonal, show (fun i => root i * (root i)⁻¹) = fun _ => (1 : ℂ) from
            funext fun i => mul_inv_cancel₀ (hroot i), Matrix.diagonal_one, Matrix.mul_one]
  have hCC : C * Cᴴ = M := by
    rw [hMS]
    simp only [C, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
    calc _ = S * (Matrix.diagonal root * Matrix.diagonal (star root)) * Sᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3
          funext i
          rw [Pi.star_apply, hrootstar]
  have hNMN : N * M * Nᴴ = 1 := by
    rw [← hCC]
    calc N * (C * Cᴴ) * Nᴴ = N * C * (N * C)ᴴ := by
          rw [Matrix.conjTranspose_mul N C]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hNC, Matrix.conjTranspose_one, Matrix.mul_one]
  -- the decomposition lies in the support
  have hproj : C * N * Z = Z := by
    have hzero : (Z - C * N * Z) * (Z - C * N * Z)ᴴ = 0 := by
      have hleft : (Z - C * N * Z) * Zᴴ = 0 := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, ← hM, hCN]
        conv_lhs => rw [hMS]
        rw [sub_eq_zero]
        calc S * Matrix.diagonal (fun i => root i * root i) * Sᴴ =
              S * (Sᴴ * S) * Matrix.diagonal (fun i => root i * root i) * Sᴴ := by rw [hSS, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [Matrix.conjTranspose_sub, Matrix.mul_sub, hleft, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
        hleft, Matrix.zero_mul, sub_zero]
    exact (sub_eq_zero.mp (Matrix.self_mul_conjTranspose_eq_zero.mp hzero)).symm
  -- the channel
  let E : Fin (a * b) → Matrix (Fin b) (Fin (Fintype.card J)) ℂ := fun k =>
    Matrix.of fun x i => (N * Z) i (k, x)
  have hE : ∑ k, (E k)ᴴ * E k = 1 := by
    have hNZ : N * Z * (N * Z)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, ← hNMN, hM]
      simp only [Matrix.mul_assoc]
    ext i j
    have h := congrFun (congrFun hNZ j) i
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply (M := (E _)ᴴ), Matrix.conjTranspose_apply, E, Matrix.of_apply] at h ⊢
    rw [show (1 : Mat (Fintype.card J)) i j = (1 : Mat (Fintype.card J)) j i by
      simp only [Matrix.one_apply, eq_comm], ← h]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => mul_comm _ _
  let 𝒯 : QuantumChannel (Fintype.card J) b := ⟨a * b, E, hE⟩
  let ψ : Fin (a * Fintype.card J) → ℂ := fun p => C (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have hψC : coefficientMatrix ψ = C := by
    ext α i
    simp only [coefficientMatrix, ψ, Matrix.of_apply, Equiv.symm_apply_apply]
  have hunit : IsUnitVec ψ := by
    have h : ((normSq ψ : ℝ) : ℂ) = 1 := by
      rw [← hMtrace, ← hCC, ← innerC_self_eq_normSq]
      unfold innerC
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Matrix.trace]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ψ, Equiv.symm_apply_apply, Matrix.conjTranspose_apply]
      exact mul_comm _ _
    exact_mod_cast h
  have hpart : ∀ k α x, (E k *ᵥ labelPart ψ α) x = Z α (k, x) := by
    intro k α x
    have h := congrFun (congrFun hproj α) (k, x)
    rw [Matrix.mul_assoc, Matrix.mul_apply] at h
    rw [← h]
    simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, labelPart, ψ, Equiv.symm_apply_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨Fintype.card J, 𝒯, ψ, ?_, hunit, ⟨N, by rw [hψC, hNC]⟩, ?_⟩
  · refine Nat.pos_of_ne_zero fun hzero => ?_
    have hempty : IsEmpty (Fin (a * Fintype.card J)) := by
      rw [hzero, Nat.mul_zero]
      infer_instance
    have h : normSq ψ = 1 := hunit
    unfold normSq at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact zero_ne_one h
  · ext p q
    obtain ⟨⟨α, x⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨β, y⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [referenceOutput_apply, hωZ]
    unfold QuantumChannel.apply
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_ketBra_mul_conjTranspose]
    change _ = (E k *ᵥ labelPart ψ α) x * star ((E k *ᵥ labelPart ψ β) y)
    rw [hpart, hpart]

end DepolarizingCriterion
