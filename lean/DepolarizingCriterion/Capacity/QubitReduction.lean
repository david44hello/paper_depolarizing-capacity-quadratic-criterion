-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.CodingStep
public import DepolarizingCriterion.Capacity.Distillation
public import DepolarizingCriterion.Foundations.ChshViolation

/-!
# From a CHSH violation to a channel with a qubit input (Section 4)

Let `R₀`, `R₁` be reflections of Alice. In an eigenbasis of the unitary matrix `R₀ R₁` the CHSH expression
is `R₀` times a matrix that is block diagonal over this basis. So Alice can measure in this basis and tell
Bob the result. With the centered and normalized reflection `S` the input `x₀ + x₁ S` before her
measurement gives a channel from a qubit to Bob's system and the result.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace DepolarizingCriterion

/-- The block diagonal matrix with the blocks `Z i`. -/
def blockFst {a b : ℕ} (Z : Fin a → Mat b) : Mat (a * b) :=
  Matrix.of fun p q => if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1 then
    Z (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 else 0

/-- The matrix that remains after a measurement of the first system in the standard basis. -/
def pinchFst {a b : ℕ} (M : Mat (a * b)) : Mat (a * b) :=
  Matrix.of fun p q => if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1 then M p q else 0

/-- The operator `Wᴴ (x₀ + x₁ S)`: Alice applies `x₀ + x₁ S` and then goes to the basis of the columns of
`W`. -/
noncomputable def rowOp {a : ℕ} (W S : Mat a) (x : Fin 2 → ℂ) : Mat a :=
  Wᴴ * (x 0 • (1 : Mat a) + x 1 • S)

theorem conjTranspose_mul_eq_one_comm {d : ℕ} {W : Mat d} (hW : Wᴴ * W = 1) : W * Wᴴ = 1 :=
  mul_eq_one_comm.mp hW

/-- For a square matrix `V` some number `u` of absolute value one makes `V + u` invertible. -/
theorem exists_unit_det_add_ne_zero {d : ℕ} (V : Mat d) :
    ∃ u : ℂ, u * star u = 1 ∧ (V + u • (1 : Mat d)).det ≠ 0 := by
  let f : ℕ → ℂ := fun n => ((n : ℂ) + Complex.I) / ((n : ℂ) - Complex.I)
  have hne : ∀ n : ℕ, (n : ℂ) - Complex.I ≠ 0 := by
    intro n h
    have := congrArg Complex.im h
    simp at this
  have hne' : ∀ n : ℕ, (n : ℂ) + Complex.I ≠ 0 := by
    intro n h
    have := congrArg Complex.im h
    simp at this
  have hinj : Function.Injective f := by
    intro m n h
    have h' : ((m : ℂ) + Complex.I) * ((n : ℂ) - Complex.I) =
        ((n : ℂ) + Complex.I) * ((m : ℂ) - Complex.I) := by
      simpa only [f, div_eq_div_iff (hne m) (hne n)] using h
    have h2 : (2 * Complex.I) * ((n : ℂ) - m) = 0 := by linear_combination h'
    have h3 : (n : ℂ) - m = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      · exact h
    exact_mod_cast (sub_eq_zero.mp h3).symm
  have hcharpoly : (-V).charpoly ≠ 0 := (Matrix.charpoly_monic (-V)).ne_zero
  have hfinite : {u : ℂ | (-V).charpoly.IsRoot u}.Finite := by
    refine (((-V).charpoly.roots.toFinset).finite_toSet).subset fun u hu => ?_
    simpa [Polynomial.mem_roots hcharpoly] using hu
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finite hfinite
  refine ⟨f n, ?_, fun hdet => hn ?_⟩
  · simp only [f, star_div₀, star_add, star_sub, Complex.star_def, Complex.conj_natCast, Complex.conj_I]
    have h₁ := hne n
    have h₂ : (n : ℂ) - -Complex.I ≠ 0 := by simpa using hne' n
    field_simp
    ring
  · change (-V).charpoly.eval (f n) = 0
    rw [Matrix.eval_charpoly, ← hdet]
    congr 1
    rw [Matrix.scalar_apply, sub_neg_eq_add, add_comm, Matrix.smul_one_eq_diagonal]

/-- A unitary matrix has an orthonormal basis of eigenvectors. -/
theorem exists_diagonalization_of_unitary {d : ℕ} {V : Mat d} (hV : Vᴴ * V = 1) :
    ∃ (W : Mat d) (z : Fin d → ℂ), Wᴴ * W = 1 ∧ (∀ i, z i * star (z i) = 1) ∧
      V = W * Matrix.diagonal z * Wᴴ := by
  obtain ⟨u, hu, hdet⟩ := exists_unit_det_add_ne_zero V
  set B : Mat d := V + u • (1 : Mat d) with hB
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  have hBinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hunit
  have hBinv' : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hunit
  have hV' : V * Vᴴ = 1 := conjTranspose_mul_eq_one_comm hV
  set H : Mat d := Complex.I • ((V - u • (1 : Mat d)) * B⁻¹) with hH
  have hHB : H * B = Complex.I • (V - u • (1 : Mat d)) := by
    rw [hH, Matrix.smul_mul, Matrix.mul_assoc, hBinv, Matrix.mul_one]
  have hcore : (Bᴴ * (H * B)).IsHermitian := by
    have hvalue : Bᴴ * (H * B) = Complex.I • (star u • V - u • Vᴴ) := by
      rw [hHB, hB]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, hV]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      linear_combination (-(Complex.I * (1 : Mat d) i j)) * hu
    rw [hvalue, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
      star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hHH : H.IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_mul (B⁻¹) hcore
    have heq : (B⁻¹)ᴴ * (Bᴴ * (H * B)) * B⁻¹ = H := by
      calc (B⁻¹)ᴴ * (Bᴴ * (H * B)) * B⁻¹ = ((B⁻¹)ᴴ * Bᴴ) * H * (B * B⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = H := by
            rw [← Matrix.conjTranspose_mul, hBinv', Matrix.conjTranspose_one, Matrix.one_mul,
              Matrix.mul_one]
    rwa [heq] at h
  have hkey : V * (H - Complex.I • (1 : Mat d)) = -(u • (H + Complex.I • (1 : Mat d))) := by
    have hcomm : H * V = V * H := by
      have h₁ : B * V = V * B := by
        rw [hB, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one]
      have h₂ : B⁻¹ * V = V * B⁻¹ := by
        calc B⁻¹ * V = B⁻¹ * (V * B) * B⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hBinv', Matrix.mul_one]
          _ = V * B⁻¹ := by rw [← h₁, ← Matrix.mul_assoc, hBinv, Matrix.one_mul]
      rw [hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h₂, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
      congr 2
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
    have h := hHB
    rw [hB, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hcomm] at h
    have hVI : V * (Complex.I • (1 : Mat d)) = Complex.I • V := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mul_sub, hVI]
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul] at hij ⊢
    linear_combination hij
  have hW := eigenvectorUnitary_unitary hHH
  have hHW := eq_conj_diagonal_eigenvalues hHH
  set W : Mat d := (hHH.eigenvectorUnitary : Mat d) with hWdef
  have hW' : W * Wᴴ = 1 := conjTranspose_mul_eq_one_comm hW
  set x := hHH.eigenvalues with hx
  have hden : ∀ i, (x i : ℂ) - Complex.I ≠ 0 := by
    intro i h
    have := congrArg Complex.im h
    simp at this
  let z : Fin d → ℂ := fun i => -(u * ((x i : ℂ) + Complex.I)) / ((x i : ℂ) - Complex.I)
  have hsub : ∀ c : ℂ, H + c • (1 : Mat d) =
      W * Matrix.diagonal (fun i => (x i : ℂ) + c) * Wᴴ := by
    intro c
    have hdiag : Matrix.diagonal (fun i => (x i : ℂ) + c) =
        Matrix.diagonal (fun i => (x i : ℂ)) + c • (1 : Mat d) := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_add]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, ← hHW, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hW']
  have hVW : V = W * Matrix.diagonal z * Wᴴ := by
    have h₁ : H - Complex.I • (1 : Mat d) =
        W * Matrix.diagonal (fun i => (x i : ℂ) - Complex.I) * Wᴴ := by
      have h := hsub (-Complex.I)
      simpa only [neg_smul, ← sub_eq_add_neg] using h
    rw [h₁, hsub] at hkey
    have h₂ := congrArg (fun M => M * (W * Matrix.diagonal (fun i => ((x i : ℂ) - Complex.I)⁻¹) * Wᴴ))
      hkey
    have hcancel : ∀ a b : Fin d → ℂ, W * Matrix.diagonal a * Wᴴ * (W * Matrix.diagonal b * Wᴴ) =
        W * Matrix.diagonal (fun i => a i * b i) * Wᴴ := by
      intro a b
      calc W * Matrix.diagonal a * Wᴴ * (W * Matrix.diagonal b * Wᴴ) =
            W * Matrix.diagonal a * (Wᴴ * W) * Matrix.diagonal b * Wᴴ := by
              simp only [Matrix.mul_assoc]
        _ = _ := by
              rw [hW, Matrix.mul_one, Matrix.mul_assoc W, Matrix.diagonal_mul_diagonal]
    have hone : (fun i => ((x i : ℂ) - Complex.I) * ((x i : ℂ) - Complex.I)⁻¹) = fun _ => (1 : ℂ) :=
      funext fun i => mul_inv_cancel₀ (hden i)
    rw [Matrix.mul_assoc V, hcancel, hone, Matrix.diagonal_one, Matrix.mul_one, hW', Matrix.mul_one,
      Matrix.neg_mul, Matrix.smul_mul, hcancel] at h₂
    rw [h₂, ← smul_neg, ← Matrix.neg_mul, ← Matrix.mul_neg, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq, smul_eq_mul, z]
      rw [div_eq_mul_inv]
      ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  refine ⟨W, z, hW, fun i => ?_, hVW⟩
  have hdiagonal : (Matrix.diagonal z)ᴴ * Matrix.diagonal z = 1 := by
    have h : Matrix.diagonal z = Wᴴ * V * W := by
      rw [hVW]
      calc Matrix.diagonal z = (Wᴴ * W) * Matrix.diagonal z * (Wᴴ * W) := by
            rw [hW, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h]
    calc (Wᴴ * V * W)ᴴ * (Wᴴ * V * W) = Wᴴ * Vᴴ * (W * Wᴴ) * V * W := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Wᴴ * (Vᴴ * V) * W := by rw [hW', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hW]
  have h := congrFun (congrFun hdiagonal i) i
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq] at h
  rw [mul_comm]
  exact h

/-- The CHSH value of two Hermitian contractions of Alice is at most the value of two reflections. -/
theorem exists_reflections_ge_chsh {dA dB : ℕ} {ρ : Mat (dA * dB)} (hρ : IsDensityMatrix ρ)
    {A0 A1 : Mat dA} {B0 B1 : Mat dB} (hA0 : IsHermContraction A0) (hA1 : IsHermContraction A1)
    (hB0 : B0.IsHermitian) (hB1 : B1.IsHermitian) :
    ∃ R0 R1 : Mat dA, IsHermReflection R0 ∧ IsHermReflection R1 ∧
      (ρ * chshOp A0 A1 B0 B1).trace.re ≤ (ρ * chshOp R0 R1 B0 B1).trace.re := by
  let partialB : Mat dB → Mat dA := fun B =>
    Matrix.of fun i j =>
      ∑ k : Fin dB, ∑ l : Fin dB,
        ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * B l k
  have hpart_tr : ∀ (A : Mat dA) (B : Mat dB),
      (ρ * kronMat A B).trace = (A * partialB B).trace := by
    intro A B
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialB, Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hlhs :
        (∑ i : Fin dA, ∑ k : Fin dB, ∑ x : Fin (dA * dB),
          ρ (finProdFinEquiv (i, k)) x * kronMat A B x (finProdFinEquiv (i, k))) =
        ∑ i : Fin dA, ∑ k : Fin dB, ∑ j : Fin dA, ∑ l : Fin dB,
          ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * (A j i * B l k) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      simp [kronMat, kronRect, Matrix.kroneckerMap_apply]
    have hrhs :
        (∑ j : Fin dA, ∑ i : Fin dA,
          A j i * ∑ k : Fin dB, ∑ l : Fin dB,
            ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * B l k) =
        ∑ j : Fin dA, ∑ i : Fin dA, ∑ k : Fin dB, ∑ l : Fin dB,
          ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * (A j i * B l k) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hlhs, hrhs]
    calc
      ∑ i : Fin dA, ∑ k : Fin dB, ∑ j : Fin dA, ∑ l : Fin dB,
          ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * (A j i * B l k)
        = ∑ i : Fin dA, ∑ j : Fin dA, ∑ k : Fin dB, ∑ l : Fin dB,
            ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * (A j i * B l k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ j : Fin dA, ∑ i : Fin dA, ∑ k : Fin dB, ∑ l : Fin dB,
            ρ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) * (A j i * B l k) :=
          Finset.sum_comm
  have hpart_herm : ∀ (B : Mat dB), B.IsHermitian → (partialB B).IsHermitian := by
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
  have hsplit0 : ∀ X : Mat dA,
      (ρ * (kronMat (X + A1) B0 + kronMat (X - A1) B1)).trace.re =
      (X * (partialB B0 + partialB B1)).trace.re +
      (A1 * (partialB B0 - partialB B1)).trace.re := by
    intro X
    rw [kronMat_add_left, kronMat_sub_left]
    have h1 : ρ * (kronMat X B0 + kronMat A1 B0 +
        (kronMat X B1 - kronMat A1 B1)) =
        ρ * kronMat X B0 + ρ * kronMat X B1 +
        (ρ * kronMat A1 B0 - ρ * kronMat A1 B1) := by
      simp only [Matrix.mul_add, Matrix.mul_sub]; abel
    rw [h1, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub,
      hpart_tr, hpart_tr, hpart_tr, hpart_tr, ← Matrix.trace_add, ← Matrix.mul_add,
      ← Matrix.trace_sub, ← Matrix.mul_sub, Complex.add_re]
  obtain ⟨R0, hR0, hle0⟩ := exists_reflection_ge_trace A0
    (partialB B0 + partialB B1) hA0
    ((hpart_herm _ hB0).add (hpart_herm _ hB1))
  obtain ⟨R1, hR1, hle1⟩ := exists_reflection_ge_trace A1
    (partialB B0 - partialB B1) hA1
    ((hpart_herm _ hB0).sub (hpart_herm _ hB1))
  have hstep12 :
      (ρ * (kronMat (A0 + A1) B0 + kronMat (A0 - A1) B1)).trace.re ≤
      (ρ * (kronMat (R0 + R1) B0 + kronMat (R0 - R1) B1)).trace.re := by
    rw [hsplit0 A0]
    have hsplitR : (ρ * (kronMat (R0 + R1) B0 + kronMat (R0 - R1) B1)).trace.re =
        (R0 * (partialB B0 + partialB B1)).trace.re +
        (R1 * (partialB B0 - partialB B1)).trace.re := by
      rw [kronMat_add_left, kronMat_sub_left]
      have h1 : ρ * (kronMat R0 B0 + kronMat R1 B0 +
          (kronMat R0 B1 - kronMat R1 B1)) =
          ρ * kronMat R0 B0 + ρ * kronMat R0 B1 +
          (ρ * kronMat R1 B0 - ρ * kronMat R1 B1) := by
        simp only [Matrix.mul_add, Matrix.mul_sub]; abel
      rw [h1, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub,
        hpart_tr, hpart_tr, hpart_tr, hpart_tr, ← Matrix.trace_add, ← Matrix.mul_add,
        ← Matrix.trace_sub, ← Matrix.mul_sub, Complex.add_re]
    rw [hsplitR]
    linarith
  exact ⟨R0, R1, hR0, hR1, hstep12⟩

/-- A positive semidefinite matrix is `Bᴴ B`. -/
theorem exists_eq_conjTranspose_mul_self {d : ℕ} {M : Mat d} (hM : M.PosSemidef) :
    ∃ B : Mat d, M = Bᴴ * B := by
  have hroot : ∀ i, ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ) * (Real.sqrt (hM.1.eigenvalues i) : ℝ) =
      (hM.1.eigenvalues i : ℂ) := fun i => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
  refine ⟨Matrix.diagonal (fun i => ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ)) *
    (hM.1.eigenvectorUnitary : Mat d)ᴴ, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
  have hstar : star (fun i => ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ)) =
      fun i => ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ) := by
    funext i
    simp
  rw [hstar, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  simp only [hroot]
  rw [← Matrix.mul_assoc]
  exact eq_conj_diagonal_eigenvalues hM.1

theorem blockFst_eq_submatrix {a b : ℕ} (Z : Fin a → Mat b) :
    blockFst Z = (Matrix.blockDiagonal Z).submatrix
      (fun p : Fin (a * b) => ((finProdFinEquiv.symm p).2, (finProdFinEquiv.symm p).1))
      (fun p : Fin (a * b) => ((finProdFinEquiv.symm p).2, (finProdFinEquiv.symm p).1)) := by
  ext p q
  simp only [blockFst, Matrix.of_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]

/-- The names of the indices of a block diagonal matrix. -/
def blockIndex (a b : ℕ) : Fin (a * b) ≃ Fin b × Fin a :=
  finProdFinEquiv.symm.trans (Equiv.prodComm _ _)

theorem blockFst_eq {a b : ℕ} (Z : Fin a → Mat b) :
    blockFst Z = (Matrix.blockDiagonal Z).submatrix (blockIndex a b) (blockIndex a b) :=
  blockFst_eq_submatrix Z

theorem blockFst_mul {a b : ℕ} (Z Z' : Fin a → Mat b) :
    blockFst Z * blockFst Z' = blockFst fun i => Z i * Z' i := by
  rw [blockFst_eq, blockFst_eq, blockFst_eq, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_mul]

theorem blockFst_conjTranspose {a b : ℕ} (Z : Fin a → Mat b) :
    (blockFst Z)ᴴ = blockFst fun i => (Z i)ᴴ := by
  rw [blockFst_eq, blockFst_eq, Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]

theorem blockFst_apply {a b : ℕ} (Z : Fin a → Mat b) (i k : Fin a) (j l : Fin b) :
    blockFst Z (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l)) = if i = k then Z i j l else 0 := by
  simp only [blockFst, Matrix.of_apply, Equiv.symm_apply_apply]

theorem blockFst_smul {a b : ℕ} (c : Fin a → ℂ) (B : Mat b) :
    blockFst (fun i => c i • B) = kronMat (Matrix.diagonal c) B := by
  ext p q
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [blockFst_apply, kronMat_finProd, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem blockFst_add {a b : ℕ} (Z Z' : Fin a → Mat b) :
    blockFst (fun i => Z i + Z' i) = blockFst Z + blockFst Z' := by
  ext p q
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Matrix.add_apply, blockFst_apply, blockFst_apply, blockFst_apply]
  split_ifs <;> simp

theorem blockFst_posSemidef {a b : ℕ} {Z : Fin a → Mat b} (hZ : ∀ i, (Z i).PosSemidef) :
    (blockFst Z).PosSemidef := by
  choose B hB using fun i => exists_eq_conjTranspose_mul_self (hZ i)
  have h : blockFst Z = (blockFst B)ᴴ * blockFst B := by
    rw [blockFst_conjTranspose, blockFst_mul]
    exact congrArg blockFst (funext hB)
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- A state with a CHSH value above `2 + δ`: there are a reflection `R` and a unitary matrix `W` of Alice
and matrices `Z i` of Bob with `Z i (Z i)ᴴ + (Z i)ᴴ Z i ≤ 2` such that `R` times the matrix with the blocks
`Z i` in the basis `W` has expectation at least `1 + δ / 4`. -/
theorem exists_reflection_of_chshScore {a b : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω) {δ : ℝ}
    (hδ : 0 < δ) (hscore : 2 + δ ≤ chshScore ω) :
    ∃ (R W : Mat a) (Z : Fin a → Mat b), IsHermReflection R ∧ Wᴴ * W = 1 ∧
      (∀ i, ((2 : ℂ) • (1 : Mat b) - (Z i * (Z i)ᴴ + (Z i)ᴴ * Z i)).PosSemidef) ∧
      1 + δ / 4 ≤ (ω * (kronMat R 1 * (kronMat W 1 * blockFst Z * (kronMat W 1)ᴴ))).trace.re := by
  have hlt : 2 + δ / 2 < chshScore ω := by linarith
  unfold chshScore at hlt
  have hzero : ∀ {d : ℕ}, IsHermContraction (0 : Mat d) := fun {d} =>
    ⟨Matrix.isHermitian_zero, by simpa using (Matrix.PosSemidef.one (n := Fin d) (R := ℂ))⟩
  have hsup := fun hne => exists_lt_of_lt_csSup hne hlt
  obtain ⟨_, ⟨A0, A1, B0, B1, hA0, hA1, hB0, hB1, rfl⟩, hvalue⟩ :=
    hsup ⟨_, 0, 0, 0, 0, hzero, hzero, hzero, hzero, rfl⟩
  obtain ⟨R0, R1, hR0, hR1, hle⟩ := exists_reflections_ge_chsh hω hA0 hA1 hB0.1 hB1.1
  have hV : (R0 * R1)ᴴ * (R0 * R1) = 1 := by
    rw [Matrix.conjTranspose_mul, hR0.1.eq, hR1.1.eq, Matrix.mul_assoc, ← Matrix.mul_assoc R0, hR0.2,
      Matrix.one_mul, hR1.2]
  obtain ⟨W, z, hW, hz, hVW⟩ := exists_diagonalization_of_unitary hV
  have hW' : W * Wᴴ = 1 := conjTranspose_mul_eq_one_comm hW
  refine ⟨R0, W, fun i => ((1 + z i) / 2) • B0 + ((1 - z i) / 2) • B1, hR0, hW, fun i => ?_, ?_⟩
  · have hnonneg : ∀ w : ℂ, (0 : ℂ) ≤ 2 * (w * star w) := fun w =>
      mul_nonneg (by norm_num) (by
        rw [Complex.star_def, Complex.mul_conj]; exact_mod_cast Complex.normSq_nonneg w)
    have h := (hB0.2.smul (hnonneg ((1 + z i) / 2))).add (hB1.2.smul (hnonneg ((1 - z i) / 2)))
    convert h using 1
    ext j l
    have hz' := hz i
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hB0.1.eq, hB1.1.eq,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_div₀, star_add, star_sub, star_one,
      star_ofNat]
    linear_combination (-((1 : Mat b) j l - ((B0 * B1) j l + (B1 * B0) j l) / 2)) * hz'
  · have hdiagonal : ∀ c : ℂ, W * Matrix.diagonal (fun i => (1 + c * z i) / 2) * Wᴴ =
        (1 / 2 : ℂ) • ((1 : Mat a) + c • (R0 * R1)) := by
      intro c
      have h : Matrix.diagonal (fun i => (1 + c * z i) / 2) =
          (1 / 2 : ℂ) • ((1 : Mat a) + c • Matrix.diagonal z) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
            smul_eq_mul]
          ring
        · simp [hij]
      rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hW',
        Matrix.mul_smul, Matrix.smul_mul, ← hVW]
    have hzhat : kronMat W 1 * blockFst (fun i => ((1 + z i) / 2) • B0 + ((1 - z i) / 2) • B1) *
        (kronMat W (1 : Mat b))ᴴ = kronMat ((1 / 2 : ℂ) • ((1 : Mat a) + (1 : ℂ) • (R0 * R1))) B0 +
          kronMat ((1 / 2 : ℂ) • ((1 : Mat a) + (-1 : ℂ) • (R0 * R1))) B1 := by
      rw [blockFst_add, blockFst_smul, blockFst_smul, ← hdiagonal, ← hdiagonal, kronMat_conjTranspose,
        Matrix.conjTranspose_one, Matrix.mul_add, Matrix.add_mul]
      simp only [kronMat_mul, Matrix.mul_one, one_mul, neg_mul, ← sub_eq_add_neg]
    have hR : R0 * (R0 * R1) = R1 := by rw [← Matrix.mul_assoc, hR0.2, Matrix.one_mul]
    have hop : kronMat R0 1 * (kronMat W 1 *
        blockFst (fun i => ((1 + z i) / 2) • B0 + ((1 - z i) / 2) • B1) * (kronMat W (1 : Mat b))ᴴ) =
        ((1 / 2 : ℝ) : ℂ) • chshOp R0 R1 B0 B1 := by
      rw [hzhat, Matrix.mul_add, kronMat_mul, kronMat_mul, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_smul, Matrix.mul_smul, hR, kronMat_smul_left, kronMat_smul_left, one_smul,
        neg_one_smul, ← sub_eq_add_neg, chshOp, smul_add]
      push_cast
      rfl
    rw [hop, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    linarith

theorem rowOp_eq_add {a : ℕ} (W S : Mat a) (x : Fin 2 → ℂ) :
    rowOp W S x = x 0 • Wᴴ + x 1 • (Wᴴ * S) := by
  rw [rowOp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]

/-- The channel from a qubit to Bob's system and Alice's result. -/
theorem exists_channel_of_rowOp {a b : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω) {W S : Mat a}
    (hW : Wᴴ * W = 1) (hS : S.IsHermitian) (hmean : (kronMat S 1 * ω).trace = 0)
    (hsecond : (kronMat (S * S) 1 * ω).trace = 1) :
    ∃ 𝒯 : QuantumChannel 2 (a * b), ∀ x y : Fin 2 → ℂ, 𝒯.apply (ketBra x y) =
      pinchFst (kronMat (rowOp W S x) 1 * ω * (kronMat (rowOp W S y) 1)ᴴ) := by
  obtain ⟨B, hB⟩ := exists_eq_conjTranspose_mul_self hω.1
  have hW' : W * Wᴴ = 1 := conjTranspose_mul_eq_one_comm hW
  let G : (Fin 2 → ℂ) → Mat (a * b) := fun x => kronMat (rowOp W S x) 1 * Bᴴ
  have hG : ∀ x p k, G x p k = G (Pi.single 0 1) p k * x 0 + G (Pi.single 1 1) p k * x 1 := by
    intro x p k
    have h : G x = x 0 • G (Pi.single 0 1) + x 1 • G (Pi.single 1 1) := by
      simp only [G, rowOp_eq_add, kronMat_add_left, kronMat_smul_left, Matrix.add_mul, Matrix.smul_mul,
        Pi.single_eq_same, one_smul]
      simp
    rw [h]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hGG : ∀ x y, G x * (G y)ᴴ = kronMat (rowOp W S x) 1 * ω * (kronMat (rowOp W S y) 1)ᴴ := by
    intro x y
    simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hB]
    simp only [Matrix.mul_assoc]
  let T : Fin (a * (a * b)) → Matrix (Fin (a * b)) (Fin 2) ℂ := fun idx => Matrix.of fun p i =>
    if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm idx).1 then
      G (Pi.single i 1) p (finProdFinEquiv.symm idx).2 else 0
  have hT : ∀ (c : Fin a) (k : Fin (a * b)) (x : Fin 2 → ℂ) (p : Fin (a * b)),
      (T (finProdFinEquiv (c, k)) *ᵥ x) p = if (finProdFinEquiv.symm p).1 = c then G x p k else 0 := by
    intro c k x p
    simp only [T, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply, Fin.sum_univ_two]
    split_ifs
    · rw [hG x p k]
    · simp
  have htrace : ∀ i j : Fin 2, ((G (Pi.single i 1))ᴴ * G (Pi.single j 1)).trace = (1 : Mat 2) i j := by
    have hvalue : ∀ x y, ((G x)ᴴ * G y).trace =
        (kronMat ((rowOp W S x)ᴴ * rowOp W S y) 1 * ω).trace := by
      intro x y
      simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        kronMat_conjTranspose, Matrix.conjTranspose_one]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← hB,
        ← Matrix.mul_assoc, kronMat_mul, Matrix.one_mul]
    have h₀ : rowOp W S (Pi.single 0 1) = Wᴴ := by rw [rowOp_eq_add]; simp
    have h₁ : rowOp W S (Pi.single 1 1) = Wᴴ * S := by rw [rowOp_eq_add]; simp
    have e₀₁ : Wᴴᴴ * (Wᴴ * S) = S := by
      rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, hW', Matrix.one_mul]
    have e₁₀ : (Wᴴ * S)ᴴ * Wᴴ = S := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hW',
        Matrix.mul_one, hS.eq]
    have e₁₁ : (Wᴴ * S)ᴴ * (Wᴴ * S) = S * S := by
      rw [← Matrix.mul_assoc, e₁₀]
    have e₀₀ : Wᴴᴴ * Wᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, hW']
    intro i j
    rw [hvalue]
    fin_cases i <;> fin_cases j
    · change (kronMat ((rowOp W S (Pi.single 0 1))ᴴ * rowOp W S (Pi.single 0 1)) 1 * ω).trace = 1
      rw [h₀, e₀₀, kronMat_one, Matrix.one_mul, hω.2]
    · change (kronMat ((rowOp W S (Pi.single 0 1))ᴴ * rowOp W S (Pi.single 1 1)) 1 * ω).trace = 0
      rw [h₀, h₁, e₀₁, hmean]
    · change (kronMat ((rowOp W S (Pi.single 1 1))ᴴ * rowOp W S (Pi.single 0 1)) 1 * ω).trace = 0
      rw [h₀, h₁, e₁₀, hmean]
    · change (kronMat ((rowOp W S (Pi.single 1 1))ᴴ * rowOp W S (Pi.single 1 1)) 1 * ω).trace = 1
      rw [h₁, e₁₁, hsecond]
  refine ⟨⟨a * (a * b), T, ?_⟩, fun x y => ?_⟩
  · ext i j
    rw [← htrace i j, Matrix.sum_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      Finset.sum_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diag_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [T, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm p).1]
    · rw [if_pos rfl, if_pos rfl]
    · intro c _ hc
      rw [if_neg (Ne.symm hc), star_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · ext p q
    unfold QuantumChannel.apply
    simp only [mul_ketBra_mul_conjTranspose]
    rw [Matrix.sum_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, ← hGG]
    simp only [ketBra, Matrix.of_apply, hT, pinchFst]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm p).1]
    · by_cases hpq : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
      · rw [if_pos hpq, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [if_pos rfl, if_pos hpq.symm, Matrix.conjTranspose_apply]
      · have hqp : (finProdFinEquiv.symm q).1 ≠ (finProdFinEquiv.symm p).1 := fun h => hpq h.symm
        rw [if_neg hpq]
        exact Finset.sum_eq_zero fun k _ => by rw [if_neg hqp, star_zero, mul_zero]
    · intro c _ hc
      exact Finset.sum_eq_zero fun k _ => by rw [if_neg (Ne.symm hc), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- Cauchy-Schwarz for the expectation in a state. -/
theorem normSq_trace_mul_le {d : ℕ} {ω : Mat d} (hω : ω.PosSemidef) (X Y : Mat d) :
    Complex.normSq (ω * (Xᴴ * Y)).trace ≤ (ω * (Xᴴ * X)).trace.re * (ω * (Yᴴ * Y)).trace.re := by
  obtain ⟨B, hB⟩ := exists_eq_conjTranspose_mul_self hω
  let vec : Mat d → Fin (d * d) → ℂ := fun M idx =>
    (M * Bᴴ) (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hinner : ∀ P Q : Mat d, innerC (vec P) (vec Q) = (ω * (Pᴴ * Q)).trace := by
    intro P Q
    have h : (ω * (Pᴴ * Q)).trace = ((P * Bᴴ)ᴴ * (Q * Bᴴ)).trace := by
      rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h]
    unfold innerC
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [vec, Equiv.symm_apply_apply]
    rfl
  have hself : ∀ P : Mat d, normSq (vec P) = (ω * (Pᴴ * P)).trace.re := by
    intro P
    rw [← hinner, innerC_self_eq_normSq, Complex.ofReal_re]
  have h := innerC_cauchy_schwarz (vec X) (vec Y)
  rwa [hinner, hself, hself] at h

theorem trace_blockFst_mul_pinchFst {a b : ℕ} (Z : Fin a → Mat b) (M : Mat (a * b)) :
    (blockFst Z * pinchFst M).trace = (blockFst Z * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [blockFst, pinchFst, Matrix.of_apply]
  by_cases h : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, zero_mul, zero_mul]

/-- **Reduction to a qubit channel.** A state with a CHSH value of at least `2 + δ` gives a channel from a
qubit and a matrix `N` with `N Nᴴ + Nᴴ N ≤ 2` whose image under the adjoint channel has the norm
`1 + δ / 4` or more at the first basis vector. The operator `S` that Alice applies has norm at most
`16 / δ`. -/
theorem exists_qubit_channel_of_chshScore {a b : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω) {δ : ℝ}
    (hδ : 0 < δ) (hscore : 2 + δ ≤ chshScore ω) :
    ∃ (W S : Mat a) (𝒯 : QuantumChannel 2 (a * b)) (N : Mat (a * b)), Wᴴ * W = 1 ∧ S.IsHermitian ∧
      ((((16 / δ) ^ 2 : ℝ) : ℂ) • (1 : Mat a) - S * S).PosSemidef ∧
      (∀ x y : Fin 2 → ℂ, 𝒯.apply (ketBra x y) =
        pinchFst (kronMat (rowOp W S x) 1 * ω * (kronMat (rowOp W S y) 1)ᴴ)) ∧
      ((2 : ℂ) • (1 : Mat (a * b)) - (N * Nᴴ + Nᴴ * N)).PosSemidef ∧
      (1 + δ / 4) ^ 2 ≤ normSq ((𝒯.adjoint N)ᴴ *ᵥ ![1, 0]) := by
  obtain ⟨R, W, Z, hR, hW, hZ, hvalue⟩ := exists_reflection_of_chshScore hω hδ hscore
  have hW' : W * Wᴴ = 1 := conjTranspose_mul_eq_one_comm hW
  set Q : Mat (a * b) := kronMat W 1 * blockFst Z * (kronMat W 1)ᴴ with hQ
  set R' : Mat (a * b) := kronMat R 1 with hR'
  have hR'H : R'.IsHermitian := kronMat_isHermitian hR.1 Matrix.isHermitian_one
  have hR'sq : R' * R' = 1 := by rw [hR', kronMat_mul, hR.2, Matrix.one_mul, kronMat_one]
  set κ : ℝ := (ω * R').trace.re with hκ
  have hκC : (ω * R').trace = (κ : ℂ) := by
    refine Complex.ext rfl ?_
    have h : star (ω * R').trace = (ω * R').trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hR'H.eq, hω.1.1.eq,
        Matrix.trace_mul_comm]
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith
  -- the block diagonal matrix
  have hblock : ((2 : ℂ) • (1 : Mat (a * b)) -
      (blockFst Z * (blockFst Z)ᴴ + (blockFst Z)ᴴ * blockFst Z)).PosSemidef := by
    have h := blockFst_posSemidef hZ
    convert h using 1
    rw [blockFst_conjTranspose, blockFst_mul, blockFst_mul, ← blockFst_add]
    ext p q
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [Matrix.sub_apply, blockFst_apply, blockFst_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hik : i = k
    · subst hik
      simp [Matrix.one_apply]
    · simp [hik]
  have hWW : kronMat W (1 : Mat b) * (kronMat W 1)ᴴ = 1 := by
    rw [kronMat_conjTranspose, kronMat_mul, hW', Matrix.conjTranspose_one, Matrix.one_mul, kronMat_one]
  have hWW' : (kronMat W (1 : Mat b))ᴴ * kronMat W 1 = 1 := by
    rw [kronMat_conjTranspose, kronMat_mul, hW, Matrix.conjTranspose_one, Matrix.one_mul, kronMat_one]
  have hQQ : ((2 : ℂ) • (1 : Mat (a * b)) - (Q * Qᴴ + Qᴴ * Q)).PosSemidef := by
    have h := hblock.mul_mul_conjTranspose_same (kronMat W (1 : Mat b))
    convert h using 1
    have h₁ : Q * Qᴴ = kronMat W 1 * (blockFst Z * (blockFst Z)ᴴ) * (kronMat W 1)ᴴ := by
      rw [hQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc _ = kronMat W 1 * blockFst Z * ((kronMat W (1 : Mat b))ᴴ * kronMat W 1) *
            ((blockFst Z)ᴴ * (kronMat W 1)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWW', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h₂ : Qᴴ * Q = kronMat W 1 * ((blockFst Z)ᴴ * blockFst Z) * (kronMat W 1)ᴴ := by
      rw [hQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc _ = kronMat W 1 * (blockFst Z)ᴴ * ((kronMat W (1 : Mat b))ᴴ * kronMat W 1) *
            (blockFst Z * (kronMat W 1)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWW', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h₁, h₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hWW,
      Matrix.mul_add, Matrix.add_mul]
  have hQle : (ω * (Q * Qᴴ)).trace.re + (ω * (Qᴴ * Q)).trace.re ≤ 2 := by
    have h := trace_mul_le_of_sub_posSemidef (c := 2) hω (by simpa using hQQ)
    rwa [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at h
  have hQ₁ : 0 ≤ (ω * (Q * Qᴴ)).trace.re :=
    trace_mul_nonneg_of_posSemidef hω.1 (posSemidef_mul_conjTranspose_self Q)
  have hQ₂ : 0 ≤ (ω * (Qᴴ * Q)).trace.re :=
    trace_mul_nonneg_of_posSemidef hω.1 (posSemidef_conjTranspose_mul_self Q)
  -- the expectation of `Q` has absolute value at most one
  have hmean₁ : Complex.normSq (ω * Q).trace ≤ (ω * (Qᴴ * Q)).trace.re := by
    have h := normSq_trace_mul_le hω.1 1 Q
    rwa [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hω.2,
      Complex.one_re, one_mul] at h
  have hmean₂ : Complex.normSq (ω * Q).trace ≤ (ω * (Q * Qᴴ)).trace.re := by
    have h := normSq_trace_mul_le hω.1 1 Qᴴ
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hω.2,
      Complex.one_re, one_mul, Matrix.conjTranspose_conjTranspose] at h
    have hstar : (ω * Qᴴ).trace = star (ω * Q).trace := by
      calc (ω * Qᴴ).trace = (Qᴴ * ωᴴ).trace := by rw [hω.1.1.eq, Matrix.trace_mul_comm]
        _ = ((ω * Q)ᴴ).trace := by rw [Matrix.conjTranspose_mul ω Q]
        _ = _ := Matrix.trace_conjTranspose _
    rwa [hstar, Complex.star_def, Complex.normSq_conj] at h
  have hmean_norm : ‖(ω * Q).trace‖ ≤ 1 := by
    have h : ‖(ω * Q).trace‖ ^ 2 ≤ 1 := by rw [← Complex.normSq_eq_norm_sq]; linarith
    nlinarith [norm_nonneg (ω * Q).trace]
  -- the centered reflection
  set D : Mat (a * b) := R' - (κ : ℂ) • 1 with hD
  have hDH : Dᴴ = D := by
    rw [hD, Matrix.conjTranspose_sub, hR'H.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hDD : (ω * (Dᴴ * D)).trace = ((1 - κ ^ 2 : ℝ) : ℂ) := by
    rw [hDH, hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hR'sq, Matrix.trace_sub, Matrix.trace_smul, hκC, hω.2, smul_eq_mul]
    push_cast
    ring
  have hvar : 0 ≤ 1 - κ ^ 2 := by
    have h := trace_mul_nonneg_of_posSemidef hω.1 (posSemidef_conjTranspose_mul_self D)
    rwa [hDD, Complex.ofReal_re] at h
  have hcross : ‖(ω * (D * Q)).trace‖ ^ 2 ≤ 2 * (1 - κ ^ 2) := by
    have h := normSq_trace_mul_le hω.1 D Q
    rw [hDD, Complex.ofReal_re, hDH, Complex.normSq_eq_norm_sq] at h
    nlinarith
  have hsplit : (ω * (R' * Q)).trace = (κ : ℂ) * (ω * Q).trace + (ω * (D * Q)).trace := by
    rw [hD, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  have hκabs : |κ| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have hvar_low : δ ^ 2 / 32 ≤ 1 - κ ^ 2 := by
    have h₁ : (ω * (R' * Q)).trace.re ≤ ‖(ω * (R' * Q)).trace‖ := Complex.re_le_norm _
    have h₂ : ‖(ω * (R' * Q)).trace‖ ≤ |κ| * ‖(ω * Q).trace‖ + ‖(ω * (D * Q)).trace‖ := by
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h₃ : |κ| * ‖(ω * Q).trace‖ ≤ 1 := mul_le_one₀ hκabs (norm_nonneg _) hmean_norm
    have h₄ : δ / 4 ≤ ‖(ω * (D * Q)).trace‖ := by linarith
    nlinarith [norm_nonneg (ω * (D * Q)).trace]
  have hvpos : 0 < 1 - κ ^ 2 := lt_of_lt_of_le (by positivity) hvar_low
  set v : ℝ := 1 - κ ^ 2 with hv
  have hroot : ((Real.sqrt v)⁻¹ : ℝ) * (Real.sqrt v)⁻¹ = v⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hvpos.le]
  have hrootC : (((Real.sqrt v)⁻¹ : ℝ) : ℂ) * (((Real.sqrt v)⁻¹ : ℝ) : ℂ) = ((v⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast hroot
  set S : Mat a := (((Real.sqrt v)⁻¹ : ℝ) : ℂ) • (R - (κ : ℂ) • 1) with hS
  have hSH : S.IsHermitian := by
    rw [Matrix.IsHermitian, hS, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hR.1.eq,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
  have hSS : S * S = ((v⁻¹ : ℝ) : ℂ) • ((R - (κ : ℂ) • 1) * (R - (κ : ℂ) • 1)) := by
    rw [hS, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hrootC]
  have hDkron : kronMat (R - (κ : ℂ) • (1 : Mat a)) (1 : Mat b) = D := by
    rw [kronMat_sub_left, kronMat_smul_left, kronMat_one]
  have hmeanS : (kronMat S 1 * ω).trace = 0 := by
    rw [hS, kronMat_smul_left, hDkron, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, hD,
      Matrix.mul_sub, Matrix.trace_sub, hκC, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one, hω.2]
    simp
  have hsecondS : (kronMat (S * S) 1 * ω).trace = 1 := by
    have h : kronMat ((R - (κ : ℂ) • (1 : Mat a)) * (R - (κ : ℂ) • 1)) (1 : Mat b) = Dᴴ * D := by
      rw [hDH, ← hDkron, kronMat_mul, Matrix.one_mul]
    rw [hSS, kronMat_smul_left, h, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, hDD,
      smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hvpos.ne', Complex.ofReal_one]
  have hSbound : ((((16 / δ) ^ 2 : ℝ) : ℂ) • (1 : Mat a) - S * S).PosSemidef := by
    have hrest : (0 : ℂ) ≤ (((16 / δ) ^ 2 - v⁻¹ * (2 * (1 + κ ^ 2)) : ℝ) : ℂ) := by
      have h₁ : v⁻¹ ≤ 32 / δ ^ 2 := by
        rw [inv_le_comm₀ hvpos (by positivity), inv_div]; exact hvar_low
      have h₂ : 0 < v⁻¹ := inv_pos.mpr hvpos
      have h₃ : v⁻¹ * (2 * (1 + κ ^ 2)) ≤ 32 / δ ^ 2 * 4 :=
        mul_le_mul h₁ (by nlinarith) (by positivity) (by positivity)
      have h₄ : (16 / δ) ^ 2 = 256 / δ ^ 2 := by rw [div_pow]; norm_num
      have h₅ : 32 / δ ^ 2 * 4 ≤ 256 / δ ^ 2 := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have : (0 : ℝ) ≤ (16 / δ) ^ 2 - v⁻¹ * (2 * (1 + κ ^ 2)) := by rw [h₄]; linarith
      exact_mod_cast this
    have hvinv : (0 : ℂ) ≤ ((v⁻¹ : ℝ) : ℂ) := by exact_mod_cast (inv_pos.mpr hvpos).le
    have h := ((Matrix.PosSemidef.one (n := Fin a)).smul hrest).add
      ((posSemidef_conjTranspose_mul_self (R + (κ : ℂ) • (1 : Mat a))).smul hvinv)
    convert h using 1
    rw [hSS, Matrix.conjTranspose_add, hR.1.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hR.2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  obtain ⟨𝒯, h𝒯⟩ := exists_channel_of_rowOp hω hW hSH hmeanS hsecondS
  refine ⟨W, S, 𝒯, (blockFst Z)ᴴ, hW, hSH, hSbound, h𝒯, ?_, ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose, add_comm]
    exact hblock
  -- the large image
  set y : Fin 2 → ℂ := ![(κ : ℂ), (Real.sqrt v : ℂ)] with hy
  have hyunit : normSq y = 1 := by
    unfold normSq
    rw [Fin.sum_univ_two, hy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_ofReal]
    rw [Real.mul_self_sqrt hvpos.le, hv]
    ring
  have hrow₀ : rowOp W S ![1, 0] = Wᴴ := by rw [rowOp_eq_add]; simp
  have hrowy : rowOp W S y = Wᴴ * R := by
    have hc : (Real.sqrt v : ℂ) * (((Real.sqrt v)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hvpos).ne', Complex.ofReal_one]
    rw [rowOp_eq_add, hy, hS]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Matrix.mul_smul, smul_smul, hc, one_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    abel
  have htrace : (blockFst Z * 𝒯.apply (ketBra ![1, 0] y)).trace = (ω * (R' * Q)).trace := by
    rw [h𝒯, trace_blockFst_mul_pinchFst, hrow₀, hrowy, kronMat_conjTranspose, Matrix.conjTranspose_mul,
      hR.1.eq, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, hQ, hR']
    have h₁ : kronMat (R * W) (1 : Mat b) = kronMat R 1 * kronMat W 1 := by
      rw [kronMat_mul, Matrix.one_mul]
    have h₂ : (kronMat W (1 : Mat b))ᴴ = kronMat Wᴴ 1 := by
      rw [kronMat_conjTranspose, Matrix.conjTranspose_one]
    rw [h₁, h₂]
    calc (blockFst Z * (kronMat Wᴴ 1 * ω * (kronMat R 1 * kronMat W 1))).trace
        = ((blockFst Z * kronMat Wᴴ 1) * (ω * (kronMat R 1 * kronMat W 1))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((ω * (kronMat R 1 * kronMat W 1)) * (blockFst Z * kronMat Wᴴ 1)).trace :=
          Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hinner : innerC y ((𝒯.adjoint (blockFst Z)ᴴ)ᴴ *ᵥ ![1, 0]) = (ω * (R' * Q)).trace := by
    rw [← htrace, 𝒯.trace_mul_apply, trace_mul_ketBra, 𝒯.adjoint_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  have hcs := innerC_cauchy_schwarz y ((𝒯.adjoint (blockFst Z)ᴴ)ᴴ *ᵥ ![1, 0])
  rw [hinner, hyunit, one_mul] at hcs
  refine le_trans ?_ hcs
  have hre : 1 + δ / 4 ≤ (ω * (R' * Q)).trace.re := hvalue
  have h₁ : (ω * (R' * Q)).trace.re ^ 2 ≤ Complex.normSq (ω * (R' * Q)).trace := by
    rw [Complex.normSq_apply]
    nlinarith [mul_self_nonneg (ω * (R' * Q)).trace.im]
  have h₂ : (1 + δ / 4) ^ 2 ≤ (ω * (R' * Q)).trace.re ^ 2 :=
    pow_le_pow_left₀ (by positivity) hre 2
  linarith

end DepolarizingCriterion
