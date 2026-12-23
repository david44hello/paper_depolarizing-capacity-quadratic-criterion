-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.CodingStep
public import DepolarizingCriterion.Capacity.Distillation
public import DepolarizingCriterion.Capacity.InputPreparation

/-!
# Powers of a state, and measurements of Alice

The power of a state is a state, a filter of Alice keeps it positive, and the probabilities of the outcomes of a
measurement add up to one.
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion

private theorem distillation_shuffleIndex_symm_apply {r a s b : ℕ}
    (i : Fin r) (x : Fin a) (j : Fin s) (y : Fin b) :
    (shuffleIndex r a s b).symm
        (finProdFinEquiv (finProdFinEquiv (i, j), finProdFinEquiv (x, y))) =
      finProdFinEquiv (finProdFinEquiv (i, x), finProdFinEquiv (j, y)) := by
  apply (shuffleIndex r a s b).injective
  simp only [Equiv.apply_symm_apply, shuffleIndex_apply]

private theorem distillation_statePow_zero {a b : ℕ} (ω : Mat (a * b)) :
    statePow ω 0 = 1 := by
  letI : Subsingleton (Fin (a ^ 0 * b ^ 0)) := by
    simpa only [pow_zero, one_mul] using
      (inferInstance : Subsingleton (Fin 1))
  apply Matrix.ext
  intro p q
  have hpq : p = q := Subsingleton.elim _ _
  subst q
  change
    (∏ i : Fin 0, ω (pairDigit a b 0 p i) (pairDigit a b 0 p i)) =
      (1 : Mat (a ^ 0 * b ^ 0)) p p
  simp

/-- Normalize the dimensions before manipulating the successor indices. -/
private def distillation_succCast (a b n : ℕ) :
    Fin (a ^ (n + 1) * b ^ (n + 1)) ≃ Fin (a ^ n * a * (b ^ n * b)) where
  toFun p := ⟨p.val, by simpa only [pow_succ] using p.isLt⟩
  invFun p := ⟨p.val, by simpa only [pow_succ] using p.isLt⟩
  left_inv p := by
    apply Fin.ext
    rfl
  right_inv p := by
    apply Fin.ext
    rfl

private def distillation_succIndex (a b n : ℕ) :
    Fin (a ^ (n + 1) * b ^ (n + 1)) ≃ Fin (a ^ n * b ^ n * (a * b)) :=
  (distillation_succCast a b n).trans
    (shuffleIndex (a ^ n) (b ^ n) a b).symm

/-- The successor digit, expressed entirely with normalized product dimensions. -/
private def distillation_succDigit (a b n : ℕ)
    (p : Fin (a ^ n * a * (b ^ n * b))) (i : Fin (n + 1)) : Fin (a * b) :=
  finProdFinEquiv
    (Fin.snoc (α := fun _ => Fin a)
      (siteLetter a n (finProdFinEquiv.symm (finProdFinEquiv.symm p).1).1)
      (finProdFinEquiv.symm (finProdFinEquiv.symm p).1).2 i,
    Fin.snoc (α := fun _ => Fin b)
      (siteLetter b n (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).1)
      (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).2 i)

private theorem distillation_statePow_succ {a b : ℕ} (ω : Mat (a * b)) (n : ℕ) :
    statePow ω (n + 1) =
      (kronMat (statePow ω n) ω).submatrix
        (distillation_succIndex a b n) (distillation_succIndex a b n) := by
  classical
  apply Matrix.ext
  intro p q
  let c := distillation_succCast a b n
  change
    (∏ i : Fin (n + 1),
      ω (distillation_succDigit a b n (c p) i)
        (distillation_succDigit a b n (c q) i)) =
      kronMat (statePow ω n) ω
        ((shuffleIndex (a ^ n) (b ^ n) a b).symm (c p))
        ((shuffleIndex (a ^ n) (b ^ n) a b).symm (c q))
  generalize hcp : c p = p₀
  generalize hcq : c q = q₀
  obtain ⟨⟨x, y⟩, rfl⟩ :=
    (finProdFinEquiv :
      Fin (a ^ n * a) × Fin (b ^ n * b) ≃
        Fin (a ^ n * a * (b ^ n * b))).surjective p₀
  obtain ⟨⟨z, w⟩, rfl⟩ :=
    (finProdFinEquiv :
      Fin (a ^ n * a) × Fin (b ^ n * b) ≃
        Fin (a ^ n * a * (b ^ n * b))).surjective q₀
  obtain ⟨⟨x₀, x₁⟩, rfl⟩ :=
    (finProdFinEquiv :
      Fin (a ^ n) × Fin a ≃ Fin (a ^ n * a)).surjective x
  obtain ⟨⟨y₀, y₁⟩, rfl⟩ :=
    (finProdFinEquiv :
      Fin (b ^ n) × Fin b ≃ Fin (b ^ n * b)).surjective y
  obtain ⟨⟨z₀, z₁⟩, rfl⟩ :=
    (finProdFinEquiv :
      Fin (a ^ n) × Fin a ≃ Fin (a ^ n * a)).surjective z
  obtain ⟨⟨w₀, w₁⟩, rfl⟩ :=
    (finProdFinEquiv :
      Fin (b ^ n) × Fin b ≃ Fin (b ^ n * b)).surjective w
  simp only [distillation_shuffleIndex_symm_apply, kronMat_finProd]
  change _ =
    (∏ i : Fin n,
      ω (pairDigit a b n (finProdFinEquiv (x₀, y₀)) i)
        (pairDigit a b n (finProdFinEquiv (z₀, w₀)) i)) *
      ω (finProdFinEquiv (x₁, y₁)) (finProdFinEquiv (z₁, w₁))
  simp only [pairDigit, siteLetter_eq, Equiv.symm_apply_apply]
  simp [distillation_succDigit, siteLetter_eq, Fin.prod_univ_castSucc, Fin.snoc]

private theorem distillation_trace_submatrix_equiv
    {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).trace = A.trace := by
  classical
  change (∑ i, A (e i) (e i)) = ∑ i, A i i
  exact e.sum_comp (fun i => A i i)

theorem statePow_posSemidef {a b : ℕ} {ω : Mat (a * b)} (hω : ω.PosSemidef) (n : ℕ) :
    (statePow ω n).PosSemidef := by
  induction n with
  | zero =>
      rw [distillation_statePow_zero]
      change (1 : Mat 1).PosSemidef
      simpa only [Matrix.conjTranspose_one, Matrix.one_mul] using
        (posSemidef_conjTranspose_mul_self (1 : Mat 1))
  | succ n ih =>
      rw [distillation_statePow_succ]
      have hprod : (kronMat (statePow ω n) ω).PosSemidef := by
        exact (ih.kronecker hω).submatrix finProdFinEquiv.symm
      exact hprod.submatrix _

theorem statePow_trace {a b : ℕ} (ω : Mat (a * b)) (n : ℕ) : (statePow ω n).trace = ω.trace ^ n := by
  induction n with
  | zero =>
      rw [distillation_statePow_zero]
      change (1 : Mat 1).trace = ω.trace ^ 0
      simp [Matrix.trace, Matrix.diag]
  | succ n ih =>
      rw [distillation_statePow_succ, distillation_trace_submatrix_equiv,
        trace_kronMat, ih, pow_succ]

theorem localFilter_posSemidef {r a b : ℕ} (K : Matrix (Fin r) (Fin a) ℂ) {σ : Mat (a * b)}
    (hσ : σ.PosSemidef) : (localFilter K σ).PosSemidef := by
  simpa only [localFilter] using
    hσ.mul_mul_conjTranspose_same (kronRect K (1 : Mat b))

/-- The probabilities of the outcomes add up to the trace. -/
theorem sum_trace_localFilter {L r a b : ℕ} {K : Fin L → Matrix (Fin r) (Fin a) ℂ} (hK : IsInstrument K)
    (σ : Mat (a * b)) : ∑ l, (localFilter (K l) σ).trace = σ.trace := by
  classical
  have htotal :
      (∑ l, (kronRect (K l) (1 : Mat b))ᴴ * kronRect (K l) (1 : Mat b)) =
        (1 : Mat (a * b)) := by
    calc
      (∑ l, (kronRect (K l) (1 : Mat b))ᴴ * kronRect (K l) (1 : Mat b)) =
          ∑ l, kronRect ((K l)ᴴ * K l) (1 : Mat b) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul]
        simp
      _ = kronRect (∑ l, (K l)ᴴ * K l) (1 : Mat b) := by
        apply Matrix.ext
        intro p q
        simp only [Matrix.sum_apply, kronRect, Matrix.submatrix_apply,
          Matrix.kroneckerMap_apply, Finset.sum_mul]
      _ = 1 := by
        rw [show (∑ l, (K l)ᴴ * K l) = 1 from hK]
        exact QuantumChannel.kronRect_one
  calc
    (∑ l, (localFilter (K l) σ).trace) =
        ∑ l, (((kronRect (K l) (1 : Mat b))ᴴ *
          kronRect (K l) (1 : Mat b)) * σ).trace := by
      apply Finset.sum_congr rfl
      intro l _
      unfold localFilter
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = ((∑ l, (kronRect (K l) (1 : Mat b))ᴴ *
        kronRect (K l) (1 : Mat b)) * σ).trace := by
      rw [Finset.sum_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply]
      rw [Finset.sum_comm]
    _ = σ.trace := by
      rw [htotal, one_mul]

end DepolarizingCriterion
