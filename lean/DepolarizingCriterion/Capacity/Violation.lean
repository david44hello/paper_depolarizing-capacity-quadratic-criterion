-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.DistillationRate
public import DepolarizingCriterion.Capacity.GapObservables
public import DepolarizingCriterion.Capacity.InputPreparation

/-!
# One-way distillation at every strict CHSH violation (Section 4)

A CHSH value of at least `2 + δ` gives one-way distillable entanglement in both directions, at a rate that
depends on `δ` only and not on the state or on the dimensions.
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal

namespace DepolarizingCriterion

/-- The exchange of the two factors, on the indices. -/
def swapIndex (a b : ℕ) : Fin (b * a) ≃ Fin (a * b) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

theorem swapState_eq_submatrix {a b : ℕ} (ω : Mat (a * b)) :
    swapState ω = ω.submatrix (swapIndex a b) (swapIndex a b) := rfl

theorem trace_swapState_mul_kronMat {a b : ℕ} (ω : Mat (a * b)) (A : Mat a) (B : Mat b) :
    (swapState ω * kronMat B A).trace = (ω * kronMat A B).trace := by
  have hkron : kronMat B A = (kronMat A B).submatrix (swapIndex a b) (swapIndex a b) := by
    ext p q
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Matrix.submatrix_apply, swapIndex, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, kronMat_finProd]
    ring
  rw [swapState_eq_submatrix, hkron, Matrix.submatrix_mul_equiv]
  exact Equiv.sum_comp (swapIndex a b) fun i => (ω * kronMat A B) i i

theorem trace_swapState_mul_chshOp {a b : ℕ} (ω : Mat (a * b)) (A₀ A₁ : Mat a) (B₀ B₁ : Mat b) :
    (swapState ω * chshOp B₀ B₁ A₀ A₁).trace = (ω * chshOp A₀ A₁ B₀ B₁).trace := by
  unfold chshOp
  simp only [kronMat_add_left, kronMat_sub_left, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add,
    Matrix.trace_sub, trace_swapState_mul_kronMat]
  ring

/-- The exchange of the two parties does not change the CHSH value. -/
theorem chshScore_swapState {a b : ℕ} (ω : Mat (a * b)) : chshScore (swapState ω) = chshScore ω := by
  unfold chshScore
  congr 1
  ext r
  constructor
  · rintro ⟨B₀, B₁, A₀, A₁, hB₀, hB₁, hA₀, hA₁, rfl⟩
    exact ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, by rw [trace_swapState_mul_chshOp]⟩
  · rintro ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, rfl⟩
    exact ⟨B₀, B₁, A₀, A₁, hB₀, hB₁, hA₀, hA₁, by rw [trace_swapState_mul_chshOp]⟩

theorem swapState_isDensityMatrix {a b : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω) :
    IsDensityMatrix (swapState ω) := by
  refine ⟨by rw [swapState_eq_submatrix]; exact hω.1.submatrix _, ?_⟩
  rw [← hω.2, swapState_eq_submatrix]
  exact Equiv.sum_comp (swapIndex a b) fun i => ω i i

theorem SameEntries.symm {a b a' b' : ℕ} {𝒜 : QuantumChannel a b} {ℬ : QuantumChannel a' b'}
    (h : SameEntries 𝒜 ℬ) : SameEntries ℬ 𝒜 := by
  obtain ⟨e, f, hef⟩ := h
  refine ⟨e.symm, f.symm, fun i j p q => ?_⟩
  rw [← hef, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

theorem SameEntries.tensorPow {a b a' b' : ℕ} {𝒜 : QuantumChannel a b} {ℬ : QuantumChannel a' b'}
    (h : SameEntries 𝒜 ℬ) (M : ℕ) : SameEntries (𝒜.tensorPow M) (ℬ.tensorPow M) := by
  induction M with
  | zero => exact SameEntries.refl (QuantumChannel.id 1)
  | succ M ih => exact ih.tensor h

/-- `Fin (1 * a)` and `Fin a`. -/
def oneProdIndex (a : ℕ) : Fin (1 * a) ≃ Fin a :=
  finProdFinEquiv.symm.trans (Equiv.uniqueProd _ _)

theorem oneProdIndex_apply (a : ℕ) (i : Fin 1) (j : Fin a) :
    oneProdIndex a (finProdFinEquiv (i, j)) = j := by
  simp [oneProdIndex]

theorem sameEntries_tensorPow_one {a b : ℕ} (𝒜 : QuantumChannel a b) : SameEntries (𝒜.tensorPow 1) 𝒜 := by
  change SameEntries ((QuantumChannel.id 1).tensor 𝒜) 𝒜
  refine ⟨oneProdIndex _, oneProdIndex _, fun i j p q => ?_⟩
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨p, p'⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨q, q'⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [unitEntry_tensor, unitEntry_id_one]
  simp only [oneProdIndex_apply]
  exact (one_mul _).symm

/-- `M` copies of two copies are `2 M` copies. -/
theorem sameUpToNames_tensorPow_pair {a b : ℕ} (𝒜 : QuantumChannel a b) (M : ℕ) :
    SameUpToNames ((𝒜.tensor 𝒜).tensorPow M) (𝒜.tensorPow (2 * 1 * M)) := by
  have hone := (sameEntries_tensorPow_one 𝒜).symm
  exact (((hone.tensor hone).tensorPow M).trans (sameEntries_tensorPow_two_blocks 𝒜 1 M)).sameUpToNames

/-- There are a number `n` of copies and a number `I > 0`, both depending on `δ` only, such that for every
state with a CHSH value of at least `2 + δ` some measurement of Alice on `n` copies has average coherent
information at least `I`. No published result is assumed. -/
theorem exists_uniform_instrument {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (I : ℝ), 0 < n ∧ 0 < I ∧ ∀ {a b : ℕ} (ω : Mat (a * b)), IsDensityMatrix ω →
      2 + δ ≤ chshScore ω → ∃ (L : ℕ) (K : Fin L → Matrix (Fin 2) (Fin (a ^ n)) ℂ), IsInstrument K ∧
        I ≤ instrumentInfo (statePow ω n) K := by
  have hδ' : 0 < δ / 4 := by positivity
  obtain ⟨M, I₀, hM, hI₀, huniform⟩ := exists_uniform_coherentInfo (t₀ := 2 * (δ / 4))
    (C := 1 / (2 * (δ / 4))) (L := 4 / Real.sqrt (δ / 4)) (by positivity)
  set s : ℝ := 16 / δ + 1 with hs
  have hspos : 0 < 16 / δ := by positivity
  have hs₁ : 1 ≤ s := by rw [hs]; linarith
  refine ⟨2 * 1 * M, I₀ / (2 ^ (2 * 1 * M) * s ^ (2 * (2 * 1 * M))), by omega, by positivity, ?_⟩
  intro a b ω hω hscore
  obtain ⟨W, S, 𝒯, N, hW, hS, hbound, h𝒯, hN, hgap⟩ := exists_qubit_channel_of_chshScore hω hδ hscore
  have hunit : IsUnitVec (![1, 0] : Fin 2 → ℂ) := by
    unfold IsUnitVec normSq
    simp [Fin.sum_univ_two]
  obtain ⟨U, V, X, Y, τ, y, hpair, hy, hlow, hhigh⟩ :=
    exists_observablePair_of_gap 𝒯 hunit hN hδ' hgap
  obtain ⟨ψ, hψ, hIψ⟩ := huniform (𝒯.tensor 𝒯) U V X Y τ y hpair hy hlow hhigh
  obtain ⟨φ, hφ, hvalue⟩ := (sameUpToNames_tensorPow_pair 𝒯 M).exists_coherentInfo_eq ψ
  have hbound' : (((s ^ 2 : ℝ) : ℂ) • (1 : Mat a) - S * S).PosSemidef := by
    have hrest : (0 : ℂ) ≤ ((s ^ 2 - (16 / δ) ^ 2 : ℝ) : ℂ) := by
      have : (0 : ℝ) ≤ s ^ 2 - (16 / δ) ^ 2 := by rw [hs]; nlinarith
      exact_mod_cast this
    have h := ((Matrix.PosSemidef.one (n := Fin a)).smul hrest).add hbound
    convert h using 1
    rw [Complex.ofReal_sub, sub_smul]
    abel
  obtain ⟨L, K, hK, hinfo⟩ := exists_instrument_of_input hω hW hS hs₁ hbound' h𝒯 (2 * 1 * M)
    (ψ := φ) (hφ.trans hψ)
  refine ⟨L, K, hK, ?_⟩
  rw [hinfo, hvalue]
  exact div_le_div_of_nonneg_right hIψ (by positivity)

/-- **Theorem (one-way distillation at every strict CHSH violation), Section 4.** For
every `δ > 0` there is a number `f > 0`, independent of both dimensions, such that
`D_→(ω) ≥ f` and `D_←(ω) ≥ f` for every state `ω` with a CHSH value of at least `2 + δ`. -/
theorem distillation_of_chsh_violation {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℝ, 0 < f ∧ ∀ {a b : ℕ} (ω : Mat (a * b)), IsDensityMatrix ω → 2 + δ ≤ chshScore ω →
      ENNReal.ofReal f ≤ min (distillableTo ω) (distillableFrom ω) := by
  obtain ⟨n, I, hn, hI, hall⟩ := exists_uniform_instrument hδ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hto : ∀ {a b : ℕ} (ω : Mat (a * b)), IsDensityMatrix ω → 2 + δ ≤ chshScore ω →
      ENNReal.ofReal (I / n) ≤ distillableTo ω := by
    intro a b ω hω hscore
    obtain ⟨L, K, hK, hIK⟩ := hall ω hω hscore
    exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hIK hn'.le)).trans
      (le_distillableTo_of_instrument hω hn hK)
  refine ⟨I / n, div_pos hI hn', fun ω hω hscore => le_min (hto ω hω hscore) ?_⟩
  exact hto (swapState ω) (swapState_isDensityMatrix hω) (by rwa [chshScore_swapState])

end DepolarizingCriterion
