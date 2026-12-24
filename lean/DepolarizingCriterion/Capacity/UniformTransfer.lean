-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.Transfer
public import DepolarizingCriterion.Capacity.UniformLimits

/-!
# One number of copies for all channels

`exists_coherentInfo_pos_of_observables` finds, for one channel, a number of copies with positive coherent
information. Here the number of copies and the lower bound for the coherent information depend only on
bounds for the observables and on the gap `τ - y`, not on the channel and not on the dimensions.
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate NNReal BoundedContinuousFunction
open Filter Topology MeasureTheory ProbabilityTheory

namespace DepolarizingCriterion

/-- The data of Section 2.2 for one channel: an orthonormal pair of inputs and two Hermitian observables
with mean `0`, second moment `τ + y`, transition moments `√τ` and `-i √τ`, and norm at most `L`. -/
structure IsObservablePair {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) (U V : Fin dIn → ℂ)
    (X Y : Mat dOut) (τ y L : ℝ) : Prop where
  orthonormal : IsOrthonormalPair U V
  hermitian_fst : X.IsHermitian
  hermitian_snd : Y.IsHermitian
  bound_fst : (((L ^ 2 : ℝ) : ℂ) • (1 : Mat dOut) - X * X).PosSemidef
  bound_snd : (((L ^ 2 : ℝ) : ℂ) • (1 : Mat dOut) - Y * Y).PosSemidef
  mean_fst : (X * 𝒮.apply (ketBra U U)).trace = 0
  mean_snd : (Y * 𝒮.apply (ketBra U U)).trace = 0
  second_fst : (X * X * 𝒮.apply (ketBra U U)).trace = ((τ + y : ℝ) : ℂ)
  second_snd : (Y * Y * 𝒮.apply (ketBra U U)).trace = ((τ + y : ℝ) : ℂ)
  transition_fst : (X * 𝒮.apply (ketBra V U)).trace = (Real.sqrt τ : ℂ)
  transition_snd : (Y * 𝒮.apply (ketBra V U)).trace = -Complex.I * (Real.sqrt τ : ℂ)

/-- The eigenvalues of a Hermitian matrix with `X² ≤ L²` have absolute value at most `|L|`. -/
theorem abs_eigenvalues_le_of_sq_le {d : ℕ} {X : Mat d} (hX : X.IsHermitian) {L : ℝ}
    (hL : (((L ^ 2 : ℝ) : ℂ) • (1 : Mat d) - X * X).PosSemidef) (i : Fin d) :
    |hX.eigenvalues i| ≤ |L| := by
  have hW := eigenvectorUnitary_unitary hX
  have hXW := eq_conj_diagonal_eigenvalues hX
  set W : Mat d := (hX.eigenvectorUnitary : Mat d)
  set l := hX.eigenvalues
  have h := hL.conjTranspose_mul_mul_same W
  have heq : Wᴴ * (((L ^ 2 : ℝ) : ℂ) • (1 : Mat d) - X * X) * W =
      Matrix.diagonal fun i => ((L ^ 2 - l i ^ 2 : ℝ) : ℂ) := by
    have hXX : Wᴴ * (X * X) * W = Matrix.diagonal fun i => ((l i ^ 2 : ℝ) : ℂ) := by
      rw [hXW]
      calc Wᴴ * (W * Matrix.diagonal (fun i => (l i : ℂ)) * Wᴴ *
            (W * Matrix.diagonal (fun i => (l i : ℂ)) * Wᴴ)) * W
          = (Wᴴ * W) * Matrix.diagonal (fun i => (l i : ℂ)) * (Wᴴ * W) *
              Matrix.diagonal (fun i => (l i : ℂ)) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hW, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 1
            funext i
            push_cast
            ring
    rw [Matrix.mul_sub, Matrix.sub_mul, hXX, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW,
      Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    congr 1
    funext i
    push_cast
    ring
  rw [heq] at h
  have hi := h.diag_nonneg (i := i)
  rw [Matrix.diagonal_apply_eq] at hi
  have hi' : 0 ≤ L ^ 2 - l i ^ 2 := by exact_mod_cast hi
  exact sq_le_sq.mp (by linarith)

/-- The average of the effect for two product vectors along a sequence of channels. -/
theorem tendsto_effect_transitionWeight_uniform {dIn dOut : ℕ → ℕ}
    (𝒮 : ∀ j, QuantumChannel (dIn j) (dOut j)) {U V : ∀ j, Fin (dIn j) → ℂ}
    (hUV : ∀ j, IsOrthonormalPair (U j) (V j)) {W Y : ∀ j, Mat (dOut j)} (hW : ∀ j, (W j)ᴴ * W j = 1)
    (x : ∀ j, Fin (dOut j) → ℝ)
    (hY : ∀ j, Y j = W j * Matrix.diagonal (fun a => (x j a : ℂ)) * (W j)ᴴ) {L : ℝ}
    (hL : ∀ j a, |x j a| ≤ L) {τ w : ℕ → ℝ} {τ₀ w₀ s : ℝ} (hτ : Tendsto τ atTop (𝓝 τ₀))
    (hw : Tendsto w atTop (𝓝 w₀)) (hw₀ : 0 ≤ w₀) (hs : 0 ≤ s)
    (hmean : ∀ j, (Y j * (𝒮 j).apply (ketBra (U j) (U j))).trace = 0)
    (hsecond : ∀ j, (Y j * Y j * (𝒮 j).apply (ketBra (U j) (U j))).trace = (w j : ℂ))
    (hcross : ∀ j, (Y j * (𝒮 j).apply (ketBra (V j) (U j))).trace = -Complex.I * (Real.sqrt (τ j) : ℂ))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (ξ ζ : ℝ) :
    Tendsto (fun j => ∑ e, (Real.exp (-(s * sumOutcome (x j) (m j) e ^ 2 / 2)) : ℂ) *
      transitionWeight (𝒮 j) (U j) (V j) (W j) ξ ζ (m j) e) atTop
      (𝓝 ((phaseKernel s τ₀ w₀ ξ ζ : ℝ) : ℂ)) := by
  have hμ : Tendsto (fun j => -Complex.I * (Real.sqrt (τ j) : ℂ)) atTop
      (𝓝 (-Complex.I * (Real.sqrt τ₀ : ℂ))) :=
    (((Complex.continuous_ofReal.comp Real.continuous_sqrt).tendsto τ₀).comp hτ).const_mul _
  have hlimit := tendsto_gaussian_average
    (fun j => transitionWeight (𝒮 j) (U j) (V j) (W j) ξ ζ (m j)) (fun j => sumOutcome (x j) (m j))
    (fun j k => norm_sum_exp_mul_transitionWeight_le (𝒮 j) (hUV j) (hW j) (x j) ξ ζ k (m j))
    _ (tendsto_sum_exp_mul_transitionWeight_uniform 𝒮 hUV hW x hY hL hw hμ hmean hsecond hcross hm ξ ζ) hs
  have hvalue : ∫ g, Complex.exp (ξ * ζ - ((Real.sqrt s * g : ℝ) : ℂ) ^ 2 * w₀ / 2 +
      Complex.I * ((Real.sqrt s * g : ℝ) : ℂ) * (ξ * conj (-Complex.I * (Real.sqrt τ₀ : ℂ)) +
        ζ * (-Complex.I * (Real.sqrt τ₀ : ℂ)))) ∂(gaussianReal 0 1) =
      ((phaseKernel s τ₀ w₀ ξ ζ : ℝ) : ℂ) := by
    rw [phaseKernel, ← integral_exp_quadratic hs hw₀ (ξ * ζ) (Real.sqrt τ₀ * (ζ - ξ))]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    push_cast
    linear_combination ((Real.sqrt s : ℂ) * g * (Real.sqrt τ₀ : ℂ) * (ξ - ζ)) * Complex.I_sq
  rw [← hvalue]
  exact hlimit

/-- The average of the effect `exp(-s y² / 2)` along a sequence of channels. -/
theorem tendsto_effect_combinedWeight_uniform {dIn dOut : ℕ → ℕ}
    (𝒮 : ∀ j, QuantumChannel (dIn j) (dOut j)) {U V : ∀ j, Fin (dIn j) → ℂ}
    (hUV : ∀ j, IsOrthonormalPair (U j) (V j)) {W Y : ∀ j, Mat (dOut j)} (hW : ∀ j, (W j)ᴴ * W j = 1)
    (x : ∀ j, Fin (dOut j) → ℝ)
    (hY : ∀ j, Y j = W j * Matrix.diagonal (fun a => (x j a : ℂ)) * (W j)ᴴ) {L : ℝ}
    (hL : ∀ j a, |x j a| ≤ L) {τ w : ℕ → ℝ} {τ₀ w₀ s : ℝ} (hτ : Tendsto τ atTop (𝓝 τ₀))
    (hw : Tendsto w atTop (𝓝 w₀)) (hw₀ : 0 ≤ w₀) (hs : 0 ≤ s)
    (hmean : ∀ j, (Y j * (𝒮 j).apply (ketBra (U j) (U j))).trace = 0)
    (hsecond : ∀ j, (Y j * Y j * (𝒮 j).apply (ketBra (U j) (U j))).trace = (w j : ℂ))
    (hcross : ∀ j, (Y j * (𝒮 j).apply (ketBra (V j) (U j))).trace = -Complex.I * (Real.sqrt (τ j) : ℂ))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {N : ℕ} (c ξ : Fin N → ℝ) (σ σ' : ℝ) :
    Tendsto (fun j => ∑ e, Real.exp (-(s * sumOutcome (x j) (m j) e ^ 2 / 2)) *
      (combinedWeight (𝒮 j) (U j) (V j) (W j) c ξ σ σ' (m j) e).re) atTop
      (𝓝 (∑ i, ∑ k, c i * c k * phaseKernel s τ₀ w₀ (σ' * ξ k) (σ * ξ i))) := by
  have hcomplex : Tendsto (fun j => ∑ e, (Real.exp (-(s * sumOutcome (x j) (m j) e ^ 2 / 2)) : ℂ) *
      combinedWeight (𝒮 j) (U j) (V j) (W j) c ξ σ σ' (m j) e) atTop
      (𝓝 (∑ i, ∑ k, ((c i : ℂ) * c k) * ((phaseKernel s τ₀ w₀ (σ' * ξ k) (σ * ξ i) : ℝ) : ℂ))) := by
    simp only [sum_mul_combinedWeight]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
      (tendsto_effect_transitionWeight_uniform 𝒮 hUV hW x hY hL hτ hw hw₀ hs hmean hsecond hcross hm
        _ _).const_mul _
  have hreal := (Complex.continuous_re.tendsto _).comp hcomplex
  have hvalue : (∑ i, ∑ k, ((c i : ℂ) * c k) *
      ((phaseKernel s τ₀ w₀ (σ' * ξ k) (σ * ξ i) : ℝ) : ℂ)).re =
      ∑ i, ∑ k, c i * c k * phaseKernel s τ₀ w₀ (σ' * ξ k) (σ * ξ i) := by
    rw [← Complex.ofReal_re (∑ i, ∑ k, c i * c k * phaseKernel s τ₀ w₀ (σ' * ξ k) (σ * ξ i))]
    push_cast
    rfl
  rw [hvalue] at hreal
  refine hreal.congr fun j => ?_
  simp only [Function.comp_apply, Complex.re_sum, Complex.re_ofReal_mul]

/-- The expected loss of the guess along a sequence of channels. -/
theorem tendsto_loss_combinedWeight_uniform {dIn dOut : ℕ → ℕ}
    (𝒮 : ∀ j, QuantumChannel (dIn j) (dOut j)) {U V : ∀ j, Fin (dIn j) → ℂ}
    (hUV : ∀ j, IsOrthonormalPair (U j) (V j)) {W X : ∀ j, Mat (dOut j)} (hW : ∀ j, (W j)ᴴ * W j = 1)
    (x : ∀ j, Fin (dOut j) → ℝ)
    (hX : ∀ j, X j = W j * Matrix.diagonal (fun a => (x j a : ℂ)) * (W j)ᴴ) {L : ℝ}
    (hL : ∀ j a, |x j a| ≤ L) {τ y : ℕ → ℝ} {τ₀ y₀ : ℝ} (hτpos : ∀ j, 0 < τ j) (hτ₀ : 0 < τ₀)
    (hτ : Tendsto τ atTop (𝓝 τ₀)) (hy : Tendsto y atTop (𝓝 y₀)) (u : ℝ≥0) (hu : (u : ℝ) = y₀ / τ₀)
    (hmean : ∀ j, (X j * (𝒮 j).apply (ketBra (U j) (U j))).trace = 0)
    (hsecond : ∀ j, (X j * X j * (𝒮 j).apply (ketBra (U j) (U j))).trace = ((τ j + y j : ℝ) : ℂ))
    (hcross : ∀ j, (X j * (𝒮 j).apply (ketBra (V j) (U j))).trace = (Real.sqrt (τ j) : ℂ))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (a : ℝ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {N : ℕ}
    (c ξ : Fin N → ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    Tendsto (fun j => ∑ e, (combinedWeight (𝒮 j) (U j) (V j) (W j) c ξ σ σ (m j) e).re *
      -Real.log (guess a r (σ * (sumOutcome (x j) (m j) e / Real.sqrt (τ j))))) atTop
      (𝓝 (∫ z, meanLoss a r u z * (∑ i, c i * expWave (ξ i) z) ^ 2 ∂(gaussianReal 0 1))) := by
  have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hrootpos : ∀ j, 0 < Real.sqrt (τ j) := fun j => Real.sqrt_pos.mpr (hτpos j)
  let ρ : ℕ → ℝ := fun j => (Real.sqrt (τ j))⁻¹
  have hρ : ∀ j, 0 ≤ ρ j := fun j => (inv_pos.mpr (hrootpos j)).le
  have hρlim : Tendsto ρ atTop (𝓝 (Real.sqrt τ₀)⁻¹) :=
    ((Real.continuous_sqrt.tendsto τ₀).comp hτ).inv₀ (Real.sqrt_pos.mpr hτ₀).ne'
  obtain ⟨K, hK⟩ := hρlim.bddAbove_range
  have hK' : ∀ j, ρ j ≤ K := fun j => hK ⟨j, rfl⟩
  -- the rescaled observables
  let x' : ∀ j, Fin (dOut j) → ℝ := fun j b => x j b * ρ j
  let X' : ∀ j, Mat (dOut j) := fun j => (ρ j : ℂ) • X j
  have hX' : ∀ j, X' j = W j * Matrix.diagonal (fun b => (x' j b : ℂ)) * (W j)ᴴ := by
    intro j
    have hdiag : Matrix.diagonal (fun b => (x' j b : ℂ)) =
        (ρ j : ℂ) • Matrix.diagonal (fun b => (x j b : ℂ)) := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, x']
        push_cast
        ring
      · simp [hpq]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, ← hX j]
  have hL' : ∀ j b, |x' j b| ≤ |L| * K := by
    intro j b
    rw [abs_mul, abs_of_nonneg (hρ j)]
    exact mul_le_mul ((hL j b).trans (le_abs_self L)) (hK' j) (hρ j) (abs_nonneg L)
  have hρsq : ∀ j, (ρ j : ℂ) * ρ j * τ j = 1 := by
    intro j
    have h : ρ j * ρ j * τ j = 1 := by
      simp only [ρ]
      rw [← mul_inv, Real.mul_self_sqrt (hτpos j).le, inv_mul_cancel₀ (hτpos j).ne']
    exact_mod_cast h
  have hw : Tendsto (fun j => ρ j * ρ j * (τ j + y j)) atTop (𝓝 (1 + u)) := by
    have h := (hρlim.mul hρlim).mul (hτ.add hy)
    have hval : (Real.sqrt τ₀)⁻¹ * (Real.sqrt τ₀)⁻¹ * (τ₀ + y₀) = 1 + u := by
      rw [hu, ← mul_inv, Real.mul_self_sqrt hτ₀.le]
      field_simp
    rwa [hval] at h
  have hmean' : ∀ j, (X' j * (𝒮 j).apply (ketBra (U j) (U j))).trace = 0 := by
    intro j
    rw [Matrix.smul_mul, Matrix.trace_smul, hmean j, smul_zero]
  have hsecond' : ∀ j, (X' j * X' j * (𝒮 j).apply (ketBra (U j) (U j))).trace =
      ((ρ j * ρ j * (τ j + y j) : ℝ) : ℂ) := by
    intro j
    change ((ρ j : ℂ) • X j * (ρ j : ℂ) • X j * (𝒮 j).apply (ketBra (U j) (U j))).trace = _
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_smul, hsecond j, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hcross' : ∀ j, (X' j * (𝒮 j).apply (ketBra (V j) (U j))).trace = 1 := by
    intro j
    rw [Matrix.smul_mul, Matrix.trace_smul, hcross j, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (hrootpos j).ne', Complex.ofReal_one]
  have houtcome : ∀ j e, sumOutcome (x' j) (m j) e = sumOutcome (x j) (m j) e / Real.sqrt (τ j) := by
    intro j e
    unfold sumOutcome
    simp only [x', ρ]
    rw [← Finset.sum_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hfourier : ∀ t : ℝ, Tendsto (fun j => ∑ e,
      (((combinedWeight (𝒮 j) (U j) (V j) (W j) c ξ σ σ (m j) e).re : ℝ) : ℂ) *
        Complex.exp (Complex.I * t *
          ((σ * (sumOutcome (x j) (m j) e / Real.sqrt (τ j)) : ℝ) : ℂ))) atTop
      (𝓝 (∑ i, ∑ k, (c i : ℂ) * c k *
        Complex.exp (ξ i * ξ k - t ^ 2 * (1 + u) / 2 + Complex.I * t * (ξ i + ξ k)))) := by
    intro t
    have hterm : ∀ i k, Tendsto (fun j => ∑ e,
        Complex.exp (Complex.I * ((t * σ : ℝ) : ℂ) * sumOutcome (x' j) (m j) e) *
          transitionWeight (𝒮 j) (U j) (V j) (W j) (σ * ξ k) (σ * ξ i) (m j) e) atTop
        (𝓝 (Complex.exp (ξ i * ξ k - t ^ 2 * (1 + u) / 2 + Complex.I * t * (ξ i + ξ k)))) := by
      intro i k
      have h := tendsto_sum_exp_mul_transitionWeight_uniform 𝒮 hUV hW x' hX' hL' hw
        (tendsto_const_nhds (x := (1 : ℂ))) hmean' hsecond' hcross' hm (σ * ξ k) (σ * ξ i) (t * σ)
      convert h using 3
      rw [map_one]
      push_cast
      linear_combination (-(ξ i * ξ k : ℂ) + (t : ℂ) ^ 2 * (1 + u) / 2 -
        Complex.I * t * (ξ i + ξ k)) * hσ'
    have hsum : Tendsto (fun j => ∑ i, ∑ k, ((c i : ℂ) * c k) * ∑ e,
        Complex.exp (Complex.I * ((t * σ : ℝ) : ℂ) * sumOutcome (x' j) (m j) e) *
          transitionWeight (𝒮 j) (U j) (V j) (W j) (σ * ξ k) (σ * ξ i) (m j) e) atTop
        (𝓝 (∑ i, ∑ k, ((c i : ℂ) * c k) *
          Complex.exp (ξ i * ξ k - t ^ 2 * (1 + u) / 2 + Complex.I * t * (ξ i + ξ k)))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => (hterm i k).const_mul _
    refine hsum.congr fun j => ?_
    rw [← sum_mul_combinedWeight]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hreal : (((combinedWeight (𝒮 j) (U j) (V j) (W j) c ξ σ σ (m j) e).re : ℝ) : ℂ) =
        combinedWeight (𝒮 j) (U j) (V j) (W j) c ξ σ σ (m j) e :=
      (Complex.eq_re_of_ofReal_le (r := 0)
        (by simpa using combinedWeight_self_nonneg (𝒮 j) (U j) (V j) (W j) c ξ σ (m j) e)).symm
    rw [hreal, mul_comm, houtcome]
    congr 2
    push_cast
    ring
  have hnonneg : ∀ (j : ℕ) (e : Fin (dOut j ^ m j)),
      0 ≤ (combinedWeight (𝒮 j) (U j) (V j) (W j) c ξ σ σ (m j) e).re := fun j e =>
    (Complex.nonneg_iff.mp (combinedWeight_self_nonneg (𝒮 j) (U j) (V j) (W j) c ξ σ (m j) e)).1
  exact tendsto_sum_of_fourier
    (fun j e => (combinedWeight (𝒮 j) (U j) (V j) (W j) c ξ σ σ (m j) e).re)
    (fun j e => σ * (sumOutcome (x j) (m j) e / Real.sqrt (τ j))) hnonneg c ξ u hfourier
    (guessLoss a hr₀ hr₁)

theorem normSq_productVec_le {d : ℕ} {U V : Fin d → ℂ} (hUV : IsOrthonormalPair U V) (ξ : ℝ) (M : ℕ) :
    normSq (productVec U V ξ M) ≤ Real.exp (ξ ^ 2) := by
  have hvalue : normSq (productVec U V ξ M) = (1 + (ξ / Real.sqrt M) ^ 2) ^ M := by
    have h := vecTensorPow_innerC (U + ((ξ / Real.sqrt M : ℝ) : ℂ) • V)
      (U + ((ξ / Real.sqrt M : ℝ) : ℂ) • V) M
    rw [innerC_self_eq_normSq, innerC_self_eq_normSq, normSq_add_smul hUV] at h
    exact_mod_cast h
  rw [hvalue]
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simpa using Real.one_le_exp (sq_nonneg ξ)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_pow, Real.sq_sqrt hMr.le]
  calc (1 + ξ ^ 2 / M) ^ M ≤ Real.exp (ξ ^ 2 / M) ^ M := by
        refine pow_le_pow_left₀ (by positivity) ?_ M
        linarith [Real.add_one_le_exp (ξ ^ 2 / (M : ℝ))]
    _ = Real.exp (ξ ^ 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

theorem normSq_combinedInput_le {d : ℕ} {U V : Fin d → ℂ} (hUV : IsOrthonormalPair U V) {N : ℕ}
    (c ξ : Fin N → ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (M : ℕ) :
    normSq (combinedInput U V c ξ σ M) ≤ (∑ i, |c i| * Real.exp (ξ i ^ 2 / 2)) ^ 2 := by
  let T := (WithLp.linearEquiv 2 ℂ (Fin (d ^ M) → ℂ)).symm
  have hT : ∀ u : Fin (d ^ M) → ℂ, ‖T u‖ ^ 2 = normSq u := by
    intro u
    rw [EuclideanSpace.norm_sq_eq]
    unfold normSq
    exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_norm_sq _).symm
  have hsum : T (combinedInput U V c ξ σ M) = ∑ i, (c i : ℂ) • T (productVec U V (σ * ξ i) M) := by
    unfold combinedInput
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hterm : ∀ i, ‖T (productVec U V (σ * ξ i) M)‖ ≤ Real.exp (ξ i ^ 2 / 2) := by
    intro i
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [hT, ← Real.exp_nat_mul]
    refine (normSq_productVec_le hUV _ M).trans (le_of_eq ?_)
    congr 1
    push_cast
    linear_combination (ξ i ^ 2) * hσ
  rw [← hT, hsum]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) 2
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hterm i) (abs_nonneg _)

/-- The input vectors stay bounded. -/
theorem normSq_signedInput_le {d : ℕ} {U V : Fin d → ℂ} (hUV : IsOrthonormalPair U V) {N : ℕ}
    (c ξ : Fin N → ℝ) (M : ℕ) :
    normSq (signedInput U V c ξ M) ≤ 2 * (∑ i, |c i| * Real.exp (ξ i ^ 2 / 2)) ^ 2 := by
  have hsplit : normSq (signedInput U V c ξ M) =
      normSq (combinedInput U V c ξ 1 M) + normSq (combinedInput U V c ξ (-1) M) := by
    unfold normSq
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
    congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
    · unfold signedInput
      simp only [Equiv.symm_apply_apply, if_true]
    · unfold signedInput
      simp only [Equiv.symm_apply_apply, one_ne_zero, if_false]
  rw [hsplit]
  linarith [normSq_combinedInput_le hUV c ξ (σ := 1) (by norm_num) M,
    normSq_combinedInput_le hUV c ξ (σ := -1) (by norm_num) M]

/-- For one channel: the phase term minus the loss is at most the coherent information, up to the factor
`log 2`. -/
theorem total_le_coherentInfo {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) (U V : Fin dIn → ℂ)
    {X Y : Mat dOut} (hXH : X.IsHermitian) (hYH : Y.IsHermitian) (τ : ℝ) {s a r : ℝ} (hs : 0 ≤ s)
    (hr₀ : 0 < r) (hr₁ : r < 1) {N : ℕ} (c ξ : Fin N → ℝ) (M : ℕ) :
    2 * (∑ e, Real.exp (-(s * sumOutcome hYH.eigenvalues M e ^ 2 / 2)) *
        (combinedWeight 𝒮 U V (hYH.eigenvectorUnitary : Mat dOut) c ξ 1 (-1) M e).re) -
      (Real.cosh 1 - 1) * (∑ e, Real.exp (-(s * sumOutcome hYH.eigenvalues M e ^ 2 / 2)) *
        (combinedWeight 𝒮 U V (hYH.eigenvectorUnitary : Mat dOut) c ξ 1 1 M e).re) -
      (Real.cosh 1 - 1) * (∑ e, Real.exp (-(s * sumOutcome hYH.eigenvalues M e ^ 2 / 2)) *
        (combinedWeight 𝒮 U V (hYH.eigenvectorUnitary : Mat dOut) c ξ (-1) (-1) M e).re) -
      ((∑ e, (combinedWeight 𝒮 U V (hXH.eigenvectorUnitary : Mat dOut) c ξ 1 1 M e).re *
          -Real.log (guess a r (1 * (sumOutcome hXH.eigenvalues M e / Real.sqrt τ)))) +
        ∑ e, (combinedWeight 𝒮 U V (hXH.eigenvectorUnitary : Mat dOut) c ξ (-1) (-1) M e).re *
          -Real.log (guess a r (-1 * (sumOutcome hXH.eigenvalues M e / Real.sqrt τ)))) ≤
      Real.log 2 * coherentInfo (referenceOutput (𝒮.tensorPow M) (signedInput U V c ξ M)) := by
  have hW₁ := eigenvectorUnitary_unitary hXH
  have hW₂ := eigenvectorUnitary_unitary hYH
  set W₁ : Mat dOut := (hXH.eigenvectorUnitary : Mat dOut) with hW₁def
  set W₂ : Mat dOut := (hYH.eigenvectorUnitary : Mat dOut) with hW₂def
  set κ : ℝ := Real.cosh 1 - 1 with hκ
  -- the inequality for the block matrix
  set G := labelledOutput (𝒮.tensorPow M) (signedInput U V c ξ M) with hG
  have hblock : ∀ i j : Fin 2, qubitBlock G i j = (𝒮.tensorPow M).apply
      (ketBra (combinedInput U V c ξ (if i = 0 then 1 else -1) M)
        (combinedInput U V c ξ (if j = 0 then 1 else -1) M)) := by
    intro i j
    rw [← labelPart_signedInput, ← labelPart_signedInput]
    rfl
  have h₀₀ := hblock 0 0
  have h₀₁ := hblock 0 1
  have h₁₁ := hblock 1 1
  simp only [ite_true, one_ne_zero, ite_false] at h₀₀ h₀₁ h₁₁
  have hbound := block_entropy_bound (labelledOutput_posSemidef (𝒮.tensorPow M) (signedInput U V c ξ M))
    (matTensorPow_unitary hW₁ M) (matTensorPow_unitary hW₂ M)
    (fun e => guess a r (sumOutcome hXH.eigenvalues M e / Real.sqrt τ))
    (fun e => Real.exp (-(s * sumOutcome hYH.eigenvalues M e ^ 2 / 2)))
    (fun e => ⟨by linarith [(guess_mem_Ioo (a := a) hr₀ hr₁ (sumOutcome hXH.eigenvalues M e / Real.sqrt τ)).1],
      (guess_mem_Ioo (a := a) hr₀ hr₁ _).2⟩)
    (fun e => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
      have : 0 ≤ s * sumOutcome hYH.eigenvalues M e ^ 2 / 2 := by positivity
      linarith)⟩)
  rw [← hG] at hbound
  have hphase_eq : ∑ e, Real.exp (-(s * sumOutcome hYH.eigenvalues M e ^ 2 / 2)) *
      (2 * (((matTensorPow W₂ M)ᴴ * qubitBlock G 0 1 * matTensorPow W₂ M) e e).re -
        (Real.cosh 1 - 1) * (((matTensorPow W₂ M)ᴴ * (qubitBlock G 0 0 + qubitBlock G 1 1) *
          matTensorPow W₂ M) e e).re) =
      2 * (∑ e, Real.exp (-(s * sumOutcome hYH.eigenvalues M e ^ 2 / 2)) *
          (combinedWeight 𝒮 U V W₂ c ξ 1 (-1) M e).re) -
        κ * (∑ e, Real.exp (-(s * sumOutcome hYH.eigenvalues M e ^ 2 / 2)) *
          (combinedWeight 𝒮 U V W₂ c ξ 1 1 M e).re) -
        κ * (∑ e, Real.exp (-(s * sumOutcome hYH.eigenvalues M e ^ 2 / 2)) *
          (combinedWeight 𝒮 U V W₂ c ξ (-1) (-1) M e).re) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [h₀₀, h₀₁, h₁₁, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re]
    unfold combinedWeight
    ring
  have hloss_eq : ∑ e, ((((matTensorPow W₁ M)ᴴ * qubitBlock G 0 0 * matTensorPow W₁ M) e e).re *
        (-Real.log (guess a r (sumOutcome hXH.eigenvalues M e / Real.sqrt τ))) +
      (((matTensorPow W₁ M)ᴴ * qubitBlock G 1 1 * matTensorPow W₁ M) e e).re *
        (-Real.log (1 - guess a r (sumOutcome hXH.eigenvalues M e / Real.sqrt τ)))) =
      (∑ e, (combinedWeight 𝒮 U V W₁ c ξ 1 1 M e).re *
        -Real.log (guess a r (1 * (sumOutcome hXH.eigenvalues M e / Real.sqrt τ)))) +
      ∑ e, (combinedWeight 𝒮 U V W₁ c ξ (-1) (-1) M e).re *
        -Real.log (guess a r (-1 * (sumOutcome hXH.eigenvalues M e / Real.sqrt τ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [h₀₀, h₁₁, one_sub_guess, one_mul, neg_one_mul]
    rfl
  rw [hphase_eq, hloss_eq] at hbound
  rw [coherentInfo_referenceOutput, ← hG, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  exact hbound

/-- Normalization keeps a lower bound for the coherent information. -/
theorem exists_isUnitVec_coherentInfo_ge {r dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (ψ : Fin (r * dIn) → ℂ) {I B : ℝ} (hI : 0 < I) (hB : normSq ψ ≤ B)
    (hψ : I ≤ coherentInfo (referenceOutput 𝒯 ψ)) :
    ∃ φ : Fin (r * dIn) → ℂ, IsUnitVec φ ∧ I / (B + 1) ≤ coherentInfo (referenceOutput 𝒯 φ) := by
  have hscale : ∀ t : ℝ, coherentInfo (referenceOutput 𝒯 ((t : ℂ) • ψ)) =
      t ^ 2 * coherentInfo (referenceOutput 𝒯 ψ) := fun t => by
    rw [referenceOutput_smul, coherentInfo_smul (referenceOutput_posSemidef 𝒯 ψ).1]
  have hpos : 0 < normSq ψ := by
    refine lt_of_le_of_ne (normSq_nonneg ψ) fun hzero => ?_
    have hψ0 : ψ = 0 := (normSq_eq_zero_iff ψ).mp hzero.symm
    have h := hscale 0
    rw [hψ0, smul_zero, ← hψ0] at h
    rw [h] at hψ
    simp at hψ
    linarith
  have hroot : 0 < Real.sqrt (normSq ψ) := Real.sqrt_pos.mpr hpos
  refine ⟨(((Real.sqrt (normSq ψ))⁻¹ : ℝ) : ℂ) • ψ, ?_, ?_⟩
  · unfold IsUnitVec
    have hnorm : normSq ((((Real.sqrt (normSq ψ))⁻¹ : ℝ) : ℂ) • ψ) =
        (Real.sqrt (normSq ψ))⁻¹ * (Real.sqrt (normSq ψ))⁻¹ * normSq ψ := by
      unfold normSq
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
    rw [hnorm, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [hscale, inv_pow, Real.sq_sqrt hpos.le, inv_mul_eq_div]
    exact div_le_div₀ (hI.le.trans hψ) hψ hpos (by linarith)

/-- Along a sequence of channels with converging moments the coherent information stays away from zero. -/
theorem exists_coherentInfo_ge_of_sequence {dIn dOut : ℕ → ℕ} (𝒮 : ∀ j, QuantumChannel (dIn j) (dOut j))
    {U V : ∀ j, Fin (dIn j) → ℂ} {X Y : ∀ j, Mat (dOut j)} {τ y : ℕ → ℝ} {L τ₀ y₀ : ℝ}
    (hpair : ∀ j, IsObservablePair (𝒮 j) (U j) (V j) (X j) (Y j) (τ j) (y j) L) (hτpos : ∀ j, 0 < τ j)
    (hy₀ : 0 ≤ y₀) (hgap : y₀ < τ₀) (hτ : Tendsto τ atTop (𝓝 τ₀)) (hy : Tendsto y atTop (𝓝 y₀))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    ∃ I : ℝ, 0 < I ∧ ∀ᶠ j in atTop, ∃ ψ : Fin (2 * dIn j ^ m j) → ℂ, IsUnitVec ψ ∧
      I ≤ coherentInfo (referenceOutput ((𝒮 j).tensorPow (m j)) ψ) := by
  have hτ₀ : 0 < τ₀ := hy₀.trans_lt hgap
  have hw₀ : 0 ≤ τ₀ + y₀ := by linarith
  set u : ℝ≥0 := ⟨y₀ / τ₀, div_nonneg hy₀ hτ₀.le⟩ with hudef
  have hu : (u : ℝ) = y₀ / τ₀ := rfl
  obtain ⟨s, a, r, N, c, ξ, hs, hr₀, hr₁, hgood⟩ := exists_good_combination hy₀ hgap u hu
  set κ : ℝ := Real.cosh 1 - 1 with hκ
  set Λ : ℝ := ∫ x, meanLoss a r u x * (∑ i, c i * expWave (ξ i) x) ^ 2 ∂(gaussianReal 0 1) with hΛ
  have hphase := tendsto_effect_combinedWeight_uniform 𝒮 (fun j => (hpair j).orthonormal)
    (fun j => eigenvectorUnitary_unitary (hpair j).hermitian_snd)
    (fun j => (hpair j).hermitian_snd.eigenvalues)
    (fun j => eq_conj_diagonal_eigenvalues (hpair j).hermitian_snd)
    (fun j b => abs_eigenvalues_le_of_sq_le (hpair j).hermitian_snd (hpair j).bound_snd b) hτ (hτ.add hy)
    hw₀ hs (fun j => (hpair j).mean_snd) (fun j => (hpair j).second_snd)
    (fun j => (hpair j).transition_snd) hm c ξ
  have hloss := fun {σ : ℝ} (hσ : σ ^ 2 = 1) => tendsto_loss_combinedWeight_uniform 𝒮
    (fun j => (hpair j).orthonormal) (fun j => eigenvectorUnitary_unitary (hpair j).hermitian_fst)
    (fun j => (hpair j).hermitian_fst.eigenvalues)
    (fun j => eq_conj_diagonal_eigenvalues (hpair j).hermitian_fst)
    (fun j b => abs_eigenvalues_le_of_sq_le (hpair j).hermitian_fst (hpair j).bound_fst b) hτpos hτ₀ hτ hy
    u hu (fun j => (hpair j).mean_fst) (fun j => (hpair j).second_fst)
    (fun j => (hpair j).transition_fst) hm a hr₀ hr₁ c ξ hσ
  have htotal := ((((hphase 1 (-1)).const_mul 2).sub ((hphase 1 1).const_mul κ)).sub
    ((hphase (-1) (-1)).const_mul κ)).sub
      ((hloss (σ := 1) (by norm_num)).add (hloss (σ := -1) (by norm_num)))
  have hsymm : ∀ p q : ℝ, phaseKernel s τ₀ (τ₀ + y₀) (-1 * p) (-1 * q) = phaseKernel s τ₀ (τ₀ + y₀) p q := by
    intro p q
    unfold phaseKernel
    congr 2
    ring
  have hpositive : 0 < 2 * (∑ i, ∑ j, c i * c j * phaseKernel s τ₀ (τ₀ + y₀) (-1 * ξ j) (1 * ξ i)) -
      κ * (∑ i, ∑ j, c i * c j * phaseKernel s τ₀ (τ₀ + y₀) (1 * ξ j) (1 * ξ i)) -
      κ * (∑ i, ∑ j, c i * c j * phaseKernel s τ₀ (τ₀ + y₀) (-1 * ξ j) (-1 * ξ i)) - (Λ + Λ) := by
    have hsplit : ∑ i, ∑ j, c i * c j * (phaseKernel s τ₀ (τ₀ + y₀) (-ξ j) (ξ i) -
        κ * phaseKernel s τ₀ (τ₀ + y₀) (ξ j) (ξ i)) =
        (∑ i, ∑ j, c i * c j * phaseKernel s τ₀ (τ₀ + y₀) (-ξ j) (ξ i)) -
          κ * ∑ i, ∑ j, c i * c j * phaseKernel s τ₀ (τ₀ + y₀) (ξ j) (ξ i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit] at hgood
    simp only [hsymm]
    simp only [one_mul, neg_one_mul] at hgood ⊢
    linarith
  set G : ℝ := 2 * (∑ i, ∑ j, c i * c j * phaseKernel s τ₀ (τ₀ + y₀) (-1 * ξ j) (1 * ξ i)) -
      κ * (∑ i, ∑ j, c i * c j * phaseKernel s τ₀ (τ₀ + y₀) (1 * ξ j) (1 * ξ i)) -
      κ * (∑ i, ∑ j, c i * c j * phaseKernel s τ₀ (τ₀ + y₀) (-1 * ξ j) (-1 * ξ i)) - (Λ + Λ) with hG
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B : ℝ := 2 * (∑ i, |c i| * Real.exp (ξ i ^ 2 / 2)) ^ 2 with hB
  have hB₀ : 0 ≤ B := by positivity
  have hI₁ : 0 < G / 2 / Real.log 2 := by positivity
  refine ⟨G / 2 / Real.log 2 / (B + 1), by positivity, ?_⟩
  filter_upwards [htotal.eventually (lt_mem_nhds (half_lt_self hpositive))] with j hj
  have hle := total_le_coherentInfo (𝒮 j) (U j) (V j) (hpair j).hermitian_fst (hpair j).hermitian_snd
    (τ j) (a := a) hs hr₀ hr₁ c ξ (m j)
  refine exists_isUnitVec_coherentInfo_ge ((𝒮 j).tensorPow (m j)) (signedInput (U j) (V j) c ξ (m j)) hI₁
    (normSq_signedInput_le (hpair j).orthonormal c ξ (m j)) ?_
  rw [div_le_iff₀ hlog, mul_comm]
  exact hj.le.trans hle

/-- **One number of copies for all channels.** For given bounds `t₀ > 0`, `C` and `L` there are a number
`M` of copies and a number `I > 0` such that every channel with an observable pair with `0 ≤ y`,
`t₀ ≤ τ - y`, `τ ≤ C` and norm at most `L` has coherent information at least `I` on `M` copies. -/
theorem exists_uniform_coherentInfo {t₀ C L : ℝ} (ht₀ : 0 < t₀) :
    ∃ (M : ℕ) (I : ℝ), 0 < M ∧ 0 < I ∧ ∀ {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut)
      (U V : Fin dIn → ℂ) (X Y : Mat dOut) (τ y : ℝ), IsObservablePair 𝒮 U V X Y τ y L → 0 ≤ y →
        t₀ ≤ τ - y → τ ≤ C → ∃ ψ : Fin (2 * dIn ^ M) → ℂ, IsUnitVec ψ ∧
          I ≤ coherentInfo (referenceOutput (𝒮.tensorPow M) ψ) := by
  by_contra hcon
  have hbad : ∀ j : ℕ, ∃ (dIn dOut : ℕ) (𝒮 : QuantumChannel dIn dOut) (U V : Fin dIn → ℂ)
      (X Y : Mat dOut) (τ y : ℝ), IsObservablePair 𝒮 U V X Y τ y L ∧ 0 ≤ y ∧ t₀ ≤ τ - y ∧ τ ≤ C ∧
        ∀ ψ : Fin (2 * dIn ^ (j + 1)) → ℂ, IsUnitVec ψ →
          coherentInfo (referenceOutput (𝒮.tensorPow (j + 1)) ψ) < 1 / ((j : ℝ) + 1) := by
    intro j
    by_contra h
    refine hcon ⟨j + 1, 1 / ((j : ℝ) + 1), Nat.succ_pos j, by positivity, ?_⟩
    intro dIn dOut 𝒮 U V X Y τ y hp h₀ h₁ h₂
    by_contra h'
    refine h ⟨dIn, dOut, 𝒮, U, V, X, Y, τ, y, hp, h₀, h₁, h₂, fun ψ hψ => ?_⟩
    by_contra h''
    exact h' ⟨ψ, hψ, not_lt.mp h''⟩
  choose dIn dOut 𝒮 U V X Y τ y hp h₀ h₁ h₂ hlt using hbad
  have hmem : ∀ j, (τ j, y j) ∈ Set.Icc (0 : ℝ) C ×ˢ Set.Icc (0 : ℝ) C := by
    intro j
    have a₀ := h₀ j
    have a₁ := h₁ j
    have a₂ := h₂ j
    exact ⟨⟨by simp only; linarith, a₂⟩, ⟨a₀, by simp only; linarith⟩⟩
  obtain ⟨⟨τ₀, y₀⟩, hmem₀, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
  have hτ : Tendsto (fun j => τ (φ j)) atTop (𝓝 τ₀) := (continuous_fst.tendsto _).comp hlim
  have hy : Tendsto (fun j => y (φ j)) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hlim
  have hy₀ : 0 ≤ y₀ := hmem₀.2.1
  have hgap : t₀ ≤ τ₀ - y₀ := ge_of_tendsto (hτ.sub hy) (Eventually.of_forall fun j => h₁ (φ j))
  have hm : Tendsto (fun j => φ j + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
  obtain ⟨I, hI, hev⟩ := exists_coherentInfo_ge_of_sequence (fun j => 𝒮 (φ j)) (fun j => hp (φ j))
    (fun j => by have a₀ := h₀ (φ j); have a₁ := h₁ (φ j); linarith) hy₀ (by linarith) hτ hy hm
  have hsmall : ∀ᶠ j in atTop, 1 / ((φ j : ℝ) + 1) < I :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).eventually_lt_const hI
  obtain ⟨j, ⟨ψ, hψ, hIψ⟩, hj⟩ := (hev.and hsmall).exists
  exact absurd (hIψ.trans_lt (hlt (φ j) ψ hψ)) (not_lt.mpr hj.le)

end DepolarizingCriterion
