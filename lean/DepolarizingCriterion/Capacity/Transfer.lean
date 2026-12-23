-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.GaussianAverage
public import DepolarizingCriterion.Capacity.GoodCombination
public import DepolarizingCriterion.Capacity.Observables
public import DepolarizingCriterion.Capacity.ProductLimits
public import DepolarizingCriterion.Capacity.ReferenceBlocks

/-!
# From a violation of the criterion to positive coherent information (Sections 2.2 and 2.3)

The input is a superposition of product vectors with a qubit reference. Two measurements on many copies of
the output have Gaussian limits. The first one guesses the label of the reference, the second one shows
the phase between the labels. The entropy inequality for block matrices puts the two together.
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate NNReal BoundedContinuousFunction
open Filter Topology MeasureTheory ProbabilityTheory

namespace DepolarizingCriterion

/-! ## The input and its measured weights -/

/-- The combination `∑ c_i (U + σ ξ_i V / √M)^{⊗ M}` of product vectors. -/
noncomputable def combinedInput {d : ℕ} (U V : Fin d → ℂ) {N : ℕ} (c ξ : Fin N → ℝ) (σ : ℝ) (M : ℕ) :
    Fin (d ^ M) → ℂ :=
  ∑ i, (c i : ℂ) • productVec U V (σ * ξ i) M

/-- The diagonal entries, in a product basis, of the output for two combinations of product vectors. -/
noncomputable def combinedWeight {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) (U V : Fin dIn → ℂ)
    (W : Mat dOut) {N : ℕ} (c ξ : Fin N → ℝ) (σ σ' : ℝ) (M : ℕ) (e : Fin (dOut ^ M)) : ℂ :=
  ((matTensorPow W M)ᴴ * (𝒮.tensorPow M).apply
    (ketBra (combinedInput U V c ξ σ M) (combinedInput U V c ξ σ' M)) * matTensorPow W M) e e

theorem apply_sum {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) {ι : Type*} (s : Finset ι)
    (A : ι → Mat dIn) : 𝒯.apply (∑ i ∈ s, A i) = ∑ i ∈ s, 𝒯.apply (A i) := by
  unfold QuantumChannel.apply
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

theorem ketBra_sum_smul {d N : ℕ} (c : Fin N → ℝ) (v u : Fin N → Fin d → ℂ) :
    ketBra (∑ i, (c i : ℂ) • v i) (∑ j, (c j : ℂ) • u j) =
      ∑ i, ∑ j, ((c i : ℂ) * c j) • ketBra (v i) (u j) := by
  ext a b
  simp only [ketBra, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.smul_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem combinedWeight_eq {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) (U V : Fin dIn → ℂ)
    (W : Mat dOut) {N : ℕ} (c ξ : Fin N → ℝ) (σ σ' : ℝ) (M : ℕ) (e : Fin (dOut ^ M)) :
    combinedWeight 𝒮 U V W c ξ σ σ' M e =
      ∑ i, ∑ j, ((c i : ℂ) * c j) * transitionWeight 𝒮 U V W (σ' * ξ j) (σ * ξ i) M e := by
  unfold combinedWeight combinedInput transitionWeight
  rw [ketBra_sum_smul]
  simp only [apply_sum, QuantumChannel.apply_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem sum_mul_combinedWeight {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) (U V : Fin dIn → ℂ)
    (W : Mat dOut) {N : ℕ} (c ξ : Fin N → ℝ) (σ σ' : ℝ) (M : ℕ) (f : Fin (dOut ^ M) → ℂ) :
    ∑ e, f e * combinedWeight 𝒮 U V W c ξ σ σ' M e =
      ∑ i, ∑ j, ((c i : ℂ) * c j) *
        ∑ e, f e * transitionWeight 𝒮 U V W (σ' * ξ j) (σ * ξ i) M e := by
  simp only [combinedWeight_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
  ring

theorem combinedWeight_self_nonneg {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) (U V : Fin dIn → ℂ)
    (W : Mat dOut) {N : ℕ} (c ξ : Fin N → ℝ) (σ : ℝ) (M : ℕ) (e : Fin (dOut ^ M)) :
    0 ≤ combinedWeight 𝒮 U V W c ξ σ σ M e :=
  (((𝒮.tensorPow M).apply_posSemidef
    (ketBra_self_posSemidef (combinedInput U V c ξ σ M))).conjTranspose_mul_mul_same
      (matTensorPow W M)).diag_nonneg

/-! ## The limit of the second measurement -/

/-- The average of the effect `exp(-s y² / 2)` for two product vectors. -/
theorem tendsto_effect_transitionWeight {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut)
    {U V : Fin dIn → ℂ} (hUV : IsOrthonormalPair U V) {W Y : Mat dOut} (hW : Wᴴ * W = 1)
    (x : Fin dOut → ℝ) (hY : Y = W * Matrix.diagonal (fun a => (x a : ℂ)) * Wᴴ) {τ w s : ℝ}
    (hw : 0 ≤ w) (hs : 0 ≤ s) (hmean : (Y * 𝒮.apply (ketBra U U)).trace = 0)
    (hsecond : (Y * Y * 𝒮.apply (ketBra U U)).trace = (w : ℂ))
    (hcross : (Y * 𝒮.apply (ketBra V U)).trace = -Complex.I * (Real.sqrt τ : ℂ)) (ξ ζ : ℝ) :
    Tendsto (fun M : ℕ => ∑ e, (Real.exp (-(s * sumOutcome x M e ^ 2 / 2)) : ℂ) *
      transitionWeight 𝒮 U V W ξ ζ M e) atTop (𝓝 ((phaseKernel s τ w ξ ζ : ℝ) : ℂ)) := by
  have hlimit := tendsto_gaussian_average (fun M => transitionWeight 𝒮 U V W ξ ζ M)
    (fun M => sumOutcome x M) (fun M k => norm_sum_exp_mul_transitionWeight_le 𝒮 hUV hW x ξ ζ k M)
    _ (tendsto_sum_exp_mul_transitionWeight 𝒮 hUV hW x hY hmean hsecond hcross ξ ζ) hs
  have hvalue : ∫ g, Complex.exp (ξ * ζ - ((Real.sqrt s * g : ℝ) : ℂ) ^ 2 * w / 2 +
      Complex.I * ((Real.sqrt s * g : ℝ) : ℂ) * (ξ * conj (-Complex.I * (Real.sqrt τ : ℂ)) +
        ζ * (-Complex.I * (Real.sqrt τ : ℂ)))) ∂(gaussianReal 0 1) =
      ((phaseKernel s τ w ξ ζ : ℝ) : ℂ) := by
    rw [phaseKernel, ← integral_exp_quadratic hs hw (ξ * ζ) (Real.sqrt τ * (ζ - ξ))]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    push_cast
    linear_combination ((Real.sqrt s : ℂ) * g * (Real.sqrt τ : ℂ) * (ξ - ζ)) * Complex.I_sq
  rw [← hvalue]
  exact hlimit

/-- The average of the effect `exp(-s y² / 2)` for the combinations of product vectors. -/
theorem tendsto_effect_combinedWeight {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut)
    {U V : Fin dIn → ℂ} (hUV : IsOrthonormalPair U V) {W Y : Mat dOut} (hW : Wᴴ * W = 1)
    (x : Fin dOut → ℝ) (hY : Y = W * Matrix.diagonal (fun a => (x a : ℂ)) * Wᴴ) {τ w s : ℝ}
    (hw : 0 ≤ w) (hs : 0 ≤ s) (hmean : (Y * 𝒮.apply (ketBra U U)).trace = 0)
    (hsecond : (Y * Y * 𝒮.apply (ketBra U U)).trace = (w : ℂ))
    (hcross : (Y * 𝒮.apply (ketBra V U)).trace = -Complex.I * (Real.sqrt τ : ℂ)) {N : ℕ}
    (c ξ : Fin N → ℝ) (σ σ' : ℝ) :
    Tendsto (fun M : ℕ => ∑ e, Real.exp (-(s * sumOutcome x M e ^ 2 / 2)) *
      (combinedWeight 𝒮 U V W c ξ σ σ' M e).re) atTop
      (𝓝 (∑ i, ∑ j, c i * c j * phaseKernel s τ w (σ' * ξ j) (σ * ξ i))) := by
  have hcomplex : Tendsto (fun M : ℕ => ∑ e, (Real.exp (-(s * sumOutcome x M e ^ 2 / 2)) : ℂ) *
      combinedWeight 𝒮 U V W c ξ σ σ' M e) atTop
      (𝓝 (∑ i, ∑ j, ((c i : ℂ) * c j) * ((phaseKernel s τ w (σ' * ξ j) (σ * ξ i) : ℝ) : ℂ))) := by
    simp only [sum_mul_combinedWeight]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_effect_transitionWeight 𝒮 hUV hW x hY hw hs hmean hsecond hcross _ _).const_mul _
  have hreal := (Complex.continuous_re.tendsto _).comp hcomplex
  have hvalue : (∑ i, ∑ j, ((c i : ℂ) * c j) *
      ((phaseKernel s τ w (σ' * ξ j) (σ * ξ i) : ℝ) : ℂ)).re =
      ∑ i, ∑ j, c i * c j * phaseKernel s τ w (σ' * ξ j) (σ * ξ i) := by
    rw [← Complex.ofReal_re (∑ i, ∑ j, c i * c j * phaseKernel s τ w (σ' * ξ j) (σ * ξ i))]
    push_cast
    rfl
  rw [hvalue] at hreal
  refine hreal.congr fun M => ?_
  simp only [Function.comp_apply, Complex.re_sum, Complex.re_ofReal_mul]

/-! ## The limit of the first measurement -/

/-- The loss `-log` of the guess as a bounded continuous function. -/
noncomputable def guessLoss (a : ℝ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun q => -Real.log (guess a r q))
    ((continuous_guess a r).log fun q => (show (0 : ℝ) < guess a r q by
      linarith [(guess_mem_Ioo (a := a) hr₀ hr₁ q).1]).ne').neg
    (-Real.log (r / 2)) fun q => by
      have hguess := guess_mem_Ioo (a := a) hr₀ hr₁ q
      have hpos : 0 < guess a r q := by linarith [hguess.1]
      have hlog : Real.log (r / 2) ≤ Real.log (guess a r q) :=
        Real.log_le_log (by linarith) hguess.1.le
      have hneg : Real.log (guess a r q) ≤ 0 := Real.log_nonpos hpos.le hguess.2.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith

/-- The expected loss of the guess for the label `σ = 1` or `σ = -1` tends to the same integral. -/
theorem tendsto_loss_combinedWeight {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut)
    {U V : Fin dIn → ℂ} (hUV : IsOrthonormalPair U V) {W X : Mat dOut} (hW : Wᴴ * W = 1)
    (x : Fin dOut → ℝ) (hX : X = W * Matrix.diagonal (fun a => (x a : ℂ)) * Wᴴ) {τ y : ℝ} (hτ : 0 < τ)
    (u : ℝ≥0) (hu : (u : ℝ) = y / τ) (hmean : (X * 𝒮.apply (ketBra U U)).trace = 0)
    (hsecond : (X * X * 𝒮.apply (ketBra U U)).trace = ((τ + y : ℝ) : ℂ))
    (hcross : (X * 𝒮.apply (ketBra V U)).trace = (Real.sqrt τ : ℂ)) (a : ℝ) {r : ℝ} (hr₀ : 0 < r)
    (hr₁ : r < 1) {N : ℕ} (c ξ : Fin N → ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    Tendsto (fun M : ℕ => ∑ e, (combinedWeight 𝒮 U V W c ξ σ σ M e).re *
      -Real.log (guess a r (σ * (sumOutcome x M e / Real.sqrt τ)))) atTop
      (𝓝 (∫ z, meanLoss a r u z * (∑ i, c i * expWave (ξ i) z) ^ 2 ∂(gaussianReal 0 1))) := by
  have hroot : (Real.sqrt τ : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hτ).ne'
  have hrootsq : (Real.sqrt τ : ℂ) ^ 2 = τ := by
    exact_mod_cast Real.sq_sqrt hτ.le
  have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hu' : (u : ℂ) = y / τ := by exact_mod_cast hu
  have hfourier : ∀ t : ℝ, Tendsto (fun M : ℕ => ∑ e,
      (((combinedWeight 𝒮 U V W c ξ σ σ M e).re : ℝ) : ℂ) *
        Complex.exp (Complex.I * t * ((σ * (sumOutcome x M e / Real.sqrt τ) : ℝ) : ℂ))) atTop
      (𝓝 (∑ i, ∑ j, (c i : ℂ) * c j *
        Complex.exp (ξ i * ξ j - t ^ 2 * (1 + u) / 2 + Complex.I * t * (ξ i + ξ j)))) := by
    intro t
    have hterm : ∀ i j, Tendsto (fun M : ℕ => ∑ e,
        Complex.exp (Complex.I * ((t * σ / Real.sqrt τ : ℝ) : ℂ) * sumOutcome x M e) *
          transitionWeight 𝒮 U V W (σ * ξ j) (σ * ξ i) M e) atTop
        (𝓝 (Complex.exp (ξ i * ξ j - t ^ 2 * (1 + u) / 2 + Complex.I * t * (ξ i + ξ j)))) := by
      intro i j
      have h := tendsto_sum_exp_mul_transitionWeight 𝒮 hUV hW x hX hmean hsecond hcross (σ * ξ j)
        (σ * ξ i) (t * σ / Real.sqrt τ)
      convert h using 3
      rw [Complex.conj_ofReal, hu']
      push_cast
      field_simp
      rw [hrootsq]
      linear_combination (norm := skip) (0 : ℂ) * hσ'
      ring_nf
      simp only [hσ']
      ring
    have hsum : Tendsto (fun M : ℕ => ∑ i, ∑ j, ((c i : ℂ) * c j) * ∑ e,
        Complex.exp (Complex.I * ((t * σ / Real.sqrt τ : ℝ) : ℂ) * sumOutcome x M e) *
          transitionWeight 𝒮 U V W (σ * ξ j) (σ * ξ i) M e) atTop
        (𝓝 (∑ i, ∑ j, ((c i : ℂ) * c j) *
          Complex.exp (ξ i * ξ j - t ^ 2 * (1 + u) / 2 + Complex.I * t * (ξ i + ξ j)))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hterm i j).const_mul _
    refine hsum.congr fun M => ?_
    rw [← sum_mul_combinedWeight]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hreal : (((combinedWeight 𝒮 U V W c ξ σ σ M e).re : ℝ) : ℂ) =
        combinedWeight 𝒮 U V W c ξ σ σ M e :=
      (Complex.eq_re_of_ofReal_le (r := 0)
        (by simpa using combinedWeight_self_nonneg 𝒮 U V W c ξ σ M e)).symm
    rw [hreal, mul_comm]
    congr 2
    push_cast
    ring
  have hnonneg : ∀ (M : ℕ) (e : Fin (dOut ^ M)), 0 ≤ (combinedWeight 𝒮 U V W c ξ σ σ M e).re :=
    fun M e => (Complex.nonneg_iff.mp (combinedWeight_self_nonneg 𝒮 U V W c ξ σ M e)).1
  exact tendsto_sum_of_fourier (fun M e => (combinedWeight 𝒮 U V W c ξ σ σ M e).re)
    (fun M e => σ * (sumOutcome x M e / Real.sqrt τ)) hnonneg c ξ u hfourier (guessLoss a hr₀ hr₁)

/-! ## The entropy gap -/

/-- The input with the reference: the label `0` goes with `ξ`, the label `1` with `-ξ`. -/
noncomputable def signedInput {d : ℕ} (U V : Fin d → ℂ) {N : ℕ} (c ξ : Fin N → ℝ) (M : ℕ) :
    Fin (2 * d ^ M) → ℂ := fun idx =>
  combinedInput U V c ξ (if (finProdFinEquiv.symm idx).1 = 0 then 1 else -1) M
    (finProdFinEquiv.symm idx).2

theorem labelPart_signedInput {d : ℕ} (U V : Fin d → ℂ) {N : ℕ} (c ξ : Fin N → ℝ) (M : ℕ) (i : Fin 2) :
    labelPart (signedInput U V c ξ M) i = combinedInput U V c ξ (if i = 0 then 1 else -1) M := by
  funext a
  simp only [labelPart, signedInput, Equiv.symm_apply_apply]

/-- **The transfer.** Two observables as in Section 2.2 give positive coherent information on many copies. -/
theorem exists_coherentInfo_pos_of_observables {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut)
    {U V : Fin dIn → ℂ} (hUV : IsOrthonormalPair U V) {X Y : Mat dOut} {τ y : ℝ} (hy : 0 ≤ y)
    (hyτ : y < τ) (hXH : X.IsHermitian) (hYH : Y.IsHermitian)
    (hX₁ : (X * 𝒮.apply (ketBra U U)).trace = 0) (hY₁ : (Y * 𝒮.apply (ketBra U U)).trace = 0)
    (hX₂ : (X * X * 𝒮.apply (ketBra U U)).trace = ((τ + y : ℝ) : ℂ))
    (hY₂ : (Y * Y * 𝒮.apply (ketBra U U)).trace = ((τ + y : ℝ) : ℂ))
    (hX₃ : (X * 𝒮.apply (ketBra V U)).trace = (Real.sqrt τ : ℂ))
    (hY₃ : (Y * 𝒮.apply (ketBra V U)).trace = -Complex.I * (Real.sqrt τ : ℂ)) :
    ∃ (M : ℕ) (ψ : Fin (2 * dIn ^ M) → ℂ), 0 < M ∧
      0 < coherentInfo (referenceOutput (𝒮.tensorPow M) ψ) := by
  have hτ : 0 < τ := hy.trans_lt hyτ
  have hw : 0 ≤ τ + y := by linarith
  set u : ℝ≥0 := ⟨y / τ, div_nonneg hy hτ.le⟩ with hudef
  have hu : (u : ℝ) = y / τ := rfl
  obtain ⟨s, a, r, N, c, ξ, hs, hr₀, hr₁, hgap⟩ := exists_good_combination hy hyτ u hu
  set κ : ℝ := Real.cosh 1 - 1 with hκ
  set Λ : ℝ := ∫ x, meanLoss a r u x * (∑ i, c i * expWave (ξ i) x) ^ 2 ∂(gaussianReal 0 1) with hΛ
  have hW₁ := eigenvectorUnitary_unitary hXH
  have hW₂ := eigenvectorUnitary_unitary hYH
  have hXd := eq_conj_diagonal_eigenvalues hXH
  have hYd := eq_conj_diagonal_eigenvalues hYH
  set W₁ : Mat dOut := (hXH.eigenvectorUnitary : Mat dOut) with hW₁def
  set W₂ : Mat dOut := (hYH.eigenvectorUnitary : Mat dOut) with hW₂def
  set x₁ := hXH.eigenvalues with hx₁
  set x₂ := hYH.eigenvalues with hx₂
  -- the limits
  have hphase := tendsto_effect_combinedWeight 𝒮 hUV hW₂ x₂ hYd hw hs hY₁ hY₂ hY₃ c ξ
  have hloss₀ := tendsto_loss_combinedWeight 𝒮 hUV hW₁ x₁ hXd hτ u hu hX₁ hX₂ hX₃ a hr₀ hr₁ c ξ
    (σ := 1) (by norm_num)
  have hloss₁ := tendsto_loss_combinedWeight 𝒮 hUV hW₁ x₁ hXd hτ u hu hX₁ hX₂ hX₃ a hr₀ hr₁ c ξ
    (σ := -1) (by norm_num)
  have htotal := ((((hphase 1 (-1)).const_mul 2).sub ((hphase 1 1).const_mul κ)).sub
    ((hphase (-1) (-1)).const_mul κ)).sub (hloss₀.add hloss₁)
  have hsymm : ∀ p q : ℝ, phaseKernel s τ (τ + y) (-1 * p) (-1 * q) = phaseKernel s τ (τ + y) p q := by
    intro p q
    unfold phaseKernel
    congr 2
    ring
  have hpositive : 0 < 2 * (∑ i, ∑ j, c i * c j * phaseKernel s τ (τ + y) (-1 * ξ j) (1 * ξ i)) -
      κ * (∑ i, ∑ j, c i * c j * phaseKernel s τ (τ + y) (1 * ξ j) (1 * ξ i)) -
      κ * (∑ i, ∑ j, c i * c j * phaseKernel s τ (τ + y) (-1 * ξ j) (-1 * ξ i)) - (Λ + Λ) := by
    have hsplit : ∑ i, ∑ j, c i * c j * (phaseKernel s τ (τ + y) (-ξ j) (ξ i) -
        κ * phaseKernel s τ (τ + y) (ξ j) (ξ i)) =
        (∑ i, ∑ j, c i * c j * phaseKernel s τ (τ + y) (-ξ j) (ξ i)) -
          κ * ∑ i, ∑ j, c i * c j * phaseKernel s τ (τ + y) (ξ j) (ξ i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit] at hgap
    simp only [hsymm]
    simp only [one_mul, neg_one_mul] at hgap ⊢
    linarith
  obtain ⟨M, hMpos, hM⟩ :=
    ((htotal.eventually (lt_mem_nhds hpositive)).and (eventually_gt_atTop 0)).exists
  refine ⟨M, signedInput U V c ξ M, hM, ?_⟩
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
    (fun e => guess a r (sumOutcome x₁ M e / Real.sqrt τ))
    (fun e => Real.exp (-(s * sumOutcome x₂ M e ^ 2 / 2)))
    (fun e => ⟨by linarith [(guess_mem_Ioo (a := a) hr₀ hr₁ (sumOutcome x₁ M e / Real.sqrt τ)).1],
      (guess_mem_Ioo (a := a) hr₀ hr₁ _).2⟩)
    (fun e => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
      have : 0 ≤ s * sumOutcome x₂ M e ^ 2 / 2 := by positivity
      linarith)⟩)
  rw [← hG] at hbound
  have hphase_eq : ∑ e, Real.exp (-(s * sumOutcome x₂ M e ^ 2 / 2)) *
      (2 * (((matTensorPow W₂ M)ᴴ * qubitBlock G 0 1 * matTensorPow W₂ M) e e).re -
        (Real.cosh 1 - 1) * (((matTensorPow W₂ M)ᴴ * (qubitBlock G 0 0 + qubitBlock G 1 1) *
          matTensorPow W₂ M) e e).re) =
      2 * (∑ e, Real.exp (-(s * sumOutcome x₂ M e ^ 2 / 2)) *
          (combinedWeight 𝒮 U V W₂ c ξ 1 (-1) M e).re) -
        κ * (∑ e, Real.exp (-(s * sumOutcome x₂ M e ^ 2 / 2)) *
          (combinedWeight 𝒮 U V W₂ c ξ 1 1 M e).re) -
        κ * (∑ e, Real.exp (-(s * sumOutcome x₂ M e ^ 2 / 2)) *
          (combinedWeight 𝒮 U V W₂ c ξ (-1) (-1) M e).re) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [h₀₀, h₀₁, h₁₁, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re]
    unfold combinedWeight
    ring
  have hloss_eq : ∑ e, ((((matTensorPow W₁ M)ᴴ * qubitBlock G 0 0 * matTensorPow W₁ M) e e).re *
        (-Real.log (guess a r (sumOutcome x₁ M e / Real.sqrt τ))) +
      (((matTensorPow W₁ M)ᴴ * qubitBlock G 1 1 * matTensorPow W₁ M) e e).re *
        (-Real.log (1 - guess a r (sumOutcome x₁ M e / Real.sqrt τ)))) =
      (∑ e, (combinedWeight 𝒮 U V W₁ c ξ 1 1 M e).re *
        -Real.log (guess a r (1 * (sumOutcome x₁ M e / Real.sqrt τ)))) +
      ∑ e, (combinedWeight 𝒮 U V W₁ c ξ (-1) (-1) M e).re *
        -Real.log (guess a r (-1 * (sumOutcome x₁ M e / Real.sqrt τ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [h₀₀, h₁₁, one_sub_guess, one_mul, neg_one_mul]
    rfl
  rw [hphase_eq, hloss_eq] at hbound
  rw [coherentInfo_referenceOutput, ← hG]
  exact div_pos (lt_of_lt_of_le hMpos hbound) (Real.log_pos (by norm_num))

/-- **From a violation to coherent information (Sections 2.2 and 2.3).** If some block of a channel
violates the quadratic criterion (1), then some block has positive coherent information on a pure input
with a qubit reference. No published result is assumed. -/
theorem exists_coherentInfo_pos_of_violation {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) (n : ℕ)
    (hn : 0 < n) (hviol : ¬ SatisfiesQuadCriterion (𝒩.tensorPow n)) :
    ∃ (l : ℕ) (ψ : Fin (2 * dIn ^ l) → ℂ), 0 < l ∧ IsUnitVec ψ ∧
      0 < coherentInfo (referenceOutput (𝒩.tensorPow l) ψ) := by
  obtain ⟨U, V, X, Y, τ, y, hUV, hy, hyτ, hXH, hYH, hX₁, hY₁, hX₂, hY₂, hX₃, hY₃⟩ :=
    exists_observables_of_violation (𝒩.tensorPow n) hviol
  obtain ⟨M, ψ, hM, hpos⟩ := exists_coherentInfo_pos_of_observables
    ((𝒩.tensorPow n).tensor (𝒩.tensorPow n)) hUV hy hyτ hXH hYH hX₁ hY₁ hX₂ hY₂ hX₃ hY₃
  obtain ⟨φ, -, hφ⟩ := (sameUpToNames_tensorPow_two_blocks 𝒩 n M).exists_coherentInfo_eq ψ
  obtain ⟨χ, hχ, hχpos⟩ := exists_isUnitVec_of_coherentInfo_pos _ φ (hφ ▸ hpos)
  exact ⟨2 * n * M, χ, by positivity, hχ, hχpos⟩

end DepolarizingCriterion
