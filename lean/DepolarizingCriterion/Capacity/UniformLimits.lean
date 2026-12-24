-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.ProductLimits
public import DepolarizingCriterion.Capacity.ReferenceBlocks

/-!
# The limit of the transition amplitudes when the channel changes with the number of copies

`tendsto_sum_exp_mul_transitionWeight` is about one fixed channel. Here the channel, the vectors and the
observable depend on an index `j`, the dimensions are free, and `m j → ∞` copies are used. Only the
eigenvalues of the observables have a common bound, and their moments converge.
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate
open Filter Topology

namespace DepolarizingCriterion

/-- If `m j * g j → t` and `m j → ∞`, then `(1 + g j) ^ m j → exp t`. -/
theorem tendsto_one_add_pow_exp_of_tendsto_mul {g : ℕ → ℂ} {t : ℂ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hg : Tendsto (fun j => (m j : ℂ) * g j) atTop (𝓝 t)) :
    Tendsto (fun j => (1 + g j) ^ m j) atTop (𝓝 (Complex.exp t)) := by
  have hinv : Tendsto (fun j => ((m j : ℂ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp hm
  have hg₀ : Tendsto g atTop (𝓝 0) := by
    have h := hg.mul hinv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with j hj
    have hj' : (m j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    field_simp
  have hsmall : ∀ᶠ j in atTop, ‖g j‖ < 1 / 2 := by
    have h := hg₀.norm
    rw [norm_zero] at h
    exact h.eventually_lt_const (by norm_num)
  have hdiff : Tendsto (fun j => (m j : ℂ) * (Complex.log (1 + g j) - g j)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun j => ‖(m j : ℂ) * g j‖ * ‖g j‖) atTop (𝓝 0) := by
      have h := hg.norm.mul hg₀.norm
      rwa [norm_zero, mul_zero] at h
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hsmall] with j hj
    have hlog := Complex.norm_log_one_add_sub_self_le (z := g j) (by linarith)
    have hle : ‖Complex.log (1 + g j) - g j‖ ≤ ‖g j‖ ^ 2 := by
      refine hlog.trans ?_
      have h₁ : (1 - ‖g j‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      nlinarith [sq_nonneg ‖g j‖]
    calc ‖(m j : ℂ) * (Complex.log (1 + g j) - g j)‖
        = ‖(m j : ℂ)‖ * ‖Complex.log (1 + g j) - g j‖ := norm_mul _ _
      _ ≤ ‖(m j : ℂ)‖ * ‖g j‖ ^ 2 := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = ‖(m j : ℂ) * g j‖ * ‖g j‖ := by rw [norm_mul]; ring
  have hlog : Tendsto (fun j => (m j : ℂ) * Complex.log (1 + g j)) atTop (𝓝 t) := by
    have h := hg.add hdiff
    rw [add_zero] at h
    refine h.congr fun j => ?_
    ring
  refine ((Complex.continuous_exp.tendsto t).comp hlog).congr' ?_
  filter_upwards [hsmall] with j hj
  have hne : 1 + g j ≠ 0 := by
    intro h
    have : g j = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hj
    norm_num at hj
  rw [Function.comp_apply, Complex.exp_nat_mul, Complex.exp_log hne]

/-- The diagonal entries of an output as a sum over the Kraus operators. -/
theorem conj_apply_ketBra_diag_eq {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) (W : Mat dOut)
    (P R : Fin dIn → ℂ) (a : Fin dOut) :
    (Wᴴ * 𝒮.apply (ketBra P R) * W) a a =
      ∑ k, ((Wᴴ * 𝒮.kraus k) *ᵥ P) a * star (((Wᴴ * 𝒮.kraus k) *ᵥ R) a) := by
  unfold QuantumChannel.apply
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := mul_ketBra_mul_conjTranspose (Wᴴ * 𝒮.kraus k) P R
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  have h' : Wᴴ * (𝒮.kraus k * ketBra P R * (𝒮.kraus k)ᴴ) * W =
      Wᴴ * 𝒮.kraus k * ketBra P R * ((𝒮.kraus k)ᴴ * W) := by simp only [Matrix.mul_assoc]
  rw [h', h]
  rfl

/-- The diagonal entries of the output for two different input vectors are at most the mean of the diagonal
entries for the two vectors themselves. -/
theorem norm_conj_apply_ketBra_diag_le {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) (W : Mat dOut)
    (P R : Fin dIn → ℂ) (a : Fin dOut) :
    ‖(Wᴴ * 𝒮.apply (ketBra P R) * W) a a‖ ≤
      (((Wᴴ * 𝒮.apply (ketBra P P) * W) a a).re + ((Wᴴ * 𝒮.apply (ketBra R R) * W) a a).re) / 2 := by
  rw [conj_apply_ketBra_diag_eq, conj_apply_ketBra_diag_eq, conj_apply_ketBra_diag_eq, Complex.re_sum,
    Complex.re_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hself : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hself, hself, norm_mul, norm_star]
  nlinarith [sq_nonneg (‖((Wᴴ * 𝒮.kraus k) *ᵥ P) a‖ - ‖((Wᴴ * 𝒮.kraus k) *ᵥ R) a‖)]

/-- The sum of the diagonal entries is the inner product of the two input vectors. -/
theorem sum_conj_apply_ketBra_diag {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) {W : Mat dOut}
    (hW : Wᴴ * W = 1) (P R : Fin dIn → ℂ) :
    ∑ a, (Wᴴ * 𝒮.apply (ketBra P R) * W) a a = innerC R P := by
  have h := sum_mul_conj_diag W (𝒮.apply (ketBra P R)) (fun _ => 1)
  simp only [one_mul] at h
  rw [h, Matrix.diagonal_one, Matrix.mul_one, mul_eq_one_comm.mp hW, Matrix.one_mul, 𝒮.trace_apply,
    trace_ketBra]

/-- For unit vectors the absolute values of these entries have a sum of at most one. -/
theorem sum_norm_conj_apply_ketBra_diag_le {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) {W : Mat dOut}
    (hW : Wᴴ * W = 1) {P R : Fin dIn → ℂ} (hP : IsUnitVec P) (hR : IsUnitVec R) :
    ∑ a, ‖(Wᴴ * 𝒮.apply (ketBra P R) * W) a a‖ ≤ 1 := by
  have hself : ∀ {Q : Fin dIn → ℂ}, IsUnitVec Q →
      ∑ a, ((Wᴴ * 𝒮.apply (ketBra Q Q) * W) a a).re = 1 := by
    intro Q hQ
    rw [← Complex.re_sum, sum_conj_apply_ketBra_diag 𝒮 hW, innerC_self_eq_normSq, hQ, Complex.ofReal_re]
  refine (Finset.sum_le_sum fun a _ => norm_conj_apply_ketBra_diag_le 𝒮 W P R a).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, hself hP, hself hR]
  norm_num

/-- Weighted sums with weights of total absolute value at most one: the terms may be replaced by terms that
are uniformly close. -/
theorem tendsto_weighted_sum {n : ℕ → ℕ} {f h e : ∀ j, Fin (n j) → ℂ} (he : ∀ j, ∑ a, ‖e j a‖ ≤ 1)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hbound : ∀ᶠ j in atTop, ∀ a, ‖f j a - h j a‖ ≤ ε j) {v : ℂ}
    (hv : Tendsto (fun j => ∑ a, h j a * e j a) atTop (𝓝 v)) :
    Tendsto (fun j => ∑ a, f j a * e j a) atTop (𝓝 v) := by
  have hdiff : Tendsto (fun j => ∑ a, f j a * e j a - ∑ a, h j a * e j a) atTop (𝓝 0) := by
    have habs : Tendsto (fun j => |ε j|) atTop (𝓝 0) := by simpa using hε.abs
    refine squeeze_zero_norm' ?_ habs
    filter_upwards [hbound] with j hj
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ a, (f j a * e j a - h j a * e j a)‖ ≤ ∑ a, ‖f j a * e j a - h j a * e j a‖ := norm_sum_le _ _
      _ ≤ ∑ a, |ε j| * ‖e j a‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← sub_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right ((hj a).trans (le_abs_self _)) (norm_nonneg _)
      _ = |ε j| * ∑ a, ‖e j a‖ := by rw [Finset.mul_sum]
      _ ≤ |ε j| := mul_le_of_le_one_right (abs_nonneg _) (he j)
  have hsum := hdiff.add hv
  rw [zero_add] at hsum
  exact hsum.congr fun j => sub_add_cancel _ _

/-- One factor of the power, written as a sum of the four parts of the input. -/
theorem scaled_factor_eq {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) {U V : Fin dIn → ℂ}
    (hUV : IsOrthonormalPair U V) {W X : Mat dOut} (hW : Wᴴ * W = 1) (x : Fin dOut → ℝ)
    (hX : X = W * Matrix.diagonal (fun a => (x a : ℂ)) * Wᴴ)
    (hmean : (X * 𝒮.apply (ketBra U U)).trace = 0) (ξ ζ k : ℝ) {M : ℕ} (hM : 0 < M) :
    (M : ℂ) * (∑ a, Complex.exp (Complex.I * k * (x a / Real.sqrt M : ℝ)) *
        (Wᴴ * 𝒮.apply (ketBra (U + ((ζ / Real.sqrt M : ℝ) : ℂ) • V)
          (U + ((ξ / Real.sqrt M : ℝ) : ℂ) • V)) * W) a a - 1) =
      ∑ a, (M : ℂ) * (Complex.exp (Complex.I * k * x a * ((Real.sqrt M)⁻¹ : ℝ)) - 1 -
          Complex.I * k * x a * ((Real.sqrt M)⁻¹ : ℝ)) * (Wᴴ * 𝒮.apply (ketBra U U) * W) a a +
        ζ * ∑ a, (M : ℂ) * ((Real.sqrt M)⁻¹ : ℝ) *
          (Complex.exp (Complex.I * k * x a * ((Real.sqrt M)⁻¹ : ℝ)) - 1) *
            (Wᴴ * 𝒮.apply (ketBra V U) * W) a a +
        ξ * ∑ a, (M : ℂ) * ((Real.sqrt M)⁻¹ : ℝ) *
          (Complex.exp (Complex.I * k * x a * ((Real.sqrt M)⁻¹ : ℝ)) - 1) *
            (Wᴴ * 𝒮.apply (ketBra U V) * W) a a +
        ζ * ξ * ∑ a, Complex.exp (Complex.I * k * x a * ((Real.sqrt M)⁻¹ : ℝ)) *
          (Wᴴ * 𝒮.apply (ketBra V V) * W) a a := by
  let entry : (Fin dIn → ℂ) → (Fin dIn → ℂ) → Fin dOut → ℂ := fun P R a =>
    (Wᴴ * 𝒮.apply (ketBra P R) * W) a a
  let c : Fin dOut → ℂ := fun a => Complex.I * k * x a
  have hsum0 : ∀ P R, ∑ a, entry P R a = innerC R P := sum_conj_apply_ketBra_diag 𝒮 hW
  have hsum1 : ∀ P R, ∑ a, (x a : ℂ) * entry P R a = (X * 𝒮.apply (ketBra P R)).trace := by
    intro P R
    rw [hX]
    exact sum_mul_conj_diag W (𝒮.apply (ketBra P R)) (fun a => (x a : ℂ))
  obtain ⟨hU, hV, hUVzero⟩ := hUV
  have hUU1 : innerC U U = 1 := by rw [innerC_self_eq_normSq, hU]; simp
  have hVUzero : innerC V U = 0 := by rw [← innerC_conj_symm, hUVzero, star_zero]
  symm
  change ∑ a, (M : ℂ) * (Complex.exp (c a * ((Real.sqrt M)⁻¹ : ℝ)) - 1 - c a * ((Real.sqrt M)⁻¹ : ℝ)) *
        entry U U a +
      ζ * ∑ a, (M : ℂ) * ((Real.sqrt M)⁻¹ : ℝ) * (Complex.exp (c a * ((Real.sqrt M)⁻¹ : ℝ)) - 1) *
        entry V U a +
      ξ * ∑ a, (M : ℂ) * ((Real.sqrt M)⁻¹ : ℝ) * (Complex.exp (c a * ((Real.sqrt M)⁻¹ : ℝ)) - 1) *
        entry U V a +
      ζ * ξ * ∑ a, Complex.exp (c a * ((Real.sqrt M)⁻¹ : ℝ)) * entry V V a = _
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set s : ℝ := (Real.sqrt M)⁻¹ with hs
  have hMs : (M : ℝ) * s * s = 1 := by
    rw [hs, mul_assoc, ← mul_inv, Real.mul_self_sqrt hMr.le, mul_inv_cancel₀ hMr.ne']
  have hMsC : (M : ℂ) * s * s = 1 := by exact_mod_cast hMs
  have hentry : ∀ a, (Wᴴ * 𝒮.apply (ketBra (U + ((ζ / Real.sqrt M : ℝ) : ℂ) • V)
      (U + ((ξ / Real.sqrt M : ℝ) : ℂ) • V)) * W) a a =
      entry U U a + ζ * s * entry V U a + ξ * s * entry U V a + ζ * ξ * s * s * entry V V a := by
    intro a
    rw [ketBra_add_smul, 𝒮.apply_add, 𝒮.apply_add, 𝒮.apply_add, 𝒮.apply_smul, 𝒮.apply_smul,
      𝒮.apply_smul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    change entry U U a + _ * entry V U a + _ * entry U V a + _ * entry V V a = _
    rw [div_eq_mul_inv, div_eq_mul_inv, ← hs]
    push_cast
    ring
  have hexp : ∀ a, Complex.exp (Complex.I * k * (x a / Real.sqrt M : ℝ)) =
      Complex.exp (c a * (s : ℂ)) := by
    intro a
    congr 1
    change _ = Complex.I * k * x a * (s : ℂ)
    rw [div_eq_mul_inv, ← hs]
    push_cast
    ring
  simp only [hentry, hexp]
  have e₀ : ∑ a, entry U U a = 1 := by rw [hsum0, hUU1]
  have e₁ : ∑ a, c a * entry U U a = 0 := by
    have h : ∑ a, c a * entry U U a = Complex.I * k * ∑ a, (x a : ℂ) * entry U U a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by change Complex.I * k * x a * _ = _; ring
    rw [h, hsum1, hmean, mul_zero]
  have e₂ : ∑ a, entry V U a = 0 := by rw [hsum0, hUVzero]
  have e₃ : ∑ a, entry U V a = 0 := by rw [hsum0, hVUzero]
  have hleft : ∀ a, Complex.exp (c a * s) * (entry U U a + ζ * s * entry V U a +
      ξ * s * entry U V a + ζ * ξ * s * s * entry V V a) =
      (Complex.exp (c a * s) - 1 - c a * s) * entry U U a + entry U U a + s * (c a * entry U U a) +
      ζ * (s * ((Complex.exp (c a * s) - 1) * entry V U a)) + ζ * s * entry V U a +
      ξ * (s * ((Complex.exp (c a * s) - 1) * entry U V a)) + ξ * s * entry U V a +
      ζ * ξ * s * s * (Complex.exp (c a * s) * entry V V a) := fun a => by ring
  simp only [hleft, Finset.sum_add_distrib, ← Finset.mul_sum, e₀, e₁, e₂, e₃]
  simp only [mul_assoc, ← Finset.mul_sum]
  linear_combination (-(ζ * (ξ * ∑ a, Complex.exp (c a * s) * entry V V a))) * hMsC

/-- **The uniform limit of the transition amplitudes.** For every `j` let `X j = W j diag(x j) (W j)ᴴ` with
`W j` unitary and `|x j a| ≤ L`, with mean `0` and second moment `w j` in the state `𝒮 j (|U j⟩⟨U j|)` and
the transition moment `μ j`. If `w j → w₀`, `μ j → μ₀` and `m j → ∞`, then the characteristic function of
the normalized sum over `m j` copies tends to `exp(ξ ζ - k² w₀ / 2 + i k (ξ μ̄₀ + ζ μ₀))`. -/
theorem tendsto_sum_exp_mul_transitionWeight_uniform {dIn dOut : ℕ → ℕ}
    (𝒮 : ∀ j, QuantumChannel (dIn j) (dOut j)) {U V : ∀ j, Fin (dIn j) → ℂ}
    (hUV : ∀ j, IsOrthonormalPair (U j) (V j)) {W X : ∀ j, Mat (dOut j)} (hW : ∀ j, (W j)ᴴ * W j = 1)
    (x : ∀ j, Fin (dOut j) → ℝ)
    (hX : ∀ j, X j = W j * Matrix.diagonal (fun a => (x j a : ℂ)) * (W j)ᴴ) {L : ℝ}
    (hL : ∀ j a, |x j a| ≤ L) {w : ℕ → ℝ} {μ : ℕ → ℂ} {w₀ : ℝ} {μ₀ : ℂ}
    (hw : Tendsto w atTop (𝓝 w₀)) (hμ : Tendsto μ atTop (𝓝 μ₀))
    (hmean : ∀ j, (X j * (𝒮 j).apply (ketBra (U j) (U j))).trace = 0)
    (hsecond : ∀ j, (X j * X j * (𝒮 j).apply (ketBra (U j) (U j))).trace = (w j : ℂ))
    (hcross : ∀ j, (X j * (𝒮 j).apply (ketBra (V j) (U j))).trace = μ j) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (ξ ζ k : ℝ) :
    Tendsto (fun j => ∑ e, Complex.exp (Complex.I * k * sumOutcome (x j) (m j) e) *
        transitionWeight (𝒮 j) (U j) (V j) (W j) ξ ζ (m j) e) atTop
      (𝓝 (Complex.exp (ξ * ζ - k ^ 2 * w₀ / 2 + Complex.I * k * (ξ * conj μ₀ + ζ * μ₀)))) := by
  have hcross' : ∀ j, (X j * (𝒮 j).apply (ketBra (U j) (V j))).trace = conj (μ j) := by
    intro j
    have hXH : (X j)ᴴ = X j := by
      rw [hX j, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      congr 3
      ext a
      simp
    rw [← hcross j, ← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hXH,
      (𝒮 j).apply_conjTranspose, ketBra_conjTranspose, Matrix.trace_mul_comm]
  have hsum1 : ∀ j P R, ∑ a, (x j a : ℂ) * ((W j)ᴴ * (𝒮 j).apply (ketBra P R) * W j) a a =
      (X j * (𝒮 j).apply (ketBra P R)).trace := by
    intro j P R
    rw [hX j]
    exact sum_mul_conj_diag (W j) ((𝒮 j).apply (ketBra P R)) (fun a => (x j a : ℂ))
  have hsum2 : ∀ j, ∑ a, (x j a : ℂ) ^ 2 * ((W j)ᴴ * (𝒮 j).apply (ketBra (U j) (U j)) * W j) a a =
      (w j : ℂ) := by
    intro j
    rw [← hsecond j]
    refine (sum_mul_conj_diag (W j) ((𝒮 j).apply (ketBra (U j) (U j)))
      (fun a => (x j a : ℂ) ^ 2)).trans ?_
    congr 2
    rw [hX j]
    calc W j * Matrix.diagonal (fun a => (x j a : ℂ) ^ 2) * (W j)ᴴ
        = W j * (Matrix.diagonal (fun a => (x j a : ℂ)) * Matrix.diagonal (fun a => (x j a : ℂ))) *
            (W j)ᴴ := by
          rw [Matrix.diagonal_mul_diagonal]; simp only [pow_two]
      _ = W j * Matrix.diagonal (fun a => (x j a : ℂ)) * ((W j)ᴴ * W j) *
            Matrix.diagonal (fun a => (x j a : ℂ)) * (W j)ᴴ := by
          rw [hW j, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  -- the step and the bound for the frequencies
  let s : ℕ → ℝ := fun j => (Real.sqrt (m j))⁻¹
  have hs : Tendsto s atTop (𝓝 0) := tendsto_inv_sqrt_nat.comp hm
  set B : ℝ := |k| * |L| with hB
  have hB₀ : 0 ≤ B := by positivity
  let c : ∀ j, Fin (dOut j) → ℂ := fun j a => Complex.I * k * x j a
  have hc : ∀ j a, ‖c j a‖ ≤ B := by
    intro j a
    simp only [c, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hL j a).trans (le_abs_self L)) (abs_nonneg k)
  have hstep : ∀ᶠ j in atTop, 0 < s j ∧ (m j : ℝ) * s j * s j = 1 ∧ B * s j ≤ 1 := by
    have h₁ : ∀ᶠ j in atTop, B * s j < 1 := by
      have h := hs.const_mul B
      rw [mul_zero] at h
      exact h.eventually_lt_const one_pos
    filter_upwards [h₁, hm.eventually_gt_atTop 0] with j hj hmj
    have hmr : (0 : ℝ) < m j := by exact_mod_cast hmj
    refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr hmr), ?_, hj.le⟩
    simp only [s]
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hmr.le, mul_inv_cancel₀ hmr.ne']
  have hnorm : ∀ j a, 0 < s j → ‖c j a * (s j : ℂ)‖ ≤ B * s j := by
    intro j a hj
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hj.le]
    exact mul_le_mul_of_nonneg_right (hc j a) hj.le
  have hweight : ∀ j {P R : Fin (dIn j) → ℂ}, IsUnitVec P → IsUnitVec R →
      ∑ a, ‖((W j)ᴴ * (𝒮 j).apply (ketBra P R) * W j) a a‖ ≤ 1 := fun j {P R} hP hR =>
    sum_norm_conj_apply_ketBra_diag_le (𝒮 j) (hW j) hP hR
  have hwC : Tendsto (fun j => ((w j : ℝ) : ℂ)) atTop (𝓝 (w₀ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto w₀).comp hw
  have hμ' : Tendsto (fun j => conj (μ j)) atTop (𝓝 (conj μ₀)) :=
    (Complex.continuous_conj.tendsto μ₀).comp hμ
  -- the four limits
  have hfirst : Tendsto (fun j => ∑ a, (m j : ℂ) * (Complex.exp (c j a * (s j : ℂ)) - 1 -
      c j a * (s j : ℂ)) * ((W j)ᴴ * (𝒮 j).apply (ketBra (U j) (U j)) * W j) a a) atTop
      (𝓝 (-((k : ℂ) ^ 2 / 2) * w₀)) := by
    refine tendsto_weighted_sum (h := fun j a => c j a ^ 2 / 2) (ε := fun j => B ^ 3 * s j)
      (fun j => hweight j (hUV j).1 (hUV j).1) (by simpa using hs.const_mul (B ^ 3)) ?_ ?_
    · filter_upwards [hstep] with j ⟨hj, hMs, hBs⟩ a
      have hMsC : (m j : ℂ) * s j * s j = 1 := by exact_mod_cast hMs
      have hz := hnorm j a hj
      have hexp := Complex.exp_bound (x := c j a * (s j : ℂ)) (hz.trans hBs) (n := 3) (by norm_num)
      have hsum : ∑ i ∈ Finset.range 3, (c j a * (s j : ℂ)) ^ i / (i.factorial : ℂ) =
          1 + c j a * s j + (c j a * s j) ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [hsum] at hexp
      have hrewrite : (m j : ℂ) * (Complex.exp (c j a * s j) - 1 - c j a * s j) - c j a ^ 2 / 2 =
          (m j : ℂ) * (Complex.exp (c j a * s j) - (1 + c j a * s j + (c j a * s j) ^ 2 / 2)) := by
        linear_combination (c j a ^ 2 / 2) * hMsC
      rw [hrewrite, norm_mul, Complex.norm_natCast]
      calc (m j : ℝ) * ‖Complex.exp (c j a * s j) - (1 + c j a * s j + (c j a * s j) ^ 2 / 2)‖
          ≤ (m j : ℝ) * (B * s j) ^ 3 := by
            refine mul_le_mul_of_nonneg_left (hexp.trans ?_) (Nat.cast_nonneg _)
            refine (mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial])).trans ?_
            exact pow_le_pow_left₀ (norm_nonneg _) hz 3
        _ = B ^ 3 * s j := by linear_combination (B ^ 3 * s j) * hMs
    · refine (hwC.const_mul (-((k : ℂ) ^ 2 / 2))).congr fun j => ?_
      rw [← hsum2 j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change _ = (Complex.I * k * x j a) ^ 2 / 2 * _
      linear_combination (-((k : ℂ) ^ 2 * (x j a : ℂ) ^ 2 / 2 *
        ((W j)ᴴ * (𝒮 j).apply (ketBra (U j) (U j)) * W j) a a)) * Complex.I_sq
  have hmiddle : ∀ (P R : ∀ j, Fin (dIn j) → ℂ), (∀ j, IsUnitVec (P j)) → (∀ j, IsUnitVec (R j)) →
      ∀ v : ℂ, Tendsto (fun j => (X j * (𝒮 j).apply (ketBra (P j) (R j))).trace) atTop (𝓝 v) →
      Tendsto (fun j => ∑ a, (m j : ℂ) * (s j : ℂ) * (Complex.exp (c j a * (s j : ℂ)) - 1) *
        ((W j)ᴴ * (𝒮 j).apply (ketBra (P j) (R j)) * W j) a a) atTop (𝓝 (Complex.I * k * v)) := by
    intro P R hP hR v hv
    refine tendsto_weighted_sum (h := fun j a => c j a) (ε := fun j => B ^ 2 * s j)
      (fun j => hweight j (hP j) (hR j)) (by simpa using hs.const_mul (B ^ 2)) ?_ ?_
    · filter_upwards [hstep] with j ⟨hj, hMs, hBs⟩ a
      have hMsC : (m j : ℂ) * s j * s j = 1 := by exact_mod_cast hMs
      have hz := hnorm j a hj
      have hexp := Complex.norm_exp_sub_one_sub_id_le (x := c j a * (s j : ℂ)) (hz.trans hBs)
      have hrewrite : (m j : ℂ) * s j * (Complex.exp (c j a * s j) - 1) - c j a =
          (m j : ℂ) * s j * (Complex.exp (c j a * s j) - 1 - c j a * s j) := by
        linear_combination (c j a) * hMsC
      rw [hrewrite, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hj.le]
      calc (m j : ℝ) * s j * ‖Complex.exp (c j a * s j) - 1 - c j a * s j‖
          ≤ (m j : ℝ) * s j * (B * s j) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (hexp.trans ?_) (by positivity)
            exact pow_le_pow_left₀ (norm_nonneg _) hz 2
        _ = B ^ 2 * s j := by linear_combination (B ^ 2 * s j) * hMs
    · refine (hv.const_mul (Complex.I * k)).congr fun j => ?_
      rw [← hsum1 j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change _ = Complex.I * k * x j a * _
      ring
  have hlast : Tendsto (fun j => ∑ a, Complex.exp (c j a * (s j : ℂ)) *
      ((W j)ᴴ * (𝒮 j).apply (ketBra (V j) (V j)) * W j) a a) atTop (𝓝 1) := by
    refine tendsto_weighted_sum (h := fun _ _ => 1) (ε := fun j => 2 * B * s j)
      (fun j => hweight j (hUV j).2.1 (hUV j).2.1) (by simpa using hs.const_mul (2 * B)) ?_ ?_
    · filter_upwards [hstep] with j ⟨hj, _, hBs⟩ a
      have hz := hnorm j a hj
      have hexp := Complex.norm_exp_sub_one_sub_id_le (x := c j a * (s j : ℂ)) (hz.trans hBs)
      have hBs₀ : 0 ≤ B * s j := mul_nonneg hB₀ hj.le
      calc ‖Complex.exp (c j a * s j) - 1‖
          = ‖(Complex.exp (c j a * s j) - 1 - c j a * s j) + c j a * s j‖ := by rw [sub_add_cancel]
        _ ≤ ‖Complex.exp (c j a * s j) - 1 - c j a * s j‖ + ‖c j a * (s j : ℂ)‖ := norm_add_le _ _
        _ ≤ (B * s j) ^ 2 + B * s j :=
            add_le_add (hexp.trans (pow_le_pow_left₀ (norm_nonneg _) hz 2)) hz
        _ ≤ 2 * B * s j := by nlinarith
    · refine tendsto_const_nhds.congr fun j => ?_
      simp only [one_mul]
      rw [sum_conj_apply_ketBra_diag (𝒮 j) (hW j), innerC_self_eq_normSq, (hUV j).2.1, Complex.ofReal_one]
  have hlimit := ((hfirst.add ((hmiddle V U (fun j => (hUV j).2.1) (fun j => (hUV j).1) μ₀
    (hμ.congr fun j => (hcross j).symm)).const_mul (ζ : ℂ))).add
    ((hmiddle U V (fun j => (hUV j).1) (fun j => (hUV j).2.1) (conj μ₀)
      (hμ'.congr fun j => (hcross' j).symm)).const_mul (ξ : ℂ))).add (hlast.const_mul ((ζ : ℂ) * ξ))
  have hvalue : -((k : ℂ) ^ 2 / 2) * w₀ + ζ * (Complex.I * k * μ₀) + ξ * (Complex.I * k * conj μ₀) +
      ζ * ξ * 1 = ξ * ζ - k ^ 2 * w₀ / 2 + Complex.I * k * (ξ * conj μ₀ + ζ * μ₀) := by ring
  rw [hvalue] at hlimit
  have hpow := tendsto_one_add_pow_exp_of_tendsto_mul hm (hlimit.congr' (by
    filter_upwards [hm.eventually_gt_atTop 0] with j hj
    exact (scaled_factor_eq (𝒮 j) (hUV j) (hW j) (x j) (hX j) (hmean j) ξ ζ k hj).symm))
  refine hpow.congr fun j => ?_
  rw [sum_exp_mul_transitionWeight, add_sub_cancel]

end DepolarizingCriterion
