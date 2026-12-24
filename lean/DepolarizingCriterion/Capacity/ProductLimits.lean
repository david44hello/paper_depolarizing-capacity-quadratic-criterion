-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Foundations.PhaseCancellation
public import Mathlib

/-!
# Product vectors near a base vector, and the limit of their transition amplitudes (Section 2.2)

For an orthonormal pair `U, V` the vectors `((U + (ξ / √M) V))^{⊗ M}` play the role of coherent states. A
sum of `M` independent copies of a centered observable `X`, divided by `√M`, has Gaussian transition
amplitudes between them in the limit `M → ∞`.
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate
open Filter Topology

namespace DepolarizingCriterion

/-- The product vector `(U + (ξ / √M) V)^{⊗ M}`. -/
noncomputable def productVec {d : ℕ} (U V : Fin d → ℂ) (ξ : ℝ) (M : ℕ) : Fin (d ^ M) → ℂ :=
  vecTensorPow (U + ((ξ / Real.sqrt M : ℝ) : ℂ) • V) M

/-- The value `(x (e 1) + ... + x (e M)) / √M` of the normalized sum at the multi-index `e`. -/
noncomputable def sumOutcome {d : ℕ} (x : Fin d → ℝ) (M : ℕ) (e : Fin (d ^ M)) : ℝ :=
  (∑ r, x (finPowEquiv d M e r)) / Real.sqrt M

/-- The transition weight `⟨e| 𝒮^{⊗M}(|v_ζ⟩⟨v_ξ|) |e⟩` in the product basis that belongs to the columns
of `W`. -/
noncomputable def transitionWeight {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) (U V : Fin dIn → ℂ)
    (W : Mat dOut) (ξ ζ : ℝ) (M : ℕ) (e : Fin (dOut ^ M)) : ℂ :=
  ((matTensorPow W M)ᴴ * (𝒮.tensorPow M).apply (ketBra (productVec U V ζ M) (productVec U V ξ M)) *
    matTensorPow W M) e e

/-- The diagonal entries of a product channel output between two product vectors, in a product basis. -/
theorem matTensorPow_conj_apply_ketBra {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (a c : Fin dIn → ℂ) (U : Mat dOut) (n : ℕ) :
    ∀ idx : Fin (dOut ^ n),
      ((matTensorPow U n)ᴴ * (𝒯.tensorPow n).apply (ketBra (vecTensorPow a n) (vecTensorPow c n)) *
        matTensorPow U n) idx idx =
      ∏ r : Fin n, (Uᴴ * 𝒯.apply (ketBra a c) * U) (finPowEquiv dOut n idx r)
        (finPowEquiv dOut n idx r) := by
  induction n with
  | zero =>
    change ∀ idx : Fin 1,
      ((1 : Mat 1)ᴴ * (QuantumChannel.id 1).apply (ketBra (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)) *
        (1 : Mat 1)) idx idx = 1
    intro idx
    have hid : (QuantumChannel.id 1).apply (ketBra (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)) =
        ketBra (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) := by
      unfold QuantumChannel.apply QuantumChannel.id; simp
    rw [hid]
    fin_cases idx
    simp [ketBra]
  | succ n ih =>
    change ∀ idx : Fin (dOut ^ n * dOut),
      ((kronMat (matTensorPow U n) U)ᴴ *
        ((𝒯.tensorPow n).tensor 𝒯).apply
          (ketBra (kronVec (vecTensorPow a n) a) (kronVec (vecTensorPow c n) c)) *
        kronMat (matTensorPow U n) U) idx idx =
      ∏ r : Fin (n + 1), (Uᴴ * 𝒯.apply (ketBra a c) * U) (finPowEquiv dOut (n + 1) idx r)
        (finPowEquiv dOut (n + 1) idx r)
    intro idx
    rw [ketBra_kronVec, QuantumChannel.apply_tensor_kron, kronMat_conjTranspose, kronMat_mul,
      kronMat_mul]
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [Fin.prod_univ_castSucc]
    simp only [finPowEquiv_succ_castSucc, finPowEquiv_succ_last]
    rw [ih]

/-- The Fourier sum of the transition weights is an `M`-th power. -/
theorem sum_exp_mul_transitionWeight {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) (U V : Fin dIn → ℂ)
    (W : Mat dOut) (x : Fin dOut → ℝ) (ξ ζ k : ℝ) (M : ℕ) :
    ∑ e, Complex.exp (Complex.I * k * sumOutcome x M e) * transitionWeight 𝒮 U V W ξ ζ M e =
      (∑ a, Complex.exp (Complex.I * k * (x a / Real.sqrt M : ℝ)) *
        (Wᴴ * 𝒮.apply (ketBra (U + ((ζ / Real.sqrt M : ℝ) : ℂ) • V)
          (U + ((ξ / Real.sqrt M : ℝ) : ℂ) • V)) * W) a a) ^ M := by
  have hweight : ∀ e : Fin (dOut ^ M), Complex.exp (Complex.I * k * sumOutcome x M e) *
      transitionWeight 𝒮 U V W ξ ζ M e =
      ∏ r : Fin M, (fun a => Complex.exp (Complex.I * k * (x a / Real.sqrt M : ℝ)) *
        (Wᴴ * 𝒮.apply (ketBra (U + ((ζ / Real.sqrt M : ℝ) : ℂ) • V)
          (U + ((ξ / Real.sqrt M : ℝ) : ℂ) • V)) * W) a a) (finPowEquiv dOut M e r) := by
    intro e
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    unfold transitionWeight productVec
    rw [matTensorPow_conj_apply_ketBra]
    congr 2
    unfold sumOutcome
    rw [Finset.sum_div]
    push_cast
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun e _ => hweight e,
    (finPowEquiv dOut M).sum_comp (fun f : Fin M → Fin dOut => ∏ r : Fin M,
      (fun a => Complex.exp (Complex.I * k * (x a / Real.sqrt M : ℝ)) *
        (Wᴴ * 𝒮.apply (ketBra (U + ((ζ / Real.sqrt M : ℝ) : ℂ) • V)
          (U + ((ξ / Real.sqrt M : ℝ) : ℂ) • V)) * W) a a) (f r)),
    ← Fintype.prod_sum (fun (_ : Fin M) (a : Fin dOut) =>
      Complex.exp (Complex.I * k * (x a / Real.sqrt M : ℝ)) *
        (Wᴴ * 𝒮.apply (ketBra (U + ((ζ / Real.sqrt M : ℝ) : ℂ) • V)
          (U + ((ξ / Real.sqrt M : ℝ) : ℂ) • V)) * W) a a)]
  simp

/-- A weighted sum over the diagonal of `Wᴴ A W` is a trace. -/
theorem sum_mul_conj_diag {d : ℕ} (W A : Mat d) (u : Fin d → ℂ) :
    ∑ a, u a * (Wᴴ * A * W) a a = (W * Matrix.diagonal u * Wᴴ * A).trace := by
  have hcycle : (W * Matrix.diagonal u * Wᴴ * A).trace =
      (Matrix.diagonal u * (Wᴴ * A * W)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcycle, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul]

/-- The transition amplitude of a unitary observable is at most the product of the norms. -/
theorem normSq_trace_mul_apply_ketBra_le {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut) {Z : Mat dOut}
    (hZ : Z * Zᴴ = 1) (a c : Fin dIn → ℂ) :
    Complex.normSq (Z * 𝒮.apply (ketBra a c)).trace ≤ normSq c * normSq a := by
  rw [𝒮.trace_mul_apply, trace_mul_ketBra, innerC_mulVec_conjTranspose]
  refine (innerC_cauchy_schwarz _ _).trans (mul_le_mul_of_nonneg_right ?_ (normSq_nonneg a))
  have hschwarz := ((posSemidef_iff_innerC _).mp (kadison_schwarz_left 𝒮 Z)).2 c
  rw [hZ, 𝒮.adjoint_one, Matrix.sub_mulVec, Matrix.one_mulVec] at hschwarz
  have hsplit : innerC c (c - (𝒮.adjoint Z * (𝒮.adjoint Z)ᴴ).mulVec c) =
      ((normSq c : ℝ) : ℂ) - ((normSq ((𝒮.adjoint Z)ᴴ.mulVec c) : ℝ) : ℂ) := by
    rw [← innerC_self_eq_normSq, ← innerC_self_eq_normSq, ← Matrix.mulVec_mulVec,
      ← innerC_mulVec_conjTranspose]
    unfold innerC
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, ← Complex.ofReal_sub, Complex.ofReal_re] at hschwarz
  linarith

theorem innerC_add_left {d : ℕ} (u v w : Fin d → ℂ) :
    innerC (u + v) w = innerC u w + innerC v w := by
  unfold innerC
  simp only [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

/-- The norm of `U + t V` for an orthonormal pair and a real number `t`. -/
theorem normSq_add_smul {d : ℕ} {U V : Fin d → ℂ} (hUV : IsOrthonormalPair U V) (t : ℝ) :
    normSq (U + ((t : ℝ) : ℂ) • V) = 1 + t ^ 2 := by
  obtain ⟨hU, hV, hzero⟩ := hUV
  have hzero' : innerC V U = 0 := by
    rw [← innerC_conj_symm, hzero, star_zero]
  have hcomplex : ((normSq (U + ((t : ℝ) : ℂ) • V) : ℝ) : ℂ) = ((1 + t ^ 2 : ℝ) : ℂ) := by
    rw [← innerC_self_eq_normSq, innerC_add_right, innerC_add_left, innerC_add_left,
      innerC_smul_right, innerC_smul_right, innerC_smul_left, innerC_smul_left,
      innerC_self_eq_normSq, innerC_self_eq_normSq, hzero, hzero', hU, hV]
    simp
    ring
  exact_mod_cast hcomplex

/-- A bound that does not depend on the frequency `k`. -/
theorem norm_sum_exp_mul_transitionWeight_le {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut)
    {U V : Fin dIn → ℂ} (hUV : IsOrthonormalPair U V) {W : Mat dOut} (hW : Wᴴ * W = 1)
    (x : Fin dOut → ℝ) (ξ ζ k : ℝ) (M : ℕ) :
    ‖∑ e, Complex.exp (Complex.I * k * sumOutcome x M e) * transitionWeight 𝒮 U V W ξ ζ M e‖ ≤
      Real.exp ((ξ ^ 2 + ζ ^ 2) / 2) := by
  rw [sum_exp_mul_transitionWeight, norm_pow]
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simpa using Real.one_le_exp (by positivity : (0 : ℝ) ≤ (ξ ^ 2 + ζ ^ 2) / 2)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsqrt : Real.sqrt M ^ 2 = M := Real.sq_sqrt hMpos.le
  set u : Fin dOut → ℂ := fun a => Complex.exp (Complex.I * k * (x a / Real.sqrt M : ℝ)) with hu
  have hunit : ∀ a, u a * star (u a) = 1 := by
    intro a
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    have hrw : Complex.I * k * ((x a / Real.sqrt M : ℝ) : ℂ) =
        ((k * (x a / Real.sqrt M) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [hrw, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hWW : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hZ : (W * Matrix.diagonal u * Wᴴ) * (W * Matrix.diagonal u * Wᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    calc W * Matrix.diagonal u * Wᴴ * (W * (Matrix.diagonal (star u) * Wᴴ))
        = W * Matrix.diagonal u * (Wᴴ * W) * Matrix.diagonal (star u) * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (Matrix.diagonal u * Matrix.diagonal (star u)) * Wᴴ := by
          rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          have hone : (fun a => u a * (star u) a) = fun _ => (1 : ℂ) := funext fun a => hunit a
          rw [hone, Matrix.diagonal_one, Matrix.mul_one, hWW]
  have hsq := normSq_trace_mul_apply_ketBra_le 𝒮 hZ (U + ((ζ / Real.sqrt M : ℝ) : ℂ) • V)
    (U + ((ξ / Real.sqrt M : ℝ) : ℂ) • V)
  rw [← sum_mul_conj_diag, normSq_add_smul hUV, normSq_add_smul hUV, Complex.normSq_eq_norm_sq,
    div_pow, div_pow, hsqrt] at hsq
  set z : ℂ := ∑ a, u a * (Wᴴ * 𝒮.apply (ketBra (U + ((ζ / Real.sqrt M : ℝ) : ℂ) • V)
    (U + ((ξ / Real.sqrt M : ℝ) : ℂ) • V)) * W) a a with hz
  have hfactor : ‖z‖ ≤ Real.exp ((ξ ^ 2 + ζ ^ 2) / (2 * M)) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    have h₁ : 1 + ξ ^ 2 / M ≤ Real.exp (ξ ^ 2 / M) := by
      linarith [Real.add_one_le_exp (ξ ^ 2 / (M : ℝ))]
    have h₂ : 1 + ζ ^ 2 / M ≤ Real.exp (ζ ^ 2 / M) := by
      linarith [Real.add_one_le_exp (ζ ^ 2 / (M : ℝ))]
    calc ‖z‖ ^ 2 ≤ (1 + ξ ^ 2 / M) * (1 + ζ ^ 2 / M) := hsq
      _ ≤ Real.exp (ξ ^ 2 / M) * Real.exp (ζ ^ 2 / M) :=
          mul_le_mul h₁ h₂ (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((ξ ^ 2 + ζ ^ 2) / (2 * M)) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
  calc ‖z‖ ^ M ≤ Real.exp ((ξ ^ 2 + ζ ^ 2) / (2 * M)) ^ M :=
        pow_le_pow_left₀ (norm_nonneg _) hfactor M
    _ = Real.exp ((ξ ^ 2 + ζ ^ 2) / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

/-- The step `1 / √M` tends to zero. -/
theorem tendsto_inv_sqrt_nat : Tendsto (fun M : ℕ => ((Real.sqrt M)⁻¹ : ℝ)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- First-order expansion of the exponential along the steps `1 / √M`. -/
theorem tendsto_exp_first (c : ℂ) :
    Tendsto (fun M : ℕ => (M : ℂ) * ((Real.sqrt M)⁻¹ : ℝ) *
      (Complex.exp (c * ((Real.sqrt M)⁻¹ : ℝ)) - 1)) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun M : ℕ => ‖c‖ ^ 2 * (Real.sqrt M)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_sqrt_nat.const_mul (‖c‖ ^ 2)
  have hsmall : ∀ᶠ M : ℕ in atTop, ‖c‖ * (Real.sqrt M)⁻¹ < 1 := by
    have h := tendsto_inv_sqrt_nat.const_mul ‖c‖
    rw [mul_zero] at h
    exact h.eventually_lt_const one_pos
  refine squeeze_zero' (Eventually.of_forall fun M => norm_nonneg _) ?_ hbound
  filter_upwards [hsmall, eventually_gt_atTop 0] with M hM hMpos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  set s : ℝ := (Real.sqrt M)⁻¹ with hs
  have hspos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hMr)
  have hMs : (M : ℝ) * s * s = 1 := by
    rw [hs, mul_assoc, ← mul_inv, Real.mul_self_sqrt hMr.le, mul_inv_cancel₀ hMr.ne']
  have hMsC : (M : ℂ) * s * s = 1 := by exact_mod_cast hMs
  have hnorm : ‖c * (s : ℂ)‖ = ‖c‖ * s := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hspos.le]
  have hexp := Complex.norm_exp_sub_one_sub_id_le (x := c * (s : ℂ)) (by rw [hnorm]; exact hM.le)
  have hrewrite : (M : ℂ) * s * (Complex.exp (c * s) - 1) - c =
      (M : ℂ) * s * (Complex.exp (c * s) - 1 - c * s) := by
    linear_combination c * hMsC
  rw [hrewrite, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hspos.le]
  calc (M : ℝ) * s * ‖Complex.exp (c * s) - 1 - c * s‖ ≤ (M : ℝ) * s * (‖c‖ * s) ^ 2 := by
        rw [← hnorm]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ‖c‖ ^ 2 * s := by linear_combination (‖c‖ ^ 2 * s) * hMs

/-- Second-order expansion of the exponential along the steps `1 / √M`. -/
theorem tendsto_exp_second (c : ℂ) :
    Tendsto (fun M : ℕ => (M : ℂ) * (Complex.exp (c * ((Real.sqrt M)⁻¹ : ℝ)) - 1 -
      c * ((Real.sqrt M)⁻¹ : ℝ))) atTop (𝓝 (c ^ 2 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun M : ℕ => ‖c‖ ^ 3 * (Real.sqrt M)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_sqrt_nat.const_mul (‖c‖ ^ 3)
  have hsmall : ∀ᶠ M : ℕ in atTop, ‖c‖ * (Real.sqrt M)⁻¹ < 1 := by
    have h := tendsto_inv_sqrt_nat.const_mul ‖c‖
    rw [mul_zero] at h
    exact h.eventually_lt_const one_pos
  refine squeeze_zero' (Eventually.of_forall fun M => norm_nonneg _) ?_ hbound
  filter_upwards [hsmall, eventually_gt_atTop 0] with M hM hMpos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  set s : ℝ := (Real.sqrt M)⁻¹ with hs
  have hspos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hMr)
  have hMs : (M : ℝ) * s * s = 1 := by
    rw [hs, mul_assoc, ← mul_inv, Real.mul_self_sqrt hMr.le, mul_inv_cancel₀ hMr.ne']
  have hMsC : (M : ℂ) * s * s = 1 := by exact_mod_cast hMs
  have hnorm : ‖c * (s : ℂ)‖ = ‖c‖ * s := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hspos.le]
  have hexp := Complex.exp_bound (x := c * (s : ℂ)) (by rw [hnorm]; exact hM.le) (n := 3) (by norm_num)
  rw [hnorm] at hexp
  have hsum : ∑ m ∈ Finset.range 3, (c * (s : ℂ)) ^ m / (m.factorial : ℂ) =
      1 + c * s + (c * s) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hexp
  have hrewrite : (M : ℂ) * (Complex.exp (c * s) - 1 - c * s) - c ^ 2 / 2 =
      (M : ℂ) * (Complex.exp (c * s) - (1 + c * s + (c * s) ^ 2 / 2)) := by
    linear_combination (c ^ 2 / 2) * hMsC
  rw [hrewrite, norm_mul, Complex.norm_natCast]
  calc (M : ℝ) * ‖Complex.exp (c * s) - (1 + c * s + (c * s) ^ 2 / 2)‖
      ≤ (M : ℝ) * (‖c‖ * s) ^ 3 := by
        refine mul_le_mul_of_nonneg_left (hexp.trans ?_) hMr.le
        refine mul_le_of_le_one_right (by positivity) ?_
        norm_num [Nat.factorial]
    _ = ‖c‖ ^ 3 * s := by linear_combination (‖c‖ ^ 3 * s) * hMs

theorem ketBra_conjTranspose {d : ℕ} (v u : Fin d → ℂ) : (ketBra v u)ᴴ = ketBra u v := by
  ext i j
  simp [ketBra, Matrix.conjTranspose_apply, mul_comm]

theorem trace_ketBra {d : ℕ} (v u : Fin d → ℂ) : (ketBra v u).trace = innerC u v := by
  rw [← Matrix.one_mul (ketBra v u), trace_mul_ketBra, Matrix.one_mulVec]

theorem ketBra_add_smul {d : ℕ} (U V : Fin d → ℂ) (p q : ℝ) :
    ketBra (U + ((p : ℝ) : ℂ) • V) (U + ((q : ℝ) : ℂ) • V) =
      ketBra U U + (p : ℂ) • ketBra V U + (q : ℂ) • ketBra U V + ((p : ℂ) * q) • ketBra V V := by
  ext i j
  simp only [ketBra, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- **The limit of the transition amplitudes.** Let `X = W diag(x) Wᴴ` with `W` unitary, and let `X` have
mean `0` and second moment `w` in the state `𝒮(|U⟩⟨U|)` and the transition moment
`μ = Tr (X 𝒮(|V⟩⟨U|))`. Then the characteristic function of the normalized sum between the product vectors
with the parameters `ξ` and `ζ` tends to `exp(ξ ζ - k² w / 2 + i k (ξ μ̄ + ζ μ))`. -/
theorem tendsto_sum_exp_mul_transitionWeight {dIn dOut : ℕ} (𝒮 : QuantumChannel dIn dOut)
    {U V : Fin dIn → ℂ} (hUV : IsOrthonormalPair U V) {W X : Mat dOut} (hW : Wᴴ * W = 1)
    (x : Fin dOut → ℝ) (hX : X = W * Matrix.diagonal (fun a => (x a : ℂ)) * Wᴴ) {w : ℝ} {μ : ℂ}
    (hmean : (X * 𝒮.apply (ketBra U U)).trace = 0)
    (hsecond : (X * X * 𝒮.apply (ketBra U U)).trace = (w : ℂ))
    (hcross : (X * 𝒮.apply (ketBra V U)).trace = μ) (ξ ζ k : ℝ) :
    Tendsto (fun M : ℕ => ∑ e, Complex.exp (Complex.I * k * sumOutcome x M e) *
        transitionWeight 𝒮 U V W ξ ζ M e) atTop
      (𝓝 (Complex.exp (ξ * ζ - k ^ 2 * w / 2 + Complex.I * k * (ξ * conj μ + ζ * μ)))) := by
  have hXH : Xᴴ = X := by
    rw [hX, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 3
    ext a
    simp
  -- the diagonal entries of the four parts of the output
  let entry : (Fin dIn → ℂ) → (Fin dIn → ℂ) → Fin dOut → ℂ := fun P R a =>
    (Wᴴ * 𝒮.apply (ketBra P R) * W) a a
  have hWW : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hsum0 : ∀ P R, ∑ a, entry P R a = innerC R P := by
    intro P R
    have h := sum_mul_conj_diag W (𝒮.apply (ketBra P R)) (fun _ => 1)
    simp only [one_mul] at h
    change ∑ a, (Wᴴ * 𝒮.apply (ketBra P R) * W) a a = _
    rw [h, Matrix.diagonal_one, Matrix.mul_one, hWW, Matrix.one_mul, 𝒮.trace_apply, trace_ketBra]
  have hsum1 : ∀ P R, ∑ a, (x a : ℂ) * entry P R a = (X * 𝒮.apply (ketBra P R)).trace := by
    intro P R
    rw [hX]
    exact sum_mul_conj_diag W (𝒮.apply (ketBra P R)) (fun a => (x a : ℂ))
  have hsum2 : ∑ a, (x a : ℂ) ^ 2 * entry U U a = (w : ℂ) := by
    rw [← hsecond]
    have h := sum_mul_conj_diag W (𝒮.apply (ketBra U U)) (fun a => (x a : ℂ) ^ 2)
    refine h.trans ?_
    congr 2
    rw [hX]
    calc W * Matrix.diagonal (fun a => (x a : ℂ) ^ 2) * Wᴴ
        = W * (Matrix.diagonal (fun a => (x a : ℂ)) * Matrix.diagonal (fun a => (x a : ℂ))) * Wᴴ := by
          rw [Matrix.diagonal_mul_diagonal]; simp only [pow_two]
      _ = W * Matrix.diagonal (fun a => (x a : ℂ)) * (Wᴴ * W) *
            Matrix.diagonal (fun a => (x a : ℂ)) * Wᴴ := by
          rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hcross' : (X * 𝒮.apply (ketBra U V)).trace = conj μ := by
    rw [← hcross, ← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hXH,
      𝒮.apply_conjTranspose, ketBra_conjTranspose, Matrix.trace_mul_comm]
  obtain ⟨hU, hV, hUVzero⟩ := hUV
  have hUU1 : innerC U U = 1 := by rw [innerC_self_eq_normSq, hU]; simp
  have hVV1 : innerC V V = 1 := by rw [innerC_self_eq_normSq, hV]; simp
  have hVUzero : innerC V U = 0 := by rw [← innerC_conj_symm, hUVzero, star_zero]
  -- the scalar expansions
  let c : Fin dOut → ℂ := fun a => Complex.I * k * x a
  have hzero : ∀ a, Tendsto (fun M : ℕ => Complex.exp (c a * ((Real.sqrt M)⁻¹ : ℝ))) atTop (𝓝 1) := by
    intro a
    have hinner : Tendsto (fun M : ℕ => c a * (((Real.sqrt M)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_sqrt_nat
      simpa using h.const_mul (c a)
    have h := (Complex.continuous_exp.tendsto 0).comp hinner
    rw [Complex.exp_zero] at h
    exact h
  have hlimit : Tendsto (fun M : ℕ =>
      ∑ a, (M : ℂ) * (Complex.exp (c a * ((Real.sqrt M)⁻¹ : ℝ)) - 1 - c a * ((Real.sqrt M)⁻¹ : ℝ)) *
          entry U U a +
        ζ * ∑ a, (M : ℂ) * ((Real.sqrt M)⁻¹ : ℝ) * (Complex.exp (c a * ((Real.sqrt M)⁻¹ : ℝ)) - 1) *
          entry V U a +
        ξ * ∑ a, (M : ℂ) * ((Real.sqrt M)⁻¹ : ℝ) * (Complex.exp (c a * ((Real.sqrt M)⁻¹ : ℝ)) - 1) *
          entry U V a +
        ζ * ξ * ∑ a, Complex.exp (c a * ((Real.sqrt M)⁻¹ : ℝ)) * entry V V a) atTop
      (𝓝 (∑ a, c a ^ 2 / 2 * entry U U a + ζ * ∑ a, c a * entry V U a + ξ * ∑ a, c a * entry U V a +
        ζ * ξ * ∑ a, 1 * entry V V a)) := by
    refine ((Tendsto.add (Tendsto.add ?_ (Tendsto.const_mul _ ?_)) (Tendsto.const_mul _ ?_)).add
      (Tendsto.const_mul _ ?_))
    · exact tendsto_finsetSum _ fun a _ => (tendsto_exp_second (c a)).mul_const _
    · exact tendsto_finsetSum _ fun a _ => (tendsto_exp_first (c a)).mul_const _
    · exact tendsto_finsetSum _ fun a _ => (tendsto_exp_first (c a)).mul_const _
    · exact tendsto_finsetSum _ fun a _ => (hzero a).mul_const _
  have hvalue : ∑ a, c a ^ 2 / 2 * entry U U a + ζ * ∑ a, c a * entry V U a +
      ξ * ∑ a, c a * entry U V a + ζ * ξ * ∑ a, 1 * entry V V a =
      ξ * ζ - k ^ 2 * w / 2 + Complex.I * k * (ξ * conj μ + ζ * μ) := by
    have h₁ : ∑ a, c a ^ 2 / 2 * entry U U a = -((k : ℂ) ^ 2 / 2) * (w : ℂ) := by
      rw [← hsum2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (Complex.I * k * x a) ^ 2 / 2 * entry U U a = _
      linear_combination (k ^ 2 * (x a : ℂ) ^ 2 / 2 * entry U U a) * Complex.I_sq
    have h₂ : ∀ P R, ∑ a, c a * entry P R a = Complex.I * k * (X * 𝒮.apply (ketBra P R)).trace := by
      intro P R
      rw [← hsum1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by change Complex.I * k * x a * _ = _; ring
    have h₃ : ∑ a, 1 * entry V V a = 1 := by simp only [one_mul]; rw [hsum0, hVV1]
    rw [h₁, h₂, h₂, h₃, hcross, hcross']
    ring
  rw [hvalue] at hlimit
  have hpow := Complex.tendsto_one_add_pow_exp_of_tendsto
    (g := fun M : ℕ => ∑ a, Complex.exp (Complex.I * k * (x a / Real.sqrt M : ℝ)) *
      (Wᴴ * 𝒮.apply (ketBra (U + ((ζ / Real.sqrt M : ℝ) : ℂ) • V)
        (U + ((ξ / Real.sqrt M : ℝ) : ℂ) • V)) * W) a a - 1) (hlimit.congr' ?_)
  · refine hpow.congr fun M => ?_
    rw [sum_exp_mul_transitionWeight, add_sub_cancel]
  · filter_upwards [eventually_gt_atTop 0] with M hMpos
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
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

end DepolarizingCriterion
