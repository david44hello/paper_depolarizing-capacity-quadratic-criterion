-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.GoodSubspace
public import DepolarizingCriterion.Capacity.OneShotDecoder
public import DepolarizingCriterion.Capacity.ProtocolReduction

/-!
# An encoder from an operator that is nearly isometric

If a decoder recovers the maximally entangled state from the pure input `(1 ⊗ E₀) Φ`, then `E₀` is close to
its polar part, and the polar part is an encoder.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace DepolarizingCriterion

/-! ## Functions of a positive matrix -/

private def spectralMat {K : ℕ} (V : Mat K) (d : Fin K → ℝ) : Mat K :=
  V * Matrix.diagonal (fun i => (d i : ℂ)) * Vᴴ

private theorem exists_spectral {K : ℕ} {P : Mat K} (hP : P.PosSemidef) :
    ∃ (V : Mat K) (p : Fin K → ℝ), Vᴴ * V = 1 ∧ (∀ i, 0 ≤ p i) ∧ P = spectralMat V p :=
  ⟨_, _, eigenvectorUnitary_unitary hP.1, hP.eigenvalues_nonneg, eq_conj_diagonal_eigenvalues hP.1⟩

private theorem spectralMat_mul {K : ℕ} {V : Mat K} (hV : Vᴴ * V = 1) (d e : Fin K → ℝ) :
    spectralMat V d * spectralMat V e = spectralMat V fun i => d i * e i := by
  unfold spectralMat
  calc _ = V * (Matrix.diagonal (fun i => (d i : ℂ)) * (Vᴴ * V) * Matrix.diagonal (fun i => (e i : ℂ))) * Vᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        simp only [Complex.ofReal_mul]

private theorem spectralMat_conjTranspose {K : ℕ} (V : Mat K) (d : Fin K → ℝ) :
    (spectralMat V d)ᴴ = spectralMat V d := by
  unfold spectralMat
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  funext i
  exact Complex.conj_ofReal _

private theorem spectralMat_one {K : ℕ} {V : Mat K} (hV : Vᴴ * V = 1) :
    spectralMat V (fun _ => 1) = 1 := by
  unfold spectralMat
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
  exact conjTranspose_mul_eq_one_comm hV

private theorem spectralMat_sub {K : ℕ} (V : Mat K) (d e : Fin K → ℝ) :
    spectralMat V d - spectralMat V e = spectralMat V fun i => d i - e i := by
  unfold spectralMat
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  simp only [Complex.ofReal_sub]

private theorem spectralMat_trace {K : ℕ} {V : Mat K} (hV : Vᴴ * V = 1) (d : Fin K → ℝ) :
    (spectralMat V d).trace = ((∑ i, d i : ℝ) : ℂ) := by
  unfold spectralMat
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.trace_diagonal]
  push_cast
  rfl

private theorem spectralMat_posSemidef {K : ℕ} (V : Mat K) {d : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (spectralMat V d).PosSemidef := by
  unfold spectralMat
  refine (Matrix.PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same V
  change (0 : ℂ) ≤ (d i : ℂ)
  exact_mod_cast hd i

/-! ## Hilbert-Schmidt norms -/

private theorem conjTranspose_mul_self_diag {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℂ) (i : Fin n) :
    (Yᴴ * Y) i i = ((∑ k, Complex.normSq (Y k i) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by
    rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj]

private theorem trace_conjTranspose_mul_self {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℂ) :
    (Yᴴ * Y).trace = ((∑ k, ∑ i, Complex.normSq (Y k i) : ℝ) : ℂ) := by
  rw [Matrix.trace, Finset.sum_comm, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => conjTranspose_mul_self_diag Y i

/-- A channel keeps the norm of every column, summed over the Kraus operators. -/
private theorem sum_normSq_column {M K n : ℕ} (𝒯 : QuantumChannel M K) (Y : Matrix (Fin M) (Fin n) ℂ)
    (i : Fin n) : ∑ j, ∑ k, Complex.normSq ((𝒯.kraus j * Y) k i) = ∑ k, Complex.normSq (Y k i) := by
  have h : ∑ j, (𝒯.kraus j * Y)ᴴ * (𝒯.kraus j * Y) = Yᴴ * Y := by
    calc _ = Yᴴ * (∑ j, (𝒯.kraus j)ᴴ * 𝒯.kraus j) * Y := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [𝒯.trace_preserving, Matrix.mul_one]
  have hentry := congrFun (congrFun h i) i
  simp only [Matrix.sum_apply, conjTranspose_mul_self_diag] at hentry
  exact_mod_cast hentry

private theorem normSq_trace_le {K : ℕ} (X : Mat K) :
    Complex.normSq X.trace ≤ K * ∑ k, ∑ i, Complex.normSq (X k i) := by
  have h := normSq_sum_mul_le (fun _ : Fin K => (1 : ℂ)) fun i => X i i
  simp only [one_mul, map_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K))
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun k => Complex.normSq (X i k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

/-! ## The polar part -/

/-- Polar decomposition with a contraction: `E₀ = U P` on the support of `P`. -/
theorem exists_polar {M K : ℕ} (E₀ : Matrix (Fin M) (Fin K) ℂ) :
    ∃ (U : Matrix (Fin M) (Fin K) ℂ) (P : Mat K), P.PosSemidef ∧ (1 - Uᴴ * U).PosSemidef ∧ E₀ = U * P ∧
      ∑ i, ∑ j, Complex.normSq ((U - E₀) i j) ≤ ((1 - P) * (1 - P)).trace.re ∧
      (P * P).trace = (E₀ᴴ * E₀).trace := by
  obtain ⟨V, l, hV, hl, hEE⟩ := exists_spectral (Matrix.posSemidef_conjTranspose_mul_self E₀)
  have hsandwich : ∀ d : Fin K → ℝ, (E₀ * spectralMat V d)ᴴ * (E₀ * spectralMat V d) =
      spectralMat V fun i => d i * l i * d i := by
    intro d
    rw [Matrix.conjTranspose_mul, spectralMat_conjTranspose]
    calc _ = spectralMat V d * (E₀ᴴ * E₀) * spectralMat V d := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hEE, spectralMat_mul hV, spectralMat_mul hV]
  set s : Fin K → ℝ := fun i => Real.sqrt (l i) with hs
  have hss : ∀ i, s i * s i = l i := fun i => Real.mul_self_sqrt (hl i)
  have hE₀ : E₀ * spectralMat V (fun _ => 1) = E₀ := by rw [spectralMat_one hV, Matrix.mul_one]
  refine ⟨E₀ * spectralMat V fun i => (s i)⁻¹, spectralMat V s,
    spectralMat_posSemidef V fun i => Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
  · rw [hsandwich, ← spectralMat_one hV, spectralMat_sub]
    refine spectralMat_posSemidef V fun i => ?_
    rw [← hss]
    by_cases h : s i = 0
    · rw [h]
      norm_num
    · field_simp
      norm_num
  · have hrest : E₀ * spectralMat V (fun i => 1 - (s i)⁻¹ * s i) = 0 := by
      rw [← Matrix.conjTranspose_mul_self_eq_zero, hsandwich]
      have hzero : (fun i => (1 - (s i)⁻¹ * s i) * l i * (1 - (s i)⁻¹ * s i)) = fun _ => 0 := by
        funext i
        rw [← hss]
        by_cases h : s i = 0
        · rw [h]
          norm_num
        · rw [inv_mul_cancel₀ h]
          norm_num
      rw [hzero]
      unfold spectralMat
      simp only [Complex.ofReal_zero, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
    rw [← spectralMat_sub, Matrix.mul_sub, hE₀, sub_eq_zero] at hrest
    rw [Matrix.mul_assoc, spectralMat_mul hV]
    exact hrest
  · have hdifference : E₀ * spectralMat V (fun i => (s i)⁻¹) - E₀ = E₀ * spectralMat V fun i => (s i)⁻¹ - 1 := by
      rw [← spectralMat_sub, Matrix.mul_sub, hE₀]
    have hleft : ∑ i, ∑ j, Complex.normSq ((E₀ * spectralMat V (fun i => (s i)⁻¹) - E₀) i j) =
        ∑ i, ((s i)⁻¹ - 1) * l i * ((s i)⁻¹ - 1) := by
      have h := trace_conjTranspose_mul_self (E₀ * spectralMat V (fun i => (s i)⁻¹) - E₀)
      rw [hdifference, hsandwich, spectralMat_trace hV] at h
      rw [hdifference]
      exact_mod_cast h.symm
    rw [hleft, ← spectralMat_one hV, spectralMat_sub, spectralMat_mul hV, spectralMat_trace hV, Complex.ofReal_re]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hss]
    by_cases h : s i = 0
    · rw [h]
      norm_num
    · refine le_of_eq ?_
      field_simp
  · rw [hEE, spectralMat_mul hV]
    simp only [hss]

/-- No channel gets more than the overlap of `P` with the identity. -/
theorem sum_normSq_trace_le {M K : ℕ} (𝒯 : QuantumChannel M K) {U : Matrix (Fin M) (Fin K) ℂ} {P : Mat K}
    (hP : P.PosSemidef) (hU : (1 - Uᴴ * U).PosSemidef) :
    ∑ j, Complex.normSq (𝒯.kraus j * (U * P)).trace ≤ P.trace.re ^ 2 := by
  obtain ⟨V, p, hV, hp, rfl⟩ := exists_spectral hP
  rw [spectralMat_trace hV, Complex.ofReal_re]
  set c : Fin 𝒯.numKraus → Fin K → ℂ := fun j i => (Vᴴ * (𝒯.kraus j * (U * V))) i i with hc
  have htrace : ∀ j, (𝒯.kraus j * (U * spectralMat V p)).trace = ∑ i, (p i : ℂ) * c j i := by
    intro j
    have h : 𝒯.kraus j * (U * spectralMat V p) =
        (𝒯.kraus j * (U * V)) * Matrix.diagonal (fun i => (p i : ℂ)) * Vᴴ := by
      unfold spectralMat
      simp only [Matrix.mul_assoc]
    rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, mul_comm]
  have hweighted : ∀ j, Complex.normSq (∑ i, (p i : ℂ) * c j i) ≤
      (∑ i, p i) * ∑ i, p i * Complex.normSq (c j i) := by
    intro j
    have h := normSq_sum_mul_le (fun i => (Real.sqrt (p i) : ℂ)) fun i => (Real.sqrt (p i) : ℂ) * c j i
    simp only [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp _), Complex.normSq_ofReal,
      Complex.normSq_mul] at h
    exact h
  have hcolumn : ∀ i, ∑ j, Complex.normSq (c j i) ≤ 1 := by
    intro i
    have hunit : ∑ k, Complex.normSq (Vᴴ i k) = 1 := by
      have h := conjTranspose_mul_self_diag V i
      rw [hV, Matrix.one_apply_eq] at h
      have h' : ∑ k, Complex.normSq (V k i) = 1 := by exact_mod_cast h.symm
      rw [← h']
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
    have hterm : ∀ j, Complex.normSq (c j i) ≤ ∑ k, Complex.normSq ((𝒯.kraus j * (U * V)) k i) := by
      intro j
      have h := normSq_sum_mul_le (fun k => Vᴴ i k) fun k => (𝒯.kraus j * (U * V)) k i
      rw [hunit, one_mul] at h
      exact h
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [sum_normSq_column]
    have hdiag : (Vᴴ * (1 - Uᴴ * U) * V : Mat K) i i = 1 - ((U * V)ᴴ * (U * V)) i i := by
      have h : Vᴴ * (1 - Uᴴ * U) * V = 1 - (U * V)ᴴ * (U * V) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [h, Matrix.sub_apply, Matrix.one_apply_eq]
    have hnonneg := (hU.conjTranspose_mul_mul_same V).diag_nonneg (i := i)
    rw [hdiag, conjTranspose_mul_self_diag, sub_nonneg] at hnonneg
    exact_mod_cast hnonneg
  have hsum : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => hp i
  calc ∑ j, Complex.normSq (𝒯.kraus j * (U * spectralMat V p)).trace
      ≤ ∑ j, (∑ i, p i) * ∑ i, p i * Complex.normSq (c j i) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [htrace]
        exact hweighted j
    _ = (∑ i, p i) * ∑ i, p i * ∑ j, Complex.normSq (c j i) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ (∑ i, p i) * ∑ i, p i := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hsum
        exact mul_le_of_le_one_right (hp i) (hcolumn i)
    _ = (∑ i, p i) ^ 2 := by ring

private theorem normSq_add_ge (b c : ℂ) {s : ℝ} (hs : 0 < s) :
    (1 - s) * Complex.normSq b - s⁻¹ * Complex.normSq c ≤ Complex.normSq (b + c) := by
  have h : 0 ≤ s⁻¹ * Complex.normSq ((s : ℂ) * b + c) :=
    mul_nonneg (inv_nonneg.mpr hs.le) (Complex.normSq_nonneg _)
  have hcancel : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h ⊢
  have hexpand : s⁻¹ * ((s * b.re + c.re) * (s * b.re + c.re) + (s * b.im + c.im) * (s * b.im + c.im)) =
      s * (b.re * b.re + b.im * b.im) + 2 * (b.re * c.re + b.im * c.im) +
        s⁻¹ * (c.re * c.re + c.im * c.im) := by
    field_simp
    ring
  rw [hexpand] at h
  nlinarith [mul_self_nonneg c.re, mul_self_nonneg c.im]

/-- **An encoder.** `E₀` has the norm of an isometry, and the decoder `𝒯` gets the fidelity `1 - ε` from it. -/
theorem exists_encoder {M K : ℕ} (hK : 0 < K) (𝒯 : QuantumChannel M K) (E₀ : Matrix (Fin M) (Fin K) ℂ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hnorm : (E₀ᴴ * E₀).trace.re = K)
    (h : 1 - ε ≤ ((K : ℝ) ^ 2)⁻¹ * ∑ j, Complex.normSq (𝒯.kraus j * E₀).trace) :
    ∃ ℰ : QuantumChannel K M, 1 - 4 * Real.sqrt ε ≤ entanglementFidelity (𝒯.comp ℰ) := by
  classical
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨U, P, hP, hU, hpolar, hdistance, hPP⟩ := exists_polar E₀
  set τ : ℝ := P.trace.re with hτ
  have hτ0 : 0 ≤ τ := (Complex.le_def.mp hP.trace_nonneg).1
  have hτK : (1 - ε) * K ≤ τ := by
    have hbound : ∑ j, Complex.normSq (𝒯.kraus j * E₀).trace ≤ τ ^ 2 := by
      rw [hpolar]
      exact sum_normSq_trace_le 𝒯 hP hU
    have hle := h.trans (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ ((K : ℝ) ^ 2)⁻¹))
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at hle
    by_contra hlt
    have hlt' := not_le.mp hlt
    have h1 : 0 ≤ 1 - ε := by linarith
    have hsq : τ ^ 2 < ((1 - ε) * K) ^ 2 := pow_lt_pow_left₀ hlt' hτ0 two_ne_zero
    have hsmall : ((1 - ε) * K) ^ 2 ≤ (1 - ε) * (K : ℝ) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hclose : ∑ i, ∑ j, Complex.normSq ((U - E₀) i j) ≤ 2 * ε * K := by
    refine hdistance.trans ?_
    have hexpand : ((1 - P) * (1 - P)).trace.re = K - 2 * τ + K := by
      have hproduct : (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      rw [hproduct, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hPP, Matrix.trace_one, Fintype.card_fin,
        Complex.add_re, Complex.sub_re, Complex.sub_re, hnorm, Complex.natCast_re]
      ring
    rw [hexpand]
    linarith
  have hM : Nonempty (Fin M) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hzero : (E₀ᴴ * E₀).trace.re = 0 := by
      have h0 : E₀ᴴ * E₀ = 0 := by
        ext i j
        rw [Matrix.mul_apply]
        exact Finset.sum_of_isEmpty _
      rw [h0, Matrix.trace_zero, Complex.zero_re]
    linarith
  obtain ⟨C, hCinl, hC⟩ := exists_completion (fun _ : Unit => U) (by rwa [Fintype.sum_unique])
  set e := (Fintype.equivFin (Unit ⊕ Fin K)).symm with he
  let ℰ : QuantumChannel K M := ⟨Fintype.card (Unit ⊕ Fin K), fun k => C (e k), by
    rw [e.sum_comp fun j => (C j)ᴴ * C j, hC]⟩
  refine ⟨ℰ, ?_⟩
  have hfidelity : ((K : ℝ) ^ 2)⁻¹ * ∑ j, Complex.normSq (𝒯.kraus j * U).trace ≤
      entanglementFidelity (𝒯.comp ℰ) := by
    unfold entanglementFidelity
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum : ∑ j, Complex.normSq ((𝒯.comp ℰ).kraus j).trace =
        ∑ j, ∑ i, Complex.normSq (𝒯.kraus j * C i).trace := by
      change ∑ k : Fin (𝒯.numKraus * Fintype.card (Unit ⊕ Fin K)), Complex.normSq
        (𝒯.kraus (finProdFinEquiv.symm k).1 * C (e (finProdFinEquiv.symm k).2)).trace = _
      rw [sum_finProd]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Equiv.symm_apply_apply]
      exact e.sum_comp fun i => Complex.normSq (𝒯.kraus j * C i).trace
    rw [hsum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← hCinl ()]
    exact Finset.single_le_sum (f := fun i => Complex.normSq (𝒯.kraus j * C i).trace)
      (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ (Sum.inl ()))
  refine le_trans ?_ hfidelity
  set s : ℝ := Real.sqrt ε with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hε
  have hss : s * s = ε := Real.mul_self_sqrt hε.le
  have hs1 : s ≤ 1 := by
    rw [hs]
    exact Real.sqrt_le_one.mpr hε1
  have herror : ∑ j, Complex.normSq (𝒯.kraus j * (U - E₀)).trace ≤ K * (2 * ε * K) := by
    calc ∑ j, Complex.normSq (𝒯.kraus j * (U - E₀)).trace
        ≤ ∑ j, K * ∑ k, ∑ i, Complex.normSq ((𝒯.kraus j * (U - E₀)) k i) :=
          Finset.sum_le_sum fun j _ => normSq_trace_le _
      _ = K * ∑ i, ∑ k, Complex.normSq ((U - E₀) k i) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => sum_normSq_column 𝒯 (U - E₀) i
      _ ≤ _ := by
          rw [Finset.sum_comm]
          exact mul_le_mul_of_nonneg_left hclose hK0.le
  have hsplit : (1 - s) * ∑ j, Complex.normSq (𝒯.kraus j * E₀).trace -
      s⁻¹ * ∑ j, Complex.normSq (𝒯.kraus j * (U - E₀)).trace ≤
      ∑ j, Complex.normSq (𝒯.kraus j * U).trace := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hdecompose : (𝒯.kraus j * U).trace = (𝒯.kraus j * E₀).trace + (𝒯.kraus j * (U - E₀)).trace := by
      rw [← Matrix.trace_add, ← Matrix.mul_add, add_sub_cancel]
    rw [hdecompose]
    exact normSq_add_ge _ _ hs0
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h ⊢
  have hfirst : (1 - s) * ((1 - ε) * (K : ℝ) ^ 2) ≤ (1 - s) * ∑ j, Complex.normSq (𝒯.kraus j * E₀).trace :=
    mul_le_mul_of_nonneg_left h (by linarith)
  have hsecond : s⁻¹ * ∑ j, Complex.normSq (𝒯.kraus j * (U - E₀)).trace ≤ 2 * s * (K : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left herror (inv_nonneg.mpr hs0.le)).trans (le_of_eq ?_)
    rw [← hss]
    field_simp
  have hnumber : (1 - 4 * s) * (K : ℝ) ^ 2 ≤ (1 - s) * ((1 - ε) * (K : ℝ) ^ 2) - 2 * s * (K : ℝ) ^ 2 := by
    have hscalar : 1 - 4 * s ≤ (1 - s) * (1 - ε) - 2 * s := by
      rw [← hss]
      nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hs1), mul_nonneg (mul_nonneg hs0.le hs0.le) hs0.le]
    calc (1 - 4 * s) * (K : ℝ) ^ 2 ≤ ((1 - s) * (1 - ε) - 2 * s) * (K : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hscalar (by positivity)
      _ = _ := by ring
  linarith

end DepolarizingCriterion
