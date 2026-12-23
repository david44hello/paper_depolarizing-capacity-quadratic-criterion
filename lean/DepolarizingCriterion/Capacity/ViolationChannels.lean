-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Paper.Definitions
public import DepolarizingCriterion.Capacity.Criterion
public import DepolarizingCriterion.Capacity.EntangledObservables
public import DepolarizingCriterion.Capacity.Filters
public import DepolarizingCriterion.Capacity.Violation

/-!
# CHSH violations and the quantum capacity (Section 4)

A channel that permits a CHSH value above two has positive capacity, at a rate that depends on the
violation only. The capacity vanishes exactly when no power of the channel permits a CHSH violation.
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion

/-! ## CHSH values -/

theorem le_chshScore {a b : ℕ} {ρ : Mat (a * b)} (hρ : IsDensityMatrix ρ) {A₀ A₁ : Mat a} {B₀ B₁ : Mat b}
    (hA₀ : IsHermContraction A₀) (hA₁ : IsHermContraction A₁) (hB₀ : IsHermContraction B₀)
    (hB₁ : IsHermContraction B₁) : (ρ * chshOp A₀ A₁ B₀ B₁).trace.re ≤ chshScore ρ := by
  refine le_csSup ⟨2 * Real.sqrt 2, ?_⟩ ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, rfl⟩
  rintro _ ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, rfl⟩
  exact trace_mul_le_of_sub_posSemidef hρ (chshOp_tsirelson_psd _ _ _ _ hA₀ hA₁ hB₀ hB₁)

/-- Bob's channel can be moved into his observables. -/
theorem trace_channel_mul_chshOp {a dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (ρ : Mat (a * dIn))
    (A₀ A₁ : Mat a) (B₀ B₁ : Mat dOut) :
    ((((QuantumChannel.id a).tensor 𝒯).apply ρ) * chshOp A₀ A₁ B₀ B₁).trace =
      (ρ * chshOp A₀ A₁ (𝒯.adjoint B₀) (𝒯.adjoint B₁)).trace := by
  rw [QuantumChannel.trace_apply_mul]
  congr 2
  unfold chshOp
  rw [QuantumChannel.adjoint_add, id_tensor_adjoint_kron, id_tensor_adjoint_kron]

theorem isHermContraction_adjoint {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) {B : Mat dOut}
    (hB : IsHermContraction B) : IsHermContraction (𝒯.adjoint B) := by
  refine ⟨?_, adjoint_contraction_sq 𝒯 hB⟩
  rw [Matrix.IsHermitian, 𝒯.adjoint_conjTranspose, hB.1.eq]

theorem isHermContraction_zero {d : ℕ} : IsHermContraction (0 : Mat d) :=
  ⟨Matrix.isHermitian_zero, by simpa using Matrix.PosSemidef.one⟩

theorem channelState_isDensityMatrix {a dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) {ρ : Mat (a * dIn)}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (channelState 𝒩 ρ) := by
  change IsDensityMatrix (((QuantumChannel.id a).tensor 𝒩).apply ρ)
  refine ⟨?_, ?_⟩
  · apply QuantumChannel.apply_posSemidef
    exact hρ.1
  · rw [QuantumChannel.trace_apply]
    exact hρ.2

private theorem violationChannels_trace_sum {ι : Type*} [Fintype ι] {d : ℕ}
    (A : ι → Mat d) :
    (∑ i, A i).trace = ∑ i, (A i).trace := by
  classical
  change (∑ j : Fin d, (∑ i : ι, A i) j j) =
    ∑ i : ι, ∑ j : Fin d, A i j j
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]

private theorem violationChannels_trace_smul_real {d : ℕ} (A : Mat d) (t : ℝ) :
    (((t : ℂ) • A).trace).re = t * A.trace.re := by
  have ht : ((t : ℂ) • A).trace = (t : ℂ) * A.trace := by
    change (∑ i : Fin d, (t : ℂ) * A i i) =
      (t : ℂ) * ∑ i : Fin d, A i i
    rw [Finset.mul_sum]
  rw [ht, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem violationChannels_zero_contraction {d : ℕ} :
    IsHermContraction (0 : Mat d) := by
  refine ⟨?_, ?_⟩
  · change (0 : Mat d)ᴴ = 0
    simp
  · simpa using (Matrix.PosSemidef.one : (1 : Mat d).PosSemidef)

/-- Finite averaging followed by normalization, for a real-quadratically homogeneous function. -/
private theorem violationChannels_exists_normalized_ge
    {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → Fin d → ℂ) (F : (Fin d → ℂ) → ℝ)
    (hF0 : F 0 = 0)
    (hFsmul : ∀ (w : Fin d → ℂ) (t : ℝ), F ((t : ℂ) • w) = t ^ 2 * F w)
    (hmass : ∑ i, normSq (v i) = 1)
    {I : ℝ} (hinfo : I ≤ ∑ i, F (v i)) :
    ∃ u : Fin d → ℂ, IsUnitVec u ∧ I ≤ F u := by
  classical
  have hsome : ∃ i, 0 < normSq (v i) := by
    by_contra h
    have hn : ∀ i, normSq (v i) ≤ 0 := by
      intro i
      exact le_of_not_gt (fun hi => h ⟨i, hi⟩)
    have hsum : ∑ i, normSq (v i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => hn i
    rw [hmass] at hsum
    norm_num at hsum
  have hex : ∃ i, 0 < normSq (v i) ∧ I * normSq (v i) ≤ F (v i) := by
    by_contra h
    have hlt : ∀ i, 0 < normSq (v i) → F (v i) < I * normSq (v i) := by
      intro i hi
      apply lt_of_not_ge
      intro hge
      exact h ⟨i, hi, hge⟩
    have hle : ∀ i, F (v i) ≤ I * normSq (v i) := by
      intro i
      by_cases hi : normSq (v i) = 0
      · have hz : v i = 0 := (normSq_eq_zero_iff (v i)).mp hi
        rw [hz, hF0]
        simp [normSq]
      · exact (hlt i (lt_of_le_of_ne (normSq_nonneg (v i)) (Ne.symm hi))).le
    obtain ⟨j, hj⟩ := hsome
    have hsum : (∑ i, F (v i)) < ∑ i, I * normSq (v i) :=
      Finset.sum_lt_sum (fun i _ => hle i)
        ⟨j, Finset.mem_univ j, hlt j hj⟩
    rw [← Finset.mul_sum, hmass, mul_one] at hsum
    exact (not_lt_of_ge hinfo) hsum
  obtain ⟨i, hi, hvalue⟩ := hex
  let t : ℝ := (Real.sqrt (normSq (v i)))⁻¹
  have hcancel : t ^ 2 * normSq (v i) = 1 := by
    dsimp only [t]
    rw [inv_pow, Real.sq_sqrt hi.le, inv_mul_cancel₀ hi.ne']
  have hunit : IsUnitVec ((t : ℂ) • v i) := by
    change normSq ((t : ℂ) • v i) = 1
    calc
      normSq ((t : ℂ) • v i) = t ^ 2 * normSq (v i) := by
        unfold normSq
        simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
        rw [← Finset.mul_sum]
        ring
      _ = 1 := hcancel
  refine ⟨(t : ℂ) • v i, hunit, ?_⟩
  rw [hFsmul]
  calc
    I = I * (t ^ 2 * normSq (v i)) := by rw [hcancel, mul_one]
    _ = t ^ 2 * (I * normSq (v i)) := by ring
    _ ≤ t ^ 2 * F (v i) :=
      mul_le_mul_of_nonneg_left hvalue (sq_nonneg t)

/-- A mixed input with a CHSH value above `2 + δ` can be replaced by a pure one. -/
theorem exists_pure_input_of_chshScore {a dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) {ρ : Mat (a * dIn)}
    (hρ : IsDensityMatrix ρ) {δ : ℝ} (hδ : 0 < δ) (hscore : 2 + δ ≤ chshScore (channelState 𝒩 ρ)) :
    ∃ φ : Fin (a * dIn) → ℂ, IsUnitVec φ ∧ 2 + δ / 2 ≤ chshScore (channelState 𝒩 (ketBra φ φ)) := by
  classical
  have hcut : 2 + δ / 2 < chshScore (channelState 𝒩 ρ) := by
    linarith
  have hnonempty : Set.Nonempty
      {v : ℝ | ∃ (A0 A1 : Mat a) (B0 B1 : Mat dOut),
        IsHermContraction A0 ∧ IsHermContraction A1 ∧
        IsHermContraction B0 ∧ IsHermContraction B1 ∧
        v = (channelState 𝒩 ρ * chshOp A0 A1 B0 B1).trace.re} := by
    refine ⟨(channelState 𝒩 ρ *
      chshOp (0 : Mat a) 0 (0 : Mat dOut) 0).trace.re,
      0, 0, 0, 0, ?_, ?_, ?_, ?_, rfl⟩
    all_goals exact violationChannels_zero_contraction
  obtain ⟨v, ⟨A0, A1, B0, B1, hA0, hA1, hB0, hB1, hv⟩, hvlt⟩ :=
    exists_lt_of_lt_csSup hnonempty hcut
  let O : Mat (a * dOut) := chshOp A0 A1 B0 B1
  let F : (Fin (a * dIn) → ℂ) → ℝ :=
    fun w => (referenceOutput 𝒩 w * O).trace.re
  have hFsmul : ∀ (w : Fin (a * dIn) → ℂ) (t : ℝ),
      F ((t : ℂ) • w) = t ^ 2 * F w := by
    intro w t
    dsimp only [F]
    rw [referenceOutput_smul, Matrix.smul_mul, violationChannels_trace_smul_real]
  have hF0 : F 0 = 0 := by
    simpa using hFsmul (0 : Fin (a * dIn) → ℂ) 0
  obtain ⟨B, hB⟩ := exists_eq_conjTranspose_mul_self hρ.1
  let w : Fin (a * dIn) → Fin (a * dIn) → ℂ :=
    fun k j => star (B k j)
  have hdecomp : ρ = ∑ k, ketBra (w k) (w k) := by
    rw [hB]
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ketBra, w,
      Matrix.sum_apply, Matrix.of_apply]
  have hmass : ∑ k, normSq (w k) = 1 := by
    have ht := congrArg Complex.re hρ.2
    rw [hdecomp, violationChannels_trace_sum] at ht
    simpa [trace_ketBra, innerC_self_eq_normSq] using ht
  have hvalue : v = ∑ k, F (w k) := by
    rw [hv]
    change ((((QuantumChannel.id a).tensor 𝒩).apply ρ) * O).trace.re = _
    rw [hdecomp, apply_sum, Finset.sum_mul, violationChannels_trace_sum]
    simp [F, referenceOutput]
  have havg : 2 + δ / 2 ≤ ∑ k, F (w k) := by
    rw [← hvalue]
    exact hvlt.le
  obtain ⟨φ, hφ, hφvalue⟩ :=
    violationChannels_exists_normalized_ge w F hF0 hFsmul hmass havg
  have hpure : IsDensityMatrix (ketBra φ φ) := by
    refine ⟨ketBra_self_posSemidef φ, ?_⟩
    rw [trace_ketBra]
    exact (isUnitVec_iff_innerC φ).mp hφ
  have hstate := channelState_isDensityMatrix 𝒩 hpure
  refine ⟨φ, hφ, hφvalue.trans ?_⟩
  change (channelState 𝒩 (ketBra φ φ) * O).trace.re ≤ sSup _
  apply le_csSup
  · refine ⟨2 * Real.sqrt 2, ?_⟩
    rintro _ ⟨A0', A1', B0', B1', hA0', hA1', hB0', hB1', rfl⟩
    exact trace_mul_le_of_sub_posSemidef hstate
      (chshOp_tsirelson_psd A0' A1' B0' B1' hA0' hA1' hB0' hB1')
  · exact ⟨A0, A1, B0, B1, hA0, hA1, hB0, hB1, rfl⟩

/-- The tensor-power input followed by a reference filter realizes the filtered output state. -/
private theorem violationChannels_localFilter_eq_referenceOutput
    {a dIn dOut r : ℕ} (𝒩 : QuantumChannel dIn dOut)
    (φ : Fin (a * dIn) → ℂ) (n : ℕ)
    (K : Matrix (Fin r) (Fin (a ^ n)) ℂ) :
    localFilter K (statePow (channelState 𝒩 (ketBra φ φ)) n) =
      referenceOutput (𝒩.tensorPow n)
        (kronRect K (1 : Mat (dIn ^ n)) *ᵥ
          (fun p : Fin (a ^ n * dIn ^ n) =>
            ∏ s : Fin n, φ (pairDigit a dIn n p s))) := by
  rw [show channelState 𝒩 (ketBra φ φ) = referenceOutput 𝒩 φ from rfl, statePow_referenceOutput,
    localFilter_referenceOutput]
  rfl

/-- A measurement of the reference on `n` copies of a pure input: some outcome leaves a pure input whose
coherent information is at least the average. -/
theorem exists_input_of_instrument {a dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut)
    {φ : Fin (a * dIn) → ℂ} (hφ : IsUnitVec φ) {n L r : ℕ} {K : Fin L → Matrix (Fin r) (Fin (a ^ n)) ℂ}
    (hK : IsInstrument K) {I : ℝ} (hI : 0 < I)
    (hinfo : I ≤ instrumentInfo (statePow (channelState 𝒩 (ketBra φ φ)) n) K) :
    ∃ ψ : Fin (r * dIn ^ n) → ℂ, IsUnitVec ψ ∧ I ≤ coherentInfo (referenceOutput (𝒩.tensorPow n) ψ) := by
  classical
  let Φ : Fin (a ^ n * dIn ^ n) → ℂ :=
    fun p => ∏ s : Fin n, φ (pairDigit a dIn n p s)
  let ψ : Fin L → Fin (r * dIn ^ n) → ℂ :=
    fun l => kronRect (K l) (1 : Mat (dIn ^ n)) *ᵥ Φ
  have hout : ∀ l,
      localFilter (K l) (statePow (channelState 𝒩 (ketBra φ φ)) n) =
        referenceOutput (𝒩.tensorPow n) (ψ l) := by
    intro l
    exact violationChannels_localFilter_eq_referenceOutput 𝒩 φ n (K l)
  have htrace : ∀ l,
      (localFilter (K l) (statePow (channelState 𝒩 (ketBra φ φ)) n)).trace =
        (normSq (ψ l) : ℂ) := by
    intro l
    rw [hout]
    change (((QuantumChannel.id r).tensor (𝒩.tensorPow n)).apply
      (ketBra (ψ l) (ψ l))).trace = _
    rw [QuantumChannel.trace_apply, trace_ketBra, innerC_self_eq_normSq]
  have hφtrace : (channelState 𝒩 (ketBra φ φ)).trace = 1 := by
    change (((QuantumChannel.id a).tensor 𝒩).apply (ketBra φ φ)).trace = 1
    rw [QuantumChannel.trace_apply, trace_ketBra]
    exact (isUnitVec_iff_innerC φ).mp hφ
  have hsumtrace :=
    sum_trace_localFilter hK (statePow (channelState 𝒩 (ketBra φ φ)) n)
  simp_rw [htrace] at hsumtrace
  rw [statePow_trace, hφtrace, one_pow] at hsumtrace
  have hmass : ∑ l, normSq (ψ l) = 1 := by
    have ht := congrArg Complex.re hsumtrace
    simpa using ht
  let F : (Fin (r * dIn ^ n) → ℂ) → ℝ :=
    fun v => coherentInfo (referenceOutput (𝒩.tensorPow n) v)
  have hFsmul : ∀ (v : Fin (r * dIn ^ n) → ℂ) (t : ℝ),
      F ((t : ℂ) • v) = t ^ 2 * F v := by
    intro v t
    dsimp only [F]
    rw [referenceOutput_smul,
      coherentInfo_smul (referenceOutput_posSemidef (𝒩.tensorPow n) v).isHermitian]
  have hF0 : F 0 = 0 := by
    simpa using hFsmul (0 : Fin (r * dIn ^ n) → ℂ) 0
  have havg : I ≤ ∑ l, F (ψ l) := by
    simpa only [instrumentInfo, hout, F] using hinfo
  exact violationChannels_exists_normalized_ge ψ F hF0 hFsmul hmass havg

private theorem violationChannels_ketBra_posSemidef {d : ℕ} (φ : Fin d → ℂ) :
    (ketBra φ φ).PosSemidef := by
  exact ketBra_self_posSemidef φ

/-- **A rate for channels, Section 4.4.** For every `δ > 0` there is a number
`f > 0`, independent of all dimensions, such that `Q(𝒩) ≥ f` for every channel that permits a CHSH value of
at least `2 + δ` with some joint input. -/
theorem capacity_of_chsh_violation {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℝ, 0 < f ∧ ∀ {a dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) (ρ : Mat (a * dIn)),
      IsDensityMatrix ρ → 2 + δ ≤ chshScore (channelState 𝒩 ρ) →
        ENNReal.ofReal f ≤ quantumCapacity 𝒩 := by
  obtain ⟨n, I, hn, hI, huniform⟩ :=
    exists_uniform_instrument (δ := δ / 2) (by linarith)
  refine ⟨I / (n : ℝ), div_pos hI (by exact_mod_cast hn), ?_⟩
  intro a dIn dOut 𝒩 ρ hρ hscore
  have hdIn : 1 ≤ dIn := by
    by_contra hdim
    have hd : dIn = 0 := by omega
    subst dIn
    have htrace := hρ.2
    simpa [Matrix.trace] using htrace
  obtain ⟨φ, hφ, hφscore⟩ :=
    exists_pure_input_of_chshScore 𝒩 hρ hδ hscore
  have hpure : IsDensityMatrix (ketBra φ φ) := by
    refine ⟨violationChannels_ketBra_posSemidef φ, ?_⟩
    rw [trace_ketBra]
    exact (isUnitVec_iff_innerC φ).mp hφ
  obtain ⟨L, K, hK, hinfo⟩ :=
    huniform (channelState 𝒩 (ketBra φ φ))
      (channelState_isDensityMatrix 𝒩 hpure) hφscore
  obtain ⟨ψ, hψ, hψinfo⟩ :=
    exists_input_of_instrument 𝒩 hφ hK hI hinfo
  calc
    ENNReal.ofReal (I / (n : ℝ)) ≤
        ENNReal.ofReal (coherentInfo (referenceOutput (𝒩.tensorPow n) ψ) / (n : ℝ)) :=
      ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right hψinfo (by positivity))
    _ ≤ quantumCapacity 𝒩 :=
      le_quantumCapacity_of_coherentInfo hn 𝒩 hψ

theorem isUnitVec_bellPhiPlus : IsUnitVec bellPhiPlus := by
  have h := bellPhiPlus_density.2
  rw [← Matrix.one_mul (ketBra bellPhiPlus bellPhiPlus), trace_mul_ketBra, Matrix.one_mulVec] at h
  exact (isUnitVec_iff_innerC bellPhiPlus).mpr h

/-- The fidelity of the output on half of a Bell pair is the average of four entries. -/
theorem innerC_bellPhiPlus_referenceOutput (𝒯 : QuantumChannel 2 2) :
    innerC bellPhiPlus (referenceOutput 𝒯 bellPhiPlus *ᵥ bellPhiPlus) =
      1 / 4 * ∑ i : Fin 2, ∑ j : Fin 2, 𝒯.apply (Matrix.single i j (1 : ℂ)) i j := by
  obtain ⟨s, hstar, hs, hbell⟩ : ∃ s : ℂ, star s = s ∧ s * s = 1 / 2 ∧ ∀ i x : Fin 2,
      bellPhiPlus (finProdFinEquiv (i, x)) = if i = x then s else 0 := by
    refine ⟨((1 / Real.sqrt 2 : ℝ) : ℂ), Complex.conj_ofReal _, ?_, fun i x => ?_⟩
    · rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      norm_num
    · simp only [bellPhiPlus, Equiv.symm_apply_apply]
  have hinput : ∀ i j : Fin 2, ketBra (labelPart bellPhiPlus i) (labelPart bellPhiPlus j) =
      (1 / 2 : ℂ) • Matrix.single i j (1 : ℂ) := by
    intro i j
    ext p q
    simp only [ketBra, labelPart, Matrix.of_apply, hbell, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]
    by_cases hp : i = p <;> by_cases hq : j = q <;> simp [hp, hq, hstar, hs]
  have hsum : ∀ f : Fin (2 * 2) → ℂ, ∑ p, f p = ∑ i : Fin 2, ∑ x : Fin 2, f (finProdFinEquiv (i, x)) :=
    fun f => by rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  unfold innerC
  simp only [Matrix.mulVec, dotProduct, hsum, referenceOutput_apply, hinput, QuantumChannel.apply_smul,
    Matrix.smul_apply, smul_eq_mul, hbell, Fin.sum_univ_two]
  simp only [Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false, hstar, star_zero, zero_mul,
    mul_zero, add_zero, zero_add]
  linear_combination (1 / 2 * (𝒯.apply (Matrix.single 0 0 1) 0 0 + 𝒯.apply (Matrix.single 0 1 1) 0 1 +
    𝒯.apply (Matrix.single 1 0 1) 1 0 + 𝒯.apply (Matrix.single 1 1 1) 1 1)) * hs

/-- A code with small error transmits half of a Bell pair and so permits a CHSH violation. -/
theorem exists_chsh_violation_of_quantumCapacity_pos {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut)
    (hQ : 0 < quantumCapacity 𝒩) :
    ∃ (n : ℕ) (ρ : Mat (2 * dIn ^ n)), 0 < n ∧ IsDensityMatrix ρ ∧
      2 < chshScore (channelState (𝒩.tensorPow n) ρ) := by
  obtain ⟨n, hn, ℰ, 𝒟, hcode⟩ :=
    admitsHighFidelityQubitCode_of_quantumCapacity_pos 𝒩 hQ (1 / 4000) (by norm_num)
  set 𝒮 : QuantumChannel 2 2 := 𝒟.comp ((𝒩.tensorPow n).comp ℰ) with h𝒮
  -- observables for the Bell state
  have hchsh : 12 / 5 < chshScore (ketBra bellPhiPlus bellPhiPlus) := by
    rw [bellPhiPlus_chsh_eq]
    have h : (6 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  unfold chshScore at hchsh
  obtain ⟨_, ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, rfl⟩, hvalue⟩ :=
    exists_lt_of_lt_csSup (by exact ⟨_, 0, 0, 0, 0, isHermContraction_zero, isHermContraction_zero,
      isHermContraction_zero, isHermContraction_zero, rfl⟩) hchsh
  rw [trace_ketBra_mul] at hvalue
  have hlow : (((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Mat (2 * 2)) + chshOp A₀ A₁ B₀ B₁).PosSemidef := by
    have h := chshOp_tsirelson_psd (-A₀) (-A₁) B₀ B₁ hA₀.neg hA₁.neg hB₀ hB₁
    rwa [chshOp_neg, sub_neg_eq_add] at h
  -- the fidelity of the coded Bell state
  have hfidelity : 1 - 1 / 4000 ≤
      (innerC bellPhiPlus (referenceOutput 𝒮 bellPhiPlus *ᵥ bellPhiPlus)).re := by
    have hentry : ∀ i j : Fin 2, 1 - 1 / 4000 ≤ (𝒮.apply (Matrix.single i j (1 : ℂ)) i j).re := by
      intro i j
      have h := (Complex.abs_re_le_norm _).trans (hcode i j i j).le
      rw [Matrix.sub_apply, Matrix.single_apply_same, Complex.sub_re, Complex.one_re] at h
      linarith [(abs_le.mp h).1]
    rw [innerC_bellPhiPlus_referenceOutput, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul]
    simp only [Fin.sum_univ_two, Complex.add_re]
    linarith [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]
  have htwo := expectation_gt_two_of_fidelity
    ⟨referenceOutput_posSemidef 𝒮 bellPhiPlus, trace_referenceOutput 𝒮 isUnitVec_bellPhiPlus⟩
    isUnitVec_bellPhiPlus hlow (chshOp_tsirelson_psd A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁) hvalue.le hfidelity
  have hinput : IsDensityMatrix (channelState ℰ (ketBra bellPhiPlus bellPhiPlus)) :=
    channelState_isDensityMatrix ℰ bellPhiPlus_density
  refine ⟨n, channelState ℰ (ketBra bellPhiPlus bellPhiPlus), hn, hinput, ?_⟩
  have hpull : (referenceOutput 𝒮 bellPhiPlus * chshOp A₀ A₁ B₀ B₁).trace =
      (channelState (𝒩.tensorPow n) (channelState ℰ (ketBra bellPhiPlus bellPhiPlus)) *
        chshOp A₀ A₁ (𝒟.adjoint B₀) (𝒟.adjoint B₁)).trace := by
    unfold channelState referenceOutput
    rw [trace_channel_mul_chshOp, trace_channel_mul_chshOp, trace_channel_mul_chshOp, h𝒮,
      QuantumChannel.adjoint_comp, QuantumChannel.adjoint_comp, QuantumChannel.adjoint_comp,
      QuantumChannel.adjoint_comp]
  rw [hpull] at htwo
  exact htwo.trans_le (le_chshScore (channelState_isDensityMatrix _ hinput) hA₀ hA₁
    (isHermContraction_adjoint 𝒟 hB₀) (isHermContraction_adjoint 𝒟 hB₁))

/-- **Section 4.1.** The capacity vanishes exactly when every power of the
channel, applied to one side of any joint state, forbids a CHSH violation. -/
theorem quantumCapacity_eq_zero_iff_chshScore_le_two {dIn dOut : ℕ}
    (𝒩 : QuantumChannel dIn dOut) :
    quantumCapacity 𝒩 = 0 ↔ ∀ n : ℕ, 0 < n → ∀ {a : ℕ} (ρ : Mat (a * dIn ^ n)), IsDensityMatrix ρ →
      chshScore (channelState (𝒩.tensorPow n) ρ) ≤ 2 := by
  refine ⟨fun hzero n hn a ρ hρ => ?_, fun hall => ?_⟩
  · exact chshScore_le_two_of_quadCriterion (𝒩.tensorPow n) ρ
      ((quantumCapacity_eq_zero_iff 𝒩).mp hzero n hn) hρ
  · by_contra hne
    obtain ⟨n, ρ, hn, hρ, hscore⟩ :=
      exists_chsh_violation_of_quantumCapacity_pos 𝒩 (pos_iff_ne_zero.mpr hne)
    exact absurd (hall n hn ρ hρ) (not_le.mpr hscore)

end DepolarizingCriterion
