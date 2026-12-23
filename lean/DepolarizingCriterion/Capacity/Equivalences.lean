-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.EntangledObservables
public import DepolarizingCriterion.Capacity.Examples
public import DepolarizingCriterion.Capacity.Filters
public import DepolarizingCriterion.Capacity.JointMeasurability
public import DepolarizingCriterion.Capacity.ViolationChannels

/-!
# Two exact equivalences, and Werner states (Sections 4 and 6.5)

`D_→(ω) > 0` holds exactly when a filter of Alice alone on finitely many copies gives a CHSH violation, and
exactly when the channel that belongs to `ω` has positive capacity. `Q(𝒩) = 0` holds exactly when every
power of the adjoint channel makes every pair of binary measurements jointly measurable. Two-qubit Werner
states in an explicit interval have no CHSH violation on a single copy, and still `D_→ = D_← > 0`.
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion

/-! ## CHSH values of outcomes -/

theorem trace_re_nonneg_of_posSemidef {d : ℕ} {M : Mat d} (hM : M.PosSemidef) : 0 ≤ M.trace.re :=
  (Complex.le_def.mp hM.trace_nonneg).1

theorem trace_eq_re_of_posSemidef {d : ℕ} {M : Mat d} (hM : M.PosSemidef) :
    M.trace = ((M.trace.re : ℝ) : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm
    ((Complex.le_def.mp hM.trace_nonneg).2.symm.trans (Complex.ofReal_im _).symm)

theorem isDensityMatrix_normalize {d : ℕ} {M : Mat d} (hM : M.PosSemidef) {p : ℝ} (hp : 0 < p)
    (htrace : M.trace = p) : IsDensityMatrix (((p⁻¹ : ℝ) : ℂ) • M) := by
  refine ⟨posSemidef_smul_real (inv_nonneg.mpr hp.le) hM, ?_⟩
  rw [Matrix.trace_smul, htrace, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne',
    Complex.ofReal_one]

/-- If the average CHSH value over the outcomes is above two, then one outcome has a value above two. The
observables of Bob may depend on the outcome. -/
theorem exists_outcome {m r b : ℕ} {G : Fin m → Mat (r * b)} (hG : ∀ l, (G l).PosSemidef) {A₀ A₁ : Mat r}
    {B₀ B₁ : Fin m → Mat b} (hA₀ : IsHermContraction A₀) (hA₁ : IsHermContraction A₁)
    (hB₀ : ∀ l, IsHermContraction (B₀ l)) (hB₁ : ∀ l, IsHermContraction (B₁ l))
    (h : 2 * ∑ l, (G l).trace.re < ∑ l, (G l * chshOp A₀ A₁ (B₀ l) (B₁ l)).trace.re) :
    ∃ (l : Fin m) (p : ℝ), 0 < p ∧ (G l).trace = p ∧ 2 < chshScore (((p⁻¹ : ℝ) : ℂ) • G l) := by
  rw [Finset.mul_sum] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_lt_of_sum_lt h
  have htrace := trace_eq_re_of_posSemidef (hG l)
  have hpos : 0 < (G l).trace.re := by
    refine lt_of_le_of_ne (trace_re_nonneg_of_posSemidef (hG l)) fun hzero => ?_
    have hG0 : G l = 0 :=
      (hG l).trace_eq_zero_iff.mp (by rw [htrace, ← hzero, Complex.ofReal_zero])
    rw [hG0] at hl
    simp at hl
  refine ⟨l, (G l).trace.re, hpos, htrace, ?_⟩
  have hle := le_chshScore (isDensityMatrix_normalize (hG l) hpos htrace) hA₀ hA₁ (hB₀ l) (hB₁ l)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hle
  refine lt_of_lt_of_le ?_ hle
  rw [← div_eq_inv_mul, lt_div_iff₀ hpos]
  exact hl

/-! ## One Kraus operator is enough -/

theorem IsFilter.single {m r a : ℕ} {K : Fin m → Matrix (Fin r) (Fin a) ℂ} (hK : IsFilter K) (l : Fin m) :
    (1 - (K l)ᴴ * K l).PosSemidef := by
  have hrest : (∑ j ∈ Finset.univ.erase l, (K j)ᴴ * K j).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => Matrix.posSemidef_conjTranspose_mul_self _
  have h := Matrix.PosSemidef.add (show (1 - ∑ l, (K l)ᴴ * K l).PosSemidef from hK) hrest
  convert h using 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  abel

/-- A filter with a CHSH violation has a Kraus operator with a CHSH violation. -/
theorem exists_single_of_filter {m r a b : ℕ} {K : Fin m → Matrix (Fin r) (Fin a) ℂ} {σ : Mat (a * b)}
    (hσ : σ.PosSemidef) {p : ℝ} (hp : 0 < p) (htrace : (filtered K σ).trace = p)
    (hscore : 2 < chshScore (((p⁻¹ : ℝ) : ℂ) • filtered K σ)) :
    ∃ (l : Fin m) (q : ℝ), 0 < q ∧ (localFilter (K l) σ).trace = q ∧
      2 < chshScore (((q⁻¹ : ℝ) : ℂ) • localFilter (K l) σ) := by
  unfold chshScore at hscore
  obtain ⟨_, ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, rfl⟩, hvalue⟩ :=
    exists_lt_of_lt_csSup (by exact ⟨_, 0, 0, 0, 0, isHermContraction_zero, isHermContraction_zero,
      isHermContraction_zero, isHermContraction_zero, rfl⟩) hscore
  refine exists_outcome (fun l => localFilter_posSemidef (K l) hσ) hA₀ hA₁ (fun _ => hB₀) (fun _ => hB₁) ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← div_eq_inv_mul,
    lt_div_iff₀ hp] at hvalue
  have h₁ : ∑ l, (localFilter (K l) σ).trace.re = p := by
    rw [← Complex.re_sum, ← Matrix.trace_sum]
    change (filtered K σ).trace.re = p
    rw [htrace, Complex.ofReal_re]
  have h₂ : ∑ l, (localFilter (K l) σ * chshOp A₀ A₁ B₀ B₁).trace.re =
      (filtered K σ * chshOp A₀ A₁ B₀ B₁).trace.re := by
    unfold filtered
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [h₁, h₂]
  exact hvalue

/-! ## The filter criterion for one-way distillation -/

/-- If `D_→(ω) > 0` then one Kraus operator of Alice on finitely many copies gives a CHSH violation. No
published result is assumed. -/
theorem exists_filter_of_distillableTo_pos {a b : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω)
    (h : 0 < distillableTo ω) :
    ∃ (n r : ℕ) (K : Matrix (Fin r) (Fin (a ^ n)) ℂ) (p : ℝ), 0 < n ∧ (1 - Kᴴ * K).PosSemidef ∧ 0 < p ∧
      (localFilter K (statePow ω n)).trace = p ∧
        2 < chshScore (((p⁻¹ : ℝ) : ℂ) • localFilter K (statePow ω n)) := by
  obtain ⟨R, hR⟩ := lt_iSup_iff.mp h
  obtain ⟨hrate, hRpos⟩ := lt_iSup_iff.mp hR
  have hR₀ : 0 < R := ENNReal.ofReal_pos.mp hRpos
  obtain ⟨n, ⟨K, hK, L, A, ℬ, hA, hfidelity⟩, hn⟩ :=
    ((hrate (1 / 4000) (by norm_num)).and (eventually_ge_atTop (⌈3 / R⌉₊ + 1))).exists
  have hnR : 3 ≤ (n : ℝ) * R := by
    have h₁ : 3 / R ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈3 / R⌉₊ ≤ n))
    rwa [div_le_iff₀ hR₀] at h₁
  have hK₈ : 8 ≤ K := by
    have h₁ : (2 : ℝ) ^ (3 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hnR
    have h₂ : (2 : ℝ) ^ (3 : ℝ) = 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h₃ : (8 : ℝ) ≤ K := h₂ ▸ h₁.trans hK
    exact_mod_cast h₃
  obtain ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, hvalue⟩ := exists_observables_of_fidelity hK₈
  have hG : ∀ l, (localFilter (A l) (statePow ω n)).PosSemidef := fun l =>
    localFilter_posSemidef (A l) (statePow_posSemidef hω.1 n)
  have hsum : ∑ l, (localFilter (A l) (statePow ω n)).trace = 1 := by
    rw [sum_trace_localFilter hA, statePow_trace, hω.2, one_pow]
  have hσ : IsDensityMatrix
      (∑ l, ((QuantumChannel.id K).tensor (ℬ l)).apply (localFilter (A l) (statePow ω n))) := by
    refine ⟨Matrix.posSemidef_sum _ fun l _ => QuantumChannel.apply_posSemidef _ (hG l), ?_⟩
    rw [Matrix.trace_sum, ← hsum]
    exact Finset.sum_congr rfl fun l _ => QuantumChannel.trace_apply _ _
  have htwo := hvalue _ hσ hfidelity
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum] at htwo
  simp only [trace_channel_mul_chshOp] at htwo
  obtain ⟨l, p, hp, htrace, hscore⟩ := exists_outcome hG hA₀ hA₁
    (fun l => isHermContraction_adjoint (ℬ l) hB₀) (fun l => isHermContraction_adjoint (ℬ l) hB₁) (by
      rw [← Complex.re_sum, hsum, Complex.one_re, mul_one]
      exact htwo)
  have hfilter : IsFilter A := by
    unfold IsFilter
    rw [show ∑ l, (A l)ᴴ * A l = 1 from hA, sub_self]
    exact Matrix.PosSemidef.zero
  exact ⟨n, K, A l, p, by omega, hfilter.single l, hp, htrace, hscore⟩

/-- A measurement of Alice on `l` copies with positive average coherent information gives a positive rate. -/
theorem distillableTo_pos_of_instrument {a b : ℕ} {ω : Mat (a * b)}
    (hω : IsDensityMatrix ω) {l L r : ℕ} (hl : 0 < l) {K : Fin L → Matrix (Fin r) (Fin (a ^ l)) ℂ}
    (hK : IsInstrument K) (hpos : 0 < instrumentInfo (statePow ω l) K) : 0 < distillableTo ω :=
  (ENNReal.ofReal_pos.mpr (div_pos hpos (by exact_mod_cast hl))).trans_le
    (le_distillableTo_of_instrument hω hl hK)

/-- A CHSH violation after one Kraus operator of Alice gives a positive rate. -/
theorem distillableTo_pos_of_filter {a b : ℕ} {ω : Mat (a * b)}
    (hω : IsDensityMatrix ω) {n r : ℕ} (hn : 0 < n) {K : Matrix (Fin r) (Fin (a ^ n)) ℂ}
    (hK : (1 - Kᴴ * K).PosSemidef) {p : ℝ} (hp : 0 < p) (htrace : (localFilter K (statePow ω n)).trace = p)
    (hscore : 2 < chshScore (((p⁻¹ : ℝ) : ℂ) • localFilter K (statePow ω n))) : 0 < distillableTo ω := by
  set τ := localFilter K (statePow ω n) with hτ
  set σ : Mat (r * b ^ n) := ((p⁻¹ : ℝ) : ℂ) • τ with hσdef
  have hσ : IsDensityMatrix σ :=
    isDensityMatrix_normalize (localFilter_posSemidef K (statePow_posSemidef hω.1 n)) hp htrace
  have hτσ : τ = (p : ℂ) • σ := by
    rw [hσdef, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne', Complex.ofReal_one, one_smul]
  obtain ⟨m, I, hm, hI, hall⟩ := exists_uniform_instrument (δ := chshScore σ - 2) (by linarith)
  obtain ⟨L, A, hA, hinfo⟩ := hall σ hσ (by linarith)
  -- the measurement on the `m` filtered blocks, together with the filters
  let C : Fin L → Matrix (Fin 2) (Fin ((a ^ n) ^ m)) ℂ := fun l => A l * powMat K m
  have hC : IsFilter C := by
    have hsum : ∑ l, (C l)ᴴ * C l = (powMat K m)ᴴ * powMat K m := by
      have hterm : ∀ l, (C l)ᴴ * C l = (powMat K m)ᴴ * ((A l)ᴴ * A l) * powMat K m := by
        intro l
        simp only [C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [Finset.sum_congr rfl fun l _ => hterm l, ← Matrix.sum_mul, ← Matrix.mul_sum,
        show ∑ l, (A l)ᴴ * A l = 1 from hA, Matrix.mul_one]
    unfold IsFilter
    rw [hsum]
    exact powMat_bound hK m
  have hvalue : instrumentInfo (statePow (statePow ω n) m) C = p ^ m * instrumentInfo (statePow σ m) A := by
    unfold instrumentInfo
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [localFilter_mul, localFilter_powMat, ← hτ, hτσ, statePow_smul, localFilter_smul,
      ← Complex.ofReal_pow, coherentInfo_smul (localFilter_isHermitian _ (statePow_isHermitian hσ.1.1 m))]
  obtain ⟨L', C', hC', hinfo'⟩ := exists_instrument_of_filter
    (statePow_isHermitian (statePow_isHermitian hω.1.1 n) m) hC
  obtain ⟨C'', hC'', hinfo''⟩ := exists_instrument_wordBlock ω hC'
  refine distillableTo_pos_of_instrument hω (Nat.mul_pos hn hm) hC'' ?_
  rw [hinfo'', hinfo', hvalue]
  exact mul_pos (pow_pos hp m) (hI.trans_le hinfo)

/-- **The filter criterion, Section 4.2.** `D_→(ω) > 0` holds
exactly when on some finite number `n` of copies there is a filter of Alice alone that succeeds with a
probability `p > 0` and leaves a state with a CHSH violation. -/
theorem distillableTo_pos_iff_filter {a b : ℕ} {ω : Mat (a * b)}
    (hω : IsDensityMatrix ω) :
    0 < distillableTo ω ↔ ∃ (n m r : ℕ) (K : Fin m → Matrix (Fin r) (Fin (a ^ n)) ℂ) (p : ℝ), 0 < n ∧
      IsFilter K ∧ 0 < p ∧ (filtered K (statePow ω n)).trace = p ∧
        2 < chshScore (((p⁻¹ : ℝ) : ℂ) • filtered K (statePow ω n)) := by
  constructor
  · intro h
    obtain ⟨n, r, K, p, hn, hK, hp, htrace, hscore⟩ := exists_filter_of_distillableTo_pos hω h
    have hone : filtered (fun _ : Fin 1 => K) (statePow ω n) = localFilter K (statePow ω n) := by
      simp [filtered]
    exact ⟨n, 1, r, fun _ => K, p, hn, by simpa [IsFilter] using hK, hp, by rw [hone, htrace],
      by rw [hone]; exact hscore⟩
  · rintro ⟨n, m, r, K, p, hn, hK, hp, htrace, hscore⟩
    obtain ⟨l, q, hq, hqtrace, hqscore⟩ :=
      exists_single_of_filter (statePow_posSemidef hω.1 n) hp htrace hscore
    exact distillableTo_pos_of_filter hω hn (hK.single l) hq hqtrace hqscore

/-! ## States and channels -/

theorem IsChannelOf.isDensityMatrix {a b r : ℕ} {ω : Mat (a * b)} {𝒯 : QuantumChannel r b}
    {ψ : Fin (a * r) → ℂ} (h : IsChannelOf ω 𝒯 ψ) : IsDensityMatrix ω := by
  obtain ⟨hψ, -, rfl⟩ := h
  exact ⟨referenceOutput_posSemidef 𝒯 ψ, trace_referenceOutput 𝒯 hψ⟩

theorem IsChannelOf.one_le {a b r : ℕ} {ω : Mat (a * b)} {𝒯 : QuantumChannel r b}
    {ψ : Fin (a * r) → ℂ} (h : IsChannelOf ω 𝒯 ψ) : 1 ≤ r := by
  refine Nat.one_le_iff_ne_zero.mpr ?_
  rintro rfl
  have hψ : normSq ψ = 1 := h.1
  simp [normSq] at hψ

/-- The Choi matrix of the channel is the state after a filter of Alice: with a left inverse `N` of the
matrix of coefficients, `N ⊗ 1` turns `ψ` into `∑ |j j⟩`. In the paper `N` is `ω_A^(-1/2)` on the support. -/
theorem IsChannelOf.localFilter_eq_choiMatrix {a b r : ℕ} {ω : Mat (a * b)} {𝒯 : QuantumChannel r b}
    {ψ : Fin (a * r) → ℂ} (h : IsChannelOf ω 𝒯 ψ) {N : Matrix (Fin r) (Fin a) ℂ}
    (hN : N * coefficientMatrix ψ = 1) : localFilter N ω = 𝒯.choiMatrix := by
  rw [h.2.2, localFilter_referenceOutput]
  have hcoefficient : ∀ i j : Fin r, (kronRect N (1 : Mat r) *ᵥ ψ) (finProdFinEquiv (i, j)) =
      (1 : Mat r) i j := fun i j =>
    congrFun (congrFun ((coefficientMatrix_kronRect_mulVec N ψ).trans hN) i) j
  ext p q
  obtain ⟨⟨i, x⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, y⟩, rfl⟩ := finProdFinEquiv.surjective q
  have hinput : ketBra (labelPart (kronRect N (1 : Mat r) *ᵥ ψ) i)
      (labelPart (kronRect N (1 : Mat r) *ᵥ ψ) j) = Matrix.single i j (1 : ℂ) := by
    ext k l
    simp only [ketBra, labelPart, Matrix.of_apply, hcoefficient, Matrix.one_apply, Matrix.single_apply]
    by_cases hk : i = k <;> by_cases hl : j = l <;> simp [hk, hl]
  rw [referenceOutput_apply, hinput]
  unfold QuantumChannel.choiMatrix
  rw [Matrix.sum_apply, Finset.sum_eq_single i, Matrix.sum_apply, Finset.sum_eq_single j, kronMat_finProd,
    Matrix.single_apply_same, one_mul]
  · intro l _ hl
    rw [kronMat_finProd, Matrix.single_apply, if_neg (fun h => hl h.2), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro k _ hk
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [kronMat_finProd, Matrix.single_apply, if_neg (fun h => hk h.1), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A violation of (1) by a block of the channel gives a positive rate for the state. -/
theorem distillableTo_pos_of_violation {a b r : ℕ} {ω : Mat (a * b)}
    {𝒯 : QuantumChannel r b} {ψ : Fin (a * r) → ℂ} (h : IsChannelOf ω 𝒯 ψ) {n : ℕ} (hn : 0 < n)
    (hviol : ¬ SatisfiesQuadCriterion (𝒯.tensorPow n)) : 0 < distillableTo ω := by
  have hω := h.isDensityMatrix
  obtain ⟨-, ⟨N, hN⟩, hstate⟩ := h
  obtain ⟨l, φ, hl, -, hpos⟩ := exists_coherentInfo_pos_of_violation 𝒯 n hn hviol
  have hN' : powMat N l * coefficientMatrix (powVec ψ l) = 1 := by
    rw [coefficientMatrix_powVec, powMat_mul, hN, powMat_one]
  obtain ⟨K, t, ht, hK, hKψ⟩ := exists_filter_of_input hN' φ
  have hvalue : instrumentInfo (statePow ω l) (fun _ : Fin 1 => K) =
      t ^ 2 * coherentInfo (referenceOutput (𝒯.tensorPow l) φ) := by
    unfold instrumentInfo
    rw [Fin.sum_univ_one, hstate, statePow_referenceOutput, localFilter_referenceOutput, hKψ,
      referenceOutput_smul, coherentInfo_smul (referenceOutput_posSemidef _ φ).1]
  have hfilter : IsFilter (fun _ : Fin 1 => K) := by simpa [IsFilter] using hK
  obtain ⟨L, K', hK', hinfo⟩ := exists_instrument_of_filter (statePow_isHermitian hω.1.1 l) hfilter
  refine distillableTo_pos_of_instrument hω hl hK' ?_
  rw [hinfo, hvalue]
  positivity

/-- **States and channels, Section 4.2.** Every
state `ω` is the output of a channel `𝒯` on one half of a pure state whose Schmidt rank is the input
dimension of `𝒯`. For every such channel a filter of Alice turns `ω` into the Choi matrix of `𝒯`, and
`D_→(ω) > 0` holds exactly when `Q(𝒯) > 0`. -/
theorem distillableTo_pos_iff_quantumCapacity_pos {a b : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω) :
    (∃ (r : ℕ) (𝒯 : QuantumChannel r b) (ψ : Fin (a * r) → ℂ), IsChannelOf ω 𝒯 ψ) ∧
      ∀ {r : ℕ} (𝒯 : QuantumChannel r b) (ψ : Fin (a * r) → ℂ), IsChannelOf ω 𝒯 ψ →
        (∀ N : Matrix (Fin r) (Fin a) ℂ, N * coefficientMatrix ψ = 1 → localFilter N ω = 𝒯.choiMatrix) ∧
          (0 < distillableTo ω ↔ 0 < quantumCapacity 𝒯) := by
  refine ⟨?_, fun {r} 𝒯 ψ h => ⟨fun N hN => h.localFilter_eq_choiMatrix hN, fun hD => ?_, fun hQ => ?_⟩⟩
  · obtain ⟨r, 𝒯, ψ, -, h⟩ := exists_isChannelOf hω
    exact ⟨r, 𝒯, ψ, h⟩
  · obtain ⟨n, s, K, p, hn, -, hp, htrace, hscore⟩ := exists_filter_of_distillableTo_pos hω hD
    refine pos_iff_ne_zero.mpr fun hzero => ?_
    have hquad := (quantumCapacity_eq_zero_iff 𝒯).mp hzero n hn
    set φ := kronRect K (1 : Mat (r ^ n)) *ᵥ powVec ψ n with hφ
    have hout : localFilter K (statePow ω n) =
        ((QuantumChannel.id s).tensor (𝒯.tensorPow n)).apply (ketBra φ φ) := by
      rw [h.2.2, statePow_referenceOutput, localFilter_referenceOutput]
      rfl
    rw [hout, QuantumChannel.trace_apply] at htrace
    rw [hout, ← QuantumChannel.apply_smul] at hscore
    exact absurd (chshScore_le_two_of_quadCriterion (𝒯.tensorPow n) _ hquad
      (isDensityMatrix_normalize (ketBra_self_posSemidef φ) hp htrace)) (not_le.mpr hscore)
  · by_contra hD
    refine hQ.ne' (quantumCapacity_eq_zero_of_satisfiesQuadCriterion 𝒯 fun n hn => ?_)
    by_contra hviol
    exact hD (distillableTo_pos_of_violation h hn hviol)

/-! ## The threshold two is sharp -/

theorem exists_real_expectation {d : ℕ} {ρ A : Mat d} (hρ : IsDensityMatrix ρ) (hA : IsHermContraction A) :
    ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ (ρ * A).trace = x := by
  have hreal : star (ρ * A).trace = (ρ * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.1.eq, hρ.1.1.eq, Matrix.trace_mul_comm]
  have hbound : ∀ {B : Mat d}, IsHermContraction B → (ρ * B).trace.re ≤ 1 := fun {B} hB =>
    trace_mul_le_of_sq_le zero_le_one hρ hB.1 (by
      rw [one_pow, Complex.ofReal_one, one_smul]
      exact hB.2)
  have hneg := hbound hA.neg
  rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] at hneg
  exact ⟨(ρ * A).trace.re, by linarith, hbound hA, (Complex.conj_eq_iff_re.mp hreal).symm⟩

/-- A product state has no CHSH violation. -/
theorem chshScore_kronMat_le_two {a b : ℕ} {ρ : Mat a} {σ : Mat b} (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) : chshScore (kronMat ρ σ) ≤ 2 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, rfl⟩
  obtain ⟨x₀, hx₀, hx₀', hx₀v⟩ := exists_real_expectation hρ hA₀
  obtain ⟨x₁, hx₁, hx₁', hx₁v⟩ := exists_real_expectation hρ hA₁
  obtain ⟨y₀, hy₀, hy₀', hy₀v⟩ := exists_real_expectation hσ hB₀
  obtain ⟨y₁, hy₁, hy₁', hy₁v⟩ := exists_real_expectation hσ hB₁
  have hvalue : (kronMat ρ σ * chshOp A₀ A₁ B₀ B₁).trace =
      (((x₀ + x₁) * y₀ + (x₀ - x₁) * y₁ : ℝ) : ℂ) := by
    unfold chshOp
    rw [Matrix.mul_add, kronMat_mul, kronMat_mul, Matrix.trace_add, trace_kronMat, trace_kronMat,
      Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, hx₀v, hx₁v, hy₀v, hy₁v]
    push_cast
    ring
  rw [hvalue, Complex.ofReal_re]
  have hsplit : (x₀ + x₁) * y₀ + (x₀ - x₁) * y₁ = x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁) := by ring
  rw [hsplit]
  have h₀ : x₀ * (y₀ + y₁) ≤ |y₀ + y₁| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hx₀, hx₀'⟩))
  have h₁ : x₁ * (y₀ - y₁) ≤ |y₀ - y₁| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hx₁, hx₁'⟩))
  have h₂ : |y₀ + y₁| + |y₀ - y₁| ≤ 2 := by
    rcases abs_cases (y₀ + y₁) with h | h <;> rcases abs_cases (y₀ - y₁) with h' | h' <;> linarith [h.1, h'.1]
  linarith

theorem powMat_isDensityMatrix {a : ℕ} {ρ : Mat a} (hρ : IsDensityMatrix ρ) (n : ℕ) :
    IsDensityMatrix (powMat ρ n) := by
  constructor
  · obtain ⟨F, hF⟩ := exists_eq_conjTranspose_mul_self hρ.1
    rw [hF, ← powMat_mul, ← powMat_conjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · have h : (powMat ρ n).trace = ρ.trace ^ n := by
      calc (powMat ρ n).trace = ∑ w : Fin n → Fin a, ∏ s, ρ (w s) (w s) :=
            (finPowEquiv a n).sum_comp fun w : Fin n → Fin a => ∏ s, ρ (w s) (w s)
        _ = ∏ _s : Fin n, ∑ i, ρ i i := (Fintype.prod_sum fun (_ : Fin n) (i : Fin a) => ρ i i).symm
        _ = ρ.trace ^ n := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rfl
    rw [h, hρ.2, one_pow]

theorem statePow_kronMat {a b : ℕ} (ρ : Mat a) (σ : Mat b) (n : ℕ) :
    statePow (kronMat ρ σ) n = kronMat (powMat ρ n) (powMat σ n) := by
  ext p q
  obtain ⟨⟨α, x⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨β, y⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [statePow, Matrix.of_apply, pairDigit_finProd, kronMat_finProd, Finset.prod_mul_distrib, powMat]

theorem localFilter_kronMat {r a b : ℕ} (K : Matrix (Fin r) (Fin a) ℂ) (ρ : Mat a) (σ : Mat b) :
    localFilter K (kronMat ρ σ) = kronMat (K * ρ * Kᴴ) σ := by
  unfold localFilter kronMat
  rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul, QuantumChannel.kronRect_mul,
    Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

theorem distillableTo_kronMat {a b : ℕ} {ρ : Mat a} {σ : Mat b} (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) : distillableTo (kronMat ρ σ) = 0 := by
  have hstate : IsDensityMatrix (kronMat ρ σ) := by
    have h := powMat_isDensityMatrix hρ 1
    refine ⟨?_, by rw [trace_kronMat, hρ.2, hσ.2, one_mul]⟩
    exact (hρ.1.kronecker hσ.1).submatrix finProdFinEquiv.symm
  by_contra hne
  obtain ⟨n, r, K, p, -, -, hp, htrace, hscore⟩ :=
    exists_filter_of_distillableTo_pos hstate (pos_iff_ne_zero.mpr hne)
  have hσn := powMat_isDensityMatrix hσ n
  rw [statePow_kronMat, localFilter_kronMat] at htrace hscore
  rw [trace_kronMat, hσn.2, mul_one] at htrace
  rw [← kronMat_smul_left] at hscore
  exact absurd (chshScore_kronMat_le_two (isDensityMatrix_normalize
    ((powMat_isDensityMatrix hρ n).1.mul_mul_conjTranspose_same K) hp htrace) hσn) (not_le.mpr hscore)

/-- **The threshold is sharp, Section 4.3.** A product state reaches the CHSH value two, and both rates are
zero. So no guarantee holds for every state of value two. No published result is assumed. -/
theorem chsh_threshold_sharp {a b : ℕ} {ρ : Mat a} {σ : Mat b} (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) : chshScore (kronMat ρ σ) = 2 ∧ distillableTo (kronMat ρ σ) = 0 ∧
      distillableFrom (kronMat ρ σ) = 0 := by
  have hswap : swapState (kronMat ρ σ) = kronMat σ ρ := by
    ext p q
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [swapState, Matrix.of_apply, Equiv.symm_apply_apply, kronMat_finProd, mul_comm]
  refine ⟨le_antisymm (chshScore_kronMat_le_two hρ hσ) ?_, distillableTo_kronMat hρ hσ, by
    unfold distillableFrom
    rw [hswap]
    exact distillableTo_kronMat hσ hρ⟩
  have hone : ∀ {d : ℕ}, IsHermContraction (1 : Mat d) := fun {d} =>
    ⟨Matrix.isHermitian_one, by simp [Matrix.PosSemidef.zero]⟩
  have hstate : IsDensityMatrix (kronMat ρ σ) :=
    ⟨(hρ.1.kronecker hσ.1).submatrix finProdFinEquiv.symm, by rw [trace_kronMat, hρ.2, hσ.2, one_mul]⟩
  refine le_trans (le_of_eq ?_) (le_chshScore hstate hone hone hone hone)
  unfold chshOp
  rw [sub_self, Matrix.mul_add, kronMat_mul, kronMat_mul, Matrix.trace_add, trace_kronMat, trace_kronMat,
    Matrix.mul_add, Matrix.mul_one, Matrix.mul_one, Matrix.trace_add, hρ.2, hσ.2]
  norm_num

/-! ## Werner states -/

theorem coefficientMatrix_bellPhiPlus :
    ((Real.sqrt 2 : ℝ) : ℂ) • (1 : Mat 2) * coefficientMatrix bellPhiPlus = 1 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num)), Complex.ofReal_one]
  rw [Matrix.smul_mul, Matrix.one_mul]
  ext i j
  simp only [Matrix.smul_apply, coefficientMatrix, Matrix.of_apply, bellPhiPlus, Equiv.symm_apply_apply,
    smul_eq_mul, Matrix.one_apply]
  split_ifs
  · exact h
  · exact mul_zero _

theorem swapState_wernerState (t : ℝ) : swapState (wernerState t) = wernerState t := by
  ext p q
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [swapState, Matrix.of_apply, Equiv.symm_apply_apply, wernerState, Matrix.add_apply,
    Matrix.smul_apply, ketBra, bellPhiPlus, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    eq_comm (a := j) (b := i), eq_comm (a := l) (b := k), and_comm (a := j = l)]

/-- **Werner states, Section 6.5.** For
`26430389/37500000 ≤ t ≤ 1/√2` the Werner state of visibility `t` has no CHSH violation on a single copy, and
its one-way distillable entanglement is positive and the same in both directions. The state is
`t |Φ⁺⟩⟨Φ⁺| + (1 - t)/4`; a unitary on one qubit turns it into Werner's form with the singlet. -/
theorem werner_distillation_without_violation {t : ℝ}
    (h₀ : 26430389 / 37500000 ≤ t) (h₁ : t ≤ 1 / Real.sqrt 2) :
    chshScore (wernerState t) ≤ 2 ∧ 0 < distillableTo (wernerState t) ∧
      distillableFrom (wernerState t) = distillableTo (wernerState t) := by
  have ht : tiltedT ≤ t := by
    unfold tiltedT
    exact h₀
  obtain ⟨-, -, -, -, hchoi, hwerner⟩ := tiltedPair_facts
  obtain ⟨hscore, hviol⟩ := hwerner t ht h₁
  have ht₀ : 0 ≤ t := nonneg_of_ge_tiltedT ht
  have ht₁ : t ≤ 1 := le_one_of_le_inv_sqrt_two h₁
  have hchannel : IsChannelOf (wernerState t) (depolChannel t ht₀ ht₁) bellPhiPlus :=
    ⟨isUnitVec_bellPhiPlus, ⟨_, coefficientMatrix_bellPhiPlus⟩, (hchoi t ht₀ ht₁).1⟩
  refine ⟨hscore, distillableTo_pos_of_violation hchannel (by norm_num : 0 < 3) hviol, ?_⟩
  unfold distillableFrom
  rw [swapState_wernerState]

/-! ## Joint measurability at capacity zero -/

/-- **Joint measurability, Section 4.1.** The capacity vanishes exactly when for
every `n` the adjoint of `𝒩^{⊗ n}` makes every pair of binary measurements jointly measurable. -/
theorem quantumCapacity_eq_zero_iff_jointlyMeasurable {dIn dOut : ℕ}
    (𝒩 : QuantumChannel dIn dOut) :
    quantumCapacity 𝒩 = 0 ↔ ∀ n : ℕ, 0 < n → ∀ B₀ B₁ : Mat (dOut ^ n), IsHermContraction B₀ →
      IsHermContraction B₁ →
        JointlyMeasurable ((𝒩.tensorPow n).adjoint B₀) ((𝒩.tensorPow n).adjoint B₁) := by
  rw [quantumCapacity_eq_zero_iff_chshScore_le_two]
  constructor
  · intro h n hn B₀ B₁ hB₀ hB₁
    rw [jointlyMeasurable_iff_trace_chshOp_le_two (isHermContraction_adjoint _ hB₀)
      (isHermContraction_adjoint _ hB₁)]
    intro a ρ hρ A₀ A₁ hA₀ hA₁
    rw [← trace_channel_mul_chshOp]
    exact (le_chshScore (channelState_isDensityMatrix (𝒩.tensorPow n) hρ) hA₀ hA₁ hB₀ hB₁).trans
      (h n hn ρ hρ)
  · intro h n hn a ρ hρ
    refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, rfl⟩
    have hle := (jointlyMeasurable_iff_trace_chshOp_le_two (isHermContraction_adjoint _ hB₀)
      (isHermContraction_adjoint _ hB₁)).mp (h n hn B₀ B₁ hB₀ hB₁) ρ hρ A₀ A₁ hA₀ hA₁
    rwa [← trace_channel_mul_chshOp] at hle

end DepolarizingCriterion
