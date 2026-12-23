-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.Criterion
public import DepolarizingCriterion.Foundations.WalshChannel
public import DepolarizingCriterion.Foundations.RepetitionSubspace
public import DepolarizingCriterion.Foundations.IntegerCertificate
public import DepolarizingCriterion.Foundations.WPairPolynomial

/-!
# Capacities of the channels of Sections 5 and 6

Channels with a positive partial transpose and antidegradable channels have capacity zero. The product of
one channel of each kind can have positive capacity. The qubit depolarizing channel has positive capacity
up to the two thresholds that three uses give.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace DepolarizingCriterion

/-! ## Three facts on one block (Section 2) -/

/-- **The criterion on one block (Section 2.1).** At a fixed block length the inequality (1) for all output
matrices says the same as `R(u, v) ≤ 1/2` for all orthonormal pairs of inputs. -/
theorem fixed_block_criterion {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) :
    SatisfiesQuadCriterion 𝒯 ↔ ∀ u v : Fin dIn → ℂ, IsOrthonormalPair u v → sldRatio 𝒯 u v ≤ 1 / 2 :=
  fixed_block_equivalence 𝒯 (1 / 2) le_rfl

/-- **Encoding and decoding (Section 2.1).** The bound (1) with a constant `c ≥ 0` in place of `1/2` passes
to every channel that is made from `𝒯` by an encoder and a decoder. -/
theorem quadBound_encode_decode {dE dIn dOut dD : ℕ} {c : ℝ} (hc : 0 ≤ c) (𝒯 : QuantumChannel dIn dOut)
    (ℰ : QuantumChannel dE dIn) (𝒟 : QuantumChannel dOut dD) (h𝒯 : SatisfiesQuadBound c 𝒯) :
    SatisfiesQuadBound c (𝒟.comp (𝒯.comp ℰ)) :=
  quadBound_comp hc 𝒯 ℰ 𝒟 h𝒯

/-- **The common constant (Section 2.4).** The supremum `R_∞` lies in `[0, 1]`, and with
`c = max (1/2) R_∞` every block satisfies the bound. -/
theorem quadBound_max_rInfty {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) :
    0 ≤ rInfty 𝒩 ∧ rInfty 𝒩 ≤ 1 ∧
      ∀ n : ℕ, 0 < n → SatisfiesQuadBound (max (1 / 2) (rInfty 𝒩)) (𝒩.tensorPow n) := by
  refine ⟨(rInfty_bounds 𝒩).1, (rInfty_bounds 𝒩).2, fun n hn => ?_⟩
  rw [fixed_block_equivalence _ _ (le_max_left _ _)]
  intro u v huv
  refine le_trans ?_ (le_max_right (1 / 2) (rInfty 𝒩))
  unfold rInfty
  refine le_csSup ⟨1, ?_⟩ ⟨n, hn, u, v, huv, rfl⟩
  rintro _ ⟨m, _, a, b, hab, rfl⟩
  exact sldRatio_le_one _ a b hab

/-! ## One use is a block of length one -/

theorem adjoint_eq_sum_unitEntry {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (Z : Mat dOut)
    (i j : Fin dIn) : 𝒯.adjoint Z i j = ∑ p, ∑ q, Z p q * unitEntry 𝒯 j i q p := by
  have hkraus : ∀ k, ((𝒯.kraus k)ᴴ * Z * 𝒯.kraus k) i j =
      ∑ p, ∑ q, Z p q * (𝒯.kraus k q j * star (𝒯.kraus k p i)) := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_apply]
    ring
  unfold QuantumChannel.adjoint unitEntry
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun k _ => hkraus k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]

/-- The bound does not depend on the names of the basis vectors. -/
theorem SameEntries.satisfiesQuadBound {a b a' b' : ℕ} {𝒜 : QuantumChannel a b}
    {ℬ : QuantumChannel a' b'} (h : SameEntries 𝒜 ℬ) {c : ℝ} (h𝒜 : SatisfiesQuadBound c 𝒜) :
    SatisfiesQuadBound c ℬ := by
  obtain ⟨e, f, hef⟩ := h
  have hadjoint : ∀ W : Mat b, ℬ.adjoint (W.submatrix f.symm f.symm) =
      (𝒜.adjoint W).submatrix e.symm e.symm := by
    intro W
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, adjoint_eq_sum_unitEntry,
      adjoint_eq_sum_unitEntry, ← Equiv.sum_comp f]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp f]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hef, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  intro Z
  obtain ⟨W, rfl⟩ : ∃ W : Mat b, Z = W.submatrix f.symm f.symm := ⟨Z.submatrix f f, by ext; simp⟩
  have hproduct : W.submatrix f.symm f.symm * (W.submatrix f.symm f.symm)ᴴ +
      (W.submatrix f.symm f.symm)ᴴ * W.submatrix f.symm f.symm =
      (W * Wᴴ + Wᴴ * W).submatrix f.symm f.symm := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_add]
    rfl
  rw [hproduct, hadjoint, hadjoint]
  have hmatrix := (h𝒜 W).submatrix e.symm
  convert hmatrix using 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rfl

theorem sameEntries_one_tensor {a b : ℕ} (𝒜 : QuantumChannel a b) :
    SameEntries ((QuantumChannel.id 1).tensor 𝒜) 𝒜 := by
  refine ⟨finProdFinEquiv.symm.trans (Equiv.uniqueProd _ _),
    finProdFinEquiv.symm.trans (Equiv.uniqueProd _ _), fun i j p q => ?_⟩
  obtain ⟨⟨i', i⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j', j⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨p', p⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨q', q⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [unitEntry_tensor, unitEntry_id_one]
  simp

theorem sameEntries_tensorPow_one {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) :
    SameEntries (𝒩.tensorPow 1) 𝒩 :=
  sameEntries_one_tensor 𝒩

/-- A violation of (1) by the channel itself gives positive capacity. -/
theorem quantumCapacity_pos_of_not_satisfiesQuadCriterion {dIn dOut : ℕ}
    (𝒩 : QuantumChannel dIn dOut) (hviol : ¬ SatisfiesQuadCriterion 𝒩) :
    0 < quantumCapacity 𝒩 :=
  quantumCapacity_pos_of_violation 𝒩 one_pos fun hone =>
    hviol ((sameEntries_tensorPow_one 𝒩).satisfiesQuadBound hone)

/-! ## Section 5 -/

/-- **PPT channels have capacity zero.** No published result is assumed. -/
theorem quantumCapacity_eq_zero_of_isPPT {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) (h : 𝒩.IsPPT) :
    quantumCapacity 𝒩 = 0 :=
  quantumCapacity_eq_zero_of_satisfiesQuadCriterion 𝒩 fun n _ =>
    ppt_satisfiesQuadCriterion _ (ppt_tensorPow 𝒩 h n)

/-- **Antidegradable channels have capacity zero.** No published result is assumed. -/
theorem quantumCapacity_eq_zero_of_isAntidegradable {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut)
    (h : 𝒩.IsAntidegradable) : quantumCapacity 𝒩 = 0 :=
  quantumCapacity_eq_zero_of_satisfiesQuadCriterion 𝒩 fun n _ =>
    antidegradable_satisfiesQuadCriterion _ (antidegradable_tensorPow 𝒩 h n)

/-- **Superactivation (Section 5).** The channel `walshP` has a positive partial transpose, and the erasure
channel on 64 levels with erasure probability `1/2` is antidegradable. Both have capacity zero. Their
product has positive capacity. The ratio `763/1296` of the coded channel is
`superactCodedChannel_sldRatio`. -/
theorem superactivation :
    walshP.IsPPT ∧ (erasure50Channel 64).IsAntidegradable ∧
      quantumCapacity walshP = 0 ∧ quantumCapacity (erasure50Channel 64) = 0 ∧
      0 < quantumCapacity (walshP.tensor (erasure50Channel 64)) :=
  ⟨walshP_isPPT, erasure50_isAntidegradable 64, quantumCapacity_eq_zero_of_isPPT _ walshP_isPPT,
    quantumCapacity_eq_zero_of_isAntidegradable _ (erasure50_isAntidegradable 64),
    quantumCapacity_pos_of_not_satisfiesQuadCriterion _ superact_violates_quadCriterion⟩

/-! ## Section 6: the qubit depolarizing channel -/

/-- **Repetition subspaces (Section 6.2).** For every number of uses and every visibility
`0 ≤ t ≤ 1/√2` the ratio of an orthonormal pair in the span of `|0 ⋯ 0⟩` and `|1 ⋯ 1⟩` is at most `1/2`. -/
theorem repetition_sldRatio_le_half {n : ℕ} (hn : 0 < n) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1 / Real.sqrt 2)
    (α₁ β₁ α₂ β₂ : ℂ) (hpair : IsOrthonormalPair (repVec n α₁ β₁) (repVec n α₂ β₂)) :
    sldRatio ((depolChannel t h₀ (le_one_of_le_inv_sqrt_two h₁)).tensorPow n) (repVec n α₁ β₁)
      (repVec n α₂ β₂) ≤ 1 / 2 := by
  have hpos : 0 < 1 / Real.sqrt 2 := by positivity
  have hlt : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hboundary := (repetition_facts.1 n hn (1 / Real.sqrt 2) hpos hlt α₁ β₁ α₂ β₂
    hpair).trans (repetition_facts.2.2.2.2.1 n hn (1 / Real.sqrt 2) hpos le_rfl)
  exact (sldRatio_depol_tensorPow_mono n t (1 / Real.sqrt 2) h₀ h₁ hlt.le _ _).trans hboundary

/-- **The integer certificate (Section 6.5).** The qubit depolarizing channel with
total Pauli error probability `p` has positive capacity for `0 ≤ p ≤ 11069611/50000000 = 0.22139222`. The
hypotheses `h₀` and `h₁` are there to form the channel, and `h₁` says `0 ≤ p`. -/
theorem depolarizing_capacity_pos {p : ℝ} (hp : p ≤ 11069611 / 50000000)
    (h₀ : 0 ≤ 1 - 4 * p / 3) (h₁ : 1 - 4 * p / 3 ≤ 1) :
    0 < quantumCapacity (depolChannel (1 - 4 * p / 3) h₀ h₁) := by
  have ht : tiltedT ≤ 1 - 4 * p / 3 := by
    unfold tiltedT
    linarith
  exact quantumCapacity_pos_of_violation _ (by norm_num : 0 < 3)
    (tiltedPair_facts.2.2.1.2 _ ht h₁)

/-- **The crossing of the W-state pair (Section 6.4).** The quintic has exactly one positive root `t²`, with
`t` between `0.70481340058505` and `0.70481340058506`. The qubit depolarizing
channel has positive capacity for every visibility above the root, in particular for every Pauli error
probability `p ≤ 0.221389949561205`. -/
theorem w_state_threshold :
    ∃ tStar : ℝ, 70481340058505 / 10 ^ 14 < tStar ∧ tStar < 70481340058506 / 10 ^ 14 ∧
      (∀ t : ℝ, 0 < t → (w3Quintic (t ^ 2) = 0 ↔ t = tStar)) ∧
      ∀ (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1), tStar < t → 0 < quantumCapacity (depolChannel t h₀ h₁) := by
  obtain ⟨hratio, -, ⟨hlow, hhigh, tStar, ⟨hpos, hroot⟩, hunique⟩, habove⟩ :=
    wPair_facts
  have hcont : Continuous fun t : ℝ => w3Quintic (t ^ 2) := by
    unfold w3Quintic
    fun_prop
  have hbetween : ∀ a b : ℝ, 0 < a → a ≤ b → w3Quintic (a ^ 2) ≤ 0 → 0 ≤ w3Quintic (b ^ 2) →
      a ≤ tStar ∧ tStar ≤ b := by
    intro a b ha hab hneg hnonneg
    obtain ⟨r, hr, hzero⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hneg, hnonneg⟩
    have hrStar : r = tStar := hunique r ⟨ha.trans_le hr.1, hzero⟩
    exact ⟨hrStar ▸ hr.1, hrStar ▸ hr.2⟩
  have hone : 0 ≤ w3Quintic ((1 : ℝ) ^ 2) := by
    unfold w3Quintic
    norm_num
  obtain ⟨hstar₁, hstar₂⟩ := hbetween _ _ (by norm_num) (by norm_num) hlow.le hhigh.le
  have hne₁ : (70481340058505 : ℝ) / 10 ^ 14 ≠ tStar := fun h => by
    rw [← h] at hroot
    exact hlow.ne hroot
  have hne₂ : tStar ≠ (70481340058506 : ℝ) / 10 ^ 14 := fun h => by
    rw [h] at hroot
    exact hhigh.ne' hroot
  refine ⟨tStar, lt_of_le_of_ne hstar₁ hne₁, lt_of_le_of_ne hstar₂ hne₂, fun t ht => ?_,
    fun t h₀ h₁ ht => ?_⟩
  · exact ⟨fun hzero => hunique t ⟨ht, hzero⟩, fun h => by rw [h]; exact hroot⟩
  · refine quantumCapacity_pos_of_violation _ (by norm_num : 0 < 3) ?_
    rcases le_or_gt ((70481340058506 : ℝ) / 10 ^ 14) t with hlarge | hsmall
    · exact habove t hlarge h₁
    · have htpos : 0 < t := hpos.trans ht
      have hlt : t < 1 := hsmall.trans (by norm_num)
      have hquintic : 0 < w3Quintic (t ^ 2) := by
        by_contra hle
        exact absurd (hbetween t 1 htpos h₁ (not_lt.mp hle) hone).1 (not_le.mpr ht)
      have hvalue := hratio t htpos hlt
      have hgt : 0 < w3Quintic (t ^ 2) / (9 * (1 + 3 * t ^ 2) * (16 * t ^ 4 + 23 * t ^ 2 + 9)) := by
        positivity
      rw [← hvalue] at hgt
      intro hcriterion
      have hle := (fixed_block_criterion _).mp hcriterion w3VecU w3VecV w3_orthonormal
      linarith

end DepolarizingCriterion
