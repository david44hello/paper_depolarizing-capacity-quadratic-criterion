-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.Distillation
public import DepolarizingCriterion.Foundations.ChshViolation

/-!
# CHSH observables for a maximally entangled state of any large dimension

A state that is close to a maximally entangled state of dimension at least eight has a CHSH value above
two. The bound on the distance does not depend on the dimension.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace DepolarizingCriterion

theorem chshOp_neg {a b : ℕ} (A₀ A₁ : Mat a) (B₀ B₁ : Mat b) :
    chshOp (-A₀) (-A₁) B₀ B₁ = -chshOp A₀ A₁ B₀ B₁ := by
  ext p q
  simp only [chshOp, kronMat, kronRect, Matrix.add_apply, Matrix.neg_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

theorem IsHermContraction.neg {d : ℕ} {A : Mat d} (hA : IsHermContraction A) : IsHermContraction (-A) :=
  ⟨hA.1.neg, by rw [neg_mul_neg]; exact hA.2⟩

theorem isUnitVec_maxEntangled {K : ℕ} (hK : 0 < K) : IsUnitVec (maxEntangled K) := by
  have hentry : ∀ i j : Fin K, Complex.normSq (maxEntangled K (finProdFinEquiv (i, j))) =
      if i = j then (K : ℝ)⁻¹ else 0 := by
    intro i j
    simp only [maxEntangled, Equiv.symm_apply_apply]
    split_ifs
    · rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]
    · exact Complex.normSq_zero
  unfold IsUnitVec normSq
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [hentry, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hK.ne')

/-- The expectation of a product observable in the maximally entangled state. -/
theorem innerC_maxEntangled_kronMat {K : ℕ} (hK : 0 < K) (A B : Mat K) :
    innerC (maxEntangled K) (kronMat A B *ᵥ maxEntangled K) = (A * Bᵀ).trace / K := by
  obtain ⟨s, hstar, hs, hentry⟩ : ∃ s : ℂ, star s = s ∧ s * s = (K : ℂ)⁻¹ ∧ ∀ i x : Fin K,
      maxEntangled K (finProdFinEquiv (i, x)) = if i = x then s else 0 := by
    refine ⟨(((Real.sqrt K)⁻¹ : ℝ) : ℂ), Complex.conj_ofReal _, ?_, fun i x => ?_⟩
    · rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]
      push_cast
      rfl
    · simp only [maxEntangled, Equiv.symm_apply_apply]
  have hmul : ∀ i x : Fin K, (kronMat A B *ᵥ maxEntangled K) (finProdFinEquiv (i, x)) =
      ∑ j, A i j * B x j * s := by
    intro i x
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, hentry, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold innerC
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [hentry, hmul, apply_ite star, star_zero, hstar, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [div_eq_mul_inv, ← hs]
  ring

/-- The first `2 m` basis vectors of `ℂᴷ`. -/
def blockEmbedding (K m : ℕ) : Matrix (Fin K) (Fin (m * 2)) ℂ :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

theorem blockEmbedding_isometry {K m : ℕ} (hm : m * 2 ≤ K) :
    (blockEmbedding K m)ᴴ * blockEmbedding K m = 1 := by
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.val, j.isLt.trans_le hm⟩]
  · by_cases hjk : j = k
    · subst hjk
      simp [blockEmbedding]
    · have hval : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      simp [blockEmbedding, hjk, hval]
  · intro i _ hi
    have hval : i.val ≠ j.val := fun h => hi (Fin.ext h)
    simp [blockEmbedding, hval]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The matrix `P` on each of `m` blocks of two basis vectors of `ℂᴷ`. -/
def onBlocks (K m : ℕ) (P : Mat 2) : Mat K :=
  blockEmbedding K m * kronMat (1 : Mat m) P * (blockEmbedding K m)ᴴ

theorem onBlocks_mul {K m : ℕ} (hm : m * 2 ≤ K) (P Q : Mat 2) :
    onBlocks K m P * onBlocks K m Q = onBlocks K m (P * Q) := by
  unfold onBlocks
  calc _ = blockEmbedding K m * kronMat (1 : Mat m) P * ((blockEmbedding K m)ᴴ * blockEmbedding K m) *
        kronMat (1 : Mat m) Q * (blockEmbedding K m)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [blockEmbedding_isometry hm, Matrix.mul_one, Matrix.mul_assoc (blockEmbedding K m), kronMat_mul,
          Matrix.one_mul]

theorem trace_onBlocks {K m : ℕ} (hm : m * 2 ≤ K) (P : Mat 2) : (onBlocks K m P).trace = m * P.trace := by
  unfold onBlocks
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, blockEmbedding_isometry hm, Matrix.one_mul, trace_kronMat,
    Matrix.trace_one, Fintype.card_fin]

theorem onBlocks_transpose {K m : ℕ} {P : Mat 2} (hP : Pᵀ = P) : (onBlocks K m P)ᵀ = onBlocks K m P := by
  have hreal : ((blockEmbedding K m)ᴴ)ᵀ = blockEmbedding K m := by
    ext i j
    simp only [blockEmbedding, Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hreal' : (blockEmbedding K m)ᵀ = (blockEmbedding K m)ᴴ := by
    rw [← Matrix.transpose_transpose (blockEmbedding K m)ᴴ, hreal]
  have hkron : (kronMat (1 : Mat m) P)ᵀ = kronMat (1 : Mat m) P := by
    ext p q
    have hentry : ∀ i j, P j i = P i j := fun i j => congrFun (congrFun hP i) j
    simp only [kronMat, kronRect, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, hentry, eq_comm]
  unfold onBlocks
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hreal, hreal', hkron, Matrix.mul_assoc]

theorem isHermContraction_onBlocks {K m : ℕ} (hm : m * 2 ≤ K) {P : Mat 2} (hP : IsHermReflection P) :
    IsHermContraction (onBlocks K m P) := by
  constructor
  · unfold onBlocks
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, kronMat_conjTranspose, Matrix.conjTranspose_one, hP.1.eq,
      Matrix.mul_assoc]
  · set projector : Mat K := blockEmbedding K m * (blockEmbedding K m)ᴴ with hdef
    have hsquare : onBlocks K m P * onBlocks K m P = projector := by
      rw [onBlocks_mul hm, hP.2]
      unfold onBlocks
      rw [kronMat_one, Matrix.mul_one]
    have hsquare' : projector * projector = projector := by
      rw [hdef]
      calc _ = blockEmbedding K m * ((blockEmbedding K m)ᴴ * blockEmbedding K m) * (blockEmbedding K m)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [blockEmbedding_isometry hm, Matrix.mul_one]
    have hadjoint : projectorᴴ = projector := by
      rw [hdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - projector)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hadjoint, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsquare', sub_self, sub_zero] at h
    rwa [hsquare]

/-- For every `K ≥ 8` there are observables on `ℂᴷ` with a CHSH value of at least `12/5` in the maximally
entangled state. -/
theorem exists_observables_maxEntangled {K : ℕ} (hK : 8 ≤ K) :
    ∃ A₀ A₁ B₀ B₁ : Mat K, IsHermContraction A₀ ∧ IsHermContraction A₁ ∧ IsHermContraction B₀ ∧
      IsHermContraction B₁ ∧
      12 / 5 ≤ (innerC (maxEntangled K) (chshOp A₀ A₁ B₀ B₁ *ᵥ maxEntangled K)).re := by
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, m * 2 ≤ K ∧ K ≤ m * 2 + 1 := ⟨K / 2, by omega, by omega⟩
  set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) with hc
  have hstar : star c = c := Complex.conj_ofReal _
  have hcc : c * c = 1 / 2 := by
    rw [hc, ← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    norm_num
  let P : Mat 2 := !![c, c; c, -c]
  let Q : Mat 2 := !![c, -c; -c, -c]
  have hZ : IsHermReflection pauliZ :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hX : IsHermReflection pauliX :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hstar' : (starRingEnd ℂ) c = c := hstar
  have hP : IsHermReflection P :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [P, hstar'],
      by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two, hcc] <;> norm_num⟩
  have hQ : IsHermReflection Q :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Q, hstar'],
      by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hcc] <;> norm_num⟩
  have hPt : Pᵀ = P := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hQt : Qᵀ = Q := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  refine ⟨onBlocks K m pauliZ, onBlocks K m pauliX, onBlocks K m P, onBlocks K m Q,
    isHermContraction_onBlocks hm hZ, isHermContraction_onBlocks hm hX, isHermContraction_onBlocks hm hP,
    isHermContraction_onBlocks hm hQ, ?_⟩
  have hK' : 0 < K := by omega
  have hvalue : innerC (maxEntangled K) (chshOp (onBlocks K m pauliZ) (onBlocks K m pauliX) (onBlocks K m P)
      (onBlocks K m Q) *ᵥ maxEntangled K) = ((m * (8 * (1 / Real.sqrt 2)) / K : ℝ) : ℂ) := by
    have htraces : (pauliZ * P).trace = 2 * c ∧ (pauliX * P).trace = 2 * c ∧ (pauliZ * Q).trace = 2 * c ∧
        (pauliX * Q).trace = -(2 * c) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [P, Q, pauliZ, pauliX, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    unfold chshOp
    rw [Matrix.add_mulVec, show ∀ u v w : Fin (K * K) → ℂ, innerC u (v + w) = innerC u v + innerC u w from
      fun u v w => by simp only [innerC, Pi.add_apply, mul_add, Finset.sum_add_distrib],
      innerC_maxEntangled_kronMat hK', innerC_maxEntangled_kronMat hK', onBlocks_transpose hPt,
      onBlocks_transpose hQt, Matrix.add_mul, Matrix.sub_mul, onBlocks_mul hm, onBlocks_mul hm,
      onBlocks_mul hm, onBlocks_mul hm, Matrix.trace_add, Matrix.trace_sub, trace_onBlocks hm,
      trace_onBlocks hm, trace_onBlocks hm, trace_onBlocks hm, htraces.1, htraces.2.1, htraces.2.2.1,
      htraces.2.2.2, hc]
    push_cast
    ring
  rw [hvalue, Complex.ofReal_re]
  have hroot : (7 / 10 : ℝ) ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : Real.sqrt 2 ≤ 10 / 7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hK'
  have hm₁ : (K : ℝ) ≤ m * 2 + 1 := by exact_mod_cast hm'
  have hK₈ : (8 : ℝ) ≤ K := by exact_mod_cast hK
  rw [le_div_iff₀ hKreal]
  have hmpos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_le_mul_of_nonneg_left hroot hmpos]

/-- The expectation in a state close to the pure state `x` is close to the expectation in `x`. -/
theorem expectation_gt_two_of_fidelity {d : ℕ} {σ : Mat d} (hσ : IsDensityMatrix σ) {x : Fin d → ℂ}
    (hx : IsUnitVec x) {O : Mat d} (hlow : (((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Mat d) + O).PosSemidef)
    (hhigh : (((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Mat d) - O).PosSemidef)
    (hvalue : 12 / 5 ≤ (innerC x (O *ᵥ x)).re) (hfidelity : 1 - 1 / 4000 ≤ (innerC x (σ *ᵥ x)).re) :
    2 < (σ * O).trace.re := by
  set c : ℝ := 2 * Real.sqrt 2 with hc
  have hc₁ : 2.828 < c := by
    have : (1.414 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [hc]
    linarith
  have hc₂ : c < 2.8285 := by
    have : Real.sqrt 2 < 1.41425 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [hc]
    linarith
  set R : Mat d := ((c : ℝ) : ℂ) • (1 : Mat d) + O with hR
  set P : Mat d := ketBra x x with hP
  set Q : Mat d := 1 - P with hQ
  have hPH : Pᴴ = P := (ketBra_self_posSemidef x).1.eq
  have hQH : Qᴴ = Q := by rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  -- the pure state cuts out one number
  have hcut : ∀ M : Mat d, P * M * P = innerC x (M *ᵥ x) • P := by
    intro M
    have hket : P = Matrix.vecMulVec x (star x) := rfl
    rw [hket, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, innerC, dotProduct,
      Pi.star_apply]
    try ring
  have hunit : innerC x x = 1 := by
    rw [innerC_self_eq_normSq, show normSq x = 1 from hx, Complex.ofReal_one]
  have hPP : P * P = P := by
    have h := hcut 1
    rwa [Matrix.mul_one, Matrix.one_mulVec, hunit, one_smul] at h
  have hQQ : Q * Q = Q := by
    rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      hPP, sub_self, sub_zero]
  -- expectations in the state
  let T : Mat d → ℝ := fun M => (σ * M).trace.re
  have hTadd : ∀ M N : Mat d, T (M + N) = T M + T N := fun M N => by
    simp only [T, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have hTsmul : ∀ (t : ℝ) (M : Mat d), T ((t : ℂ) • M) = t * T M := fun t M => by
    simp only [T, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hTone : T 1 = 1 := by
    simp only [T, Matrix.mul_one, hσ.2, Complex.one_re]
  have hTnonneg : ∀ {M : Mat d}, M.PosSemidef → 0 ≤ T M := fun hM => trace_mul_nonneg_of_posSemidef hσ.1 hM
  have hTP : (σ * P).trace = innerC x (σ *ᵥ x) := trace_mul_ketBra σ x x
  set F : ℝ := T P with hF
  have hF₁ : 1 - 1 / 4000 ≤ F := by
    rw [hF]
    simp only [T, hTP]
    exact hfidelity
  have hTQ : T Q = 1 - F := by
    have h := hTadd Q P
    rw [hQ, sub_add_cancel, hTone, ← hQ, ← hF] at h
    linarith
  have hQpos : Q.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Q
    rwa [hQH, hQQ] at h
  have hF₂ : F ≤ 1 := by
    have h := hTnonneg hQpos
    rw [hTQ] at h
    linarith
  have hreal : (innerC x (O *ᵥ x)).im = 0 := by
    have hOH : Oᴴ = O := by
      have h := hhigh.1.eq
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal] at h
      exact sub_right_injective h
    have hself : star (innerC x (O *ᵥ x)) = innerC x (O *ᵥ x) := by
      calc star (innerC x (O *ᵥ x)) = innerC (O *ᵥ x) x := by
            simp only [innerC, star_sum, star_mul', star_star]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = innerC x (O *ᵥ x) := by rw [innerC_mulVec_left, hOH]
    exact Complex.conj_eq_iff_im.mp hself
  set v : ℝ := (innerC x (O *ᵥ x)).re with hv
  have hvalue' : innerC x (O *ᵥ x) = (v : ℂ) := Complex.ext rfl (by rw [hreal, Complex.ofReal_im])
  have hPRP : P * R * P = ((c + v : ℝ) : ℂ) • P := by
    rw [hR, Matrix.mul_add, Matrix.add_mul, hcut O, hvalue', Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hPP, ← add_smul, ← Complex.ofReal_add]
  have ha : T (P * R * P) = (c + v) * F := by rw [hPRP, hTsmul]
  -- the parts of `R`
  have hparts : R = P * R * P + (P * R * Q + Q * R * P) + Q * R * Q := by
    rw [hQ]
    noncomm_ring
  have hsum : T R = (c + v) * F + T (P * R * Q + Q * R * P) + T (Q * R * Q) := by
    conv_lhs => rw [hparts]
    rw [hTadd, hTadd, ha]
  have hTR : T R = c + T O := by rw [hR, hTadd, hTsmul, hTone, mul_one]
  have hfirst : 0 ≤ (1 / 20) ^ 2 * ((c + v) * F) + 1 / 20 * T (P * R * Q + Q * R * P) + T (Q * R * Q) := by
    have h := hTnonneg (hlow.conjTranspose_mul_mul_same (((1 / 20 : ℝ) : ℂ) • P + Q))
    have hexpand : (((1 / 20 : ℝ) : ℂ) • P + Q)ᴴ * R * (((1 / 20 : ℝ) : ℂ) • P + Q) =
        (((1 / 20) ^ 2 : ℝ) : ℂ) • (P * R * P) + ((1 / 20 : ℝ) : ℂ) • (P * R * Q + Q * R * P) +
          Q * R * Q := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPH, hQH, Complex.star_def,
        Complex.conj_ofReal]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add,
        pow_two, Complex.ofReal_mul]
      abel
    rw [hexpand, hTadd, hTadd, hTsmul, hTsmul, ha] at h
    exact h
  have hsecond : T (Q * R * Q) ≤ 2 * c * (1 - F) := by
    have h := hTnonneg (hhigh.conjTranspose_mul_mul_same Q)
    rw [hQH] at h
    have hadd : Q * R * Q + Q * (((c : ℝ) : ℂ) • (1 : Mat d) - O) * Q = ((2 * c : ℝ) : ℂ) • Q := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, hR, add_add_sub_cancel, ← add_smul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, hQQ, ← Complex.ofReal_add, ← two_mul]
    have h' := congrArg T hadd
    rw [hTadd, hTsmul, hTQ] at h'
    linarith
  have hproduct : (c + 12 / 5) * (1 - 1 / 4000) ≤ (c + v) * F :=
    mul_le_mul (by linarith) hF₁ (by norm_num) (by linarith)
  have hsmall : c * (1 - F) ≤ 2.8285 * (1 / 4000) :=
    mul_le_mul hc₂.le (by linarith) (by linarith) (by norm_num)
  have hgoal : T O = (σ * O).trace.re := rfl
  rw [← hgoal]
  linarith

/-- A state with fidelity at least `1 - 1/4000` to a maximally entangled state of dimension at least eight
has a CHSH value above two, with observables that depend on the dimension only. -/
theorem exists_observables_of_fidelity {K : ℕ} (hK : 8 ≤ K) :
    ∃ A₀ A₁ B₀ B₁ : Mat K, IsHermContraction A₀ ∧ IsHermContraction A₁ ∧ IsHermContraction B₀ ∧
      IsHermContraction B₁ ∧ ∀ σ : Mat (K * K), IsDensityMatrix σ →
        1 - 1 / 4000 ≤ (innerC (maxEntangled K) (σ *ᵥ maxEntangled K)).re →
          2 < (σ * chshOp A₀ A₁ B₀ B₁).trace.re := by
  obtain ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, hvalue⟩ := exists_observables_maxEntangled hK
  refine ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, fun σ hσ hfidelity => ?_⟩
  have h := chshOp_tsirelson_psd (-A₀) (-A₁) B₀ B₁ hA₀.neg hA₁.neg hB₀ hB₁
  rw [chshOp_neg, sub_neg_eq_add] at h
  exact expectation_gt_two_of_fidelity hσ (isUnitVec_maxEntangled (by omega)) h
    (chshOp_tsirelson_psd A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁) hvalue hfidelity

end DepolarizingCriterion
