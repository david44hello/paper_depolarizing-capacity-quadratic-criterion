-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Paper.Definitions
public import DepolarizingCriterion.Capacity.InputPreparation
public import DepolarizingCriterion.Capacity.StateChannel

/-!
# Filters of Alice (Section 4.2)

A filter is an operation of Alice alone that may fail: a finite family of Kraus operators whose sum
`∑ KᴴK` is at most `1`. The failure can be completed to a measurement whose further outcomes carry no
coherent information. Filters on separate copies multiply. A pure state of full Schmidt rank can be
filtered into every other pure state with the same second system.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace DepolarizingCriterion

/-! ## Composition and scaling -/

theorem localFilter_mul {r s a b : ℕ} (A : Matrix (Fin r) (Fin s) ℂ) (B : Matrix (Fin s) (Fin a) ℂ)
    (σ : Mat (a * b)) : localFilter (A * B) σ = localFilter A (localFilter B σ) := by
  have h : kronRect (A * B) (1 : Mat b) = kronRect A (1 : Mat b) * kronRect B (1 : Mat b) := by
    rw [QuantumChannel.kronRect_mul, Matrix.one_mul]
  unfold localFilter
  rw [h, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem localFilter_smul {r a b : ℕ} (K : Matrix (Fin r) (Fin a) ℂ) (c : ℂ) (σ : Mat (a * b)) :
    localFilter K (c • σ) = c • localFilter K σ := by
  unfold localFilter
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem statePow_smul {a b : ℕ} (c : ℂ) (ω : Mat (a * b)) (n : ℕ) :
    statePow (c • ω) n = c ^ n • statePow ω n := by
  ext p q
  simp only [statePow, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem pairDigit_finProd (a b n : ℕ) (α : Fin (a ^ n)) (x : Fin (b ^ n)) (s : Fin n) :
    pairDigit a b n (finProdFinEquiv (α, x)) s =
      finProdFinEquiv (finPowEquiv a n α s, finPowEquiv b n x s) := by
  unfold pairDigit
  rw [Equiv.symm_apply_apply, siteLetter_eq, siteLetter_eq]

/-! ## The completion to a measurement -/

/-- A filter with outputs in a qubit is a part of a measurement whose other outcomes have no coherent
information. -/
theorem exists_instrument_of_filter {L a b : ℕ} {σ : Mat (a * b)} (hσ : σ.IsHermitian)
    {K : Fin L → Matrix (Fin 2) (Fin a) ℂ} (hK : IsFilter K) :
    ∃ (L' : ℕ) (K' : Fin L' → Matrix (Fin 2) (Fin a) ℂ), IsInstrument K' ∧
      instrumentInfo σ K' = instrumentInfo σ K := by
  obtain ⟨F, hF⟩ := exists_eq_conjTranspose_mul_self hK
  let K₀ : Fin a → Matrix (Fin 2) (Fin a) ℂ := fun j =>
    Matrix.of fun i α => if i = 0 then F j α else 0
  have hK₀ : ∑ j, (K₀ j)ᴴ * K₀ j = Fᴴ * F := by
    ext α α'
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, K₀, Matrix.of_apply]
    simp
  refine ⟨L + a, Fin.append K K₀, ?_, ?_⟩
  · unfold IsInstrument
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hK₀, ← hF]
    abel
  · unfold instrumentInfo
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have hzero : ∀ j, coherentInfo (localFilter (K₀ j) σ) = 0 := fun j =>
      coherentInfo_localFilter_of_row_zero (K₀ j) (fun α => by simp [K₀]) hσ
    simp only [hzero, Finset.sum_const_zero, add_zero]

/-! ## Filters on several copies -/

/-- The operator `K ⊗ ⋯ ⊗ K` in the word basis. -/
def powMat {r a : ℕ} (K : Matrix (Fin r) (Fin a) ℂ) (n : ℕ) : Matrix (Fin (r ^ n)) (Fin (a ^ n)) ℂ :=
  Matrix.of fun β α => ∏ s, K (finPowEquiv r n β s) (finPowEquiv a n α s)

theorem powMat_mul {r s a : ℕ} (A : Matrix (Fin r) (Fin s) ℂ) (B : Matrix (Fin s) (Fin a) ℂ) (n : ℕ) :
    powMat A n * powMat B n = powMat (A * B) n := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [powMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum, ← (finPowEquiv s n).sum_comp]
  exact Finset.sum_congr rfl fun k _ => Finset.prod_mul_distrib.symm

theorem powMat_conjTranspose {r a : ℕ} (K : Matrix (Fin r) (Fin a) ℂ) (n : ℕ) :
    (powMat K n)ᴴ = powMat Kᴴ n := by
  ext p q
  simp only [powMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

theorem powMat_one (a n : ℕ) : powMat (1 : Mat a) n = 1 := by
  ext p q
  simp only [powMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨s, hs⟩ : ∃ s, finPowEquiv a n p s ≠ finPowEquiv a n q s := by
      by_contra hall
      push Not at hall
      exact h ((finPowEquiv a n).injective (funext hall))
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

/-- Several uses of a filter are a filter. -/
theorem powMat_bound {r a : ℕ} {K : Matrix (Fin r) (Fin a) ℂ} (hK : (1 - Kᴴ * K).PosSemidef) (n : ℕ) :
    (1 - (powMat K n)ᴴ * powMat K n).PosSemidef := by
  obtain ⟨F, hF⟩ := exists_eq_conjTranspose_mul_self (Matrix.posSemidef_conjTranspose_mul_self K)
  have hpow : (powMat K n)ᴴ * powMat K n = (powMat F n)ᴴ * powMat F n := by
    rw [powMat_conjTranspose, powMat_conjTranspose, powMat_mul, powMat_mul, hF]
  have hone : ∀ v, normSq (F *ᵥ v) ≤ 1 * normSq v := by
    refine (posSemidef_sub_iff_normSq_le F 1).mp ?_
    rw [Complex.ofReal_one, one_smul, ← hF]
    exact hK
  have h := (posSemidef_sub_iff_normSq_le (powMat F n) (1 ^ n)).mpr
    (normSq_wordMat_mulVec_le zero_le_one (fun _ : Fin n => F) fun _ => hone)
  rwa [one_pow, Complex.ofReal_one, one_smul, ← hpow] at h

/-- Filters on separate copies multiply. -/
theorem localFilter_powMat {r a b : ℕ} (K : Matrix (Fin r) (Fin a) ℂ) (ω : Mat (a * b)) (n : ℕ) :
    localFilter (powMat K n) (statePow ω n) = statePow (localFilter K ω) n := by
  ext p q
  obtain ⟨⟨β, x⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨β', y⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [localFilter_apply]
  simp only [statePow, Matrix.of_apply, pairDigit_finProd, localFilter_apply]
  rw [Fintype.prod_sum, ← (finPowEquiv a n).sum_comp]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Fintype.prod_sum, ← (finPowEquiv a n).sum_comp]
  refine Finset.sum_congr rfl fun α' _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [powMat, Matrix.of_apply, star_prod]

/-! ## Outputs of a channel on pure inputs -/

/-- The vector `ψ ⊗ ⋯ ⊗ ψ`, with all first systems before all second systems. -/
def powVec {r d : ℕ} (ψ : Fin (r * d) → ℂ) (n : ℕ) : Fin (r ^ n * d ^ n) → ℂ :=
  fun p => ∏ s, ψ (pairDigit r d n p s)

theorem coefficientMatrix_powVec {r d : ℕ} (ψ : Fin (r * d) → ℂ) (n : ℕ) :
    coefficientMatrix (powVec ψ n) = powMat (coefficientMatrix ψ) n := by
  ext α i
  simp only [coefficientMatrix, powVec, powMat, Matrix.of_apply, pairDigit_finProd]

/-- Several copies of an output state are an output state of several uses. -/
theorem statePow_referenceOutput {r dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (ψ : Fin (r * dIn) → ℂ)
    (n : ℕ) : statePow (referenceOutput 𝒯 ψ) n = referenceOutput (𝒯.tensorPow n) (powVec ψ n) := by
  ext p q
  obtain ⟨⟨α, x⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨β, y⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [referenceOutput_apply, apply_eq_sum_unitEntry]
  simp only [statePow, Matrix.of_apply, pairDigit_finProd, referenceOutput_apply, apply_eq_sum_unitEntry]
  rw [Fintype.prod_sum, ← (finPowEquiv dIn n).sum_comp]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Fintype.prod_sum, ← (finPowEquiv dIn n).sum_comp]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_mul_distrib, unitEntry_tensorPow_word]
  simp only [ketBra, Matrix.of_apply, labelPart, powVec, pairDigit_finProd, star_prod,
    Finset.prod_mul_distrib]

/-- A filter of Alice acts on the pure input. -/
theorem localFilter_referenceOutput {r a dIn dOut : ℕ} (K : Matrix (Fin r) (Fin a) ℂ)
    (𝒯 : QuantumChannel dIn dOut) (ψ : Fin (a * dIn) → ℂ) :
    localFilter K (referenceOutput 𝒯 ψ) = referenceOutput 𝒯 (kronRect K (1 : Mat dIn) *ᵥ ψ) := by
  unfold localFilter referenceOutput QuantumChannel.apply
  change kronRect K (1 : Mat dOut) * (∑ k : Fin (1 * 𝒯.numKraus),
      kronRect (1 : Mat a) (𝒯.kraus (finProdFinEquiv.symm k).2) * ketBra ψ ψ *
        (kronRect (1 : Mat a) (𝒯.kraus (finProdFinEquiv.symm k).2))ᴴ) * (kronRect K (1 : Mat dOut))ᴴ =
    ∑ k : Fin (1 * 𝒯.numKraus), kronRect (1 : Mat r) (𝒯.kraus (finProdFinEquiv.symm k).2) *
      ketBra (kronRect K (1 : Mat dIn) *ᵥ ψ) (kronRect K (1 : Mat dIn) *ᵥ ψ) *
        (kronRect (1 : Mat r) (𝒯.kraus (finProdFinEquiv.symm k).2))ᴴ
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  set E := 𝒯.kraus (finProdFinEquiv.symm k).2
  have hcomm : kronRect K (1 : Mat dOut) * kronRect (1 : Mat a) E =
      kronRect (1 : Mat r) E * kronRect K (1 : Mat dIn) := by
    rw [QuantumChannel.kronRect_mul, QuantumChannel.kronRect_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [← mul_ketBra_mul_conjTranspose]
  calc _ = kronRect K (1 : Mat dOut) * kronRect (1 : Mat a) E * ketBra ψ ψ *
        (kronRect K (1 : Mat dOut) * kronRect (1 : Mat a) E)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hcomm, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

theorem coefficientMatrix_kronRect_mulVec {r a d : ℕ} (K : Matrix (Fin r) (Fin a) ℂ)
    (ψ : Fin (a * d) → ℂ) :
    coefficientMatrix (kronRect K (1 : Mat d) *ᵥ ψ) = K * coefficientMatrix ψ := by
  ext i x
  rw [Matrix.mul_apply]
  simp only [coefficientMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [kronRect, Matrix.one_apply]

theorem coefficientMatrix_injective {r d : ℕ} {φ χ : Fin (r * d) → ℂ}
    (h : coefficientMatrix φ = coefficientMatrix χ) : φ = χ := by
  funext p
  obtain ⟨⟨i, x⟩, rfl⟩ := finProdFinEquiv.surjective p
  exact congrFun (congrFun h i) x

/-- A small multiple of every operator is a filter. -/
theorem exists_pos_smul_bound {r a : ℕ} (B : Matrix (Fin r) (Fin a) ℂ) :
    ∃ t : ℝ, 0 < t ∧ (1 - ((t : ℂ) • B)ᴴ * ((t : ℂ) • B)).PosSemidef := by
  have hB := Matrix.posSemidef_conjTranspose_mul_self B
  have hnonneg : ∀ i, 0 ≤ hB.1.eigenvalues i := hB.eigenvalues_nonneg
  set S : ℝ := 1 + ∑ i, hB.1.eigenvalues i with hS
  have hSpos : 0 < S := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hnonneg i
    linarith
  have hle : ∀ i, hB.1.eigenvalues i ≤ S := fun i => by
    have := Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
    linarith
  refine ⟨(Real.sqrt S)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hSpos), ?_⟩
  set W : Mat a := (hB.1.eigenvectorUnitary : Mat a) with hW
  have hWW : W * Wᴴ = 1 := unitary_mul_conjTranspose (eigenvectorUnitary_unitary hB.1)
  have htt : (((Real.sqrt S)⁻¹ : ℝ) : ℂ) * (((Real.sqrt S)⁻¹ : ℝ) : ℂ) = ((S⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hSpos.le]
  have hsquare : ((((Real.sqrt S)⁻¹ : ℝ) : ℂ) • B)ᴴ * ((((Real.sqrt S)⁻¹ : ℝ) : ℂ) • B) =
      ((S⁻¹ : ℝ) : ℂ) • (Bᴴ * B) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_ofReal, htt]
  have hdiag : (1 : Mat a) - ((S⁻¹ : ℝ) : ℂ) • (Bᴴ * B) =
      W * Matrix.diagonal (fun i => ((1 - S⁻¹ * hB.1.eigenvalues i : ℝ) : ℂ)) * Wᴴ := by
    have hsplit : Matrix.diagonal (fun i => ((1 - S⁻¹ * hB.1.eigenvalues i : ℝ) : ℂ)) =
        (1 : Mat a) - ((S⁻¹ : ℝ) : ℂ) • Matrix.diagonal (fun i => (hB.1.eigenvalues i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hsplit, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWW, Matrix.mul_smul, Matrix.smul_mul,
      ← eq_conj_diagonal_eigenvalues hB.1]
  rw [hsquare, hdiag]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal fun i => ?_) W
  have h : (0 : ℝ) ≤ 1 - S⁻¹ * hB.1.eigenvalues i := by
    rw [sub_nonneg, inv_mul_le_iff₀ hSpos, mul_one]
    exact hle i
  change (0 : ℂ) ≤ ((1 - S⁻¹ * hB.1.eigenvalues i : ℝ) : ℂ)
  exact_mod_cast h

/-- From a pure state of full Schmidt rank a filter of Alice makes a multiple of every pure state with the
same second system. -/
theorem exists_filter_of_input {r a d : ℕ} {ψ : Fin (a * d) → ℂ} {N : Matrix (Fin d) (Fin a) ℂ}
    (hN : N * coefficientMatrix ψ = 1) (φ : Fin (r * d) → ℂ) :
    ∃ (K : Matrix (Fin r) (Fin a) ℂ) (t : ℝ), 0 < t ∧ (1 - Kᴴ * K).PosSemidef ∧
      kronRect K (1 : Mat d) *ᵥ ψ = (t : ℂ) • φ := by
  obtain ⟨t, ht, hbound⟩ := exists_pos_smul_bound (coefficientMatrix φ * N)
  refine ⟨(t : ℂ) • (coefficientMatrix φ * N), t, ht, hbound, coefficientMatrix_injective ?_⟩
  rw [coefficientMatrix_kronRect_mulVec, Matrix.smul_mul, Matrix.mul_assoc, hN, Matrix.mul_one]
  rfl

/-! ## Blocks of copies -/

/-- A word of `m` words of length `n` is a word of length `n m`. -/
def wordBlock (a n m : ℕ) : Fin ((a ^ n) ^ m) ≃ Fin (a ^ (n * m)) :=
  (finPowEquiv (a ^ n) m).trans ((Equiv.piCongrRight fun _ => finPowEquiv a n).trans
    ((Equiv.curry (Fin m) (Fin n) (Fin a)).symm.trans
      ((((Equiv.prodComm (Fin m) (Fin n)).trans finProdFinEquiv).arrowCongr (Equiv.refl (Fin a))).trans
        (finPowEquiv a (n * m)).symm)))

theorem finPowEquiv_wordBlock (a n m : ℕ) (α : Fin ((a ^ n) ^ m)) (i : Fin n) (j : Fin m) :
    finPowEquiv a (n * m) (wordBlock a n m α) (finProdFinEquiv (i, j)) =
      finPowEquiv a n (finPowEquiv (a ^ n) m α j) i := by
  simp only [wordBlock, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.arrowCongr_apply,
    Function.comp_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.coe_refl]
  rfl

theorem statePow_wordBlock {a b : ℕ} (ω : Mat (a * b)) (n m : ℕ) (α β : Fin ((a ^ n) ^ m))
    (x y : Fin ((b ^ n) ^ m)) :
    statePow ω (n * m) (finProdFinEquiv (wordBlock a n m α, wordBlock b n m x))
        (finProdFinEquiv (wordBlock a n m β, wordBlock b n m y)) =
      statePow (statePow ω n) m (finProdFinEquiv (α, x)) (finProdFinEquiv (β, y)) := by
  simp only [statePow, Matrix.of_apply, pairDigit_finProd]
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type_right]
  simp only [finPowEquiv_wordBlock]

/-- The coherent information does not depend on the names of Bob's basis vectors. -/
theorem coherentInfo_eq_of_names {r b b' : ℕ} {G : Mat (r * b)} {G' : Mat (r * b')} (f : Fin b ≃ Fin b')
    (h : ∀ i j x y, G' (finProdFinEquiv (i, f x)) (finProdFinEquiv (j, f y)) =
      G (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y))) : coherentInfo G' = coherentInfo G := by
  have h₁ : G' = Matrix.reindex (prodIndexCongr (Equiv.refl (Fin r)) f)
      (prodIndexCongr (Equiv.refl (Fin r)) f) G := by
    ext p q
    obtain ⟨p, rfl⟩ := (prodIndexCongr (Equiv.refl (Fin r)) f).surjective p
    obtain ⟨q, rfl⟩ := (prodIndexCongr (Equiv.refl (Fin r)) f).surjective q
    obtain ⟨⟨i, x⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, y⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      prodIndexCongr_apply, prodIndexCongr_apply]
    exact h i j x y
  have h₂ : traceFst G' = Matrix.reindex f f (traceFst G) := by
    ext x y
    obtain ⟨x, rfl⟩ := f.surjective x
    obtain ⟨y, rfl⟩ := f.surjective y
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp only [traceFst, Matrix.of_apply, h]
  unfold coherentInfo
  rw [h₂, vnEntropy_reindex, h₁, vnEntropy_reindex]

/-- A measurement on `m` blocks of `n` copies is a measurement on `n m` copies. -/
theorem exists_instrument_wordBlock {a b : ℕ} (ω : Mat (a * b)) {n m L r : ℕ}
    {C : Fin L → Matrix (Fin r) (Fin ((a ^ n) ^ m)) ℂ} (hC : IsInstrument C) :
    ∃ C' : Fin L → Matrix (Fin r) (Fin (a ^ (n * m))) ℂ, IsInstrument C' ∧
      instrumentInfo (statePow ω (n * m)) C' = instrumentInfo (statePow (statePow ω n) m) C := by
  refine ⟨fun l => (C l).submatrix id (wordBlock a n m).symm, ?_, ?_⟩
  · unfold IsInstrument at hC ⊢
    have hterm : ∀ l, ((C l).submatrix id (wordBlock a n m).symm)ᴴ *
        (C l).submatrix id (wordBlock a n m).symm =
        ((C l)ᴴ * C l).submatrix (wordBlock a n m).symm (wordBlock a n m).symm := by
      intro l
      ext p q
      simp [Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun l _ => hterm l]
    ext p q
    have h := congrFun (congrFun hC ((wordBlock a n m).symm p)) ((wordBlock a n m).symm q)
    rw [Matrix.sum_apply] at h ⊢
    simp only [Matrix.submatrix_apply]
    rw [h, Matrix.one_apply, Matrix.one_apply]
    simp
  · unfold instrumentInfo
    refine Finset.sum_congr rfl fun l _ => coherentInfo_eq_of_names (wordBlock b n m) fun i j x y => ?_
    rw [localFilter_apply, localFilter_apply, ← (wordBlock a n m).sum_comp]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← (wordBlock a n m).sum_comp]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [statePow_wordBlock]
    simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]

end DepolarizingCriterion
