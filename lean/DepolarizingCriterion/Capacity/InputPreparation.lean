-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.QubitReduction
public import DepolarizingCriterion.Capacity.CodingStep

/-!
# Alice prepares an input of the qubit channel (Section 4)

A pure input with a qubit reference for `n` uses of the qubit channel becomes a measurement of Alice on `n`
copies of the state. She succeeds with a probability that depends only on `n` and on the norm of `S`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace DepolarizingCriterion

/-- The entropy of a block diagonal matrix is the sum of the entropies of the blocks. -/
theorem vnEntropy_blockDiagonal {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : m → Matrix n n ℂ} (hA : ∀ i, (A i).IsHermitian) :
    vnEntropy (Matrix.blockDiagonal A) = ∑ i, vnEntropy (A i) := by
  have hW : ∀ i, (Matrix.of fun p q => (hA i).eigenvectorUnitary.1 p q)ᴴ *
      (Matrix.of fun p q => (hA i).eigenvectorUnitary.1 p q) = (1 : Matrix n n ℂ) := fun i =>
    Matrix.mem_unitaryGroup_iff'.mp (hA i).eigenvectorUnitary.prop
  set W : m → Matrix n n ℂ := fun i => (hA i).eigenvectorUnitary.1 with hWdef
  have hW' : ∀ i, (W i)ᴴ * W i = 1 := hW
  have hAW : ∀ i, A i = W i * Matrix.diagonal (fun k => ((hA i).eigenvalues k : ℂ)) * (W i)ᴴ :=
    fun i => (hA i).spectral_theorem
  have hblock : (Matrix.blockDiagonal W)ᴴ * Matrix.blockDiagonal W = 1 := by
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    simp only [hW']
    exact Matrix.blockDiagonal_one
  have hAblock : Matrix.blockDiagonal A = Matrix.blockDiagonal W *
      Matrix.diagonal (fun p : n × m => (((hA p.2).eigenvalues p.1 : ℝ) : ℂ)) *
        (Matrix.blockDiagonal W)ᴴ := by
    have hdiag : Matrix.diagonal (fun p : n × m => (((hA p.2).eigenvalues p.1 : ℝ) : ℂ)) =
        Matrix.blockDiagonal fun i => Matrix.diagonal fun k => ((hA i).eigenvalues k : ℂ) :=
      (Matrix.blockDiagonal_diagonal fun i k => ((hA i).eigenvalues k : ℂ)).symm
    rw [hdiag, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
      ← Matrix.blockDiagonal_mul]
    exact congrArg Matrix.blockDiagonal (funext hAW)
  rw [vnEntropy_of_diagonal _ hblock hAblock, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (vnEntropy_of_diagonal _ (hW' i) (hAW i)).symm

/-- The operator `∑ i, ψ(s, i) S^(i 1) ⊗ ... ⊗ S^(i n)` in the basis of the columns of `W`: the row `β` is the
operator of Alice for the result `β` of her measurement. -/
noncomputable def inputOp {a : ℕ} (W S : Mat a) (n : ℕ) (φ : Fin (2 ^ n) → ℂ) : Mat (a ^ n) :=
  Matrix.of fun β α => ∑ i : Fin (2 ^ n), φ i * ∏ r : Fin n,
    rowOp W S (Pi.single (finPowEquiv 2 n i r) 1) (finPowEquiv a n β r) (finPowEquiv a n α r)

/-- `Aᴴ A ≤ c` in terms of vectors. -/
theorem posSemidef_sub_iff_normSq_le {d : ℕ} (A : Mat d) (c : ℝ) :
    ((c : ℂ) • (1 : Mat d) - Aᴴ * A).PosSemidef ↔ ∀ v, normSq (A *ᵥ v) ≤ c * normSq v := by
  have hvalue : ∀ v, (innerC v (((c : ℂ) • (1 : Mat d) - Aᴴ * A) *ᵥ v)).re =
      c * normSq v - normSq (A *ᵥ v) := by
    intro v
    have hsub : innerC v (((c : ℂ) • (1 : Mat d) - Aᴴ * A) *ᵥ v) =
        (c : ℂ) * innerC v v - innerC v (Aᴴ *ᵥ (A *ᵥ v)) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      unfold innerC
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsub, ← innerC_mulVec_left, innerC_self_eq_normSq, innerC_self_eq_normSq, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.ofReal_re]
  rw [posSemidef_iff_innerC]
  constructor
  · intro h v
    have := h.2 v
    rw [hvalue] at this
    linarith
  · intro h
    refine ⟨?_, fun v => by rw [hvalue]; linarith [h v]⟩
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The bounds of two factors multiply. -/
theorem normSq_kronMat_mulVec_le {d₁ d₂ : ℕ} {X : Mat d₁} {Y : Mat d₂} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hX : ∀ v, normSq (X *ᵥ v) ≤ c₁ * normSq v) (hY : ∀ v, normSq (Y *ᵥ v) ≤ c₂ * normSq v)
    (v : Fin (d₁ * d₂) → ℂ) : normSq (kronMat X Y *ᵥ v) ≤ c₁ * c₂ * normSq v := by
  have hX' := (posSemidef_sub_iff_normSq_le X c₁).mpr hX
  have hY' := (posSemidef_sub_iff_normSq_le Y c₂).mpr hY
  have hc : (0 : ℂ) ≤ (c₁ : ℂ) := by exact_mod_cast hc₁
  have h := ((kronMat_posSemidef_left (d₂ := d₂) hX').conjTranspose_mul_mul_same (kronMat 1 Y)).add
    ((kronMat_posSemidef_right (d₁ := d₁) hY').smul hc)
  refine (posSemidef_sub_iff_normSq_le (kronMat X Y) (c₁ * c₂)).mp ?_ v
  convert h using 1
  simp only [kronMat_conjTranspose, kronMat_mul, kronMat_sub_left, kronMat_sub_right, kronMat_smul_left,
    kronMat_smul_right, Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, kronMat_one, smul_sub, smul_smul]
  push_cast
  abel

/-- The tensor product of the matrices `A r` in the word basis. -/
def wordMat {a n : ℕ} (A : Fin n → Mat a) : Mat (a ^ n) :=
  Matrix.of fun β α => ∏ r, A r (finPowEquiv a n β r) (finPowEquiv a n α r)

theorem normSq_wordMat_mulVec_le {a : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ∀ {n : ℕ} (A : Fin n → Mat a), (∀ r v, normSq (A r *ᵥ v) ≤ c * normSq v) →
      ∀ v, normSq (wordMat A *ᵥ v) ≤ c ^ n * normSq v := by
  intro n
  induction n with
  | zero =>
    intro A _ v
    have hone : wordMat A = 1 := by
      ext p q
      have hpq : p = q := (finPowEquiv a 0).injective (funext fun i => Fin.elim0 i)
      subst hpq
      rw [Matrix.one_apply_eq]
      exact Fin.prod_univ_zero fun r : Fin 0 => A r (finPowEquiv a 0 p r) (finPowEquiv a 0 p r)
    rw [hone, Matrix.one_mulVec, show c ^ 0 = (1 : ℝ) from pow_zero c]
    exact (one_mul (normSq v)).ge
  | succ n ih =>
    intro A hA v
    have hkron : ∀ p q : Fin (a ^ n * a), wordMat A p q =
        kronMat (wordMat fun r : Fin n => A r.castSucc) (A (Fin.last n)) p q := by
      intro p q
      change (∏ r : Fin (n + 1), A r (finPowEquiv a (n + 1) p r) (finPowEquiv a (n + 1) q r)) = _
      rw [Fin.prod_univ_castSucc]
      simp only [finPowEquiv_succ_castSucc, finPowEquiv_succ_last]
      rfl
    calc normSq (wordMat A *ᵥ v) =
          normSq (kronMat (wordMat fun r : Fin n => A r.castSucc) (A (Fin.last n)) *ᵥ
            (v : Fin (a ^ n * a) → ℂ)) :=
          congrArg (fun M : Mat (a ^ n * a) => normSq (M *ᵥ (v : Fin (a ^ n * a) → ℂ))) (Matrix.ext hkron)
      _ ≤ c ^ n * c * normSq (v : Fin (a ^ n * a) → ℂ) :=
          normSq_kronMat_mulVec_le (pow_nonneg hc n) (ih _ fun r => hA r.castSucc) (hA (Fin.last n)) _
      _ = c ^ (n + 1) * normSq v := by rw [show c ^ (n + 1) = c ^ n * c from pow_succ c n]

theorem rowOp_single_bound {a : ℕ} {W S : Mat a} (hW : Wᴴ * W = 1) (hS : S.IsHermitian) {s : ℝ}
    (hs : 1 ≤ s) (hbound : (((s ^ 2 : ℝ) : ℂ) • (1 : Mat a) - S * S).PosSemidef) (j : Fin 2)
    (v : Fin a → ℂ) : normSq (rowOp W S (Pi.single j 1) *ᵥ v) ≤ s ^ 2 * normSq v := by
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hnorm : ∀ u : Fin a → ℂ, normSq (Wᴴ *ᵥ u) = normSq u := by
    intro u
    have h : ((normSq (Wᴴ *ᵥ u) : ℝ) : ℂ) = ((normSq u : ℝ) : ℂ) := by
      rw [← innerC_self_eq_normSq, innerC_mulVec_left, Matrix.conjTranspose_conjTranspose,
        Matrix.mulVec_mulVec, hW', Matrix.one_mulVec, innerC_self_eq_normSq]
    exact_mod_cast h
  fin_cases j
  · change normSq (rowOp W S (Pi.single 0 1) *ᵥ v) ≤ s ^ 2 * normSq v
    have h₀ : rowOp W S (Pi.single 0 1) = Wᴴ := by rw [rowOp_eq_add]; simp
    rw [h₀, hnorm]
    have hsq : 1 ≤ s ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (normSq_nonneg v)]
  · change normSq (rowOp W S (Pi.single 1 1) *ᵥ v) ≤ s ^ 2 * normSq v
    have h₁ : rowOp W S (Pi.single 1 1) = Wᴴ * S := by rw [rowOp_eq_add]; simp
    rw [h₁, ← Matrix.mulVec_mulVec, hnorm]
    refine (posSemidef_sub_iff_normSq_le S (s ^ 2)).mp ?_ v
    rwa [hS.eq]

/-- The operator of Alice is bounded by `2^n s^(2n)`. -/
theorem inputOp_bound {a : ℕ} {W S : Mat a} (hW : Wᴴ * W = 1) (hS : S.IsHermitian) {s : ℝ} (hs : 1 ≤ s)
    (hbound : (((s ^ 2 : ℝ) : ℂ) • (1 : Mat a) - S * S).PosSemidef) (n : ℕ) (φ : Fin (2 ^ n) → ℂ) :
    (((2 ^ n * s ^ (2 * n) * normSq φ : ℝ) : ℂ) • (1 : Mat (a ^ n)) -
      (inputOp W S n φ)ᴴ * inputOp W S n φ).PosSemidef := by
  rw [posSemidef_sub_iff_normSq_le]
  intro v
  let Q : Fin (2 ^ n) → Mat (a ^ n) := fun i =>
    wordMat fun r => rowOp W S (Pi.single (finPowEquiv 2 n i r) 1)
  have hQ : ∀ i, normSq (Q i *ᵥ v) ≤ (s ^ 2) ^ n * normSq v := fun i =>
    normSq_wordMat_mulVec_le (sq_nonneg s) _
      (fun r u => rowOp_single_bound hW hS hs hbound (finPowEquiv 2 n i r) u) v
  have hentry : ∀ β, (inputOp W S n φ *ᵥ v) β = ∑ i, φ i * (Q i *ᵥ v) β := by
    intro β
    simp only [Matrix.mulVec, dotProduct, inputOp, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
    simp only [Q, wordMat, Matrix.of_apply]
    ring
  have hpoint : ∀ β, Complex.normSq ((inputOp W S n φ *ᵥ v) β) ≤
      normSq φ * ∑ i, Complex.normSq ((Q i *ᵥ v) β) := by
    intro β
    have h := innerC_cauchy_schwarz (fun i => star (φ i)) (fun i => (Q i *ᵥ v) β)
    have h₁ : innerC (fun i => star (φ i)) (fun i => (Q i *ᵥ v) β) = (inputOp W S n φ *ᵥ v) β := by
      rw [hentry]
      unfold innerC
      simp only [star_star]
    have h₂ : normSq (fun i => star (φ i)) = normSq φ := by
      unfold normSq
      simp only [Complex.star_def, Complex.normSq_conj]
    rwa [h₁, h₂] at h
  calc normSq (inputOp W S n φ *ᵥ v) ≤ ∑ β, normSq φ * ∑ i, Complex.normSq ((Q i *ᵥ v) β) :=
        Finset.sum_le_sum fun β _ => hpoint β
    _ = normSq φ * ∑ i, normSq (Q i *ᵥ v) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        rfl
    _ ≤ normSq φ * ∑ _i : Fin (2 ^ n), (s ^ 2) ^ n * normSq v :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hQ i) (normSq_nonneg φ)
    _ = 2 ^ n * s ^ (2 * n) * normSq φ * normSq v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← pow_mul]
        push_cast
        ring

/-- The entries of a tensor power are products over the sites. -/
theorem unitEntry_tensorPow_word {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) :
    ∀ (n : ℕ) (i j : Fin (dIn ^ n)) (p q : Fin (dOut ^ n)), unitEntry (𝒯.tensorPow n) i j p q =
      ∏ r, unitEntry 𝒯 (finPowEquiv dIn n i r) (finPowEquiv dIn n j r) (finPowEquiv dOut n p r)
        (finPowEquiv dOut n q r) := by
  intro n
  induction n with
  | zero =>
    intro i j p q
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact unitEntry_id_one i j p q
  | succ n ih =>
    change ∀ (i j : Fin (dIn ^ n * dIn)) (p q : Fin (dOut ^ n * dOut)),
      unitEntry ((𝒯.tensorPow n).tensor 𝒯) i j p q =
        ∏ r : Fin (n + 1), unitEntry 𝒯 (finPowEquiv dIn (n + 1) i r) (finPowEquiv dIn (n + 1) j r)
          (finPowEquiv dOut (n + 1) p r) (finPowEquiv dOut (n + 1) q r)
    intro i j p q
    rw [Fin.prod_univ_castSucc]
    have hsplit : ∀ {d : ℕ} (k : Fin (d ^ n * d)),
        k = finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) := fun k =>
      (Equiv.apply_symm_apply finProdFinEquiv k).symm
    conv_lhs => rw [hsplit i, hsplit j, hsplit p, hsplit q]
    rw [unitEntry_tensor, ih]
    simp only [finPowEquiv_succ_castSucc, finPowEquiv_succ_last]

/-- The entries of `(A ⊗ 1) σ (A' ⊗ 1)ᴴ`. -/
theorem kronRect_one_conj_apply {r a b : ℕ} (A A' : Matrix (Fin r) (Fin a) ℂ) (σ : Mat (a * b))
    (i j : Fin r) (x y : Fin b) :
    (kronRect A (1 : Mat b) * σ * (kronRect A' (1 : Mat b))ᴴ) (finProdFinEquiv (i, x))
        (finProdFinEquiv (j, y)) =
      ∑ α, ∑ α', A i α * σ (finProdFinEquiv (α, x)) (finProdFinEquiv (α', y)) * star (A' j α') := by
  have hentry : ∀ (B : Matrix (Fin r) (Fin a) ℂ) (i : Fin r) (x : Fin b) (α : Fin a) (z : Fin b),
      kronRect B (1 : Mat b) (finProdFinEquiv (i, x)) (finProdFinEquiv (α, z)) =
        if x = z then B i α else 0 := by
    intro B i x α z
    simp [kronRect, Matrix.one_apply]
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [Matrix.conjTranspose_apply, hentry, hentry, if_pos rfl, if_pos rfl]
    · intro z _ hz
      rw [hentry, if_neg (Ne.symm hz), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro z _ hz
    refine Finset.sum_eq_zero fun α' _ => ?_
    rw [Matrix.conjTranspose_apply, hentry, if_neg (Ne.symm hz), star_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem unitEntry_eq_apply {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (i j : Fin dIn)
    (p q : Fin dOut) :
    unitEntry 𝒯 i j p q = 𝒯.apply (ketBra (Pi.single i 1) (Pi.single j 1)) p q := by
  rw [apply_eq_sum_unitEntry, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp [ketBra]
  · intro k _ hk
    simp [ketBra, hk]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [ketBra, hk]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The entries of the output of `n` uses of the qubit channel. -/
theorem tensorPow_apply_ketBra_eq {a b : ℕ} {ω : Mat (a * b)} {W S : Mat a} {𝒯 : QuantumChannel 2 (a * b)}
    (h𝒯 : ∀ x y : Fin 2 → ℂ, 𝒯.apply (ketBra x y) =
      pinchFst (kronMat (rowOp W S x) 1 * ω * (kronMat (rowOp W S y) 1)ᴴ)) (n : ℕ)
    (φ χ : Fin (2 ^ n) → ℂ) (p q : Fin (a ^ n * b ^ n)) :
    (𝒯.tensorPow n).apply (ketBra φ χ) ((finPowEquiv (a * b) n).symm (pairDigit a b n p))
        ((finPowEquiv (a * b) n).symm (pairDigit a b n q)) =
      pinchFst (kronMat (inputOp W S n φ) 1 * statePow ω n * (kronMat (inputOp W S n χ) 1)ᴴ) p q := by
  obtain ⟨⟨β, x⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨β', y⟩, rfl⟩ := finProdFinEquiv.surjective q
  let R : Fin (2 ^ n) → Fin n → Mat a := fun i r => rowOp W S (Pi.single (finPowEquiv 2 n i r) 1)
  have hdigit : ∀ (β : Fin (a ^ n)) (x : Fin (b ^ n)) (r : Fin n),
      pairDigit a b n (finProdFinEquiv (β, x)) r =
        finProdFinEquiv (finPowEquiv a n β r, finPowEquiv b n x r) := by
    intro β x r
    unfold pairDigit
    rw [Equiv.symm_apply_apply, siteLetter_eq, siteLetter_eq]
  have hsite : ∀ i j r, unitEntry 𝒯 (finPowEquiv 2 n i r) (finPowEquiv 2 n j r)
      (pairDigit a b n (finProdFinEquiv (β, x)) r) (pairDigit a b n (finProdFinEquiv (β', y)) r) =
      if finPowEquiv a n β r = finPowEquiv a n β' r then ∑ α, ∑ α', R i r (finPowEquiv a n β r) α *
        ω (finProdFinEquiv (α, finPowEquiv b n x r)) (finProdFinEquiv (α', finPowEquiv b n y r)) *
          star (R j r (finPowEquiv a n β' r) α') else 0 := by
    intro i j r
    rw [unitEntry_eq_apply, h𝒯, hdigit, hdigit]
    unfold pinchFst
    rw [Matrix.of_apply]
    simp only [Equiv.symm_apply_apply]
    split_ifs
    · exact kronRect_one_conj_apply _ _ ω _ _ _ _
    · rfl
  have hleft : (𝒯.tensorPow n).apply (ketBra φ χ)
      ((finPowEquiv (a * b) n).symm (pairDigit a b n (finProdFinEquiv (β, x))))
      ((finPowEquiv (a * b) n).symm (pairDigit a b n (finProdFinEquiv (β', y)))) =
      ∑ i, ∑ j, φ i * star (χ j) * ∏ r, unitEntry 𝒯 (finPowEquiv 2 n i r) (finPowEquiv 2 n j r)
        (pairDigit a b n (finProdFinEquiv (β, x)) r) (pairDigit a b n (finProdFinEquiv (β', y)) r) := by
    rw [apply_eq_sum_unitEntry]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [unitEntry_tensorPow_word, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  rw [hleft]
  unfold pinchFst
  rw [Matrix.of_apply]
  simp only [Equiv.symm_apply_apply]
  by_cases hβ : β = β'
  · subst hβ
    rw [if_pos rfl]
    refine Eq.trans ?_ (kronRect_one_conj_apply (inputOp W S n φ) (inputOp W S n χ) (statePow ω n) β β x
      y).symm
    have hprod : ∀ i j, ∏ r, unitEntry 𝒯 (finPowEquiv 2 n i r) (finPowEquiv 2 n j r)
        (pairDigit a b n (finProdFinEquiv (β, x)) r) (pairDigit a b n (finProdFinEquiv (β, y)) r) =
        ∑ α : Fin (a ^ n), ∑ α' : Fin (a ^ n),
          (∏ r, R i r (finPowEquiv a n β r) (finPowEquiv a n α r)) *
            statePow ω n (finProdFinEquiv (α, x)) (finProdFinEquiv (α', y)) *
              star (∏ r, R j r (finPowEquiv a n β r) (finPowEquiv a n α' r)) := by
      intro i j
      simp only [hsite, if_true]
      rw [Fintype.prod_sum, ← (finPowEquiv a n).sum_comp]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Fintype.prod_sum, ← (finPowEquiv a n).sum_comp]
      refine Finset.sum_congr rfl fun α' _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, star_prod]
      congr 2
      unfold statePow
      rw [Matrix.of_apply]
      exact Finset.prod_congr rfl fun r _ => by rw [hdigit, hdigit]
    simp only [hprod, inputOp, Matrix.of_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    -- the order of the four sums
    calc ∑ i, ∑ j, ∑ α, ∑ α', φ i * star (χ j) *
          ((∏ r, R i r (finPowEquiv a n β r) (finPowEquiv a n α r)) *
            statePow ω n (finProdFinEquiv (α, x)) (finProdFinEquiv (α', y)) *
              star (∏ r, R j r (finPowEquiv a n β r) (finPowEquiv a n α' r)))
        = ∑ i, ∑ α, ∑ α', ∑ j, φ i * star (χ j) *
          ((∏ r, R i r (finPowEquiv a n β r) (finPowEquiv a n α r)) *
            statePow ω n (finProdFinEquiv (α, x)) (finProdFinEquiv (α', y)) *
              star (∏ r, R j r (finPowEquiv a n β r) (finPowEquiv a n α' r))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ α, ∑ α', ∑ i, ∑ j, φ i * star (χ j) *
          ((∏ r, R i r (finPowEquiv a n β r) (finPowEquiv a n α r)) *
            statePow ω n (finProdFinEquiv (α, x)) (finProdFinEquiv (α', y)) *
              star (∏ r, R j r (finPowEquiv a n β r) (finPowEquiv a n α' r))) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          simp only [R]
          ring
  · rw [if_neg hβ]
    have hne : ∃ r, finPowEquiv a n β r ≠ finPowEquiv a n β' r := by
      by_contra h
      push Not at h
      exact hβ ((finPowEquiv a n).injective (funext h))
    obtain ⟨r, hr⟩ := hne
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hsite, if_neg hr]), mul_zero]

theorem vnEntropy_zero {n : Type*} [Fintype n] [DecidableEq n] : vnEntropy (0 : Matrix n n ℂ) = 0 := by
  have h := vnEntropy_of_diagonal (A := (0 : Matrix n n ℂ)) (W := 1) (fun _ => 0) (by simp) (by simp)
  rw [h]
  simp

/-- The word index of `n` pairs that belongs to a word of Alice and a word of Bob. -/
noncomputable def pairWord (a b n : ℕ) : Fin (a ^ n * b ^ n) ≃ Fin ((a * b) ^ n) :=
  Equiv.ofBijective (fun p => (finPowEquiv (a * b) n).symm (pairDigit a b n p)) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p q h => ?_, by simp [mul_pow]⟩
    have h' := (finPowEquiv (a * b) n).symm.injective h
    have hpair : ∀ r, finPowEquiv a n (finProdFinEquiv.symm p).1 r =
        finPowEquiv a n (finProdFinEquiv.symm q).1 r ∧ finPowEquiv b n (finProdFinEquiv.symm p).2 r =
        finPowEquiv b n (finProdFinEquiv.symm q).2 r := by
      intro r
      have hr := finProdFinEquiv.injective (congrFun h' r)
      simp only [siteLetter_eq] at hr
      exact ⟨congrArg Prod.fst hr, congrArg Prod.snd hr⟩
    refine finProdFinEquiv.symm.injective (Prod.ext ?_ ?_)
    · exact (finPowEquiv a n).injective (funext fun r => (hpair r).1)
    · exact (finPowEquiv b n).injective (funext fun r => (hpair r).2))

theorem pairWord_apply (a b n : ℕ) (p : Fin (a ^ n * b ^ n)) :
    pairWord a b n p = (finPowEquiv (a * b) n).symm (pairDigit a b n p) := rfl

/-- A block diagonal matrix in other names: if the entries of `G` vanish between different blocks, then the
entropy is the sum over the blocks. -/
theorem vnEntropy_eq_sum_of_blocks {N m n : ℕ} {G : Mat N} {A : Fin m → Mat n}
    (hA : ∀ i, (A i).IsHermitian) (e : Fin n × Fin m ≃ Fin N)
    (hG : ∀ i j x y, G (e (x, i)) (e (y, j)) = if i = j then A i x y else 0) :
    vnEntropy G = ∑ i, vnEntropy (A i) := by
  have h : G = Matrix.reindex e e (Matrix.blockDiagonal A) := by
    ext p q
    obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective p
    obtain ⟨⟨y, j⟩, rfl⟩ := e.surjective q
    rw [hG, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Matrix.blockDiagonal_apply]
  rw [h, vnEntropy_reindex, vnEntropy_blockDiagonal hA]

theorem localFilter_apply {r a b : ℕ} (K : Matrix (Fin r) (Fin a) ℂ) (σ : Mat (a * b)) (i j : Fin r)
    (x y : Fin b) :
    localFilter K σ (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) =
      ∑ α, ∑ α', K i α * σ (finProdFinEquiv (α, x)) (finProdFinEquiv (α', y)) * star (K j α') :=
  kronRect_one_conj_apply K K σ i j x y

theorem localFilter_isHermitian {r a b : ℕ} (K : Matrix (Fin r) (Fin a) ℂ) {σ : Mat (a * b)}
    (hσ : σ.IsHermitian) : (localFilter K σ).IsHermitian := by
  unfold localFilter
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hσ.eq, Matrix.mul_assoc]

theorem statePow_isHermitian {a b : ℕ} {ω : Mat (a * b)} (hω : ω.IsHermitian) (n : ℕ) :
    (statePow ω n).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, statePow, Matrix.of_apply, star_prod]
  exact Finset.prod_congr rfl fun r _ => hω.apply _ _

/-- An outcome that leaves Alice in the fixed state `|0⟩` has no coherent information. -/
theorem coherentInfo_localFilter_of_row_zero {a b : ℕ} (K : Matrix (Fin 2) (Fin a) ℂ)
    (hK : ∀ α, K 1 α = 0) {σ : Mat (a * b)} (hσ : σ.IsHermitian) :
    coherentInfo (localFilter K σ) = 0 := by
  let M : Mat b := Matrix.of fun x y => localFilter K σ (finProdFinEquiv (0, x)) (finProdFinEquiv (0, y))
  have hM : M.IsHermitian := by
    ext x y
    exact (localFilter_isHermitian K hσ).apply _ _
  have htrace : traceFst (localFilter K σ) = M := by
    ext x y
    simp only [traceFst, Matrix.of_apply, Fin.sum_univ_two, M]
    rw [localFilter_apply K σ 1 1]
    simp [hK]
  have hentropy : vnEntropy (localFilter K σ) = vnEntropy M := by
    have h := vnEntropy_eq_sum_of_blocks (G := localFilter K σ) (A := ![M, 0])
      (by intro i; fin_cases i; exacts [hM, Matrix.isHermitian_zero])
      ((Equiv.prodComm _ _).trans finProdFinEquiv) (by
        intro i j x y
        change localFilter K σ (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) = _
        fin_cases i <;> fin_cases j
        · rfl
        · change localFilter K σ (finProdFinEquiv (0, x)) (finProdFinEquiv (1, y)) = 0
          rw [localFilter_apply]
          simp [hK]
        · change localFilter K σ (finProdFinEquiv (1, x)) (finProdFinEquiv (0, y)) = 0
          rw [localFilter_apply]
          simp [hK]
        · change localFilter K σ (finProdFinEquiv (1, x)) (finProdFinEquiv (1, y)) = 0
          rw [localFilter_apply]
          simp [hK])
    rw [h, Fin.sum_univ_two]
    simp [vnEntropy_zero]
  unfold coherentInfo
  rw [htrace, hentropy, sub_self, zero_div]

/-- The operators of Alice for the results `β`: their states are the blocks of the output of the qubit
channel. -/
theorem sum_coherentInfo_inputOp {a b : ℕ} {ω : Mat (a * b)} (hω : ω.IsHermitian) {W S : Mat a}
    {𝒯 : QuantumChannel 2 (a * b)} (h𝒯 : ∀ x y : Fin 2 → ℂ, 𝒯.apply (ketBra x y) =
      pinchFst (kronMat (rowOp W S x) 1 * ω * (kronMat (rowOp W S y) 1)ᴴ)) (n : ℕ)
    (ψ : Fin (2 * 2 ^ n) → ℂ) (t : ℝ) :
    ∑ β, coherentInfo (localFilter (Matrix.of fun i α => (t : ℂ) * inputOp W S n (labelPart ψ i) β α)
      (statePow ω n)) = t ^ 2 * coherentInfo (referenceOutput (𝒯.tensorPow n) ψ) := by
  set σ := statePow ω n with hσdef
  have hσ : σ.IsHermitian := statePow_isHermitian hω n
  let K : Fin (a ^ n) → Matrix (Fin 2) (Fin (a ^ n)) ℂ := fun β =>
    Matrix.of fun i α => (t : ℂ) * inputOp W S n (labelPart ψ i) β α
  set G : Mat (2 * (a * b) ^ n) := ((t ^ 2 : ℝ) : ℂ) • referenceOutput (𝒯.tensorPow n) ψ with hG
  have hGH : (referenceOutput (𝒯.tensorPow n) ψ).IsHermitian := (referenceOutput_posSemidef _ ψ).1
  have hentry : ∀ (i j : Fin 2) (β β' : Fin (a ^ n)) (x y : Fin (b ^ n)),
      G (finProdFinEquiv (i, pairWord a b n (finProdFinEquiv (β, x))))
        (finProdFinEquiv (j, pairWord a b n (finProdFinEquiv (β', y)))) =
      if β = β' then localFilter (K β) σ (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) else 0 := by
    intro i j β β' x y
    rw [hG, Matrix.smul_apply, referenceOutput_apply, pairWord_apply, pairWord_apply,
      tensorPow_apply_ketBra_eq h𝒯]
    unfold pinchFst
    rw [Matrix.of_apply]
    simp only [Equiv.symm_apply_apply]
    split_ifs with hβ
    · subst hβ
      have h := kronRect_one_conj_apply (inputOp W S n (labelPart ψ i)) (inputOp W S n (labelPart ψ j))
        (statePow ω n) β β x y
      rw [show kronMat (inputOp W S n (labelPart ψ i)) (1 : Mat (b ^ n)) =
          kronRect (inputOp W S n (labelPart ψ i)) (1 : Mat (b ^ n)) from rfl,
        show kronMat (inputOp W S n (labelPart ψ j)) (1 : Mat (b ^ n)) =
          kronRect (inputOp W S n (labelPart ψ j)) (1 : Mat (b ^ n)) from rfl, h, localFilter_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α' _ => ?_
      simp only [K, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    · rw [smul_zero]
  -- the names of the blocks
  let e : Fin (2 * b ^ n) × Fin (a ^ n) ≃ Fin (2 * (a * b) ^ n) :=
    (finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr ((Equiv.prodComm _ _).trans (finProdFinEquiv.trans (pairWord a b n)))).trans
        finProdFinEquiv))
  have he : ∀ i x β, e (finProdFinEquiv (i, x), β) =
      finProdFinEquiv (i, pairWord a b n (finProdFinEquiv (β, x))) := by
    intro i x β
    simp [e]
  have h₁ : vnEntropy G = ∑ β, vnEntropy (localFilter (K β) σ) := by
    refine vnEntropy_eq_sum_of_blocks (fun β => localFilter_isHermitian (K β) hσ) e ?_
    intro β β' p q
    obtain ⟨⟨i, x⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, y⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [he, he, hentry]
  have h₂ : vnEntropy (traceFst G) = ∑ β, vnEntropy (traceFst (localFilter (K β) σ)) := by
    refine vnEntropy_eq_sum_of_blocks (fun β => traceFst_isHermitian (localFilter_isHermitian (K β) hσ))
      ((Equiv.prodComm _ _).trans (finProdFinEquiv.trans (pairWord a b n))) ?_
    intro β β' x y
    change traceFst G (pairWord a b n (finProdFinEquiv (β, x))) (pairWord a b n (finProdFinEquiv (β', y))) = _
    simp only [traceFst, Matrix.of_apply, hentry]
    split_ifs
    · rfl
    · simp
  have h₃ : coherentInfo G = ∑ β, coherentInfo (localFilter (K β) σ) := by
    unfold coherentInfo
    rw [h₁, h₂, ← Finset.sum_div, ← Finset.sum_sub_distrib]
  rw [← h₃, hG, coherentInfo_smul hGH]

/-- **Alice prepares the input.** For a unit input `ψ` with a qubit reference there is a measurement of Alice on
`n` copies of `ω` whose average coherent information is that of `ψ` for `n` uses of the qubit channel,
divided by `2^n s^(2n)`. -/
theorem exists_instrument_of_input {a b : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω) {W S : Mat a}
    (hW : Wᴴ * W = 1) (hS : S.IsHermitian) {s : ℝ} (hs : 1 ≤ s)
    (hbound : (((s ^ 2 : ℝ) : ℂ) • (1 : Mat a) - S * S).PosSemidef) {𝒯 : QuantumChannel 2 (a * b)}
    (h𝒯 : ∀ x y : Fin 2 → ℂ, 𝒯.apply (ketBra x y) =
      pinchFst (kronMat (rowOp W S x) 1 * ω * (kronMat (rowOp W S y) 1)ᴴ)) (n : ℕ)
    {ψ : Fin (2 * 2 ^ n) → ℂ} (hψ : IsUnitVec ψ) :
    ∃ (L : ℕ) (K : Fin L → Matrix (Fin 2) (Fin (a ^ n)) ℂ), IsInstrument K ∧
      instrumentInfo (statePow ω n) K =
        coherentInfo (referenceOutput (𝒯.tensorPow n) ψ) / (2 ^ n * s ^ (2 * n)) := by
  set T : ℝ := 2 ^ n * s ^ (2 * n) with hT
  have hTpos : 0 < T := by positivity
  set t : ℝ := (Real.sqrt T)⁻¹ with ht
  have htt : t ^ 2 = T⁻¹ := by rw [ht, inv_pow, Real.sq_sqrt hTpos.le]
  let Q : Fin 2 → Mat (a ^ n) := fun i => inputOp W S n (labelPart ψ i)
  let K : Fin (a ^ n) → Matrix (Fin 2) (Fin (a ^ n)) ℂ := fun β =>
    Matrix.of fun i α => (t : ℂ) * Q i β α
  have hparts : normSq (labelPart ψ 0) + normSq (labelPart ψ 1) = 1 := by
    rw [← hψ]
    unfold normSq
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
    rfl
  have hKK : ∑ β, (K β)ᴴ * K β = ((T⁻¹ : ℝ) : ℂ) • ((Q 0)ᴴ * Q 0 + (Q 1)ᴴ * Q 1) := by
    have httC : (t : ℂ) * t = ((T⁻¹ : ℝ) : ℂ) := by rw [← htt]; push_cast; ring
    ext α α'
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, K, Matrix.of_apply,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum, ← httC]
    congr 1 <;> exact Finset.sum_congr rfl fun β _ => by ring
  have hrest : ((1 : Mat (a ^ n)) - ∑ β, (K β)ᴴ * K β).PosSemidef := by
    have hTinv : (0 : ℂ) ≤ ((T⁻¹ : ℝ) : ℂ) := by exact_mod_cast (inv_pos.mpr hTpos).le
    have h := ((inputOp_bound hW hS hs hbound n (labelPart ψ 0)).add
      (inputOp_bound hW hS hs hbound n (labelPart ψ 1))).smul hTinv
    convert h using 1
    rw [hKK]
    have hone : (1 : Mat (a ^ n)) = ((T⁻¹ : ℝ) : ℂ) • (((T * normSq (labelPart ψ 0) : ℝ) : ℂ) •
        (1 : Mat (a ^ n)) + ((T * normSq (labelPart ψ 1) : ℝ) : ℂ) • (1 : Mat (a ^ n))) := by
      rw [← add_smul, smul_smul, ← Complex.ofReal_add, ← mul_add, hparts, mul_one, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hTpos.ne', Complex.ofReal_one, one_smul]
    conv_lhs => rw [hone]
    rw [← smul_sub]
    congr 1
    abel
  obtain ⟨F, hF⟩ := exists_eq_conjTranspose_mul_self hrest
  let K' : Fin (a ^ n) → Matrix (Fin 2) (Fin (a ^ n)) ℂ := fun j =>
    Matrix.of fun i α => if i = 0 then F j α else 0
  have hK'K' : ∑ j, (K' j)ᴴ * K' j = Fᴴ * F := by
    ext α α'
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, K', Matrix.of_apply]
    simp
  refine ⟨a ^ n + a ^ n, Fin.append K K', ?_, ?_⟩
  · unfold IsInstrument
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hK'K', ← hF]
    abel
  · unfold instrumentInfo
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have hzero : ∀ j, coherentInfo (localFilter (K' j) (statePow ω n)) = 0 := fun j =>
      coherentInfo_localFilter_of_row_zero (K' j) (fun α => by simp [K']) (statePow_isHermitian hω.1.1 n)
    simp only [hzero, Finset.sum_const_zero, add_zero]
    rw [sum_coherentInfo_inputOp hω.1.1 h𝒯 n ψ t, htt, inv_mul_eq_div]

end DepolarizingCriterion
