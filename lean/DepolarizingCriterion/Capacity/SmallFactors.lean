-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Paper.Definitions
public import DepolarizingCriterion.Foundations.ProductBase
public import DepolarizingCriterion.Capacity.Reassociate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Prod

/-!
# A shortest depolarizing violation has no small separate factor (Section 6.3)

The sites of `n` qubits are the elements of `Fin n`, and a basis word is a function `Fin n → Fin 2`.
Mathlib's `finFunctionFinEquiv` turns a word into an index of `Fin (2 ^ n)`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

private theorem smallFactors_wordIndex_succ (n : ℕ) (x : Fin (n + 1) → Fin 2) :
    finFunctionFinEquiv x =
      finProdFinEquiv (finFunctionFinEquiv (fun i : Fin n => x i.succ), x 0) := by
  apply Fin.ext
  change (finFunctionFinEquiv x).val =
    (x 0).val + 2 * (finFunctionFinEquiv (fun i : Fin n => x i.succ)).val
  rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The entries of a tensor power are products over the sites. -/
theorem unitEntry_tensorPow (𝒯 : QuantumChannel 2 2) (n : ℕ) (x y p q : Fin n → Fin 2) :
    unitEntry (𝒯.tensorPow n) (finFunctionFinEquiv x) (finFunctionFinEquiv y) (finFunctionFinEquiv p)
      (finFunctionFinEquiv q) = ∏ i, unitEntry 𝒯 (x i) (y i) (p i) (q i) := by
  induction n with
  | zero =>
      simpa only [QuantumChannel.tensorPow, Fin.prod_univ_zero] using
        (unitEntry_id_one (finFunctionFinEquiv x) (finFunctionFinEquiv y)
          (finFunctionFinEquiv p) (finFunctionFinEquiv q))
  | succ n ih =>
      change unitEntry ((𝒯.tensorPow n).tensor 𝒯)
        (finFunctionFinEquiv x) (finFunctionFinEquiv y)
        (finFunctionFinEquiv p) (finFunctionFinEquiv q) = _
      rw [smallFactors_wordIndex_succ n x, smallFactors_wordIndex_succ n y,
        smallFactors_wordIndex_succ n p, smallFactors_wordIndex_succ n q,
        unitEntry_tensor, ih, Fin.prod_univ_succ]
      exact mul_comm _ _

private theorem smallFactors_sum_equiv_two {R : Type*} [AddCommMonoid R]
    {a b : ℕ} (e : Fin a ≃ Fin b) (g : Fin b → Fin b → R) :
    (∑ i : Fin a, ∑ j : Fin a, g (e i) (e j)) =
      ∑ i : Fin b, ∑ j : Fin b, g i j := by
  calc
    _ = ∑ i : Fin a, ∑ j : Fin b, g (e i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (g (e i))
    _ = _ := e.sum_comp (fun i => ∑ j : Fin b, g i j)

private theorem smallFactors_submatrix_mul {a b : ℕ} (e : Fin a ≃ Fin b)
    (A B : Mat b) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.sum_comp (fun k : Fin b => A (e i) k * B k (e j))).symm

private theorem smallFactors_submatrix_conjTranspose {a b : ℕ}
    (e : Fin a ≃ Fin b) (A : Mat b) :
    (A.submatrix e e)ᴴ = (Aᴴ).submatrix e e := by
  rfl

private theorem smallFactors_submatrix_one {a b : ℕ} (e : Fin a ≃ Fin b) :
    (1 : Mat b).submatrix e e = (1 : Mat a) := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]

private theorem smallFactors_submatrix_diagonal {a b : ℕ}
    (e : Fin a ≃ Fin b) (lam : Fin b → ℝ) :
    (Matrix.diagonal (fun i => (lam i : ℂ))).submatrix e e =
      Matrix.diagonal (fun i => (lam (e i) : ℂ)) := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.diagonal_apply, e.injective.eq_iff]

private theorem smallFactors_sldRatioAtBasis_submatrix {a b : ℕ}
    (e : Fin a ≃ Fin b) (U : Mat b) (lam : Fin b → ℝ) (C : Mat b) :
    sldRatioAtBasis (U.submatrix e e) (lam ∘ e) (C.submatrix e e) =
      sldRatioAtBasis U lam C := by
  have hC :
      (U.submatrix e e)ᴴ * C.submatrix e e * U.submatrix e e =
        (Uᴴ * C * U).submatrix e e := by
    rw [smallFactors_submatrix_conjTranspose,
      ← smallFactors_submatrix_mul e (Uᴴ) C,
      ← smallFactors_submatrix_mul e (Uᴴ * C) U]
  simp only [sldRatioAtBasis, hC, Matrix.submatrix_apply, Function.comp_apply]
  exact smallFactors_sum_equiv_two e (fun i j =>
    if 0 < lam i + lam j then
      Complex.normSq ((Uᴴ * C * U) i j) / (lam i + lam j)
    else 0)

private theorem smallFactors_apply_ketBra_of_sameEntries
    {a b a' b' : ℕ} {𝒜 : QuantumChannel a b} {ℬ : QuantumChannel a' b'}
    (e : Fin a ≃ Fin a') (f : Fin b ≃ Fin b')
    (h : ∀ i j p q, unitEntry ℬ (e i) (e j) (f p) (f q) = unitEntry 𝒜 i j p q)
    (u v : Fin a' → ℂ) :
    𝒜.apply (ketBra (v ∘ e) (u ∘ e)) =
      (ℬ.apply (ketBra v u)).submatrix f f := by
  ext p q
  change 𝒜.apply (ketBra (v ∘ e) (u ∘ e)) p q =
    ℬ.apply (ketBra v u) (f p) (f q)
  simp only [apply_eq_sum_unitEntry]
  calc
    _ = ∑ i : Fin a, ∑ j : Fin a,
        (ketBra v u) (e i) (e j) *
          unitEntry ℬ (e i) (e j) (f p) (f q) := by
      simp only [h, ketBra, Matrix.of_apply, Function.comp_apply]
    _ = _ := smallFactors_sum_equiv_two e
      (fun i j => (ketBra v u) i j * unitEntry ℬ i j (f p) (f q))

/-- The ratio (2) does not depend on the names of the basis vectors. -/
theorem sldRatio_eq_of_sameEntries {a b a' b' : ℕ} {𝒜 : QuantumChannel a b} {ℬ : QuantumChannel a' b'}
    (e : Fin a ≃ Fin a') (f : Fin b ≃ Fin b')
    (h : ∀ i j p q, unitEntry ℬ (e i) (e j) (f p) (f q) = unitEntry 𝒜 i j p q) (u v : Fin a' → ℂ) :
    sldRatio 𝒜 (u ∘ e) (v ∘ e) = sldRatio ℬ u v := by
  let hρ := apply_ketBra_self_isHermitian ℬ u
  let U : Mat b' := (hρ.eigenvectorUnitary : Mat b')
  let lam : Fin b' → ℝ := hρ.eigenvalues
  have hU0 : Uᴴ * U = 1 := eigenvectorUnitary_unitary hρ
  have hdiag0 :
      Uᴴ * ℬ.apply (ketBra u u) * U =
        Matrix.diagonal (fun i => (lam i : ℂ)) :=
    eigenvectorUnitary_diag hρ
  have hρeq := smallFactors_apply_ketBra_of_sameEntries e f h u u
  have hCeq := smallFactors_apply_ketBra_of_sameEntries e f h u v
  have hU : (U.submatrix f f)ᴴ * U.submatrix f f = 1 := by
    rw [smallFactors_submatrix_conjTranspose,
      ← smallFactors_submatrix_mul f (Uᴴ) U,
      hU0, smallFactors_submatrix_one]
  have hdiag :
      (U.submatrix f f)ᴴ * 𝒜.apply (ketBra (u ∘ e) (u ∘ e)) *
          U.submatrix f f =
        Matrix.diagonal (fun i => (lam (f i) : ℂ)) := by
    rw [hρeq, smallFactors_submatrix_conjTranspose,
      ← smallFactors_submatrix_mul f (Uᴴ) (ℬ.apply (ketBra u u)),
      ← smallFactors_submatrix_mul f (Uᴴ * ℬ.apply (ketBra u u)) U,
      hdiag0, smallFactors_submatrix_diagonal]
  calc
    sldRatio 𝒜 (u ∘ e) (v ∘ e) =
        sldRatioAtBasis (U.submatrix f f) (lam ∘ f)
          (𝒜.apply (ketBra (v ∘ e) (u ∘ e))) :=
      (sldRatio_basis_indep 𝒜 (u ∘ e) (v ∘ e)
        (U.submatrix f f) (lam ∘ f) hU hdiag).symm
    _ = sldRatioAtBasis U lam (ℬ.apply (ketBra v u)) := by
      rw [hCeq]
      exact smallFactors_sldRatioAtBasis_submatrix f U lam (ℬ.apply (ketBra v u))
    _ = sldRatio ℬ u v :=
      sldRatio_basis_indep ℬ u v U lam hU0 hdiag0

/-! ### Quadratic bounds apply to every unit second vector, without orthogonality. -/

private theorem smallFactors_transition_bound_of_quadBound {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (c : ℝ) (hbound : SatisfiesQuadBound c 𝒯)
    (u v : Fin dIn → ℂ) (hv : IsUnitVec v) (Z : Mat dOut) :
    Complex.normSq ((Z * 𝒯.apply (ketBra v u)).trace) ≤
      c * (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re := by
  have hnorm :
      (ketBra u u * (𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ)).trace =
        (normSq ((𝒯.adjoint Z)ᴴ *ᵥ u) : ℂ) := by
    rw [trace_ketBra_mul]
    calc
      innerC u ((𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ) *ᵥ u) =
          innerC ((𝒯.adjoint Z)ᴴ *ᵥ u) ((𝒯.adjoint Z)ᴴ *ᵥ u) := by
        simpa only [Matrix.mulVec_mulVec] using
          (innerC_mulVec_conjTranspose (𝒯.adjoint Z) u ((𝒯.adjoint Z)ᴴ *ᵥ u))
      _ = _ := innerC_self_eq_normSq _
  have hnorm_le :
      normSq ((𝒯.adjoint Z)ᴴ *ᵥ u) ≤
        c * (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re := by
    have hpos := posSemidef_trace_mul_nonneg (ketBra_posSemidef u) (hbound Z)
    rw [mul_sub, mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul,
      𝒯.trace_adjoint_mul, hnorm] at hpos
    simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hpos
    linarith
  have htrace :
      (Z * 𝒯.apply (ketBra v u)).trace =
        innerC ((𝒯.adjoint Z)ᴴ *ᵥ u) v := by
    rw [𝒯.trace_mul_apply, trace_mul_ketBra, innerC_mulVec_conjTranspose]
  have hcs := innerC_cauchy_schwarz ((𝒯.adjoint Z)ᴴ *ᵥ u) v
  rw [hv, mul_one] at hcs
  rw [htrace]
  exact hcs.trans hnorm_le

private theorem smallFactors_ratio_le_of_quadBound {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (c : ℝ) (hc : 0 ≤ c)
    (hbound : SatisfiesQuadBound c 𝒯)
    (u v : Fin dIn → ℂ) (hv : IsUnitVec v) :
    sldRatio 𝒯 u v ≤ c := by
  let hρ := apply_ketBra_self_isHermitian 𝒯 u
  let U : Mat dOut := (hρ.eigenvectorUnitary : Mat dOut)
  let lam : Fin dOut → ℝ := hρ.eigenvalues
  let C' := Uᴴ * 𝒯.apply (ketBra v u) * U
  let Z' : Mat dOut := Matrix.of fun j i =>
    if 0 < lam i + lam j then
      star (C' i j) / ((lam i + lam j : ℝ) : ℂ)
    else 0
  let Z := U * Z' * Uᴴ
  have hopt :
      (Z * 𝒯.apply (ketBra v u)).trace = (sldRatio 𝒯 u v : ℂ) ∧
      (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re =
        sldRatio 𝒯 u v := by
    exact sylvester_optimizer_at_basis 𝒯 u v U lam
      (eigenvectorUnitary_unitary hρ) (eigenvectorUnitary_diag hρ)
  have htest := smallFactors_transition_bound_of_quadBound 𝒯 c hbound u v hv Z
  rw [hopt.1, Complex.normSq_ofReal, hopt.2] at htest
  have hnonneg := sldRatio_nonneg 𝒯 u v
  nlinarith

private theorem smallFactors_quadBound_one {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) : SatisfiesQuadBound 1 𝒯 := by
  intro Z
  have hleft := kadison_schwarz_left 𝒯 Z
  have hright := 𝒯.adjoint_posSemidef (posSemidef_conjTranspose_mul_self Z)
  simpa only [Complex.ofReal_one, one_smul, QuantumChannel.adjoint_add,
    sub_add_eq_add_sub] using hleft.add hright

private theorem smallFactors_maxRatioAt_bddAbove {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u : Fin dIn → ℂ) :
    BddAbove {r : ℝ | ∃ v : Fin dIn → ℂ, IsUnitVec v ∧ r = sldRatio 𝒯 u v} := by
  refine ⟨1, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  exact smallFactors_ratio_le_of_quadBound 𝒯 1 (by norm_num)
    (smallFactors_quadBound_one 𝒯) u v hv

private theorem smallFactors_ratio_le_maxRatioAt {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ) (hv : IsUnitVec v) :
    sldRatio 𝒯 u v ≤ maxRatioAt 𝒯 u := by
  exact le_csSup (smallFactors_maxRatioAt_bddAbove 𝒯 u) ⟨v, hv, rfl⟩

private theorem smallFactors_maxRatioAt_le_of_quadBound {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (c : ℝ) (hc : 0 ≤ c)
    (hbound : SatisfiesQuadBound c 𝒯)
    (u : Fin dIn → ℂ) (hu : IsUnitVec u) :
    maxRatioAt 𝒯 u ≤ c := by
  unfold maxRatioAt
  refine csSup_le ?_ ?_
  · exact ⟨sldRatio 𝒯 u u, ⟨u, hu, rfl⟩⟩
  · rintro r ⟨v, hv, rfl⟩
    exact smallFactors_ratio_le_of_quadBound 𝒯 c hc hbound u v hv

/-! ### Norms and normalization of a tensor decomposition. -/

private theorem smallFactors_normSq_comp {a b : ℕ}
    (e : Fin a ≃ Fin b) (u : Fin b → ℂ) :
    normSq (u ∘ e) = normSq u := by
  exact e.sum_comp (fun i => Complex.normSq (u i))

private theorem smallFactors_normSq_smul {d : ℕ} (c : ℂ) (u : Fin d → ℂ) :
    normSq (c • u) = Complex.normSq c * normSq u := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

private theorem smallFactors_normSq_kronVec {a b : ℕ}
    (x : Fin a → ℂ) (y : Fin b → ℂ) :
    normSq (kronVec x y) = normSq x * normSq y := by
  unfold normSq
  rw [← finProdFinEquiv.sum_comp (fun i => Complex.normSq (kronVec x y i))]
  simp only [Fintype.sum_prod_type, kronVec, Equiv.symm_apply_apply, Complex.normSq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

private theorem smallFactors_normalize_kronVec {a b : ℕ}
    (x : Fin a → ℂ) (y : Fin b → ℂ) (hxy : IsUnitVec (kronVec x y)) :
    ∃ (x' : Fin a → ℂ) (y' : Fin b → ℂ),
      IsUnitVec x' ∧ IsUnitVec y' ∧ kronVec x' y' = kronVec x y := by
  have hprod : normSq x * normSq y = 1 := by
    simpa only [IsUnitVec, smallFactors_normSq_kronVec] using hxy
  have hxpos : 0 < normSq x := by
    by_contra h
    have hxzero : normSq x = 0 :=
      le_antisymm (le_of_not_gt h) (normSq_nonneg x)
    rw [hxzero, zero_mul] at hprod
    norm_num at hprod
  let α : ℝ := Real.sqrt (normSq x)
  have hαpos : 0 < α := Real.sqrt_pos.mpr hxpos
  have hαne : α ≠ 0 := ne_of_gt hαpos
  have hαsq : α ^ 2 = normSq x := Real.sq_sqrt (normSq_nonneg x)
  refine ⟨((1 / α : ℝ) : ℂ) • x, (α : ℂ) • y, ?_, ?_, ?_⟩
  · change normSq (((1 / α : ℝ) : ℂ) • x) = 1
    rw [smallFactors_normSq_smul, Complex.normSq_ofReal, ← hαsq]
    field_simp [hαne]
  · change normSq ((α : ℂ) • y) = 1
    rw [smallFactors_normSq_smul, Complex.normSq_ofReal, ← pow_two α, hαsq]
    exact hprod
  · have hcancel : ((1 / α : ℝ) : ℂ) * (α : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div_mul_cancel hαne, Complex.ofReal_one]
    ext i
    simp only [kronVec, Pi.smul_apply, smul_eq_mul]
    calc
      _ = (((1 / α : ℝ) : ℂ)) * (α : ℂ) *
          (x (finProdFinEquiv.symm i).1 * y (finProdFinEquiv.symm i).2) := by
        ring
      _ = _ := by rw [hcancel, one_mul]

/-! ### The combinatorial change of indices. -/

/-- A chosen word-level factorization gives a tensor decomposition. The formula for the
remainder is retained so that product structure can subsequently be transported to it. -/
private theorem smallFactors_tensor_split_chosen (𝒯 : QuantumChannel 2 2) {n : ℕ}
    (u : Fin (2 ^ n) → ℂ) (S : Finset (Fin n))
    (a₀ : ({i // i ∈ S} → Fin 2) → ℂ)
    (w₀ : ({i // i ∉ S} → Fin 2) → ℂ)
    (hu : ∀ x : Fin n → Fin 2,
      u (finFunctionFinEquiv x) = a₀ (fun i => x i) * w₀ (fun i => x i)) :
    ∃ (eR : Fin (n - S.card) ≃ {i : Fin n // i ∉ S})
      (E : Fin (2 ^ S.card * 2 ^ (n - S.card)) ≃ Fin (2 ^ n))
      (a : Fin (2 ^ S.card) → ℂ) (w : Fin (2 ^ (n - S.card)) → ℂ),
      (∀ i j p q,
        unitEntry (𝒯.tensorPow n) (E i) (E j) (E p) (E q) =
          unitEntry ((𝒯.tensorPow S.card).tensor (𝒯.tensorPow (n - S.card)))
            i j p q) ∧
      u ∘ E = kronVec a w ∧
      ∀ i, w i = w₀ (fun r => finFunctionFinEquiv.symm i (eR.symm r)) := by
  classical
  let eS : Fin S.card ≃ {i : Fin n // i ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let eR : Fin (n - S.card) ≃ {i : Fin n // i ∉ S} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl]
      simp)).symm
  let W :
      (Fin n → Fin 2) ≃
        (({i : Fin n // i ∈ S} → Fin 2) ×
          ({i : Fin n // i ∉ S} → Fin 2)) :=
    Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => Fin 2)
  let A : Fin (2 ^ S.card) ≃ ({i : Fin n // i ∈ S} → Fin 2) :=
    finFunctionFinEquiv.symm.trans
      (Equiv.arrowCongr eS (Equiv.refl (Fin 2)))
  let B : Fin (2 ^ (n - S.card)) ≃ ({i : Fin n // i ∉ S} → Fin 2) :=
    finFunctionFinEquiv.symm.trans
      (Equiv.arrowCongr eR (Equiv.refl (Fin 2)))
  let E : Fin (2 ^ S.card * 2 ^ (n - S.card)) ≃ Fin (2 ^ n) :=
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr A B).trans (W.symm.trans finFunctionFinEquiv))
  have hE (i : Fin (2 ^ S.card)) (j : Fin (2 ^ (n - S.card))) :
      E (finProdFinEquiv (i, j)) =
        finFunctionFinEquiv (W.symm (A i, B j)) := by
    simp [E]
  have hwordS (i : Fin (2 ^ S.card)) (j : Fin (2 ^ (n - S.card)))
      (r : Fin S.card) :
      W.symm (A i, B j) (eS r) = finFunctionFinEquiv.symm i r := by
    have h :=
      congrFun (congrArg Prod.fst (W.apply_symm_apply (A i, B j))) (eS r)
    change W.symm (A i, B j) (eS r) = A i (eS r) at h
    simpa [A, Equiv.arrowCongr] using h
  have hwordR (i : Fin (2 ^ S.card)) (j : Fin (2 ^ (n - S.card)))
      (r : Fin (n - S.card)) :
      W.symm (A i, B j) (eR r) = finFunctionFinEquiv.symm j r := by
    have h :=
      congrFun (congrArg Prod.snd (W.apply_symm_apply (A i, B j))) (eR r)
    change W.symm (A i, B j) (eR r) = B j (eR r) at h
    simpa [B, Equiv.arrowCongr] using h
  have hprod (g : Fin n → ℂ) :
      (∏ i : Fin n, g i) =
        (∏ i : Fin S.card, g (eS i)) *
          (∏ i : Fin (n - S.card), g (eR i)) := by
    calc
      _ = (∏ i : {i : Fin n // i ∈ S}, g i) *
          (∏ i : {i : Fin n // i ∉ S}, g i) := by
        have huniv :
            @Finset.univ {i : Fin n // i ∈ S}
                (Subtype.fintype (fun i : Fin n => i ∈ S)) =
              @Finset.univ {i : Fin n // i ∈ S}
                (Finset.Subtype.fintype S) := by
          ext i
          simp only [Finset.mem_univ]
        simpa only [huniv] using
          (Fintype.prod_subtype_mul_prod_subtype
            (fun i : Fin n => i ∈ S) g).symm
      _ = _ := by
        rw [eS.prod_comp (fun i => g i), eR.prod_comp (fun i => g i)]
  have hpow (r : ℕ) (i j p q : Fin (2 ^ r)) :
      unitEntry (𝒯.tensorPow r) i j p q =
        ∏ s : Fin r, unitEntry 𝒯
          (finFunctionFinEquiv.symm i s) (finFunctionFinEquiv.symm j s)
          (finFunctionFinEquiv.symm p s) (finFunctionFinEquiv.symm q s) := by
    simpa only [Equiv.apply_symm_apply] using
      (unitEntry_tensorPow 𝒯 r
        (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)
        (finFunctionFinEquiv.symm p) (finFunctionFinEquiv.symm q))
  refine ⟨eR, E, (fun i => a₀ (A i)), (fun i => w₀ (B i)), ?_, ?_, ?_⟩
  · intro i j p q
    obtain ⟨⟨iA, iB⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨jA, jB⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨⟨pA, pB⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨qA, qB⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [hE, hE, hE, hE, unitEntry_tensor, unitEntry_tensorPow,
      hpow S.card iA jA pA qA,
      hpow (n - S.card) iB jB pB qB, hprod]
    simp only [hwordS, hwordR]
  · funext i
    obtain ⟨⟨iA, iB⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [Function.comp_apply, kronVec, Equiv.symm_apply_apply]
    rw [hE, hu]
    change
      a₀ ((W (W.symm (A iA, B iB))).1) *
          w₀ ((W (W.symm (A iA, B iB))).2) =
        a₀ (A iA) * w₀ (B iB)
    rw [W.apply_symm_apply]
  · intro i
    rfl

private theorem smallFactors_tensor_split (𝒯 : QuantumChannel 2 2) {n : ℕ}
    (u : Fin (2 ^ n) → ℂ) (S : Finset (Fin n)) (hfactor : FactorsOver u S) :
    ∃ (E : Fin (2 ^ S.card * 2 ^ (n - S.card)) ≃ Fin (2 ^ n))
      (a : Fin (2 ^ S.card) → ℂ) (w : Fin (2 ^ (n - S.card)) → ℂ),
      (∀ i j p q,
        unitEntry (𝒯.tensorPow n) (E i) (E j) (E p) (E q) =
          unitEntry ((𝒯.tensorPow S.card).tensor (𝒯.tensorPow (n - S.card)))
            i j p q) ∧
      u ∘ E = kronVec a w := by
  obtain ⟨a₀, w₀, hu⟩ := hfactor
  obtain ⟨eR, E, a, w, hentries, hsplit, hw⟩ :=
    smallFactors_tensor_split_chosen 𝒯 u S a₀ w₀ hu
  exact ⟨E, a, w, hentries, hsplit⟩

private theorem smallFactors_maxRatioAt_remove (k : ℕ) (hk : k = 1 ∨ k = 2)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2)
    {dIn dOut : ℕ} (ℬ : QuantumChannel dIn dOut)
    (a : Fin (2 ^ k) → ℂ) (w : Fin dIn → ℂ)
    (ha : IsUnitVec a) (hw : IsUnitVec w) :
    maxRatioAt
      (((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow k).tensor ℬ)
      (kronVec a w) = maxRatioAt ℬ w := by
  rcases hk with rfl | rfl
  · exact (productBase_facts.2 t ht0 ht1 ℬ w hw).1 a ha
  · exact (productBase_facts.2 t ht0 ht1 ℬ w hw).2 a ha

/-- The sharper removal inequality, with the reindexing and tensor decomposition explicit. -/
private theorem smallFactors_ratio_le_tensor_remainder
    {a b c d r s : ℕ}
    (𝒜 : QuantumChannel a b) (ℬ : QuantumChannel c d) (𝒩 : QuantumChannel r s)
    (E : Fin (a * c) ≃ Fin r) (F : Fin (b * d) ≃ Fin s)
    (hentries : ∀ i j p q,
      unitEntry 𝒩 (E i) (E j) (F p) (F q) = unitEntry (𝒜.tensor ℬ) i j p q)
    (u v : Fin r → ℂ) (x : Fin a → ℂ) (w : Fin c → ℂ)
    (hv : IsUnitVec v) (hsplit : u ∘ E = kronVec x w)
    (hremove : maxRatioAt (𝒜.tensor ℬ) (kronVec x w) = maxRatioAt ℬ w) :
    sldRatio 𝒩 u v ≤ maxRatioAt ℬ w := by
  have hvE : IsUnitVec (v ∘ E) := by
    simpa only [IsUnitVec, smallFactors_normSq_comp] using hv
  calc
    sldRatio 𝒩 u v = sldRatio (𝒜.tensor ℬ) (u ∘ E) (v ∘ E) :=
      (sldRatio_eq_of_sameEntries E F hentries u v).symm
    _ = sldRatio (𝒜.tensor ℬ) (kronVec x w) (v ∘ E) := by rw [hsplit]
    _ ≤ maxRatioAt (𝒜.tensor ℬ) (kronVec x w) :=
      smallFactors_ratio_le_maxRatioAt (𝒜.tensor ℬ) (kronVec x w) (v ∘ E) hvE
    _ = maxRatioAt ℬ w := hremove

/-- If the base vector splits off one or two sites, then the ratio on `n` sites is at most the maximal
ratio on the other sites. -/
theorem sldRatio_le_of_factorsOver (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2) {n : ℕ}
    (u v : Fin (2 ^ n) → ℂ) (huv : IsOrthonormalPair u v) (S : Finset (Fin n))
    (hS : S.card = 1 ∨ S.card = 2) (hfactor : FactorsOver u S)
    (hrest : SatisfiesQuadCriterion
      ((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow (n - S.card))) :
    sldRatio ((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow n) u v ≤ 1 / 2 := by
  let 𝒯 := depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)
  obtain ⟨E, a, w, hentries, hsplit⟩ :=
    smallFactors_tensor_split 𝒯 u S hfactor
  have huE : IsUnitVec (u ∘ E) := by
    simpa only [IsUnitVec, smallFactors_normSq_comp] using huv.1
  have haw : IsUnitVec (kronVec a w) := by
    rw [← hsplit]
    exact huE
  obtain ⟨a', w', ha', hw', hnormalized⟩ :=
    smallFactors_normalize_kronVec a w haw
  have hsplit' : u ∘ E = kronVec a' w' :=
    hsplit.trans hnormalized.symm
  have hremove :
      maxRatioAt
        ((𝒯.tensorPow S.card).tensor (𝒯.tensorPow (n - S.card)))
        (kronVec a' w') =
      maxRatioAt (𝒯.tensorPow (n - S.card)) w' :=
    smallFactors_maxRatioAt_remove S.card hS t ht0 ht1
      (𝒯.tensorPow (n - S.card)) a' w' ha' hw'
  have hle :
      sldRatio (𝒯.tensorPow n) u v ≤
        maxRatioAt (𝒯.tensorPow (n - S.card)) w' :=
    smallFactors_ratio_le_tensor_remainder
      (𝒯.tensorPow S.card) (𝒯.tensorPow (n - S.card)) (𝒯.tensorPow n)
      E E hentries u v a' w' huv.2.1 hsplit' hremove
  exact hle.trans
    (smallFactors_maxRatioAt_le_of_quadBound
      (𝒯.tensorPow (n - S.card)) (1 / 2) (by norm_num) hrest w' hw')

/-- **Section 6.3.** For `0 ≤ t ≤ 1/√2`: if `n` uses of the depolarizing channel have an orthonormal pair
with ratio above `1/2` and no smaller number of uses has one, then the base vector of the pair has no
separate factor on one site and none on two sites. -/
theorem shortest_violation_no_small_factor (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2) {n : ℕ}
    (u v : Fin (2 ^ n) → ℂ) (huv : IsOrthonormalPair u v)
    (hviolation : 1 / 2 < sldRatio ((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow n) u v)
    (hshortest : ∀ m < n, ∀ u' v' : Fin (2 ^ m) → ℂ, IsOrthonormalPair u' v' →
      sldRatio ((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow m) u' v' ≤ 1 / 2) :
    ∀ S : Finset (Fin n), S.card = 1 ∨ S.card = 2 → ¬ FactorsOver u S := by
  intro S hS hfactor
  have hcard : S.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have hpos : 0 < S.card := by
    rcases hS with hS | hS <;> omega
  have hn : 0 < n := lt_of_lt_of_le hpos hcard
  have hlt : n - S.card < n := Nat.sub_lt hn hpos
  have hrest : SatisfiesQuadCriterion
      ((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow (n - S.card)) := by
    exact (fixed_block_equivalence
      ((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow (n - S.card))
      (1 / 2) le_rfl).mpr (hshortest (n - S.card) hlt)
  exact (not_le_of_gt hviolation)
    (sldRatio_le_of_factorsOver t ht0 ht1 u v huv S hS hfactor hrest)

/-! ### Products of small factors, including their normalized remainders. -/

private theorem smallFactors_normalize_kronVec_scaled {a b : ℕ}
    (x : Fin a → ℂ) (y : Fin b → ℂ) (hxy : IsUnitVec (kronVec x y)) :
    ∃ (δ : ℂ) (x' : Fin a → ℂ),
      IsUnitVec x' ∧ IsUnitVec (δ • y) ∧
        kronVec x' (δ • y) = kronVec x y := by
  have hprod : normSq x * normSq y = 1 := by
    simpa only [IsUnitVec, smallFactors_normSq_kronVec] using hxy
  have hxpos : 0 < normSq x := by
    by_contra h
    have hxzero : normSq x = 0 :=
      le_antisymm (le_of_not_gt h) (normSq_nonneg x)
    rw [hxzero, zero_mul] at hprod
    norm_num at hprod
  let α : ℝ := Real.sqrt (normSq x)
  have hαpos : 0 < α := Real.sqrt_pos.mpr hxpos
  have hαne : α ≠ 0 := ne_of_gt hαpos
  have hαsq : α ^ 2 = normSq x := Real.sq_sqrt (normSq_nonneg x)
  refine ⟨(α : ℂ), ((1 / α : ℝ) : ℂ) • x, ?_, ?_, ?_⟩
  · change normSq (((1 / α : ℝ) : ℂ) • x) = 1
    rw [smallFactors_normSq_smul, Complex.normSq_ofReal, ← hαsq]
    field_simp [hαne]
  · change normSq ((α : ℂ) • y) = 1
    rw [smallFactors_normSq_smul, Complex.normSq_ofReal, ← pow_two α, hαsq]
    exact hprod
  · have hcancel : ((1 / α : ℝ) : ℂ) * (α : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div_mul_cancel hαne, Complex.ofReal_one]
    ext i
    simp only [kronVec, Pi.smul_apply, smul_eq_mul]
    calc
      _ = (((1 / α : ℝ) : ℂ) * (α : ℂ)) *
          (x (finProdFinEquiv.symm i).1 * y (finProdFinEquiv.symm i).2) := by
        ring
      _ = _ := by rw [hcancel, one_mul]

private theorem smallFactors_prod_remove {J : Type} [Fintype J] [DecidableEq J]
    (j₀ : J) (g : J → ℂ) :
    (∏ j : J, g j) = g j₀ * ∏ j : {j : J // j ≠ j₀}, g j := by
  classical
  letI : Unique {j : J // j = j₀} :=
    { default := ⟨j₀, rfl⟩
      uniq := by
        intro j
        exact Subtype.ext j.property }
  have hsingle : (∏ j : {j : J // j = j₀}, g j) = g j₀ := by
    rw [Fintype.prod_unique]
    exact congrArg g (default : {j : J // j = j₀}).property
  have huniv :
      @Finset.univ {j : J // j = j₀}
          (Subtype.fintype (fun j : J => j = j₀)) =
        (Finset.univ : Finset {j : J // j = j₀}) := by
    ext j
    simp only [Finset.mem_univ]
  calc
    _ = (∏ j : {j : J // j = j₀}, g j) *
        ∏ j : {j : J // j ≠ j₀}, g j := by
      simpa only [huniv] using
        (Fintype.prod_subtype_mul_prod_subtype (fun j : J => j = j₀) g).symm
    _ = _ := by rw [hsingle]

private theorem smallFactors_sldRatio_id_one
    (u v : Fin 1 → ℂ) (hu : IsUnitVec u) (hv : IsUnitVec v) :
    sldRatio (QuantumChannel.id 1) u v = 1 / 2 := by
  have hu₀ : Complex.normSq (u 0) = 1 := by
    simpa only [IsUnitVec, normSq, Fin.sum_univ_one] using hu
  have hv₀ : Complex.normSq (v 0) = 1 := by
    simpa only [IsUnitVec, normSq, Fin.sum_univ_one] using hv
  have hdiag :
      (1 : Mat 1)ᴴ * (QuantumChannel.id 1).apply (ketBra u u) * 1 =
        Matrix.diagonal (fun _ : Fin 1 => (1 : ℂ)) := by
    rw [QuantumChannel.apply_id]
    simp only [Matrix.conjTranspose_one, one_mul, mul_one]
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    change u 0 * star (u 0) = 1
    rw [mul_star_self_eq_normSq, hu₀, Complex.ofReal_one]
  calc
    sldRatio (QuantumChannel.id 1) u v =
        sldRatioAtBasis (1 : Mat 1) (fun _ => 1)
          ((QuantumChannel.id 1).apply (ketBra v u)) :=
      (sldRatio_basis_indep (QuantumChannel.id 1) u v
        (1 : Mat 1) (fun _ => 1) (by simp) hdiag).symm
    _ = 1 / 2 := by
      simp [sldRatioAtBasis, QuantumChannel.apply_id, ketBra,
        Fin.sum_univ_one, Complex.normSq_mul, normSq_star, hu₀, hv₀] <;> norm_num

/-- Stronger induction statement: arbitrary finite block labels, an explicit scalar
prefactor, and every unit second vector. -/
private theorem smallFactors_product_unit_bound
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2) (n : ℕ) :
    ∀ (J : Type) [Fintype J] [DecidableEq J]
      (u v : Fin (2 ^ n) → ℂ), IsUnitVec u → IsUnitVec v →
      ∀ (block : Fin n → J),
        (∀ j, (Finset.univ.filter fun i => block i = j).card ≤ 2) →
      ∀ (factor : (j : J) → ({i // block i = j} → Fin 2) → ℂ)
        (c : ℂ),
        (∀ x : Fin n → Fin 2,
          u (finFunctionFinEquiv x) = c * ∏ j, factor j (fun i => x i)) →
        sldRatio
          ((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow n)
          u v ≤ 1 / 2 := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro J _ _ u v hu hv block hblock factor c hprod
      by_cases hn : n = 0
      · subst n
        exact le_of_eq (smallFactors_sldRatio_id_one u v hu hv)
      · let 𝒯 := depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)
        let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        let j₀ : J := block i₀
        let S : Finset (Fin n) := Finset.univ.filter fun i => block i = j₀
        let J' : Type := {j : J // j ≠ j₀}
        have hSnonempty : S.Nonempty := by
          refine ⟨i₀, ?_⟩
          simp [S, j₀]
        have hpos : 0 < S.card := Finset.card_pos.mpr hSnonempty
        have hcard : S.card ≤ 2 := hblock j₀
        have hS : S.card = 1 ∨ S.card = 2 := by omega
        let m : ℕ := n - S.card
        have hlt : m < n := Nat.sub_lt (Nat.pos_of_ne_zero hn) hpos
        let toS (i : {i : Fin n // block i = j₀}) : {i : Fin n // i ∈ S} :=
          ⟨i.val, by
            simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using
              i.property⟩
        let liftR (j : J') (i : {i : Fin n // block i = j.val}) :
            {i : Fin n // i ∉ S} :=
          ⟨i.val, by
            simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and,
              i.property] using j.property⟩
        let a₀ : ({i : Fin n // i ∈ S} → Fin 2) → ℂ :=
          fun y => factor j₀ (fun i => y (toS i))
        let w₀ : ({i : Fin n // i ∉ S} → Fin 2) → ℂ :=
          fun y => c * ∏ j : J', factor j.val (fun i => y (liftR j i))
        have hfactor₀ : ∀ x : Fin n → Fin 2,
            u (finFunctionFinEquiv x) = a₀ (fun i => x i) * w₀ (fun i => x i) := by
          intro x
          rw [hprod x]
          change c * (∏ j : J, factor j (fun i => x i)) =
            factor j₀ (fun i => x i) *
              (c * ∏ j : J', factor j.val (fun i => x i))
          rw [smallFactors_prod_remove j₀ (fun j => factor j (fun i => x i))]
          ring
        obtain ⟨eR, E, a, w, hentries, hsplit, hwformula⟩ :=
          smallFactors_tensor_split_chosen 𝒯 u S a₀ w₀ hfactor₀
        have huE : IsUnitVec (u ∘ E) := by
          simpa only [IsUnitVec, smallFactors_normSq_comp] using hu
        have haw : IsUnitVec (kronVec a w) := by
          rw [← hsplit]
          exact huE
        obtain ⟨δ, a', ha', hw', hnormalized⟩ :=
          smallFactors_normalize_kronVec_scaled a w haw
        have hsplit' : u ∘ E = kronVec a' (δ • w) :=
          hsplit.trans hnormalized.symm
        let blockR : Fin m → J' := fun i =>
          ⟨block (eR i).val, by
            simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using
              (eR i).property⟩
        let idxR (j : J') (i : {i : Fin n // block i = j.val}) :
            {r : Fin m // blockR r = j} :=
          ⟨eR.symm (liftR j i), by
            apply Subtype.ext
            change block ((eR (eR.symm (liftR j i))).val) = j.val
            rw [eR.apply_symm_apply]
            exact i.property⟩
        let factorR : (j : J') → ({i : Fin m // blockR i = j} → Fin 2) → ℂ :=
          fun j y => factor j.val (fun i => y (idxR j i))
        have hblockR : ∀ j : J',
            (Finset.univ.filter fun i : Fin m => blockR i = j).card ≤ 2 := by
          intro j
          let emb : Fin m ↪ Fin n :=
            ⟨fun i => (eR i).val, by
              intro i k hik
              apply eR.injective
              exact Subtype.ext hik⟩
          have hsub :
              (Finset.univ.filter (fun i : Fin m => blockR i = j)).map emb ⊆
                Finset.univ.filter (fun i : Fin n => block i = j.val) := by
            intro r hr
            obtain ⟨i, hi, hir⟩ := Finset.mem_map.mp hr
            subst r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact congrArg Subtype.val hi
          have hc := Finset.card_le_card hsub
          simp only [Finset.card_map] at hc
          exact hc.trans (hblock j.val)
        have hprodR : ∀ y : Fin m → Fin 2,
            (δ • w) (finFunctionFinEquiv y) =
              (δ * c) * ∏ j : J', factorR j (fun i => y i) := by
          intro y
          change δ * w (finFunctionFinEquiv y) = _
          rw [hwformula]
          simp only [Equiv.symm_apply_apply]
          change δ * (c * ∏ j : J',
              factor j.val (fun i => y (eR.symm (liftR j i)))) =
            (δ * c) * ∏ j : J',
              factor j.val (fun i => y (eR.symm (liftR j i)))
          exact (mul_assoc _ _ _).symm
        have hremove :
            maxRatioAt ((𝒯.tensorPow S.card).tensor (𝒯.tensorPow m))
              (kronVec a' (δ • w)) =
                maxRatioAt (𝒯.tensorPow m) (δ • w) :=
          smallFactors_maxRatioAt_remove S.card hS t ht0 ht1
            (𝒯.tensorPow m) a' (δ • w) ha' hw'
        have hle :
            sldRatio (𝒯.tensorPow n) u v ≤
              maxRatioAt (𝒯.tensorPow m) (δ • w) :=
          smallFactors_ratio_le_tensor_remainder
            (𝒯.tensorPow S.card) (𝒯.tensorPow m) (𝒯.tensorPow n)
            E E hentries u v a' (δ • w) hv hsplit' hremove
        have hrest : maxRatioAt (𝒯.tensorPow m) (δ • w) ≤ (1 / 2 : ℝ) := by
          unfold maxRatioAt
          refine csSup_le ?_ ?_
          · exact ⟨sldRatio (𝒯.tensorPow m) (δ • w) (δ • w),
              ⟨δ • w, hw', rfl⟩⟩
          · rintro r ⟨z, hz, rfl⟩
            exact ih m hlt J' (δ • w) z hw' hz
              blockR hblockR factorR (δ * c) hprodR
        exact hle.trans hrest

/-- **Section 6.3.** For `0 ≤ t ≤ 1/√2`: a base vector that is a product of factors on one or two sites
each (the site `i` belongs to the factor `block i`) has no violation, for every second
vector orthogonal to it. -/
theorem sldRatio_le_half_of_product_of_small_factors (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2)
    {n : ℕ} (u v : Fin (2 ^ n) → ℂ) (huv : IsOrthonormalPair u v) (block : Fin n → Fin n)
    (hblock : ∀ j, (Finset.univ.filter fun i => block i = j).card ≤ 2)
    (factor : (j : Fin n) → ({i // block i = j} → Fin 2) → ℂ)
    (hu : ∀ x : Fin n → Fin 2, u (finFunctionFinEquiv x) = ∏ j, factor j (fun i => x i)) :
    sldRatio ((depolChannel t ht0 (le_one_of_le_inv_sqrt_two ht1)).tensorPow n) u v ≤ 1 / 2 := by
  classical
  exact smallFactors_product_unit_bound t ht0 ht1 n (Fin n) u v
    huv.1 huv.2.1 block hblock factor 1 (by
      intro x
      simpa only [one_mul] using hu x)

end DepolarizingCriterion
