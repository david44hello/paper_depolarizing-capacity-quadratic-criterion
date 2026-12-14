-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.Superactivation
public import DepolarizingCriterion.LaneA.Sec2Criterion
public import DepolarizingCriterion.LaneA.Sec2Trichotomy

/-!
# Section 5: Antidegradable & PPT Classes + Explicit Single-Pair Superactivation (`C06`)

Proves `c06_zero_capacity_classes_and_superactivation`:
1. Tensor stability and quadratic criterion `(1)` for all antidegradable channels.
2. Tensor stability and quadratic criterion `(1)` for all PPT channels.
3. Explicit `d = 64` Walsh signed-swap PPT channel `walshP`, its partial-transpose channel
   `walshP_pt`, antidegradability of `erasure50Channel 64`, and the single-use coded channel
   `walshDec ∘ (walshP ⊗ erasure50Channel 64) ∘ walshEnc` attaining `sldRatio = 763 / 1296 > 1 / 2`
   on `(|+⟩, |-⟩)`, proving `¬ SatisfiesQuadCriterion (walshP.tensor (erasure50Channel 64))`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-! ### Part 1: Matrix Helpers, Antidegradable & PPT Tensor Stability + Quadratic Criterion -/

theorem posSemidef_finset_sum {d : ℕ} {ι : Type} (s : Finset ι) (f : ι → Mat d)
    (hf : ∀ x ∈ s, (f x).PosSemidef) : (∑ x ∈ s, f x).PosSemidef := by
  induction s using Finset.cons_induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun x hx => hf x (Finset.mem_cons_of_mem hx))

theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

theorem fin6_eq (x : Fin 6) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  fin_cases x <;> simp

theorem star_ite_zero {P : Prop} [Decidable P] (a : ℂ) :
    star (if P then a else 0) = if P then star a else 0 := by
  by_cases hP : P <;> simp [hP]

theorem ite_mul_ite_zero {P Q : Prop} [Decidable P] [Decidable Q] (a b : ℂ) :
    (if P then a else 0) * (if Q then b else 0) = if P ∧ Q then a * b else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem posSemidef_smul_ofReal_nonneg {d : ℕ} {M : Mat d} {r : ℝ}
    (hr : 0 ≤ r) (hM : M.PosSemidef) : ((r : ℂ) • M).PosSemidef := by
  rw [posSemidef_iff_innerC] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hM.1.eq]
  · rw [Matrix.smul_mulVec, innerC_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hr (hM.2 x)

theorem QuantumChannel.adjoint_sum {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    {ι : Type} (s : Finset ι) (f : ι → Mat dOut) :
    𝒯.adjoint (∑ x ∈ s, f x) = ∑ x ∈ s, 𝒯.adjoint (f x) := by
  induction s using Finset.cons_induction with
  | empty => simp [QuantumChannel.adjoint]
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, 𝒯.adjoint_add, ih]

theorem QuantumChannel.adjoint_tensor_kron {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ}
    (𝒯₁ : QuantumChannel dIn₁ dOut₁) (𝒯₂ : QuantumChannel dIn₂ dOut₂)
    (A : Mat dOut₁) (B : Mat dOut₂) :
    (𝒯₁.tensor 𝒯₂).adjoint (kronMat A B) = kronMat (𝒯₁.adjoint A) (𝒯₂.adjoint B) := by
  unfold QuantumChannel.tensor QuantumChannel.adjoint
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, QuantumChannel.kronRect_conjTranspose]
  have hterm : ∀ i j,
      kronRect (𝒯₁.kraus i)ᴴ (𝒯₂.kraus j)ᴴ * kronMat A B *
        kronRect (𝒯₁.kraus i) (𝒯₂.kraus j) =
      kronMat ((𝒯₁.kraus i)ᴴ * A * 𝒯₁.kraus i) ((𝒯₂.kraus j)ᴴ * B * 𝒯₂.kraus j) := fun i j => by
    unfold kronMat
    rw [QuantumChannel.kronRect_mul, QuantumChannel.kronRect_mul]
  simp_rw [hterm]
  ext r c
  simp only [Matrix.sum_apply, kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

theorem mat_decomp_kron {d₁ d₂ : ℕ} (M : Mat (d₁ * d₂)) :
    M = ∑ a : Fin d₁, ∑ b : Fin d₁, ∑ c : Fin d₂, ∑ d : Fin d₂,
      M (finProdFinEquiv (a, c)) (finProdFinEquiv (b, d)) •
        kronMat (Matrix.single a b (1 : ℂ)) (Matrix.single c d (1 : ℂ)) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronMat, kronRect,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  set pr := finProdFinEquiv.symm r
  set ps := finProdFinEquiv.symm s
  rw [Finset.sum_eq_single pr.1]
  · rw [Finset.sum_eq_single ps.1]
    · rw [Finset.sum_eq_single pr.2]
      · rw [Finset.sum_eq_single ps.2]
        · simp only [Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, mul_one]
          exact congrArg₂ M (finProdFinEquiv.apply_symm_apply r).symm
            (finProdFinEquiv.apply_symm_apply s).symm
        · intro d _ hd; simp [Matrix.single, hd]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c _ hc; apply Finset.sum_eq_zero; intro d _; simp [Matrix.single, hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb; apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro d _
      simp [Matrix.single, hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro c _
    apply Finset.sum_eq_zero; intro d _; simp [Matrix.single, ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem antidegradable_satisfiesQuadCriterion {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (hanti : 𝒯.IsAntidegradable) : SatisfiesQuadCriterion 𝒯 := by
  obtain ⟨ℰ, hL, hR⟩ := hanti
  intro Z
  let X : Mat dOut := ((1 / 2 : ℝ) : ℂ) • (Z + Zᴴ)
  let Y : Mat dOut := ((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (Z - Zᴴ))
  have hXH : Xᴴ = X := by
    dsimp only [X]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, add_comm]
  have hYH : Yᴴ = Y := by
    dsimp only [Y]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg]
    ext i j; simp; ring
  have hZ : Z = X + Complex.I • Y := by
    ext i j; simp only [X, Y, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.conjTranspose_apply]
    have hI2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    push_cast; linear_combination ((1 / 2 : ℂ) * (Z i j - star (Z j i))) * hI2.symm
  have hZH : Zᴴ = X - Complex.I • Y := by
    rw [hZ, Matrix.conjTranspose_add, hXH, Matrix.conjTranspose_smul, hYH,
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hsum_sq : ((1 / 2 : ℝ) : ℂ) • (Z * Zᴴ + Zᴴ * Z) = X * X + Y * Y := by
    conv_lhs => rw [hZH, hZ]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; ring_nf; rw [hI2]; ring
  let W : Mat (dOut * dOut) := kronMat X 1 + Complex.I • kronMat 1 Y
  have hWH : Wᴴ = kronMat X 1 - Complex.I • kronMat 1 Y := by
    dsimp only [W]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, kronMat_conjTranspose,
      kronMat_conjTranspose, hXH, hYH, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hWWH : W * Wᴴ = kronMat (X * X) 1 + kronMat 1 (Y * Y) := by
    rw [hWH]; dsimp only [W]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      kronMat_mul, Matrix.mul_one, Matrix.one_mul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf; rw [hI2]; ring
  have hℰW : ℰ.adjoint W = 𝒯.adjoint Z := by
    dsimp only [W]
    rw [ℰ.adjoint_add, ℰ.adjoint_smul, hL, hR]
    rw [hZ, 𝒯.adjoint_add]
    congr 1
    exact (𝒯.adjoint_smul Complex.I Y).symm
  have hℰWWH : ℰ.adjoint (W * Wᴴ) = ((1 / 2 : ℝ) : ℂ) • 𝒯.adjoint (Z * Zᴴ + Zᴴ * Z) := by
    rw [hWWH, ℰ.adjoint_add, hL, hR, ← 𝒯.adjoint_add, ← hsum_sq, 𝒯.adjoint_smul]
  have hks := kadison_schwarz_left ℰ W
  rwa [hℰW, hℰWWH] at hks

/-- Permutation matrix swapping the middle two factors:
`((a₁, b₁), (a₂, b₂)) ↦ ((a₁, a₂), (b₁, b₂))`. -/
def swapMidPerm (d₁ d₂ : ℕ) :
    Fin ((d₁ * d₁) * (d₂ * d₂)) ≃ Fin ((d₁ * d₂) * (d₁ * d₂)) :=
  { toFun := fun idx =>
      let p := finProdFinEquiv.symm idx
      let p1 := finProdFinEquiv.symm p.1
      let p2 := finProdFinEquiv.symm p.2
      finProdFinEquiv (finProdFinEquiv (p1.1, p2.1), finProdFinEquiv (p1.2, p2.2))
    invFun := fun idx =>
      let q := finProdFinEquiv.symm idx
      let q1 := finProdFinEquiv.symm q.1
      let q2 := finProdFinEquiv.symm q.2
      finProdFinEquiv (finProdFinEquiv (q1.1, q2.1), finProdFinEquiv (q1.2, q2.2))
    left_inv := fun idx => by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
    right_inv := fun idx => by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply] }

def swapMidChannel (d₁ d₂ : ℕ) :
    QuantumChannel ((d₁ * d₁) * (d₂ * d₂)) ((d₁ * d₂) * (d₁ * d₂)) where
  numKraus := 1
  kraus := fun _ => Matrix.of fun r c => if swapMidPerm d₁ d₂ c = r then 1 else 0
  trace_preserving := by
    simp only [Fin.sum_univ_one]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (swapMidPerm d₁ d₂ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : swapMidPerm d₁ d₂ j ≠ swapMidPerm d₁ d₂ i :=
          fun h => hij ((swapMidPerm d₁ d₂).injective h).symm
        simp [hij, hne]
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem antidegradable_tensor {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ}
    {𝒯₁ : QuantumChannel dIn₁ dOut₁} {𝒯₂ : QuantumChannel dIn₂ dOut₂}
    (h₁ : 𝒯₁.IsAntidegradable) (h₂ : 𝒯₂.IsAntidegradable) :
    (𝒯₁.tensor 𝒯₂).IsAntidegradable := by
  obtain ⟨ℰ₁, hL₁, hR₁⟩ := h₁
  obtain ⟨ℰ₂, hL₂, hR₂⟩ := h₂
  let S := swapMidChannel dOut₁ dOut₂
  let ℰ := S.comp (ℰ₁.tensor ℰ₂)
  have hS_adj : ∀ M : Mat ((dOut₁ * dOut₂) * (dOut₁ * dOut₂)),
      S.adjoint M = Matrix.of fun r c => M (swapMidPerm dOut₁ dOut₂ r) (swapMidPerm dOut₁ dOut₂ c) := by
    intro M
    have h1 : S.adjoint M =
        (Matrix.of fun r c => if swapMidPerm dOut₁ dOut₂ c = r then (1 : ℂ) else 0)ᴴ * M *
          Matrix.of fun r c => if swapMidPerm dOut₁ dOut₂ c = r then (1 : ℂ) else 0 := by
      unfold QuantumChannel.adjoint S swapMidChannel; simp
    rw [h1]; ext r c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (swapMidPerm dOut₁ dOut₂ c)]
    · rw [Finset.sum_eq_single (swapMidPerm dOut₁ dOut₂ r)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hS_L : ∀ (A : Mat dOut₁) (B : Mat dOut₂),
      S.adjoint (kronMat (kronMat A B) 1) = kronMat (kronMat A 1) (kronMat B 1) := by
    intro A B; rw [hS_adj]; ext r c
    set pr := finProdFinEquiv.symm r
    set pc := finProdFinEquiv.symm c
    set pr1 := finProdFinEquiv.symm pr.1
    set pr2 := finProdFinEquiv.symm pr.2
    set pc1 := finProdFinEquiv.symm pc.1
    set pc2 := finProdFinEquiv.symm pc.2
    simp only [Matrix.of_apply, kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      swapMidPerm, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Matrix.one_apply]
    change (A pr1.1 pc1.1 * B pr2.1 pc2.1) *
        (if finProdFinEquiv (pr1.2, pr2.2) = finProdFinEquiv (pc1.2, pc2.2) then 1 else 0) =
      (A pr1.1 pc1.1 * if pr1.2 = pc1.2 then 1 else 0) * (B pr2.1 pc2.1 * if pr2.2 = pc2.2 then 1 else 0)
    have hiff : finProdFinEquiv (pr1.2, pr2.2) = finProdFinEquiv (pc1.2, pc2.2) ↔
        pr1.2 = pc1.2 ∧ pr2.2 = pc2.2 :=
      ⟨fun h => Prod.ext_iff.mp (finProdFinEquiv.injective h),
       fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    by_cases h1 : pr1.2 = pc1.2
    · by_cases h2 : pr2.2 = pc2.2
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1, mt hiff.mp (fun h => h1 h.1)]
  have hS_R : ∀ (A : Mat dOut₁) (B : Mat dOut₂),
      S.adjoint (kronMat 1 (kronMat A B)) = kronMat (kronMat 1 A) (kronMat 1 B) := by
    intro A B; rw [hS_adj]; ext r c
    set pr := finProdFinEquiv.symm r
    set pc := finProdFinEquiv.symm c
    set pr1 := finProdFinEquiv.symm pr.1
    set pr2 := finProdFinEquiv.symm pr.2
    set pc1 := finProdFinEquiv.symm pc.1
    set pc2 := finProdFinEquiv.symm pc.2
    simp only [Matrix.of_apply, kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      swapMidPerm, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Matrix.one_apply]
    change (if finProdFinEquiv (pr1.1, pr2.1) = finProdFinEquiv (pc1.1, pc2.1) then 1 else 0) *
        (A pr1.2 pc1.2 * B pr2.2 pc2.2) =
      ((if pr1.1 = pc1.1 then 1 else 0) * A pr1.2 pc1.2) * ((if pr2.1 = pc2.1 then 1 else 0) * B pr2.2 pc2.2)
    have hiff : finProdFinEquiv (pr1.1, pr2.1) = finProdFinEquiv (pc1.1, pc2.1) ↔
        pr1.1 = pc1.1 ∧ pr2.1 = pc2.1 :=
      ⟨fun h => Prod.ext_iff.mp (finProdFinEquiv.injective h),
       fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    by_cases h1 : pr1.1 = pc1.1
    · by_cases h2 : pr2.1 = pc2.1
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1, mt hiff.mp (fun h => h1 h.1)]
  have hkron_sum_L : ∀ {ι : Type} (s : Finset ι) (f : ι → Mat (dOut₁ * dOut₂)),
      kronMat (∑ x ∈ s, f x) (1 : Mat (dOut₁ * dOut₂)) = ∑ x ∈ s, kronMat (f x) 1 := by
    intro ι s f; ext r c
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.sum_apply, Finset.sum_mul]
  have hkron_sum_R : ∀ {ι : Type} (s : Finset ι) (f : ι → Mat (dOut₁ * dOut₂)),
      kronMat (1 : Mat (dOut₁ * dOut₂)) (∑ x ∈ s, f x) = ∑ x ∈ s, kronMat 1 (f x) := by
    intro ι s f; ext r c
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.sum_apply, Finset.mul_sum]
  refine ⟨ℰ, fun X => ?_, fun Y => ?_⟩
  · conv_lhs => rw [mat_decomp_kron X]
    conv_rhs => rw [mat_decomp_kron X]
    rw [hkron_sum_L, ℰ.adjoint_sum, (𝒯₁.tensor 𝒯₂).adjoint_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hkron_sum_L, ℰ.adjoint_sum, (𝒯₁.tensor 𝒯₂).adjoint_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hkron_sum_L, ℰ.adjoint_sum, (𝒯₁.tensor 𝒯₂).adjoint_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hkron_sum_L, ℰ.adjoint_sum, (𝒯₁.tensor 𝒯₂).adjoint_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [kronMat_smul_left, ℰ.adjoint_smul, (𝒯₁.tensor 𝒯₂).adjoint_smul]
    congr 1
    dsimp only [ℰ]
    rw [QuantumChannel.adjoint_comp, hS_L, QuantumChannel.adjoint_tensor_kron, hL₁, hL₂,
      ← QuantumChannel.adjoint_tensor_kron]
  · conv_lhs => rw [mat_decomp_kron Y]
    conv_rhs => rw [mat_decomp_kron Y]
    rw [hkron_sum_R, ℰ.adjoint_sum, (𝒯₁.tensor 𝒯₂).adjoint_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hkron_sum_R, ℰ.adjoint_sum, (𝒯₁.tensor 𝒯₂).adjoint_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hkron_sum_R, ℰ.adjoint_sum, (𝒯₁.tensor 𝒯₂).adjoint_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hkron_sum_R, ℰ.adjoint_sum, (𝒯₁.tensor 𝒯₂).adjoint_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [kronMat_smul_right, ℰ.adjoint_smul, (𝒯₁.tensor 𝒯₂).adjoint_smul]
    congr 1
    dsimp only [ℰ]
    rw [QuantumChannel.adjoint_comp, hS_R, QuantumChannel.adjoint_tensor_kron, hR₁, hR₂,
      ← QuantumChannel.adjoint_tensor_kron]

theorem antidegradable_tensorPow {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (hanti : 𝒯.IsAntidegradable) (n : ℕ) : (𝒯.tensorPow n).IsAntidegradable := by
  induction n with
  | zero =>
    change (QuantumChannel.id 1).IsAntidegradable
    refine ⟨QuantumChannel.id 1, fun X => ?_, fun Y => ?_⟩
    · have hid : ∀ M : Mat 1, (QuantumChannel.id 1).adjoint M = M := fun M => by
        unfold QuantumChannel.adjoint QuantumChannel.id; simp
      rw [hid, hid]; ext i j
      simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Subsingleton.elim (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2,
        ↓reduceIte, mul_one]
      exact congrArg₂ X (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    · have hid : ∀ M : Mat 1, (QuantumChannel.id 1).adjoint M = M := fun M => by
        unfold QuantumChannel.adjoint QuantumChannel.id; simp
      rw [hid, hid]; ext i j
      simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Subsingleton.elim (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1,
        ↓reduceIte, one_mul]
      exact congrArg₂ Y (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  | succ n ih => exact antidegradable_tensor ih hanti

theorem ppt_satisfiesQuadCriterion {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (hppt : 𝒯.IsPPT) : SatisfiesQuadCriterion 𝒯 := by
  obtain ⟨𝒯', h𝒯'⟩ := hppt
  intro Z
  have h1 := kadison_schwarz_left 𝒯 Z
  have h2 := kadison_schwarz_left 𝒯' Zᵀ
  have hZT_eq : 𝒯'.adjoint Zᵀ = 𝒯.adjoint Z := by rw [h𝒯', Matrix.transpose_transpose]
  have hZT_sq : Zᵀ * (Zᵀ)ᴴ = (Zᴴ * Z)ᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h2' : (𝒯.adjoint (Zᴴ * Z) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).PosSemidef := by
    rw [hZT_eq, hZT_sq, h𝒯', Matrix.transpose_transpose] at h2
    exact h2
  have hsum := posSemidef_smul_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (h1.add h2')
  have heq : ((1 / 2 : ℝ) : ℂ) • ((𝒯.adjoint (Z * Zᴴ) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ) +
      (𝒯.adjoint (Zᴴ * Z) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ)) =
      ((1 / 2 : ℝ) : ℂ) • 𝒯.adjoint (Z * Zᴴ + Zᴴ * Z) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ := by
    rw [𝒯.adjoint_add]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  rwa [heq] at hsum

theorem kronMat_transpose {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    (kronMat A B)ᵀ = kronMat Aᵀ Bᵀ := by
  ext r c
  simp [kronMat, kronRect, Matrix.transpose_apply, Matrix.kroneckerMap_apply]

theorem ppt_tensor {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ}
    {𝒯₁ : QuantumChannel dIn₁ dOut₁} {𝒯₂ : QuantumChannel dIn₂ dOut₂}
    (h₁ : 𝒯₁.IsPPT) (h₂ : 𝒯₂.IsPPT) :
    (𝒯₁.tensor 𝒯₂).IsPPT := by
  obtain ⟨𝒯₁', h₁'⟩ := h₁
  obtain ⟨𝒯₂', h₂'⟩ := h₂
  refine ⟨𝒯₁'.tensor 𝒯₂', fun Z => ?_⟩
  have htr_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Mat (dOut₁ * dOut₂)),
      (∑ x ∈ s, f x)ᵀ = ∑ x ∈ s, (f x)ᵀ := fun {ι} s f => by
    ext r c; simp [Matrix.sum_apply, Matrix.transpose_apply]
  conv_lhs => rw [mat_decomp_kron Z]
  conv_rhs => rw [mat_decomp_kron Z]
  rw [htr_sum, (𝒯₁'.tensor 𝒯₂').adjoint_sum, (𝒯₁.tensor 𝒯₂).adjoint_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [htr_sum, (𝒯₁'.tensor 𝒯₂').adjoint_sum, (𝒯₁.tensor 𝒯₂).adjoint_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [htr_sum, (𝒯₁'.tensor 𝒯₂').adjoint_sum, (𝒯₁.tensor 𝒯₂).adjoint_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [htr_sum, (𝒯₁'.tensor 𝒯₂').adjoint_sum, (𝒯₁.tensor 𝒯₂).adjoint_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.transpose_smul, (𝒯₁'.tensor 𝒯₂').adjoint_smul, (𝒯₁.tensor 𝒯₂).adjoint_smul]
  congr 1
  rw [kronMat_transpose, QuantumChannel.adjoint_tensor_kron, QuantumChannel.adjoint_tensor_kron,
    h₁', h₂']

theorem ppt_tensorPow {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (hppt : 𝒯.IsPPT) (n : ℕ) : (𝒯.tensorPow n).IsPPT := by
  induction n with
  | zero =>
    refine ⟨QuantumChannel.id 1, fun Z => ?_⟩
    have hZt : Zᵀ = Z := by ext i j; fin_cases i; fin_cases j; rfl
    rw [hZt]; rfl
  | succ n ih => exact ppt_tensor ih hppt

/-! ### Part 2: Choi Matrix Positivity, Trace, & Partial-Transpose PPT Criterion -/

theorem choiMatrix_entry {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (i j : Fin dIn) (r s : Fin dOut) :
    𝒯.choiMatrix (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s)) =
      𝒯.apply (Matrix.single i j (1 : ℂ)) r s := by
  unfold QuantumChannel.choiMatrix
  simp only [Matrix.sum_apply, kronMat, kronRect, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro b _ hb; simp [Matrix.single, hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [Matrix.single, ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem choiMatrix_posSemidef {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) :
    𝒯.choiMatrix.PosSemidef := by
  have hsum : 𝒯.choiMatrix = ∑ k : Fin 𝒯.numKraus,
      ketBra (fun idx => 𝒯.kraus k (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1)
             (fun idx => 𝒯.kraus k (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1) := by
    ext x y
    set px := finProdFinEquiv.symm x
    set py := finProdFinEquiv.symm y
    have hx : finProdFinEquiv px = x := finProdFinEquiv.apply_symm_apply x
    have hy : finProdFinEquiv py = y := finProdFinEquiv.apply_symm_apply y
    rw [← hx, ← hy, choiMatrix_entry]
    simp only [QuantumChannel.apply, Matrix.sum_apply, ketBra, Matrix.of_apply,
      Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single py.1]
    · rw [Finset.sum_eq_single px.1]
      · simp only [Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, mul_one, px, py]
      · intro a _ ha
        have ha' : (finProdFinEquiv.symm x).1 ≠ a := ha.symm
        simp only [Matrix.single, Matrix.of_apply, ha', false_and, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb
      have h0 : (∑ a : Fin dIn, 𝒯.kraus k px.2 a * Matrix.single px.1 py.1 (1 : ℂ) a b) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          simp only [Matrix.single, Matrix.of_apply, Ne.symm hb, and_false, ↓reduceIte, mul_zero]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  exact posSemidef_finset_sum Finset.univ _ fun k _ => ketBra_self_posSemidef _

theorem choiMatrix_trace {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) :
    𝒯.choiMatrix.trace = (dIn : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin dIn,
      (∑ r : Fin dOut, 𝒯.choiMatrix (finProdFinEquiv (i, r)) (finProdFinEquiv (i, r))) = 1 := by
    intro i
    simp_rw [choiMatrix_entry]
    change (𝒯.apply (Matrix.single i i (1 : ℂ))).trace = 1
    rw [𝒯.trace_apply]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.single]
    · intro j _ hj; simp [Matrix.single, Ne.symm hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp [hrow]

theorem isPPT_of_choiMatrix_partialTransposeB {dIn dOut : ℕ}
    (P P' : QuantumChannel dIn dOut)
    (hpt : P'.choiMatrix = QuantumChannel.partialTransposeB P.choiMatrix) :
    P.IsPPT := by
  refine ⟨P', fun Z => ?_⟩
  ext j i
  have hsingle_tr : ∀ (M : Mat dIn), M j i = (M * Matrix.single i j (1 : ℂ)).trace := fun M => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [Matrix.single]
      · intro k _ hk; simp [Matrix.single, Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro l _ hl
      apply Finset.sum_eq_zero; intro k _; simp [Matrix.single, Ne.symm hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsingle_tr (P'.adjoint Z), hsingle_tr (P.adjoint Zᵀ),
    ← P'.trace_mul_apply, ← P.trace_mul_apply]
  have happly_t : P'.apply (Matrix.single i j (1 : ℂ)) = (P.apply (Matrix.single i j (1 : ℂ)))ᵀ := by
    ext r s
    rw [← choiMatrix_entry, hpt, Matrix.transpose_apply, ← choiMatrix_entry]
    simp only [QuantumChannel.partialTransposeB, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [happly_t]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-! ### Part 3: Walsh-Hadamard `d = 64` Orthogonality & `walshSwapU` Unitarity -/

theorem walshDotParity_comm (i j : Fin 64) : walshDotParity i j = walshDotParity j i := by
  unfold walshDotParity
  refine Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem walshSign_comm (i j : Fin 64) : walshSign i j = walshSign j i := by
  unfold walshSign; rw [walshDotParity_comm]

theorem walshSign_star (i j : Fin 64) : star (walshSign i j) = walshSign i j := by
  unfold walshSign; split_ifs <;> simp

theorem walshSign_mul_self (i j : Fin 64) : walshSign i j * walshSign i j = 1 := by
  unfold walshSign; split_ifs <;> norm_num

theorem walshSwapU_isHermitian : walshSwapUᴴ = walshSwapU := by
  ext r c
  simp only [Matrix.conjTranspose_apply, walshSwapU, Matrix.of_apply]
  rw [star_ite_zero]
  have hiff : ((finProdFinEquiv.symm c).1 = (finProdFinEquiv.symm r).2 ∧
      (finProdFinEquiv.symm c).2 = (finProdFinEquiv.symm r).1) ↔
      ((finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm c).2 ∧
      (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm c).1) :=
    ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩⟩
  by_cases h : (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm c).2 ∧
      (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm c).1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, walshSign_star, h.1, h.2, walshSign_comm]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

theorem walshSwapU_unitary : walshSwapUᴴ * walshSwapU = 1 := by
  rw [walshSwapU_isHermitian]
  ext r c
  simp only [Matrix.mul_apply, walshSwapU, Matrix.of_apply, Matrix.one_apply]
  set pr := finProdFinEquiv.symm r
  set pc := finProdFinEquiv.symm c
  rw [Finset.sum_eq_single (finProdFinEquiv (pr.2, pr.1))]
  · simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte]
    by_cases hrc : r = c
    · subst hrc
      have hpr_eq : pr = pc := rfl
      rw [ite_eq_left rfl, hpr_eq, ite_eq_left ⟨rfl, rfl⟩, walshSign_comm, walshSign_mul_self]
    · have hne : ¬ (pr.2 = pc.2 ∧ pr.1 = pc.1) := by
        intro ⟨h2, h1⟩
        exact hrc (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
      simp [hrc, hne]
  · intro k _ hk
    have hne : ¬ (pr.1 = (finProdFinEquiv.symm k).2 ∧ pr.2 = (finProdFinEquiv.symm k).1) := by
      intro ⟨h1, h2⟩
      apply hk
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Prod.ext h2.symm h1.symm
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem walshSign_eq_prod (i j : Fin 64) :
    walshSign i j =
      ∏ b : Fin 6, if (((i.val / 2 ^ b.val) % 2) * ((j.val / 2 ^ b.val) % 2)) % 2 = 0 then (1 : ℂ) else -1 := by
  unfold walshSign walshDotParity
  have hgen : ∀ (s : Finset (Fin 6)) (f : Fin 6 → ℕ),
      (if (∑ b ∈ s, f b) % 2 = 0 then (1 : ℂ) else -1) =
        ∏ b ∈ s, (if f b % 2 = 0 then (1 : ℂ) else -1) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons, ← ih]
      have hmod : (f a + ∑ x ∈ s, f x) % 2 = (f a % 2 + (∑ x ∈ s, f x) % 2) % 2 := Nat.add_mod _ _ 2
      rw [hmod]
      have h1 : f a % 2 = 0 ∨ f a % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have h2 : (∑ x ∈ s, f x) % 2 = 0 ∨ (∑ x ∈ s, f x) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  exact hgen Finset.univ _

theorem fin64_bits_reconstruct (k : Fin 64) :
    k.val = ∑ b : Fin 6, ((k.val / 2 ^ b.val) % 2) * 2 ^ b.val := by
  have hk : k.val < 64 := k.isLt
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change k.val = (k.val / 1 % 2) * 1 + (k.val / 2 % 2) * 2 + (k.val / 4 % 2) * 4 +
    (k.val / 8 % 2) * 8 + (k.val / 16 % 2) * 16 + (k.val / 32 % 2) * 32
  omega

/-- Bijection between `Fin 64` and 6-bit vectors `Fin 6 → Fin 2`. -/
def fin64BitsEquiv : Fin 64 ≃ (Fin 6 → Fin 2) where
  toFun k b := ⟨(k.val / 2 ^ b.val) % 2, Nat.mod_lt _ (by norm_num)⟩
  invFun v := ⟨∑ b : Fin 6, (v b).val * 2 ^ b.val, by
    have hle : ∑ b : Fin 6, (v b).val * 2 ^ b.val ≤ ∑ b : Fin 6, 1 * 2 ^ b.val :=
      Finset.sum_le_sum fun b _ => Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (v b).isLt)
    have h63 : ∑ b : Fin 6, 1 * 2 ^ b.val = 63 := by decide
    omega⟩
  left_inv k := Fin.ext (fin64_bits_reconstruct k).symm
  right_inv v := by
    funext b
    ext
    simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
    have h0 : (v 0).val < 2 := (v 0).isLt
    have h1 : (v 1).val < 2 := (v 1).isLt
    have h2 : (v 2).val < 2 := (v 2).isLt
    have h3 : (v 3).val < 2 := (v 3).isLt
    have h4 : (v 4).val < 2 := (v 4).isLt
    have h5 : (v 5).val < 2 := (v 5).isLt
    fin_cases b <;> dsimp <;> omega

theorem walshSign_orth (i j : Fin 64) :
    ∑ k : Fin 64, walshSign k i * walshSign k j = if i = j then (64 : ℂ) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [walshSign_mul_self]
  · simp only [hij, ↓reduceIte]
    have hprod : ∀ k : Fin 64,
        walshSign k i * walshSign k j =
          ∏ b : Fin 6,
            (if ((fin64BitsEquiv k b).val * ((i.val / 2 ^ b.val) % 2)) % 2 = 0 then (1 : ℂ) else -1) *
            (if ((fin64BitsEquiv k b).val * ((j.val / 2 ^ b.val) % 2)) % 2 = 0 then (1 : ℂ) else -1) := by
      intro k
      rw [walshSign_eq_prod k i, walshSign_eq_prod k j, ← Finset.prod_mul_distrib]
      rfl
    simp_rw [hprod]
    rw [← Equiv.sum_comp fin64BitsEquiv.symm]
    simp only [Equiv.apply_symm_apply]
    rw [← Fintype.prod_sum (fun (b : Fin 6) (x : Fin 2) =>
      (if (x.val * ((i.val / 2 ^ b.val) % 2)) % 2 = 0 then (1 : ℂ) else -1) *
      (if (x.val * ((j.val / 2 ^ b.val) % 2)) % 2 = 0 then (1 : ℂ) else -1))]
    have hdiff : ∃ b : Fin 6, (i.val / 2 ^ b.val) % 2 ≠ (j.val / 2 ^ b.val) % 2 := by
      by_contra hall
      push Not at hall
      apply hij
      apply Fin.ext
      rw [fin64_bits_reconstruct i, fin64_bits_reconstruct j]
      refine Finset.sum_congr rfl fun b _ => by rw [hall b]
    obtain ⟨b0, hb0⟩ := hdiff
    refine Finset.prod_eq_zero (Finset.mem_univ b0) ?_
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_mul, Nat.zero_mod, ↓reduceIte,
      one_mul]
    have hi : (i.val / 2 ^ b0.val) % 2 = 0 ∨ (i.val / 2 ^ b0.val) % 2 = 1 :=
      Nat.mod_two_eq_zero_or_one _
    have hj : (j.val / 2 ^ b0.val) % 2 = 0 ∨ (j.val / 2 ^ b0.val) % 2 = 1 :=
      Nat.mod_two_eq_zero_or_one _
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact (hb0 (hi.trans hj.symm)).elim
    · simp [hi, hj]
    · simp [hi, hj]
    · exact (hb0 (hi.trans hj.symm)).elim

/-! ### Part 4: Explicit `d = 64` Walsh PPT Channel `walshP` & Its Partial Transpose `walshP_pt` -/

/-- Kraus operator `K_{i,j} = (1 / √72) (|0,j⟩⟨0,i| + h_{i,j} |1,i⟩⟨1,j|)` for the `G, X` block. -/
noncomputable def walshPK (i j : Fin 64) : Mat (2 * 64) :=
  Matrix.of fun r c =>
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    if pr.1 = 0 ∧ pc.1 = 0 ∧ pr.2 = j ∧ pc.2 = i then ((1 / Real.sqrt 72 : ℝ) : ℂ)
    else if pr.1 = 1 ∧ pc.1 = 1 ∧ pr.2 = i ∧ pc.2 = j then
      ((1 / Real.sqrt 72 : ℝ) : ℂ) * walshSign i j
    else 0

/-- Kraus operator `L_{b,i} = (1/3) |1-b, i⟩⟨b, i|` for the diagonal noise block `Y`. -/
noncomputable def walshPL (b : Fin 2) (i : Fin 64) : Mat (2 * 64) :=
  Matrix.of fun r c =>
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    if pr.1 ≠ b ∧ pc.1 = b ∧ pr.2 = i ∧ pc.2 = i then ((1 / 3 : ℝ) : ℂ) else 0

theorem inv_sqrt72_sq :
    ((1 / Real.sqrt 72 : ℝ) : ℂ) * ((1 / Real.sqrt 72 : ℝ) : ℂ) = (1 / 72 : ℂ) := by
  have hR : (1 / Real.sqrt 72 : ℝ) * (1 / Real.sqrt 72 : ℝ) = 1 / 72 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  rw [← Complex.ofReal_mul, hR]; push_cast; rfl

theorem inv_sqrt72_inv_pow :
    (((Real.sqrt 72 : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 72 : ℂ) := by
  rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

/-- Explicit `d = 64` Walsh signed-swap PPT channel `𝒫 : M_{128} → M_{128}`. -/
noncomputable def walshP : QuantumChannel (2 * 64) (2 * 64) where
  numKraus := 64 * 64 + (64 + 64)
  kraus k :=
    match finSumFinEquiv.symm k with
    | Sum.inl p => let q := finProdFinEquiv.symm p; walshPK q.1 q.2
    | Sum.inr r =>
      match finSumFinEquiv.symm r with
      | Sum.inl i => walshPL 0 i
      | Sum.inr i => walshPL 1 i
  trace_preserving := by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    ext r c
    set pr := finProdFinEquiv.symm r
    set pc := finProdFinEquiv.symm c
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    have hK : (∑ i : Fin 64, ∑ j : Fin 64, ∑ x : Fin (2 * 64),
        star (walshPK i j x r) * walshPK i j x c) =
        if r = c then (8 / 9 : ℂ) else 0 := by
      have hterm : ∀ i j : Fin 64,
          (∑ x : Fin (2 * 64), star (walshPK i j x r) * walshPK i j x c) =
            (if pr.1 = 0 ∧ pc.1 = 0 ∧ pr.2 = i ∧ pc.2 = i then (1 / 72 : ℂ) else 0) +
            (if pr.1 = 1 ∧ pc.1 = 1 ∧ pr.2 = j ∧ pc.2 = j then (1 / 72 : ℂ) else 0) := by
        intro i j
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two]
        have h0 : (∑ x : Fin 64,
            star (walshPK i j (finProdFinEquiv (0, x)) r) *
              walshPK i j (finProdFinEquiv (0, x)) c) =
            if pr.1 = 0 ∧ pc.1 = 0 ∧ pr.2 = i ∧ pc.2 = i then (1 / 72 : ℂ) else 0 := by
          rw [Finset.sum_eq_single j]
          · simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply,
              Fin.isValue, true_and, zero_ne_one, false_and, ↓reduceIte,
              star_ite_zero, ite_mul_ite_zero]
            have hiff : ((pr.1 = 0 ∧ pr.2 = i) ∧ (pc.1 = 0 ∧ pc.2 = i)) ↔
                (pr.1 = 0 ∧ pc.1 = 0 ∧ pr.2 = i ∧ pc.2 = i) := by tauto
            change (if (pr.1 = 0 ∧ pr.2 = i) ∧ (pc.1 = 0 ∧ pc.2 = i) then
              star ((1 / Real.sqrt 72 : ℝ) : ℂ) * ((1 / Real.sqrt 72 : ℝ) : ℂ) else 0) = _
            simp only [hiff, Complex.star_def, Complex.conj_ofReal, inv_sqrt72_sq]
          · intro x _ hx; simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
              zero_ne_one, false_and, hx, and_false, ↓reduceIte, star_zero, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h1 : (∑ x : Fin 64,
            star (walshPK i j (finProdFinEquiv (1, x)) r) *
              walshPK i j (finProdFinEquiv (1, x)) c) =
            if pr.1 = 1 ∧ pc.1 = 1 ∧ pr.2 = j ∧ pc.2 = j then (1 / 72 : ℂ) else 0 := by
          rw [Finset.sum_eq_single i]
          · simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply,
              Fin.isValue, one_ne_zero, false_and, ↓reduceIte, true_and,
              star_ite_zero, ite_mul_ite_zero]
            have hiff : ((pr.1 = 1 ∧ pr.2 = j) ∧ (pc.1 = 1 ∧ pc.2 = j)) ↔
                (pr.1 = 1 ∧ pc.1 = 1 ∧ pr.2 = j ∧ pc.2 = j) := by tauto
            change (if (pr.1 = 1 ∧ pr.2 = j) ∧ (pc.1 = 1 ∧ pc.2 = j) then
              star (((1 / Real.sqrt 72 : ℝ) : ℂ) * walshSign i j) *
                (((1 / Real.sqrt 72 : ℝ) : ℂ) * walshSign i j) else 0) = _
            have hval : star (((1 / Real.sqrt 72 : ℝ) : ℂ) * walshSign i j) *
                (((1 / Real.sqrt 72 : ℝ) : ℂ) * walshSign i j) = (1 / 72 : ℂ) := by
              rw [star_mul', walshSign_star, Complex.star_def, Complex.conj_ofReal]
              ring_nf
              rw [inv_sqrt72_inv_pow, show walshSign i j ^ 2 = 1 by rw [sq]; exact walshSign_mul_self i j]
              ring
            simp only [hiff, hval]
          · intro x _ hx; simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
              one_ne_zero, false_and, hx, and_false, ↓reduceIte, star_zero, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h0, h1]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hrc_iff : r = c ↔ pr.1 = pc.1 ∧ pr.2 = pc.2 :=
        ⟨fun h => by subst h; exact ⟨rfl, rfl⟩,
         fun ⟨h1, h2⟩ => finProdFinEquiv.symm.injective (Prod.ext h1 h2)⟩
      rcases fin2_eq_zero_or_one pr.1 with hr0 | hr1 <;>
      rcases fin2_eq_zero_or_one pc.1 with hc0 | hc1
      · by_cases h2 : pr.2 = pc.2
        · have heq : r = c := hrc_iff.mpr ⟨hr0.trans hc0.symm, h2⟩
          simp only [hr0, hc0, h2, heq, Fin.isValue, true_and, zero_ne_one, false_and,
            ↓reduceIte, Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single pc.2]
          · simp; norm_num
          · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hne : r ≠ c := fun h => h2 (hrc_iff.mp h).2
          simp only [hr0, hc0, hne, Fin.isValue, true_and, zero_ne_one, false_and, ↓reduceIte,
            Finset.sum_const_zero, add_zero]
          apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
          split_ifs with h
          · exfalso; exact h2 (h.1.trans h.2.symm)
          · rfl
      · have hne : r ≠ c := fun h => by have := (hrc_iff.mp h).1; rw [hr0, hc1] at this; exact zero_ne_one this
        simp [hr0, hc1, hne]
      · have hne : r ≠ c := fun h => by have := (hrc_iff.mp h).1; rw [hr1, hc0] at this; exact one_ne_zero this
        simp [hr1, hc0, hne]
      · by_cases h2 : pr.2 = pc.2
        · have heq : r = c := hrc_iff.mpr ⟨hr1.trans hc1.symm, h2⟩
          simp only [hr1, hc1, h2, heq, Fin.isValue, true_and, one_ne_zero, false_and,
            and_self, ↓reduceIte, Finset.sum_const_zero, zero_add]
          have hinner : (∑ j : Fin 64, if pc.2 = j then (1 / 72 : ℂ) else 0) = (1 / 72 : ℂ) := by
            rw [Finset.sum_eq_single pc.2]
            · simp
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
        · have hne : r ≠ c := fun h => h2 (hrc_iff.mp h).2
          simp only [hr1, hc1, hne, Fin.isValue, true_and, one_ne_zero, false_and, ↓reduceIte,
            Finset.sum_const_zero, zero_add]
          apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
          split_ifs with h
          · exfalso; exact h2 (h.1.trans h.2.symm)
          · rfl
    have hL : ∀ b : Fin 2, (∑ i : Fin 64, ∑ x : Fin (2 * 64),
        star (walshPL b i x r) * walshPL b i x c) =
        if r = c ∧ pr.1 = b then (1 / 9 : ℂ) else 0 := by
      intro b
      have hterm : ∀ i : Fin 64,
          (∑ x : Fin (2 * 64), star (walshPL b i x r) * walshPL b i x c) =
            if pr.1 = b ∧ pc.1 = b ∧ pr.2 = i ∧ pc.2 = i then (1 / 9 : ℂ) else 0 := by
        intro i
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        let b' : Fin 2 := if b = 0 then 1 else 0
        have hb' : b' ≠ b := by fin_cases b <;> simp [b']
        rw [Finset.sum_eq_single b']
        · rw [Finset.sum_eq_single i]
          · simp only [walshPL, Matrix.of_apply, Equiv.symm_apply_apply, eq_true hb',
              true_and, star_ite_zero, ite_mul_ite_zero]
            have hiff : ((pr.1 = b ∧ pr.2 = i) ∧ (pc.1 = b ∧ pc.2 = i)) ↔
                (pr.1 = b ∧ pc.1 = b ∧ pr.2 = i ∧ pc.2 = i) := by tauto
            change (if (pr.1 = b ∧ pr.2 = i) ∧ (pc.1 = b ∧ pc.2 = i) then
              star ((1 / 3 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ) else 0) = _
            have hval : star ((1 / 3 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ) = (1 / 9 : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal]; push_cast; norm_num
            simp only [hiff, hval]
          · intro x _ hx; simp [walshPL, hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro y _ hy
          apply Finset.sum_eq_zero; intro x _
          have hyb : y = b := by fin_cases b <;> fin_cases y <;> simp_all [b']
          simp [walshPL, hyb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hterm]
      have hrc_iff : r = c ↔ pr.1 = pc.1 ∧ pr.2 = pc.2 :=
        ⟨fun h => by subst h; exact ⟨rfl, rfl⟩,
         fun ⟨h1, h2⟩ => finProdFinEquiv.symm.injective (Prod.ext h1 h2)⟩
      by_cases hcond : r = c ∧ pr.1 = b
      · obtain ⟨rfl, hpb⟩ := hcond
        rw [Finset.sum_eq_single pr.2]
        · simp [pr, pc]
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hcond, ↓reduceIte]
        apply Finset.sum_eq_zero; intro i _
        split_ifs with h
        · exfalso; exact hcond ⟨hrc_iff.mpr ⟨h.1.trans h.2.1.symm, h.2.2.1.trans h.2.2.2.symm⟩, h.1⟩
        · rfl
    rw [hK, hL 0, hL 1]
    by_cases hrc : r = c
    · subst hrc
      rcases fin2_eq_zero_or_one pr.1 with h | h <;> simp [h] <;> norm_num
    · simp [hrc]

theorem walshP_apply_K_sum (aR aC : Fin 2) (a'R a'C : Fin 64)
    (bR bC : Fin 2) (b'R b'C : Fin 64) :
    (∑ i : Fin 64, ∑ j : Fin 64,
      walshPK i j (finProdFinEquiv (bR, b'R)) (finProdFinEquiv (aR, a'R)) *
        star (walshPK i j (finProdFinEquiv (bC, b'C)) (finProdFinEquiv (aC, a'C)))) =
      if aR = 0 ∧ bR = 0 ∧ aC = 0 ∧ bC = 0 then
        if a'R = a'C ∧ b'R = b'C then (1 / 72 : ℂ) else 0
      else if aR = 0 ∧ bR = 0 ∧ aC = 1 ∧ bC = 1 then
        if a'R = b'C ∧ b'R = a'C then (1 / 72 : ℂ) * walshSign a'R b'R else 0
      else if aR = 1 ∧ bR = 1 ∧ aC = 0 ∧ bC = 0 then
        if a'R = b'C ∧ b'R = a'C then (1 / 72 : ℂ) * walshSign a'R b'R else 0
      else if aR = 1 ∧ bR = 1 ∧ aC = 1 ∧ bC = 1 then
        if a'R = a'C ∧ b'R = b'C then (1 / 72 : ℂ) else 0
      else 0 := by
  rcases fin2_eq_zero_or_one aR with rfl | rfl <;>
  rcases fin2_eq_zero_or_one bR with rfl | rfl <;>
  rcases fin2_eq_zero_or_one aC with rfl | rfl <;>
  rcases fin2_eq_zero_or_one bC with rfl | rfl
  · -- 0, 0, 0, 0
    simp only [Fin.isValue, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single a'R]
    · rw [Finset.sum_eq_single b'R]
      · simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, true_and,
          and_self, ↓reduceIte, zero_ne_one, false_and, star_ite_zero]
        by_cases hc : a'R = a'C ∧ b'R = b'C
        · simp only [hc.1, hc.2, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, inv_sqrt72_sq]
        · have hne : ¬ (b'C = b'R ∧ a'C = a'R) := fun ⟨h1, h2⟩ => hc ⟨h2.symm, h1.symm⟩
          simp only [hc, hne, ↓reduceIte, mul_zero]
      · intro j _ hj; simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
          true_and, zero_ne_one, false_and, Ne.symm hj, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _
      simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
        true_and, zero_ne_one, false_and, Ne.symm hi, and_false, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, true_and,
      zero_ne_one, one_ne_zero, false_and, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero]
  · simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, true_and,
      zero_ne_one, one_ne_zero, false_and, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero]
  · -- 0, 0, 1, 1
    simp only [Fin.isValue, ↓reduceIte, true_and]
    rw [Finset.sum_eq_single a'R]
    · rw [Finset.sum_eq_single b'R]
      · simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, true_and,
          and_self, ↓reduceIte, one_ne_zero, false_and, star_ite_zero]
        by_cases hc : a'R = b'C ∧ b'R = a'C
        · simp only [hc.1, hc.2, and_self, ↓reduceIte, star_mul', walshSign_star,
            Complex.star_def, Complex.conj_ofReal]
          ring_nf
          rw [inv_sqrt72_inv_pow]
          ring
        · have hne : ¬ (b'C = a'R ∧ a'C = b'R) := fun ⟨h1, h2⟩ => hc ⟨h1.symm, h2.symm⟩
          simp only [hc, hne, ↓reduceIte, mul_zero]
      · intro j _ hj; simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
          true_and, zero_ne_one, false_and, Ne.symm hj, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _
      simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
        true_and, zero_ne_one, false_and, Ne.symm hi, and_false, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp [walshPK]
  · simp [walshPK]
  · simp [walshPK]
  · simp [walshPK]
  · simp [walshPK]
  · simp [walshPK]
  · simp [walshPK]
  · simp [walshPK]
  · -- 1, 1, 0, 0
    simp only [Fin.isValue, one_ne_zero, false_and, ↓reduceIte, true_and]
    rw [Finset.sum_eq_single b'R]
    · rw [Finset.sum_eq_single a'R]
      · simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, zero_ne_one,
          one_ne_zero, false_and, ↓reduceIte, true_and, and_self, star_ite_zero]
        by_cases hc : a'R = b'C ∧ b'R = a'C
        · simp only [hc.1, hc.2, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          rw [walshSign_comm a'C b'C]
          calc ↑(1 / Real.sqrt 72) * walshSign b'C a'C * ↑(1 / Real.sqrt 72)
            = ↑(1 / Real.sqrt 72) * ↑(1 / Real.sqrt 72) * walshSign b'C a'C := by ring
            _ = (1 / 72 : ℂ) * walshSign b'C a'C := by rw [inv_sqrt72_sq]
        · have hne : ¬ (b'C = a'R ∧ a'C = b'R) := fun ⟨h1, h2⟩ => hc ⟨h1.symm, h2.symm⟩
          simp only [hc, hne, ↓reduceIte, mul_zero]
      · intro j _ hj; simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
          one_ne_zero, false_and, true_and, Ne.symm hj, and_false, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _
      simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
        one_ne_zero, false_and, true_and, Ne.symm hi, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp [walshPK]
  · simp [walshPK]
  · -- 1, 1, 1, 1
    simp only [Fin.isValue, one_ne_zero, false_and, ↓reduceIte, true_and]
    rw [Finset.sum_eq_single b'R]
    · rw [Finset.sum_eq_single a'R]
      · simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
          one_ne_zero, false_and, ↓reduceIte, true_and, and_self, star_ite_zero]
        by_cases hc : a'R = a'C ∧ b'R = b'C
        · simp only [hc.1, hc.2, and_self, ↓reduceIte, star_mul', walshSign_star,
            Complex.star_def, Complex.conj_ofReal]
          ring_nf
          rw [inv_sqrt72_inv_pow, show walshSign b'C a'C ^ 2 = 1 by rw [sq]; exact walshSign_mul_self b'C a'C]
          ring
        · have hne : ¬ (b'C = b'R ∧ a'C = a'R) := fun ⟨h1, h2⟩ => hc ⟨h2.symm, h1.symm⟩
          simp only [hc, hne, ↓reduceIte, mul_zero]
      · intro j _ hj; simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
          one_ne_zero, false_and, true_and, Ne.symm hj, and_false, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _
      simp only [walshPK, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
        one_ne_zero, false_and, true_and, Ne.symm hi, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem walshP_apply_single (aR aC : Fin 2) (a'R a'C : Fin 64)
    (bR bC : Fin 2) (b'R b'C : Fin 64) :
    walshP.apply (Matrix.single (finProdFinEquiv (aR, a'R)) (finProdFinEquiv (aC, a'C)) (1 : ℂ))
      (finProdFinEquiv (bR, b'R)) (finProdFinEquiv (bC, b'C)) =
    (128 : ℂ) * walshChoiJ
      (finProdFinEquiv (finProdFinEquiv (aR, a'R), finProdFinEquiv (bR, b'R)))
      (finProdFinEquiv (finProdFinEquiv (aC, a'C), finProdFinEquiv (bC, b'C))) := by
  unfold QuantumChannel.apply walshP
  dsimp only
  rw [Matrix.sum_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  have hsingle : ∀ (K : Mat (2 * 64)),
      (K * Matrix.single (finProdFinEquiv (aR, a'R)) (finProdFinEquiv (aC, a'C)) (1 : ℂ) * Kᴴ)
        (finProdFinEquiv (bR, b'R)) (finProdFinEquiv (bC, b'C)) =
      K (finProdFinEquiv (bR, b'R)) (finProdFinEquiv (aR, a'R)) *
        star (K (finProdFinEquiv (bC, b'C)) (finProdFinEquiv (aC, a'C))) := by
    intro K
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single (finProdFinEquiv (aC, a'C))]
    · rw [Finset.sum_eq_single (finProdFinEquiv (aR, a'R))]
      · simp only [Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, mul_one]
      · intro x _ hx; simp only [Matrix.single, Matrix.of_apply, Ne.symm hx, false_and, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy
      have h0 : (∑ x : Fin (2 * 64), K (finProdFinEquiv (bR, b'R)) x *
          Matrix.single (finProdFinEquiv (aR, a'R)) (finProdFinEquiv (aC, a'C)) (1 : ℂ) x y) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          simp only [Matrix.single, Matrix.of_apply, Ne.symm hy, and_false, ↓reduceIte, mul_zero]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hsingle]
  have hL_sum : ∀ b : Fin 2, (∑ i : Fin 64,
      walshPL b i (finProdFinEquiv (bR, b'R)) (finProdFinEquiv (aR, a'R)) *
        star (walshPL b i (finProdFinEquiv (bC, b'C)) (finProdFinEquiv (aC, a'C)))) =
      if aR = b ∧ bR ≠ b ∧ aC = b ∧ bC ≠ b ∧ a'R = b'R ∧ a'R = a'C ∧ b'R = b'C then
        (1 / 9 : ℂ)
      else 0 := by
    intro b
    by_cases hcond : aR = b ∧ bR ≠ b ∧ aC = b ∧ bC ≠ b ∧ a'R = b'R ∧ a'R = a'C ∧ b'R = b'C
    · obtain ⟨haR, hbR, haC, hbC, h1, h2, h3⟩ := hcond
      have h4 : b'C = a'C := h3.symm.trans (h1.symm.trans h2)
      simp only [haR, eq_true hbR, haC, eq_true hbC, h1, h3]
      rw [Finset.sum_eq_single a'R]
      · simp only [walshPL, Matrix.of_apply, Equiv.symm_apply_apply, eq_true hbR, eq_true hbC,
          h1, h3, h4, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        push_cast; norm_num
      · intro i _ hi
        have hi' : b'C ≠ i := fun heq => hi (h1.trans (h3.trans heq)).symm
        simp only [walshPL, Matrix.of_apply, Equiv.symm_apply_apply, hi', and_false,
          ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hcond, ↓reduceIte]
      apply Finset.sum_eq_zero; intro i _
      simp only [walshPL, Matrix.of_apply, Equiv.symm_apply_apply, star_ite_zero, ite_mul_ite_zero]
      split_ifs with h
      · exfalso
        exact hcond ⟨h.1.2.1, h.1.1, h.2.2.1, h.2.1, h.1.2.2.2.trans h.1.2.2.1.symm,
          h.1.2.2.2.trans h.2.2.2.2.symm, h.1.2.2.1.trans h.2.2.2.1.symm⟩
      · rfl
  rw [walshP_apply_K_sum, hL_sum 0, hL_sum 1]
  unfold walshChoiJ
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, walshSwapU_isHermitian]
  simp only [walshSwapU, walshDiagD, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.one_apply]
  have hprod_eq : finProdFinEquiv (a'R, b'R) = finProdFinEquiv (a'C, b'C) ↔ a'R = a'C ∧ b'R = b'C :=
    ⟨fun h => Prod.ext_iff.mp (finProdFinEquiv.injective h),
     fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  rcases fin2_eq_zero_or_one aR with rfl | rfl <;>
  rcases fin2_eq_zero_or_one bR with rfl | rfl <;>
  rcases fin2_eq_zero_or_one aC with rfl | rfl <;>
  rcases fin2_eq_zero_or_one bC with rfl | rfl <;>
    simp only [Fin.isValue, zero_ne_one, one_ne_zero, ne_eq,
      not_false_eq_true, not_true_eq_false, true_and, false_and, and_true, and_false,
      ↓reduceIte, add_zero, zero_add, mul_zero]
  · -- 0, 0, 0, 0
    by_cases h : a'R = a'C ∧ b'R = b'C
    · simp only [h.1, h.2, and_self, ↓reduceIte, mul_one]; ring
    · simp only [h, mt hprod_eq.mp h, ↓reduceIte, mul_zero]
  · -- 0, 0, 1, 1
    split_ifs <;> ring
  · -- 0, 1, 0, 1
    by_cases h : a'R = b'R ∧ a'R = a'C ∧ b'R = b'C
    · have h4 : b'C = a'C := h.2.2.symm.trans (h.1.symm.trans h.2.1)
      simp only [h.1, h.2.2, h4, and_self, ↓reduceIte, mul_one]; ring
    · have hne : ¬ (a'R = b'R ∧ (a'R, b'R) = (a'C, b'C)) := by
        intro ⟨h1, h2⟩; exact h ⟨h1, (Prod.ext_iff.mp h2).1, (Prod.ext_iff.mp h2).2⟩
      simp only [h, hne, ↓reduceIte, mul_zero]
  · -- 1, 0, 1, 0
    by_cases h : a'R = b'R ∧ a'R = a'C ∧ b'R = b'C
    · have h4 : b'C = a'C := h.2.2.symm.trans (h.1.symm.trans h.2.1)
      simp only [h.1, h.2.2, h4, and_self, ↓reduceIte, mul_one]; ring
    · have hne : ¬ (a'R = b'R ∧ (a'R, b'R) = (a'C, b'C)) := by
        intro ⟨h1, h2⟩; exact h ⟨h1, (Prod.ext_iff.mp h2).1, (Prod.ext_iff.mp h2).2⟩
      simp only [h, hne, ↓reduceIte, mul_zero]
  · -- 1, 1, 0, 0
    split_ifs <;> ring
  · -- 1, 1, 1, 1
    by_cases h : a'R = a'C ∧ b'R = b'C
    · simp only [h.1, h.2, and_self, ↓reduceIte, mul_one]; ring
    · simp only [h, mt hprod_eq.mp h, ↓reduceIte, mul_zero]

theorem walshP_choi : ((1 / (128 : ℝ) : ℝ) : ℂ) • walshP.choiMatrix = walshChoiJ := by
  ext r c
  set pr := finProdFinEquiv.symm r
  set pc := finProdFinEquiv.symm c
  set paR := finProdFinEquiv.symm pr.1
  set pbR := finProdFinEquiv.symm pr.2
  set paC := finProdFinEquiv.symm pc.1
  set pbC := finProdFinEquiv.symm pc.2
  have hr : finProdFinEquiv (finProdFinEquiv paR, finProdFinEquiv pbR) = r := by
    simp only [paR, pbR, pr, Equiv.apply_symm_apply, Prod.mk.eta]
  have hc : finProdFinEquiv (finProdFinEquiv paC, finProdFinEquiv pbC) = c := by
    simp only [paC, pbC, pc, Equiv.apply_symm_apply, Prod.mk.eta]
  rw [← hr, ← hc]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [choiMatrix_entry, walshP_apply_single]
  push_cast; ring

theorem walshChoiJ_posSemidef : walshChoiJ.PosSemidef := by
  rw [← walshP_choi]
  exact posSemidef_smul_ofReal_nonneg (by norm_num) (choiMatrix_posSemidef walshP)

theorem walshChoiJ_trace : walshChoiJ.trace = 1 := by
  rw [← walshP_choi, Matrix.trace_smul, choiMatrix_trace]
  simp

/-- Kraus operator `M_{b,i,j} = (1 / √72) |b, j⟩⟨b, i|` for the `G` blocks of `walshP_pt`. -/
noncomputable def walshPtM (b : Fin 2) (i j : Fin 64) : Mat (2 * 64) :=
  Matrix.of fun r c =>
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    if pr.1 = b ∧ pc.1 = b ∧ pr.2 = j ∧ pc.2 = i then ((1 / Real.sqrt 72 : ℝ) : ℂ) else 0

/-- Kraus operator `N_k = (1/3) |1,k⟩⟨0,k| + (1/24) ∑_j h_{k,j} |0,j⟩⟨1,j|` for the
`Y` and transposed-`X` blocks of `walshP_pt`. -/
noncomputable def walshPtN (k : Fin 64) : Mat (2 * 64) :=
  Matrix.of fun r c =>
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    if pr.1 = 1 ∧ pc.1 = 0 ∧ pr.2 = k ∧ pc.2 = k then ((1 / 3 : ℝ) : ℂ)
    else if pr.1 = 0 ∧ pc.1 = 1 ∧ pr.2 = pc.2 then ((1 / 24 : ℝ) : ℂ) * walshSign k pr.2
    else 0

/-- Explicit partial-transpose channel `𝒫'` certifying `walshP.IsPPT`. -/
noncomputable def walshP_pt : QuantumChannel (2 * 64) (2 * 64) where
  numKraus := (64 * 64 + 64 * 64) + 64
  kraus idx :=
    match finSumFinEquiv.symm idx with
    | Sum.inl m =>
      match finSumFinEquiv.symm m with
      | Sum.inl p => let q := finProdFinEquiv.symm p; walshPtM 0 q.1 q.2
      | Sum.inr p => let q := finProdFinEquiv.symm p; walshPtM 1 q.1 q.2
    | Sum.inr k => walshPtN k
  trace_preserving := by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    ext r c
    set pr := finProdFinEquiv.symm r
    set pc := finProdFinEquiv.symm c
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    have hM : ∀ b : Fin 2, (∑ i : Fin 64, ∑ j : Fin 64, ∑ x : Fin (2 * 64),
        star (walshPtM b i j x r) * walshPtM b i j x c) =
        if r = c ∧ pr.1 = b then (8 / 9 : ℂ) else 0 := by
      intro b
      have hterm : ∀ i j : Fin 64,
          (∑ x : Fin (2 * 64), star (walshPtM b i j x r) * walshPtM b i j x c) =
            if pr.1 = b ∧ pc.1 = b ∧ pr.2 = i ∧ pc.2 = i then (1 / 72 : ℂ) else 0 := by
        intro i j
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single j]
          · simp only [walshPtM, Matrix.of_apply, Equiv.symm_apply_apply, true_and,
              star_ite_zero, ite_mul_ite_zero]
            have hiff : ((pr.1 = b ∧ pr.2 = i) ∧ (pc.1 = b ∧ pc.2 = i)) ↔
                (pr.1 = b ∧ pc.1 = b ∧ pr.2 = i ∧ pc.2 = i) := by tauto
            change (if (pr.1 = b ∧ pr.2 = i) ∧ (pc.1 = b ∧ pc.2 = i) then
              star ((1 / Real.sqrt 72 : ℝ) : ℂ) * ((1 / Real.sqrt 72 : ℝ) : ℂ) else 0) = _
            simp only [hiff, Complex.star_def, Complex.conj_ofReal, inv_sqrt72_sq]
          · intro x _ hx; simp [walshPtM, hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro y _ hy; apply Finset.sum_eq_zero; intro x _; simp [walshPtM, hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hterm]
      have hrc_iff : r = c ↔ pr.1 = pc.1 ∧ pr.2 = pc.2 :=
        ⟨fun h => by subst h; exact ⟨rfl, rfl⟩,
         fun ⟨h1, h2⟩ => finProdFinEquiv.symm.injective (Prod.ext h1 h2)⟩
      by_cases hcond : r = c ∧ pr.1 = b
      · obtain ⟨rfl, hpb⟩ := hcond
        rw [Finset.sum_eq_single pr.2]
        · simp [pr, pc]; norm_num
        · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hcond, ↓reduceIte]
        apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
        split_ifs with h
        · exfalso; exact hcond ⟨hrc_iff.mpr ⟨h.1.trans h.2.1.symm, h.2.2.1.trans h.2.2.2.symm⟩, h.1⟩
        · rfl
    have hN : (∑ k : Fin 64, ∑ x : Fin (2 * 64), star (walshPtN k x r) * walshPtN k x c) =
        if r = c then (1 / 9 : ℂ) else 0 := by
      have hterm : ∀ k : Fin 64,
          (∑ x : Fin (2 * 64), star (walshPtN k x r) * walshPtN k x c) =
            (if pr.1 = 0 ∧ pc.1 = 0 ∧ pr.2 = k ∧ pc.2 = k then (1 / 9 : ℂ) else 0) +
            (if pr.1 = 1 ∧ pc.1 = 1 ∧ pr.2 = pc.2 then (1 / 576 : ℂ) else 0) := by
        intro k
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two]
        have h0 : (∑ x : Fin 64,
            star (walshPtN k (finProdFinEquiv (0, x)) r) *
              walshPtN k (finProdFinEquiv (0, x)) c) =
            if pr.1 = 1 ∧ pc.1 = 1 ∧ pr.2 = pc.2 then (1 / 576 : ℂ) else 0 := by
          rw [Finset.sum_eq_single pr.2]
          · simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply,
              Fin.isValue, zero_ne_one, false_and, ↓reduceIte, true_and,
              show pr.2 = (finProdFinEquiv.symm r).2 from rfl, and_true,
              star_ite_zero, ite_mul_ite_zero]
            have hiff : ((finProdFinEquiv.symm r).1 = 1 ∧
                ((finProdFinEquiv.symm c).1 = 1 ∧ pr.2 = (finProdFinEquiv.symm c).2)) ↔
                (pr.1 = 1 ∧ pc.1 = 1 ∧ pr.2 = pc.2) := by
              change (pr.1 = 1 ∧ (pc.1 = 1 ∧ pr.2 = pc.2)) ↔ _; tauto
            have hval : star (((1 / 24 : ℝ) : ℂ) * walshSign k pr.2) *
                (((1 / 24 : ℝ) : ℂ) * walshSign k pr.2) = (1 / 576 : ℂ) := by
              rw [star_mul', walshSign_star, Complex.star_def, Complex.conj_ofReal]
              ring_nf
              rw [show walshSign k (finProdFinEquiv.symm r).2 ^ 2 = 1 by
                rw [sq]; exact walshSign_mul_self k _]
              push_cast; norm_num
            have hval' : star (((1 / 24 : ℝ) : ℂ) * walshSign k (finProdFinEquiv.symm r).2) *
                (((1 / 24 : ℝ) : ℂ) * walshSign k (finProdFinEquiv.symm r).2) = (1 / 576 : ℂ) := hval
            simp only [hval']
            rfl
          · intro x _ hx
            have hx' : x ≠ (finProdFinEquiv.symm r).2 := hx
            simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
              zero_ne_one, false_and, ↓reduceIte, true_and, hx', and_false, star_zero, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h1 : (∑ x : Fin 64,
            star (walshPtN k (finProdFinEquiv (1, x)) r) *
              walshPtN k (finProdFinEquiv (1, x)) c) =
            if pr.1 = 0 ∧ pc.1 = 0 ∧ pr.2 = k ∧ pc.2 = k then (1 / 9 : ℂ) else 0 := by
          rw [Finset.sum_eq_single k]
          · simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply,
              Fin.isValue, one_ne_zero, false_and, ↓reduceIte, true_and,
              star_ite_zero, ite_mul_ite_zero]
            have hiff : ((pr.1 = 0 ∧ pr.2 = k) ∧ (pc.1 = 0 ∧ pc.2 = k)) ↔
                (pr.1 = 0 ∧ pc.1 = 0 ∧ pr.2 = k ∧ pc.2 = k) := by tauto
            change (if (pr.1 = 0 ∧ pr.2 = k) ∧ (pc.1 = 0 ∧ pc.2 = k) then
              star ((1 / 3 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ) else 0) = _
            have hval : star ((1 / 3 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ) = (1 / 9 : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal]; push_cast; norm_num
            simp only [hiff, hval]
          · intro x _ hx; simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
              one_ne_zero, false_and, ↓reduceIte, hx, and_false, star_zero, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h0, h1, add_comm]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hrc_iff : r = c ↔ pr.1 = pc.1 ∧ pr.2 = pc.2 :=
        ⟨fun h => by subst h; exact ⟨rfl, rfl⟩,
         fun ⟨h1, h2⟩ => finProdFinEquiv.symm.injective (Prod.ext h1 h2)⟩
      rcases fin2_eq_zero_or_one pr.1 with hr0 | hr1 <;>
      rcases fin2_eq_zero_or_one pc.1 with hc0 | hc1
      · by_cases h2 : pr.2 = pc.2
        · have heq : r = c := hrc_iff.mpr ⟨hr0.trans hc0.symm, h2⟩
          simp only [hr0, hc0, h2, heq, Fin.isValue, true_and, zero_ne_one, false_and,
            ↓reduceIte, Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single pc.2]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hne : r ≠ c := fun h => h2 (hrc_iff.mp h).2
          simp only [hr0, hc0, hne, Fin.isValue, true_and, zero_ne_one, false_and,
            ↓reduceIte, Finset.sum_const_zero, add_zero]
          apply Finset.sum_eq_zero; intro k _
          split_ifs with h
          · exfalso; exact h2 (h.1.trans h.2.symm)
          · rfl
      · have hne : r ≠ c := fun h => by have := (hrc_iff.mp h).1; rw [hr0, hc1] at this; exact zero_ne_one this
        simp [hr0, hc1, hne]
      · have hne : r ≠ c := fun h => by have := (hrc_iff.mp h).1; rw [hr1, hc0] at this; exact one_ne_zero this
        simp [hr1, hc0, hne]
      · by_cases h2 : pr.2 = pc.2
        · have heq : r = c := hrc_iff.mpr ⟨hr1.trans hc1.symm, h2⟩
          simp [hr1, hc1, h2, heq]; norm_num
        · have hne : r ≠ c := fun h => h2 (hrc_iff.mp h).2
          simp [hr1, hc1, h2, hne]
    rw [hM 0, hM 1, hN]
    by_cases hrc : r = c
    · subst hrc
      rcases fin2_eq_zero_or_one pr.1 with h | h <;> simp [h] <;> norm_num
    · simp [hrc]

theorem walshP_pt_choi :
    walshP_pt.choiMatrix = QuantumChannel.partialTransposeB walshP.choiMatrix := by
  ext r c
  set pr := finProdFinEquiv.symm r
  set pc := finProdFinEquiv.symm c
  set paR := finProdFinEquiv.symm pr.1
  set pbR := finProdFinEquiv.symm pr.2
  set paC := finProdFinEquiv.symm pc.1
  set pbC := finProdFinEquiv.symm pc.2
  have hr : finProdFinEquiv (finProdFinEquiv paR, finProdFinEquiv pbR) = r := by
    simp only [paR, pbR, pr, Equiv.apply_symm_apply, Prod.mk.eta]
  have hc : finProdFinEquiv (finProdFinEquiv paC, finProdFinEquiv pbC) = c := by
    simp only [paC, pbC, pc, Equiv.apply_symm_apply, Prod.mk.eta]
  rw [← hr, ← hc]
  simp only [QuantumChannel.partialTransposeB, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [choiMatrix_entry, choiMatrix_entry, walshP_apply_single]
  -- Evaluate LHS `walshP_pt.apply (Matrix.single ...)`
  unfold QuantumChannel.apply walshP_pt
  dsimp only
  rw [Matrix.sum_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  have hsingle : ∀ (K : Mat (2 * 64)),
      (K * Matrix.single (finProdFinEquiv paR) (finProdFinEquiv paC) (1 : ℂ) * Kᴴ)
        (finProdFinEquiv pbR) (finProdFinEquiv pbC) =
      K (finProdFinEquiv pbR) (finProdFinEquiv paR) *
        star (K (finProdFinEquiv pbC) (finProdFinEquiv paC)) := by
    intro K
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single (finProdFinEquiv paC)]
    · rw [Finset.sum_eq_single (finProdFinEquiv paR)]
      · simp [Matrix.single]
      · intro x _ hx; simp [Matrix.single, Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy
      have h0 : (∑ x : Fin (2 * 64), K (finProdFinEquiv pbR) x *
          Matrix.single (finProdFinEquiv paR) (finProdFinEquiv paC) (1 : ℂ) x y) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Matrix.single, Ne.symm hy]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hsingle]
  have hM_sum : ∀ b : Fin 2, (∑ i : Fin 64, ∑ j : Fin 64,
      walshPtM b i j (finProdFinEquiv pbR) (finProdFinEquiv paR) *
        star (walshPtM b i j (finProdFinEquiv pbC) (finProdFinEquiv paC))) =
      if paR.1 = b ∧ pbR.1 = b ∧ paC.1 = b ∧ pbC.1 = b ∧ paR.2 = paC.2 ∧ pbR.2 = pbC.2 then
        (1 / 72 : ℂ)
      else 0 := by
    intro b
    by_cases hcond : paR.1 = b ∧ pbR.1 = b ∧ paC.1 = b ∧ pbC.1 = b ∧ paR.2 = paC.2 ∧ pbR.2 = pbC.2
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcond
      simp only [h1, h2, h3, h4, h5, h6, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single paR.2]
      · rw [Finset.sum_eq_single pbR.2]
        · simp only [walshPtM, Matrix.of_apply, Equiv.symm_apply_apply, h1, h2, h3, h4, h5, h6,
            and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, inv_sqrt72_sq]
        · intro j _ hj; simp [walshPtM, Ne.symm hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [walshPtM, Ne.symm hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hcond, ↓reduceIte]
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      simp only [walshPtM, Matrix.of_apply, Equiv.symm_apply_apply]
      split_ifs with h1 h2
      · exfalso
        exact hcond ⟨h1.2.1, h1.1, h2.2.1, h2.1, h1.2.2.2.trans h2.2.2.2.symm,
          h1.2.2.1.trans h2.2.2.1.symm⟩
      · simp
      · simp
      · simp
  have hN_sum : (∑ k : Fin 64,
      walshPtN k (finProdFinEquiv pbR) (finProdFinEquiv paR) *
        star (walshPtN k (finProdFinEquiv pbC) (finProdFinEquiv paC))) =
      if paR.1 = 0 ∧ pbR.1 = 1 ∧ paC.1 = 0 ∧ pbC.1 = 1 then
        if paR.2 = pbR.2 ∧ paR.2 = paC.2 ∧ pbR.2 = pbC.2 then (1 / 9 : ℂ) else 0
      else if paR.1 = 1 ∧ pbR.1 = 0 ∧ paC.1 = 1 ∧ pbC.1 = 0 then
        if paR.2 = pbR.2 ∧ paR.2 = paC.2 ∧ pbR.2 = pbC.2 then (1 / 9 : ℂ) else 0
      else if paR.1 = 0 ∧ pbR.1 = 1 ∧ paC.1 = 1 ∧ pbC.1 = 0 then
        if paR.2 = pbR.2 ∧ paC.2 = pbC.2 then (1 / 72 : ℂ) * walshSign paR.2 paC.2 else 0
      else if paR.1 = 1 ∧ pbR.1 = 0 ∧ paC.1 = 0 ∧ pbC.1 = 1 then
        if paR.2 = pbR.2 ∧ paC.2 = pbC.2 then (1 / 72 : ℂ) * walshSign paR.2 paC.2 else 0
      else 0 := by
    rcases paR with ⟨aR, a'R⟩; rcases pbR with ⟨bR, b'R⟩
    rcases paC with ⟨aC, a'C⟩; rcases pbC with ⟨bC, b'C⟩
    rcases fin2_eq_zero_or_one aR with rfl | rfl <;>
  rcases fin2_eq_zero_or_one bR with rfl | rfl <;>
  rcases fin2_eq_zero_or_one aC with rfl | rfl <;>
  rcases fin2_eq_zero_or_one bC with rfl | rfl
    · simp [walshPtN]
    · simp [walshPtN]
    · simp [walshPtN]
    · simp [walshPtN]
    · simp [walshPtN]
    · -- 0, 1, 0, 1
      simp only [Fin.isValue, true_and, ↓reduceIte]
      by_cases h : a'R = b'R ∧ a'R = a'C ∧ b'R = b'C
      · obtain ⟨h1, h2, h3⟩ := h
        have h4 : b'C = a'C := h3.symm.trans (h1.symm.trans h2)
        simp only [h1, h3]
        rw [Finset.sum_eq_single a'R]
        · simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
            and_self, ↓reduceIte, h1, h3, h4, Complex.star_def, Complex.conj_ofReal]
          push_cast; norm_num
        · intro k _ hk
          have hk' : b'C ≠ k := fun heq => hk (h1.trans (h3.trans heq)).symm
          simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
            zero_ne_one, one_ne_zero, false_and, hk', and_false, ↓reduceIte, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [h, ↓reduceIte]
        apply Finset.sum_eq_zero; intro k _
        simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, true_and,
          zero_ne_one, one_ne_zero, false_and, ↓reduceIte, star_ite_zero, ite_mul_ite_zero]
        split_ifs with h1
        · exfalso; exact h ⟨h1.1.2.trans h1.1.1.symm, h1.1.2.trans h1.2.2.symm, h1.1.1.trans h1.2.1.symm⟩
        · rfl
    · -- 0, 1, 1, 0
      simp only [Fin.isValue, zero_ne_one, one_ne_zero, false_and, and_false, ↓reduceIte, true_and]
      by_cases h : a'R = b'R ∧ a'C = b'C
      · obtain ⟨h1, h2⟩ := h
        simp only [h1, h2, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single a'R]
        · simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
            and_self, ↓reduceIte, zero_ne_one, one_ne_zero, false_and, h1, star_mul',
            walshSign_star, Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        · intro k _ hk
          have hk' : b'R ≠ k := fun heq => hk (h1.trans heq).symm
          simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, true_and,
            zero_ne_one, one_ne_zero, false_and, hk', and_false, ↓reduceIte, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [h, ↓reduceIte]
        apply Finset.sum_eq_zero; intro k _
        simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, true_and,
          zero_ne_one, one_ne_zero, false_and, ↓reduceIte, star_ite_zero, ite_mul_ite_zero]
        split_ifs with h1
        · exfalso; exact h ⟨h1.1.2.trans h1.1.1.symm, h1.2.symm⟩
        · rfl
    · simp [walshPtN]
    · simp [walshPtN]
    · -- 1, 0, 0, 1
      simp only [Fin.isValue, one_ne_zero, zero_ne_one, false_and, and_false, ↓reduceIte, true_and]
      by_cases h : a'R = b'R ∧ a'C = b'C
      · obtain ⟨h1, h2⟩ := h
        simp only [h1, h2, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single a'C]
        · simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue,
            and_self, ↓reduceIte, zero_ne_one, one_ne_zero, false_and, h2,
            Complex.star_def, Complex.conj_ofReal]
          rw [walshSign_comm b'C b'R]
          push_cast; ring
        · intro k _ hk
          have hk' : b'C ≠ k := fun heq => hk (h2.trans heq).symm
          simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, true_and,
            zero_ne_one, one_ne_zero, false_and, hk', and_false, ↓reduceIte, star_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [h, ↓reduceIte]
        apply Finset.sum_eq_zero; intro k _
        simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, true_and,
          zero_ne_one, one_ne_zero, false_and, ↓reduceIte, star_ite_zero, ite_mul_ite_zero]
        split_ifs with h1
        · exfalso; exact h ⟨h1.1.symm, h1.2.2.trans h1.2.1.symm⟩
        · rfl
    · -- 1, 0, 1, 0 (USES WALSH ORTHOGONALITY!)
      simp only [Fin.isValue, one_ne_zero, zero_ne_one, false_and, ↓reduceIte, true_and]
      by_cases h1 : b'R = a'R ∧ b'C = a'C
      · obtain ⟨hbR, hbC⟩ := h1
        have hterm : ∀ k : Fin 64,
            walshPtN k (finProdFinEquiv (0, b'R)) (finProdFinEquiv (1, a'R)) *
              star (walshPtN k (finProdFinEquiv (0, b'C)) (finProdFinEquiv (1, a'C))) =
            (1 / 576 : ℂ) * (walshSign k a'R * walshSign k a'C) := by
          intro k
          simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, zero_ne_one,
            one_ne_zero, false_and, ↓reduceIte, true_and, hbR, hbC, star_mul', walshSign_star,
            Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        simp_rw [hterm, ← Finset.mul_sum, walshSign_orth]
        by_cases heq : a'R = a'C
        · simp only [hbR, hbC, heq, and_self, ↓reduceIte]; norm_num
        · simp only [hbR, hbC, heq, and_false, ↓reduceIte, mul_zero]
      · have hne : ¬ (a'R = b'R ∧ a'R = a'C ∧ b'R = b'C) := by
          intro ⟨ha, hb, hc⟩; exact h1 ⟨ha.symm, (hb.symm.trans (ha.trans hc)).symm⟩
        simp only [hne, ↓reduceIte]
        apply Finset.sum_eq_zero; intro k _
        simp only [walshPtN, Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, zero_ne_one,
          one_ne_zero, false_and, ↓reduceIte, true_and, star_ite_zero, ite_mul_ite_zero, h1]
    · simp [walshPtN]
    · simp [walshPtN]
    · simp [walshPtN]
    · simp [walshPtN]
    · simp [walshPtN]
  rw [hM_sum 0, hM_sum 1, hN_sum]
  unfold walshChoiJ
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, walshSwapU_isHermitian]
  simp only [walshSwapU, walshDiagD, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.one_apply]
  change _ = (128 : ℂ) * ((4 : ℂ) / 9 *
      if paR.1 = 0 ∧ pbC.1 = 0 ∧ paC.1 = 0 ∧ pbR.1 = 0 then
        1 / 4096 * if finProdFinEquiv (paR.2, pbC.2) = finProdFinEquiv (paC.2, pbR.2) then 1 else 0
      else if paR.1 = 0 ∧ pbC.1 = 0 ∧ paC.1 = 1 ∧ pbR.1 = 1 then
        1 / 4096 * if paR.2 = pbR.2 ∧ pbC.2 = paC.2 then walshSign paR.2 pbC.2 else 0
      else if paR.1 = 1 ∧ pbC.1 = 1 ∧ paC.1 = 0 ∧ pbR.1 = 0 then
        1 / 4096 * if paR.2 = pbR.2 ∧ pbC.2 = paC.2 then walshSign paR.2 pbC.2 else 0
      else if paR.1 = 1 ∧ pbC.1 = 1 ∧ paC.1 = 1 ∧ pbR.1 = 1 then
        1 / 4096 * if finProdFinEquiv (paR.2, pbC.2) = finProdFinEquiv (paC.2, pbR.2) then 1 else 0
      else if paR.1 = 0 ∧ pbC.1 = 1 ∧ paC.1 = 0 ∧ pbR.1 = 1 then
        1 / 512 * if paR.2 = pbC.2 ∧ (paR.2, pbC.2) = (paC.2, pbR.2) then 1 else 0
      else if paR.1 = 1 ∧ pbC.1 = 0 ∧ paC.1 = 1 ∧ pbR.1 = 0 then
        1 / 512 * if paR.2 = pbC.2 ∧ (paR.2, pbC.2) = (paC.2, pbR.2) then 1 else 0
      else 0)
  rcases paR with ⟨aR, a'R⟩; rcases pbR with ⟨bR, b'R⟩
  rcases paC with ⟨aC, a'C⟩; rcases pbC with ⟨bC, b'C⟩
  have hprod_eq : finProdFinEquiv (a'R, b'C) = finProdFinEquiv (a'C, b'R) ↔ a'R = a'C ∧ b'C = b'R :=
    ⟨fun h => Prod.ext_iff.mp (finProdFinEquiv.injective h),
     fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  rcases fin2_eq_zero_or_one aR with rfl | rfl <;>
  rcases fin2_eq_zero_or_one bR with rfl | rfl <;>
  rcases fin2_eq_zero_or_one aC with rfl | rfl <;>
  rcases fin2_eq_zero_or_one bC with rfl | rfl <;>
    simp only [Fin.isValue, zero_ne_one, one_ne_zero,
      true_and, false_and, and_true, and_false,
      ↓reduceIte, add_zero, zero_add, mul_zero]
  · -- 0, 0, 0, 0
    by_cases h : a'R = a'C ∧ b'R = b'C
    · simp only [h.1, h.2, and_self, ↓reduceIte, mul_one]; ring
    · have hne : finProdFinEquiv (a'R, b'C) ≠ finProdFinEquiv (a'C, b'R) :=
        fun hp => h ⟨(hprod_eq.mp hp).1, (hprod_eq.mp hp).2.symm⟩
      simp only [h, hne, ↓reduceIte, mul_zero]
  · -- 0, 1, 0, 1
    by_cases h : a'R = b'R ∧ a'R = a'C ∧ b'R = b'C
    · have h4 : b'C = a'C := h.2.2.symm.trans (h.1.symm.trans h.2.1)
      simp only [h.1, h.2.2, h4, and_self, ↓reduceIte, mul_one]; ring
    · have hne : ¬ (a'R = b'C ∧ (a'R, b'C) = (a'C, b'R)) := by
        intro ⟨h1, h2⟩; obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h2
        exact h ⟨h1.trans hb, ha, hb.symm⟩
      simp only [h, hne, ↓reduceIte, mul_zero]
  · -- 0, 1, 1, 0
    by_cases h : a'R = b'R ∧ a'C = b'C
    · simp only [h.1, h.2, and_self, ↓reduceIte]; ring
    · have hne : ¬ (a'R = b'R ∧ b'C = a'C) := fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩
      simp only [h, hne, ↓reduceIte, mul_zero]
  · -- 1, 0, 0, 1
    by_cases h : a'R = b'R ∧ a'C = b'C
    · simp only [h.1, h.2, and_self, ↓reduceIte]; ring
    · have hne : ¬ (a'R = b'R ∧ b'C = a'C) := fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩
      simp only [h, hne, ↓reduceIte, mul_zero]
  · -- 1, 0, 1, 0
    by_cases h : a'R = b'R ∧ a'R = a'C ∧ b'R = b'C
    · have h4 : b'C = a'C := h.2.2.symm.trans (h.1.symm.trans h.2.1)
      simp only [h.1, h.2.2, h4, and_self, ↓reduceIte, mul_one]; ring
    · have hne : ¬ (a'R = b'C ∧ (a'R, b'C) = (a'C, b'R)) := by
        intro ⟨h1, h2⟩; obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h2
        exact h ⟨h1.trans hb, ha, hb.symm⟩
      simp only [h, hne, ↓reduceIte, mul_zero]
  · -- 1, 1, 1, 1
    by_cases h : a'R = a'C ∧ b'R = b'C
    · simp only [h.1, h.2, and_self, ↓reduceIte, mul_one]; ring
    · have hne : finProdFinEquiv (a'R, b'C) ≠ finProdFinEquiv (a'C, b'R) :=
        fun hp => h ⟨(hprod_eq.mp hp).1, (hprod_eq.mp hp).2.symm⟩
      simp only [h, hne, ↓reduceIte, mul_zero]

theorem walshP_isPPT : walshP.IsPPT :=
  isPPT_of_choiMatrix_partialTransposeB walshP walshP_pt walshP_pt_choi

theorem partialTransposeB_walshChoiJ_posSemidef :
    (QuantumChannel.partialTransposeB walshChoiJ).PosSemidef := by
  have heq : QuantumChannel.partialTransposeB walshChoiJ =
      ((1 / (128 : ℝ) : ℝ) : ℂ) • walshP_pt.choiMatrix := by
    rw [walshP_pt_choi, ← walshP_choi]
    ext r c; simp [QuantumChannel.partialTransposeB]
  rw [heq]
  exact posSemidef_smul_ofReal_nonneg (by norm_num) (choiMatrix_posSemidef walshP_pt)

/-! ### Part 5: Antidegradability of `erasure50Channel d` -/

theorem erasure50_isAntidegradable (d : ℕ) : (erasure50Channel d).IsAntidegradable := by
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_mul, hR]; push_cast; rfl
  let K0 : Matrix (Fin ((d + 1) * (d + 1))) (Fin d) ℂ :=
    Matrix.of fun r c =>
      let p := finProdFinEquiv.symm r
      if p.1 = c.castSucc ∧ p.2 = Fin.last d then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
  let K1 : Matrix (Fin ((d + 1) * (d + 1))) (Fin d) ℂ :=
    Matrix.of fun r c =>
      let p := finProdFinEquiv.symm r
      if p.1 = Fin.last d ∧ p.2 = c.castSucc then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
  let ℰ : QuantumChannel d ((d + 1) * (d + 1)) :=
    { numKraus := 2
      kraus := fun k => if k = 0 then K0 else K1
      trace_preserving := by
        simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero]
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        have hK0 : (∑ x : Fin ((d + 1) * (d + 1)), star (K0 x i) * K0 x j) =
            if i = j then (1 / 2 : ℂ) else 0 := by
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i.castSucc]
          · rw [Finset.sum_eq_single (Fin.last d)]
            · by_cases hij : i = j
              · subst hij
                simp only [K0, Matrix.of_apply, Equiv.symm_apply_apply, and_self, ↓reduceIte,
                  Complex.star_def, Complex.conj_ofReal, hsq]
              · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective d h)
                simp only [K0, Matrix.of_apply, Equiv.symm_apply_apply, hij, hne, false_and,
                  ↓reduceIte, mul_zero]
            · intro b _ hb
              simp only [K0, Matrix.of_apply, Equiv.symm_apply_apply, hb, and_false, ↓reduceIte,
                star_zero, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro a _ ha; apply Finset.sum_eq_zero; intro b _
            simp only [K0, Matrix.of_apply, Equiv.symm_apply_apply, ha, false_and, ↓reduceIte,
              star_zero, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hK1 : (∑ x : Fin ((d + 1) * (d + 1)), star (K1 x i) * K1 x j) =
            if i = j then (1 / 2 : ℂ) else 0 := by
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (Fin.last d)]
          · rw [Finset.sum_eq_single i.castSucc]
            · by_cases hij : i = j
              · subst hij
                simp only [K1, Matrix.of_apply, Equiv.symm_apply_apply, and_self, ↓reduceIte,
                  Complex.star_def, Complex.conj_ofReal, hsq]
              · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective d h)
                simp only [K1, Matrix.of_apply, Equiv.symm_apply_apply, hij, hne, and_false,
                  ↓reduceIte, mul_zero]
            · intro b _ hb
              simp only [K1, Matrix.of_apply, Equiv.symm_apply_apply, hb, and_false, ↓reduceIte,
                star_zero, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro a _ ha; apply Finset.sum_eq_zero; intro b _
            simp only [K1, Matrix.of_apply, Equiv.symm_apply_apply, ha, false_and, ↓reduceIte,
              star_zero, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hK0, hK1]
        by_cases hij : i = j
        · simp [hij]; ring
        · simp [hij] }
  have heras_adj : ∀ (X : Mat (d + 1)) (i j : Fin d),
      (erasure50Channel d).adjoint X i j =
        (1 / 2 : ℂ) * X i.castSucc j.castSucc +
        (1 / 2 : ℂ) * (if i = j then X (Fin.last d) (Fin.last d) else 0) := by
    intro X i j
    unfold QuantumChannel.adjoint erasure50Channel
    dsimp only
    rw [Matrix.sum_apply, Fin.sum_univ_castSucc]
    have hlast : ((erasure50Kraus d (Fin.last d))ᴴ * X * erasure50Kraus d (Fin.last d)) i j =
        (1 / 2 : ℂ) * X i.castSucc j.castSucc := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, erasure50Kraus, Fin.val_last,
        lt_self_iff_false, ↓reduceIte, Matrix.of_apply]
      rw [Finset.sum_eq_single j.castSucc]
      · rw [Finset.sum_eq_single i.castSucc]
        · simp only [Fin.val_castSucc, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          calc ↑(1 / Real.sqrt 2) * X i.castSucc j.castSucc * ↑(1 / Real.sqrt 2)
            = (↑(1 / Real.sqrt 2) * ↑(1 / Real.sqrt 2)) * X i.castSucc j.castSucc := by ring
            _ = (1 / 2 : ℂ) * X i.castSucc j.castSucc := by rw [hsq]
        · intro r _ hr
          have hne : r.val ≠ i.val := fun h => hr (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro s _ hs
        have hne : s.val ≠ j.val := fun h => hs (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hcast : (∑ k : Fin d, ((erasure50Kraus d k.castSucc)ᴴ * X * erasure50Kraus d k.castSucc) i j) =
        (1 / 2 : ℂ) * (if i = j then X (Fin.last d) (Fin.last d) else 0) := by
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, erasure50Kraus,
          Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Matrix.of_apply]
        rw [Finset.sum_eq_single (Fin.last d)]
        · rw [Finset.sum_eq_single (Fin.last d)]
          · by_cases hij : i = j
            · subst hij
              simp only [Fin.val_last, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
              calc ↑(1 / Real.sqrt 2) * X (Fin.last d) (Fin.last d) * ↑(1 / Real.sqrt 2)
                = (↑(1 / Real.sqrt 2) * ↑(1 / Real.sqrt 2)) * X (Fin.last d) (Fin.last d) := by ring
                _ = (1 / 2 : ℂ) * X (Fin.last d) (Fin.last d) := by rw [hsq]
            · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
              simp [hij, hne]
          · intro r _ hr
            have hne : r.val ≠ d := fun h => hr (Fin.ext h)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro s _ hs
          have hne : s.val ≠ d := fun h => hs (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k _ hk
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, erasure50Kraus,
          Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Matrix.of_apply]
        apply Finset.sum_eq_zero; intro s _
        have h0 : (∑ r : Fin (d + 1),
            star (if r.val = d ∧ i.val = k.val then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) * X r s) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have hne : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
            simp [hne]
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hcast, hlast, add_comm]
  have hℰ_adj : ∀ (M : Mat ((d + 1) * (d + 1))) (i j : Fin d),
      ℰ.adjoint M i j =
        (1 / 2 : ℂ) * M (finProdFinEquiv (i.castSucc, Fin.last d))
                        (finProdFinEquiv (j.castSucc, Fin.last d)) +
        (1 / 2 : ℂ) * M (finProdFinEquiv (Fin.last d, i.castSucc))
                        (finProdFinEquiv (Fin.last d, j.castSucc)) := by
    intro M i j
    simp only [ℰ, QuantumChannel.adjoint, Matrix.sum_apply, Fin.sum_univ_two, ↓reduceIte,
      Fin.isValue, one_ne_zero, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have h0 : (∑ y, (∑ x, star (K0 x i) * M x y) * K0 y j) =
        (1 / 2 : ℂ) * M (finProdFinEquiv (i.castSucc, Fin.last d))
                        (finProdFinEquiv (j.castSucc, Fin.last d)) := by
      rw [Finset.sum_eq_single (finProdFinEquiv (j.castSucc, Fin.last d))]
      · rw [Finset.sum_eq_single (finProdFinEquiv (i.castSucc, Fin.last d))]
        · simp only [K0, Matrix.of_apply, Equiv.symm_apply_apply, and_self, ↓reduceIte,
            Complex.star_def, Complex.conj_ofReal]
          calc ↑(1 / Real.sqrt 2) * M _ _ * ↑(1 / Real.sqrt 2)
            = (↑(1 / Real.sqrt 2) * ↑(1 / Real.sqrt 2)) * M _ _ := by ring
            _ = (1 / 2 : ℂ) * M _ _ := by rw [hsq]
        · intro x _ hx
          have hne : ¬ ((finProdFinEquiv.symm x).1 = i.castSucc ∧ (finProdFinEquiv.symm x).2 = Fin.last d) := by
            intro ⟨h1, h2⟩
            exact hx (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext h1 h2))
          simp only [K0, Matrix.of_apply, hne, ↓reduceIte, star_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy
        have hne : ¬ ((finProdFinEquiv.symm y).1 = j.castSucc ∧ (finProdFinEquiv.symm y).2 = Fin.last d) := by
          intro ⟨h1, h2⟩
          exact hy (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext h1 h2))
        simp only [K0, Matrix.of_apply, hne, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h1 : (∑ y, (∑ x, star (K1 x i) * M x y) * K1 y j) =
        (1 / 2 : ℂ) * M (finProdFinEquiv (Fin.last d, i.castSucc))
                        (finProdFinEquiv (Fin.last d, j.castSucc)) := by
      rw [Finset.sum_eq_single (finProdFinEquiv (Fin.last d, j.castSucc))]
      · rw [Finset.sum_eq_single (finProdFinEquiv (Fin.last d, i.castSucc))]
        · simp only [K1, Matrix.of_apply, Equiv.symm_apply_apply, and_self, ↓reduceIte,
            Complex.star_def, Complex.conj_ofReal]
          calc ↑(1 / Real.sqrt 2) * M _ _ * ↑(1 / Real.sqrt 2)
            = (↑(1 / Real.sqrt 2) * ↑(1 / Real.sqrt 2)) * M _ _ := by ring
            _ = (1 / 2 : ℂ) * M _ _ := by rw [hsq]
        · intro x _ hx
          have hne : ¬ ((finProdFinEquiv.symm x).1 = Fin.last d ∧ (finProdFinEquiv.symm x).2 = i.castSucc) := by
            intro ⟨h1, h2⟩
            exact hx (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext h1 h2))
          simp only [K1, Matrix.of_apply, hne, ↓reduceIte, star_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy
        have hne : ¬ ((finProdFinEquiv.symm y).1 = Fin.last d ∧ (finProdFinEquiv.symm y).2 = j.castSucc) := by
          intro ⟨h1, h2⟩
          exact hy (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext h1 h2))
        simp only [K1, Matrix.of_apply, hne, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h0, h1]
  refine ⟨ℰ, fun X => ?_, fun Y => ?_⟩
  · ext i j
    rw [hℰ_adj, heras_adj]
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective d h)
      simp [hij, hne]
  · ext i j
    rw [hℰ_adj, heras_adj]
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij; simp; ring
    · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective d h)
      simp [hij, hne]

/-! ### Part 6: Single-Use Encoder `walshEnc`, Decoder `walshDec`, & Coded Ratio `763 / 1296` -/

/-- Encoder `ℰ : M_2 → M_{(2*64)*64}` sending logical qubit `|a⟩ ↦ |a⟩_A ⊗ (1/8) ∑_s |s⟩_{A'} |s⟩_S`. -/
noncomputable def walshEnc : QuantumChannel 2 ((2 * 64) * 64) where
  numKraus := 1
  kraus _ := Matrix.of fun r a =>
    let pr := finProdFinEquiv.symm r
    let pa := finProdFinEquiv.symm pr.1
    if pa.1 = a ∧ pa.2 = pr.2 then ((1 / 8 : ℝ) : ℂ) else 0
  trace_preserving := by
    simp only [Fin.sum_univ_one]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have hterm : ∀ x : Fin (2 * 64),
        (∑ s : Fin 64,
          star (if (finProdFinEquiv.symm x).1 = a ∧ (finProdFinEquiv.symm x).2 = s then ((1 / 8 : ℝ) : ℂ) else 0) *
            if (finProdFinEquiv.symm x).1 = b ∧ (finProdFinEquiv.symm x).2 = s then ((1 / 8 : ℝ) : ℂ) else 0) =
        if (finProdFinEquiv.symm x).1 = a ∧ (finProdFinEquiv.symm x).1 = b then (1 / 64 : ℂ) else 0 := by
      intro x
      rw [Finset.sum_eq_single (finProdFinEquiv.symm x).2]
      · simp only [and_true, star_ite_zero, ite_mul_ite_zero]
        rw [Complex.star_def, Complex.conj_ofReal]
        have hval : ((1 / 8 : ℝ) : ℂ) * ((1 / 8 : ℝ) : ℂ) = (1 / 64 : ℂ) := by push_cast; norm_num
        rw [hval]
      · intro s _ hs; simp [Ne.symm hs]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hterm]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hab, ↓reduceIte]
      apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
      split_ifs with h
      · exfalso; exact hab (h.1.symm.trans h.2)
      · rfl

/-- Decoder Branch 0 (`I - D`, `s ≠ b'`): controlled Walsh swap `U_W` on `b = 1` + trace out shields.
Outputs into `(flag = 0, bit = b)` (indices `0, 1 : Fin 6`). -/
def walshDecB0 (i j : Fin 64) : Matrix (Fin 6) (Fin ((2 * 64) * (64 + 1))) ℂ :=
  if i = j then 0
  else Matrix.of fun out inp =>
    let pinp := finProdFinEquiv.symm inp
    let pb := finProdFinEquiv.symm pinp.1
    if out = 0 ∧ pb.1 = 0 ∧ pb.2 = j ∧ pinp.2 = i.castSucc then 1
    else if out = 1 ∧ pb.1 = 1 ∧ pb.2 = i ∧ pinp.2 = j.castSucc then walshSign i j
    else 0

/-- Decoder Branch 1 (`D`, `s = b'`): replacement with fixed flag `|2⟩` (flag 1, bit 0). -/
def walshDecB1 (b : Fin 2) (i : Fin 64) : Matrix (Fin 6) (Fin ((2 * 64) * (64 + 1))) ℂ :=
  Matrix.of fun out inp =>
    let pinp := finProdFinEquiv.symm inp
    let pb := finProdFinEquiv.symm pinp.1
    if out = 2 ∧ pb.1 = b ∧ pb.2 = i ∧ pinp.2 = i.castSucc then 1 else 0

/-- Decoder Branch 2 (erased, `s = 64`): dephase key `b` into `|4⟩, |5⟩` (flag 2, bit `b`). -/
def walshDecB2 (b : Fin 2) (i : Fin 64) : Matrix (Fin 6) (Fin ((2 * 64) * (64 + 1))) ℂ :=
  Matrix.of fun out inp =>
    let pinp := finProdFinEquiv.symm inp
    let pb := finProdFinEquiv.symm pinp.1
    if out = (if b = 0 then (4 : Fin 6) else 5) ∧ pb.1 = b ∧ pb.2 = i ∧ pinp.2 = Fin.last 64 then 1
    else 0

/-- Complete decoder `𝒟 : M_{(2*64)*65} → M_6` keeping all 3 branch flags. -/
def walshDec : QuantumChannel ((2 * 64) * (64 + 1)) 6 where
  numKraus := 64 * 64 + (2 * 64 + 2 * 64)
  kraus idx :=
    match finSumFinEquiv.symm idx with
    | Sum.inl p => let q := finProdFinEquiv.symm p; walshDecB0 q.1 q.2
    | Sum.inr r =>
      match finSumFinEquiv.symm r with
      | Sum.inl p => let q := finProdFinEquiv.symm p; walshDecB1 q.1 q.2
      | Sum.inr p => let q := finProdFinEquiv.symm p; walshDecB2 q.1 q.2
  trace_preserving := by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    ext r c
    set pr := finProdFinEquiv.symm r
    set pc := finProdFinEquiv.symm c
    set pbr := finProdFinEquiv.symm pr.1
    set pbc := finProdFinEquiv.symm pc.1
    have hrc_iff : r = c ↔ pbr.1 = pbc.1 ∧ pbr.2 = pbc.2 ∧ pr.2 = pc.2 :=
      ⟨fun h => by subst h; exact ⟨rfl, rfl, rfl⟩,
       fun ⟨h1, h2, h3⟩ => finProdFinEquiv.symm.injective
         (Prod.ext (finProdFinEquiv.symm.injective (Prod.ext h1 h2)) h3)⟩
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    have hB0 : (∑ i : Fin 64, ∑ j : Fin 64, ∑ out : Fin 6,
        star (walshDecB0 i j out r) * walshDecB0 i j out c) =
        if r = c ∧ pr.2 ≠ Fin.last 64 ∧ pr.2.val ≠ pbr.2.val then 1 else 0 := by
      have hterm : ∀ i j : Fin 64,
          (∑ out : Fin 6, star (walshDecB0 i j out r) * walshDecB0 i j out c) =
          if i ≠ j then
            (if pbr.1 = 0 ∧ pbc.1 = 0 ∧ pbr.2 = j ∧ pbc.2 = j ∧ pr.2 = i.castSucc ∧ pc.2 = i.castSucc then 1 else 0) +
            (if pbr.1 = 1 ∧ pbc.1 = 1 ∧ pbr.2 = i ∧ pbc.2 = i ∧ pr.2 = j.castSucc ∧ pc.2 = j.castSucc then 1 else 0)
          else 0 := by
        intro i j
        by_cases hij : i = j
        · simp [walshDecB0, hij]
        · have hij' : i ≠ j := hij
          simp only [walshDecB0, hij, eq_true hij', ↓reduceIte, Fin.sum_univ_six,
            Matrix.of_apply, Fin.isValue]
          have h2 : (2 : Fin 6) ≠ 0 ∧ (2 : Fin 6) ≠ 1 := by decide
          have h3 : (3 : Fin 6) ≠ 0 ∧ (3 : Fin 6) ≠ 1 := by decide
          have h4 : (4 : Fin 6) ≠ 0 ∧ (4 : Fin 6) ≠ 1 := by decide
          have h5 : (5 : Fin 6) ≠ 0 ∧ (5 : Fin 6) ≠ 1 := by decide
          have h01 : (0 : Fin 6) ≠ 1 ∧ (1 : Fin 6) ≠ 0 := by decide
          simp only [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h01.1, h01.2,
            false_and, ↓reduceIte, star_zero, mul_zero, add_zero, true_and,
            star_ite_zero, ite_mul_ite_zero]
          apply congrArg₂ (· + ·)
          · have hiff : ((pbr.1 = 0 ∧ pbr.2 = j ∧ pr.2 = i.castSucc) ∧
                (pbc.1 = 0 ∧ pbc.2 = j ∧ pc.2 = i.castSucc)) ↔
                (pbr.1 = 0 ∧ pbc.1 = 0 ∧ pbr.2 = j ∧ pbc.2 = j ∧ pr.2 = i.castSucc ∧ pc.2 = i.castSucc) := by tauto
            change (if (pbr.1 = 0 ∧ pbr.2 = j ∧ pr.2 = i.castSucc) ∧
                (pbc.1 = 0 ∧ pbc.2 = j ∧ pc.2 = i.castSucc) then star (1 : ℂ) * 1 else 0) = _
            simp only [hiff, star_one, one_mul]
          · have hiff : ((pbr.1 = 1 ∧ pbr.2 = i ∧ pr.2 = j.castSucc) ∧
                (pbc.1 = 1 ∧ pbc.2 = i ∧ pc.2 = j.castSucc)) ↔
                (pbr.1 = 1 ∧ pbc.1 = 1 ∧ pbr.2 = i ∧ pbc.2 = i ∧ pr.2 = j.castSucc ∧ pc.2 = j.castSucc) := by tauto
            change (if (pbr.1 = 1 ∧ pbr.2 = i ∧ pr.2 = j.castSucc) ∧
                (pbc.1 = 1 ∧ pbc.2 = i ∧ pc.2 = j.castSucc) then star (walshSign i j) * walshSign i j else 0) = _
            simp only [hiff, walshSign_star, walshSign_mul_self]
      simp_rw [hterm]
      by_cases hcond : r = c ∧ pr.2 ≠ Fin.last 64 ∧ pr.2.val ≠ pbr.2.val
      · obtain ⟨rfl, hne_last, hne_val⟩ := hcond
        simp only [hne_last, hne_val, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hlt : pr.2.val < 64 := by
          have := pr.2.isLt
          have hne64 : pr.2.val ≠ 64 := fun h => hne_last (Fin.ext h)
          omega
        let s : Fin 64 := ⟨pr.2.val, hlt⟩
        have hs_eq : pr.2 = s.castSucc := Fin.ext rfl
        have hs_ne : s ≠ pbr.2 := fun h => hne_val (congrArg Fin.val h)
        have hpc_eq : pc = pr := rfl
        have hpbc_eq : pbc = pbr := rfl
        rw [hpc_eq, hpbc_eq]
        rcases fin2_eq_zero_or_one pbr.1 with h0 | h1
        · rw [Finset.sum_eq_single s]
          · rw [Finset.sum_eq_single pbr.2]
            · simp only [h0, hs_eq, eq_true hs_ne, and_self, ↓reduceIte, Fin.isValue,
                zero_ne_one, false_and, add_zero]
            · intro j _ hj
              simp only [h0, Fin.isValue, zero_ne_one, false_and, ↓reduceIte, add_zero,
                Ne.symm hj, and_false, ite_self]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro i _ hi
            apply Finset.sum_eq_zero; intro j _
            have hne : pr.2 ≠ i.castSucc := fun h => hi (Fin.castSucc_injective 64 (hs_eq.symm.trans h)).symm
            simp only [h0, hne, Fin.isValue, zero_ne_one, false_and, and_false, ↓reduceIte,
              add_zero, ite_self]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_single pbr.2]
          · rw [Finset.sum_eq_single s]
            · simp only [h1, hs_eq, eq_true (Ne.symm hs_ne), and_self, ↓reduceIte, Fin.isValue,
                one_ne_zero, false_and, zero_add]
            · intro j _ hj
              have hne : pr.2 ≠ j.castSucc := fun h => hj (Fin.castSucc_injective 64 (hs_eq.symm.trans h)).symm
              simp only [h1, hne, Fin.isValue, one_ne_zero, false_and, and_false, ↓reduceIte,
                zero_add, ite_self]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro i _ hi; apply Finset.sum_eq_zero; intro j _
            simp only [h1, Fin.isValue, one_ne_zero, false_and, ↓reduceIte, zero_add,
              Ne.symm hi, and_false, ite_self]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hcond, ↓reduceIte]
        apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
        by_cases hij : i = j
        · simp only [hij, ne_eq, not_true_eq_false, ↓reduceIte]
        · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
          have h1 : (if pbr.1 = 0 ∧ pbc.1 = 0 ∧ pbr.2 = j ∧ pbc.2 = j ∧ pr.2 = i.castSucc ∧ pc.2 = i.castSucc
              then (1 : ℂ) else 0) = 0 := by
            by_cases h : pbr.1 = 0 ∧ pbc.1 = 0 ∧ pbr.2 = j ∧ pbc.2 = j ∧ pr.2 = i.castSucc ∧ pc.2 = i.castSucc
            · exfalso
              have hrc : r = c := hrc_iff.mpr ⟨h.1.trans h.2.1.symm, h.2.2.1.trans h.2.2.2.1.symm,
                h.2.2.2.2.1.trans h.2.2.2.2.2.symm⟩
              have hne_last : pr.2 ≠ Fin.last 64 := by rw [h.2.2.2.2.1]; exact Fin.castSucc_ne_last i
              have hne_val : pr.2.val ≠ pbr.2.val := by
                rw [h.2.2.2.2.1, h.2.2.1]; exact fun hv => hij (Fin.ext hv)
              exact hcond ⟨hrc, hne_last, hne_val⟩
            · simp only [h, ↓reduceIte]
          have h2 : (if pbr.1 = 1 ∧ pbc.1 = 1 ∧ pbr.2 = i ∧ pbc.2 = i ∧ pr.2 = j.castSucc ∧ pc.2 = j.castSucc
              then (1 : ℂ) else 0) = 0 := by
            by_cases h : pbr.1 = 1 ∧ pbc.1 = 1 ∧ pbr.2 = i ∧ pbc.2 = i ∧ pr.2 = j.castSucc ∧ pc.2 = j.castSucc
            · exfalso
              have hrc : r = c := hrc_iff.mpr ⟨h.1.trans h.2.1.symm, h.2.2.1.trans h.2.2.2.1.symm,
                h.2.2.2.2.1.trans h.2.2.2.2.2.symm⟩
              have hne_last : pr.2 ≠ Fin.last 64 := by rw [h.2.2.2.2.1]; exact Fin.castSucc_ne_last j
              have hne_val : pr.2.val ≠ pbr.2.val := by
                rw [h.2.2.2.2.1, h.2.2.1]; exact fun hv => hij (Fin.ext hv).symm
              exact hcond ⟨hrc, hne_last, hne_val⟩
            · simp only [h, ↓reduceIte]
          rw [h1, h2, add_zero]
    have hB1 : (∑ b : Fin 2, ∑ i : Fin 64, ∑ out : Fin 6,
        star (walshDecB1 b i out r) * walshDecB1 b i out c) =
        if r = c ∧ pr.2 = pbr.2.castSucc then 1 else 0 := by
      have hterm : ∀ (b : Fin 2) (i : Fin 64),
          (∑ out : Fin 6, star (walshDecB1 b i out r) * walshDecB1 b i out c) =
          if pbr.1 = b ∧ pbc.1 = b ∧ pbr.2 = i ∧ pbc.2 = i ∧ pr.2 = i.castSucc ∧ pc.2 = i.castSucc then 1 else 0 := by
        intro b i
        rw [Finset.sum_eq_single (2 : Fin 6)]
        · simp only [walshDecB1, Matrix.of_apply, true_and, star_ite_zero, ite_mul_ite_zero]
          have hiff : ((pbr.1 = b ∧ pbr.2 = i ∧ pr.2 = i.castSucc) ∧
              (pbc.1 = b ∧ pbc.2 = i ∧ pc.2 = i.castSucc)) ↔
              (pbr.1 = b ∧ pbc.1 = b ∧ pbr.2 = i ∧ pbc.2 = i ∧ pr.2 = i.castSucc ∧ pc.2 = i.castSucc) := by tauto
          change (if (pbr.1 = b ∧ pbr.2 = i ∧ pr.2 = i.castSucc) ∧
              (pbc.1 = b ∧ pbc.2 = i ∧ pc.2 = i.castSucc) then star (1 : ℂ) * 1 else 0) = _
          simp only [hiff, star_one, one_mul]
        · intro out _ hout; simp [walshDecB1, hout]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hterm]
      by_cases hcond : r = c ∧ pr.2 = pbr.2.castSucc
      · obtain ⟨rfl, hcast⟩ := hcond
        simp only [hcast, and_self, ↓reduceIte]
        have hpc_eq : pc = pr := rfl
        have hpbc_eq : pbc = pbr := rfl
        rw [hpc_eq, hpbc_eq]
        rw [Finset.sum_eq_single pbr.1]
        · rw [Finset.sum_eq_single pbr.2]
          · simp only [hcast, and_self, ↓reduceIte]
          · intro i _ hi; simp only [Ne.symm hi, false_and, and_false, ↓reduceIte]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b _ hb; apply Finset.sum_eq_zero; intro i _
          simp only [Ne.symm hb, false_and, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hcond, ↓reduceIte]
        apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro i _
        split_ifs with h
        · exfalso
          exact hcond ⟨hrc_iff.mpr ⟨h.1.trans h.2.1.symm, h.2.2.1.trans h.2.2.2.1.symm,
            h.2.2.2.2.1.trans h.2.2.2.2.2.symm⟩, by rw [h.2.2.2.2.1, h.2.2.1]⟩
        · rfl
    have hB2 : (∑ b : Fin 2, ∑ i : Fin 64, ∑ out : Fin 6,
        star (walshDecB2 b i out r) * walshDecB2 b i out c) =
        if r = c ∧ pr.2 = Fin.last 64 then 1 else 0 := by
      have hterm : ∀ (b : Fin 2) (i : Fin 64),
          (∑ out : Fin 6, star (walshDecB2 b i out r) * walshDecB2 b i out c) =
          if pbr.1 = b ∧ pbc.1 = b ∧ pbr.2 = i ∧ pbc.2 = i ∧ pr.2 = Fin.last 64 ∧ pc.2 = Fin.last 64 then 1 else 0 := by
        intro b i
        rw [Finset.sum_eq_single (if b = 0 then (4 : Fin 6) else 5)]
        · simp only [walshDecB2, Matrix.of_apply, true_and, star_ite_zero, ite_mul_ite_zero]
          have hiff : ((pbr.1 = b ∧ pbr.2 = i ∧ pr.2 = Fin.last 64) ∧
              (pbc.1 = b ∧ pbc.2 = i ∧ pc.2 = Fin.last 64)) ↔
              (pbr.1 = b ∧ pbc.1 = b ∧ pbr.2 = i ∧ pbc.2 = i ∧ pr.2 = Fin.last 64 ∧ pc.2 = Fin.last 64) := by tauto
          change (if (pbr.1 = b ∧ pbr.2 = i ∧ pr.2 = Fin.last 64) ∧
              (pbc.1 = b ∧ pbc.2 = i ∧ pc.2 = Fin.last 64) then star (1 : ℂ) * 1 else 0) = _
          simp only [hiff, star_one, one_mul]
        · intro out _ hout; simp [walshDecB2, hout]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hterm]
      by_cases hcond : r = c ∧ pr.2 = Fin.last 64
      · obtain ⟨rfl, hlast⟩ := hcond
        simp only [hlast, and_self, ↓reduceIte]
        have hpc_eq : pc = pr := rfl
        have hpbc_eq : pbc = pbr := rfl
        rw [hpc_eq, hpbc_eq]
        rw [Finset.sum_eq_single pbr.1]
        · rw [Finset.sum_eq_single pbr.2]
          · simp only [hlast, and_self, ↓reduceIte]
          · intro i _ hi; simp only [Ne.symm hi, false_and, and_false, ↓reduceIte]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b _ hb; apply Finset.sum_eq_zero; intro i _
          simp only [Ne.symm hb, false_and, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hcond, ↓reduceIte]
        apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro i _
        split_ifs with h
        · exfalso
          exact hcond ⟨hrc_iff.mpr ⟨h.1.trans h.2.1.symm, h.2.2.1.trans h.2.2.2.1.symm,
            h.2.2.2.2.1.trans h.2.2.2.2.2.symm⟩, h.2.2.2.2.1⟩
        · rfl
    rw [hB0, hB1, hB2]
    by_cases hrc : r = c
    · subst hrc
      by_cases hlast : pr.2 = Fin.last 64
      · have hne_c : Fin.last 64 ≠ pbr.2.castSucc := (Fin.castSucc_ne_last _).symm
        simp only [hlast, hne_c, ne_eq, not_true_eq_false, false_and, and_false, and_true,
          ↓reduceIte, zero_add]
      · by_cases hdiag : pr.2.val = pbr.2.val
        · have hcast : pr.2 = pbr.2.castSucc := Fin.ext hdiag
          simp only [hcast, Fin.val_castSucc, Fin.castSucc_ne_last, ne_eq, not_true_eq_false,
            not_false_eq_true, and_false, and_true, ↓reduceIte, add_zero, zero_add]
        · have hne_c : pr.2 ≠ pbr.2.castSucc := fun h => hdiag (congrArg Fin.val h)
          simp only [hlast, hdiag, hne_c, ne_eq, not_false_eq_true,
            and_false, and_true, ↓reduceIte, add_zero]
    · simp only [hrc, false_and, ↓reduceIte, add_zero]

/-- The composite single-use superactivation coded channel `𝒞 : M_2 → M_6`. -/
noncomputable def superactCodedChannel : QuantumChannel 2 6 :=
  walshDec.comp ((walshP.tensor (erasure50Channel 64)).comp walshEnc)

theorem erasure50_apply_single (d : ℕ) (i j : Fin d) (r s : Fin (d + 1)) :
    (erasure50Channel d).apply (Matrix.single i j (1 : ℂ)) r s =
      (if r = i.castSucc ∧ s = j.castSucc then (1 / 2 : ℂ) else 0) +
      (if i = j ∧ r = Fin.last d ∧ s = Fin.last d then (1 / 2 : ℂ) else 0) := by
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_mul, hR]; push_cast; rfl
  unfold QuantumChannel.apply erasure50Channel
  dsimp only
  rw [Matrix.sum_apply, Fin.sum_univ_castSucc]
  have hsingle : ∀ (K : Matrix (Fin (d + 1)) (Fin d) ℂ),
      (K * Matrix.single i j (1 : ℂ) * Kᴴ) r s = K r i * star (K s j) := by
    intro K; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [Matrix.single]
      · intro x _ hx; simp [Matrix.single, Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy
      have h0 : (∑ x : Fin d, K r x * Matrix.single i j (1 : ℂ) x y) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Matrix.single, Ne.symm hy]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hsingle]
  have hlast : erasure50Kraus d (Fin.last d) r i * star (erasure50Kraus d (Fin.last d) s j) =
      if r = i.castSucc ∧ s = j.castSucc then (1 / 2 : ℂ) else 0 := by
    simp only [erasure50Kraus, Fin.val_last, lt_self_iff_false, ↓reduceIte, Matrix.of_apply]
    have hr_iff : r.val = i.val ↔ r = i.castSucc := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have hs_iff : s.val = j.val ↔ s = j.castSucc := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [hr_iff, hs_iff, star_ite_zero, ite_mul_ite_zero]
    rw [Complex.star_def, Complex.conj_ofReal, hsq]
  have hcast : (∑ k : Fin d, erasure50Kraus d k.castSucc r i * star (erasure50Kraus d k.castSucc s j)) =
      if i = j ∧ r = Fin.last d ∧ s = Fin.last d then (1 / 2 : ℂ) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp only [erasure50Kraus, Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Matrix.of_apply]
      have hr_iff : r.val = d ↔ r = Fin.last d := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have hs_iff : s.val = d ↔ s = Fin.last d := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have hij_iff : j.val = i.val ↔ i = j := ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
      simp only [hr_iff, hs_iff, hij_iff, and_true, star_ite_zero, ite_mul_ite_zero]
      have hiff : (r = Fin.last d ∧ (s = Fin.last d ∧ i = j)) ↔ (i = j ∧ r = Fin.last d ∧ s = Fin.last d) := by tauto
      simp only [hiff, Complex.star_def, Complex.conj_ofReal, hsq]
    · intro k _ hk
      simp only [erasure50Kraus, Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Matrix.of_apply]
      have hne : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hcast, hlast, add_comm]

theorem walshEnc_apply_single (aR aC : Fin 2) :
    walshEnc.apply (Matrix.single aR aC (1 : ℂ)) =
      ((1 / 64 : ℂ)) • ∑ sR : Fin 64, ∑ sC : Fin 64,
        kronMat (Matrix.single (finProdFinEquiv (aR, sR)) (finProdFinEquiv (aC, sC)) (1 : ℂ))
                (Matrix.single sR sC (1 : ℂ)) := by
  have henc1 : walshEnc.apply (Matrix.single aR aC (1 : ℂ)) =
      walshEnc.kraus ⟨0, by decide⟩ * Matrix.single aR aC (1 : ℂ) * (walshEnc.kraus ⟨0, by decide⟩)ᴴ := by
    unfold QuantumChannel.apply walshEnc; simp
  rw [henc1]
  ext x y
  set px := finProdFinEquiv.symm x
  set py := finProdFinEquiv.symm y
  set pax := finProdFinEquiv.symm px.1
  set pay := finProdFinEquiv.symm py.1
  simp only [walshEnc, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, kronMat, kronRect, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  have hlhs : (∑ j : Fin 2, (∑ i : Fin 2,
      (if pax.1 = i ∧ pax.2 = px.2 then ((1 / 8 : ℝ) : ℂ) else 0) *
        Matrix.single aR aC (1 : ℂ) i j) *
      star (if pay.1 = j ∧ pay.2 = py.2 then ((1 / 8 : ℝ) : ℂ) else 0)) =
      if pax.1 = aR ∧ pax.2 = px.2 ∧ pay.1 = aC ∧ pay.2 = py.2 then (1 / 64 : ℂ) else 0 := by
    rw [Finset.sum_eq_single aC]
    · rw [Finset.sum_eq_single aR]
      · simp only [Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, mul_one,
          star_ite_zero, ite_mul_ite_zero]
        have hiff : ((pax.1 = aR ∧ pax.2 = px.2) ∧ (pay.1 = aC ∧ pay.2 = py.2)) ↔
            (pax.1 = aR ∧ pax.2 = px.2 ∧ pay.1 = aC ∧ pay.2 = py.2) := by tauto
        have hval : ((1 / 8 : ℝ) : ℂ) * star ((1 / 8 : ℝ) : ℂ) = (1 / 64 : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]; push_cast; norm_num
        simp only [hiff, hval]
      · intro i _ hi; simp only [Matrix.single, Matrix.of_apply, Ne.symm hi, false_and, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hj
      have h0 : (∑ i : Fin 2, (if pax.1 = i ∧ pax.2 = px.2 then ((1 / 8 : ℝ) : ℂ) else 0) *
          Matrix.single aR aC (1 : ℂ) i j) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          simp only [Matrix.single, Matrix.of_apply, Ne.symm hj, and_false, ↓reduceIte, mul_zero]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrhs : (∑ sR : Fin 64, ∑ sC : Fin 64,
      Matrix.single (finProdFinEquiv (aR, sR)) (finProdFinEquiv (aC, sC)) (1 : ℂ) px.1 py.1 *
        Matrix.single sR sC (1 : ℂ) px.2 py.2) =
      if pax.1 = aR ∧ pax.2 = px.2 ∧ pay.1 = aC ∧ pay.2 = py.2 then 1 else 0 := by
    rw [Finset.sum_eq_single px.2]
    · rw [Finset.sum_eq_single py.2]
      · have hx_iff : finProdFinEquiv (aR, px.2) = px.1 ↔ pax.1 = aR ∧ pax.2 = px.2 := by
          constructor
          · intro h; have := congrArg finProdFinEquiv.symm h
            rw [Equiv.symm_apply_apply] at this
            exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩
          · intro ⟨h1, h2⟩
            apply finProdFinEquiv.symm.injective
            rw [Equiv.symm_apply_apply]
            exact Prod.ext h1.symm h2.symm
        have hy_iff : finProdFinEquiv (aC, py.2) = py.1 ↔ pay.1 = aC ∧ pay.2 = py.2 := by
          constructor
          · intro h; have := congrArg finProdFinEquiv.symm h
            rw [Equiv.symm_apply_apply] at this
            exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩
          · intro ⟨h1, h2⟩
            apply finProdFinEquiv.symm.injective
            rw [Equiv.symm_apply_apply]
            exact Prod.ext h1.symm h2.symm
        simp only [Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, mul_one, hx_iff, hy_iff]
        have hiff : ((pax.1 = aR ∧ pax.2 = px.2) ∧ (pay.1 = aC ∧ pay.2 = py.2)) ↔
            (pax.1 = aR ∧ pax.2 = px.2 ∧ pay.1 = aC ∧ pay.2 = py.2) := by tauto
        simp only [hiff]
      · intro sC _ hsC; simp only [Matrix.single, Matrix.of_apply, hsC, and_false, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro sR _ hsR; apply Finset.sum_eq_zero; intro sC _
      simp only [Matrix.single, Matrix.of_apply, hsR, false_and, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlhs, hrhs]
  split_ifs <;> simp

noncomputable def superactMid (aR aC : Fin 2) : Mat ((2 * 64) * (64 + 1)) :=
  (walshP.tensor (erasure50Channel 64)).apply (walshEnc.apply (Matrix.single aR aC (1 : ℂ)))

theorem superactMid_entry (aR aC : Fin 2) (bR bC : Fin 2) (b'R b'C : Fin 64) (sR sC : Fin (64 + 1)) :
    superactMid aR aC (finProdFinEquiv (finProdFinEquiv (bR, b'R), sR))
          (finProdFinEquiv (finProdFinEquiv (bC, b'C), sC)) =
    (1 / 64 : ℂ) * ∑ uR : Fin 64, ∑ uC : Fin 64,
      ((128 : ℂ) * walshChoiJ
        (finProdFinEquiv (finProdFinEquiv (aR, uR), finProdFinEquiv (bR, b'R)))
        (finProdFinEquiv (finProdFinEquiv (aC, uC), finProdFinEquiv (bC, b'C)))) *
      ((if sR = uR.castSucc ∧ sC = uC.castSucc then (1 / 2 : ℂ) else 0) +
       (if uR = uC ∧ sR = Fin.last 64 ∧ sC = Fin.last 64 then (1 / 2 : ℂ) else 0)) := by
  dsimp only [superactMid]
  rw [walshEnc_apply_single, QuantumChannel.apply_smul]
  have happly_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Mat ((2 * 64) * 64)),
      (walshP.tensor (erasure50Channel 64)).apply (∑ x ∈ s, f x) =
        ∑ x ∈ s, (walshP.tensor (erasure50Channel 64)).apply (f x) := by
    intro ι s f
    induction s using Finset.cons_induction with
    | empty => simp [QuantumChannel.apply]
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, QuantumChannel.apply_add, ih]
  have happly_double :
      (walshP.tensor (erasure50Channel 64)).apply
        (∑ uR : Fin 64, ∑ uC : Fin 64,
          kronMat (Matrix.single (finProdFinEquiv (aR, uR)) (finProdFinEquiv (aC, uC)) (1 : ℂ))
                  (Matrix.single uR uC (1 : ℂ))) =
      ∑ uR : Fin 64, ∑ uC : Fin 64,
        kronMat (walshP.apply (Matrix.single (finProdFinEquiv (aR, uR)) (finProdFinEquiv (aC, uC)) (1 : ℂ)))
                ((erasure50Channel 64).apply (Matrix.single uR uC (1 : ℂ))) := by
    rw [happly_sum]
    refine Finset.sum_congr rfl fun uR _ => ?_
    rw [happly_sum]
    refine Finset.sum_congr rfl fun uC _ => QuantumChannel.apply_tensor_kron _ _ _ _
  rw [happly_double]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, kronMat, kronRect,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
  apply congrArg ((1 / 64 : ℂ) * ·)
  refine Finset.sum_congr rfl fun uR _ => Finset.sum_congr rfl fun uC _ => ?_
  rw [walshP_apply_single, erasure50_apply_single]

theorem superactMid_nonerased (aR aC : Fin 2) (bR bC : Fin 2) (b'R b'C sR sC : Fin 64) :
    superactMid aR aC (finProdFinEquiv (finProdFinEquiv (bR, b'R), sR.castSucc))
          (finProdFinEquiv (finProdFinEquiv (bC, b'C), sC.castSucc)) =
    walshChoiJ
      (finProdFinEquiv (finProdFinEquiv (aR, sR), finProdFinEquiv (bR, b'R)))
      (finProdFinEquiv (finProdFinEquiv (aC, sC), finProdFinEquiv (bC, b'C))) := by
  rw [superactMid_entry]
  rw [Finset.sum_eq_single sR]
  · rw [Finset.sum_eq_single sC]
    · simp only [Fin.castSucc_ne_last, and_false, ↓reduceIte, add_zero, and_self]
      ring
    · intro uC _ huC
      have hne : sC.castSucc ≠ uC.castSucc := fun h => huC (Fin.castSucc_injective 64 h).symm
      simp only [hne, Fin.castSucc_ne_last, and_false, ↓reduceIte, add_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro uR _ huR
    apply Finset.sum_eq_zero; intro uC _
    have hne : sR.castSucc ≠ uR.castSucc := fun h => huR (Fin.castSucc_injective 64 h).symm
    simp only [hne, Fin.castSucc_ne_last, and_false, false_and, ↓reduceIte, add_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem superactMid_erased (aR aC : Fin 2) (bR bC : Fin 2) (b'R b'C : Fin 64) :
    superactMid aR aC (finProdFinEquiv (finProdFinEquiv (bR, b'R), Fin.last 64))
          (finProdFinEquiv (finProdFinEquiv (bC, b'C), Fin.last 64)) =
    ∑ u : Fin 64, walshChoiJ
      (finProdFinEquiv (finProdFinEquiv (aR, u), finProdFinEquiv (bR, b'R)))
      (finProdFinEquiv (finProdFinEquiv (aC, u), finProdFinEquiv (bC, b'C))) := by
  rw [superactMid_entry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun uR _ => ?_
  rw [Finset.sum_eq_single uR]
  · simp only [(Fin.castSucc_ne_last uR).symm, and_self, ↓reduceIte, zero_add]
    ring
  · intro uC _ huC
    simp only [(Fin.castSucc_ne_last uR).symm, Ne.symm huC, false_and, ↓reduceIte, add_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mat_mul_conj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (M : Mat n) (r c : Fin m) :
    (A * M * Aᴴ) r c = ∑ y : Fin n, (∑ x : Fin n, A r x * M x y) * star (A c y) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem superactDec_B0_out (aR aC : Fin 2) (r c : Fin 6) :
    (∑ i : Fin 64, ∑ j : Fin 64, (walshDecB0 i j * superactMid aR aC * (walshDecB0 i j)ᴴ) r c) =
      if r.val < 2 ∧ c.val < 2 ∧ r.val = aR.val ∧ c.val = aC.val then (7 / 16 : ℂ) else 0 := by
  have hterm : ∀ i j : Fin 64,
      (walshDecB0 i j * superactMid aR aC * (walshDecB0 i j)ᴴ) r c =
      if i = j then 0
      else if r = 0 ∧ c = 0 then
        walshChoiJ (finProdFinEquiv (finProdFinEquiv (aR, i), finProdFinEquiv (0, j)))
                   (finProdFinEquiv (finProdFinEquiv (aC, i), finProdFinEquiv (0, j)))
      else if r = 0 ∧ c = 1 then
        walshChoiJ (finProdFinEquiv (finProdFinEquiv (aR, i), finProdFinEquiv (0, j)))
                   (finProdFinEquiv (finProdFinEquiv (aC, j), finProdFinEquiv (1, i))) * walshSign i j
      else if r = 1 ∧ c = 0 then
        walshSign i j *
          walshChoiJ (finProdFinEquiv (finProdFinEquiv (aR, j), finProdFinEquiv (1, i)))
                     (finProdFinEquiv (finProdFinEquiv (aC, i), finProdFinEquiv (0, j)))
      else if r = 1 ∧ c = 1 then
        walshChoiJ (finProdFinEquiv (finProdFinEquiv (aR, j), finProdFinEquiv (1, i)))
                   (finProdFinEquiv (finProdFinEquiv (aC, j), finProdFinEquiv (1, i)))
      else 0 := by
    intro i j
    by_cases hij : i = j
    · simp [walshDecB0, hij]
    · simp only [hij, ↓reduceIte]
      have hidx0 : ∀ y : Fin ((2 * 64) * (64 + 1)),
          ((finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1 = 0 ∧
            (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 = j ∧
            (finProdFinEquiv.symm y).2 = i.castSucc) ↔
          y = finProdFinEquiv (finProdFinEquiv (0, j), i.castSucc) := fun y =>
        ⟨fun ⟨h1, h2, h3⟩ => finProdFinEquiv.symm.injective (by
            rw [Equiv.symm_apply_apply]
            exact Prod.ext (finProdFinEquiv.symm.injective
              (by rw [Equiv.symm_apply_apply]; exact Prod.ext h1 h2)) h3),
         fun h => by subst h; simp⟩
      have hidx1 : ∀ y : Fin ((2 * 64) * (64 + 1)),
          ((finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1 = 1 ∧
            (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 = i ∧
            (finProdFinEquiv.symm y).2 = j.castSucc) ↔
          y = finProdFinEquiv (finProdFinEquiv (1, i), j.castSucc) := fun y =>
        ⟨fun ⟨h1, h2, h3⟩ => finProdFinEquiv.symm.injective (by
            rw [Equiv.symm_apply_apply]
            exact Prod.ext (finProdFinEquiv.symm.injective
              (by rw [Equiv.symm_apply_apply]; exact Prod.ext h1 h2)) h3),
         fun h => by subst h; simp⟩
      have hrow0 : ∀ y, walshDecB0 i j 0 y =
          if y = finProdFinEquiv (finProdFinEquiv (0, j), i.castSucc) then 1 else 0 := fun y => by
        simp only [walshDecB0, hij, ↓reduceIte, Matrix.of_apply, true_and,
          show (0 : Fin 6) ≠ 1 by decide, false_and, hidx0 y]
      have hrow1 : ∀ y, walshDecB0 i j 1 y =
          if y = finProdFinEquiv (finProdFinEquiv (1, i), j.castSucc) then walshSign i j else 0 := fun y => by
        simp only [walshDecB0, hij, ↓reduceIte, Matrix.of_apply, true_and,
          show (1 : Fin 6) ≠ 0 by decide, false_and, hidx1 y]
      have hrow_ge2 : ∀ (out : Fin 6), out ≠ 0 → out ≠ 1 → ∀ y, walshDecB0 i j out y = 0 := by
        intro out h0 h1 y
        simp [walshDecB0, hij, h0, h1]
      rw [mat_mul_conj_apply]
      rcases fin6_eq r with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_eq c with rfl | rfl | rfl | rfl | rfl | rfl
      · -- (0, 0)
        simp only [Fin.isValue, true_and, ↓reduceIte, hrow0]
        rw [Finset.sum_eq_single (finProdFinEquiv (finProdFinEquiv (0, j), i.castSucc))]
        · rw [Finset.sum_eq_single (finProdFinEquiv (finProdFinEquiv (0, j), i.castSucc))]
          · simp only [↓reduceIte, one_mul, star_one, mul_one]
            exact superactMid_nonerased aR aC 0 0 j j i i
          · intro x _ hx; simp only [hx, ↓reduceIte, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro y _ hy; simp only [hy, ↓reduceIte, star_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · -- (0, 1)
        simp only [Fin.isValue, true_and, show (1 : Fin 6) ≠ 0 by decide, ↓reduceIte, hrow0, hrow1]
        rw [Finset.sum_eq_single (finProdFinEquiv (finProdFinEquiv (1, i), j.castSucc))]
        · rw [Finset.sum_eq_single (finProdFinEquiv (finProdFinEquiv (0, j), i.castSucc))]
          · simp only [↓reduceIte, one_mul, walshSign_star]
            rw [superactMid_nonerased aR aC 0 1 j i i j]
          · intro x _ hx; simp only [hx, ↓reduceIte, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro y _ hy; simp only [hy, ↓reduceIte, star_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hrow_ge2 2 (by decide) (by decide), show (2 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 1 by decide]
      · simp [hrow_ge2 3 (by decide) (by decide), show (3 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 1 by decide]
      · simp [hrow_ge2 4 (by decide) (by decide), show (4 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 1 by decide]
      · simp [hrow_ge2 5 (by decide) (by decide), show (5 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 1 by decide]
      · -- (1, 0)
        simp only [Fin.isValue, show (1 : Fin 6) ≠ 0 by decide, false_and, true_and, ↓reduceIte,
          hrow0, hrow1]
        rw [Finset.sum_eq_single (finProdFinEquiv (finProdFinEquiv (0, j), i.castSucc))]
        · rw [Finset.sum_eq_single (finProdFinEquiv (finProdFinEquiv (1, i), j.castSucc))]
          · simp only [↓reduceIte, star_one, mul_one]
            rw [superactMid_nonerased aR aC 1 0 i j j i]
          · intro x _ hx; simp only [hx, ↓reduceIte, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro y _ hy; simp only [hy, ↓reduceIte, star_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · -- (1, 1)
        simp only [Fin.isValue, show (1 : Fin 6) ≠ 0 by decide, false_and, true_and, ↓reduceIte,
          hrow1]
        rw [Finset.sum_eq_single (finProdFinEquiv (finProdFinEquiv (1, i), j.castSucc))]
        · rw [Finset.sum_eq_single (finProdFinEquiv (finProdFinEquiv (1, i), j.castSucc))]
          · simp only [↓reduceIte, walshSign_star]
            rw [superactMid_nonerased aR aC 1 1 i i j j]
            calc walshSign i j * walshChoiJ _ _ * walshSign i j
              = (walshSign i j * walshSign i j) * walshChoiJ _ _ := by ring
              _ = walshChoiJ _ _ := by rw [walshSign_mul_self, one_mul]
          · intro x _ hx; simp only [hx, ↓reduceIte, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro y _ hy; simp only [hy, ↓reduceIte, star_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hrow_ge2 2 (by decide) (by decide), show (2 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 1 by decide]
      · simp [hrow_ge2 3 (by decide) (by decide), show (3 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 1 by decide]
      · simp [hrow_ge2 4 (by decide) (by decide), show (4 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 1 by decide]
      · simp [hrow_ge2 5 (by decide) (by decide), show (5 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 1 by decide]
      all_goals
        simp [hrow_ge2 2 (by decide) (by decide), hrow_ge2 3 (by decide) (by decide),
          hrow_ge2 4 (by decide) (by decide), hrow_ge2 5 (by decide) (by decide)]
  simp_rw [hterm]
  have hcount : (∑ i : Fin 64, ∑ j : Fin 64, if i = j then (0 : ℂ) else (4 / 9 : ℂ) * (1 / 4096 : ℂ)) =
      (7 / 16 : ℂ) := by
    have hinner : ∀ i : Fin 64,
        (∑ j : Fin 64, if i = j then (0 : ℂ) else (4 / 9 : ℂ) * (1 / 4096 : ℂ)) =
          (63 : ℂ) * ((4 / 9 : ℂ) * (1 / 4096 : ℂ)) := by
      intro i
      have hsum := Finset.sum_ite_eq (Finset.univ : Finset (Fin 64)) i
        (fun _ => -((4 / 9 : ℂ) * (1 / 4096 : ℂ)))
      have hsplit : ∀ j : Fin 64,
          (if i = j then (0 : ℂ) else (4 / 9 : ℂ) * (1 / 4096 : ℂ)) =
          (4 / 9 : ℂ) * (1 / 4096 : ℂ) + if i = j then -((4 / 9 : ℂ) * (1 / 4096 : ℂ)) else 0 := fun j => by
        split_ifs <;> ring
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsum, Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  by_cases hrc_lt : r.val < 2 ∧ c.val < 2
  · have hr01 : r = 0 ∨ r = 1 := by
      have := hrc_lt.1; rcases fin6_eq r with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hc01 : c = 0 ∨ c = 1 := by
      have := hrc_lt.2; rcases fin6_eq c with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hr01 with rfl | rfl <;> rcases hc01 with rfl | rfl <;>
    rcases fin2_eq_zero_or_one aR with rfl | rfl <;>
    rcases fin2_eq_zero_or_one aC with rfl | rfl <;>
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, show (0 : ℕ) < 2 by decide,
        show (1 : ℕ) < 2 by decide, show (0 : Fin 6) ≠ 1 by decide, show (1 : Fin 6) ≠ 0 by decide,
        zero_ne_one, one_ne_zero, and_true, and_false, ↓reduceIte]
    · rw [← hcount]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rfl
      · simp [walshChoiJ]
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs <;> simp [walshChoiJ]
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs <;> simp [walshChoiJ]
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs with hij
      · rfl
      · simp [walshChoiJ, walshDiagD, hij]
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs <;> simp [walshChoiJ]
    · rw [← hcount]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rfl
      · unfold walshChoiJ
        simp only [Matrix.of_apply, Equiv.symm_apply_apply, Fin.isValue, true_and, ↓reduceIte]
        simp only [walshSwapU, Matrix.of_apply, Equiv.symm_apply_apply, and_self, ↓reduceIte]
        calc (4 / 9 : ℂ) * (1 / 4096 * walshSign i j) * walshSign i j
          = (4 / 9 : ℂ) * (1 / 4096) * (walshSign i j * walshSign i j) := by ring
          _ = (4 / 9 : ℂ) * (1 / 4096) := by rw [walshSign_mul_self, mul_one]
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs <;> simp [walshChoiJ]
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs <;> simp [walshChoiJ]
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs <;> simp [walshChoiJ]
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs <;> simp [walshChoiJ]
    · rw [← hcount]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rfl
      · unfold walshChoiJ
        simp only [Matrix.of_apply, Equiv.symm_apply_apply, walshSwapU_isHermitian, Fin.isValue,
          one_ne_zero, zero_ne_one, false_and, true_and, ↓reduceIte]
        simp only [walshSwapU, Matrix.of_apply, Equiv.symm_apply_apply, and_self, ↓reduceIte]
        rw [walshSign_comm j i]
        calc walshSign i j * ((4 / 9 : ℂ) * (1 / 4096 * walshSign i j))
          = (4 / 9 : ℂ) * (1 / 4096) * (walshSign i j * walshSign i j) := by ring
          _ = (4 / 9 : ℂ) * (1 / 4096) := by rw [walshSign_mul_self, mul_one]
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs <;> simp [walshChoiJ]
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs with hij
      · rfl
      · simp [walshChoiJ, walshDiagD, Ne.symm hij]
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs <;> simp [walshChoiJ]
    · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs <;> simp [walshChoiJ]
    · rw [← hcount]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rfl
      · simp [walshChoiJ]
  · have h00 : ¬ (r = 0 ∧ c = 0) := fun ⟨h1, h2⟩ => hrc_lt (by subst h1; subst h2; decide)
    have h01 : ¬ (r = 0 ∧ c = 1) := fun ⟨h1, h2⟩ => hrc_lt (by subst h1; subst h2; decide)
    have h10 : ¬ (r = 1 ∧ c = 0) := fun ⟨h1, h2⟩ => hrc_lt (by subst h1; subst h2; decide)
    have h11 : ¬ (r = 1 ∧ c = 1) := fun ⟨h1, h2⟩ => hrc_lt (by subst h1; subst h2; decide)
    have hnot : ¬ (r.val < 2 ∧ c.val < 2 ∧ r.val = aR.val ∧ c.val = aC.val) :=
      fun ⟨h1, h2, _⟩ => hrc_lt ⟨h1, h2⟩
    simp only [h00, h01, h10, h11, hnot, ↓reduceIte, ite_self, Finset.sum_const_zero]

private theorem superactDec_B1_term (aR aC : Fin 2) (r c : Fin 6) (b : Fin 2) (i : Fin 64) :
    (walshDecB1 b i * superactMid aR aC * (walshDecB1 b i)ᴴ) r c =
      if r = 2 ∧ c = 2 then
        walshChoiJ (finProdFinEquiv (finProdFinEquiv (aR, i), finProdFinEquiv (b, i)))
                   (finProdFinEquiv (finProdFinEquiv (aC, i), finProdFinEquiv (b, i)))
      else 0 := by
  rw [mat_mul_conj_apply]
  by_cases hrc : r = 2 ∧ c = 2
  · obtain ⟨rfl, rfl⟩ := hrc
    simp only [and_self, ↓reduceIte]
    have hidx : ∀ y : Fin ((2 * 64) * (64 + 1)),
        walshDecB1 b i 2 y = if y = finProdFinEquiv (finProdFinEquiv (b, i), i.castSucc) then 1 else 0 := by
      intro y
      simp only [walshDecB1, Matrix.of_apply, true_and]
      by_cases h2 : y = finProdFinEquiv (finProdFinEquiv (b, i), i.castSucc)
      · subst h2; simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte]
      · have h1 : ¬ ((finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1 = b ∧
            (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 = i ∧
            (finProdFinEquiv.symm y).2 = i.castSucc) := fun ⟨ha, hb, hc⟩ => h2 <|
          finProdFinEquiv.symm.injective (by
            rw [Equiv.symm_apply_apply]
            exact Prod.ext (finProdFinEquiv.symm.injective
              (by rw [Equiv.symm_apply_apply]; exact Prod.ext ha hb)) hc)
        simp only [h1, h2, ↓reduceIte]
    simp_rw [hidx]
    rw [Finset.sum_eq_single (finProdFinEquiv (finProdFinEquiv (b, i), i.castSucc))]
    · rw [Finset.sum_eq_single (finProdFinEquiv (finProdFinEquiv (b, i), i.castSucc))]
      · simp only [↓reduceIte, one_mul, star_one, mul_one]
        exact superactMid_nonerased aR aC b b i i i i
      · intro x _ hx; simp only [hx, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy; simp only [hy, ↓reduceIte, star_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hrc, ↓reduceIte]
    apply Finset.sum_eq_zero; intro y _
    by_cases hr2 : r = 2
    · have hc2 : c ≠ 2 := fun h => hrc ⟨hr2, h⟩
      simp [walshDecB1, hc2]
    · have h0 : (∑ x, walshDecB1 b i r x * superactMid aR aC x y) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [walshDecB1, hr2]
      rw [h0, zero_mul]

theorem superactDec_B1_out (aR aC : Fin 2) (r c : Fin 6) :
    (∑ b : Fin 2, ∑ i : Fin 64, (walshDecB1 b i * superactMid aR aC * (walshDecB1 b i)ᴴ) r c) =
      if aR = aC ∧ r = 2 ∧ c = 2 then (1 / 16 : ℂ) else 0 := by
  simp_rw [superactDec_B1_term]
  by_cases hrc : r = 2 ∧ c = 2
  · obtain ⟨rfl, rfl⟩ := hrc
    simp only [and_self, ↓reduceIte, Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one aR with rfl | rfl <;>
    rcases fin2_eq_zero_or_one aC with rfl | rfl
    · simp [walshChoiJ, walshDiagD]; norm_num
    · simp [walshChoiJ]
    · simp [walshChoiJ]
    · simp [walshChoiJ, walshDiagD]; norm_num
  · simp [hrc]

theorem superactDec_B2_out (aR aC : Fin 2) (r c : Fin 6) :
    (∑ b : Fin 2, ∑ i : Fin 64, (walshDecB2 b i * superactMid aR aC * (walshDecB2 b i)ᴴ) r c) =
      if aR = 0 ∧ aC = 0 ∧ r = 4 ∧ c = 4 then (4 / 9 : ℂ)
      else if aR = 0 ∧ aC = 0 ∧ r = 5 ∧ c = 5 then (1 / 18 : ℂ)
      else if aR = 1 ∧ aC = 1 ∧ r = 4 ∧ c = 4 then (1 / 18 : ℂ)
      else if aR = 1 ∧ aC = 1 ∧ r = 5 ∧ c = 5 then (4 / 9 : ℂ)
      else 0 := by
  have hterm : ∀ (b : Fin 2) (i : Fin 64),
      (walshDecB2 b i * superactMid aR aC * (walshDecB2 b i)ᴴ) r c =
      if r = (if b = 0 then (4 : Fin 6) else 5) ∧ c = (if b = 0 then (4 : Fin 6) else 5) then
        ∑ u : Fin 64,
          walshChoiJ (finProdFinEquiv (finProdFinEquiv (aR, u), finProdFinEquiv (b, i)))
                     (finProdFinEquiv (finProdFinEquiv (aC, u), finProdFinEquiv (b, i)))
      else 0 := by
    intro b i
    let outB : Fin 6 := if b = 0 then 4 else 5
    rw [mat_mul_conj_apply]
    by_cases hrc : r = outB ∧ c = outB
    · obtain ⟨rfl, rfl⟩ := hrc
      simp only [outB, and_self, ↓reduceIte]
      have hidx : ∀ y : Fin ((2 * 64) * (64 + 1)),
          walshDecB2 b i outB y = if y = finProdFinEquiv (finProdFinEquiv (b, i), Fin.last 64) then 1 else 0 := by
        intro y
        simp only [walshDecB2, outB, Matrix.of_apply, true_and]
        by_cases h2 : y = finProdFinEquiv (finProdFinEquiv (b, i), Fin.last 64)
        · subst h2; simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte]
        · have h1 : ¬ ((finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1 = b ∧
              (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 = i ∧
              (finProdFinEquiv.symm y).2 = Fin.last 64) := fun ⟨ha, hb, hc⟩ => h2 <|
            finProdFinEquiv.symm.injective (by
              rw [Equiv.symm_apply_apply]
              exact Prod.ext (finProdFinEquiv.symm.injective
                (by rw [Equiv.symm_apply_apply]; exact Prod.ext ha hb)) hc)
          simp only [h1, h2, ↓reduceIte]
      change ∑ y, (∑ x, walshDecB2 b i outB x * superactMid aR aC x y) * star (walshDecB2 b i outB y) = _
      simp_rw [hidx]
      rw [Finset.sum_eq_single (finProdFinEquiv (finProdFinEquiv (b, i), Fin.last 64))]
      · rw [Finset.sum_eq_single (finProdFinEquiv (finProdFinEquiv (b, i), Fin.last 64))]
        · simp only [↓reduceIte, one_mul, star_one, mul_one]
          exact superactMid_erased aR aC b b i i
        · intro x _ hx; simp only [hx, ↓reduceIte, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; simp only [hy, ↓reduceIte, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [outB] at hrc
      simp only [hrc, ↓reduceIte]
      apply Finset.sum_eq_zero; intro y _
      by_cases hro : r = (if b = 0 then (4 : Fin 6) else 5)
      · have hco : c ≠ (if b = 0 then (4 : Fin 6) else 5) := fun h => hrc ⟨hro, h⟩
        simp [walshDecB2, hco]
      · have h0 : (∑ x, walshDecB2 b i r x * superactMid aR aC x y) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [walshDecB2, hro]
        rw [h0, zero_mul]
  simp_rw [hterm]
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
  have hdiag_sum : ∀ i : Fin 64,
      (∑ u : Fin 64, if u = i then (4 / 9 : ℂ) * (1 / 512 : ℂ) else 0) = (4 / 9 : ℂ) * (1 / 512 : ℂ) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact (h (Finset.mem_univ _)).elim
  by_cases h4 : r = 4 ∧ c = 4
  · obtain ⟨rfl, rfl⟩ := h4
    have h45 : (4 : Fin 6) ≠ 5 := by decide
    simp only [h45, and_self, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
    rcases fin2_eq_zero_or_one aR with rfl | rfl <;>
    rcases fin2_eq_zero_or_one aC with rfl | rfl
    · simp [walshChoiJ]; norm_num
    · simp [walshChoiJ]
    · simp [walshChoiJ]
    · have h1 : ∀ i : Fin 64, (∑ u : Fin 64,
          walshChoiJ (finProdFinEquiv (finProdFinEquiv (1, u), finProdFinEquiv (0, i)))
                     (finProdFinEquiv (finProdFinEquiv (1, u), finProdFinEquiv (0, i)))) =
          (4 / 9 : ℂ) * (1 / 512 : ℂ) := by
        intro i; rw [← hdiag_sum i]; refine Finset.sum_congr rfl fun u _ => ?_
        simp [walshChoiJ, walshDiagD]
      simp_rw [h1]; simp; norm_num
  · by_cases h5 : r = 5 ∧ c = 5
    · obtain ⟨rfl, rfl⟩ := h5
      have h54 : (5 : Fin 6) ≠ 4 := by decide
      simp only [h54, and_self, and_false, ↓reduceIte, Finset.sum_const_zero, zero_add]
      rcases fin2_eq_zero_or_one aR with rfl | rfl <;>
      rcases fin2_eq_zero_or_one aC with rfl | rfl
      · have h1 : ∀ i : Fin 64, (∑ u : Fin 64,
            walshChoiJ (finProdFinEquiv (finProdFinEquiv (0, u), finProdFinEquiv (1, i)))
                       (finProdFinEquiv (finProdFinEquiv (0, u), finProdFinEquiv (1, i)))) =
            (4 / 9 : ℂ) * (1 / 512 : ℂ) := by
          intro i; rw [← hdiag_sum i]; refine Finset.sum_congr rfl fun u _ => ?_
          simp [walshChoiJ, walshDiagD]
        simp_rw [h1]; simp; norm_num
      · simp [walshChoiJ]
      · simp [walshChoiJ]
      · simp [walshChoiJ]; norm_num
    · simp only [h4, h5, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]

theorem superactCodedChannel_apply_single (aR aC : Fin 2) :
    superactCodedChannel.apply (Matrix.single aR aC (1 : ℂ)) =
      Matrix.of fun r c : Fin 6 =>
        if r.val < 2 ∧ c.val < 2 ∧ r.val = aR.val ∧ c.val = aC.val then (7 / 16 : ℂ)
        else if aR = aC ∧ r = 2 ∧ c = 2 then (1 / 16 : ℂ)
        else if aR = 0 ∧ aC = 0 ∧ r = 4 ∧ c = 4 then (4 / 9 : ℂ)
        else if aR = 0 ∧ aC = 0 ∧ r = 5 ∧ c = 5 then (1 / 18 : ℂ)
        else if aR = 1 ∧ aC = 1 ∧ r = 4 ∧ c = 4 then (1 / 18 : ℂ)
        else if aR = 1 ∧ aC = 1 ∧ r = 5 ∧ c = 5 then (4 / 9 : ℂ)
        else 0 := by
  have hcomp_apply : superactCodedChannel.apply (Matrix.single aR aC (1 : ℂ)) =
      walshDec.apply (superactMid aR aC) := by
    have hcomp_eq : ∀ {d₁ d₂ d₃ : ℕ} (𝒯₂ : QuantumChannel d₂ d₃) (𝒯₁ : QuantumChannel d₁ d₂) (A : Mat d₁),
        (𝒯₂.comp 𝒯₁).apply A = 𝒯₂.apply (𝒯₁.apply A) := by
      intro d₁ d₂ d₃ 𝒯₂ 𝒯₁ A
      unfold QuantumChannel.comp QuantumChannel.apply; dsimp only
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_assoc]
    dsimp only [superactCodedChannel, superactMid]
    rw [hcomp_eq, hcomp_eq]
  rw [hcomp_apply]
  ext r c
  unfold QuantumChannel.apply walshDec
  dsimp only
  rw [Matrix.sum_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [superactDec_B0_out, superactDec_B1_out, superactDec_B2_out]
  simp only [Matrix.of_apply]
  by_cases h01 : r.val < 2 ∧ c.val < 2
  · have h2 : ¬ (r = 2 ∧ c = 2) := fun ⟨h1, _⟩ => by subst h1; omega
    have h4 : ¬ (r = 4 ∧ c = 4) := fun ⟨h1, _⟩ => by subst h1; omega
    have h5 : ¬ (r = 5 ∧ c = 5) := fun ⟨h1, _⟩ => by subst h1; omega
    simp only [h2, h4, h5, and_false, ↓reduceIte, add_zero]
  · have h01' : ¬ (r.val < 2 ∧ c.val < 2 ∧ r.val = aR.val ∧ c.val = aC.val) :=
      fun ⟨h1, h2, _⟩ => h01 ⟨h1, h2⟩
    simp only [h01', ↓reduceIte, zero_add]
    by_cases h2 : r = 2 ∧ c = 2
    · obtain ⟨rfl, rfl⟩ := h2
      have h24 : (2 : Fin 6) ≠ 4 := by decide
      have h25 : (2 : Fin 6) ≠ 5 := by decide
      simp only [h24, h25, and_false, and_true, ↓reduceIte, add_zero]
    · simp only [h2, and_false, ↓reduceIte, zero_add]

/-- Explicit `6 × 6` unitary `H ⊕ I_4` diagonalizing `superactCodedChannel (|+⟩⟨+|)`. -/
noncomputable def superactU6 : Mat 6 :=
  Matrix.of fun i j : Fin 6 =>
    let c2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    if i = 0 ∧ j = 0 then c2
    else if i = 0 ∧ j = 1 then c2
    else if i = 1 ∧ j = 0 then c2
    else if i = 1 ∧ j = 1 then -c2
    else if 2 ≤ i.val ∧ i = j then 1
    else 0

theorem superactU6_unitary : superactU6ᴴ * superactU6 = 1 := by
  have hsq2_inv : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_six, Matrix.one_apply]
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [superactU6]; try (rw [hsq2_inv]; ring))

theorem superact_diag_and_C (M : Mat 6) (a00 a01 a10 a11 a22 a44 a55 : ℂ)
    (hM : M = Matrix.of fun r c : Fin 6 =>
      if r = 0 ∧ c = 0 then a00
      else if r = 0 ∧ c = 1 then a01
      else if r = 1 ∧ c = 0 then a10
      else if r = 1 ∧ c = 1 then a11
      else if r = 2 ∧ c = 2 then a22
      else if r = 4 ∧ c = 4 then a44
      else if r = 5 ∧ c = 5 then a55
      else 0) :
    superactU6ᴴ * M * superactU6 = Matrix.of fun i j : Fin 6 =>
      if i = 0 ∧ j = 0 then (1 / 2 : ℂ) * (a00 + a01 + a10 + a11)
      else if i = 0 ∧ j = 1 then (1 / 2 : ℂ) * (a00 - a01 + a10 - a11)
      else if i = 1 ∧ j = 0 then (1 / 2 : ℂ) * (a00 + a01 - a10 - a11)
      else if i = 1 ∧ j = 1 then (1 / 2 : ℂ) * (a00 - a01 - a10 + a11)
      else if i = 2 ∧ j = 2 then a22
      else if i = 4 ∧ j = 4 then a44
      else if i = 5 ∧ j = 5 then a55
      else 0 := by
  have hsq2_pow : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  rw [hM]
  have hL : ∀ k : Fin 6, (superactU6ᴴ * (Matrix.of fun r c : Fin 6 =>
      if r = 0 ∧ c = 0 then a00
      else if r = 0 ∧ c = 1 then a01
      else if r = 1 ∧ c = 0 then a10
      else if r = 1 ∧ c = 1 then a11
      else if r = 2 ∧ c = 2 then a22
      else if r = 4 ∧ c = 4 then a44
      else if r = 5 ∧ c = 5 then a55
      else 0)) k = fun l : Fin 6 =>
      let c2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      if k = 0 ∧ l = 0 then c2 * (a00 + a10)
      else if k = 0 ∧ l = 1 then c2 * (a01 + a11)
      else if k = 1 ∧ l = 0 then c2 * (a00 - a10)
      else if k = 1 ∧ l = 1 then c2 * (a01 - a11)
      else if k = 2 ∧ l = 2 then a22
      else if k = 4 ∧ l = 4 then a44
      else if k = 5 ∧ l = 5 then a55
      else 0 := by
    intro k; funext l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_six]
    rcases fin6_eq k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_eq l with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [superactU6]; try ring)
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_six]
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [superactU6]; try (ring_nf; rw [hsq2_pow]; ring))

theorem superact_rho_eval :
    let uPlus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
    superactCodedChannel.apply (ketBra uPlus uPlus) =
      Matrix.of fun r c : Fin 6 =>
        if r = 0 ∧ c = 0 then (7 / 32 : ℂ)
        else if r = 0 ∧ c = 1 then (7 / 32 : ℂ)
        else if r = 1 ∧ c = 0 then (7 / 32 : ℂ)
        else if r = 1 ∧ c = 1 then (7 / 32 : ℂ)
        else if r = 2 ∧ c = 2 then (1 / 16 : ℂ)
        else if r = 4 ∧ c = 4 then (1 / 4 : ℂ)
        else if r = 5 ∧ c = 5 then (1 / 4 : ℂ)
        else 0 := by
  dsimp only
  let uPlus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  have hsq2_inv : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  have hkb_pp : ketBra uPlus uPlus =
      (1 / 2 : ℂ) • (Matrix.single 0 0 1 + Matrix.single 0 1 1 +
                     Matrix.single 1 0 1 + Matrix.single 1 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ketBra, uPlus, Matrix.single, hsq2_inv]
  rw [hkb_pp, QuantumChannel.apply_smul, QuantumChannel.apply_add, QuantumChannel.apply_add,
    QuantumChannel.apply_add, superactCodedChannel_apply_single,
    superactCodedChannel_apply_single, superactCodedChannel_apply_single,
    superactCodedChannel_apply_single]
  ext r c
  rcases fin6_eq r with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin6_eq c with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> norm_num

theorem superact_C_eval :
    let uPlus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
    let uMinus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
    superactCodedChannel.apply (ketBra uMinus uPlus) =
      Matrix.of fun r c : Fin 6 =>
        if r = 0 ∧ c = 0 then (7 / 32 : ℂ)
        else if r = 0 ∧ c = 1 then (7 / 32 : ℂ)
        else if r = 1 ∧ c = 0 then -(7 / 32 : ℂ)
        else if r = 1 ∧ c = 1 then -(7 / 32 : ℂ)
        else if r = 2 ∧ c = 2 then (0 : ℂ)
        else if r = 4 ∧ c = 4 then (7 / 36 : ℂ)
        else if r = 5 ∧ c = 5 then -(7 / 36 : ℂ)
        else 0 := by
  dsimp only
  let uPlus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  let uMinus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
  have hsq2_inv : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  have hkb_mp : ketBra uMinus uPlus =
      (1 / 2 : ℂ) • (Matrix.single 0 0 1 + Matrix.single 0 1 1 +
                     (-1 : ℂ) • Matrix.single 1 0 1 + (-1 : ℂ) • Matrix.single 1 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ketBra, uPlus, uMinus, Matrix.single, hsq2_inv]
  rw [hkb_mp, QuantumChannel.apply_smul, QuantumChannel.apply_add, QuantumChannel.apply_add,
    QuantumChannel.apply_add, QuantumChannel.apply_smul, QuantumChannel.apply_smul,
    superactCodedChannel_apply_single, superactCodedChannel_apply_single,
    superactCodedChannel_apply_single, superactCodedChannel_apply_single]
  ext r c
  rcases fin6_eq r with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin6_eq c with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> norm_num

theorem superactCodedChannel_sldRatio :
    let uPlus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
    let uMinus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
    sldRatio superactCodedChannel uPlus uMinus = (763 / 1296 : ℝ) := by
  dsimp only
  let uPlus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  let uMinus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
  let lam6 : Fin 6 → ℝ := ![7 / 16, 0, 1 / 16, 0, 1 / 4, 1 / 4]
  have hdiag6 : superactU6ᴴ * superactCodedChannel.apply (ketBra uPlus uPlus) * superactU6 =
      Matrix.diagonal (fun i => (lam6 i : ℂ)) := by
    rw [superact_diag_and_C _ _ _ _ _ _ _ _ superact_rho_eval]
    ext i j
    rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [lam6]; try norm_num)
  have hCU6 : ∀ i j : Fin 6,
      (superactU6ᴴ * superactCodedChannel.apply (ketBra uMinus uPlus) * superactU6) i j =
      if i = 1 ∧ j = 0 then (7 / 16 : ℂ)
      else if i = 4 ∧ j = 4 then (7 / 36 : ℂ)
      else if i = 5 ∧ j = 5 then -(7 / 36 : ℂ)
      else 0 := by
    rw [superact_diag_and_C _ _ _ _ _ _ _ _ superact_C_eval]
    intro i j
    rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp; try norm_num)
  rw [← sldRatio_basis_indep superactCodedChannel uPlus uMinus superactU6 lam6 superactU6_unitary hdiag6]
  unfold sldRatioAtBasis
  simp_rw [hCU6]
  simp only [Fin.sum_univ_six, lam6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  norm_num

theorem superact_violates_quadCriterion :
    ¬ SatisfiesQuadCriterion (walshP.tensor (erasure50Channel 64)) := by
  intro hquad
  have hcoded : SatisfiesQuadCriterion superactCodedChannel :=
    quadBound_comp (by norm_num : (0 : ℝ) ≤ 1 / 2) (walshP.tensor (erasure50Channel 64))
      walshEnc walshDec hquad
  let uPlus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  let uMinus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
  have huv : IsOrthonormalPair uPlus uMinus := by
    refine ⟨?_, ?_, ?_⟩
    · simp [IsUnitVec, normSq, uPlus, Fin.sum_univ_two, Complex.normSq_ofReal]; norm_num
    · simp [IsUnitVec, normSq, uMinus, Fin.sum_univ_two, Complex.normSq_ofReal]; norm_num
    · simp [innerC, uPlus, uMinus, Fin.sum_univ_two]
  have hle : sldRatio superactCodedChannel uPlus uMinus ≤ 1 / 2 :=
    (fixed_block_equivalence superactCodedChannel (1 / 2) le_rfl).mp hcoded uPlus uMinus huv
  have heq : sldRatio superactCodedChannel uPlus uMinus = (763 / 1296 : ℝ) :=
    superactCodedChannel_sldRatio
  linarith

/-! ### Top-Level `C06` Bundle Theorem -/

/-- **C06 (Section 5 — Antidegradable & PPT Classes + Explicit Single-Pair Superactivation).** -/
theorem c06_zero_capacity_classes_and_superactivation :
    (∀ {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut),
      𝒯.IsAntidegradable →
      ∀ n : ℕ, 0 < n →
        (𝒯.tensorPow n).IsAntidegradable ∧ SatisfiesQuadCriterion (𝒯.tensorPow n)) ∧
    (∀ {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut),
      𝒯.IsPPT →
      ∀ n : ℕ, 0 < n →
        (𝒯.tensorPow n).IsPPT ∧ SatisfiesQuadCriterion (𝒯.tensorPow n)) ∧
    (walshSwapUᴴ * walshSwapU = 1 ∧
      walshChoiJ.PosSemidef ∧
      walshChoiJ.trace = 1 ∧
      (QuantumChannel.partialTransposeB walshChoiJ).PosSemidef ∧
      (erasure50Channel 64).IsAntidegradable ∧
      ∃ (P : QuantumChannel (2 * 64) (2 * 64)),
        ((1 / (128 : ℝ) : ℝ) : ℂ) • P.choiMatrix = walshChoiJ ∧
        P.IsPPT ∧
        ¬ SatisfiesQuadCriterion (P.tensor (erasure50Channel 64)) ∧
        ∃ (dDec : ℕ) (ℰ : QuantumChannel 2 ((2 * 64) * 64))
          (𝒟 : QuantumChannel ((2 * 64) * 65) dDec),
          let uPlus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
          let uMinus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
          sldRatio (𝒟.comp ((P.tensor (erasure50Channel 64)).comp ℰ)) uPlus uMinus =
            (763 / 1296 : ℝ)) :=
  ⟨fun 𝒯 hanti n _ =>
      let h := antidegradable_tensorPow 𝒯 hanti n
      ⟨h, antidegradable_satisfiesQuadCriterion _ h⟩,
   fun 𝒯 hppt n _ =>
      let h := ppt_tensorPow 𝒯 hppt n
      ⟨h, ppt_satisfiesQuadCriterion _ h⟩,
   ⟨walshSwapU_unitary,
    walshChoiJ_posSemidef,
    walshChoiJ_trace,
    partialTransposeB_walshChoiJ_posSemidef,
    erasure50_isAntidegradable 64,
    ⟨walshP, walshP_choi, walshP_isPPT, superact_violates_quadCriterion,
      ⟨6, walshEnc, walshDec, superactCodedChannel_sldRatio⟩⟩⟩⟩

end DepolarizingCriterion
