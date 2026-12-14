-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.QuadCriterion
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Lane A — Section 2.1: Universal Quadratic Criterion and Fixed-Block Equivalence (`c01`)

Proves unconditionally in pure Mathlib:
1. Kadison–Schwarz inequalities for every finite-dimensional quantum channel adjoint.
2. Pre- and post-processing invariance of `SatisfiesQuadBound c` for every `c ≥ 0`.
3. Qubit identity violation of `SatisfiesQuadCriterion` and exact `sldRatio = 1`.
4. Exact fixed-block equivalence `SatisfiesQuadBound c 𝒯 ↔ ∀ u ⊥ v, sldRatio 𝒯 u v ≤ c` (`c ≥ 1/2`).
5. Unitary basis independence of `sldRatio` and variational lower bound `quadTestRatio ≤ sldRatio`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-! ### Elementary Linear Algebra, Trace, and PosSemidef Helpers -/

theorem star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

theorem mul_star_self_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

theorem normSq_star (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := by
  rw [Complex.star_def, Complex.normSq_conj]

theorem innerC_self_eq_normSq {d : ℕ} (u : Fin d → ℂ) :
    innerC u u = (normSq u : ℂ) := by
  unfold innerC normSq
  push_cast
  refine Finset.sum_congr rfl fun i _ => star_mul_self_eq_normSq (u i)

theorem normSq_nonneg {d : ℕ} (u : Fin d → ℂ) : 0 ≤ normSq u :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem normSq_eq_zero_iff {d : ℕ} (u : Fin d → ℂ) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (u j)) (Finset.mem_univ i)
    have h0 : Complex.normSq (u i) = 0 := le_antisymm (h ▸ hle) (Complex.normSq_nonneg _)
    exact Complex.normSq_eq_zero.mp h0
  · intro h
    subst h
    simp [normSq]

theorem innerC_conj_symm {d : ℕ} (u v : Fin d → ℂ) :
    star (innerC u v) = innerC v u := by
  unfold innerC
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem innerC_add_right {d : ℕ} (u v w : Fin d → ℂ) :
    innerC u (v + w) = innerC u v + innerC u w := by
  unfold innerC
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_add]

theorem innerC_smul_right {d : ℕ} (u v : Fin d → ℂ) (c : ℂ) :
    innerC u (c • v) = c * innerC u v := by
  unfold innerC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp; ring

theorem innerC_smul_left {d : ℕ} (u v : Fin d → ℂ) (c : ℂ) :
    innerC (c • u) v = star c * innerC u v := by
  unfold innerC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

theorem quadForm_eq_innerC {d : ℕ} (M : Mat d) (x : Fin d → ℂ) :
    (∑ i : Fin d, ∑ j : Fin d, star (x i) * M i j * x j) = innerC x (M.mulVec x) := by
  unfold innerC
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem innerC_mulVec_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (u : Fin m → ℂ) (v : Fin n → ℂ) :
    innerC u (A.mulVec v) = innerC (Aᴴ.mulVec u) v := by
  unfold innerC
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum,
    star_sum, star_mul', star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem innerC_mulVec_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (u : Fin n → ℂ) (v : Fin m → ℂ) :
    innerC (A.mulVec u) v = innerC u (Aᴴ.mulVec v) := by
  rw [innerC_mulVec_conjTranspose, Matrix.conjTranspose_conjTranspose]

theorem complex_nonneg_of_re_im {z : ℂ} (hre : 0 ≤ z.re) (him : z.im = 0) : (0 : ℂ) ≤ z := by
  rw [Complex.le_def]
  exact ⟨hre, him.symm⟩

theorem posSemidef_iff_innerC {d : ℕ} (M : Mat d) :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x : Fin d → ℂ, 0 ≤ (innerC x (M.mulVec x)).re := by
  constructor
  · intro hM
    refine ⟨hM.1, fun x => ?_⟩
    have h0 : (0 : ℂ) ≤ (Finsupp.equivFunOnFinite.symm x).sum
        fun i xi => (Finsupp.equivFunOnFinite.symm x).sum fun j xj => star xi * M i j * xj :=
      hM.2 (Finsupp.equivFunOnFinite.symm x)
    have heq : ((Finsupp.equivFunOnFinite.symm x).sum
        fun i xi => (Finsupp.equivFunOnFinite.symm x).sum fun j xj => star xi * M i j * xj) =
        innerC x (M.mulVec x) := by
      rw [← quadForm_eq_innerC]
      rw [Finsupp.sum_fintype _ _ (by intro i; simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (by intro j; simp)]
      rfl
    rw [heq] at h0
    exact (Complex.le_def.mp h0).1
  · rintro ⟨hH, hnonneg⟩
    refine ⟨hH, fun x => ?_⟩
    have heq : (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
        innerC (fun i => x i) (M.mulVec (fun i => x i)) := by
      rw [← quadForm_eq_innerC]
      rw [Finsupp.sum_fintype _ _ (by intro i; simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (by intro j; simp)]
    rw [heq]
    have him : (innerC (fun i => x i) (M.mulVec (fun i => x i))).im = 0 := by
      have hconj : star (innerC (fun i => x i) (M.mulVec (fun i => x i))) =
          innerC (fun i => x i) (M.mulVec (fun i => x i)) := by
        rw [innerC_conj_symm, innerC_mulVec_left, hH.eq]
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    exact complex_nonneg_of_re_im (hnonneg _) him

theorem posSemidef_sub_trans {d : ℕ} {A B C : Mat d}
    (h1 : (B - A).PosSemidef) (h2 : (C - B).PosSemidef) : (C - A).PosSemidef := by
  have heq : C - A = (C - B) + (B - A) := by abel
  rw [heq]
  exact h2.add h1

theorem posSemidef_smul_real {d : ℕ} {M : Mat d} {c : ℝ}
    (hc : 0 ≤ c) (hM : M.PosSemidef) : ((c : ℂ) • M).PosSemidef := by
  rw [posSemidef_iff_innerC] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.1.eq]
  · rw [Matrix.smul_mulVec, innerC_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_nonneg hc (hM.2 x)

theorem posSemidef_mul_conjTranspose_self {d : ℕ} (Z : Mat d) : (Z * Zᴴ).PosSemidef := by
  rw [posSemidef_iff_innerC]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [← Matrix.mulVec_mulVec, innerC_mulVec_conjTranspose, innerC_self_eq_normSq,
      Complex.ofReal_re]
    exact normSq_nonneg _

theorem posSemidef_conjTranspose_mul_self {d : ℕ} (Z : Mat d) : (Zᴴ * Z).PosSemidef := by
  have h := posSemidef_mul_conjTranspose_self Zᴴ
  rwa [Matrix.conjTranspose_conjTranspose] at h

theorem trace_mul_ketBra {d : ℕ} (A : Mat d) (v u : Fin d → ℂ) :
    (A * ketBra v u).trace = innerC u (A.mulVec v) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  unfold innerC
  simp only [Matrix.mul_apply, ketBra, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem trace_ketBra_mul {d : ℕ} (u v : Fin d → ℂ) (A : Mat d) :
    (ketBra v u * A).trace = innerC u (A.mulVec v) := by
  rw [Matrix.trace_mul_comm, trace_mul_ketBra]

theorem innerC_cauchy_schwarz {d : ℕ} (u v : Fin d → ℂ) :
    Complex.normSq (innerC u v) ≤ normSq u * normSq v := by
  by_cases hu : normSq u = 0
  · have hu0 := (normSq_eq_zero_iff u).mp hu
    subst hu0
    simp [innerC, normSq]
  · have hu_pos : 0 < normSq u := lt_of_le_of_ne (normSq_nonneg u) (Ne.symm hu)
    let c : ℂ := innerC u v / (normSq u : ℂ)
    let w : Fin d → ℂ := fun i => v i - c * u i
    have hw : 0 ≤ normSq w := normSq_nonneg w
    have hexp : (normSq w : ℂ) =
        (normSq v : ℂ) - (Complex.normSq (innerC u v) : ℂ) / (normSq u : ℂ) := by
      rw [← innerC_self_eq_normSq]
      have h1 : innerC w w = innerC v v - c * innerC v u - star c * innerC u v +
          star c * c * innerC u u := by
        unfold innerC w
        simp only [star_sub, star_mul']
        have hsum : ∀ i, (star (v i) - star c * star (u i)) * (v i - c * u i) =
            star (v i) * v i - c * (star (v i) * u i) - star c * (star (u i) * v i) +
              (star c * c) * (star (u i) * u i) := fun i => by ring
        simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, innerC_self_eq_normSq, innerC_self_eq_normSq]
      have hcstar : star c = innerC v u / (normSq u : ℂ) := by
        simp only [c, star_div₀, innerC_conj_symm, Complex.star_def, Complex.conj_ofReal]
      have hprod : innerC v u * innerC u v = (Complex.normSq (innerC u v) : ℂ) := by
        rw [← innerC_conj_symm]
        exact star_mul_self_eq_normSq (innerC u v)
      have huC : (normSq u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
      rw [hcstar]
      dsimp only [c]
      field_simp [huC]
      rw [show innerC u v * innerC v u = (Complex.normSq (innerC u v) : ℂ) by
        rw [mul_comm]; exact hprod]
      ring
    have hexpR : normSq w = normSq v - Complex.normSq (innerC u v) / normSq u := by
      have := congrArg Complex.re hexp
      simpa [Complex.ofReal_re] using this
    have hdiv : Complex.normSq (innerC u v) / normSq u ≤ normSq v := by linarith
    have := (div_le_iff₀ hu_pos).mp hdiv
    linarith

/-! ### Quantum Channel Basic Properties -/

theorem QuantumChannel.adjoint_one {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) :
    𝒯.adjoint 1 = 1 := by
  unfold QuantumChannel.adjoint
  simp only [Matrix.mul_one]
  exact 𝒯.trace_preserving

theorem QuantumChannel.adjoint_add {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (A B : Mat dOut) : 𝒯.adjoint (A + B) = 𝒯.adjoint A + 𝒯.adjoint B := by
  unfold QuantumChannel.adjoint
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_add, Matrix.add_mul]

theorem QuantumChannel.adjoint_sub {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (A B : Mat dOut) : 𝒯.adjoint (A - B) = 𝒯.adjoint A - 𝒯.adjoint B := by
  unfold QuantumChannel.adjoint
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_sub, Matrix.sub_mul]

theorem QuantumChannel.adjoint_smul {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (c : ℂ) (A : Mat dOut) : 𝒯.adjoint (c • A) = c • 𝒯.adjoint A := by
  unfold QuantumChannel.adjoint
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem QuantumChannel.adjoint_conjTranspose {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (A : Mat dOut) : (𝒯.adjoint A)ᴴ = 𝒯.adjoint Aᴴ := by
  unfold QuantumChannel.adjoint
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]

theorem innerC_sum_right {d m : ℕ} (x : Fin d → ℂ) (f : Fin m → Fin d → ℂ) :
    innerC x (∑ k : Fin m, f k) = ∑ k : Fin m, innerC x (f k) := by
  unfold innerC
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem QuantumChannel.adjoint_posSemidef {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    {A : Mat dOut} (hA : A.PosSemidef) : (𝒯.adjoint A).PosSemidef := by
  rw [posSemidef_iff_innerC] at hA ⊢
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, 𝒯.adjoint_conjTranspose, hA.1.eq]
  · unfold QuantumChannel.adjoint
    rw [Matrix.sum_mulVec, innerC_sum_right, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      innerC_mulVec_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact hA.2 ((𝒯.kraus k).mulVec x)

theorem QuantumChannel.trace_mul_apply {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (Z : Mat dOut) (A : Mat dIn) :
    (Z * 𝒯.apply A).trace = (𝒯.adjoint Z * A).trace := by
  unfold QuantumChannel.apply QuantumChannel.adjoint
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    (Z * (𝒯.kraus k * A * (𝒯.kraus k)ᴴ)).trace
      = ((Z * 𝒯.kraus k * A) * (𝒯.kraus k)ᴴ).trace := by simp [Matrix.mul_assoc]
    _ = ((𝒯.kraus k)ᴴ * (Z * 𝒯.kraus k * A)).trace := Matrix.trace_mul_comm _ _
    _ = ((𝒯.kraus k)ᴴ * Z * 𝒯.kraus k * A).trace := by simp [Matrix.mul_assoc]

theorem QuantumChannel.trace_apply_mul {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (A : Mat dIn) (Z : Mat dOut) :
    (𝒯.apply A * Z).trace = (A * 𝒯.adjoint Z).trace := by
  rw [Matrix.trace_mul_comm, 𝒯.trace_mul_apply, Matrix.trace_mul_comm]

theorem QuantumChannel.adjoint_comp {dIn dMid dOut : ℕ}
    (𝒯₂ : QuantumChannel dMid dOut) (𝒯₁ : QuantumChannel dIn dMid) (Z : Mat dOut) :
    (𝒯₂.comp 𝒯₁).adjoint Z = 𝒯₁.adjoint (𝒯₂.adjoint Z) := by
  unfold QuantumChannel.comp QuantumChannel.adjoint
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_assoc]

theorem QuantumChannel.apply_posSemidef {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    {A : Mat dIn} (hA : A.PosSemidef) : (𝒯.apply A).PosSemidef := by
  rw [posSemidef_iff_innerC] at hA ⊢
  refine ⟨?_, fun x => ?_⟩
  · unfold QuantumChannel.apply Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hA.1.eq, Matrix.mul_assoc]
  · unfold QuantumChannel.apply
    rw [Matrix.sum_mulVec, innerC_sum_right, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      innerC_mulVec_conjTranspose]
    exact hA.2 ((𝒯.kraus k)ᴴ.mulVec x)

theorem innerC_ketBra_mulVec {d : ℕ} (x v u y : Fin d → ℂ) :
    innerC x ((ketBra v u).mulVec y) = innerC x v * innerC u y := by
  unfold innerC ketBra
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ketBra_self_posSemidef {d : ℕ} (u : Fin d → ℂ) : (ketBra u u).PosSemidef := by
  rw [posSemidef_iff_innerC]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
  · rw [innerC_ketBra_mulVec, ← innerC_conj_symm u x, star_mul_self_eq_normSq, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

/-! ### Part 1: Kadison–Schwarz Inequality -/

theorem kadison_schwarz_left {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (Z : Mat dOut) :
    (𝒯.adjoint (Z * Zᴴ) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).PosSemidef := by
  rw [posSemidef_iff_innerC]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, 𝒯.adjoint_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · let y : Fin dIn → ℂ := (𝒯.adjoint Z)ᴴ.mulVec x
    have hnonneg : 0 ≤ ∑ k : Fin 𝒯.numKraus,
        normSq (Zᴴ.mulVec ((𝒯.kraus k).mulVec x) - (𝒯.kraus k).mulVec y) :=
      Finset.sum_nonneg fun k _ => normSq_nonneg _
    have hexp :
        ((∑ k : Fin 𝒯.numKraus,
            normSq (Zᴴ.mulVec ((𝒯.kraus k).mulVec x) - (𝒯.kraus k).mulVec y) : ℝ) : ℂ) =
        innerC x ((𝒯.adjoint (Z * Zᴴ) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec x) := by
      have hterm : ∀ k : Fin 𝒯.numKraus,
          (normSq (Zᴴ.mulVec ((𝒯.kraus k).mulVec x) - (𝒯.kraus k).mulVec y) : ℂ) =
          innerC (Zᴴ.mulVec ((𝒯.kraus k).mulVec x)) (Zᴴ.mulVec ((𝒯.kraus k).mulVec x)) -
          innerC (Zᴴ.mulVec ((𝒯.kraus k).mulVec x)) ((𝒯.kraus k).mulVec y) -
          innerC ((𝒯.kraus k).mulVec y) (Zᴴ.mulVec ((𝒯.kraus k).mulVec x)) +
          innerC ((𝒯.kraus k).mulVec y) ((𝒯.kraus k).mulVec y) := by
        intro k
        rw [← innerC_self_eq_normSq]
        unfold innerC
        have h1 : ∀ i, star (Zᴴ.mulVec ((𝒯.kraus k).mulVec x) i - (𝒯.kraus k).mulVec y i) *
            (Zᴴ.mulVec ((𝒯.kraus k).mulVec x) i - (𝒯.kraus k).mulVec y i) =
            star (Zᴴ.mulVec ((𝒯.kraus k).mulVec x) i) * Zᴴ.mulVec ((𝒯.kraus k).mulVec x) i -
            star (Zᴴ.mulVec ((𝒯.kraus k).mulVec x) i) * (𝒯.kraus k).mulVec y i -
            star ((𝒯.kraus k).mulVec y i) * Zᴴ.mulVec ((𝒯.kraus k).mulVec x) i +
            star ((𝒯.kraus k).mulVec y i) * (𝒯.kraus k).mulVec y i := fun i => by
          simp only [star_sub]; ring
        simp only [Pi.sub_apply, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      push_cast
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hA : ∑ k : Fin 𝒯.numKraus,
          innerC (Zᴴ.mulVec ((𝒯.kraus k).mulVec x)) (Zᴴ.mulVec ((𝒯.kraus k).mulVec x)) =
          innerC x ((𝒯.adjoint (Z * Zᴴ)).mulVec x) := by
        have hstep : ∀ k,
            innerC (Zᴴ.mulVec ((𝒯.kraus k).mulVec x)) (Zᴴ.mulVec ((𝒯.kraus k).mulVec x)) =
            innerC x (((𝒯.kraus k)ᴴ * (Z * Zᴴ) * 𝒯.kraus k).mulVec x) := by
          intro k
          rw [innerC_mulVec_left, Matrix.conjTranspose_conjTranspose, innerC_mulVec_left,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc]
        simp_rw [hstep]
        unfold QuantumChannel.adjoint
        rw [Matrix.sum_mulVec, innerC_sum_right]
      have hB : ∑ k : Fin 𝒯.numKraus,
          innerC ((𝒯.kraus k).mulVec y) (Zᴴ.mulVec ((𝒯.kraus k).mulVec x)) = innerC y y := by
        have hstep : ∀ k, innerC ((𝒯.kraus k).mulVec y) (Zᴴ.mulVec ((𝒯.kraus k).mulVec x)) =
            innerC y (((𝒯.kraus k)ᴴ * Zᴴ * 𝒯.kraus k).mulVec x) := by
          intro k
          rw [innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        simp_rw [hstep]
        have hsum : ∑ k : Fin 𝒯.numKraus,
            innerC y (((𝒯.kraus k)ᴴ * Zᴴ * 𝒯.kraus k).mulVec x) =
            innerC y ((𝒯.adjoint Zᴴ).mulVec x) := by
          unfold QuantumChannel.adjoint
          rw [Matrix.sum_mulVec, innerC_sum_right]
        rw [hsum, ← 𝒯.adjoint_conjTranspose]
      have hC : ∑ k : Fin 𝒯.numKraus,
          innerC (Zᴴ.mulVec ((𝒯.kraus k).mulVec x)) ((𝒯.kraus k).mulVec y) = innerC y y := by
        have h1 : ∀ k, innerC (Zᴴ.mulVec ((𝒯.kraus k).mulVec x)) ((𝒯.kraus k).mulVec y) =
            star (innerC ((𝒯.kraus k).mulVec y) (Zᴴ.mulVec ((𝒯.kraus k).mulVec x))) :=
          fun k => (innerC_conj_symm _ _).symm
        simp_rw [h1, ← star_sum, hB, innerC_self_eq_normSq, Complex.star_def, Complex.conj_ofReal]
      have hD : ∑ k : Fin 𝒯.numKraus,
          innerC ((𝒯.kraus k).mulVec y) ((𝒯.kraus k).mulVec y) = innerC y y := by
        have hstep : ∀ k, innerC ((𝒯.kraus k).mulVec y) ((𝒯.kraus k).mulVec y) =
            innerC y (((𝒯.kraus k)ᴴ * 𝒯.kraus k).mulVec y) := by
          intro k
          rw [innerC_mulVec_left, Matrix.mulVec_mulVec]
        simp_rw [hstep]
        rw [← innerC_sum_right, ← Matrix.sum_mulVec, 𝒯.trace_preserving, Matrix.one_mulVec]
      have hE : innerC x ((𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec x) = innerC y y := by
        rw [← Matrix.mulVec_mulVec, innerC_mulVec_conjTranspose]
      rw [hA, hB, hC, hD]
      have hsub : innerC x ((𝒯.adjoint (Z * Zᴴ) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec x) =
          innerC x ((𝒯.adjoint (Z * Zᴴ)).mulVec x) -
          innerC x ((𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec x) := by
        unfold innerC
        simp only [Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hsub, hE]
      ring
    have hre := congrArg Complex.re hexp
    rw [Complex.ofReal_re] at hre
    linarith

theorem kadison_schwarz_right {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (Z : Mat dOut) :
    (𝒯.adjoint (Zᴴ * Z) - (𝒯.adjoint Z)ᴴ * 𝒯.adjoint Z).PosSemidef := by
  have h := kadison_schwarz_left 𝒯 Zᴴ
  rw [Matrix.conjTranspose_conjTranspose, ← 𝒯.adjoint_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h
  exact h

/-! ### Part 2: Pre- and Post-Processing Invariance -/

theorem quadBound_comp {dE dIn dOut dD : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (𝒯 : QuantumChannel dIn dOut) (ℰ : QuantumChannel dE dIn) (𝒟 : QuantumChannel dOut dD)
    (h𝒯 : SatisfiesQuadBound c 𝒯) : SatisfiesQuadBound c (𝒟.comp (𝒯.comp ℰ)) := by
  intro Z
  rw [QuantumChannel.adjoint_comp, QuantumChannel.adjoint_comp,
    QuantumChannel.adjoint_comp, QuantumChannel.adjoint_comp]
  let B : Mat dIn := 𝒯.adjoint (𝒟.adjoint Z)
  have h1 : (ℰ.adjoint (B * Bᴴ) - ℰ.adjoint B * (ℰ.adjoint B)ᴴ).PosSemidef :=
    kadison_schwarz_left ℰ B
  have h2_inner : ((c : ℂ) • 𝒯.adjoint (𝒟.adjoint Z * (𝒟.adjoint Z)ᴴ + (𝒟.adjoint Z)ᴴ * 𝒟.adjoint Z) -
      B * Bᴴ).PosSemidef := h𝒯 (𝒟.adjoint Z)
  have h2 : ((c : ℂ) • ℰ.adjoint (𝒯.adjoint (𝒟.adjoint Z * (𝒟.adjoint Z)ᴴ + (𝒟.adjoint Z)ᴴ * 𝒟.adjoint Z)) -
      ℰ.adjoint (B * Bᴴ)).PosSemidef := by
    have := ℰ.adjoint_posSemidef h2_inner
    rw [ℰ.adjoint_sub, ℰ.adjoint_smul] at this
    exact this
  have h3_inner : (𝒟.adjoint (Z * Zᴴ + Zᴴ * Z) -
      (𝒟.adjoint Z * (𝒟.adjoint Z)ᴴ + (𝒟.adjoint Z)ᴴ * 𝒟.adjoint Z)).PosSemidef := by
    have hL := kadison_schwarz_left 𝒟 Z
    have hR := kadison_schwarz_right 𝒟 Z
    have heq : 𝒟.adjoint (Z * Zᴴ + Zᴴ * Z) -
        (𝒟.adjoint Z * (𝒟.adjoint Z)ᴴ + (𝒟.adjoint Z)ᴴ * 𝒟.adjoint Z) =
        (𝒟.adjoint (Z * Zᴴ) - 𝒟.adjoint Z * (𝒟.adjoint Z)ᴴ) +
        (𝒟.adjoint (Zᴴ * Z) - (𝒟.adjoint Z)ᴴ * 𝒟.adjoint Z) := by
      rw [𝒟.adjoint_add]; abel
    rw [heq]
    exact hL.add hR
  have h3 : ((c : ℂ) • ℰ.adjoint (𝒯.adjoint (𝒟.adjoint (Z * Zᴴ + Zᴴ * Z))) -
      (c : ℂ) • ℰ.adjoint (𝒯.adjoint (𝒟.adjoint Z * (𝒟.adjoint Z)ᴴ + (𝒟.adjoint Z)ᴴ * 𝒟.adjoint Z))).PosSemidef := by
    have := posSemidef_smul_real hc (ℰ.adjoint_posSemidef (𝒯.adjoint_posSemidef h3_inner))
    rw [𝒯.adjoint_sub, ℰ.adjoint_sub, smul_sub] at this
    exact this
  exact posSemidef_sub_trans h1 (posSemidef_sub_trans h2 h3)

/-! ### Parts 4, 5, 6: Kernel Annihilation, Weighted Cauchy–Schwarz, Optimizer, Basis Independence & Equivalence -/

theorem apply_ketBra_kernel_annihilate {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ) (w : Fin dOut → ℂ)
    (hw : innerC w ((𝒯.apply (ketBra u u)).mulVec w) = 0) :
    (𝒯.apply (ketBra v u)).mulVec w = 0 := by
  have hsum : innerC w ((𝒯.apply (ketBra u u)).mulVec w) =
      ∑ k : Fin 𝒯.numKraus, (Complex.normSq (innerC ((𝒯.kraus k).mulVec u) w) : ℂ) := by
    unfold QuantumChannel.apply
    rw [Matrix.sum_mulVec, innerC_sum_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      innerC_mulVec_conjTranspose, innerC_ketBra_mulVec,
      ← innerC_conj_symm u ((𝒯.kraus k)ᴴ.mulVec w), star_mul_self_eq_normSq,
      ← innerC_mulVec_left]
  rw [hsum] at hw
  have hre := congrArg Complex.re hw
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
  have hzero : ∀ k : Fin 𝒯.numKraus, innerC ((𝒯.kraus k).mulVec u) w = 0 := by
    intro k
    have hle := Finset.single_le_sum
      (fun j _ => Complex.normSq_nonneg (innerC ((𝒯.kraus j).mulVec u) w))
      (Finset.mem_univ k)
    have h0 : Complex.normSq (innerC ((𝒯.kraus k).mulVec u) w) = 0 :=
      le_antisymm (hre ▸ hle) (Complex.normSq_nonneg _)
    exact Complex.normSq_eq_zero.mp h0
  unfold QuantumChannel.apply
  rw [Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro k _
  funext i
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hmv : (ketBra v u).mulVec ((𝒯.kraus k)ᴴ.mulVec w) =
      innerC ((𝒯.kraus k).mulVec u) w • v := by
    funext a
    rw [innerC_mulVec_left]
    unfold innerC
    simp only [Matrix.mulVec, dotProduct, ketBra, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hmv, hzero k, zero_smul, Matrix.mulVec_zero, Pi.zero_apply]

theorem diag_eigenvalues_nonneg {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u : Fin dIn → ℂ)
    (U : Mat dOut) (lam : Fin dOut → ℝ)
    (hdiag : Uᴴ * 𝒯.apply (ketBra u u) * U = Matrix.diagonal (fun i => (lam i : ℂ))) :
    ∀ i : Fin dOut, 0 ≤ lam i := by
  intro i
  have hρ : (𝒯.apply (ketBra u u)).PosSemidef := 𝒯.apply_posSemidef (ketBra_self_posSemidef u)
  have hcol := (posSemidef_iff_innerC _).mp hρ |>.2 (U.mulVec (Pi.single i 1))
  have heq : innerC (U.mulVec (Pi.single i 1))
      ((𝒯.apply (ketBra u u)).mulVec (U.mulVec (Pi.single i 1))) = (lam i : ℂ) := by
    rw [innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag]
    unfold innerC
    simp [Matrix.mulVec_diagonal, Pi.single_apply]
  rw [heq, Complex.ofReal_re] at hcol
  exact hcol

theorem diag_C_zero_of_lam_sum_zero {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ)
    (U : Mat dOut) (lam : Fin dOut → ℝ)
    (hdiag : Uᴴ * 𝒯.apply (ketBra u u) * U = Matrix.diagonal (fun i => (lam i : ℂ)))
    (i j : Fin dOut) (hzero : ¬ 0 < lam i + lam j) :
    (Uᴴ * 𝒯.apply (ketBra v u) * U) i j = 0 := by
  have hnonneg := diag_eigenvalues_nonneg 𝒯 u U lam hdiag
  have hlj : lam j = 0 := by linarith [hnonneg i, hnonneg j]
  let w : Fin dOut → ℂ := U.mulVec (Pi.single j 1)
  have hw : innerC w ((𝒯.apply (ketBra u u)).mulVec w) = 0 := by
    dsimp only [w]
    rw [innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag]
    unfold innerC
    simp [Matrix.mulVec_diagonal, Pi.single_apply, hlj]
  have hCw := apply_ketBra_kernel_annihilate 𝒯 u v w hw
  have hentry : (Uᴴ * 𝒯.apply (ketBra v u) * U) i j =
      innerC (U.mulVec (Pi.single i 1)) ((𝒯.apply (ketBra v u)).mulVec w) := by
    dsimp only [w]
    rw [innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    unfold innerC
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hentry, hCw]
  simp [innerC]

theorem unitary_mul_conjTranspose {d : ℕ} {U : Mat d} (hU : Uᴴ * U = 1) : U * Uᴴ = 1 :=
  mul_eq_one_comm.mp hU

theorem trace_rho_ZZ_diag {dOut : ℕ} (ρ Z U : Mat dOut) (lam : Fin dOut → ℝ)
    (hU : Uᴴ * U = 1) (hdiag : Uᴴ * ρ * U = Matrix.diagonal (fun i => (lam i : ℂ))) :
    (ρ * (Z * Zᴴ + Zᴴ * Z)).trace.re =
      ∑ i : Fin dOut, ∑ j : Fin dOut,
        (lam i + lam j) * Complex.normSq ((Uᴴ * Z * U) j i) := by
  have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  let Z' : Mat dOut := Uᴴ * Z * U
  have h1 : (ρ * (Z * Zᴴ)).trace = (Matrix.diagonal (fun i => (lam i : ℂ)) * (Z' * Z'ᴴ)).trace := by
    have heq : Uᴴ * (ρ * (Z * Zᴴ)) * U = Matrix.diagonal (fun i => (lam i : ℂ)) * (Z' * Z'ᴴ) := by
      dsimp only [Z']
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        Uᴴ * (ρ * (Z * Zᴴ)) * U
          = (Uᴴ * ρ * U) * (Uᴴ * Z * U) * (Uᴴ * Zᴴ * U) := by
            simp only [Matrix.mul_assoc]
            have hmid : U * (Uᴴ * (Z * (U * (Uᴴ * (Zᴴ * U))))) = Z * (Zᴴ * U) := by
              rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul,
                ← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
            rw [hmid]
        _ = Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * Z * U * (Uᴴ * Zᴴ * U)) := by
            rw [hdiag, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * Z * U * (Uᴴ * (Zᴴ * U))) := by
            simp [Matrix.mul_assoc]
    rw [← heq, Matrix.trace_mul_cycle, hU', Matrix.one_mul]
  have h2 : (ρ * (Zᴴ * Z)).trace = (Matrix.diagonal (fun i => (lam i : ℂ)) * (Z'ᴴ * Z')).trace := by
    have heq : Uᴴ * (ρ * (Zᴴ * Z)) * U = Matrix.diagonal (fun i => (lam i : ℂ)) * (Z'ᴴ * Z') := by
      dsimp only [Z']
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        Uᴴ * (ρ * (Zᴴ * Z)) * U
          = (Uᴴ * ρ * U) * (Uᴴ * Zᴴ * U) * (Uᴴ * Z * U) := by
            simp only [Matrix.mul_assoc]
            have hmid : U * (Uᴴ * (Zᴴ * (U * (Uᴴ * (Z * U))))) = Zᴴ * (Z * U) := by
              rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul,
                ← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
            rw [hmid]
        _ = Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * Zᴴ * U * (Uᴴ * Z * U)) := by
            rw [hdiag, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * (Zᴴ * U) * (Uᴴ * Z * U)) := by
            simp [Matrix.mul_assoc]
    rw [← heq, Matrix.trace_mul_cycle, hU', Matrix.one_mul]
  have ht1 : (Matrix.diagonal (fun i => (lam i : ℂ)) * (Z' * Z'ᴴ)).trace =
      ∑ i : Fin dOut, ∑ j : Fin dOut, (lam j : ℂ) * (Complex.normSq (Z' j i) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_star_self_eq_normSq]
  have ht2 : (Matrix.diagonal (fun i => (lam i : ℂ)) * (Z'ᴴ * Z')).trace =
      ∑ i : Fin dOut, ∑ j : Fin dOut, (lam i : ℂ) * (Complex.normSq (Z' j i) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul_self_eq_normSq]
  rw [Matrix.mul_add, Matrix.trace_add, h1, h2, ht1, ht2]
  rw [Complex.add_re, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  norm_cast
  ring

theorem weighted_cauchy_schwarz_at_basis {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ) (Z : Mat dOut)
    (U : Mat dOut) (lam : Fin dOut → ℝ)
    (hU : Uᴴ * U = 1)
    (hdiag : Uᴴ * 𝒯.apply (ketBra u u) * U = Matrix.diagonal (fun i => (lam i : ℂ))) :
    Complex.normSq ((Z * 𝒯.apply (ketBra v u)).trace) ≤
      (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re *
        sldRatioAtBasis U lam (𝒯.apply (ketBra v u)) := by
  have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  let Z' : Mat dOut := Uᴴ * Z * U
  let C' : Mat dOut := Uᴴ * 𝒯.apply (ketBra v u) * U
  have htr : (Z * 𝒯.apply (ketBra v u)).trace =
      ∑ p : Fin dOut × Fin dOut, Z' p.2 p.1 * C' p.1 p.2 := by
    have htr' : (Z * 𝒯.apply (ketBra v u)).trace = (Z' * C').trace := by
      have heq : Uᴴ * (Z * 𝒯.apply (ketBra v u)) * U = Z' * C' := by
        dsimp only [Z', C']
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
      rw [← heq, Matrix.trace_mul_cycle, hU', Matrix.one_mul]
    rw [htr']
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.mul_apply]
  have hden := trace_rho_ZZ_diag (𝒯.apply (ketBra u u)) Z U lam hU hdiag
  let a : Fin (dOut * dOut) → ℂ := fun idx =>
    let p := finProdFinEquiv.symm idx
    if 0 < lam p.1 + lam p.2 then
      (Real.sqrt (lam p.1 + lam p.2) : ℂ) * star (Z' p.2 p.1)
    else 0
  let b : Fin (dOut * dOut) → ℂ := fun idx =>
    let p := finProdFinEquiv.symm idx
    if 0 < lam p.1 + lam p.2 then
      C' p.1 p.2 / (Real.sqrt (lam p.1 + lam p.2) : ℂ)
    else 0
  have hinner : innerC a b = (Z * 𝒯.apply (ketBra v u)).trace := by
    rw [htr]
    unfold innerC
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [a, b, Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpos : 0 < lam p.1 + lam p.2
    · have hne : (Real.sqrt (lam p.1 + lam p.2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
      simp only [hpos, ↓reduceIte, star_mul', star_star]
      rw [Complex.star_def, Complex.conj_ofReal]
      field_simp [hne]
    · simp only [hpos, ↓reduceIte, star_zero, zero_mul]
      have hC0 : C' p.1 p.2 = 0 := diag_C_zero_of_lam_sum_zero 𝒯 u v U lam hdiag p.1 p.2 hpos
      rw [hC0, mul_zero]
  have ha_le : normSq a ≤ (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re := by
    rw [hden]
    unfold normSq
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [a, Equiv.symm_apply_apply]
    by_cases hpos : 0 < lam i + lam j
    · simp only [hpos, ↓reduceIte, map_mul, Complex.normSq_ofReal, normSq_star,
        Real.mul_self_sqrt (le_of_lt hpos)]
      exact le_rfl
    · simp only [hpos, ↓reduceIte, map_zero]
      have hnonneg := diag_eigenvalues_nonneg 𝒯 u U lam hdiag
      exact mul_nonneg (by linarith [hnonneg i, hnonneg j]) (Complex.normSq_nonneg _)
  have hb_eq : normSq b = sldRatioAtBasis U lam (𝒯.apply (ketBra v u)) := by
    unfold normSq sldRatioAtBasis
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [b, Equiv.symm_apply_apply]
    by_cases hpos : 0 < lam i + lam j
    · simp only [hpos, ↓reduceIte, map_div₀, Complex.normSq_ofReal,
        Real.mul_self_sqrt (le_of_lt hpos)]
      rfl
    · simp [hpos]
  have hcs := innerC_cauchy_schwarz a b
  rw [hinner, hb_eq] at hcs
  have hR_nonneg : 0 ≤ sldRatioAtBasis U lam (𝒯.apply (ketBra v u)) := by
    rw [← hb_eq]; exact normSq_nonneg b
  exact le_trans hcs (mul_le_mul_of_nonneg_right ha_le hR_nonneg)

theorem sylvester_optimizer_at_basis {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ)
    (U : Mat dOut) (lam : Fin dOut → ℝ)
    (hU : Uᴴ * U = 1)
    (hdiag : Uᴴ * 𝒯.apply (ketBra u u) * U = Matrix.diagonal (fun i => (lam i : ℂ))) :
    let C' := Uᴴ * 𝒯.apply (ketBra v u) * U
    let Z' : Mat dOut := Matrix.of fun j i =>
      if 0 < lam i + lam j then star (C' i j) / ((lam i + lam j : ℝ) : ℂ) else 0
    let Z := U * Z' * Uᴴ
    (Z * 𝒯.apply (ketBra v u)).trace = (sldRatioAtBasis U lam (𝒯.apply (ketBra v u)) : ℂ) ∧
    (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re =
      sldRatioAtBasis U lam (𝒯.apply (ketBra v u)) := by
  have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  dsimp only
  set C' : Mat dOut := Uᴴ * 𝒯.apply (ketBra v u) * U
  set Z' : Mat dOut := Matrix.of fun j i =>
    if 0 < lam i + lam j then star (C' i j) / ((lam i + lam j : ℝ) : ℂ) else 0
  set Z : Mat dOut := U * Z' * Uᴴ
  have hUZU : Uᴴ * Z * U = Z' := by
    dsimp only [Z]
    calc
      Uᴴ * (U * Z' * Uᴴ) * U = (Uᴴ * U) * Z' * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = Z' := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  constructor
  · have htr' : (Z * 𝒯.apply (ketBra v u)).trace = (Z' * C').trace := by
      have heq : Uᴴ * (Z * 𝒯.apply (ketBra v u)) * U = Z' * C' := by
        calc
          Uᴴ * (Z * 𝒯.apply (ketBra v u)) * U
            = (Uᴴ * Z * U) * (Uᴴ * 𝒯.apply (ketBra v u) * U) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
          _ = Z' * C' := by rw [hUZU]
      calc
        (Z * 𝒯.apply (ketBra v u)).trace
          = ((U * Uᴴ) * (Z * 𝒯.apply (ketBra v u))).trace := by rw [hU', Matrix.one_mul]
        _ = (Uᴴ * (Z * 𝒯.apply (ketBra v u)) * U).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm U, Matrix.mul_assoc]
        _ = (Z' * C').trace := by rw [heq]
    rw [htr']
    simp only [Matrix.trace, Matrix.diag_apply]
    unfold sldRatioAtBasis
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, Z', Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hpos : 0 < lam i + lam j
    · simp only [hpos, ↓reduceIte]
      rw [div_mul_eq_mul_div, star_mul_self_eq_normSq, Complex.ofReal_div]
      rfl
    · simp [hpos]
  · rw [trace_rho_ZZ_diag (𝒯.apply (ketBra u u)) Z U lam hU hdiag, hUZU]
    unfold sldRatioAtBasis
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Z', Matrix.of_apply]
    by_cases hpos : 0 < lam i + lam j
    · have hne : lam i + lam j ≠ 0 := ne_of_gt hpos
      simp only [hpos, ↓reduceIte, map_div₀, normSq_star, Complex.normSq_ofReal]
      field_simp [hne]
      rfl
    · simp [hpos]

theorem eigenvectorUnitary_diag {d : ℕ} {ρ : Mat d} (hρ : ρ.IsHermitian) :
    (hρ.eigenvectorUnitary : Mat d)ᴴ * ρ * (hρ.eigenvectorUnitary : Mat d) =
      Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) := by
  have h := hρ.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  simpa only [Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h

theorem eigenvectorUnitary_unitary {d : ℕ} {ρ : Mat d} (hρ : ρ.IsHermitian) :
    (hρ.eigenvectorUnitary : Mat d)ᴴ * (hρ.eigenvectorUnitary : Mat d) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hρ.eigenvectorUnitary

theorem sldRatio_basis_indep {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ)
    (U : Mat dOut) (lam : Fin dOut → ℝ)
    (hU : Uᴴ * U = 1)
    (hdiag : Uᴴ * 𝒯.apply (ketBra u u) * U = Matrix.diagonal (fun i => (lam i : ℂ))) :
    sldRatioAtBasis U lam (𝒯.apply (ketBra v u)) = sldRatio 𝒯 u v := by
  have hle : ∀ (U₁ U₂ : Mat dOut) (l₁ l₂ : Fin dOut → ℝ),
      U₁ᴴ * U₁ = 1 → U₂ᴴ * U₂ = 1 →
      U₁ᴴ * 𝒯.apply (ketBra u u) * U₁ = Matrix.diagonal (fun i => (l₁ i : ℂ)) →
      U₂ᴴ * 𝒯.apply (ketBra u u) * U₂ = Matrix.diagonal (fun i => (l₂ i : ℂ)) →
      sldRatioAtBasis U₁ l₁ (𝒯.apply (ketBra v u)) ≤
        sldRatioAtBasis U₂ l₂ (𝒯.apply (ketBra v u)) := by
    intro U₁ U₂ l₁ l₂ hU₁ hU₂ hd₁ hd₂
    have hR1_nonneg : 0 ≤ sldRatioAtBasis U₁ l₁ (𝒯.apply (ketBra v u)) := by
      unfold sldRatioAtBasis
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs with hpos
      · exact div_nonneg (Complex.normSq_nonneg _) (le_of_lt hpos)
      · exact le_rfl
    by_cases h0 : sldRatioAtBasis U₁ l₁ (𝒯.apply (ketBra v u)) = 0
    · rw [h0]
      unfold sldRatioAtBasis
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs with hpos
      · exact div_nonneg (Complex.normSq_nonneg _) (le_of_lt hpos)
      · exact le_rfl
    · have hpos : 0 < sldRatioAtBasis U₁ l₁ (𝒯.apply (ketBra v u)) :=
        lt_of_le_of_ne hR1_nonneg (Ne.symm h0)
      let Z_opt : Mat dOut :=
        U₁ * (Matrix.of fun j i =>
          if 0 < l₁ i + l₁ j then
            star ((U₁ᴴ * 𝒯.apply (ketBra v u) * U₁) i j) / ((l₁ i + l₁ j : ℝ) : ℂ)
          else 0) * U₁ᴴ
      obtain ⟨htr, hden⟩ := sylvester_optimizer_at_basis 𝒯 u v U₁ l₁ hU₁ hd₁
      have hcs := weighted_cauchy_schwarz_at_basis 𝒯 u v Z_opt U₂ l₂ hU₂ hd₂
      change Complex.normSq ((Z_opt * 𝒯.apply (ketBra v u)).trace) ≤
        (𝒯.apply (ketBra u u) * (Z_opt * Z_optᴴ + Z_optᴴ * Z_opt)).trace.re *
          sldRatioAtBasis U₂ l₂ (𝒯.apply (ketBra v u)) at hcs
      rw [htr, hden, Complex.normSq_ofReal] at hcs
      nlinarith
  let hρ := apply_ketBra_self_isHermitian 𝒯 u
  exact le_antisymm
    (hle U _ lam hρ.eigenvalues hU (eigenvectorUnitary_unitary hρ) hdiag (eigenvectorUnitary_diag hρ))
    (hle _ U hρ.eigenvalues lam (eigenvectorUnitary_unitary hρ) hU (eigenvectorUnitary_diag hρ) hdiag)

theorem quadTestRatio_le_sldRatio {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ) (Z : Mat dOut)
    (hden : 0 < (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re) :
    quadTestRatio 𝒯 u v Z ≤ sldRatio 𝒯 u v := by
  let hρ := apply_ketBra_self_isHermitian 𝒯 u
  have hcs := weighted_cauchy_schwarz_at_basis 𝒯 u v Z _ hρ.eigenvalues
    (eigenvectorUnitary_unitary hρ) (eigenvectorUnitary_diag hρ)
  unfold quadTestRatio sldRatio
  exact (div_le_iff₀ hden).mpr (by rw [mul_comm]; exact hcs)

theorem innerC_smul_quad_re {d : ℕ} (M : Mat d) (r : ℝ) (u : Fin d → ℂ) :
    (innerC ((r : ℂ) • u) (M.mulVec ((r : ℂ) • u))).re = r * r * (innerC u (M.mulVec u)).re := by
  rw [Matrix.mulVec_smul, innerC_smul_left, innerC_smul_right,
    Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem fixed_block_unit_ineq {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (c : ℝ) (hc : (1 / 2 : ℝ) ≤ c)
    (hR : ∀ u v : Fin dIn → ℂ, IsOrthonormalPair u v → sldRatio 𝒯 u v ≤ c)
    (Z : Mat dOut) (u : Fin dIn → ℂ) (hu : IsUnitVec u) :
    0 ≤ (innerC u (((c : ℂ) • 𝒯.adjoint (Z * Zᴴ + Zᴴ * Z) -
      𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec u)).re := by
  let μ : ℂ := innerC u ((𝒯.adjoint Z).mulVec u)
  let Z0 : Mat dOut := Z - μ • 1
  have hΦZ0 : 𝒯.adjoint Z0 = 𝒯.adjoint Z - μ • 1 := by
    simp only [Z0, 𝒯.adjoint_sub, 𝒯.adjoint_smul, 𝒯.adjoint_one]
  have hΦZ0_orth : innerC u ((𝒯.adjoint Z0)ᴴ.mulVec u) = 0 := by
    rw [hΦZ0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsub : innerC u ((𝒯.adjoint Z)ᴴ.mulVec u - star μ • u) =
        innerC u ((𝒯.adjoint Z)ᴴ.mulVec u) - star μ * innerC u u := by
      unfold innerC
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub, innerC_self_eq_normSq, hu, Complex.ofReal_one, mul_one]
    have hconj : innerC u ((𝒯.adjoint Z)ᴴ.mulVec u) = star μ := by
      dsimp only [μ]
      rw [innerC_conj_symm, innerC_mulVec_left]
    rw [hconj, sub_self]
  let w : Fin dIn → ℂ := (𝒯.adjoint Z0)ᴴ.mulVec u
  have hnorm_split : normSq ((𝒯.adjoint Z)ᴴ.mulVec u) =
      Complex.normSq μ + normSq w := by
    have hdecomp : (𝒯.adjoint Z)ᴴ.mulVec u = w + star μ • u := by
      dsimp only [w]
      rw [hΦZ0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      abel
    have hinner_eq : (normSq ((𝒯.adjoint Z)ᴴ.mulVec u) : ℂ) =
        (Complex.normSq μ : ℂ) + (normSq w : ℂ) := by
      rw [← innerC_self_eq_normSq, hdecomp]
      have h1 : innerC (w + star μ • u) (w + star μ • u) =
          innerC w w + star μ * innerC w u + μ * innerC u w + μ * star μ * innerC u u := by
        unfold innerC
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', star_star]
        have hf : ∀ i, (star (w i) + μ * star (u i)) * (w i + star μ * u i) =
            star (w i) * w i + star μ * (star (w i) * u i) + μ * (star (u i) * w i) +
            (μ * star μ) * (star (u i) * u i) := fun i => by ring
        simp_rw [hf, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, hΦZ0_orth, ← innerC_conj_symm u w, hΦZ0_orth, star_zero,
        innerC_self_eq_normSq, innerC_self_eq_normSq, hu, Complex.ofReal_one, mul_one,
        mul_zero, mul_zero, add_zero, add_zero, mul_star_self_eq_normSq]
      ring
    exact_mod_cast hinner_eq
  have hden_split : (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re =
      2 * Complex.normSq μ + (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re := by
    have hZ_eq : Z = Z0 + μ • 1 := by simp [Z0]
    have hZZ : Z * Zᴴ + Zᴴ * Z =
        (Z0 * Z0ᴴ + Z0ᴴ * Z0) + ((2 * Complex.normSq μ : ℝ) : ℂ) • 1 +
        (star μ • Z0 + μ • Z0ᴴ) + (μ • Z0ᴴ + star μ • Z0) := by
      conv_lhs => rw [hZ_eq]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul,
        mul_star_self_eq_normSq, star_mul_self_eq_normSq]
      have h2 : (((2 * Complex.normSq μ : ℝ) : ℂ)) • (1 : Mat dOut) =
          (Complex.normSq μ : ℂ) • 1 + (Complex.normSq μ : ℂ) • 1 := by
        rw [← add_smul]; push_cast; ring_nf
      rw [h2]
      abel
    have htr1 : (𝒯.apply (ketBra u u)).trace = 1 := by
      rw [← Matrix.mul_one (𝒯.apply (ketBra u u)), 𝒯.trace_apply_mul, 𝒯.adjoint_one,
        trace_ketBra_mul, Matrix.one_mulVec, innerC_self_eq_normSq, hu, Complex.ofReal_one]
    have htrZ0 : (𝒯.apply (ketBra u u) * Z0).trace = 0 := by
      rw [𝒯.trace_apply_mul, trace_ketBra_mul]
      have hconj : star (innerC u ((𝒯.adjoint Z0).mulVec u)) =
          innerC u ((𝒯.adjoint Z0)ᴴ.mulVec u) := by
        rw [innerC_conj_symm, innerC_mulVec_left]
      have := congrArg star hconj
      rw [star_star, hΦZ0_orth, star_zero] at this
      exact this
    have htrZ0H : (𝒯.apply (ketBra u u) * Z0ᴴ).trace = 0 := by
      rw [𝒯.trace_apply_mul, ← 𝒯.adjoint_conjTranspose, trace_ketBra_mul, hΦZ0_orth]
    rw [hZZ]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, htr1, htrZ0, htrZ0H, smul_eq_mul, mul_one, mul_zero, add_zero,
      Complex.add_re, Complex.ofReal_re]
    ring
  have hw_bound : normSq w ≤
      c * (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re := by
    have hden0 : 0 ≤ (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re := by
      have hpsd : (𝒯.adjoint (Z0 * Z0ᴴ + Z0ᴴ * Z0)).PosSemidef := by
        rw [𝒯.adjoint_add]
        exact (𝒯.adjoint_posSemidef (posSemidef_mul_conjTranspose_self Z0)).add
          (𝒯.adjoint_posSemidef (posSemidef_conjTranspose_mul_self Z0))
      rw [𝒯.trace_apply_mul, trace_ketBra_mul]
      exact (posSemidef_iff_innerC _).mp hpsd |>.2 u
    by_cases hw0 : normSq w = 0
    · rw [hw0]
      exact mul_nonneg (by linarith) hden0
    · have hw_pos : 0 < normSq w := lt_of_le_of_ne (normSq_nonneg w) (Ne.symm hw0)
      let rw' : ℝ := Real.sqrt (normSq w)
      have hrw_pos : 0 < rw' := Real.sqrt_pos.mpr hw_pos
      let v : Fin dIn → ℂ := ((1 / rw' : ℝ) : ℂ) • w
      have hv_orth : IsOrthonormalPair u v := by
        refine ⟨hu, ?_, ?_⟩
        · unfold IsUnitVec normSq v
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal,
            ← Finset.mul_sum]
          change (1 / rw') * (1 / rw') * normSq w = 1
          have hsq : rw' * rw' = normSq w := Real.mul_self_sqrt (le_of_lt hw_pos)
          field_simp [ne_of_gt hrw_pos]
          linarith
        · dsimp only [v]
          rw [innerC_smul_right, hΦZ0_orth, mul_zero]
      have htrZC : (Z0 * 𝒯.apply (ketBra v u)).trace = (rw' : ℂ) := by
        rw [𝒯.trace_mul_apply, trace_mul_ketBra, innerC_mulVec_conjTranspose]
        change innerC w v = (rw' : ℂ)
        dsimp only [v]
        rw [innerC_smul_right, innerC_self_eq_normSq]
        have hsq : rw' * rw' = normSq w := Real.mul_self_sqrt (le_of_lt hw_pos)
        norm_cast
        field_simp [ne_of_gt hrw_pos]
        linarith
      have hρ := apply_ketBra_self_isHermitian 𝒯 u
      have hcs := weighted_cauchy_schwarz_at_basis 𝒯 u v Z0 _ hρ.eigenvalues
        (eigenvectorUnitary_unitary hρ) (eigenvectorUnitary_diag hρ)
      rw [htrZC, Complex.normSq_ofReal, Real.mul_self_sqrt (le_of_lt hw_pos)] at hcs
      have hRc : sldRatioAtBasis (hρ.eigenvectorUnitary : Mat dOut) hρ.eigenvalues
          (𝒯.apply (ketBra v u)) ≤ c := hR u v hv_orth
      exact le_trans hcs (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hRc hden0)
  have hre_u : (innerC u (((c : ℂ) • 𝒯.adjoint (Z * Zᴴ + Zᴴ * Z) -
      𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec u)).re =
      c * (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re -
      normSq ((𝒯.adjoint Z)ᴴ.mulVec u) := by
    have hsub : innerC u (((c : ℂ) • 𝒯.adjoint (Z * Zᴴ + Zᴴ * Z) -
        𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec u) =
        (c : ℂ) * innerC u ((𝒯.adjoint (Z * Zᴴ + Zᴴ * Z)).mulVec u) -
        innerC u ((𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec u) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
      unfold innerC
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub, ← trace_ketBra_mul, ← 𝒯.trace_apply_mul,
      ← Matrix.mulVec_mulVec, innerC_mulVec_conjTranspose, innerC_self_eq_normSq]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hre_u, hden_split, hnorm_split]
  have hμ_nn : 0 ≤ Complex.normSq μ := Complex.normSq_nonneg μ
  have hμ_bound : Complex.normSq μ ≤ c * (2 * Complex.normSq μ) := by
    calc
      Complex.normSq μ = (1 / 2) * (2 * Complex.normSq μ) := by ring
      _ ≤ c * (2 * Complex.normSq μ) :=
        mul_le_mul_of_nonneg_right hc (by linarith)
  linarith

theorem fixed_block_equivalence {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (c : ℝ) (hc : (1 / 2 : ℝ) ≤ c) :
    SatisfiesQuadBound c 𝒯 ↔
      ∀ u v : Fin dIn → ℂ, IsOrthonormalPair u v → sldRatio 𝒯 u v ≤ c := by
  constructor
  · intro hbound u v ⟨_, hv, _⟩
    let hρ := apply_ketBra_self_isHermitian 𝒯 u
    let U0 : Mat dOut := (hρ.eigenvectorUnitary : Mat dOut)
    have hU0 : U0ᴴ * U0 = 1 := eigenvectorUnitary_unitary hρ
    have hd0 : U0ᴴ * 𝒯.apply (ketBra u u) * U0 = Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) :=
      eigenvectorUnitary_diag hρ
    obtain ⟨htr, hden⟩ := sylvester_optimizer_at_basis 𝒯 u v U0 hρ.eigenvalues hU0 hd0
    set Z := U0 * (Matrix.of fun j i =>
      if 0 < hρ.eigenvalues i + hρ.eigenvalues j then
        star ((U0ᴴ * 𝒯.apply (ketBra v u) * U0) i j) /
          ((hρ.eigenvalues i + hρ.eigenvalues j : ℝ) : ℂ)
      else 0) * U0ᴴ
    have hZ_psd := (posSemidef_iff_innerC _).mp (hbound Z) |>.2 u
    have hZ_re : (innerC u (((c : ℂ) • 𝒯.adjoint (Z * Zᴴ + Zᴴ * Z) -
        𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec u)).re =
        c * (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re -
        normSq ((𝒯.adjoint Z)ᴴ.mulVec u) := by
      have hsub : innerC u (((c : ℂ) • 𝒯.adjoint (Z * Zᴴ + Zᴴ * Z) -
          𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec u) =
          (c : ℂ) * innerC u ((𝒯.adjoint (Z * Zᴴ + Zᴴ * Z)).mulVec u) -
          innerC u ((𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec u) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
        unfold innerC
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, ← trace_ketBra_mul, ← 𝒯.trace_apply_mul,
        ← Matrix.mulVec_mulVec, innerC_mulVec_conjTranspose, innerC_self_eq_normSq]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hZ_re, hden] at hZ_psd
    have hR_le_norm : (sldRatio 𝒯 u v) ^ 2 ≤ normSq ((𝒯.adjoint Z)ᴴ.mulVec u) := by
      have htr2 : (Z * 𝒯.apply (ketBra v u)).trace = innerC ((𝒯.adjoint Z)ᴴ.mulVec u) v := by
        rw [𝒯.trace_mul_apply, trace_mul_ketBra, innerC_mulVec_conjTranspose]
      have hcs := innerC_cauchy_schwarz ((𝒯.adjoint Z)ᴴ.mulVec u) v
      rw [← htr2, htr, Complex.normSq_ofReal, hv, mul_one] at hcs
      simpa [sldRatio, sq] using hcs
    have hR_nonneg : 0 ≤ sldRatio 𝒯 u v := by
      unfold sldRatio sldRatioAtBasis
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs with hpos
      · exact div_nonneg (Complex.normSq_nonneg _) (le_of_lt hpos)
      · exact le_rfl
    have hR_sq : sldRatio 𝒯 u v * sldRatio 𝒯 u v ≤ c * sldRatio 𝒯 u v := by
      have hbound_norm : normSq ((𝒯.adjoint Z)ᴴ.mulVec u) ≤ c * sldRatio 𝒯 u v := by
        simpa [sldRatio] using (sub_nonneg.mp hZ_psd)
      nlinarith
    by_cases hR0 : sldRatio 𝒯 u v = 0
    · rw [hR0]; linarith
    · have hRpos : 0 < sldRatio 𝒯 u v := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      nlinarith
  · intro hR Z
    rw [posSemidef_iff_innerC]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, 𝒯.adjoint_conjTranspose,
        Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    · by_cases hx : normSq x = 0
      · have hx0 := (normSq_eq_zero_iff x).mp hx
        subst hx0
        simp [innerC, Matrix.mulVec_zero]
      · have hx_pos : 0 < normSq x := lt_of_le_of_ne (normSq_nonneg x) (Ne.symm hx)
        let r : ℝ := Real.sqrt (normSq x)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hx_pos
        let u : Fin dIn → ℂ := ((1 / r : ℝ) : ℂ) • x
        have hu : IsUnitVec u := by
          unfold IsUnitVec normSq u
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
          change (1 / r) * (1 / r) * normSq x = 1
          have hr2 : r * r = normSq x := Real.mul_self_sqrt (le_of_lt hx_pos)
          field_simp [ne_of_gt hr_pos]
          linarith
        have hx_eq : x = (r : ℂ) • u := by
          dsimp only [u]
          rw [smul_smul]
          have h1 : (r : ℂ) * ((1 / r : ℝ) : ℂ) = 1 := by
            norm_cast; field_simp [ne_of_gt hr_pos]
          rw [h1, one_smul]
        rw [hx_eq, innerC_smul_quad_re]
        exact mul_nonneg (mul_nonneg (le_of_lt hr_pos) (le_of_lt hr_pos))
          (fixed_block_unit_ineq 𝒯 c hc hR Z u hu)

/-! ### Part 3: Qubit Identity Violation and `sldRatio = 1` -/

theorem id2_violates_criterion_and_ratio_one :
    ¬ SatisfiesQuadCriterion (QuantumChannel.id 2) ∧
    sldRatio (QuantumChannel.id 2) ![1, 0] ![0, 1] = 1 := by
  have hid_apply : ∀ A : Mat 2, (QuantumChannel.id 2).apply A = A := by
    intro A
    unfold QuantumChannel.id QuantumChannel.apply
    dsimp only
    rw [Fin.sum_univ_one]
    simp
  have hratio : sldRatio (QuantumChannel.id 2) ![1, 0] ![0, 1] = 1 := by
    have hdiag : (1 : Mat 2)ᴴ * (QuantumChannel.id 2).apply (ketBra ![1, 0] ![1, 0]) * (1 : Mat 2) =
        Matrix.diagonal (fun i : Fin 2 => ((![(1 : ℝ), 0] i) : ℂ)) := by
      rw [hid_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ketBra]
    have hbi := sldRatio_basis_indep (QuantumChannel.id 2) ![1, 0] ![0, 1] 1 ![1, 0]
      (by simp) hdiag
    rw [← hbi, hid_apply]
    unfold sldRatioAtBasis
    simp [Fin.sum_univ_two, ketBra]
  refine ⟨?_, hratio⟩
  intro hcrit
  have horth : IsOrthonormalPair (![1, 0] : Fin 2 → ℂ) ![0, 1] := by
    refine ⟨?_, ?_, ?_⟩
    · simp [IsUnitVec, normSq, Fin.sum_univ_two]
    · simp [IsUnitVec, normSq, Fin.sum_univ_two]
    · simp [innerC, Fin.sum_univ_two]
  have hle := (fixed_block_equivalence (QuantumChannel.id 2) (1 / 2) le_rfl).mp hcrit _ _ horth
  linarith

/-! ### Main Target `c01` -/

theorem c01_quadratic_criterion_equivalence :
    (∀ {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (Z : Mat dOut),
      (𝒯.adjoint (Z * Zᴴ) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).PosSemidef ∧
      (𝒯.adjoint (Zᴴ * Z) - (𝒯.adjoint Z)ᴴ * 𝒯.adjoint Z).PosSemidef) ∧
    (∀ {dE dIn dOut dD : ℕ} (c : ℝ), 0 ≤ c →
      ∀ (𝒯 : QuantumChannel dIn dOut) (ℰ : QuantumChannel dE dIn) (𝒟 : QuantumChannel dOut dD),
        SatisfiesQuadBound c 𝒯 → SatisfiesQuadBound c (𝒟.comp (𝒯.comp ℰ))) ∧
    (¬ SatisfiesQuadCriterion (QuantumChannel.id 2) ∧
      sldRatio (QuantumChannel.id 2) ![1, 0] ![0, 1] = 1) ∧
    (∀ {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (c : ℝ), (1 / 2 : ℝ) ≤ c →
      (SatisfiesQuadBound c 𝒯 ↔
        ∀ u v : Fin dIn → ℂ, IsOrthonormalPair u v → sldRatio 𝒯 u v ≤ c)) ∧
    (∀ {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ)
      (U : Mat dOut) (lam : Fin dOut → ℝ),
      Uᴴ * U = 1 →
      Uᴴ * 𝒯.apply (ketBra u u) * U = Matrix.diagonal (fun i => (lam i : ℂ)) →
      sldRatioAtBasis U lam (𝒯.apply (ketBra v u)) = sldRatio 𝒯 u v) ∧
    (∀ {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ) (Z : Mat dOut),
      IsOrthonormalPair u v →
      0 < (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re →
      quadTestRatio 𝒯 u v Z ≤ sldRatio 𝒯 u v) :=
  ⟨fun 𝒯 Z => ⟨kadison_schwarz_left 𝒯 Z, kadison_schwarz_right 𝒯 Z⟩,
   fun _ hc 𝒯 ℰ 𝒟 h𝒯 => quadBound_comp hc 𝒯 ℰ 𝒟 h𝒯,
   id2_violates_criterion_and_ratio_one,
   fun 𝒯 c hc => fixed_block_equivalence 𝒯 c hc,
   fun 𝒯 u v U lam hU hdiag => sldRatio_basis_indep 𝒯 u v U lam hU hdiag,
   fun 𝒯 u v Z _ hden => quadTestRatio_le_sldRatio 𝒯 u v Z hden⟩

end DepolarizingCriterion
