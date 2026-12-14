-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Core Finite-Dimensional Quantum Channel Definitions

Pure-Mathlib definitions for finite-dimensional complex matrices, inner products
(conjugate-linear in the first argument, linear in the second), density matrices,
Hermitian contractions and reflections, Kronecker products indexed by `Fin (d₁ * d₂)`
via `finProdFinEquiv`, and completely positive trace-preserving (CPTP) quantum channels
in finite Kraus representation.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-- Square complex matrix of size `d × d`. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Complex inner product `⟨u, v⟩ = ∑ i, conj(u i) * v i`, conjugate-linear in the first
argument and linear in the second. -/
def innerC {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, star (u i) * v i

/-- Squared Euclidean norm `‖u‖² = ∑ i, |u i|²`. -/
def normSq {d : ℕ} (u : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, Complex.normSq (u i)

/-- Rank-one operator `|v⟩⟨u|` with `(i, j)` entry `v i * conj(u j)`. -/
def ketBra {d : ℕ} (v u : Fin d → ℂ) : Mat d :=
  Matrix.of fun i j => v i * star (u j)

/-- Unit vector predicate `‖u‖² = 1`. -/
def IsUnitVec {d : ℕ} (u : Fin d → ℂ) : Prop :=
  normSq u = 1

/-- Orthonormal pair `(u, v)` of vectors in `ℂ^d`. -/
def IsOrthonormalPair {d : ℕ} (u v : Fin d → ℂ) : Prop :=
  IsUnitVec u ∧ IsUnitVec v ∧ innerC u v = 0

/-- Density matrix predicate: positive semidefinite with unit trace. -/
def IsDensityMatrix {d : ℕ} (ρ : Mat d) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Hermitian contraction predicate: `Aᴴ = A` and `I - A² ≥ 0` (i.e. `-I ≤ A ≤ I`). -/
def IsHermContraction {d : ℕ} (A : Mat d) : Prop :=
  A.IsHermitian ∧ (1 - A * A).PosSemidef

/-- Hermitian reflection predicate: `Aᴴ = A` and `A² = I`. -/
def IsHermReflection {d : ℕ} (A : Mat d) : Prop :=
  A.IsHermitian ∧ A * A = 1

/-- Kronecker product of rectangular matrices reindexed via `finProdFinEquiv`. -/
def kronRect {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) ℂ :=
  (Matrix.kroneckerMap (· * ·) A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Kronecker product of square matrices on `Fin (d₁ * d₂)`. -/
def kronMat {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) : Mat (d₁ * d₂) :=
  kronRect A B

/-- Kronecker product of vectors `u ⊗ v` on `Fin (d₁ * d₂)`. -/
def kronVec {d₁ d₂ : ℕ} (u : Fin d₁ → ℂ) (v : Fin d₂ → ℂ) : Fin (d₁ * d₂) → ℂ :=
  fun idx => let p := finProdFinEquiv.symm idx; u p.1 * v p.2

/-- A finite-dimensional quantum channel `𝒯 : M_{dIn}(ℂ) → M_{dOut}(ℂ)` specified by a finite
family of Kraus operators `K_k` satisfying trace preservation `∑_k K_kᴴ K_k = I`. -/
structure QuantumChannel (dIn dOut : ℕ) where
  numKraus : ℕ
  kraus : Fin numKraus → Matrix (Fin dOut) (Fin dIn) ℂ
  trace_preserving : ∑ k : Fin numKraus, (kraus k)ᴴ * kraus k = 1

namespace QuantumChannel

/-- Schrödinger-picture channel action `𝒯(A) = ∑_k K_k A K_kᴴ`. -/
def apply {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (A : Mat dIn) : Mat dOut :=
  ∑ k : Fin 𝒯.numKraus, 𝒯.kraus k * A * (𝒯.kraus k)ᴴ

/-- Heisenberg-picture unital adjoint `𝒯*(Z) = ∑_k K_kᴴ Z K_k`. -/
def adjoint {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (Z : Mat dOut) : Mat dIn :=
  ∑ k : Fin 𝒯.numKraus, (𝒯.kraus k)ᴴ * Z * 𝒯.kraus k

/-- Identity channel on `M_d(ℂ)`. -/
def id (d : ℕ) : QuantumChannel d d where
  numKraus := 1
  kraus := fun _ => 1
  trace_preserving := by simp

theorem comp_trace_preserving {dIn dMid dOut : ℕ}
    (𝒯₂ : QuantumChannel dMid dOut) (𝒯₁ : QuantumChannel dIn dMid) :
    ∑ k : Fin (𝒯₂.numKraus * 𝒯₁.numKraus),
      (𝒯₂.kraus (finProdFinEquiv.symm k).1 * 𝒯₁.kraus (finProdFinEquiv.symm k).2)ᴴ *
      (𝒯₂.kraus (finProdFinEquiv.symm k).1 * 𝒯₁.kraus (finProdFinEquiv.symm k).2) = 1 := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul]
  rw [Fintype.sum_prod_type_right]
  calc
    ∑ j : Fin 𝒯₁.numKraus, ∑ i : Fin 𝒯₂.numKraus,
        (𝒯₁.kraus j)ᴴ * (𝒯₂.kraus i)ᴴ * (𝒯₂.kraus i * 𝒯₁.kraus j)
      = ∑ j : Fin 𝒯₁.numKraus,
          (𝒯₁.kraus j)ᴴ * (∑ i : Fin 𝒯₂.numKraus, (𝒯₂.kraus i)ᴴ * 𝒯₂.kraus i) * 𝒯₁.kraus j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mul_assoc]
    _ = ∑ j : Fin 𝒯₁.numKraus, (𝒯₁.kraus j)ᴴ * 𝒯₁.kraus j := by
        simp only [𝒯₂.trace_preserving, Matrix.mul_one]
    _ = 1 := 𝒯₁.trace_preserving

/-- Sequential composition `𝒯₂ ∘ 𝒯₁` of quantum channels. -/
def comp {dIn dMid dOut : ℕ}
    (𝒯₂ : QuantumChannel dMid dOut) (𝒯₁ : QuantumChannel dIn dMid) :
    QuantumChannel dIn dOut where
  numKraus := 𝒯₂.numKraus * 𝒯₁.numKraus
  kraus := fun k =>
    let p := finProdFinEquiv.symm k
    𝒯₂.kraus p.1 * 𝒯₁.kraus p.2
  trace_preserving := comp_trace_preserving 𝒯₂ 𝒯₁

theorem kronRect_conjTranspose {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    (kronRect A B)ᴴ = kronRect Aᴴ Bᴴ := by
  ext i j
  simp [kronRect, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

theorem kronRect_mul {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin k₁) ℂ) (A₂ : Matrix (Fin k₁) (Fin n₁) ℂ)
    (B₁ : Matrix (Fin m₂) (Fin k₂) ℂ) (B₂ : Matrix (Fin k₂) (Fin n₂) ℂ) :
    kronRect A₁ B₁ * kronRect A₂ B₂ = kronRect (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  simp only [Matrix.mul_apply, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem kronRect_one {d₁ d₂ : ℕ} :
    kronRect (1 : Mat d₁) (1 : Mat d₂) = (1 : Mat (d₁ * d₂)) := by
  ext i j
  simp only [kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp only [h, ↓reduceIte, mul_ite, mul_one, mul_zero]
    split_ifs with h1 h2
    · exfalso
      exact h (finProdFinEquiv.symm.injective (Prod.ext h2 h1))
    · rfl
    · rfl

theorem tensor_trace_preserving {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ}
    (𝒯₁ : QuantumChannel dIn₁ dOut₁) (𝒯₂ : QuantumChannel dIn₂ dOut₂) :
    ∑ k : Fin (𝒯₁.numKraus * 𝒯₂.numKraus),
      (kronRect (𝒯₁.kraus (finProdFinEquiv.symm k).1)
        (𝒯₂.kraus (finProdFinEquiv.symm k).2))ᴴ *
      kronRect (𝒯₁.kraus (finProdFinEquiv.symm k).1)
        (𝒯₂.kraus (finProdFinEquiv.symm k).2) = 1 := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, kronRect_conjTranspose, kronRect_mul]
  rw [Fintype.sum_prod_type]
  have hsum :
      ∀ (f : Fin 𝒯₁.numKraus → Mat dIn₁) (g : Fin 𝒯₂.numKraus → Mat dIn₂),
        ∑ i, ∑ j, kronRect (f i) (g j) = kronRect (∑ i, f i) (∑ j, g j) := by
    intro f g
    ext a b
    simp only [Matrix.sum_apply, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  dsimp only
  rw [hsum (fun i => (𝒯₁.kraus i)ᴴ * 𝒯₁.kraus i) (fun j => (𝒯₂.kraus j)ᴴ * 𝒯₂.kraus j),
    𝒯₁.trace_preserving, 𝒯₂.trace_preserving, kronRect_one]

/-- Tensor product `𝒯₁ ⊗ 𝒯₂` of quantum channels. -/
def tensor {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ}
    (𝒯₁ : QuantumChannel dIn₁ dOut₁) (𝒯₂ : QuantumChannel dIn₂ dOut₂) :
    QuantumChannel (dIn₁ * dIn₂) (dOut₁ * dOut₂) where
  numKraus := 𝒯₁.numKraus * 𝒯₂.numKraus
  kraus := fun k =>
    let p := finProdFinEquiv.symm k
    kronRect (𝒯₁.kraus p.1) (𝒯₂.kraus p.2)
  trace_preserving := tensor_trace_preserving 𝒯₁ 𝒯₂

/-- `n`-fold tensor power `𝒯^{⊗n}` on `Fin (dIn ^ n) → Fin (dOut ^ n)`. -/
def tensorPow {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) :
    (n : ℕ) → QuantumChannel (dIn ^ n) (dOut ^ n)
  | 0 => QuantumChannel.id 1
  | n + 1 => (tensorPow 𝒯 n).tensor 𝒯

/-- A channel is a replacement channel if `𝒯(A) = Tr(A) σ` for a fixed density matrix `σ`. -/
def IsReplacement {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) : Prop :=
  ∃ σ : Mat dOut, IsDensityMatrix σ ∧ ∀ A : Mat dIn, 𝒯.apply A = A.trace • σ

/-- A channel is antidegradable (admits a symmetric extension) if there exists a channel
`ℰ : M_{dIn} → M_{dOut * dOut}` whose two output marginals both equal `𝒯`. -/
def IsAntidegradable {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) : Prop :=
  ∃ ℰ : QuantumChannel dIn (dOut * dOut),
    (∀ X : Mat dOut, ℰ.adjoint (kronMat X 1) = 𝒯.adjoint X) ∧
    (∀ Y : Mat dOut, ℰ.adjoint (kronMat 1 Y) = 𝒯.adjoint Y)

/-- A channel is PPT (positive partial transpose) if the composition of its adjoint with
output matrix transposition is again the adjoint of a valid quantum channel. -/
def IsPPT {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) : Prop :=
  ∃ 𝒯' : QuantumChannel dIn dOut, ∀ Z : Mat dOut, 𝒯'.adjoint Z = 𝒯.adjoint Zᵀ

/-- Unnormalized Choi matrix `∑_{i,j} |i⟩⟨j| ⊗ 𝒯(|i⟩⟨j|)` in `M_{dIn * dOut}(ℂ)`. -/
def choiMatrix {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) : Mat (dIn * dOut) :=
  ∑ i : Fin dIn, ∑ j : Fin dIn,
    kronMat (Matrix.single i j (1 : ℂ)) (𝒯.apply (Matrix.single i j (1 : ℂ)))

/-- Partial transpose on the second (`dOut`) subsystem of `M_{dIn * dOut}(ℂ)`. -/
def partialTransposeB {dIn dOut : ℕ} (M : Mat (dIn * dOut)) : Mat (dIn * dOut) :=
  Matrix.of fun r c =>
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    M (finProdFinEquiv (pr.1, pc.2)) (finProdFinEquiv (pc.1, pr.2))

end QuantumChannel

/-- Output `𝒯(|u⟩⟨u|)` is always Hermitian. -/
theorem apply_ketBra_self_isHermitian {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u : Fin dIn → ℂ) :
    (𝒯.apply (ketBra u u)).IsHermitian := by
  unfold QuantumChannel.apply Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hkb : (ketBra u u)ᴴ = ketBra u u := by
    ext i j
    simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
  rw [hkb, Matrix.mul_assoc]

end DepolarizingCriterion
