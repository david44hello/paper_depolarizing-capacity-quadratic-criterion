-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The definitions behind the main theorems

Every definition that a theorem of `DepolarizingCriterion/Paper/Statements.lean` uses stands in this file, in the
order of the paper. `RegistryChallenge.lean` repeats them word for word.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion

--BEGIN
/-! ## Matrices, vectors and states -/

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

/-! ## Channels -/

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

theorem id_trace_preserving (d : ℕ) : ∑ _k : Fin 1, (1 : Mat d)ᴴ * 1 = 1 := by simp

/-- The identity channel on `M_d(ℂ)`. -/
def id (d : ℕ) : QuantumChannel d d where
  numKraus := 1
  kraus := fun _ => 1
  trace_preserving := id_trace_preserving d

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

/-- A channel is antidegradable if there is a channel into two copies of the output system such that each of
the two receivers alone gets the output of `𝒯`. The condition is written for the adjoints. -/
def IsAntidegradable {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) : Prop :=
  ∃ ℰ : QuantumChannel dIn (dOut * dOut),
    (∀ X : Mat dOut, ℰ.adjoint (kronMat X 1) = 𝒯.adjoint X) ∧
    (∀ Y : Mat dOut, ℰ.adjoint (kronMat 1 Y) = 𝒯.adjoint Y)

/-- A channel is PPT if it stays completely positive when the output is transposed: `Z ↦ 𝒯*(Zᵀ)` is again the
adjoint of a channel. In other words, the Choi matrix of `𝒯` has a positive partial transpose. -/
def IsPPT {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) : Prop :=
  ∃ 𝒯' : QuantumChannel dIn dOut, ∀ Z : Mat dOut, 𝒯'.adjoint Z = 𝒯.adjoint Zᵀ

/-- Unnormalized Choi matrix `∑_{i,j} |i⟩⟨j| ⊗ 𝒯(|i⟩⟨j|)` in `M_{dIn * dOut}(ℂ)`. -/
def choiMatrix {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) : Mat (dIn * dOut) :=
  ∑ i : Fin dIn, ∑ j : Fin dIn,
    kronMat (Matrix.single i j (1 : ℂ)) (𝒯.apply (Matrix.single i j (1 : ℂ)))

end QuantumChannel

/-! ## The quadratic criterion and the transition ratio (Section 2) -/

/-- The bound `Φ(Z) Φ(Z)ᴴ ≤ c Φ(Z Zᴴ + Zᴴ Z)` for all output matrices `Z`, with the adjoint `Φ = 𝒯*`. -/
def SatisfiesQuadBound {dIn dOut : ℕ} (c : ℝ) (𝒯 : QuantumChannel dIn dOut) : Prop :=
  ∀ Z : Mat dOut,
    ((c : ℂ) • 𝒯.adjoint (Z * Zᴴ + Zᴴ * Z) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).PosSemidef

/-- The inequality (1) of the paper, `2 Φ(Z) Φ(Z)ᴴ ≤ Φ(Z Zᴴ + Zᴴ Z)` for all output matrices `Z`. -/
def SatisfiesQuadCriterion {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) : Prop :=
  SatisfiesQuadBound (1 / 2 : ℝ) 𝒯

/-- The sum `∑ |(Uᴴ C U)ᵢⱼ|² / (lamᵢ + lamⱼ)` over all `i, j` with `lamᵢ + lamⱼ > 0`, for a unitary `U` whose
columns are an eigenbasis with the eigenvalues `lam`. -/
noncomputable def sldRatioAtBasis {d : ℕ}
    (U : Mat d) (lam : Fin d → ℝ) (C : Mat d) : ℝ :=
  let C' := Uᴴ * C * U
  ∑ i : Fin d, ∑ j : Fin d,
    if 0 < lam i + lam j then Complex.normSq (C' i j) / (lam i + lam j) else 0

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

/-- The transition ratio `R(u, v)` of the paper, equation (2): `ρ = 𝒯(|u⟩⟨u|)`, `C = 𝒯(|v⟩⟨u|)`, and the sum
is taken in an eigenbasis of `ρ`. It does not depend on the choice of the eigenbasis (`sldRatio_basis_indep` in
the library). -/
noncomputable def sldRatio {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ) : ℝ :=
  let hρ := apply_ketBra_self_isHermitian 𝒯 u
  sldRatioAtBasis (hρ.eigenvectorUnitary : Mat dOut) hρ.eigenvalues (𝒯.apply (ketBra v u))

/-- `R_∞`: the supremum of the ratios `R(u, v)` over all block lengths `n ≥ 1` and all orthonormal pairs of
inputs of `𝒯^{⊗n}`. All ratios are at most `1` (`rInfty_bounds` in the library). Without any pair the value is
`0`, as in the paper. -/
noncomputable def rInfty {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ), 0 < n ∧
    ∃ u v : Fin (dIn ^ n) → ℂ, IsOrthonormalPair u v ∧ r = sldRatio (𝒯.tensorPow n) u v }

/-! ## Codes and the capacity -/

/-- The fidelity `⟨x, 𝒯(|x⟩⟨x|) x⟩` of the output of a channel with the pure input `x`. -/
noncomputable def pureFidelity {K : ℕ} (𝒯 : QuantumChannel K K) (x : Fin K → ℂ) : ℝ :=
  (innerC x (𝒯.apply (ketBra x x) *ᵥ x)).re

/-- A code of dimension `K` for `n` uses of `𝒩` with error at most `ε`: an encoder and a decoder, both
channels, such that every pure state of `ℂᴷ` comes back with fidelity at least `1 - ε`. -/
def IsCode {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) (n K : ℕ) (ε : ℝ) : Prop :=
  ∃ (ℰ : QuantumChannel K (dIn ^ n)) (𝒟 : QuantumChannel (dOut ^ n) K),
    ∀ x : Fin K → ℂ, IsUnitVec x → 1 - ε ≤ pureFidelity (𝒟.comp ((𝒩.tensorPow n).comp ℰ)) x

/-- `R` qubits per use are achievable: for every `ε > 0` and all large `n` there is a code for `n` uses
with error at most `ε` whose dimension is at least `2^(n R)`. -/
def IsAchievable {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ K : ℕ, (2 : ℝ) ^ ((n : ℝ) * R) ≤ K ∧ IsCode 𝒩 n K ε

/-- The unassisted quantum capacity `Q(𝒩)` in qubits per use: the supremum of the achievable rates, in
`[0, ∞]`. -/
noncomputable def quantumCapacity {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) : ℝ≥0∞ :=
  ⨆ (R : ℝ) (_ : IsAchievable 𝒩 R), ENNReal.ofReal R

/-! ## The CHSH value and joint measurability (Section 4) -/

/-- The CHSH operator `(A₀ + A₁) ⊗ B₀ + (A₀ - A₁) ⊗ B₁`. -/
def chshOp {dA dB : ℕ} (A0 A1 : Mat dA) (B0 B1 : Mat dB) : Mat (dA * dB) :=
  kronMat (A0 + A1) B0 + kronMat (A0 - A1) B1

/-- The CHSH value `S(ω)` of a state: the supremum of the expectation of the CHSH operator over all Hermitian
contractions on both sides. It has this meaning for states, and the theorems use it for states only. -/
noncomputable def chshScore {dA dB : ℕ} (ω : Mat (dA * dB)) : ℝ :=
  sSup { s : ℝ | ∃ (A0 A1 : Mat dA) (B0 B1 : Mat dB),
    IsHermContraction A0 ∧ IsHermContraction A1 ∧
    IsHermContraction B0 ∧ IsHermContraction B1 ∧
    s = (ω * chshOp A0 A1 B0 B1).trace.re }

/-- The state of a reference and the output when `𝒩` acts on the second half of the state `ρ`. -/
def channelState {a dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) (ρ : Mat (a * dIn)) : Mat (a * dOut) :=
  ((QuantumChannel.id a).tensor 𝒩).apply ρ

/-- The binary measurements with the signed observables `C₀` and `C₁` are jointly measurable: there is one
measurement with four outcomes `(i, j)`, and `i` has the distribution of the first one and `j` that of the
second one. -/
def JointlyMeasurable {d : ℕ} (C₀ C₁ : Mat d) : Prop :=
  ∃ G : Fin 2 → Fin 2 → Mat d, (∀ i j, (G i j).PosSemidef) ∧ ∑ i, ∑ j, G i j = 1 ∧
    C₀ = G 0 0 + G 0 1 - (G 1 0 + G 1 1) ∧ C₁ = G 0 0 + G 1 0 - (G 0 1 + G 1 1)

/-! ## One-way distillation (Section 4) -/

/-- The letters of a word: `Fin (d ^ n)` numbers the words of length `n` over `Fin d`, in the order that
`tensorPow` uses, and `siteLetter d n x r` is the letter of the word `x` at the site `r`. -/
def siteLetter (d : ℕ) : (n : ℕ) → Fin (d ^ n) → Fin n → Fin d
  | 0, _ => fun r => r.elim0
  | n + 1, x => Fin.snoc (α := fun _ => Fin d) (siteLetter d n (finProdFinEquiv.symm x).1)
      (finProdFinEquiv.symm x).2

/-- The index of `(ℂᵃ ⊗ ℂᵇ)^{⊗ n}` that belongs to a word of Alice and a word of Bob, read at the site
`r`. -/
def pairDigit (a b n : ℕ) (idx : Fin (a ^ n * b ^ n)) (r : Fin n) : Fin (a * b) :=
  finProdFinEquiv (siteLetter a n (finProdFinEquiv.symm idx).1 r,
    siteLetter b n (finProdFinEquiv.symm idx).2 r)

/-- The state `ω^{⊗ n}`, with all systems of Alice before all systems of Bob. -/
def statePow {a b : ℕ} (ω : Mat (a * b)) (n : ℕ) : Mat (a ^ n * b ^ n) :=
  Matrix.of fun p q => ∏ r : Fin n, ω (pairDigit a b n p r) (pairDigit a b n q r)

/-- The state with the two parties exchanged. -/
def swapState {a b : ℕ} (ω : Mat (a * b)) : Mat (b * a) :=
  Matrix.of fun p q =>
    ω (finProdFinEquiv ((finProdFinEquiv.symm p).2, (finProdFinEquiv.symm p).1))
      (finProdFinEquiv ((finProdFinEquiv.symm q).2, (finProdFinEquiv.symm q).1))

/-- `(K ⊗ 1) σ (K ⊗ 1)ᴴ`: Alice applies `K`. For a state `σ` and `KᴴK ≤ 1` the trace is the probability of this
outcome. -/
def localFilter {r a b : ℕ} (K : Matrix (Fin r) (Fin a) ℂ) (σ : Mat (a * b)) : Mat (r * b) :=
  kronRect K (1 : Mat b) * σ * (kronRect K (1 : Mat b))ᴴ

/-- A measurement of Alice with the outcomes `Fin L`, given by one Kraus operator for each outcome. -/
def IsInstrument {L r a : ℕ} (K : Fin L → Matrix (Fin r) (Fin a) ℂ) : Prop :=
  ∑ l, (K l)ᴴ * K l = 1

/-- The maximally entangled vector `∑ i, |i i⟩ / √K`, for `K ≥ 1`. -/
noncomputable def maxEntangled (K : ℕ) : Fin (K * K) → ℂ := fun idx =>
  if (finProdFinEquiv.symm idx).1 = (finProdFinEquiv.symm idx).2 then ((Real.sqrt K)⁻¹ : ℝ) else 0

/-- A one-way protocol on `n` copies of `ω` with error at most `ε`: a measurement of Alice with outputs in
`ℂᴷ`, and for every outcome a channel of Bob, such that the average final state has fidelity at least
`1 - ε` with the maximally entangled state of dimension `K`. One Kraus operator for each outcome is no
restriction: Alice can send a finer outcome, and Bob can ignore it. -/
def IsOneWayProtocol {a b : ℕ} (ω : Mat (a * b)) (n K : ℕ) (ε : ℝ) : Prop :=
  ∃ (L : ℕ) (A : Fin L → Matrix (Fin K) (Fin (a ^ n)) ℂ) (ℬ : Fin L → QuantumChannel (b ^ n) K),
    IsInstrument A ∧
      1 - ε ≤ (innerC (maxEntangled K)
        ((∑ l, ((QuantumChannel.id K).tensor (ℬ l)).apply (localFilter (A l) (statePow ω n))) *ᵥ
          maxEntangled K)).re

/-- `R` Bell pairs per copy are achievable: for every `ε > 0` and all large `n` there is a one-way protocol
on `n` copies with error at most `ε` whose dimension is at least `2^(n R)`. -/
def IsOneWayRate {a b : ℕ} (ω : Mat (a * b)) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ K : ℕ, (2 : ℝ) ^ ((n : ℝ) * R) ≤ K ∧ IsOneWayProtocol ω n K ε

/-- The distillable entanglement `D_→(ω)` with communication from Alice to Bob, in Bell pairs per copy: the
supremum of the achievable rates, in `[0, ∞]`. -/
noncomputable def distillableTo {a b : ℕ} (ω : Mat (a * b)) : ℝ≥0∞ :=
  ⨆ (R : ℝ) (_ : IsOneWayRate ω R), ENNReal.ofReal R

/-- The distillable entanglement `D_←(ω)` with communication from Bob to Alice. -/
noncomputable def distillableFrom {a b : ℕ} (ω : Mat (a * b)) : ℝ≥0∞ :=
  distillableTo (swapState ω)

/-- An operation of Alice alone that may fail, given by its Kraus operators: `∑ KᴴK ≤ 1`. -/
def IsFilter {m r a : ℕ} (K : Fin m → Matrix (Fin r) (Fin a) ℂ) : Prop :=
  (1 - ∑ l, (K l)ᴴ * K l).PosSemidef

/-- The state after the filter, not normalized: the trace is the probability of success. -/
def filtered {m r a b : ℕ} (K : Fin m → Matrix (Fin r) (Fin a) ℂ) (σ : Mat (a * b)) : Mat (r * b) :=
  ∑ l, localFilter (K l) σ

/-- The matrix of coefficients of a vector of `ℂᵃ ⊗ ℂʳ`. -/
def coefficientMatrix {a r : ℕ} (ψ : Fin (a * r) → ℂ) : Matrix (Fin a) (Fin r) ℂ :=
  Matrix.of fun i j => ψ (finProdFinEquiv (i, j))

/-- The joint state of the reference and the output when `𝒯` acts on the second half of the pure state
`ψ`. -/
def referenceOutput {r dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (ψ : Fin (r * dIn) → ℂ) :
    Mat (r * dOut) :=
  ((QuantumChannel.id r).tensor 𝒯).apply (ketBra ψ ψ)

/-- `ω` is the output of the channel `𝒯` on the second half of the pure state `ψ`, and the Schmidt rank of
`ψ` is the full input dimension of `𝒯`: its matrix of coefficients has a left inverse. Here `r` is the rank of
Alice's marginal of `ω`, and `𝒯` is unique up to a unitary on its input. -/
def IsChannelOf {a b r : ℕ} (ω : Mat (a * b)) (𝒯 : QuantumChannel r b) (ψ : Fin (a * r) → ℂ) : Prop :=
  IsUnitVec ψ ∧ (∃ N : Matrix (Fin r) (Fin a) ℂ, N * coefficientMatrix ψ = 1) ∧ ω = referenceOutput 𝒯 ψ

/-! ## The two channels of Section 5 -/

/-- The sum of the products of the six binary digits of `i` and `j`. -/
def walshDotParity (i j : Fin 64) : ℕ :=
  ∑ b : Fin 6, ((i.val / 2 ^ b.val) % 2) * ((j.val / 2 ^ b.val) % 2)

/-- The sign `h_{ij} = (-1)^{i · j}` for indices with six binary digits. -/
def walshSign (i j : Fin 64) : ℂ :=
  if walshDotParity i j % 2 = 0 then 1 else -1

/-- The signed swap `U_W = ∑ h_{ij} |i j⟩⟨j i|`. -/
def walshSwapU : Mat (64 * 64) :=
  Matrix.of fun r c =>
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    if pr.1 = pc.2 ∧ pr.2 = pc.1 then walshSign pr.1 pr.2 else 0

/-- The projector `D = ∑ |i i⟩⟨i i|`. -/
def walshDiagD : Mat (64 * 64) :=
  Matrix.of fun r c =>
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    if pr.1 = pr.2 ∧ pr = pc then 1 else 0

/-- Normalized Choi matrix `J` of the Section 5 Walsh PPT channel on `AB ⊗ A'B'`
(ordered `(key_A, shield_A')` × `(key_B, shield_B')`, i.e., `Fin ((2 * 64) * (2 * 64))`),
with `d = 64`, `q = 1/8`, `G = I/d²`, `X = U_W/d²`, `Y = D/d^{3/2}`:
`J = (1 / (2(1 + q))) [[G, 0, 0, X], [0, Y, 0, 0], [0, 0, Y, 0], [Xᴴ, 0, 0, G]]`. -/
noncomputable def walshChoiJ : Mat ((2 * 64) * (2 * 64)) :=
  Matrix.of fun r c =>
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    let aR := (finProdFinEquiv.symm pr.1).1
    let a'R := (finProdFinEquiv.symm pr.1).2
    let bR := (finProdFinEquiv.symm pr.2).1
    let b'R := (finProdFinEquiv.symm pr.2).2
    let aC := (finProdFinEquiv.symm pc.1).1
    let a'C := (finProdFinEquiv.symm pc.1).2
    let bC := (finProdFinEquiv.symm pc.2).1
    let b'C := (finProdFinEquiv.symm pc.2).2
    let idxR := finProdFinEquiv (a'R, b'R)
    let idxC := finProdFinEquiv (a'C, b'C)
    let coeff : ℂ := (4 : ℂ) / (9 : ℂ) -- 1 / (2 * (1 + 1/8)) = 4 / 9
    let G_val : ℂ := (1 / (4096 : ℂ)) * (1 : Mat (64 * 64)) idxR idxC
    let X_val : ℂ := (1 / (4096 : ℂ)) * walshSwapU idxR idxC
    let Xdag_val : ℂ := (1 / (4096 : ℂ)) * walshSwapUᴴ idxR idxC
    let Y_val : ℂ := (1 / (512 : ℂ)) * walshDiagD idxR idxC
    coeff *
      if aR = 0 ∧ bR = 0 ∧ aC = 0 ∧ bC = 0 then G_val
      else if aR = 0 ∧ bR = 0 ∧ aC = 1 ∧ bC = 1 then X_val
      else if aR = 1 ∧ bR = 1 ∧ aC = 0 ∧ bC = 0 then Xdag_val
      else if aR = 1 ∧ bR = 1 ∧ aC = 1 ∧ bC = 1 then G_val
      else if aR = 0 ∧ bR = 1 ∧ aC = 0 ∧ bC = 1 then Y_val
      else if aR = 1 ∧ bR = 0 ∧ aC = 1 ∧ bC = 0 then Y_val
      else 0

/-- Kraus operators of the `d`-dimensional 50%-erasure channel `ℰ_{1/2} : M_d → M_{d+1}`,
mapping `ρ ↦ (1/2) (ρ ⊕ 0) + (1/2) Tr(ρ) |d⟩⟨d|`. -/
noncomputable def erasure50Kraus (d : ℕ) : Fin (d + 1) → Matrix (Fin (d + 1)) (Fin d) ℂ :=
  fun k =>
    if k.val < d then
      Matrix.of fun r c =>
        if r.val = d ∧ c.val = k.val then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
    else
      Matrix.of fun r c =>
        if r.val = c.val then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

theorem erasure50_trace_preserving (d : ℕ) :
    ∑ k : Fin (d + 1), (erasure50Kraus d k)ᴴ * erasure50Kraus d k = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    rw [← mul_inv, h2]
  ext i j
  rw [Matrix.sum_apply, Fin.sum_univ_castSucc]
  have hlast : ((erasure50Kraus d (Fin.last d))ᴴ * erasure50Kraus d (Fin.last d)) i j =
      if i = j then (2 : ℂ)⁻¹ else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, erasure50Kraus, Fin.val_last,
      lt_self_iff_false, ↓reduceIte, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.castSucc i)]
    · by_cases hij : i = j
      · subst hij
        simp [hsq]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hne]
    · intro r _ hr
      have hne : r.val ≠ i.val := fun h => hr (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcast : (∑ k : Fin d, ((erasure50Kraus d k.castSucc)ᴴ * erasure50Kraus d k.castSucc) i j) =
      if i = j then (2 : ℂ)⁻¹ else 0 := by
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, erasure50Kraus,
        Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Matrix.of_apply]
      rw [Finset.sum_eq_single (Fin.last d)]
      · by_cases hij : i = j
        · subst hij
          simp [hsq]
        · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
          simp [hij, hne]
      · intro r _ hr
        have hne : r.val ≠ d := fun h => hr (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hki
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, erasure50Kraus,
        Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Matrix.of_apply]
      apply Finset.sum_eq_zero
      intro r _
      have hne : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hcast, hlast]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.one_apply_eq]
    ring
  · simp [hij, Matrix.one_apply_ne hij]

/-- `d`-dimensional 50%-erasure channel `ℰ_{1/2}`. -/
noncomputable def erasure50Channel (d : ℕ) : QuantumChannel d (d + 1) where
  numKraus := d + 1
  kraus := erasure50Kraus d
  trace_preserving := erasure50_trace_preserving d

/-! ## The qubit depolarizing channel (Section 6) -/

/-- Pauli identity matrix `I`. -/
def pauliI : Mat 2 := !![1, 0; 0, 1]

/-- Pauli `X` matrix. -/
def pauliX : Mat 2 := !![0, 1; 1, 0]

/-- Pauli `Y` matrix. -/
def pauliY : Mat 2 := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `Z` matrix. -/
def pauliZ : Mat 2 := !![1, 0; 0, -1]

/-- The four Kraus operators of the depolarizing channel `D_t`: `√((1 + 3t)/4) I`, `√((1 - t)/4) X`,
`√((1 - t)/4) Y`, `√((1 - t)/4) Z`. -/
noncomputable def depolKraus (t : ℝ) : Fin 4 → Mat 2
  | ⟨0, _⟩ => ((Real.sqrt ((1 + 3 * t) / 4) : ℝ) : ℂ) • pauliI
  | ⟨1, _⟩ => ((Real.sqrt ((1 - t) / 4) : ℝ) : ℂ) • pauliX
  | ⟨2, _⟩ => ((Real.sqrt ((1 - t) / 4) : ℝ) : ℂ) • pauliY
  | ⟨3, _⟩ => ((Real.sqrt ((1 - t) / 4) : ℝ) : ℂ) • pauliZ

theorem pauliI_conjTranspose_mul : pauliIᴴ * pauliI = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_conjTranspose_mul : pauliXᴴ * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliY_conjTranspose_mul : pauliYᴴ * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_conjTranspose_mul : pauliZᴴ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem depol_trace_preserving (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ k : Fin 4, (depolKraus t k)ᴴ * depolKraus t k = 1 := by
  have h0 : 0 ≤ (1 + 3 * t) / 4 := by linarith
  have h1 : 0 ≤ (1 - t) / 4 := by linarith
  have hsq : ∀ (r : ℝ) (P : Mat 2), Pᴴ * P = 1 →
      (((r : ℂ) • P)ᴴ * ((r : ℂ) • P)) = ((r * r : ℝ) : ℂ) • (1 : Mat 2) := by
    intro r P hP
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, hP, smul_smul, Complex.ofReal_mul]
  rw [Fin.sum_univ_four]
  simp only [depolKraus]
  rw [hsq _ pauliI pauliI_conjTranspose_mul,
      hsq _ pauliX pauliX_conjTranspose_mul,
      hsq _ pauliY pauliY_conjTranspose_mul,
      hsq _ pauliZ pauliZ_conjTranspose_mul,
      Real.mul_self_sqrt h0, Real.mul_self_sqrt h1,
      ← add_smul, ← add_smul, ← add_smul]
  have hcoeff : (((1 + 3 * t) / 4 : ℝ) : ℂ) + (((1 - t) / 4 : ℝ) : ℂ) +
      (((1 - t) / 4 : ℝ) : ℂ) + (((1 - t) / 4 : ℝ) : ℂ) = 1 := by
    push_cast; ring
  rw [hcoeff, one_smul]

/-- The qubit depolarizing channel `D_t(A) = t A + (1 - t) Tr(A) I / 2` of visibility `0 ≤ t ≤ 1`, given by its
Kraus operators. The formula is the theorem `depolChannel_apply`. The total Pauli error probability is
`3 (1 - t) / 4`. -/
noncomputable def depolChannel (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : QuantumChannel 2 2 where
  numKraus := 4
  kraus := depolKraus t
  trace_preserving := depol_trace_preserving t ht0 ht1

/-- The Bell vector `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`. -/
noncomputable def bellPhiPlus : Fin (2 * 2) → ℂ :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    if p.1 = p.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- The state `t |Φ⁺⟩⟨Φ⁺| + (1 - t) I / 4`, the normalized Choi matrix of `D_t`. A unitary on one qubit turns
it into the two-qubit Werner state of visibility `t`. -/
noncomputable def wernerState (t : ℝ) : Mat (2 * 2) :=
  (t : ℂ) • ketBra bellPhiPlus bellPhiPlus + (((1 - t) / 4 : ℝ) : ℂ) • (1 : Mat (2 * 2))

/-- The number of ones among the `n` lowest binary digits of `x`. -/
def hammingWeight (n x : ℕ) : ℕ :=
  ∑ b : Fin n, (x / 2 ^ b.val) % 2

/-- The vector `α |0⋯0⟩ + β |1⋯1⟩` of `n ≥ 1` qubits. -/
def repVec (n : ℕ) (α β : ℂ) : Fin (2 ^ n) → ℂ :=
  fun idx =>
    if idx.val = 0 then α
    else if idx.val + 1 = 2 ^ n then β
    else 0

/-- The number `R_n^rep` of Section 6.2,
`1/2 - ∑_b (pq)ⁿ / (a_b + a_b̄) + t²ⁿ / (2 (pⁿ + qⁿ))` with `p = (1 + t)/2`, `q = (1 - t)/2` and
`a_b = p^(n - |b|) q^|b|`. -/
noncomputable def repMaxRatio (n : ℕ) (t : ℝ) : ℝ :=
  1 / 2
    - ∑ b : Fin (2 ^ n),
        ((1 - t ^ 2) / 4) ^ n /
          (((1 + t) / 2) ^ (n - hammingWeight n b.val) *
              ((1 - t) / 2) ^ (hammingWeight n b.val) +
            ((1 + t) / 2) ^ (hammingWeight n b.val) *
              ((1 - t) / 2) ^ (n - hammingWeight n b.val))
    + t ^ (2 * n) / (2 * (((1 + t) / 2) ^ n + ((1 - t) / 2) ^ n))

/-- The product `U_1 ⊗ ⋯ ⊗ U_n` of matrices on the single sites, in the order of `tensorPow`. -/
def siteTensor {d : ℕ} : (n : ℕ) → (Fin n → Mat d) → Mat (d ^ n)
  | 0, _ => 1
  | n + 1, U => kronMat (siteTensor n fun r => U r.castSucc) (U (Fin.last n))

/-- `M(𝒯, u)` of Section 6.3: the supremum of `R(u, v)` over all unit vectors `v`. -/
noncomputable def maxRatioAt {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u : Fin dIn → ℂ) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin dIn → ℂ, IsUnitVec v ∧ r = sldRatio 𝒯 u v }

/-- `u` is a product of a vector on the sites `S` and a vector on the other sites. -/
def FactorsOver {n : ℕ} (u : Fin (2 ^ n) → ℂ) (S : Finset (Fin n)) : Prop :=
  ∃ (a : ({i // i ∈ S} → Fin 2) → ℂ) (w : ({i // i ∉ S} → Fin 2) → ℂ), ∀ x : Fin n → Fin 2,
    u (finFunctionFinEquiv x) = a (fun i => x i) * w (fun i => x i)

/-- The Dicke state `|D_k⟩` of `n` qubits: the normalized sum of all words with `k` ones, for `k ≤ n`. -/
noncomputable def dickeVec (n k : ℕ) : Fin (2 ^ n) → ℂ :=
  fun idx =>
    if hammingWeight n idx.val = k then
      ((1 / Real.sqrt (Nat.choose n k : ℝ) : ℝ) : ℂ)
    else 0

/-- The polynomial `320 x⁵ + 776 x⁴ + 752 x³ + 195 x² - 234 x - 81` of Section 6.4. -/
def w3Quintic (x : ℝ) : ℝ :=
  320 * x ^ 5 + 776 * x ^ 4 + 752 * x ^ 3 + 195 * x ^ 2 - 234 * x - 81

/-- The integer vector `U` of Section 6.5. -/
def tiltedU : Fin 8 → ℤ := ![0, 52, 52, 0, 52, 0, 0, 5]

/-- The integer vector `V` of Section 6.5. -/
def tiltedV : Fin 8 → ℤ := ![-5, 0, 0, 72, 0, 72, 72, 0]

/-- The integer matrix `W` of Section 6.5. -/
def tiltedW : Matrix (Fin 8) (Fin 8) ℤ :=
  ![ ![0, -596, -596, 0, -596, 0, 0, -42],
     ![2727, 0, 0, -182, 0, -182, -355, 0],
     ![2727, 0, 0, -182, 0, -355, -182, 0],
     ![0, 11241, 11241, 0, -1731, 0, 0, 1147],
     ![2727, 0, 0, -355, 0, -182, -182, 0],
     ![0, 11241, -1731, 0, 11241, 0, 0, 1147],
     ![0, -1731, 11241, 0, 11241, 0, 0, 1147],
     ![-1510, 0, 0, 11601, 0, 11601, 11601, 0] ]

/-! ## Adjacent Dicke pairs (Section 7) -/

/-- The transition ratio of the adjacent Dicke pair `|D_k⟩`, `|D_{k+1}⟩` of `n` qubits through `D_t^{⊗n}`. -/
noncomputable def dickeRatio (n k : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ℝ :=
  sldRatio ((depolChannel t ht0 ht1).tensorPow n) (dickeVec n k) (dickeVec n (k + 1))

--END
end DepolarizingCriterion
