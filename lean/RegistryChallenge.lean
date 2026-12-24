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
# A quadratic criterion for the quantum capacity, CHSH violations and the depolarizing channel

The main theorems of the paper *A Universal Quadratic Criterion and Three-Use Witness Prove Positive Depolarizing
Capacity and Dimension-Free Distillation* by Dave Goel, Sections 2 and 4 to 7. The file imports Mathlib only.

* First come the definitions: channels in Kraus form, the transition ratio, codes and the capacity, the CHSH value,
  one-way protocols and the distillable entanglement, and the channels and vectors of Sections 5 to 7.
* Then come 29 theorems with open proofs. The library `DepolarizingCriterion` proves them.
* Six short lemmas among the definitions have open proofs too, because the next definition needs them. The library
  proves them as well.

No theorem has a published result as a hypothesis. The library proves what it needs of the coding theorem of Lloyd,
Shor and Devetak and of the formula of Devetak and Winter for one-way distillation.

All dimensions are natural numbers and may be zero where a theorem does not exclude it. Capacities and rates are
suprema in `[0, ∞]`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion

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

/-- The identity channel preserves the trace. The next definition needs this. -/
theorem id_trace_preserving (d : ℕ) : ∑ _k : Fin 1, (1 : Mat d)ᴴ * 1 = 1 := by
  sorry

/-- The identity channel on `M_d(ℂ)`. -/
def id (d : ℕ) : QuantumChannel d d where
  numKraus := 1
  kraus := fun _ => 1
  trace_preserving := id_trace_preserving d

/-- A composition of channels preserves the trace. The next definition needs this. -/
theorem comp_trace_preserving {dIn dMid dOut : ℕ}
    (𝒯₂ : QuantumChannel dMid dOut) (𝒯₁ : QuantumChannel dIn dMid) :
    ∑ k : Fin (𝒯₂.numKraus * 𝒯₁.numKraus),
      (𝒯₂.kraus (finProdFinEquiv.symm k).1 * 𝒯₁.kraus (finProdFinEquiv.symm k).2)ᴴ *
      (𝒯₂.kraus (finProdFinEquiv.symm k).1 * 𝒯₁.kraus (finProdFinEquiv.symm k).2) = 1 := by
  sorry

/-- Sequential composition `𝒯₂ ∘ 𝒯₁` of quantum channels. -/
def comp {dIn dMid dOut : ℕ}
    (𝒯₂ : QuantumChannel dMid dOut) (𝒯₁ : QuantumChannel dIn dMid) :
    QuantumChannel dIn dOut where
  numKraus := 𝒯₂.numKraus * 𝒯₁.numKraus
  kraus := fun k =>
    let p := finProdFinEquiv.symm k
    𝒯₂.kraus p.1 * 𝒯₁.kraus p.2
  trace_preserving := comp_trace_preserving 𝒯₂ 𝒯₁

/-- A tensor product of channels preserves the trace. The next definition needs this. -/
theorem tensor_trace_preserving {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ}
    (𝒯₁ : QuantumChannel dIn₁ dOut₁) (𝒯₂ : QuantumChannel dIn₂ dOut₂) :
    ∑ k : Fin (𝒯₁.numKraus * 𝒯₂.numKraus),
      (kronRect (𝒯₁.kraus (finProdFinEquiv.symm k).1)
        (𝒯₂.kraus (finProdFinEquiv.symm k).2))ᴴ *
      kronRect (𝒯₁.kraus (finProdFinEquiv.symm k).1)
        (𝒯₂.kraus (finProdFinEquiv.symm k).2) = 1 := by
  sorry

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
  sorry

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

/-- The erasure channel preserves the trace. The next definition needs this. -/
theorem erasure50_trace_preserving (d : ℕ) :
    ∑ k : Fin (d + 1), (erasure50Kraus d k)ᴴ * erasure50Kraus d k = 1 := by
  sorry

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

/-- The depolarizing channel preserves the trace. The next definition needs this. -/
theorem depol_trace_preserving (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ k : Fin 4, (depolKraus t k)ᴴ * depolKraus t k = 1 := by
  sorry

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

namespace Paper

/-! ## Section 2: the quadratic criterion -/

/-- **Theorem (quadratic criterion), Section 2.** For every channel the capacity is zero if and only if every
tensor power with `n ≥ 1` factors satisfies the inequality (1), and it is positive if and only if on some finite block an orthonormal
pair of inputs has a ratio (2) above `1/2`. -/
theorem quadratic_criterion {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) :
    (quantumCapacity 𝒩 = 0 ↔ ∀ n : ℕ, 0 < n → SatisfiesQuadCriterion (𝒩.tensorPow n)) ∧
      (0 < quantumCapacity 𝒩 ↔ ∃ n : ℕ, 0 < n ∧ ∃ u v : Fin (dIn ^ n) → ℂ,
        IsOrthonormalPair u v ∧ 1 / 2 < sldRatio (𝒩.tensorPow n) u v) := by
  sorry

/-- **One block, Section 2.1.** The inequality (1) for all output matrices says the same as `R(u, v) ≤ 1/2` for all
orthonormal pairs of inputs. -/
theorem fixed_block_criterion {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) :
    SatisfiesQuadCriterion 𝒯 ↔ ∀ u v : Fin dIn → ℂ, IsOrthonormalPair u v → sldRatio 𝒯 u v ≤ 1 / 2 := by
  sorry

/-- **The trichotomy, Section 2.4.** For every channel with an input of at least one level, `R_∞` is `0` exactly
for the replacement channels, `1/2` exactly for all other channels of capacity zero, and `1` exactly for the
channels of positive capacity. -/
theorem trichotomy {dIn dOut : ℕ} (hdIn : 1 ≤ dIn) (𝒩 : QuantumChannel dIn dOut) :
    (rInfty 𝒩 = 0 ↔ 𝒩.IsReplacement) ∧
      (rInfty 𝒩 = 1 / 2 ↔ quantumCapacity 𝒩 = 0 ∧ ¬ 𝒩.IsReplacement) ∧
      (rInfty 𝒩 = 1 ↔ 0 < quantumCapacity 𝒩) := by
  sorry

/-! ## Section 4: CHSH violations -/

/-- **Theorem (one-way distillation at every strict CHSH violation), Section 4.** For every `δ > 0` there is a
number `f > 0`, independent of both dimensions, such that `D_→(ω) ≥ f` and `D_←(ω) ≥ f` for every state `ω` with
`S(ω) ≥ 2 + δ`. (No state has `S(ω) > 2√2`, so the statement has content for `δ ≤ 2√2 - 2`.) -/
theorem distillation_of_chsh_violation {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℝ, 0 < f ∧ ∀ {a b : ℕ} (ω : Mat (a * b)), IsDensityMatrix ω → 2 + δ ≤ chshScore ω →
      ENNReal.ofReal f ≤ min (distillableTo ω) (distillableFrom ω) := by
  sorry

/-- **Capacity zero and CHSH, Section 4.1.** The capacity is zero exactly when no power `n ≥ 1` of the channel, applied to
one side of any joint state, permits a CHSH violation. -/
theorem capacity_zero_iff_no_chsh_violation {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) :
    quantumCapacity 𝒩 = 0 ↔ ∀ n : ℕ, 0 < n → ∀ {a : ℕ} (ρ : Mat (a * dIn ^ n)), IsDensityMatrix ρ →
      chshScore (channelState (𝒩.tensorPow n) ρ) ≤ 2 := by
  sorry

/-- **Capacity zero and joint measurability, Section 4.1.** The capacity is zero exactly when for every `n ≥ 1` the
adjoint of `𝒩^{⊗n}` makes every pair of binary measurements jointly measurable. -/
theorem capacity_zero_iff_jointly_measurable {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) :
    quantumCapacity 𝒩 = 0 ↔ ∀ n : ℕ, 0 < n → ∀ B₀ B₁ : Mat (dOut ^ n), IsHermContraction B₀ →
      IsHermContraction B₁ →
        JointlyMeasurable ((𝒩.tensorPow n).adjoint B₀) ((𝒩.tensorPow n).adjoint B₁) := by
  sorry

/-- **The filter criterion, Section 4.2.** `D_→(ω) > 0` holds exactly when on some finite number `n` of copies
there is a filter of Alice alone that succeeds with a probability `p > 0` and leaves a state with a CHSH
violation. -/
theorem distillable_iff_filter {a b : ℕ} {ω : Mat (a * b)}
    (hω : IsDensityMatrix ω) :
    0 < distillableTo ω ↔ ∃ (n m r : ℕ) (K : Fin m → Matrix (Fin r) (Fin (a ^ n)) ℂ) (p : ℝ), 0 < n ∧
      IsFilter K ∧ 0 < p ∧ (filtered K (statePow ω n)).trace = p ∧
        2 < chshScore (((p⁻¹ : ℝ) : ℂ) • filtered K (statePow ω n)) := by
  sorry

/-- **States and channels, Section 4.2.** Every state `ω` is the output of a channel `𝒯` on one half of a pure
state whose Schmidt rank is the input dimension of `𝒯`. For every such channel there is a filter `K` of Alice that
succeeds with a probability `p > 0` and leaves the normalized Choi matrix of `𝒯`, and `D_→(ω) > 0` holds exactly
when `Q(𝒯) > 0`. -/
theorem distillable_iff_channel_capacity {a b : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω) :
    (∃ (r : ℕ) (𝒯 : QuantumChannel r b) (ψ : Fin (a * r) → ℂ), IsChannelOf ω 𝒯 ψ) ∧
      ∀ {r : ℕ} (𝒯 : QuantumChannel r b) (ψ : Fin (a * r) → ℂ), IsChannelOf ω 𝒯 ψ →
        (∃ (K : Matrix (Fin r) (Fin a) ℂ) (p : ℝ), 0 < p ∧ (1 - Kᴴ * K).PosSemidef ∧
          localFilter K ω = ((p / r : ℝ) : ℂ) • 𝒯.choiMatrix) ∧
        (0 < distillableTo ω ↔ 0 < quantumCapacity 𝒯) := by
  sorry

/-- **The threshold is sharp, Section 4.3.** A product state reaches the CHSH value two, and both rates are
zero. -/
theorem chsh_threshold_sharp {a b : ℕ} {ρ : Mat a} {σ : Mat b} (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) :
    chshScore (kronMat ρ σ) = 2 ∧ distillableTo (kronMat ρ σ) = 0 ∧ distillableFrom (kronMat ρ σ) = 0 := by
  sorry

/-- **A rate for channels, Section 4.4.** For every `δ > 0` there is a number `f > 0`, independent of all
dimensions, such that `Q(𝒩) ≥ f` for every channel that permits a CHSH value of at least `2 + δ` on one use with
some joint input. -/
theorem capacity_of_chsh_violation {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℝ, 0 < f ∧ ∀ {a dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) (ρ : Mat (a * dIn)),
      IsDensityMatrix ρ → 2 + δ ≤ chshScore (channelState 𝒩 ρ) → ENNReal.ofReal f ≤ quantumCapacity 𝒩 := by
  sorry

/-! ## Section 5: channels of capacity zero and superactivation -/

/-- **Two classes of capacity zero, Section 5.** Every power `n ≥ 1` of a PPT channel and of an antidegradable
channel satisfies the inequality (1), and the capacity is zero. -/
theorem capacity_zero_of_ppt_or_antidegradable {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut)
    (h : 𝒩.IsPPT ∨ 𝒩.IsAntidegradable) :
    (∀ n : ℕ, 0 < n → SatisfiesQuadCriterion (𝒩.tensorPow n)) ∧ quantumCapacity 𝒩 = 0 := by
  sorry

/-- **Superactivation, Section 5.** There is a PPT channel `𝒲` whose normalized Choi matrix is the matrix `J` of
the paper (`d = 64`). The erasure channel on 64 levels with erasure probability `1/2` is antidegradable. Both have
capacity zero. One use of the product, with an encoder and a decoder, gives the pair `|+⟩`, `|-⟩` the ratio
`763/1296 > 1/2`, so the product violates (1), and it has positive capacity. -/
theorem superactivation :
    ∃ 𝒲 : QuantumChannel (2 * 64) (2 * 64),
      ((1 / (128 : ℝ) : ℝ) : ℂ) • 𝒲.choiMatrix = walshChoiJ ∧ 𝒲.IsPPT ∧
      (erasure50Channel 64).IsAntidegradable ∧
      quantumCapacity 𝒲 = 0 ∧ quantumCapacity (erasure50Channel 64) = 0 ∧
      (∃ (dD : ℕ) (ℰ : QuantumChannel 2 (2 * 64 * 64)) (𝒟 : QuantumChannel (2 * 64 * (64 + 1)) dD),
        sldRatio (𝒟.comp ((𝒲.tensor (erasure50Channel 64)).comp ℰ))
          ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
          ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)] = 763 / 1296) ∧
      ¬ SatisfiesQuadCriterion (𝒲.tensor (erasure50Channel 64)) ∧
      0 < quantumCapacity (𝒲.tensor (erasure50Channel 64)) := by
  sorry

/-! ## Section 6: the qubit depolarizing channel -/

/-- **The channel `D_t`.** The Kraus operators of `depolChannel` give `D_t(A) = t A + (1 - t) Tr(A) I / 2`. -/
theorem depolChannel_apply (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (A : Mat 2) :
    (depolChannel t h₀ h₁).apply A = (t : ℂ) • A + (((1 - t) / 2 : ℝ) : ℂ) • A.trace • (1 : Mat 2) := by
  sorry

/-- **One and two uses, Section 6.1.** For `0 < t < 1` and every fixed unit vector `u`, the maximum of the ratio
(2) over the unit vectors orthogonal to `u` is `t²`, for one use and for two uses. -/
theorem one_and_two_uses {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    (∀ u : Fin 2 → ℂ, IsUnitVec u →
      IsGreatest {r : ℝ | ∃ v, IsOrthonormalPair u v ∧ r = sldRatio (depolChannel t h₀.le h₁.le) u v}
        (t ^ 2)) ∧
    (∀ u : Fin (2 ^ 2) → ℂ, IsUnitVec u →
      IsGreatest {r : ℝ | ∃ v, IsOrthonormalPair u v ∧
        r = sldRatio ((depolChannel t h₀.le h₁.le).tensorPow 2) u v} (t ^ 2)) := by
  sorry

/-- **Repetition subspaces, Section 6.2.** The pairs are the orthonormal pairs in the span of `|0⋯0⟩` and `|1⋯1⟩`,
for `n ≥ 1` uses. (a) For `0 < t < 1` the maximum of their ratios is `R_n^rep`. (b) For `0 ≤ t ≤ 1/√2` every ratio
is at most `1/2`. (c) At `t = 1/√2` the maximum is `1/2` for `n = 1, 2, 3` and below `1/2` for `n ≥ 4`. (d) The
formula for `n = 3` and `0 < t < 1`, and `R_3^rep > t²` for `0 < t < 1/√2`. -/
theorem repetition_subspace :
    (∀ n : ℕ, 0 < n → ∀ (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1),
      IsGreatest {r : ℝ | ∃ α₁ β₁ α₂ β₂ : ℂ, IsOrthonormalPair (repVec n α₁ β₁) (repVec n α₂ β₂) ∧
        r = sldRatio ((depolChannel t h₀.le h₁.le).tensorPow n) (repVec n α₁ β₁) (repVec n α₂ β₂)}
        (repMaxRatio n t)) ∧
    (∀ n : ℕ, 0 < n → ∀ (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1), t ≤ 1 / Real.sqrt 2 → ∀ α₁ β₁ α₂ β₂ : ℂ,
      IsOrthonormalPair (repVec n α₁ β₁) (repVec n α₂ β₂) →
        sldRatio ((depolChannel t h₀ h₁).tensorPow n) (repVec n α₁ β₁) (repVec n α₂ β₂) ≤ 1 / 2) ∧
    (∀ n : ℕ, 0 < n → (n ≤ 3 → repMaxRatio n (1 / Real.sqrt 2) = 1 / 2) ∧
      (4 ≤ n → repMaxRatio n (1 / Real.sqrt 2) < 1 / 2)) ∧
    (∀ t : ℝ, 0 < t → t < 1 →
      repMaxRatio 3 t - 1 / 2 = (2 * t ^ 2 - 1) * (1 + t ^ 2) ^ 2 / (2 * (1 + 3 * t ^ 2)) ∧
      (t < 1 / Real.sqrt 2 → t ^ 2 < repMaxRatio 3 t)) := by
  sorry

/-- **Rotations and spectators, Section 6.2.** Let `U_r` be unitary matrices on the single sites, and let `w` be a
unit vector, the fixed input of a further channel `ℬ`. (a) For `0 ≤ t ≤ 1` they do not change the ratio of any two
inputs `u`, `v` of `n` uses. (b) So for `n ≥ 1` and `0 ≤ t ≤ 1/√2` the ratio of an orthonormal pair of a
repetition subspace is still at most `1/2`. -/
theorem rotations_and_spectators {n : ℕ} {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (U : Fin n → Mat 2)
    (hU : ∀ r, (U r)ᴴ * U r = 1) {dIn dOut : ℕ} (ℬ : QuantumChannel dIn dOut) {w : Fin dIn → ℂ}
    (hw : IsUnitVec w) :
    (∀ u v : Fin (2 ^ n) → ℂ,
      sldRatio (((depolChannel t h₀ h₁).tensorPow n).tensor ℬ) (kronVec (siteTensor n U *ᵥ u) w)
        (kronVec (siteTensor n U *ᵥ v) w) = sldRatio ((depolChannel t h₀ h₁).tensorPow n) u v) ∧
    (0 < n → t ≤ 1 / Real.sqrt 2 → ∀ α₁ β₁ α₂ β₂ : ℂ,
      IsOrthonormalPair (repVec n α₁ β₁) (repVec n α₂ β₂) →
        sldRatio (((depolChannel t h₀ h₁).tensorPow n).tensor ℬ)
          (kronVec (siteTensor n U *ᵥ repVec n α₁ β₁) w)
          (kronVec (siteTensor n U *ᵥ repVec n α₂ β₂) w) ≤ 1 / 2) := by
  sorry

/-- **Proposition of Section 6.3.** For `0 ≤ t ≤ 1/√2` and unit vectors `a` and `w`, one or two uses of the
depolarizing channel beside any channel `ℬ` do not change the maximal ratio, if the base vector is the product
`a ⊗ w`. The second vector is any unit vector of the whole system. -/
theorem product_base_factor_removal {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (ht : t ≤ 1 / Real.sqrt 2) {k : ℕ}
    (hk : k = 1 ∨ k = 2) {dIn dOut : ℕ} (ℬ : QuantumChannel dIn dOut) {a : Fin (2 ^ k) → ℂ}
    {w : Fin dIn → ℂ} (ha : IsUnitVec a) (hw : IsUnitVec w) :
    maxRatioAt (((depolChannel t h₀ h₁).tensorPow k).tensor ℬ) (kronVec a w) = maxRatioAt ℬ w := by
  sorry

/-- **A shortest violation has no small factor, Section 6.3.** For `0 ≤ t ≤ 1/√2`: if `n` uses have an orthonormal
pair with a ratio above `1/2` and no smaller number of uses has one, then the base vector of the pair has no
separate factor on one site and none on two sites. -/
theorem shortest_violation_no_small_factor {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (ht : t ≤ 1 / Real.sqrt 2)
    {n : ℕ} (u v : Fin (2 ^ n) → ℂ) (huv : IsOrthonormalPair u v)
    (hviolation : 1 / 2 < sldRatio ((depolChannel t h₀ h₁).tensorPow n) u v)
    (hshortest : ∀ m < n, ∀ u' v' : Fin (2 ^ m) → ℂ, IsOrthonormalPair u' v' →
      sldRatio ((depolChannel t h₀ h₁).tensorPow m) u' v' ≤ 1 / 2) :
    ∀ S : Finset (Fin n), S.card = 1 ∨ S.card = 2 → ¬ FactorsOver u S := by
  sorry

/-- **Products of single sites and pairs, Section 6.3.** For `0 ≤ t ≤ 1/√2` and a unit base vector `u` that is a product
of factors on blocks of at most two sites, the ratio is at most `1/2` for every unit vector `v` orthogonal to `u`.
The function `block` gives the block of each site. -/
theorem product_of_small_factors {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (ht : t ≤ 1 / Real.sqrt 2) {n : ℕ}
    (u v : Fin (2 ^ n) → ℂ) (huv : IsOrthonormalPair u v) (block : Fin n → Fin n)
    (hblock : ∀ j, (Finset.univ.filter fun i => block i = j).card ≤ 2)
    (factor : (j : Fin n) → ({i // block i = j} → Fin 2) → ℂ)
    (hu : ∀ x : Fin n → Fin 2, u (finFunctionFinEquiv x) = ∏ j, factor j (fun i => x i)) :
    sldRatio ((depolChannel t h₀ h₁).tensorPow n) u v ≤ 1 / 2 := by
  sorry

/-- **The pair of W states, Section 6.4.** (a) The exact ratio for three uses and `0 < t < 1`. (b) At `t = 1/√2` it is `1109/2205`.
(c) The polynomial has exactly one root `t²` with `t > 0`, and `t` lies between `0.70481340058505` and
`0.70481340058506`. The capacity is positive for every visibility above the root, in particular for every total
Pauli error probability `p ≤ 0.221389949561205`. -/
theorem w_state_pair :
    (∀ (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1),
      2 * sldRatio ((depolChannel t h₀.le h₁.le).tensorPow 3) (dickeVec 3 1) (dickeVec 3 2) - 1 =
        w3Quintic (t ^ 2) / (9 * (1 + 3 * t ^ 2) * (16 * t ^ 4 + 23 * t ^ 2 + 9))) ∧
    (∀ (h₀ : 0 ≤ 1 / Real.sqrt 2) (h₁ : 1 / Real.sqrt 2 ≤ 1),
      sldRatio ((depolChannel (1 / Real.sqrt 2) h₀ h₁).tensorPow 3) (dickeVec 3 1) (dickeVec 3 2) =
        1109 / 2205) ∧
    ∃ tStar : ℝ, 70481340058505 / 10 ^ 14 < tStar ∧ tStar < 70481340058506 / 10 ^ 14 ∧
      (∀ t : ℝ, 0 < t → (w3Quintic (t ^ 2) = 0 ↔ t = tStar)) ∧
      ∀ (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1), tStar < t → 0 < quantumCapacity (depolChannel t h₀ h₁) := by
  sorry

/-- **The integer certificate, Sections 6.5 and 6.6.** Here `t = 26430389/37500000`, that is the total Pauli error
probability `11069611/50000000`, and `L = s D_t^{⊗3}` with `s = (2 · 37500000)³`. The integer vectors `U`, `V` are
orthogonal, `VᵀV = 15577`, and `G = Vᵀ L(W) U` and `H = Tr[L(U Uᵀ)(WᵀW + W Wᵀ)]` have the printed values, with
`2 G² - 15577 s H > 0`. The ratio `R` of the normalized vectors satisfies
`2576179/10¹⁵ < R - 1/2 < 2576180/10¹⁵`. -/
theorem integer_certificate (h₀ : (0 : ℝ) ≤ 26430389 / 37500000) (h₁ : (26430389 / 37500000 : ℝ) ≤ 1) :
    let 𝒯 : QuantumChannel 8 8 := (depolChannel (26430389 / 37500000) h₀ h₁).tensorPow 3
    let L : Mat 8 → Mat 8 := fun M => ((2 * 37500000) ^ 3 : ℂ) • 𝒯.apply M
    let U : Fin 8 → ℂ := fun i => tiltedU i
    let V : Fin 8 → ℂ := fun i => tiltedV i
    let W : Mat 8 := tiltedW.map (fun z : ℤ => (z : ℂ))
    U ⬝ᵥ V = 0 ∧ V ⬝ᵥ V = 15577 ∧
      V ⬝ᵥ (L W *ᵥ U) = 65714275273068378695787947399544 ∧
      (L (Matrix.vecMulVec U U) * (Wᵀ * W + W * Wᵀ)).trace = 1314261630644522284192395078794005920 ∧
      2 * 65714275273068378695787947399544 ^ 2 -
          15577 * (2 * 37500000) ^ 3 * 1314261630644522284192395078794005920 =
        (37534797622256885176675062671705427571469216303942815872 : ℤ) ∧
      2576179 / 10 ^ 15 < sldRatio 𝒯 (fun i => ((tiltedU i / Real.sqrt 8137 : ℝ) : ℂ))
          (fun i => ((tiltedV i / Real.sqrt 15577 : ℝ) : ℂ)) - 1 / 2 ∧
      sldRatio 𝒯 (fun i => ((tiltedU i / Real.sqrt 8137 : ℝ) : ℂ))
          (fun i => ((tiltedV i / Real.sqrt 15577 : ℝ) : ℂ)) - 1 / 2 < 2576180 / 10 ^ 15 := by
  sorry

/-- **The capacity of the depolarizing channel, Section 6.5.** Let `p` be the total Pauli error probability,
`0 ≤ p ≤ 3/4`. The capacity is positive for `p ≤ 11069611/50000000 = 0.22139222`, and zero for `p ≥ 1/4`. The
hypotheses `h₀` and `h₁` say `p ≤ 3/4` and `0 ≤ p`. -/
theorem depolarizing_capacity (p : ℝ) (h₀ : 0 ≤ 1 - 4 * p / 3) (h₁ : 1 - 4 * p / 3 ≤ 1) :
    (p ≤ 11069611 / 50000000 → 0 < quantumCapacity (depolChannel (1 - 4 * p / 3) h₀ h₁)) ∧
      (1 / 4 ≤ p → quantumCapacity (depolChannel (1 - 4 * p / 3) h₀ h₁) = 0) := by
  sorry

/-- **Werner states, Section 6.5.** For `26430389/37500000 ≤ t ≤ 1/√2` the Werner state of visibility `t` has the
CHSH value `2`, so a single copy has no violation, and its one-way distillable entanglement is positive and the
same in both directions. -/
theorem werner_distillation_without_violation {t : ℝ}
    (h₀ : 26430389 / 37500000 ≤ t) (ht : t ≤ 1 / Real.sqrt 2) :
    chshScore (wernerState t) = 2 ∧ 0 < distillableTo (wernerState t) ∧
      distillableFrom (wernerState t) = distillableTo (wernerState t) := by
  sorry

/-! ## Section 7: adjacent Dicke pairs

`dickeRatio n k t` is the ratio of `|D_k⟩` and `|D_{k+1}⟩` for `n` uses. The sequence `k_n` has a bounded offset
`k_n - n/2`. For `k_n = ⌊n/2⌋` the bound is `M = 1/2`. -/

/-- **First order, Section 7.1.** For fixed `0 < t < 1`,
`2 R_n(t) = 1 + (t²/(1 - t²) - (1 - t²)/t²) / n + o(1/n)`. -/
theorem dicke_first_order {k : ℕ → ℕ} {M : ℝ} (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) {t : ℝ} (h₀ : 0 < t)
    (h₁ : t < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * (2 * dickeRatio n (k n) t h₀.le h₁.le - 1)) atTop
      (𝓝 (t ^ 2 / (1 - t ^ 2) - (1 - t ^ 2) / t ^ 2)) := by
  sorry

/-- **Second order, Section 7.2.** For `0 ≤ t_n ≤ 1`, `t_n = 1/√2 + O(1/n)` and `ν_n = t_n⁻² - 1`,
`2 R_n(t_n) = 1 + (2 - 2 ν_n)/n - 2/n² + o(1/n²)`. -/
theorem dicke_second_order {k : ℕ → ℕ} {M : ℝ} (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) {t : ℕ → ℝ}
    (h₀ : ∀ n, 0 ≤ t n) (h₁ : ∀ n, t n ≤ 1)
    (ht : (fun n => t n - 1 / Real.sqrt 2) =O[atTop] fun n : ℕ => 1 / (n : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 * dickeRatio n (k n) (t n) (h₀ n) (h₁ n) -
      (1 + (2 - 2 * ((t n ^ 2)⁻¹ - 1)) / n - 2 / (n : ℝ) ^ 2))) atTop (𝓝 0) := by
  sorry

/-- **The value at the threshold, Section 7.2.** `2 R_n(1/√2) = 1 - 2/n² + o(1/n²)`. -/
theorem dicke_at_threshold {k : ℕ → ℕ} {M : ℝ} (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M)
    (h₀ : 0 ≤ 1 / Real.sqrt 2) (h₁ : 1 / Real.sqrt 2 ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 * dickeRatio n (k n) (1 / Real.sqrt 2) h₀ h₁ - 1)) atTop
      (𝓝 (-2)) := by
  sorry

/-- **The local law, Section 7.2.** If `0 ≤ t_n ≤ 1` and `n (t_n - 1/√2) → h`, then `n² (2 R_n(t_n) - 1) → 8√2 h - 2`. -/
theorem dicke_local_law {k : ℕ → ℕ} {M : ℝ} (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) {t : ℕ → ℝ}
    (h₀ : ∀ n, 0 ≤ t n) (h₁ : ∀ n, t n ≤ 1) {h : ℝ}
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * (t n - 1 / Real.sqrt 2)) atTop (𝓝 h)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 * dickeRatio n (k n) (t n) (h₀ n) (h₁ n) - 1)) atTop
      (𝓝 (8 * Real.sqrt 2 * h - 2)) := by
  sorry

/-- **One crossing, Section 7.2.** For all `k < n` the ratio of the pair `|D_k⟩`, `|D_{k+1}⟩` takes the value `1/2`
at exactly one visibility `0 < t < 1`. -/
theorem dicke_crossing_unique {n k : ℕ} (hk : k < n) :
    ∃! t : ℝ, ∃ (h₀ : 0 < t) (h₁ : t < 1), 2 * dickeRatio n k t h₀.le h₁.le = 1 := by
  sorry

/-- **The crossing law, Section 7.2.** The crossings `t_n` of the pairs with bounded offset converge to `1/√2`,
with `t_n = 1/√2 + 1/(4√2 n) + o(1/n)`, and `t_n > 1/√2` for all large `n`. -/
theorem dicke_crossing_law {k : ℕ → ℕ} {M : ℝ} (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) {t : ℕ → ℝ}
    (hcross : ∀ᶠ n : ℕ in atTop, ∃ (h₀ : 0 < t n) (h₁ : t n < 1),
      2 * dickeRatio n (k n) (t n) h₀.le h₁.le = 1) :
    Tendsto t atTop (𝓝 (1 / Real.sqrt 2)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (t n - 1 / Real.sqrt 2)) atTop (𝓝 (1 / (4 * Real.sqrt 2))) ∧
      ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt 2 < t n := by
  sorry

end Paper

end DepolarizingCriterion
