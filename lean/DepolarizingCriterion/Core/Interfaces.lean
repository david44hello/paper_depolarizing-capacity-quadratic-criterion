-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.Depolarizing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic

/-!
# Explicit Non-Circular Interfaces for Unformalized Infinite-Dimensional & Asymptotic Bridges

Defines the explicit hypothesis structures used in the conditional corollaries of `c02`,
`c05`, and `c12`:
1. `GaussianTransferBridge`: separates the paper's unformalized infinite-dimensional passage
   from centered finite-block transition data (two-block phase cancellation, Dicke-to-Gaussian
   extraction, trace-preserving Weyl-inversion receiver, and Yu's Gaussian input lemma) to
   positive finite-block coherent information from the external LSD coding theorem.
2. `OneWayDistillationInterface`: packages pointwise deterministic CPTP one-way protocol
   existence on the compact reduced `2 × dB_red` CHSH-violating state set (openness by
   continuity of fidelity, monotonicity by padding) and retained-class hashing throughput
   (which includes the paper's Jordan-block grouping and Bob's local angle compression alongside
   Devetak–Winter hashing, allowing distinct protocols for `D_to` and `D_from`).
3. `DickeMomentInput`: packages the three separate completed-square moment expansions for the
   actual `equatorialDickeRatio n t` using the exact parity-dependent offset
   `dickeOffset n = ⌊n/2⌋ - n/2 ∈ {0, -1/2}`, from which `c12` derives pointwise cancellation,
   the `8√2 h - 2` slope, and crossing convergence from above.
-/

@[expose] public section

open Filter
open scoped Matrix

namespace DepolarizingCriterion

/-- Binary Shannon entropy in bits `h_2(x) = -x log_2 x - (1 - x) log_2 (1 - x)`. -/
noncomputable def binaryEntropyBits (x : ℝ) : ℝ :=
  -(x * (Real.log x / Real.log 2) + (1 - x) * (Real.log (1 - x) / Real.log 2))

/-- Binary entropy in nats `h(x) = -x log x - (1 - x) log (1 - x)`. -/
noncomputable def binaryEntropyNats (x : ℝ) : ℝ :=
  -(x * Real.log x + (1 - x) * Real.log (1 - x))

/-- Explicit twirled hashing yield constant `c_0 = 1 - h_2(0.02) - 0.02 log_2 3` (Section 4.3). -/
noncomputable def twirledHashingC0 : ℝ :=
  1 - binaryEntropyBits (1 / 50 : ℝ) - (1 / 50 : ℝ) * (Real.log 3 / Real.log 2)

/-- Markov threshold fraction `p_δ = (δ/2) / (2√2 - 2 - δ/2)` (Section 4.3). -/
noncomputable def chshMarkovP (δ : ℝ) : ℝ :=
  (δ / 2) / (2 * Real.sqrt 2 - 2 - δ / 2)

/-- Centered one-block transition data on `𝒯^{⊗n}` whose derived two-block Gaussian parameters
are `(τ, y)` (Section 2.2). -/
def ExtractsGaussianMode {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (τ y : ℝ) : Prop :=
  ∃ (n : ℕ), 0 < n ∧
    ∃ (u v : Fin (dIn ^ n) → ℂ) (Z : Mat (dOut ^ n)) (a b g : ℝ),
      IsOrthonormalPair u v ∧
      ((𝒯.tensorPow n).apply (ketBra u u) * Z).trace = 0 ∧
      ((𝒯.tensorPow n).apply (ketBra u u) * (Z * Zᴴ)).trace.re = a ∧
      ((𝒯.tensorPow n).apply (ketBra u u) * (Zᴴ * Z)).trace.re = b ∧
      (Z * (𝒯.tensorPow n).apply (ketBra v u)).trace = (g : ℂ) ∧
      0 < g ∧ 0 < a - b ∧
      τ = g ^ 2 / (a - b) ∧
      y = (a + b) / (a - b) - τ

/-- Explicit external interface for Section 2.2–2.4 separating:
(i) the unformalized passage from centered one-block data (`ExtractsGaussianMode 𝒯 τ y` with
    `|1 - τ| ≤ y < τ`) via two-block phase cancellation, symmetric Dicke encoding,
    trace-preserving Weyl-inversion receiver, and Yu's Gaussian input lemma to positive
    finite-block coherent information (`weyl_and_yu_transfer`), and
(ii) the external LSD coding theorem (`lsd_pos_of_coherent_info`, `Q_pos_iff_highFidelity`). -/
structure GaussianTransferBridge where
  Q : ∀ {dIn dOut : ℕ}, QuantumChannel dIn dOut → ℝ
  HasPosCoherentInfo : ∀ {dIn dOut : ℕ}, QuantumChannel dIn dOut → Prop
  Q_nonneg : ∀ {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut), 0 ≤ Q 𝒯
  Q_pos_iff_highFidelity :
    ∀ {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut),
      0 < Q 𝒯 ↔ AdmitsHighFidelityQubitCode 𝒯
  weyl_and_yu_transfer :
    ∀ {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (τ y : ℝ),
      ExtractsGaussianMode 𝒯 τ y → |1 - τ| ≤ y → y < τ → HasPosCoherentInfo 𝒯
  lsd_pos_of_coherent_info :
    ∀ {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut),
      HasPosCoherentInfo 𝒯 → 0 < Q 𝒯

/-- Explicit external interface for Section 4.3: pointwise deterministic CPTP one-way protocol
existence on `2 × dB_red` states (open by continuity of fidelity, monotone by padding) and
retained-class hashing throughput (combining Jordan-block grouping, Bob's local angle
compression, and Devetak–Winter hashing, allowing distinct protocols for `D_to` and `D_from`).
The uniform length `m_δ` is derived by compactness (`IsCompact.elim_finite_subcover`) in `c05`. -/
structure OneWayDistillationInterface where
  D_to : ∀ (dA dB : ℕ), Mat (dA * dB) → ℝ
  D_from : ∀ (dA dB : ℕ), Mat (dA * dB) → ℝ
  GoodFidelity98 : ∀ (dB_red : ℕ), ℕ → Set (Mat (2 * dB_red))
  good_isOpen : ∀ dB_red m, IsOpen (GoodFidelity98 dB_red m)
  good_mono : ∀ dB_red {m₁ m₂ : ℕ}, m₁ ≤ m₂ → GoodFidelity98 dB_red m₁ ⊆ GoodFidelity98 dB_red m₂
  pointwise_protocol :
    ∀ (dB_red : ℕ) (ω : Mat (2 * dB_red)),
      IsDensityMatrix ω → ∀ δ : ℝ, 0 < δ → 2 + δ / 4 ≤ chshScore ω →
        ∃ m : ℕ, 0 < m ∧ ω ∈ GoodFidelity98 dB_red m
  retained_hashing_to :
    ∀ (δ : ℝ) (d_red m : ℕ), 0 < δ → δ ≤ 2 * Real.sqrt 2 - 2 → 0 < m →
      2 * (1 + Nat.ceil (8 * Real.pi / δ)) ≤ d_red →
      (∀ ω_red : Mat (2 * d_red),
        IsDensityMatrix ω_red → 2 + δ / 4 ≤ chshScore ω_red →
        ω_red ∈ GoodFidelity98 d_red m) →
      ∀ (dA dB : ℕ) (ω : Mat (dA * dB)),
        IsDensityMatrix ω → 2 + δ ≤ chshScore ω →
        chshMarkovP δ * (twirledHashingC0 / (2 * (m : ℝ))) ≤ D_to dA dB ω
  retained_hashing_from :
    ∀ (δ : ℝ) (d_red m : ℕ), 0 < δ → δ ≤ 2 * Real.sqrt 2 - 2 → 0 < m →
      2 * (1 + Nat.ceil (8 * Real.pi / δ)) ≤ d_red →
      (∀ ω_red : Mat (2 * d_red),
        IsDensityMatrix ω_red → 2 + δ / 4 ≤ chshScore ω_red →
        ω_red ∈ GoodFidelity98 d_red m) →
      ∀ (dA dB : ℕ) (ω : Mat (dA * dB)),
        IsDensityMatrix ω → 2 + δ ≤ chshScore ω →
        chshMarkovP δ * (twirledHashingC0 / (2 * (m : ℝ))) ≤ D_from dA dB ω

/-- Explicit unformalized Section 7.2 moment-expansion inputs for the actual
`equatorialDickeRatio n t`: the three separate completed-square pieces with parity offset
`m_n = dickeOffset n = ⌊n/2⌋ - n/2 ∈ {0, -1/2}` (`c_n = m_n + 1/2`), from which `c12`
derives pointwise `m_n`-cancellation, the `8√2 h - 2` second-order limit, and crossing
convergence strictly from above. -/
structure DickeMomentInput where
  linTerm : ℕ → ℝ → ℝ
  quadTerm : ℕ → ℝ → ℝ
  remTerm : ℕ → ℝ → ℝ
  completed_square :
    ∀ (h : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (ht0 : 0 ≤ 1 / Real.sqrt 2 + h / (n : ℝ)) (ht1 : 1 / Real.sqrt 2 + h / (n : ℝ) ≤ 1),
        2 * equatorialDickeRatio n (1 / Real.sqrt 2 + h / (n : ℝ)) ht0 ht1 =
          linTerm n h - quadTerm n h + remTerm n h
  lin_asymptotic :
    ∀ (h : ℝ),
      Tendsto
        (fun n : ℕ =>
          let m := dickeOffset n
          let c := m + 1 / 2
          let ν := (1 / Real.sqrt 2 + h / (n : ℝ)) ^ (-2 : ℤ) - 1
          (n : ℝ) ^ 2 *
            (linTerm n h - (2 + (4 * c - 4 * ν) / (n : ℝ) + (-4 * c ^ 2 + 4 * c - 2) / (n : ℝ) ^ 2)))
        atTop (nhds 0)
  quad_asymptotic :
    ∀ (h : ℝ),
      Tendsto
        (fun n : ℕ =>
          let m := dickeOffset n
          let ν := (1 / Real.sqrt 2 + h / (n : ℝ)) ^ (-2 : ℤ) - 1
          (n : ℝ) ^ 2 *
            (quadTerm n h - (1 + (4 * m - 2 * ν) / (n : ℝ) + (4 - 4 * m) / (n : ℝ) ^ 2)))
        atTop (nhds 0)
  rem_asymptotic :
    ∀ (h : ℝ),
      Tendsto
        (fun n : ℕ =>
          let m := dickeOffset n
          (n : ℝ) ^ 2 *
            (remTerm n h - (3 - 4 * m + 4 * m ^ 2) / (n : ℝ) ^ 2))
        atTop (nhds 0)

end DepolarizingCriterion
