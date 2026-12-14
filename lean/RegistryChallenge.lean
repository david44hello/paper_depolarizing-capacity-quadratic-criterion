/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Quadratic tests for independent qubit depolarizing channels

The single comparison extends the finite matrix bounds and the three-use
witness of Sections 2, 4, 6 and 8 to unequal visibilities and arbitrarily
placed completely depolarizing sites. It makes no coding or distillation
assertion and does not infer a three-use CHSH violation.
-/

@[expose] public section
noncomputable section

namespace BlockThreshold

open scoped Matrix ComplexOrder

abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Visibility := Set.Icc (0 : ℝ) 1

/-- Tensor product in lexicographic order. -/
def kron {d e : ℕ} (A : Square d) (B : Square e) : Square (d * e) :=
  (Matrix.kroneckerMap (· * ·) A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Tensor action on arbitrary matrices, expanded on matrix units. -/
def parallel {d e : ℕ} (F : Square d → Square d) (G : Square e → Square e)
    (M : Square (d * e)) : Square (d * e) :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin e,
    M (finProdFinEquiv (i,k)) (finProdFinEquiv (j,l)) •
      kron (F (Matrix.single i j 1)) (G (Matrix.single k l 1))

/-- The unital, self-adjoint qubit depolarizing map at visibility t. -/
def depol (t : Visibility) (M : Square 2) : Square 2 :=
  ((t : ℝ) : ℂ) • M + (((1 - (t : ℝ)) / 2 : ℝ) : ℂ) • M.trace • (1 : Square 2)

/-- Independent sites with visibilities t(0), ..., t(n−1). -/
def block (t : ℕ → Visibility) : (n : ℕ) → Square (2^n) → Square (2^n)
  | 0 => id
  | n + 1 => parallel (block t n) (depol (t n))

/-- Number of sites with nonzero visibility. -/
def active (t : ℕ → Visibility) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => (t i : ℝ) ≠ 0).card

def quadratic {d : ℕ} (c : ℝ) (F : Square d → Square d) : Prop :=
  ∀ Z, ((c : ℂ) • F (Z * Zᴴ + Zᴴ * Z) - F Z * (F Z)ᴴ).PosSemidef

def contraction {d : ℕ} (A : Square d) : Prop :=
  A.IsHermitian ∧ (1 - A * A).PosSemidef

/-- Supremum of the CHSH score over local Hermitian contractions. -/
def score {r d : ℕ} (ω : Square (r*d)) : ℝ :=
  sSup {s : ℝ | ∃ (A₀ A₁ : Square r) (B₀ B₁ : Square d),
    contraction A₀ ∧ contraction A₁ ∧ contraction B₀ ∧ contraction B₁ ∧
    s = (ω * (kron (A₀ + A₁) B₀ + kron (A₀ - A₁) B₁)).trace.re}

/-- For positive length and each visibility zero or in [26430389/37500000,1],
the quadratic bound for c in [1/2,1/2 + 2576179/10^15] holds exactly when
at most two sites are active and each squared visibility is at most c.
For the same visibility range, if at most two sites are active and every
visibility is at most 1/√2, every joint input with an arbitrary finite reference
gives CHSH score at most two. -/
theorem depolarizing_block_threshold (n : ℕ) (_hn : 0 < n) (t : ℕ → Visibility)
    (ht : ∀ i < n, (t i : ℝ) = 0 ∨ (26430389 : ℝ) / 37500000 ≤ (t i : ℝ)) :
    (∀ c : ℝ, 1/2 ≤ c → c ≤ 1/2 + 2576179 / 10^15 →
      (quadratic c (block t n) ↔ active t n ≤ 2 ∧ ∀ i < n, (t i : ℝ)^2 ≤ c)) ∧
    (active t n ≤ 2 → (∀ i < n, (t i : ℝ) ≤ 1 / Real.sqrt 2) →
      ∀ (r : ℕ) (ρ : Square (r * 2^n)), ρ.PosSemidef → ρ.trace = 1 →
        score (r := r) (d := 2^n) (parallel id (block t n) ρ) ≤ 2) := by
  sorry

end BlockThreshold
