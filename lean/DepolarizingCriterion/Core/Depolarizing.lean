-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.QuadCriterion
public import Mathlib.Analysis.Real.Sqrt

/-!
# Core Definitions for the Qubit Depolarizing Channel, Dicke/Repetition States, and 3-Use Witnesses

Defines:
- Pauli matrices `pauliI`, `pauliX`, `pauliY`, `pauliZ`,
- Qubit depolarizing channel `depolChannel t` with visibility `t = 1 - 4 p_err / 3`,
- Two-qubit Werner state `wernerState t`,
- Repetition subspace vectors `repVec` and Dicke states `dickeVec` (with `hammingWeight`),
- Three-use `W_3` vectors `w3VecU`, `w3VecV` and exact quintic `w3Quintic`,
- Certified tilted integer witness (`tiltedU`, `tiltedV`, `tiltedW`), bit-mask integer channel
  `depolIntL`, and 64-term Pauli-conjugation operator `depolPauliP` (Sections 6.5 and 8).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace DepolarizingCriterion

/-- Pauli identity matrix `I`. -/
def pauliI : Mat 2 := !![1, 0; 0, 1]

/-- Pauli `X` matrix. -/
def pauliX : Mat 2 := !![0, 1; 1, 0]

/-- Pauli `Y` matrix. -/
def pauliY : Mat 2 := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `Z` matrix. -/
def pauliZ : Mat 2 := !![1, 0; 0, -1]

/-- Explicit depolarizing action `D_t(A) = t A + ((1 - t) / 2) Tr(A) I`. -/
noncomputable def depolApply (t : ℝ) (A : Mat 2) : Mat 2 :=
  (t : ℂ) • A + (((1 - t) / 2 : ℝ) : ℂ) • A.trace • (1 : Mat 2)

/-- The 4 Kraus operators of `D_t` for `0 ≤ t ≤ 1`:
`√((1 + 3t)/4) I`, `√((1 - t)/4) X`, `√((1 - t)/4) Y`, `√((1 - t)/4) Z`. -/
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

/-- Qubit depolarizing quantum channel `D_t` for `0 ≤ t ≤ 1` (`p_err = 3(1 - t)/4`). -/
noncomputable def depolChannel (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : QuantumChannel 2 2 where
  numKraus := 4
  kraus := depolKraus t
  trace_preserving := depol_trace_preserving t ht0 ht1

/-- Maximally entangled Bell vector `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` on `Fin (2 * 2)`. -/
noncomputable def bellPhiPlus : Fin (2 * 2) → ℂ :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    if p.1 = p.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- Normalized Choi state of `D_t`, locally equivalent to the two-qubit Werner state of
visibility `t`: `t |Φ⁺⟩⟨Φ⁺| + ((1 - t)/4) I₄`. -/
noncomputable def wernerState (t : ℝ) : Mat (2 * 2) :=
  (t : ℂ) • ketBra bellPhiPlus bellPhiPlus + (((1 - t) / 4 : ℝ) : ℂ) • (1 : Mat (2 * 2))

/-- Hamming weight of the `n`-bit binary expansion of `x`. -/
def hammingWeight (n x : ℕ) : ℕ :=
  ∑ b : Fin n, (x / 2 ^ b.val) % 2

/-- Normalized `n`-qubit Dicke state `|D_k^n⟩` (equal superposition of weight-`k` basis words). -/
noncomputable def dickeVec (n k : ℕ) : Fin (2 ^ n) → ℂ :=
  fun idx =>
    if hammingWeight n idx.val = k then
      ((1 / Real.sqrt (Nat.choose n k : ℝ) : ℝ) : ℂ)
    else 0

/-- Adjacent equatorial Dicke transition ratio `R_n(t)` for `u = |D_{⌊n/2⌋}^n⟩` and
`v = |D_{⌊n/2⌋+1}^n⟩` through `D_t^{⊗n}` (Section 7). -/
noncomputable def equatorialDickeRatio (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ℝ :=
  sldRatio ((depolChannel t ht0 ht1).tensorPow n) (dickeVec n (n / 2)) (dickeVec n (n / 2 + 1))

/-- Parity offset `m_n = ⌊n/2⌋ - n/2 ∈ {0, -1/2}` for the adjacent equatorial Dicke pair. -/
noncomputable def dickeOffset (n : ℕ) : ℝ :=
  ((n / 2 : ℕ) : ℝ) - (n : ℝ) / 2

theorem inv_sqrt_two_nonneg : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by
  positivity

theorem inv_sqrt_two_le_one : (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
  rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
  exact Real.one_le_sqrt.mpr (by norm_num)

theorem le_one_of_le_inv_sqrt_two {t : ℝ} (h : t ≤ 1 / Real.sqrt 2) : t ≤ 1 :=
  le_trans h inv_sqrt_two_le_one

theorem le_one_of_le_two_thirds {t : ℝ} (h : t ≤ 2 / 3) : t ≤ 1 := by
  linarith

theorem nonneg_of_ge_w3_upper {t : ℝ} (h : (70481340058506 : ℝ) / 10 ^ 14 ≤ t) : 0 ≤ t := by
  linarith

/-- Vector `α |0^n⟩ + β |1^n⟩` in the `n`-qubit repetition subspace (`n ≥ 1`). -/
def repVec (n : ℕ) (α β : ℂ) : Fin (2 ^ n) → ℂ :=
  fun idx =>
    if idx.val = 0 then α
    else if idx.val + 1 = 2 ^ n then β
    else 0

/-- Exact repetition-subspace maximum SLD ratio `R_n^{rep}(t)` (Section 6.2). -/
noncomputable def repMaxRatio (n : ℕ) (t : ℝ) : ℝ :=
  1 / 2
    - ∑ b : Fin (2 ^ n),
        ((1 - t ^ 2) / 4) ^ n /
          (((1 + t) / 2) ^ (n - hammingWeight n b.val) *
              ((1 - t) / 2) ^ (hammingWeight n b.val) +
            ((1 + t) / 2) ^ (hammingWeight n b.val) *
              ((1 - t) / 2) ^ (n - hammingWeight n b.val))
    + t ^ (2 * n) / (2 * (((1 + t) / 2) ^ n + ((1 - t) / 2) ^ n))

/-- Three-qubit `W`-state `u = (|001⟩ + |010⟩ + |100⟩)/√3` (`Fin (2 ^ 3)`). -/
noncomputable def w3VecU : Fin (2 ^ 3) → ℂ := dickeVec 3 1

/-- Three-qubit complementary `W`-state `v = (|011⟩ + |101⟩ + |110⟩)/√3` (`Fin (2 ^ 3)`). -/
noncomputable def w3VecV : Fin (2 ^ 3) → ℂ := dickeVec 3 2

/-- Exact `W_3` quintic numerator `320 x⁵ + 776 x⁴ + 752 x³ + 195 x² - 234 x - 81` (Section 6.4). -/
def w3Quintic (x : ℝ) : ℝ :=
  320 * x ^ 5 + 776 * x ^ 4 + 752 * x ^ 3 + 195 * x ^ 2 - 234 * x - 81

/-- Certified visibility numerator `a = 26430389` (Section 6.5). -/
def tiltedA : ℤ := 26430389

/-- Certified visibility denominator `b = 37500000` (Section 6.5). -/
def tiltedB : ℤ := 37500000

/-- Certified visibility `t_cert = 26430389 / 37500000` (`p_err = 11069611 / 50000000`). -/
noncomputable def tiltedT : ℝ := (26430389 : ℝ) / (37500000 : ℝ)

theorem tiltedT_nonneg : 0 ≤ tiltedT := by
  unfold tiltedT; norm_num

theorem tiltedT_le_one : tiltedT ≤ 1 := by
  unfold tiltedT; norm_num

theorem nonneg_of_ge_tiltedT {t : ℝ} (h : tiltedT ≤ t) : 0 ≤ t :=
  le_trans tiltedT_nonneg h

/-- Unnormalized integer base vector `U = (0, 52, 52, 0, 52, 0, 0, 5)^T` (Section 6.5). -/
def tiltedU : Fin 8 → ℤ := ![0, 52, 52, 0, 52, 0, 0, 5]

/-- Unnormalized integer tangent vector `V = (-5, 0, 0, 72, 0, 72, 72, 0)^T` (Section 6.5). -/
def tiltedV : Fin 8 → ℤ := ![-5, 0, 0, 72, 0, 72, 72, 0]

/-- Printable `8 × 8` integer witness matrix `W` (Section 6.5; `Z = W^T`). -/
def tiltedW : Matrix (Fin 8) (Fin 8) ℤ :=
  ![ ![0, -596, -596, 0, -596, 0, 0, -42],
     ![2727, 0, 0, -182, 0, -182, -355, 0],
     ![2727, 0, 0, -182, 0, -355, -182, 0],
     ![0, 11241, 11241, 0, -1731, 0, 0, 1147],
     ![2727, 0, 0, -355, 0, -182, -182, 0],
     ![0, 11241, -1731, 0, 11241, 0, 0, 1147],
     ![0, -1731, 11241, 0, 11241, 0, 0, 1147],
     ![-1510, 0, 0, 11601, 0, 11601, 11601, 0] ]

/-- Bitwise XOR on `Fin 8` (total, tactic-free). -/
def fin8Xor (i : Fin 8) (m : ℕ) : Fin 8 :=
  Fin.ofNat 8 (i.val ^^^ m)

/-- Single-site integer depolarizing update at bit mask `h ∈ {1, 2, 4}` (Section 6.5):
`M'_{ij} = 2a M_{ij} + (b - a) 1_{bits of i, j at h agree} (M_{ij} + M_{i⊕h, j⊕h})`. -/
def bitMaskStep (a b : ℤ) (h : ℕ) (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    2 * a * M i j +
      if (i.val &&& h) = (j.val &&& h) then
        (b - a) * (M i j + M (fin8Xor i h) (fin8Xor j h))
      else 0

/-- Exact integer three-qubit depolarizing map `ℒ = (2b)³ D_{a/b}^{⊗3}` via masks `1, 2, 4`. -/
def depolIntL (a b : ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  bitMaskStep a b 4 (bitMaskStep a b 2 (bitMaskStep a b 1 M))

/-- Independent 64-term Pauli-conjugation integer operator `𝒫 = (4b)³ D_{a/b}^{⊗3}` (Section 8). -/
def depolPauliP (a b : ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    ∑ f : Fin 8, ∑ g : Fin 8,
      let k := hammingWeight 3 (f.val ||| g.val)
      let sgn : ℤ := if hammingWeight 3 ((i.val ^^^ j.val) &&& g.val) % 2 = 0 then 1 else -1
      (b + 3 * a) ^ (3 - k) * (b - a) ^ k * sgn * M (fin8Xor i f.val) (fin8Xor j f.val)

end DepolarizingCriterion
