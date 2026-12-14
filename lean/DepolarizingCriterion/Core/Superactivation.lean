-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.QuadCriterion
public import Mathlib.Analysis.Real.Sqrt

/-!
# Core Definitions for Section 5: Walsh `d = 64` PPT Channel and 50% Erasure Channel

Defines:
- Walsh-Hadamard sign matrix `walshSign` on 6-bit indices `Fin 64`,
- Walsh signed swap `walshSwapU` (`U_W`), diagonal projector `walshDiagD` (`D`),
  and the normalized Choi matrix `walshChoiJ` (`J`) of the `d = 64` PPT channel `𝒫`,
- `d`-dimensional 50%-erasure channel `erasure50Channel d`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace DepolarizingCriterion

/-- 6-bit inner product parity `h_{ij} = (-1)^{i · j}` on `Fin 64`. -/
def walshDotParity (i j : Fin 64) : ℕ :=
  ∑ b : Fin 6, ((i.val / 2 ^ b.val) % 2) * ((j.val / 2 ^ b.val) % 2)

/-- Walsh-Hadamard sign `h_{ij} = (-1)^{i · j} ∈ {±1}` on `Fin 64`. -/
def walshSign (i j : Fin 64) : ℂ :=
  if walshDotParity i j % 2 = 0 then 1 else -1

/-- Walsh signed swap `U_W = ∑_{i, j} h_{ij} |i j⟩⟨j i|` on `Fin (64 * 64)`. -/
def walshSwapU : Mat (64 * 64) :=
  Matrix.of fun r c =>
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    if pr.1 = pc.2 ∧ pr.2 = pc.1 then walshSign pr.1 pr.2 else 0

/-- Diagonal projector `D = ∑_i |i i⟩⟨i i|` on `Fin (64 * 64)`. -/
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

end DepolarizingCriterion
