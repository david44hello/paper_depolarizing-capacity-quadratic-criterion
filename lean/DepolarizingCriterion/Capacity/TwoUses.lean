-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Foundations.TwoUseObstruction
public import Mathlib.Tactic

/-!
# One and two uses of the depolarizing channel: the maximum is `t²` at every input (Section 6.1)
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace DepolarizingCriterion

/-- The base vector `c|00⟩ + s|11⟩` and the direction `|01⟩` have ratio exactly `t²`. -/
theorem depol_two_use_sldRatio_direction (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    sldRatio ((depolChannel t ht0.le ht1.le).tensorPow 2) ![(c : ℂ), 0, 0, (s : ℂ)] ![0, 1, 0, 0] =
      t ^ 2 := by
  let 𝒯 := (depolChannel t ht0.le ht1.le).tensorPow 2
  let u : Fin (2 ^ 2) → ℂ := ![(c : ℂ), 0, 0, (s : ℂ)]
  let e1 : Fin (2 ^ 2) → ℂ := ![(0 : ℂ), 1, 0, 0]
  let p : ℝ := (1 + t) / 2
  let q : ℝ := (1 - t) / 2
  let e00 : ℝ := p ^ 2 * c ^ 2 + q ^ 2 * s ^ 2
  let e33 : ℝ := q ^ 2 * c ^ 2 + p ^ 2 * s ^ 2
  let e03 : ℝ := t ^ 2 * c * s
  let ρ_exp : Mat (2 ^ 2) :=
    ![![(e00 : ℂ), 0, 0, (e03 : ℂ)],
      ![0, ((p * q : ℝ) : ℂ), 0, 0],
      ![0, 0, ((p * q : ℝ) : ℂ), 0],
      ![(e03 : ℂ), 0, 0, (e33 : ℂ)]]
  let C1_exp : Mat (2 ^ 2) :=
    ![![0, 0, ((t * q * s : ℝ) : ℂ), 0],
      ![((t * p * c : ℝ) : ℂ), 0, 0, ((t * p * s : ℝ) : ℂ)],
      ![0, 0, 0, 0],
      ![0, 0, ((t * q * c : ℝ) : ℂ), 0]]
  let detH : ℝ := p * q + t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2
  let h00 : ℝ := q + t * s ^ 2
  let h11 : ℝ := q + t * c ^ 2
  let h01 : ℝ := -t ^ 2 * c * s
  let x10 : ℝ := t * p * (c * h00 + s * h01) / detH
  let x13 : ℝ := t * p * (c * h01 + s * h11) / detH
  let x02 : ℝ := t * q * (h00 * s + h01 * c) / detH
  let x32 : ℝ := t * q * (h01 * s + h11 * c) / detH
  let X1 : Mat (2 ^ 2) :=
    ![![0, 0, (x02 : ℂ), 0],
      ![(x10 : ℂ), 0, 0, (x13 : ℂ)],
      ![0, 0, 0, 0],
      ![0, 0, (x32 : ℂ), 0]]
  change sldRatio 𝒯 u e1 = t ^ 2
  have hp : 0 < p := by
    dsimp [p]
    linarith
  have hq : 0 < q := by
    dsimp [q]
    linarith
  have ht2 : 0 < 1 - t ^ 2 := by
    have hprod := mul_pos (sub_pos.mpr ht1) (show 0 < 1 + t by linarith)
    nlinarith
  have hdet_pos : 0 < detH := by
    have hrem : 0 ≤ t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2 :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (sq_nonneg t) ht2.le) (sq_nonneg c))
        (sq_nonneg s)
    change 0 < p * q + t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2
    exact add_pos_of_pos_of_nonneg (mul_pos hp hq) hrem
  have hdet_ne : detH ≠ 0 := ne_of_gt hdet_pos
  have ha : e00 + p * q = h11 := by
    calc
      e00 + p * q = q ^ 2 * (c ^ 2 + s ^ 2) + t * c ^ 2 + p * q := by
        dsimp [e00, p, q]
        ring
      _ = h11 := by
        rw [hcs]
        dsimp [h11, p, q]
        ring
  have hb : e33 + p * q = h00 := by
    calc
      e33 + p * q = q ^ 2 * (c ^ 2 + s ^ 2) + t * s ^ 2 + p * q := by
        dsimp [e33, p, q]
        ring
      _ = h00 := by
        rw [hcs]
        dsimp [h00, p, q]
        ring
  have hoff : e03 = -h01 := by
    dsimp [e03, h01]
    ring
  have hdet : h11 * h00 - h01 ^ 2 = detH := by
    calc
      h11 * h00 - h01 ^ 2 =
          q ^ 2 + q * t * (c ^ 2 + s ^ 2) +
            t ^ 2 * (1 - t ^ 2) * c ^ 2 * s ^ 2 := by
        dsimp [h11, h00, h01]
        ring
      _ = detH := by
        rw [hcs]
        dsimp [detH, p, q]
        ring
  have hx10 :
      x10 = ((t * p * c) * h00 + (t * p * s) * h01) / detH := by
    dsimp [x10]
    ring
  have hx13 :
      x13 = ((t * p * c) * h01 + (t * p * s) * h11) / detH := by
    dsimp [x13]
    ring
  have hx02 :
      x02 = ((t * q * s) * h00 + (t * q * c) * h01) / detH := by
    dsimp [x02]
    ring
  have hx32 :
      x32 = ((t * q * s) * h01 + (t * q * c) * h11) / detH := by
    dsimp [x32]
    ring
  have hH_eq1 :
      (e00 + p * q) * x10 + e03 * x13 = t * p * c := by
    rw [ha, hoff, hx10, hx13]
    exact inv2_sym_mul1 h11 h00 h01 detH (t * p * c) (t * p * s) hdet hdet_ne
  have hH_eq2 :
      e03 * x10 + (e33 + p * q) * x13 = t * p * s := by
    rw [hb, hoff, hx10, hx13]
    exact inv2_sym_mul2 h11 h00 h01 detH (t * p * c) (t * p * s) hdet hdet_ne
  have hH_eq3 :
      (e00 + p * q) * x02 + e03 * x32 = t * q * s := by
    rw [ha, hoff, hx02, hx32]
    exact inv2_sym_mul1 h11 h00 h01 detH (t * q * s) (t * q * c) hdet hdet_ne
  have hH_eq4 :
      e03 * x02 + (e33 + p * q) * x32 = t * q * c := by
    rw [hb, hoff, hx02, hx32]
    exact inv2_sym_mul2 h11 h00 h01 detH (t * q * s) (t * q * c) hdet hdet_ne
  have hsylv1 : ρ_exp * X1 + X1 * ρ_exp = C1_exp :=
    sylv4_odd1 e00 e33 e03 (p * q) x02 x10 x13 x32
      (t * q * s) (t * p * c) (t * p * s) (t * q * c)
      hH_eq1 hH_eq2 hH_eq3 hH_eq4
  have hρ : 𝒯.apply (ketBra u u) = ρ_exp :=
    (depol_two_use_canonical_apply t ht0.le ht1.le c s hcs).1
  have hC : 𝒯.apply (ketBra e1 u) = C1_exp :=
    (depol_two_use_canonical_apply t ht0.le ht1.le c s hcs).2.1
  have hu : IsUnitVec u := by
    simpa [IsUnitVec, normSq, u, Fin.sum_univ_succ, pow_two] using hcs
  have hpd : (𝒯.apply (ketBra u u)).PosDef :=
    depolChannel_tensorPow_posDef 2 t ht0.le ht1 u hu
  have hsylv :
      𝒯.apply (ketBra u u) * X1 + X1 * 𝒯.apply (ketBra u u) =
        𝒯.apply (ketBra e1 u) := by
    simpa only [hρ, hC] using hsylv1
  calc
    sldRatio 𝒯 u e1 = (X1ᴴ * C1_exp).trace.re := by
      rw [sldRatio_eq_trace_of_sylvester 𝒯 u e1 X1 hpd hsylv, hC]
    _ = x02 * (t * q * s) + x10 * (t * p * c) +
          x13 * (t * p * s) + x32 * (t * q * c) :=
      trace_odd1_real x02 x10 x13 x32
        (t * q * s) (t * p * c) (t * p * s) (t * q * c)
    _ = t ^ 2 := odd_trace_val_identity t c s hcs ht0 ht1

/-- For every unit vector `u` on two qubits some unit vector orthogonal to `u` has ratio exactly `t²`. -/
theorem exists_depol_two_use_sldRatio_eq (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (u : Fin (2 ^ 2) → ℂ)
    (hu : IsUnitVec u) :
    ∃ v, IsOrthonormalPair u v ∧ sldRatio ((depolChannel t ht0.le ht1.le).tensorPow 2) u v = t ^ 2 := by
  obtain ⟨U₁, U₂, c, s, hU₁, hU₂, _hc, _hs, hcs, hu_eq⟩ :=
    schmidt_two_qubit u hu
  let U : Mat (2 ^ 2) := kronMat U₁ U₂
  let u0 : Fin (2 ^ 2) → ℂ := ![(c : ℂ), 0, 0, (s : ℂ)]
  let e1 : Fin (2 ^ 2) → ℂ := ![(0 : ℂ), 1, 0, 0]
  let 𝒯 := (depolChannel t ht0.le ht1.le).tensorPow 2
  have huu : u = U *ᵥ u0 := hu_eq
  have hU : Uᴴ * U = 1 := by
    dsimp [U]
    rw [kronMat_conjTranspose, kronMat_mul, hU₁, hU₂, kronMat_one]
  have hinner (a b : Fin (2 ^ 2) → ℂ) :
      innerC (U *ᵥ a) (U *ᵥ b) = innerC a b := by
    rw [innerC_mulVec_left]
    have hvec : Uᴴ *ᵥ (U *ᵥ b) = b := by
      calc
        Uᴴ *ᵥ (U *ᵥ b) = (Uᴴ * U) *ᵥ b := by
          first
          | exact Matrix.mulVec_mulVec _ _ _
          | exact (Matrix.mulVec_mulVec _ _ _).symm
        _ = b := by rw [hU, Matrix.one_mulVec]
    rw [hvec]
  have he1 : IsUnitVec e1 := by
    change normSq (![0, 1, 0, 0] : Fin 4 → ℂ) = 1
    norm_num [normSq, Fin.sum_univ_succ]
  have horth : innerC u0 e1 = 0 := by
    simp [innerC, u0, e1, Fin.sum_univ_succ]
  refine ⟨U *ᵥ e1, ⟨hu, ?_, ?_⟩, ?_⟩
  · have hnorm : normSq (U *ᵥ e1) = normSq e1 := by
      apply Complex.ofReal_injective
      simpa only [innerC_self_eq_normSq] using hinner e1 e1
    exact hnorm.trans he1
  · simpa only [huu, hinner] using horth
  · change sldRatio 𝒯 u (U *ᵥ e1) = t ^ 2
    rw [huu]
    calc
      sldRatio 𝒯 (U *ᵥ u0) (U *ᵥ e1) = sldRatio 𝒯 u0 e1 :=
        sldRatio_unitary_conj 𝒯 U U hU
          (fun A =>
            depol_two_use_unitary_cov t ht0.le ht1.le U₁ U₂ hU₁ hU₂ A)
          u0 e1
      _ = t ^ 2 := depol_two_use_sldRatio_direction t ht0 ht1 c s hcs

/-- For every unit vector `u` on one qubit there is a unit vector orthogonal to `u`. -/
theorem exists_orthonormalPair_qubit (u : Fin 2 → ℂ) (hu : IsUnitVec u) : ∃ v, IsOrthonormalPair u v := by
  refine ⟨![-star (u 1), star (u 0)], hu, ?_, ?_⟩
  · simpa [IsUnitVec, normSq, Fin.sum_univ_two, normSq_star, add_comm] using hu
  · simp [innerC, Fin.sum_univ_two] <;> ring

/-- **Section 6.1.** For `0 < t < 1` and every fixed pure input `u`, the maximum of the ratio (2) over the
unit vectors orthogonal to `u` is `t²`, for one use and for two uses of the depolarizing channel. -/
theorem depol_one_and_two_uses_max (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (∀ u : Fin 2 → ℂ, IsUnitVec u →
      IsGreatest {r : ℝ | ∃ v, IsOrthonormalPair u v ∧ r = sldRatio (depolChannel t ht0.le ht1.le) u v}
        (t ^ 2)) ∧
    (∀ u : Fin (2 ^ 2) → ℂ, IsUnitVec u →
      IsGreatest {r : ℝ | ∃ v, IsOrthonormalPair u v ∧
        r = sldRatio ((depolChannel t ht0.le ht1.le).tensorPow 2) u v} (t ^ 2)) := by
  refine ⟨fun u hu => ⟨?_, ?_⟩, fun u hu => ⟨?_, ?_⟩⟩
  · obtain ⟨v, huv⟩ := exists_orthonormalPair_qubit u hu
    exact ⟨v, huv, (depol_one_use_sldRatio t ht0 ht1 u v huv).symm⟩
  · rintro _ ⟨v, huv, rfl⟩
    exact (depol_one_use_sldRatio t ht0 ht1 u v huv).le
  · obtain ⟨v, huv, h⟩ := exists_depol_two_use_sldRatio_eq t ht0 ht1 u hu
    exact ⟨v, huv, h.symm⟩
  · rintro _ ⟨v, huv, rfl⟩
    exact depol_two_use_sldRatio_le t ht0 ht1 u v huv

end DepolarizingCriterion
