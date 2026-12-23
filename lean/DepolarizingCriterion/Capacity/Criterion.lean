-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.CodingRate
public import DepolarizingCriterion.Capacity.QubitCode
public import DepolarizingCriterion.Capacity.Transfer

/-!
# The quadratic criterion for the quantum capacity (Section 2)

The theorems below speak about the capacity that is defined by codes. The step from positive coherent
information to codes is `quantumCapacity_pos_of_coherentInfo_pos`. No published theorem is assumed.
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion

/-- If every tensor power satisfies (1), then the capacity is zero. No published result is assumed. -/
theorem quantumCapacity_eq_zero_of_satisfiesQuadCriterion {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut)
    (hall : ∀ n : ℕ, 0 < n → SatisfiesQuadCriterion (𝒩.tensorPow n)) : quantumCapacity 𝒩 = 0 := by
  by_contra hne
  have hone := rInfty_eq_one_of_highFidelity 𝒩
    (admitsHighFidelityQubitCode_of_quantumCapacity_pos 𝒩 (pos_iff_ne_zero.mpr hne))
  have hhalf : rInfty 𝒩 ≤ 1 / 2 := by
    unfold rInfty
    refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨n, hn, u, v, huv, rfl⟩
    exact (fixed_block_equivalence _ (1 / 2) le_rfl).mp (hall n hn) u v huv
  linarith

/-- A violation of (1) on one block gives positive capacity. -/
theorem quantumCapacity_pos_of_violation {dIn dOut : ℕ}
    (𝒩 : QuantumChannel dIn dOut) {n : ℕ} (hn : 0 < n)
    (hviol : ¬ SatisfiesQuadCriterion (𝒩.tensorPow n)) : 0 < quantumCapacity 𝒩 := by
  obtain ⟨l, ψ, hl, hψ, hpos⟩ := exists_coherentInfo_pos_of_violation 𝒩 n hn hviol
  exact quantumCapacity_pos_of_coherentInfo_pos hl 𝒩 hψ hpos

theorem quantumCapacity_eq_zero_iff {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) :
    quantumCapacity 𝒩 = 0 ↔ ∀ n : ℕ, 0 < n → SatisfiesQuadCriterion (𝒩.tensorPow n) := by
  refine ⟨fun hzero n hn => ?_, quantumCapacity_eq_zero_of_satisfiesQuadCriterion 𝒩⟩
  by_contra hviol
  exact (quantumCapacity_pos_of_violation 𝒩 hn hviol).ne' hzero

/-- **Theorem (quadratic criterion), Section 2.** For every channel the
capacity vanishes if and only if every tensor power satisfies the inequality (1),
and it is positive if and only if on some finite block an orthonormal pair of inputs has a transition
ratio (2) above `1/2`. -/
theorem quadratic_criterion {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) :
    (quantumCapacity 𝒩 = 0 ↔ ∀ n : ℕ, 0 < n → SatisfiesQuadCriterion (𝒩.tensorPow n)) ∧
      (0 < quantumCapacity 𝒩 ↔ ∃ n : ℕ, 0 < n ∧ ∃ u v : Fin (dIn ^ n) → ℂ,
        IsOrthonormalPair u v ∧ 1 / 2 < sldRatio (𝒩.tensorPow n) u v) := by
  have hzero := quantumCapacity_eq_zero_iff 𝒩
  refine ⟨hzero, ?_⟩
  rw [pos_iff_ne_zero, ne_eq, hzero]
  push Not
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [SatisfiesQuadCriterion, fixed_block_equivalence _ (1 / 2) le_rfl]
  push Not
  rfl

/-- A channel with an input of at least one level has an output of at least one level. -/
theorem one_le_dOut {dIn dOut : ℕ} (hdIn : 1 ≤ dIn) (𝒩 : QuantumChannel dIn dOut) : 1 ≤ dOut := by
  refine Nat.one_le_iff_ne_zero.mpr ?_
  rintro rfl
  have h := 𝒩.trace_apply (Matrix.single ⟨0, hdIn⟩ ⟨0, hdIn⟩ 1)
  rw [Matrix.trace_single_eq_same] at h
  simp [Matrix.trace] at h

/-- **The values 0, 1/2 and 1, Section 2.4.** The supremum `R_∞` of the
transition ratios over all blocks and all orthonormal pairs is `0` exactly for the replacement channels,
`1/2` exactly for all other channels of capacity zero, and `1` exactly for the channels of positive
capacity. -/
theorem trichotomy {dIn dOut : ℕ} (hdIn : 1 ≤ dIn)
    (𝒩 : QuantumChannel dIn dOut) :
    (rInfty 𝒩 = 0 ↔ 𝒩.IsReplacement) ∧
      (rInfty 𝒩 = 1 / 2 ↔ quantumCapacity 𝒩 = 0 ∧ ¬ 𝒩.IsReplacement) ∧
      (rInfty 𝒩 = 1 ↔ 0 < quantumCapacity 𝒩) := by
  have hreplacement : 𝒩.IsReplacement → rInfty 𝒩 = 0 := rInfty_eq_zero_of_isReplacement 𝒩
  have hother : ¬ 𝒩.IsReplacement → 1 / 2 ≤ rInfty 𝒩 :=
    rInfty_ge_half_of_not_isReplacement 𝒩 hdIn (one_le_dOut hdIn 𝒩)
  have hpositive : 0 < quantumCapacity 𝒩 → rInfty 𝒩 = 1 := fun hQ =>
    rInfty_eq_one_of_highFidelity 𝒩 (admitsHighFidelityQubitCode_of_quantumCapacity_pos 𝒩 hQ)
  have hzero : quantumCapacity 𝒩 = 0 → rInfty 𝒩 ≤ 1 / 2 := fun hQ => by
    unfold rInfty
    refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨n, hn, u, v, huv, rfl⟩
    exact (fixed_block_equivalence _ (1 / 2) le_rfl).mp
      ((quantumCapacity_eq_zero_iff 𝒩).mp hQ n hn) u v huv
  have hcases : quantumCapacity 𝒩 = 0 ∨ 0 < quantumCapacity 𝒩 := eq_zero_or_pos _
  refine ⟨⟨fun h => ?_, hreplacement⟩, ⟨fun h => ⟨?_, fun hrep => ?_⟩, fun h => ?_⟩, ⟨fun h => ?_, hpositive⟩⟩
  · by_contra hrep
    linarith [hother hrep]
  · rcases hcases with hQ | hQ
    · exact hQ
    · linarith [hpositive hQ]
  · linarith [hreplacement hrep]
  · exact le_antisymm (hzero h.1) (hother h.2)
  · rcases hcases with hQ | hQ
    · linarith [hzero hQ]
    · exact hQ

end DepolarizingCriterion
