-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.Depolarizing
public import DepolarizingCriterion.LaneA.Sec2Criterion
public import DepolarizingCriterion.LaneA.Sec4CHSH
public import DepolarizingCriterion.LaneB.Sec6Obstructions
public import DepolarizingCriterion.LaneB.Sec6W3Quintic

/-!
# Lane B — Sections 6.5, 6.6 & 8: Certified Tilted Integer Witness, Independent Checks & Werner Corollary (`c11`)
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-! ### Part 1: Exact integer certificate checks -/

private theorem tilted_int_identities :
    let s : ℤ := (2 * tiltedB) ^ 3
    let A_vec : Fin 8 → ℤ := fun i => ∑ j : Fin 8, depolIntL tiltedA tiltedB tiltedW i j * tiltedU j
    let G : ℤ := ∑ i : Fin 8, tiltedV i * A_vec i
    let UU : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => tiltedU i * tiltedU j
    let H : ℤ := (depolIntL tiltedA tiltedB UU * (tiltedWᵀ * tiltedW + tiltedW * tiltedWᵀ)).trace
    (∑ i : Fin 8, tiltedU i * tiltedV i = 0) ∧
    (∑ i : Fin 8, tiltedV i * tiltedV i = 15577) ∧
    G = 65714275273068378695787947399544 ∧
    H = 1314261630644522284192395078794005920 ∧
    2 * (∑ i : Fin 8, A_vec i * A_vec i) - s * H =
      2608001909818386655066735974966103377112297760488536 ∧
    2 * G ^ 2 - 15577 * s * H =
      37534797622256885176675062671705427571469216303942815872 := by
  decide

/-! ### Part 2: 64-term Pauli-conjugation identity `𝒫 = 8 • ℒ` and exact match to `(2b)³ D_t^{⊗3}` -/

private def pauliBitStep (a b : ℤ) (h : ℕ) (M : Matrix (Fin 8) (Fin 8) ℤ) :
    Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    ∑ fb : Fin 2, ∑ gb : Fin 2,
      let kb := if fb.val = 0 ∧ gb.val = 0 then 0 else 1
      let sgn : ℤ := if gb.val = 1 ∧ ((i.val ^^^ j.val) &&& h) ≠ 0 then -1 else 1
      let fMask := if fb.val = 1 then h else 0
      (b + 3 * a) ^ (1 - kb) * (b - a) ^ kb * sgn * M (fin8Xor i fMask) (fin8Xor j fMask)

private theorem pauliBitStep_eq_two_bitMaskStep (a b : ℤ) (h : ℕ) (hh : h = 1 ∨ h = 2 ∨ h = 4)
    (M : Matrix (Fin 8) (Fin 8) ℤ) :
    pauliBitStep a b h M = (2 : ℤ) • bitMaskStep a b h M := by
  have hbit : ∀ (i j : Fin 8),
      (h = 1 ∨ h = 2 ∨ h = 4) →
      ((i.val ^^^ j.val) &&& h = 0 ↔ (i.val &&& h) = (j.val &&& h)) ∧
      fin8Xor i 0 = i ∧ fin8Xor j 0 = j := by
    intro i j h'
    rcases h' with rfl | rfl | rfl
    · revert i j; decide
    · revert i j; decide
    · revert i j; decide
  ext i j
  obtain ⟨hiff, hi0, hj0⟩ := hbit i j hh
  simp only [pauliBitStep, bitMaskStep, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.zero_ne_one, ↓reduceIte, hi0, hj0]
  by_cases hcond : (i.val &&& h) = (j.val &&& h)
  · have hxor : (i.val ^^^ j.val) &&& h = 0 := hiff.mpr hcond
    simp [hcond, hxor]; ring
  · have hxor : (i.val ^^^ j.val) &&& h ≠ 0 := fun h0 => hcond (hiff.mp h0)
    simp [hcond, hxor]; ring

private theorem sum_fin8_bits {α : Type*} [AddCommMonoid α] (F : Fin 8 → α) :
    ∑ x : Fin 8, F x =
      ∑ b2 : Fin 2, ∑ b1 : Fin 2, ∑ b0 : Fin 2,
        F ⟨4 * b2.val + 2 * b1.val + b0.val, by omega⟩ := by
  rw [Fin.sum_univ_eight]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, mul_zero, mul_one, zero_add, add_zero]
  change F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 =
    ((F 0 + F 1) + (F 2 + F 3)) + ((F 4 + F 5) + (F 6 + F 7))
  ac_rfl

private theorem pauli_bit_decomp (f2 f1 f0 g2 g1 g0 : Fin 2) (i j : Fin 8) :
    let f : Fin 8 := ⟨4 * f2.val + 2 * f1.val + f0.val, by omega⟩
    let g : Fin 8 := ⟨4 * g2.val + 2 * g1.val + g0.val, by omega⟩
    let k := hammingWeight 3 (f.val ||| g.val)
    let sgn : ℤ := if hammingWeight 3 ((i.val ^^^ j.val) &&& g.val) % 2 = 0 then 1 else -1
    let k2 := if f2.val = 0 ∧ g2.val = 0 then 0 else 1
    let s2 : ℤ := if g2.val = 1 ∧ ((i.val ^^^ j.val) &&& 4) ≠ 0 then -1 else 1
    let m2 := if f2.val = 1 then 4 else 0
    let i2 := fin8Xor i m2
    let j2 := fin8Xor j m2
    let k1 := if f1.val = 0 ∧ g1.val = 0 then 0 else 1
    let s1 : ℤ := if g1.val = 1 ∧ ((i2.val ^^^ j2.val) &&& 2) ≠ 0 then -1 else 1
    let m1 := if f1.val = 1 then 2 else 0
    let i1 := fin8Xor i2 m1
    let j1 := fin8Xor j2 m1
    let k0 := if f0.val = 0 ∧ g0.val = 0 then 0 else 1
    let s0 : ℤ := if g0.val = 1 ∧ ((i1.val ^^^ j1.val) &&& 1) ≠ 0 then -1 else 1
    let m0 := if f0.val = 1 then 1 else 0
    (3 - k = (1 - k2) + (1 - k1) + (1 - k0)) ∧
    (k = k2 + k1 + k0) ∧
    (sgn = s2 * s1 * s0) ∧
    (fin8Xor i f.val = fin8Xor i1 m0) ∧
    (fin8Xor j f.val = fin8Xor j1 m0) := by
  revert f2 f1 f0 g2 g1 g0 i j
  decide

private theorem depolPauliP_eq_pauliBitSteps (a b : ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) :
    depolPauliP a b M = pauliBitStep a b 4 (pauliBitStep a b 2 (pauliBitStep a b 1 M)) := by
  ext i j
  have hL : depolPauliP a b M i j =
      ∑ f2 : Fin 2, ∑ f1 : Fin 2, ∑ f0 : Fin 2,
      ∑ g2 : Fin 2, ∑ g1 : Fin 2, ∑ g0 : Fin 2,
        let f : Fin 8 := ⟨4 * f2.val + 2 * f1.val + f0.val, by omega⟩
        let g : Fin 8 := ⟨4 * g2.val + 2 * g1.val + g0.val, by omega⟩
        let k := hammingWeight 3 (f.val ||| g.val)
        let sgn : ℤ := if hammingWeight 3 ((i.val ^^^ j.val) &&& g.val) % 2 = 0 then 1 else -1
        (b + 3 * a) ^ (3 - k) * (b - a) ^ k * sgn * M (fin8Xor i f.val) (fin8Xor j f.val) := by
    unfold depolPauliP
    rw [Matrix.of_apply, sum_fin8_bits]
    refine Finset.sum_congr rfl fun f2 _ => Finset.sum_congr rfl fun f1 _ =>
      Finset.sum_congr rfl fun f0 _ => sum_fin8_bits _
  have hR : pauliBitStep a b 4 (pauliBitStep a b 2 (pauliBitStep a b 1 M)) i j =
      ∑ f2 : Fin 2, ∑ g2 : Fin 2, ∑ f1 : Fin 2, ∑ g1 : Fin 2, ∑ f0 : Fin 2, ∑ g0 : Fin 2,
        let k2 := if f2.val = 0 ∧ g2.val = 0 then 0 else 1
        let s2 : ℤ := if g2.val = 1 ∧ ((i.val ^^^ j.val) &&& 4) ≠ 0 then -1 else 1
        let m2 := if f2.val = 1 then 4 else 0
        let i2 := fin8Xor i m2
        let j2 := fin8Xor j m2
        let k1 := if f1.val = 0 ∧ g1.val = 0 then 0 else 1
        let s1 : ℤ := if g1.val = 1 ∧ ((i2.val ^^^ j2.val) &&& 2) ≠ 0 then -1 else 1
        let m1 := if f1.val = 1 then 2 else 0
        let i1 := fin8Xor i2 m1
        let j1 := fin8Xor j2 m1
        let k0 := if f0.val = 0 ∧ g0.val = 0 then 0 else 1
        let s0 : ℤ := if g0.val = 1 ∧ ((i1.val ^^^ j1.val) &&& 1) ≠ 0 then -1 else 1
        let m0 := if f0.val = 1 then 1 else 0
        ((b + 3 * a) ^ (1 - k2) * (b - a) ^ k2 * s2) *
        ((b + 3 * a) ^ (1 - k1) * (b - a) ^ k1 * s1) *
        ((b + 3 * a) ^ (1 - k0) * (b - a) ^ k0 * s0) *
        M (fin8Xor i1 m0) (fin8Xor j1 m0) := by
    simp only [pauliBitStep, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  rw [hL, hR]
  -- Swap sum orders on RHS from (f2, g2, f1, g1, f0, g0) to (f2, f1, f0, g2, g1, g0)
  conv_rhs =>
    arg 2; ext f2
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext f2; arg 2; ext f1; arg 2; ext g2
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext f2; arg 2; ext f1
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f2 _ => Finset.sum_congr rfl fun f1 _ =>
    Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun g2 _ =>
      Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun g0 _ => ?_
  obtain ⟨hk3, hk, hsgn, hxi, hxj⟩ := pauli_bit_decomp f2 f1 f0 g2 g1 g0 i j
  dsimp only at hk3 hk hsgn hxi hxj ⊢
  rw [hk3, hk, hsgn, hxi, hxj]
  simp only [pow_add]
  ring

private theorem depolPauliP_eq_eight_depolIntL (a b : ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) :
    depolPauliP a b M = (8 : ℤ) • depolIntL a b M := by
  have hsmul : ∀ (c : ℤ) (h : ℕ) (N : Matrix (Fin 8) (Fin 8) ℤ),
      bitMaskStep a b h (c • N) = c • bitMaskStep a b h N := by
    intro c h N; ext i j
    simp only [bitMaskStep, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [depolPauliP_eq_pauliBitSteps, pauliBitStep_eq_two_bitMaskStep a b 1 (Or.inl rfl),
    pauliBitStep_eq_two_bitMaskStep a b 2 (Or.inr (Or.inl rfl)),
    pauliBitStep_eq_two_bitMaskStep a b 4 (Or.inr (Or.inr rfl)),
    hsmul, hsmul, hsmul, smul_smul, smul_smul]
  norm_num [depolIntL]

private theorem bitMaskStep_map_cast (h : ℕ) (N : Matrix (Fin 8) (Fin 8) ℤ) :
    (bitMaskStep tiltedA tiltedB h N).map (Int.cast : ℤ → ℂ) =
      ((2 * tiltedB : ℤ) : ℂ) • depolBitStepC tiltedT h (N.map (Int.cast : ℤ → ℂ)) := by
  ext i j
  simp only [bitMaskStep, depolBitStepC, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, tiltedA, tiltedB, tiltedT]
  split_ifs <;> (push_cast; ring)

private theorem depolIntL_map_cast (M : Matrix (Fin 8) (Fin 8) ℤ) :
    (depolIntL tiltedA tiltedB M).map (Int.cast : ℤ → ℂ) =
      (((2 * tiltedB) ^ 3 : ℤ) : ℂ) •
        ((depolChannel tiltedT tiltedT_nonneg tiltedT_le_one).tensorPow 3).apply
          (M.map (Int.cast : ℤ → ℂ)) := by
  have hsmul : ∀ (c : ℂ) (h : ℕ) (N : Mat 8),
      depolBitStepC tiltedT h (c • N) = c • depolBitStepC tiltedT h N := by
    intro c h N; ext i j
    simp only [depolBitStepC, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [depol_tensorPow_three_eq_bitStep]
  unfold depolIntL
  rw [bitMaskStep_map_cast, bitMaskStep_map_cast, bitMaskStep_map_cast,
    hsmul, hsmul, hsmul, smul_smul, smul_smul]
  congr 1
  push_cast; ring

/-! ### Part 3 & 4: Orthonormality of `(u0, v0)`, violation on `[tiltedT, 1]`, and exact Sylvester bracket -/

private noncomputable def tiltedU0 : Fin (2 ^ 3) → ℂ :=
  fun i => (((tiltedU i : ℝ) / Real.sqrt (8137 : ℝ) : ℝ) : ℂ)

private noncomputable def tiltedV0 : Fin (2 ^ 3) → ℂ :=
  fun i => (((tiltedV i : ℝ) / Real.sqrt (15577 : ℝ) : ℝ) : ℂ)

private theorem tilted_orthonormal : IsOrthonormalPair tiltedU0 tiltedV0 := by
  have hU_sq : ∑ i : Fin 8, (tiltedU i : ℝ) ^ 2 = 8137 := by
    rw [Fin.sum_univ_eight]; norm_num [tiltedU]
  have hV_sq : ∑ i : Fin 8, (tiltedV i : ℝ) ^ 2 = 15577 := by
    rw [Fin.sum_univ_eight]; norm_num [tiltedV]
  have hUV : ∑ i : Fin 8, (tiltedU i : ℝ) * (tiltedV i : ℝ) = 0 := by
    rw [Fin.sum_univ_eight]; norm_num [tiltedU, tiltedV]
  refine ⟨?_, ?_, ?_⟩
  · unfold IsUnitVec normSq tiltedU0
    change ∑ i : Fin 8, _ = 1
    simp only [Complex.normSq_ofReal]
    have h1 : ∀ i : Fin 8,
        ((tiltedU i : ℝ) / Real.sqrt 8137) * ((tiltedU i : ℝ) / Real.sqrt 8137) =
        (tiltedU i : ℝ) ^ 2 / 8137 := by
      intro i
      rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by norm_num)]
    simp_rw [h1]
    rw [← Finset.sum_div, hU_sq]
    norm_num
  · unfold IsUnitVec normSq tiltedV0
    change ∑ i : Fin 8, _ = 1
    simp only [Complex.normSq_ofReal]
    have h1 : ∀ i : Fin 8,
        ((tiltedV i : ℝ) / Real.sqrt 15577) * ((tiltedV i : ℝ) / Real.sqrt 15577) =
        (tiltedV i : ℝ) ^ 2 / 15577 := by
      intro i
      rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by norm_num)]
    simp_rw [h1]
    rw [← Finset.sum_div, hV_sq]
    norm_num
  · unfold innerC tiltedU0 tiltedV0
    change ∑ i : Fin 8, _ = 0
    have h1 : ∑ i : Fin 8, star (((tiltedU i : ℝ) / Real.sqrt 8137 : ℝ) : ℂ) *
        (((tiltedV i : ℝ) / Real.sqrt 15577 : ℝ) : ℂ) =
        (((∑ i : Fin 8, (tiltedU i : ℝ) * (tiltedV i : ℝ)) /
          (Real.sqrt 8137 * Real.sqrt 15577) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [h1, hUV]; simp

/-- Exact denominator `den` for the 10-orbit rational Sylvester solution `B Y + Y B = den • E`. -/
private def sylvDen : ℤ :=
  49248837279511572686420130257218581878974770126441256377981833418750000

private def sylvOrbitVal (i j : Fin 8) : ℤ :=
  let wi := hammingWeight 3 i.val
  let wj := hammingWeight 3 j.val
  if wi % 2 = wj % 2 then 0
  else if wi = 0 ∧ wj = 1 then -1468491474319666268193709336758725174488484549103060590699466600184280
  else if wi = 0 ∧ wj = 3 then -103827078028606912478275939074431532651598710888620782959087581706625
  else if wi = 2 ∧ wj = 1 ∧ i.val + j.val ≠ 7 then 27680548817803759862817506880875220898553295106107186047861110021838861
  else if wi = 2 ∧ wj = 1 ∧ i.val + j.val = 7 then -4262016294936569200721706235328560485404199033610589967182292381092371
  else if wi = 2 ∧ wj = 3 then 2824351982595034892909455184998668783722217628577266140120218704503220
  else if wi = 1 ∧ wj = 0 then 6715148143021673334984489974937332930228750936299825930134618028235700
  else if wi = 3 ∧ wj = 0 then -3717302288817016517813481944450161630266678105097811315943606857579490
  else if wi = 1 ∧ wj = 2 ∧ i.val + j.val ≠ 7 then -447903188154847644018009218414838015260847988071451803082028472404760
  else if wi = 1 ∧ wj = 2 ∧ i.val + j.val = 7 then -874486589767298619759718795287217574341476916219392187898313226717410
  else 28567703013174942379764906574865998430092219445790923696673889931360700

private def sylvY : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of sylvOrbitVal

private def tiltedBInt : Matrix (Fin 8) (Fin 8) ℤ :=
  depolIntL tiltedA tiltedB (Matrix.of fun i j => tiltedU i * tiltedU j)

private def tiltedEInt : Matrix (Fin 8) (Fin 8) ℤ :=
  depolIntL tiltedA tiltedB (Matrix.of fun i j => tiltedV i * tiltedU j)

private theorem tilted_sylvester_int_eq :
    tiltedBInt * sylvY + sylvY * tiltedBInt = sylvDen • tiltedEInt := by
  decide

private theorem tilted_sylvester_bracket_int :
    let s : ℤ := (2 * tiltedB) ^ 3
    let tr : ℤ := (sylvYᵀ * tiltedEInt).trace
    let denom : ℤ := sylvDen * s * 15577
    2 * 10 ^ 15 * tr > (10 ^ 15 + 2 * 2576179) * denom ∧
    2 * 10 ^ 15 * tr < (10 ^ 15 + 2 * 2576180) * denom := by
  decide

private theorem tilted_ropt_bracket :
    let Ropt := sldRatio
      ((depolChannel tiltedT tiltedT_nonneg tiltedT_le_one).tensorPow 3) tiltedU0 tiltedV0
    (2576179 : ℝ) / 10 ^ 15 < Ropt - 1 / 2 ∧ Ropt - 1 / 2 < (2576180 : ℝ) / 10 ^ 15 := by
  set 𝒯 := (depolChannel tiltedT tiltedT_nonneg tiltedT_le_one).tensorPow 3
  set s : ℤ := (2 * tiltedB) ^ 3
  have hs_pos : (0 : ℝ) < (s : ℝ) := by unfold s tiltedB; norm_num
  have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs_pos
  have hden_pos : (0 : ℝ) < (sylvDen : ℝ) := by unfold sylvDen; norm_num
  have hden_ne : (sylvDen : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hden_pos
  have h8137_pos : (0 : ℝ) < Real.sqrt 8137 := Real.sqrt_pos.mpr (by norm_num)
  have h15577_pos : (0 : ℝ) < Real.sqrt 15577 := Real.sqrt_pos.mpr (by norm_num)
  have hUU : ketBra tiltedU0 tiltedU0 =
      ((1 / (8137 : ℝ) : ℝ) : ℂ) • (Matrix.of fun i j : Fin 8 => tiltedU i * tiltedU j).map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp only [ketBra, tiltedU0, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Int.cast_mul]
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hVU : ketBra tiltedV0 tiltedU0 =
      ((1 / (Real.sqrt 8137 * Real.sqrt 15577) : ℝ) : ℂ) •
        (Matrix.of fun i j : Fin 8 => tiltedV i * tiltedU j).map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp only [ketBra, tiltedU0, tiltedV0, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Int.cast_mul]
    push_cast; ring
  have hρ_eq : 𝒯.apply (ketBra tiltedU0 tiltedU0) =
      ((1 / ((s : ℝ) * 8137) : ℝ) : ℂ) • tiltedBInt.map (Int.cast : ℤ → ℂ) := by
    rw [hUU, QuantumChannel.apply_smul]
    have hL := depolIntL_map_cast (Matrix.of fun i j : Fin 8 => tiltedU i * tiltedU j)
    change tiltedBInt.map (Int.cast : ℤ → ℂ) = ((s : ℤ) : ℂ) • 𝒯.apply _ at hL
    rw [hL, smul_smul]
    have h1 : (((1 / ((s : ℝ) * 8137) : ℝ) : ℂ) * ((s : ℤ) : ℂ)) = ((1 / (8137 : ℝ) : ℝ) : ℂ) := by
      push_cast; field_simp [hs_ne]
    rw [h1]
  have hC_eq : 𝒯.apply (ketBra tiltedV0 tiltedU0) =
      ((1 / ((s : ℝ) * Real.sqrt 8137 * Real.sqrt 15577) : ℝ) : ℂ) •
        tiltedEInt.map (Int.cast : ℤ → ℂ) := by
    rw [hVU, QuantumChannel.apply_smul]
    have hL := depolIntL_map_cast (Matrix.of fun i j : Fin 8 => tiltedV i * tiltedU j)
    change tiltedEInt.map (Int.cast : ℤ → ℂ) = ((s : ℤ) : ℂ) • 𝒯.apply _ at hL
    rw [hL, smul_smul]
    have h1 : (((1 / ((s : ℝ) * Real.sqrt 8137 * Real.sqrt 15577) : ℝ) : ℂ) * ((s : ℤ) : ℂ)) =
        ((1 / (Real.sqrt 8137 * Real.sqrt 15577) : ℝ) : ℂ) := by
      push_cast; field_simp [hs_ne]
    rw [h1]
  let X : Mat 8 :=
    ((8137 / ((sylvDen : ℝ) * Real.sqrt 8137 * Real.sqrt 15577) : ℝ) : ℂ) •
      sylvY.map (Int.cast : ℤ → ℂ)
  have hsylv_map :
      tiltedBInt.map (Int.cast : ℤ → ℂ) * sylvY.map (Int.cast : ℤ → ℂ) +
      sylvY.map (Int.cast : ℤ → ℂ) * tiltedBInt.map (Int.cast : ℤ → ℂ) =
      ((sylvDen : ℤ) : ℂ) • tiltedEInt.map (Int.cast : ℤ → ℂ) := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => (M i j : ℂ)) tilted_sylvester_int_eq
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Int.cast_sum, Int.cast_mul,
      Int.cast_add] using h
  have hsylvX : 𝒯.apply (ketBra tiltedU0 tiltedU0) * X + X * 𝒯.apply (ketBra tiltedU0 tiltedU0) =
      𝒯.apply (ketBra tiltedV0 tiltedU0) := by
    rw [hρ_eq, hC_eq]
    set c1 : ℂ := ((1 / ((s : ℝ) * 8137) : ℝ) : ℂ)
    set c2 : ℂ := ((8137 / ((sylvDen : ℝ) * Real.sqrt 8137 * Real.sqrt 15577) : ℝ) : ℂ)
    have hX_eq : X = c2 • sylvY.map (Int.cast : ℤ → ℂ) := rfl
    rw [hX_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_comm c2 c1, ← smul_add, hsylv_map, smul_smul]
    congr 1
    simp only [c1, c2]
    push_cast
    have h8 : (8137 : ℂ) ≠ 0 := by norm_num
    field_simp [hs_ne, hden_ne, h8]
  have hpd := depolChannel_tensorPow_posDef 3 tiltedT tiltedT_nonneg
    (by unfold tiltedT; norm_num) tiltedU0 tilted_orthonormal.1
  have hR_eq : sldRatio 𝒯 tiltedU0 tiltedV0 =
      (((sylvYᵀ * tiltedEInt).trace : ℤ) : ℝ) / ((sylvDen : ℝ) * (s : ℝ) * 15577) := by
    rw [sldRatio_eq_trace_of_sylvester 𝒯 tiltedU0 tiltedV0 X hpd hsylvX, hC_eq]
    have hXh : Xᴴ =
        ((8137 / ((sylvDen : ℝ) * Real.sqrt 8137 * Real.sqrt 15577) : ℝ) : ℂ) •
          (sylvYᵀ).map (Int.cast : ℤ → ℂ) := by
      ext i j
      simp [X, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hXh, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
    have htr_map : ((sylvYᵀ).map (Int.cast : ℤ → ℂ) * tiltedEInt.map (Int.cast : ℤ → ℂ)).trace =
        (((sylvYᵀ * tiltedEInt).trace : ℤ) : ℂ) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    rw [htr_map]
    simp only [smul_eq_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h1 : Real.sqrt 8137 ^ 2 = 8137 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt 15577 ^ 2 = 15577 := Real.sq_sqrt (by norm_num)
    have hs_neR : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hden_neR : (sylvDen : ℝ) ≠ 0 := ne_of_gt hden_pos
    have hr1 : Real.sqrt 8137 ≠ 0 := ne_of_gt h8137_pos
    have hr2 : Real.sqrt 15577 ≠ 0 := ne_of_gt h15577_pos
    field_simp [hs_neR, hden_neR, hr1, hr2]
    rw [h1, h2]; ring
  dsimp only
  rw [hR_eq]
  obtain ⟨hlo_int, hhi_int⟩ := tilted_sylvester_bracket_int
  have hloR : ((10 ^ 15 + 2 * 2576179 : ℤ) : ℝ) * (((sylvDen * s * 15577 : ℤ) : ℝ)) <
      ((2 * 10 ^ 15 * (sylvYᵀ * tiltedEInt).trace : ℤ) : ℝ) := by
    exact_mod_cast hlo_int
  have hhiR : ((2 * 10 ^ 15 * (sylvYᵀ * tiltedEInt).trace : ℤ) : ℝ) <
      ((10 ^ 15 + 2 * 2576180 : ℤ) : ℝ) * (((sylvDen * s * 15577 : ℤ) : ℝ)) := by
    exact_mod_cast hhi_int
  have hdenom_pos : (0 : ℝ) < (sylvDen : ℝ) * (s : ℝ) * 15577 := by positivity
  push_cast at hloR hhiR
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hdenom_pos]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdenom_pos]; linarith

/-! ### Part 5: Two-qubit Werner state Choi identity and exact `chshScore = max 2 (2√2 t)` -/

private theorem sum_fin_two_mul_two {α : Type*} [AddCommMonoid α] (f : Fin (2 * 2) → α) :
    ∑ i : Fin (2 * 2), f i = f 0 + f 1 + f 2 + f 3 := by
  exact Fin.sum_univ_four f

private theorem wernerState_eq_choi (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    wernerState t =
      ((QuantumChannel.id 2).tensor (depolChannel t ht0 ht1)).apply
        (ketBra bellPhiPlus bellPhiPlus) := by
  let E00 : Mat 2 := Matrix.single 0 0 1
  let E01 : Mat 2 := Matrix.single 0 1 1
  let E10 : Mat 2 := Matrix.single 1 0 1
  let E11 : Mat 2 := Matrix.single 1 1 1
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hsym0 : (finProdFinEquiv (m := 2) (n := 2)).symm 0 = (0, 0) := by decide
  have hsym1 : (finProdFinEquiv (m := 2) (n := 2)).symm 1 = (0, 1) := by decide
  have hsym2 : (finProdFinEquiv (m := 2) (n := 2)).symm 2 = (1, 0) := by decide
  have hsym3 : (finProdFinEquiv (m := 2) (n := 2)).symm 3 = (1, 1) := by decide
  have hbell : ketBra bellPhiPlus bellPhiPlus =
      (1 / 2 : ℂ) • kronMat E00 E00 + (1 / 2 : ℂ) • kronMat E01 E01 +
      (1 / 2 : ℂ) • kronMat E10 E10 + (1 / 2 : ℂ) • kronMat E11 E11 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ketBra, bellPhiPlus, E00, E01, E10, E11, kronMat, kronRect, Matrix.single_apply,
        hsym0, hsym1, hsym2, hsym3, hsq2]
  rw [hbell, QuantumChannel.apply_add, QuantumChannel.apply_add, QuantumChannel.apply_add,
    QuantumChannel.apply_smul, QuantumChannel.apply_smul, QuantumChannel.apply_smul,
    QuantumChannel.apply_smul, QuantumChannel.apply_tensor_kronMat,
    QuantumChannel.apply_tensor_kronMat, QuantumChannel.apply_tensor_kronMat,
    QuantumChannel.apply_tensor_kronMat, QuantumChannel.apply_id, QuantumChannel.apply_id,
    QuantumChannel.apply_id, QuantumChannel.apply_id, depolChannel_apply, depolChannel_apply,
    depolChannel_apply, depolChannel_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wernerState, ketBra, bellPhiPlus, depolApply, E00, E01, E10, E11, kronMat, kronRect,
      Matrix.single_apply, Matrix.trace, Fin.sum_univ_two, hsym0, hsym1, hsym2, hsym3, hsq2] <;>
    ring

private theorem posSemidef_two_det_nonneg {M : Mat 2} (hM : M.PosSemidef) :
    0 ≤ (M 0 0).re ∧ 0 ≤ (M 1 1).re ∧ Complex.normSq (M 0 1) ≤ (M 0 0).re * (M 1 1).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM
  have h00_im : (M 0 0).im = 0 := by
    have h := congrArg (fun N => (N 0 0).im) hM.1
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h11_im : (M 1 1).im = 0 := by
    have h := congrArg (fun N => (N 1 1).im) hM.1
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h10 : M 1 0 = star (M 0 1) := by
    have h := congrArg (fun N => N 1 0) hM.1
    simpa [Matrix.conjTranspose_apply] using h.symm
  have h00 : 0 ≤ (M 0 0).re := by
    have h := (Complex.le_def.mp (hM.2 ![1, 0])).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have h11 : 0 ≤ (M 1 1).re := by
    have h := (Complex.le_def.mp (hM.2 ![0, 1])).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  refine ⟨h00, h11, ?_⟩
  set a0 : ℝ := (M 0 0).re
  set a1 : ℝ := (M 1 1).re
  have hM00_eq : M 0 0 = (a0 : ℂ) := Complex.ext rfl (by simp [h00_im])
  have hM11_eq : M 1 1 = (a1 : ℂ) := Complex.ext rfl (by simp [h11_im])
  by_cases h0 : a0 = 0
  · have hM00_zero : M 0 0 = 0 := by rw [hM00_eq, h0]; simp
    have hquad : ∀ k : ℝ, 0 ≤ -2 * k * Complex.normSq (M 0 1) + a1 := by
      intro k
      have h := (Complex.le_def.mp (hM.2 ![-(k : ℂ) * M 0 1, 1])).1
      simp only [Complex.zero_re] at h
      have hval : (star ![-(k : ℂ) * M 0 1, 1] ⬝ᵥ (M *ᵥ ![-(k : ℂ) * M 0 1, 1])).re =
          -2 * k * Complex.normSq (M 0 1) + a1 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, hM00_zero, h10, hM11_eq, zero_mul, zero_add, mul_one,
          Complex.star_def]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
          Complex.zero_re, Complex.zero_im]
        ring
      rw [hval] at h; exact h
    have hnsq0 : Complex.normSq (M 0 1) = 0 := by
      by_contra hne
      have hpos : 0 < Complex.normSq (M 0 1) :=
        lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hne)
      have hbad := hquad ((a1 + 1) / (2 * Complex.normSq (M 0 1)))
      have hne2 : 2 * Complex.normSq (M 0 1) ≠ 0 := by positivity
      have hsimp : -2 * ((a1 + 1) / (2 * Complex.normSq (M 0 1))) *
          Complex.normSq (M 0 1) + a1 = -1 := by
        field_simp [hne2]; ring
      linarith
    rw [hnsq0, h0, zero_mul]
  · have h0_pos : 0 < a0 := lt_of_le_of_ne h00 (Ne.symm h0)
    have h := (Complex.le_def.mp (hM.2 ![-(M 0 1), M 0 0])).1
    simp only [Complex.zero_re] at h
    have hval : (star ![-(M 0 1), M 0 0] ⬝ᵥ (M *ᵥ ![-(M 0 1), M 0 0])).re =
        a0 * (a0 * a1 - Complex.normSq (M 0 1)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, h10, hM00_eq, hM11_eq, Complex.star_def, Complex.conj_ofReal]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
      ring
    rw [hval] at h
    nlinarith

private theorem hermContraction_bloch_bound {A : Mat 2} (hA : IsHermContraction A) :
    let α : ℝ := (A 0 0 + A 1 1).re / 2
    let x : ℝ := (A 0 1).re
    let y : ℝ := (A 1 0).im
    let z : ℝ := (A 0 0 - A 1 1).re / 2
    A 0 0 = ((α + z : ℝ) : ℂ) ∧
    A 1 1 = ((α - z : ℝ) : ℂ) ∧
    A 0 1 = ⟨x, -y⟩ ∧
    A 1 0 = ⟨x, y⟩ ∧
    |α| + Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≤ 1 := by
  have h00_im : (A 0 0).im = 0 := by
    have h := congrArg (fun N => (N 0 0).im) hA.1
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h11_im : (A 1 1).im = 0 := by
    have h := congrArg (fun N => (N 1 1).im) hA.1
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h10 : A 1 0 = star (A 0 1) := by
    have h := congrArg (fun N => N 1 0) hA.1
    simpa [Matrix.conjTranspose_apply] using h.symm
  set α : ℝ := (A 0 0 + A 1 1).re / 2
  set x : ℝ := (A 0 1).re
  set y : ℝ := (A 1 0).im
  set z : ℝ := (A 0 0 - A 1 1).re / 2
  have hA00 : A 0 0 = ((α + z : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [α, z, Complex.ofReal_re, Complex.add_re, Complex.sub_re]; ring
    · simp [h00_im]
  have hA11 : A 1 1 = ((α - z : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [α, z, Complex.ofReal_re, Complex.add_re, Complex.sub_re]; ring
    · simp [h11_im]
  have hA01 : A 0 1 = ⟨x, -y⟩ := by
    apply Complex.ext
    · rfl
    · have hy : y = -(A 0 1).im := by simp [y, h10]
      linarith
  have hA10 : A 1 0 = ⟨x, y⟩ := by
    apply Complex.ext
    · simp [x, h10]
    · rfl
  refine ⟨hA00, hA11, hA01, hA10, ?_⟩
  obtain ⟨hm00, hm11, hdet⟩ := posSemidef_two_det_nonneg hA.2
  have hM00 : ((1 - A * A) 0 0).re = 1 - (α + z) ^ 2 - (x ^ 2 + y ^ 2) := by
    simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
      hA00, hA01, hA10, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hM11 : ((1 - A * A) 1 1).re = 1 - (α - z) ^ 2 - (x ^ 2 + y ^ 2) := by
    simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
      hA11, hA01, hA10, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hM01 : Complex.normSq ((1 - A * A) 0 1) = 4 * α ^ 2 * (x ^ 2 + y ^ 2) := by
    simp only [Matrix.sub_apply, Matrix.one_apply, zero_ne_one, ↓reduceIte, Matrix.mul_apply,
      Fin.sum_univ_two, hA00, hA11, hA01, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hM00] at hm00
  rw [hM11] at hm11
  rw [hM00, hM11, hM01] at hdet
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have htr : 0 ≤ 1 - α ^ 2 - r ^ 2 := by nlinarith [hr2]
  have hdet' : (2 * |α| * r) ^ 2 ≤ (1 - α ^ 2 - r ^ 2) ^ 2 := by
    have habs : |α| ^ 2 = α ^ 2 := sq_abs α
    nlinarith [hdet, hr2, habs]
  have h2ar : 2 * |α| * r ≤ 1 - α ^ 2 - r ^ 2 := by
    have hnn : 0 ≤ 2 * |α| * r := by positivity
    nlinarith
  have hsq_le : (|α| + r) ^ 2 ≤ 1 ^ 2 := by
    have habs : |α| ^ 2 = α ^ 2 := sq_abs α
    nlinarith [h2ar, habs]
  have hsum_nn : 0 ≤ |α| + r := by positivity
  nlinarith

private theorem werner_trace_kron (t : ℝ) (A B : Mat 2)
    (αA xA yA zA αB xB yB zB : ℝ)
    (hA00 : A 0 0 = ((αA + zA : ℝ) : ℂ)) (hA11 : A 1 1 = ((αA - zA : ℝ) : ℂ))
    (hA01 : A 0 1 = ⟨xA, -yA⟩) (hA10 : A 1 0 = ⟨xA, yA⟩)
    (hB00 : B 0 0 = ((αB + zB : ℝ) : ℂ)) (hB11 : B 1 1 = ((αB - zB : ℝ) : ℂ))
    (hB01 : B 0 1 = ⟨xB, -yB⟩) (hB10 : B 1 0 = ⟨xB, yB⟩) :
    (wernerState t * kronMat A B).trace.re =
      αA * αB + t * (xA * xB - yA * yB + zA * zB) := by
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; simp
  have hsym0 : (finProdFinEquiv (m := 2) (n := 2)).symm 0 = (0, 0) := by decide
  have hsym1 : (finProdFinEquiv (m := 2) (n := 2)).symm 1 = (0, 1) := by decide
  have hsym2 : (finProdFinEquiv (m := 2) (n := 2)).symm 2 = (1, 0) := by decide
  have hsym3 : (finProdFinEquiv (m := 2) (n := 2)).symm 3 = (1, 1) := by decide
  have h1 : (wernerState t * kronMat A B).trace =
      ((αA * αB + t * (xA * xB - yA * yB + zA * zB) : ℝ) : ℂ) := by
    unfold Matrix.trace Matrix.diag
    rw [sum_fin_two_mul_two]
    simp only [Matrix.mul_apply, sum_fin_two_mul_two, wernerState, ketBra, bellPhiPlus,
      kronMat, kronRect, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
      hsym0, hsym1, hsym2, hsym3, hA00, hA11, hA01, hA10, hB00, hB11, hB01, hB10]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      Complex.star_def, map_zero, Complex.conj_ofReal, Complex.ofReal_div, one_div, hsq2]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.inv_re, Complex.inv_im,
        Complex.normSq_ofNat, Complex.add_im, Complex.sub_im, Complex.mul_im]
      norm_num; ring
    · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.div_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.inv_im, Complex.inv_re,
        Complex.normSq_ofNat, Complex.add_re, Complex.sub_re, Complex.mul_re]
      norm_num; ring
  rw [h1, Complex.ofReal_re]

private theorem werner_chsh_upper (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (A0 A1 B0 B1 : Mat 2)
    (hA0 : IsHermContraction A0) (hA1 : IsHermContraction A1)
    (hB0 : IsHermContraction B0) (hB1 : IsHermContraction B1) :
    (wernerState t * chshOp A0 A1 B0 B1).trace.re ≤ max 2 (2 * Real.sqrt 2 * t) := by
  obtain ⟨hA0_00, hA0_11, hA0_01, hA0_10, hbA0⟩ := hermContraction_bloch_bound hA0
  obtain ⟨hA1_00, hA1_11, hA1_01, hA1_10, hbA1⟩ := hermContraction_bloch_bound hA1
  obtain ⟨hB0_00, hB0_11, hB0_01, hB0_10, hbB0⟩ := hermContraction_bloch_bound hB0
  obtain ⟨hB1_00, hB1_11, hB1_01, hB1_10, hbB1⟩ := hermContraction_bloch_bound hB1
  set α0 : ℝ := (A0 0 0 + A0 1 1).re / 2
  set x0 : ℝ := (A0 0 1).re; set y0 : ℝ := (A0 1 0).im; set z0 : ℝ := (A0 0 0 - A0 1 1).re / 2
  set α1 : ℝ := (A1 0 0 + A1 1 1).re / 2
  set x1 : ℝ := (A1 0 1).re; set y1 : ℝ := (A1 1 0).im; set z1 : ℝ := (A1 0 0 - A1 1 1).re / 2
  set β0 : ℝ := (B0 0 0 + B0 1 1).re / 2
  set u0 : ℝ := (B0 0 1).re; set v0 : ℝ := (B0 1 0).im; set w0 : ℝ := (B0 0 0 - B0 1 1).re / 2
  set β1 : ℝ := (B1 0 0 + B1 1 1).re / 2
  set u1 : ℝ := (B1 0 1).re; set v1 : ℝ := (B1 1 0).im; set w1 : ℝ := (B1 0 0 - B1 1 1).re / 2
  have hlin : wernerState t * chshOp A0 A1 B0 B1 =
      wernerState t * kronMat A0 B0 + wernerState t * kronMat A1 B0 +
      wernerState t * kronMat A0 B1 - wernerState t * kronMat A1 B1 := by
    unfold chshOp
    have ha : kronMat (A0 + A1) B0 = kronMat A0 B0 + kronMat A1 B0 := by
      ext i j; simp [kronMat, kronRect, add_mul]
    have hs : kronMat (A0 - A1) B1 = kronMat A0 B1 - kronMat A1 B1 := by
      ext i j; simp [kronMat, kronRect, sub_mul]
    rw [ha, hs, Matrix.mul_add, Matrix.mul_add, Matrix.mul_sub]; abel
  rw [hlin, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
    Complex.sub_re, Complex.add_re, Complex.add_re,
    werner_trace_kron t A0 B0 α0 x0 y0 z0 β0 u0 v0 w0 hA0_00 hA0_11 hA0_01 hA0_10 hB0_00 hB0_11 hB0_01 hB0_10,
    werner_trace_kron t A1 B0 α1 x1 y1 z1 β0 u0 v0 w0 hA1_00 hA1_11 hA1_01 hA1_10 hB0_00 hB0_11 hB0_01 hB0_10,
    werner_trace_kron t A0 B1 α0 x0 y0 z0 β1 u1 v1 w1 hA0_00 hA0_11 hA0_01 hA0_10 hB1_00 hB1_11 hB1_01 hB1_10,
    werner_trace_kron t A1 B1 α1 x1 y1 z1 β1 u1 v1 w1 hA1_00 hA1_11 hA1_01 hA1_10 hB1_00 hB1_11 hB1_01 hB1_10]
  set r0 : ℝ := Real.sqrt (x0 ^ 2 + y0 ^ 2 + z0 ^ 2)
  set r1 : ℝ := Real.sqrt (x1 ^ 2 + y1 ^ 2 + z1 ^ 2)
  set s0 : ℝ := Real.sqrt (u0 ^ 2 + v0 ^ 2 + w0 ^ 2)
  set s1 : ℝ := Real.sqrt (u1 ^ 2 + v1 ^ 2 + w1 ^ 2)
  set np : ℝ := Real.sqrt ((x0 + x1) ^ 2 + (y0 + y1) ^ 2 + (z0 + z1) ^ 2)
  set nm : ℝ := Real.sqrt ((x0 - x1) ^ 2 + (y0 - y1) ^ 2 + (z0 - z1) ^ 2)
  have hcs3 : ∀ a b c d e f : ℝ,
      a * d - b * e + c * f ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) * Real.sqrt (d ^ 2 + e ^ 2 + f ^ 2) := by
    intro a b c d e f
    have hsq : (a * d - b * e + c * f) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
      nlinarith [sq_nonneg (a * e + b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f + c * e)]
    rw [← Real.sqrt_mul (by positivity)]
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  have hdot_p : (x0 + x1) * u0 - (y0 + y1) * v0 + (z0 + z1) * w0 ≤ np * s0 := hcs3 _ _ _ _ _ _
  have hdot_m : (x0 - x1) * u1 - (y0 - y1) * v1 + (z0 - z1) * w1 ≤ nm * s1 := hcs3 _ _ _ _ _ _
  have hlin_bound :
      α0 * β0 + t * (x0 * u0 - y0 * v0 + z0 * w0) +
      (α1 * β0 + t * (x1 * u0 - y1 * v0 + z1 * w0)) +
      (α0 * β1 + t * (x0 * u1 - y0 * v1 + z0 * w1)) -
      (α1 * β1 + t * (x1 * u1 - y1 * v1 + z1 * w1)) ≤
      |α0 + α1| * |β0| + t * np * (1 - |β0|) +
      |α0 - α1| * |β1| + t * nm * (1 - |β1|) := by
    have h1 : (α0 + α1) * β0 ≤ |α0 + α1| * |β0| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : (α0 - α1) * β1 ≤ |α0 - α1| * |β1| := by rw [← abs_mul]; exact le_abs_self _
    have hs0_le : s0 ≤ 1 - |β0| := by linarith only [hbB0]
    have hs1_le : s1 ≤ 1 - |β1| := by linarith only [hbB1]
    have hnp_nn : 0 ≤ np := Real.sqrt_nonneg _
    have hnm_nn : 0 ≤ nm := Real.sqrt_nonneg _
    have h3 : t * ((x0 + x1) * u0 - (y0 + y1) * v0 + (z0 + z1) * w0) ≤ t * (np * (1 - |β0|)) :=
      mul_le_mul_of_nonneg_left (le_trans hdot_p (mul_le_mul_of_nonneg_left hs0_le hnp_nn)) ht0
    have h4 : t * ((x0 - x1) * u1 - (y0 - y1) * v1 + (z0 - z1) * w1) ≤ t * (nm * (1 - |β1|)) :=
      mul_le_mul_of_nonneg_left (le_trans hdot_m (mul_le_mul_of_nonneg_left hs1_le hnm_nn)) ht0
    linarith only [h1, h2, h3, h4]
  have hr02 : r0 ^ 2 = x0 ^ 2 + y0 ^ 2 + z0 ^ 2 := Real.sq_sqrt (by positivity)
  have hr12 : r1 ^ 2 = x1 ^ 2 + y1 ^ 2 + z1 ^ 2 := Real.sq_sqrt (by positivity)
  have hnp_tri : np ≤ r0 + r1 := by
    have hdot : x0 * x1 + y0 * y1 + z0 * z1 ≤ r0 * r1 := by
      have h := hcs3 x0 (-y0) z0 x1 y1 z1
      have heq : (-y0) ^ 2 = y0 ^ 2 := by ring
      rw [heq] at h
      linarith only [h]
    have h1 : (x0 + x1) ^ 2 + (y0 + y1) ^ 2 + (z0 + z1) ^ 2 ≤ (r0 + r1) ^ 2 := by
      nlinarith only [hdot, hr02, hr12]
    calc np ≤ Real.sqrt ((r0 + r1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = r0 + r1 := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hnm_tri : nm ≤ r0 + r1 := by
    have hdot : -(x0 * x1 + y0 * y1 + z0 * z1) ≤ r0 * r1 := by
      have h := hcs3 (-x0) y0 (-z0) x1 y1 z1
      have heq1 : (-x0) ^ 2 = x0 ^ 2 := by ring
      have heq2 : (-z0) ^ 2 = z0 ^ 2 := by ring
      rw [heq1, heq2] at h
      linarith only [h]
    have h1 : (x0 - x1) ^ 2 + (y0 - y1) ^ 2 + (z0 - z1) ^ 2 ≤ (r0 + r1) ^ 2 := by
      nlinarith only [hdot, hr02, hr12]
    calc nm ≤ Real.sqrt ((r0 + r1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = r0 + r1 := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hC11 : |α0 + α1| + |α0 - α1| ≤ max 2 (2 * Real.sqrt 2 * t) := by
    have ha0 : |α0| ≤ 1 := by linarith only [hbA0, Real.sqrt_nonneg (x0 ^ 2 + y0 ^ 2 + z0 ^ 2)]
    have ha1 : |α1| ≤ 1 := by linarith only [hbA1, Real.sqrt_nonneg (x1 ^ 2 + y1 ^ 2 + z1 ^ 2)]
    have h2 : |α0 + α1| + |α0 - α1| ≤ 2 := by
      have h0b := abs_le.mp ha0
      have h1b := abs_le.mp ha1
      rcases le_total 0 (α0 + α1) with hp | hp <;> rcases le_total 0 (α0 - α1) with hm | hm
      · rw [abs_of_nonneg hp, abs_of_nonneg hm]; linarith only [h0b.1, h0b.2, h1b.1, h1b.2]
      · rw [abs_of_nonneg hp, abs_of_nonpos hm]; linarith only [h0b.1, h0b.2, h1b.1, h1b.2]
      · rw [abs_of_nonpos hp, abs_of_nonneg hm]; linarith only [h0b.1, h0b.2, h1b.1, h1b.2]
      · rw [abs_of_nonpos hp, abs_of_nonpos hm]; linarith only [h0b.1, h0b.2, h1b.1, h1b.2]
    exact le_trans h2 (le_max_left _ _)
  have hC10 : |α0 + α1| + t * nm ≤ max 2 (2 * Real.sqrt 2 * t) := by
    have h1 : |α0 + α1| ≤ |α0| + |α1| := abs_add_le α0 α1
    have h2 : t * nm ≤ r0 + r1 := by
      have hnn : 0 ≤ r0 + r1 := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith only [hnm_tri, ht0, ht1, hnn]
    exact le_trans (by linarith only [hbA0, hbA1, h1, h2]) (le_max_left _ _)
  have hC01 : t * np + |α0 - α1| ≤ max 2 (2 * Real.sqrt 2 * t) := by
    have h1 : |α0 - α1| ≤ |α0| + |α1| := abs_sub α0 α1
    have h2 : t * np ≤ r0 + r1 := by
      have hnn : 0 ≤ r0 + r1 := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith only [hnp_tri, ht0, ht1, hnn]
    exact le_trans (by linarith only [hbA0, hbA1, h1, h2]) (le_max_left _ _)
  have hC00 : t * np + t * nm ≤ max 2 (2 * Real.sqrt 2 * t) := by
    have hr0_le : r0 ≤ 1 := by linarith only [hbA0, abs_nonneg α0]
    have hr1_le : r1 ≤ 1 := by linarith only [hbA1, abs_nonneg α1]
    have hpara : np ^ 2 + nm ^ 2 = 2 * (r0 ^ 2 + r1 ^ 2) := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hr02, hr12]
      ring
    have hsq : (np + nm) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
      have h2rt : (2 * Real.sqrt 2) ^ 2 = 8 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h2rt]
      nlinarith only [sq_nonneg (np - nm), hpara, hr0_le, hr1_le,
        Real.sqrt_nonneg (x0 ^ 2 + y0 ^ 2 + z0 ^ 2), Real.sqrt_nonneg (x1 ^ 2 + y1 ^ 2 + z1 ^ 2)]
    have hsum_le : np + nm ≤ 2 * Real.sqrt 2 := by
      have hnn : 0 ≤ np + nm := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h2nn : 0 ≤ 2 * Real.sqrt 2 := by positivity
      nlinarith only [hsq, hnn, h2nn]
    exact le_trans (by nlinarith only [hsum_le, ht0]) (le_max_right _ _)
  have hconv :
      |α0 + α1| * |β0| + t * np * (1 - |β0|) + |α0 - α1| * |β1| + t * nm * (1 - |β1|) =
      |β0| * |β1| * (|α0 + α1| + |α0 - α1|) +
      |β0| * (1 - |β1|) * (|α0 + α1| + t * nm) +
      (1 - |β0|) * |β1| * (t * np + |α0 - α1|) +
      (1 - |β0|) * (1 - |β1|) * (t * np + t * nm) := by ring
  have hb0_nn : 0 ≤ |β0| := abs_nonneg β0
  have hb1_nn : 0 ≤ |β1| := abs_nonneg β1
  have hb0_le : 0 ≤ 1 - |β0| := by linarith only [hbB0, Real.sqrt_nonneg (u0 ^ 2 + v0 ^ 2 + w0 ^ 2)]
  have hb1_le : 0 ≤ 1 - |β1| := by linarith only [hbB1, Real.sqrt_nonneg (u1 ^ 2 + v1 ^ 2 + w1 ^ 2)]
  set M : ℝ := max 2 (2 * Real.sqrt 2 * t)
  have hM_comb :
      |β0| * |β1| * M + |β0| * (1 - |β1|) * M +
      (1 - |β0|) * |β1| * M + (1 - |β0|) * (1 - |β1|) * M = M := by ring
  have hle_M :
      |α0 + α1| * |β0| + t * np * (1 - |β0|) + |α0 - α1| * |β1| + t * nm * (1 - |β1|) ≤ M := by
    rw [hconv, ← hM_comb]
    gcongr
  exact le_trans hlin_bound hle_M

private theorem werner_chshScore (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    chshScore (wernerState t) = max 2 (2 * Real.sqrt 2 * t) := by
  set S : Set ℝ :=
    { s : ℝ | ∃ (A0 A1 : Mat 2) (B0 B1 : Mat 2),
      IsHermContraction A0 ∧ IsHermContraction A1 ∧
      IsHermContraction B0 ∧ IsHermContraction B1 ∧
      s = (wernerState t * chshOp A0 A1 B0 B1).trace.re }
  have h2_mem : (2 : ℝ) ∈ S := by
    refine ⟨1, 1, 1, 1, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨Matrix.isHermitian_one, by simp [Matrix.PosSemidef.zero]⟩
    · exact ⟨Matrix.isHermitian_one, by simp [Matrix.PosSemidef.zero]⟩
    · exact ⟨Matrix.isHermitian_one, by simp [Matrix.PosSemidef.zero]⟩
    · exact ⟨Matrix.isHermitian_one, by simp [Matrix.PosSemidef.zero]⟩
    · have hch : chshOp (1 : Mat 2) 1 1 1 = (2 : ℂ) • (1 : Mat (2 * 2)) := by
        unfold chshOp
        have h1 : kronMat (1 + 1 : Mat 2) (1 : Mat 2) = (2 : ℂ) • (1 : Mat (2 * 2)) := by
          have hk1 : kronMat (1 : Mat 2) (1 : Mat 2) = (1 : Mat (2 * 2)) := QuantumChannel.kronRect_one
          have hadd : kronMat (1 + 1 : Mat 2) (1 : Mat 2) =
              kronMat (1 : Mat 2) (1 : Mat 2) + kronMat (1 : Mat 2) (1 : Mat 2) := by
            ext i j; simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
              Matrix.add_apply, add_mul]
          rw [hadd, hk1, two_smul]
        have h2 : kronMat (1 - 1 : Mat 2) (1 : Mat 2) = 0 := by
          ext i j; simp [kronMat, kronRect]
        rw [h1, h2, add_zero]
      rw [hch, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
      have htr : (wernerState t).trace = 1 := by
        rw [wernerState_eq_choi t ht0 ht1, QuantumChannel.apply_trace, ketBra_trace_self]
        have hbell_unit : normSq bellPhiPlus = 1 := by
          unfold normSq bellPhiPlus
          rw [sum_fin_two_mul_two]
          have hsym0 : (finProdFinEquiv (m := 2) (n := 2)).symm 0 = (0, 0) := by decide
          have hsym1 : (finProdFinEquiv (m := 2) (n := 2)).symm 1 = (0, 1) := by decide
          have hsym2 : (finProdFinEquiv (m := 2) (n := 2)).symm 2 = (1, 0) := by decide
          have hsym3 : (finProdFinEquiv (m := 2) (n := 2)).symm 3 = (1, 1) := by decide
          simp only [hsym0, hsym1, hsym2, hsym3, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Complex.normSq_zero, Complex.normSq_ofReal, div_mul_div_comm, one_mul,
            Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [hbell_unit]; simp
      rw [htr]; norm_num
  have hq_mem : (2 * Real.sqrt 2 * t : ℝ) ∈ S := by
    let B0 : Mat 2 := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ + pauliX)
    let B1 : Mat 2 := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (pauliZ - pauliX)
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hZ : IsHermContraction pauliZ := by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ], ?_⟩
      have h1 : (1 : Mat 2) - pauliZ * pauliZ = 0 := by
        ext i j; rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [pauliZ]
      rw [h1]; exact Matrix.PosSemidef.zero
    have hX : IsHermContraction pauliX := by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX], ?_⟩
      have h1 : (1 : Mat 2) - pauliX * pauliX = 0 := by
        ext i j; rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [pauliX]
      rw [h1]; exact Matrix.PosSemidef.zero
    have hB0 : IsHermContraction B0 := by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [B0, pauliZ, pauliX], ?_⟩
      have h1 : (1 : Mat 2) - B0 * B0 = 0 := by
        ext i j; rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;>
          simp [B0, pauliZ, pauliX] <;>
          linear_combination -2 * hsq2
      rw [h1]; exact Matrix.PosSemidef.zero
    have hB1 : IsHermContraction B1 := by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [B1, pauliZ, pauliX], ?_⟩
      have h1 : (1 : Mat 2) - B1 * B1 = 0 := by
        ext i j; rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;>
          simp [B1, pauliZ, pauliX] <;>
          linear_combination -2 * hsq2
      rw [h1]; exact Matrix.PosSemidef.zero
    refine ⟨pauliZ, pauliX, B0, B1, hZ, hX, hB0, hB1, ?_⟩
    unfold chshOp
    have hlin : wernerState t * (kronMat (pauliZ + pauliX) B0 + kronMat (pauliZ - pauliX) B1) =
        wernerState t * kronMat pauliZ B0 + wernerState t * kronMat pauliX B0 +
        wernerState t * kronMat pauliZ B1 - wernerState t * kronMat pauliX B1 := by
      have ha : kronMat (pauliZ + pauliX) B0 = kronMat pauliZ B0 + kronMat pauliX B0 := by
        ext i j; simp [kronMat, kronRect, add_mul]
      have hs : kronMat (pauliZ - pauliX) B1 = kronMat pauliZ B1 - kronMat pauliX B1 := by
        ext i j; simp [kronMat, kronRect, sub_mul]
      rw [ha, hs, Matrix.mul_add, Matrix.mul_add, Matrix.mul_sub]; abel
    rw [hlin, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
      Complex.sub_re, Complex.add_re, Complex.add_re]
    have h0c : (0 : ℂ) = ⟨0, 0⟩ := rfl
    have h1c : (1 : ℂ) = ⟨1, 0⟩ := rfl
    have hrt_c : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ⟨(Real.sqrt 2)⁻¹, 0⟩ := by
      rw [← Complex.ofReal_inv]; rfl
    have hrt_cn : -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ⟨-(Real.sqrt 2)⁻¹, 0⟩ := by
      rw [hrt_c]; apply Complex.ext <;> simp
    have htZB0 := werner_trace_kron t pauliZ B0 0 0 0 1 0 (1 / Real.sqrt 2) 0 (1 / Real.sqrt 2)
      (by simp [pauliZ]) (by simp [pauliZ]) (by simp [pauliZ, h0c]) (by simp [pauliZ, h0c])
      (by simp [B0, pauliZ, pauliX]) (by simp [B0, pauliZ, pauliX])
      (by simp [B0, pauliZ, pauliX]; exact hrt_c)
      (by simp [B0, pauliZ, pauliX]; exact hrt_c)
    have htXB0 := werner_trace_kron t pauliX B0 0 1 0 0 0 (1 / Real.sqrt 2) 0 (1 / Real.sqrt 2)
      (by simp [pauliX]) (by simp [pauliX]) (by simp [pauliX, h1c]) (by simp [pauliX, h1c])
      (by simp [B0, pauliZ, pauliX]) (by simp [B0, pauliZ, pauliX])
      (by simp [B0, pauliZ, pauliX]; exact hrt_c)
      (by simp [B0, pauliZ, pauliX]; exact hrt_c)
    have htZB1 := werner_trace_kron t pauliZ B1 0 0 0 1 0 (-(1 / Real.sqrt 2)) 0 (1 / Real.sqrt 2)
      (by simp [pauliZ]) (by simp [pauliZ]) (by simp [pauliZ, h0c]) (by simp [pauliZ, h0c])
      (by simp [B1, pauliZ, pauliX]) (by simp [B1, pauliZ, pauliX])
      (by simp [B1, pauliZ, pauliX]; exact hrt_cn)
      (by simp [B1, pauliZ, pauliX]; exact hrt_cn)
    have htXB1 := werner_trace_kron t pauliX B1 0 1 0 0 0 (-(1 / Real.sqrt 2)) 0 (1 / Real.sqrt 2)
      (by simp [pauliX]) (by simp [pauliX]) (by simp [pauliX, h1c]) (by simp [pauliX, h1c])
      (by simp [B1, pauliZ, pauliX]) (by simp [B1, pauliZ, pauliX])
      (by simp [B1, pauliZ, pauliX]; exact hrt_cn)
      (by simp [B1, pauliZ, pauliX]; exact hrt_cn)
    rw [htZB0, htXB0, htZB1, htXB1]
    have hrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hrt_ne]
    nlinarith [hrt]
  have hub : ∀ s ∈ S, s ≤ max 2 (2 * Real.sqrt 2 * t) := by
    rintro s ⟨A0, A1, B0, B1, hA0, hA1, hB0, hB1, rfl⟩
    exact werner_chsh_upper t ht0 ht1 A0 A1 B0 B1 hA0 hA1 hB0 hB1
  unfold chshScore
  apply le_antisymm
  · exact csSup_le ⟨2, h2_mem⟩ hub
  · exact max_le (le_csSup ⟨_, hub⟩ h2_mem) (le_csSup ⟨_, hub⟩ hq_mem)

/-! ### Main `c11` theorem -/

theorem c11_tilted_integer_certificate_and_werner_corollary :
    (let s : ℤ := (2 * tiltedB) ^ 3
      let A_vec : Fin 8 → ℤ := fun i => ∑ j : Fin 8, depolIntL tiltedA tiltedB tiltedW i j * tiltedU j
      let G : ℤ := ∑ i : Fin 8, tiltedV i * A_vec i
      let UU : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => tiltedU i * tiltedU j
      let H : ℤ := (depolIntL tiltedA tiltedB UU * (tiltedWᵀ * tiltedW + tiltedW * tiltedWᵀ)).trace
      (∑ i : Fin 8, tiltedU i * tiltedV i = 0) ∧
      (∑ i : Fin 8, tiltedV i * tiltedV i = 15577) ∧
      G = 65714275273068378695787947399544 ∧
      H = 1314261630644522284192395078794005920 ∧
      2 * (∑ i : Fin 8, A_vec i * A_vec i) - s * H =
        2608001909818386655066735974966103377112297760488536 ∧
      2 * G ^ 2 - 15577 * s * H =
        37534797622256885176675062671705427571469216303942815872) ∧
    (∀ M : Matrix (Fin 8) (Fin 8) ℤ,
      depolPauliP tiltedA tiltedB M = (8 : ℤ) • depolIntL tiltedA tiltedB M ∧
      (depolIntL tiltedA tiltedB M).map (Int.cast : ℤ → ℂ) =
        (((2 * tiltedB) ^ 3 : ℤ) : ℂ) •
          ((depolChannel tiltedT tiltedT_nonneg tiltedT_le_one).tensorPow 3).apply
            (M.map (Int.cast : ℤ → ℂ))) ∧
    (w3Quintic (tiltedT ^ 2) < 0 ∧
      ∀ (t : ℝ) (ht0 : tiltedT ≤ t) (ht1 : t ≤ 1),
        ¬ SatisfiesQuadCriterion
          ((depolChannel t (nonneg_of_ge_tiltedT ht0) ht1).tensorPow 3)) ∧
    (let u0 : Fin (2 ^ 3) → ℂ := fun i =>
        (((tiltedU i : ℝ) / Real.sqrt (8137 : ℝ) : ℝ) : ℂ)
      let v0 : Fin (2 ^ 3) → ℂ := fun i =>
        (((tiltedV i : ℝ) / Real.sqrt (15577 : ℝ) : ℝ) : ℂ)
      let Ropt := sldRatio ((depolChannel tiltedT tiltedT_nonneg tiltedT_le_one).tensorPow 3) u0 v0
      (2576179 : ℝ) / 10 ^ 15 < Ropt - 1 / 2 ∧ Ropt - 1 / 2 < (2576180 : ℝ) / 10 ^ 15) ∧
    (∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      wernerState t =
        ((QuantumChannel.id 2).tensor (depolChannel t ht0 ht1)).apply
          (ketBra bellPhiPlus bellPhiPlus) ∧
      chshScore (wernerState t) = max 2 (2 * Real.sqrt 2 * t)) ∧
    (∀ (t : ℝ) (ht0 : tiltedT ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2),
      chshScore (wernerState t) ≤ 2 ∧
      ¬ SatisfiesQuadCriterion
        ((depolChannel t (nonneg_of_ge_tiltedT ht0) (le_one_of_le_inv_sqrt_two ht1)).tensorPow 3)) := by
  have hw3_neg : w3Quintic (tiltedT ^ 2) < 0 := by
    unfold w3Quintic tiltedT; norm_num
  have hviol : ∀ (t : ℝ) (ht0 : tiltedT ≤ t) (ht1 : t ≤ 1),
      ¬ SatisfiesQuadCriterion
        ((depolChannel t (nonneg_of_ge_tiltedT ht0) ht1).tensorPow 3) := by
    intro t ht0 ht1 hquad
    have hropt : (1 / 2 : ℝ) <
        sldRatio ((depolChannel tiltedT tiltedT_nonneg tiltedT_le_one).tensorPow 3) tiltedU0 tiltedV0 := by
      have hlo := tilted_ropt_bracket.1
      linarith
    have hmono := sldRatio_depol_tensorPow_mono 3 tiltedT t tiltedT_nonneg ht0 ht1 tiltedU0 tiltedV0
    have hle := (c01_quadratic_criterion_equivalence.2.2.2.1 _ (1 / 2) le_rfl).mp hquad
      tiltedU0 tiltedV0 tilted_orthonormal
    linarith
  refine ⟨tilted_int_identities,
    fun M => ⟨depolPauliP_eq_eight_depolIntL tiltedA tiltedB M, depolIntL_map_cast M⟩,
    ⟨hw3_neg, hviol⟩,
    tilted_ropt_bracket,
    fun t ht0 ht1 => ⟨wernerState_eq_choi t ht0 ht1, werner_chshScore t ht0 ht1⟩,
    ?_⟩
  intro t ht0 ht1
  refine ⟨?_, hviol t ht0 (le_one_of_le_inv_sqrt_two ht1)⟩
  rw [werner_chshScore t (nonneg_of_ge_tiltedT ht0) (le_one_of_le_inv_sqrt_two ht1)]
  apply max_le le_rfl
  have hsq : 2 * Real.sqrt 2 * (1 / Real.sqrt 2) = 2 := by
    have hrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hrt]
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

end DepolarizingCriterion
