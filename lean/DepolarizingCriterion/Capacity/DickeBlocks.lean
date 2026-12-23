-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.DickeEntries
public import DepolarizingCriterion.Foundations.RatioTest

/-!
# The block formula for the ratio of adjacent Dicke states (Section 7)

`R = ∑ r b, G² / (F b + F (b + 1))` with `F = blockBase` and `G = blockTransition`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace DepolarizingCriterion

/-- `hiddenWeight` for a single block, without the multiplicity. -/
noncomputable def unitWeight (n k : ℕ) (t : ℝ) (r b g h : ℕ) : ℝ :=
  ((1 + t) / 2 * ((1 - t) / 2)) ^ r * ((1 - t) / 2) ^ (n - 2 * r - (g + h)) *
    t ^ (g + h) * (b.choose g : ℝ) * ((n - 2 * r - b).choose h : ℝ) * (k.choose g : ℝ) *
    ((n - k).choose h : ℝ) / (n.choose (g + h) : ℝ)

theorem hiddenWeight_eq_mul_unitWeight (n k : ℕ) (t : ℝ) (r b g h : ℕ) :
    hiddenWeight n k t r b g h = blockMult n r * unitWeight n k t r b g h := by
  unfold hiddenWeight unitWeight; ring

/-- The diagonal entry of the output on `|D_k⟩` at level `b` of one block with index `r`. -/
noncomputable def unitBase (n k : ℕ) (t : ℝ) (r b : ℕ) : ℝ :=
  ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), unitWeight n k t r b g h

/-- The transition entry from level `b` to level `b + 1` of one block with index `r`. -/
noncomputable def unitTransition (n k : ℕ) (t : ℝ) (r b : ℕ) : ℝ :=
  Real.sqrt (((b : ℝ) + 1) * (k + 1) / (((n : ℝ) - 2 * r - b) * (n - k))) *
    ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), unitWeight n k t r b g h * ((h : ℝ) / (g + 1))

theorem blockBase_eq (n k : ℕ) (t : ℝ) (r b : ℕ) :
    blockBase n k t r b = blockMult n r * unitBase n k t r b := by
  unfold blockBase unitBase
  simp only [hiddenWeight_eq_mul_unitWeight, Finset.mul_sum]

theorem blockTransition_eq (n k : ℕ) (t : ℝ) (r b : ℕ) :
    blockTransition n k t r b = blockMult n r * unitTransition n k t r b := by
  unfold blockTransition unitTransition
  simp only [hiddenWeight_eq_mul_unitWeight, mul_assoc, ← Finset.mul_sum]
  ring

/-- The output matrix of the channel on the generating vectors. -/
noncomputable def generatingMat (t : ℝ) (z w : ℂ) : Mat 2 :=
  !![(((1 - t) / 2 : ℝ) : ℂ) * (1 + z * w) + t, t * w; t * z,
    (((1 - t) / 2 : ℝ) : ℂ) * (1 + z * w) + t * z * w]

theorem generatingMat_det (t : ℝ) (z w : ℂ) :
    (generatingMat t z w).det = (((1 + t) / 2 * ((1 - t) / 2) : ℝ) : ℂ) * (1 + z * w) ^ 2 := by
  unfold generatingMat
  rw [Matrix.det_fin_two_of]
  push_cast; ring

/-- The entry of the output on the generating vectors between two vectors of the spin basis. -/
theorem generating_entry {n : ℕ} (B : SpinBasis n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s s' : B.ι)
    {a b : ℕ} (ha : a ≤ n - 2 * B.r s) (hb : b ≤ n - 2 * B.r s') (z w : ℂ) :
    innerC (B.e s a) ((((depolChannel t ht0 ht1).tensorPow n).apply
      (ketBra (vecTensorPow ![1, z] n) (vecTensorPow ![1, star w] n))).mulVec (B.e s' b)) =
      if s = s' then (generatingMat t z w).det ^ B.r s' *
        symEntry (generatingMat t z w) (n - 2 * B.r s') a b else 0 := by
  rw [tensorPow_apply_ketBra_vecTensorPow, depolChannel_apply_generating]
  change innerC (B.e s a) ((matTensorPow (generatingMat t z w) n).mulVec (B.e s' b)) = _
  rw [B.act _ s' b hb, innerC_smul_right, innerC_finset_sum_right]
  have hterm : ∀ c ∈ Finset.range (n - 2 * B.r s' + 1),
      innerC (B.e s a) (symEntry (generatingMat t z w) (n - 2 * B.r s') c b • B.e s' c) =
        if s = s' ∧ a = c then symEntry (generatingMat t z w) (n - 2 * B.r s') c b else 0 := by
    intro c hc
    rw [innerC_smul_right, B.orth s s' a c ha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hs : s = s'
  · subst hs
    simp only [true_and, if_true]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ha))]
  · simp [hs]

/-- The entry for two weight vectors. -/
noncomputable def weightEntry {n : ℕ} (B : SpinBasis n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s s' : B.ι)
    (a b i j : ℕ) : ℂ :=
  innerC (B.e s a) ((((depolChannel t ht0 ht1).tensorPow n).apply
    (ketBra (weightVec n i) (weightVec n j))).mulVec (B.e s' b))

theorem sum_weightEntry {n : ℕ} (B : SpinBasis n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s s' : B.ι)
    (a b : ℕ) (z w : ℂ) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), z ^ i * w ^ j * weightEntry B ht0 ht1 s s' a b i j =
      innerC (B.e s a) ((((depolChannel t ht0 ht1).tensorPow n).apply
        (ketBra (vecTensorPow ![1, z] n) (vecTensorPow ![1, star w] n))).mulVec (B.e s' b)) := by
  rw [vecTensorPow_eq_sum, vecTensorPow_eq_sum, ketBra_sum_sum, QuantumChannel.apply_sum, Matrix.sum_mulVec,
    innerC_finset_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [QuantumChannel.apply_sum, Matrix.sum_mulVec, innerC_finset_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [QuantumChannel.apply_smul, Matrix.smul_mulVec, innerC_smul_right]
  rfl

private theorem one_add_pow_expand (x : ℂ) {N n : ℕ} (hN : N ≤ n) :
    (1 + x) ^ N = ∑ m ∈ Finset.range (n + 1), x ^ m * (N.choose m : ℂ) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hm)]
  simp

/-- The coefficient of the monomial with the numbers `g`, `h`, `m`. -/
noncomputable def entryCoeff (n : ℕ) (t : ℝ) (r a b : ℕ) (x : (ℕ × ℕ) × ℕ) : ℝ :=
  Real.sqrt (((n - 2 * r).choose b : ℝ) / ((n - 2 * r).choose a : ℝ)) *
    (((1 + t) / 2 * ((1 - t) / 2)) ^ r * ((1 - t) / 2) ^ (n - 2 * r - (x.1.1 + x.1.2)) *
      t ^ (x.1.1 + x.1.2) * (b.choose x.1.1 : ℝ) * ((n - 2 * r - b).choose x.1.2 : ℝ)) *
    ((if b ≤ a + x.1.1 then ((x.1.1 + x.1.2).choose (a + x.1.1 - b) : ℝ) else 0) *
      ((n - (x.1.1 + x.1.2)).choose x.2 : ℝ))

theorem block_generating_expansion {n r : ℕ} (hr : 2 * r ≤ n) (t : ℝ) {a b : ℕ} (hb : b ≤ n - 2 * r)
    (z w : ℂ) :
    (generatingMat t z w).det ^ r * symEntry (generatingMat t z w) (n - 2 * r) a b =
      ∑ x ∈ (Finset.range (b + 1) ×ˢ Finset.range (n - 2 * r - b + 1)) ×ˢ Finset.range (n + 1),
        (entryCoeff n t r a b x : ℂ) * z ^ (a + x.1.1 - b + x.2) * w ^ (x.1.1 + x.2) := by
  rw [generatingMat_det]
  unfold symEntry
  unfold generatingMat
  rw [columnPoly_coeff_channel, Finset.sum_product, Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hg' : g ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
  have hh' : h ≤ n - 2 * r - b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  have hexp : b - g + (n - 2 * r - b - h) = n - 2 * r - (g + h) := by omega
  have hpow : (1 + z * w) ^ (2 * r) * (1 + z * w) ^ (n - 2 * r - (g + h)) = (1 + z * w) ^ (n - (g + h)) := by
    rw [← pow_add]; congr 1; omega
  have hexpand := one_add_pow_expand (z * w) (show n - (g + h) ≤ n by omega)
  rw [hexp, mul_pow, mul_pow, ← pow_mul]
  unfold entryCoeff
  dsimp only
  calc
    _ = (Real.sqrt (((n - 2 * r).choose b : ℝ) / ((n - 2 * r).choose a : ℝ)) : ℂ) *
          ((((1 + t) / 2 * ((1 - t) / 2) : ℝ) : ℂ) ^ r * (((1 - t) / 2 : ℝ) : ℂ) ^ (n - 2 * r - (g + h)) *
            (t : ℂ) ^ (g + h) * (b.choose g : ℂ) * ((n - 2 * r - b).choose h : ℂ)) *
          (if b ≤ a + g then ((g + h).choose (a + g - b) : ℂ) * z ^ (a + g - b) else 0) * w ^ g *
          ((1 + z * w) ^ (2 * r) * (1 + z * w) ^ (n - 2 * r - (g + h))) := by ring
    _ = _ := by
        rw [hpow, hexpand, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hle : b ≤ a + g
        · simp only [if_pos hle]
          push_cast
          rw [pow_add z, pow_add w, mul_pow]
          ring
        · simp only [if_neg hle]
          push_cast
          ring

/-- The entry for two weight vectors is zero between different blocks. -/
theorem weightEntry_eq_zero {n : ℕ} (B : SpinBasis n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {s s' : B.ι}
    (hs : s ≠ s') {a b i j : ℕ} (ha : a ≤ n - 2 * B.r s) (hb : b ≤ n - 2 * B.r s') (hi : i ≤ n) (hj : j ≤ n) :
    weightEntry B ht0 ht1 s s' a b i j = 0 := by
  have h := coeff_extract_two (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) (fun _ => 0) (n + 1)
    (weightEntry B ht0 ht1 s s' a b) (fun z w => by
      rw [sum_weightEntry, generating_entry B ht0 ht1 s s' ha hb, if_neg hs, Finset.sum_empty])
    (Nat.lt_succ_iff.mpr hi) (Nat.lt_succ_iff.mpr hj)
  simpa using h

/-- The entry for two weight vectors inside a block. -/
theorem weightEntry_self {n : ℕ} (B : SpinBasis n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : B.ι)
    {a b i j : ℕ} (ha : a ≤ n - 2 * B.r s) (hb : b ≤ n - 2 * B.r s) (hi : i ≤ n) (hj : j ≤ n) :
    weightEntry B ht0 ht1 s s a b i j =
      ((∑ g ∈ Finset.range (b + 1), ∑ h ∈ Finset.range (n - 2 * B.r s - b + 1), ∑ m ∈ Finset.range (n + 1),
        if a + g - b + m = i ∧ g + m = j then entryCoeff n t (B.r s) a b ((g, h), m) else 0 : ℝ) : ℂ) := by
  have h := coeff_extract_two
    ((Finset.range (b + 1) ×ˢ Finset.range (n - 2 * B.r s - b + 1)) ×ˢ Finset.range (n + 1))
    (fun x => (entryCoeff n t (B.r s) a b x : ℂ)) (fun x => a + x.1.1 - b + x.2) (fun x => x.1.1 + x.2) (n + 1)
    (weightEntry B ht0 ht1 s s a b) (fun z w => by
      rw [sum_weightEntry, generating_entry B ht0 ht1 s s ha hb, if_pos rfl,
        block_generating_expansion (B.r_le s) t hb])
    (Nat.lt_succ_iff.mpr hi) (Nat.lt_succ_iff.mpr hj)
  rw [h, Finset.sum_product, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

private theorem sum_shift {n k g : ℕ} (hk : k ≤ n) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range (n + 1), if g + m = k then f m else 0) = if g ≤ k then f (k - g) else 0 := by
  by_cases hg : g ≤ k
  · rw [if_pos hg, Finset.sum_eq_single (k - g)]
    · rw [if_pos (by omega)]
    · intro m _ hm
      rw [if_neg (by omega)]
    · intro hm
      exact absurd (Finset.mem_range.mpr (by omega)) hm
  · rw [if_neg hg]
    exact Finset.sum_eq_zero fun m _ => if_neg (by omega)

/-- Sums over the support of the weights can be written over `range (n + 1)`. -/
theorem sum_range_support {n l b : ℕ} (hl : l ≤ n) (hb : b ≤ l) (f : ℕ → ℕ → ℝ)
    (h0 : ∀ g h, b < g ∨ l - b < h → f g h = 0) :
    ∑ g ∈ Finset.range (b + 1), ∑ h ∈ Finset.range (l - b + 1), f g h =
      ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1), f g h := by
  calc
    _ = ∑ g ∈ Finset.range (b + 1), ∑ h ∈ Finset.range (n + 1), f g h := by
        refine Finset.sum_congr rfl fun g _ => ?_
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun h _ hh => ?_
        exact h0 g h (Or.inr (by simpa using hh))
    _ = _ := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun g _ hg => ?_
        exact Finset.sum_eq_zero fun h _ => h0 g h (Or.inl (by simpa using hg))

theorem unitWeight_eq_zero {n k : ℕ} {t : ℝ} {r b g h : ℕ} (hgh : b < g ∨ n - 2 * r - b < h) :
    unitWeight n k t r b g h = 0 := by
  rcases hgh with hg | hh
  · simp [unitWeight, Nat.choose_eq_zero_of_lt hg]
  · simp [unitWeight, Nat.choose_eq_zero_of_lt hh]

private theorem hyper_real {n k g h : ℕ} (hk : k ≤ n) (hgh : g + h ≤ n) :
    ((g + h).choose g : ℝ) * (if g ≤ k then ((n - (g + h)).choose (k - g) : ℝ) else 0) =
      (n.choose k : ℝ) * ((k.choose g : ℝ) * ((n - k).choose h : ℝ) / (n.choose (g + h) : ℝ)) := by
  have hpos : (0 : ℝ) < (n.choose (g + h) : ℝ) := by exact_mod_cast Nat.choose_pos hgh
  by_cases hg : g ≤ k
  · rw [if_pos hg]
    have hid := choose_mul_choose_mul_choose hk hg hgh
    have h' : (n.choose k : ℝ) * ((k.choose g : ℝ) * ((n - k).choose h : ℝ)) =
        (n.choose (g + h) : ℝ) * (((g + h).choose g : ℝ) * ((n - (g + h)).choose (k - g) : ℝ)) := by
      exact_mod_cast hid
    field_simp
    linear_combination -h'
  · rw [if_neg hg, Nat.choose_eq_zero_of_lt (by omega : k < g)]
    simp

/-- The diagonal entries on `|D_k⟩` before normalization. -/
theorem weightEntry_base {n k : ℕ} (hk : k ≤ n) (B : SpinBasis n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (s : B.ι) {a b : ℕ} (ha : a ≤ n - 2 * B.r s) (hb : b ≤ n - 2 * B.r s) :
    weightEntry B ht0 ht1 s s a b k k =
      if a = b then (((n.choose k : ℝ) * unitBase n k t (B.r s) b : ℝ) : ℂ) else 0 := by
  rw [weightEntry_self B ht0 ht1 s ha hb hk hk]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    congr 1
    unfold unitBase
    rw [← sum_range_support (n := n) (l := n - 2 * B.r s) (by omega) hb _
      (fun g h => unitWeight_eq_zero (n := n) (k := k) (t := t) (r := B.r s)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hg' := Finset.mem_range.mp hg
    have hh' := Finset.mem_range.mp hh
    have hcond : ∀ m, (a + g - a + m = k ∧ g + m = k) ↔ g + m = k := fun m => by omega
    simp only [hcond]
    rw [sum_shift hk (fun m => entryCoeff n t (B.r s) a a ((g, h), m))]
    have hpos : (0 : ℝ) < ((n - 2 * B.r s).choose a : ℝ) := by exact_mod_cast Nat.choose_pos ha
    have hyp := hyper_real (n := n) (k := k) (g := g) (h := h) hk (by omega)
    unfold entryCoeff unitWeight
    dsimp only
    rw [div_self hpos.ne', Real.sqrt_one, if_pos (Nat.le_add_right a g), Nat.add_sub_cancel_left]
    calc
      _ = ((1 + t) / 2 * ((1 - t) / 2)) ^ B.r s * ((1 - t) / 2) ^ (n - 2 * B.r s - (g + h)) * t ^ (g + h) *
            (a.choose g : ℝ) * ((n - 2 * B.r s - a).choose h : ℝ) *
            (((g + h).choose g : ℝ) * (if g ≤ k then ((n - (g + h)).choose (k - g) : ℝ) else 0)) := by
          split_ifs <;> ring
      _ = _ := by rw [hyp]; ring
  · rw [if_neg hab]
    norm_cast
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hc
    · unfold entryCoeff
      dsimp only
      rw [if_neg (by omega)]
      simp
    · rfl

private theorem level_ratio {l b : ℕ} (hb : b < l) :
    ((l.choose b : ℝ) / (l.choose (b + 1) : ℝ)) = ((b : ℝ) + 1) / ((l : ℝ) - b) := by
  have h := Nat.choose_succ_right_eq l b
  have h1 : (l.choose (b + 1) : ℝ) * ((b : ℝ) + 1) = (l.choose b : ℝ) * ((l : ℝ) - b) := by
    rw [← Nat.cast_sub hb.le]; exact_mod_cast h
  have h2 : (0 : ℝ) < (l.choose (b + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hb
  have h3 : (0 : ℝ) < (l : ℝ) - b := by
    have : (b : ℝ) < l := by exact_mod_cast hb
    linarith
  rw [div_eq_div_iff h2.ne' h3.ne']
  linear_combination -h1

/-- The transition entries before normalization. -/
theorem weightEntry_transition {n k : ℕ} (hk : k < n) (B : SpinBasis n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (s : B.ι) {a b : ℕ} (ha : a ≤ n - 2 * B.r s) (hb : b ≤ n - 2 * B.r s) :
    weightEntry B ht0 ht1 s s a b (k + 1) k =
      if a = b + 1 then (((n.choose k : ℝ) * (Real.sqrt (((b : ℝ) + 1) / (((n - 2 * B.r s : ℕ) : ℝ) - b)) *
        ∑ g ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1),
          unitWeight n k t (B.r s) b g h * ((h : ℝ) / (g + 1))) : ℝ) : ℂ) else 0 := by
  rw [weightEntry_self B ht0 ht1 s ha hb hk hk.le]
  by_cases hab : a = b + 1
  · subst hab
    rw [if_pos rfl]
    congr 1
    rw [← sum_range_support (n := n) (l := n - 2 * B.r s) (by omega) hb _
      (fun g h hgh => by
        rw [unitWeight_eq_zero (n := n) (k := k) (t := t) (r := B.r s) hgh, zero_mul]),
      ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hg' := Finset.mem_range.mp hg
    have hh' := Finset.mem_range.mp hh
    have hcond : ∀ m, (b + 1 + g - b + m = k + 1 ∧ g + m = k) ↔ g + m = k := fun m => by omega
    simp only [hcond]
    rw [sum_shift hk.le (fun m => entryCoeff n t (B.r s) (b + 1) b ((g, h), m))]
    have hyp := hyper_real (n := n) (k := k) (g := g) (h := h) hk.le (by omega)
    have hstep : ((g + h).choose (g + 1) : ℝ) = ((g + h).choose g : ℝ) * ((h : ℝ) / (g + 1)) := by
      have h1 := Nat.choose_succ_right_eq (g + h) g
      rw [Nat.add_sub_cancel_left] at h1
      have h2 : ((g + h).choose (g + 1) : ℝ) * ((g : ℝ) + 1) = ((g + h).choose g : ℝ) * h := by
        exact_mod_cast h1
      field_simp
      linear_combination h2
    unfold entryCoeff unitWeight
    dsimp only
    rw [level_ratio (show b < n - 2 * B.r s by omega), if_pos (show b ≤ b + 1 + g by omega),
      show b + 1 + g - b = g + 1 by omega, hstep]
    calc
      _ = Real.sqrt (((b : ℝ) + 1) / (((n - 2 * B.r s : ℕ) : ℝ) - b)) *
            (((1 + t) / 2 * ((1 - t) / 2)) ^ B.r s * ((1 - t) / 2) ^ (n - 2 * B.r s - (g + h)) * t ^ (g + h) *
            (b.choose g : ℝ) * ((n - 2 * B.r s - b).choose h : ℝ)) * ((h : ℝ) / (g + 1)) *
            (((g + h).choose g : ℝ) * (if g ≤ k then ((n - (g + h)).choose (k - g) : ℝ) else 0)) := by
          split_ifs <;> ring
      _ = _ := by rw [hyp]; ring
  · rw [if_neg hab]
    norm_cast
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hc
    · unfold entryCoeff
      dsimp only
      rw [if_neg (by omega)]
      simp
    · rfl

/-! ### Normalization -/

theorem ketBra_real_smul {d : ℕ} (x y : ℝ) (u v : Fin d → ℂ) :
    ketBra ((x : ℂ) • u) ((y : ℂ) • v) = ((x * y : ℝ) : ℂ) • ketBra u v := by
  ext i j
  simp only [ketBra, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem dicke_entry {n : ℕ} (B : SpinBasis n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s s' : B.ι) (a b i j : ℕ) :
    innerC (B.e s a) ((((depolChannel t ht0 ht1).tensorPow n).apply
      (ketBra (dickeVec n i) (dickeVec n j))).mulVec (B.e s' b)) =
      ((1 / Real.sqrt (n.choose i : ℝ) * (1 / Real.sqrt (n.choose j : ℝ)) : ℝ) : ℂ) *
        weightEntry B ht0 ht1 s s' a b i j := by
  rw [dickeVec_eq_smul_weightVec, dickeVec_eq_smul_weightVec, ketBra_real_smul, QuantumChannel.apply_smul,
    Matrix.smul_mulVec, innerC_smul_right]
  rfl

theorem dicke_base_entry {n k : ℕ} (hk : k ≤ n) (B : SpinBasis n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (s s' : B.ι) {a b : ℕ} (ha : a ≤ n - 2 * B.r s) (hb : b ≤ n - 2 * B.r s') :
    innerC (B.e s a) ((((depolChannel t ht0 ht1).tensorPow n).apply
      (ketBra (dickeVec n k) (dickeVec n k))).mulVec (B.e s' b)) =
      if s = s' ∧ a = b then (unitBase n k t (B.r s') b : ℂ) else 0 := by
  rw [dicke_entry]
  by_cases hs : s = s'
  · subst hs
    rw [weightEntry_base hk B ht0 ht1 s ha hb]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos ⟨rfl, hab⟩, ← Complex.ofReal_mul]
      congr 1
      have hpos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
      have hsq := Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (n.choose k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp
      rw [sq, hsq]
    · rw [if_neg hab, if_neg (fun h => hab h.2), mul_zero]
  · rw [weightEntry_eq_zero B ht0 ht1 hs ha hb hk hk, if_neg (fun h => hs h.1), mul_zero]

theorem dicke_transition_entry {n k : ℕ} (hk : k < n) (B : SpinBasis n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (s s' : B.ι) {a b : ℕ} (ha : a ≤ n - 2 * B.r s) (hb : b ≤ n - 2 * B.r s') :
    innerC (B.e s a) ((((depolChannel t ht0 ht1).tensorPow n).apply
      (ketBra (dickeVec n (k + 1)) (dickeVec n k))).mulVec (B.e s' b)) =
      if s = s' ∧ a = b + 1 then (unitTransition n k t (B.r s') b : ℂ) else 0 := by
  rw [dicke_entry]
  by_cases hs : s = s'
  · subst hs
    rw [weightEntry_transition hk B ht0 ht1 s ha hb]
    by_cases hab : a = b + 1
    · rw [if_pos hab, if_pos ⟨rfl, hab⟩, ← Complex.ofReal_mul]
      congr 1
      have hrle := B.r_le s
      have hbl : b < n - 2 * B.r s := by omega
      have hcast : ((n - 2 * B.r s : ℕ) : ℝ) = (n : ℝ) - 2 * B.r s := by
        rw [Nat.cast_sub hrle]; push_cast; ring
      have hd1 : (0 : ℝ) < (n : ℝ) - 2 * B.r s - b := by
        have : (b : ℝ) < ((n - 2 * B.r s : ℕ) : ℝ) := by exact_mod_cast hbl
        rw [hcast] at this; linarith
      have hd2 : (0 : ℝ) < (n : ℝ) - k := by
        have : (k : ℝ) < n := by exact_mod_cast hk
        linarith
      have hpos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
      have hpos' : (0 : ℝ) < (n.choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hk
      have hnorm : 1 / Real.sqrt (n.choose (k + 1) : ℝ) * (1 / Real.sqrt (n.choose k : ℝ)) * (n.choose k : ℝ) =
          Real.sqrt (((k : ℝ) + 1) / ((n : ℝ) - k)) := by
        rw [← level_ratio hk, Real.sqrt_div hpos.le]
        have hsq := Real.mul_self_sqrt hpos.le
        have hne : Real.sqrt (n.choose k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hne' : Real.sqrt (n.choose (k + 1) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos').ne'
        field_simp
        rw [sq, hsq]
      unfold unitTransition
      rw [← mul_assoc, hnorm, ← mul_assoc, ← Real.sqrt_mul (by positivity), hcast]
      congr 2
      field_simp
    · rw [if_neg hab, if_neg (fun h => hab h.2), mul_zero]
  · rw [weightEntry_eq_zero B ht0 ht1 hs ha hb hk hk.le, if_neg (fun h => hs h.1), mul_zero]

/-! ### The ratio -/

theorem unitWeight_nonneg {n k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r b g h : ℕ) :
    0 ≤ unitWeight n k t r b g h := by
  have hq : 0 ≤ (1 - t) / 2 := by linarith
  have hp : 0 ≤ (1 + t) / 2 := by linarith
  unfold unitWeight
  positivity

theorem unitBase_pos {n k : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (r b : ℕ) : 0 < unitBase n k t r b := by
  have hq : 0 < (1 - t) / 2 := by linarith
  have hp : 0 < (1 + t) / 2 := by linarith
  unfold unitBase
  refine Finset.sum_pos' (fun g _ => Finset.sum_nonneg fun h _ => unitWeight_nonneg ht0.le ht1.le r b g h)
    ⟨0, by simp, ?_⟩
  refine Finset.sum_pos' (fun h _ => unitWeight_nonneg ht0.le ht1.le r b 0 h) ⟨0, by simp, ?_⟩
  unfold unitWeight
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, div_one, add_zero, pow_zero, Nat.sub_zero]
  positivity

/-- **The block formula** for the ratio of adjacent Dicke states. -/
theorem dickeRatio_eq_blocks {n k : ℕ} (hk : k < n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    dickeRatio n k t ht0.le ht1.le =
      ∑ r ∈ Finset.range (n / 2 + 1), ∑ b ∈ Finset.range (n - 2 * r),
        blockTransition n k t r b ^ 2 / (blockBase n k t r b + blockBase n k t r (b + 1)) := by
  classical
  obtain ⟨B⟩ := exists_spinBasis n
  let I : Type := Σ s : B.ι, Fin (n - 2 * B.r s + 1)
  have hcard : Fintype.card I = Fintype.card (Fin (2 ^ n)) := by
    rw [Fintype.card_sigma, Fintype.card_fin, ← B.card]
    exact Finset.sum_congr rfl fun s _ => Fintype.card_fin _
  let idx : I ≃ Fin (2 ^ n) := Fintype.equivOfCardEq hcard
  let vec : I → Fin (2 ^ n) → ℂ := fun p => B.e p.1 p.2
  let val : I → ℝ := fun p => unitBase n k t (B.r p.1) p.2
  let U : Mat (2 ^ n) := Matrix.of fun x j => vec (idx.symm j) x
  let lam : Fin (2 ^ n) → ℝ := fun j => val (idx.symm j)
  have hlam : ∀ p, lam (idx p) = val p := fun p => by simp only [lam, Equiv.symm_apply_apply]
  have hentry : ∀ (A : Mat (2 ^ n)) (p p' : I),
      (Uᴴ * A * U) (idx p) (idx p') = innerC (B.e p.1 p.2) (A.mulVec (B.e p'.1 p'.2)) := by
    intro A p p'
    change _ = innerC (vec p) (A.mulVec (vec p'))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Equiv.symm_apply_apply,
      innerC, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hlevel : ∀ p : I, (p.2 : ℕ) ≤ n - 2 * B.r p.1 := fun p => Nat.lt_succ_iff.mp p.2.isLt
  have hU : Uᴴ * U = 1 := by
    ext i j
    obtain ⟨p, rfl⟩ := idx.surjective i
    obtain ⟨p', rfl⟩ := idx.surjective j
    have h := hentry 1 p p'
    rw [Matrix.mul_one, Matrix.one_mulVec, B.orth _ _ _ _ (hlevel p) (hlevel p')] at h
    rw [h, Matrix.one_apply]
    by_cases hpp : p = p'
    · subst hpp; simp
    · rw [if_neg (fun h0 => hpp (idx.injective h0)), if_neg]
      rintro ⟨h1, h2⟩
      obtain ⟨s, b⟩ := p
      obtain ⟨s', b'⟩ := p'
      dsimp only at h1 h2
      subst h1
      exact hpp (by rw [Fin.ext h2])
  have hdiag : Uᴴ * ((depolChannel t ht0.le ht1.le).tensorPow n).apply (ketBra (dickeVec n k) (dickeVec n k)) * U =
      Matrix.diagonal (fun i => (lam i : ℂ)) := by
    ext i j
    obtain ⟨p, rfl⟩ := idx.surjective i
    obtain ⟨p', rfl⟩ := idx.surjective j
    rw [hentry, dicke_base_entry hk.le B ht0.le ht1.le p.1 p'.1 (hlevel p) (hlevel p'), Matrix.diagonal_apply]
    by_cases hpp : p = p'
    · subst hpp
      rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, hlam]
    · rw [if_neg (fun h0 => hpp (idx.injective h0)), if_neg]
      rintro ⟨h1, h2⟩
      obtain ⟨s, b⟩ := p
      obtain ⟨s', b'⟩ := p'
      dsimp only at h1 h2
      subst h1
      exact hpp (by rw [Fin.ext h2])
  unfold dickeRatio
  rw [← sldRatio_basis_indep _ _ _ U lam hU hdiag]
  unfold sldRatioAtBasis
  dsimp only
  have hstep : ∀ p' : I, (∑ p : I, if 0 < lam (idx p) + lam (idx p') then
      Complex.normSq ((Uᴴ * ((depolChannel t ht0.le ht1.le).tensorPow n).apply
        (ketBra (dickeVec n (k + 1)) (dickeVec n k)) * U) (idx p) (idx p')) / (lam (idx p) + lam (idx p'))
        else 0) =
      if (p'.2 : ℕ) < n - 2 * B.r p'.1 then unitTransition n k t (B.r p'.1) p'.2 ^ 2 /
        (unitBase n k t (B.r p'.1) p'.2 + unitBase n k t (B.r p'.1) (p'.2 + 1)) else 0 := by
    rintro ⟨s, b⟩
    dsimp only
    have hterm : ∀ p : I, p ∈ Finset.univ → (if 0 < lam (idx p) + lam (idx ⟨s, b⟩) then
        Complex.normSq ((Uᴴ * ((depolChannel t ht0.le ht1.le).tensorPow n).apply
          (ketBra (dickeVec n (k + 1)) (dickeVec n k)) * U) (idx p) (idx ⟨s, b⟩)) /
            (lam (idx p) + lam (idx ⟨s, b⟩)) else 0) =
        if p.1 = s ∧ (p.2 : ℕ) = b + 1 then unitTransition n k t (B.r s) b ^ 2 /
          (unitBase n k t (B.r s) b + unitBase n k t (B.r s) (b + 1)) else 0 := by
      intro p _
      have hpos : 0 < lam (idx p) + lam (idx ⟨s, b⟩) :=
        add_pos (unitBase_pos ht0 ht1 _ _) (unitBase_pos ht0 ht1 _ _)
      rw [if_pos hpos, hentry, dicke_transition_entry hk B ht0.le ht1.le p.1 s (hlevel p)
        (Nat.lt_succ_iff.mp b.isLt), hlam, hlam]
      split_ifs with hc
      · obtain ⟨s', b'⟩ := p
        dsimp only at hc
        obtain ⟨rfl, h2⟩ := hc
        rw [Complex.normSq_ofReal, ← sq]
        change _ / (unitBase n k t (B.r s') b' + unitBase n k t (B.r s') b) = _
        rw [h2, add_comm (unitBase n k t (B.r s') (b + 1))]
      · simp
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hb
    · rw [Finset.sum_eq_single (⟨s, ⟨b + 1, by omega⟩⟩ : I)]
      · rw [if_pos ⟨rfl, rfl⟩]
      · rintro ⟨s', b'⟩ _ hne
        rw [if_neg]
        rintro ⟨h1, h2⟩
        dsimp only at h1 h2
        subst h1
        exact hne (by congr 1; exact Fin.ext h2)
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · refine Finset.sum_eq_zero fun p _ => if_neg ?_
      rintro ⟨h1, h2⟩
      have := hlevel p
      obtain ⟨s', b'⟩ := p
      dsimp only at h1 h2 this
      subst h1
      omega
  rw [Finset.sum_comm, ← idx.sum_comp]
  have hinner : ∀ p' : I, (∑ i : Fin (2 ^ n), if 0 < lam i + lam (idx p') then
      Complex.normSq ((Uᴴ * ((depolChannel t ht0.le ht1.le).tensorPow n).apply
        (ketBra (dickeVec n (k + 1)) (dickeVec n k)) * U) i (idx p')) / (lam i + lam (idx p')) else 0) = _ :=
    fun p' => (idx.sum_comp _).symm.trans (hstep p')
  rw [Finset.sum_congr rfl fun p' _ => hinner p', Fintype.sum_sigma]
  -- group the blocks by their index
  let Q : ℕ → ℝ := fun r => ∑ b ∈ Finset.range (n - 2 * r), unitTransition n k t r b ^ 2 /
    (unitBase n k t r b + unitBase n k t r (b + 1))
  have hblock : ∀ s : B.ι, (∑ b : Fin (n - 2 * B.r s + 1), if (b : ℕ) < n - 2 * B.r s then
      unitTransition n k t (B.r s) b ^ 2 / (unitBase n k t (B.r s) b + unitBase n k t (B.r s) (b + 1)) else 0) =
      Q (B.r s) := by
    intro s
    rw [Fin.sum_univ_eq_sum_range (fun b => if b < n - 2 * B.r s then
      unitTransition n k t (B.r s) b ^ 2 / (unitBase n k t (B.r s) b + unitBase n k t (B.r s) (b + 1)) else 0)
      (n - 2 * B.r s + 1), Finset.sum_range_succ, if_neg (lt_irrefl _), add_zero]
    exact Finset.sum_congr rfl fun b hb => if_pos (Finset.mem_range.mp hb)
  rw [Finset.sum_congr rfl fun s _ => hblock s]
  have hmaps : ∀ s ∈ (Finset.univ : Finset B.ι), B.r s ∈ Finset.range (n / 2 + 1) := fun s _ => by
    have := B.r_le s
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : 2 * r ≤ n := by have := Finset.mem_range.mp hr; omega
  rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2], Finset.sum_const, nsmul_eq_mul,
    B.count r (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [blockTransition_eq, blockBase_eq, blockBase_eq]
  have hsum : 0 < unitBase n k t r b + unitBase n k t r (b + 1) :=
    add_pos (unitBase_pos ht0 ht1 _ _) (unitBase_pos ht0 ht1 _ _)
  rcases eq_or_ne (blockMult n r) 0 with h0 | h0
  · simp [h0]
  · field_simp

end DepolarizingCriterion
