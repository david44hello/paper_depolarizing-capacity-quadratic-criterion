-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.ReferenceBlocks

/-!
# From a positive rate to a good qubit code

A code with at least two dimensions and a small error on every pure state is restricted to two levels.
Then polarization turns the fidelity of the pure states into a bound on every matrix unit.
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion

theorem apply_comp_eq {dIn dMid dOut : ℕ} (𝒯₂ : QuantumChannel dMid dOut) (𝒯₁ : QuantumChannel dIn dMid)
    (A : Mat dIn) : (𝒯₂.comp 𝒯₁).apply A = 𝒯₂.apply (𝒯₁.apply A) := by
  unfold QuantumChannel.apply
  change (∑ k : Fin (𝒯₂.numKraus * 𝒯₁.numKraus),
    𝒯₂.kraus (finProdFinEquiv.symm k).1 * 𝒯₁.kraus (finProdFinEquiv.symm k).2 * A *
      (𝒯₂.kraus (finProdFinEquiv.symm k).1 * 𝒯₁.kraus (finProdFinEquiv.symm k).2)ᴴ) = _
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ## The restriction to two levels -/

/-- The inclusion of the first two levels. -/
def firstTwo {K : ℕ} (hK : 2 ≤ K) : Matrix (Fin K) (Fin 2) ℂ :=
  Matrix.of fun k i => if k = Fin.castLE hK i then 1 else 0

theorem firstTwo_isometry {K : ℕ} (hK : 2 ≤ K) : (firstTwo hK)ᴴ * firstTwo hK = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, firstTwo, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.castLE hK i) (fun k _ hk => by simp [hk]) (by simp)]
  simp [Matrix.one_apply]

/-- The channel that puts a qubit into the first two levels. -/
def embedChannel {K : ℕ} (hK : 2 ≤ K) : QuantumChannel 2 K where
  numKraus := 1
  kraus := fun _ => firstTwo hK
  trace_preserving := by simp [firstTwo_isometry]

/-- The Kraus operators of the way back: the first two levels stay, every other level goes to `|0⟩`. -/
def restrictKraus {K : ℕ} (hK : 2 ≤ K) : Fin (K + 1) → Matrix (Fin 2) (Fin K) ℂ :=
  Fin.cons (firstTwo hK)ᴴ fun k => if k.val < 2 then 0 else Matrix.single 0 k 1

theorem restrictKraus_trace_preserving {K : ℕ} (hK : 2 ≤ K) :
    ∑ k, (restrictKraus hK k)ᴴ * restrictKraus hK k = 1 := by
  have hfirst : ((firstTwo hK)ᴴ)ᴴ * (firstTwo hK)ᴴ =
      Matrix.diagonal fun k : Fin K => if k.val < 2 then (1 : ℂ) else 0 := by
    ext a b
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply, firstTwo,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.ext_iff, Fin.val_castLE,
      Fin.val_zero, Fin.val_one]
    by_cases hab : a.val = b.val
    · rcases Nat.lt_or_ge b.val 2 with hb | hb
      · interval_cases h : b.val <;> simp [hab]
      · have h₀ : b.val ≠ 0 := by omega
        have h₁ : b.val ≠ 1 := by omega
        simp [hab, h₀, h₁, not_lt.mpr hb]
    · by_cases ha₀ : a.val = 0 <;> by_cases ha₁ : a.val = 1 <;> by_cases hb₀ : b.val = 0 <;>
        by_cases hb₁ : b.val = 1 <;> simp_all
  have hrest : ∀ k : Fin K, (if k.val < 2 then (0 : Matrix (Fin 2) (Fin K) ℂ) else Matrix.single 0 k 1)ᴴ *
      (if k.val < 2 then (0 : Matrix (Fin 2) (Fin K) ℂ) else Matrix.single 0 k 1) =
      Matrix.diagonal fun a : Fin K => if a = k then (if k.val < 2 then (0 : ℂ) else 1) else 0 := by
    intro k
    split_ifs with hk
    · rw [Matrix.mul_zero]
      ext a b
      simp [Matrix.diagonal_apply]
    · have hproduct : (Matrix.single 0 k 1 : Matrix (Fin 2) (Fin K) ℂ)ᴴ *
          (Matrix.single 0 k 1 : Matrix (Fin 2) (Fin K) ℂ) = Matrix.single k k 1 := by
        rw [Matrix.conjTranspose_single]
        simp
      rw [hproduct]
      ext a b
      by_cases hab : a = b
      · subst hab
        by_cases hak : a = k
        · subst hak
          simp
        · simp [hak, Matrix.single_apply, Ne.symm hak]
      · by_cases hak : k = a
        · subst hak
          simp [Matrix.diagonal_apply, hab, Matrix.single_apply]
        · simp [Matrix.diagonal_apply, hab, Matrix.single_apply, hak]
  rw [Fin.sum_univ_succ]
  simp only [restrictKraus, Fin.cons_zero, Fin.cons_succ]
  rw [hfirst, Finset.sum_congr rfl fun k _ => hrest k]
  ext a b
  rw [Matrix.add_apply, Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs <;> simp
  · simp [Matrix.diagonal_apply, hab, Matrix.one_apply]

/-- The channel back from `K` levels to a qubit. -/
def restrictChannel {K : ℕ} (hK : 2 ≤ K) : QuantumChannel K 2 where
  numKraus := K + 1
  kraus := restrictKraus hK
  trace_preserving := restrictKraus_trace_preserving hK

theorem innerC_firstTwo {K : ℕ} (hK : 2 ≤ K) (x : Fin 2 → ℂ) :
    innerC (firstTwo hK *ᵥ x) (firstTwo hK *ᵥ x) = innerC x x := by
  rw [innerC_mulVec_left, Matrix.mulVec_mulVec, firstTwo_isometry, Matrix.one_mulVec]

/-- The restriction to two levels does not lower the fidelity of a pure state. -/
theorem pureFidelity_restrict {K : ℕ} (hK : 2 ≤ K) (𝒯 : QuantumChannel K K) (x : Fin 2 → ℂ) :
    pureFidelity 𝒯 (firstTwo hK *ᵥ x) ≤
      pureFidelity ((restrictChannel hK).comp (𝒯.comp (embedChannel hK))) x := by
  have hembed : (embedChannel hK).apply (ketBra x x) =
      ketBra (firstTwo hK *ᵥ x) (firstTwo hK *ᵥ x) := by
    rw [← mul_ketBra_mul_conjTranspose]
    unfold QuantumChannel.apply
    exact Fin.sum_univ_one _
  set σ := 𝒯.apply (ketBra (firstTwo hK *ᵥ x) (firstTwo hK *ᵥ x)) with hσ
  have hσpos : σ.PosSemidef := 𝒯.apply_posSemidef (ketBra_self_posSemidef _)
  have hterm : ∀ R : Matrix (Fin 2) (Fin K) ℂ,
      innerC x ((R * σ * Rᴴ) *ᵥ x) = innerC (Rᴴ *ᵥ x) (σ *ᵥ (Rᴴ *ᵥ x)) := by
    intro R
    rw [innerC_mulVec_left, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsum : innerC x ((restrictChannel hK).apply σ *ᵥ x) =
      ∑ k : Fin (K + 1), innerC x ((restrictKraus hK k * σ * (restrictKraus hK k)ᴴ) *ᵥ x) := by
    rw [← innerC_sum_right]
    congr 1
    unfold QuantumChannel.apply
    exact Matrix.sum_mulVec _ _ _
  unfold pureFidelity
  rw [apply_comp_eq, apply_comp_eq, hembed, ← hσ, hsum, Fin.sum_univ_succ, Complex.add_re]
  have hzero : innerC x ((restrictKraus hK 0 * σ * (restrictKraus hK 0)ᴴ) *ᵥ x) =
      innerC (firstTwo hK *ᵥ x) (σ *ᵥ (firstTwo hK *ᵥ x)) := by
    rw [hterm]
    simp only [restrictKraus, Fin.cons_zero, Matrix.conjTranspose_conjTranspose]
  rw [hzero, Complex.re_sum]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => ?_)
  rw [hterm]
  exact ((posSemidef_iff_innerC σ).mp hσpos).2 _

/-! ## From the fidelity of pure states to matrix units -/

theorem normSq_entry_le {d : ℕ} {ρ : Mat d} (hρ : ρ.PosSemidef) (i j : Fin d) :
    Complex.normSq (ρ i j) ≤ (ρ i i).re * (ρ j j).re := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  have hentry : ∀ a b, ρ a b = innerC (fun k => star (v k a)) (fun k => star (v k b)) := by
    intro a b
    rw [hv]
    simp [innerC, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hdiag : ∀ a, (ρ a a).re = normSq fun k => star (v k a) := by
    intro a
    rw [hentry, innerC_self_eq_normSq, Complex.ofReal_re]
  rw [hentry, hdiag, hdiag]
  exact innerC_cauchy_schwarz _ _

theorem norm_apply_ketBra_sub_le {d : ℕ} (𝒯 : QuantumChannel d d) {x : Fin d → ℂ} (hx : IsUnitVec x)
    {δ : ℝ} (hδ : 1 - δ ≤ pureFidelity 𝒯 x) (i j : Fin d) :
    ‖(𝒯.apply (ketBra x x) - ketBra x x) i j‖ ≤ Real.sqrt (2 * δ) := by
  set ρ := 𝒯.apply (ketBra x x) with hρ
  have hρpos : ρ.PosSemidef := 𝒯.apply_posSemidef (ketBra_self_posSemidef _)
  have htrace : ∑ a, (ρ a a).re = 1 := by
    have h : ρ.trace = 1 := by
      rw [hρ, 𝒯.trace_apply, ← Matrix.one_mul (ketBra x x), trace_mul_ketBra, Matrix.one_mulVec,
        innerC_self_eq_normSq, hx, Complex.ofReal_one]
    have hre := congrArg Complex.re h
    rwa [Matrix.trace, Complex.re_sum, Complex.one_re] at hre
  have hsquares : ∑ a, ∑ b, Complex.normSq (ρ a b) ≤ 1 := by
    calc ∑ a, ∑ b, Complex.normSq (ρ a b) ≤ ∑ a, ∑ b, (ρ a a).re * (ρ b b).re :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => normSq_entry_le hρpos a b
      _ = 1 := by rw [← Finset.sum_mul_sum, htrace, one_mul]
  have hfidelity : ∑ a, ∑ b, (ρ a b * star (x a * star (x b))).re = pureFidelity 𝒯 x := by
    unfold pureFidelity innerC
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.re_sum]
    congr 1
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul', star_star]
    ring
  have hpure : ∑ a, ∑ b, Complex.normSq (x a * star (x b)) = 1 := by
    simp only [Complex.normSq_mul, normSq_star]
    rw [← Finset.sum_mul_sum]
    change normSq x * normSq x = 1
    rw [hx, one_mul]
  have htotal : ∑ a, ∑ b, Complex.normSq ((ρ - ketBra x x) a b) ≤ 2 * δ := by
    have hexpand : ∀ a b, Complex.normSq ((ρ - ketBra x x) a b) = Complex.normSq (ρ a b) +
        Complex.normSq (x a * star (x b)) - 2 * (ρ a b * star (x a * star (x b))).re := by
      intro a b
      rw [Matrix.sub_apply]
      exact Complex.normSq_sub _ _
    simp only [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hfidelity, hpure]
    linarith
  have hentry : Complex.normSq ((ρ - ketBra x x) i j) ≤ 2 * δ :=
    ((Finset.single_le_sum (f := fun b => Complex.normSq ((ρ - ketBra x x) i b))
      (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, Complex.normSq ((ρ - ketBra x x) a b))
        (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ i))).trans htotal
  refine Real.le_sqrt_of_sq_le ?_
  rwa [← Complex.normSq_eq_norm_sq]

/-- Polarization for `|p⟩⟨q|`. -/
theorem ketBra_polarization {d : ℕ} (p q : Fin d → ℂ) {t : ℝ} (ht : t * t = 1 / 2) :
    ketBra p q = (1 / 2 : ℂ) • (ketBra ((t : ℂ) • (p + q)) ((t : ℂ) • (p + q)) +
      Complex.I • ketBra ((t : ℂ) • (p + Complex.I • q)) ((t : ℂ) • (p + Complex.I • q)) -
      ketBra ((t : ℂ) • (p - q)) ((t : ℂ) • (p - q)) -
      Complex.I • ketBra ((t : ℂ) • (p - Complex.I • q)) ((t : ℂ) • (p - Complex.I • q))) := by
  have ht' : (t : ℂ) * t = 1 / 2 := by
    rw [← Complex.ofReal_mul, ht]
    norm_num
  ext i j
  simp only [ketBra, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul, star_mul', star_add, star_sub, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  linear_combination (norm := skip) (-2 * p i * (starRingEnd ℂ) (q j)) * ht'
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem isUnitVec_polarization {t : ℝ} (ht : t * t = 1 / 2) {a b : Fin 2} (hab : a ≠ b) {z : ℂ}
    (hz : Complex.normSq z = 1) :
    IsUnitVec ((t : ℂ) • ((Pi.single a 1 : Fin 2 → ℂ) + z • (Pi.single b 1 : Fin 2 → ℂ))) := by
  unfold IsUnitVec normSq
  have hcases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    fin_cases a <;> fin_cases b <;> simp_all
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, ht]
    simp [hz]
    norm_num
  · simp only [Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, ht]
    simp [hz]
    norm_num

/-- If a qubit channel keeps every pure state with fidelity `1 - δ`, then it moves every matrix unit by at
most `2 √(2 δ)` in every entry. -/
theorem norm_apply_single_sub_le (𝒯 : QuantumChannel 2 2) {δ : ℝ}
    (hδ : ∀ x : Fin 2 → ℂ, IsUnitVec x → 1 - δ ≤ pureFidelity 𝒯 x) (a b i j : Fin 2) :
    ‖(𝒯.apply (Matrix.single a b (1 : ℂ)) - Matrix.single a b (1 : ℂ)) i j‖ ≤
      2 * Real.sqrt (2 * δ) := by
  have hsingle : Matrix.single a b (1 : ℂ) =
      ketBra (Pi.single a 1 : Fin 2 → ℂ) (Pi.single b 1 : Fin 2 → ℂ) := by
    ext k l
    fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases l <;> simp [ketBra, Matrix.single]
  have hroot := Real.sqrt_nonneg (2 * δ)
  by_cases hab : a = b
  · subst hab
    have hunit : IsUnitVec (Pi.single a 1 : Fin 2 → ℂ) := by
      unfold IsUnitVec normSq
      fin_cases a <;> simp [Fin.sum_univ_two]
    rw [hsingle]
    linarith [norm_apply_ketBra_sub_le 𝒯 hunit (hδ _ hunit) i j]
  · set t : ℝ := Real.sqrt (1 / 2) with htdef
    have ht : t * t = 1 / 2 := Real.mul_self_sqrt (by norm_num)
    set p : Fin 2 → ℂ := Pi.single a 1
    set q : Fin 2 → ℂ := Pi.single b 1
    have hu₀ : IsUnitVec ((t : ℂ) • (p + q)) := by
      simpa using isUnitVec_polarization ht hab (z := 1) (by simp)
    have hu₁ : IsUnitVec ((t : ℂ) • (p + Complex.I • q)) :=
      isUnitVec_polarization ht hab (by simp)
    have hu₂ : IsUnitVec ((t : ℂ) • (p - q)) := by
      simpa [sub_eq_add_neg] using isUnitVec_polarization ht hab (z := -1) (by simp)
    have hu₃ : IsUnitVec ((t : ℂ) • (p - Complex.I • q)) := by
      simpa [sub_eq_add_neg] using isUnitVec_polarization ht hab (z := -Complex.I) (by simp)
    have h₀ := norm_apply_ketBra_sub_le 𝒯 hu₀ (hδ _ hu₀) i j
    have h₁ := norm_apply_ketBra_sub_le 𝒯 hu₁ (hδ _ hu₁) i j
    have h₂ := norm_apply_ketBra_sub_le 𝒯 hu₂ (hδ _ hu₂) i j
    have h₃ := norm_apply_ketBra_sub_le 𝒯 hu₃ (hδ _ hu₃) i j
    set K₀ := ketBra ((t : ℂ) • (p + q)) ((t : ℂ) • (p + q))
    set K₁ := ketBra ((t : ℂ) • (p + Complex.I • q)) ((t : ℂ) • (p + Complex.I • q))
    set K₂ := ketBra ((t : ℂ) • (p - q)) ((t : ℂ) • (p - q))
    set K₃ := ketBra ((t : ℂ) • (p - Complex.I • q)) ((t : ℂ) • (p - Complex.I • q))
    have hsub : ∀ A B : Mat 2, 𝒯.apply (A - B) = 𝒯.apply A - 𝒯.apply B := by
      intro A B
      rw [sub_eq_add_neg, sub_eq_add_neg, 𝒯.apply_add, ← neg_one_smul ℂ B, 𝒯.apply_smul, neg_one_smul]
    have hdecomp : (𝒯.apply (ketBra p q) - ketBra p q) i j = (1 / 2 : ℂ) *
        ((𝒯.apply K₀ - K₀) i j + Complex.I * (𝒯.apply K₁ - K₁) i j - (𝒯.apply K₂ - K₂) i j -
          Complex.I * (𝒯.apply K₃ - K₃) i j) := by
      rw [ketBra_polarization p q ht]
      simp only [𝒯.apply_smul, 𝒯.apply_add, hsub, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    rw [hsingle, hdecomp, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hI : ∀ z : ℂ, ‖Complex.I * z‖ = ‖z‖ := fun z => by rw [norm_mul, Complex.norm_I, one_mul]
    have htriangle : ‖(𝒯.apply K₀ - K₀) i j + Complex.I * (𝒯.apply K₁ - K₁) i j - (𝒯.apply K₂ - K₂) i j -
        Complex.I * (𝒯.apply K₃ - K₃) i j‖ ≤ 4 * Real.sqrt (2 * δ) := by
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _).trans ?_
      rw [hI, hI]
      linarith
    rw [hhalf]
    linarith

/-- **From a rate to a good qubit.** Positive capacity gives qubit codes with arbitrarily small error. -/
theorem admitsHighFidelityQubitCode_of_quantumCapacity_pos {dIn dOut : ℕ}
    (𝒩 : QuantumChannel dIn dOut) (hQ : 0 < quantumCapacity 𝒩) : AdmitsHighFidelityQubitCode 𝒩 := by
  unfold quantumCapacity at hQ
  obtain ⟨R, hR⟩ := lt_iSup_iff.mp hQ
  obtain ⟨hachievable, hRpos⟩ := lt_iSup_iff.mp hR
  have hR₀ : 0 < R := ENNReal.ofReal_pos.mp hRpos
  intro ε hε
  have hrate : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * R :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hR₀).eventually_ge_atTop 1
  obtain ⟨n, ⟨K, hK, ℰ, 𝒟, hcode⟩, hn, hnpos⟩ :=
    ((hachievable (ε ^ 2 / 16) (by positivity)).and (hrate.and (eventually_gt_atTop 0))).exists
  have hK₂ : 2 ≤ K := by
    have h : (2 : ℝ) ≤ K := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ 2 ^ ((n : ℝ) * R) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
        _ ≤ K := hK
    exact_mod_cast h
  refine ⟨n, hnpos, ℰ.comp (embedChannel hK₂), (restrictChannel hK₂).comp 𝒟, fun a b i j => ?_⟩
  set 𝒯 := (restrictChannel hK₂).comp ((𝒟.comp ((𝒩.tensorPow n).comp ℰ)).comp (embedChannel hK₂)) with h𝒯
  have hsame : ∀ A, (((restrictChannel hK₂).comp 𝒟).comp
      ((𝒩.tensorPow n).comp (ℰ.comp (embedChannel hK₂)))).apply A = 𝒯.apply A := by
    intro A
    simp only [h𝒯, apply_comp_eq]
  have hfidelity : ∀ x : Fin 2 → ℂ, IsUnitVec x → 1 - ε ^ 2 / 16 ≤ pureFidelity 𝒯 x := by
    intro x hx
    refine (hcode (firstTwo hK₂ *ᵥ x) ?_).trans (pureFidelity_restrict hK₂ _ x)
    unfold IsUnitVec at hx ⊢
    have h := innerC_firstTwo hK₂ x
    rw [innerC_self_eq_normSq, innerC_self_eq_normSq, hx] at h
    exact_mod_cast h
  rw [hsame]
  refine (norm_apply_single_sub_le 𝒯 hfidelity a b i j).trans_lt ?_
  have hroot : Real.sqrt (2 * (ε ^ 2 / 16)) < ε / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [sq_pos_of_pos hε]
  linarith

end DepolarizingCriterion
