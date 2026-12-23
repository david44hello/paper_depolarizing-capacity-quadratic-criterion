-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Paper.Definitions
public import DepolarizingCriterion.Capacity.QubitCode
public import DepolarizingCriterion.Capacity.QubitReduction
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Joint measurability of two binary measurements

A binary measurement is given by its signed observable `C`, a Hermitian contraction: the two effects are
`(1 + C) / 2` and `(1 - C) / 2`. Two of them are jointly measurable exactly when they never give a CHSH
violation, for any state with a second party and any observables there. This is a theorem of Wolf,
Perez-Garcia and Fernandez (2009). It is proved here.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology

namespace DepolarizingCriterion

/-- Joint measurability says that one Hermitian matrix `D` satisfies four inequalities. -/
theorem jointlyMeasurable_iff_exists {d : ℕ} (C₀ C₁ : Mat d) :
    JointlyMeasurable C₀ C₁ ↔ ∃ D : Mat d, (1 + D + (C₀ + C₁)).PosSemidef ∧
      (1 + D - (C₀ + C₁)).PosSemidef ∧ (1 - D + (C₀ - C₁)).PosSemidef ∧
      (1 - D - (C₀ - C₁)).PosSemidef := by
  have hfour : (0 : ℂ) ≤ 4 := by norm_num
  have hquarter : (0 : ℂ) ≤ 1 / 4 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num]
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 4)
  constructor
  · rintro ⟨G, hG, hsum, rfl, rfl⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    refine ⟨G 0 0 + G 1 1 - G 0 1 - G 1 0, ?_, ?_, ?_, ?_⟩
    · convert (hG 0 0).smul hfour using 1
      rw [← hsum]
      module
    · convert (hG 1 1).smul hfour using 1
      rw [← hsum]
      module
    · convert (hG 0 1).smul hfour using 1
      rw [← hsum]
      module
    · convert (hG 1 0).smul hfour using 1
      rw [← hsum]
      module
  · rintro ⟨D, h₀₀, h₁₁, h₀₁, h₁₀⟩
    refine ⟨![![(1 / 4 : ℂ) • (1 + D + (C₀ + C₁)), (1 / 4 : ℂ) • (1 - D + (C₀ - C₁))],
      ![(1 / 4 : ℂ) • (1 - D - (C₀ - C₁)), (1 / 4 : ℂ) • (1 + D - (C₀ + C₁))]], ?_, ?_, ?_, ?_⟩
    · exact Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨h₀₀.smul hquarter, h₀₁.smul hquarter⟩,
        Fin.forall_fin_two.mpr ⟨h₁₀.smul hquarter, h₁₁.smul hquarter⟩⟩
    · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      change (1 / 4 : ℂ) • (1 + D + (C₀ + C₁)) + (1 / 4 : ℂ) • (1 - D + (C₀ - C₁)) +
        ((1 / 4 : ℂ) • (1 - D - (C₀ - C₁)) + (1 / 4 : ℂ) • (1 + D - (C₀ + C₁))) = 1
      module
    · change C₀ = (1 / 4 : ℂ) • (1 + D + (C₀ + C₁)) + (1 / 4 : ℂ) • (1 - D + (C₀ - C₁)) -
        ((1 / 4 : ℂ) • (1 - D - (C₀ - C₁)) + (1 / 4 : ℂ) • (1 + D - (C₀ + C₁)))
      module
    · change C₁ = (1 / 4 : ℂ) • (1 + D + (C₀ + C₁)) + (1 / 4 : ℂ) • (1 - D - (C₀ - C₁)) -
        ((1 / 4 : ℂ) • (1 - D + (C₀ - C₁)) + (1 / 4 : ℂ) • (1 + D - (C₀ + C₁)))
      module

/-! ## A closed cone -/

theorem isClosed_isHermitian (d : ℕ) : IsClosed { M : Mat d | M.IsHermitian } :=
  isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id

theorem isClosed_posSemidef (d : ℕ) : IsClosed { M : Mat d | M.PosSemidef } := by
  have heq : { M : Mat d | M.PosSemidef } = { M : Mat d | M.IsHermitian } ∩
      ⋂ x : Fin d → ℂ, { M : Mat d | 0 ≤ (innerC x (M *ᵥ x)).re } := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, posSemidef_iff_innerC]
  rw [heq]
  refine (isClosed_isHermitian d).inter (isClosed_iInter fun x => isClosed_le continuous_const ?_)
  refine Complex.continuous_re.comp ?_
  unfold innerC
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum _ fun j _ => ?_
  have hentry : Continuous fun M : Mat d => M i j := (continuous_apply j).comp (continuous_apply i)
  exact hentry.mul continuous_const

theorem norm_entry_le_trace {d : ℕ} {M : Mat d} (hM : M.PosSemidef) (i j : Fin d) :
    ‖M i j‖ ≤ M.trace.re := by
  have hdiag : ∀ k, 0 ≤ (M k k).re := fun k => (Complex.le_def.mp hM.diag_nonneg).1
  have hle : ∀ k, (M k k).re ≤ M.trace.re := fun k => by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.single_le_sum (f := fun k => (M k k).re) (fun k _ => hdiag k) (Finset.mem_univ k)
  have htrace : 0 ≤ M.trace.re := (hdiag i).trans (hle i)
  refine abs_le_of_sq_le_sq' ?_ htrace |>.2
  rw [← Complex.normSq_eq_norm_sq]
  calc Complex.normSq (M i j) ≤ (M i i).re * (M j j).re := normSq_entry_le hM i j
    _ ≤ M.trace.re * M.trace.re := mul_le_mul (hle i) (hle j) (hdiag j) htrace
    _ = M.trace.re ^ 2 := (sq _).symm

theorem isCompact_posSemidef_family (d : ℕ) (B : ℝ) :
    IsCompact { S : Fin 4 → Mat d | (∀ i, (S i).PosSemidef) ∧ ∀ i, (S i).trace.re ≤ B } := by
  let ball : Set (Fin 4 → Mat d) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) B
  have hball : IsCompact ball := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall 0 B
  refine hball.of_isClosed_subset ?_ ?_
  · have heq : { S : Fin 4 → Mat d | (∀ i, (S i).PosSemidef) ∧ ∀ i, (S i).trace.re ≤ B } =
        (⋂ i, (fun S : Fin 4 → Mat d => S i) ⁻¹' { M : Mat d | M.PosSemidef }) ∩
          ⋂ i, { S : Fin 4 → Mat d | (S i).trace.re ≤ B } := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    rw [heq]
    refine (isClosed_iInter fun i => (isClosed_posSemidef d).preimage (continuous_apply i)).inter
      (isClosed_iInter fun i => isClosed_le ?_ continuous_const)
    exact Complex.continuous_re.comp (Continuous.matrix_trace (continuous_apply i))
  · rintro S ⟨hS, htrace⟩ i - p - q -
    rw [mem_closedBall_zero_iff]
    exact (norm_entry_le_trace (hS i) p q).trans (htrace i)

/-- The four matrices `-D, -D, D, D`. -/
def signs {d : ℕ} (D : Mat d) : Fin 4 → Mat d := ![-D, -D, D, D]

/-- Families that differ from a positive family by `signs D` for a Hermitian `D`. -/
def liftedCone (d : ℕ) : Set (Fin 4 → Mat d) :=
  { x | ∃ (S : Fin 4 → Mat d) (D : Mat d), (∀ i, (S i).PosSemidef) ∧ D.IsHermitian ∧ x = S + signs D }

theorem convex_liftedCone (d : ℕ) : Convex ℝ (liftedCone d) := by
  rintro _ ⟨S, D, hS, hD, rfl⟩ _ ⟨S', D', hS', hD', rfl⟩ s t hs ht -
  refine ⟨fun i => (s : ℂ) • S i + (t : ℂ) • S' i, (s : ℂ) • D + (t : ℂ) • D', fun i =>
    (posSemidef_smul_real hs (hS i)).add (posSemidef_smul_real ht (hS' i)), ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hD.eq, hD'.eq, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  · have hreal : ∀ (r : ℝ) (M : Mat d), r • M = (r : ℂ) • M := fun r M => (Complex.coe_smul r M).symm
    funext i
    fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, signs, hreal, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> module

theorem smul_mem_liftedCone {d : ℕ} {x : Fin 4 → Mat d} (hx : x ∈ liftedCone d) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ liftedCone d := by
  obtain ⟨S, D, hS, hD, rfl⟩ := hx
  have hreal : ∀ (r : ℝ) (M : Mat d), r • M = (r : ℂ) • M := fun r M => (Complex.coe_smul r M).symm
  refine ⟨fun i => (t : ℂ) • S i, (t : ℂ) • D, fun i => posSemidef_smul_real ht (hS i), ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hD.eq, Complex.star_def, Complex.conj_ofReal]
  · funext i
    fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, signs, hreal, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> module

theorem isClosed_liftedCone (d : ℕ) : IsClosed (liftedCone d) := by
  haveI : FirstCountableTopology (Mat d) :=
    inferInstanceAs (FirstCountableTopology (Fin d → Fin d → ℂ))
  refine IsSeqClosed.isClosed fun x y hx hlim => ?_
  choose S D hS hD hdecomposition using hx
  have hcomponent : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i)) := fun i =>
    ((continuous_apply i).tendsto y).comp hlim
  -- the traces are bounded
  have htotal : ∀ n, ∑ i, (x n i).trace.re = ∑ i, (S n i).trace.re := by
    intro n
    rw [hdecomposition n]
    simp only [Fin.sum_univ_four, Pi.add_apply, signs, Matrix.cons_val, Matrix.trace_add, Matrix.trace_neg,
      Complex.add_re, Complex.neg_re]
    ring
  have hconverges : Tendsto (fun n => ∑ i, (x n i).trace.re) atTop (𝓝 (∑ i, (y i).trace.re)) :=
    tendsto_finsetSum _ fun i _ => ((Complex.continuous_re.comp
      (Continuous.matrix_trace continuous_id)).tendsto (y i)).comp (hcomponent i)
  obtain ⟨B, hB⟩ := hconverges.bddAbove_range
  have hmem : ∀ n, S n ∈ { S : Fin 4 → Mat d | (∀ i, (S i).PosSemidef) ∧ ∀ i, (S i).trace.re ≤ B } := by
    intro n
    refine ⟨hS n, fun i => ?_⟩
    have hle := hB ⟨n, rfl⟩
    simp only [htotal] at hle
    exact (Finset.single_le_sum (f := fun i => (S n i).trace.re)
      (fun i _ => (Complex.le_def.mp (hS n i).trace_nonneg).1) (Finset.mem_univ i)).trans hle
  obtain ⟨T, hT, φ, hφ, hsub⟩ := (isCompact_posSemidef_family d B).tendsto_subseq hmem
  have hTi : ∀ i, Tendsto (fun n => S (φ n) i) atTop (𝓝 (T i)) := fun i =>
    ((continuous_apply i).tendsto T).comp hsub
  have hxi : ∀ i, Tendsto (fun n => x (φ n) i) atTop (𝓝 (y i)) := fun i =>
    (hcomponent i).comp hφ.tendsto_atTop
  have hDlim : Tendsto (fun n => D (φ n)) atTop (𝓝 (T 0 - y 0)) := by
    refine ((hTi 0).sub (hxi 0)).congr fun n => ?_
    rw [hdecomposition (φ n)]
    simp only [Pi.add_apply, signs, Matrix.cons_val_zero]
    abel
  refine ⟨T, T 0 - y 0, hT.1, (isClosed_isHermitian d).mem_of_tendsto hDlim
    (Eventually.of_forall fun n => hD (φ n)), ?_⟩
  funext i
  have hsigns : Tendsto (fun n => signs (D (φ n)) i) atTop (𝓝 (signs (T 0 - y 0) i)) := by
    fin_cases i
    · exact hDlim.neg
    · exact hDlim.neg
    · exact hDlim
    · exact hDlim
  refine tendsto_nhds_unique (hxi i) (((hTi i).add hsigns).congr fun n => ?_)
  rw [hdecomposition (φ n), Pi.add_apply]

/-! ## Real functionals on matrices -/

/-- A real linear functional on Hermitian matrices is a trace against a Hermitian matrix. -/
theorem exists_trace_representation {d : ℕ} (g : Mat d →ₗ[ℝ] ℝ) :
    ∃ R : Mat d, R.IsHermitian ∧ ∀ M : Mat d, M.IsHermitian → g M = (M * R).trace.re := by
  let T : Mat d := Matrix.of fun q p =>
    ((g (Matrix.single p q 1) : ℝ) : ℂ) - Complex.I * ((g (Matrix.single p q Complex.I) : ℝ) : ℂ)
  have hT : ∀ M : Mat d, g M = (M * T).trace.re := by
    intro M
    have hsingle : ∀ p q, Matrix.single p q (M p q) =
        (M p q).re • Matrix.single p q (1 : ℂ) + (M p q).im • Matrix.single p q Complex.I := by
      intro p q
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]
      split_ifs
      · rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
      · simp
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    rw [map_sum, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hsingle, map_add, map_smul, map_smul]
    simp [T, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  refine ⟨(1 / 2 : ℂ) • (T + Tᴴ), ?_, fun M hM => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    congr 1
    simp
  · have hadjoint : (M * Tᴴ).trace.re = (M * T).trace.re := by
      have h : (M * Tᴴ).trace = star (M * T).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq, Matrix.trace_mul_comm]
      rw [h, Complex.star_def, Complex.conj_re]
    rw [hT, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, smul_eq_mul,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re, hadjoint]
    ring

/-- Separation: if no such `D` exists, then there are positive matrices `R₀, R₁, R₂, R₃` with
`R₀ + R₁ = R₂ + R₃` that prove it. -/
theorem exists_witness_of_not_jointlyMeasurable {d : ℕ} {C₀ C₁ : Mat d} (h₀ : C₀.IsHermitian)
    (h₁ : C₁.IsHermitian) (hnot : ¬ JointlyMeasurable C₀ C₁) :
    ∃ R : Fin 4 → Mat d, (∀ i, (R i).PosSemidef) ∧ R 0 + R 1 = R 2 + R 3 ∧
      (R 0 * (1 + (C₀ + C₁))).trace.re + (R 1 * (1 - (C₀ + C₁))).trace.re +
        (R 2 * (1 + (C₀ - C₁))).trace.re + (R 3 * (1 - (C₀ - C₁))).trace.re < 0 := by
  haveI : LocallyConvexSpace ℝ (Mat d) := inferInstanceAs (LocallyConvexSpace ℝ (Fin d → Fin d → ℂ))
  let c : Fin 4 → Mat d := ![1 + (C₀ + C₁), 1 - (C₀ + C₁), 1 + (C₀ - C₁), 1 - (C₀ - C₁)]
  have hc : c ∉ liftedCone d := by
    rintro ⟨S, D, hS, -, hdecomposition⟩
    have h : ∀ i, S i = c i - signs D i := fun i => by
      rw [hdecomposition, Pi.add_apply, add_sub_cancel_right]
    refine hnot ((jointlyMeasurable_iff_exists C₀ C₁).mpr ⟨D, ?_, ?_, ?_, ?_⟩)
    · convert hS 0 using 1
      rw [h]
      change _ = 1 + (C₀ + C₁) - -D
      abel
    · convert hS 1 using 1
      rw [h]
      change _ = 1 - (C₀ + C₁) - -D
      abel
    · convert hS 2 using 1
      rw [h]
      change _ = 1 + (C₀ - C₁) - D
      abel
    · convert hS 3 using 1
      rw [h]
      change _ = 1 - (C₀ - C₁) - D
      abel
  obtain ⟨f, u, hfc, hfu⟩ :=
    geometric_hahn_banach_point_closed (convex_liftedCone d) (isClosed_liftedCone d) hc
  have hsigns₀ : signs (0 : Mat d) = 0 := by
    funext i
    fin_cases i <;> simp [signs]
  have hzero : (0 : Fin 4 → Mat d) ∈ liftedCone d :=
    ⟨0, 0, fun _ => Matrix.PosSemidef.zero, Matrix.isHermitian_zero, by rw [hsigns₀, add_zero]⟩
  have hu : u < 0 := by simpa using hfu 0 hzero
  have hnonneg : ∀ x ∈ liftedCone d, 0 ≤ f x := by
    intro x hx
    by_contra hneg
    push Not at hneg
    have h := hfu _ (smul_mem_liftedCone hx (div_nonneg_of_nonpos hu.le hneg.le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h
    exact lt_irrefl _ h
  -- the four components
  let g : Fin 4 → Mat d →ₗ[ℝ] ℝ := fun i => f.toLinearMap ∘ₗ LinearMap.single ℝ (fun _ => Mat d) i
  have hg : ∀ x : Fin 4 → Mat d, f x = ∑ i, g i (x i) := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    rfl
  choose R hRH hR using fun i => exists_trace_representation (g i)
  have hRpos : ∀ i, (R i).PosSemidef := by
    intro i
    rw [posSemidef_iff_innerC]
    refine ⟨hRH i, fun v => ?_⟩
    have hmem : Pi.single i (ketBra v v) ∈ liftedCone d := by
      refine ⟨Pi.single i (ketBra v v), 0, fun j => ?_, Matrix.isHermitian_zero, by rw [hsigns₀, add_zero]⟩
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same]
        exact ketBra_self_posSemidef v
      · rw [Pi.single_eq_of_ne hj]
        exact Matrix.PosSemidef.zero
    have h : 0 ≤ g i (ketBra v v) := hnonneg _ hmem
    rwa [hR i _ (ketBra_self_posSemidef v).1, trace_ketBra_mul] at h
  have hbalance : R 0 + R 1 = R 2 + R 3 := by
    have hfree : ∀ D : Mat d, D.IsHermitian → 0 ≤ (D * (R 2 + R 3 - R 0 - R 1)).trace.re := by
      intro D hD
      have h := hnonneg (signs D) ⟨0, D, fun _ => Matrix.PosSemidef.zero, hD, (zero_add _).symm⟩
      rw [hg, Fin.sum_univ_four] at h
      change 0 ≤ g 0 (-D) + g 1 (-D) + g 2 D + g 3 D at h
      rw [hR 0 _ hD.neg, hR 1 _ hD.neg, hR 2 _ hD, hR 3 _ hD] at h
      simp only [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at h
      simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re,
        Complex.add_re]
      linarith
    set W : Mat d := R 2 + R 3 - R 0 - R 1 with hW
    have hWH : W.IsHermitian := (((hRH 2).add (hRH 3)).sub (hRH 0)).sub (hRH 1)
    have hneg := hfree (-W) hWH.neg
    rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at hneg
    have hsquare : (Wᴴ * W).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self W
    have hle := Complex.le_def.mp hsquare.trace_nonneg
    have htrace : (Wᴴ * W).trace = 0 := by
      refine Complex.ext ?_ hle.2.symm
      have h₁ : 0 ≤ (Wᴴ * W).trace.re := hle.1
      rw [hWH.eq] at h₁ ⊢
      rw [Complex.zero_re]
      linarith
    have hWzero : W = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htrace
    rw [hW] at hWzero
    have h : R 2 + R 3 - (R 0 + R 1) = 0 := by rw [← hWzero]; abel
    exact (sub_eq_zero.mp h).symm
  refine ⟨R, hRpos, hbalance, ?_⟩
  have hvalue := hfc.trans hu
  rw [hg, Fin.sum_univ_four] at hvalue
  change g 0 (1 + (C₀ + C₁)) + g 1 (1 - (C₀ + C₁)) + g 2 (1 + (C₀ - C₁)) + g 3 (1 - (C₀ - C₁)) < 0 at hvalue
  have hone : (1 : Mat d).IsHermitian := Matrix.isHermitian_one
  rw [hR 0 _ (hone.add (h₀.add h₁)), hR 1 _ (hone.sub (h₀.add h₁)), hR 2 _ (hone.add (h₀.sub h₁)),
    hR 3 _ (hone.sub (h₀.sub h₁)), Matrix.trace_mul_comm _ (R 0), Matrix.trace_mul_comm _ (R 1),
    Matrix.trace_mul_comm _ (R 2), Matrix.trace_mul_comm _ (R 3)] at hvalue
  exact hvalue

/-- A matrix between `-1` and `1` is a Hermitian contraction. -/
theorem isHermContraction_of_bounds {d : ℕ} {A : Mat d} (hlow : (1 + A).PosSemidef)
    (hhigh : (1 - A).PosSemidef) : IsHermContraction A := by
  have hA : A.IsHermitian := by
    have h := hlow.1.eq
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at h
    exact add_left_cancel h
  refine ⟨hA, ?_⟩
  have h₁ := hlow.conjTranspose_mul_mul_same (1 - A)
  have h₂ := hhigh.conjTranspose_mul_mul_same (1 + A)
  have h := posSemidef_smul_real (by norm_num : (0 : ℝ) ≤ 1 / 2) (h₁.add h₂)
  rw [hhigh.1.eq, hlow.1.eq] at h
  have hexpand : (1 - A) * (1 + A) * (1 - A) + (1 + A) * (1 - A) * (1 + A) =
      (1 - A * A) + (1 - A * A) := by noncomm_ring
  rw [hexpand, ← two_smul ℂ, smul_smul, show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by norm_num, one_smul] at h
  exact h

/-- A Hermitian contraction lies between `-1` and `1`. -/
theorem IsHermContraction.bounds {d : ℕ} {A : Mat d} (hA : IsHermContraction A) :
    (1 + A).PosSemidef ∧ (1 - A).PosSemidef := by
  have hhalf : ∀ {B : Mat d}, B.IsHermitian → (1 - B * B).PosSemidef → (1 - B).PosSemidef := by
    intro B hB hsquare
    have h := posSemidef_smul_real (by norm_num : (0 : ℝ) ≤ 1 / 2)
      ((Matrix.posSemidef_conjTranspose_mul_self (1 - B)).add hsquare)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hB.eq] at h
    have hexpand : (1 - B) * (1 - B) + (1 - B * B) = (1 - B) + (1 - B) := by noncomm_ring
    rw [hexpand, ← two_smul ℂ, smul_smul, show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by norm_num, one_smul] at h
    exact h
  refine ⟨?_, hhalf hA.1 hA.2⟩
  have h := hhalf hA.1.neg (by rw [neg_mul_neg]; exact hA.2)
  rwa [sub_neg_eq_add] at h

/-- The vector with the coefficients `B`, conjugated: expectations are traces. -/
def rowVec {d : ℕ} (B : Mat d) : Fin (d * d) → ℂ := fun p =>
  star (B (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)

theorem innerC_rowVec_kronMat {d : ℕ} (B A C : Mat d) :
    innerC (rowVec B) (kronMat Aᵀ C *ᵥ rowVec B) = (Bᴴ * A * B * C).trace := by
  let F : Fin d → Fin d → Fin d → Fin d → ℂ := fun i j k l => star (B k l) * A k i * B i j * C j l
  have hleft : innerC (rowVec B) (kronMat Aᵀ C *ᵥ rowVec B) = ∑ i, ∑ j, ∑ k, ∑ l, F i j k l := by
    unfold innerC
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [rowVec, kronMat, kronRect, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, Matrix.transpose_apply, star_star, F]
    ring
  have hright : (Bᴴ * A * B * C).trace = ∑ l, ∑ j, ∑ i, ∑ k, F i j k l := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul, F]
  rw [hleft, hright]
  calc ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ i, ∑ j, ∑ l, ∑ k, F i j k l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ j, ∑ k, F i j k l := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, ∑ k, F i j k l := Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ i, ∑ k, F i j k l := Finset.sum_congr rfl fun l _ => Finset.sum_comm

/-- Two binary measurements that are not jointly measurable give a CHSH violation with a second party of
the same dimension. -/
theorem exists_chsh_violation_of_not_jointlyMeasurable {d : ℕ} {C₀ C₁ : Mat d} (h₀ : C₀.IsHermitian)
    (h₁ : C₁.IsHermitian) (hnot : ¬ JointlyMeasurable C₀ C₁) :
    ∃ (ρ : Mat (d * d)) (A₀ A₁ : Mat d), IsDensityMatrix ρ ∧ IsHermContraction A₀ ∧
      IsHermContraction A₁ ∧ 2 < (ρ * chshOp A₀ A₁ C₀ C₁).trace.re := by
  obtain ⟨R, hR, hbalance, hvalue⟩ := exists_witness_of_not_jointlyMeasurable h₀ h₁ hnot
  set P₀ : Mat d := R 1 - R 0 with hP₀
  set P₁ : Mat d := R 3 - R 2 with hP₁
  set τ : ℝ := (R 0 + R 1).trace.re with hτ
  set V : ℝ := ((P₀ + P₁) * C₀).trace.re + ((P₀ - P₁) * C₁).trace.re with hV
  have hgap : 2 * τ < V := by
    have hτ' : τ = (R 2 + R 3).trace.re := by rw [hτ, hbalance]
    rw [Matrix.trace_add, Complex.add_re] at hτ hτ'
    simp only [hV, hP₀, hP₁, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re] at hvalue ⊢
    linarith
  have hτnonneg : 0 ≤ τ := (Complex.le_def.mp ((hR 0).add (hR 1)).trace_nonneg).1
  have hd : 0 < d := by
    refine Nat.pos_of_ne_zero fun hzero => ?_
    subst hzero
    have h : V = 0 := by simp [hV, Matrix.trace]
    linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set ε : ℝ := (V - 2 * τ) / (2 * d + 1) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  have hεbound : 2 * (τ + ε * d) < V := by
    have h : ε * (2 * d + 1) = V - 2 * τ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  -- the marginal of the second party, made invertible
  set Y : Mat d := R 0 + R 1 + (ε : ℂ) • (1 : Mat d) with hY
  have hεpsd : ((ε : ℂ) • (1 : Mat d)).PosSemidef := posSemidef_smul_real hεpos.le Matrix.PosSemidef.one
  have hYpos : Y.PosSemidef := ((hR 0).add (hR 1)).add hεpsd
  have hbounds : ((Y + P₀).PosSemidef ∧ (Y - P₀).PosSemidef) ∧ (Y + P₁).PosSemidef ∧ (Y - P₁).PosSemidef := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · convert ((hR 1).add (hR 1)).add hεpsd using 1
      rw [hY, hP₀]
      abel
    · convert ((hR 0).add (hR 0)).add hεpsd using 1
      rw [hY, hP₀]
      abel
    · convert ((hR 3).add (hR 3)).add hεpsd using 1
      rw [hY, hP₁, hbalance]
      abel
    · convert ((hR 2).add (hR 2)).add hεpsd using 1
      rw [hY, hP₁, hbalance]
      abel
  have hYdet : IsUnit Y := by
    have hdef : Y.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hYpos.1, fun {x} hx => ?_⟩
      have h₁ := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ((hR 0).add (hR 1))).2 x
      have h₂ : 0 < star x ⬝ᵥ x := by
        rw [show star x ⬝ᵥ x = innerC x x from rfl, innerC_self_eq_normSq]
        exact_mod_cast lt_of_le_of_ne (normSq_nonneg x) fun h => hx ((normSq_eq_zero_iff x).mp h.symm)
      rw [hY, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul]
      exact add_pos_of_nonneg_of_pos h₁ (mul_pos (by exact_mod_cast hεpos) h₂)
    exact hdef.isUnit
  obtain ⟨B, hB⟩ := exists_eq_conjTranspose_mul_self hYpos
  obtain ⟨N, hNB, hBN⟩ : ∃ N : Mat d, N * B = 1 ∧ B * N = 1 := by
    obtain ⟨Y', hY'⟩ := hYdet.exists_left_inv
    have h : Y' * Bᴴ * B = 1 := by rw [Matrix.mul_assoc, ← hB, hY']
    exact ⟨Y' * Bᴴ, h, mul_eq_one_comm.mp h⟩
  -- the observables of the first party
  have hNYN : Nᴴ * Y * N = 1 := by
    rw [hB]
    calc Nᴴ * (Bᴴ * B) * N = (B * N)ᴴ * (B * N) := by
          rw [Matrix.conjTranspose_mul B N]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBN, Matrix.conjTranspose_one, Matrix.one_mul]
  have hcontraction : ∀ P : Mat d, (Y + P).PosSemidef → (Y - P).PosSemidef →
      IsHermContraction (Nᴴ * P * N)ᵀ := by
    intro P hplus hminus
    refine isHermContraction_of_bounds ?_ ?_
    · have h := (hplus.conjTranspose_mul_mul_same N).transpose
      rwa [Matrix.mul_add, Matrix.add_mul, hNYN, Matrix.transpose_add, Matrix.transpose_one] at h
    · have h := (hminus.conjTranspose_mul_mul_same N).transpose
      rwa [Matrix.mul_sub, Matrix.sub_mul, hNYN, Matrix.transpose_sub, Matrix.transpose_one] at h
  have hback : ∀ P C : Mat d, innerC (rowVec B) (kronMat (Nᴴ * P * N)ᵀ C *ᵥ rowVec B) = (P * C).trace := by
    intro P C
    rw [innerC_rowVec_kronMat]
    congr 2
    calc Bᴴ * (Nᴴ * P * N) * B = (N * B)ᴴ * P * (N * B) := by
          rw [Matrix.conjTranspose_mul N B]
          simp only [Matrix.mul_assoc]
      _ = P := by rw [hNB, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  -- the state
  set y : ℝ := τ + ε * d with hy
  have hypos : 0 < y := by
    have := mul_pos hεpos hdR
    linarith
  have hYtrace : Y.trace.re = y := by
    rw [hY, Matrix.trace_add, Complex.add_re, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.natCast_re]
  have hYreal : Y.trace = (y : ℂ) :=
    Complex.ext (by rw [hYtrace, Complex.ofReal_re])
      ((Complex.le_def.mp hYpos.trace_nonneg).2.symm.trans (Complex.ofReal_im _).symm)
  have hnorm : innerC (rowVec B) (rowVec B) = (y : ℂ) := by
    have h := innerC_rowVec_kronMat B 1 1
    rwa [Matrix.transpose_one, kronMat_one, Matrix.one_mulVec, Matrix.mul_one, Matrix.mul_one, ← hB,
      hYreal] at h
  have htrace : (ketBra (rowVec B) (rowVec B)).trace = (y : ℂ) := by
    rw [← Matrix.one_mul (ketBra (rowVec B) (rowVec B)), trace_mul_ketBra, Matrix.one_mulVec, hnorm]
  refine ⟨((y⁻¹ : ℝ) : ℂ) • ketBra (rowVec B) (rowVec B), (Nᴴ * P₀ * N)ᵀ, (Nᴴ * P₁ * N)ᵀ, ⟨?_, ?_⟩,
    hcontraction P₀ hbounds.1.1 hbounds.1.2, hcontraction P₁ hbounds.2.1 hbounds.2.2, ?_⟩
  · exact posSemidef_smul_real (inv_nonneg.mpr hypos.le) (ketBra_self_posSemidef _)
  · rw [Matrix.trace_smul, htrace, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hypos.ne',
      Complex.ofReal_one]
  · have hsum : (Nᴴ * P₀ * N)ᵀ + (Nᴴ * P₁ * N)ᵀ = (Nᴴ * (P₀ + P₁) * N)ᵀ := by
      rw [← Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
    have hdiff : (Nᴴ * P₀ * N)ᵀ - (Nᴴ * P₁ * N)ᵀ = (Nᴴ * (P₀ - P₁) * N)ᵀ := by
      rw [← Matrix.transpose_sub, Matrix.mul_sub Nᴴ P₀ P₁, Matrix.sub_mul (Nᴴ * P₀) (Nᴴ * P₁) N]
    unfold chshOp
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_add,
      Matrix.trace_add, trace_ketBra_mul, trace_ketBra_mul, hsum, hdiff, hback, hback, Complex.add_re,
      ← hV, ← div_eq_inv_mul, lt_div_iff₀ hypos]
    exact hεbound

/-- Jointly measurable binary measurements never give a CHSH violation. -/
theorem trace_chshOp_le_two_of_jointlyMeasurable {a d : ℕ} {C₀ C₁ : Mat d}
    (hjoint : JointlyMeasurable C₀ C₁) {ρ : Mat (a * d)} (hρ : IsDensityMatrix ρ) {A₀ A₁ : Mat a}
    (hA₀ : IsHermContraction A₀) (hA₁ : IsHermContraction A₁) :
    (ρ * chshOp A₀ A₁ C₀ C₁).trace.re ≤ 2 := by
  obtain ⟨G, hG, hsum, rfl, rfl⟩ := hjoint
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
  refine trace_mul_le_of_sub_posSemidef hρ ?_
  have hkron : ∀ {A : Mat a} {B : Mat d}, A.PosSemidef → B.PosSemidef → (kronMat A B).PosSemidef :=
    fun hA hB => (hA.kronecker hB).submatrix finProdFinEquiv.symm
  have h := posSemidef_smul_real (by norm_num : (0 : ℝ) ≤ 2)
    (((hkron hA₀.bounds.2 (hG 0 0)).add (hkron hA₁.bounds.2 (hG 0 1))).add
      ((hkron hA₁.bounds.1 (hG 1 0)).add (hkron hA₀.bounds.1 (hG 1 1))))
  convert h using 1
  rw [← kronMat_one, ← hsum]
  unfold chshOp
  simp only [kronMat_add_left, kronMat_sub_left, kronMat_add_right, kronMat_sub_right]
  push_cast
  module

/-- **Joint measurability and CHSH** (Wolf, Perez-Garcia and Fernandez 2009). Two binary measurements are
jointly measurable if and only if they give no CHSH violation, for every state with a second party and
every pair of observables there. -/
theorem jointlyMeasurable_iff_trace_chshOp_le_two {d : ℕ} {C₀ C₁ : Mat d} (h₀ : IsHermContraction C₀)
    (h₁ : IsHermContraction C₁) :
    JointlyMeasurable C₀ C₁ ↔ ∀ {a : ℕ} (ρ : Mat (a * d)), IsDensityMatrix ρ → ∀ A₀ A₁ : Mat a,
      IsHermContraction A₀ → IsHermContraction A₁ → (ρ * chshOp A₀ A₁ C₀ C₁).trace.re ≤ 2 := by
  refine ⟨fun hjoint a ρ hρ A₀ A₁ hA₀ hA₁ =>
    trace_chshOp_le_two_of_jointlyMeasurable hjoint hρ hA₀ hA₁, fun hall => ?_⟩
  by_contra hnot
  obtain ⟨ρ, A₀, A₁, hρ, hA₀, hA₁, hvalue⟩ :=
    exists_chsh_violation_of_not_jointlyMeasurable h₀.1 h₁.1 hnot
  exact absurd (hall ρ hρ A₀ A₁ hA₀ hA₁) (not_le.mpr hvalue)

end DepolarizingCriterion
