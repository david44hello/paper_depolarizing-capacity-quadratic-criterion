-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.RandomPhases
public import DepolarizingCriterion.Capacity.RootOverlap
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt

/-!
# The one-shot decoder

A pure state on the systems `R`, `B` and `E` is given by its amplitudes `φ r b e`. A random measurement of `R`
with outcomes in `ℂᴷ` leaves the code system nearly independent of `E`. Then `B` can be decoded to a maximally
entangled partner of the code system. The bound counts the weight of a set of labels of `B` and of `E`, the
number of labels of `E`, and the largest probability of a label of `B`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace DepolarizingCriterion

theorem normSq_sum_mul_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    Complex.normSq (∑ i, a i * b i) ≤ (∑ i, Complex.normSq (a i)) * ∑ i, Complex.normSq (b i) := by
  have hnorm : ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) fun i => ‖b i‖
  simp only [Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcauchy

/-- The fidelity with the maximally entangled state, when the Kraus operators `D` act on the system `B` of the
pure state with the amplitudes `a k b e`. -/
noncomputable def decodedFidelity {K B E J : Type*} [Fintype K] [Fintype B] [Fintype E] [Fintype J]
    (D : J → Matrix K B ℂ) (a : K → B → E → ℂ) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ j, ∑ e, Complex.normSq (∑ k, ∑ b, D j k b * a k b e)

variable {K R B E F : Type*} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype R] [DecidableEq R]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- Kraus operators whose sum is at most one can be completed to a channel. -/
theorem exists_completion {J : Type*} [Fintype J] (C : J → Matrix K B ℂ)
    (hC : (1 - ∑ j, (C j)ᴴ * C j).PosSemidef) :
    ∃ C' : J ⊕ B → Matrix K B ℂ, (∀ j, C' (Sum.inl j) = C j) ∧ ∑ j, (C' j)ᴴ * C' j = 1 := by
  obtain ⟨Q, hQ, hQQ⟩ := exists_root hC
  have k₀ : K := Classical.arbitrary K
  have hQ' : Q * Q = Qᴴ * Q := by rw [hQ.1.eq]
  have hrest : ∑ b₀ : B, (Matrix.of fun k b => if k = k₀ then Q b₀ b else 0 : Matrix K B ℂ)ᴴ *
      (Matrix.of fun k b => if k = k₀ then Q b₀ b else 0) = Q * Q := by
    rw [hQ']
    ext b b'
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b₀ _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k₀]
    · simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ite_true]
    · intro k _ hk
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ite_eq_right hk, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨Sum.elim C fun b₀ => Matrix.of fun k b => if k = k₀ then Q b₀ b else 0, fun j => rfl, ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hrest, hQQ]
  abel

private theorem blockScalar_mul_apply {Y : Type*} {Q : Matrix (K × F) (K × F) ℂ} {c : ℂ} {Q₀ : Matrix F F ℂ}
    (hQ : ∀ p q, Q p q = if p.1 = q.1 then c * Q₀ p.2 q.2 else 0) (M : Matrix (K × F) Y ℂ) (k : K) (f : F)
    (y : Y) : (Q * M) (k, f) y = c * ∑ e, Q₀ f e * M (k, e) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hQ, ite_eq_left rfl, mul_assoc]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [hQ, ite_eq_right (Ne.symm hk'), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A decoder for one amplitude: `A` has the code system and the environment as rows, `τ` is the state of the
environment. -/
theorem exists_decoder (A : Matrix (K × F) B ℂ) {τ : Matrix F F ℂ} (hτ : τ.PosSemidef)
    (hτ1 : τ.trace.re ≤ 1) :
    ∃ D : F ⊕ B → Matrix K B ℂ, ∑ j, (D j)ᴴ * D j = 1 ∧
      (∀ b, (∀ p, A p b = 0) → ∀ f k, D (Sum.inl f) k b = 0) ∧
      ∑ p, ∑ b, Complex.normSq (A p b) + τ.trace.re - 1 - Real.sqrt (Fintype.card (K × F)) *
          Real.sqrt (∑ p, ∑ q, Complex.normSq (∑ b, A p b * star (A q b) -
            if p.1 = q.1 then (Fintype.card K : ℂ)⁻¹ * τ p.2 q.2 else 0)) ≤
        (Fintype.card K : ℝ)⁻¹ * ∑ f : F, ∑ e : F,
          Complex.normSq (∑ k, ∑ b, D (Sum.inl f) k b * A (k, e) b) := by
  classical
  obtain ⟨Q₀, hQ₀, hroot⟩ := exists_root hτ
  have hcard : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hcardC : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast hcard.ne'
  obtain ⟨c, hc0, hcc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c * c = (Fintype.card K : ℝ)⁻¹ :=
    ⟨Real.sqrt (Fintype.card K : ℝ)⁻¹, Real.sqrt_nonneg _, Real.mul_self_sqrt (by positivity)⟩
  have hccC : (c : ℂ) * c = (Fintype.card K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, hcc]
    push_cast
    rfl
  obtain ⟨Q, hQ, hQentry⟩ : ∃ Q : Matrix (K × F) (K × F) ℂ, Q.PosSemidef ∧
      ∀ p q, Q p q = if p.1 = q.1 then (c : ℂ) * Q₀ p.2 q.2 else 0 := by
    refine ⟨Matrix.kroneckerMap (· * ·) (Matrix.diagonal fun _ : K => (c : ℂ)) Q₀,
      (Matrix.PosSemidef.diagonal fun _ => ?_).kronecker hQ₀, fun p q => ?_⟩
    · change (0 : ℂ) ≤ (c : ℂ)
      exact_mod_cast hc0
    · rw [Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
      split_ifs
      · rfl
      · rw [zero_mul]
  have hQQ : ∀ p q, (Q * Q) p q = if p.1 = q.1 then (Fintype.card K : ℂ)⁻¹ * τ p.2 q.2 else 0 := by
    rintro ⟨k, f⟩ ⟨k', f'⟩
    rw [blockScalar_mul_apply hQentry]
    simp only [hQentry]
    by_cases hk : k = k'
    · simp only [hk, ite_true]
      rw [← hroot, Matrix.mul_apply, ← hccC, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    · simp only [ite_eq_right hk, mul_zero, Finset.sum_const_zero]
  have htraceQ : (Q * Q).trace = τ.trace := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, hQQ, ite_true]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc,
      mul_inv_cancel₀ hcardC, one_mul]
    rfl
  obtain ⟨D, hD, hDzero, hDvalue⟩ := exists_contraction_overlap A hQ
  have hsum : ∑ f : F, (Matrix.of fun k b => D b (k, f) : Matrix K B ℂ)ᴴ *
      (Matrix.of fun k b => D b (k, f)) = (D * Dᴴ)ᵀ := by
    ext b b'
    rw [Matrix.sum_apply, Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    ring
  obtain ⟨C, hCinl, hC⟩ := exists_completion (fun f : F => (Matrix.of fun k b => D b (k, f) : Matrix K B ℂ)) (by
    rw [hsum]
    have h := hD.transpose
    rwa [Matrix.transpose_sub, Matrix.transpose_one] at h)
  refine ⟨C, hC, fun b hb f k => ?_, ?_⟩
  · rw [hCinl]
    exact hDzero b hb _
  simp only [hCinl, Matrix.of_apply]
  set z : F → F → ℂ := fun f e => ∑ k, ∑ b, D b (k, f) * A (k, e) b with hz
  have htrace : (Q * A * D).trace = c * ∑ f, ∑ e, Q₀ f e * z f e := by
    rw [Matrix.trace, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hleft : ∀ k, (Q * A * D).diag (k, f) = ∑ e, ∑ b, c * (Q₀ f e * (D b (k, f) * A (k, e) b)) := by
      intro k
      rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [blockScalar_mul_apply hQentry, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    simp only [hleft, hz, Finset.mul_sum]
    exact Finset.sum_comm
  have hroots : ∑ f, ∑ e, Complex.normSq (Q₀ f e) = τ.trace.re := by
    rw [← hroot, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hQ₀.1.apply e f, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hcauchy : Complex.normSq (∑ f, ∑ e, Q₀ f e * z f e) ≤ ∑ f, ∑ e, Complex.normSq (z f e) := by
    have h := normSq_sum_mul_le (fun p : F × F => Q₀ p.1 p.2) fun p => z p.1 p.2
    simp only [Fintype.sum_prod_type] at h
    rw [hroots] at h
    exact h.trans (mul_le_of_le_one_left
      (Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun e _ => Complex.normSq_nonneg _) hτ1)
  have hsquare : (Q * A * D).trace.re ^ 2 ≤ (Fintype.card K : ℝ)⁻¹ * ∑ f, ∑ e, Complex.normSq (z f e) := by
    have h : (Q * A * D).trace.re ^ 2 ≤ Complex.normSq (Q * A * D).trace := by
      rw [Complex.normSq_apply]
      nlinarith [mul_self_nonneg (Q * A * D).trace.im]
    refine h.trans ?_
    rw [htrace, Complex.normSq_mul, Complex.normSq_ofReal, hcc]
    exact mul_le_mul_of_nonneg_left hcauchy (by positivity)
  have hentries : ∀ p q, (A * Aᴴ - Q * Q) p q = ∑ b, A p b * star (A q b) -
      if p.1 = q.1 then (Fintype.card K : ℂ)⁻¹ * τ p.2 q.2 else 0 := by
    intro p q
    rw [Matrix.sub_apply, hQQ, Matrix.mul_apply]
    rfl
  simp only [hentries, htraceQ] at hDvalue
  nlinarith [sq_nonneg ((Q * A * D).trace.re - 1)]

theorem sum_normSq_row {φ : R → B → E → ℂ} {l : B → ℝ}
    (hB : ∀ b b', ∑ r, ∑ e, φ r b e * star (φ r b' e) = if b = b' then (l b : ℂ) else 0) (v : B → ℂ) :
    ∑ r, ∑ e, Complex.normSq (∑ b, v b * star (φ r b e)) = ∑ b, l b * Complex.normSq (v b) := by
  have h : ((∑ r, ∑ e, Complex.normSq (∑ b, v b * star (φ r b e)) : ℝ) : ℂ) =
      ((∑ b, l b * Complex.normSq (v b) : ℝ) : ℂ) := by
    push_cast
    calc ∑ r, ∑ e, (Complex.normSq (∑ b, v b * star (φ r b e)) : ℂ)
        = ∑ r, ∑ e, ∑ b, ∑ b', v b * star (v b') * (φ r b' e * star (φ r b e)) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => ?_
          rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
          rw [map_mul, ← Complex.star_def, star_star]
          ring
      _ = ∑ b, ∑ b', v b * star (v b') * ∑ r, ∑ e, φ r b' e * star (φ r b e) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [hB]
          rw [Finset.sum_eq_single b]
          · rw [ite_eq_left rfl, ← Complex.mul_conj, ← Complex.star_def]
            ring
          · intro b' _ hb'
            rw [ite_eq_right hb', mul_zero]
          · intro h
            exact absurd (Finset.mem_univ _) h
  exact_mod_cast h

/-- **The one-shot bound.** After the random measurement there are decoders whose fidelities are large on
average. `SB` and `SE` are sets of labels of `B` and `E`. -/
theorem exists_decoders (φ : R → B → E → ℂ) {l : B → ℝ} (SB : Finset B) (SE : Finset E) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ) (hB : ∀ b b', ∑ r, ∑ e, φ r b e * star (φ r b' e) = if b = b' then (l b : ℂ) else 0)
    (hl : ∑ b, l b = 1) (hΛ : ∀ b ∈ SB, l b ≤ Λ) :
    ∃ D : (K × R → ZMod 4) → (SE ⊕ B) → Matrix K B ℂ, (∀ g, ∑ j, (D g j)ᴴ * D g j = 1) ∧
      (Fintype.card (K × R → ZMod 4) : ℝ) * (2 * ∑ r, ∑ b ∈ SB, ∑ e ∈ SE, Complex.normSq (φ r b e) - 1 -
          Real.sqrt (Fintype.card K * SE.card * Λ)) ≤ ∑ g, decodedFidelity (D g) (phaseAmplitude φ g) := by
  classical
  set f : R → B → SE → ℂ := fun r b e => if b ∈ SB then φ r b e else 0 with hf
  set q : ℝ := ∑ r, ∑ b ∈ SB, ∑ e ∈ SE, Complex.normSq (φ r b e) with hq
  set N : ℝ := ((Fintype.card (K × R → ZMod 4) : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hfq : ∑ r, ∑ b, ∑ e, Complex.normSq (f r b e) = q := by
    rw [hq]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ SB), Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    have hzero : ∑ b with b ∉ SB, ∑ e, Complex.normSq (f r b e) = 0 := by
      refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun e _ => ?_
      rw [hf]
      simp only [ite_eq_right (Finset.mem_filter.mp hb).2, map_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← Finset.sum_coe_sort SE]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hf, ite_eq_left hb]
  have hnorm : ∑ r, ∑ b, ∑ e, Complex.normSq (φ r b e) = 1 := by
    rw [← hl, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := hB b b
    rw [ite_eq_left rfl] at h
    have h' : ((∑ r, ∑ e, Complex.normSq (φ r b e) : ℝ) : ℂ) = (l b : ℂ) := by
      rw [← h]
      push_cast
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => ?_
      rw [Complex.star_def, Complex.mul_conj]
    exact_mod_cast h'
  have hq1 : q ≤ 1 := by
    rw [← hnorm, hq]
    refine Finset.sum_le_sum fun r _ => (Finset.sum_le_univ_sum_of_nonneg fun b =>
      Finset.sum_nonneg fun e _ => Complex.normSq_nonneg _).trans (Finset.sum_le_sum fun b _ =>
        Finset.sum_le_univ_sum_of_nonneg fun e => Complex.normSq_nonneg _)
  -- the state of the environment
  set τ : Matrix SE SE ℂ := Matrix.of fun e e' => ∑ r, ∑ b, f r b e * star (f r b e') with hτdef
  have hτ : τ.PosSemidef := by
    have h : τ = (Matrix.of fun (e : SE) (p : R × B) => f p.1 p.2 e) *
        (Matrix.of fun (e : SE) (p : R × B) => f p.1 p.2 e)ᴴ := by
      ext e e'
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rfl
    rw [h]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hτtrace : τ.trace.re = q := by
    rw [← hfq, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, hτdef, Matrix.of_apply, Complex.re_sum, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
  -- decoupling
  have hrow : ∀ r (e : SE), ∑ r', ∑ e' : SE, Complex.normSq (∑ b, f r b e * star (f r' b e')) ≤
      Λ * ∑ b, Complex.normSq (f r b e) := by
    intro r e
    have hrestrict : ∀ r' (e' : SE), ∑ b, f r b e * star (f r' b e') = ∑ b, f r b e * star (φ r' b e') := by
      intro r' e'
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ SB
      · simp only [hf, ite_eq_left hb]
      · simp only [hf, ite_eq_right hb, zero_mul]
    simp only [hrestrict]
    calc ∑ r', ∑ e' : SE, Complex.normSq (∑ b, f r b e * star (φ r' b e'))
        ≤ ∑ r', ∑ e', Complex.normSq (∑ b, f r b e * star (φ r' b e')) := by
          refine Finset.sum_le_sum fun r' _ => ?_
          rw [Finset.sum_coe_sort SE fun e' => Complex.normSq (∑ b, f r b e * star (φ r' b e'))]
          exact Finset.sum_le_univ_sum_of_nonneg fun e' => Complex.normSq_nonneg _
      _ = ∑ b, l b * Complex.normSq (f r b e) := sum_normSq_row hB _
      _ ≤ _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases hb : b ∈ SB
          · exact mul_le_mul_of_nonneg_right (hΛ b hb) (Complex.normSq_nonneg _)
          · simp only [hf, ite_eq_right hb, map_zero, mul_zero, le_refl]
  have hdecoupling : ∑ r, ∑ e : SE, ∑ r', ∑ e' : SE, Complex.normSq (∑ b, f r b e * star (f r' b e')) ≤ Λ := by
    calc _ ≤ ∑ r, ∑ e : SE, Λ * ∑ b, Complex.normSq (f r b e) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun e _ => hrow r e
      _ = Λ * q := by
          rw [← hfq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ Λ := mul_le_of_le_one_right hΛ0 hq1
  set Δ : (K × R → ZMod 4) → ℝ := fun g => ∑ p : K × SE, ∑ p' : K × SE, Complex.normSq
        (∑ b, phaseAmplitude f g p.1 b p.2 * star (phaseAmplitude f g p'.1 b p'.2) -
          if p.1 = p'.1 then (Fintype.card K : ℂ)⁻¹ * τ p.2 p'.2 else 0) with hΔ
  have hΔ0 : ∀ g, 0 ≤ Δ g := fun g => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun p' _ =>
    Complex.normSq_nonneg _
  have hΔsum : ∑ g, Δ g ≤ N * Λ :=
    (sum_decoupling_le f).trans (mul_le_mul_of_nonneg_left hdecoupling hN0)
  have hΔroot : ∑ g, Real.sqrt (Δ g) ≤ N * Real.sqrt Λ := by
    have h := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (K × R → ZMod 4)) (f := fun _ => 1) (g := Δ)
      (fun _ => zero_le_one) hΔ0
    simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΔsum) (Real.sqrt_nonneg _)).trans ?_)
    rw [Real.sqrt_mul hN0, ← mul_assoc, Real.mul_self_sqrt hN0]
  -- one decoder for each measurement
  have hone : ∀ g : K × R → ZMod 4, ∃ D : SE ⊕ B → Matrix K B ℂ, ∑ j, (D j)ᴴ * D j = 1 ∧
      ∑ k, ∑ b, ∑ e, Complex.normSq (phaseAmplitude f g k b e) + q - 1 -
          Real.sqrt (Fintype.card (K × SE)) * Real.sqrt (Δ g) ≤ decodedFidelity D (phaseAmplitude φ g) := by
    intro g
    obtain ⟨D, hD, hDzero, hDvalue⟩ := exists_decoder
      (Matrix.of fun (p : K × SE) (b : B) => phaseAmplitude f g p.1 b p.2) hτ (hτtrace.le.trans hq1)
    refine ⟨D, hD, ?_⟩
    rw [hτtrace] at hDvalue
    have hweight : ∑ p : K × SE, ∑ b, Complex.normSq (phaseAmplitude f g p.1 b p.2) =
        ∑ k, ∑ b, ∑ e, Complex.normSq (phaseAmplitude f g k b e) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [← hweight]
    refine hDvalue.trans ?_
    unfold decodedFidelity
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Fintype.sum_sum_type]
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun e _ =>
      Complex.normSq_nonneg _))
    refine Finset.sum_le_sum fun j _ => ?_
    refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := SE) fun e => Complex.normSq_nonneg _)
    rw [← Finset.sum_coe_sort SE]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ SB
    · simp only [Matrix.of_apply, phaseAmplitude, hf, ite_eq_left hb]
    · rw [hDzero b (fun p => ?_) j k, zero_mul, zero_mul]
      simp only [Matrix.of_apply, phaseAmplitude, hf, ite_eq_right hb, mul_zero, Finset.sum_const_zero]
  choose D hD hvalue using hone
  refine ⟨D, hD, le_trans ?_ (Finset.sum_le_sum fun g _ => hvalue g)⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [sum_normSq_phaseAmplitude, hfq, ← hN]
  have hroot : Real.sqrt (Fintype.card (K × SE)) * ∑ g, Real.sqrt (Δ g) ≤
      N * Real.sqrt (Fintype.card K * SE.card * Λ) := by
    rw [Real.sqrt_mul (by positivity), Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
    calc _ ≤ Real.sqrt (Fintype.card K * SE.card) * (N * Real.sqrt Λ) :=
          mul_le_mul_of_nonneg_left hΔroot (Real.sqrt_nonneg _)
      _ = _ := by ring
  linarith

end DepolarizingCriterion
