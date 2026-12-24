-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.OneShotDecoder
public import DepolarizingCriterion.Capacity.ProtocolReduction
public import DepolarizingCriterion.Capacity.TypicalWords

/-!
# The hashing bound for one copy in normal form

The state is given by amplitudes `φ i x e` with an environment `E`, and Bob's marginal is diagonal. Many copies
with typical words of Bob and of the environment give one-way protocols at every rate below the difference of
the two entropies.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology

namespace DepolarizingCriterion

/-- The one-shot bound as a protocol. -/
theorem isProtocolFor_of_weight {a b K : ℕ} (hK : 0 < K) {E : Type*} [Fintype E] [DecidableEq E]
    {Ω : Mat (a * b)} (φ : Fin a → Fin b → E → ℂ)
    (hΩ : ∀ i j x y, Ω (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) = ∑ e, φ i x e * star (φ j y e))
    {l : Fin b → ℝ} (hB : ∀ x y, ∑ i, ∑ e, φ i x e * star (φ i y e) = if x = y then (l x : ℂ) else 0)
    (hl : ∑ x, l x = 1) (SB : Finset (Fin b)) (SE : Finset E) {Λ ε : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x ∈ SB, l x ≤ Λ)
    (hε : 1 - ε ≤ 2 * ∑ i, ∑ x ∈ SB, ∑ e ∈ SE, Complex.normSq (φ i x e) - 1 - Real.sqrt (K * SE.card * Λ)) :
    IsProtocolFor Ω K ε := by
  classical
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨D, hD, hvalue⟩ := exists_decoders (K := Fin K) φ SB SE hΛ0 hB hl hΛ
  set N : ℝ := ((Fintype.card (Fin K × Fin a → ZMod 4) : ℕ) : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hroot : ((Real.sqrt N)⁻¹ : ℝ) * (Real.sqrt N)⁻¹ = N⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hN0.le]
  have hrootK : ((Real.sqrt K)⁻¹ : ℝ) * (Real.sqrt K)⁻¹ = (K : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hK0.le]
  refine isProtocolFor_of_amplitude φ hΩ
    (fun g : Fin K × Fin a → ZMod 4 => Matrix.of fun k α =>
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt K)⁻¹ : ℝ) : ℂ) * phase (g (k, α)))) D ?_ hD ?_
  · ext α β
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ k : Fin K, ∑ g : Fin K × Fin a → ZMod 4,
        star ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt K)⁻¹ : ℝ) : ℂ) * phase (g (k, α)))) *
          ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt K)⁻¹ : ℝ) : ℂ) * phase (g (k, β)))) =
        ((K : ℝ)⁻¹ : ℝ) * (if α = β then 1 else 0) := by
      intro k
      have hfactor : ∀ g : Fin K × Fin a → ZMod 4,
          star ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt K)⁻¹ : ℝ) : ℂ) * phase (g (k, α)))) *
            ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt K)⁻¹ : ℝ) : ℂ) * phase (g (k, β)))) =
          ((N⁻¹ * (K : ℝ)⁻¹ : ℝ) : ℂ) * (star (phase (g (k, α))) * phase (g (k, β))) := by
        intro g
        rw [← hroot, ← hrootK]
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      simp only [hfactor]
      rw [← Finset.mul_sum, sum_star_phase_mul_phase]
      by_cases h : α = β
      · rw [ite_eq_left (by rw [h]), ite_eq_left h]
        have hcard : ((Fintype.card (Fin K × Fin a → ZMod 4) : ℕ) : ℂ) = ((N : ℝ) : ℂ) := by
          rw [hN]
          push_cast
          rfl
        rw [hcard, ← Complex.ofReal_mul, mul_one]
        congr 1
        field_simp
      · rw [ite_eq_right (fun h' => h (Prod.ext_iff.mp h').2), ite_eq_right h, mul_zero, mul_zero]
    simp only [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, Matrix.one_apply]
    have hone : (K : ℂ) * (((K : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      push_cast
      exact mul_inv_cancel₀ (by exact_mod_cast hK0.ne')
    rw [hone, one_mul]
  · have hamplitude : ∀ (g : Fin K × Fin a → ZMod 4) (k : Fin K) (y : Fin b) (e : E),
        ∑ α, (Matrix.of fun k α => (((Real.sqrt N)⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt K)⁻¹ : ℝ) : ℂ) * phase (g (k, α)) : ℂ) : Matrix (Fin K) (Fin a) ℂ) k α * φ α y e =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * phaseAmplitude φ g k y e := by
      intro g k y e
      simp only [Matrix.of_apply, phaseAmplitude, Fintype.card_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    have hfidelity : ∀ g : Fin K × Fin a → ZMod 4, (K : ℝ)⁻¹ * ∑ j, ∑ e, Complex.normSq
        (∑ k, ∑ y, D g j k y * ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * phaseAmplitude φ g k y e)) =
        N⁻¹ * decodedFidelity (D g) (phaseAmplitude φ g) := by
      intro g
      have hpull : ∀ j e, Complex.normSq
          (∑ k, ∑ y, D g j k y * ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * phaseAmplitude φ g k y e)) =
          N⁻¹ * Complex.normSq (∑ k, ∑ y, D g j k y * phaseAmplitude φ g k y e) := by
        intro j e
        rw [← hroot, ← Complex.normSq_ofReal, ← Complex.normSq_mul]
        congr 1
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
        ring
      simp only [hpull, ← Finset.mul_sum]
      rw [decodedFidelity, Fintype.card_fin]
      ring
    simp only [hamplitude, hfidelity]
    rw [← Finset.mul_sum]
    rw [Fintype.card_fin] at hvalue
    refine hε.trans ?_
    rw [inv_mul_eq_div, le_div_iff₀ hN0, mul_comm]
    exact hvalue

/-- Two large sets have a large product set. -/
theorem weight_inter_ge {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {F : X → Y → ℝ}
    (hF : ∀ x y, 0 ≤ F x y) (hone : ∑ x, ∑ y, F x y = 1) (S : Finset X) (T : Finset Y) :
    ∑ x ∈ S, ∑ y, F x y + ∑ y ∈ T, ∑ x, F x y - 1 ≤ ∑ x ∈ S, ∑ y ∈ T, F x y := by
  have hS : ∑ x ∈ S, ∑ y, F x y = ∑ x, ∑ y, if x ∈ S then F x y else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S) fun x => ∑ y, if x ∈ S then F x y else 0]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ S) fun x hx => Finset.sum_eq_zero fun y _ =>
      ite_eq_right (Finset.mem_filter.mp hx).2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => (ite_eq_left hx).symm
  have hT : ∑ y ∈ T, ∑ x, F x y = ∑ x, ∑ y, if y ∈ T then F x y else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hST : ∑ x ∈ S, ∑ y ∈ T, F x y = ∑ x, ∑ y, if x ∈ S ∧ y ∈ T then F x y else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S) fun x =>
      ∑ y, if x ∈ S ∧ y ∈ T then F x y else 0]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ S) fun x hx => Finset.sum_eq_zero fun y _ =>
      ite_eq_right fun h => (Finset.mem_filter.mp hx).2 h.1, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hx, true_and]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hS, hT, hST, ← hone, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := hF x y
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp only [hx, hy, ite_true, ite_false, and_self, and_true,
    and_false, true_and, false_and] <;> linarith

/-- **The hashing bound in normal form.** -/
theorem isOneWayRate_of_amplitude {r b : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {ω : Mat (r * b)}
    (φ : Fin r → Fin b → E → ℂ)
    (hω : ∀ i j x y, ω (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) = ∑ e, φ i x e * star (φ j y e))
    {l : Fin b → ℝ} (hB : ∀ x y, ∑ i, ∑ e, φ i x e * star (φ i y e) = if x = y then (l x : ℂ) else 0)
    (hl : ∑ x, l x = 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R * Real.log 2 < ∑ x, Real.negMulLog (l x) -
      ∑ e, Real.negMulLog (∑ i, ∑ x, Complex.normSq (φ i x e))) : IsOneWayRate ω R := by
  classical
  set μ : E → ℝ := fun e => ∑ i, ∑ x, Complex.normSq (φ i x e) with hμ
  have hl' : ∀ x, l x = ∑ i, ∑ e, Complex.normSq (φ i x e) := by
    intro x
    have h := hB x x
    rw [ite_eq_left rfl] at h
    have h' : ((∑ i, ∑ e, Complex.normSq (φ i x e) : ℝ) : ℂ) = (l x : ℂ) := by
      rw [← h]
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
      rw [Complex.star_def, Complex.mul_conj]
    exact_mod_cast h'.symm
  have hl0 : ∀ x, 0 ≤ l x := fun x => by
    rw [hl']
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun e _ => Complex.normSq_nonneg _
  have hμ0 : ∀ e, 0 ≤ μ e := fun e =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  have hμ1 : ∑ e, μ e = 1 := by
    rw [← hl]
    simp only [hl', hμ]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin b)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  set HB : ℝ := ∑ x, Real.negMulLog (l x) with hHB
  set HE : ℝ := ∑ e, Real.negMulLog (μ e) with hHE
  set δ : ℝ := (HB - HE - R * Real.log 2) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  intro ε hε
  set η : ℝ := ε / 5 with hη
  have hη0 : 0 < η := by positivity
  have hsmall : ∀ᶠ m : ℕ in atTop, 2 * Real.exp (-(m * (2 * δ))) ≤ η ^ 2 := by
    have h : Tendsto (fun m : ℕ => 2 * Real.exp (-(m * (2 * δ)))) atTop (𝓝 (2 * 0)) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul 2
      exact tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η ^ 2))).mono fun m hm => le_of_lt hm
  filter_upwards [eventually_prob_le hl0 hl hδ0 hη0, eventually_le_prob hμ0 hμ1 hδ0 hη0, hsmall]
    with m hmB hmE hmsmall
  have hpow : (1 : ℝ) ≤ 2 ^ ((m : ℝ) * R) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg m) hR0)
  refine ⟨⌈(2 : ℝ) ^ ((m : ℝ) * R)⌉₊, Nat.le_ceil _, ?_⟩
  set K : ℕ := ⌈(2 : ℝ) ^ ((m : ℝ) * R)⌉₊ with hKdef
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKle : (K : ℝ) ≤ 2 * Real.exp (m * (R * Real.log 2)) := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 ^ ((m : ℝ) * R) by positivity)
    have hexp : (2 : ℝ) ^ ((m : ℝ) * R) = Real.exp (m * (R * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      ring
    rw [← hexp]
    rw [← hKdef] at h
    linarith
  -- words
  set Φ : Fin (r ^ m) → Fin (b ^ m) → (Fin m → E) → ℂ := fun i x e =>
    ∏ s, φ (finPowEquiv r m i s) (finPowEquiv b m x s) (e s) with hΦ
  set lw : Fin (b ^ m) → ℝ := fun x => ∏ s, l (finPowEquiv b m x s) with hlw
  have hΦstate : ∀ i j x y, statePow ω m (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) =
      ∑ e, Φ i x e * star (Φ j y e) := by
    intro i j x y
    simp only [statePow, Matrix.of_apply, pairDigit_finProd, hω, Fintype.prod_sum, hΦ, star_prod,
      Finset.prod_mul_distrib]
  have hΦB : ∀ x y, ∑ i, ∑ e, Φ i x e * star (Φ i y e) = if x = y then (lw x : ℂ) else 0 := by
    intro x y
    have h : ∑ i, ∑ e, Φ i x e * star (Φ i y e) =
        ∏ s, ∑ i, ∑ e, φ i (finPowEquiv b m x s) e * star (φ i (finPowEquiv b m y s) e) := by
      simp only [Fintype.prod_sum]
      rw [← (finPowEquiv r m).sum_comp]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
      simp only [hΦ, star_prod, Finset.prod_mul_distrib]
    rw [h]
    simp only [hB]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, hlw, Complex.ofReal_prod]
    · rw [ite_eq_right hxy]
      obtain ⟨s, hs⟩ : ∃ s, finPowEquiv b m x s ≠ finPowEquiv b m y s := by
        by_contra hall
        push Not at hall
        exact hxy ((finPowEquiv b m).injective (funext hall))
      exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)
  have hprodnorm : ∀ i x e, Complex.normSq (Φ i x e) =
      ∏ s, Complex.normSq (φ (finPowEquiv r m i s) (finPowEquiv b m x s) (e s)) :=
    fun i x e => map_prod Complex.normSq _ _
  have hweightB : ∀ x, ∑ e, ∑ i, Complex.normSq (Φ i x e) = lw x := by
    intro x
    simp only [hprodnorm, hlw, hl', Fintype.prod_sum]
    rw [Finset.sum_comm, ← (finPowEquiv r m).sum_comp]
  have hweightE : ∀ e, ∑ x, ∑ i, Complex.normSq (Φ i x e) = ∏ s, μ (e s) := by
    intro e
    simp only [hprodnorm, hμ, Fintype.prod_sum]
    rw [Finset.sum_comm, ← (finPowEquiv r m).sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (finPowEquiv b m).sum_comp]
  have hlwsum : ∑ x, lw x = 1 := by
    have h : ∑ x, lw x = ∏ _s : Fin m, ∑ x, l x := by
      rw [Fintype.prod_sum, ← (finPowEquiv b m).sum_comp]
    rw [h, hl, Finset.prod_const_one]
  set SB : Finset (Fin (b ^ m)) := Finset.univ.filter fun x => lw x ≤ Real.exp (-(m * (HB - δ))) with hSB
  set SE : Finset (Fin m → E) := Finset.univ.filter fun e =>
    Real.exp (-(m * (HE + δ))) ≤ ∏ s, μ (e s) with hSE
  have hmB' : 1 - η ≤ ∑ x ∈ SB, lw x := by
    refine hmB.trans (le_of_eq ?_)
    rw [hSB, Finset.sum_filter, Finset.sum_filter, ← (finPowEquiv b m).sum_comp]
  have hcardSE : (SE.card : ℝ) ≤ Real.exp (m * (HE + δ)) := card_le_prob hμ0 hμ1 m _
  have hweight : 1 - 2 * η ≤ ∑ i, ∑ x ∈ SB, ∑ e ∈ SE, Complex.normSq (Φ i x e) := by
    have h := weight_inter_ge (F := fun x e => ∑ i, Complex.normSq (Φ i x e))
      (fun x e => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
      (by simp only [hweightB]; exact hlwsum) SB SE
    simp only [hweightB, hweightE] at h
    have hswap : ∑ i, ∑ x ∈ SB, ∑ e ∈ SE, Complex.normSq (Φ i x e) =
        ∑ x ∈ SB, ∑ e ∈ SE, ∑ i, Complex.normSq (Φ i x e) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hswap]
    linarith
  have hroot : Real.sqrt (K * SE.card * Real.exp (-(m * (HB - δ)))) ≤ η := by
    rw [Real.sqrt_le_left hη0.le]
    refine le_trans ?_ hmsmall
    calc (K : ℝ) * SE.card * Real.exp (-(m * (HB - δ)))
        ≤ 2 * Real.exp (m * (R * Real.log 2)) * Real.exp (m * (HE + δ)) * Real.exp (-(m * (HB - δ))) := by
          gcongr
      _ = 2 * Real.exp (-(m * (2 * δ))) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          rw [hδ]
          ring
  refine isProtocolFor_of_weight hK Φ hΦstate hΦB hlwsum SB SE (Real.exp_pos _).le
    (fun x hx => (Finset.mem_filter.mp hx).2) ?_
  rw [hη] at hweight hroot
  linarith

end DepolarizingCriterion
