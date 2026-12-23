-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.DistillationRate
public import DepolarizingCriterion.Capacity.EncoderOfProtocol

/-!
# The direct part of the coding theorem of Lloyd, Shor and Devetak

A one-way protocol for the output of a pure input contains a code: one good outcome of Alice's measurement gives
an operator that is nearly isometric, its polar part is an encoder, and the channel of Bob for this outcome is
the decoder. So the hashing bound gives codes at every rate below the coherent information.
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion

/-! ## Codes for one use, and simulations -/

/-- A code of dimension `K` for one use of the channel `𝒯`. -/
def IsCodeFor {a b : ℕ} (𝒯 : QuantumChannel a b) (K : ℕ) (ε : ℝ) : Prop :=
  ∃ (ℰ : QuantumChannel K a) (𝒟 : QuantumChannel b K),
    ∀ x : Fin K → ℂ, IsUnitVec x → 1 - ε ≤ pureFidelity (𝒟.comp (𝒯.comp ℰ)) x

theorem apply_eq_of_unitEntry {a b : ℕ} {𝒯 𝒯' : QuantumChannel a b}
    (h : ∀ i j x y, unitEntry 𝒯 i j x y = unitEntry 𝒯' i j x y) (X : Mat a) : 𝒯.apply X = 𝒯'.apply X := by
  ext x y
  rw [apply_eq_sum_unitEntry, apply_eq_sum_unitEntry]
  simp only [h]

/-- If `𝒯` with a channel before it and a channel after it is `𝒯'`, codes for `𝒯'` are codes for `𝒯`. -/
theorem IsCodeFor.of_simulation {a b a' b' K : ℕ} {ε : ℝ} {𝒯 : QuantumChannel a b} {𝒯' : QuantumChannel a' b'}
    (ℬ : QuantumChannel a' a) (𝒜 : QuantumChannel b b')
    (h𝒯 : ∀ i j x y, unitEntry 𝒯' i j x y = unitEntry (𝒜.comp (𝒯.comp ℬ)) i j x y)
    (h : IsCodeFor 𝒯' K ε) : IsCodeFor 𝒯 K ε := by
  obtain ⟨ℰ, 𝒟, hcode⟩ := h
  refine ⟨ℬ.comp ℰ, 𝒟.comp 𝒜, fun x hx => (hcode x hx).trans (le_of_eq ?_)⟩
  unfold pureFidelity
  simp only [apply_comp_eq, apply_eq_of_unitEntry h𝒯]

/-- An injective map of the basis vectors is a channel. -/
theorem unitEntry_ofInjective {b b' : ℕ} {f : Fin b → Fin b'} (hf : Function.Injective f) :
    ∃ 𝒯 : QuantumChannel b b', ∀ p q x y,
      unitEntry 𝒯 p q x y = (if x = f p then 1 else 0) * (if y = f q then 1 else 0) := by
  classical
  obtain ⟨𝒯, h⟩ := exists_channel_of_family (J := Unit)
    (fun _ => (Matrix.of fun x p => if x = f p then 1 else 0 : Matrix (Fin b') (Fin b) ℂ)) (by
      rw [Fintype.sum_unique]
      ext p q
      rw [Matrix.mul_apply, Finset.sum_eq_single (f p)]
      · simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ite_true, star_one, one_mul, hf.eq_iff,
          Matrix.one_apply]
      · intro x _ hx
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ite_eq_right hx, star_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h)
  refine ⟨𝒯, fun p q x y => ?_⟩
  rw [h, Fintype.sum_unique]
  simp only [Matrix.of_apply]
  split_ifs <;> simp

private theorem sum_two_indicators {a b : ℕ} (F : Fin a → Fin b → ℂ) (i : Fin a) (j : Fin b) :
    ∑ p, ∑ q, ((if p = i then (1 : ℂ) else 0) * (if q = j then 1 else 0)) * F p q = F i j := by
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp only [ite_true, one_mul]
  · intro q _ hq
    rw [ite_eq_right hq, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right hp, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Uses in blocks are uses. -/
theorem IsCode.of_blocks {dIn dOut l m K : ℕ} {𝒩 : QuantumChannel dIn dOut} {ε : ℝ}
    (h : IsCode (𝒩.tensorPow l) m K ε) : IsCode 𝒩 (l * m) K ε := by
  obtain ⟨ℬ, hℬ⟩ := unitEntry_ofInjective (wordBlock dIn l m).injective
  obtain ⟨𝒜, h𝒜⟩ := unitEntry_ofInjective (wordBlock dOut l m).symm.injective
  refine IsCodeFor.of_simulation (𝒯' := (𝒩.tensorPow l).tensorPow m) ℬ 𝒜 (fun i j x y => ?_) h
  have hinner : ∀ u v, unitEntry ((𝒩.tensorPow (l * m)).comp ℬ) i j u v =
      unitEntry (𝒩.tensorPow (l * m)) (wordBlock dIn l m i) (wordBlock dIn l m j) u v := by
    intro u v
    rw [unitEntry_comp]
    simp only [hℬ]
    exact sum_two_indicators (fun p q => unitEntry (𝒩.tensorPow (l * m)) p q u v) _ _
  have houter : unitEntry (𝒜.comp ((𝒩.tensorPow (l * m)).comp ℬ)) i j x y =
      unitEntry (𝒩.tensorPow (l * m)) (wordBlock dIn l m i) (wordBlock dIn l m j) (wordBlock dOut l m x)
        (wordBlock dOut l m y) := by
    rw [unitEntry_comp]
    simp only [hinner, h𝒜, Equiv.eq_symm_apply]
    simp only [eq_comm (a := wordBlock dOut l m x), eq_comm (a := wordBlock dOut l m y), eq_comm (a := x),
      eq_comm (a := y), Equiv.symm_apply_eq]
    refine Eq.trans ?_ (sum_two_indicators (fun u v => unitEntry (𝒩.tensorPow (l * m)) (wordBlock dIn l m i)
      (wordBlock dIn l m j) u v) (wordBlock dOut l m x) (wordBlock dOut l m y))
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [houter]
  simp only [unitEntry_tensorPow_word]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type_right]
  simp only [finPowEquiv_wordBlock]

/-- A use that nobody needs: the sender puts in a fixed vector, the receiver forgets the output. -/
theorem IsCode.succ {dIn dOut n K : ℕ} (hdIn : 0 < dIn) {𝒩 : QuantumChannel dIn dOut} {ε : ℝ}
    (h : IsCode 𝒩 n K ε) : IsCode 𝒩 (n + 1) K ε := by
  set o : Fin dIn := ⟨0, hdIn⟩
  obtain ⟨ℬ, hℬ⟩ := unitEntry_ofInjective (f := fun i : Fin (dIn ^ n) => wordSnoc dIn n (i, o))
    (fun i j hij => (Prod.ext_iff.mp ((wordSnoc dIn n).injective hij)).1)
  obtain ⟨𝒜, h𝒜⟩ := exists_discard dOut n
  refine IsCodeFor.of_simulation (𝒯' := 𝒩.tensorPow n) ℬ 𝒜 (fun i j x y => ?_) h
  have hinner : ∀ u v, unitEntry ((𝒩.tensorPow (n + 1)).comp ℬ) i j u v =
      unitEntry (𝒩.tensorPow (n + 1)) (wordSnoc dIn n (i, o)) (wordSnoc dIn n (j, o)) u v := by
    intro u v
    rw [unitEntry_comp]
    simp only [hℬ]
    exact sum_two_indicators (fun p q => unitEntry (𝒩.tensorPow (n + 1)) p q u v) _ _
  have hword : ∀ t, unitEntry (𝒩.tensorPow (n + 1)) (wordSnoc dIn n (i, o)) (wordSnoc dIn n (j, o))
      (wordSnoc dOut n (x, t)) (wordSnoc dOut n (y, t)) =
      unitEntry (𝒩.tensorPow n) i j x y * unitEntry 𝒩 o o t t := by
    intro t
    rw [unitEntry_tensorPow_word, unitEntry_tensorPow_word, Fin.prod_univ_castSucc]
    simp only [finPowEquiv_wordSnoc_castSucc, finPowEquiv_wordSnoc_last]
  have hone : ∑ t, unitEntry 𝒩 o o t t = 1 := by
    have h := congrFun (congrFun 𝒩.trace_preserving o) o
    rw [Matrix.one_apply_eq] at h
    rw [← h, Matrix.sum_apply]
    unfold unitEntry
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [Matrix.conjTranspose_apply, mul_comm]
  rw [unitEntry_comp, h𝒜 fun u v => unitEntry ((𝒩.tensorPow (n + 1)).comp ℬ) i j u v]
  simp only [hinner, hword]
  rw [← Finset.mul_sum, hone, mul_one]

theorem IsCode.add {dIn dOut n K : ℕ} (hdIn : 0 < dIn) {𝒩 : QuantumChannel dIn dOut} {ε : ℝ}
    (h : IsCode 𝒩 n K ε) (s : ℕ) : IsCode 𝒩 (n + s) K ε := by
  induction s with
  | zero => exact h
  | succ s ih => exact ih.succ hdIn

/-! ## Restriction to a subspace -/

/-- The receiver projects on the subspace of an isometry `V`. This cannot decrease a fidelity in the subspace. -/
theorem exists_restriction {K K' : ℕ} (hK' : 0 < K') {V : Matrix (Fin K) (Fin K') ℂ} (hV : Vᴴ * V = 1) :
    ∃ ℛ : QuantumChannel K K', ∀ σ : Mat K, σ.PosSemidef → ∀ x,
      (innerC (V *ᵥ x) (σ *ᵥ (V *ᵥ x))).re ≤ (innerC x (ℛ.apply σ *ᵥ x)).re := by
  classical
  haveI : Nonempty (Fin K') := ⟨⟨0, hK'⟩⟩
  have hprojection : (1 - ∑ _j : Unit, (Vᴴ)ᴴ * Vᴴ).PosSemidef := by
    rw [Fintype.sum_unique, Matrix.conjTranspose_conjTranspose]
    have h : (1 - V * Vᴴ : Mat K) = (1 - V * Vᴴ)ᴴ * (1 - V * Vᴴ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
      have hidempotent : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
      rw [hidempotent, sub_self, sub_zero]
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  obtain ⟨C, hCinl, hC⟩ := exists_completion (fun _ : Unit => Vᴴ) hprojection
  obtain ⟨ℛ, hℛ⟩ := exists_channel_of_family C hC
  refine ⟨ℛ, fun σ hσ x => ?_⟩
  have happly : ℛ.apply σ = Vᴴ * σ * V + ∑ b, C (Sum.inr b) * σ * (C (Sum.inr b))ᴴ := by
    have h : ℛ.apply σ = ∑ j, C j * σ * (C j)ᴴ := by
      ext u v
      rw [apply_eq_sum_unitEntry, Matrix.sum_apply]
      simp only [hℛ, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [h, Fintype.sum_sum_type, Fintype.sum_unique, hCinl, Matrix.conjTranspose_conjTranspose]
  have hrest : (∑ b, C (Sum.inr b) * σ * (C (Sum.inr b))ᴴ).PosSemidef :=
    Matrix.posSemidef_sum _ fun b _ => hσ.mul_mul_conjTranspose_same _
  have hmain : innerC x ((Vᴴ * σ * V) *ᵥ x) = innerC (V *ᵥ x) (σ *ᵥ (V *ᵥ x)) := by
    rw [innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [happly, Matrix.add_mulVec, innerC_add_right, hmain, Complex.add_re]
  exact le_add_of_nonneg_right (((posSemidef_iff_innerC _).mp hrest).2 x)

/-- A channel with one isometric Kraus operator. -/
def isometryChannel {K K' : ℕ} (V : Matrix (Fin K) (Fin K') ℂ) (hV : Vᴴ * V = 1) : QuantumChannel K' K where
  numKraus := 1
  kraus := fun _ => V
  trace_preserving := by rw [Fin.sum_univ_one, hV]

theorem isometryChannel_apply_ketBra {K K' : ℕ} {V : Matrix (Fin K) (Fin K') ℂ} (hV : Vᴴ * V = 1)
    (x : Fin K' → ℂ) : (isometryChannel V hV).apply (ketBra x x) = ketBra (V *ᵥ x) (V *ᵥ x) := by
  rw [← mul_ketBra_mul_conjTranspose]
  exact Fin.sum_univ_one _

theorem isCodeFor_of_subspace {a b K K' : ℕ} (hK' : 0 < K') {𝒯 : QuantumChannel a b} (ℰ : QuantumChannel K a)
    (𝒟 : QuantumChannel b K) {V : Matrix (Fin K) (Fin K') ℂ} (hV : Vᴴ * V = 1) {ε : ℝ}
    (h : ∀ x : Fin K' → ℂ, IsUnitVec x → 1 - ε ≤ pureFidelity ((𝒟.comp 𝒯).comp ℰ) (V *ᵥ x)) :
    IsCodeFor 𝒯 K' ε := by
  obtain ⟨ℛ, hℛ⟩ := exists_restriction hK' hV
  refine ⟨ℰ.comp (isometryChannel V hV), ℛ.comp 𝒟, fun x hx => (h x hx).trans ?_⟩
  unfold pureFidelity
  simp only [apply_comp_eq, isometryChannel_apply_ketBra]
  exact hℛ _ (𝒟.apply_posSemidef (𝒯.apply_posSemidef (ℰ.apply_posSemidef (ketBra_self_posSemidef _)))) x

/-! ## One outcome of a protocol is a code -/

/-- The fidelity with the maximally entangled state of the output for the pure input `χ`. -/
theorem innerC_maxEntangled_referenceOutput {K M : ℕ} (𝒮 : QuantumChannel M K) (χ : Fin (K * M) → ℂ) :
    innerC (maxEntangled K) (referenceOutput 𝒮 χ *ᵥ maxEntangled K) =
      (((K : ℝ)⁻¹ * ∑ j, Complex.normSq (𝒮.kraus j * (coefficientMatrix χ)ᵀ).trace : ℝ) : ℂ) := by
  have htrace : ∀ j, (𝒮.kraus j * (coefficientMatrix χ)ᵀ).trace =
      ∑ k, ∑ p, 𝒮.kraus j k p * χ (finProdFinEquiv (k, p)) := by
    intro j
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    rfl
  have hsquare : ∀ j, ((Complex.normSq (𝒮.kraus j * (coefficientMatrix χ)ᵀ).trace : ℝ) : ℂ) =
      ∑ k, ∑ k', ∑ p, ∑ q, χ (finProdFinEquiv (k, p)) * star (χ (finProdFinEquiv (k', q))) *
        (𝒮.kraus j k p * star (𝒮.kraus j k' q)) := by
    intro j
    rw [htrace, ← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [star_mul']
    ring
  rw [innerC_maxEntangled_mulVec]
  push_cast
  simp only [hsquare]
  congr 1
  unfold referenceOutput
  simp only [idTensor_apply]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum]
  rfl

theorem trace_referenceOutput_eq_normSq {r dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (ψ : Fin (r * dIn) → ℂ) :
    (referenceOutput 𝒯 ψ).trace = (normSq ψ : ℂ) := by
  unfold referenceOutput
  rw [QuantumChannel.trace_apply, ← Matrix.one_mul (ketBra ψ ψ), trace_mul_ketBra, Matrix.one_mulVec,
    innerC_self_eq_normSq]

theorem referenceOutput_isDensityMatrix {r dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    {ψ : Fin (r * dIn) → ℂ} (hψ : IsUnitVec ψ) : IsDensityMatrix (referenceOutput 𝒯 ψ) := by
  exact ⟨referenceOutput_posSemidef 𝒯 ψ, trace_referenceOutput 𝒯 hψ⟩

/-- One good outcome among the outcomes of a measurement. -/
theorem exists_good_outcome {L : ℕ} {F p : Fin L → ℝ} {ε : ℝ} (hp : ∀ l, 0 ≤ p l) (hsum : ∑ l, p l = 1)
    (hzero : ∀ l, p l = 0 → F l = 0) (h : 1 - ε ≤ ∑ l, F l) : ∃ l, 0 < p l ∧ (1 - ε) * p l ≤ F l := by
  by_contra hnone
  push Not at hnone
  have hle : ∀ l, F l ≤ (1 - ε) * p l := by
    intro l
    rcases (hp l).eq_or_lt with h0 | hpos
    · rw [hzero l h0.symm, ← h0, mul_zero]
    · exact (hnone l hpos).le
  obtain ⟨l, hl⟩ : ∃ l, 0 < p l := by
    by_contra hall
    push Not at hall
    have h0 : ∑ l, p l ≤ 0 := Finset.sum_nonpos fun l _ => hall l
    linarith
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun l _ => hle l) ⟨l, Finset.mem_univ l, hnone l hl⟩
  rw [← Finset.mul_sum, hsum, mul_one] at hlt
  linarith

/-- **From protocols to codes.** A one-way protocol for the output state of a pure input gives a code of at least
half the dimension. -/
theorem isCode_of_protocol {r dIn dOut n K : ℕ} (hK : 0 < K) (𝒯 : QuantumChannel dIn dOut)
    {ψ : Fin (r * dIn) → ℂ} (hψ : IsUnitVec ψ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : IsOneWayProtocol (referenceOutput 𝒯 ψ) n K ε) :
    ∃ K' : ℕ, K ≤ 2 * K' ∧ IsCode 𝒯 n K' (8 * Real.sqrt ε) := by
  obtain ⟨L, A, ℬ, hA, hvalue⟩ := h
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set χ : Fin L → Fin (K * dIn ^ n) → ℂ := fun l =>
    kronRect (A l) (1 : Mat (dIn ^ n)) *ᵥ powVec ψ n with hχ
  set 𝒮 : Fin L → QuantumChannel (dIn ^ n) K := fun l => (ℬ l).comp (𝒯.tensorPow n) with h𝒮
  have hfilter : ∀ l, localFilter (A l) (statePow (referenceOutput 𝒯 ψ) n) =
      referenceOutput (𝒯.tensorPow n) (χ l) := by
    intro l
    rw [statePow_referenceOutput, localFilter_referenceOutput]
  have hdecoded : ∀ l, ((QuantumChannel.id K).tensor (ℬ l)).apply
      (localFilter (A l) (statePow (referenceOutput 𝒯 ψ) n)) = referenceOutput (𝒮 l) (χ l) := by
    intro l
    rw [hfilter]
    exact idTensor_comp _ _ _
  set p : Fin L → ℝ := fun l => normSq (χ l) with hp
  have hpsum : ∑ l, p l = 1 := by
    have h := sum_trace_localFilter hA (statePow (referenceOutput 𝒯 ψ) n)
    simp only [hfilter, trace_referenceOutput_eq_normSq] at h
    rw [statePow_trace, (referenceOutput_isDensityMatrix 𝒯 hψ).2, one_pow] at h
    exact_mod_cast h
  have hp0 : ∀ l, 0 ≤ p l := fun l => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  set F : Fin L → ℝ := fun l =>
    (K : ℝ)⁻¹ * ∑ j, Complex.normSq ((𝒮 l).kraus j * (coefficientMatrix (χ l))ᵀ).trace with hF
  have hFsum : 1 - ε ≤ ∑ l, F l := by
    refine hvalue.trans (le_of_eq ?_)
    simp only [hdecoded]
    have hsplit : innerC (maxEntangled K) ((∑ l, referenceOutput (𝒮 l) (χ l)) *ᵥ maxEntangled K) =
        ((∑ l, F l : ℝ) : ℂ) := by
      rw [Matrix.sum_mulVec, innerC_sum_right, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun l _ => innerC_maxEntangled_referenceOutput _ _
    rw [hsplit, Complex.ofReal_re]
  have hzero : ∀ l, p l = 0 → F l = 0 := by
    intro l hl
    have hentries : ∀ i, χ l i = 0 := fun i => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).mp hl i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp h
    have hmatrix : (coefficientMatrix (χ l))ᵀ = 0 := by
      ext i k
      exact hentries _
    simp only [hF, hmatrix, Matrix.mul_zero, Matrix.trace_zero, map_zero, Finset.sum_const_zero, mul_zero]
  obtain ⟨l, hpl, hFl⟩ := exists_good_outcome hp0 hpsum hzero hFsum
  -- the operator of this outcome, with the right norm
  set c : ℝ := Real.sqrt (K / p l) with hc
  have hcc : c * c = K / p l := Real.mul_self_sqrt (by positivity)
  set E₀ : Matrix (Fin (dIn ^ n)) (Fin K) ℂ := (c : ℂ) • (coefficientMatrix (χ l))ᵀ with hE₀
  have hnorm : (E₀ᴴ * E₀).trace.re = K := by
    have h : (E₀ᴴ * E₀).trace = ((c * c * p l : ℝ) : ℂ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hp]
      simp only [normSq]
      rw [sum_finProd, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hentry : E₀ i k = (c : ℂ) * χ l (finProdFinEquiv (k, i)) := rfl
      rw [hentry, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.mul_conj]
      ring
    rw [h, Complex.ofReal_re, hcc]
    field_simp
  have hgood : 1 - ε ≤ ((K : ℝ) ^ 2)⁻¹ * ∑ j, Complex.normSq ((𝒮 l).kraus j * E₀).trace := by
    have hscale : ∀ j, Complex.normSq ((𝒮 l).kraus j * E₀).trace =
        K / p l * Complex.normSq ((𝒮 l).kraus j * (coefficientMatrix (χ l))ᵀ).trace := by
      intro j
      rw [hE₀, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal, hcc]
    simp only [hscale, ← Finset.mul_sum]
    have hvalue' : ((K : ℝ) ^ 2)⁻¹ * (K / p l *
        ∑ j, Complex.normSq ((𝒮 l).kraus j * (coefficientMatrix (χ l))ᵀ).trace) = F l / p l := by
      simp only [hF]
      field_simp
    rw [hvalue', le_div_iff₀ hpl]
    exact hFl
  obtain ⟨ℰ, hℰ⟩ := exists_encoder hK (𝒮 l) E₀ hε hε1 hnorm hgood
  obtain ⟨K', V, hKK', hV, hfidelity⟩ := exists_good_subspace ((𝒮 l).comp ℰ)
    (by positivity : 0 < 4 * Real.sqrt ε) hℰ
  refine ⟨K', hKK', isCodeFor_of_subspace (by omega) ℰ (ℬ l) hV fun x hx => ?_⟩
  have h := hfidelity x hx
  rw [show 2 * (4 * Real.sqrt ε) = 8 * Real.sqrt ε by ring] at h
  exact h

/-! ## The rate -/

/-- Every rate below the coherent information of an input for `l` uses is achievable. -/
theorem isAchievable_of_coherentInfo {dIn dOut l r : ℕ} (hl : 0 < l) (𝒩 : QuantumChannel dIn dOut)
    {ψ : Fin (r * dIn ^ l) → ℂ} (hψ : IsUnitVec ψ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : l * R < coherentInfo (referenceOutput (𝒩.tensorPow l) ψ)) : IsAchievable 𝒩 R := by
  classical
  have hdIn : 0 < dIn := by
    rcases Nat.eq_zero_or_pos dIn with h | h
    · subst h
      have hempty : IsEmpty (Fin (r * 0 ^ l)) := by
        rw [zero_pow hl.ne', mul_zero]
        exact Fin.isEmpty
      have h0 : normSq ψ = 0 := Finset.sum_of_isEmpty _
      have h1 : normSq ψ = 1 := hψ
      linarith
    · exact h
  set G := referenceOutput (𝒩.tensorPow l) ψ with hG
  have hdensity : IsDensityMatrix G := referenceOutput_isDensityMatrix _ hψ
  obtain ⟨R', hR', hR'I⟩ := exists_between hR
  obtain ⟨R'', hR'', hR''I⟩ := exists_between hR'I
  have hinstrument : IsInstrument fun _ : Fin 1 => (1 : Mat r) := by
    unfold IsInstrument
    rw [Fin.sum_univ_one, Matrix.conjTranspose_one, Matrix.one_mul]
  have hinfo : instrumentInfo G (fun _ : Fin 1 => (1 : Mat r)) = coherentInfo G := by
    rw [instrumentInfo, Fin.sum_univ_one, localFilter, QuantumChannel.kronRect_one, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  have hlR : 0 ≤ l * R := mul_nonneg (Nat.cast_nonneg l) hR0
  have hrate := isOneWayRate_of_instrument hdensity hinstrument (R := R'') (by linarith) (by rw [hinfo]; exact hR''I)
  intro ε hε
  set ε₀ : ℝ := min 1 ((ε / 8) ^ 2) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min one_pos (by positivity)
  have hroot : 8 * Real.sqrt ε₀ ≤ ε := by
    have h : Real.sqrt ε₀ ≤ ε / 8 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact min_le_right _ _
    linarith
  refine eventually_of_blocks (Q := fun m K => IsCode (𝒩.tensorPow l) m K ε) hl hR0 hR'
    (fun m s K h => (h.of_blocks).add hdIn s) ?_
  have hlarge : ∀ᶠ m : ℕ in atTop, 1 ≤ m * (R'' - R') :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hR'')).eventually_ge_atTop _
  filter_upwards [hrate ε₀ hε₀pos, hlarge] with m hm hm1
  obtain ⟨K, hK, hprotocol⟩ := hm
  have hKpos : 0 < K := by
    have h : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
    exact_mod_cast h
  obtain ⟨K', hKK', ℰ, 𝒟, hcode⟩ := isCode_of_protocol hKpos (𝒩.tensorPow l) hψ hε₀pos (min_le_left _ _) hprotocol
  refine ⟨K', ?_, ℰ, 𝒟, fun x hx => le_trans (by linarith) (hcode x hx)⟩
  have hhalf : (2 : ℝ) * 2 ^ ((m : ℝ) * R') ≤ 2 ^ ((m : ℝ) * R'') := by
    calc (2 : ℝ) * 2 ^ ((m : ℝ) * R') = 2 ^ (1 + (m : ℝ) * R') := by
          rw [Real.rpow_add two_pos, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
  have hcast : (K : ℝ) ≤ 2 * K' := by exact_mod_cast hKK'
  linarith

/-- **The direct part of the coding theorem.** One input for `l` uses with coherent information `I` gives the rate
`I / l`. -/
theorem le_quantumCapacity_of_coherentInfo {dIn dOut l r : ℕ} (hl : 0 < l) (𝒩 : QuantumChannel dIn dOut)
    {ψ : Fin (r * dIn ^ l) → ℂ} (hψ : IsUnitVec ψ) :
    ENNReal.ofReal (coherentInfo (referenceOutput (𝒩.tensorPow l) ψ) / l) ≤ quantumCapacity 𝒩 := by
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  by_contra hlt
  obtain ⟨c, hc, hc'⟩ := exists_between (not_le.mp hlt)
  have hctop : c ≠ ⊤ := (hc'.trans ENNReal.ofReal_lt_top).ne
  have hcR : c.toReal < coherentInfo (referenceOutput (𝒩.tensorPow l) ψ) / l := by
    by_contra h
    exact absurd hc' (not_lt.mpr ((ENNReal.ofReal_le_ofReal (not_lt.mp h)).trans
      (ENNReal.ofReal_toReal hctop).le))
  rw [lt_div_iff₀ hl'] at hcR
  have hrate := isAchievable_of_coherentInfo hl 𝒩 hψ ENNReal.toReal_nonneg (by linarith : l * c.toReal < _)
  have hle : ENNReal.ofReal c.toReal ≤ quantumCapacity 𝒩 := le_iSup₂_of_le c.toReal hrate le_rfl
  rw [ENNReal.ofReal_toReal hctop] at hle
  exact absurd hc (not_lt.mpr hle)

/-- One input with positive coherent information gives positive capacity. -/
theorem quantumCapacity_pos_of_coherentInfo_pos {dIn dOut l r : ℕ} (hl : 0 < l) (𝒩 : QuantumChannel dIn dOut)
    {ψ : Fin (r * dIn ^ l) → ℂ} (hψ : IsUnitVec ψ)
    (hpos : 0 < coherentInfo (referenceOutput (𝒩.tensorPow l) ψ)) : 0 < quantumCapacity 𝒩 :=
  (ENNReal.ofReal_pos.mpr (div_pos hpos (Nat.cast_pos.mpr hl))).trans_le
    (le_quantumCapacity_of_coherentInfo hl 𝒩 hψ)

end DepolarizingCriterion
