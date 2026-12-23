-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.Filters
public import DepolarizingCriterion.Capacity.InputPreparation
public import DepolarizingCriterion.Capacity.QubitCode

/-!
# One-way protocols after a first step

Alice may measure first and Bob may first apply a channel that depends on her outcome. So a one-way protocol
for the state after this step is a one-way protocol for the state before it. This covers a measurement on every
copy, a choice of bases, another grouping of the copies, and copies that nobody uses.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace DepolarizingCriterion

/-! ## Channels from families of Kraus operators -/

/-- A family of Kraus operators over any finite type is a channel. -/
theorem exists_channel_of_family {b b' : ℕ} {J : Type*} [Fintype J] (D : J → Matrix (Fin b') (Fin b) ℂ)
    (hD : ∑ j, (D j)ᴴ * D j = 1) :
    ∃ 𝒯 : QuantumChannel b b', ∀ p q x y, unitEntry 𝒯 p q x y = ∑ j, D j x p * star (D j y q) := by
  classical
  refine ⟨⟨Fintype.card J, fun k => D ((Fintype.equivFin J).symm k), ?_⟩, fun p q x y => ?_⟩
  · rw [(Fintype.equivFin J).symm.sum_comp fun j => (D j)ᴴ * D j, hD]
  · exact (Fintype.equivFin J).symm.sum_comp fun j => D j x p * star (D j y q)

theorem unitEntry_id {r : ℕ} (i j p q : Fin r) :
    unitEntry (QuantumChannel.id r) i j p q = (if p = i then 1 else 0) * (if q = j then 1 else 0) := by
  change ∑ _k : Fin 1, (1 : Mat r) p i * star ((1 : Mat r) q j) = _
  rw [Fin.sum_univ_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem kronRect_finProd {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (i : Fin m₁) (j : Fin m₂) (k : Fin n₁) (l : Fin n₂) :
    kronRect A B (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l)) = A i k * B j l := by
  simp only [kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply]

theorem sum_finProd {M : Type*} [AddCommMonoid M] {a b : ℕ} (f : Fin (a * b) → M) :
    ∑ p, f p = ∑ i, ∑ j, f (finProdFinEquiv (i, j)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

/-- The channel `id ⊗ 𝒯` in Kraus operators. -/
theorem idTensor_apply_eq {r b b' : ℕ} (𝒯 : QuantumChannel b b') (X : Mat (r * b)) :
    ((QuantumChannel.id r).tensor 𝒯).apply X =
      ∑ k, kronRect (1 : Mat r) (𝒯.kraus k) * X * (kronRect (1 : Mat r) (𝒯.kraus k))ᴴ := by
  change ∑ k : Fin (1 * 𝒯.numKraus), kronRect (1 : Mat r) (𝒯.kraus (finProdFinEquiv.symm k).2) * X *
    (kronRect (1 : Mat r) (𝒯.kraus (finProdFinEquiv.symm k).2))ᴴ = _
  rw [sum_finProd, Fin.sum_univ_one]
  simp only [Equiv.symm_apply_apply]

/-- The entries of `(id ⊗ 𝒯)(G)`. -/
theorem idTensor_apply {r b b' : ℕ} (𝒯 : QuantumChannel b b') (G : Mat (r * b)) (i j : Fin r) (x y : Fin b') :
    ((QuantumChannel.id r).tensor 𝒯).apply G (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) =
      ∑ p, ∑ q, G (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q)) * unitEntry 𝒯 p q x y := by
  rw [apply_eq_sum_unitEntry, sum_finProd, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_finProd, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [unitEntry_tensor, unitEntry_id, ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [unitEntry_tensor, unitEntry_id, ite_eq_right (Ne.symm hj'), mul_zero, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [sum_finProd]
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun q _ => ?_
    rw [unitEntry_tensor, unitEntry_id, ite_eq_right (Ne.symm hi'), zero_mul, zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem localFilter_idTensor {r a b b' : ℕ} (A : Matrix (Fin r) (Fin a) ℂ) (𝒯 : QuantumChannel b b')
    (X : Mat (a * b)) : localFilter A (((QuantumChannel.id a).tensor 𝒯).apply X) =
      ((QuantumChannel.id r).tensor 𝒯).apply (localFilter A X) := by
  rw [idTensor_apply_eq, idTensor_apply_eq]
  unfold localFilter
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : kronRect A (1 : Mat b') * kronRect (1 : Mat a) (𝒯.kraus k) =
      kronRect (1 : Mat r) (𝒯.kraus k) * kronRect A (1 : Mat b) := by
    rw [QuantumChannel.kronRect_mul, QuantumChannel.kronRect_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  calc _ = (kronRect A (1 : Mat b') * kronRect (1 : Mat a) (𝒯.kraus k)) * X *
        (kronRect A (1 : Mat b') * kronRect (1 : Mat a) (𝒯.kraus k))ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [h]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem unitEntry_comp {a b c : ℕ} (𝒯₂ : QuantumChannel b c) (𝒯₁ : QuantumChannel a b) (i j : Fin a)
    (x y : Fin c) :
    unitEntry (𝒯₂.comp 𝒯₁) i j x y = ∑ p, ∑ q, unitEntry 𝒯₁ i j p q * unitEntry 𝒯₂ p q x y := by
  rw [unitEntry_eq_apply, apply_comp_eq, apply_eq_sum_unitEntry]
  simp only [unitEntry_eq_apply 𝒯₁]

theorem idTensor_comp {r a b c : ℕ} (𝒯₂ : QuantumChannel b c) (𝒯₁ : QuantumChannel a b) (X : Mat (r * a)) :
    ((QuantumChannel.id r).tensor 𝒯₂).apply (((QuantumChannel.id r).tensor 𝒯₁).apply X) =
      ((QuantumChannel.id r).tensor (𝒯₂.comp 𝒯₁)).apply X := by
  ext s t
  obtain ⟨⟨i, x⟩, rfl⟩ := finProdFinEquiv.surjective s
  obtain ⟨⟨j, y⟩, rfl⟩ := finProdFinEquiv.surjective t
  simp only [idTensor_apply, unitEntry_comp, Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ p, ∑ p', ∑ q', ∑ q, X (finProdFinEquiv (i, p')) (finProdFinEquiv (j, q')) *
        unitEntry 𝒯₁ p' q' p q * unitEntry 𝒯₂ p q x y := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p' _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => ?_
        ring

/-! ## Protocols for one state -/

/-- A one-way protocol for the state `Ω` with error at most `ε`: Alice measures, Bob applies a channel that may
depend on her outcome, and the average fidelity with the maximally entangled state is at least `1 - ε`. -/
def IsProtocolFor {a b : ℕ} (Ω : Mat (a * b)) (K : ℕ) (ε : ℝ) : Prop :=
  ∃ (L : ℕ) (A : Fin L → Matrix (Fin K) (Fin a) ℂ) (ℬ : Fin L → QuantumChannel b K),
    IsInstrument A ∧
      1 - ε ≤ (innerC (maxEntangled K)
        ((∑ l, ((QuantumChannel.id K).tensor (ℬ l)).apply (localFilter (A l) Ω)) *ᵥ maxEntangled K)).re

/-- The outcomes of Alice may be any finite type. -/
theorem isProtocolFor_of_fintype {a b K : ℕ} {Ω : Mat (a * b)} {ε : ℝ} {O : Type*} [Fintype O]
    (A : O → Matrix (Fin K) (Fin a) ℂ) (ℬ : O → QuantumChannel b K) (hA : ∑ o, (A o)ᴴ * A o = 1)
    (h : 1 - ε ≤ (innerC (maxEntangled K)
      ((∑ o, ((QuantumChannel.id K).tensor (ℬ o)).apply (localFilter (A o) Ω)) *ᵥ maxEntangled K)).re) :
    IsProtocolFor Ω K ε := by
  classical
  let e := (Fintype.equivFin O).symm
  refine ⟨Fintype.card O, fun l => A (e l), fun l => ℬ (e l), ?_, ?_⟩
  · unfold IsInstrument
    rw [e.sum_comp fun o => (A o)ᴴ * A o, hA]
  · rwa [e.sum_comp fun o => ((QuantumChannel.id K).tensor (ℬ o)).apply (localFilter (A o) Ω)]

/-- **A first step.** Alice applies the instrument `C` and tells Bob the outcome `o`, Bob applies `𝒞 o`. A
protocol for the state `Ω'` after this step gives a protocol for `Ω`. -/
theorem IsProtocolFor.of_first_step {a b a' b' K : ℕ} {Ω : Mat (a * b)} {Ω' : Mat (a' * b')} {ε : ℝ}
    {O : Type*} [Fintype O] (C : O → Matrix (Fin a') (Fin a) ℂ) (𝒞 : O → QuantumChannel b b')
    (hC : ∑ o, (C o)ᴴ * C o = 1)
    (hΩ : ∀ i j x y, Ω' (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) =
      ∑ o, ∑ p, ∑ q, localFilter (C o) Ω (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q)) *
        unitEntry (𝒞 o) p q x y)
    (h : IsProtocolFor Ω' K ε) : IsProtocolFor Ω K ε := by
  classical
  obtain ⟨L, A, ℬ, hA, hvalue⟩ := h
  have hstate : Ω' = ∑ o, ((QuantumChannel.id a').tensor (𝒞 o)).apply (localFilter (C o) Ω) := by
    ext s t
    obtain ⟨⟨i, x⟩, rfl⟩ := finProdFinEquiv.surjective s
    obtain ⟨⟨j, y⟩, rfl⟩ := finProdFinEquiv.surjective t
    rw [hΩ, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun o _ => (idTensor_apply _ _ _ _ _ _).symm
  refine isProtocolFor_of_fintype (O := Fin L × O) (fun s => A s.1 * C s.2) (fun s => (ℬ s.1).comp (𝒞 s.2)) ?_ ?_
  · rw [Fintype.sum_prod_type_right, ← hC]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [Matrix.conjTranspose_mul]
    calc ∑ l, (C o)ᴴ * (A l)ᴴ * (A l * C o) = (C o)ᴴ * (∑ l, (A l)ᴴ * A l) * C o := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by simp only [Matrix.mul_assoc]
      _ = _ := by
          have hone : ∑ l, (A l)ᴴ * A l = 1 := hA
          rw [hone, Matrix.mul_one]
  · refine hvalue.trans (le_of_eq ?_)
    congr 4
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsplit : localFilter (A l) Ω' =
        ∑ o, ((QuantumChannel.id K).tensor (𝒞 o)).apply (localFilter (A l * C o) Ω) := by
      rw [hstate]
      calc localFilter (A l) (∑ o, ((QuantumChannel.id a').tensor (𝒞 o)).apply (localFilter (C o) Ω)) =
            ∑ o, localFilter (A l) (((QuantumChannel.id a').tensor (𝒞 o)).apply (localFilter (C o) Ω)) := by
            unfold localFilter
            rw [Matrix.mul_sum, Matrix.sum_mul]
        _ = _ := by
            refine Finset.sum_congr rfl fun o _ => ?_
            rw [localFilter_idTensor, localFilter_mul]
    rw [hsplit]
    calc ((QuantumChannel.id K).tensor (ℬ l)).apply
          (∑ o, ((QuantumChannel.id K).tensor (𝒞 o)).apply (localFilter (A l * C o) Ω)) =
          ∑ o, ((QuantumChannel.id K).tensor (ℬ l)).apply
            (((QuantumChannel.id K).tensor (𝒞 o)).apply (localFilter (A l * C o) Ω)) := by
          unfold QuantumChannel.apply
          simp only [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun o _ => idTensor_comp _ _ _

/-! ## Names, spare copies, and one step on every copy -/

theorem unitEntry_ofNames {b b' : ℕ} (f : Fin b' ≃ Fin b) :
    ∃ 𝒯 : QuantumChannel b b', ∀ p q x y,
      unitEntry 𝒯 p q x y = (if p = f x then 1 else 0) * (if q = f y then 1 else 0) := by
  classical
  obtain ⟨𝒯, h⟩ := exists_channel_of_family (J := Unit)
    (fun _ => (Matrix.of fun x p => if p = f x then 1 else 0 : Matrix (Fin b') (Fin b) ℂ)) (by
      rw [Fintype.sum_unique]
      ext p q
      rw [Matrix.mul_apply, Finset.sum_eq_single (f.symm p)]
      · simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.apply_symm_apply, ite_true, star_one,
          one_mul, Matrix.one_apply]
        simp only [eq_comm]
      · intro x _ hx
        have hne : p ≠ f x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ite_eq_right hne, star_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h)
  refine ⟨𝒯, fun p q x y => ?_⟩
  rw [h, Fintype.sum_unique]
  simp only [Matrix.of_apply]
  split_ifs <;> simp

/-- The names of the basis vectors do not matter. -/
theorem IsProtocolFor.of_names {a b a' b' K : ℕ} {Ω : Mat (a * b)} {Ω' : Mat (a' * b')} {ε : ℝ}
    (e : Fin a' ≃ Fin a) (f : Fin b' ≃ Fin b)
    (hΩ : ∀ i j x y, Ω' (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) =
      Ω (finProdFinEquiv (e i, f x)) (finProdFinEquiv (e j, f y)))
    (h : IsProtocolFor Ω' K ε) : IsProtocolFor Ω K ε := by
  classical
  obtain ⟨𝒯, h𝒯⟩ := unitEntry_ofNames f
  refine IsProtocolFor.of_first_step (O := Unit) (fun _ => Matrix.of fun i α => if α = e i then 1 else 0)
    (fun _ => 𝒯) ?_ (fun i j x y => ?_) h
  · rw [Fintype.sum_unique]
    ext p q
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm p)]
    · simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.apply_symm_apply, ite_true, star_one,
        one_mul, Matrix.one_apply]
      simp only [eq_comm]
    · intro x _ hx
      have hne : p ≠ e x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ite_eq_right hne, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Fintype.sum_unique, hΩ]
    simp only [h𝒯, localFilter_apply, Matrix.of_apply]
    simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]

theorem IsOneWayProtocol.of_blocks {a b l m K : ℕ} {ω : Mat (a * b)} {ε : ℝ}
    (h : IsOneWayProtocol (statePow ω l) m K ε) : IsOneWayProtocol ω (l * m) K ε :=
  IsProtocolFor.of_names (Ω' := statePow (statePow ω l) m) (wordBlock a l m) (wordBlock b l m)
    (fun i j x y => (statePow_wordBlock ω l m i j x y).symm) h

private theorem sum_indicator {m n : ℕ} (p q : Fin m) (p' q' : Fin n) :
    ∑ t, ∑ x, (if p = x ∧ p' = t then (1 : ℂ) else 0) * (if q = x ∧ q' = t then 1 else 0) =
      if p = q ∧ p' = q' then 1 else 0 := by
  rw [Finset.sum_eq_single p', Finset.sum_eq_single p]
  · simp only [and_self, ite_true, one_mul]
    simp only [eq_comm]
  · intro x _ hx
    rw [ite_eq_right (fun h => hx h.1.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro t _ ht
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right (fun h => ht h.2.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A word of `n` letters and one more letter. -/
def wordSnoc (d n : ℕ) : Fin (d ^ n) × Fin d ≃ Fin (d ^ (n + 1)) := finProdFinEquiv

theorem finPowEquiv_wordSnoc_castSucc (d n : ℕ) (x : Fin (d ^ n)) (t : Fin d) (s : Fin n) :
    finPowEquiv d (n + 1) (wordSnoc d n (x, t)) s.castSucc = finPowEquiv d n x s := by
  refine (finPowEquiv_succ_castSucc d n (finProdFinEquiv (x, t)) s).trans ?_
  rw [Equiv.symm_apply_apply]

theorem finPowEquiv_wordSnoc_last (d n : ℕ) (x : Fin (d ^ n)) (t : Fin d) :
    finPowEquiv d (n + 1) (wordSnoc d n (x, t)) (Fin.last n) = t := by
  refine (finPowEquiv_succ_last d n (finProdFinEquiv (x, t))).trans ?_
  rw [Equiv.symm_apply_apply]

theorem statePow_succ_apply {a b : ℕ} (ω : Mat (a * b)) (n : ℕ) (i j : Fin (a ^ n)) (o o' : Fin a)
    (x y : Fin (b ^ n)) (t t' : Fin b) :
    statePow ω (n + 1) (finProdFinEquiv (wordSnoc a n (i, o), wordSnoc b n (x, t)))
        (finProdFinEquiv (wordSnoc a n (j, o'), wordSnoc b n (y, t'))) =
      statePow ω n (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) *
        ω (finProdFinEquiv (o, t)) (finProdFinEquiv (o', t')) := by
  simp only [statePow, Matrix.of_apply, pairDigit_finProd]
  rw [Fin.prod_univ_castSucc]
  simp only [finPowEquiv_wordSnoc_castSucc, finPowEquiv_wordSnoc_last]

/-- The channel that forgets the last letter. -/
theorem exists_discard (b n : ℕ) : ∃ 𝒯 : QuantumChannel (b ^ (n + 1)) (b ^ n),
    ∀ (F : Fin (b ^ (n + 1)) → Fin (b ^ (n + 1)) → ℂ) (x y : Fin (b ^ n)),
      ∑ p, ∑ q, F p q * unitEntry 𝒯 p q x y = ∑ t, F (wordSnoc b n (x, t)) (wordSnoc b n (y, t)) := by
  classical
  obtain ⟨𝒯, h𝒯⟩ := exists_channel_of_family (J := Fin b)
    (fun t => (Matrix.of fun x p => if p = wordSnoc b n (x, t) then 1 else 0 :
      Matrix (Fin (b ^ n)) (Fin (b ^ (n + 1))) ℂ)) (by
      ext p q
      obtain ⟨⟨p, p'⟩, rfl⟩ := (wordSnoc b n).surjective p
      obtain ⟨⟨q, q'⟩, rfl⟩ := (wordSnoc b n).surjective q
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Matrix.one_apply, apply_ite star, star_one, star_zero]
      exact sum_indicator p q p' q')
  refine ⟨𝒯, fun F x y => ?_⟩
  simp only [h𝒯, Matrix.of_apply, apply_ite star, star_one, star_zero, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (wordSnoc b n (x, t)), Finset.sum_eq_single (wordSnoc b n (y, t))]
  · simp only [ite_true, mul_one]
  · intro q _ hq
    rw [ite_eq_right hq, mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right hp, zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A copy that nobody uses. -/
theorem IsOneWayProtocol.succ {a b n K : ℕ} {ω : Mat (a * b)} (hω : ω.trace = 1) {ε : ℝ}
    (h : IsOneWayProtocol ω n K ε) : IsOneWayProtocol ω (n + 1) K ε := by
  classical
  obtain ⟨𝒯, hdiscard⟩ := exists_discard b n
  refine IsProtocolFor.of_first_step (Ω' := statePow ω n) (O := Fin a)
    (fun o => (Matrix.of fun i α => if α = wordSnoc a n (i, o) then 1 else 0 :
      Matrix (Fin (a ^ n)) (Fin (a ^ (n + 1))) ℂ)) (fun _ => 𝒯) ?_ (fun i j x y => ?_) h
  · ext p q
    obtain ⟨⟨p, p'⟩, rfl⟩ := (wordSnoc a n).surjective p
    obtain ⟨⟨q, q'⟩, rfl⟩ := (wordSnoc a n).surjective q
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, apply_ite star, star_one, star_zero]
    refine (sum_indicator p q p' q').trans ?_
    have h : (1 : Mat (a ^ (n + 1))) (wordSnoc a n (p, p')) (wordSnoc a n (q, q')) =
        if p = q ∧ p' = q' then 1 else 0 := by
      simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    exact h.symm
  · have hfilter : ∀ (o : Fin a) (p q : Fin (b ^ (n + 1))), localFilter
        (Matrix.of fun i α => if α = wordSnoc a n (i, o) then 1 else 0 :
          Matrix (Fin (a ^ n)) (Fin (a ^ (n + 1))) ℂ) (statePow ω (n + 1)) (finProdFinEquiv (i, p))
          (finProdFinEquiv (j, q)) =
        statePow ω (n + 1) (finProdFinEquiv (wordSnoc a n (i, o), p))
          (finProdFinEquiv (wordSnoc a n (j, o), q)) := by
      intro o p q
      refine (localFilter_apply _ _ _ _ _ _).trans ?_
      simp only [Matrix.of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single (wordSnoc a n (i, o)),
        Finset.sum_eq_single (wordSnoc a n (j, o))]
      · simp only [ite_true]
      · intro β _ hβ
        simp only [ite_eq_right hβ]
      · intro h
        exact absurd (Finset.mem_univ _) h
      · intro β _ hβ
        refine Finset.sum_eq_zero fun γ _ => ?_
        simp only [ite_eq_right hβ, ite_self]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hentry : ∀ o t, statePow ω (n + 1)
        (finProdFinEquiv ((wordSnoc a n (i, o)), (wordSnoc b n (x, t))))
        (finProdFinEquiv ((wordSnoc a n (j, o)), (wordSnoc b n (y, t)))) =
        statePow ω n (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) *
          ω (finProdFinEquiv (o, t)) (finProdFinEquiv (o, t)) := fun o t =>
      statePow_succ_apply ω n i j o o x y t t
    have htrace : ∑ o, ∑ t, ω (finProdFinEquiv (o, t)) (finProdFinEquiv (o, t)) = 1 := by
      rw [← hω, Matrix.trace, sum_finProd]
      rfl
    calc statePow ω n (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y))
        = ∑ o, ∑ t, statePow ω n (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) *
            ω (finProdFinEquiv (o, t)) (finProdFinEquiv (o, t)) := by
          simp only [← Finset.mul_sum]
          rw [htrace, mul_one]
      _ = _ := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [Finset.sum_congr rfl fun t _ => (hentry o t).symm]
          refine (hdiscard (fun p q => statePow ω (n + 1)
            (finProdFinEquiv (wordSnoc a n (i, o), p))
            (finProdFinEquiv (wordSnoc a n (j, o), q))) x y).symm.trans ?_
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [← hfilter]

theorem IsOneWayProtocol.add {a b n K : ℕ} {ω : Mat (a * b)} (hω : ω.trace = 1) {ε : ℝ}
    (h : IsOneWayProtocol ω n K ε) (s : ℕ) : IsOneWayProtocol ω (n + s) K ε := by
  induction s with
  | zero => exact h
  | succ s ih => exact ih.succ hω

/-- The product of matrices that depend on the site, in the word basis. -/
def siteProduct {r a n : ℕ} (K : Fin n → Matrix (Fin r) (Fin a) ℂ) : Matrix (Fin (r ^ n)) (Fin (a ^ n)) ℂ :=
  Matrix.of fun β α => ∏ s, K s (finPowEquiv r n β s) (finPowEquiv a n α s)

theorem siteProduct_conjTranspose_mul {r a n : ℕ} (K : Fin n → Matrix (Fin r) (Fin a) ℂ) (α β : Fin (a ^ n)) :
    ((siteProduct K)ᴴ * siteProduct K) α β =
      ∏ s, ((K s)ᴴ * K s) (finPowEquiv a n α s) (finPowEquiv a n β s) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, siteProduct, Matrix.of_apply]
  rw [Fintype.prod_sum, ← (finPowEquiv r n).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_prod, ← Finset.prod_mul_distrib]

theorem prod_one_apply {a n : ℕ} (α β : Fin (a ^ n)) :
    ∏ s, (1 : Mat a) (finPowEquiv a n α s) (finPowEquiv a n β s) = (1 : Mat (a ^ n)) α β := by
  simp only [Matrix.one_apply]
  rw [Finset.prod_boole]
  have h : (∀ s ∈ Finset.univ, finPowEquiv a n α s = finPowEquiv a n β s) ↔ α = β :=
    ⟨fun h => (finPowEquiv a n).injective (funext fun s => h s (Finset.mem_univ s)), fun h s _ => by rw [h]⟩
  simp only [h]

theorem localFilter_siteProduct {r a b n : ℕ} (K : Fin n → Matrix (Fin r) (Fin a) ℂ) (ω : Mat (a * b))
    (i j : Fin (r ^ n)) (x y : Fin (b ^ n)) :
    localFilter (siteProduct K) (statePow ω n) (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) =
      ∏ s, localFilter (K s) ω (finProdFinEquiv (finPowEquiv r n i s, finPowEquiv b n x s))
        (finProdFinEquiv (finPowEquiv r n j s, finPowEquiv b n y s)) := by
  simp only [localFilter_apply, Fintype.prod_sum]
  rw [← (finPowEquiv a n).sum_comp]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← (finPowEquiv a n).sum_comp]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [siteProduct, statePow, Matrix.of_apply, pairDigit_finProd]
  rw [star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-- One step on every copy: Alice measures each copy with `C`, and Bob applies the isometry `V o`. -/
theorem IsOneWayProtocol.of_each_copy {a b a' b' L n K : ℕ} {ω : Mat (a * b)} {ω' : Mat (a' * b')} {ε : ℝ}
    {C : Fin L → Matrix (Fin a') (Fin a) ℂ} (hC : IsInstrument C) {V : Fin L → Matrix (Fin b') (Fin b) ℂ}
    (hV : ∀ o, (V o)ᴴ * V o = 1)
    (hω : ∀ i j x y, ω' (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) =
      ∑ o, ∑ p, ∑ q, localFilter (C o) ω (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q)) *
        (V o x p * star (V o y q)))
    (h : IsOneWayProtocol ω' n K ε) : IsOneWayProtocol ω n K ε := by
  classical
  have hchannel : ∀ o : Fin n → Fin L, ∃ 𝒯 : QuantumChannel (b ^ n) (b' ^ n), ∀ p q x y,
      unitEntry 𝒯 p q x y = siteProduct (fun s => V (o s)) x p * star (siteProduct (fun s => V (o s)) y q) := by
    intro o
    obtain ⟨𝒯, h𝒯⟩ := exists_channel_of_family (J := Unit) (fun _ => siteProduct fun s => V (o s)) (by
      rw [Fintype.sum_unique]
      ext p q
      rw [siteProduct_conjTranspose_mul]
      simp only [hV]
      exact prod_one_apply p q)
    exact ⟨𝒯, fun p q x y => by rw [h𝒯, Fintype.sum_unique]⟩
  choose 𝒞 h𝒞 using hchannel
  refine IsProtocolFor.of_first_step (Ω' := statePow ω' n) (O := Fin n → Fin L)
    (fun o => siteProduct fun s => C (o s)) 𝒞 ?_ (fun i j x y => ?_) h
  · ext p q
    simp only [Matrix.sum_apply, siteProduct_conjTranspose_mul]
    rw [← prod_one_apply]
    have hone : (1 : Mat a) = ∑ o, (C o)ᴴ * C o := hC.symm
    rw [hone]
    simp only [Matrix.sum_apply]
    rw [Fintype.prod_sum]
  · simp only [statePow, Matrix.of_apply, pairDigit_finProd, hω, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← (finPowEquiv b n).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← (finPowEquiv b n).sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hfilter := localFilter_siteProduct (fun s => C (o s)) ω i j p q
    simp only [statePow] at hfilter
    rw [hfilter, h𝒞]
    simp only [siteProduct, Matrix.of_apply]
    rw [star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-! ## The fidelity in amplitudes -/

theorem innerC_maxEntangled_mulVec {K : ℕ} (M : Mat (K * K)) :
    innerC (maxEntangled K) (M *ᵥ maxEntangled K) =
      (K : ℂ)⁻¹ * ∑ k, ∑ k', M (finProdFinEquiv (k, k)) (finProdFinEquiv (k', k')) := by
  have hc : (((Real.sqrt K)⁻¹ : ℝ) : ℂ) * (((Real.sqrt K)⁻¹ : ℝ) : ℂ) = (K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]
    push_cast
    rfl
  have hentry : ∀ i j : Fin K, maxEntangled K (finProdFinEquiv (i, j)) =
      if i = j then (((Real.sqrt K)⁻¹ : ℝ) : ℂ) else 0 := by
    intro i j
    simp only [maxEntangled, Equiv.symm_apply_apply]
  have hrow : ∀ p, (M *ᵥ maxEntangled K) p =
      ∑ k', M p (finProdFinEquiv (k', k')) * (((Real.sqrt K)⁻¹ : ℝ) : ℂ) := by
    intro p
    rw [Matrix.mulVec, dotProduct, sum_finProd]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_eq_single k']
    · rw [hentry, ite_eq_left rfl]
    · intro l _ hl
      rw [hentry, ite_eq_right (Ne.symm hl), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  unfold innerC
  rw [sum_finProd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [hentry, ite_eq_left rfl, hrow, Finset.mul_sum, Finset.mul_sum, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [← hc]
    ring
  · intro l _ hl
    rw [hentry, ite_eq_right (Ne.symm hl), star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A protocol from the amplitudes of the state. Alice applies `A o`, Bob the Kraus operators `D o j`. -/
theorem isProtocolFor_of_amplitude {a b K : ℕ} {E O J : Type*} [Fintype E] [Fintype O] [Fintype J]
    {Ω : Mat (a * b)} {ε : ℝ} (φ : Fin a → Fin b → E → ℂ)
    (hΩ : ∀ i j x y, Ω (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) = ∑ e, φ i x e * star (φ j y e))
    (A : O → Matrix (Fin K) (Fin a) ℂ) (D : O → J → Matrix (Fin K) (Fin b) ℂ)
    (hA : ∑ o, (A o)ᴴ * A o = 1) (hD : ∀ o, ∑ j, (D o j)ᴴ * D o j = 1)
    (h : 1 - ε ≤ ∑ o, (K : ℝ)⁻¹ * ∑ j, ∑ e,
      Complex.normSq (∑ k, ∑ y, D o j k y * ∑ α, A o k α * φ α y e)) :
    IsProtocolFor Ω K ε := by
  classical
  have hchannel := fun o => exists_channel_of_family (D o) (hD o)
  choose 𝒯 h𝒯 using hchannel
  refine isProtocolFor_of_fintype A 𝒯 hA (h.trans (le_of_eq ?_))
  set B : O → Fin K → Fin b → E → ℂ := fun o k y e => ∑ α, A o k α * φ α y e with hB
  have hfilter : ∀ o k k' p q, localFilter (A o) Ω (finProdFinEquiv (k, p)) (finProdFinEquiv (k', q)) =
      ∑ e, B o k p e * star (B o k' q e) := by
    intro o k k' p q
    rw [localFilter_apply]
    simp only [hΩ, Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ α, ∑ e, ∑ α', A o k α * (φ α p e * star (φ α' q e)) * star (A o k' α') :=
          Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ e, ∑ α, ∑ α', A o k α * (φ α p e * star (φ α' q e)) * star (A o k' α') := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hB]
          simp only [star_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
          rw [star_mul']
          ring
  have hsquare : ∀ o j e, ((Complex.normSq (∑ k, ∑ y, D o j k y * B o k y e) : ℝ) : ℂ) =
      ∑ k, ∑ k', ∑ p, ∑ q, B o k p e * star (B o k' q e) * (D o j k p * star (D o j k' q)) := by
    intro o j e
    rw [← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [star_mul']
    ring
  have hvalue : innerC (maxEntangled K) ((∑ o, ((QuantumChannel.id K).tensor (𝒯 o)).apply
      (localFilter (A o) Ω)) *ᵥ maxEntangled K) = ((∑ o, (K : ℝ)⁻¹ * ∑ j, ∑ e,
        Complex.normSq (∑ k, ∑ y, D o j k y * B o k y e) : ℝ) : ℂ) := by
    rw [innerC_maxEntangled_mulVec]
    push_cast
    simp only [hsquare, Matrix.sum_apply, idTensor_apply, hfilter, h𝒯]
    rw [← Finset.mul_sum]
    congr 1
    calc _ = ∑ k, ∑ o, ∑ k', ∑ p, ∑ q, (∑ e, B o k p e * star (B o k' q e)) *
          ∑ j, D o j k p * star (D o j k' q) := Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ o, ∑ k, ∑ k', ∑ p, ∑ q, (∑ e, B o k p e * star (B o k' q e)) *
          ∑ j, D o j k p * star (D o j k' q) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun o _ => ?_
          have hexpand : ∀ k k' p q, (∑ e, B o k p e * star (B o k' q e)) *
              ∑ j, D o j k p * star (D o j k' q) =
              ∑ je : J × E, B o k p je.2 * star (B o k' q je.2) * (D o je.1 k p * star (D o je.1 k' q)) := by
            intro k k' p q
            rw [Finset.sum_mul_sum, Fintype.sum_prod_type_right]
          have hright : ∑ j, ∑ e, ∑ k, ∑ k', ∑ p, ∑ q,
              B o k p e * star (B o k' q e) * (D o j k p * star (D o j k' q)) =
              ∑ je : J × E, ∑ k, ∑ k', ∑ p, ∑ q,
                B o k p je.2 * star (B o k' q je.2) * (D o je.1 k p * star (D o je.1 k' q)) := by
            rw [Fintype.sum_prod_type]
          rw [hright]
          simp only [hexpand]
          rw [Finset.sum_comm (s := (Finset.univ : Finset (J × E)))]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm (s := (Finset.univ : Finset (J × E)))]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [Finset.sum_comm (s := (Finset.univ : Finset (J × E)))]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm (s := (Finset.univ : Finset (J × E)))]
  rw [hvalue, Complex.ofReal_re]

end DepolarizingCriterion
