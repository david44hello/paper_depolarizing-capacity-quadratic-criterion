-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Foundations.PhaseCancellation

/-!
# Tensor powers of tensor powers

A tensor power of a tensor power of a channel is again a tensor power of the channel. In matrices the
two differ by the names of the basis vectors.
-/

@[expose] public section

open scoped Matrix

namespace DepolarizingCriterion

/-- Two channels that agree up to the names of the basis vectors of the input and of the output. -/
def SameUpToNames {a b a' b' : ℕ} (𝒜 : QuantumChannel a b) (ℬ : QuantumChannel a' b') : Prop :=
  ∃ (e : Fin a ≃ Fin a') (f : Fin b ≃ Fin b'), ∀ A : Mat a,
    ℬ.apply (Matrix.reindex e e A) = Matrix.reindex f f (𝒜.apply A)

/-- The entry `(b, b')` of the output for the matrix unit `(i, j)`. -/
def unitEntry {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (i j : Fin dIn) (b b' : Fin dOut) : ℂ :=
  ∑ k, 𝒯.kraus k b i * star (𝒯.kraus k b' j)

theorem apply_eq_sum_unitEntry {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (A : Mat dIn)
    (b b' : Fin dOut) : 𝒯.apply A b b' = ∑ i, ∑ j, A i j * unitEntry 𝒯 i j b b' := by
  have hkraus : ∀ k, (𝒯.kraus k * A * (𝒯.kraus k)ᴴ) b b' =
      ∑ i, ∑ j, A i j * (𝒯.kraus k b i * star (𝒯.kraus k b' j)) := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply]
    ring
  unfold QuantumChannel.apply unitEntry
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun k _ => hkraus k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

theorem unitEntry_tensor {a b a' b' : ℕ} (𝒜 : QuantumChannel a b) (ℬ : QuantumChannel a' b')
    (i j : Fin a) (i' j' : Fin a') (p q : Fin b) (p' q' : Fin b') :
    unitEntry (𝒜.tensor ℬ) (finProdFinEquiv (i, i')) (finProdFinEquiv (j, j'))
      (finProdFinEquiv (p, p')) (finProdFinEquiv (q, q')) =
      unitEntry 𝒜 i j p q * unitEntry ℬ i' j' p' q' := by
  unfold unitEntry
  change (∑ k : Fin (𝒜.numKraus * ℬ.numKraus),
    kronRect (𝒜.kraus (finProdFinEquiv.symm k).1) (ℬ.kraus (finProdFinEquiv.symm k).2)
      (finProdFinEquiv (p, p')) (finProdFinEquiv (i, i')) *
    star (kronRect (𝒜.kraus (finProdFinEquiv.symm k).1) (ℬ.kraus (finProdFinEquiv.symm k).2)
      (finProdFinEquiv (q, q')) (finProdFinEquiv (j, j')))) = _
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply,
    star_mul']
  ring

/-- The same relation, on the entries. -/
def SameEntries {a b a' b' : ℕ} (𝒜 : QuantumChannel a b) (ℬ : QuantumChannel a' b') : Prop :=
  ∃ (e : Fin a ≃ Fin a') (f : Fin b ≃ Fin b'), ∀ i j p q,
    unitEntry ℬ (e i) (e j) (f p) (f q) = unitEntry 𝒜 i j p q

theorem SameEntries.sameUpToNames {a b a' b' : ℕ} {𝒜 : QuantumChannel a b} {ℬ : QuantumChannel a' b'}
    (h : SameEntries 𝒜 ℬ) : SameUpToNames 𝒜 ℬ := by
  obtain ⟨e, f, hef⟩ := h
  refine ⟨e, f, fun A => ?_⟩
  ext p q
  obtain ⟨p, rfl⟩ := f.surjective p
  obtain ⟨q, rfl⟩ := f.surjective q
  rw [Matrix.reindex_apply f f, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, apply_eq_sum_unitEntry, apply_eq_sum_unitEntry, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hef, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

theorem SameEntries.refl {a b : ℕ} (𝒜 : QuantumChannel a b) : SameEntries 𝒜 𝒜 :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ _ => rfl⟩

theorem SameEntries.trans {a b a' b' a'' b'' : ℕ} {𝒜 : QuantumChannel a b} {ℬ : QuantumChannel a' b'}
    {𝒞 : QuantumChannel a'' b''} (h : SameEntries 𝒜 ℬ) (h' : SameEntries ℬ 𝒞) : SameEntries 𝒜 𝒞 := by
  obtain ⟨e, f, hef⟩ := h
  obtain ⟨e', f', hef'⟩ := h'
  refine ⟨e.trans e', f.trans f', fun i j p q => ?_⟩
  simp only [Equiv.trans_apply]
  rw [hef', hef]

/-- The equivalence of product indices that belongs to two equivalences of the factors. -/
def prodIndexCongr {a b a' b' : ℕ} (e : Fin a ≃ Fin a') (f : Fin b ≃ Fin b') :
    Fin (a * b) ≃ Fin (a' * b') :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr e f).trans finProdFinEquiv)

theorem prodIndexCongr_apply {a b a' b' : ℕ} (e : Fin a ≃ Fin a') (f : Fin b ≃ Fin b') (i : Fin a)
    (j : Fin b) : prodIndexCongr e f (finProdFinEquiv (i, j)) = finProdFinEquiv (e i, f j) := by
  simp [prodIndexCongr]

theorem SameEntries.tensor {a b a' b' c d c' d' : ℕ} {𝒜 : QuantumChannel a b}
    {ℬ : QuantumChannel a' b'} {𝒞 : QuantumChannel c d} {𝒟 : QuantumChannel c' d'}
    (h : SameEntries 𝒜 ℬ) (h' : SameEntries 𝒞 𝒟) : SameEntries (𝒜.tensor 𝒞) (ℬ.tensor 𝒟) := by
  obtain ⟨e, f, hef⟩ := h
  obtain ⟨e', f', hef'⟩ := h'
  refine ⟨prodIndexCongr e e', prodIndexCongr f f', fun i j p q => ?_⟩
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨p, p'⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨q, q'⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [prodIndexCongr_apply, unitEntry_tensor]
  rw [hef, hef']

/-- The change of brackets on product indices. -/
def prodIndexAssoc (a b c : ℕ) : Fin (a * (b * c)) ≃ Fin (a * b * c) :=
  finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans
      finProdFinEquiv)))

theorem prodIndexAssoc_apply (a b c : ℕ) (i : Fin a) (j : Fin b) (k : Fin c) :
    prodIndexAssoc a b c (finProdFinEquiv (i, finProdFinEquiv (j, k))) =
      finProdFinEquiv (finProdFinEquiv (i, j), k) := by
  simp [prodIndexAssoc]

theorem sameEntries_assoc {a b c d e f : ℕ} (𝒜 : QuantumChannel a b) (ℬ : QuantumChannel c d)
    (𝒞 : QuantumChannel e f) :
    SameEntries (𝒜.tensor (ℬ.tensor 𝒞)) ((𝒜.tensor ℬ).tensor 𝒞) := by
  refine ⟨prodIndexAssoc _ _ _, prodIndexAssoc _ _ _, fun i j p q => ?_⟩
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨i', i''⟩, rfl⟩ := finProdFinEquiv.surjective i'
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨j', j''⟩, rfl⟩ := finProdFinEquiv.surjective j'
  obtain ⟨⟨p, p'⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨p', p''⟩, rfl⟩ := finProdFinEquiv.surjective p'
  obtain ⟨⟨q, q'⟩, rfl⟩ := finProdFinEquiv.surjective q
  obtain ⟨⟨q', q''⟩, rfl⟩ := finProdFinEquiv.surjective q'
  simp only [prodIndexAssoc_apply, unitEntry_tensor, mul_assoc]

/-- The product with an index that has one value only. -/
def prodIndexOne (a : ℕ) : Fin (a * 1) ≃ Fin a :=
  finProdFinEquiv.symm.trans (Equiv.prodUnique _ _)

theorem prodIndexOne_apply (a : ℕ) (i : Fin a) (j : Fin 1) :
    prodIndexOne a (finProdFinEquiv (i, j)) = i := by
  simp [prodIndexOne]

theorem unitEntry_id_one (i j p q : Fin 1) : unitEntry (QuantumChannel.id 1) i j p q = 1 := by
  have h : ∀ i j : Fin 1, i = j := fun i j => Subsingleton.elim i j
  unfold unitEntry
  change (∑ _k : Fin 1, (1 : Mat 1) p i * star ((1 : Mat 1) q j)) = 1
  rw [h p i, h q j]
  simp

theorem sameEntries_tensor_one {a b : ℕ} (𝒜 : QuantumChannel a b) :
    SameEntries (𝒜.tensor (QuantumChannel.id 1)) 𝒜 := by
  refine ⟨prodIndexOne _, prodIndexOne _, fun i j p q => ?_⟩
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨p, p'⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨q, q'⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [unitEntry_tensor, unitEntry_id_one]
  simp only [prodIndexOne_apply]
  exact (mul_one _).symm

theorem sameEntries_tensorPow_add {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) (a b : ℕ) :
    SameEntries ((𝒩.tensorPow a).tensor (𝒩.tensorPow b)) (𝒩.tensorPow (a + b)) := by
  induction b with
  | zero => exact sameEntries_tensor_one (𝒩.tensorPow a)
  | succ b ih =>
    exact (sameEntries_assoc (𝒩.tensorPow a) (𝒩.tensorPow b) 𝒩).trans (ih.tensor (SameEntries.refl 𝒩))

theorem sameEntries_tensorPow_two_blocks {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) (a M : ℕ) :
    SameEntries (((𝒩.tensorPow a).tensor (𝒩.tensorPow a)).tensorPow M)
      (𝒩.tensorPow (2 * a * M)) := by
  have htwo : ∀ m : ℕ, m = a + a →
      SameEntries ((𝒩.tensorPow a).tensor (𝒩.tensorPow a)) (𝒩.tensorPow m) := by
    rintro _ rfl
    exact sameEntries_tensorPow_add 𝒩 a a
  induction M with
  | zero => exact SameEntries.refl _
  | succ M ih =>
    exact (ih.tensor (htwo (2 * a) (two_mul a))).trans (sameEntries_tensorPow_add 𝒩 (2 * a * M) (2 * a))

/-- `𝒩^{⊗ a} ⊗ 𝒩^{⊗ b}` is `𝒩^{⊗ (a + b)}`. -/
theorem sameUpToNames_tensorPow_add {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) (a b : ℕ) :
    SameUpToNames ((𝒩.tensorPow a).tensor (𝒩.tensorPow b)) (𝒩.tensorPow (a + b)) :=
  (sameEntries_tensorPow_add 𝒩 a b).sameUpToNames

/-- `(𝒩^{⊗ a} ⊗ 𝒩^{⊗ a})^{⊗ M}` is `𝒩^{⊗ (2 a M)}`. -/
theorem sameUpToNames_tensorPow_two_blocks {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) (a M : ℕ) :
    SameUpToNames (((𝒩.tensorPow a).tensor (𝒩.tensorPow a)).tensorPow M)
      (𝒩.tensorPow (2 * a * M)) :=
  (sameEntries_tensorPow_two_blocks 𝒩 a M).sameUpToNames

end DepolarizingCriterion
