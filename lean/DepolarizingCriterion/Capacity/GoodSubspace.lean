-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.CoherentInformation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# From entanglement fidelity to the worst case

A channel with high entanglement fidelity preserves every pure state of some subspace of half the dimension.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-- The entanglement fidelity `(1 / K²) ∑ |Tr C_j|²` of a channel with the Kraus operators `C_j`. -/
noncomputable def entanglementFidelity {K : ℕ} (𝒯 : QuantumChannel K K) : ℝ :=
  ((K : ℝ) ^ 2)⁻¹ * ∑ j, Complex.normSq (𝒯.kraus j).trace

private theorem goodSubspace_mul_ketBra {K : ℕ}
    (A : Mat K) (u v : Fin K → ℂ) :
    A * ketBra u v = ketBra (A *ᵥ u) v := by
  classical
  ext i j
  change (∑ k : Fin K, A i k * (u k * star (v j))) =
    (∑ k : Fin K, A i k * u k) * star (v j)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  exact (mul_assoc _ _ _).symm

private theorem goodSubspace_ketBra_mul_conjTranspose {K : ℕ}
    (A : Mat K) (u v : Fin K → ℂ) :
    ketBra u v * Aᴴ = ketBra u (A *ᵥ v) := by
  classical
  ext i j
  change (∑ k : Fin K, (u i * star (v k)) * star (A j k)) =
    u i * star (∑ k : Fin K, A j k * v k)
  simp only [star_sum, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

private theorem goodSubspace_sum_mulVec {K n : ℕ}
    (A : Fin n → Mat K) (x : Fin K → ℂ) :
    (∑ j, A j) *ᵥ x = ∑ j, A j *ᵥ x := by
  classical
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem goodSubspace_inner_sum {K n : ℕ}
    (x : Fin K → ℂ) (y : Fin n → Fin K → ℂ) :
    innerC x (∑ j, y j) = ∑ j, innerC x (y j) := by
  classical
  simp only [innerC, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem goodSubspace_inner_ketBra {K : ℕ}
    (x y : Fin K → ℂ) :
    innerC x (ketBra y y *ᵥ x) =
      innerC x y * star (innerC x y) := by
  classical
  have hstar : innerC y x = star (innerC x y) := by
    simp [innerC, star_sum, star_mul, mul_comm]
  have hmv : ketBra y y *ᵥ x = fun i => y i * innerC y x := by
    funext i
    change (∑ j : Fin K, (y i * star (y j)) * x j) =
      y i * (∑ j : Fin K, star (y j) * x j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_assoc _ _ _
  rw [hmv]
  change (∑ i : Fin K, star (x i) * (y i * innerC y x)) =
    innerC x y * star (innerC x y)
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  change innerC x y * innerC y x =
    innerC x y * star (innerC x y)
  rw [hstar]

private theorem goodSubspace_rank_one_fidelity {K : ℕ}
    (x y : Fin K → ℂ) :
    (innerC x (ketBra y y *ᵥ x)).re =
      Complex.normSq (innerC x y) := by
  rw [goodSubspace_inner_ketBra]
  simp [Complex.mul_re, Complex.normSq_apply] <;> ring

theorem pureFidelity_eq_sum {K : ℕ} (𝒯 : QuantumChannel K K) (x : Fin K → ℂ) :
    pureFidelity 𝒯 x = ∑ j, Complex.normSq (innerC x (𝒯.kraus j *ᵥ x)) := by
  classical
  unfold pureFidelity QuantumChannel.apply
  rw [goodSubspace_sum_mulVec, goodSubspace_inner_sum]
  change Complex.reAddGroupHom
    (∑ j, innerC x
      ((𝒯.kraus j * ketBra x x * (𝒯.kraus j)ᴴ) *ᵥ x)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [goodSubspace_mul_ketBra, goodSubspace_ketBra_mul_conjTranspose]
  exact goodSubspace_rank_one_fidelity x (𝒯.kraus j *ᵥ x)

private theorem goodSubspace_pureFidelity_nonneg {K : ℕ}
    (𝒯 : QuantumChannel K K) (x : Fin K → ℂ) :
    0 ≤ pureFidelity 𝒯 x := by
  rw [pureFidelity_eq_sum]
  exact Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

private theorem goodSubspace_inner_self_re {K : ℕ}
    (x : Fin K → ℂ) :
    (innerC x x).re = normSq x := by
  classical
  unfold innerC normSq
  change Complex.reAddGroupHom (∑ i, star (x i) * x i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Complex.mul_re, Complex.normSq_apply] <;> ring

private theorem goodSubspace_inner_adjoint {K : ℕ}
    (A : Mat K) (x y : Fin K → ℂ) :
    innerC (A *ᵥ x) y = innerC x (Aᴴ *ᵥ y) := by
  classical
  simp only [innerC, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem goodSubspace_innerC_sq_le {K : ℕ}
    (x y : Fin K → ℂ) (hx : IsUnitVec x) :
    Complex.normSq (innerC x y) ≤ normSq y := by
  classical
  let a : ℂ := innerC x y
  have hcross :
      (∑ i : Fin K, (star (x i) * y i * star a).re) =
        Complex.normSq a := by
    calc
      _ = ((∑ i : Fin K, star (x i) * y i) * star a).re := by
        rw [Finset.sum_mul]
        change (∑ i : Fin K, (star (x i) * y i * star a).re) =
          Complex.reAddGroupHom (∑ i : Fin K, star (x i) * y i * star a)
        rw [map_sum]
        rfl
      _ = Complex.normSq a := by
        change (a * star a).re = Complex.normSq a
        simp [Complex.mul_re, Complex.normSq_apply] <;> ring
  have hpoint : ∀ i : Fin K,
      Complex.normSq (y i - a * x i) =
        Complex.normSq (y i) + Complex.normSq a * Complex.normSq (x i) -
          2 * (star (x i) * y i * star a).re := by
    intro i
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
  have hres :
      (∑ i : Fin K, Complex.normSq (y i - a * x i)) =
        normSq y + Complex.normSq a * normSq x - 2 * Complex.normSq a := by
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hcross]
    rfl
  have hnonneg : 0 ≤ ∑ i : Fin K, Complex.normSq (y i - a * x i) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hx' : normSq x = 1 := hx
  rw [hres, hx'] at hnonneg
  change Complex.normSq a ≤ normSq y
  linarith

private theorem goodSubspace_sum_normSq {K : ℕ}
    (𝒯 : QuantumChannel K K) (x : Fin K → ℂ) :
    (∑ j, normSq (𝒯.kraus j *ᵥ x)) = normSq x := by
  classical
  have hterm (j : Fin 𝒯.numKraus) :
      normSq (𝒯.kraus j *ᵥ x) =
        (innerC x (((𝒯.kraus j)ᴴ * 𝒯.kraus j) *ᵥ x)).re := by
    calc
      _ = (innerC (𝒯.kraus j *ᵥ x) (𝒯.kraus j *ᵥ x)).re :=
        (goodSubspace_inner_self_re _).symm
      _ = _ := by
        simpa only [Matrix.mulVec_mulVec] using
          congrArg Complex.re
            (goodSubspace_inner_adjoint (𝒯.kraus j) x (𝒯.kraus j *ᵥ x))
  calc
    _ = (innerC x ((∑ j, (𝒯.kraus j)ᴴ * 𝒯.kraus j) *ᵥ x)).re := by
      rw [goodSubspace_sum_mulVec, goodSubspace_inner_sum]
      change _ = Complex.reAddGroupHom
        (∑ j, innerC x (((𝒯.kraus j)ᴴ * 𝒯.kraus j) *ᵥ x))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact hterm j
    _ = normSq x := by
      rw [𝒯.trace_preserving, Matrix.one_mulVec]
      exact goodSubspace_inner_self_re x

private theorem goodSubspace_pureFidelity_le_one {K : ℕ}
    (𝒯 : QuantumChannel K K) (x : Fin K → ℂ) (hx : IsUnitVec x) :
    pureFidelity 𝒯 x ≤ 1 := by
  rw [pureFidelity_eq_sum]
  calc
    _ ≤ ∑ j, normSq (𝒯.kraus j *ᵥ x) := by
      apply Finset.sum_le_sum
      intro j hj
      exact goodSubspace_innerC_sq_le x (𝒯.kraus j *ᵥ x) hx
    _ = 1 := (goodSubspace_sum_normSq 𝒯 x).trans hx

private theorem goodSubspace_sum_sq_le {K : ℕ} (a : Fin K → ℝ) :
    (∑ i, a i) ^ 2 ≤ (K : ℝ) * ∑ i, (a i) ^ 2 := by
  classical
  have hnonneg : 0 ≤ ∑ i : Fin K, ∑ j : Fin K, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
  simp_rw [sub_sq] at hnonneg
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul] at hnonneg
  nlinarith only [hnonneg]

private theorem goodSubspace_normSq_sum_le {K : ℕ} (z : Fin K → ℂ) :
    Complex.normSq (∑ i, z i) ≤
      (K : ℝ) * ∑ i, Complex.normSq (z i) := by
  classical
  have hr := goodSubspace_sum_sq_le (fun i => (z i).re)
  have hi := goodSubspace_sum_sq_le (fun i => (z i).im)
  have hre : (∑ i, z i).re = ∑ i, (z i).re :=
    map_sum Complex.reAddGroupHom z Finset.univ
  have him : (∑ i, z i).im = ∑ i, (z i).im :=
    map_sum Complex.imAddGroupHom z Finset.univ
  have hs :
      (∑ i, Complex.normSq (z i)) =
        (∑ i, (z i).re ^ 2) + ∑ i, (z i).im ^ 2 := by
    simp only [Complex.normSq_apply, sq, Finset.sum_add_distrib]
  rw [hs]
  simp only [Complex.normSq_apply, hre, him]
  nlinarith only [hr, hi]

private theorem goodSubspace_trace_eq_sum {K : ℕ}
    (C U : Mat K) (hUU : U * Uᴴ = 1) :
    C.trace = ∑ i : Fin K, innerC (fun k => U k i) (C *ᵥ fun k => U k i) := by
  classical
  have htrace : (Uᴴ * C * U).trace = C.trace := by
    calc
      _ = (U * (Uᴴ * C)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by
        rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  calc
    C.trace = (Uᴴ * C * U).trace := htrace.symm
    _ = _ := by
      change (∑ i : Fin K, (Uᴴ * C * U) i i) = _
      apply Finset.sum_congr rfl
      intro i hi
      rw [Matrix.mul_assoc]
      rfl

private theorem goodSubspace_basis_deficit {K : ℕ}
    (𝒯 : QuantumChannel K K) (hK : 0 < K) {η : ℝ}
    (h : 1 - η ≤ entanglementFidelity 𝒯)
    (U : Mat K) (hUU : U * Uᴴ = 1) :
    (∑ i : Fin K, (1 - pureFidelity 𝒯 (fun k => U k i))) ≤ (K : ℝ) * η := by
  classical
  have hsum :
      (∑ j, Complex.normSq (𝒯.kraus j).trace) ≤
        (K : ℝ) * ∑ i : Fin K, pureFidelity 𝒯 (fun k => U k i) := by
    calc
      _ ≤ ∑ j : Fin 𝒯.numKraus,
          (K : ℝ) * ∑ i : Fin K,
            Complex.normSq
              (innerC (fun k => U k i) (𝒯.kraus j *ᵥ fun k => U k i)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [goodSubspace_trace_eq_sum (𝒯.kraus j) U hUU]
        exact goodSubspace_normSq_sum_le _
      _ = _ := by
        simp_rw [pureFidelity_eq_sum]
        rw [← Finset.mul_sum, Finset.sum_comm]
  have hKpos : (0 : ℝ) < K := by
    exact_mod_cast hK
  have hKsq : (K : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (ne_of_gt hKpos)
  have hlower :
      (K : ℝ) ^ 2 * (1 - η) ≤ ∑ j, Complex.normSq (𝒯.kraus j).trace := by
    calc
      _ ≤ (K : ℝ) ^ 2 * entanglementFidelity 𝒯 :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by
        unfold entanglementFidelity
        rw [← mul_assoc, mul_inv_cancel₀ hKsq, one_mul]
  have hsum_lower :
      (K : ℝ) * (1 - η) ≤
        ∑ i : Fin K, pureFidelity 𝒯 (fun k => U k i) := by
    by_contra hnot
    have hstrict := mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hKpos
    nlinarith only [hlower, hsum, hstrict]
  calc
    (∑ i : Fin K, (1 - pureFidelity 𝒯 (fun k => U k i))) =
        (K : ℝ) - ∑ i : Fin K, pureFidelity 𝒯 (fun k => U k i) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ ≤ (K : ℝ) * η := by
      linarith only [hsum_lower]

/-- A maximal finite orthonormal family of bad vectors exists. Every unit vector
orthogonal to this family is not bad. No regularity of the bad-vector predicate
is required. -/
private theorem goodSubspace_exists_maximal_bad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (bad : E → Prop) :
    ∃ (n : ℕ) (v : Fin n → E),
      Orthonormal ℂ v ∧ (∀ i, bad (v i)) ∧
        ∀ x : E, ‖x‖ = 1 →
          (∀ i : Fin n, inner ℂ x (v i) = 0) → ¬ bad x := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ v : Fin n → E, Orthonormal ℂ v ∧ ∀ i, bad (v i)
  have hzero : P 0 := by
    refine ⟨(fun i => Fin.elim0 i), ?_, ?_⟩
    · exact Orthonormal.of_isEmpty _
    · intro i
      exact Fin.elim0 i
  have hex : ∃ n : ℕ, ¬ P n := by
    refine ⟨Module.finrank ℂ E + 1, ?_⟩
    rintro ⟨v, hv, _⟩
    have hcard : Module.finrank ℂ E + 1 ≤ Module.finrank ℂ E := by
      simpa only [Fintype.card_fin] using
        hv.linearIndependent.fintype_card_le_finrank
    omega
  let m : ℕ := Nat.find hex
  have hm : ¬ P m := Nat.find_spec hex
  have hmpos : 0 < m := by
    by_contra hnot
    have hmzero : m = 0 := by omega
    have hPm : P m := by
      simpa only [hmzero] using hzero
    exact hm hPm
  have hprev : P (m - 1) := by
    by_contra hnot
    have hle : m ≤ m - 1 := Nat.find_min' hex hnot
    omega
  obtain ⟨v, hv, hbad⟩ := hprev
  refine ⟨m - 1, v, hv, hbad, ?_⟩
  intro x hx horth hbadx
  have hcons : P ((m - 1) + 1) := by
    refine ⟨Matrix.vecCons x v, ?_, ?_⟩
    · exact orthonormal_vecCons_iff.mpr ⟨hx, horth, hv⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hbadx
      · exact hbad j
  have hsucc : (m - 1) + 1 = m := by omega
  have hPm : P m := by
    simpa only [hsucc] using hcons
  exact hm hPm

/-- The remaining dimension and coordinate step: extend the bad orthonormal
family to a basis, bound its size using the basis deficit, and represent its
orthogonal complement by an isometric matrix. -/
private theorem goodSubspace_of_maximal_bad {K n : ℕ}
    (f : (Fin K → ℂ) → ℝ) (hK : 0 < K) {η : ℝ}
    (hη : 0 < η) (hηsmall : η < (1 : ℝ) / 2)
    (hf : ∀ x : Fin K → ℂ, IsUnitVec x → f x ≤ 1)
    (hbasis : ∀ U : Mat K, Uᴴ * U = 1 → U * Uᴴ = 1 →
      (∑ i : Fin K, (1 - f (fun k => U k i))) ≤ (K : ℝ) * η)
    (v : Fin n → EuclideanSpace ℂ (Fin K))
    (hv : Orthonormal ℂ v)
    (hbad : ∀ i : Fin n, f (fun k => v i k) < 1 - 2 * η)
    (hmax : ∀ x : EuclideanSpace ℂ (Fin K), ‖x‖ = 1 →
      (∀ i : Fin n, inner ℂ x (v i) = 0) →
      1 - 2 * η ≤ f (fun k => x k)) :
    ∃ (K' : ℕ) (V : Matrix (Fin K) (Fin K') ℂ), K ≤ 2 * K' ∧ Vᴴ * V = 1 ∧
      ∀ x : Fin K' → ℂ, IsUnitVec x → 1 - 2 * η ≤ f (V *ᵥ x) := by
  classical
  have hnK : n ≤ K := by
    have h := hv.linearIndependent.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at h
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hnK
  -- the bad vectors are the first vectors of an orthonormal basis
  set w : Fin (n + K') → EuclideanSpace ℂ (Fin (n + K')) := Fin.addCases v fun _ => 0 with hw
  have hwleft : ∀ i : Fin n, w (Fin.castAdd K' i) = v i := fun i => Fin.addCases_left i
  have hrestrict : Orthonormal ℂ ((Set.range (Fin.castAdd K')).restrict w) := by
    have hinjective : Function.Injective (Fin.castAdd K' : Fin n → Fin (n + K')) := Fin.castAdd_injective n K'
    have h : (Set.range (Fin.castAdd K')).restrict w = v ∘ (Equiv.ofInjective _ hinjective).symm := by
      funext s
      obtain ⟨i, rfl⟩ := (Equiv.ofInjective _ hinjective).surjective s
      rw [Function.comp_apply, Equiv.symm_apply_apply]
      exact hwleft i
    rw [h]
    exact hv.comp _ (Equiv.injective _)
  obtain ⟨b, hb⟩ := hrestrict.exists_orthonormalBasis_extension_of_card_eq (by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hbleft : ∀ i : Fin n, b (Fin.castAdd K' i) = v i := fun i => (hb _ ⟨i, rfl⟩).trans (hwleft i)
  have hinner : ∀ i j, ∑ k, star (b i k) * b j k = if i = j then (1 : ℂ) else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [PiLp.inner_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.inner_apply, mul_comm]
    rfl
  set U : Mat (n + K') := Matrix.of fun k i => b i k with hU
  have hUU : Uᴴ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hinner i j
  have hsum := hbasis U hUU (mul_eq_one_comm.mp hUU)
  have hunit : ∀ i, IsUnitVec fun k => b i k := by
    intro i
    have h := hinner i i
    rw [ite_eq_left rfl] at h
    have h' : ((∑ k, Complex.normSq (b i k) : ℝ) : ℂ) = 1 := by
      rw [← h]
      push_cast
      exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]
    exact_mod_cast h'
  have hcount : (n : ℝ) * (2 * η) ≤ ((n + K' : ℕ) : ℝ) * η := by
    refine le_trans ?_ hsum
    rw [Fin.sum_univ_add]
    have hleft : (n : ℝ) * (2 * η) ≤ ∑ i : Fin n, (1 - f fun k => U k (Fin.castAdd K' i)) := by
      have h : ∑ _i : Fin n, 2 * η ≤ ∑ i : Fin n, (1 - f fun k => U k (Fin.castAdd K' i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hcolumn : (fun k => U k (Fin.castAdd K' i)) = fun k => v i k := by
          funext k
          rw [hU, Matrix.of_apply, hbleft]
        rw [hcolumn]
        linarith [hbad i]
      rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hright : 0 ≤ ∑ j : Fin K', (1 - f fun k => U k (Fin.natAdd n j)) :=
      Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hf _ (hunit (Fin.natAdd n j)))
    linarith
  have hhalf : n ≤ K' := by
    have h : (n : ℝ) ≤ K' := by
      push_cast at hcount
      by_contra hlt
      nlinarith [not_le.mp hlt]
    exact_mod_cast h
  refine ⟨K', Matrix.of fun k j => b (Fin.natAdd n j) k, by omega, ?_, fun x hx => ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine (hinner (Fin.natAdd n i) (Fin.natAdd n j)).trans ?_
    simp only [Fin.natAdd_inj]
  · set y : EuclideanSpace ℂ (Fin (n + K')) := ∑ j, x j • b (Fin.natAdd n j) with hy
    have hvector : (Matrix.of (fun k j => b (Fin.natAdd n j) k) *ᵥ x : Fin (n + K') → ℂ) = fun k => y k := by
      funext k
      rw [hy, Matrix.mulVec, dotProduct]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have horthonormal : Orthonormal ℂ fun j : Fin K' => b (Fin.natAdd n j) :=
      b.orthonormal.comp _ (Fin.natAdd_injective K' n)
    have hnorm : ‖y‖ = 1 := by
      have h : ‖y‖ ^ 2 = 1 := by
        have hself : inner ℂ y y = ∑ j, star (x j) * x j := by
          rw [hy, horthonormal.inner_sum]
          rfl
        have hone : ∑ j, star (x j) * x j = 1 := by
          have h1 : ∑ j, Complex.normSq (x j) = 1 := hx
          rw [← Complex.ofReal_one, ← h1]
          push_cast
          exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ) y, hself, hone]
        exact RCLike.one_re
      nlinarith [norm_nonneg y]
    have horthogonal : ∀ i : Fin n, inner ℂ y (v i) = 0 := by
      intro i
      rw [hy, sum_inner]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_left, ← hbleft i, orthonormal_iff_ite.mp b.orthonormal, ite_eq_right, mul_zero]
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    rw [hvector]
    exact hmax y hnorm horthogonal

/-- The remaining finite-dimensional geometric step, independent of channels:
a nonnegative unit-vector deficit whose sum is small in every orthonormal basis
is uniformly small on a subspace of at least half the dimension. -/
private theorem goodSubspace_of_basis_deficit {K : ℕ}
    (f : (Fin K → ℂ) → ℝ) (hK : 0 < K) {η : ℝ}
    (hη : 0 < η) (hηsmall : η < (1 : ℝ) / 2)
    (hf : ∀ x : Fin K → ℂ, IsUnitVec x → f x ≤ 1)
    (hbasis : ∀ U : Mat K, Uᴴ * U = 1 → U * Uᴴ = 1 →
      (∑ i : Fin K, (1 - f (fun k => U k i))) ≤ (K : ℝ) * η) :
    ∃ (K' : ℕ) (V : Matrix (Fin K) (Fin K') ℂ), K ≤ 2 * K' ∧ Vᴴ * V = 1 ∧
      ∀ x : Fin K' → ℂ, IsUnitVec x → 1 - 2 * η ≤ f (V *ᵥ x) := by
  classical
  obtain ⟨n, v, hv, hbad, hmax⟩ :=
    goodSubspace_exists_maximal_bad
      (E := EuclideanSpace ℂ (Fin K))
      (fun x => f (fun k => x k) < 1 - 2 * η)
  apply goodSubspace_of_maximal_bad f hK hη hηsmall hf hbasis v hv hbad
  intro x hx horth
  exact le_of_not_gt (hmax x hx horth)

private theorem goodSubspace_small_error {K : ℕ}
    (𝒯 : QuantumChannel K K) (hK : 0 < K) {η : ℝ}
    (hη : 0 < η) (hηsmall : η < (1 : ℝ) / 2)
    (h : 1 - η ≤ entanglementFidelity 𝒯) :
    ∃ (K' : ℕ) (V : Matrix (Fin K) (Fin K') ℂ), K ≤ 2 * K' ∧ Vᴴ * V = 1 ∧
      ∀ x : Fin K' → ℂ, IsUnitVec x → 1 - 2 * η ≤ pureFidelity 𝒯 (V *ᵥ x) := by
  apply goodSubspace_of_basis_deficit (pureFidelity 𝒯) hK hη hηsmall
  · intro x hx
    exact goodSubspace_pureFidelity_le_one 𝒯 x hx
  · intro U _hU hUU
    exact goodSubspace_basis_deficit 𝒯 hK h U hUU

theorem exists_good_subspace {K : ℕ} (𝒯 : QuantumChannel K K) {η : ℝ} (hη : 0 < η)
    (h : 1 - η ≤ entanglementFidelity 𝒯) :
    ∃ (K' : ℕ) (V : Matrix (Fin K) (Fin K') ℂ), K ≤ 2 * K' ∧ Vᴴ * V = 1 ∧
      ∀ x : Fin K' → ℂ, IsUnitVec x → 1 - 2 * η ≤ pureFidelity 𝒯 (V *ᵥ x) := by
  classical
  by_cases hK : K = 0
  · subst K
    refine ⟨0, 0, by simp, ?_, ?_⟩
    · ext i j
      exact Fin.elim0 i
    · intro x hx
      simp [IsUnitVec, normSq] at hx
  by_cases hlarge : 1 ≤ 2 * η
  · refine ⟨K, 1, by omega, by simp, ?_⟩
    intro x hx
    simpa only [Matrix.one_mulVec] using
      (le_trans (sub_nonpos.mpr hlarge) (goodSubspace_pureFidelity_nonneg 𝒯 x))
  · exact goodSubspace_small_error 𝒯 (by omega) hη (by linarith) h

end DepolarizingCriterion
