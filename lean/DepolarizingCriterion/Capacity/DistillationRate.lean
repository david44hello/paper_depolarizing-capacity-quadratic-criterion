-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.DistillationStep
public import DepolarizingCriterion.Capacity.Hashing

/-!
# The hashing bound for a measurement of Alice

After a measurement of Alice the average coherent information is a rate of one-way distillation. Bob keeps the
outcome beside his system. The state is brought to the normal form of `isOneWayRate_of_amplitude`: the spectral
decomposition of each outcome gives the amplitudes, and Bob uses the eigenbasis of his marginal.
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion

private theorem conj_diagonal_apply {N : ℕ} (W : Mat N) (m : Fin N → ℝ) (s t : Fin N) :
    (W * Matrix.diagonal (fun i => (m i : ℂ)) * Wᴴ) s t = ∑ e, (m e : ℂ) * (W s e * star (W t e)) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  ring

private theorem sum_normSq_isometry {m n : ℕ} {V : Matrix (Fin m) (Fin n) ℂ} (hV : Vᴴ * V = 1)
    (v : Fin n → ℂ) : ∑ x, Complex.normSq (∑ p, V x p * v p) = ∑ p, Complex.normSq (v p) := by
  have h : ((∑ x, Complex.normSq (∑ p, V x p * v p) : ℝ) : ℂ) = ((∑ p, Complex.normSq (v p) : ℝ) : ℂ) := by
    push_cast
    calc ∑ x, (Complex.normSq (∑ p, V x p * v p) : ℂ)
        = ∑ x, ∑ p, ∑ q, star (V x p) * V x q * (star (v p) * v q) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Complex.mul_conj, mul_comm, ← Complex.star_def, star_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [star_mul']
          ring
      _ = ∑ p, ∑ q, (Vᴴ * V) p q * (star (v p) * v q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          rfl
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hV, Finset.sum_eq_single p]
          · rw [Matrix.one_apply_eq, one_mul, mul_comm, Complex.star_def, Complex.mul_conj]
          · intro q _ hq
            rw [Matrix.one_apply_ne (Ne.symm hq), zero_mul]
          · intro h
            exact absurd (Finset.mem_univ _) h
  exact_mod_cast h

/-- The state after a measurement of Alice in normal form: Bob has applied the isometries `V o`, the amplitudes
are `φ`, Bob's marginal is diagonal with the entries `l`, and the entropies are those of the outcomes. -/
theorem exists_normal_form {a b L r : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω)
    {K : Fin L → Matrix (Fin r) (Fin a) ℂ} (hK : IsInstrument K) :
    ∃ (V : Fin L → Matrix (Fin (L * b)) (Fin b) ℂ) (φ : Fin r → Fin (L * b) → Fin L × Fin (r * b) → ℂ)
      (l : Fin (L * b) → ℝ), (∀ o, (V o)ᴴ * V o = 1) ∧
      (∀ i j x y, ∑ e, φ i x e * star (φ j y e) =
        ∑ o, ∑ p, ∑ q, localFilter (K o) ω (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q)) *
          (V o x p * star (V o y q))) ∧
      (∀ x y, ∑ i, ∑ e, φ i x e * star (φ i y e) = if x = y then (l x : ℂ) else 0) ∧ ∑ x, l x = 1 ∧
      ∑ x, Real.negMulLog (l x) - ∑ e, Real.negMulLog (∑ i, ∑ x, Complex.normSq (φ i x e)) =
        instrumentInfo ω K * Real.log 2 := by
  classical
  have hG : ∀ o, (localFilter (K o) ω).PosSemidef := fun o => localFilter_posSemidef (K o) hω.1
  have hT : ∀ o, (traceFst (localFilter (K o) ω)).IsHermitian := fun o => traceFst_isHermitian (hG o).1
  set W : Fin L → Mat (r * b) := fun o => ((hG o).1.eigenvectorUnitary : Mat (r * b)) with hW
  set μ : Fin L → Fin (r * b) → ℝ := fun o => (hG o).1.eigenvalues with hμ
  set U : Fin L → Mat b := fun o => ((hT o).eigenvectorUnitary : Mat b) with hU
  set ν : Fin L → Fin b → ℝ := fun o => (hT o).eigenvalues with hν
  have hWW : ∀ o, (W o)ᴴ * W o = 1 := fun o => eigenvectorUnitary_unitary (hG o).1
  have hUU : ∀ o, (U o)ᴴ * U o = 1 := fun o => eigenvectorUnitary_unitary (hT o)
  have hGW : ∀ o, localFilter (K o) ω = W o * Matrix.diagonal (fun i => (μ o i : ℂ)) * (W o)ᴴ :=
    fun o => eq_conj_diagonal_eigenvalues (hG o).1
  have hTU : ∀ o, traceFst (localFilter (K o) ω) = U o * Matrix.diagonal (fun i => (ν o i : ℂ)) * (U o)ᴴ :=
    fun o => eq_conj_diagonal_eigenvalues (hT o)
  have hμ0 : ∀ o e, 0 ≤ μ o e := fun o e => (hG o).eigenvalues_nonneg e
  set V : Fin L → Matrix (Fin (L * b)) (Fin b) ℂ := fun o => Matrix.of fun x p =>
    if (finProdFinEquiv.symm x).1 = o then star (U o p (finProdFinEquiv.symm x).2) else 0 with hV
  have hVentry : ∀ o j y p, V o (finProdFinEquiv (j, y)) p = if j = o then star (U o p y) else 0 := by
    intro o j y p
    simp only [hV, Matrix.of_apply, Equiv.symm_apply_apply]
  have hVV : ∀ o, (V o)ᴴ * V o = 1 := by
    intro o
    rw [← conjTranspose_mul_eq_one_comm (hUU o)]
    ext p q
    rw [Matrix.mul_apply, sum_finProd, Finset.sum_eq_single o, Matrix.mul_apply]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.conjTranspose_apply, hVentry, hVentry, ite_eq_left rfl, ite_eq_left rfl, star_star,
        Matrix.conjTranspose_apply]
    · intro j _ hj
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hVentry o j y q, ite_eq_right hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  set φ : Fin r → Fin (L * b) → Fin L × Fin (r * b) → ℂ := fun i x e =>
    (Real.sqrt (μ e.1 e.2) : ℂ) * ∑ p, V e.1 x p * W e.1 (finProdFinEquiv (i, p)) e.2 with hφ
  have hstate : ∀ i j x y, ∑ e, φ i x e * star (φ j y e) =
      ∑ o, ∑ p, ∑ q, localFilter (K o) ω (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q)) *
        (V o x p * star (V o y q)) := by
    intro i j x y
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ => ?_
    have hentry : ∀ p q, localFilter (K o) ω (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q)) =
        ∑ e, (μ o e : ℂ) * (W o (finProdFinEquiv (i, p)) e * star (W o (finProdFinEquiv (j, q)) e)) := by
      intro p q
      rw [hGW, conj_diagonal_apply]
    have hterm : ∀ e, φ i x (o, e) * star (φ j y (o, e)) = ∑ p, ∑ q, (μ o e : ℂ) *
        (W o (finProdFinEquiv (i, p)) e * star (W o (finProdFinEquiv (j, q)) e)) *
          (V o x p * star (V o y q)) := by
      intro e
      have hroot : (Real.sqrt (μ o e) : ℂ) * (Real.sqrt (μ o e) : ℂ) = (μ o e : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ0 o e)]
      simp only [hφ]
      rw [star_mul', star_sum, Complex.star_def, Complex.conj_ofReal, mul_mul_mul_comm, hroot,
        Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Complex.star_def, star_mul']
      ring
    simp only [hterm, hentry, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  refine ⟨V, φ, fun x => ν (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2, hVV, hstate, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨⟨j, x⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨j', y⟩, rfl⟩ := finProdFinEquiv.surjective y
    simp only [hstate, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Equiv.symm_apply_apply]
    rw [Finset.sum_comm]
    have hmarginal : ∀ o, ∑ i, ∑ p, ∑ q, localFilter (K o) ω (finProdFinEquiv (i, p)) (finProdFinEquiv (i, q)) *
        (V o (finProdFinEquiv (j, x)) p * star (V o (finProdFinEquiv (j', y)) q)) =
        ∑ p, ∑ q, traceFst (localFilter (K o) ω) p q *
          (V o (finProdFinEquiv (j, x)) p * star (V o (finProdFinEquiv (j', y)) q)) := by
      intro o
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [traceFst, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun o _ => hmarginal o]
    simp only [hVentry]
    rw [Finset.sum_eq_single j]
    · by_cases hj : j' = j
      · subst hj
        simp only [ite_true, star_star, true_and]
        have hdiagonal : ((U j')ᴴ * traceFst (localFilter (K j') ω) * U j') x y =
            if x = y then (ν j' x : ℂ) else 0 := by
          have h : (U j')ᴴ * traceFst (localFilter (K j') ω) * U j' =
              Matrix.diagonal fun i => (ν j' i : ℂ) := by
            rw [hTU]
            calc _ = ((U j')ᴴ * U j') * Matrix.diagonal (fun i => (ν j' i : ℂ)) * ((U j')ᴴ * U j') := by
                  simp only [Matrix.mul_assoc]
              _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
          rw [h, Matrix.diagonal_apply]
        rw [← hdiagonal, Matrix.mul_apply, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.conjTranspose_apply]
        ring
      · rw [ite_eq_right (fun h => hj h.1.symm)]
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
        rw [ite_eq_right hj, star_zero, mul_zero, mul_zero]
    · intro o _ ho
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      rw [ite_eq_right (Ne.symm ho), zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [sum_finProd]
    simp only [Equiv.symm_apply_apply]
    have h : ∀ o, ∑ y, ν o y = (localFilter (K o) ω).trace.re := by
      intro o
      rw [← trace_traceFst, trace_re_eq_sum_eigenvalues (hT o)]
    simp only [h]
    rw [← Complex.re_sum, sum_trace_localFilter hK, hω.2, Complex.one_re]
  · have hweight : ∀ e : Fin L × Fin (r * b), ∑ i, ∑ x, Complex.normSq (φ i x e) = μ e.1 e.2 := by
      rintro ⟨o, e⟩
      simp only [hφ, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hμ0 o e)]
      simp only [← Finset.mul_sum, sum_normSq_isometry (hVV o)]
      have hcolumn : ∑ i, ∑ p, Complex.normSq (W o (finProdFinEquiv (i, p)) e) = 1 := by
        rw [← sum_finProd fun s => Complex.normSq (W o s e)]
        have h := congrFun (congrFun (hWW o) e) e
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
        have h' : ((∑ s, Complex.normSq (W o s e) : ℝ) : ℂ) = 1 := by
          rw [← h]
          push_cast
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj]
        exact_mod_cast h'
      rw [hcolumn, mul_one]
    simp only [hweight]
    rw [sum_finProd, Fintype.sum_prod_type, ← Finset.sum_sub_distrib, instrumentInfo, Finset.sum_mul]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [Equiv.symm_apply_apply]
    rw [coherentInfo, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
      vnEntropy_of_diagonal (ν o) (hUU o) (hTU o), vnEntropy_of_diagonal (μ o) (hWW o) (hGW o)]

/-- **The hashing bound.** Every rate below the average coherent information after a measurement of Alice is
achievable. -/
theorem isOneWayRate_of_instrument {a b L r : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω)
    {K : Fin L → Matrix (Fin r) (Fin a) ℂ} (hK : IsInstrument K) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < instrumentInfo ω K) : IsOneWayRate ω R := by
  classical
  obtain ⟨V, φ, l, hV, hstate, hB, hl, hentropy⟩ := exists_normal_form hω hK
  set ω' : Mat (r * (L * b)) := Matrix.of fun s t => ∑ e,
    φ (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 e *
      star (φ (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 e) with hω'
  have hentry : ∀ i j x y, ω' (finProdFinEquiv (i, x)) (finProdFinEquiv (j, y)) =
      ∑ e, φ i x e * star (φ j y e) := by
    intro i j x y
    simp only [hω', Matrix.of_apply, Equiv.symm_apply_apply]
  have hrate : IsOneWayRate ω' R := by
    refine isOneWayRate_of_amplitude φ hentry hB hl hR0 ?_
    rw [hentropy]
    exact mul_lt_mul_of_pos_right hR (Real.log_pos one_lt_two)
  intro ε hε
  filter_upwards [hrate ε hε] with n hn
  obtain ⟨D, hD, hprotocol⟩ := hn
  exact ⟨D, hD, hprotocol.of_each_copy hK hV fun i j x y => (hentry i j x y).trans (hstate i j x y)⟩

/-- A property of blocks that survives spare copies has nearly the same rate for single copies. -/
theorem eventually_of_blocks {P Q : ℕ → ℕ → Prop} {l : ℕ} (hl : 0 < l) {R R' : ℝ} (hR0 : 0 ≤ R)
    (hR : l * R < R') (hblocks : ∀ m s K, Q m K → P (l * m + s) K)
    (h : ∀ᶠ m : ℕ in atTop, ∃ K : ℕ, (2 : ℝ) ^ ((m : ℝ) * R') ≤ K ∧ Q m K) :
    ∀ᶠ n : ℕ in atTop, ∃ K : ℕ, (2 : ℝ) ^ ((n : ℝ) * R) ≤ K ∧ P n K := by
  have hlarge : ∀ᶠ m : ℕ in atTop, l * R ≤ m * (R' - l * R) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hR)).eventually_ge_atTop _
  filter_upwards [(Nat.tendsto_div_const_atTop hl.ne').eventually (h.and hlarge)] with n hn
  obtain ⟨⟨K, hK, hQ⟩, hm⟩ := hn
  refine ⟨K, le_trans ?_ hK, ?_⟩
  · refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hdiv : (n : ℝ) ≤ l * ((n / l : ℕ) : ℝ) + l := by
      have h₁ := Nat.div_add_mod n l
      have h₂ := (Nat.mod_lt n hl).le
      have h₃ : n ≤ l * (n / l) + l := by omega
      exact_mod_cast h₃
    calc (n : ℝ) * R ≤ (l * ((n / l : ℕ) : ℝ) + l) * R := mul_le_mul_of_nonneg_right hdiv hR0
      _ ≤ ((n / l : ℕ) : ℝ) * R' := by nlinarith
  · have h := hblocks (n / l) (n % l) K hQ
    rwa [Nat.div_add_mod] at h

/-- One measurement on `l` copies bounds the rate from below: the direct part of the formula of Devetak and
Winter. -/
theorem le_distillableTo_of_instrument {a b : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω) {l L r : ℕ}
    (hl : 0 < l) {K : Fin L → Matrix (Fin r) (Fin (a ^ l)) ℂ} (hK : IsInstrument K) :
    ENNReal.ofReal (instrumentInfo (statePow ω l) K / l) ≤ distillableTo ω := by
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hσ : IsDensityMatrix (statePow ω l) :=
    ⟨statePow_posSemidef hω.1 l, by rw [statePow_trace, hω.2, one_pow]⟩
  by_contra hlt
  obtain ⟨c, hc, hc'⟩ := exists_between (not_le.mp hlt)
  have hctop : c ≠ ⊤ := (hc'.trans ENNReal.ofReal_lt_top).ne
  have hcR : c.toReal < instrumentInfo (statePow ω l) K / l := by
    by_contra h
    exact absurd hc' (not_lt.mpr ((ENNReal.ofReal_le_ofReal (not_lt.mp h)).trans
      (ENNReal.ofReal_toReal hctop).le))
  rw [lt_div_iff₀ hl'] at hcR
  obtain ⟨R', hR', hR''⟩ := exists_between hcR
  have hrate : IsOneWayRate ω c.toReal := by
    intro ε hε
    exact eventually_of_blocks (Q := fun m D => IsOneWayProtocol (statePow ω l) m D ε) hl ENNReal.toReal_nonneg
      (by linarith) (fun m s D h => (h.of_blocks).add hω.2 s)
      (isOneWayRate_of_instrument hσ hK ((mul_nonneg ENNReal.toReal_nonneg hl'.le).trans hR'.le) hR'' ε hε)
  have hle : ENNReal.ofReal c.toReal ≤ distillableTo ω := le_iSup₂_of_le c.toReal hrate le_rfl
  rw [ENNReal.ofReal_toReal hctop] at hle
  exact absurd hc (not_lt.mpr hle)

end DepolarizingCriterion
