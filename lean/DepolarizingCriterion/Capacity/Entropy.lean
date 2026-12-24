-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The von Neumann entropy and one inequality for block matrices

* `vnEntropy`: the von Neumann entropy of a Hermitian matrix, in nats.
* `measured_relative_entropy`: a measurement in an orthonormal basis does not raise the relative
  entropy.
* `block_entropy_bound`: a lower bound for `S(B) - S(RB)` for a state of a qubit `R` and a system `B`, in
  terms of two measurements on `B`.
-/

@[expose] public section

open scoped Matrix ComplexOrder Topology

namespace DepolarizingCriterion

/-- The von Neumann entropy `-∑ λ log λ` of a Hermitian matrix, in nats (natural logarithm), over its
eigenvalues with multiplicity. A matrix that is not Hermitian gets the value `0`. -/
noncomputable def vnEntropy {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  open Classical in
  if hA : A.IsHermitian then ∑ i, Real.negMulLog (hA.eigenvalues i) else 0

private theorem entropy_sum_roots_prod {n : Type*} [Fintype n] (l : n → ℝ) :
    ((∏ i, (Polynomial.X - Polynomial.C (l i : ℂ))).roots.map
      (fun z : ℂ => Real.negMulLog z.re)).sum =
        ∑ i, Real.negMulLog (l i) := by
  classical
  have h := Polynomial.roots_multiset_prod_X_sub_C
    (Finset.univ.val.map (fun i : n => (l i : ℂ)))
  have hs := congrArg
    (fun s : Multiset ℂ => (s.map (fun z : ℂ => Real.negMulLog z.re)).sum) h
  simpa only [Finset.prod_eq_multiset_prod, Finset.sum_eq_multiset_sum,
    Multiset.map_map, Function.comp_def, Complex.ofReal_re] using hs

/-- The entropy can be read off from any diagonalization. -/
theorem vnEntropy_of_diagonal {n : Type*} [Fintype n] [DecidableEq n] {A W : Matrix n n ℂ} (l : n → ℝ)
    (hW : Wᴴ * W = 1) (hA : A = W * Matrix.diagonal (fun i => (l i : ℂ)) * Wᴴ) :
    vnEntropy A = ∑ i, Real.negMulLog (l i) := by
  classical
  have hd :
      (Matrix.diagonal (fun i => (l i : ℂ)))ᴴ =
        Matrix.diagonal (fun i => (l i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  have hHerm : A.IsHermitian := by
    change Aᴴ = A
    rw [hA]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hd, Matrix.mul_assoc]
  have hc :
      A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (l i : ℂ)) := by
    rw [hA, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hW, one_mul,
      Matrix.charpoly_diagonal]
  have hp :
      (∏ i, (Polynomial.X - Polynomial.C (hHerm.eigenvalues i : ℂ))) =
        ∏ i, (Polynomial.X - Polynomial.C (l i : ℂ)) :=
    hHerm.charpoly_eq.symm.trans hc
  have hs := congrArg
    (fun p : Polynomial ℂ =>
      (p.roots.map (fun z : ℂ => Real.negMulLog z.re)).sum) hp
  simpa only [vnEntropy, dif_pos hHerm, entropy_sum_roots_prod] using hs

private theorem entropy_reindex_mul {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (M N : Matrix m m ℂ) :
    Matrix.reindex e e (M * N) =
      Matrix.reindex e e M * Matrix.reindex e e N := by
  ext i j
  change (∑ k : m, M (e.symm i) k * N k (e.symm j)) =
    ∑ k : n, M (e.symm i) (e.symm k) * N (e.symm k) (e.symm j)
  exact (e.symm.sum_comp
    (fun k : m => M (e.symm i) k * N k (e.symm j))).symm

private theorem entropy_reindex_conjTranspose {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (M : Matrix m m ℂ) :
    Matrix.reindex e e Mᴴ = (Matrix.reindex e e M)ᴴ := by
  ext i j
  rfl

private theorem entropy_reindex_one {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) :
    Matrix.reindex e e (1 : Matrix m m ℂ) = 1 := by
  ext i j
  change (if e.symm i = e.symm j then (1 : ℂ) else 0) =
    (if i = j then (1 : ℂ) else 0)
  by_cases hij : i = j
  · subst j
    simp
  · have hs : e.symm i ≠ e.symm j := fun hs => hij (e.symm.injective hs)
    simp only [hs, hij, if_false]

private theorem entropy_reindex_diagonal {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (l : m → ℝ) :
    Matrix.reindex e e (Matrix.diagonal (fun i => (l i : ℂ))) =
      Matrix.diagonal (fun i => (l (e.symm i) : ℂ)) := by
  ext i j
  change (if e.symm i = e.symm j then (l (e.symm i) : ℂ) else 0) =
    (if i = j then (l (e.symm i) : ℂ) else 0)
  by_cases hij : i = j
  · subst j
    simp
  · have hs : e.symm i ≠ e.symm j := fun hs => hij (e.symm.injective hs)
    simp only [hs, hij, if_false]

private theorem entropy_isHermitian_reindex_iff {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m ℂ) :
    (Matrix.reindex e e A).IsHermitian ↔ A.IsHermitian := by
  constructor
  · intro h
    change (Matrix.reindex e e A)ᴴ = Matrix.reindex e e A at h
    change Aᴴ = A
    ext i j
    have hij := congrArg (fun M : Matrix n n ℂ => M (e i) (e j)) h
    change star (A (e.symm (e j)) (e.symm (e i))) =
      A (e.symm (e i)) (e.symm (e j)) at hij
    simpa only [Equiv.symm_apply_apply, Matrix.conjTranspose_apply] using hij
  · intro h
    change Aᴴ = A at h
    change (Matrix.reindex e e A)ᴴ = Matrix.reindex e e A
    rw [← entropy_reindex_conjTranspose e A, h]

/-- The entropy does not depend on the names of the basis vectors. -/
theorem vnEntropy_reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m ℂ) : vnEntropy (Matrix.reindex e e A) = vnEntropy A := by
  classical
  by_cases hA : A.IsHermitian
  · let U : Matrix m m ℂ := hA.eigenvectorUnitary
    let l : m → ℝ := hA.eigenvalues
    have hU : Uᴴ * U = 1 := by
      simpa only [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop)
    have hdiag : A = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ := by
      simpa [U, l, Function.comp_def, Unitary.conjStarAlgAut_apply,
        Matrix.star_eq_conjTranspose] using hA.spectral_theorem
    have hUe :
        (Matrix.reindex e e U)ᴴ * Matrix.reindex e e U = 1 := by
      rw [← entropy_reindex_conjTranspose e U,
        ← entropy_reindex_mul e (Uᴴ) U, hU, entropy_reindex_one e]
    have hdiag_e :
        Matrix.reindex e e A =
          Matrix.reindex e e U *
            Matrix.diagonal (fun i => (l (e.symm i) : ℂ)) *
            (Matrix.reindex e e U)ᴴ := by
      rw [hdiag, entropy_reindex_mul, entropy_reindex_mul,
        entropy_reindex_diagonal, entropy_reindex_conjTranspose]
    rw [vnEntropy_of_diagonal (fun i => l (e.symm i)) hUe hdiag_e,
      vnEntropy_of_diagonal l hU hdiag]
    exact e.symm.sum_comp (fun i => Real.negMulLog (l i))
  · have hAe : ¬ (Matrix.reindex e e A).IsHermitian := by
      intro h
      exact hA ((entropy_isHermitian_reindex_iff e A).mp h)
    simp only [vnEntropy, dif_neg hA, dif_neg hAe]

private theorem entropy_zero {n : Type*} [Fintype n] [DecidableEq n] :
    vnEntropy (0 : Matrix n n ℂ) = 0 := by
  classical
  have hd :
      (0 : Matrix n n ℂ) =
        (1 : Matrix n n ℂ) *
          Matrix.diagonal (fun _ : n => ((0 : ℝ) : ℂ)) *
          (1 : Matrix n n ℂ)ᴴ := by
    simp
  simpa [Real.negMulLog] using
    (vnEntropy_of_diagonal (W := (1 : Matrix n n ℂ))
      (fun _ : n => 0) (by simp) hd)

/-! Scalar inequalities used in the resolvent and binary-measurement arguments. -/

private theorem entropy_weighted_young (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    2 * a * b ≤ a ^ 2 / c + c * b ^ 2 := by
  have h : 2 * a * b - c * b ^ 2 ≤ a ^ 2 / c := by
    apply (le_div_iff₀ hc).2
    nlinarith [sq_nonneg (a - c * b)]
  linarith

private theorem entropy_complex_weighted_young (a : ℝ) (z y : ℂ)
    {c : ℝ} (hc : 0 < c) :
    2 * (((a : ℂ) * z * y).re) ≤
      a ^ 2 * Complex.normSq z / c + c * Complex.normSq y := by
  have h₁ := entropy_weighted_young (a * z.re) y.re hc
  have h₂ := entropy_weighted_young (-a * z.im) y.im hc
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, zero_add, add_zero,
    Complex.normSq_apply]
  calc
    2 * (a * z.re * y.re - a * z.im * y.im) =
        2 * (a * z.re) * y.re + 2 * (-a * z.im) * y.im := by ring
    _ ≤ ((a * z.re) ^ 2 / c + c * y.re ^ 2) +
        ((-a * z.im) ^ 2 / c + c * y.im ^ 2) :=
      add_le_add h₁ h₂
    _ = a ^ 2 * (z.re * z.re + z.im * z.im) / c +
        c * (y.re * y.re + y.im * y.im) := by ring

private theorem entropy_resolvent_optimizer (p : ℝ) {c : ℝ} (hc : 0 < c) :
    (p / c) * p = p ^ 2 / c ∧
      (p / c) ^ 2 * c = p ^ 2 / c := by
  constructor <;> field_simp [hc.ne'] <;> ring

/-- The finite-sum part of the resolvent comparison. The two hypotheses are the
linear and quadratic trace identities for the optimizing Hermitian matrix. -/
private theorem entropy_resolvent_of_trace_identities
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l : ι → ℝ) (m : κ → ℝ) (z y : ι → κ → ℂ)
    {t value : ℝ}
    (hl : ∀ i, 0 ≤ l i) (hm : ∀ j, 0 < m j) (ht : 0 ≤ t)
    (hpair : (∑ i, ∑ j, (((l i : ℂ) * z i j * y i j).re)) = value)
    (hquad : (∑ i, ∑ j, (m j + t * l i) * Complex.normSq (y i j)) = value) :
    value ≤ ∑ i, ∑ j,
      l i ^ 2 * Complex.normSq (z i j) / (m j + t * l i) := by
  classical
  have hc (i : ι) (j : κ) : 0 < m j + t * l i :=
    add_pos_of_pos_of_nonneg (hm j) (mul_nonneg ht (hl i))
  have h :
      (∑ i, ∑ j, 2 * (((l i : ℂ) * z i j * y i j).re)) ≤
        ∑ i, ∑ j,
          (l i ^ 2 * Complex.normSq (z i j) / (m j + t * l i) +
            (m j + t * l i) * Complex.normSq (y i j)) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact entropy_complex_weighted_young (l i) (z i j) (y i j) (hc i j)
  have hfinal :
      2 * value ≤
        (∑ i, ∑ j,
          l i ^ 2 * Complex.normSq (z i j) / (m j + t * l i)) + value := by
    simpa only [← Finset.mul_sum, Finset.sum_add_distrib, hpair, hquad] using h
  linarith

private theorem entropy_resolvent_hasDerivAt (l : ℝ) {m t : ℝ}
    (hm : 0 < m) (ht : 0 < m + t * l) :
    HasDerivAt (fun s : ℝ => l * Real.log ((m + s * l) / m))
      (l ^ 2 / (m + t * l)) t := by
  have hlin :
      HasDerivAt (fun s : ℝ => (m + s * l) / m) (l / m) t := by
    convert! (((hasDerivAt_id t).mul_const l).const_add m).div_const m using 1 <;>
      simp
  convert ((hlin.log (div_pos ht hm).ne').const_mul l) using 1 <;>
    field_simp [hm.ne', ht.ne'] <;> ring

private theorem entropy_resolvent_integral {l m T : ℝ}
    (hl : 0 ≤ l) (hm : 0 < m) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, l ^ 2 / (m + t * l)) =
      l * Real.log ((m + T * l) / m) := by
  have hc : ∀ t ∈ Set.uIcc (0 : ℝ) T, 0 < m + t * l := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) T := by
      simpa only [Set.uIcc_of_le hT] using ht
    exact add_pos_of_pos_of_nonneg hm (mul_nonneg ht'.1 hl)
  have hcont :
      ContinuousOn (fun t : ℝ => l ^ 2 / (m + t * l))
        (Set.uIcc (0 : ℝ) T) := by
    exact continuousOn_const.div
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
      (fun t ht => (hc t ht).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => entropy_resolvent_hasDerivAt l hm (hc t ht))
    hcont.intervalIntegrable
  simpa only [zero_mul, add_zero, div_self hm.ne', Real.log_one,
    mul_zero, sub_zero] using hftc

private theorem entropy_resolvent_log_scaling {p q T : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hT : 0 < T) :
    p * Real.log ((q + T * p) / q) - p * Real.log T =
      p * Real.log (1 / T + p / q) := by
  have hc : 0 < 1 / T + p / q :=
    add_pos_of_pos_of_nonneg (one_div_pos.mpr hT) (div_nonneg hp hq.le)
  have heq : (q + T * p) / q = T * (1 / T + p / q) := by
    field_simp [hT.ne', hq.ne'] <;> ring
  rw [heq, Real.log_mul hT.ne' hc.ne']
  ring

private theorem entropy_regularized_mul_log_continuousAt_zero {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) :
    ContinuousAt (fun ε : ℝ => p * Real.log (ε + p / q)) 0 := by
  rcases eq_or_lt_of_le hp with hp0 | hp0
  · subst p
    simpa only [zero_mul] using
      (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0)
  · have harg : (0 : ℝ) + p / q ≠ 0 := by
      simpa only [zero_add] using (div_pos hp0 hq).ne'
    have hinner : ContinuousAt (fun ε : ℝ => ε + p / q) 0 :=
      continuousAt_id.add continuousAt_const
    have hlog : ContinuousAt (fun ε : ℝ => Real.log (ε + p / q)) 0 := by
      exact (Real.continuousAt_log harg).comp (x := (0 : ℝ)) hinner
    exact continuousAt_const.mul hlog

private theorem entropy_mul_log_shift {p ε : ℝ}
    (hp : 0 ≤ p) (hε : 0 < ε) :
    p * Real.log p ≤ p * Real.log (p + ε) := by
  rcases eq_or_lt_of_le hp with hp0 | hp0
  · subst p
    simp only [zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hp0 (le_add_of_nonneg_right hε.le)) hp

private theorem entropy_mul_log_div_lower {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  rcases eq_or_lt_of_le hp with hp0 | hp0
  · subst p
    simpa only [zero_sub, zero_div, zero_mul] using (neg_nonpos.mpr hq.le)
  · have h := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos hp0 hq)) hp
    have heq : p * (1 - (p / q)⁻¹) = p - q := by
      rw [inv_div]
      field_simp [hp0.ne']
      <;> ring
    rw [heq] at h
    exact h

private theorem entropy_variational_lower {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (κ : ℝ) :
    κ * p + p - q * Real.exp κ ≤ p * Real.log (p / q) := by
  rcases eq_or_lt_of_le hp with hp0 | hp0
  · subst p
    simpa only [mul_zero, zero_add, zero_sub, zero_div, zero_mul] using
      (neg_nonpos.mpr (mul_nonneg hq.le (Real.exp_pos κ).le))
  · have h := entropy_mul_log_div_lower hp (mul_pos hq (Real.exp_pos κ))
    rw [Real.log_div hp0.ne' (mul_ne_zero hq.ne' (Real.exp_pos κ).ne'),
      Real.log_mul hq.ne' (Real.exp_pos κ).ne', Real.log_exp] at h
    rw [Real.log_div hp0.ne' hq.ne']
    nlinarith

private theorem entropy_binary_logloss {a b ε g : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) (hg : 0 < g ∧ g < 1) :
    a * Real.log g + b * Real.log (1 - g) - ε ≤
      a * Real.log (a / (a + b + ε)) +
        b * Real.log (b / (a + b + ε)) := by
  have hc : 0 < a + b + ε := by linarith
  have hcomp : 0 < 1 - g := by linarith [hg.2]
  have hga := entropy_variational_lower ha hc (Real.log g)
  have hgb := entropy_variational_lower hb hc (Real.log (1 - g))
  rw [Real.exp_log hg.1] at hga
  rw [Real.exp_log hcomp] at hgb
  nlinarith

private theorem entropy_binary_phase {m r ε κ : ℝ}
    (hp : 0 ≤ m / 2 + r) (hm : 0 ≤ m / 2 - r) (hε : 0 < ε) :
    2 * κ * r + m -
        (m / 2 + ε) * (Real.exp κ + Real.exp (-κ)) ≤
      (m / 2 + r) * Real.log ((m / 2 + r) / (m / 2 + ε)) +
        (m / 2 - r) * Real.log ((m / 2 - r) / (m / 2 + ε)) := by
  have hq : 0 < m / 2 + ε := by linarith
  have hplus := entropy_variational_lower hp hq κ
  have hminus := entropy_variational_lower hm hq (-κ)
  nlinarith

private theorem entropy_binary_phase_cosh {m r ε κ : ℝ}
    (hp : 0 ≤ m / 2 + r) (hm : 0 ≤ m / 2 - r) (hε : 0 < ε) :
    2 * κ * r - m * (Real.cosh κ - 1) - 2 * ε * Real.cosh κ ≤
      (m / 2 + r) * Real.log ((m / 2 + r) / (m / 2 + ε)) +
        (m / 2 - r) * Real.log ((m / 2 - r) / (m / 2 + ε)) := by
  have hs := entropy_binary_phase (κ := κ) hp hm hε
  simp only [Real.cosh_eq]
  nlinarith only [hs]

private theorem entropy_cosh_secant {κ : ℝ} (hκ : 0 ≤ κ ∧ κ ≤ 1) :
    Real.cosh κ - 1 ≤ κ * (Real.cosh 1 - 1) := by
  have hpos : Real.exp κ ≤ (1 - κ) + κ * Real.exp 1 := by
    have hs := convexOn_exp.2
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr hκ.2) hκ.1 (by ring : (1 - κ) + κ = 1)
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] using hs
  have hneg : Real.exp (-κ) ≤ (1 - κ) + κ * Real.exp (-1) := by
    have hs := convexOn_exp.2
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (sub_nonneg.mpr hκ.2) hκ.1 (by ring : (1 - κ) + κ = 1)
    simpa only [smul_eq_mul, mul_zero, mul_neg_one, zero_add,
      Real.exp_zero, mul_one] using hs
  simp only [Real.cosh_eq]
  nlinarith only [hpos, hneg]

private theorem entropy_binary_phase_effect {m r ε κ : ℝ}
    (hp : 0 ≤ m / 2 + r) (hm : 0 ≤ m / 2 - r) (hε : 0 < ε)
    (hκ : 0 ≤ κ ∧ κ ≤ 1) :
    κ * (2 * r - (Real.cosh 1 - 1) * m) - 2 * ε * Real.cosh κ ≤
      (m / 2 + r) * Real.log ((m / 2 + r) / (m / 2 + ε)) +
        (m / 2 - r) * Real.log ((m / 2 - r) / (m / 2 + ε)) := by
  have hs := entropy_binary_phase_cosh (κ := κ) hp hm hε
  have hm0 : 0 ≤ m := by linarith
  have hc := mul_le_mul_of_nonneg_left (entropy_cosh_secant hκ) hm0
  nlinarith only [hs, hc]

private theorem entropy_resolvent_intervalIntegrable {p q T : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ => p ^ 2 / (q + t * p))
      MeasureTheory.volume 0 T := by
  have hc : ∀ t ∈ Set.uIcc (0 : ℝ) T, 0 < q + t * p := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) T := by
      simpa only [Set.uIcc_of_le hT] using ht
    exact add_pos_of_pos_of_nonneg hq (mul_nonneg ht'.1 hp)
  have hcont :
      ContinuousOn (fun t : ℝ => p ^ 2 / (q + t * p))
        (Set.uIcc (0 : ℝ) T) := by
    exact continuousOn_const.div
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
      (fun t ht => (hc t ht).ne')
  exact hcont.intervalIntegrable

private theorem entropy_continuousAt_finset_sum {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ) {x : ℝ}
    (hf : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun ε : ℝ => ∑ i ∈ s, f i ε) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x)
  | @insert i s hi ih =>
      have hadd := (hf i).add ih
      have heq :
          (f i + fun ε : ℝ => ∑ j ∈ s, f j ε) =
            (fun ε : ℝ => f i ε + ∑ j ∈ s, f j ε) := by
        funext ε
        simp only [Pi.add_apply]
      rw [heq] at hadd
      simpa only [Finset.sum_insert hi] using hadd

/-- Integrate a finite resolvent comparison and remove its common logarithmic
divergence. Weights on the right need not be nonnegative for this analytic step. -/
private theorem entropy_log_comparison_of_resolvent
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p q : ι → ℝ) (a b w : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 < b k)
    (hmass : (∑ i, p i) = ∑ k, w k * a k)
    (hres : ∀ t : ℝ, 0 ≤ t →
      (∑ i, p i ^ 2 / (q i + t * p i)) ≤
        ∑ k, w k * (a k ^ 2 / (b k + t * a k))) :
    (∑ i, p i * Real.log (p i / q i)) ≤
      ∑ k, w k * (a k * Real.log (a k / b k)) := by
  classical
  have hintegrated (T : ℝ) (hT : 0 ≤ T) :
      (∑ i, p i * Real.log ((q i + T * p i) / q i)) ≤
        ∑ k, w k * (a k * Real.log ((b k + T * a k) / b k)) := by
    have hpi (i : ι) :
        IntervalIntegrable (fun t : ℝ => p i ^ 2 / (q i + t * p i))
          MeasureTheory.volume 0 T :=
      entropy_resolvent_intervalIntegrable (hp i) (hq i) hT
    have hqi (k : κ) :
        IntervalIntegrable (fun t : ℝ => w k * (a k ^ 2 / (b k + t * a k)))
          MeasureTheory.volume 0 T :=
      (entropy_resolvent_intervalIntegrable (ha k) (hb k) hT).const_mul (w k)
    have hPi :
        IntervalIntegrable (fun t : ℝ => ∑ i, p i ^ 2 / (q i + t * p i))
          MeasureTheory.volume 0 T := by
      have h := IntervalIntegrable.sum Finset.univ (fun i _ => hpi i)
      have heq :
          (∑ i : ι, (fun t : ℝ => p i ^ 2 / (q i + t * p i))) =
            (fun t : ℝ => ∑ i, p i ^ 2 / (q i + t * p i)) := by
        funext t
        simp only [Finset.sum_apply]
      rw [heq] at h
      exact h
    have hQi :
        IntervalIntegrable (fun t : ℝ =>
          ∑ k, w k * (a k ^ 2 / (b k + t * a k)))
          MeasureTheory.volume 0 T := by
      have h := IntervalIntegrable.sum Finset.univ (fun k _ => hqi k)
      have heq :
          (∑ k : κ, (fun t : ℝ => w k * (a k ^ 2 / (b k + t * a k)))) =
            (fun t : ℝ => ∑ k, w k * (a k ^ 2 / (b k + t * a k))) := by
        funext t
        simp only [Finset.sum_apply]
      rw [heq] at h
      exact h
    have hmono := intervalIntegral.integral_mono_on hT hPi hQi
      (fun t ht => hres t ht.1)
    have hleft :
        (∫ t in (0 : ℝ)..T, ∑ i, p i ^ 2 / (q i + t * p i)) =
          ∑ i, p i * Real.log ((q i + T * p i) / q i) := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => hpi i)]
      apply Finset.sum_congr rfl
      intro i _
      exact entropy_resolvent_integral (hp i) (hq i) hT
    have hright :
        (∫ t in (0 : ℝ)..T, ∑ k, w k * (a k ^ 2 / (b k + t * a k))) =
          ∑ k, w k * (a k * Real.log ((b k + T * a k) / b k)) := by
      rw [intervalIntegral.integral_finsetSum (fun k _ => hqi k)]
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul,
        entropy_resolvent_integral (ha k) (hb k) hT]
    rw [hleft, hright] at hmono
    exact hmono
  have hscaled (ε : ℝ) (hε : 0 < ε) :
      (∑ i, p i * Real.log (ε + p i / q i)) ≤
        ∑ k, w k * (a k * Real.log (ε + a k / b k)) := by
    have hT : 0 < 1 / ε := one_div_pos.mpr hε
    have h := sub_le_sub_right (hintegrated (1 / ε) hT.le)
      ((∑ i, p i) * Real.log (1 / ε))
    have hleft :
        (∑ i, p i * Real.log ((q i + (1 / ε) * p i) / q i)) -
            (∑ i, p i) * Real.log (1 / ε) =
          ∑ i, p i * Real.log (ε + p i / q i) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simpa only [one_div, inv_inv] using
        entropy_resolvent_log_scaling (hp i) (hq i) hT
    have hright :
        (∑ k, w k * (a k * Real.log ((b k + (1 / ε) * a k) / b k))) -
            (∑ i, p i) * Real.log (1 / ε) =
          ∑ k, w k * (a k * Real.log (ε + a k / b k)) := by
      rw [hmass, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      calc
        w k * (a k * Real.log ((b k + (1 / ε) * a k) / b k)) -
            (w k * a k) * Real.log (1 / ε) =
          w k * (a k * Real.log ((b k + (1 / ε) * a k) / b k) -
            a k * Real.log (1 / ε)) := by ring
        _ = w k * (a k * Real.log (ε + a k / b k)) := by
          congr 1
          simpa only [one_div, inv_inv] using
            entropy_resolvent_log_scaling (ha k) (hb k) hT
    rw [hleft, hright] at h
    exact h
  have hLc :
      ContinuousAt (fun ε : ℝ => ∑ i, p i * Real.log (ε + p i / q i)) 0 := by
    exact entropy_continuousAt_finset_sum Finset.univ
      (fun i ε => p i * Real.log (ε + p i / q i))
      (fun i => entropy_regularized_mul_log_continuousAt_zero (hp i) (hq i))
  have hRc :
      ContinuousAt (fun ε : ℝ =>
        ∑ k, w k * (a k * Real.log (ε + a k / b k))) 0 := by
    exact entropy_continuousAt_finset_sum Finset.univ
      (fun k ε => w k * (a k * Real.log (ε + a k / b k)))
      (fun k => continuousAt_const.mul
        (entropy_regularized_mul_log_continuousAt_zero (ha k) (hb k)))
  have hevent :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        (∑ i, p i * Real.log (ε + p i / q i)) ≤
          ∑ k, w k * (a k * Real.log (ε + a k / b k)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hscaled ε hε
  have hlimL := hLc.tendsto.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hlimR := hRc.tendsto.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa only [zero_add] using
    (le_of_tendsto_of_tendsto hlimL hlimR hevent)

/-- The spectral relative-entropy sum only needs row normalization of the
transition weights. Zero eigenvalues are handled before expanding the logarithm. -/
private theorem entropy_weighted_log_div
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l : ι → ℝ) (m : κ → ℝ) (P : ι → κ → ℝ)
    (hm : ∀ j, 0 < m j) (hrow : ∀ i, (∑ j, P i j) = 1) :
    (∑ i, ∑ j, P i j * (l i * Real.log (l i / m j))) =
      (∑ i, l i * Real.log (l i)) -
        ∑ j, Real.log (m j) * (∑ i, l i * P i j) := by
  classical
  have heach (i : ι) (j : κ) :
      l i * Real.log (l i / m j) =
        l i * Real.log (l i) - l i * Real.log (m j) := by
    by_cases hi : l i = 0
    · simp [hi]
    · rw [Real.log_div hi (hm j).ne']
      ring
  calc
    (∑ i, ∑ j, P i j * (l i * Real.log (l i / m j))) =
        (∑ i, ∑ j, P i j * (l i * Real.log (l i))) -
          ∑ i, ∑ j, P i j * (l i * Real.log (m j)) := by
      simp_rw [heach, mul_sub, Finset.sum_sub_distrib]
    _ = (∑ i, l i * Real.log (l i)) -
        ∑ j, Real.log (m j) * (∑ i, l i * P i j) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul, hrow i, one_mul]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring

/-! Positivity of measurement outcomes, including strict positivity for a positive-definite
reference matrix and a unitary measurement basis. -/

private theorem entropy_measurement_diagonal {n : Type*}
    [Fintype n] [DecidableEq n] (R W : Matrix n n ℂ) (f : n) :
    (Wᴴ * R * W) f f =
      star (fun i => W i f) ⬝ᵥ (R *ᵥ (fun i => W i f)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem entropy_measurement_nonneg {n : Type*}
    [Fintype n] [DecidableEq n] {R : Matrix n n ℂ}
    (hR : R.PosSemidef) (W : Matrix n n ℂ) (f : n) :
    0 ≤ ((Wᴴ * R * W) f f).re := by
  rw [entropy_measurement_diagonal]
  exact hR.re_dotProduct_nonneg _

private theorem entropy_measurement_pos {n : Type*}
    [Fintype n] [DecidableEq n] {S W : Matrix n n ℂ}
    (hS : S.PosDef) (hW : Wᴴ * W = 1) (f : n) :
    0 < ((Wᴴ * S * W) f f).re := by
  have hcol : (fun i => W i f) ≠ 0 := by
    intro hz
    have hzero : ∀ i, W i f = 0 := fun i => congrFun hz i
    have hd := congrArg (fun M : Matrix n n ℂ => M f f) hW
    simp [Matrix.mul_apply, hzero] at hd
  rw [entropy_measurement_diagonal]
  exact hS.re_dotProduct_pos hcol

private theorem entropy_conj_diagonal {n : Type*}
    [Fintype n] [DecidableEq n] {A U : Matrix n n ℂ}
    (l : n → ℝ) (hU : Uᴴ * U = 1)
    (hA : A = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ) :
    Uᴴ * A * U = Matrix.diagonal (fun i => (l i : ℂ)) := by
  rw [hA]
  calc
    Uᴴ * (U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ) * U =
        (Uᴴ * U) * Matrix.diagonal (fun i => (l i : ℂ)) * (Uᴴ * U) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (l i : ℂ)) := by
      rw [hU, Matrix.one_mul, Matrix.mul_one]

private theorem entropy_diagonal_conj_apply {n : Type*}
    [Fintype n] [DecidableEq n] (l : n → ℝ) (Z : Matrix n n ℂ) (j : n) :
    ((Zᴴ * Matrix.diagonal (fun i => (l i : ℂ)) * Z) j j).re =
      ∑ i, l i * Complex.normSq (Z i j) := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  calc
    (star (Z i j) * (l i : ℂ) * Z i j).re =
        ((l i : ℂ) * (Z i j * star (Z i j))).re := by
      congr 1
      ring
    _ = l i * Complex.normSq (Z i j) := by
      simp only [Complex.star_def, Complex.mul_conj, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]

private theorem entropy_measurement_of_diagonal {n : Type*}
    [Fintype n] [DecidableEq n] {A U : Matrix n n ℂ}
    (l : n → ℝ)
    (hA : A = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ)
    (V : Matrix n n ℂ) (j : n) :
    ((Vᴴ * A * V) j j).re =
      ∑ i, l i * Complex.normSq ((Uᴴ * V) i j) := by
  have heq :
      Vᴴ * A * V =
        (Uᴴ * V)ᴴ * Matrix.diagonal (fun i => (l i : ℂ)) * (Uᴴ * V) := by
    rw [hA]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [heq]
  exact entropy_diagonal_conj_apply l (Uᴴ * V) j

private theorem entropy_transition_rows {n : Type*}
    [Fintype n] [DecidableEq n] {U V : Matrix n n ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (i : n) :
    (∑ j, Complex.normSq ((Uᴴ * V) i j)) = 1 := by
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hZ : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      (Uᴴ * V) * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVr, Matrix.mul_one, hU]
  have hi := congrArg (fun M : Matrix n n ℂ => (M i i).re) hZ
  have hone : ((1 : Matrix n n ℂ) i i).re = 1 := by
    simp
  change (∑ j, (Uᴴ * V) i j * star ((Uᴴ * V) i j)).re =
    ((1 : Matrix n n ℂ) i i).re at hi
  rw [Complex.re_sum, hone] at hi
  have hnorm (z : ℂ) : (z * star z).re = Complex.normSq z := by
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  simpa only [hnorm] using hi

private theorem entropy_measurement_sum_of_diagonal {n : Type*}
    [Fintype n] [DecidableEq n] {A U V : Matrix n n ℂ}
    (l : n → ℝ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hA : A = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ) :
    (∑ j, ((Vᴴ * A * V) j j).re) = ∑ i, l i := by
  classical
  calc
    (∑ j, ((Vᴴ * A * V) j j).re) =
        ∑ j, ∑ i, l i * Complex.normSq ((Uᴴ * V) i j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact entropy_measurement_of_diagonal l hA V j
    _ = ∑ i, l i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, entropy_transition_rows hU hV i, mul_one]

/-- A trace against a diagonalized matrix, with no positivity assumption. -/
private theorem entropy_trace_of_diagonal {n : Type*}
    [Fintype n] [DecidableEq n] {A U : Matrix n n ℂ}
    (l : n → ℝ)
    (hA : A = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ)
    (X : Matrix n n ℂ) :
    (Matrix.trace (A * X)).re =
      ∑ i, l i * ((Uᴴ * X * U) i i).re := by
  classical
  have hcycle :
      Matrix.trace (A * X) =
        Matrix.trace
          (Matrix.diagonal (fun i => (l i : ℂ)) * (Uᴴ * X * U)) := by
    rw [hA]
    calc
      Matrix.trace (U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ * X) =
          Matrix.trace
            (U * (Matrix.diagonal (fun i => (l i : ℂ)) * (Uᴴ * X))) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.trace
          ((Matrix.diagonal (fun i => (l i : ℂ)) * (Uᴴ * X)) * U) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace
          (Matrix.diagonal (fun i => (l i : ℂ)) * (Uᴴ * X * U)) := by
        simp only [Matrix.mul_assoc]
  rw [hcycle]
  change
    (∑ i, (Matrix.diagonal (fun i => (l i : ℂ)) * (Uᴴ * X * U)) i i).re =
      ∑ i, l i * ((Uᴴ * X * U) i i).re
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diagonal_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private theorem entropy_pair_sum {n : Type*}
    [Fintype n] [DecidableEq n] (l : n → ℝ) (Z Y : Matrix n n ℂ) :
    (∑ i, ∑ j, (((l i : ℂ) * Z i j * Y j i).re)) =
      ∑ i, l i * ((Z * Y) i i).re := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, (((l i : ℂ) * Z i j * Y j i).re)) =
        ((l i : ℂ) * ∑ j, Z i j * Y j i).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [mul_assoc]
    _ = l i * ((Z * Y) i i).re := by
      change ((l i : ℂ) * ((Z * Y) i i)).re =
        l i * ((Z * Y) i i).re
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]

/-- The linear trace identity for a real diagonal observable in the measurement basis. -/
private theorem entropy_resolvent_linear_identity {n : Type*}
    [Fintype n] [DecidableEq n] {R U V W : Matrix n n ℂ}
    (l x : n → ℝ) (hV : Vᴴ * V = 1)
    (hdiagR : R = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ) :
    (∑ i, ∑ j,
      (((l i : ℂ) * (Uᴴ * V) i j *
        (Vᴴ * (W * Matrix.diagonal (fun f => (x f : ℂ)) * Wᴴ) * U) j i).re)) =
      ∑ f, x f * ((Wᴴ * R * W) f f).re := by
  classical
  let X : Matrix n n ℂ :=
    W * Matrix.diagonal (fun f => (x f : ℂ)) * Wᴴ
  change
    (∑ i, ∑ j, (((l i : ℂ) * (Uᴴ * V) i j * (Vᴴ * X * U) j i).re)) =
      ∑ f, x f * ((Wᴴ * R * W) f f).re
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hprod : (Uᴴ * V) * (Vᴴ * X * U) = Uᴴ * X * U := by
    calc
      (Uᴴ * V) * (Vᴴ * X * U) = Uᴴ * (V * Vᴴ) * X * U := by
        simp only [Matrix.mul_assoc]
      _ = Uᴴ * X * U := by rw [hVr, Matrix.mul_one]
  calc
    (∑ i, ∑ j, (((l i : ℂ) * (Uᴴ * V) i j * (Vᴴ * X * U) j i).re)) =
        ∑ i, l i * ((Uᴴ * X * U) i i).re := by
      rw [entropy_pair_sum, hprod]
    _ = (Matrix.trace (R * X)).re :=
      (entropy_trace_of_diagonal l hdiagR X).symm
    _ = (Matrix.trace (X * R)).re :=
      congrArg Complex.re (Matrix.trace_mul_comm R X)
    _ = ∑ f, x f * ((Wᴴ * R * W) f f).re :=
      entropy_trace_of_diagonal (U := W) x rfl R

/-- The remaining quadratic trace identity. Here `X = W diag(x) Wᴴ` is Hermitian;
the two summands on the left are the spectral expressions for
`Tr(S X²)` and `t Tr(R X²)`. -/
private theorem entropy_resolvent_quadratic_identity {n : Type*}
    [Fintype n] [DecidableEq n] {R S U V W : Matrix n n ℂ}
    (l m x : n → ℝ) (t : ℝ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    (hdiagR : R = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ)
    (hdiagS : S = V * Matrix.diagonal (fun j => (m j : ℂ)) * Vᴴ) :
    (∑ i, ∑ j, (m j + t * l i) *
      Complex.normSq
        ((Vᴴ * (W * Matrix.diagonal (fun f => (x f : ℂ)) * Wᴴ) * U) j i)) =
      ∑ f, x f ^ 2 *
        (((Wᴴ * S * W) f f).re + t * ((Wᴴ * R * W) f f).re) := by
  classical
  let X : Matrix n n ℂ :=
    W * Matrix.diagonal (fun f => (x f : ℂ)) * Wᴴ
  let Y : Matrix n n ℂ := Vᴴ * X * U
  have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hd :
      (Matrix.diagonal (fun f => (x f : ℂ)))ᴴ =
        Matrix.diagonal (fun f => (x f : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  have hX : Xᴴ = X := by
    dsimp only [X]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hd, Matrix.mul_assoc]
  have hdd :
      Matrix.diagonal (fun f => (x f : ℂ)) *
          Matrix.diagonal (fun f => (x f : ℂ)) =
        Matrix.diagonal (fun f => ((x f ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext f
    simp [pow_two]
  have hXX :
      X * X =
        W * Matrix.diagonal (fun f => ((x f ^ 2 : ℝ) : ℂ)) * Wᴴ := by
    calc
      X * X =
          W * Matrix.diagonal (fun f => (x f : ℂ)) * (Wᴴ * W) *
            Matrix.diagonal (fun f => (x f : ℂ)) * Wᴴ := by
        dsimp only [X]
        simp only [Matrix.mul_assoc]
      _ = W *
          (Matrix.diagonal (fun f => (x f : ℂ)) *
            Matrix.diagonal (fun f => (x f : ℂ))) * Wᴴ := by
        rw [hW]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun f => ((x f ^ 2 : ℝ) : ℂ)) * Wᴴ := by
        rw [hdd]
  have hYcol : Yᴴ * Y = Uᴴ * (X * X) * U := by
    calc
      Yᴴ * Y = Uᴴ * X * (V * Vᴴ) * X * U := by
        dsimp only [Y]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hX, Matrix.mul_assoc]
      _ = Uᴴ * (X * X) * U := by
        rw [hVr]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hYrow : Y * Yᴴ = Vᴴ * (X * X) * V := by
    calc
      Y * Yᴴ = Vᴴ * X * (U * Uᴴ) * X * V := by
        dsimp only [Y]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hX, Matrix.mul_assoc]
      _ = Vᴴ * (X * X) * V := by
        rw [hUr]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hcol (i : n) :
      (∑ j, Complex.normSq (Y j i)) = ((Uᴴ * (X * X) * U) i i).re := by
    rw [← hYcol, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.conjTranspose_apply]
    simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hrow (j : n) :
      (∑ i, Complex.normSq (Y j i)) = ((Vᴴ * (X * X) * V) j j).re := by
    rw [← hYrow, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.conjTranspose_apply]
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hSsum :
      (∑ i, ∑ j, m j * Complex.normSq (Y j i)) =
        ∑ f, x f ^ 2 * ((Wᴴ * S * W) f f).re := by
    calc
      (∑ i, ∑ j, m j * Complex.normSq (Y j i)) =
          ∑ j, ∑ i, m j * Complex.normSq (Y j i) := by
        rw [Finset.sum_comm]
      _ = ∑ j, m j * ((Vᴴ * (X * X) * V) j j).re := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum, hrow j]
      _ = (Matrix.trace (S * (X * X))).re :=
        (entropy_trace_of_diagonal m hdiagS (X * X)).symm
      _ = (Matrix.trace ((X * X) * S)).re :=
        congrArg Complex.re (Matrix.trace_mul_comm S (X * X))
      _ = ∑ f, x f ^ 2 * ((Wᴴ * S * W) f f).re :=
        entropy_trace_of_diagonal (U := W) (fun f => x f ^ 2) hXX S
  have hRsum :
      (∑ i, ∑ j, l i * Complex.normSq (Y j i)) =
        ∑ f, x f ^ 2 * ((Wᴴ * R * W) f f).re := by
    calc
      (∑ i, ∑ j, l i * Complex.normSq (Y j i)) =
          ∑ i, l i * ((Uᴴ * (X * X) * U) i i).re := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, hcol i]
      _ = (Matrix.trace (R * (X * X))).re :=
        (entropy_trace_of_diagonal l hdiagR (X * X)).symm
      _ = (Matrix.trace ((X * X) * R)).re :=
        congrArg Complex.re (Matrix.trace_mul_comm R (X * X))
      _ = ∑ f, x f ^ 2 * ((Wᴴ * R * W) f f).re :=
        entropy_trace_of_diagonal (U := W) (fun f => x f ^ 2) hXX R
  change (∑ i, ∑ j, (m j + t * l i) * Complex.normSq (Y j i)) = _
  calc
    (∑ i, ∑ j, (m j + t * l i) * Complex.normSq (Y j i)) =
        (∑ i, ∑ j, m j * Complex.normSq (Y j i)) +
          t * (∑ i, ∑ j, l i * Complex.normSq (Y j i)) := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∑ f, x f ^ 2 * ((Wᴴ * S * W) f f).re) +
        t * (∑ f, x f ^ 2 * ((Wᴴ * R * W) f f).re) := by
      rw [hSsum, hRsum]
    _ = ∑ f, x f ^ 2 *
        (((Wᴴ * S * W) f f).re + t * ((Wᴴ * R * W) f f).re) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      ring

/-- The remaining matrix step of the measurement proof: the quadratic resolvent comparison,
before integration. Its proof uses the optimizing matrix
`W * diagonal (p / (q + t * p)) * Wᴴ` and the two trace identities. -/
private theorem entropy_measured_resolvent {n : Type*}
    [Fintype n] [DecidableEq n] {R S W : Matrix n n ℂ}
    (hR : R.PosSemidef) (hS : S.PosDef) (hW : Wᴴ * W = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ f, ((Wᴴ * R * W) f f).re ^ 2 /
      (((Wᴴ * S * W) f f).re + t * ((Wᴴ * R * W) f f).re)) ≤
      ∑ i, ∑ j,
        Complex.normSq
          (((hR.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
            (hS.1.eigenvectorUnitary : Matrix n n ℂ)) i j) *
          (hR.1.eigenvalues i ^ 2 /
            (hS.1.eigenvalues j + t * hR.1.eigenvalues i)) := by
  classical
  let U : Matrix n n ℂ := hR.1.eigenvectorUnitary
  let V : Matrix n n ℂ := hS.1.eigenvectorUnitary
  let l : n → ℝ := hR.1.eigenvalues
  let m : n → ℝ := hS.1.eigenvalues
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hR.1.eigenvectorUnitary.prop)
  have hV : Vᴴ * V = 1 := by
    simpa only [V, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hS.1.eigenvectorUnitary.prop)
  have hdiagR : R = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ := by
    simpa [U, l, Function.comp_def, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hR.1.spectral_theorem
  have hdiagS : S = V * Matrix.diagonal (fun j => (m j : ℂ)) * Vᴴ := by
    simpa [V, m, Function.comp_def, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hS.1.spectral_theorem
  have hl : ∀ i, 0 ≤ l i := fun i => hR.eigenvalues_nonneg i
  have hSdiag : Vᴴ * S * V = Matrix.diagonal (fun j => (m j : ℂ)) :=
    entropy_conj_diagonal m hV hdiagS
  have hm : ∀ j, 0 < m j := by
    intro j
    have hj := entropy_measurement_pos hS hV j
    rw [hSdiag] at hj
    simpa only [Matrix.diagonal_apply_eq, Complex.ofReal_re] using hj
  let p : n → ℝ := fun f => ((Wᴴ * R * W) f f).re
  let q : n → ℝ := fun f => ((Wᴴ * S * W) f f).re
  have hp : ∀ f, 0 ≤ p f := fun f => entropy_measurement_nonneg hR W f
  have hq : ∀ f, 0 < q f := fun f => entropy_measurement_pos hS hW f
  have hc : ∀ f, 0 < q f + t * p f :=
    fun f => add_pos_of_pos_of_nonneg (hq f) (mul_nonneg ht (hp f))
  let x : n → ℝ := fun f => p f / (q f + t * p f)
  let X : Matrix n n ℂ :=
    W * Matrix.diagonal (fun f => (x f : ℂ)) * Wᴴ
  let Z : Matrix n n ℂ := Uᴴ * V
  let Y : Matrix n n ℂ := Vᴴ * X * U
  let value : ℝ := ∑ f, p f ^ 2 / (q f + t * p f)
  have hlinear :
      (∑ i, ∑ j, (((l i : ℂ) * Z i j * Y j i).re)) = value := by
    calc
      (∑ i, ∑ j, (((l i : ℂ) * Z i j * Y j i).re)) =
          ∑ f, x f * p f :=
        entropy_resolvent_linear_identity
          (U := U) (V := V) (W := W) l x hV hdiagR
      _ = value := by
        apply Finset.sum_congr rfl
        intro f _
        exact (entropy_resolvent_optimizer (p f) (hc f)).1
  have hquadratic :
      (∑ i, ∑ j, (m j + t * l i) * Complex.normSq (Y j i)) = value := by
    calc
      (∑ i, ∑ j, (m j + t * l i) * Complex.normSq (Y j i)) =
          ∑ f, x f ^ 2 * (q f + t * p f) :=
        entropy_resolvent_quadratic_identity
          l m x t hU hV hW hdiagR hdiagS
      _ = value := by
        apply Finset.sum_congr rfl
        intro f _
        exact (entropy_resolvent_optimizer (p f) (hc f)).2
  have hcomparison :=
    entropy_resolvent_of_trace_identities l m
      (fun i j => Z i j) (fun i j => Y j i)
      hl hm ht hlinear hquadratic
  change value ≤
    ∑ i, ∑ j, Complex.normSq (Z i j) * (l i ^ 2 / (m j + t * l i))
  calc
    value ≤ ∑ i, ∑ j,
        l i ^ 2 * Complex.normSq (Z i j) / (m j + t * l i) := hcomparison
    _ = ∑ i, ∑ j,
        Complex.normSq (Z i j) * (l i ^ 2 / (m j + t * l i)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- **A measurement does not raise the relative entropy.** Let `R ≥ 0` and `S > 0`, and let the columns
`f` of `W` be an orthonormal basis. With `p f = ⟨f, R f⟩` and `q f = ⟨f, S f⟩` we have
`∑ p log (p / q) ≤ Tr R log R - Tr R log S`. The last trace is written in the eigenbasis of `S`. -/
theorem measured_relative_entropy {n : Type*} [Fintype n] [DecidableEq n] {R S W : Matrix n n ℂ}
    (hR : R.PosSemidef) (hS : S.PosDef) (hW : Wᴴ * W = 1) :
    ∑ f, ((Wᴴ * R * W) f f).re * Real.log (((Wᴴ * R * W) f f).re / ((Wᴴ * S * W) f f).re) ≤
      -vnEntropy R - ∑ j, Real.log (hS.1.eigenvalues j) *
        (((hS.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * R *
          (hS.1.eigenvectorUnitary : Matrix n n ℂ)) j j).re := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · letI := hn
    simp [vnEntropy]
  · letI := hn
    by_cases hzero : R = 0
    · subst R
      simp [entropy_zero]
    · have hp : ∀ f, 0 ≤ ((Wᴴ * R * W) f f).re :=
        fun f => entropy_measurement_nonneg hR W f
      have hq : ∀ f, 0 < ((Wᴴ * S * W) f f).re :=
        fun f => entropy_measurement_pos hS hW f
      let U : Matrix n n ℂ := hR.1.eigenvectorUnitary
      let V : Matrix n n ℂ := hS.1.eigenvectorUnitary
      let l : n → ℝ := hR.1.eigenvalues
      let m : n → ℝ := hS.1.eigenvalues
      have hU : Uᴴ * U = 1 := by
        simpa only [U, Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff'.mp hR.1.eigenvectorUnitary.prop)
      have hV : Vᴴ * V = 1 := by
        simpa only [V, Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff'.mp hS.1.eigenvectorUnitary.prop)
      have hdiagR : R = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ := by
        simpa [U, l, Function.comp_def, Unitary.conjStarAlgAut_apply,
          Matrix.star_eq_conjTranspose] using hR.1.spectral_theorem
      have hdiagS : S = V * Matrix.diagonal (fun j => (m j : ℂ)) * Vᴴ := by
        simpa [V, m, Function.comp_def, Unitary.conjStarAlgAut_apply,
          Matrix.star_eq_conjTranspose] using hS.1.spectral_theorem
      have hl : ∀ i, 0 ≤ l i := fun i => hR.eigenvalues_nonneg i
      have hSdiag : Vᴴ * S * V = Matrix.diagonal (fun j => (m j : ℂ)) :=
        entropy_conj_diagonal m hV hdiagS
      have hm : ∀ j, 0 < m j := by
        intro j
        have hj := entropy_measurement_pos hS hV j
        rw [hSdiag] at hj
        simpa only [Matrix.diagonal_apply_eq, Complex.ofReal_re] using hj
      have hmass :
          (∑ f, ((Wᴴ * R * W) f f).re) =
            ∑ k : n × n, Complex.normSq ((Uᴴ * V) k.1 k.2) * l k.1 := by
        rw [entropy_measurement_sum_of_diagonal l hU hW hdiagR,
          Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        change l i = ∑ j : n, Complex.normSq ((Uᴴ * V) i j) * l i
        rw [← Finset.sum_mul, entropy_transition_rows hU hV i, one_mul]
      have hbnd := entropy_log_comparison_of_resolvent
        (fun f => ((Wᴴ * R * W) f f).re)
        (fun f => ((Wᴴ * S * W) f f).re)
        (fun k : n × n => l k.1)
        (fun k : n × n => m k.2)
        (fun k : n × n => Complex.normSq ((Uᴴ * V) k.1 k.2))
        hp hq (fun k => hl k.1) (fun k => hm k.2) hmass
        (by
          intro t ht
          simpa only [Fintype.sum_prod_type] using
            entropy_measured_resolvent hR hS hW t ht)
      have hlogs := entropy_weighted_log_div l m
        (fun i j => Complex.normSq ((Uᴴ * V) i j)) hm
        (entropy_transition_rows hU hV)
      have hent : -vnEntropy R = ∑ i, l i * Real.log (l i) := by
        rw [vnEntropy_of_diagonal l hU hdiagR, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Real.negMulLog, Real.log_inv]
        ring
      have hmeasure (j : n) :
          ((Vᴴ * R * V) j j).re =
            ∑ i, l i * Complex.normSq ((Uᴴ * V) i j) :=
        entropy_measurement_of_diagonal l hdiagR V j
      rw [Fintype.sum_prod_type, hlogs, ← hent] at hbnd
      simpa only [← hmeasure] using hbnd

/-- Applying a real function to a diagonalization does not depend on the
chosen unitary eigenbasis. No continuity or positivity is needed. -/
private theorem entropy_diagonal_function_eq {n : Type*}
    [Fintype n] [DecidableEq n] {A U V : Matrix n n ℂ}
    (l m : n → ℝ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hAU : A = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ)
    (hAV : A = V * Matrix.diagonal (fun i => (m i : ℂ)) * Vᴴ)
    (f : ℝ → ℝ) :
    U * Matrix.diagonal (fun i => (f (l i) : ℂ)) * Uᴴ =
      V * Matrix.diagonal (fun i => (f (m i) : ℂ)) * Vᴴ := by
  classical
  have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hlink :
      Matrix.diagonal (fun i => (l i : ℂ)) * (Uᴴ * V) =
        (Uᴴ * V) * Matrix.diagonal (fun i => (m i : ℂ)) := by
    calc
      Matrix.diagonal (fun i => (l i : ℂ)) * (Uᴴ * V) =
          (Uᴴ * A * U) * (Uᴴ * V) := by
        rw [entropy_conj_diagonal l hU hAU]
      _ = Uᴴ * A * (U * Uᴴ) * V := by
        simp only [Matrix.mul_assoc]
      _ = Uᴴ * A * V := by
        rw [hUr, Matrix.mul_one]
      _ = Uᴴ * (V * Vᴴ) * A * V := by
        rw [hVr, Matrix.mul_one]
      _ = (Uᴴ * V) * (Vᴴ * A * V) := by
        simp only [Matrix.mul_assoc]
      _ = (Uᴴ * V) * Matrix.diagonal (fun i => (m i : ℂ)) := by
        rw [entropy_conj_diagonal m hV hAV]
  have hentry (i j : n) :
      (l i : ℂ) * (Uᴴ * V) i j = (Uᴴ * V) i j * (m j : ℂ) := by
    have hij := congrArg (fun M : Matrix n n ℂ => M i j) hlink
    simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using hij
  have hflink :
      Matrix.diagonal (fun i => (f (l i) : ℂ)) * (Uᴴ * V) =
        (Uᴴ * V) * Matrix.diagonal (fun i => (f (m i) : ℂ)) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hz : (Uᴴ * V) i j = 0
    · rw [hz, mul_zero, zero_mul]
    · have heq :
          (l i : ℂ) * (Uᴴ * V) i j =
            (m j : ℂ) * (Uᴴ * V) i j :=
        (hentry i j).trans (mul_comm _ _)
      have he : (l i : ℂ) = (m j : ℂ) := mul_right_cancel₀ hz heq
      have hre : l i = m j := by
        simpa only [Complex.ofReal_re] using congrArg Complex.re he
      rw [hre, mul_comm]
  calc
    U * Matrix.diagonal (fun i => (f (l i) : ℂ)) * Uᴴ =
        (U * Matrix.diagonal (fun i => (f (l i) : ℂ)) * Uᴴ) *
          (V * Vᴴ) := by
      rw [hVr, Matrix.mul_one]
    _ = U * (Matrix.diagonal (fun i => (f (l i) : ℂ)) * (Uᴴ * V)) * Vᴴ := by
      simp only [Matrix.mul_assoc]
    _ = U * ((Uᴴ * V) * Matrix.diagonal (fun i => (f (m i) : ℂ))) * Vᴴ := by
      rw [hflink]
    _ = (U * Uᴴ) * V * Matrix.diagonal (fun i => (f (m i) : ℂ)) * Vᴴ := by
      simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun i => (f (m i) : ℂ)) * Vᴴ := by
      rw [hUr, Matrix.one_mul]

/-- The measurement inequality with any supplied unitary diagonalization of
the reference matrix, rather than Mathlib's chosen eigenbasis. -/
private theorem entropy_measured_relative_entropy_of_diagonal {n : Type*}
    [Fintype n] [DecidableEq n] {R S W V : Matrix n n ℂ}
    (hR : R.PosSemidef) (hS : S.PosDef) (hW : Wᴴ * W = 1)
    (m : n → ℝ) (hV : Vᴴ * V = 1)
    (hdiagS : S = V * Matrix.diagonal (fun j => (m j : ℂ)) * Vᴴ) :
    ∑ f, ((Wᴴ * R * W) f f).re *
        Real.log (((Wᴴ * R * W) f f).re / ((Wᴴ * S * W) f f).re) ≤
      -vnEntropy R -
        ∑ j, Real.log (m j) * ((Vᴴ * R * V) j j).re := by
  classical
  let Q : Matrix n n ℂ := hS.1.eigenvectorUnitary
  let k : n → ℝ := hS.1.eigenvalues
  have hQ : Qᴴ * Q = 1 := by
    simpa only [Q, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hS.1.eigenvectorUnitary.prop)
  have hdiagQ : S = Q * Matrix.diagonal (fun j => (k j : ℂ)) * Qᴴ := by
    simpa [Q, k, Function.comp_def, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hS.1.spectral_theorem
  let L : Matrix n n ℂ :=
    V * Matrix.diagonal (fun j => (Real.log (m j) : ℂ)) * Vᴴ
  have hlog :
      L = Q * Matrix.diagonal (fun j => (Real.log (k j) : ℂ)) * Qᴴ :=
    entropy_diagonal_function_eq m k hV hQ hdiagS hdiagQ Real.log
  have htraceV :
      (Matrix.trace (L * R)).re =
        ∑ j, Real.log (m j) * ((Vᴴ * R * V) j j).re :=
    entropy_trace_of_diagonal (U := V) (fun j => Real.log (m j)) rfl R
  have htraceQ :
      (Matrix.trace (L * R)).re =
        ∑ j, Real.log (k j) * ((Qᴴ * R * Q) j j).re :=
    entropy_trace_of_diagonal (fun j => Real.log (k j)) hlog R
  have hsums :
      (∑ j, Real.log (k j) * ((Qᴴ * R * Q) j j).re) =
        ∑ j, Real.log (m j) * ((Vᴴ * R * V) j j).re :=
    htraceQ.symm.trans htraceV
  have hbnd := measured_relative_entropy hR hS hW
  change
    (∑ f, ((Wᴴ * R * W) f f).re *
      Real.log (((Wᴴ * R * W) f f).re / ((Wᴴ * S * W) f f).re)) ≤
        -vnEntropy R -
          ∑ j, Real.log (k j) * ((Qᴴ * R * Q) j j).re at hbnd
  rw [hsums] at hbnd
  exact hbnd

/-- Remove a linear regularization error; its coefficient can have either sign. -/
private theorem entropy_le_of_regularized_upper_bound (a b c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε * c) :
    a ≤ b := by
  have hc : ContinuousAt (fun ε : ℝ => b + ε * c) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hlimR :
      Filter.Tendsto (fun ε : ℝ => b + ε * c) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    simpa only [zero_mul, add_zero] using
      hc.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hlimL :
      Filter.Tendsto (fun _ : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 a) :=
    tendsto_const_nhds
  have hevent :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), a ≤ b + ε * c := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h ε hε
  exact le_of_tendsto_of_tendsto hlimL hlimR hevent

/-- The block `(i, j)` of a matrix on `ℂ² ⊗ ℂⁿ`. -/
def qubitBlock {n : Type*} (G : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (i j : Fin 2) : Matrix n n ℂ :=
  Matrix.of fun a b => G (i, a) (j, b)

/-! ### The matrix side of the block inequality -/

section BlockInequality

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A positive semidefinite matrix in an orthonormal eigenbasis. -/
private theorem exists_diagonalization {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ (V : Matrix n n ℂ) (l : n → ℝ), Vᴴ * V = 1 ∧ (∀ i, 0 ≤ l i) ∧
      A = V * Matrix.diagonal (fun i => (l i : ℂ)) * Vᴴ := by
  refine ⟨hA.1.eigenvectorUnitary, hA.1.eigenvalues, ?_, hA.eigenvalues_nonneg, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hA.1.eigenvectorUnitary.prop)
  · simpa [Function.comp_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.1.spectral_theorem

private theorem posSemidef_conj_diagonal (V : Matrix n n ℂ) {l : n → ℝ} (hl : ∀ i, 0 ≤ l i) :
    (V * Matrix.diagonal (fun i => (l i : ℂ)) * Vᴴ).PosSemidef := by
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ V
  exact Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hl i)

private theorem conj_diagonal_add {V : Matrix n n ℂ} (hV : Vᴴ * V = 1) (l : n → ℝ) (ε : ℝ) :
    V * Matrix.diagonal (fun i => (l i : ℂ)) * Vᴴ + (ε : ℂ) • 1 =
      V * Matrix.diagonal (fun i => ((l i + ε : ℝ) : ℂ)) * Vᴴ := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hsplit : Matrix.diagonal (fun i => ((l i + ε : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (l i : ℂ)) + (ε : ℂ) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV']

/-- Two diagonalizations of one matrix give the same function of it. -/
private theorem function_of_diagonalization {U V : Matrix n n ℂ} {l m : n → ℝ} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) (h : U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ =
      V * Matrix.diagonal (fun i => (m i : ℂ)) * Vᴴ) (f : ℝ → ℝ) :
    U * Matrix.diagonal (fun i => (f (l i) : ℂ)) * Uᴴ =
      V * Matrix.diagonal (fun i => (f (m i) : ℂ)) * Vᴴ := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hcommute : (Vᴴ * U) * Matrix.diagonal (fun i => (l i : ℂ)) =
      Matrix.diagonal (fun i => (m i : ℂ)) * (Vᴴ * U) := by
    calc (Vᴴ * U) * Matrix.diagonal (fun i => (l i : ℂ)) =
          Vᴴ * (U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ) * U := by
          simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
      _ = (Vᴴ * V) * Matrix.diagonal (fun i => (m i : ℂ)) * (Vᴴ * U) := by
          rw [h]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.one_mul]
  have hfunction : (Vᴴ * U) * Matrix.diagonal (fun i => (f (l i) : ℂ)) =
      Matrix.diagonal (fun i => (f (m i) : ℂ)) * (Vᴴ * U) := by
    ext i j
    have hentry := congrFun (congrFun hcommute i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry ⊢
    by_cases hzero : (Vᴴ * U) i j = 0
    · rw [hzero, zero_mul, mul_zero]
    · have hvalue : (l j : ℂ) = m i :=
        mul_left_cancel₀ hzero (hentry.trans (mul_comm _ _))
      have hreal : l j = m i := by exact_mod_cast hvalue
      rw [hreal, mul_comm]
  calc U * Matrix.diagonal (fun i => (f (l i) : ℂ)) * Uᴴ =
        V * ((Vᴴ * U) * Matrix.diagonal (fun i => (f (l i) : ℂ))) * Uᴴ := by
        simp only [← Matrix.mul_assoc, hV', Matrix.one_mul]
    _ = V * Matrix.diagonal (fun i => (f (m i) : ℂ)) * Vᴴ * (U * Uᴴ) := by
        rw [hfunction]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU', Matrix.mul_one]

private theorem sum_mul_diag_eq_trace (V R : Matrix n n ℂ) (c : n → ℝ) :
    ∑ j, c j * ((Vᴴ * R * V) j j).re =
      (V * Matrix.diagonal (fun i => (c i : ℂ)) * Vᴴ * R).trace.re := by
  have hcycle : (V * Matrix.diagonal (fun i => (c i : ℂ)) * Vᴴ * R).trace =
      (Matrix.diagonal (fun i => (c i : ℂ)) * (Vᴴ * R * V)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcycle, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]

/-- The measured inequality with any diagonalization of the second matrix. -/
private theorem measured_relative_entropy_diagonalized {R W V : Matrix n n ℂ} {l : n → ℝ} {ε : ℝ}
    (hR : R.PosSemidef) (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1) (hl : ∀ i, 0 ≤ l i) (hε : 0 < ε) :
    ∑ f, ((Wᴴ * R * W) f f).re * Real.log (((Wᴴ * R * W) f f).re /
        (((Wᴴ * (V * Matrix.diagonal (fun i => (l i : ℂ)) * Vᴴ) * W) f f).re + ε)) ≤
      -vnEntropy R - ∑ j, Real.log (l j + ε) * ((Vᴴ * R * V) j j).re := by
  set S : Matrix n n ℂ := V * Matrix.diagonal (fun i => (l i : ℂ)) * Vᴴ + (ε : ℂ) • 1 with hSdef
  have hS : S.PosDef := by
    refine Matrix.PosDef.posSemidef_add (posSemidef_conj_diagonal V hl) ?_
    exact Matrix.PosDef.one.smul (by exact_mod_cast hε)
  have h := measured_relative_entropy hR hS hW
  have hU : (hS.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hS.1.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hS.1.eigenvectorUnitary.prop)
  have hspectral : (hS.1.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hS.1.eigenvalues i : ℂ)) * (hS.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ =
      V * Matrix.diagonal (fun i => ((l i + ε : ℝ) : ℂ)) * Vᴴ := by
    rw [← conj_diagonal_add hV, ← hSdef]
    symm
    simpa [Function.comp_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hS.1.spectral_theorem
  have hpairing : ∑ j, Real.log (hS.1.eigenvalues j) *
      (((hS.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * R * (hS.1.eigenvectorUnitary : Matrix n n ℂ)) j j).re =
      ∑ j, Real.log (l j + ε) * ((Vᴴ * R * V) j j).re := by
    rw [sum_mul_diag_eq_trace _ R fun j => Real.log (hS.1.eigenvalues j),
      sum_mul_diag_eq_trace V R fun j => Real.log (l j + ε),
      function_of_diagonalization hU hV hspectral Real.log]
  rw [hpairing] at h
  have hdenominator : ∀ f, ((Wᴴ * S * W) f f).re =
      ((Wᴴ * (V * Matrix.diagonal (fun i => (l i : ℂ)) * Vᴴ) * W) f f).re + ε := by
    intro f
    rw [hSdef, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW,
      Matrix.add_apply, Complex.add_re]
    simp
  simpa only [hdenominator] using h

/-- Two blocks on the diagonal. -/
private def twoBlocks (A : Fin 2 → Matrix n n ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then A p.1 p.2 q.2 else 0

private theorem twoBlocks_mul (A B : Fin 2 → Matrix n n ℂ) :
    twoBlocks A * twoBlocks B = twoBlocks fun i => A i * B i := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [twoBlocks, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

private theorem twoBlocks_conjTranspose (A : Fin 2 → Matrix n n ℂ) :
    (twoBlocks A)ᴴ = twoBlocks fun i => (A i)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [twoBlocks, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

private theorem twoBlocks_diagonal (l : Fin 2 → n → ℝ) :
    twoBlocks (fun i => Matrix.diagonal fun a => (l i a : ℂ)) =
      Matrix.diagonal fun p : Fin 2 × n => (l p.1 p.2 : ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [twoBlocks, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]

private theorem twoBlocks_unitary {V : Fin 2 → Matrix n n ℂ} (hV : ∀ i, (V i)ᴴ * V i = 1) :
    (twoBlocks V)ᴴ * twoBlocks V = 1 := by
  rw [twoBlocks_conjTranspose, twoBlocks_mul]
  simp only [hV]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [twoBlocks, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]

/-- The diagonal entries in a basis that respects the blocks. -/
private theorem conj_twoBlocks_diag (V : Fin 2 → Matrix n n ℂ) (G : Matrix (Fin 2 × n) (Fin 2 × n) ℂ)
    (i : Fin 2) (a : n) :
    ((twoBlocks V)ᴴ * G * twoBlocks V) (i, a) (i, a) = ((V i)ᴴ * qubitBlock G i i * V i) a a := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, twoBlocks, qubitBlock, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp
  · simp

private theorem qubitBlock_twoBlocks (A : Fin 2 → Matrix n n ℂ) (i : Fin 2) :
    qubitBlock (twoBlocks A) i i = A i := by
  ext a b
  simp [qubitBlock, twoBlocks]

/-- The basis `(|0⟩ ± |1⟩)/√2` of the qubit together with a basis of the system. -/
private noncomputable def phaseBasis (W : Matrix n n ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  Matrix.of fun p q => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if p.1 = 1 ∧ q.1 = 1 then -1 else 1) * W p.2 q.2

private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The entries of `Wᴴ G W` for the phase basis, on the diagonal of the qubit. -/
private theorem conj_phaseBasis_diag (W : Matrix n n ℂ) (G : Matrix (Fin 2 × n) (Fin 2 × n) ℂ)
    (s : Fin 2) (a b : n) :
    ((phaseBasis W)ᴴ * G * phaseBasis W) (s, a) (s, b) =
      1 / 2 * ((Wᴴ * qubitBlock G 0 0 * W) a b + (Wᴴ * qubitBlock G 1 1 * W) a b +
        (if s = 0 then 1 else -1) *
          ((Wᴴ * qubitBlock G 0 1 * W) a b + (Wᴴ * qubitBlock G 1 0 * W) a b)) := by
  have hexpand : ∀ i j, (Wᴴ * qubitBlock G i j * W) a b =
      ∑ y, ∑ x, star (W x a) * G (i, x) (j, y) * W y b := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qubitBlock, Matrix.of_apply, Finset.sum_mul]
  rw [hexpand, hexpand, hexpand, hexpand]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseBasis, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [← inv_sqrt_two_mul_self]
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hs with rfl | rfl
  · simp
    ring
  · simp
    ring

private theorem phaseBasis_unitary {W : Matrix n n ℂ} (hW : Wᴴ * W = 1) :
    (phaseBasis W)ᴴ * phaseBasis W = 1 := by
  have hentry : ∀ a b, ∑ x, star (W x a) * W x b = if a = b then 1 else 0 := by
    intro a b
    have h := congrFun (congrFun hW a) b
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  ext ⟨s, a⟩ ⟨t, b⟩
  have hsum : ((phaseBasis W)ᴴ * phaseBasis W) (s, a) (t, b) =
      (1 / 2 : ℂ) * (1 + (if s = 1 then -1 else 1) * (if t = 1 then -1 else 1)) *
        ∑ x, star (W x a) * W x b := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseBasis, Matrix.of_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← inv_sqrt_two_mul_self]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp <;> ring
  rw [hsum, hentry, Matrix.one_apply]
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> by_cases hab : a = b <;> simp [hab] <;> norm_num

/-- `-∑ l log (l + ε)` is at most the entropy. -/
private theorem neg_sum_log_shift_le {l : n → ℝ} (hl : ∀ i, 0 ≤ l i) {ε : ℝ} (hε : 0 < ε) :
    -∑ i, Real.log (l i + ε) * l i ≤ ∑ i, Real.negMulLog (l i) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := entropy_mul_log_shift (hl i) hε
  unfold Real.negMulLog
  linarith

/-- The block inequality up to an error of the order `ε`. -/
private theorem block_entropy_bound_aux {G : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hG : G.PosSemidef)
    {W₁ W₂ : Matrix n n ℂ} (h₁ : W₁ᴴ * W₁ = 1) (h₂ : W₂ᴴ * W₂ = 1) (g h : n → ℝ)
    (hg : ∀ e, 0 < g e ∧ g e < 1) (hh : ∀ y, 0 ≤ h y ∧ h y ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∑ y, h y * (2 * ((W₂ᴴ * qubitBlock G 0 1 * W₂) y y).re -
        (Real.cosh 1 - 1) * ((W₂ᴴ * (qubitBlock G 0 0 + qubitBlock G 1 1) * W₂) y y).re) -
      ∑ e, (((W₁ᴴ * qubitBlock G 0 0 * W₁) e e).re * (-Real.log (g e)) +
        ((W₁ᴴ * qubitBlock G 1 1 * W₁) e e).re * (-Real.log (1 - g e))) -
      ε * ∑ y : n, (1 + 2 * Real.cosh (h y)) ≤
      vnEntropy (qubitBlock G 0 0 + qubitBlock G 1 1) - vnEntropy G := by
  have hblock : ∀ i, (qubitBlock G i i).PosSemidef := fun i => hG.submatrix fun a => (i, a)
  have hsum : (qubitBlock G 0 0 + qubitBlock G 1 1).PosSemidef := (hblock 0).add (hblock 1)
  obtain ⟨V, b, hV, hb, hB⟩ := exists_diagonalization hsum
  choose U l hU hl hUl using fun i => exists_diagonalization (hblock i)
  -- the state without its off-diagonal blocks
  set G' : Matrix (Fin 2 × n) (Fin 2 × n) ℂ := twoBlocks fun i => qubitBlock G i i with hG'
  have hG'diag : G' = twoBlocks U * Matrix.diagonal (fun p : Fin 2 × n => (l p.1 p.2 : ℂ)) *
      (twoBlocks U)ᴴ := by
    rw [hG', ← twoBlocks_diagonal, twoBlocks_conjTranspose, twoBlocks_mul, twoBlocks_mul]
    congr 1
    funext i
    exact hUl i
  have hUtwo := twoBlocks_unitary hU
  have hVtwo := twoBlocks_unitary fun _ : Fin 2 => hV
  have hG'pos : G'.PosSemidef := by
    rw [hG'diag]
    exact posSemidef_conj_diagonal _ fun p => hl p.1 p.2
  have hG'entropy : vnEntropy G' = ∑ p : Fin 2 × n, Real.negMulLog (l p.1 p.2) :=
    vnEntropy_of_diagonal _ hUtwo hG'diag
  have hBentropy : vnEntropy (qubitBlock G 0 0 + qubitBlock G 1 1) = ∑ j, Real.negMulLog (b j) :=
    vnEntropy_of_diagonal _ hV hB
  -- the first step: the label is guessed
  have hfirst : ∑ e, (((W₁ᴴ * qubitBlock G 0 0 * W₁) e e).re * Real.log (g e) +
      ((W₁ᴴ * qubitBlock G 1 1 * W₁) e e).re * Real.log (1 - g e) - ε) ≤
      vnEntropy (qubitBlock G 0 0 + qubitBlock G 1 1) - vnEntropy G' := by
    have hmeasured := measured_relative_entropy_diagonalized (W := twoBlocks fun _ => W₁)
      (l := fun p : Fin 2 × n => b p.2) hG'pos (twoBlocks_unitary fun _ => h₁) hVtwo
      (fun p => hb p.2) hε
    have hproduct : twoBlocks (fun _ : Fin 2 => V) *
        Matrix.diagonal (fun p : Fin 2 × n => (b p.2 : ℂ)) * (twoBlocks fun _ : Fin 2 => V)ᴴ =
        twoBlocks fun _ => qubitBlock G 0 0 + qubitBlock G 1 1 := by
      rw [← twoBlocks_diagonal fun _ => b, twoBlocks_conjTranspose, twoBlocks_mul, twoBlocks_mul]
      congr 1
      funext i
      exact hB.symm
    rw [hproduct] at hmeasured
    simp only [Fintype.sum_prod_type, conj_twoBlocks_diag, Fin.sum_univ_two] at hmeasured
    simp only [hG', qubitBlock_twoBlocks] at hmeasured
    have hright : -(∑ j, Real.log (b j + ε) * ((Vᴴ * qubitBlock G 0 0 * V) j j).re +
        ∑ j, Real.log (b j + ε) * ((Vᴴ * qubitBlock G 1 1 * V) j j).re) ≤ ∑ j, Real.negMulLog (b j) := by
      refine le_trans (le_of_eq ?_) (neg_sum_log_shift_le hb hε)
      rw [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdiag : Vᴴ * (qubitBlock G 0 0 + qubitBlock G 1 1) * V =
          Matrix.diagonal fun i => (b i : ℂ) := by
        rw [hB]
        calc Vᴴ * (V * Matrix.diagonal (fun i => (b i : ℂ)) * Vᴴ) * V =
              (Vᴴ * V) * Matrix.diagonal (fun i => (b i : ℂ)) * (Vᴴ * V) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
      have hentry := congrArg Complex.re (congrFun (congrFun hdiag j) j)
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re, Matrix.diagonal_apply_eq,
        Complex.ofReal_re] at hentry
      rw [← hentry]
      ring
    rw [hBentropy]
    rw [← hG'] at hmeasured
    have hleft : ∑ e, (((W₁ᴴ * qubitBlock G 0 0 * W₁) e e).re * Real.log (g e) +
        ((W₁ᴴ * qubitBlock G 1 1 * W₁) e e).re * Real.log (1 - g e) - ε) ≤
        (∑ e, ((W₁ᴴ * qubitBlock G 0 0 * W₁) e e).re * Real.log (((W₁ᴴ * qubitBlock G 0 0 * W₁) e e).re /
          (((W₁ᴴ * (qubitBlock G 0 0 + qubitBlock G 1 1) * W₁) e e).re + ε))) +
        ∑ e, ((W₁ᴴ * qubitBlock G 1 1 * W₁) e e).re * Real.log (((W₁ᴴ * qubitBlock G 1 1 * W₁) e e).re /
          (((W₁ᴴ * (qubitBlock G 0 0 + qubitBlock G 1 1) * W₁) e e).re + ε)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have hscalar := entropy_binary_logloss (entropy_measurement_nonneg (hblock 0) W₁ e)
        (entropy_measurement_nonneg (hblock 1) W₁ e) hε (hg e)
      rwa [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re]
    linarith
  -- the second step: the phase between the labels
  have hsecond : ∑ y, (h y * (2 * ((W₂ᴴ * qubitBlock G 0 1 * W₂) y y).re -
      (Real.cosh 1 - 1) * ((W₂ᴴ * (qubitBlock G 0 0 + qubitBlock G 1 1) * W₂) y y).re) -
      2 * ε * Real.cosh (h y)) ≤ vnEntropy G' - vnEntropy G := by
    have hmeasured := measured_relative_entropy_diagonalized (W := phaseBasis W₂)
      (l := fun p : Fin 2 × n => l p.1 p.2) hG (phaseBasis_unitary h₂) hUtwo (fun p => hl p.1 p.2) hε
    rw [← hG'diag] at hmeasured
    have hright : -∑ p : Fin 2 × n, Real.log (l p.1 p.2 + ε) *
        (((twoBlocks U)ᴴ * G * twoBlocks U) p p).re ≤ vnEntropy G' := by
      rw [hG'entropy]
      refine le_trans (le_of_eq ?_) (neg_sum_log_shift_le (fun p : Fin 2 × n => hl p.1 p.2) hε)
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨i, a⟩ := p
      have hdiag : (U i)ᴴ * qubitBlock G i i * U i = Matrix.diagonal fun j => (l i j : ℂ) := by
        calc (U i)ᴴ * qubitBlock G i i * U i =
              (U i)ᴴ * (U i * Matrix.diagonal (fun j => (l i j : ℂ)) * (U i)ᴴ) * U i := by rw [← hUl i]
          _ = ((U i)ᴴ * U i) * Matrix.diagonal (fun j => (l i j : ℂ)) * ((U i)ᴴ * U i) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU i, Matrix.one_mul, Matrix.mul_one]
      rw [conj_twoBlocks_diag, hdiag, Matrix.diagonal_apply_eq, Complex.ofReal_re]
    have hoff : ∀ y, ((W₂ᴴ * qubitBlock G 1 0 * W₂) y y).re = ((W₂ᴴ * qubitBlock G 0 1 * W₂) y y).re := by
      intro y
      have hadjoint : (qubitBlock G 0 1)ᴴ = qubitBlock G 1 0 := by
        ext a c
        exact hG.1.apply (1, a) (0, c)
      have hconj : W₂ᴴ * qubitBlock G 1 0 * W₂ = (W₂ᴴ * qubitBlock G 0 1 * W₂)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hadjoint, Matrix.mul_assoc]
      rw [hconj, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re]
    have hzero : qubitBlock G' 0 1 = 0 ∧ qubitBlock G' 1 0 = 0 := by
      constructor <;> ext a c <;> simp [hG', qubitBlock, twoBlocks]
    have hvalue : ∀ (s : Fin 2) (y : n), (((phaseBasis W₂)ᴴ * G * phaseBasis W₂) (s, y) (s, y)).re =
        ((W₂ᴴ * (qubitBlock G 0 0 + qubitBlock G 1 1) * W₂) y y).re / 2 +
          (if s = 0 then 1 else -1) * ((W₂ᴴ * qubitBlock G 0 1 * W₂) y y).re := by
      intro s y
      have hre := hoff y
      rw [conj_phaseBasis_diag, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
      rcases hs with rfl | rfl
      · simp
        linarith
      · simp
        linarith
    have hvalue' : ∀ (s : Fin 2) (y : n), (((phaseBasis W₂)ᴴ * G' * phaseBasis W₂) (s, y) (s, y)).re =
        ((W₂ᴴ * (qubitBlock G 0 0 + qubitBlock G 1 1) * W₂) y y).re / 2 := by
      intro s y
      rw [conj_phaseBasis_diag, hzero.1, hzero.2, hG', qubitBlock_twoBlocks, qubitBlock_twoBlocks,
        Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      simp
      ring
    simp only [Fintype.sum_prod_type_right, hvalue, hvalue', Fin.sum_univ_two, ite_true, one_ne_zero,
      ite_false, one_mul, neg_one_mul, ← sub_eq_add_neg] at hmeasured
    have hplus : ∀ y, 0 ≤ ((W₂ᴴ * (qubitBlock G 0 0 + qubitBlock G 1 1) * W₂) y y).re / 2 +
        ((W₂ᴴ * qubitBlock G 0 1 * W₂) y y).re := by
      intro y
      have hpos := entropy_measurement_nonneg hG (phaseBasis W₂) (0, y)
      rw [hvalue] at hpos
      simpa only [ite_true, one_mul] using hpos
    have hminus : ∀ y, 0 ≤ ((W₂ᴴ * (qubitBlock G 0 0 + qubitBlock G 1 1) * W₂) y y).re / 2 -
        ((W₂ᴴ * qubitBlock G 0 1 * W₂) y y).re := by
      intro y
      have hpos := entropy_measurement_nonneg hG (phaseBasis W₂) (1, y)
      rw [hvalue] at hpos
      simpa only [one_ne_zero, ite_false, neg_one_mul, ← sub_eq_add_neg] using hpos
    have hleft := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
      entropy_binary_phase_effect (hplus y) (hminus y) hε (hh y)
    have hright' : -∑ y, (∑ i : Fin 2, Real.log (l i y + ε) *
        (((twoBlocks U)ᴴ * G * twoBlocks U) (i, y) (i, y)).re) ≤ vnEntropy G' := by
      rw [← Fintype.sum_prod_type_right (fun p : Fin 2 × n => Real.log (l p.1 p.2 + ε) *
        (((twoBlocks U)ᴴ * G * twoBlocks U) p p).re)]
      exact hright
    simp only [Fin.sum_univ_two] at hright'
    linarith
  have hsplit₁ : ∑ e, (((W₁ᴴ * qubitBlock G 0 0 * W₁) e e).re * Real.log (g e) +
      ((W₁ᴴ * qubitBlock G 1 1 * W₁) e e).re * Real.log (1 - g e) - ε) =
      -(∑ e, (((W₁ᴴ * qubitBlock G 0 0 * W₁) e e).re * (-Real.log (g e)) +
        ((W₁ᴴ * qubitBlock G 1 1 * W₁) e e).re * (-Real.log (1 - g e)))) - ∑ _e : n, ε := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hsplit₂ : ε * ∑ y : n, (1 + 2 * Real.cosh (h y)) =
      (∑ _e : n, ε) + ∑ y, 2 * ε * Real.cosh (h y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_sub_distrib] at hsecond
  rw [hsplit₁] at hfirst
  rw [hsplit₂]
  linarith

end BlockInequality

/-- **A lower bound for the coherent information.** Let `G ≥ 0` on `ℂ² ⊗ ℂⁿ` with blocks `G i j` and
`B = G 0 0 + G 1 1`. The columns of `W₁` and of `W₂` are two orthonormal bases of `ℂⁿ`. Let
`0 < g e < 1` (a guess of the label `0` from the outcome `e` of the first measurement) and
`0 ≤ h y ≤ 1` (an effect that is diagonal in the second basis). Then `S(B) - S(G)` is at least the
phase term of the second measurement minus the expected log loss of the guess. -/
theorem block_entropy_bound {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hG : G.PosSemidef) {W₁ W₂ : Matrix n n ℂ}
    (h₁ : W₁ᴴ * W₁ = 1) (h₂ : W₂ᴴ * W₂ = 1) (g h : n → ℝ) (hg : ∀ e, 0 < g e ∧ g e < 1)
    (hh : ∀ y, 0 ≤ h y ∧ h y ≤ 1) :
    ∑ y, h y * (2 * ((W₂ᴴ * qubitBlock G 0 1 * W₂) y y).re -
        (Real.cosh 1 - 1) * ((W₂ᴴ * (qubitBlock G 0 0 + qubitBlock G 1 1) * W₂) y y).re) -
      ∑ e, (((W₁ᴴ * qubitBlock G 0 0 * W₁) e e).re * (-Real.log (g e)) +
        ((W₁ᴴ * qubitBlock G 1 1 * W₁) e e).re * (-Real.log (1 - g e))) ≤
      vnEntropy (qubitBlock G 0 0 + qubitBlock G 1 1) - vnEntropy G := by
  set K : ℝ := ∑ y : n, (1 + 2 * Real.cosh (h y)) with hK
  have hK₀ : 0 ≤ K := Finset.sum_nonneg fun y _ => by positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hε : 0 < δ / (K + 1) := by positivity
  have hbound := block_entropy_bound_aux hG h₁ h₂ g h hg hh hε
  have hsmall : δ / (K + 1) * K ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [← hK] at hbound
  linarith

end DepolarizingCriterion
