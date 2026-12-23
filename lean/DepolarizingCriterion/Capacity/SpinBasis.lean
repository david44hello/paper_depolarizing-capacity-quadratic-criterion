-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.SymmetricPower
public import DepolarizingCriterion.Capacity.DickeWeights
public import DepolarizingCriterion.Foundations.PhaseCancellation

/-!
# The spin basis of `n` qubits (Section 7)

For every `n` there is an orthonormal basis of the space of `n` qubits in which every tensor power
`M ⊗ ... ⊗ M` of a two by two matrix is a direct sum of blocks `(det M)^r Sym^(n - 2 r) M`. It is built one
qubit at a time with Clebsch-Gordan coefficients. The number of blocks with index `r` is `blockMult n r`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace DepolarizingCriterion

/-- An orthonormal basis `e s b`, `b ≤ n - 2 r s`, that splits all tensor powers into symmetric powers. -/
structure SpinBasis (n : ℕ) where
  /-- The blocks. -/
  ι : Type
  instFintype : Fintype ι
  instDecidableEq : DecidableEq ι
  /-- The block `s` has the levels `0, ..., n - 2 r s`. -/
  r : ι → ℕ
  r_le : ∀ s, 2 * r s ≤ n
  /-- The basis vectors, used for levels `b ≤ n - 2 r s` only. -/
  e : ι → ℕ → Fin (2 ^ n) → ℂ
  orth : ∀ s s' b b', b ≤ n - 2 * r s → b' ≤ n - 2 * r s' →
    innerC (e s b) (e s' b') = if s = s' ∧ b = b' then 1 else 0
  card : ∑ s, (n - 2 * r s + 1) = 2 ^ n
  act : ∀ (M : Mat 2) (s : ι) (b : ℕ), b ≤ n - 2 * r s →
    (matTensorPow M n).mulVec (e s b) =
      M.det ^ r s • ∑ a ∈ Finset.range (n - 2 * r s + 1), symEntry M (n - 2 * r s) a b • e s a
  count : ∀ q, 2 * q ≤ n + 1 → ((Finset.univ.filter fun s => r s = q).card : ℝ) = blockMult n q

attribute [instance] SpinBasis.instFintype SpinBasis.instDecidableEq

/-- The vector of `n + 1` qubits with the component `f` for the last qubit 0 and `g` for the last qubit 1. -/
def splitVec {d : ℕ} (f g : Fin d → ℂ) : Fin (d * 2) → ℂ := fun idx =>
  if (finProdFinEquiv.symm idx).2 = 0 then f (finProdFinEquiv.symm idx).1
  else g (finProdFinEquiv.symm idx).1

theorem splitVec_zero {d : ℕ} (f g : Fin d → ℂ) (i : Fin d) :
    splitVec f g (finProdFinEquiv (i, 0)) = f i := by
  simp only [splitVec, Equiv.symm_apply_apply, if_pos]

theorem splitVec_one {d : ℕ} (f g : Fin d → ℂ) (i : Fin d) :
    splitVec f g (finProdFinEquiv (i, 1)) = g i := by
  simp only [splitVec, Equiv.symm_apply_apply]
  rw [if_neg (by decide)]

theorem ext_splitVec {d : ℕ} {u v : Fin (d * 2) → ℂ}
    (h0 : ∀ i, u (finProdFinEquiv (i, 0)) = v (finProdFinEquiv (i, 0)))
    (h1 : ∀ i, u (finProdFinEquiv (i, 1)) = v (finProdFinEquiv (i, 1))) : u = v := by
  funext idx
  obtain ⟨⟨i, x⟩, rfl⟩ := finProdFinEquiv.surjective idx
  fin_cases x
  · exact h0 i
  · exact h1 i

theorem innerC_splitVec {d : ℕ} (f g f' g' : Fin d → ℂ) :
    innerC (splitVec f g) (splitVec f' g') = innerC f f' + innerC g g' := by
  unfold innerC
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, splitVec_zero, splitVec_zero, splitVec_one, splitVec_one]

theorem kronMat_mulVec_splitVec {d : ℕ} (A : Mat d) (M : Mat 2) (f g : Fin d → ℂ) :
    (kronMat A M).mulVec (splitVec f g) =
      splitVec (M 0 0 • A.mulVec f + M 0 1 • A.mulVec g) (M 1 0 • A.mulVec f + M 1 1 • A.mulVec g) := by
  have key : ∀ (i : Fin d) (x : Fin 2), (kronMat A M).mulVec (splitVec f g) (finProdFinEquiv (i, x)) =
      M x 0 * A.mulVec f i + M x 1 * A.mulVec g i := by
    intro i x
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two, splitVec_zero, splitVec_one]
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Equiv.symm_apply_apply]
    ring
  refine ext_splitVec (fun i => ?_) (fun i => ?_)
  · rw [key, splitVec_zero]; simp
  · rw [key, splitVec_one]; simp

theorem smul_splitVec {d : ℕ} (c : ℂ) (f g : Fin d → ℂ) :
    c • splitVec f g = splitVec (c • f) (c • g) := by
  refine ext_splitVec (fun i => ?_) (fun i => ?_)
  · rw [Pi.smul_apply, splitVec_zero, splitVec_zero]; rfl
  · rw [Pi.smul_apply, splitVec_one, splitVec_one]; rfl

theorem sum_splitVec {d : ℕ} {κ : Type*} (s : Finset κ) (f g : κ → Fin d → ℂ) :
    ∑ i ∈ s, splitVec (f i) (g i) = splitVec (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  refine ext_splitVec (fun i => ?_) (fun i => ?_)
  · rw [Finset.sum_apply, splitVec_zero, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => splitVec_zero _ _ _
  · rw [Finset.sum_apply, splitVec_one, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => splitVec_one _ _ _

/-! ### Clebsch-Gordan coefficients -/

theorem upZero_top (l : ℕ) : upZero l (l + 1) = 0 := by
  unfold upZero; push_cast; simp

theorem upOne_zero (l : ℕ) : upOne l 0 = 0 := by
  unfold upOne; simp

theorem upZero_mul_self {l c : ℕ} (hc : c ≤ l + 1) :
    upZero l c * upZero l c = ((l : ℝ) + 1 - c) / (l + 1) := by
  have h : (c : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast hc
  exact Real.mul_self_sqrt (div_nonneg (by linarith) (by positivity))

theorem upOne_mul_self (l c : ℕ) : upOne l c * upOne l c = (c : ℝ) / (l + 1) :=
  Real.mul_self_sqrt (by positivity)

theorem downZero_mul_self (l c : ℕ) : downZero l c * downZero l c = ((c : ℝ) + 1) / (l + 1) :=
  Real.mul_self_sqrt (by positivity)

theorem downOne_mul_self {l c : ℕ} (hc : c ≤ l) : downOne l c * downOne l c = ((l : ℝ) - c) / (l + 1) := by
  have h : (c : ℝ) ≤ (l : ℝ) := by exact_mod_cast hc
  exact Real.mul_self_sqrt (div_nonneg (by linarith) (by positivity))

theorem up_down_cancel (l c : ℕ) :
    upZero l (c + 1) * downZero l c = upOne l (c + 1) * downOne l c := by
  have h1 : upZero l (c + 1) = downOne l c := by
    unfold upZero downOne; congr 2; push_cast; ring
  have h2 : upOne l (c + 1) = downZero l c := by
    unfold upOne downZero; push_cast; rfl
  rw [h1, h2, mul_comm]

/-! ### One more qubit -/

namespace SpinBasis

variable {n : ℕ} (B : SpinBasis n)

/-- The blocks of `n + 1` qubits: every block goes up, and every block with more than one level goes down. -/
abbrev NextIndex : Type := B.ι ⊕ {s : B.ι // 2 * B.r s < n}

/-- The basis vectors of `n + 1` qubits. -/
noncomputable def nextVec : B.NextIndex → ℕ → Fin (2 ^ n * 2) → ℂ
  | Sum.inl s, c => splitVec ((upZero (n - 2 * B.r s) c : ℂ) • B.e s c)
      ((upOne (n - 2 * B.r s) c : ℂ) • B.e s (c - 1))
  | Sum.inr s, c => splitVec ((downZero (n - 2 * B.r s) c : ℂ) • B.e s (c + 1))
      (-(downOne (n - 2 * B.r s) c : ℂ) • B.e s c)

theorem innerC_smul_smul {d : ℕ} (x y : ℝ) (u v : Fin d → ℂ) :
    innerC ((x : ℂ) • u) ((y : ℂ) • v) = ((x * y : ℝ) : ℂ) * innerC u v := by
  rw [innerC_smul_left, innerC_smul_right, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

theorem inner_up_up (s s' : B.ι) {c c' : ℕ} (hc : c ≤ n - 2 * B.r s + 1) (hc' : c' ≤ n - 2 * B.r s' + 1) :
    innerC (B.nextVec (Sum.inl s) c) (B.nextVec (Sum.inl s') c') = if s = s' ∧ c = c' then 1 else 0 := by
  have hA : innerC ((upZero (n - 2 * B.r s) c : ℂ) • B.e s c) ((upZero (n - 2 * B.r s') c' : ℂ) • B.e s' c') =
      if s = s' ∧ c = c' then (((((n - 2 * B.r s : ℕ) : ℝ) + 1 - c) / (((n - 2 * B.r s : ℕ) : ℝ) + 1) : ℝ) : ℂ)
        else 0 := by
    rw [innerC_smul_smul]
    rcases Nat.lt_or_ge (n - 2 * B.r s) c with h | h
    · obtain rfl : c = n - 2 * B.r s + 1 := by omega
      rw [upZero_top]
      split_ifs <;> simp
    rcases Nat.lt_or_ge (n - 2 * B.r s') c' with h' | h'
    · obtain rfl : c' = n - 2 * B.r s' + 1 := by omega
      rw [upZero_top]
      split_ifs with hs
      · obtain ⟨rfl, hs⟩ := hs
        omega
      · simp
    rw [B.orth s s' c c' h h']
    split_ifs with hs
    · obtain ⟨rfl, rfl⟩ := hs
      rw [upZero_mul_self hc, mul_one]
    · simp
  have hB : innerC ((upOne (n - 2 * B.r s) c : ℂ) • B.e s (c - 1))
      ((upOne (n - 2 * B.r s') c' : ℂ) • B.e s' (c' - 1)) =
      if s = s' ∧ c = c' then (((c : ℝ) / (((n - 2 * B.r s : ℕ) : ℝ) + 1) : ℝ) : ℂ) else 0 := by
    rw [innerC_smul_smul]
    rcases Nat.eq_zero_or_pos c with rfl | h
    · rw [upOne_zero]
      split_ifs <;> simp
    rcases Nat.eq_zero_or_pos c' with rfl | h'
    · rw [upOne_zero]
      split_ifs with hs
      · omega
      · simp
    rw [B.orth s s' (c - 1) (c' - 1) (by omega) (by omega)]
    by_cases hs : s = s' ∧ c = c'
    · obtain ⟨rfl, rfl⟩ := hs
      simp [upOne_mul_self]
    · rw [if_neg hs, if_neg (fun h0 => hs ⟨h0.1, by omega⟩), mul_zero]
  change innerC (splitVec _ _) (splitVec _ _) = _
  rw [innerC_splitVec, hA, hB]
  split_ifs with hs
  · rw [← Complex.ofReal_add, ← add_div, sub_add_cancel, div_self (by positivity), Complex.ofReal_one]
  · simp

theorem inner_down_down (s s' : {s : B.ι // 2 * B.r s < n}) {c c' : ℕ} (hc : c < n - 2 * B.r s)
    (hc' : c' < n - 2 * B.r s') :
    innerC (B.nextVec (Sum.inr s) c) (B.nextVec (Sum.inr s') c') = if s = s' ∧ c = c' then 1 else 0 := by
  change innerC (splitVec _ _) (splitVec _ _) = _
  rw [innerC_splitVec]
  have hneg : ∀ (l : ℕ) (d : ℕ), (-(downOne l d : ℂ)) = ((-downOne l d : ℝ) : ℂ) := by
    intro l d; push_cast; rfl
  rw [hneg, hneg, innerC_smul_smul, innerC_smul_smul, B.orth _ _ _ _ (by omega) (by omega),
    B.orth _ _ _ _ (by omega) (by omega)]
  by_cases hs : s = s' ∧ c = c'
  · obtain ⟨rfl, rfl⟩ := hs
    simp only [and_self, if_pos, mul_one]
    rw [← Complex.ofReal_add, neg_mul_neg, downZero_mul_self, downOne_mul_self (by omega), ← add_div]
    rw [show ((c : ℝ) + 1 + (((n - 2 * B.r s : ℕ) : ℝ) - c)) = ((n - 2 * B.r s : ℕ) : ℝ) + 1 by ring,
      div_self (by positivity), Complex.ofReal_one]
  · rw [if_neg hs, if_neg (fun h0 => hs ⟨Subtype.ext h0.1, by omega⟩),
      if_neg (fun h0 => hs ⟨Subtype.ext h0.1, h0.2⟩)]
    simp

theorem inner_up_down (s : B.ι) (s' : {s : B.ι // 2 * B.r s < n}) {c c' : ℕ}
    (hc : c ≤ n - 2 * B.r s + 1) (hc' : c' < n - 2 * B.r s') :
    innerC (B.nextVec (Sum.inl s) c) (B.nextVec (Sum.inr s') c') = 0 := by
  change innerC (splitVec _ _) (splitVec _ _) = _
  rw [innerC_splitVec]
  have hneg : ∀ (l : ℕ) (d : ℕ), (-(downOne l d : ℂ)) = ((-downOne l d : ℝ) : ℂ) := by
    intro l d; push_cast; rfl
  rw [hneg, innerC_smul_smul, innerC_smul_smul]
  by_cases hs : s = s' ∧ c = c' + 1
  · obtain ⟨rfl, rfl⟩ := hs
    rw [Nat.add_sub_cancel, B.orth _ _ _ _ (by omega) (by omega), B.orth _ _ _ _ (by omega) (by omega)]
    simp only [and_self, if_pos, mul_one]
    rw [← Complex.ofReal_add, up_down_cancel]
    simp
  · have h1 : ((upZero (n - 2 * B.r s) c * downZero (n - 2 * B.r s') c' : ℝ) : ℂ) *
        innerC (B.e s c) (B.e s' (c' + 1)) = 0 := by
      rcases Nat.lt_or_ge (n - 2 * B.r s) c with h | h
      · obtain rfl : c = n - 2 * B.r s + 1 := by omega
        rw [upZero_top]; simp
      · rw [B.orth _ _ _ _ h (by omega), if_neg hs, mul_zero]
    have h2 : ((upOne (n - 2 * B.r s) c * -downOne (n - 2 * B.r s') c' : ℝ) : ℂ) *
        innerC (B.e s (c - 1)) (B.e s' c') = 0 := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · rw [upOne_zero]; simp
      · rw [B.orth _ _ _ _ (by omega) (by omega), if_neg (fun h0 => hs ⟨h0.1, by omega⟩), mul_zero]
    rw [h1, h2, add_zero]

theorem mulVec_smul' {d : ℕ} (A : Mat d) (c : ℂ) (u : Fin d → ℂ) : A.mulVec (c • u) = c • A.mulVec u :=
  Matrix.mulVec_smul A c u

theorem act_up (M : Mat 2) (s : B.ι) {c : ℕ} (hc : c ≤ n - 2 * B.r s + 1) :
    (kronMat (matTensorPow M n) M).mulVec (B.nextVec (Sum.inl s) c) =
      M.det ^ B.r s • ∑ a ∈ Finset.range (n - 2 * B.r s + 1 + 1),
        symEntry M (n - 2 * B.r s + 1) a c • B.nextVec (Sum.inl s) a := by
  set l := n - 2 * B.r s with hl
  have hZ : (matTensorPow M n).mulVec ((upZero l c : ℂ) • B.e s c) =
      M.det ^ B.r s • ∑ a ∈ Finset.range (l + 1), ((upZero l c : ℂ) * symEntry M l a c) • B.e s a := by
    rw [mulVec_smul']
    rcases Nat.lt_or_ge l c with h | h
    · obtain rfl : c = l + 1 := by omega
      rw [upZero_top]; simp
    · rw [B.act M s c h, smul_comm, Finset.smul_sum]
      simp only [smul_smul]
      rfl
  have hO : (matTensorPow M n).mulVec ((upOne l c : ℂ) • B.e s (c - 1)) =
      M.det ^ B.r s • ∑ a ∈ Finset.range (l + 1), ((upOne l c : ℂ) * symEntry M l a (c - 1)) • B.e s a := by
    rw [mulVec_smul', B.act M s (c - 1) (by omega), smul_comm, Finset.smul_sum]
    simp only [smul_smul]
    rfl
  change (kronMat (matTensorPow M n) M).mulVec (splitVec _ _) = _
  rw [kronMat_mulVec_splitVec, hZ, hO]
  have hR : ∀ a, symEntry M (l + 1) a c • B.nextVec (Sum.inl s) a =
      splitVec ((symEntry M (l + 1) a c * (upZero l a : ℂ)) • B.e s a)
        ((symEntry M (l + 1) a c * (upOne l a : ℂ)) • B.e s (a - 1)) := by
    intro a
    change _ • splitVec _ _ = _
    rw [smul_splitVec, smul_smul, smul_smul]
  rw [Finset.sum_congr rfl fun a _ => hR a, sum_splitVec, smul_splitVec]
  congr 1
  · rw [Finset.sum_range_succ _ (l + 1), upZero_top]
    simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero]
    rw [smul_comm (M 0 0), smul_comm (M 0 1), ← smul_add, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← symEntry_up_zero M hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)), smul_smul, smul_smul,
      ← add_smul]
    congr 1; ring
  · rw [Finset.sum_range_succ' _ (l + 1), upOne_zero]
    simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero, Nat.add_sub_cancel]
    rw [smul_comm (M 1 0), smul_comm (M 1 1), ← smul_add, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← symEntry_up_one M hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)), smul_smul, smul_smul,
      ← add_smul]
    congr 1; ring

theorem act_down (M : Mat 2) (s : {s : B.ι // 2 * B.r s < n}) {m c : ℕ} (hm : n - 2 * B.r s = m + 1)
    (hc : c ≤ m) :
    (kronMat (matTensorPow M n) M).mulVec (B.nextVec (Sum.inr s) c) =
      M.det ^ (B.r s + 1) • ∑ a ∈ Finset.range (m + 1), symEntry M m a c • B.nextVec (Sum.inr s) a := by
  have hZ : (matTensorPow M n).mulVec ((downZero (m + 1) c : ℂ) • B.e s (c + 1)) =
      M.det ^ B.r s • ∑ a ∈ Finset.range (m + 1 + 1),
        ((downZero (m + 1) c : ℂ) * symEntry M (m + 1) a (c + 1)) • B.e s a := by
    rw [mulVec_smul', B.act M s (c + 1) (by omega), smul_comm, Finset.smul_sum, hm]
    simp only [smul_smul]
  have hO : (matTensorPow M n).mulVec (-(downOne (m + 1) c : ℂ) • B.e s c) =
      M.det ^ B.r s • ∑ a ∈ Finset.range (m + 1 + 1),
        (-(downOne (m + 1) c : ℂ) * symEntry M (m + 1) a c) • B.e s a := by
    rw [mulVec_smul', B.act M s c (by omega), smul_comm, Finset.smul_sum, hm]
    simp only [smul_smul]
  have hR : ∀ a, symEntry M m a c • B.nextVec (Sum.inr s) a =
      splitVec ((symEntry M m a c * (downZero (m + 1) a : ℂ)) • B.e s (a + 1))
        ((symEntry M m a c * -(downOne (m + 1) a : ℂ)) • B.e s a) := by
    intro a
    change _ • splitVec _ _ = _
    rw [smul_splitVec, smul_smul, smul_smul, hm]
  rw [Finset.sum_congr rfl fun a _ => hR a, sum_splitVec, smul_splitVec]
  change (kronMat (matTensorPow M n) M).mulVec (splitVec _ _) = _
  rw [hm, kronMat_mulVec_splitVec, hZ, hO]
  congr 1
  · rw [smul_comm (M 0 0), smul_comm (M 0 1), ← smul_add, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, Finset.sum_range_succ', pow_succ, mul_smul (M.det ^ B.r s) M.det]
    congr 1
    have h0 : M 0 0 • ((downZero (m + 1) c : ℂ) * symEntry M (m + 1) 0 (c + 1)) • B.e s 0 +
        M 0 1 • (-(downOne (m + 1) c : ℂ) * symEntry M (m + 1) 0 c) • B.e s 0 = 0 := by
      rw [smul_smul, smul_smul, ← add_smul]
      have h := symEntry_down_zero_zero M hc
      rw [show M 0 0 * ((downZero (m + 1) c : ℂ) * symEntry M (m + 1) 0 (c + 1)) +
        M 0 1 * (-(downOne (m + 1) c : ℂ) * symEntry M (m + 1) 0 c) = 0 by linear_combination h, zero_smul]
    rw [h0, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h := symEntry_down_zero M hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    rw [smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1; linear_combination h
  · rw [smul_comm (M 1 0), smul_comm (M 1 1), ← smul_add, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, Finset.sum_range_succ, pow_succ, mul_smul (M.det ^ B.r s) M.det]
    congr 1
    have h0 : M 1 0 • ((downZero (m + 1) c : ℂ) * symEntry M (m + 1) (m + 1) (c + 1)) • B.e s (m + 1) +
        M 1 1 • (-(downOne (m + 1) c : ℂ) * symEntry M (m + 1) (m + 1) c) • B.e s (m + 1) = 0 := by
      rw [smul_smul, smul_smul, ← add_smul]
      have h := symEntry_down_one_last M hc
      rw [show M 1 0 * ((downZero (m + 1) c : ℂ) * symEntry M (m + 1) (m + 1) (c + 1)) +
        M 1 1 * (-(downOne (m + 1) c : ℂ) * symEntry M (m + 1) (m + 1) c) = 0 by linear_combination h,
        zero_smul]
    rw [h0, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h := symEntry_down_one M hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    rw [smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1; linear_combination h

/-- The index `r` of the blocks of `n + 1` qubits. -/
def nextR : B.NextIndex → ℕ
  | Sum.inl s => B.r s
  | Sum.inr s => B.r s + 1

theorem sum_subtype_level :
    ∑ s : {s : B.ι // 2 * B.r s < n}, (n - 2 * B.r s) = ∑ s, (n - 2 * B.r s) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun s => 2 * B.r s < n) (by simp)
    (fun s => n - 2 * B.r s), Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rfl
  · omega

theorem blockMult_succ {n q : ℕ} (hq : q + 1 ≤ n + 1) :
    blockMult (n + 1) (q + 1) = blockMult n (q + 1) + blockMult n q := by
  have h1 : ((n + 1 + 1).choose (q + 1) : ℝ) = ((n + 1).choose q : ℝ) + ((n + 1).choose (q + 1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ (n + 1) q
  have h2 : ((n + 1).choose (q + 1) : ℝ) * ((q : ℝ) + 1) = ((n + 1).choose q : ℝ) * ((n : ℝ) + 1 - q) := by
    have h := Nat.choose_succ_right_eq (n + 1) q
    have h3 : ((n + 1 - q : ℕ) : ℝ) = (n : ℝ) + 1 - q := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h3]
    exact_mod_cast h
  unfold blockMult
  rw [h1]
  push_cast
  field_simp
  linear_combination (2 : ℝ) * h2

end SpinBasis

/-- The spin basis exists for every number of qubits. -/
theorem exists_spinBasis : ∀ n : ℕ, Nonempty (SpinBasis n)
  | 0 => ⟨{
      ι := Unit
      instFintype := inferInstance
      instDecidableEq := inferInstance
      r := fun _ => 0
      r_le := fun _ => le_rfl
      e := fun _ _ _ => 1
      orth := by
        intro s s' b b' hb hb'
        obtain rfl : b = 0 := by omega
        obtain rfl : b' = 0 := by omega
        change (∑ _i : Fin 1, star (1 : ℂ) * 1) = _
        simp
      card := by simp
      act := by
        intro M s b hb
        obtain rfl : b = 0 := by omega
        change (1 : Mat 1).mulVec _ = _
        rw [Matrix.one_mulVec]
        funext i
        simp [symEntry, columnPoly]
      count := by
        intro q hq
        obtain rfl : q = 0 := by omega
        simp [blockMult] }⟩
  | n + 1 => by
    obtain ⟨B⟩ := exists_spinBasis n
    have hup : ∀ s : B.ι, n + 1 - 2 * B.r s = n - 2 * B.r s + 1 := fun s => by
      have := B.r_le s; omega
    refine ⟨{
      ι := B.NextIndex
      instFintype := inferInstance
      instDecidableEq := inferInstance
      r := B.nextR
      r_le := ?_
      e := B.nextVec
      orth := ?_
      card := ?_
      act := ?_
      count := ?_ }⟩
    · rintro (s | s)
      · have := B.r_le s; change 2 * B.r s ≤ n + 1; omega
      · have := s.2; change 2 * (B.r s + 1) ≤ n + 1; omega
    · rintro (s | s) (s' | s') c c' hc hc'
      · change c ≤ n + 1 - 2 * B.r s at hc
        change c' ≤ n + 1 - 2 * B.r s' at hc'
        rw [hup] at hc hc'
        refine (B.inner_up_up s s' hc hc').trans ?_
        simp only [Sum.inl.injEq]
      · change c ≤ n + 1 - 2 * B.r s at hc
        change c' ≤ n + 1 - 2 * (B.r s' + 1) at hc'
        rw [hup] at hc
        have := s'.2
        refine (B.inner_up_down s s' hc (c' := c') (by omega)).trans ?_
        simp
      · change c ≤ n + 1 - 2 * (B.r s + 1) at hc
        change c' ≤ n + 1 - 2 * B.r s' at hc'
        rw [hup] at hc'
        have := s.2
        refine (innerC_conj_symm (B.nextVec (Sum.inl s') c') (B.nextVec (Sum.inr s) c)).symm.trans ?_
        rw [B.inner_up_down s' s hc' (c' := c) (by omega)]
        simp
      · change c ≤ n + 1 - 2 * (B.r s + 1) at hc
        change c' ≤ n + 1 - 2 * (B.r s' + 1) at hc'
        have := s.2
        have := s'.2
        refine (B.inner_down_down s s' (c := c) (c' := c') (by omega) (by omega)).trans ?_
        simp only [Sum.inr.injEq]
    · rw [Fintype.sum_sum_type]
      have h1 : ∑ s : B.ι, (n + 1 - 2 * B.nextR (Sum.inl s) + 1) = ∑ s : B.ι, (n - 2 * B.r s) + ∑ _s : B.ι, 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        change n + 1 - 2 * B.r s + 1 = _
        rw [hup]
      have h2 : ∑ s : {s : B.ι // 2 * B.r s < n}, (n + 1 - 2 * B.nextR (Sum.inr s) + 1) =
          ∑ s : B.ι, (n - 2 * B.r s) := by
        rw [← B.sum_subtype_level]
        refine Finset.sum_congr rfl fun s _ => ?_
        change n + 1 - 2 * (B.r s + 1) + 1 = _
        have := s.2
        omega
      rw [h1, h2, pow_succ, ← B.card, Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.sum_mul]
      simp only [mul_two, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      ring
    · intro M s c hc
      change (kronMat (matTensorPow M n) M).mulVec (B.nextVec s c) = _
      rcases s with s | s
      · change c ≤ n + 1 - 2 * B.r s at hc
        rw [hup] at hc
        rw [B.act_up M s hc]
        change _ = M.det ^ B.r s • ∑ a ∈ Finset.range (n + 1 - 2 * B.r s + 1),
          symEntry M (n + 1 - 2 * B.r s) a c • _
        rw [hup]
        rfl
      · change c ≤ n + 1 - 2 * (B.r s + 1) at hc
        have hs := s.2
        rw [B.act_down M s (m := n + 1 - 2 * (B.r s + 1)) (by omega) hc]
        rfl
    · intro q hq
      have hsplit : (Finset.univ.filter fun s : B.NextIndex => B.nextR s = q).card =
          (Finset.univ.filter fun s : B.ι => B.r s = q).card +
            (Finset.univ.filter fun s : {s : B.ι // 2 * B.r s < n} => B.r s + 1 = q).card := by
        simp only [Finset.card_filter]
        rw [Fintype.sum_sum_type]
        rfl
      rcases Nat.lt_or_ge (n + 1) (2 * q) with h | h
      · have hq2 : 2 * q = n + 2 := by omega
        have h1 : (Finset.univ.filter fun s : B.NextIndex => B.nextR s = q) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr ?_
          rintro (s | s) _ hs
          · have := B.r_le s; change B.r s = q at hs; omega
          · have := s.2; change B.r s + 1 = q at hs; omega
        have h2 : (2 * q : ℝ) = n + 2 := by exact_mod_cast hq2
        rw [h1]
        unfold blockMult
        push_cast
        rw [show (n : ℝ) + 1 + 1 - 2 * q = 0 by linarith]
        simp
      · rw [hsplit]
        push_cast
        rw [B.count q h]
        cases q with
        | zero => simp [blockMult]; field_simp
        | succ q =>
          have h3 : (Finset.univ.filter fun s : {s : B.ι // 2 * B.r s < n} => B.r s + 1 = q + 1).card =
              (Finset.univ.filter fun s : B.ι => B.r s = q).card := by
            rw [← Finset.card_map (Function.Embedding.subtype _)]
            congr 1
            ext s
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
            constructor
            · rintro ⟨_, h4⟩; omega
            · intro h4; exact ⟨by omega, by omega⟩
          rw [h3, B.count q (by omega), SpinBasis.blockMult_succ (by omega)]

end DepolarizingCriterion
