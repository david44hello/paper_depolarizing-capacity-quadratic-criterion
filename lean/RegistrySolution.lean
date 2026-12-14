/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic

import DepolarizingCriterion.LaneB.Sec6TiltedCert

/-! # Quadratic tests for independent qubit depolarizing channels

The single comparison extends the finite matrix bounds and the three-use
witness of Sections 2, 4, 6 and 8 to unequal visibilities and arbitrarily
placed completely depolarizing sites. It makes no coding or distillation
assertion and does not infer a three-use CHSH violation.
-/

@[expose] public section
noncomputable section

namespace BlockThreshold

open scoped Matrix ComplexOrder

abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Visibility := Set.Icc (0 : ℝ) 1

/-- Tensor product in lexicographic order. -/
def kron {d e : ℕ} (A : Square d) (B : Square e) : Square (d * e) :=
  (Matrix.kroneckerMap (· * ·) A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Tensor action on arbitrary matrices, expanded on matrix units. -/
def parallel {d e : ℕ} (F : Square d → Square d) (G : Square e → Square e)
    (M : Square (d * e)) : Square (d * e) :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin e,
    M (finProdFinEquiv (i,k)) (finProdFinEquiv (j,l)) •
      kron (F (Matrix.single i j 1)) (G (Matrix.single k l 1))

/-- The unital, self-adjoint qubit depolarizing map at visibility t. -/
def depol (t : Visibility) (M : Square 2) : Square 2 :=
  ((t : ℝ) : ℂ) • M + (((1 - (t : ℝ)) / 2 : ℝ) : ℂ) • M.trace • (1 : Square 2)

/-- Independent sites with visibilities t(0), ..., t(n−1). -/
def block (t : ℕ → Visibility) : (n : ℕ) → Square (2^n) → Square (2^n)
  | 0 => id
  | n + 1 => parallel (block t n) (depol (t n))

/-- Number of sites with nonzero visibility. -/
def active (t : ℕ → Visibility) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => (t i : ℝ) ≠ 0).card

def quadratic {d : ℕ} (c : ℝ) (F : Square d → Square d) : Prop :=
  ∀ Z, ((c : ℂ) • F (Z * Zᴴ + Zᴴ * Z) - F Z * (F Z)ᴴ).PosSemidef

def contraction {d : ℕ} (A : Square d) : Prop :=
  A.IsHermitian ∧ (1 - A * A).PosSemidef

/-- Supremum of the CHSH score over local Hermitian contractions. -/
def score {r d : ℕ} (ω : Square (r*d)) : ℝ :=
  sSup {s : ℝ | ∃ (A₀ A₁ : Square r) (B₀ B₁ : Square d),
    contraction A₀ ∧ contraction A₁ ∧ contraction B₀ ∧ contraction B₁ ∧
    s = (ω * (kron (A₀ + A₁) B₀ + kron (A₀ - A₁) B₁)).trace.re}

end BlockThreshold
end
end

noncomputable section
namespace BlockThreshold
open scoped Matrix ComplexOrder

open DepolarizingCriterion
open QuantumChannel

variable {d e f g : ℕ} {A : QuantumChannel d d} {B : QuantumChannel e e}
  {C : QuantumChannel f f} {D : QuantumChannel g g}
  {c : ℝ} {n : ℕ} {t : ℕ → Visibility}

/-- A is obtainable from one use of B by physical pre- and postprocessing. -/
private def From (A : QuantumChannel d d) (B : QuantumChannel e e) : Prop :=
  ∃ (E : QuantumChannel d e) (F : QuantumChannel e d),
    ∀ M, A.apply M = F.apply (B.apply (E.apply M))

private lemma same {A' : QuantumChannel d d} (he : ∀ M, A.apply M = A'.apply M) : From A A' :=
  ⟨QuantumChannel.id d, QuantumChannel.id d, by simp only [apply_id, he, implies_true]⟩

private lemma refl (A : QuantumChannel d d) : From A A := same (fun _ => rfl)

private lemma From.trans (h : From A B) (k : From B C) : From A C := by
  obtain ⟨E,F,h⟩ := h
  obtain ⟨G,H,k⟩ := k
  exact ⟨G.comp E, F.comp H, fun M => by rw [h, k, apply_comp, apply_comp]⟩

private lemma From.tensor (h : From A B) (k : From C D) : From (A.tensor C) (B.tensor D) := by
  obtain ⟨E,F,h⟩ := h
  obtain ⟨G,H,k⟩ := k
  refine ⟨E.tensor G, F.tensor H, fun M => ?_⟩
  have ha : ∀ M, A.apply M = (F.comp (B.comp E)).apply M := fun M => by
    rw [apply_comp, apply_comp, h]
  have hb : ∀ M, C.apply M = (H.comp (D.comp G)).apply M := fun M => by
    rw [apply_comp, apply_comp, k]
  rw [apply_tensor_congr ha hb, apply_tensor_comp, apply_comp, apply_tensor_comp, apply_comp]

private lemma From.bound (h : From A B) (hc : 1/2 ≤ c) (hb : SatisfiesQuadBound c B) :
    SatisfiesQuadBound c A := by
  obtain ⟨E,F,k⟩ := h
  have he : ∀ M, A.apply M = (F.comp (B.comp E)).apply M := fun M => by
    rw [apply_comp, apply_comp, k]
  have q := c01_quadratic_criterion_equivalence
  apply (q.2.2.2.1 A c hc).mpr
  intro u v huv
  rw [sldRatio_eq_of_apply_eq he]
  exact (q.2.2.2.1 _ c hc).mp (q.2.1 c (by linarith) B E F hb) u v huv

private def relabel (s : Fin e ≃ Fin d) : QuantumChannel d e where
  numKraus := 1
  kraus := fun _ => (1 : Mat d).submatrix s _root_.id
  trace_preserving := by
    rw [Fin.sum_univ_one, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_id_id]

private lemma relabel_apply (s : Fin e ≃ Fin d) (M : Mat d) :
    (relabel s).apply M = M.submatrix s s := by
  change (∑ _ : Fin 1, (1 : Mat d).submatrix s _root_.id * M *
    ((1 : Mat d).submatrix s _root_.id)ᴴ) = _
  rw [Fin.sum_univ_one, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  have he : M.submatrix (Equiv.refl _) (Equiv.refl _) = M := Matrix.submatrix_id_id _
  conv_lhs => arg 1; arg 2; rw [← he]
  rw [show (_root_.id : Fin d → Fin d) = ⇑(Equiv.refl (Fin d)) by rfl]
  rw [Matrix.submatrix_mul_equiv _ _ s (Equiv.refl _) (Equiv.refl _),
    Matrix.submatrix_mul_equiv _ _ s (Equiv.refl _) s, Matrix.one_mul, Matrix.mul_one]

private lemma cancel_label (s : Fin e ≃ Fin d) (M : Mat d) :
    (relabel s.symm).apply ((relabel s).apply M) = M := by
  rw [relabel_apply, relabel_apply]
  ext i j
  simp

private def unitLabel (d : ℕ) : Fin (d * 1) ≃ Fin d :=
  finProdFinEquiv.symm.trans (Equiv.prodUnique _ _)

private lemma label_one (M : Mat d) : (relabel (unitLabel d)).apply M = kronMat M (1 : Mat 1) := by
  rw [relabel_apply]
  ext i j
  simp [kronMat, kronRect, unitLabel, Matrix.one_apply]
  intro h
  exact (h (Subsingleton.elim _ _)).elim

private lemma right_unit (A : QuantumChannel d d) :
    From A (A.tensor (QuantumChannel.id 1)) ∧ From (A.tensor (QuantumChannel.id 1)) A := by
  let s := unitLabel d
  have he (M : Mat d) : (A.tensor (QuantumChannel.id 1)).apply ((relabel s).apply M) =
      (relabel s).apply (A.apply M) := by
    unfold s
    rw [label_one, label_one, apply_tensor_kronMat, apply_id]
  refine ⟨⟨relabel s, relabel s.symm, fun M => by rw [he, cancel_label]⟩,
    ⟨relabel s.symm, relabel s, fun M => ?_⟩⟩
  rw [← he]
  exact congrArg (A.tensor (QuantumChannel.id 1)).apply (cancel_label s.symm M).symm

private def qubit (x : Visibility) := depolChannel x.val x.property.1 x.property.2

private def eraseBit : QuantumChannel 2 1 where
  numKraus := 2
  kraus := fun i => Matrix.single 0 i 1
  trace_preserving := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two]

private def prepareBit : QuantumChannel 1 2 where
  numKraus := 1
  kraus := fun _ => Matrix.single 0 0 1
  trace_preserving := by
    ext i j
    fin_cases i
    fin_cases j
    simp

private lemma unit_fixed (M N : Mat 1) (he : M.trace = N.trace) : M = N := by
  ext i j
  fin_cases i
  fin_cases j
  simpa [Matrix.trace] using he

private lemma skip (Q : QuantumChannel 2 2) : From (QuantumChannel.id 1) Q := by
  refine ⟨prepareBit, eraseBit, fun M => unit_fixed _ _ ?_⟩
  simp only [apply_trace]

private lemma recreate {x : Visibility} (hz : (x : ℝ) = 0) :
    From (qubit x) (QuantumChannel.id 1) := by
  refine ⟨eraseBit, (qubit x).comp prepareBit, fun M => ?_⟩
  rw [apply_comp]
  simp only [qubit, depolChannel_apply, depolApply, hz, apply_trace, Complex.ofReal_zero,
    zero_smul, zero_add]

private lemma keep_left (A : QuantumChannel d d) (Q : QuantumChannel 2 2) :
    From A (A.tensor Q) :=
  (right_unit A).1.trans ((refl A).tensor (skip Q))

private lemma drop_zero (A : QuantumChannel d d) {x : Visibility} (hz : (x : ℝ) = 0) :
    From (A.tensor (qubit x)) A :=
  ((refl A).tensor (recreate hz)).trans (right_unit A).2

private lemma less_noise {x y : Visibility} (hxy : (x : ℝ) ≤ y) (hy : 0 < (y : ℝ)) :
    From (qubit x) (qubit y) := by
  refine ⟨QuantumChannel.id 2, depolChannel ((x : ℝ) / (y : ℝ))
    (div_nonneg x.property.1 hy.le) ((div_le_one hy).mpr hxy), fun M => ?_⟩
  simp only [apply_id, qubit, depolChannel_apply]
  exact depolApply_comp _ _ hy.ne' _

private def channel (t : ℕ → Visibility) : (n : ℕ) → QuantumChannel (2^n) (2^n)
  | 0 => QuantumChannel.id 1
  | n+1 => (channel t n).tensor (qubit (t n))

private lemma act_zero (t : ℕ → Visibility) : active t 0 = 0 := by simp [active]

private lemma act_succ (t : ℕ → Visibility) (n : ℕ) :
    active t (n+1) = if (t n : ℝ) = 0 then active t n else active t n + 1 := by
  unfold active
  rw [Finset.range_add_one, Finset.filter_insert]
  split <;> simp_all

private lemma keep_single (t : ℕ → Visibility) {i : ℕ} (hi : i < n) :
    From (qubit (t i)) (channel t n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [channel]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · have hskip : From (QuantumChannel.id 1) (channel t i) := by
        clear ih hi
        induction i with
        | zero => exact refl _
        | succ i k => exact k.trans (keep_left _ _)
      have hfirst : From (qubit (t i)) ((QuantumChannel.id 1).tensor (qubit (t i))) :=
        same (fun M => ((qubit (t i)).apply_tensorPow_one_qubit M).symm)
      exact hfirst.trans (hskip.tensor (refl _))
    · exact (ih hlt).trans (keep_left _ _)

private lemma fewer_copies (Q : QuantumChannel 2 2) {j k : ℕ} (h : j ≤ k) :
    From (Q.tensorPow j) (Q.tensorPow k) := by
  induction k, h using Nat.le_induction with
  | base => exact refl _
  | succ k _ ih => exact ih.trans (keep_left _ _)

/-- Simulate the block from homogeneous copies at a common upper visibility.
The scalar tensor unit handles the empty active set. -/
private lemma upper_simulation {s : Visibility} (hs : 0 < (s : ℝ))
    (h : ∀ i < n, (t i : ℝ) ≤ s) :
    From (channel t n) ((qubit s).tensorPow (active t n)) := by
  induction n with
  | zero => rw [act_zero, channel, tensorPow]; exact refl _
  | succ n ih =>
    have hprev := ih (fun i hi => h i (by omega))
    rw [channel, act_succ]
    by_cases hz : (t n : ℝ) = 0
    · rw [ite_eq_left hz]
      exact (drop_zero _ hz).trans hprev
    · rw [ite_eq_right hz, tensorPow]
      exact hprev.tensor (less_noise (h n (by omega)) hs)

/-- The opposite simulation drops the inactive sites and adds local noise. -/
private lemma lower_simulation {a : Visibility}
    (h : ∀ i < n, (t i : ℝ) = 0 ∨ (a : ℝ) ≤ t i) :
    From ((qubit a).tensorPow (active t n)) (channel t n) := by
  induction n with
  | zero => rw [act_zero, channel, tensorPow]; exact refl _
  | succ n ih =>
    have hprev := ih (fun i hi => h i (by omega))
    rw [channel, act_succ]
    by_cases hz : (t n : ℝ) = 0
    · rw [ite_eq_left hz]
      exact hprev.trans (keep_left _ _)
    · rw [ite_eq_right hz, tensorPow]
      exact hprev.tensor (less_noise ((h n (by omega)).resolve_left hz)
        (lt_of_le_of_ne (t n).property.1 (Ne.symm hz)))

/-- The off-diagonal matrix unit detects a single visibility, including one. -/
private lemma single_lower {x : Visibility} (h : SatisfiesQuadBound c (qubit x)) :
    (x : ℝ) ^ 2 ≤ c := by
  let Z : Mat 2 := !![0,1;0,0]
  have hid : Z * Zᴴ + Zᴴ * Z = 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [Z]
  have hh := h Z
  rw [hid, adjoint_one] at hh
  have he : (qubit x).adjoint Z = ((x : ℝ) : ℂ) • Z := by
    unfold qubit
    rw [depolChannel_adjoint]
    simp [depolApply, Z, Matrix.trace_fin_two]
  rw [he] at hh
  have hd := hh.diag_nonneg (i := 0)
  have hre := (Complex.nonneg_iff.mp hd).1
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Matrix.smul_apply] at hre
  simp [Z] at hre
  nlinarith

private lemma sufficient (hc : 1/2 ≤ c) (hc' : c < 1)
    (ha : active t n ≤ 2) (hsq : ∀ i < n, (t i : ℝ)^2 ≤ c) :
    SatisfiesQuadBound c (channel t n) := by
  have hpos : 0 < c := by linarith
  have hr := Real.sqrt_pos.mpr hpos
  have he := Real.sq_sqrt hpos.le
  have hr' : Real.sqrt c < 1 := by nlinarith
  let s : Visibility := ⟨Real.sqrt c, hr.le, hr'.le⟩
  have hle : ∀ i < n, (t i : ℝ) ≤ (s : ℝ) := by
    intro i hi
    change _ ≤ Real.sqrt c
    nlinarith [hsq i hi]
  apply ((upper_simulation hr hle).trans (fewer_copies (qubit s) ha)).bound hc
  apply (c01_quadratic_criterion_equivalence.2.2.2.1 _ c hc).mpr
  intro u v huv
  exact (depol_two_use_sldRatio_le _ hr hr' u v huv).trans he.le

private lemma channel_parallel (A : QuantumChannel d d) (B : QuantumChannel e e) :
    parallel A.apply B.apply = (A.tensor B).apply := by
  funext M
  conv_rhs => rw [mat_eq_sum_single_kron M]
  simp only [apply_sum, apply_smul, apply_tensor_kronMat]
  rfl

private lemma channel_apply (t : ℕ → Visibility) (n : ℕ) :
    block t n = (channel t n).apply := by
  induction n with
  | zero => rw [block, channel]; exact funext fun M => (apply_id 1 M).symm
  | succ n ih =>
    have he : depol (t n) = (qubit (t n)).apply :=
      funext (fun M => (depolChannel_apply _ _ _ M).symm)
    rw [block, channel, ih, he]
    exact channel_parallel _ _

private lemma kraus_hermitian (t : ℕ → Visibility) (n : ℕ)
    (i : Fin (channel t n).numKraus) :
    ((channel t n).kraus i)ᴴ = (channel t n).kraus i := by
  induction n with
  | zero => exact Matrix.conjTranspose_one
  | succ n ih =>
    have hk (j : Fin 4) : (depolKraus (t n) j)ᴴ = depolKraus (t n) j := by
      fin_cases j <;>
        (ext k l; fin_cases k <;> fin_cases l <;>
          simp [depolKraus, pauliI, pauliX, pauliY, pauliZ])
    change Fin ((channel t n).numKraus * 4) at i
    change (kronRect ((channel t n).kraus (finProdFinEquiv.symm i).1)
      (depolKraus (t n) (finProdFinEquiv.symm i).2))ᴴ = _
    rw [kronRect_conjTranspose, ih, hk]
    rfl

private lemma channel_adjoint (t : ℕ → Visibility) (n : ℕ) :
    block t n = (channel t n).adjoint := by
  rw [channel_apply]
  funext M
  simp only [QuantumChannel.apply, adjoint, kraus_hermitian]

private lemma no_chsh (h : SatisfiesQuadCriterion (channel t n))
    (r : ℕ) (ρ : Square (r * 2^n)) (hp : ρ.PosSemidef) (htr : ρ.trace = 1) :
    score (r := r) (d := 2^n) (parallel _root_.id (block t n) ρ) ≤ 2 := by
  have he : (_root_.id : Square r → Square r) = (QuantumChannel.id r).apply :=
    funext fun M => (apply_id r M).symm
  rw [channel_apply, he, channel_parallel]
  exact c04_chsh_violation_breaks_quadratic_criterion.1 (dA := r) _ ρ h ⟨hp,htr⟩


/- The normalization from the supporting tilted certificate is repeated here
because the normalized vectors are private to that module. -/
private noncomputable def tiltedU0 : Fin (2 ^ 3) → ℂ :=
  fun i => (((tiltedU i : ℝ) / Real.sqrt (8137 : ℝ) : ℝ) : ℂ)

private noncomputable def tiltedV0 : Fin (2 ^ 3) → ℂ :=
  fun i => (((tiltedV i : ℝ) / Real.sqrt (15577 : ℝ) : ℝ) : ℂ)

private theorem tilted_orthonormal : IsOrthonormalPair tiltedU0 tiltedV0 := by
  have hU_sq : ∑ i : Fin 8, (tiltedU i : ℝ) ^ 2 = 8137 := by
    rw [Fin.sum_univ_eight]; norm_num [tiltedU]
  have hV_sq : ∑ i : Fin 8, (tiltedV i : ℝ) ^ 2 = 15577 := by
    rw [Fin.sum_univ_eight]; norm_num [tiltedV]
  have hUV : ∑ i : Fin 8, (tiltedU i : ℝ) * (tiltedV i : ℝ) = 0 := by
    rw [Fin.sum_univ_eight]; norm_num [tiltedU, tiltedV]
  refine ⟨?_, ?_, ?_⟩
  · unfold IsUnitVec normSq tiltedU0
    change ∑ i : Fin 8, _ = 1
    simp only [Complex.normSq_ofReal]
    have h1 : ∀ i : Fin 8,
        ((tiltedU i : ℝ) / Real.sqrt 8137) * ((tiltedU i : ℝ) / Real.sqrt 8137) =
        (tiltedU i : ℝ) ^ 2 / 8137 := by
      intro i
      rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by norm_num)]
    simp_rw [h1]
    rw [← Finset.sum_div, hU_sq]
    norm_num
  · unfold IsUnitVec normSq tiltedV0
    change ∑ i : Fin 8, _ = 1
    simp only [Complex.normSq_ofReal]
    have h1 : ∀ i : Fin 8,
        ((tiltedV i : ℝ) / Real.sqrt 15577) * ((tiltedV i : ℝ) / Real.sqrt 15577) =
        (tiltedV i : ℝ) ^ 2 / 15577 := by
      intro i
      rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by norm_num)]
    simp_rw [h1]
    rw [← Finset.sum_div, hV_sq]
    norm_num
  · unfold innerC tiltedU0 tiltedV0
    change ∑ i : Fin 8, _ = 0
    have h1 : ∑ i : Fin 8, star (((tiltedU i : ℝ) / Real.sqrt 8137 : ℝ) : ℂ) *
        (((tiltedV i : ℝ) / Real.sqrt 15577 : ℝ) : ℂ) =
        (((∑ i : Fin 8, (tiltedU i : ℝ) * (tiltedV i : ℝ)) /
          (Real.sqrt 8137 * Real.sqrt 15577) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [h1, hUV]; simp

private def floorSite : Visibility := ⟨tiltedT, tiltedT_nonneg, tiltedT_le_one⟩

private lemma three_fail (hc : 1/2 ≤ c) (hc' : c ≤ 1/2 + 2576179 / 10^15) :
    ¬ SatisfiesQuadBound c ((qubit floorSite).tensorPow 3) := by
  intro h
  have hle := (c01_quadratic_criterion_equivalence.2.2.2.1 _ c hc).mp h
    tiltedU0 tiltedV0 tilted_orthonormal
  have hlow : (2576179 : ℝ) / 10 ^ 15 <
      sldRatio ((qubit floorSite).tensorPow 3) tiltedU0 tiltedV0 - 1 / 2 :=
    c11_tilted_integer_certificate_and_werner_corollary.2.2.2.1.1
  linarith

private lemma threshold (n : ℕ) (t : ℕ → Visibility)
    (ht : ∀ i < n, (t i : ℝ) = 0 ∨ (floorSite : ℝ) ≤ (t i : ℝ))
    (hc : 1/2 ≤ c) (hc' : c ≤ 1/2 + 2576179 / 10^15) :
    quadratic c (block t n) ↔ active t n ≤ 2 ∧ ∀ i < n, (t i : ℝ)^2 ≤ c := by
  rw [channel_adjoint]
  change SatisfiesQuadBound c (channel t n) ↔ _
  constructor
  · intro hb
    refine ⟨?_, fun i hi => single_lower ((keep_single t hi).bound hc hb)⟩
    by_contra! hmany
    have hsim := (fewer_copies (qubit floorSite) (show 3 ≤ active t n from hmany)).trans
      (lower_simulation ht)
    exact three_fail hc hc' (hsim.bound hc hb)
  · rintro ⟨ha,hsq⟩
    exact sufficient hc (by linarith) ha hsq

end BlockThreshold
end

@[expose] public section
noncomputable section
namespace BlockThreshold

open scoped Matrix ComplexOrder

/-- For positive length and each visibility zero or in [26430389/37500000,1],
the quadratic bound for c in [1/2,1/2 + 2576179/10^15] holds exactly when
at most two sites are active and each squared visibility is at most c.
For the same visibility range, if at most two sites are active and every
visibility is at most 1/√2, every joint input with an arbitrary finite reference
gives CHSH score at most two. -/
theorem depolarizing_block_threshold (n : ℕ) (_hn : 0 < n) (t : ℕ → Visibility)
    (ht : ∀ i < n, (t i : ℝ) = 0 ∨ (26430389 : ℝ) / 37500000 ≤ (t i : ℝ)) :
    (∀ c : ℝ, 1/2 ≤ c → c ≤ 1/2 + 2576179 / 10^15 →
      (quadratic c (block t n) ↔ active t n ≤ 2 ∧ ∀ i < n, (t i : ℝ)^2 ≤ c)) ∧
    (active t n ≤ 2 → (∀ i < n, (t i : ℝ) ≤ 1 / Real.sqrt 2) →
      ∀ (r : ℕ) (ρ : Square (r * 2^n)), ρ.PosSemidef → ρ.trace = 1 →
        score (r := r) (d := 2^n) (parallel id (block t n) ρ) ≤ 2) := by
  refine ⟨fun _ hc hc' => threshold n t ht hc hc', ?_⟩
  intro ha hs
  have hsq (i : ℕ) (hi : i < n) : (t i : ℝ)^2 ≤ 1/2 := by
    calc
      _ ≤ (1 / Real.sqrt 2 : ℝ)^2 := pow_le_pow_left₀ (t i).property.1 (hs i hi) 2
      _ = 1/2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  exact no_chsh (sufficient (c := 1/2) le_rfl (by norm_num) ha hsq)

end BlockThreshold
