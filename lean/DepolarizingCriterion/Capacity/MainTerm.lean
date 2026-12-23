-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.MainValue
public import DepolarizingCriterion.Capacity.MainBounds
public import DepolarizingCriterion.Capacity.IndexTails

/-!
# The completed square is a combination of moments (Section 7)

Up to an exponentially small error, the linear and the quadratic part of the completed square are combinations of the
moments of `L = n + 1 - 2 r`, with the coefficients of `MainCoefficients`.
-/

@[expose] public section

open scoped BigOperators

namespace DepolarizingCriterion

open MainPart

/-! ### The weights of the level moments -/

private noncomputable def w0 (a β L : ℝ) : ℝ := a ^ 2 + β ^ 2 * L ^ 2 - a ^ 2 / L ^ 2 - β ^ 2
private noncomputable def w1 (a β L : ℝ) : ℝ := 2 * a * β * L - 6 * a * β / L
private noncomputable def w2 (a β L : ℝ) : ℝ := β ^ 2 * L ^ 2 - a ^ 2 / L ^ 2 - 6 * β ^ 2
private noncomputable def w3 (a β L : ℝ) : ℝ := -(2 * a * β / L)
private noncomputable def w4 (β : ℝ) : ℝ := -β ^ 2

private theorem square_expand {l b L a β : ℝ} (hL : L ≠ 0) (hl : l = L - 1) :
    2 * ((l - b) * (b + 1) * (a / L + β * (2 * b + 1 - l)) ^ 2 +
      (l - b + 1) * b * (a / L + β * (2 * b - 1 - l)) ^ 2) =
      w0 a β L + w1 a β L * (2 * b - l) + w2 a β L * (2 * b - l) ^ 2 + w3 a β L * (2 * b - l) ^ 3 +
        w4 β * (2 * b - l) ^ 4 := by
  subst hl
  unfold w0 w1 w2 w3 w4
  field_simp
  ring

private theorem al_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    al (1 / (n : ℝ)) ((k : ℝ) - n / 2) = 2 * ((n : ℝ) - k) / n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold al
  field_simp
  ring

private theorem trialSlope_eq {n : ℕ} (hn : 0 < n) (k r : ℕ) (t x : ℝ) :
    trialSlope n k t ((n : ℝ) - 2 * r + 1) x =
      al (1 / (n : ℝ)) ((k : ℝ) - n / 2) / ((n : ℝ) + 1 - 2 * r) + be (1 / (n : ℝ)) t * x := by
  rw [al_eq hn, show (n : ℝ) + 1 - 2 * r = (n : ℝ) - 2 * r + 1 by ring]
  unfold trialSlope be
  rw [div_div]
  congr 1
  generalize 1 - t ^ 2 = s
  ring

private theorem level_pos {n r : ℕ} (hr : r ∈ Finset.range (n / 2 + 1)) :
    2 * r ≤ n ∧ (1 : ℝ) ≤ (n : ℝ) + 1 - 2 * r ∧ (n : ℝ) + 1 - 2 * r ≤ n + 1 := by
  have hr' : 2 * r ≤ n := by have := Finset.mem_range.mp hr; omega
  have h : (2 * r : ℝ) ≤ n := by exact_mod_cast hr'
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  exact ⟨hr', by linarith, by linarith⟩

private theorem trialQuadratic_eq {n : ℕ} (hn : 0 < n) (k : ℕ) (t : ℝ) :
    trialQuadratic n k t = ∑ r ∈ Finset.range (n / 2 + 1),
      (w0 (al (1 / (n : ℝ)) ((k : ℝ) - n / 2)) (be (1 / (n : ℝ)) t) ((n : ℝ) + 1 - 2 * r) * levelPower n k t r 0 +
       w1 (al (1 / (n : ℝ)) ((k : ℝ) - n / 2)) (be (1 / (n : ℝ)) t) ((n : ℝ) + 1 - 2 * r) * levelPower n k t r 1 +
       w2 (al (1 / (n : ℝ)) ((k : ℝ) - n / 2)) (be (1 / (n : ℝ)) t) ((n : ℝ) + 1 - 2 * r) * levelPower n k t r 2 +
       w3 (al (1 / (n : ℝ)) ((k : ℝ) - n / 2)) (be (1 / (n : ℝ)) t) ((n : ℝ) + 1 - 2 * r) * levelPower n k t r 3 +
       w4 (be (1 / (n : ℝ)) t) * levelPower n k t r 4) := by
  unfold trialQuadratic hiddenMean levelPower
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨-, hL1, -⟩ := level_pos hr
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  rw [trialSlope_eq hn, trialSlope_eq hn, square_expand (by linarith) (by ring)]
  ring

private theorem trialLinear_eq {n : ℕ} (hn : 0 < n) (k : ℕ) (t : ℝ) :
    trialLinear n k t = 4 * Real.sqrt (((k : ℝ) + 1) / (n - k)) * ∑ r ∈ Finset.range (n / 2 + 1),
      (al (1 / (n : ℝ)) ((k : ℝ) - n / 2) / ((n : ℝ) + 1 - 2 * r) * transitionPower n k t r 0 +
        be (1 / (n : ℝ)) t * transitionPower n k t r 1) := by
  unfold trialLinear hiddenMean transitionPower
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  rw [trialSlope_eq hn]
  ring

private theorem weight_bounds {a β B L N : ℝ} (hL1 : 1 ≤ L) (hLN : L ≤ N) (ha : |a| ≤ 2) (hβ0 : 0 ≤ β) (hβ : β ≤ B) :
    |w0 a β L| ≤ (8 + 16 * B + 8 * B ^ 2) * N ^ 2 ∧ |w1 a β L| ≤ (8 + 16 * B + 8 * B ^ 2) * N ^ 2 ∧
    |w2 a β L| ≤ (8 + 16 * B + 8 * B ^ 2) * N ^ 2 ∧ |w3 a β L| ≤ (8 + 16 * B + 8 * B ^ 2) * N ^ 2 ∧
    |w4 β| ≤ (8 + 16 * B + 8 * B ^ 2) * N ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hB0 : 0 ≤ B := hβ0.trans hβ
  have hN1 : 1 ≤ N := hL1.trans hLN
  obtain ⟨i, hi⟩ : ∃ i, i = L⁻¹ := ⟨_, rfl⟩
  have hi0 : 0 ≤ i := by rw [hi]; positivity
  have hi1 : i ≤ 1 := by rw [hi]; exact inv_le_one_of_one_le₀ hL1
  have ha2 : a ^ 2 ≤ 4 := by
    have := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
    linarith
  have h1 : 0 ≤ a ^ 2 := sq_nonneg a
  have h2 : β ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
  have h3 : L ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hL0.le hLN 2
  have h4 : 0 ≤ β ^ 2 := sq_nonneg β
  have h5 : β ^ 2 * L ^ 2 ≤ B ^ 2 * N ^ 2 := mul_le_mul h2 h3 (sq_nonneg L) (sq_nonneg B)
  have h6 : 0 ≤ β ^ 2 * L ^ 2 := by positivity
  have h7 : a ^ 2 * i ^ 2 ≤ 4 := by
    have : i ^ 2 ≤ 1 := pow_le_one₀ hi0 hi1
    calc
      _ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left this h1
      _ ≤ 4 := by linarith
  have h8 : 0 ≤ a ^ 2 * i ^ 2 := by positivity
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
  have hNN : N ≤ N ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hN1
  have h9 : |a * β| ≤ 2 * B := by
    rw [abs_mul, abs_of_nonneg hβ0]; exact mul_le_mul ha hβ hβ0 (by norm_num)
  have h10 : |a * β * L| ≤ 2 * B * N ^ 2 := by
    rw [abs_mul, abs_of_pos hL0]; exact mul_le_mul h9 (hLN.trans hNN) hL0.le (by positivity)
  have h11 : |a * β * i| ≤ 2 * B * N ^ 2 := by
    rw [abs_mul, abs_of_nonneg hi0]; exact mul_le_mul h9 (hi1.trans hN2) hi0 (by positivity)
  have h12 : B ^ 2 ≤ B ^ 2 * N ^ 2 := le_mul_of_one_le_right (sq_nonneg B) hN2
  have h13 : 0 ≤ B * N ^ 2 := by positivity
  have hW : (8 + 16 * B + 8 * B ^ 2) * N ^ 2 = 8 * N ^ 2 + 16 * (B * N ^ 2) + 8 * (B ^ 2 * N ^ 2) := by ring
  obtain ⟨h14, h15⟩ := abs_le.mp h10
  obtain ⟨h16, h17⟩ := abs_le.mp h11
  have e0 : w0 a β L = a ^ 2 + β ^ 2 * L ^ 2 - a ^ 2 * i ^ 2 - β ^ 2 := by unfold w0; rw [hi]; ring
  have e1 : w1 a β L = 2 * (a * β * L) - 6 * (a * β * i) := by unfold w1; rw [hi]; ring
  have e2 : w2 a β L = β ^ 2 * L ^ 2 - a ^ 2 * i ^ 2 - 6 * β ^ 2 := by unfold w2; rw [hi]; ring
  have e3 : w3 a β L = -(2 * (a * β * i)) := by unfold w3; rw [hi]; ring
  have e4 : w4 β = -β ^ 2 := rfl
  rw [e0, e1, e2, e3, e4, hW]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

private theorem abs_mul_sub_le {w x y W E : ℝ} (hw : |w| ≤ W) (hxy : |x - y| ≤ E) : |w * x - w * y| ≤ W * E := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul hw hxy (abs_nonneg _) ((abs_nonneg _).trans hw)

/-! ### The block sums at the main values -/

private theorem wt_eq {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ≠ 0) : wt (1 / (n : ℝ)) t = 1 / (((n : ℝ) + 1) * t) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold wt
  field_simp

private theorem blockMass_eq {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ≠ 0) (r : ℕ) :
    blockMass n t r = indexWeight n t r * (((n : ℝ) + 1 - 2 * r) * wt (1 / (n : ℝ)) t) := by
  rw [wt_eq hn ht]
  unfold blockMass
  ring

private theorem combine_quadratic {v m t L iw N : ℝ} (hN : N = 1 / v) (hv : v ≠ 0) (ht : t ≠ 0) (hL : L ≠ 0) (g0 : 1 + v ≠ 0)
    (g1 : 1 - v ≠ 0) (g2 : 1 - 2 * v ≠ 0) (g3 : 1 - 3 * v ≠ 0) :
    w0 (al v m) (be v t) L * (iw * (L * wt v t)) +
      w1 (al v m) (be v t) L * (iw * (L * wt v t) * levelMeanOne N t m L) +
      w2 (al v m) (be v t) L * (iw * (L * wt v t) * levelMeanTwo N t m L) +
      w3 (al v m) (be v t) L * (iw * (L * wt v t) * levelMeanThree N t m L) +
      w4 (be v t) * (iw * (L * wt v t) * levelMeanFour N t m L) =
    iw * (quad0 v m t + quad1 v m t * L + quad2 v m t * L ^ 2 + quad3 v m t * L ^ 3 + quad4 v m t * L ^ 4 +
      quad5 v m t * L ^ 5 + v * quadInv v m t / L) := by
  subst hN
  rw [levelMeanOne_eq L hv ht, levelMeanTwo_eq L hv ht g1, levelMeanThree_eq L hv ht g1 g2,
    levelMeanFour_eq L hv ht g1 g2 g3]
  have hinv : v * quadInv v m t = -(wt v t * (al v m ^ 2 * (1 + c20 v m t))) := by
    unfold quadInv wt; ring
  rw [hinv]
  unfold w0 w1 w2 w3 w4 quad0 quad1 quad2 quad3 quad4 quad5
  field_simp
  ring

private theorem combine_linear {v m t L iw N K : ℝ} (hN : N = 1 / v) (hK : K = N / 2 + m) (hv : v ≠ 0) (ht : t ≠ 0)
    (hL : L ≠ 0) (g1 : 1 - v ≠ 0) :
    al v m / L * (iw * (L * wt v t) * ((N - K) / N * (L - 1 / t))) +
      be v t * (iw * (L * wt v t) * ((N - K) * (2 * K + 1 - N) * (L ^ 2 * t ^ 2 - 3 * L * t + 3 - t ^ 2) /
        (N * (N - 1) * t ^ 2))) =
    iw * (al v m * lin0 v m t + al v m * lin1 v m t * L + al v m * lin2 v m t * L ^ 2 + al v m * lin3 v m t * L ^ 3 +
      0 * L ^ 4 + 0 * L ^ 5 + 0 / L) := by
  have h1 : (N - K) / N = al v m / 2 := by
    subst hN; subst hK; unfold al; field_simp; ring
  have h2 : ∀ P : ℝ, (N - K) * (2 * K + 1 - N) * P / (N * (N - 1) * t ^ 2) =
      al v m / 2 * ((2 * m + 1) * v / ((1 - v) * t ^ 2)) * P := by
    intro P
    have e1 : N - 1 = (1 - v) / v := by rw [hN]; field_simp
    rw [e1, show (N - K) * (2 * K + 1 - N) * P / (N * ((1 - v) / v) * t ^ 2) =
      (N - K) / N * ((2 * K + 1 - N) * P / ((1 - v) / v * t ^ 2)) by
        rw [div_mul_div_comm, mul_assoc (N - K), mul_assoc N], h1, hK]
    field_simp
    ring
  rw [h1, h2]
  unfold lin0 lin1 lin2 lin3 ga
  field_simp
  ring

/-- The sum of `1 / L` over the block indices. -/
noncomputable def inverseMoment (n : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r / ((n : ℝ) + 1 - 2 * r)

private theorem abs_sum_polynomial_le {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {q0 q1 q2 q3 q4 q5 z Q : ℝ}
    (h0 : |q0| ≤ Q) (h1 : |q1| ≤ Q) (h2 : |q2| ≤ Q) (h3 : |q3| ≤ Q) (h4 : |q4| ≤ Q) (h5 : |q5| ≤ Q) :
    |∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r * (q0 + q1 * ((n : ℝ) + 1 - 2 * r) +
        q2 * ((n : ℝ) + 1 - 2 * r) ^ 2 + q3 * ((n : ℝ) + 1 - 2 * r) ^ 3 + q4 * ((n : ℝ) + 1 - 2 * r) ^ 4 +
        q5 * ((n : ℝ) + 1 - 2 * r) ^ 5 + z / ((n : ℝ) + 1 - 2 * r)) -
      (q0 * levelMoment n t 0 + q1 * levelMoment n t 1 + q2 * levelMoment n t 2 + q3 * levelMoment n t 3 +
        q4 * levelMoment n t 4 + q5 * levelMoment n t 5 + z * inverseMoment n t)| ≤
      6 * (Q * (((n : ℝ) + 2) ^ 6 * Real.exp (-(n * t ^ 2 / 16)))) := by
  set E : ℝ := ((n : ℝ) + 2) ^ 6 * Real.exp (-(n * t ^ 2 / 16)) with hE
  have hS : ∀ s : ℕ, s ≤ 5 → |(∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r * ((n : ℝ) + 1 - 2 * r) ^ s) -
      levelMoment n t s| ≤ E := by
    intro s hs
    refine (abs_sum_index_sub_levelMoment_le ht0 ht1 s).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h : (1 : ℝ) ≤ (n : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    exact pow_le_pow_right₀ h (by omega)
  have hsum : ∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r * (q0 + q1 * ((n : ℝ) + 1 - 2 * r) +
        q2 * ((n : ℝ) + 1 - 2 * r) ^ 2 + q3 * ((n : ℝ) + 1 - 2 * r) ^ 3 + q4 * ((n : ℝ) + 1 - 2 * r) ^ 4 +
        q5 * ((n : ℝ) + 1 - 2 * r) ^ 5 + z / ((n : ℝ) + 1 - 2 * r)) =
      q0 * (∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r * ((n : ℝ) + 1 - 2 * r) ^ 0) +
      q1 * (∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r * ((n : ℝ) + 1 - 2 * r) ^ 1) +
      q2 * (∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r * ((n : ℝ) + 1 - 2 * r) ^ 2) +
      q3 * (∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r * ((n : ℝ) + 1 - 2 * r) ^ 3) +
      q4 * (∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r * ((n : ℝ) + 1 - 2 * r) ^ 4) +
      q5 * (∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r * ((n : ℝ) + 1 - 2 * r) ^ 5) +
      z * inverseMoment n t := by
    unfold inverseMoment
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsum]
  have k0 := abs_le.mp (abs_mul_sub_le h0 (hS 0 (by norm_num)))
  have k1 := abs_le.mp (abs_mul_sub_le h1 (hS 1 (by norm_num)))
  have k2 := abs_le.mp (abs_mul_sub_le h2 (hS 2 (by norm_num)))
  have k3 := abs_le.mp (abs_mul_sub_le h3 (hS 3 (by norm_num)))
  have k4 := abs_le.mp (abs_mul_sub_le h4 (hS 4 (by norm_num)))
  have k5 := abs_le.mp (abs_mul_sub_le h5 (hS 5 (by norm_num)))
  rw [abs_le]
  constructor <;> linarith [k0.1, k0.2, k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2]

/-! ### The two parts of the completed square -/

/-- The main part of `trialQuadratic`. -/
noncomputable def mainQuadratic (n k : ℕ) (t : ℝ) : ℝ :=
  quad0 (1 / (n : ℝ)) ((k : ℝ) - n / 2) t * levelMoment n t 0 +
    quad1 (1 / (n : ℝ)) ((k : ℝ) - n / 2) t * levelMoment n t 1 +
    quad2 (1 / (n : ℝ)) ((k : ℝ) - n / 2) t * levelMoment n t 2 +
    quad3 (1 / (n : ℝ)) ((k : ℝ) - n / 2) t * levelMoment n t 3 +
    quad4 (1 / (n : ℝ)) ((k : ℝ) - n / 2) t * levelMoment n t 4 +
    quad5 (1 / (n : ℝ)) ((k : ℝ) - n / 2) t * levelMoment n t 5 +
    1 / (n : ℝ) * quadInv (1 / (n : ℝ)) ((k : ℝ) - n / 2) t * inverseMoment n t

/-- The main part of `trialLinear`, without the square root and without the factor `2 (n - k) / n`. -/
noncomputable def mainLinear (n k : ℕ) (t : ℝ) : ℝ :=
  lin0 (1 / (n : ℝ)) ((k : ℝ) - n / 2) t * levelMoment n t 0 +
    lin1 (1 / (n : ℝ)) ((k : ℝ) - n / 2) t * levelMoment n t 1 +
    lin2 (1 / (n : ℝ)) ((k : ℝ) - n / 2) t * levelMoment n t 2 +
    lin3 (1 / (n : ℝ)) ((k : ℝ) - n / 2) t * levelMoment n t 3

private theorem small_params {n k : ℕ} {t T : ℝ} (hT1 : T < 1) (hT0 : 0 < T) (hn : 8 ≤ n) (hk : k ≤ n)
    (ht0 : T / 2 ≤ t) (ht1 : t ≤ (1 + T) / 2) :
    0 ≤ 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 1 / 8 ∧ |al (1 / (n : ℝ)) ((k : ℝ) - n / 2)| ≤ 2 ∧
      0 ≤ be (1 / (n : ℝ)) t ∧ be (1 / (n : ℝ)) t ≤ 2 / (1 - T) := by
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hv0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hv1 : 1 / (n : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hnR
  have hkR : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hT : 0 < 1 - T := by linarith
  have hs : (1 - T) / 2 ≤ 1 - t ^ 2 := by nlinarith
  refine ⟨hv0, hv1, ?_, ?_, ?_⟩
  · rw [al_eq (by omega), abs_of_nonneg (by have : (0 : ℝ) ≤ (n : ℝ) - k := by linarith
                                            positivity), div_le_iff₀ hn0]
    linarith
  · unfold be
    exact div_nonneg (sq_nonneg _) (by linarith)
  · unfold be
    have h1 : (1 / (n : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ hv0 (by linarith)
    calc
      (1 / (n : ℝ)) ^ 2 / (1 - t ^ 2) ≤ 1 / ((1 - T) / 2) := div_le_div₀ zero_le_one h1 (by linarith) hs
      _ = 2 / (1 - T) := by field_simp

private theorem sum_low_le {n : ℕ} {t A : ℝ} (hA : 0 ≤ A) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ r ∈ Finset.range (n / 2 + 1), A * ((n : ℝ) + 1) ^ 10 * lowWeight n t r ≤
      A * (((n : ℝ) + 2) ^ 11 * Real.exp (-(n * t ^ 2 / 16))) := by
  rw [← Finset.mul_sum]
  have h := sum_low_half_le (n := n) ht0 ht1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc
    _ ≤ A * ((n : ℝ) + 1) ^ 10 * (((n : ℝ) + 1) * Real.exp (-(n * t ^ 2 / 16))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = A * (((n : ℝ) + 1) ^ 11 * Real.exp (-(n * t ^ 2 / 16))) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hA
        exact pow_le_pow_left₀ (by linarith) (by linarith) 11

private theorem lowWeight_nonneg {n r : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ lowWeight n t r := by
  have : 0 ≤ (1 - t) / 2 := by linarith
  unfold lowWeight
  positivity

theorem exists_trialQuadratic_bound {T M : ℝ} (hT0 : 0 < T) (hT1 : T < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n k : ℕ) (t : ℝ), 8 ≤ n → k ≤ n → |(k : ℝ) - n / 2| ≤ M → T / 2 ≤ t → t ≤ (1 + T) / 2 →
      |trialQuadratic n k t - mainQuadratic n k t| ≤ C * (((n : ℝ) + 2) ^ 11 * Real.exp (-(n * t ^ 2 / 16))) := by
  obtain ⟨A, hA0, hA⟩ := exists_levelPower_bound (t₀ := T / 2) (by linarith)
  obtain ⟨Q0, hQ0, hb0⟩ := region_bound (quad0_cont (M := M) hT0 hT1)
  obtain ⟨Q1, hQ1, hb1⟩ := region_bound (quad1_cont (M := M) hT0 hT1)
  obtain ⟨Q2, hQ2, hb2⟩ := region_bound (quad2_cont (M := M) hT0 hT1)
  obtain ⟨Q3, hQ3, hb3⟩ := region_bound (quad3_cont (M := M) hT0 hT1)
  obtain ⟨Q4, hQ4, hb4⟩ := region_bound (quad4_cont (M := M) hT0 hT1)
  obtain ⟨Q5, hQ5, hb5⟩ := region_bound (quad5_cont (M := M) hT0 hT1)
  set Q : ℝ := Q0 + Q1 + Q2 + Q3 + Q4 + Q5 with hQ
  set B : ℝ := 2 / (1 - T) with hB
  have hB0 : 0 ≤ B := by rw [hB]; exact div_nonneg (by norm_num) (by linarith)
  set W : ℝ := 8 + 16 * B + 8 * B ^ 2 with hW
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  refine ⟨5 * (W * A) + 6 * Q, by positivity, fun n k t hn hk hm ht0 ht1 => ?_⟩
  obtain ⟨hv0, hv1, ha, hβ0, hβ⟩ := small_params hT1 hT0 hn hk ht0 ht1
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have ht0' : 0 < t := by linarith
  have ht1' : t < 1 := by linarith
  set v : ℝ := 1 / (n : ℝ) with hv
  set m : ℝ := (k : ℝ) - n / 2 with hmdef
  have hvne : v ≠ 0 := by rw [hv]; positivity
  have hNv : (n : ℝ) = 1 / v := by rw [hv, one_div_one_div]
  set E : ℝ := ((n : ℝ) + 2) ^ 11 * Real.exp (-(n * t ^ 2 / 16)) with hE
  have step1 : |trialQuadratic n k t - ∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r *
      (quad0 v m t + quad1 v m t * ((n : ℝ) + 1 - 2 * r) + quad2 v m t * ((n : ℝ) + 1 - 2 * r) ^ 2 +
        quad3 v m t * ((n : ℝ) + 1 - 2 * r) ^ 3 + quad4 v m t * ((n : ℝ) + 1 - 2 * r) ^ 4 +
        quad5 v m t * ((n : ℝ) + 1 - 2 * r) ^ 5 + v * quadInv v m t / ((n : ℝ) + 1 - 2 * r))| ≤ 5 * (W * A) * E := by
    rw [trialQuadratic_eq hn0, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun r hr => ?_) (sum_low_le (by positivity) ht0'.le ht1'.le)
    obtain ⟨hr', hL1, hL2⟩ := level_pos hr
    obtain ⟨b0, b1, b2, b3, b4⟩ := weight_bounds hL1 hL2 ha hβ0 hβ
    obtain ⟨d0, d1, d2, d3, d4⟩ := hA n k r t (by omega) hk hr' ht0 ht1'
    rw [blockMass_eq hn0 ht0'.ne'] at d0 d1 d2 d3 d4
    have hcomb := combine_quadratic (v := v) (m := m) (t := t) (L := (n : ℝ) + 1 - 2 * r) (iw := indexWeight n t r) hNv hvne
      ht0'.ne' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [← hcomb]
    have f0 := abs_le.mp (abs_mul_sub_le b0 d0)
    have f1 := abs_le.mp (abs_mul_sub_le b1 d1)
    have f2 := abs_le.mp (abs_mul_sub_le b2 d2)
    have f3 := abs_le.mp (abs_mul_sub_le b3 d3)
    have f4 := abs_le.mp (abs_mul_sub_le b4 d4)
    have hbound : 5 * (W * A) * ((n : ℝ) + 1) ^ 10 * lowWeight n t r =
        5 * (W * ((n : ℝ) + 1) ^ 2 * (A * ((n : ℝ) + 1) ^ 8 * lowWeight n t r)) := by ring
    rw [hbound, abs_le]
    constructor <;> linarith [f0.1, f0.2, f1.1, f1.2, f2.1, f2.2, f3.1, f3.2, f4.1, f4.2]
  have step2 := abs_sum_polynomial_le (n := n) (z := v * quadInv v m t) (Q := Q) ht0'.le ht1'.le
    ((hb0 v m t hv0 hv1 hm ht0 ht1).trans (by rw [hQ]; linarith))
    ((hb1 v m t hv0 hv1 hm ht0 ht1).trans (by rw [hQ]; linarith))
    ((hb2 v m t hv0 hv1 hm ht0 ht1).trans (by rw [hQ]; linarith))
    ((hb3 v m t hv0 hv1 hm ht0 ht1).trans (by rw [hQ]; linarith))
    ((hb4 v m t hv0 hv1 hm ht0 ht1).trans (by rw [hQ]; linarith))
    ((hb5 v m t hv0 hv1 hm ht0 ht1).trans (by rw [hQ]; linarith))
  have hEE : ((n : ℝ) + 2) ^ 6 * Real.exp (-(n * t ^ 2 / 16)) ≤ E := by
    rw [hE]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (Real.exp_pos _).le
  have hQE := mul_le_mul_of_nonneg_left hEE (show 0 ≤ Q by positivity)
  unfold mainQuadratic
  obtain ⟨s1, s2⟩ := abs_le.mp step1
  obtain ⟨s3, s4⟩ := abs_le.mp step2
  rw [abs_le]
  constructor <;> linarith

theorem exists_trialLinear_bound {T M : ℝ} (hT0 : 0 < T) (hT1 : T < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n k : ℕ) (t : ℝ), 8 ≤ n → k < n → |(k : ℝ) - n / 2| ≤ M → T / 2 ≤ t → t ≤ (1 + T) / 2 →
      |trialLinear n k t - 4 * Real.sqrt ((1 + 2 * (1 / (n : ℝ)) + 2 * (1 / (n : ℝ)) * ((k : ℝ) - n / 2)) *
          (1 - 2 * (1 / (n : ℝ)) * ((k : ℝ) - n / 2))) * mainLinear n k t| ≤
        C * (((n : ℝ) + 2) ^ 12 * Real.exp (-(n * t ^ 2 / 16))) := by
  obtain ⟨A, hA0, hA⟩ := exists_transitionPower_bound (t₀ := T / 2) (by linarith)
  obtain ⟨Q0, hQ0, hb0⟩ := region_bound (lin0_cont (M := M) hT0 hT1)
  obtain ⟨Q1, hQ1, hb1⟩ := region_bound (lin1_cont (M := M) hT0 hT1)
  obtain ⟨Q2, hQ2, hb2⟩ := region_bound (lin2_cont (M := M) hT0 hT1)
  obtain ⟨Q3, hQ3, hb3⟩ := region_bound (lin3_cont (M := M) hT0 hT1)
  set Q : ℝ := 2 * (Q0 + Q1 + Q2 + Q3) with hQ
  set B : ℝ := 2 / (1 - T) with hB
  have hB0 : 0 ≤ B := by rw [hB]; exact div_nonneg (by norm_num) (by linarith)
  refine ⟨4 * ((2 + B) * A + 6 * Q), by positivity, fun n k t hn hk hm ht0 ht1 => ?_⟩
  obtain ⟨hv0, hv1, ha, hβ0, hβ⟩ := small_params hT1 hT0 hn hk.le ht0 ht1
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have ht0' : 0 < t := by linarith
  have ht1' : t < 1 := by linarith
  have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set κ : ℝ := Real.sqrt (((k : ℝ) + 1) / (n - k)) with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ1 : κ ≤ (n : ℝ) + 2 := by
    rw [hκ]
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have h1 : ((k : ℝ) + 1) / (n - k) ≤ (k : ℝ) + 1 := div_le_self (by linarith) (by linarith)
    nlinarith
  have hroot : κ * al (1 / (n : ℝ)) ((k : ℝ) - n / 2) =
      Real.sqrt ((1 + 2 * (1 / (n : ℝ)) + 2 * (1 / (n : ℝ)) * ((k : ℝ) - n / 2)) *
        (1 - 2 * (1 / (n : ℝ)) * ((k : ℝ) - n / 2))) := by
    have hd : 0 < (n : ℝ) - k := by linarith
    have h1 : (1 + 2 * (1 / (n : ℝ)) + 2 * (1 / (n : ℝ)) * ((k : ℝ) - n / 2)) *
        (1 - 2 * (1 / (n : ℝ)) * ((k : ℝ) - n / 2)) = ((k : ℝ) + 1) / (n - k) * (2 * ((n : ℝ) - k) / n) ^ 2 := by
      field_simp
      ring
    rw [h1, al_eq hn0, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [← hroot]
  set v : ℝ := 1 / (n : ℝ) with hv
  set m : ℝ := (k : ℝ) - n / 2 with hmdef
  have hvne : v ≠ 0 := by rw [hv]; positivity
  have hNv : (n : ℝ) = 1 / v := by rw [hv, one_div_one_div]
  set E : ℝ := ((n : ℝ) + 2) ^ 11 * Real.exp (-(n * t ^ 2 / 16)) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  set S : ℝ := ∑ r ∈ Finset.range (n / 2 + 1), (al v m / ((n : ℝ) + 1 - 2 * r) * transitionPower n k t r 0 +
    be v t * transitionPower n k t r 1) with hS
  have hlin : trialLinear n k t = 4 * κ * S := trialLinear_eq hn0 k t
  have step1 : |S - ∑ r ∈ Finset.range (n / 2 + 1), indexWeight n t r *
      (al v m * lin0 v m t + al v m * lin1 v m t * ((n : ℝ) + 1 - 2 * r) +
        al v m * lin2 v m t * ((n : ℝ) + 1 - 2 * r) ^ 2 + al v m * lin3 v m t * ((n : ℝ) + 1 - 2 * r) ^ 3 +
        0 * ((n : ℝ) + 1 - 2 * r) ^ 4 + 0 * ((n : ℝ) + 1 - 2 * r) ^ 5 + 0 / ((n : ℝ) + 1 - 2 * r))| ≤
      (2 + B) * A * E := by
    rw [hS, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun r hr => ?_) (sum_low_le (by positivity) ht0'.le ht1'.le)
    obtain ⟨hr', hL1, hL2⟩ := level_pos hr
    obtain ⟨d0, d1⟩ := hA n k r t (by omega) hk.le hr' ht0 ht1'
    rw [blockMass_eq hn0 ht0'.ne'] at d0 d1
    have hcomb := combine_linear (v := v) (m := m) (t := t) (L := (n : ℝ) + 1 - 2 * r) (iw := indexWeight n t r)
      (K := (k : ℝ)) hNv (by rw [hmdef]; ring) hvne ht0'.ne' (by linarith) (by linarith)
    rw [← hcomb]
    have b0 : |al v m / ((n : ℝ) + 1 - 2 * r)| ≤ 2 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1 - 2 * r)]
      exact (div_le_self (abs_nonneg _) hL1).trans ha
    have b1 : |be v t| ≤ B := by rw [abs_of_nonneg hβ0]; exact hβ
    have f0 := abs_le.mp (abs_mul_sub_le b0 d0)
    have f1 := abs_le.mp (abs_mul_sub_le b1 d1)
    have hlow : 0 ≤ A * ((n : ℝ) + 1) ^ 8 * lowWeight n t r := by
      have := lowWeight_nonneg (n := n) (r := r) ht0'.le ht1'.le
      positivity
    have hbound : (2 + B) * (A * ((n : ℝ) + 1) ^ 8 * lowWeight n t r) ≤
        (2 + B) * A * ((n : ℝ) + 1) ^ 10 * lowWeight n t r := by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have h2 : (2 + B) * A * ((n : ℝ) + 1) ^ 10 * lowWeight n t r =
        (2 + B) * (A * ((n : ℝ) + 1) ^ 8 * lowWeight n t r) * ((n : ℝ) + 1) ^ 2 := by ring
      rw [h2]
      exact le_mul_of_one_le_right (by positivity) h1
    refine le_trans ?_ hbound
    rw [abs_le]
    constructor <;> linarith [f0.1, f0.2, f1.1, f1.2]
  have hprod : ∀ {q C : ℝ}, 0 ≤ C → |q| ≤ C → |al v m * q| ≤ 2 * C := fun hC hq => by
    rw [abs_mul]; exact mul_le_mul ha hq (abs_nonneg _) (by norm_num)
  have hQ' : 0 ≤ Q := by positivity
  have step2 := abs_sum_polynomial_le (n := n) (z := 0) (Q := Q) (q4 := 0) (q5 := 0) ht0'.le ht1'.le
    ((hprod hQ0 (hb0 v m t hv0 hv1 hm ht0 ht1)).trans (by rw [hQ]; linarith))
    ((hprod hQ1 (hb1 v m t hv0 hv1 hm ht0 ht1)).trans (by rw [hQ]; linarith))
    ((hprod hQ2 (hb2 v m t hv0 hv1 hm ht0 ht1)).trans (by rw [hQ]; linarith))
    ((hprod hQ3 (hb3 v m t hv0 hv1 hm ht0 ht1)).trans (by rw [hQ]; linarith))
    (by simpa using hQ') (by simpa using hQ')
  have hEE : ((n : ℝ) + 2) ^ 6 * Real.exp (-(n * t ^ 2 / 16)) ≤ E := by
    rw [hE]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (Real.exp_pos _).le
  have hQE := mul_le_mul_of_nonneg_left hEE hQ'
  have hdiff : |S - al v m * mainLinear n k t| ≤ ((2 + B) * A + 6 * Q) * E := by
    unfold mainLinear
    obtain ⟨s1, s2⟩ := abs_le.mp step1
    obtain ⟨s3, s4⟩ := abs_le.mp step2
    rw [abs_le]
    constructor <;> linarith
  rw [hlin, show 4 * κ * S - 4 * (κ * al v m) * mainLinear n k t = 4 * κ * (S - al v m * mainLinear n k t) by ring,
    abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 4 * ((n : ℝ) + 2) * (((2 + B) * A + 6 * Q) * E) :=
        mul_le_mul (by linarith) hdiff (abs_nonneg _) (by positivity)
    _ = _ := by rw [hE]; ring

end DepolarizingCriterion
