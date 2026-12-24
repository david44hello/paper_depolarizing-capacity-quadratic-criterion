-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.MainCoefficients

/-!
# The value of the completed square to third order, exact part (Section 7)
-/

@[expose] public section

namespace DepolarizingCriterion

namespace MainPart

/-! ### Exact values of the parts -/

theorem value_two {v m t l2 l3 : ℝ} (hv : v ≠ 0) (ht : t ≠ 0) (hs : 1 - t ^ 2 ≠ 0) (g0 : 1 + v ≠ 0) (g1 : 1 - v ≠ 0) (g2 : 1 - 2 * v ≠ 0)
    (g3 : 1 - 3 * v ≠ 0)
    (h2 : l2 = (1 / v + 1) ^ 2 * t ^ 2 + (1 / v + 1) * (1 - t ^ 2))
    (h3 : l3 = (1 / v + 1) ^ 3 * t ^ 3 + 3 * (1 / v + 1) ^ 2 * t * (1 - t ^ 2) - 2 * (1 / v + 1) * t * (1 - t ^ 2)) :
    wt v t * (2 * al v m * be v t * (c10 v m t * l2 + c11 v m t * l3)) =
      ((4 * m * t ^ 2) / ((1 - t ^ 2))) * v + ((8 * m - 4 * m * t ^ 2 - 8 * m ^ 2 * t ^ 2) / ((1 - t ^ 2))) * v ^ 2 +
      v ^ 3 * remTwo v m t := by
  subst h2
  subst h3
  have e : 1 / v + 1 = (1 + v) / v := by field_simp
  rw [e]
  unfold wt al be c10 c11 remTwo
  field_simp
  ring

theorem value_three {v m t l3 l4 l5 : ℝ} (hv : v ≠ 0) (ht : t ≠ 0) (hs : 1 - t ^ 2 ≠ 0) (g0 : 1 + v ≠ 0) (g1 : 1 - v ≠ 0) (g2 : 1 - 2 * v ≠ 0)
    (g3 : 1 - 3 * v ≠ 0)
    (h3 : l3 = (1 / v + 1) ^ 3 * t ^ 3 + 3 * (1 / v + 1) ^ 2 * t * (1 - t ^ 2) - 2 * (1 / v + 1) * t * (1 - t ^ 2))
    (h4 : l4 = (1 / v + 1) ^ 4 * t ^ 4 + 6 * (1 / v + 1) ^ 3 * t ^ 2 * (1 - t ^ 2) +
      (1 / v + 1) ^ 2 * (1 - t ^ 2) * (3 - 11 * t ^ 2) - 2 * (1 / v + 1) * (1 - t ^ 2) * (1 - 3 * t ^ 2))
    (h5 : l5 = (1 / v + 1) ^ 5 * t ^ 5 + 10 * (1 / v + 1) ^ 4 * t ^ 3 * (1 - t ^ 2) +
      5 * (1 / v + 1) ^ 3 * t * (1 - t ^ 2) * (3 - 7 * t ^ 2) -
      10 * (1 / v + 1) ^ 2 * t * (1 - t ^ 2) * (3 - 5 * t ^ 2) +
      8 * (1 / v + 1) * t * (1 - t ^ 2) * (2 - 3 * t ^ 2)) :
    wt v t * (be v t ^ 2 * (l3 + c20 v m t * l3 + c21 v m t * l4 + c22 v m t * l5)) =
      ((t ^ 2 - t ^ 4) / ((1 - t ^ 2) ^ 2)) * v + ((5 - 9 * t ^ 2 + 5 * t ^ 4 + 4 * m ^ 2 * t ^ 4) / ((1 - t ^ 2) ^
      2)) * v ^ 2 + v ^ 3 * remThree v m t := by
  subst h3
  subst h4
  subst h5
  have e : 1 / v + 1 = (1 + v) / v := by field_simp
  rw [e]
  unfold wt be c20 c21 c22 remThree
  field_simp
  ring

theorem value_four {v m t l1 : ℝ} (hv : v ≠ 0) (ht : t ≠ 0) (hs : 1 - t ^ 2 ≠ 0) (g0 : 1 + v ≠ 0) (g1 : 1 - v ≠ 0) (g2 : 1 - 2 * v ≠ 0)
    (g3 : 1 - 3 * v ≠ 0)
    (h1 : l1 = (1 / v + 1) * t) :
    wt v t * (-(al v m ^ 2) * (c21 v m t + c22 v m t * l1)) =
      ((-1 + t ^ 2) / (t ^ 2)) * v + ((-2 + 4 * m + t ^ 2 - 4 * m * t ^ 2 - 4 * m ^ 2 * t ^ 2) / (t ^ 2)) * v ^ 2 + v
      ^ 3 * remFour v m t := by
  subst h1
  have e : 1 / v + 1 = (1 + v) / v := by field_simp
  rw [e]
  unfold wt al c21 c22 remFour
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem value_five {v m t l1 l2 l3 : ℝ} (hv : v ≠ 0) (ht : t ≠ 0) (hs : 1 - t ^ 2 ≠ 0) (g0 : 1 + v ≠ 0) (g1 : 1 - v ≠ 0) (g2 : 1 - 2 * v ≠ 0)
    (g3 : 1 - 3 * v ≠ 0)
    (h1 : l1 = (1 / v + 1) * t)
    (h2 : l2 = (1 / v + 1) ^ 2 * t ^ 2 + (1 / v + 1) * (1 - t ^ 2))
    (h3 : l3 = (1 / v + 1) ^ 3 * t ^ 3 + 3 * (1 / v + 1) ^ 2 * t * (1 - t ^ 2) - 2 * (1 / v + 1) * t * (1 - t ^ 2)) :
    wt v t * (-(2 * al v m * be v t) * (c30 v m t + c31 v m t * l1 + c32 v m t * l2 + c33 v m t * l3 +
      3 * c10 v m t + 3 * c11 v m t * l1)) =
      ((-(12 * m) + 12 * m * t ^ 2) / ((1 - t ^ 2))) * v ^ 2 + v ^ 3 * remFive v m t := by
  subst h1
  subst h2
  subst h3
  have e : 1 / v + 1 = (1 + v) / v := by field_simp
  rw [e]
  unfold wt al be c10 c11 c30 c31 c32 c33 remFive
  generalize hd2 : 1 - 2 * v = d2 at *
  generalize hd1 : 1 - v = d1 at *
  field_simp
  rw [← hd2, ← hd1]
  ring

set_option maxHeartbeats 1000000 in
theorem value_six {v m t l1 l2 l3 l4 l5 : ℝ} (hv : v ≠ 0) (ht : t ≠ 0) (hs : 1 - t ^ 2 ≠ 0) (g0 : 1 + v ≠ 0) (g1 : 1 - v ≠ 0) (g2 : 1 - 2 * v ≠ 0)
    (g3 : 1 - 3 * v ≠ 0)
    (h1 : l1 = (1 / v + 1) * t)
    (h2 : l2 = (1 / v + 1) ^ 2 * t ^ 2 + (1 / v + 1) * (1 - t ^ 2))
    (h3 : l3 = (1 / v + 1) ^ 3 * t ^ 3 + 3 * (1 / v + 1) ^ 2 * t * (1 - t ^ 2) - 2 * (1 / v + 1) * t * (1 - t ^ 2))
    (h4 : l4 = (1 / v + 1) ^ 4 * t ^ 4 + 6 * (1 / v + 1) ^ 3 * t ^ 2 * (1 - t ^ 2) +
      (1 / v + 1) ^ 2 * (1 - t ^ 2) * (3 - 11 * t ^ 2) - 2 * (1 / v + 1) * (1 - t ^ 2) * (1 - 3 * t ^ 2))
    (h5 : l5 = (1 / v + 1) ^ 5 * t ^ 5 + 10 * (1 / v + 1) ^ 4 * t ^ 3 * (1 - t ^ 2) +
      5 * (1 / v + 1) ^ 3 * t * (1 - t ^ 2) * (3 - 7 * t ^ 2) -
      10 * (1 / v + 1) ^ 2 * t * (1 - t ^ 2) * (3 - 5 * t ^ 2) +
      8 * (1 / v + 1) * t * (1 - t ^ 2) * (2 - 3 * t ^ 2)) :
    wt v t * (-(be v t ^ 2) * (l1 + c40 v m t * l1 + c41 v m t * l2 + c42 v m t * l3 + c43 v m t * l4 +
      c44 v m t * l5 + 6 * (c20 v m t * l1 + c21 v m t * l2 + c22 v m t * l3))) =
      ((-3 + 6 * t ^ 2 - 3 * t ^ 4) / ((1 - t ^ 2) ^ 2)) * v ^ 2 + v ^ 3 * remSix v m t := by
  subst h1
  subst h2
  subst h3
  subst h4
  subst h5
  have e : 1 / v + 1 = (1 + v) / v := by field_simp
  rw [e]
  unfold wt be c20 c21 c22 c40 c41 c42 c43 c44 remSix
  generalize hd3 : 1 - 3 * v = d3 at *
  generalize hd2 : 1 - 2 * v = d2 at *
  generalize hd1 : 1 - v = d1 at *
  field_simp
  rw [← hd3, ← hd2, ← hd1]
  ring

theorem value_lin {v m t l1 l2 l3 : ℝ} (hv : v ≠ 0) (ht : t ≠ 0) (hs : 1 - t ^ 2 ≠ 0) (g0 : 1 + v ≠ 0) (g1 : 1 - v ≠ 0) (g2 : 1 - 2 * v ≠ 0)
    (g3 : 1 - 3 * v ≠ 0)
    (h1 : l1 = (1 / v + 1) * t)
    (h2 : l2 = (1 / v + 1) ^ 2 * t ^ 2 + (1 / v + 1) * (1 - t ^ 2))
    (h3 : l3 = (1 / v + 1) ^ 3 * t ^ 3 + 3 * (1 / v + 1) ^ 2 * t * (1 - t ^ 2) - 2 * (1 / v + 1) * t * (1 - t ^ 2)) :
    4 * rootPoly v m * (lin0 v m t + lin1 v m t * l1 + lin2 v m t * l2 + lin3 v m t * l3) =
      ((2 * t ^ 2 - 2 * t ^ 4) / (t ^ 2 * (1 - t ^ 2))) + ((-2 + 4 * t ^ 2 - 4 * m * t ^ 2 + 8 * m * t ^ 4) / (t ^ 2 *
      (1 - t ^ 2))) * v + ((4 * m - t ^ 2 - 12 * m * t ^ 2 + 3 * t ^ 4 - 4 * m ^ 2 * t ^ 2 + 12 * m * t ^ 4 + 4 * m ^
      2 * t ^ 4) / (t ^ 2 * (1 - t ^ 2))) * v ^ 2 + v ^ 3 * remLin v m t := by
  subst h1
  subst h2
  subst h3
  have e : 1 / v + 1 = (1 + v) / v := by field_simp
  rw [e]
  unfold lin0 lin1 lin2 lin3 ga al be rootPoly wt remLin
  field_simp
  ring

theorem lin_eq_linValue {v m t l1 l2 l3 : ℝ} (hv : v ≠ 0) (ht : t ≠ 0) (hs : 1 - t ^ 2 ≠ 0) (g0 : 1 + v ≠ 0) (g1 : 1 - v ≠ 0) (g2 : 1 - 2 * v ≠ 0)
    (g3 : 1 - 3 * v ≠ 0)
    (h1 : l1 = (1 / v + 1) * t)
    (h2 : l2 = (1 / v + 1) ^ 2 * t ^ 2 + (1 / v + 1) * (1 - t ^ 2))
    (h3 : l3 = (1 / v + 1) ^ 3 * t ^ 3 + 3 * (1 / v + 1) ^ 2 * t * (1 - t ^ 2) - 2 * (1 / v + 1) * t * (1 - t ^ 2)) :
    lin0 v m t + lin1 v m t * l1 + lin2 v m t * l2 + lin3 v m t * l3 = linValue v m t := by
  subst h1
  subst h2
  subst h3
  have e : 1 / v + 1 = (1 + v) / v := by field_simp
  rw [e]
  unfold lin0 lin1 lin2 lin3 ga al be wt linValue
  field_simp
  ring

theorem value_inv {v m t : ℝ} (ht : t ≠ 0) (g0 : 1 + v ≠ 0) (g1 : 1 - v ≠ 0) :
    v ^ 2 * (quadInv v m t / t) = ((1 - t ^ 2) / (t ^ 4)) * v ^ 2 + v ^ 3 * remInv v m t := by
  unfold quadInv al c20 remInv
  field_simp
  ring

/-- **The value of the main part**, with an explicit remainder of order `v ^ 3`. -/
theorem value_all {v m t l1 l2 l3 l4 l5 : ℝ} (hv : v ≠ 0) (ht : t ≠ 0) (hs : 1 - t ^ 2 ≠ 0) (g0 : 1 + v ≠ 0) (g1 : 1 - v ≠ 0) (g2 : 1 - 2 * v ≠ 0)
    (g3 : 1 - 3 * v ≠ 0)
    (h1 : l1 = (1 / v + 1) * t)
    (h2 : l2 = (1 / v + 1) ^ 2 * t ^ 2 + (1 / v + 1) * (1 - t ^ 2))
    (h3 : l3 = (1 / v + 1) ^ 3 * t ^ 3 + 3 * (1 / v + 1) ^ 2 * t * (1 - t ^ 2) - 2 * (1 / v + 1) * t * (1 - t ^ 2))
    (h4 : l4 = (1 / v + 1) ^ 4 * t ^ 4 + 6 * (1 / v + 1) ^ 3 * t ^ 2 * (1 - t ^ 2) +
      (1 / v + 1) ^ 2 * (1 - t ^ 2) * (3 - 11 * t ^ 2) - 2 * (1 / v + 1) * (1 - t ^ 2) * (1 - 3 * t ^ 2))
    (h5 : l5 = (1 / v + 1) ^ 5 * t ^ 5 + 10 * (1 / v + 1) ^ 4 * t ^ 3 * (1 - t ^ 2) +
      5 * (1 / v + 1) ^ 3 * t * (1 - t ^ 2) * (3 - 7 * t ^ 2) -
      10 * (1 / v + 1) ^ 2 * t * (1 - t ^ 2) * (3 - 5 * t ^ 2) +
      8 * (1 / v + 1) * t * (1 - t ^ 2) * (2 - 3 * t ^ 2)) :
    4 * rootPoly v m * (lin0 v m t + lin1 v m t * l1 + lin2 v m t * l2 + lin3 v m t * l3) -
      (quad0 v m t + quad1 v m t * l1 + quad2 v m t * l2 + quad3 v m t * l3 + quad4 v m t * l4 + quad5 v m t * l5) -
      v ^ 2 * (quadInv v m t / t) = 1 + rate t * v + second m t * v ^ 2 + v ^ 3 * remAll v m t := by
  have k1 : wt v t * (al v m ^ 2 * l1) = 1 + -(4 * m) * v + 4 * m ^ 2 * v ^ 2 := by
    subst h1
    have e : 1 / v + 1 = (1 + v) / v := by field_simp
    rw [e]
    unfold wt al
    field_simp
    ring
  have k2 := value_two (m := m) hv ht hs g0 g1 g2 g3 h2 h3
  have k3 := value_three (m := m) hv ht hs g0 g1 g2 g3 h3 h4 h5
  have k4 := value_four (m := m) hv ht hs g0 g1 g2 g3 h1
  have k5 := value_five (m := m) hv ht hs g0 g1 g2 g3 h1 h2 h3
  have k6 := value_six (m := m) hv ht hs g0 g1 g2 g3 h1 h2 h3 h4 h5
  have k7 := value_lin (m := m) hv ht hs g0 g1 g2 g3 h1 h2 h3
  have k8 := value_inv (m := m) ht g0 g1
  have hsum : quad0 v m t + quad1 v m t * l1 + quad2 v m t * l2 + quad3 v m t * l3 + quad4 v m t * l4 +
      quad5 v m t * l5 = wt v t * (al v m ^ 2 * l1) +
      wt v t * (2 * al v m * be v t * (c10 v m t * l2 + c11 v m t * l3)) +
      wt v t * (be v t ^ 2 * (l3 + c20 v m t * l3 + c21 v m t * l4 + c22 v m t * l5)) +
      wt v t * (-(al v m ^ 2) * (c21 v m t + c22 v m t * l1)) +
      wt v t * (-(2 * al v m * be v t) * (c30 v m t + c31 v m t * l1 + c32 v m t * l2 + c33 v m t * l3 +
        3 * c10 v m t + 3 * c11 v m t * l1)) +
      wt v t * (-(be v t ^ 2) * (l1 + c40 v m t * l1 + c41 v m t * l2 + c42 v m t * l3 + c43 v m t * l4 +
        c44 v m t * l5 + 6 * (c20 v m t * l1 + c21 v m t * l2 + c22 v m t * l3))) := by
    unfold quad0 quad1 quad2 quad3 quad4 quad5
    ring
  rw [hsum, k1, k2, k3, k4, k5, k6, k7, k8]
  unfold rate second remAll
  field_simp
  ring


end MainPart

end DepolarizingCriterion
