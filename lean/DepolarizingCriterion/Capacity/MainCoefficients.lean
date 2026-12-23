-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.LevelMoments
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FunProp

/-!
# The value of the completed square to third order (Section 7)

The main part of the completed square is a combination of the moments of `L`. Its coefficients are rational
functions of `v = 1 / n`, `m = k - n / 2` and `t`. This file has the coefficients, the exact values of the
combinations up to `v ^ 3` with explicit remainders, and bounds on the region where `v` is small, `m` is bounded
and `t` stays away from 0 and 1.
-/

@[expose] public section

open scoped BigOperators

namespace DepolarizingCriterion

namespace MainPart

/-! ### Coefficients of the level means -/

/-- The coefficient of `L ^ 0` in `levelMeanOne`. -/
noncomputable def c10 (v m t : ℝ) : ℝ :=
    (-(2 * v * m)) / (t)

/-- The coefficient of `L ^ 1` in `levelMeanOne`. -/
noncomputable def c11 (v m t : ℝ) : ℝ :=
    2 * v * m

/-- The coefficient of `L ^ 0` in `levelMeanTwo`. -/
noncomputable def c20 (v m t : ℝ) : ℝ :=
    (-1 - 2 * v + v * t ^ 2 + 12 * v ^ 2 * m ^ 2 - 4 * v ^ 2 * m ^ 2 * t ^ 2) / (t ^ 2 * (1 - v))

/-- The coefficient of `L ^ 1` in `levelMeanTwo`. -/
noncomputable def c21 (v m t : ℝ) : ℝ :=
    (1 + 2 * v - 12 * v ^ 2 * m ^ 2) / (t * (1 - v))

/-- The coefficient of `L ^ 2` in `levelMeanTwo`. -/
noncomputable def c22 (v m t : ℝ) : ℝ :=
    (-v + 4 * v ^ 2 * m ^ 2) / ((1 - v))

/-- The coefficient of `L ^ 0` in `levelMeanThree`. -/
noncomputable def c30 (v m t : ℝ) : ℝ :=
    (18 * v * m + 36 * v ^ 2 * m - 8 * v * m * t ^ 2 - 24 * v ^ 3 * m - 30 * v ^ 2 * m * t ^ 2 + 20 * v ^ 3 * m * t
    ^ 2 - 120 * v ^ 3 * m ^ 3 + 72 * v ^ 3 * m ^ 3 * t ^ 2) / (t ^ 3 * (1 - v) * (1 - 2 * v))

/-- The coefficient of `L ^ 1` in `levelMeanThree`. -/
noncomputable def c31 (v m t : ℝ) : ℝ :=
    (-(18 * v * m) - 36 * v ^ 2 * m + 2 * v * m * t ^ 2 + 24 * v ^ 3 * m + 18 * v ^ 2 * m * t ^ 2 - 12 * v ^ 3 * m *
    t ^ 2 + 120 * v ^ 3 * m ^ 3 - 32 * v ^ 3 * m ^ 3 * t ^ 2) / (t ^ 2 * (1 - v) * (1 - 2 * v))

/-- The coefficient of `L ^ 2` in `levelMeanThree`. -/
noncomputable def c32 (v m t : ℝ) : ℝ :=
    (6 * v * m + 18 * v ^ 2 * m - 12 * v ^ 3 * m - 48 * v ^ 3 * m ^ 3) / (t * (1 - v) * (1 - 2 * v))

/-- The coefficient of `L ^ 3` in `levelMeanThree`. -/
noncomputable def c33 (v m t : ℝ) : ℝ :=
    (-(6 * v ^ 2 * m) + 4 * v ^ 3 * m + 8 * v ^ 3 * m ^ 3) / ((1 - v) * (1 - 2 * v))

/-- The coefficient of `L ^ 0` in `levelMeanFour`. -/
noncomputable def c40 (v m t : ℝ) : ℝ :=
    (9 + 36 * v - 4 * t ^ 2 - 36 * v ^ 2 - 42 * v * t ^ 2 - 144 * v ^ 3 + 16 * v ^ 2 * t ^ 2 - 360 * v ^ 2 * m ^ 2 +
    4 * v * t ^ 4 + 168 * v ^ 3 * t ^ 2 - 720 * v ^ 3 * m ^ 2 + 7 * v ^ 2 * t ^ 4 + 264 * v ^ 2 * m ^ 2 * t ^ 2 +
    1200 * v ^ 4 * m ^ 2 - 30 * v ^ 3 * t ^ 4 + 840 * v ^ 3 * m ^ 2 * t ^ 2 - 16 * v ^ 2 * m ^ 2 * t ^ 4 - 1296 * v
    ^ 4 * m ^ 2 * t ^ 2 + 1680 * v ^ 4 * m ^ 4 - 136 * v ^ 3 * m ^ 2 * t ^ 4 + 192 * v ^ 4 * m ^ 2 * t ^ 4 - 1440 *
    v ^ 4 * m ^ 4 * t ^ 2 + 144 * v ^ 4 * m ^ 4 * t ^ 4) / (t ^ 4 * (1 - v) * (1 - 2 * v) * (1 - 3 * v))

/-- The coefficient of `L ^ 1` in `levelMeanFour`. -/
noncomputable def c41 (v m t : ℝ) : ℝ :=
    (-9 - 36 * v + t ^ 2 + 36 * v ^ 2 + 30 * v * t ^ 2 + 144 * v ^ 3 - 4 * v ^ 2 * t ^ 2 + 360 * v ^ 2 * m ^ 2 - 120
    * v ^ 3 * t ^ 2 + 720 * v ^ 3 * m ^ 2 - 144 * v ^ 2 * m ^ 2 * t ^ 2 - 1200 * v ^ 4 * m ^ 2 - 600 * v ^ 3 * m ^ 2
    * t ^ 2 + 896 * v ^ 4 * m ^ 2 * t ^ 2 - 1680 * v ^ 4 * m ^ 4 + 880 * v ^ 4 * m ^ 4 * t ^ 2) / (t ^ 3 * (1 - v) *
    (1 - 2 * v) * (1 - 3 * v))

/-- The coefficient of `L ^ 2` in `levelMeanFour`. -/
noncomputable def c42 (v m t : ℝ) : ℝ :=
    (3 + 18 * v - 12 * v ^ 2 - 4 * v * t ^ 2 - 72 * v ^ 3 - 10 * v ^ 2 * t ^ 2 - 144 * v ^ 2 * m ^ 2 + 36 * v ^ 3 *
    t ^ 2 - 360 * v ^ 3 * m ^ 2 + 16 * v ^ 2 * m ^ 2 * t ^ 2 + 576 * v ^ 4 * m ^ 2 + 160 * v ^ 3 * m ^ 2 * t ^ 2 -
    224 * v ^ 4 * m ^ 2 * t ^ 2 + 720 * v ^ 4 * m ^ 4 - 160 * v ^ 4 * m ^ 4 * t ^ 2) / (t ^ 2 * (1 - v) * (1 - 2 *
    v) * (1 - 3 * v))

/-- The coefficient of `L ^ 3` in `levelMeanFour`. -/
noncomputable def c43 (v m t : ℝ) : ℝ :=
    (-(6 * v) + 24 * v ^ 3 + 24 * v ^ 2 * m ^ 2 + 120 * v ^ 3 * m ^ 2 - 176 * v ^ 4 * m ^ 2 - 160 * v ^ 4 * m ^ 4) /
    (t * (1 - v) * (1 - 2 * v) * (1 - 3 * v))

/-- The coefficient of `L ^ 4` in `levelMeanFour`. -/
noncomputable def c44 (v m t : ℝ) : ℝ :=
    (3 * v ^ 2 - 6 * v ^ 3 - 24 * v ^ 3 * m ^ 2 + 32 * v ^ 4 * m ^ 2 + 16 * v ^ 4 * m ^ 4) / ((1 - v) * (1 - 2 * v)
    * (1 - 3 * v))

/-- `2 (n - k) / n`. -/
noncomputable def al (v m : ℝ) : ℝ := 1 - 2 * v * m

/-- `1 / ((1 - t ^ 2) n ^ 2)`. -/
noncomputable def be (v t : ℝ) : ℝ := v ^ 2 / (1 - t ^ 2)

/-- `1 / ((n + 1) t)`. -/
noncomputable def wt (v t : ℝ) : ℝ := v / ((1 + v) * t)

/-- The number in front of the first moment of the transition entries. -/
noncomputable def ga (v m t : ℝ) : ℝ := be v t * ((2 * m + 1) * v) / (2 * (1 - v) * t ^ 2)

/-! ### Coefficients of the quadratic part -/

noncomputable def quad0 (v m t : ℝ) : ℝ :=
  wt v t * (-(al v m ^ 2 * c21 v m t) - 2 * al v m * be v t * (c30 v m t + 3 * c10 v m t))
noncomputable def quad1 (v m t : ℝ) : ℝ :=
  wt v t * (al v m ^ 2 - be v t ^ 2 - al v m ^ 2 * c22 v m t - 2 * al v m * be v t * (c31 v m t + 3 * c11 v m t) -
    be v t ^ 2 * (c40 v m t + 6 * c20 v m t))
noncomputable def quad2 (v m t : ℝ) : ℝ :=
  wt v t * (2 * al v m * be v t * c10 v m t - 2 * al v m * be v t * c32 v m t -
    be v t ^ 2 * (c41 v m t + 6 * c21 v m t))
noncomputable def quad3 (v m t : ℝ) : ℝ :=
  wt v t * (be v t ^ 2 + 2 * al v m * be v t * c11 v m t + be v t ^ 2 * c20 v m t -
    2 * al v m * be v t * c33 v m t - be v t ^ 2 * (c42 v m t + 6 * c22 v m t))
noncomputable def quad4 (v m t : ℝ) : ℝ := wt v t * (be v t ^ 2 * c21 v m t - be v t ^ 2 * c43 v m t)
noncomputable def quad5 (v m t : ℝ) : ℝ := wt v t * (be v t ^ 2 * c22 v m t - be v t ^ 2 * c44 v m t)
/-- The coefficient of `1 / L`, divided by `v`. -/
noncomputable def quadInv (v m t : ℝ) : ℝ := -(al v m ^ 2 * (1 + c20 v m t)) / ((1 + v) * t)

/-! ### Coefficients of the linear part, divided by `al` -/

noncomputable def lin0 (v m t : ℝ) : ℝ := -(wt v t * al v m / (2 * t))
noncomputable def lin1 (v m t : ℝ) : ℝ := wt v t * (al v m / 2 + ga v m t * (3 - t ^ 2))
noncomputable def lin2 (v m t : ℝ) : ℝ := -(3 * wt v t * ga v m t * t)
noncomputable def lin3 (v m t : ℝ) : ℝ := wt v t * ga v m t * t ^ 2

/-! ### Exact remainders -/

noncomputable def remTwo (v m t : ℝ) : ℝ :=
    (-(4 * m) + 4 * m * t ^ 2 + 8 * v * m ^ 2 - 16 * m ^ 2 * t ^ 2 - 8 * v * m ^ 2 * t ^ 2 + 8 * m ^ 2 * t ^ 4) / (t
    ^ 2 * (1 - t ^ 2))

noncomputable def remThree (v m t : ℝ) : ℝ :=
    (2 + v + 6 * t ^ 2 - 6 * t ^ 4 + 28 * m ^ 2 * t ^ 2 - 20 * v * m ^ 2 * t ^ 2 - 20 * m ^ 2 * t ^ 4 + 24 * v * m ^
    2 * t ^ 4) / ((1 - t ^ 2) ^ 2)

noncomputable def remFour (v m t : ℝ) : ℝ :=
    (-1 + 8 * m - 2 * v + t ^ 2 + 8 * m ^ 2 + 4 * v * m - 4 * m * t ^ 2 + v * t ^ 2 - 8 * v * m ^ 2 - 4 * v * m * t
    ^ 2 - 48 * v * m ^ 3 + 16 * m ^ 3 * t ^ 2 + 16 * v * m ^ 3 * t ^ 2 + 48 * v ^ 2 * m ^ 4 - 16 * v * m ^ 4 * t ^ 2
    - 16 * v ^ 2 * m ^ 4 * t ^ 2) / (t ^ 2 * (1 - v) * (1 + v))

noncomputable def remFive (v m t : ℝ) : ℝ :=
    (-(36 * v * m) + 24 * m * t ^ 2 - 72 * v ^ 2 * m + 88 * v * m * t ^ 2 + 72 * v ^ 2 * m ^ 2 + 48 * v ^ 3 * m - 52
    * m * t ^ 4 - 48 * v * m ^ 2 * t ^ 2 + 36 * v ^ 2 * m * t ^ 2 + 144 * v ^ 3 * m ^ 2 + 24 * m ^ 2 * t ^ 4 - 16 *
    v * m * t ^ 4 - 176 * v ^ 2 * m ^ 2 * t ^ 2 - 40 * v ^ 3 * m * t ^ 2 + 240 * v ^ 3 * m ^ 3 - 96 * v ^ 4 * m ^ 2
    + 16 * m * t ^ 6 + 56 * v * m ^ 2 * t ^ 4 + 28 * v ^ 2 * m * t ^ 4 - 144 * v ^ 2 * m ^ 3 * t ^ 2 - 72 * v ^ 3 *
    m ^ 2 * t ^ 2 - 24 * m ^ 2 * t ^ 6 + 48 * v * m ^ 3 * t ^ 4 + 8 * v ^ 2 * m ^ 2 * t ^ 4 - 8 * v ^ 3 * m * t ^ 4
    - 288 * v ^ 3 * m ^ 3 * t ^ 2 + 80 * v ^ 4 * m ^ 2 * t ^ 2 - 480 * v ^ 4 * m ^ 4 - 16 * m ^ 3 * t ^ 6 + 16 * v *
    m ^ 2 * t ^ 6 - 16 * v ^ 2 * m * t ^ 6 + 96 * v ^ 2 * m ^ 3 * t ^ 4 - 8 * v ^ 3 * m ^ 2 * t ^ 4 + 288 * v ^ 3 *
    m ^ 4 * t ^ 2 + 24 * v ^ 2 * m ^ 2 * t ^ 6 - 96 * v ^ 2 * m ^ 4 * t ^ 4 + 48 * v ^ 3 * m ^ 3 * t ^ 4 + 16 * v ^
    4 * m ^ 2 * t ^ 4 + 576 * v ^ 4 * m ^ 4 * t ^ 2 + 32 * v * m ^ 4 * t ^ 6 + 16 * v ^ 2 * m ^ 3 * t ^ 6 - 16 * v ^
    3 * m ^ 2 * t ^ 6 - 192 * v ^ 3 * m ^ 4 * t ^ 4 - 96 * v ^ 4 * m ^ 4 * t ^ 4 - 32 * v ^ 3 * m ^ 4 * t ^ 6) / (t
    ^ 4 * (1 - t ^ 2) * (1 - v) * (1 + v) * (1 - 2 * v))

noncomputable def remSix (v m t : ℝ) : ℝ :=
    (-4 - v - 2 * t ^ 2 + 6 * t ^ 4 - 24 * m ^ 2 * t ^ 2 + 8 * v * m ^ 2 * t ^ 2 + 24 * m ^ 2 * t ^ 4 - 32 * v * m ^
    2 * t ^ 4 - 16 * v * m ^ 4 * t ^ 4) / ((1 - t ^ 2) ^ 2)

noncomputable def remLin (v m t : ℝ) : ℝ :=
    (1 + 4 * m - t ^ 2 + 4 * m ^ 2 - 2 * v * m - 2 * m * t ^ 2 - 8 * v * m ^ 2 - t ^ 4 + 4 * m ^ 2 * t ^ 2 + 4 * v *
    m * t ^ 2 - 8 * v * m ^ 3 - 8 * m * t ^ 4 + 8 * m ^ 3 * t ^ 2 - v * t ^ 4 + 16 * v * m ^ 2 * t ^ 2 - 20 * m ^ 2
    * t ^ 4 - 8 * v * m * t ^ 4 + 16 * v * m ^ 3 * t ^ 2 - 16 * m ^ 3 * t ^ 4 - 20 * v * m ^ 2 * t ^ 4 - 16 * v * m
    ^ 3 * t ^ 4) / (t ^ 2 * (1 - t ^ 2) * (1 + v))

noncomputable def remInv (v m t : ℝ) : ℝ :=
    (2 - 4 * m + v - 8 * v * m + 4 * m * t ^ 2 - v * t ^ 2 - 8 * v * m ^ 2 + 8 * v ^ 2 * m ^ 2 + 48 * v ^ 2 * m ^ 3
    - 16 * v ^ 2 * m ^ 3 * t ^ 2 - 48 * v ^ 3 * m ^ 4 + 16 * v ^ 3 * m ^ 4 * t ^ 2) / (t ^ 4 * (1 - v) * (1 + v))

/-- The polynomial `1 + v - (2 m + 2 m ^ 2 + 1 / 2) v ^ 2`, the square root of `(1 + 2 v + 2 v m) (1 - 2 v m)` to
second order. -/
noncomputable def rootPoly (v m : ℝ) : ℝ := 1 + v - (2 * m + 2 * m ^ 2 + 1 / 2) * v ^ 2

/-! ### The level means as polynomials in `L` -/

theorem levelMeanOne_eq {v m t : ℝ} (L : ℝ) (hv : v ≠ 0) (ht : t ≠ 0) :
    levelMeanOne (1 / v) t m L = c10 v m t + c11 v m t * L := by
  unfold levelMeanOne c10 c11
  field_simp
  ring

theorem levelMeanTwo_eq {v m t : ℝ} (L : ℝ) (hv : v ≠ 0) (ht : t ≠ 0) (h1 : 1 - v ≠ 0) :
    levelMeanTwo (1 / v) t m L = c20 v m t + c21 v m t * L + c22 v m t * L ^ 2 := by
  have e1 : 1 / v - 1 = (1 - v) / v := by field_simp
  unfold levelMeanTwo c20 c21 c22
  rw [e1]
  field_simp
  ring

theorem levelMeanThree_eq {v m t : ℝ} (L : ℝ) (hv : v ≠ 0) (ht : t ≠ 0) (h1 : 1 - v ≠ 0) (h2 : 1 - 2 * v ≠ 0) :
    levelMeanThree (1 / v) t m L = c30 v m t + c31 v m t * L + c32 v m t * L ^ 2 + c33 v m t * L ^ 3 := by
  have e1 : 1 / v - 1 = (1 - v) / v := by field_simp
  have e2 : 1 / v - 2 = (1 - 2 * v) / v := by field_simp
  unfold levelMeanThree c30 c31 c32 c33
  rw [e1, e2]
  field_simp
  ring

theorem levelMeanFour_eq {v m t : ℝ} (L : ℝ) (hv : v ≠ 0) (ht : t ≠ 0) (h1 : 1 - v ≠ 0) (h2 : 1 - 2 * v ≠ 0) (h3 : 1 - 3 * v ≠ 0) :
    levelMeanFour (1 / v) t m L = c40 v m t + c41 v m t * L + c42 v m t * L ^ 2 + c43 v m t * L ^ 3 + c44 v m t * L ^ 4 := by
  have e1 : 1 / v - 1 = (1 - v) / v := by field_simp
  have e2 : 1 / v - 2 = (1 - 2 * v) / v := by field_simp
  have e3 : 1 / v - 3 = (1 - 3 * v) / v := by field_simp
  unfold levelMeanFour c40 c41 c42 c43 c44
  rw [e1, e2, e3]
  field_simp
  ring

/-- The rate `F(t) = (2 t ^ 2 - 1) / (t ^ 2 (1 - t ^ 2))`. -/
noncomputable def rate (t : ℝ) : ℝ := (2 * t ^ 2 - 1) / (t ^ 2 * (1 - t ^ 2))

/-- The second coefficient. It is `-2` at `t ^ 2 = 1 / 2` for every `m`. -/
noncomputable def second (m t : ℝ) : ℝ :=
  -2 - (2 * t ^ 2 - 1) ^ 2 * (4 * m ^ 2 * t ^ 4 + t ^ 4 - t ^ 2 + 1) / (t ^ 4 * (1 - t ^ 2) ^ 2)

/-- The value of the linear part, divided by `al`. -/
noncomputable def linValue (v m t : ℝ) : ℝ :=
  (4 * v ^ 2 * m * t ^ 4 + 4 * v * m * t ^ 4 - 4 * v ^ 2 * m * t ^ 2 - 2 * v * m * t ^ 2 + 2 * v ^ 2 * m + v ^ 2 * t ^ 4 -
    t ^ 4 + 2 * v * t ^ 2 + t ^ 2 - v) / (2 * t ^ 2 * (1 - t ^ 2) * (1 + v))

/-- The sum of all exact remainders. -/
noncomputable def remAll (v m t : ℝ) : ℝ :=
  remLin v m t - (remTwo v m t + remThree v m t + remFour v m t + remFive v m t + remSix v m t) - remInv v m t


end MainPart

end DepolarizingCriterion
