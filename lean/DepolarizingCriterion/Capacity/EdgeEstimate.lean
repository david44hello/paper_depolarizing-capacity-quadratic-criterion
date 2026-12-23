-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.EdgeRemainder
public import DepolarizingCriterion.Capacity.HiddenTails
public import DepolarizingCriterion.Capacity.Expansion

/-!
# The defect of the trial observable is small in the central window (Section 7)

In the window of radius `δ` the defect is of order `δ²` for every visibility `T`, and of order `δ³` at
`T = 1 / √2`, if the two free functions of `edgeDefect` are chosen as below.
-/

@[expose] public section

open Filter Asymptotics Topology

namespace DepolarizingCriterion

/-- The points `(n, r, b, g, h)`. -/
abbrev HiddenPoint : Type := ℕ × ℕ × ℕ × ℕ × ℕ

/-- `n → ∞` inside the windows of radius `δ n` around the visibility `t n`. -/
def windowFilter (t δ : ℕ → ℝ) : Filter HiddenPoint :=
  comap Prod.fst atTop ⊓ 𝓟 {x | InWindow x.1 (t x.1) (δ x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}

theorem windowFilter_eventually {t δ : ℕ → ℝ} {P : HiddenPoint → Prop} (h : ∀ᶠ x in windowFilter t δ, P x) :
    ∀ᶠ n in atTop, ∀ r b g m, InWindow n (t n) (δ n) r b g m → P (n, r, b, g, m) := by
  rw [windowFilter, eventually_inf_principal, eventually_comap] at h
  exact h.mono fun n hn r b g m hw => hn (n, r, b, g, m) rfl hw

theorem windowFilter_fst {t δ : ℕ → ℝ} {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ x in windowFilter t δ, P x.1 :=
  (tendsto_comap.eventually h).filter_mono inf_le_left

theorem windowFilter_mem {t δ : ℕ → ℝ} :
    ∀ᶠ x in windowFilter t δ, InWindow x.1 (t x.1) (δ x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  rw [windowFilter, eventually_inf_principal]
  exact Eventually.of_forall fun x hx => hx

namespace Expansion

variable {ι : Type*} {L : Filter ι} {δ f : ι → ℝ} {a : ℝ}

theorem of_first (h : (fun x => f x - a) =O[L] δ) : Expansion L δ f a (fun x => f x - a) (fun _ => 0) :=
  ⟨h, isBigO_zero _ _, by simpa using isBigO_zero _ _⟩

theorem of_second (h : (fun x => f x - a) =O[L] fun x => δ x ^ 2) :
    Expansion L δ f a (fun _ => 0) (fun x => f x - a) :=
  ⟨isBigO_zero _ _, h, by simpa using isBigO_zero _ _⟩

theorem change {a' : ℝ} {a₁ a₂ : ι → ℝ} (h : Expansion L δ f a a₁ a₂) (ha : a = a') :
    Expansion L δ f a' a₁ a₂ := ha ▸ h

end Expansion

/-- The free functions of `edgeDefect`: a number plus a linear function of the four deviations, over `n³`. -/
noncomputable def correction (T c cl cb cg ch : ℝ) (n r b g h : ℕ) : ℝ :=
  (c + cl * (((n : ℝ) - 2 * r) / n - T) + cb * ((b : ℝ) / n - T / 2) + cg * ((g : ℝ) / n - T ^ 2 / (1 + T)) +
    ch * ((h : ℝ) / n - T ^ 2 / (1 + T))) / (n : ℝ) ^ 3

/-- The defect in the scaled variables `l / n, b / n, g / n, h / n, k / n, 1 / n`. -/
theorem edgeDefect_scaled {n k : ℕ} (hn : 0 < n) (hk : k < n) (t T c cl cb cg ch c' cl' cb' cg' ch' : ℝ)
    (r b g h : ℕ) :
    edgeDefect n k t (correction T c cl cb cg ch n) (correction T c' cl' cb' cg' ch' n) r b g h =
      2 * Real.sqrt (((k : ℝ) / n + 1 / n) * (1 - (k : ℝ) / n)⁻¹) * ((h : ℝ) / n * ((g : ℝ) / n + 1 / n)⁻¹) -
      2 * (2 * (1 - (k : ℝ) / n) * (((n : ℝ) - 2 * r) / n + 1 / n)⁻¹ +
          (2 * ((b : ℝ) / n) + 1 / n - ((n : ℝ) - 2 * r) / n) * (1 - t * t)⁻¹) *
        ((((n : ℝ) - 2 * r) / n - (b : ℝ) / n) +
          ((b : ℝ) / n + 1 / n) * (((n : ℝ) - 2 * r) / n - (b : ℝ) / n - (h : ℝ) / n) *
            ((b : ℝ) / n + 1 / n - (g : ℝ) / n)⁻¹) +
      (((b : ℝ) / n - (g : ℝ) / n) * ((k : ℝ) / n - (g : ℝ) / n) * ((g : ℝ) / n + (h : ℝ) / n + 1 / n) * t *
          (c + cl * (((n : ℝ) - 2 * r) / n - T) + cb * ((b : ℝ) / n - T / 2) +
            cg * ((g : ℝ) / n - T ^ 2 / (1 + T)) + ch * ((h : ℝ) / n - T ^ 2 / (1 + T))) -
        ((g : ℝ) / n) * ((g : ℝ) / n) * (1 - ((g : ℝ) / n + (h : ℝ) / n) + 1 / n) * ((1 - t) * (1 / 2)) *
          (c + cl * (((n : ℝ) - 2 * r) / n - T) + cb * ((b : ℝ) / n - T / 2) +
            cg * ((g : ℝ) / n - T ^ 2 / (1 + T)) + ch * ((h : ℝ) / n - T ^ 2 / (1 + T)) - cg * (1 / n))) +
      ((((n : ℝ) - 2 * r) / n - (b : ℝ) / n - (h : ℝ) / n) * (1 - (k : ℝ) / n - (h : ℝ) / n) *
          ((g : ℝ) / n + (h : ℝ) / n + 1 / n) * t *
          (c' + cl' * (((n : ℝ) - 2 * r) / n - T) + cb' * ((b : ℝ) / n - T / 2) +
            cg' * ((g : ℝ) / n - T ^ 2 / (1 + T)) + ch' * ((h : ℝ) / n - T ^ 2 / (1 + T))) -
        ((h : ℝ) / n) * ((h : ℝ) / n) * (1 - ((g : ℝ) / n + (h : ℝ) / n) + 1 / n) * ((1 - t) * (1 / 2)) *
          (c' + cl' * (((n : ℝ) - 2 * r) / n - T) + cb' * ((b : ℝ) / n - T / 2) +
            cg' * ((g : ℝ) / n - T ^ 2 / (1 + T)) + ch' * ((h : ℝ) / n - T ^ 2 / (1 + T)) - ch' * (1 / n))) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnk : (n : ℝ) - k ≠ 0 := by
    have : (k : ℝ) < n := by exact_mod_cast hk
    linarith
  have hsqrt : ((k : ℝ) / n + 1 / n) * (1 - (k : ℝ) / n)⁻¹ = ((k : ℝ) + 1) / (n - k) := by
    rw [show (1 : ℝ) - (k : ℝ) / n = (n - k) / n by field_simp, inv_div]
    field_simp
  have hprev : ∀ (d dl db dg dh : ℝ), (g : ℝ) ^ 2 * correction T d dl db dg dh n r b (g - 1) h =
      (g : ℝ) ^ 2 * ((d + dl * (((n : ℝ) - 2 * r) / n - T) + db * ((b : ℝ) / n - T / 2) +
        dg * ((g : ℝ) / n - T ^ 2 / (1 + T)) + dh * ((h : ℝ) / n - T ^ 2 / (1 + T)) - dg * (1 / n)) /
          (n : ℝ) ^ 3) := by
    intro d dl db dg dh
    cases g with
    | zero => simp
    | succ g =>
      unfold correction
      rw [Nat.add_sub_cancel]
      push_cast
      ring
  have hprev' : ∀ (d dl db dg dh : ℝ), (h : ℝ) ^ 2 * correction T d dl db dg dh n r b g (h - 1) =
      (h : ℝ) ^ 2 * ((d + dl * (((n : ℝ) - 2 * r) / n - T) + db * ((b : ℝ) / n - T / 2) +
        dg * ((g : ℝ) / n - T ^ 2 / (1 + T)) + dh * ((h : ℝ) / n - T ^ 2 / (1 + T)) - dh * (1 / n)) /
          (n : ℝ) ^ 3) := by
    intro d dl db dg dh
    cases h with
    | zero => simp
    | succ h =>
      unfold correction
      rw [Nat.add_sub_cancel]
      push_cast
      ring
  have hslope : edgeSlope n k t r b = (2 * (1 - (k : ℝ) / n) * (((n : ℝ) - 2 * r) / n + 1 / n)⁻¹ +
      (2 * ((b : ℝ) / n) + 1 / n - ((n : ℝ) - 2 * r) / n) * (1 - t * t)⁻¹) / n := by
    unfold edgeSlope trialSlope
    rw [show ((n : ℝ) - 2 * r) / n + 1 / n = ((n : ℝ) - 2 * r + 1) / n by ring, inv_div,
      div_eq_mul_inv ((2 : ℝ) * b + 1 - (n - 2 * r)), mul_inv, show 1 - t ^ 2 = 1 - t * t by ring,
      div_eq_mul_inv (2 * ((n : ℝ) - k)), mul_inv]
    field_simp
  have hquot : ∀ x y : ℝ, x / n * (y / n)⁻¹ = x / y := by
    intro x y
    rw [inv_div, div_mul_div_comm, mul_comm (n : ℝ) y]
    exact mul_div_mul_right _ _ hn0
  have h1 : (h : ℝ) / n * ((g : ℝ) / n + 1 / n)⁻¹ = (h : ℝ) / (g + 1) := by
    rw [← add_div, hquot]
  have h2 : ((b : ℝ) / n + 1 / n - (g : ℝ) / n)⁻¹ = n * ((b : ℝ) + 1 - g)⁻¹ := by
    rw [← add_div, ← sub_div, inv_div, div_eq_mul_inv]
  unfold edgeDefect
  rw [hsqrt, h1, h2, hslope]
  have e1 : (g : ℝ) ^ 2 * ((n : ℝ) - (g + h) + 1) * ((1 - t) / 2) * correction T c cl cb cg ch n r b (g - 1) h =
      ((n : ℝ) - (g + h) + 1) * ((1 - t) / 2) *
        ((g : ℝ) ^ 2 * correction T c cl cb cg ch n r b (g - 1) h) := by ring
  have e2 : (h : ℝ) ^ 2 * ((n : ℝ) - (g + h) + 1) * ((1 - t) / 2) *
      correction T c' cl' cb' cg' ch' n r b g (h - 1) =
      ((n : ℝ) - (g + h) + 1) * ((1 - t) / 2) *
        ((h : ℝ) ^ 2 * correction T c' cl' cb' cg' ch' n r b g (h - 1)) := by ring
  rw [e1, e2, hprev, hprev']
  unfold correction
  rw [div_eq_mul_inv (((b : ℝ) + 1) * _) ((b : ℝ) + 1 - g)]
  generalize ((b : ℝ) + 1 - g)⁻¹ = z
  generalize Real.sqrt (((k : ℝ) + 1) / (n - k)) = κ
  generalize (h : ℝ) / (g + 1) = ρ
  generalize (((n : ℝ) - 2 * r) / n + 1 / n)⁻¹ = y
  generalize (1 - t * t)⁻¹ = y'
  generalize T ^ 2 / (1 + T) = g₀
  field_simp

/-- The local estimates. The numbers are those of a computer algebra calculation. -/
theorem edgeDefect_isBigO {k : ℕ → ℕ} {t δ : ℕ → ℝ} {T M : ℝ} (hT0 : 0 < T) (hT1 : T < 1)
    (hδ : Tendsto δ atTop (𝓝 0)) (hδn : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ≤ δ n ^ 2)
    (hk : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - n / 2| ≤ M)
    (ht : (fun n => t n - T) =O[atTop] fun n : ℕ => 1 / (n : ℝ)) (c cl cb cg ch c' cl' cb' cg' ch' : ℝ)
    (hc : c = -(2 * (T + 1) / (T ^ 4 * (1 - T) ^ 2))) (hc' : c' = 2 * (T + 1) / (T ^ 4 * (1 - T) ^ 2)) :
    ((fun x : HiddenPoint => edgeDefect x.1 (k x.1) (t x.1) (correction T c cl cb cg ch x.1)
        (correction T c' cl' cb' cg' ch' x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) =O[windowFilter t δ]
      fun x => δ x.1 ^ 2) ∧
    (T ^ 2 = 1 / 2 → cl = 360 + 512 * T → cb = 976 + 1376 * T → cg = -(848 + 1200 * T) →
      ch = -(928 + 1312 * T) → cl' = -(296 + 416 * T) → cb' = -(1104 + 1568 * T) → cg' = 1776 + 2512 * T →
      ch' = 0 →
      (fun x : HiddenPoint => edgeDefect x.1 (k x.1) (t x.1) (correction T c cl cb cg ch x.1)
          (correction T c' cl' cb' cg' ch' x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) =O[windowFilter t δ]
        fun x => δ x.1 ^ 3) := by
  set L := windowFilter t δ with hL
  set D : HiddenPoint → ℝ := fun x => δ x.1 with hD
  have hfst : Tendsto (Prod.fst : HiddenPoint → ℕ) L atTop := tendsto_comap.mono_left inf_le_left
  have hDlim : Tendsto D L (𝓝 0) := hδ.comp hfst
  -- the small quantities
  have hε : (fun x : HiddenPoint => 1 / (x.1 : ℝ)) =O[L] fun x => D x ^ 2 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [windowFilter_fst (t := t) (δ := δ) hδn] with x hx
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _), one_mul]
    exact hx
  have hτ : (fun x : HiddenPoint => t x.1 - T) =O[L] fun x => D x ^ 2 := (ht.comp_tendsto hfst).trans hε
  have hτ1 : (fun x : HiddenPoint => t x.1 - T) =O[L] D := by
    refine hτ.trans ?_
    have h := (isBigO_refl D L).mul (Expansion.small_one hDlim)
    refine (h.congr (fun x => by ring) (fun x => by ring) : (fun x => D x ^ 2) =O[L] D) |>.trans (isBigO_refl _ _)
  have hμ : (fun x : HiddenPoint => (k x.1 : ℝ) / x.1 - 1 / 2) =O[L] fun x => D x ^ 2 := by
    refine IsBigO.trans ?_ hε
    refine IsBigO.of_bound |M| ?_
    filter_upwards [windowFilter_fst (t := t) (δ := δ) hk, windowFilter_fst (t := t) (δ := δ) (eventually_gt_atTop 0)]
      with x hx hx0
    have hn : (0 : ℝ) < x.1 := by exact_mod_cast hx0
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      show (k x.1 : ℝ) / x.1 - 1 / 2 = ((k x.1 : ℝ) - x.1 / 2) * (1 / x.1) by field_simp, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (x.1 : ℝ))]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self M)) (by positivity)
  have hwindow : ∀ (u : HiddenPoint → ℝ) (v : ℝ → ℝ) (C : ℝ), (∀ᶠ x in L, |u x - v (t x.1)| ≤ δ x.1) →
      (∀ᶠ x in L, |v (t x.1) - v T| ≤ C * |t x.1 - T|) → (fun x => u x - v T) =O[L] D := by
    intro u v C h1 h2
    have h3 : (fun x : HiddenPoint => u x - v (t x.1)) =O[L] D := by
      refine IsBigO.of_bound 1 (h1.mono fun x hx => ?_)
      rw [Real.norm_eq_abs, one_mul]
      exact hx.trans (le_abs_self _)
    have h4 : (fun x : HiddenPoint => v (t x.1) - v T) =O[L] D := by
      refine IsBigO.trans (IsBigO.of_bound C (h2.mono fun x hx => ?_)) hτ1
      simpa [Real.norm_eq_abs] using hx
    exact (h3.add h4).congr_left fun x => by ring
  have hmem := windowFilter_mem (t := t) (δ := δ)
  have htpos : ∀ᶠ x : HiddenPoint in L, 0 < t x.1 := by
    have h : Tendsto (fun x : HiddenPoint => t x.1 - T) L (𝓝 0) := hτ1.trans_tendsto hDlim
    filter_upwards [h.eventually (lt_mem_nhds (by linarith : -T < 0))] with x hx
    linarith
  have hl : (fun x : HiddenPoint => ((x.1 : ℝ) - 2 * x.2.1) / x.1 - T) =O[L] D :=
    hwindow _ (fun s => s) 1 (hmem.mono fun x hx => hx.1) (Eventually.of_forall fun x => by rw [one_mul])
  have hb : (fun x : HiddenPoint => (x.2.2.1 : ℝ) / x.1 - T / 2) =O[L] D :=
    hwindow _ (fun s => s / 2) 1 (hmem.mono fun x hx => hx.2.1) (Eventually.of_forall fun x => by
      rw [one_mul, ← sub_div, abs_div, abs_two]
      linarith [abs_nonneg (t x.1 - T)])
  have hlip : ∀ᶠ x : HiddenPoint in L, |t x.1 ^ 2 / (1 + t x.1) - T ^ 2 / (1 + T)| ≤ 1 * |t x.1 - T| := by
    filter_upwards [htpos] with x hx
    have h1 : t x.1 ^ 2 / (1 + t x.1) - T ^ 2 / (1 + T) =
        (t x.1 - T) * ((t x.1 + T + t x.1 * T) / ((1 + t x.1) * (1 + T))) := by
      field_simp; ring
    have h2 : |(t x.1 + T + t x.1 * T) / ((1 + t x.1) * (1 + T))| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      nlinarith
    rw [h1, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hg : (fun x : HiddenPoint => (x.2.2.2.1 : ℝ) / x.1 - T ^ 2 / (1 + T)) =O[L] D :=
    hwindow _ (fun s => s ^ 2 / (1 + s)) 1 (hmem.mono fun x hx => hx.2.2.1) hlip
  have hh : (fun x : HiddenPoint => (x.2.2.2.2 : ℝ) / x.1 - T ^ 2 / (1 + T)) =O[L] D :=
    hwindow _ (fun s => s ^ 2 / (1 + s)) 1 (hmem.mono fun x hx => hx.2.2.2) hlip
  -- the expansions of the variables
  have El := Expansion.of_first hl
  have Eb := Expansion.of_first hb
  have Eg := Expansion.of_first hg
  have Eh := Expansion.of_first hh
  have Ek := Expansion.of_second hμ
  have Et := Expansion.of_second hτ
  have Eε := Expansion.second hε
  have E1 := Expansion.const (L := L) (δ := D) (1 : ℝ)
  have hT1' : 1 - T ≠ 0 := by linarith
  have hT2' : 1 + T ≠ 0 := by linarith
  have hT3' : 1 - T * T ≠ 0 := by nlinarith
  have Eκ := (((Ek.add Eε).mul hDlim ((E1.sub Ek).inv hDlim 2 (by norm_num))).change
    (a' := 1) (by norm_num)).sqrt_one hDlim
  have Egi := (Eg.add Eε).inv hDlim ((1 + T) / T ^ 2) (by field_simp; ring)
  have ELi := (El.add Eε).inv hDlim (1 / T) (by field_simp; ring)
  have Eti := (E1.sub (Et.mul hDlim Et)).inv hDlim (1 / (1 - T * T)) (mul_one_div_cancel hT3')
  have Ebgi := ((Eb.add Eε).sub Eg).inv hDlim (2 * (1 + T) / (T * (1 - T))) (by field_simp; ring)
  have Eslope := (((E1.sub Ek).const_mul 2).mul hDlim ELi).add
    ((((Eb.const_mul 2).add Eε).sub El).mul hDlim Eti)
  have Elb := El.sub Eb
  have Echi := ((((Expansion.const (L := L) (δ := D) c).add
    ((Expansion.first hl).const_mul cl)).add ((Expansion.first hb).const_mul cb)).add
      ((Expansion.first hg).const_mul cg)).add ((Expansion.first hh).const_mul ch)
  have Echi' := ((((Expansion.const (L := L) (δ := D) c').add
    ((Expansion.first hl).const_mul cl')).add ((Expansion.first hb).const_mul cb')).add
      ((Expansion.first hg).const_mul cg')).add ((Expansion.first hh).const_mul ch')
  have Eq := (E1.sub Et).mul hDlim (Expansion.const (L := L) (δ := D) (1 / 2 : ℝ))
  have Ej := (Eg.add Eh).add Eε
  have Ej' := (E1.sub (Eg.add Eh)).add Eε
  have Efinal := ((((Eκ.const_mul 2).mul hDlim (Eh.mul hDlim Egi)).sub
    ((Eslope.const_mul 2).mul hDlim (Elb.add (((Eb.add Eε).mul hDlim (Elb.sub Eh)).mul hDlim Ebgi)))).add
    (((((Eb.sub Eg).mul hDlim (Ek.sub Eg)).mul hDlim Ej).mul hDlim Et |>.mul hDlim Echi).sub
      ((((Eg.mul hDlim Eg).mul hDlim Ej').mul hDlim Eq).mul hDlim (Echi.sub (Eε.const_mul cg))))).add
    (((((Elb.sub Eh).mul hDlim ((E1.sub Ek).sub Eh)).mul hDlim Ej).mul hDlim Et |>.mul hDlim Echi').sub
      ((((Eh.mul hDlim Eh).mul hDlim Ej').mul hDlim Eq).mul hDlim (Echi'.sub (Eε.const_mul ch'))))
  have hev : ∀ᶠ x : HiddenPoint in L, 0 < x.1 ∧ k x.1 < x.1 := by
    have h1 : ∀ᶠ n : ℕ in atTop, 0 < n ∧ k n < n := by
      filter_upwards [hk, eventually_gt_atTop 0, eventually_gt_atTop (⌈2 * |M|⌉₊)] with n h1 h2 h3
      refine ⟨h2, ?_⟩
      have h4 : 2 * |M| < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast h3)
      have h5 := (abs_le.mp h1).2
      have h6 := le_abs_self M
      have h7 : (k n : ℝ) < n := by linarith
      exact_mod_cast h7
    exact windowFilter_fst h1
  have Edefect := Efinal.congr (g := fun x : HiddenPoint => edgeDefect x.1 (k x.1) (t x.1)
    (correction T c cl cb cg ch x.1) (correction T c' cl' cb' cg' ch' x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (by
      filter_upwards [hev] with x hx
      rw [edgeDefect_scaled hx.1 hx.2])
  have hzero : ∀ {p q : ℝ}, p = q → p - q = 0 := fun h => sub_eq_zero.mpr h
  refine ⟨Edefect.isBigO_two hDlim ?_ ?_, ?_⟩
  · rw [hc, hc']; field_simp; ring
  · intro x
    generalize ((x.1 : ℝ) - 2 * x.2.1) / x.1 - T = la
    generalize (x.2.2.1 : ℝ) / x.1 - T / 2 = be
    generalize (x.2.2.2.1 : ℝ) / x.1 - T ^ 2 / (1 + T) = ga
    generalize (x.2.2.2.2 : ℝ) / x.1 - T ^ 2 / (1 + T) = et
    rw [hc, hc', show 1 - T * T = (1 - T) * (1 + T) by ring]; field_simp; ring
  · intro hT2 hcl hcb hcg hch hcl' hcb' hcg' hch'
    have hTT : T * T = 1 / 2 := by rw [← sq]; exact hT2
    have p3 : T ^ 3 = T / 2 := by rw [pow_succ, hT2]; ring
    have p4 : T ^ 4 = 1 / 4 := by rw [show T ^ 4 = (T ^ 2) ^ 2 by ring, hT2]; norm_num
    have p5 : T ^ 5 = T / 4 := by rw [pow_succ, p4]; ring
    have p6 : T ^ 6 = 1 / 8 := by rw [show T ^ 6 = (T ^ 2) ^ 3 by ring, hT2]; norm_num
    have p7 : T ^ 7 = T / 8 := by rw [pow_succ, p6]; ring
    have p8 : T ^ 8 = 1 / 16 := by rw [show T ^ 8 = (T ^ 2) ^ 4 by ring, hT2]; norm_num
    have p9 : T ^ 9 = T / 16 := by rw [pow_succ, p8]; ring
    have p10 : T ^ 10 = 1 / 32 := by rw [show T ^ 10 = (T ^ 2) ^ 5 by ring, hT2]; norm_num
    have e1 : (1 + T) / T ^ 2 = 2 + 2 * T := by rw [hT2]; ring
    have e2 : 1 / T = 2 * T := by rw [div_eq_iff hT0.ne']; linear_combination -2 * hTT
    have e3 : 1 / (1 - T * T) = 2 := by rw [hTT]; norm_num
    have e4 : 2 * (1 + T) / (T * (1 - T)) = 8 + 12 * T := by
      rw [div_eq_iff (mul_ne_zero hT0.ne' hT1')]; linear_combination (-4 + 12 * T) * hTT
    have e5 : T ^ 2 / (1 + T) = 1 - T := by rw [div_eq_iff hT2']; linear_combination 2 * hT2
    have e6 : 2 * (T + 1) / (T ^ 4 * (1 - T) ^ 2) = 80 + 112 * T := by
      rw [div_eq_iff (by positivity), p4]; linear_combination (36 - 28 * T) * hTT
    refine Edefect.isBigO_three ?_ ?_ ?_
    · rw [hc, hc']; field_simp; ring
    · intro x
      generalize ((x.1 : ℝ) - 2 * x.2.1) / x.1 - T = la
      generalize (x.2.2.1 : ℝ) / x.1 - T / 2 = be
      generalize (x.2.2.2.1 : ℝ) / x.1 - T ^ 2 / (1 + T) = ga
      generalize (x.2.2.2.2 : ℝ) / x.1 - T ^ 2 / (1 + T) = et
      rw [hc, hc', show 1 - T * T = (1 - T) * (1 + T) by ring]; field_simp; ring
    · intro x
      generalize ((x.1 : ℝ) - 2 * x.2.1) / x.1 - T = la
      generalize (x.2.2.1 : ℝ) / x.1 - T / 2 = be
      generalize (x.2.2.2.1 : ℝ) / x.1 - T ^ 2 / (1 + T) = ga
      generalize (x.2.2.2.2 : ℝ) / x.1 - T ^ 2 / (1 + T) = et
      generalize (1 : ℝ) / (x.1 : ℝ) = ep
      generalize (k x.1 : ℝ) / x.1 - 1 / 2 = mu
      generalize t x.1 - T = tau
      rw [hc, hc', e6, e1, e2, e3, e4, e5, hcl, hcb, hcg, hch, hcl', hcb', hcg', hch']
      ring_nf
      simp only [hT2, p3, p4, p5, p6, p7, p8, p9, p10]
      ring

end DepolarizingCriterion
