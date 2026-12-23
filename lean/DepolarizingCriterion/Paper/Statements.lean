-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.DickeAsymptotics
public import DepolarizingCriterion.Capacity.Equivalences
public import DepolarizingCriterion.Capacity.Rotations
public import DepolarizingCriterion.Capacity.SmallFactors
public import DepolarizingCriterion.Capacity.TwoUses
public import DepolarizingCriterion.Paper.Assembly

/-!
# The main theorems, in the order of the paper

These are the compared theorems. `RegistryChallenge.lean` has the same statements with open proofs. The definitions
stand in `DepolarizingCriterion/Paper/Definitions.lean`. No published theorem is assumed.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion.Paper

--BEGIN
/-! ## Section 2: the quadratic criterion -/

/-- **Theorem (quadratic criterion), Section 2.** For every channel the capacity is zero if and only if every
tensor power with `n ≥ 1` factors satisfies the inequality (1), and it is positive if and only if on some finite block an orthonormal
pair of inputs has a ratio (2) above `1/2`. -/
theorem quadratic_criterion {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) :
    (quantumCapacity 𝒩 = 0 ↔ ∀ n : ℕ, 0 < n → SatisfiesQuadCriterion (𝒩.tensorPow n)) ∧
      (0 < quantumCapacity 𝒩 ↔ ∃ n : ℕ, 0 < n ∧ ∃ u v : Fin (dIn ^ n) → ℂ,
        IsOrthonormalPair u v ∧ 1 / 2 < sldRatio (𝒩.tensorPow n) u v) :=
  DepolarizingCriterion.quadratic_criterion 𝒩

/-- **One block, Section 2.1.** The inequality (1) for all output matrices says the same as `R(u, v) ≤ 1/2` for all
orthonormal pairs of inputs. -/
theorem fixed_block_criterion {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) :
    SatisfiesQuadCriterion 𝒯 ↔ ∀ u v : Fin dIn → ℂ, IsOrthonormalPair u v → sldRatio 𝒯 u v ≤ 1 / 2 :=
  DepolarizingCriterion.fixed_block_criterion 𝒯

/-- **The trichotomy, Section 2.4.** For every channel with an input of at least one level, `R_∞` is `0` exactly
for the replacement channels, `1/2` exactly for all other channels of capacity zero, and `1` exactly for the
channels of positive capacity. -/
theorem trichotomy {dIn dOut : ℕ} (hdIn : 1 ≤ dIn) (𝒩 : QuantumChannel dIn dOut) :
    (rInfty 𝒩 = 0 ↔ 𝒩.IsReplacement) ∧
      (rInfty 𝒩 = 1 / 2 ↔ quantumCapacity 𝒩 = 0 ∧ ¬ 𝒩.IsReplacement) ∧
      (rInfty 𝒩 = 1 ↔ 0 < quantumCapacity 𝒩) :=
  DepolarizingCriterion.trichotomy hdIn 𝒩

/-! ## Section 4: CHSH violations -/

/-- **Theorem (one-way distillation at every strict CHSH violation), Section 4.** For every `δ > 0` there is a
number `f > 0`, independent of both dimensions, such that `D_→(ω) ≥ f` and `D_←(ω) ≥ f` for every state `ω` with
`S(ω) ≥ 2 + δ`. (No state has `S(ω) > 2√2`, so the statement has content for `δ ≤ 2√2 - 2`.) -/
theorem distillation_of_chsh_violation {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℝ, 0 < f ∧ ∀ {a b : ℕ} (ω : Mat (a * b)), IsDensityMatrix ω → 2 + δ ≤ chshScore ω →
      ENNReal.ofReal f ≤ min (distillableTo ω) (distillableFrom ω) :=
  DepolarizingCriterion.distillation_of_chsh_violation hδ

/-- **Capacity zero and CHSH, Section 4.1.** The capacity is zero exactly when no power `n ≥ 1` of the channel, applied to
one side of any joint state, permits a CHSH violation. -/
theorem capacity_zero_iff_no_chsh_violation {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) :
    quantumCapacity 𝒩 = 0 ↔ ∀ n : ℕ, 0 < n → ∀ {a : ℕ} (ρ : Mat (a * dIn ^ n)), IsDensityMatrix ρ →
      chshScore (channelState (𝒩.tensorPow n) ρ) ≤ 2 :=
  quantumCapacity_eq_zero_iff_chshScore_le_two 𝒩

/-- **Capacity zero and joint measurability, Section 4.1.** The capacity is zero exactly when for every `n ≥ 1` the
adjoint of `𝒩^{⊗n}` makes every pair of binary measurements jointly measurable. -/
theorem capacity_zero_iff_jointly_measurable {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) :
    quantumCapacity 𝒩 = 0 ↔ ∀ n : ℕ, 0 < n → ∀ B₀ B₁ : Mat (dOut ^ n), IsHermContraction B₀ →
      IsHermContraction B₁ →
        JointlyMeasurable ((𝒩.tensorPow n).adjoint B₀) ((𝒩.tensorPow n).adjoint B₁) :=
  quantumCapacity_eq_zero_iff_jointlyMeasurable 𝒩

/-- **The filter criterion, Section 4.2.** `D_→(ω) > 0` holds exactly when on some finite number `n` of copies
there is a filter of Alice alone that succeeds with a probability `p > 0` and leaves a state with a CHSH
violation. -/
theorem distillable_iff_filter {a b : ℕ} {ω : Mat (a * b)}
    (hω : IsDensityMatrix ω) :
    0 < distillableTo ω ↔ ∃ (n m r : ℕ) (K : Fin m → Matrix (Fin r) (Fin (a ^ n)) ℂ) (p : ℝ), 0 < n ∧
      IsFilter K ∧ 0 < p ∧ (filtered K (statePow ω n)).trace = p ∧
        2 < chshScore (((p⁻¹ : ℝ) : ℂ) • filtered K (statePow ω n)) :=
  distillableTo_pos_iff_filter hω

/-- **States and channels, Section 4.2.** Every state `ω` is the output of a channel `𝒯` on one half of a pure
state whose Schmidt rank is the input dimension of `𝒯`. For every such channel there is a filter `K` of Alice that
succeeds with a probability `p > 0` and leaves the normalized Choi matrix of `𝒯`, and `D_→(ω) > 0` holds exactly
when `Q(𝒯) > 0`. -/
theorem distillable_iff_channel_capacity {a b : ℕ} {ω : Mat (a * b)} (hω : IsDensityMatrix ω) :
    (∃ (r : ℕ) (𝒯 : QuantumChannel r b) (ψ : Fin (a * r) → ℂ), IsChannelOf ω 𝒯 ψ) ∧
      ∀ {r : ℕ} (𝒯 : QuantumChannel r b) (ψ : Fin (a * r) → ℂ), IsChannelOf ω 𝒯 ψ →
        (∃ (K : Matrix (Fin r) (Fin a) ℂ) (p : ℝ), 0 < p ∧ (1 - Kᴴ * K).PosSemidef ∧
          localFilter K ω = ((p / r : ℝ) : ℂ) • 𝒯.choiMatrix) ∧
        (0 < distillableTo ω ↔ 0 < quantumCapacity 𝒯) := by
  obtain ⟨hexists, hall⟩ := distillableTo_pos_iff_quantumCapacity_pos hω
  exact ⟨hexists, fun 𝒯 ψ h => ⟨exists_filter_choiMatrix h (hall 𝒯 ψ h).1, (hall 𝒯 ψ h).2⟩⟩

/-- **The threshold is sharp, Section 4.3.** A product state reaches the CHSH value two, and both rates are
zero. -/
theorem chsh_threshold_sharp {a b : ℕ} {ρ : Mat a} {σ : Mat b} (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) :
    chshScore (kronMat ρ σ) = 2 ∧ distillableTo (kronMat ρ σ) = 0 ∧ distillableFrom (kronMat ρ σ) = 0 :=
  DepolarizingCriterion.chsh_threshold_sharp hρ hσ

/-- **A rate for channels, Section 4.4.** For every `δ > 0` there is a number `f > 0`, independent of all
dimensions, such that `Q(𝒩) ≥ f` for every channel that permits a CHSH value of at least `2 + δ` on one use with
some joint input. -/
theorem capacity_of_chsh_violation {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℝ, 0 < f ∧ ∀ {a dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut) (ρ : Mat (a * dIn)),
      IsDensityMatrix ρ → 2 + δ ≤ chshScore (channelState 𝒩 ρ) → ENNReal.ofReal f ≤ quantumCapacity 𝒩 :=
  DepolarizingCriterion.capacity_of_chsh_violation hδ

/-! ## Section 5: channels of capacity zero and superactivation -/

/-- **Two classes of capacity zero, Section 5.** Every power `n ≥ 1` of a PPT channel and of an antidegradable
channel satisfies the inequality (1), and the capacity is zero. -/
theorem capacity_zero_of_ppt_or_antidegradable {dIn dOut : ℕ} (𝒩 : QuantumChannel dIn dOut)
    (h : 𝒩.IsPPT ∨ 𝒩.IsAntidegradable) :
    (∀ n : ℕ, 0 < n → SatisfiesQuadCriterion (𝒩.tensorPow n)) ∧ quantumCapacity 𝒩 = 0 := by
  have hall : ∀ n : ℕ, 0 < n → SatisfiesQuadCriterion (𝒩.tensorPow n) := fun n _ =>
    h.elim (fun hppt => ppt_satisfiesQuadCriterion _ (ppt_tensorPow 𝒩 hppt n))
      (fun hanti => antidegradable_satisfiesQuadCriterion _ (antidegradable_tensorPow 𝒩 hanti n))
  exact ⟨hall, quantumCapacity_eq_zero_of_satisfiesQuadCriterion 𝒩 hall⟩

/-- **Superactivation, Section 5.** There is a PPT channel `𝒲` whose normalized Choi matrix is the matrix `J` of
the paper (`d = 64`). The erasure channel on 64 levels with erasure probability `1/2` is antidegradable. Both have
capacity zero. One use of the product, with an encoder and a decoder, gives the pair `|+⟩`, `|-⟩` the ratio
`763/1296 > 1/2`, so the product violates (1), and it has positive capacity. -/
theorem superactivation :
    ∃ 𝒲 : QuantumChannel (2 * 64) (2 * 64),
      ((1 / (128 : ℝ) : ℝ) : ℂ) • 𝒲.choiMatrix = walshChoiJ ∧ 𝒲.IsPPT ∧
      (erasure50Channel 64).IsAntidegradable ∧
      quantumCapacity 𝒲 = 0 ∧ quantumCapacity (erasure50Channel 64) = 0 ∧
      (∃ (dD : ℕ) (ℰ : QuantumChannel 2 (2 * 64 * 64)) (𝒟 : QuantumChannel (2 * 64 * (64 + 1)) dD),
        sldRatio (𝒟.comp ((𝒲.tensor (erasure50Channel 64)).comp ℰ))
          ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
          ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)] = 763 / 1296) ∧
      ¬ SatisfiesQuadCriterion (𝒲.tensor (erasure50Channel 64)) ∧
      0 < quantumCapacity (𝒲.tensor (erasure50Channel 64)) :=
  ⟨walshP, walshP_choi, walshP_isPPT, erasure50_isAntidegradable 64,
    quantumCapacity_eq_zero_of_isPPT _ walshP_isPPT,
    quantumCapacity_eq_zero_of_isAntidegradable _ (erasure50_isAntidegradable 64),
    ⟨6, walshEnc, walshDec, superactCodedChannel_sldRatio⟩, superact_violates_quadCriterion,
    quantumCapacity_pos_of_not_satisfiesQuadCriterion _ superact_violates_quadCriterion⟩

/-! ## Section 6: the qubit depolarizing channel -/

/-- **The channel `D_t`.** The Kraus operators of `depolChannel` give `D_t(A) = t A + (1 - t) Tr(A) I / 2`. -/
theorem depolChannel_apply (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (A : Mat 2) :
    (depolChannel t h₀ h₁).apply A = (t : ℂ) • A + (((1 - t) / 2 : ℝ) : ℂ) • A.trace • (1 : Mat 2) :=
  DepolarizingCriterion.depolChannel_apply t h₀ h₁ A

/-- **One and two uses, Section 6.1.** For `0 < t < 1` and every fixed unit vector `u`, the maximum of the ratio
(2) over the unit vectors orthogonal to `u` is `t²`, for one use and for two uses. -/
theorem one_and_two_uses {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    (∀ u : Fin 2 → ℂ, IsUnitVec u →
      IsGreatest {r : ℝ | ∃ v, IsOrthonormalPair u v ∧ r = sldRatio (depolChannel t h₀.le h₁.le) u v}
        (t ^ 2)) ∧
    (∀ u : Fin (2 ^ 2) → ℂ, IsUnitVec u →
      IsGreatest {r : ℝ | ∃ v, IsOrthonormalPair u v ∧
        r = sldRatio ((depolChannel t h₀.le h₁.le).tensorPow 2) u v} (t ^ 2)) :=
  depol_one_and_two_uses_max t h₀ h₁

/-- **Repetition subspaces, Section 6.2.** The pairs are the orthonormal pairs in the span of `|0⋯0⟩` and `|1⋯1⟩`,
for `n ≥ 1` uses. (a) For `0 < t < 1` the maximum of their ratios is `R_n^rep`. (b) For `0 ≤ t ≤ 1/√2` every ratio
is at most `1/2`. (c) At `t = 1/√2` the maximum is `1/2` for `n = 1, 2, 3` and below `1/2` for `n ≥ 4`. (d) The
formula for `n = 3` and `0 < t < 1`, and `R_3^rep > t²` for `0 < t < 1/√2`. -/
theorem repetition_subspace :
    (∀ n : ℕ, 0 < n → ∀ (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1),
      IsGreatest {r : ℝ | ∃ α₁ β₁ α₂ β₂ : ℂ, IsOrthonormalPair (repVec n α₁ β₁) (repVec n α₂ β₂) ∧
        r = sldRatio ((depolChannel t h₀.le h₁.le).tensorPow n) (repVec n α₁ β₁) (repVec n α₂ β₂)}
        (repMaxRatio n t)) ∧
    (∀ n : ℕ, 0 < n → ∀ (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1), t ≤ 1 / Real.sqrt 2 → ∀ α₁ β₁ α₂ β₂ : ℂ,
      IsOrthonormalPair (repVec n α₁ β₁) (repVec n α₂ β₂) →
        sldRatio ((depolChannel t h₀ h₁).tensorPow n) (repVec n α₁ β₁) (repVec n α₂ β₂) ≤ 1 / 2) ∧
    (∀ n : ℕ, 0 < n → (n ≤ 3 → repMaxRatio n (1 / Real.sqrt 2) = 1 / 2) ∧
      (4 ≤ n → repMaxRatio n (1 / Real.sqrt 2) < 1 / 2)) ∧
    (∀ t : ℝ, 0 < t → t < 1 →
      repMaxRatio 3 t - 1 / 2 = (2 * t ^ 2 - 1) * (1 + t ^ 2) ^ 2 / (2 * (1 + 3 * t ^ 2)) ∧
      (t < 1 / Real.sqrt 2 → t ^ 2 < repMaxRatio 3 t)) := by
  obtain ⟨hle, hattained, hthree, hbeats, -, hone, htwo, hthree', hfour⟩ := repetition_facts
  refine ⟨fun n hn t h₀ h₁ => ⟨⟨_, _, _, _, repVec_plus_minus_orthonormal hn, (hattained n hn t h₀ h₁).symm⟩, ?_⟩,
    fun n hn t h₀ h₁ ht α₁ β₁ α₂ β₂ hpair => repetition_sldRatio_le_half hn h₀ ht α₁ β₁ α₂ β₂ hpair,
    fun n hn => ⟨fun h => ?_, hfour n⟩, fun t h₀ h₁ => ⟨hthree t h₀ h₁, fun h => (hbeats t h₀ h).1⟩⟩
  · rintro _ ⟨α₁, β₁, α₂, β₂, hpair, rfl⟩
    exact hle n hn t h₀ h₁ α₁ β₁ α₂ β₂ hpair
  · obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    · exact hone
    · exact htwo
    · exact hthree'

/-- **Rotations and spectators, Section 6.2.** Let `U_r` be unitary matrices on the single sites, and let `w` be a
unit vector, the fixed input of a further channel `ℬ`. (a) For `0 ≤ t ≤ 1` they do not change the ratio of any two
inputs `u`, `v` of `n` uses. (b) So for `n ≥ 1` and `0 ≤ t ≤ 1/√2` the ratio of an orthonormal pair of a
repetition subspace is still at most `1/2`. -/
theorem rotations_and_spectators {n : ℕ} {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (U : Fin n → Mat 2)
    (hU : ∀ r, (U r)ᴴ * U r = 1) {dIn dOut : ℕ} (ℬ : QuantumChannel dIn dOut) {w : Fin dIn → ℂ}
    (hw : IsUnitVec w) :
    (∀ u v : Fin (2 ^ n) → ℂ,
      sldRatio (((depolChannel t h₀ h₁).tensorPow n).tensor ℬ) (kronVec (siteTensor n U *ᵥ u) w)
        (kronVec (siteTensor n U *ᵥ v) w) = sldRatio ((depolChannel t h₀ h₁).tensorPow n) u v) ∧
    (0 < n → t ≤ 1 / Real.sqrt 2 → ∀ α₁ β₁ α₂ β₂ : ℂ,
      IsOrthonormalPair (repVec n α₁ β₁) (repVec n α₂ β₂) →
        sldRatio (((depolChannel t h₀ h₁).tensorPow n).tensor ℬ)
          (kronVec (siteTensor n U *ᵥ repVec n α₁ β₁) w)
          (kronVec (siteTensor n U *ᵥ repVec n α₂ β₂) w) ≤ 1 / 2) := by
  refine ⟨fun u v => sldRatio_rotations_spectator h₀ h₁ U hU ℬ hw u v, fun hn ht α₁ β₁ α₂ β₂ hpair => ?_⟩
  rw [sldRatio_rotations_spectator h₀ h₁ U hU ℬ hw]
  exact repetition_sldRatio_le_half hn h₀ ht α₁ β₁ α₂ β₂ hpair

/-- **Proposition of Section 6.3.** For `0 ≤ t ≤ 1/√2` and unit vectors `a` and `w`, one or two uses of the
depolarizing channel beside any channel `ℬ` do not change the maximal ratio, if the base vector is the product
`a ⊗ w`. The second vector is any unit vector of the whole system. -/
theorem product_base_factor_removal {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (ht : t ≤ 1 / Real.sqrt 2) {k : ℕ}
    (hk : k = 1 ∨ k = 2) {dIn dOut : ℕ} (ℬ : QuantumChannel dIn dOut) {a : Fin (2 ^ k) → ℂ}
    {w : Fin dIn → ℂ} (ha : IsUnitVec a) (hw : IsUnitVec w) :
    maxRatioAt (((depolChannel t h₀ h₁).tensorPow k).tensor ℬ) (kronVec a w) = maxRatioAt ℬ w := by
  have h := productBase_facts.2 t h₀ ht ℬ w hw
  rcases hk with rfl | rfl
  · exact h.1 a ha
  · exact h.2 a ha

/-- **A shortest violation has no small factor, Section 6.3.** For `0 ≤ t ≤ 1/√2`: if `n` uses have an orthonormal
pair with a ratio above `1/2` and no smaller number of uses has one, then the base vector of the pair has no
separate factor on one site and none on two sites. -/
theorem shortest_violation_no_small_factor {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (ht : t ≤ 1 / Real.sqrt 2)
    {n : ℕ} (u v : Fin (2 ^ n) → ℂ) (huv : IsOrthonormalPair u v)
    (hviolation : 1 / 2 < sldRatio ((depolChannel t h₀ h₁).tensorPow n) u v)
    (hshortest : ∀ m < n, ∀ u' v' : Fin (2 ^ m) → ℂ, IsOrthonormalPair u' v' →
      sldRatio ((depolChannel t h₀ h₁).tensorPow m) u' v' ≤ 1 / 2) :
    ∀ S : Finset (Fin n), S.card = 1 ∨ S.card = 2 → ¬ FactorsOver u S :=
  DepolarizingCriterion.shortest_violation_no_small_factor t h₀ ht u v huv hviolation hshortest

/-- **Products of single sites and pairs, Section 6.3.** For `0 ≤ t ≤ 1/√2` and a unit base vector `u` that is a product
of factors on blocks of at most two sites, the ratio is at most `1/2` for every unit vector `v` orthogonal to `u`.
The function `block` gives the block of each site. -/
theorem product_of_small_factors {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (ht : t ≤ 1 / Real.sqrt 2) {n : ℕ}
    (u v : Fin (2 ^ n) → ℂ) (huv : IsOrthonormalPair u v) (block : Fin n → Fin n)
    (hblock : ∀ j, (Finset.univ.filter fun i => block i = j).card ≤ 2)
    (factor : (j : Fin n) → ({i // block i = j} → Fin 2) → ℂ)
    (hu : ∀ x : Fin n → Fin 2, u (finFunctionFinEquiv x) = ∏ j, factor j (fun i => x i)) :
    sldRatio ((depolChannel t h₀ h₁).tensorPow n) u v ≤ 1 / 2 :=
  sldRatio_le_half_of_product_of_small_factors t h₀ ht u v huv block hblock factor hu

/-- **The pair of W states, Section 6.4.** (a) The exact ratio for three uses and `0 < t < 1`. (b) At `t = 1/√2` it is `1109/2205`.
(c) The polynomial has exactly one root `t²` with `t > 0`, and `t` lies between `0.70481340058505` and
`0.70481340058506`. The capacity is positive for every visibility above the root, in particular for every total
Pauli error probability `p ≤ 0.221389949561205`. -/
theorem w_state_pair :
    (∀ (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1),
      2 * sldRatio ((depolChannel t h₀.le h₁.le).tensorPow 3) (dickeVec 3 1) (dickeVec 3 2) - 1 =
        w3Quintic (t ^ 2) / (9 * (1 + 3 * t ^ 2) * (16 * t ^ 4 + 23 * t ^ 2 + 9))) ∧
    (∀ (h₀ : 0 ≤ 1 / Real.sqrt 2) (h₁ : 1 / Real.sqrt 2 ≤ 1),
      sldRatio ((depolChannel (1 / Real.sqrt 2) h₀ h₁).tensorPow 3) (dickeVec 3 1) (dickeVec 3 2) =
        1109 / 2205) ∧
    ∃ tStar : ℝ, 70481340058505 / 10 ^ 14 < tStar ∧ tStar < 70481340058506 / 10 ^ 14 ∧
      (∀ t : ℝ, 0 < t → (w3Quintic (t ^ 2) = 0 ↔ t = tStar)) ∧
      ∀ (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1), tStar < t → 0 < quantumCapacity (depolChannel t h₀ h₁) :=
  ⟨wPair_facts.1, fun _ _ => wPair_facts.2.1,
    w_state_threshold⟩

/-- **The integer certificate, Sections 6.5 and 6.6.** Here `t = 26430389/37500000`, that is the total Pauli error
probability `11069611/50000000`, and `L = s D_t^{⊗3}` with `s = (2 · 37500000)³`. The integer vectors `U`, `V` are
orthogonal, `VᵀV = 15577`, and `G = Vᵀ L(W) U` and `H = Tr[L(U Uᵀ)(WᵀW + W Wᵀ)]` have the printed values, with
`2 G² - 15577 s H > 0`. The ratio `R` of the normalized vectors satisfies
`2576179/10¹⁵ < R - 1/2 < 2576180/10¹⁵`. -/
theorem integer_certificate (h₀ : (0 : ℝ) ≤ 26430389 / 37500000) (h₁ : (26430389 / 37500000 : ℝ) ≤ 1) :
    let 𝒯 : QuantumChannel 8 8 := (depolChannel (26430389 / 37500000) h₀ h₁).tensorPow 3
    let L : Mat 8 → Mat 8 := fun M => ((2 * 37500000) ^ 3 : ℂ) • 𝒯.apply M
    let U : Fin 8 → ℂ := fun i => tiltedU i
    let V : Fin 8 → ℂ := fun i => tiltedV i
    let W : Mat 8 := tiltedW.map (fun z : ℤ => (z : ℂ))
    U ⬝ᵥ V = 0 ∧ V ⬝ᵥ V = 15577 ∧
      V ⬝ᵥ (L W *ᵥ U) = 65714275273068378695787947399544 ∧
      (L (Matrix.vecMulVec U U) * (Wᵀ * W + W * Wᵀ)).trace = 1314261630644522284192395078794005920 ∧
      2 * 65714275273068378695787947399544 ^ 2 -
          15577 * (2 * 37500000) ^ 3 * 1314261630644522284192395078794005920 =
        (37534797622256885176675062671705427571469216303942815872 : ℤ) ∧
      2576179 / 10 ^ 15 < sldRatio 𝒯 (fun i => ((tiltedU i / Real.sqrt 8137 : ℝ) : ℂ))
          (fun i => ((tiltedV i / Real.sqrt 15577 : ℝ) : ℂ)) - 1 / 2 ∧
      sldRatio 𝒯 (fun i => ((tiltedU i / Real.sqrt 8137 : ℝ) : ℂ))
          (fun i => ((tiltedV i / Real.sqrt 15577 : ℝ) : ℂ)) - 1 / 2 < 2576180 / 10 ^ 15 :=
  integer_certificate_values h₀ h₁

/-- **The capacity of the depolarizing channel, Section 6.5.** Let `p` be the total Pauli error probability,
`0 ≤ p ≤ 3/4`. The capacity is positive for `p ≤ 11069611/50000000 = 0.22139222`, and zero for `p ≥ 1/4`. The
hypotheses `h₀` and `h₁` say `p ≤ 3/4` and `0 ≤ p`. -/
theorem depolarizing_capacity (p : ℝ) (h₀ : 0 ≤ 1 - 4 * p / 3) (h₁ : 1 - 4 * p / 3 ≤ 1) :
    (p ≤ 11069611 / 50000000 → 0 < quantumCapacity (depolChannel (1 - 4 * p / 3) h₀ h₁)) ∧
      (1 / 4 ≤ p → quantumCapacity (depolChannel (1 - 4 * p / 3) h₀ h₁) = 0) :=
  ⟨fun hp => depolarizing_capacity_pos hp h₀ h₁, fun hp =>
    quantumCapacity_eq_zero_of_isAntidegradable _ (depol_antidegradable _ h₀ (by linarith))⟩

/-- **Werner states, Section 6.5.** For `26430389/37500000 ≤ t ≤ 1/√2` the Werner state of visibility `t` has the
CHSH value `2`, so a single copy has no violation, and its one-way distillable entanglement is positive and the
same in both directions. -/
theorem werner_distillation_without_violation {t : ℝ}
    (h₀ : 26430389 / 37500000 ≤ t) (ht : t ≤ 1 / Real.sqrt 2) :
    chshScore (wernerState t) = 2 ∧ 0 < distillableTo (wernerState t) ∧
      distillableFrom (wernerState t) = distillableTo (wernerState t) := by
  obtain ⟨hle, hpos, heq⟩ := DepolarizingCriterion.werner_distillation_without_violation h₀ ht
  have hzero : 0 ≤ t := le_trans (by norm_num) h₀
  have hvalue := (tiltedPair_facts.2.2.2.2.1 t hzero
    (le_one_of_le_inv_sqrt_two ht)).2
  exact ⟨le_antisymm hle (hvalue ▸ le_max_left _ _), hpos, heq⟩

/-! ## Section 7: adjacent Dicke pairs

`dickeRatio n k t` is the ratio of `|D_k⟩` and `|D_{k+1}⟩` for `n` uses. The sequence `k_n` has a bounded offset
`k_n - n/2`. For `k_n = ⌊n/2⌋` the bound is `M = 1/2`. -/

/-- **First order, Section 7.1.** For fixed `0 < t < 1`,
`2 R_n(t) = 1 + (t²/(1 - t²) - (1 - t²)/t²) / n + o(1/n)`. -/
theorem dicke_first_order {k : ℕ → ℕ} {M : ℝ} (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) {t : ℝ} (h₀ : 0 < t)
    (h₁ : t < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * (2 * dickeRatio n (k n) t h₀.le h₁.le - 1)) atTop
      (𝓝 (t ^ 2 / (1 - t ^ 2) - (1 - t ^ 2) / t ^ 2)) :=
  dickeRatio_first_order hk h₀ h₁

/-- **Second order, Section 7.2.** For `0 ≤ t_n ≤ 1`, `t_n = 1/√2 + O(1/n)` and `ν_n = t_n⁻² - 1`,
`2 R_n(t_n) = 1 + (2 - 2 ν_n)/n - 2/n² + o(1/n²)`. -/
theorem dicke_second_order {k : ℕ → ℕ} {M : ℝ} (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) {t : ℕ → ℝ}
    (h₀ : ∀ n, 0 ≤ t n) (h₁ : ∀ n, t n ≤ 1)
    (ht : (fun n => t n - 1 / Real.sqrt 2) =O[atTop] fun n : ℕ => 1 / (n : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 * dickeRatio n (k n) (t n) (h₀ n) (h₁ n) -
      (1 + (2 - 2 * ((t n ^ 2)⁻¹ - 1)) / n - 2 / (n : ℝ) ^ 2))) atTop (𝓝 0) :=
  dickeRatio_second_order hk h₀ h₁ ht

/-- **The value at the threshold, Section 7.2.** `2 R_n(1/√2) = 1 - 2/n² + o(1/n²)`. -/
theorem dicke_at_threshold {k : ℕ → ℕ} {M : ℝ} (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M)
    (h₀ : 0 ≤ 1 / Real.sqrt 2) (h₁ : 1 / Real.sqrt 2 ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 * dickeRatio n (k n) (1 / Real.sqrt 2) h₀ h₁ - 1)) atTop
      (𝓝 (-2)) :=
  dickeRatio_at_threshold hk

/-- **The local law, Section 7.2.** If `0 ≤ t_n ≤ 1` and `n (t_n - 1/√2) → h`, then `n² (2 R_n(t_n) - 1) → 8√2 h - 2`. -/
theorem dicke_local_law {k : ℕ → ℕ} {M : ℝ} (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) {t : ℕ → ℝ}
    (h₀ : ∀ n, 0 ≤ t n) (h₁ : ∀ n, t n ≤ 1) {h : ℝ}
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * (t n - 1 / Real.sqrt 2)) atTop (𝓝 h)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 * dickeRatio n (k n) (t n) (h₀ n) (h₁ n) - 1)) atTop
      (𝓝 (8 * Real.sqrt 2 * h - 2)) :=
  dickeRatio_local_law hk h₀ h₁ ht

/-- **One crossing, Section 7.2.** For all `k < n` the ratio of the pair `|D_k⟩`, `|D_{k+1}⟩` takes the value `1/2`
at exactly one visibility `0 < t < 1`. -/
theorem dicke_crossing_unique {n k : ℕ} (hk : k < n) :
    ∃! t : ℝ, ∃ (h₀ : 0 < t) (h₁ : t < 1), 2 * dickeRatio n k t h₀.le h₁.le = 1 :=
  exists_unique_dicke_crossing hk

/-- **The crossing law, Section 7.2.** The crossings `t_n` of the pairs with bounded offset converge to `1/√2`,
with `t_n = 1/√2 + 1/(4√2 n) + o(1/n)`, and `t_n > 1/√2` for all large `n`. -/
theorem dicke_crossing_law {k : ℕ → ℕ} {M : ℝ} (hk : ∀ n : ℕ, |(k n : ℝ) - n / 2| ≤ M) {t : ℕ → ℝ}
    (hcross : ∀ᶠ n : ℕ in atTop, ∃ (h₀ : 0 < t n) (h₁ : t n < 1),
      2 * dickeRatio n (k n) (t n) h₀.le h₁.le = 1) :
    Tendsto t atTop (𝓝 (1 / Real.sqrt 2)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (t n - 1 / Real.sqrt 2)) atTop (𝓝 (1 / (4 * Real.sqrt 2))) ∧
      ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt 2 < t n :=
  DepolarizingCriterion.dicke_crossing_law hk hcross

--END
end DepolarizingCriterion.Paper
