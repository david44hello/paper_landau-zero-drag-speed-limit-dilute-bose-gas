-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DilationMap

@[expose] public section

/-!
# The dilation on the form domain

The dilation maps trial functions to trial functions of the rescaled interaction and multiplies the
form by `ℓ²`. Hence it maps the form domains onto each other and minimisers to minimisers.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace LandauDrag.Dil

variable {L K ℓ : ℝ} [Fact (0 < L)] [Fact (0 < K)] {N : ℕ}

/-! ### The rescaled interaction -/

theorem periodize_stretch (hK : L = ℓ * K) (c : ℝ) (f : (Fin 3 → ℝ) → ℝ) (x : Torus K) :
    periodize (fun v => c * f (ℓ • v)) x = c * periodize f (stretch L ℓ x) := by
  obtain ⟨y, rfl⟩ := Evo.isOpenQuotientMap_toTorus.surjective x
  rw [stretch_toTorus hK, Evo.periodize_toTorus, Evo.periodize_toTorus, tsum_mul_left]
  congr 1
  refine tsum_congr fun z => ?_
  congr 1
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, hK]
  ring

theorem eucl_mul (hℓ : 0 < ℓ) (v : Fin 3 → ℝ) : eucl (fun a => ℓ * v a) = ℓ * eucl v := by
  simp only [eucl, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg ℓ), Real.sqrt_sq hℓ.le]

omit [Fact (0 < L)] in
theorem norm_stretch (hℓ : 0 < ℓ) (hK : L = ℓ * K) (x : Torus K) (a : Fin 3) :
    ‖stretch L ℓ x a‖ = ℓ * ‖x a‖ := by
  obtain ⟨y, rfl⟩ := Evo.isOpenQuotientMap_toTorus.surjective x
  rw [stretch_toTorus hK]
  subst hK
  have h := AddCircle.norm_coe_mul K (y a) ℓ
  rw [abs_of_pos hℓ] at h
  exact h

omit [Fact (0 < L)] in
theorem torusDist_stretch (hℓ : 0 < ℓ) (hK : L = ℓ * K) (x y : Torus K) :
    torusDist (stretch L ℓ x) (stretch L ℓ y) = ℓ * torusDist x y := by
  rw [torusDist, torusDist, ← eucl_mul hℓ]
  congr 1
  funext a
  have h := norm_stretch hℓ hK (x - y) a
  rw [stretch_sub hK] at h
  exact h

omit [Fact (0 < L)] in
theorem allowed_conf (hℓ : 0 < ℓ) (hK : L = ℓ * K) (I : Interaction) (x : Config K N) :
    x ∈ (I.rescale ℓ).allowed N ↔ conf L ℓ x ∈ I.allowed N := by
  cases I with
  | hardCore r =>
    refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
    change r / ℓ < _ ↔ r < torusDist (stretch L ℓ (x i)) (stretch L ℓ (x j))
    rw [torusDist_stretch hℓ hK, div_lt_iff₀ hℓ, mul_comm]
  | potential u => exact Iff.rfl

theorem energyAt_conf (hK : L = ℓ * K) (I : Interaction) (x : Config K N) :
    (I.rescale ℓ).energyAt x = ℓ ^ 2 * I.energyAt (conf L ℓ x) := by
  cases I with
  | hardCore r => exact (mul_zero _).symm
  | potential u =>
    change ∑ i, ∑ j ∈ Finset.Ioi i, periodize (scaled u ℓ) (x i - x j) =
      ℓ ^ 2 * ∑ i, ∑ j ∈ Finset.Ioi i, periodize u (stretch L ℓ (x i) - stretch L ℓ (x j))
    simp_rw [Finset.mul_sum, ← stretch_sub hK]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      periodize_stretch hK (ℓ ^ 2) u (x i - x j)

theorem rescale_rescale (hℓ : 0 < ℓ) (I : Interaction) : (I.rescale ℓ).rescale ℓ⁻¹ = I := by
  cases I with
  | hardCore r =>
    simp only [Interaction.rescale]
    congr 1
    field_simp
  | potential u =>
    simp only [Interaction.rescale]
    congr 1
    funext x
    simp only [scaled]
    rw [smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul]
    field_simp

/-! ### Trial functions -/

omit [Fact (0 < L)] in
theorem conf_wrap (hK : L = ℓ * K) (y : Fin N → Fin 3 → ℝ) :
    conf L ℓ (wrap y : Config K N) = wrap (ℓ • y) :=
  funext fun i => stretch_toTorus hK (y i)

theorem isTrial_conf (hℓ : 0 < ℓ) (hK : L = ℓ * K) {I : Interaction} {Φ : Config L N → ℂ}
    (h : IsTrial I Φ) : IsTrial (I.rescale ℓ) fun x : Config K N => Φ (conf L ℓ x) where
  smooth := by
    simp_rw [conf_wrap hK]
    exact h.smooth.comp (contDiff_const_smul ℓ)
  support := by
    have hc : Continuous (conf L ℓ : Config K N → Config L N) := (confE hℓ hK N).continuous_toFun
    have h1 : tsupport (fun x : Config K N => Φ (conf L ℓ x)) ⊆ conf L ℓ ⁻¹' tsupport Φ :=
      closure_minimal (fun x hx => subset_tsupport Φ hx) ((isClosed_tsupport Φ).preimage hc)
    exact fun x hx => (allowed_conf hℓ hK I x).2 (h.support (h1 hx))
  symmetric σ x := h.symmetric σ (conf L ℓ x)

omit [Fact (0 < L)] in
theorem pderiv_conf (hK : L = ℓ * K) {Φ : Config L N → ℂ}
    (h : ContDiff ℝ ∞ fun y => Φ (wrap y)) (i : Fin N) (a : Fin 3) (x : Config K N) :
    pderiv (fun x : Config K N => Φ (conf L ℓ x)) i a x = ℓ * pderiv Φ i a (conf L ℓ x) := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_wrap.surjective x
  have h1 : ContDiff ℝ ∞ fun y => Φ (conf L ℓ (wrap y : Config K N)) := by
    simp_rw [conf_wrap hK]
    exact h.comp (contDiff_const_smul ℓ)
  rw [pderiv_wrap h1, conf_wrap hK, pderiv_wrap h]
  simp_rw [conf_wrap hK]
  rw [fderiv_comp_smul (f := fun y => Φ (wrap y))]
  simp

/-! ### The form -/

/-- The factor of a component of the graph under the dilation. -/
def fac (ℓ : ℝ) : FormIndex N → ℝ
  | .value => 1
  | .grad _ _ => ℓ
  | .pot => ℓ

/-- The dilation on the graph space. -/
def graphMap (hℓ : 0 < ℓ) (hK : L = ℓ * K) (w : GraphSpace L N) : GraphSpace K N :=
  WithLp.toLp 2 fun j => (fac ℓ j : ℂ) • dilL hℓ hK N (w j)

theorem graphMap_value (hℓ : 0 < ℓ) (hK : L = ℓ * K) (w : GraphSpace L N) :
    graphMap hℓ hK w .value = dilL hℓ hK N (w .value) := by
  change ((1 : ℝ) : ℂ) • dilL hℓ hK N (w .value) = _
  rw [Complex.ofReal_one, one_smul]

theorem continuous_graphMap (hℓ : 0 < ℓ) (hK : L = ℓ * K) :
    Continuous (graphMap hℓ hK : GraphSpace L N → GraphSpace K N) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  have h : Continuous fun w : GraphSpace L N => w j :=
    PiLp.continuous_apply 2 (fun _ : FormIndex N => H (L := L) N) j
  exact ((dilL hℓ hK N).continuous.comp h).const_smul (fac ℓ j : ℂ)

theorem formEnergy_graphMap (hℓ : 0 < ℓ) (hK : L = ℓ * K) (w : GraphSpace L N) :
    formEnergy (graphMap hℓ hK w) = ℓ ^ 2 * formEnergy w := by
  have h : ∀ b : H (L := L) N, ‖(ℓ : ℂ) • dilL hℓ hK N b‖ ^ 2 = ℓ ^ 2 * ‖b‖ ^ 2 := fun b => by
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, LinearIsometry.norm_map]
  change (∑ i, ∑ a, ‖(ℓ : ℂ) • dilL hℓ hK N (w (.grad i a))‖ ^ 2) +
    ‖(ℓ : ℂ) • dilL hℓ hK N (w .pot)‖ ^ 2 = _
  simp only [h, formEnergy, Finset.mul_sum, mul_add]

theorem graphMap_trial (hℓ : 0 < ℓ) (hK : L = ℓ * K) {I : Interaction} {w : GraphSpace L N}
    (hw : w ∈ trialGraphs L I N) : graphMap hℓ hK w ∈ trialGraphs K (I.rescale ℓ) N := by
  set c : ℂ := ((√(ℓ ^ 3) ^ N : ℝ) : ℂ) with hc
  obtain ⟨Ψ, hΨ, h1, h2, h3⟩ := (trialGraphs L I N).smul_mem c hw
  have hq := quasi_conf hℓ hK N
  have hcomp : ∀ j, ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus K))),
      graphMap hℓ hK w j x = fac ℓ j * (c • w) j (conf L ℓ x) := fun j => by
    filter_upwards [Lp.coeFn_smul (fac ℓ j : ℂ) (dilL hℓ hK N (w j)), dilL_coe hℓ hK (w j),
      hq.ae (Lp.coeFn_smul c (w j))] with x a1 a2 a3
    change ((fac ℓ j : ℂ) • dilL hℓ hK N (w j) : H (L := K) N) x = _
    rw [a1, Pi.smul_apply, a2, PiLp.smul_apply, a3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine ⟨fun x => Ψ (conf L ℓ x), isTrial_conf hℓ hK hΨ, ?_, fun i a => ?_, ?_⟩
  · filter_upwards [hcomp .value, hq.ae h1] with x a1 a2
    rw [a1, a2]
    simp [fac]
  · filter_upwards [hcomp (.grad i a), hq.ae (h2 i a)] with x a1 a2
    rw [a1, a2, pderiv_conf hK hΨ.smooth]
    rfl
  · filter_upwards [hcomp .pot, hq.ae h3] with x a1 a2
    rw [a1, a2, energyAt_conf hK, Real.sqrt_mul (sq_nonneg ℓ), Real.sqrt_sq hℓ.le]
    simp only [fac]
    push_cast
    ring

theorem graphMap_mem (hℓ : 0 < ℓ) (hK : L = ℓ * K) {I : Interaction} {w : GraphSpace L N}
    (hw : w ∈ formDomain L I N) : graphMap hℓ hK w ∈ formDomain K (I.rescale ℓ) N := by
  rw [formDomain_eq] at hw ⊢
  exact map_mem_closure (continuous_graphMap hℓ hK) hw fun _ h => graphMap_trial hℓ hK h

/-- The inverse dilation goes back to the original interaction. -/
theorem graphMap_mem' (hℓ : 0 < ℓ) (hK : L = ℓ * K) {I : Interaction} {w : GraphSpace K N}
    (hw : w ∈ formDomain K (I.rescale ℓ) N) :
    graphMap (inv_pos.2 hℓ) (inv_side hℓ hK) w ∈ formDomain L I N := by
  have h := graphMap_mem (inv_pos.2 hℓ) (inv_side hℓ hK) hw
  rwa [rescale_rescale hℓ] at h

theorem isGround_dilL (hℓ : 0 < ℓ) (hK : L = ℓ * K) {I : Interaction} {Φ : H (L := L) N}
    (h : IsGround I Φ) : IsGround (I.rescale ℓ) (dilL hℓ hK N Φ) := by
  obtain ⟨h1, w, hw, rfl, hmin⟩ := h
  refine ⟨by rw [LinearIsometry.norm_map, h1], graphMap hℓ hK w, graphMap_mem hℓ hK hw,
    graphMap_value hℓ hK w, fun w' hw' hn => ?_⟩
  have h2 := hmin _ (graphMap_mem' hℓ hK hw') (by
    rw [graphMap_value, LinearIsometry.norm_map, hn])
  rw [formEnergy_graphMap, inv_pow] at h2
  rw [formEnergy_graphMap]
  calc ℓ ^ 2 * formEnergy w ≤ ℓ ^ 2 * ((ℓ ^ 2)⁻¹ * formEnergy w') := by gcongr
    _ = formEnergy w' := by rw [mul_inv_cancel_left₀ (by positivity)]

theorem isGround_iff (hℓ : 0 < ℓ) (hK : L = ℓ * K) (I : Interaction) (Φ : H (L := L) N) :
    IsGround I Φ ↔ IsGround (I.rescale ℓ) (dilL hℓ hK N Φ) := by
  refine ⟨isGround_dilL hℓ hK, fun h => ?_⟩
  have h1 := isGround_dilL (inv_pos.2 hℓ) (inv_side hℓ hK) h
  rwa [rescale_rescale hℓ, dilL_inv] at h1

theorem positive_dilL (hℓ : 0 < ℓ) (hK : L = ℓ * K) {Φ : H (L := L) N}
    (h : ∀ᵐ x ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus L)),
      0 ≤ (Φ x).re ∧ (Φ x).im = 0) :
    ∀ᵐ x ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus K)),
      0 ≤ (dilL hℓ hK N Φ x).re ∧ (dilL hℓ hK N Φ x).im = 0 := by
  filter_upwards [dilL_coe hℓ hK Φ, (quasi_conf hℓ hK N).ae h] with x h1 h2
  rw [h1, Complex.re_ofReal_mul, Complex.im_ofReal_mul, h2.2, mul_zero]
  exact ⟨mul_nonneg (factor_pos hℓ N).le h2.1, rfl⟩

theorem isPositiveGround_iff (hℓ : 0 < ℓ) (hK : L = ℓ * K) (I : Interaction) (Φ : H (L := L) N) :
    IsPositiveGround I Φ ↔ IsPositiveGround (I.rescale ℓ) (dilL hℓ hK N Φ) := by
  refine and_congr (isGround_iff hℓ hK I Φ) ⟨positive_dilL hℓ hK, fun h => ?_⟩
  have h1 := positive_dilL (inv_pos.2 hℓ) (inv_side hℓ hK) h
  rwa [dilL_inv] at h1

end LandauDrag.Dil
