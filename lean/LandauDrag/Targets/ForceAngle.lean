-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.ForceSine
public import LandauDrag.Targets.Drag

@[expose] public section

/-!
# The kernel `2 sin(T s) / s` in momentum space

Along a meridian of the sphere of radius `r` the weight `k_b S(k) |Û(k)|²` is differentiable in the
polar angle, with a derivative that decays in `r`. Integration by parts against the sine integral
bounds the angular integral uniformly in time, and dominated convergence gives the integral over the
resonance surface.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace LandauDrag.ForceProof

open Drag

/-! ### The Fourier transform along a curve -/

section Curve

variable {U : (Fin 3 → ℝ) → ℝ} {κ κ' : ℝ → Mom}

/-- The derivative of `Û(κ(θ))`. -/
def curveD (U : (Fin 3 → ℝ) → ℝ) (κ κ' : ℝ → Mom) (θ : ℝ) : ℂ :=
  ∫ x : Fin 3 → ℝ, -((∑ a, κ' θ a * x a : ℝ) : ℂ) * Complex.I * phase (κ θ) x * (U x : ℂ)

/-- The first absolute moment of `U`. -/
def moment (U : (Fin 3 → ℝ) → ℝ) : ℝ := ∫ x : Fin 3 → ℝ, (∑ a, |x a|) * |U x|

theorem moment_nonneg (U : (Fin 3 → ℝ) → ℝ) : 0 ≤ moment U :=
  integral_nonneg fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)

theorem integrable_moment (hU : IsTest U) :
    Integrable fun x : Fin 3 → ℝ => (∑ a, |x a|) * |U x| := by
  have h1 : Continuous fun x : Fin 3 → ℝ => (∑ a, |x a|) * |U x| :=
    (by fun_prop : Continuous fun x : Fin 3 → ℝ => ∑ a, |x a|).mul hU.1.continuous.abs
  exact h1.integrable_of_hasCompactSupport hU.2.norm.mul_left

theorem hasDerivAt_phase_curve (hκ : ∀ θ a, HasDerivAt (fun θ => κ θ a) (κ' θ a) θ) (θ : ℝ)
    (x : Fin 3 → ℝ) : HasDerivAt (fun θ => phase (κ θ) x)
      (-((∑ a, κ' θ a * x a : ℝ) : ℂ) * Complex.I * phase (κ θ) x) θ := by
  have h1 : HasDerivAt (fun θ => ∑ a, κ θ a * x a) (∑ a, κ' θ a * x a) θ :=
    HasDerivAt.fun_sum fun a _ => (hκ θ a).mul_const (x a)
  refine ((h1.ofReal_comp.neg.mul_const Complex.I).cexp).congr_deriv ?_
  rw [phase, mul_comm]
  rfl

theorem norm_curve_le {R : ℝ} (hb : ∀ θ a, |κ' θ a| ≤ R) (θ : ℝ) (x : Fin 3 → ℝ) :
    ‖-((∑ a, κ' θ a * x a : ℝ) : ℂ) * Complex.I * phase (κ θ) x * (U x : ℂ)‖ ≤
      R * ((∑ a, |x a|) * |U x|) := by
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, norm_phase, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb θ a) (abs_nonneg _)

theorem continuous_curve_integrand (hU : IsTest U) (k l : Mom) : Continuous fun x : Fin 3 → ℝ =>
    -((∑ a, l a * x a : ℝ) : ℂ) * Complex.I * phase k x * (U x : ℂ) := by
  have h1 : Continuous (phase k) :=
    continuous_phase.comp (by fun_prop : Continuous fun x : Fin 3 → ℝ => (k, x))
  have h2 := hU.1.continuous
  fun_prop

theorem hasDerivAt_fourier_curve (hU : IsTest U)
    (hκ : ∀ θ a, HasDerivAt (fun θ => κ θ a) (κ' θ a) θ) {R : ℝ} (hb : ∀ θ a, |κ' θ a| ≤ R) (θ : ℝ) :
    HasDerivAt (fun θ => fourier U (κ θ)) (curveD U κ κ' θ) θ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Fin 3 → ℝ)))
    (F := fun θ x => phase (κ θ) x * (U x : ℂ))
    (F' := fun θ x => -((∑ a, κ' θ a * x a : ℝ) : ℂ) * Complex.I * phase (κ θ) x * (U x : ℂ))
    (bound := fun x => R * ((∑ a, |x a|) * |U x|)) (s := Set.univ) univ_mem
    (Eventually.of_forall fun θ => (integrable_phase_mul hU.1.continuous hU.2 _).aestronglyMeasurable)
    (integrable_phase_mul hU.1.continuous hU.2 _)
    (continuous_curve_integrand hU _ _).aestronglyMeasurable
    (Eventually.of_forall fun x θ _ => norm_curve_le hb θ x) ((integrable_moment hU).const_mul R)
    (Eventually.of_forall fun x θ _ => (hasDerivAt_phase_curve hκ θ x).mul_const _)).2

theorem norm_curveD_le (hU : IsTest U) {R : ℝ} (hb : ∀ θ a, |κ' θ a| ≤ R) (θ : ℝ) :
    ‖curveD U κ κ' θ‖ ≤ R * moment U := by
  rw [moment, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_moment hU).const_mul R)
    (Eventually.of_forall fun x => norm_curve_le hb θ x)

theorem continuous_curveD (hU : IsTest U) (hκ : Continuous κ) (hκ' : Continuous κ') {R : ℝ}
    (hb : ∀ θ a, |κ' θ a| ≤ R) : Continuous (curveD U κ κ') := by
  refine continuous_of_dominated (bound := fun x => R * ((∑ a, |x a|) * |U x|))
    (fun θ => (continuous_curve_integrand hU _ _).aestronglyMeasurable)
    (fun θ => Eventually.of_forall fun x => norm_curve_le hb θ x)
    ((integrable_moment hU).const_mul R) (Eventually.of_forall fun x => ?_)
  have h1 : Continuous fun θ => phase (κ θ) x :=
    continuous_phase.comp (hκ.prodMk continuous_const)
  have h2 : ∀ a, Continuous fun θ => κ' θ a := fun a => (continuous_apply a).comp hκ'
  fun_prop

end Curve

/-! ### Meridians -/

section Frame

variable {v e₁ e₂ : Fin 3 → ℝ}

/-- The meridian of azimuth `φ` on the sphere of radius `r`. -/
def arc (v e₁ e₂ : Fin 3 → ℝ) (r φ θ : ℝ) : Mom := fun b =>
  r * (Real.cos θ * (v b / eucl v) + Real.sin θ * (Real.cos φ * e₁ b + Real.sin φ * e₂ b))

/-- The derivative of the meridian in the polar angle. -/
def arcD (v e₁ e₂ : Fin 3 → ℝ) (r φ θ : ℝ) : Mom := fun b =>
  r * (-Real.sin θ * (v b / eucl v) + Real.cos θ * (Real.cos φ * e₁ b + Real.sin φ * e₂ b))

theorem arc_eq (r φ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    arc v e₁ e₂ r φ θ = sph v e₁ e₂ ((r, φ), Real.cos θ) := by
  funext b
  simp only [arc, sph, direction]
  rw [← Real.sin_eq_sqrt_one_sub_cos_sq hθ.1 hθ.2]

theorem hasDerivAt_arc (r φ θ : ℝ) (b : Fin 3) :
    HasDerivAt (fun θ => arc v e₁ e₂ r φ θ b) (arcD v e₁ e₂ r φ θ b) θ :=
  (((Real.hasDerivAt_cos θ).mul_const _).add ((Real.hasDerivAt_sin θ).mul_const _)).const_mul r

theorem continuous_arc (r φ : ℝ) : Continuous (arc v e₁ e₂ r φ) := by unfold arc; fun_prop

theorem continuous_arcD (r φ : ℝ) : Continuous (arcD v e₁ e₂ r φ) := by unfold arcD; fun_prop

theorem abs_arcD_le (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {r : ℝ} (hr : 0 ≤ r) (φ θ : ℝ)
    (b : Fin 3) : |arcD v e₁ e₂ r φ θ b| ≤ 3 * r := by
  have h1 : |v b / eucl v| ≤ 1 := by
    rw [abs_div, abs_of_pos h0, div_le_one h0]; exact abs_coord_le_eucl v b
  have h2 : |e₁ b| ≤ 1 := hv.one ▸ abs_coord_le_eucl e₁ b
  have h3 : |e₂ b| ≤ 1 := hv.two ▸ abs_coord_le_eucl e₂ b
  have hm : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |x * y| ≤ 1 := fun hx hy => by
    rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  have h4 : |-Real.sin θ * (v b / eucl v)| ≤ 1 :=
    hm (by rw [abs_neg]; exact Real.abs_sin_le_one θ) h1
  have h5 : |Real.cos θ * (Real.cos φ * e₁ b + Real.sin φ * e₂ b)| ≤ 2 := by
    rw [mul_add]
    refine (abs_add_le _ _).trans ?_
    have h6 := hm (Real.abs_cos_le_one θ) (hm (Real.abs_cos_le_one φ) h2)
    have h7 := hm (Real.abs_cos_le_one θ) (hm (Real.abs_sin_le_one φ) h3)
    linarith
  rw [arcD, abs_mul, abs_of_nonneg hr, mul_comm]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hr
  linarith

/-- The weight is differentiable along meridians, with a derivative that decays in the radius. -/
def IsAngular (v e₁ e₂ : Fin 3 → ℝ) (G : Mom → ℝ) (D : ℝ) : Prop :=
  ∀ r φ, 0 < r → ∃ g g' : ℝ → ℝ, (∀ θ, HasDerivAt g (g' θ) θ) ∧ Continuous g' ∧
    (∀ θ ∈ Set.Icc 0 Real.pi, g θ = G (sph v e₁ e₂ ((r, φ), Real.cos θ))) ∧
    ∀ θ ∈ Set.Icc 0 Real.pi, |g' θ| ≤ D * r / (1 + r) ^ 5

theorem isAngular_forceWeight {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (hv : IsFrame v e₁ e₂)
    (h0 : 0 < eucl v) (b : Fin 3) : ∃ D, 0 ≤ D ∧ IsAngular v e₁ e₂ (forceWeight U b) D := by
  obtain ⟨C, hC, hdec⟩ := drive_decay (isDrive_const hU) 0 6
  have hM := moment_nonneg U
  refine ⟨3 * C ^ 2 + 6 * C * moment U, by positivity, fun r φ hr => ?_⟩
  set κ := arc v e₁ e₂ r φ with hκ
  set κ' := arcD v e₁ e₂ r φ with hκ'
  have hd : ∀ θ a, HasDerivAt (fun θ => κ θ a) (κ' θ a) θ := fun θ a => hasDerivAt_arc r φ θ a
  have hb : ∀ θ a, |κ' θ a| ≤ 3 * r := fun θ a => abs_arcD_le hv h0 hr.le φ θ a
  have hB := speedB_pos r
  have hF := fun θ => hasDerivAt_fourier_curve hU hd hb θ
  have cκ : Continuous κ := continuous_arc r φ
  have cκ' : Continuous κ' := continuous_arcD r φ
  have cF : Continuous fun θ => fourier U (κ θ) := (continuous_fourier hU).comp cκ
  have cD := continuous_curveD hU cκ cκ' hb
  refine ⟨fun θ => κ θ b * (r / speedB r) * ‖fourier U (κ θ)‖ ^ 2,
    fun θ => κ' θ b * (r / speedB r) * ‖fourier U (κ θ)‖ ^ 2 +
      κ θ b * (r / speedB r) * (2 * ⟪fourier U (κ θ), curveD U κ κ' θ⟫_ℝ), fun θ => ?_, ?_,
    fun θ hθ => ?_, fun θ hθ => ?_⟩
  · exact ((hd θ b).mul_const _).mul (hF θ).norm_sq
  · have h1 : Continuous fun θ => κ θ b := (continuous_apply b).comp cκ
    have h2 : Continuous fun θ => κ' θ b := (continuous_apply b).comp cκ'
    exact ((h2.mul continuous_const).mul (cF.norm.pow 2)).add
      ((h1.mul continuous_const).mul (continuous_const.mul (cF.inner cD)))
  · have h1 : eucl (κ θ) = r := by
      rw [hκ, arc_eq r φ hθ]
      exact eucl_sph hv h0 hr.le ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    simp only
    rw [← arc_eq r φ hθ, forceWeight, struct_eq, ← hκ, h1]
  · have h1 : eucl (κ θ) = r := by
      rw [hκ, arc_eq r φ hθ]
      exact eucl_sph hv h0 hr.le ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have h2 : |r / speedB r| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact (div_le_one hB).2 (le_speedB r)
    have h3 : |κ θ b| ≤ r := h1 ▸ abs_coord_le_eucl (κ θ) b
    have h4 : ‖fourier U (κ θ)‖ ≤ C / (1 + r) ^ 6 := by
      have h5 := hdec 0 (Set.left_mem_Icc.2 le_rfl) (κ θ)
      rw [h1] at h5
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact h5
    have h5 : ‖curveD U κ κ' θ‖ ≤ 3 * r * moment U := norm_curveD_le hU hb θ
    have h6 : |⟪fourier U (κ θ), curveD U κ κ' θ⟫_ℝ| ≤ C / (1 + r) ^ 6 * (3 * r * moment U) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul h4 h5 (norm_nonneg _) (by positivity))
    have h7 : (1 : ℝ) ≤ (1 + r) ^ 7 := one_le_pow₀ (by linarith)
    have a1 : |κ' θ b * (r / speedB r) * ‖fourier U (κ θ)‖ ^ 2| ≤
        3 * C ^ 2 * r / (1 + r) ^ 5 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖fourier U (κ θ)‖)]
      calc |κ' θ b| * |r / speedB r| * ‖fourier U (κ θ)‖ ^ 2
          ≤ 3 * r * 1 * (C / (1 + r) ^ 6) ^ 2 := by
            gcongr
            exact hb θ b
        _ = 3 * C ^ 2 * r / (1 + r) ^ 5 * (1 / (1 + r) ^ 7) := by field_simp
        _ ≤ 3 * C ^ 2 * r / (1 + r) ^ 5 * 1 := by
            gcongr
            exact (div_le_one (by positivity)).2 h7
        _ = _ := mul_one _
    have a2 : |κ θ b * (r / speedB r) * (2 * ⟪fourier U (κ θ), curveD U κ κ' θ⟫_ℝ)| ≤
        6 * C * moment U * r / (1 + r) ^ 5 := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      calc |κ θ b| * |r / speedB r| * (2 * |⟪fourier U (κ θ), curveD U κ κ' θ⟫_ℝ|)
          ≤ r * 1 * (2 * (C / (1 + r) ^ 6 * (3 * r * moment U))) := by gcongr
        _ = 6 * C * moment U * r / (1 + r) ^ 5 * (r / (1 + r)) := by field_simp; ring
        _ ≤ 6 * C * moment U * r / (1 + r) ^ 5 * 1 := by
            gcongr
            exact (div_le_one (by positivity)).2 (by linarith)
        _ = _ := mul_one _
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
    ring

/-! ### The integral over the cosine of the polar angle -/

/-- The kernel `2 sin(T s) / s`, written with a continuous function. -/
def ker (T s : ℝ) : ℝ := 2 * T * Real.sinc (T * s)

theorem continuous_ker (T : ℝ) : Continuous (ker T) := by unfold ker; fun_prop

theorem abs_ker_le (T s : ℝ) : |ker T s| ≤ 2 * |T| := by
  rw [ker, abs_mul, abs_mul, abs_two]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)

/-- The substitution `z = cos θ`. -/
theorem inner_eq (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {G : Mom → ℝ} (hGc : Continuous G)
    {r φ : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ∀ θ ∈ Set.Icc 0 Real.pi, g θ = G (sph v e₁ e₂ ((r, φ), Real.cos θ))) (T : ℝ) :
    ∫ z, G (sph v e₁ e₂ ((r, φ), z)) * ker T (detune v (sph v e₁ e₂ ((r, φ), z))) ∂Drag.cosine =
      ∫ θ in (0 : ℝ)..Real.pi, g θ *
        (2 * T * Real.sinc (T * (r * speedB r - r * eucl v * Real.cos θ)) * Real.sin θ) := by
  set H : ℝ → ℝ := fun z =>
    G (sph v e₁ e₂ ((r, φ), z)) * ker T (r * speedB r - r * eucl v * z) with hH
  have cH : Continuous H := (hGc.comp ((continuous_sph v e₁ e₂).comp (by fun_prop))).mul
    ((continuous_ker T).comp (by fun_prop))
  have h1 : ∫ z, G (sph v e₁ e₂ ((r, φ), z)) * ker T (detune v (sph v e₁ e₂ ((r, φ), z))) ∂Drag.cosine =
      ∫ z in (-1 : ℝ)..1, H z := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, Drag.cosine]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
    simp only [hH]
    rw [detune_sph hv h0 hr.le (Set.Ioo_subset_Icc_self hz)]
  have h2 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi) (f := Real.cos)
    (f' := fun θ => -Real.sin θ) (g := H) (fun θ _ => Real.hasDerivAt_cos θ)
    (Continuous.continuousOn (by fun_prop)) cH
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at h2
  have h3 := neg_eq_iff_eq_neg.2 h2
  rw [h1, ← h3, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  simp only [Function.comp, hH, ker]
  rw [hg θ hθ]
  ring

/-- The bound for the inner integral, uniform in the time. -/
theorem sine_inner_bound (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {G : Mom → ℝ}
    (hGc : Continuous G) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hG : ∀ k, |G k| ≤ C * eucl k / (1 + eucl k) ^ 5) (hA : IsAngular v e₁ e₂ G D) (T : ℝ) {r : ℝ}
    (hr : 0 < r) (φ : ℝ) :
    ‖∫ z, G (sph v e₁ e₂ ((r, φ), z)) * ker T (detune v (sph v e₁ e₂ ((r, φ), z))) ∂Drag.cosine‖ ≤
      2 / eucl v * ((1 + Real.pi / 2) * (2 + Real.pi) * (C + D)) * (1 / (1 + r) ^ 4) := by
  obtain ⟨g, g', h1, h2, h3, h4⟩ := hA r φ hr
  have hpi := Real.pi_pos
  rw [inner_eq hv h0 hGc hr h3, Real.norm_eq_abs]
  refine (angular_bound h1 h2 (a := (C + D) * r / (1 + r) ^ 5) (mul_pos hr h0) (fun θ hθ => ?_)
    (fun θ hθ => (h4 θ hθ).trans ?_) T).trans ?_
  · rw [h3 θ hθ]
    refine (hG _).trans ?_
    rw [eucl_sph hv h0 hr.le ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩]
    gcongr
    linarith
  · gcongr
    linarith
  · have h5 : (1 + r) ^ 4 ≤ (1 + r) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 2 / (r * eucl v) * ((1 + Real.pi / 2) * (2 + Real.pi) * ((C + D) * r / (1 + r) ^ 5))
        = 2 / eucl v * ((1 + Real.pi / 2) * (2 + Real.pi) * (C + D)) * (1 / (1 + r) ^ 5) := by
          field_simp
      _ ≤ _ := by gcongr

/-- The limit of the inner integral. -/
theorem sine_inner_tendsto (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {G : Mom → ℝ}
    (hGc : Continuous G) {D : ℝ} (hA : IsAngular v e₁ e₂ G D) {r : ℝ} (hr : 0 < r)
    (hne : speedB r / eucl v ≠ 1) (φ : ℝ) :
    Tendsto (fun T => ∫ z, G (sph v e₁ e₂ ((r, φ), z)) *
      ker T (detune v (sph v e₁ e₂ ((r, φ), z))) ∂Drag.cosine) atTop
      (𝓝 (peakLimit v e₁ e₂ G (r, φ))) := by
  obtain ⟨g, g', h1, h2, h3, -⟩ := hA r φ hr
  simp_rw [inner_eq hv h0 hGc hr h3]
  have hB := speedB_pos r
  have hru : 0 < r * eucl v := mul_pos hr h0
  rcases lt_or_gt_of_ne hne with h | h
  · have h5 : speedB r < eucl v := (div_lt_one h0).1 h
    have h6 : speedB r / eucl v ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [div_pos hB h0], h⟩
    have h7 := angular_resonance h1 h2 hru (A := r * speedB r)
      (by linarith [mul_pos hr hB]) (mul_lt_mul_of_pos_left h5 hr)
    rw [mul_div_mul_left _ _ hr.ne', h3 _ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,
      Real.cos_arccos h6.1.le h6.2.le] at h7
    rw [peakLimit, Set.indicator_of_mem h6]
    exact h7
  · rw [peakLimit_eq_zero h0 G ((one_lt_div h0).1 h).le]
    exact angular_zero h1 h2 hru (mul_lt_mul_of_pos_left ((one_lt_div h0).1 h) hr)

/-! ### Dominated convergence in the radius and the azimuth -/

theorem integrable_ker_weight {G : Mom → ℝ} (hGc : Continuous G) {C : ℝ}
    (hG : ∀ k, |G k| ≤ C / (1 + eucl k) ^ 4) (T : ℝ) (v : Fin 3 → ℝ) :
    Integrable fun k => G k * ker T (detune v k) := by
  refine (integrable_decay_mom.const_mul (C * (2 * |T|))).mono'
    (hGc.mul ((continuous_ker T).comp (continuous_detune v))).aestronglyMeasurable
    (Eventually.of_forall fun k => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |G k| * |ker T (detune v k)| ≤ C / (1 + eucl k) ^ 4 * (2 * |T|) :=
        mul_le_mul (hG k) (abs_ker_le _ _) (abs_nonneg _) ((abs_nonneg _).trans (hG k))
    _ = _ := by ring

/-- **The long-time limit of the kernel `2 sin(T s) / s`** is the integral over the resonance
surface. -/
theorem tendsto_sine_peak (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {G : Mom → ℝ}
    (hGc : Continuous G) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hG : ∀ k, |G k| ≤ C * eucl k / (1 + eucl k) ^ 5) (hA : IsAngular v e₁ e₂ G D) :
    Tendsto (fun T => ∫ k, G k * ker T (detune v k)) atTop
      (𝓝 (∫ p, peakLimit v e₁ e₂ G p ∂radial.prod azimuth)) := by
  have hG4 : ∀ k, |G k| ≤ C / (1 + eucl k) ^ 4 := fun k => by
    refine (hG k).trans ?_
    have h := eucl_nonneg k
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (1 + eucl k) 4]
    have h1 : 0 ≤ C * (1 + eucl k) ^ 4 := by positivity
    nlinarith
  have hi := fun T => integrable_ker_weight hGc hG4 T v
  simp_rw [fun T => integral_sph hv h0 (hi T)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => 2 / eucl v * ((1 + Real.pi / 2) * (2 + Real.pi) * (C + D)) * (1 / (1 + p.1) ^ 4))
    ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun T =>
      (integrable_sph hv h0 (hi T)).integral_prod_left.aestronglyMeasurable
  · refine Eventually.of_forall fun T => ?_
    filter_upwards [ae_fst ae_radial] with p hp
    exact sine_inner_bound hv h0 hGc hC hD hG hA T hp p.2
  · exact (integrable_decay_radial.comp_fst azimuth).const_mul _
  · filter_upwards [ae_fst ae_radial, ae_fst (ae_radial_ne √(eucl v ^ 2 - soundSpeed ^ 2))]
      with p hp hp2
    refine sine_inner_tendsto hv h0 hGc hA hp (fun h => hp2 ?_) p.2
    rw [div_eq_one_iff_eq h0.ne'] at h
    rw [← h, speedB_sq, add_sub_cancel_right, Real.sqrt_sq hp.le]

/-- The drag force as the integral over the resonance surface. -/
theorem dragForce_eq {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (hv : IsFrame v e₁ e₂)
    (h0 : 0 < eucl v) (b : Fin 3) :
    dragForce U v e₁ e₂ b =
      norm3 * ∫ p, peakLimit v e₁ e₂ (forceWeight U b) p ∂radial.prod azimuth := by
  obtain ⟨C, hC, h⟩ := forceWeight_bound hU b
  refine tendsto_nhds_unique (tendsto_force hU hv b) ?_
  refine ((tendsto_peak hv h0 (continuous_forceWeight hU b) (peak_bound hC h)).const_mul
    norm3).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [mean_momentum hU v hT, mul_div_assoc]

/-- The force weight against the kernel tends to the drag force, for a moving profile. -/
theorem tendsto_forceWeight {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (hv : IsFrame v e₁ e₂)
    (h0 : 0 < eucl v) (b : Fin 3) :
    Tendsto (fun T => norm3 * ∫ k, forceWeight U b k * ker T (detune v k)) atTop
      (𝓝 (dragForce U v e₁ e₂ b)) := by
  obtain ⟨C, hC, h⟩ := forceWeight_bound hU b
  obtain ⟨D, hD, hA⟩ := isAngular_forceWeight hU hv h0 b
  rw [dragForce_eq hU hv h0]
  exact (tendsto_sine_peak hv h0 (continuous_forceWeight hU b) hC hD (peak_bound hC h) hA).const_mul
    norm3

end Frame

/-! ### The profile at rest -/

theorem eucl_neg (k : Mom) : eucl (-k) = eucl k := by simp [eucl]

theorem norm_fourier_neg (U : (Fin 3 → ℝ) → ℝ) (k : Mom) : ‖fourier U (-k)‖ = ‖fourier U k‖ := by
  have h : fourier U (-k) = (starRingEnd ℂ) (fourier U k) := by
    rw [fourier_eq, fourier_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [phase, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg, neg_neg, mul_neg]
  rw [h, RCLike.norm_conj]

/-- At rest the weight is odd in the momentum. -/
theorem integral_rest (U : (Fin 3 → ℝ) → ℝ) (b : Fin 3) (T : ℝ) :
    ∫ k, forceWeight U b k * ker T (detune 0 k) = 0 := by
  have h1 := integral_neg_eq_self (fun k => forceWeight U b k * ker T (detune 0 k))
    (volume : Measure Mom)
  have h2 : ∀ k : Mom, forceWeight U b (-k) * ker T (detune 0 (-k)) =
      -(forceWeight U b k * ker T (detune 0 k)) := fun k => by
    have h3 : detune 0 (-k) = detune 0 k := by simp [detune, dot, disp_eq, eucl_neg]
    rw [h3, forceWeight, forceWeight, struct_eq, struct_eq, eucl_neg, norm_fourier_neg,
      Pi.neg_apply]
    ring
  simp_rw [h2] at h1
  rw [integral_neg] at h1
  linarith

end LandauDrag.ForceProof
