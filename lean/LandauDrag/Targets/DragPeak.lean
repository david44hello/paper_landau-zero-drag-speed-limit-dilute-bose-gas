-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DragKernel

@[expose] public section

/-!
# The long-time rate of a weighted integral of the kernel

For a continuous weight `G` with decay, `T⁻¹ ∫ G(k) 2(1 - cos(T s))/s² dk` with
`s = E(k) - v·k` converges to the integral of `G` over the resonance surface `s = 0`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LandauDrag.Drag

/-- The detuning `E(k) - v·k`. -/
def detune (v : Fin 3 → ℝ) (k : Mom) : ℝ := disp k - dot v k

theorem continuous_dot (v : Fin 3 → ℝ) : Continuous (dot v) := by unfold dot; fun_prop

theorem continuous_detune (v : Fin 3 → ℝ) : Continuous (detune v) :=
  continuous_disp.sub (continuous_dot v)

theorem measurable_kern_detune (T : ℝ) (v : Fin 3 → ℝ) :
    Measurable fun k => kern T (detune v k) :=
  (measurable_kern T).comp (continuous_detune v).measurable

/-! ### The spherical measure -/

theorem ae_radial : ∀ᵐ r ∂radial, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem ae_radial_ne (r₀ : ℝ) : ∀ᵐ r ∂radial, r ≠ r₀ := by
  refine (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae ?_)
  exact compl_mem_ae_iff.2 (measure_singleton r₀)

theorem ae_cosine : ∀ᵐ z ∂cosine, z ∈ Set.Ioo (-1 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo

theorem ae_fst {P : ℝ → Prop} (h : ∀ᵐ r ∂radial, P r) : ∀ᵐ p ∂radial.prod azimuth, P p.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

theorem integral_radial (g : ℝ → ℝ) :
    ∫ r, g r ∂radial = ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * g r := by
  rw [radial, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

theorem integrable_radial_iff {g : ℝ → ℝ} :
    Integrable g radial ↔ IntegrableOn (fun r => r ^ 2 * g r) (Set.Ioi 0) := by
  rw [radial, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  rfl

theorem integrableOn_decay : IntegrableOn (fun r : ℝ => 1 / (1 + r) ^ 2) (Set.Ioi 0) := by
  have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)).integrableOn
    (s := Set.Ioi 0)
  refine h.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  simp only
  rw [Real.norm_of_nonneg hr.le, Real.rpow_neg (by positivity), Real.rpow_two, one_div]

theorem integrable_decay_radial : Integrable (fun r => 1 / (1 + r) ^ 4) radial := by
  rw [integrable_radial_iff]
  refine integrableOn_decay.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) => ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_one_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [pow_pos (by linarith : 0 < 1 + r) 2, pow_le_pow_left₀ hr.le (by linarith : r ≤ 1 + r) 2]

theorem integrable_decay_mom : Integrable fun k : Mom => 1 / (1 + eucl k) ^ 4 := by
  have h := integrable_one_add_norm (E := Mom) (μ := volume) (r := 4) (by simp; norm_num)
  refine h.mono' ?_ (Eventually.of_forall fun k => ?_)
  · refine Continuous.aestronglyMeasurable (continuous_const.div₀ ?_ fun k => ?_)
    · exact (continuous_const.add continuous_eucl).pow 4
    · have := eucl_nonneg k; positivity
  · have h0 := eucl_nonneg k
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), one_div]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    gcongr
    exact norm_le_eucl k

/-! ### Values on the sphere of radius `r` -/

section Frame

variable {v e₁ e₂ : Fin 3 → ℝ}

theorem eucl_sph (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {r φ z : ℝ} (hr : 0 ≤ r)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) : eucl (sph v e₁ e₂ ((r, φ), z)) = r := by
  unfold sph
  rw [eucl_smul hr, eucl_direction hv h0 (by nlinarith [hz.1, hz.2]), mul_one]

theorem dot_sph (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) (r φ z : ℝ) :
    dot v (sph v e₁ e₂ ((r, φ), z)) = r * (eucl v * z) := by
  rw [← dot_direction hv h0 z φ]
  simp only [dot, sph, Fin.sum_univ_three]
  ring

theorem detune_sph (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {r φ z : ℝ} (hr : 0 ≤ r)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    detune v (sph v e₁ e₂ ((r, φ), z)) = r * speedB r - r * eucl v * z := by
  rw [detune, disp_eq, dot_sph hv h0, eucl_sph hv h0 hr hz]
  ring

theorem integrable_sph (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {F : Mom → ℝ}
    (hF : Integrable F) :
    Integrable (fun p => F (sph v e₁ e₂ p)) ((radial.prod azimuth).prod cosine) :=
  ((map_sph hv h0).integrable_comp hF.aestronglyMeasurable).2 hF

theorem integral_sph (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {F : Mom → ℝ} (hF : Integrable F) :
    ∫ k, F k = ∫ p, (∫ z, F (sph v e₁ e₂ (p, z)) ∂cosine) ∂radial.prod azimuth := by
  have h1 := (map_sph hv h0).map_eq
  rw [← integral_prod _ (integrable_sph hv h0 hF), ← integral_map
    (continuous_sph v e₁ e₂).measurable.aemeasurable (by rw [h1]; exact hF.aestronglyMeasurable),
    h1]

/-! ### The peak -/

/-- The limit of the inner integral over the cosine of the polar angle. -/
def peakLimit (v e₁ e₂ : Fin 3 → ℝ) (G : Mom → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * Real.pi / (p.1 * eucl v) *
    (Set.Ioo (-1 : ℝ) 1).indicator (fun z => G (sph v e₁ e₂ (p, z))) (speedB p.1 / eucl v)

theorem integrable_weight {G : Mom → ℝ} (hGm : Measurable G) {C : ℝ}
    (hG : ∀ k, |G k| ≤ C / (1 + eucl k) ^ 4) (T : ℝ) (v : Fin 3 → ℝ) :
    Integrable fun k => G k * kern T (detune v k) := by
  refine (integrable_decay_mom.const_mul (C * T ^ 2)).mono'
    (hGm.mul (measurable_kern_detune T v)).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (kern_nonneg _ _)]
  calc |G k| * kern T (detune v k) ≤ C / (1 + eucl k) ^ 4 * T ^ 2 :=
        mul_le_mul (hG k) (kern_le_sq _ _) (kern_nonneg _ _) ((abs_nonneg _).trans (hG k))
    _ = C * T ^ 2 * (1 / (1 + eucl k) ^ 4) := by ring

/-- The bound for the inner integral. -/
theorem inner_bound (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {G : Mom → ℝ} {C : ℝ}
    (hG : ∀ k, |G k| ≤ C * eucl k / (1 + eucl k) ^ 5) {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (φ : ℝ) :
    ‖(∫ z, G (sph v e₁ e₂ ((r, φ), z)) * kern T (detune v (sph v e₁ e₂ ((r, φ), z))) ∂cosine) / T‖
      ≤ 2 * Real.pi * C / eucl v * (1 / (1 + r) ^ 4) := by
  have hru : 0 < r * eucl v := mul_pos hr h0
  obtain ⟨h1, h2⟩ := integral_kern_line hT hru (r * speedB r)
  have hC : 0 ≤ C * r / (1 + r) ^ 5 := by
    have := hG (sph v e₁ e₂ ((r, φ), 0))
    rw [eucl_sph hv h0 hr.le (by simp)] at this
    exact (abs_nonneg _).trans this
  have h3 : ‖∫ z, G (sph v e₁ e₂ ((r, φ), z)) * kern T (detune v (sph v e₁ e₂ ((r, φ), z)))
      ∂cosine‖ ≤ ∫ z, C * r / (1 + r) ^ 5 * kern T (r * speedB r - r * eucl v * z) ∂cosine := by
    refine norm_integral_le_of_norm_le (h1.integrableOn.const_mul _) ?_
    filter_upwards [ae_cosine] with z hz
    have hz' := Set.Ioo_subset_Icc_self hz
    rw [detune_sph hv h0 hr.le hz', norm_mul, Real.norm_of_nonneg (kern_nonneg _ _),
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (kern_nonneg _ _)
    have := hG (sph v e₁ e₂ ((r, φ), z))
    rwa [eucl_sph hv h0 hr.le hz'] at this
  have h4 : ∫ z, C * r / (1 + r) ^ 5 * kern T (r * speedB r - r * eucl v * z) ∂cosine ≤
      C * r / (1 + r) ^ 5 * (2 * Real.pi * T / (r * eucl v)) := by
    rw [integral_const_mul, ← h2]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral h1
      (Eventually.of_forall fun z => kern_nonneg _ _)) hC
  have hC' : 0 ≤ C := by
    by_contra hn
    have : C * r / (1 + r) ^ 5 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.1 hn) hr) (by positivity)
    linarith
  rw [norm_div, Real.norm_of_nonneg hT.le, div_le_iff₀ hT]
  refine (h3.trans h4).trans ?_
  have h5 : C * r / (1 + r) ^ 5 * (2 * Real.pi * T / (r * eucl v)) =
      2 * Real.pi * C / eucl v * (1 / (1 + r) ^ 5) * T := by
    field_simp
  rw [h5]
  have h6 : (1 + r) ^ 4 ≤ (1 + r) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  gcongr

theorem inner_tendsto (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {G : Mom → ℝ} (hGc : Continuous G)
    {r : ℝ} (hr : 0 < r) (hne : speedB r / eucl v ≠ 1) (φ : ℝ) :
    Tendsto (fun T => (∫ z, G (sph v e₁ e₂ ((r, φ), z)) *
      kern T (detune v (sph v e₁ e₂ ((r, φ), z))) ∂cosine) / T) atTop
      (𝓝 (peakLimit v e₁ e₂ G (r, φ))) := by
  have hc : Continuous fun z => G (sph v e₁ e₂ ((r, φ), z)) :=
    hGc.comp ((continuous_sph v e₁ e₂).comp (by fun_prop))
  have hi : Integrable ((Set.Ioo (-1 : ℝ) 1).indicator fun z => G (sph v e₁ e₂ ((r, φ), z))) :=
    (integrable_indicator_iff measurableSet_Ioo).2
      ((hc.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
  have hpos : 0 < speedB r / eucl v := div_pos (speedB_pos r) h0
  have hct : ContinuousAt ((Set.Ioo (-1 : ℝ) 1).indicator fun z => G (sph v e₁ e₂ ((r, φ), z)))
      (speedB r / eucl v) := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine hc.continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds (by linarith : -1 < speedB r / eucl v) h] with z hz
      rw [Set.indicator_of_mem hz]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds h] with z (hz : 1 < z)
      rw [Set.indicator_of_notMem fun h' => absurd h'.2 (not_lt.2 hz.le)]
  have h1 := tendsto_kern_line (mul_pos hr h0) (speedB r / eucl v) hi hct
  refine h1.congr fun T => ?_
  congr 1
  rw [cosine, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  by_cases hz : z ∈ Set.Ioo (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
      detune_sph hv h0 hr.le (Set.Ioo_subset_Icc_self hz)]
    congr 2
    field_simp
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_mul]

theorem tendsto_peak (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {G : Mom → ℝ} (hGc : Continuous G)
    {C : ℝ} (hG : ∀ k, |G k| ≤ C * eucl k / (1 + eucl k) ^ 5) :
    Tendsto (fun T => (∫ k, G k * kern T (detune v k)) / T) atTop
      (𝓝 (∫ p, peakLimit v e₁ e₂ G p ∂radial.prod azimuth)) := by
  have hC : 0 ≤ C := by
    have h1 := hG (sph v e₁ e₂ ((1, 0), 0))
    rw [eucl_sph hv h0 zero_le_one (by simp)] at h1
    by_contra hn
    have : C * 1 / (1 + 1) ^ 5 < 0 := by linarith [not_le.1 hn]
    linarith [abs_nonneg (G (sph v e₁ e₂ ((1, 0), 0)))]
  have hG4 : ∀ k, |G k| ≤ C / (1 + eucl k) ^ 4 := fun k => by
    refine (hG k).trans ?_
    have h := eucl_nonneg k
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (1 + eucl k) 4]
    have h1 : 0 ≤ C * (1 + eucl k) ^ 4 := by positivity
    nlinarith
  have hi := fun T => integrable_weight hGc.measurable hG4 T v
  have h1 : ∀ T, (∫ k, G k * kern T (detune v k)) / T = ∫ p, (∫ z, G (sph v e₁ e₂ (p, z)) *
      kern T (detune v (sph v e₁ e₂ (p, z))) ∂cosine) / T ∂radial.prod azimuth := fun T => by
    rw [integral_sph hv h0 (hi T), integral_div]
  simp_rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => 2 * Real.pi * C / eucl v * (1 / (1 + p.1) ^ 4)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun T => ?_
    exact ((integrable_sph hv h0 (hi T)).integral_prod_left.div_const T).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with T hT
    filter_upwards [ae_fst ae_radial] with p hp
    exact inner_bound hv h0 hG hT hp p.2
  · exact (integrable_decay_radial.comp_fst azimuth).const_mul _
  · filter_upwards [ae_fst ae_radial, ae_fst (ae_radial_ne √(eucl v ^ 2 - soundSpeed ^ 2))]
      with p hp hp2
    refine inner_tendsto hv h0 hGc hp (fun h => hp2 ?_) p.2
    rw [div_eq_one_iff_eq h0.ne'] at h
    rw [← h, speedB_sq, add_sub_cancel_right, Real.sqrt_sq hp.le]

/-! ### The value of the limit -/

theorem peakLimit_eq_zero (h0 : 0 < eucl v) (G : Mom → ℝ) {p : ℝ × ℝ}
    (h : eucl v ≤ speedB p.1) : peakLimit v e₁ e₂ G p = 0 := by
  rw [peakLimit, Set.indicator_of_notMem, mul_zero]
  exact fun h' => absurd h'.2 (not_lt.2 ((one_le_div h0).2 h))

theorem integral_peakLimit_subsonic (h0 : 0 < eucl v) (hc : eucl v ≤ soundSpeed) (G : Mom → ℝ) :
    ∫ p, peakLimit v e₁ e₂ G p ∂radial.prod azimuth = 0 := by
  simp_rw [peakLimit_eq_zero h0 G (hc.trans (soundSpeed_le_speedB _))]
  exact integral_zero _ _

theorem speedB_lt_iff {u r : ℝ} (hc : soundSpeed < u) (hr : 0 < r) :
    speedB r < u ↔ r < √(u ^ 2 - soundSpeed ^ 2) := by
  have h0 := soundSpeed_pos
  rw [speedB, Real.sqrt_lt' (h0.trans hc), Real.lt_sqrt hr.le]
  constructor <;> intro h <;> linarith

theorem integral_peakLimit (hv : IsFrame v e₁ e₂) (hc : soundSpeed < eucl v) {G : Mom → ℝ}
    (hGc : Continuous G) {C : ℝ} (hG : ∀ k, |G k| ≤ C * eucl k / (1 + eucl k) ^ 5) :
    ∫ p, peakLimit v e₁ e₂ G p ∂radial.prod azimuth = 2 * Real.pi / eucl v *
      ∫ r in (0 : ℝ)..√(eucl v ^ 2 - soundSpeed ^ 2), r *
        ∫ φ in (0 : ℝ)..2 * Real.pi, G fun b => r * resonant v e₁ e₂ r φ b := by
  have h0 : 0 < eucl v := soundSpeed_pos.trans hc
  have hC : 0 ≤ C := by
    have h1 := hG (sph v e₁ e₂ ((1, 0), 0))
    rw [eucl_sph hv h0 zero_le_one (by simp)] at h1
    by_contra hn
    have : C * 1 / (1 + 1) ^ 5 < 0 := by linarith [not_le.1 hn]
    linarith [abs_nonneg (G (sph v e₁ e₂ ((1, 0), 0)))]
  have hm : Measurable (peakLimit v e₁ e₂ G) := by
    have hB : Measurable fun p : ℝ × ℝ => speedB p.1 / eucl v :=
      (continuous_speedB.comp continuous_fst).measurable.div_const _
    refine Measurable.mul (by fun_prop) ?_
    have h1 : (fun p : ℝ × ℝ => (Set.Ioo (-1 : ℝ) 1).indicator (fun z => G (sph v e₁ e₂ (p, z)))
        (speedB p.1 / eucl v)) = {p : ℝ × ℝ | speedB p.1 / eucl v ∈ Set.Ioo (-1 : ℝ) 1}.indicator
          fun p => G (sph v e₁ e₂ (p, speedB p.1 / eucl v)) := by
      funext p
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [h1]
    refine Measurable.indicator ?_ (hB measurableSet_Ioo)
    exact (hGc.comp (continuous_sph v e₁ e₂)).measurable.comp (measurable_id.prodMk hB)
  have hi : Integrable (peakLimit v e₁ e₂ G) (radial.prod azimuth) := by
    refine ((integrable_decay_radial.comp_fst azimuth).const_mul
      (2 * Real.pi * C / eucl v)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_fst ae_radial] with p hp
    have hp0 : (0 : ℝ) < p.1 := hp
    by_cases h : speedB p.1 / eucl v ∈ Set.Ioo (-1 : ℝ) 1
    · rw [peakLimit, Set.indicator_of_mem h, norm_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_eq_abs]
      have h1 := hG (sph v e₁ e₂ ((p.1, p.2), speedB p.1 / eucl v))
      rw [eucl_sph hv h0 hp0.le (Set.Ioo_subset_Icc_self h)] at h1
      have h6 : (1 + p.1) ^ 4 ≤ (1 + p.1) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc 2 * Real.pi / (p.1 * eucl v) * |G (sph v e₁ e₂ (p, speedB p.1 / eucl v))|
          ≤ 2 * Real.pi / (p.1 * eucl v) * (C * p.1 / (1 + p.1) ^ 5) := by gcongr
        _ = 2 * Real.pi * C / eucl v * (1 / (1 + p.1) ^ 5) := by field_simp
        _ ≤ _ := by gcongr
    · rw [peakLimit, Set.indicator_of_notMem h, mul_zero, norm_zero]
      positivity
  rw [integral_prod _ hi, integral_radial, intervalIntegral.integral_of_le (Real.sqrt_nonneg _),
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  by_cases hr : 0 < r
  · rw [Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from hr)]
    by_cases hr2 : r < √(eucl v ^ 2 - soundSpeed ^ 2)
    · rw [Set.indicator_of_mem (show r ∈ Set.Ioo (0 : ℝ) _ from ⟨hr, hr2⟩)]
      have hB : speedB r / eucl v ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [div_pos (speedB_pos r) h0], (div_lt_one h0).2 ((speedB_lt_iff hc hr).2 hr2)⟩
      have h1 : ∀ φ, peakLimit v e₁ e₂ G (r, φ) = 2 * Real.pi / (r * eucl v) *
          G (fun b => r * resonant v e₁ e₂ r φ b) := fun φ => by
        rw [peakLimit, Set.indicator_of_mem hB]
        rfl
      simp_rw [h1]
      rw [integral_const_mul, azimuth, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hper : Function.Periodic (fun φ => G (fun b => r * resonant v e₁ e₂ r φ b))
          (2 * Real.pi) := fun φ => by
        simp only [resonant, direction, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have h2 := hper.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h2
      rw [h2]
      field_simp
    · rw [Set.indicator_of_notMem fun h => hr2 h.2]
      have h1 : ∀ φ, peakLimit v e₁ e₂ G (r, φ) = 0 := fun φ =>
        peakLimit_eq_zero h0 G (not_lt.1 fun h => hr2 ((speedB_lt_iff hc hr).1 h))
      simp_rw [h1]
      simp
  · rw [Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from hr),
      Set.indicator_of_notMem fun h => hr h.1]

end Frame

end LandauDrag.Drag
