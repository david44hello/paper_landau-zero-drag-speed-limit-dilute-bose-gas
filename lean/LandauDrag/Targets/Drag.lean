-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock
public import LandauDrag.Targets.DragPoisson
public import LandauDrag.Targets.DragSonic

@[expose] public section

/-!
# From part 2 of Theorem 1.1 to Theorem 1.2

Only integrals over momentum space occur here (Section 6 of the paper).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace LandauDrag.Drag

/-- `|∫_0^T e^{its} dt|² = 2 (1 - cos(T s)) / s²`, and `T²` at `s = 0`. -/
def kernel (T s : ℝ) : ℝ := if s = 0 then T ^ 2 else 2 * (1 - Real.cos (T * s)) / s ^ 2

theorem kernel_eq_kern : kernel = kern := rfl

/-- The moving profile is a drive. -/
theorem isDrive_moving {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (v : Fin 3 → ℝ) :
    IsDrive (moving U v) :=
  isDrive_moving_aux hU v

/-- The square of the oscillatory time integral is the kernel. -/
theorem norm_sq_phase_integral (T s : ℝ) :
    ‖∫ t in (0 : ℝ)..T, Complex.exp ((t * s : ℝ) * Complex.I)‖ ^ 2 = kernel T s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [kernel]
  · have hc : (s : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hs) Complex.I_ne_zero
    have h1 : ∀ t : ℝ, Complex.exp ((t * s : ℝ) * Complex.I) =
        Complex.exp ((s : ℂ) * Complex.I * t) := fun t => by
      congr 1; push_cast; ring
    have h2 : Complex.exp ((s : ℂ) * Complex.I * T) = Complex.exp ((T * s : ℝ) * Complex.I) := by
      congr 1; push_cast; ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hc, h2, norm_div, div_pow, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, kernel, ite_eq_right hs]
    congr 1
    have h3 : Complex.exp ((s : ℂ) * Complex.I * (0 : ℝ)) = 1 := by simp
    rw [h3, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    linear_combination Real.sin_sq_add_cos_sq (T * s)

/-- The intensity of a uniformly moving profile. -/
theorem intensity_moving {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (v : Fin 3 → ℝ) {T : ℝ}
    (hT : 0 ≤ T) :
    intensity (moving U v) T = dbar.withDensity fun k =>
      ENNReal.ofReal (struct k * ‖fourier U k‖ ^ 2 * kernel T (disp k - dot v k)) := by
  unfold intensity
  congr 1
  funext k
  have h : ∀ t : ℝ, Complex.exp ((t * disp k : ℝ) * Complex.I) * fourier (moving U v t) k =
      Complex.exp ((t * (disp k - dot v k) : ℝ) * Complex.I) * fourier U k := fun t => by
    rw [fourier_moving, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [h]
  rw [intervalIntegral.integral_mul_const, norm_mul, mul_pow, norm_sq_phase_integral]
  congr 1
  ring

/-- The intensity of a drive is a finite measure. -/
theorem isFiniteMeasure_intensity {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ}
    (hT : 0 ≤ T) : IsFiniteMeasure (intensity f T) := by
  obtain ⟨C, hC, h⟩ := drive_decay hf T 2
  refine isFiniteMeasure_withDensity_ofReal ?_
  have hi : Integrable (fun k : Mom => (C * T) ^ 2 * (1 / (1 + eucl k) ^ 4)) dbar :=
    (integrable_decay_mom.const_mul _).smul_measure_nnreal
  refine hi.hasFiniteIntegral.mono' (Eventually.of_forall fun k => ?_)
  have h0 := eucl_nonneg k
  have h1 : ‖∫ t in (0 : ℝ)..T, Complex.exp ((t * disp k : ℝ) * Complex.I) * fourier (f t) k‖ ≤
      C / (1 + eucl k) ^ 2 * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le hT] at ht
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_div_iff₀ (by positivity), mul_comm]
    exact h t (Set.Ioc_subset_Icc_self ht) k
  rw [sub_zero, abs_of_nonneg hT] at h1
  rw [Real.norm_of_nonneg (mul_nonneg (struct_nonneg k) (sq_nonneg _))]
  calc struct k *
        ‖∫ t in (0 : ℝ)..T, Complex.exp ((t * disp k : ℝ) * Complex.I) * fourier (f t) k‖ ^ 2
      ≤ 1 * (C / (1 + eucl k) ^ 2 * T) ^ 2 :=
        mul_le_mul (struct_le_one k) (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)
          zero_le_one
    _ = (C * T) ^ 2 * (1 / (1 + eucl k) ^ 4) := by
        field_simp

/-- The Poisson sum is a probability law. -/
theorem isProbabilityMeasure_poissonSum (ν : Measure (ℝ × Mom)) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (poissonSum ν) :=
  ⟨poissonSum_univ ν⟩

/-- The mean of a component of the Poisson sum is the integral over the intensity. -/
theorem integral_poissonSum (ν : Measure (ℝ × Mom)) [IsFiniteMeasure ν] {l : ℝ × Mom →L[ℝ] ℝ}
    (hl : Integrable l ν) :
    Integrable l (poissonSum ν) ∧ ∫ q, l q ∂poissonSum ν = ∫ q, l q ∂ν :=
  poissonSum_mean ν hl

theorem measurable_energyMomentum : Measurable energyMomentum :=
  continuous_disp.measurable.prodMk measurable_id

/-- The mass of the Poisson sum at energy zero. -/
theorem poissonSum_zero {ν : Measure Mom} [IsFiniteMeasure ν] (hν : ν ≪ volume) :
    (poissonSum (ν.map energyMomentum)).real {q | q.1 = 0} = Real.exp (-(ν Set.univ).toReal) := by
  have h1 : ∀ᵐ q ∂ν.map energyMomentum, 0 < q.1 := by
    rw [ae_map_iff measurable_energyMomentum.aemeasurable
      (measurableSet_lt measurable_const measurable_fst)]
    have h2 : ∀ᵐ k ∂(volume : Measure Mom), k ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [hν.ae_le h2] with k hk
    exact lt_of_le_of_ne (disp_nonneg k) fun h => hk (disp_eq_zero.1 h.symm)
  rw [poissonSum_energy_zero h1, Measure.map_apply measurable_energyMomentum MeasurableSet.univ,
    Set.preimage_univ]

/-! ### Integrals against the intensity of the moving profile -/

/-- The normalisation `(2π)⁻³` of the momentum measure. -/
def norm3 : ℝ := ((2 * Real.pi) ^ 3)⁻¹

theorem norm3_pos : 0 < norm3 := by unfold norm3; positivity

theorem norm3_mul {u : ℝ} (hu : u ≠ 0) (x : ℝ) :
    norm3 * (2 * Real.pi / u * x) = (4 * Real.pi ^ 2 * u)⁻¹ * x := by
  have := Real.pi_pos.ne'
  rw [norm3]
  field_simp
  ring

theorem continuous_normSq_fourier {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) :
    Continuous fun k => ‖fourier U k‖ ^ 2 := (continuous_fourier hU).norm.pow 2

theorem integral_intensity {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (v : Fin 3 → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (g : Mom → ℝ) :
    ∫ k, g k ∂intensity (moving U v) T =
      norm3 * ∫ k, g k * struct k * ‖fourier U k‖ ^ 2 * kern T (detune v k) := by
  have hm : Measurable fun k =>
      ENNReal.ofReal (struct k * ‖fourier U k‖ ^ 2 * kernel T (disp k - dot v k)) :=
    ((continuous_struct.measurable.mul (continuous_normSq_fourier hU).measurable).mul
      (measurable_kern_detune T v)).ennreal_ofReal
  rw [intensity_moving hU v hT, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), dbar, integral_smul_nnreal_measure,
    NNReal.smul_def, Real.coe_toNNReal _ (by positivity), smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  change (ENNReal.ofReal (struct k * ‖fourier U k‖ ^ 2 * kern T (detune v k))).toReal • g k = _
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (struct_nonneg k) (sq_nonneg _))
    (kern_nonneg _ _)), smul_eq_mul]
  ring

/-- The weight of the mean energy, `|k|² |Û(k)|²`. -/
def energyWeight (U : (Fin 3 → ℝ) → ℝ) (k : Mom) : ℝ := eucl k ^ 2 * ‖fourier U k‖ ^ 2

/-- The weight of the mean momentum, `k_b S(k) |Û(k)|²`. -/
def forceWeight (U : (Fin 3 → ℝ) → ℝ) (b : Fin 3) (k : Mom) : ℝ :=
  k b * struct k * ‖fourier U k‖ ^ 2

theorem mean_energy {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (v : Fin 3 → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ k, disp k ∂intensity (moving U v) T =
      norm3 * ∫ k, energyWeight U k * kern T (detune v k) := by
  rw [integral_intensity hU v hT]
  simp_rw [disp_mul_struct]
  rfl

theorem mean_momentum {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (v : Fin 3 → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (b : Fin 3) : ∫ k : Mom, k b ∂intensity (moving U v) T =
      norm3 * ∫ k, forceWeight U b k * kern T (detune v k) :=
  integral_intensity hU v hT fun k => k b

theorem continuous_energyWeight {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) :
    Continuous (energyWeight U) := (continuous_eucl.pow 2).mul (continuous_normSq_fourier hU)

theorem continuous_forceWeight {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (b : Fin 3) :
    Continuous (forceWeight U b) :=
  ((continuous_apply b).mul continuous_struct).mul (continuous_normSq_fourier hU)

theorem energyWeight_nonneg (U : (Fin 3 → ℝ) → ℝ) (k : Mom) : 0 ≤ energyWeight U k := by
  unfold energyWeight; positivity

theorem energyWeight_bound {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) :
    ∃ C, 0 ≤ C ∧ ∀ k, |energyWeight U k| ≤ C * eucl k ^ 2 / (1 + eucl k) ^ 6 := by
  obtain ⟨C, hC, h⟩ := test_decay hU 6
  refine ⟨C, hC, fun k => ?_⟩
  rw [abs_of_nonneg (energyWeight_nonneg U k), energyWeight]
  calc eucl k ^ 2 * ‖fourier U k‖ ^ 2 ≤ eucl k ^ 2 * (C / (1 + eucl k) ^ 6) :=
        mul_le_mul_of_nonneg_left (h k) (sq_nonneg _)
    _ = _ := by ring

theorem forceWeight_bound {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (b : Fin 3) :
    ∃ C, 0 ≤ C ∧ ∀ k, |forceWeight U b k| ≤ C * eucl k ^ 2 / (1 + eucl k) ^ 6 := by
  obtain ⟨C, hC, h⟩ := energyWeight_bound hU
  have hc := soundSpeed_pos
  refine ⟨C / soundSpeed, by positivity, fun k => ?_⟩
  have h0 := eucl_nonneg k
  have h1 : struct k ≤ eucl k / soundSpeed := by
    rw [struct_eq]
    exact div_le_div_of_nonneg_left h0 hc (soundSpeed_le_speedB _)
  have h2 := h k
  rw [abs_of_nonneg (energyWeight_nonneg U k), energyWeight] at h2
  rw [forceWeight, abs_mul, abs_mul, abs_of_nonneg (struct_nonneg k),
    abs_of_nonneg (sq_nonneg ‖fourier U k‖)]
  calc |k b| * struct k * ‖fourier U k‖ ^ 2
      ≤ eucl k * (eucl k / soundSpeed) * ‖fourier U k‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact mul_le_mul (abs_coord_le_eucl k b) h1 (struct_nonneg k) h0
    _ = eucl k ^ 2 * ‖fourier U k‖ ^ 2 / soundSpeed := by ring
    _ ≤ C * eucl k ^ 2 / (1 + eucl k) ^ 6 / soundSpeed := by gcongr
    _ = _ := by ring

theorem peak_bound {G : Mom → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, |G k| ≤ C * eucl k ^ 2 / (1 + eucl k) ^ 6) (k : Mom) :
    |G k| ≤ C * eucl k / (1 + eucl k) ^ 5 := by
  refine (h k).trans ?_
  have h0 := eucl_nonneg k
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc C * eucl k ^ 2 * (1 + eucl k) ^ 5 = C * eucl k * eucl k * (1 + eucl k) ^ 5 := by ring
    _ ≤ C * eucl k * (1 + eucl k) * (1 + eucl k) ^ 5 := by gcongr; linarith
    _ = C * eucl k * (1 + eucl k) ^ 6 := by ring

/-! ### The profile at rest -/

theorem tendsto_div_of_bounded {f : ℝ → ℝ} {D : ℝ} (h : ∀ᶠ T in atTop, |f T| ≤ D) :
    Tendsto (fun T => f T / T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => D / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [h, eventually_gt_atTop 0] with T h2 hT
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
  gcongr

theorem tendsto_rest {G : Mom → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, |G k| ≤ C * eucl k ^ 2 / (1 + eucl k) ^ 6) :
    Tendsto (fun T => (∫ k, G k * kern T (detune 0 k)) / T) atTop (𝓝 0) := by
  have hc := soundSpeed_pos
  refine tendsto_div_of_bounded
    (D := ∫ k : Mom, 4 * C / soundSpeed ^ 2 * (1 / (1 + eucl k) ^ 4)) (Eventually.of_forall
      fun T => ?_)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_decay_mom.const_mul _) ?_
  have h2 : ∀ᵐ k ∂(volume : Measure Mom), k ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [h2] with k hk
  have h0 : 0 < eucl k := lt_of_le_of_ne (eucl_nonneg k) fun h => hk (eucl_eq_zero.1 h.symm)
  have hB := speedB_pos (eucl k)
  have h3 : detune 0 k = eucl k * speedB (eucl k) := by simp [detune, dot, disp_eq]
  have h4 := kern_le_div T (mul_pos h0 hB).ne'
  rw [h3, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (kern_nonneg _ _)]
  calc |G k| * kern T (eucl k * speedB (eucl k))
      ≤ C * eucl k ^ 2 / (1 + eucl k) ^ 6 * (4 / (eucl k * speedB (eucl k)) ^ 2) :=
        mul_le_mul (h k) h4 (kern_nonneg _ _) (by positivity)
    _ = 4 * C / speedB (eucl k) ^ 2 * (1 / (1 + eucl k) ^ 6) := by field_simp
    _ ≤ 4 * C / soundSpeed ^ 2 * (1 / (1 + eucl k) ^ 4) := by
        have h5 := soundSpeed_le_speedB (eucl k)
        have h6 : (1 + eucl k) ^ 4 ≤ (1 + eucl k) ^ 6 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        gcongr

/-! ### The rates -/

/-- The rate of a weighted integral of the kernel, in every case. -/
theorem tendsto_rate {G : Mom → ℝ} (hGc : Continuous G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, |G k| ≤ C * eucl k ^ 2 / (1 + eucl k) ^ 6) {v e₁ e₂ : Fin 3 → ℝ}
    (hv : IsFrame v e₁ e₂) :
    Tendsto (fun T => (∫ k, G k * kern T (detune v k)) / T) atTop
      (𝓝 (if eucl v ≤ soundSpeed then 0 else 2 * Real.pi / eucl v *
        ∫ r in (0 : ℝ)..√(eucl v ^ 2 - soundSpeed ^ 2), r *
          ∫ φ in (0 : ℝ)..2 * Real.pi, G fun b => r * resonant v e₁ e₂ r φ b)) := by
  rcases (eucl_nonneg v).eq_or_lt with h0 | h0
  · have hv0 : v = 0 := eucl_eq_zero.1 h0.symm
    rw [ite_eq_left (h0 ▸ soundSpeed_pos.le), hv0]
    exact tendsto_rest hC h
  · have h1 := tendsto_peak hv h0 hGc (peak_bound hC h)
    split_ifs with hc
    · rwa [integral_peakLimit_subsonic h0 hc] at h1
    · rwa [integral_peakLimit hv (not_le.1 hc) hGc (peak_bound hC h)] at h1

theorem resonant_facts {v e₁ e₂ : Fin 3 → ℝ} (hv : IsFrame v e₁ e₂) (hc : soundSpeed < eucl v)
    {r : ℝ} (hr : r ∈ Set.uIcc 0 √(eucl v ^ 2 - soundSpeed ^ 2)) (φ : ℝ) :
    0 ≤ r ∧ (eucl fun b => r * resonant v e₁ e₂ r φ b) = r ∧
      dot v (resonant v e₁ e₂ r φ) = speedB r := by
  have h0 : 0 < eucl v := soundSpeed_pos.trans hc
  rw [Set.uIcc_of_le (Real.sqrt_nonneg _)] at hr
  have h1 : speedB r ≤ eucl v := by
    have h2 := pow_le_pow_left₀ hr.1 hr.2 2
    rw [Real.sq_sqrt (by nlinarith [soundSpeed_pos])] at h2
    exact Real.sqrt_le_iff.2 ⟨h0.le, by linarith⟩
  have h3 : speedB r / eucl v ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos (speedB_pos r) h0], (div_le_one h0).2 h1⟩
  refine ⟨hr.1, eucl_sph hv h0 hr.1 h3, ?_⟩
  rw [resonant, dot_direction hv h0]
  field_simp

/-- The mean energy per time tends to the drag power. -/
theorem tendsto_power {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) {v e₁ e₂ : Fin 3 → ℝ}
    (hv : IsFrame v e₁ e₂) :
    Tendsto (fun T => (∫ k, disp k ∂intensity (moving U v) T) / T) atTop
      (𝓝 (dragPower U v e₁ e₂)) := by
  obtain ⟨C, hC, h⟩ := energyWeight_bound hU
  have h1 := (tendsto_rate (continuous_energyWeight hU) hC h hv).const_mul norm3
  have h2 : norm3 * (if eucl v ≤ soundSpeed then 0 else 2 * Real.pi / eucl v *
        ∫ r in (0 : ℝ)..√(eucl v ^ 2 - soundSpeed ^ 2), r *
          ∫ φ in (0 : ℝ)..2 * Real.pi, energyWeight U fun b => r * resonant v e₁ e₂ r φ b) =
      dragPower U v e₁ e₂ := by
    rw [dragPower]
    split_ifs with hc
    · exact mul_zero _
    · have h0 : 0 < eucl v := soundSpeed_pos.trans (not_le.1 hc)
      have h3 : ∫ r in (0 : ℝ)..√(eucl v ^ 2 - soundSpeed ^ 2), r *
          ∫ φ in (0 : ℝ)..2 * Real.pi, energyWeight U (fun b => r * resonant v e₁ e₂ r φ b) =
          ∫ r in (0 : ℝ)..√(eucl v ^ 2 - soundSpeed ^ 2), r ^ 3 *
            ∫ φ in (0 : ℝ)..2 * Real.pi, ‖fourier U fun b => r * resonant v e₁ e₂ r φ b‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        simp only [energyWeight]
        simp_rw [(resonant_facts hv (not_le.1 hc) hr _).2.1]
        rw [intervalIntegral.integral_const_mul]
        ring
      rw [h3, norm3_mul h0.ne']
  rw [← h2]
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [mean_energy hU v hT, mul_div_assoc]

/-- The mean momentum per time tends to the drag force. -/
theorem tendsto_force {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) {v e₁ e₂ : Fin 3 → ℝ}
    (hv : IsFrame v e₁ e₂) (b : Fin 3) :
    Tendsto (fun T => (∫ k : Mom, k b ∂intensity (moving U v) T) / T) atTop
      (𝓝 (dragForce U v e₁ e₂ b)) := by
  obtain ⟨C, hC, h⟩ := forceWeight_bound hU b
  have h1 := (tendsto_rate (continuous_forceWeight hU b) hC h hv).const_mul norm3
  have h2 : norm3 * (if eucl v ≤ soundSpeed then 0 else 2 * Real.pi / eucl v *
        ∫ r in (0 : ℝ)..√(eucl v ^ 2 - soundSpeed ^ 2), r *
          ∫ φ in (0 : ℝ)..2 * Real.pi, forceWeight U b fun b => r * resonant v e₁ e₂ r φ b) =
      dragForce U v e₁ e₂ b := by
    rw [dragForce]
    split_ifs with hc
    · exact mul_zero _
    · have h0 : 0 < eucl v := soundSpeed_pos.trans (not_le.1 hc)
      have h3 : ∫ r in (0 : ℝ)..√(eucl v ^ 2 - soundSpeed ^ 2), r *
          ∫ φ in (0 : ℝ)..2 * Real.pi, forceWeight U b (fun b => r * resonant v e₁ e₂ r φ b) =
          ∫ r in (0 : ℝ)..√(eucl v ^ 2 - soundSpeed ^ 2), r ^ 3 *
            ∫ φ in (0 : ℝ)..2 * Real.pi, ‖fourier U fun b => r * resonant v e₁ e₂ r φ b‖ ^ 2 *
              (resonant v e₁ e₂ r φ b / speedB r) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        simp only [forceWeight, struct_eq]
        simp_rw [(resonant_facts hv (not_le.1 hc) hr _).2.1]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun φ _ => ?_
        ring
      rw [h3, norm3_mul h0.ne']
  rw [← h2]
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [mean_momentum hU v hT, mul_div_assoc]

/-! ### Continuity in the angles -/

theorem continuous_resonant (v e₁ e₂ : Fin 3 → ℝ) (b : Fin 3) :
    Continuous fun p : ℝ × ℝ => resonant v e₁ e₂ p.1 p.2 b := by
  have := continuous_speedB
  unfold resonant direction
  fun_prop

theorem continuous_resonant_fourier {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (v e₁ e₂ : Fin 3 → ℝ) :
    Continuous fun p : ℝ × ℝ =>
      ‖fourier U fun b => p.1 * resonant v e₁ e₂ p.1 p.2 b‖ ^ 2 := by
  refine (continuous_normSq_fourier hU).comp (continuous_pi fun b => ?_)
  exact continuous_fst.mul (continuous_resonant v e₁ e₂ b)

/-- Weights `w_b` with `∑_b v_b w_b = 1` drop out of the double integral. -/
theorem sum_double_integral {q : ℝ → ℝ → ℝ} {w : Fin 3 → ℝ → ℝ → ℝ} (v : Fin 3 → ℝ) (c R S : ℝ)
    (hw : ∀ b, Continuous (Function.uncurry fun r φ => q r φ * w b r φ))
    (h1 : ∀ r ∈ Set.uIcc 0 R, ∀ φ, ∑ b, v b * w b r φ = 1) :
    ∑ b, v b * (c * ∫ r in (0 : ℝ)..R, r ^ 3 * ∫ φ in (0 : ℝ)..S, q r φ * w b r φ) =
      c * ∫ r in (0 : ℝ)..R, r ^ 3 * ∫ φ in (0 : ℝ)..S, q r φ := by
  have hI : ∀ b, Continuous fun r : ℝ => v b * (r ^ 3 * ∫ φ in (0 : ℝ)..S, q r φ * w b r φ) :=
    fun b => continuous_const.mul ((continuous_id.pow 3).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hw b) _ _))
  have hJ : ∀ b r, Continuous fun φ : ℝ => v b * (q r φ * w b r φ) := fun b r =>
    continuous_const.mul ((hw b).comp (by fun_prop : Continuous fun φ : ℝ => (r, φ)))
  have h2 : ∀ b, v b * (c * ∫ r in (0 : ℝ)..R, r ^ 3 * ∫ φ in (0 : ℝ)..S, q r φ * w b r φ) =
      c * ∫ r in (0 : ℝ)..R, v b * (r ^ 3 * ∫ φ in (0 : ℝ)..S, q r φ * w b r φ) := fun b => by
    rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [h2]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun b _ =>
    (hI b).intervalIntegrable _ _]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  have h3 : ∀ b, v b * (r ^ 3 * ∫ φ in (0 : ℝ)..S, q r φ * w b r φ) =
      r ^ 3 * ∫ φ in (0 : ℝ)..S, v b * (q r φ * w b r φ) := fun b => by
    rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [h3]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun b _ =>
    (hJ b r).intervalIntegrable _ _]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  have h4 : ∑ b, v b * (q r φ * w b r φ) = q r φ * ∑ b, v b * w b r φ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  exact h4.trans (by rw [h1 r hr φ, mul_one])

/-- The power is the velocity dotted with the force. -/
theorem power_eq_dot {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) {v e₁ e₂ : Fin 3 → ℝ}
    (hv : IsFrame v e₁ e₂) : dragPower U v e₁ e₂ = dot v (dragForce U v e₁ e₂) := by
  unfold dragPower dragForce
  split_ifs with hc
  · simp [dot]
  refine (sum_double_integral (q := fun r φ => ‖fourier U fun b => r * resonant v e₁ e₂ r φ b‖ ^ 2)
    (w := fun b r φ => resonant v e₁ e₂ r φ b / speedB r) v _ _ _ (fun b => ?_)
    fun r hr φ => ?_).symm
  · exact (continuous_resonant_fourier hU v e₁ e₂).mul ((continuous_resonant v e₁ e₂ b).div
      (continuous_speedB.comp continuous_fst) fun p => (speedB_pos p.1).ne')
  · have h3 := (resonant_facts hv (not_le.1 hc) hr φ).2.2
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_eq_one_iff_eq (speedB_pos r).ne']
    exact h3

/-- Above the speed of sound the power is positive for a profile with nonzero integral. -/
theorem power_pos {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (h0 : ∫ x, U x ≠ 0)
    {v e₁ e₂ : Fin 3 → ℝ} (hv : IsFrame v e₁ e₂) (hc : soundSpeed < eucl v) :
    0 < dragPower U v e₁ e₂ := by
  have hcp := soundSpeed_pos
  have hv0 : 0 < eucl v := hcp.trans hc
  have hR : 0 < √(eucl v ^ 2 - soundSpeed ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hg : Continuous fun r : ℝ => ∫ φ in (0 : ℝ)..2 * Real.pi,
      ‖fourier U fun b => r * resonant v e₁ e₂ r φ b‖ ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_resonant_fourier hU v e₁ e₂) _ _
  have hg0 : 0 < ∫ φ in (0 : ℝ)..2 * Real.pi,
      ‖fourier U fun b => (0 : ℝ) * resonant v e₁ e₂ 0 φ b‖ ^ 2 := by
    have h1 : fourier U (fun _ => 0) ≠ 0 := by
      change fourier U 0 ≠ 0
      rw [fourier_zero]
      exact Complex.ofReal_ne_zero.2 h0
    simp_rw [zero_mul]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have := norm_pos_iff.2 h1
    have := Real.pi_pos
    rw [sub_zero]
    positivity
  rw [dragPower, ite_eq_right (not_le.2 hc)]
  refine mul_pos (by positivity) (intervalIntegral.integral_pos hR
    ((continuous_id.pow 3).mul hg).continuousOn (fun r hr => ?_) ?_)
  · exact mul_nonneg (pow_nonneg hr.1.le 3)
      (intervalIntegral.integral_nonneg (by positivity) fun φ _ => sq_nonneg _)
  · have h1 := hg.continuousAt.eventually_const_lt hg0
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioo 0 √(eucl v ^ 2 - soundSpeed ^ 2) :=
      Ioo_mem_nhdsGT hR
    obtain ⟨r, h3, h4⟩ := (h2.and (h1.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨r, Set.Ioo_subset_Icc_self h3, mul_pos (pow_pos h3.1 3) h4⟩

/-! ### The speed of sound -/

/-- At the speed of sound the mean energy stays bounded. -/
theorem sonic_energy {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) {v : Fin 3 → ℝ}
    (hc : eucl v = soundSpeed) :
    ∃ C, ∀ T, 0 ≤ T → ∫ k, disp k ∂intensity (moving U v) T ≤ C := by
  obtain ⟨C, hC, h⟩ := energyWeight_bound hU
  obtain ⟨D, hD⟩ := sonic_bound hc (continuous_energyWeight hU).measurable hC h
  refine ⟨norm3 * D, fun T hT => ?_⟩
  rw [mean_energy hU v hT]
  have h1 := hD T
  simp_rw [abs_of_nonneg (energyWeight_nonneg U _)] at h1
  exact mul_le_mul_of_nonneg_left h1 norm3_pos.le

/-- The number density minus its leading part at the origin. -/
theorem count_remainder {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) :
    ∃ C, 0 ≤ C ∧ ∀ k, |struct k * ‖fourier U k‖ ^ 2 - ‖fourier U 0‖ ^ 2 * ballStruct k| ≤
      C * eucl k ^ 2 / (1 + eucl k) ^ 6 := by
  obtain ⟨C₁, hC₁, h₁⟩ := test_decay hU 6
  obtain ⟨C₂, hC₂, h₂⟩ := fourier_lipschitz hU
  have hc := soundSpeed_pos
  set A := (2 * ‖fourier U 0‖ + C₂) * C₂ / soundSpeed with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨C₁ + 64 * A, by positivity, fun k => ?_⟩
  have h0 := eucl_nonneg k
  have hs0 := struct_nonneg k
  by_cases h : eucl k < 1
  · rw [ballStruct, Set.indicator_of_mem (show k ∈ {k : Mom | eucl k < 1} from h)]
    have h3 : ‖fourier U k‖ ≤ ‖fourier U 0‖ + C₂ * eucl k := by
      have := norm_sub_norm_le (fourier U k) (fourier U 0)
      linarith [h₂ k]
    have h4 : |‖fourier U k‖ - ‖fourier U 0‖| ≤ C₂ * eucl k :=
      (abs_norm_sub_norm_le _ _).trans (h₂ k)
    have h5 : |‖fourier U k‖ ^ 2 - ‖fourier U 0‖ ^ 2| ≤
        (2 * ‖fourier U 0‖ + C₂) * (C₂ * eucl k) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul ?_ h4 (abs_nonneg _) (by positivity)
      nlinarith
    have h6 : struct k ≤ eucl k / soundSpeed := by
      rw [struct_eq]
      exact div_le_div_of_nonneg_left h0 hc (soundSpeed_le_speedB _)
    have h7 : (1 + eucl k) ^ 6 ≤ 64 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + eucl k) (by linarith : 1 + eucl k ≤ 2) 6
      linarith
    calc |struct k * ‖fourier U k‖ ^ 2 - ‖fourier U 0‖ ^ 2 * struct k|
        = struct k * |‖fourier U k‖ ^ 2 - ‖fourier U 0‖ ^ 2| := by
          rw [mul_comm (‖fourier U 0‖ ^ 2), ← mul_sub, abs_mul, abs_of_nonneg hs0]
      _ ≤ eucl k / soundSpeed * ((2 * ‖fourier U 0‖ + C₂) * (C₂ * eucl k)) :=
          mul_le_mul h6 h5 (abs_nonneg _) (by positivity)
      _ = A * eucl k ^ 2 := by rw [hA]; ring
      _ ≤ (C₁ + 64 * A) * eucl k ^ 2 / (1 + eucl k) ^ 6 := by
          rw [le_div_iff₀ (by positivity)]
          calc A * eucl k ^ 2 * (1 + eucl k) ^ 6 ≤ A * eucl k ^ 2 * 64 := by gcongr
            _ ≤ (C₁ + 64 * A) * eucl k ^ 2 := by nlinarith [mul_nonneg hC₁ (sq_nonneg (eucl k))]
  · rw [ballStruct, Set.indicator_of_notMem (show k ∉ {k : Mom | eucl k < 1} from h), mul_zero,
      sub_zero, abs_of_nonneg (by positivity)]
    have h3 : 1 ≤ eucl k ^ 2 := one_le_pow₀ (not_lt.1 h)
    calc struct k * ‖fourier U k‖ ^ 2 ≤ 1 * (C₁ / (1 + eucl k) ^ 6) :=
          mul_le_mul (struct_le_one k) (h₁ k) (sq_nonneg _) zero_le_one
      _ ≤ (C₁ + 64 * A) * eucl k ^ 2 / (1 + eucl k) ^ 6 := by
          rw [one_mul]
          gcongr
          nlinarith

theorem tendsto_div_log {f : ℝ → ℝ} {a D : ℝ} (h : ∀ T, 1 ≤ T → |f T - a * Real.log T| ≤ D) :
    Tendsto (fun T => f T / Real.log T) atTop (𝓝 a) := by
  have h1 : Tendsto (fun T : ℝ => D / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ h1)
  filter_upwards [eventually_gt_atTop 1] with T hT
  have hl := Real.log_pos hT
  have h2 : f T / Real.log T - a = (f T - a * Real.log T) / Real.log T := by field_simp
  rw [h2, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hl.le]
  gcongr
  exact h T hT.le

theorem count_eq {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (v : Fin 3 → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (intensity (moving U v) T Set.univ).toReal =
      norm3 * ∫ k, struct k * ‖fourier U k‖ ^ 2 * kern T (detune v k) := by
  have h := integral_intensity hU v hT fun _ => 1
  simp_rw [one_mul] at h
  rw [← h, integral_const, smul_eq_mul, mul_one, Measure.real]

theorem sonic_count_bound {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) {v : Fin 3 → ℝ}
    (hc : eucl v = soundSpeed) :
    ∃ D, ∀ T, 1 ≤ T → |(intensity (moving U v) T Set.univ).toReal -
      ‖fourier U 0‖ ^ 2 / (3 * Real.pi ^ 2 * soundSpeed) * Real.log T| ≤ D := by
  obtain ⟨C, hC, h⟩ := count_remainder hU
  obtain ⟨C₁, hC₁, h₁⟩ := test_decay hU 4
  have hsm : Measurable fun k => struct k * ‖fourier U k‖ ^ 2 :=
    (continuous_struct.mul (continuous_normSq_fourier hU)).measurable
  obtain ⟨D₁, hD₁⟩ := sonic_bound hc (hsm.sub (measurable_ballStruct.const_mul _)) hC h
  obtain ⟨D₂, hD₂⟩ := sonic_main hc
  have hcp := soundSpeed_pos
  refine ⟨norm3 * (D₁ + ‖fourier U 0‖ ^ 2 * D₂), fun T hT => ?_⟩
  have hi1 : Integrable fun k => struct k * ‖fourier U k‖ ^ 2 * kern T (detune v k) := by
    refine integrable_weight hsm (C := C₁) (fun k => ?_) T v
    rw [abs_of_nonneg (mul_nonneg (struct_nonneg k) (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (struct_le_one k)).trans (h₁ k)
  have hi2 := integrable_weight measurable_ballStruct abs_ballStruct_le T v
  have h2 : |(∫ k, struct k * ‖fourier U k‖ ^ 2 * kern T (detune v k)) -
      ‖fourier U 0‖ ^ 2 * ∫ k, ballStruct k * kern T (detune v k)| ≤ D₁ := by
    rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul _)]
    refine le_trans (abs_integral_le_integral_abs.trans (le_of_eq ?_)) (hD₁ T)
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [Pi.sub_apply]
    rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg (kern_nonneg _ _)]
  have h3 := mul_le_mul_of_nonneg_left (hD₂ T hT) (sq_nonneg ‖fourier U 0‖)
  rw [← abs_of_nonneg (sq_nonneg ‖fourier U 0‖), ← abs_mul,
    abs_of_nonneg (sq_nonneg ‖fourier U 0‖)] at h3
  rw [count_eq hU v (by linarith)]
  have h4 : norm3 * (∫ k, struct k * ‖fourier U k‖ ^ 2 * kern T (detune v k)) -
      ‖fourier U 0‖ ^ 2 / (3 * Real.pi ^ 2 * soundSpeed) * Real.log T =
      norm3 * (((∫ k, struct k * ‖fourier U k‖ ^ 2 * kern T (detune v k)) -
        ‖fourier U 0‖ ^ 2 * ∫ k, ballStruct k * kern T (detune v k)) +
        ‖fourier U 0‖ ^ 2 * ((∫ k, ballStruct k * kern T (detune v k)) -
          8 * Real.pi / (3 * soundSpeed) * Real.log T)) := by
    have h5 : ‖fourier U 0‖ ^ 2 / (3 * Real.pi ^ 2 * soundSpeed) =
        norm3 * (‖fourier U 0‖ ^ 2 * (8 * Real.pi / (3 * soundSpeed))) := by
      rw [norm3]; field_simp; norm_num
    rw [h5]; ring
  rw [h4, abs_mul, abs_of_pos norm3_pos]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h2 h3)) norm3_pos.le

/-- At the speed of sound the number of excitations grows like
`|Û(0)|² / (3 π² c) · log T`. -/
theorem sonic_count {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) {v : Fin 3 → ℝ}
    (hc : eucl v = soundSpeed) :
    Tendsto (fun T => (intensity (moving U v) T Set.univ).toReal / Real.log T) atTop
      (𝓝 (‖fourier U 0‖ ^ 2 / (3 * Real.pi ^ 2 * soundSpeed))) := by
  obtain ⟨D, hD⟩ := sonic_count_bound hU hc
  exact tendsto_div_log hD

/-! ### Theorem 1.2 -/

theorem intensity_absolutelyContinuous (f : ℝ → (Fin 3 → ℝ) → ℝ) (T : ℝ) :
    intensity f T ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.smul_absolutelyContinuous

/-- **Theorem 1.2 follows from part 2 of Theorem 1.1.** -/
theorem theorem12_of_part2 {I : Interaction} {a : ℝ} (h : Theorem11Part2 I a) :
    Theorem12 I a := by
  intro U hU v e₁ e₂ hv
  have hd := isDrive_moving hU v
  refine ⟨fun T => poissonSum ((intensity (moving U v) T).map energyMomentum),
    fun T => ∫ k, disp k ∂intensity (moving U v) T,
    fun T b => ∫ k : Mom, k b ∂intensity (moving U v) T, fun T hT => ?_, tendsto_power hU hv,
    tendsto_force hU hv, power_eq_dot hU hv, fun h0 hc => power_pos hU h0 hv hc, fun hc => ?_⟩
  · have := isFiniteMeasure_intensity hd hT
    obtain ⟨h1, h2, ⟨h3, h4⟩, h5, -⟩ := h _ hd T hT
    have hm := measurable_energyMomentum.aemeasurable (μ := intensity (moving U v) T)
    have hE := integral_poissonSum ((intensity (moving U v) T).map energyMomentum)
      (l := ContinuousLinearMap.fst ℝ ℝ Mom)
      ((integrable_map_measure (by fun_prop) hm).2 h3)
    have hP := fun b => integral_poissonSum ((intensity (moving U v) T).map energyMomentum)
      (l := (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ ℝ Mom))
      ((integrable_map_measure (by fun_prop) hm).2 (h4 b))
    refine ⟨isProbabilityMeasure_poissonSum _, ⟨hE.1, ?_⟩, fun b => ⟨(hP b).1, ?_⟩, h1, h2, h5⟩
    · refine Eq.symm (hE.2.trans ?_)
      rw [integral_map hm (by fun_prop)]
      rfl
    · refine Eq.symm ((hP b).2.trans ?_)
      rw [integral_map hm (by fun_prop)]
      rfl
  · have hz : ∀ T, 0 ≤ T → (poissonSum ((intensity (moving U v) T).map energyMomentum)).real
        {q | q.1 = 0} = Real.exp (-(intensity (moving U v) T Set.univ).toReal) := fun T hT => by
      have := isFiniteMeasure_intensity hd hT
      exact poissonSum_zero (intensity_absolutelyContinuous _ _)
    refine ⟨sonic_energy hU hc, fun T hT => ?_, ?_⟩
    · simp only
      rw [hz T hT]
      exact Real.exp_pos _
    · refine (sonic_count hU hc).neg.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with T hT
      rw [hz T hT, Real.log_exp, neg_div]

end LandauDrag.Drag
