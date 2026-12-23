-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DragPeak

@[expose] public section

/-!
# The kernel at the speed of sound

For `|v| = c` a weight of size `|k|²` near the origin has a bounded integral against the kernel,
and the structure factor on the unit ball gives `8π/(3c) · log T` up to a bounded error.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LandauDrag.Drag

/-! ### A bounded part -/

theorem integral_inv_sq {b c : ℝ} (hc : 0 < c) (hb : c < b) :
    Integrable (fun z => 1 / (b - c * z) ^ 2) cosine ∧
      ∫ z, 1 / (b - c * z) ^ 2 ∂cosine = 2 / (b ^ 2 - c ^ 2) := by
  have hpos : ∀ z ∈ Set.Icc (-1 : ℝ) 1, 0 < b - c * z := fun z hz => by nlinarith [hz.2]
  have hcont : ContinuousOn (fun z => 1 / (b - c * z) ^ 2) (Set.Icc (-1) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => (pow_pos (hpos z hz) 2).ne'
  refine ⟨hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self, ?_⟩
  have hu : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1) 1 := Set.uIcc_of_le (by norm_num)
  have hd : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun z => 1 / (c * (b - c * z))) (1 / (b - c * z) ^ 2) z := fun z hz => by
    rw [hu] at hz
    have h0 := hpos z hz
    have h1 : HasDerivAt (fun z : ℝ => c * (b - c * z)) (c * (-(c * 1))) z :=
      (((hasDerivAt_id z).const_mul c).const_sub b).const_mul c
    have h2 := (hasDerivAt_const z (1 : ℝ)).div h1 (mul_pos hc h0).ne'
    refine h2.congr_deriv ?_
    field_simp
    ring
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [hu])
  rw [cosine, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num), h3]
  have h4 : b - c ≠ 0 := by linarith
  have h5 : b + c ≠ 0 := by linarith
  have h6 : b ^ 2 - c ^ 2 = (b - c) * (b + c) := by ring
  rw [h6, mul_one, mul_neg_one, sub_neg_eq_add]
  field_simp
  ring

theorem soundSpeed_lt_speedB {r : ℝ} (hr : 0 < r) : soundSpeed < speedB r :=
  Real.lt_sqrt_of_sq_lt (by nlinarith [pow_pos hr 2])

variable {v e₁ e₂ : Fin 3 → ℝ}

theorem sonic_bound (hc : eucl v = soundSpeed) {m : Mom → ℝ} (hm : Measurable m) {C : ℝ}
    (hC : 0 ≤ C) (hm0 : ∀ k, |m k| ≤ C * eucl k ^ 2 / (1 + eucl k) ^ 6) :
    ∃ D, ∀ T, ∫ k, |m k| * kern T (detune v k) ≤ D := by
  have hcp := soundSpeed_pos
  have h0 : 0 < eucl v := hc ▸ hcp
  obtain ⟨e₁, e₂, hv⟩ := exists_frame h0
  have hm4 : ∀ k, |(|m k|)| ≤ C / (1 + eucl k) ^ 4 := fun k => by
    rw [abs_abs]
    refine (hm0 k).trans ?_
    have h := eucl_nonneg k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C * eucl k ^ 2 * (1 + eucl k) ^ 4 ≤ C * (1 + eucl k) ^ 2 * (1 + eucl k) ^ 4 := by
          gcongr; linarith
      _ = C * (1 + eucl k) ^ 6 := by ring
  refine ⟨∫ p, 8 * C / (1 + p.1) ^ 4 * (1 / p.1 ^ 2) ∂radial.prod azimuth, fun T => ?_⟩
  rw [integral_sph hv h0 (integrable_weight hm.abs hm4 T v)]
  have hb : Integrable (fun r : ℝ => 8 * C / (1 + r) ^ 4 * (1 / r ^ 2)) radial := by
    rw [integrable_radial_iff]
    refine (integrableOn_decay.const_mul (8 * C)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : r ^ 2 * (8 * C / (1 + r) ^ 4 * (1 / r ^ 2)) = 8 * C * (1 / (1 + r) ^ 4) := by
      field_simp
    have h2 : (1 + r) ^ 2 ≤ (1 + r) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [h1]
    gcongr
  refine integral_mono_of_nonneg (Eventually.of_forall fun p => integral_nonneg fun z =>
    mul_nonneg (abs_nonneg _) (kern_nonneg _ _)) (hb.comp_fst azimuth) ?_
  filter_upwards [ae_fst ae_radial] with p hp
  have hr : (0 : ℝ) < p.1 := hp
  have hB := soundSpeed_lt_speedB hr
  obtain ⟨h1, h2⟩ := integral_inv_sq hcp hB
  have h3 : speedB p.1 ^ 2 - soundSpeed ^ 2 = p.1 ^ 2 := by rw [speedB_sq]; ring
  rw [h3] at h2
  have h4 : 8 * C / (1 + p.1) ^ 4 * (1 / p.1 ^ 2) =
      ∫ z, 4 * C / (1 + p.1) ^ 4 * (1 / (speedB p.1 - soundSpeed * z) ^ 2) ∂cosine := by
    rw [integral_const_mul, h2]; ring
  rw [h4]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z =>
    mul_nonneg (abs_nonneg _) (kern_nonneg _ _)) (h1.const_mul _) ?_
  filter_upwards [ae_cosine] with z hz
  have hz' := Set.Ioo_subset_Icc_self hz
  have h5 : 0 < speedB p.1 - soundSpeed * z := by nlinarith [hz.2]
  have h6 : detune v (sph v e₁ e₂ (p, z)) = p.1 * (speedB p.1 - soundSpeed * z) := by
    rw [show p = (p.1, p.2) from rfl, detune_sph hv h0 hr.le hz', hc]; ring
  have h7 := kern_le_div T (mul_pos hr h5).ne'
  have h8 := hm0 (sph v e₁ e₂ ((p.1, p.2), z))
  rw [eucl_sph hv h0 hr.le hz'] at h8
  rw [h6]
  calc |m (sph v e₁ e₂ (p, z))| * kern T (p.1 * (speedB p.1 - soundSpeed * z))
      ≤ C * p.1 ^ 2 / (1 + p.1) ^ 6 * (4 / (p.1 * (speedB p.1 - soundSpeed * z)) ^ 2) :=
        mul_le_mul h8 h7 (kern_nonneg _ _) (by positivity)
    _ = 4 * C / (1 + p.1) ^ 6 * (1 / (speedB p.1 - soundSpeed * z) ^ 2) := by
        field_simp
    _ ≤ 4 * C / (1 + p.1) ^ 4 * (1 / (speedB p.1 - soundSpeed * z) ^ 2) := by
        have : (1 + p.1) ^ 4 ≤ (1 + p.1) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
        gcongr

/-! ### The logarithm -/

/-- The integral of the kernel over the directions at radius `r`, at the speed of sound. -/
def shell (T r : ℝ) : ℝ :=
  ∫ z, kern T (r * speedB r - r * soundSpeed * z) ∂cosine

theorem shell_nonneg (T r : ℝ) : 0 ≤ shell T r := integral_nonneg fun _ => kern_nonneg _ _

theorem measurable_shell (T : ℝ) : Measurable (shell T) := by
  have h : Measurable fun q : ℝ × ℝ => kern T (q.1 * speedB q.1 - q.1 * soundSpeed * q.2) := by
    refine (measurable_kern T).comp (Continuous.measurable ?_)
    have := continuous_speedB
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := cosine)).measurable

theorem shell_le {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    shell T r ≤ 2 * Real.pi * T / (r * soundSpeed) := by
  obtain ⟨h1, h2⟩ := integral_kern_line hT (mul_pos hr soundSpeed_pos) (r * speedB r)
  rw [← h2]
  exact setIntegral_le_integral h1 (Eventually.of_forall fun z => kern_nonneg _ _)

theorem shell_approx {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    |shell T r - 4 / r ^ 4| ≤
      4 * (speedB r + soundSpeed) ^ 2 / (soundSpeed * T * r ^ 7) := by
  have hc := soundSpeed_pos
  have hB := soundSpeed_lt_speedB hr
  have hrc := mul_pos hr hc
  have hsq : (speedB r - soundSpeed) * (speedB r + soundSpeed) = r ^ 2 := by
    have := speedB_sq r
    linarith
  have hsum : 0 < speedB r + soundSpeed := by linarith
  have ha : r * speedB r - r * soundSpeed * 1 = r ^ 3 / (speedB r + soundSpeed) := by
    rw [eq_div_iff hsum.ne']
    linear_combination r * hsq
  have hapos : 0 < r ^ 3 / (speedB r + soundSpeed) := by positivity
  have hb : r * speedB r - r * soundSpeed * (-1) = r * (speedB r + soundSpeed) := by ring
  have hab : r ^ 3 / (speedB r + soundSpeed) ≤ r * (speedB r + soundSpeed) := by
    rw [← ha, ← hb]; linarith
  have h1 : shell T r = (r * soundSpeed)⁻¹ *
      ∫ s in (r ^ 3 / (speedB r + soundSpeed))..(r * (speedB r + soundSpeed)), kern T s := by
    rw [shell, cosine, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_sub_mul (kern T) hrc.ne', ha, hb, smul_eq_mul]
  have h2 := integral_kern_away hT hapos hab
  have h3 : (4 : ℝ) / r ^ 4 = (r * soundSpeed)⁻¹ * (2 * (1 / (r ^ 3 / (speedB r + soundSpeed)) -
      1 / (r * (speedB r + soundSpeed)))) := by
    have h4 : 1 / (r ^ 3 / (speedB r + soundSpeed)) - 1 / (r * (speedB r + soundSpeed)) =
        2 * soundSpeed / r ^ 3 := by
      field_simp
      linear_combination hsq
    rw [h4]
    field_simp
    norm_num
  rw [h1, h3, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hrc)]
  refine (mul_le_mul_of_nonneg_left h2 (inv_pos.2 hrc).le).trans (le_of_eq ?_)
  field_simp

/-- The radial integrand at the speed of sound. -/
def radialCount (T r : ℝ) : ℝ := r ^ 3 / speedB r * shell T r

theorem radialCount_nonneg (T : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radialCount T r :=
  mul_nonneg (div_nonneg (pow_nonneg hr 3) (speedB_pos r).le) (shell_nonneg T r)

theorem measurable_radialCount (T : ℝ) : Measurable (radialCount T) := by
  have := continuous_speedB.measurable
  exact Measurable.mul (by fun_prop) (measurable_shell T)

theorem radialCount_le {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    radialCount T r ≤ 2 * Real.pi / soundSpeed ^ 2 * T * r ^ 2 := by
  have hc := soundSpeed_pos
  calc radialCount T r ≤ r ^ 3 / soundSpeed * (2 * Real.pi * T / (r * soundSpeed)) := by
        refine mul_le_mul ?_ (shell_le hT hr) (shell_nonneg _ _) (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) hc (soundSpeed_le_speedB r)
    _ = _ := by field_simp

theorem radialCount_approx {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (hr1 : r ≤ 1) :
    |radialCount T r - 4 / soundSpeed * r⁻¹| ≤
      4 * (speedB 1 + soundSpeed) ^ 2 / soundSpeed ^ 2 / T * (1 / r ^ 4) + 2 / soundSpeed ^ 3 := by
  have hc := soundSpeed_pos
  have hB := speedB_pos r
  have hcB := soundSpeed_le_speedB r
  have hB1 : speedB r ≤ speedB 1 := Real.sqrt_le_sqrt (by nlinarith)
  have hsq : (speedB r - soundSpeed) * (speedB r + soundSpeed) = r ^ 2 := by
    have := speedB_sq r
    linarith
  have h1 : radialCount T r - 4 / soundSpeed * r⁻¹ =
      r ^ 3 / speedB r * (shell T r - 4 / r ^ 4) -
        4 * (speedB r - soundSpeed) / (r * speedB r * soundSpeed) := by
    rw [radialCount]
    field_simp
    ring
  have h2 : |r ^ 3 / speedB r * (shell T r - 4 / r ^ 4)| ≤
      4 * (speedB 1 + soundSpeed) ^ 2 / soundSpeed ^ 2 / T * (1 / r ^ 4) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc r ^ 3 / speedB r * |shell T r - 4 / r ^ 4|
        ≤ r ^ 3 / soundSpeed * (4 * (speedB 1 + soundSpeed) ^ 2 / (soundSpeed * T * r ^ 7)) := by
          refine mul_le_mul ?_ ((shell_approx hT hr).trans ?_) (abs_nonneg _) (by positivity)
          · exact div_le_div_of_nonneg_left (by positivity) hc hcB
          · gcongr
      _ = _ := by field_simp
  have h3 : |4 * (speedB r - soundSpeed) / (r * speedB r * soundSpeed)| ≤ 2 / soundSpeed ^ 3 := by
    have h4 : 0 ≤ speedB r - soundSpeed := by linarith
    have h5 : speedB r - soundSpeed ≤ r ^ 2 / (2 * soundSpeed) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    rw [abs_of_nonneg (by positivity)]
    calc 4 * (speedB r - soundSpeed) / (r * speedB r * soundSpeed)
        ≤ 4 * (r ^ 2 / (2 * soundSpeed)) / (r * soundSpeed * soundSpeed) := by gcongr
      _ = 2 * r / soundSpeed ^ 3 := by field_simp; norm_num
      _ ≤ 2 / soundSpeed ^ 3 := by gcongr; linarith
  rw [h1]
  exact (abs_sub _ _).trans (add_le_add h2 h3)

theorem intervalIntegrable_radialCount {T a b : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hb : a ≤ b)
    (hb1 : b ≤ 1) : IntervalIntegrable (radialCount T) volume a b := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le hb]
  refine Measure.integrableOn_of_bounded (M := 2 * Real.pi / soundSpeed ^ 2 * T)
    (by simp) (measurable_radialCount T).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_)
  have hr0 : 0 < r := ha.trans_lt hr.1
  rw [Real.norm_of_nonneg (radialCount_nonneg T hr0.le)]
  refine (radialCount_le hT hr0).trans ?_
  have : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le (hr.2.trans hb1)
  have h2 : 0 ≤ 2 * Real.pi / soundSpeed ^ 2 * T := by positivity
  nlinarith

theorem integral_inv_four {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IntervalIntegrable (fun r : ℝ => 1 / r ^ 4) volume a 1 ∧
      ∫ r in a..1, 1 / r ^ 4 ≤ 1 / (3 * a ^ 3) := by
  have hpos : ∀ r ∈ Set.uIcc a 1, 0 < r := fun r hr => by
    rw [Set.uIcc_of_le ha1] at hr; exact ha.trans_le hr.1
  have hi : IntervalIntegrable (fun r : ℝ => 1 / r ^ 4) volume a 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun r hr => (pow_pos (hpos r hr) 4).ne')
  refine ⟨hi, ?_⟩
  have hd : ∀ r ∈ Set.uIcc a 1, HasDerivAt (fun r : ℝ => -1 / (3 * r ^ 3)) (1 / r ^ 4) r := by
    intro r hr
    have h0 := hpos r hr
    have h1 : HasDerivAt (fun r : ℝ => 3 * r ^ 3) (3 * (3 * r ^ 2)) r := by
      simpa using (hasDerivAt_pow 3 r).const_mul 3
    have h2 := (hasDerivAt_const r (-1 : ℝ)).div h1 (by positivity)
    refine h2.congr_deriv ?_
    field_simp
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    show (-1 : ℝ) / (3 * 1 ^ 3) - -1 / (3 * a ^ 3) = 1 / (3 * a ^ 3) - 1 / 3 by ring]
  linarith

theorem integral_radialCount :
    ∃ D, ∀ T, 1 ≤ T → |(∫ r in (0 : ℝ)..1, radialCount T r) - 4 / (3 * soundSpeed) * Real.log T|
      ≤ D := by
  have hc := soundSpeed_pos
  set A := 4 * (speedB 1 + soundSpeed) ^ 2 / soundSpeed ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 * Real.pi / soundSpeed ^ 2 + (A / 3 + 2 / soundSpeed ^ 3), fun T hT1 => ?_⟩
  have hT : 0 < T := by linarith
  obtain ⟨a, ha0, ha1, ha3, hlog⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ T * a ^ 3 = 1 ∧
      Real.log (1 / a) = 1 / 3 * Real.log T := by
    refine ⟨T ^ (-(1 / 3) : ℝ), Real.rpow_pos_of_pos hT _,
      Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num), ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
      norm_num
      rw [Real.rpow_neg_one]
      exact mul_inv_cancel₀ hT.ne'
    · rw [one_div, Real.log_inv, Real.log_rpow hT]
      ring
  have hi1 := intervalIntegrable_radialCount hT le_rfl ha0.le ha1
  have hi2 := intervalIntegrable_radialCount hT ha0.le ha1 le_rfl
  have hinv : IntervalIntegrable (fun r : ℝ => 4 / soundSpeed * r⁻¹) volume a 1 := by
    refine IntervalIntegrable.const_mul ?_ _
    refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun r hr => ?_)
    rw [Set.uIcc_of_le ha1] at hr
    exact (ha0.trans_le hr.1).ne'
  have h1 : |∫ r in (0 : ℝ)..a, radialCount T r| ≤ 2 * Real.pi / soundSpeed ^ 2 := by
    rw [← Real.norm_eq_abs]
    have h2 : ∀ r ∈ Set.uIoc 0 a, ‖radialCount T r‖ ≤
        2 * Real.pi / soundSpeed ^ 2 * T * a ^ 2 := fun r hr => by
      rw [Set.uIoc_of_le ha0.le] at hr
      rw [Real.norm_of_nonneg (radialCount_nonneg T hr.1.le)]
      refine (radialCount_le hT hr.1).trans ?_
      have := pow_le_pow_left₀ hr.1.le hr.2 2
      gcongr
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h2).trans (le_of_eq ?_)
    rw [sub_zero, abs_of_pos ha0]
    linear_combination 2 * Real.pi / soundSpeed ^ 2 * ha3
  obtain ⟨h4i, h4⟩ := integral_inv_four ha0 ha1
  have h3 : |(∫ r in a..1, radialCount T r) - ∫ r in a..1, 4 / soundSpeed * r⁻¹| ≤
      A / 3 + 2 / soundSpeed ^ 3 := by
    rw [← intervalIntegral.integral_sub hi2 hinv, ← Real.norm_eq_abs]
    have h5 : IntervalIntegrable (fun r : ℝ => A / T * (1 / r ^ 4) + 2 / soundSpeed ^ 3)
        volume a 1 := (h4i.const_mul _).add intervalIntegrable_const
    refine (intervalIntegral.norm_integral_le_of_norm_le ha1 ?_ h5).trans ?_
    · refine Eventually.of_forall fun r hr => ?_
      rw [Real.norm_eq_abs]
      exact radialCount_approx hT (ha0.trans hr.1) hr.2
    · rw [intervalIntegral.integral_add (h4i.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      refine add_le_add ?_ ?_
      · calc A / T * ∫ r in a..1, 1 / r ^ 4 ≤ A / T * (1 / (3 * a ^ 3)) := by gcongr
          _ = A / (3 * (T * a ^ 3)) := by field_simp
          _ = A / 3 := by rw [ha3, mul_one]
      · have : 0 ≤ 2 / soundSpeed ^ 3 := by positivity
        nlinarith
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 one_pos, hlog] at h3
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h6 : (∫ r in (0 : ℝ)..a, radialCount T r) + (∫ r in a..1, radialCount T r) -
      4 / (3 * soundSpeed) * Real.log T = (∫ r in (0 : ℝ)..a, radialCount T r) +
        ((∫ r in a..1, radialCount T r) - 4 / soundSpeed * (1 / 3 * Real.log T)) := by
    field_simp
    ring
  rw [h6]
  exact (abs_add_le _ _).trans (add_le_add h1 h3)

/-- The structure factor on the unit ball. -/
def ballStruct (k : Mom) : ℝ := {k : Mom | eucl k < 1}.indicator struct k

theorem measurable_ballStruct : Measurable ballStruct :=
  continuous_struct.measurable.indicator
    (measurableSet_lt continuous_eucl.measurable measurable_const)

theorem ballStruct_nonneg (k : Mom) : 0 ≤ ballStruct k :=
  Set.indicator_nonneg (fun k _ => struct_nonneg k) k

theorem abs_ballStruct_le (k : Mom) : |ballStruct k| ≤ 16 / (1 + eucl k) ^ 4 := by
  have h0 := eucl_nonneg k
  rw [abs_of_nonneg (ballStruct_nonneg k)]
  by_cases h : eucl k < 1
  · rw [ballStruct, Set.indicator_of_mem (show k ∈ {k : Mom | eucl k < 1} from h),
      le_div_iff₀ (by positivity)]
    have h1 : (1 + eucl k) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 := struct_le_one k
    have h3 := struct_nonneg k
    nlinarith
  · rw [ballStruct, Set.indicator_of_notMem (show k ∉ {k : Mom | eucl k < 1} from h)]
    positivity

theorem integral_ballStruct (hc : eucl v = soundSpeed) (T : ℝ) :
    ∫ k, ballStruct k * kern T (detune v k) =
      2 * Real.pi * ∫ r in (0 : ℝ)..1, radialCount T r := by
  have h0 : 0 < eucl v := hc ▸ soundSpeed_pos
  obtain ⟨e₁, e₂, hv⟩ := exists_frame h0
  have hi := integrable_weight measurable_ballStruct abs_ballStruct_le T v
  have hi2 := (integrable_sph hv h0 hi).integral_prod_left
  have h1 : ∀ r φ, 0 < r → ∫ z, ballStruct (sph v e₁ e₂ ((r, φ), z)) *
      kern T (detune v (sph v e₁ e₂ ((r, φ), z))) ∂cosine =
        (Set.Iio (1 : ℝ)).indicator (fun r => r / speedB r * shell T r) r := by
    intro r φ hr
    have h2 : ∀ᵐ z ∂cosine, ballStruct (sph v e₁ e₂ ((r, φ), z)) *
        kern T (detune v (sph v e₁ e₂ ((r, φ), z))) =
          (Set.Iio (1 : ℝ)).indicator (fun r => r / speedB r) r *
            kern T (r * speedB r - r * soundSpeed * z) := by
      filter_upwards [ae_cosine] with z hz
      have hz' := Set.Ioo_subset_Icc_self hz
      rw [detune_sph hv h0 hr.le hz', hc]
      congr 1
      simp only [ballStruct, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iio, struct_eq,
        eucl_sph hv h0 hr.le hz']
    rw [integral_congr_ae h2, integral_const_mul]
    simp only [Set.indicator_apply, shell]
    split_ifs <;> simp
  rw [integral_sph hv h0 hi, integral_prod _ hi2]
  have h3 : ∀ᵐ r ∂radial, ∫ φ, (∫ z, ballStruct (sph v e₁ e₂ ((r, φ), z)) *
      kern T (detune v (sph v e₁ e₂ ((r, φ), z))) ∂cosine) ∂azimuth =
        2 * Real.pi * (Set.Iio (1 : ℝ)).indicator (fun r => r / speedB r * shell T r) r := by
    filter_upwards [ae_radial] with r hr
    simp_rw [h1 r _ hr]
    rw [integral_const, azimuth, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le
      (by linarith [Real.pi_pos]), smul_eq_mul]
    ring
  rw [integral_congr_ae h3, integral_const_mul, integral_radial]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo, radialCount]
  by_cases h : 0 < r <;> by_cases h' : r < 1 <;> simp [h, h']
  ring

theorem sonic_main (hc : eucl v = soundSpeed) :
    ∃ D, ∀ T, 1 ≤ T → |(∫ k, ballStruct k * kern T (detune v k)) -
      8 * Real.pi / (3 * soundSpeed) * Real.log T| ≤ D := by
  obtain ⟨D, hD⟩ := integral_radialCount
  refine ⟨2 * Real.pi * D, fun T hT => ?_⟩
  have h : (∫ k, ballStruct k * kern T (detune v k)) - 8 * Real.pi / (3 * soundSpeed) * Real.log T =
      2 * Real.pi * ((∫ r in (0 : ℝ)..1, radialCount T r) -
        4 / (3 * soundSpeed) * Real.log T) := by
    rw [integral_ballStruct hc T]; ring
  rw [h, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hD T hT) (by positivity)

end LandauDrag.Drag
