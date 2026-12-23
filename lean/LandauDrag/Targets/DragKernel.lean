-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DragSpherical

@[expose] public section

/-!
# The kernel `2 (1 - cos(T s)) / s²`

Its total mass is `2π T`, it is an approximate identity, and its integral over `[a, b]` with
`0 < a` is `2 (1/a - 1/b)` up to an error `4 / (T a²)`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LandauDrag.Drag

/-- `2 (1 - cos(T s)) / s²`, and `T²` at `s = 0`. -/
def kern (T s : ℝ) : ℝ := if s = 0 then T ^ 2 else 2 * (1 - Real.cos (T * s)) / s ^ 2

theorem kern_of_ne (T : ℝ) {s : ℝ} (hs : s ≠ 0) :
    kern T s = 2 * (1 - Real.cos (T * s)) / s ^ 2 := ite_eq_right hs

theorem kern_nonneg (T s : ℝ) : 0 ≤ kern T s := by
  unfold kern
  split_ifs
  · positivity
  · exact div_nonneg (by linarith [Real.cos_le_one (T * s)]) (sq_nonneg s)

theorem kern_le_sq (T s : ℝ) : kern T s ≤ T ^ 2 := by
  unfold kern
  split_ifs with h
  · exact le_rfl
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := T * s)]

theorem kern_le_div (T : ℝ) {s : ℝ} (hs : s ≠ 0) : kern T s ≤ 4 / s ^ 2 := by
  rw [kern_of_ne T hs]
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (T * s)]) (sq_nonneg s)

theorem measurable_kern (T : ℝ) : Measurable (kern T) := by
  unfold kern
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

theorem kern_scale (T s : ℝ) : kern T s = T ^ 2 * kern 1 (T * s) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp [kern]
  rcases eq_or_ne s 0 with rfl | hs
  · simp [kern]
  · rw [kern_of_ne T hs, kern_of_ne 1 (mul_ne_zero hT hs), one_mul]
    field_simp

theorem kern_abs (s : ℝ) : kern 1 |s| = kern 1 s := by
  simp only [kern, abs_eq_zero, sq_abs, one_mul, Real.cos_abs]

/-! ### The total mass -/

theorem integral_mul_exp {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-(x * t))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(x * t)) = 1 / x ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := x) two_pos hx
  have h1 : ∀ t : ℝ, t ^ ((2 : ℝ) - 1) = t := fun t => by norm_num
  simp_rw [h1] at h
  have h2 : (1 / x) ^ (2 : ℝ) * Real.Gamma 2 = 1 / x ^ 2 := by
    rw [Real.Gamma_two, mul_one, Real.rpow_two, div_pow, one_pow]
  rw [h2] at h
  refine ⟨?_, h⟩
  by_contra hn
  rw [integral_undef hn] at h
  have : 0 < 1 / x ^ 2 := by positivity
  linarith

theorem integral_cos_exp {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => (1 - Real.cos x) * Real.exp (-(x * t))) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.cos x) * Real.exp (-(x * t)) = 1 / t - t / (1 + t ^ 2) := by
  have ha : (-(t : ℂ) + Complex.I).re < 0 := by simpa using ht
  have h1 := integrableOn_exp_mul_complex_Ioi ha 0
  have h2 := integral_exp_mul_complex_Ioi ha 0
  have h3 := integrableOn_exp_mul_Ioi (neg_lt_zero.2 ht) 0
  have h4 := integral_exp_mul_Ioi (neg_lt_zero.2 ht) 0
  have h5 : ∀ x : ℝ, (Complex.exp ((-(t : ℂ) + Complex.I) * x)).re =
      Real.cos x * Real.exp (-(x * t)) := by
    intro x
    rw [Complex.exp_re]
    simp [mul_comm]
  have h6 : IntegrableOn (fun x : ℝ => Real.cos x * Real.exp (-(x * t))) (Set.Ioi 0) := by
    have := h1.re
    refine this.congr (Eventually.of_forall fun x => ?_)
    exact h5 x
  have h7 : ∫ x in Set.Ioi (0 : ℝ), Real.cos x * Real.exp (-(x * t)) = t / (1 + t ^ 2) := by
    have h8 := congrArg Complex.re h2
    have h9 := integral_re h1
    simp only [RCLike.re_to_complex] at h9
    rw [← h9] at h8
    simp_rw [h5] at h8
    rw [h8]
    have : (1 + t ^ 2) ≠ 0 := by positivity
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.div_re, Complex.neg_re,
      Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.neg_im,
      Complex.one_im, Complex.normSq_apply, Complex.add_im, Complex.ofReal_im, Complex.I_im]
    field_simp
    ring
  have h10 : ∀ x : ℝ, (1 - Real.cos x) * Real.exp (-(x * t)) =
      Real.exp (-t * x) - Real.cos x * Real.exp (-(x * t)) := fun x => by
    rw [show -t * x = -(x * t) by ring]; ring
  simp_rw [h10]
  refine ⟨h3.sub h6, ?_⟩
  rw [integral_sub h3 h6, h7, h4]
  simp

theorem lintegral_kern_half :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos x) * (1 / x ^ 2)) =
      ENNReal.ofReal (Real.pi / 2) := by
  have hm : Measurable (Function.uncurry fun x t : ℝ =>
      ENNReal.ofReal ((1 - Real.cos x) * (t * Real.exp (-(x * t))))) := by
    unfold Function.uncurry; fun_prop
  calc ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos x) * (1 / x ^ 2))
      = ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((1 - Real.cos x) * (t * Real.exp (-(x * t)))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
        have hc : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
        rw [← (integral_mul_exp hx).2, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal ((integral_mul_exp hx).1.const_mul _)]
        exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => by
          positivity)
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((1 - Real.cos x) * (t * Real.exp (-(x * t)))) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t ^ 2)⁻¹) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have h1 : ∀ x : ℝ, (1 - Real.cos x) * (t * Real.exp (-(x * t))) =
            t * ((1 - Real.cos x) * Real.exp (-(x * t))) := fun x => by ring
        have h2 : (1 + t ^ 2)⁻¹ = t * (1 / t - t / (1 + t ^ 2)) := by
          have : (1 + t ^ 2) ≠ 0 := by positivity
          field_simp
          ring
        simp_rw [h1]
        rw [h2, ← (integral_cos_exp ht).2, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal ((integral_cos_exp ht).1.const_mul _)]
        exact Eventually.of_forall fun x => mul_nonneg ht.le
          (mul_nonneg (by linarith [Real.cos_le_one x]) (Real.exp_pos _).le)
    _ = ENNReal.ofReal (Real.pi / 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq.integrableOn
          (Eventually.of_forall fun t => by positivity), integral_Ioi_inv_one_add_sq,
          Real.arctan_zero, sub_zero]

theorem integral_kern_half :
    ∫ x in Set.Ioi (0 : ℝ), kern 1 x = Real.pi := by
  have h1 : ∫ x in Set.Ioi (0 : ℝ), (1 - Real.cos x) * (1 / x ^ 2) = Real.pi / 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae, lintegral_kern_half, ENNReal.toReal_ofReal]
    · positivity
    · exact Eventually.of_forall fun x => mul_nonneg (by linarith [Real.cos_le_one x])
        (by positivity)
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  have h2 : ∫ x in Set.Ioi (0 : ℝ), kern 1 x =
      ∫ x in Set.Ioi (0 : ℝ), 2 * ((1 - Real.cos x) * (1 / x ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    rw [kern_of_ne 1 hx.ne', one_mul]
    ring
  rw [h2, integral_const_mul, h1]
  ring

theorem integral_kern_one : ∫ s, kern 1 s = 2 * Real.pi := by
  rw [← integral_kern_half, ← integral_comp_abs]
  simp_rw [kern_abs]

theorem integrable_kern_one : Integrable (kern 1) := by
  by_contra h
  have h1 := integral_kern_one
  rw [integral_undef h] at h1
  linarith [Real.pi_pos]

theorem integrable_kern {T : ℝ} (hT : 0 < T) : Integrable (kern T) := by
  have h : kern T = fun s => T ^ 2 * kern 1 (T * s) := funext (kern_scale T)
  rw [h]
  exact (integrable_kern_one.comp_mul_left' hT.ne').const_mul _

theorem integral_kern {T : ℝ} (hT : 0 < T) : ∫ s, kern T s = 2 * Real.pi * T := by
  simp_rw [kern_scale T]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun s => kern 1 s), integral_kern_one,
    abs_of_pos (inv_pos.2 hT), smul_eq_mul]
  field_simp

/-- The kernel along a line. -/
theorem integral_kern_line {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (a : ℝ) :
    Integrable (fun z => kern T (a - c * z)) ∧
      ∫ z, kern T (a - c * z) = 2 * Real.pi * T / c := by
  constructor
  · exact ((integrable_kern hT).comp_sub_left a).comp_mul_left' hc.ne'
  · rw [Measure.integral_comp_mul_left (fun y => kern T (a - y)) c,
      integral_sub_left_eq_self (kern T) volume a, integral_kern hT, abs_of_pos (inv_pos.2 hc),
      smul_eq_mul]
    field_simp

/-- The kernel is an approximate identity along a line. -/
theorem tendsto_kern_line {c : ℝ} (hc : 0 < c) (x₀ : ℝ) {g : ℝ → ℝ} (hg : Integrable g)
    (hg0 : ContinuousAt g x₀) :
    Tendsto (fun T => (∫ z, g z * kern T (c * (x₀ - z))) / T) atTop
      (𝓝 (2 * Real.pi / c * g x₀)) := by
  have h1 : Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * (kern 1 x / (2 * Real.pi)))
      (Bornology.cobounded ℝ) (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => 4 / (2 * Real.pi) * ‖x‖⁻¹) (Bornology.cobounded ℝ) (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℝ))).const_mul
        (4 / (2 * Real.pi))
    refine squeeze_zero' (Eventually.of_forall fun x => ?_) ?_ h2
    · exact mul_nonneg (by positivity) (div_nonneg (kern_nonneg _ _) (by positivity))
    · filter_upwards [(tendsto_norm_cobounded_atTop (E := ℝ)).eventually_gt_atTop 0] with x hx
      have hx0 : x ≠ 0 := norm_pos_iff.1 hx
      have h3 := kern_le_div 1 hx0
      rw [Module.finrank_self, pow_one]
      calc ‖x‖ * (kern 1 x / (2 * Real.pi)) ≤ ‖x‖ * (4 / x ^ 2 / (2 * Real.pi)) := by gcongr
        _ = 4 / (2 * Real.pi) * ‖x‖⁻¹ := by
          rw [← sq_abs, ← Real.norm_eq_abs]
          field_simp
  have h2 := tendsto_integral_comp_smul_smul_of_integrable' (μ := (volume : Measure ℝ))
    (φ := fun x => kern 1 x / (2 * Real.pi))
    (fun x => div_nonneg (kern_nonneg _ _) (by positivity))
    (by rw [integral_div, integral_kern_one, div_self (by positivity)]) h1 hg hg0
  have h3 : Tendsto (fun T : ℝ => T * c) atTop atTop := tendsto_id.atTop_mul_const hc
  have h4 := (h2.comp h3).const_mul (2 * Real.pi / c)
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp, Module.finrank_self, pow_one, smul_eq_mul]
  rw [← integral_const_mul, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [kern_scale T (c * (x₀ - z)), mul_assoc T c]
  field_simp

/-! ### The integral away from zero -/

theorem kern_antideriv {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    HasDerivAt (fun s => -2 / s - 2 * Real.sin (T * s) / (T * s ^ 2))
      (kern T s + 4 * Real.sin (T * s) / (T * s ^ 3)) s := by
  have h1 : HasDerivAt (fun s : ℝ => T * s) T s := by simpa using (hasDerivAt_id s).const_mul T
  have h2 : HasDerivAt (fun s : ℝ => 2 * Real.sin (T * s)) (2 * (Real.cos (T * s) * T)) s :=
    h1.sin.const_mul 2
  have h3 : HasDerivAt (fun s : ℝ => T * s ^ 2) (T * (2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_mul T
  have h4 : HasDerivAt (fun s : ℝ => -2 / s) (2 / s ^ 2) s := by
    have := (hasDerivAt_inv hs.ne').const_mul (-2)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · field_simp
    · simp [div_eq_mul_inv]
  have h5 := h4.sub (h2.div h3 (by positivity))
  refine h5.congr_deriv ?_
  rw [kern_of_ne T hs.ne']
  field_simp
  ring

theorem cube_antideriv {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    HasDerivAt (fun s => -2 / (T * s ^ 2)) (4 / (T * s ^ 3)) s := by
  have h3 : HasDerivAt (fun s : ℝ => T * s ^ 2) (T * (2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_mul T
  have h5 := (hasDerivAt_const s (-2 : ℝ)).div h3 (by positivity)
  refine h5.congr_deriv ?_
  field_simp
  ring

theorem continuousOn_kern {T a b : ℝ} (ha : 0 < a) : ContinuousOn (kern T) (Set.Icc a b) := by
  have h : ContinuousOn (fun s => 2 * (1 - Real.cos (T * s)) / s ^ 2) (Set.Icc a b) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => (pow_pos (ha.trans_le hs.1) 2).ne'
  exact h.congr fun s hs => kern_of_ne T (ha.trans_le hs.1).ne'

theorem integral_kern_away {T a b : ℝ} (hT : 0 < T) (ha : 0 < a) (hab : a ≤ b) :
    |(∫ s in a..b, kern T s) - 2 * (1 / a - 1 / b)| ≤ 4 / (T * a ^ 2) := by
  have hpos : ∀ s ∈ Set.uIcc a b, 0 < s := fun s hs => by
    rw [Set.uIcc_of_le hab] at hs; exact ha.trans_le hs.1
  have hk : IntervalIntegrable (kern T) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]; exact continuousOn_kern ha
  have hc : ContinuousOn (fun s => 4 / (T * s ^ 3)) (Set.uIcc a b) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => by
      have := hpos s hs; positivity
  have hs : ContinuousOn (fun s => 4 * Real.sin (T * s) / (T * s ^ 3)) (Set.uIcc a b) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => by
      have := hpos s hs; positivity
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => kern_antideriv hT (hpos s hs)) (hk.add hs.intervalIntegrable)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => cube_antideriv hT (hpos s hs)) hc.intervalIntegrable
  rw [intervalIntegral.integral_add hk hs.intervalIntegrable] at h1
  have h3 : |∫ s in a..b, 4 * Real.sin (T * s) / (T * s ^ 3)| ≤ ∫ s in a..b, 4 / (T * s ^ 3) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      ((ae_restrict_iff' measurableSet_Ioc).1 ?_) hc.intervalIntegrable
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    have hs0 : 0 < s := ha.trans hs.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < T * s ^ 3), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    gcongr
    nlinarith [Real.abs_sin_le_one (T * s)]
  have hb : 0 < b := ha.trans_le hab
  have h4 : ∀ x : ℝ, 0 < x → |2 * Real.sin (T * x) / (T * x ^ 2)| ≤ 2 / (T * x ^ 2) := by
    intro x hx
    rw [abs_div, abs_of_pos (by positivity : 0 < T * x ^ 2), abs_mul, abs_two]
    gcongr
    nlinarith [Real.abs_sin_le_one (T * x)]
  have h5 := abs_le.1 (h4 a ha)
  have h6 := abs_le.1 (h4 b hb)
  rw [h2] at h3
  have h7 := abs_le.1 h3
  have h8 : 4 / (T * a ^ 2) = 2 * (2 / (T * a ^ 2)) := by ring
  have h9 : -2 / (T * b ^ 2) = -(2 / (T * b ^ 2)) := by ring
  have h10 : -2 / (T * a ^ 2) = -(2 / (T * a ^ 2)) := by ring
  have h11 : 2 * (1 / a - 1 / b) = -2 / b - -2 / a := by ring
  rw [h8, h11, abs_le]
  rw [h9, h10] at h7
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]

end LandauDrag.Drag
