-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DragPeak

@[expose] public section

/-!
# The sine integral

The sine integral `Si(x) = ∫_0^x sin t / t dt` is odd, bounded, and tends to `π / 2` at infinity.
Integration by parts against `Si` gives the long-time limit of an angular integral with the kernel
`2 sin(T s) / s`, where `s = A - c cos θ`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LandauDrag.ForceProof

open Drag

/-! ### The sine integral -/

/-- The sine integral `∫_0^x sin t / t dt`. -/
def si (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.sinc t

theorem hasDerivAt_si (x : ℝ) : HasDerivAt si (Real.sinc x) x :=
  intervalIntegral.integral_hasDerivAt_right (Real.continuous_sinc.intervalIntegrable _ _)
    Real.continuous_sinc.stronglyMeasurable.stronglyMeasurableAtFilter
    Real.continuous_sinc.continuousAt

theorem continuous_si : Continuous si :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_si x).continuousAt

theorem si_neg (x : ℝ) : si (-x) = -si x := by
  have h := intervalIntegral.integral_comp_neg (a := x) (b := 0) Real.sinc
  simp only [Real.sinc_neg, neg_zero] at h
  rw [si, si, ← h, intervalIntegral.integral_symm]

/-- The kernel at time one is the square of `sin(s/2) / (s/2)`. -/
theorem kern_eq_sinc (s : ℝ) : kern 1 s = Real.sinc (s / 2) ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [kern]
  · rw [kern_of_ne 1 hs, Real.sinc_of_ne_zero (div_ne_zero hs two_ne_zero), one_mul, div_pow,
      Real.sin_sq_eq_half_sub, mul_div_cancel₀ s two_ne_zero]
    field_simp

theorem continuous_kern_one : Continuous (kern 1) := by
  rw [funext kern_eq_sinc]
  exact (Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2

/-- The function `(1 - cos s) / s`. -/
theorem hasDerivAt_verse {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => s / 2 * kern 1 s) (Real.sinc s - kern 1 s / 2) s := by
  have h1 : HasDerivAt (fun s : ℝ => (1 - Real.cos s) / s)
      ((Real.sin s * s - (1 - Real.cos s) * 1) / s ^ 2) s := by
    refine HasDerivAt.div ?_ (hasDerivAt_id' s) hs.ne'
    simpa using (Real.hasDerivAt_cos s).const_sub 1
  have h2 : (fun s => s / 2 * kern 1 s) =ᶠ[𝓝 s] fun s : ℝ => (1 - Real.cos s) / s := by
    filter_upwards [lt_mem_nhds hs] with x hx
    rw [kern_of_ne 1 hx.ne', one_mul]
    field_simp
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  rw [kern_of_ne 1 hs.ne', one_mul, Real.sinc_of_ne_zero hs.ne']
  field_simp

/-- The sine integral in terms of the integrable kernel. -/
theorem si_eq {x : ℝ} (hx : 0 ≤ x) :
    si x = x / 2 * kern 1 x + (∫ s in (0 : ℝ)..x, kern 1 s) / 2 := by
  have hk := continuous_kern_one
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (f := fun s => s / 2 * kern 1 s) (f' := fun s => Real.sinc s - kern 1 s / 2)
    (Continuous.continuousOn (by fun_prop)) (fun s hs => hasDerivAt_verse hs.1)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Real.continuous_sinc.intervalIntegrable _ _)
    ((hk.div_const 2).intervalIntegrable _ _), intervalIntegral.integral_div] at h1
  simp only [zero_div, zero_mul, sub_zero] at h1
  rw [si]
  linarith

theorem verse_le {x : ℝ} (hx : 0 < x) : x / 2 * kern 1 x ≤ 2 / x := by
  have h := mul_le_mul_of_nonneg_left (kern_le_div 1 hx.ne') (by positivity : 0 ≤ x / 2)
  refine h.trans (le_of_eq ?_)
  field_simp
  norm_num

theorem abs_si_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : |si x| ≤ 1 + Real.pi / 2 := by
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..x, kern 1 s :=
    intervalIntegral.integral_nonneg hx fun s _ => kern_nonneg 1 s
  have h2 : ∫ s in (0 : ℝ)..x, kern 1 s ≤ Real.pi := by
    rw [← integral_kern_half, intervalIntegral.integral_of_le hx]
    exact setIntegral_mono_set integrable_kern_one.integrableOn
      (Eventually.of_forall fun s => kern_nonneg 1 s) Set.Ioc_subset_Ioi_self.eventuallyLE
  have h3 : 0 ≤ x / 2 * kern 1 x := mul_nonneg (by positivity) (kern_nonneg _ _)
  have h4 : x / 2 * kern 1 x ≤ 1 := by
    rcases le_or_gt x 2 with h | h
    · have h5 := kern_le_sq 1 x
      have h6 := kern_nonneg 1 x
      nlinarith
    · exact (verse_le (by linarith)).trans ((div_le_one (by linarith)).2 h.le)
  rw [si_eq hx, abs_of_nonneg (by positivity)]
  linarith

theorem abs_si_le (x : ℝ) : |si x| ≤ 1 + Real.pi / 2 := by
  rcases le_total 0 x with h | h
  · exact abs_si_le_of_nonneg h
  · have h1 := abs_si_le_of_nonneg (neg_nonneg.2 h)
    rwa [si_neg, abs_neg] at h1

/-- The Dirichlet integral. -/
theorem tendsto_si : Tendsto si atTop (𝓝 (Real.pi / 2)) := by
  have h1 : Tendsto (fun x : ℝ => ∫ s in (0 : ℝ)..x, kern 1 s) atTop (𝓝 Real.pi) := by
    rw [← integral_kern_half]
    exact intervalIntegral_tendsto_integral_Ioi 0 integrable_kern_one.integrableOn tendsto_id
  have h2 : Tendsto (fun x : ℝ => x / 2 * kern 1 x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto
      (fun x : ℝ => 2 / x) atTop (𝓝 0))
    · filter_upwards [eventually_ge_atTop 0] with x hx
      exact mul_nonneg (by positivity) (kern_nonneg _ _)
    · filter_upwards [eventually_gt_atTop 0] with x hx using verse_le hx
  have h3 := h2.add (h1.div_const 2)
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx using (si_eq hx).symm

theorem tendsto_si_mul {s : ℝ} (hs : 0 < s) :
    Tendsto (fun T => si (T * s)) atTop (𝓝 (Real.pi / 2)) :=
  tendsto_si.comp (tendsto_id.atTop_mul_const hs)

theorem tendsto_si_mul_neg {s : ℝ} (hs : s < 0) :
    Tendsto (fun T => si (T * s)) atTop (𝓝 (-(Real.pi / 2))) := by
  refine (tendsto_si_mul (neg_pos.2 hs)).neg.congr fun T => ?_
  rw [mul_neg, si_neg, neg_neg]

/-! ### The angular integral -/

section Angle

variable {g g' : ℝ → ℝ}

/-- On an interval where the phase velocity `s` is positive, the sine integral is a constant in the
limit. -/
theorem tendsto_piece (hg : ∀ θ, HasDerivAt g (g' θ) θ) (hg' : Continuous g') {s : ℝ → ℝ}
    (hs : Continuous s) {a b : ℝ} (hab : a ≤ b) (hpos : ∀ θ ∈ Set.Ioo a b, 0 < s θ) :
    Tendsto (fun T => ∫ θ in a..b, g' θ * si (T * s θ)) atTop
      (𝓝 (Real.pi / 2 * (g b - g a))) := by
  have h1 : Real.pi / 2 * (g b - g a) = ∫ θ in a..b, g' θ * (Real.pi / 2) := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hg θ) (hg'.intervalIntegrable _ _),
      mul_comm]
  rw [h1]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun θ => |g' θ| * (1 + Real.pi / 2)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun T => Continuous.aestronglyMeasurable ?_
    exact hg'.mul (continuous_si.comp (continuous_const.mul hs))
  · refine Eventually.of_forall fun T => Eventually.of_forall fun θ _ => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_si_le _) (abs_nonneg _)
  · exact (hg'.abs.mul continuous_const).intervalIntegrable _ _
  · have h2 : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ b := compl_mem_ae_iff.2 (measure_singleton b)
    filter_upwards [h2] with θ h3 h4
    rw [Set.uIoc_of_le hab] at h4
    exact (tendsto_si_mul (hpos θ ⟨h4.1, lt_of_le_of_ne h4.2 h3⟩)).const_mul _

theorem tendsto_piece_neg (hg : ∀ θ, HasDerivAt g (g' θ) θ) (hg' : Continuous g') {s : ℝ → ℝ}
    (hs : Continuous s) {a b : ℝ} (hab : a ≤ b) (hneg : ∀ θ ∈ Set.Ioo a b, s θ < 0) :
    Tendsto (fun T => ∫ θ in a..b, g' θ * si (T * s θ)) atTop
      (𝓝 (-(Real.pi / 2 * (g b - g a)))) := by
  refine (tendsto_piece hg hg' hs.neg hab fun θ hθ => neg_pos.2 (hneg θ hθ)).neg.congr fun T => ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [Pi.neg_apply, mul_neg, si_neg]
  ring

/-- Integration by parts in the polar angle. -/
theorem angular_parts (hg : ∀ θ, HasDerivAt g (g' θ) θ) (hg' : Continuous g') {A c : ℝ}
    (hc : c ≠ 0) (T : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, g θ * (2 * T * Real.sinc (T * (A - c * Real.cos θ)) * Real.sin θ) =
      2 / c * (g Real.pi * si (T * (A + c)) - g 0 * si (T * (A - c)) -
        ∫ θ in (0 : ℝ)..Real.pi, g' θ * si (T * (A - c * Real.cos θ))) := by
  have h1 : ∀ θ : ℝ, HasDerivAt (fun θ => 2 / c * si (T * (A - c * Real.cos θ)))
      (2 * T * Real.sinc (T * (A - c * Real.cos θ)) * Real.sin θ) θ := fun θ => by
    have h2 : HasDerivAt (fun θ => T * (A - c * Real.cos θ)) (T * (-(c * -Real.sin θ))) θ :=
      (((Real.hasDerivAt_cos θ).const_mul c).const_sub A).const_mul T
    refine (((hasDerivAt_si _).comp θ h2).const_mul (2 / c)).congr_deriv ?_
    field_simp
  have h3 : Continuous fun θ : ℝ => 2 * T * Real.sinc (T * (A - c * Real.cos θ)) * Real.sin θ := by
    fun_prop
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun θ _ => hg θ) (fun θ _ => h1 θ)
    (hg'.intervalIntegrable _ _) (h3.intervalIntegrable _ _)]
  have h4 : ∫ θ in (0 : ℝ)..Real.pi, g' θ * (2 / c * si (T * (A - c * Real.cos θ))) =
      2 / c * ∫ θ in (0 : ℝ)..Real.pi, g' θ * si (T * (A - c * Real.cos θ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring
  rw [h4, Real.cos_pi, Real.cos_zero, show A - c * -1 = A + c by ring, mul_one]
  ring

/-- The bound for the angular integral, uniform in the time. -/
theorem angular_bound (hg : ∀ θ, HasDerivAt g (g' θ) θ) (hg' : Continuous g') {A c a : ℝ}
    (hc : 0 < c) (h0 : ∀ θ ∈ Set.Icc 0 Real.pi, |g θ| ≤ a)
    (h1 : ∀ θ ∈ Set.Icc 0 Real.pi, |g' θ| ≤ a) (T : ℝ) :
    |∫ θ in (0 : ℝ)..Real.pi, g θ *
        (2 * T * Real.sinc (T * (A - c * Real.cos θ)) * Real.sin θ)| ≤
      2 / c * ((1 + Real.pi / 2) * (2 + Real.pi) * a) := by
  have hpi := Real.pi_pos
  have ha : 0 ≤ a := (abs_nonneg _).trans (h0 0 ⟨le_rfl, hpi.le⟩)
  rw [angular_parts hg hg' hc.ne', abs_mul, abs_of_pos (by positivity : 0 < 2 / c)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : ∀ θ ∈ Set.Icc 0 Real.pi, ∀ y, |g θ * si y| ≤ a * (1 + Real.pi / 2) := fun θ hθ y => by
    rw [abs_mul]
    exact mul_le_mul (h0 θ hθ) (abs_si_le y) (abs_nonneg _) ha
  have h3 : |∫ θ in (0 : ℝ)..Real.pi, g' θ * si (T * (A - c * Real.cos θ))| ≤
      a * (1 + Real.pi / 2) * |Real.pi - 0| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
    rw [Set.uIoc_of_le hpi.le] at hθ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (h1 θ (Set.Ioc_subset_Icc_self hθ)) (abs_si_le _) (abs_nonneg _) ha
  rw [sub_zero, abs_of_pos hpi] at h3
  have h4 := h2 Real.pi ⟨hpi.le, le_rfl⟩ (T * (A + c))
  have h5 := h2 0 ⟨le_rfl, hpi.le⟩ (T * (A - c))
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h4 h5)) h3).trans
    (le_of_eq ?_))
  ring

/-- No resonance: the angular integral tends to zero. -/
theorem angular_zero (hg : ∀ θ, HasDerivAt g (g' θ) θ) (hg' : Continuous g') {A c : ℝ}
    (hc : 0 < c) (hA : c < A) :
    Tendsto (fun T => ∫ θ in (0 : ℝ)..Real.pi, g θ *
      (2 * T * Real.sinc (T * (A - c * Real.cos θ)) * Real.sin θ)) atTop (𝓝 0) := by
  simp_rw [angular_parts hg hg' hc.ne']
  have h1 := tendsto_piece hg hg' (s := fun θ => A - c * Real.cos θ) (by fun_prop) Real.pi_pos.le
    fun θ _ => by nlinarith [Real.cos_le_one θ]
  have h2 := ((((tendsto_si_mul (by linarith : 0 < A + c)).const_mul (g Real.pi)).sub
    ((tendsto_si_mul (by linarith : 0 < A - c)).const_mul (g 0))).sub h1).const_mul (2 / c)
  convert h2 using 2
  ring

/-- **The Dirichlet integral at the resonance** `A = c cos θ`. -/
theorem angular_resonance (hg : ∀ θ, HasDerivAt g (g' θ) θ) (hg' : Continuous g') {A c : ℝ}
    (hc : 0 < c) (hA : -c < A) (hA' : A < c) :
    Tendsto (fun T => ∫ θ in (0 : ℝ)..Real.pi, g θ *
      (2 * T * Real.sinc (T * (A - c * Real.cos θ)) * Real.sin θ)) atTop
      (𝓝 (2 * Real.pi / c * g (Real.arccos (A / c)))) := by
  set θ₀ := Real.arccos (A / c) with hθ₀
  have hcos : Real.cos θ₀ = A / c :=
    Real.cos_arccos ((le_div_iff₀ hc).2 (by linarith)) ((div_le_one hc).2 hA'.le)
  have h0 : 0 ≤ θ₀ := Real.arccos_nonneg _
  have hpi : θ₀ ≤ Real.pi := Real.arccos_le_pi _
  have hs : Continuous fun θ => A - c * Real.cos θ := by fun_prop
  have hA0 : A = c * Real.cos θ₀ := by rw [hcos]; field_simp
  have h1 := tendsto_piece_neg hg hg' hs h0 fun θ hθ => by
    have h2 := Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le.trans hpi⟩ ⟨h0, hpi⟩ hθ.2
    rw [hA0]
    nlinarith
  have h2 := tendsto_piece hg hg' hs hpi fun θ hθ => by
    have h2 := Real.strictAntiOn_cos ⟨h0, hpi⟩ ⟨h0.trans hθ.1.le, hθ.2.le⟩ hθ.1
    rw [hA0]
    nlinarith
  have h3 := ((((tendsto_si_mul (by linarith : 0 < A + c)).const_mul (g Real.pi)).sub
    ((tendsto_si_mul_neg (by linarith : A - c < 0)).const_mul (g 0))).sub
      (h1.add h2)).const_mul (2 / c)
  have h4 : 2 * Real.pi / c * g θ₀ = 2 / c * (g Real.pi * (Real.pi / 2) - g 0 * -(Real.pi / 2) -
      (-(Real.pi / 2 * (g θ₀ - g 0)) + Real.pi / 2 * (g Real.pi - g θ₀))) := by
    field_simp
    ring
  rw [h4]
  refine h3.congr fun T => ?_
  · rw [angular_parts hg hg' hc.ne']
    have hi : ∀ a b, IntervalIntegrable (fun θ => g' θ * si (T * (A - c * Real.cos θ))) volume a b :=
      fun a b => (hg'.mul (continuous_si.comp (continuous_const.mul hs))).intervalIntegrable a b
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

end Angle

end LandauDrag.ForceProof
