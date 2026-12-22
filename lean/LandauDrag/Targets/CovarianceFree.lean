-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.StaticSetup
public import LandauDrag.Targets.FreeFourier
public import LandauDrag.Targets.CovarianceHeat

@[expose] public section

/-!
# The heat form on the free side

The quadratic form of the free heat semigroup in momentum space is a double integral with the
Gaussian kernel. Plancherel's identity and the gradient form follow from Mathlib's Fourier
transform.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Cov

/-- The phase `e^{-ip·x}`. -/
def wave (p x : Fin 3 → ℝ) : ℂ := Complex.exp (-(∑ a, p a * x a : ℝ) * Complex.I)

theorem norm_wave (p x : Fin 3 → ℝ) : ‖wave p x‖ = 1 := by
  rw [wave, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem continuous_wave : Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => wave z.1 z.2 := by
  unfold wave; fun_prop

theorem conj_wave (p x : Fin 3 → ℝ) : conj (wave p x) = wave p (-x) := by
  rw [wave, wave, ← Complex.exp_conj]
  congr 1
  simp

theorem wave_mul (p x x' : Fin 3 → ℝ) : wave p x * conj (wave p x') = wave p (x - x') := by
  rw [conj_wave, wave, wave, wave, ← Complex.exp_add]
  congr 1
  simp only [Pi.neg_apply, Pi.sub_apply, mul_sub, mul_neg, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  push_cast; ring

/-- The square of the Fourier transform as a double integral. -/
theorem fourier_sq (f : (Fin 3 → ℝ) → ℝ) (p : Mom) :
    ((‖fourier f p‖ ^ 2 : ℝ) : ℂ) =
      ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ), wave p (z.1 - z.2) * ((f z.1 * f z.2 : ℝ) : ℂ) := by
  have h1 : fourier f p = ∫ x, wave p x * f x := rfl
  have h2 : conj (fourier f p) = ∫ x, conj (wave p x) * f x := by
    rw [h1, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_ofReal]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, h2, h1, Measure.volume_eq_prod,
    ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← wave_mul]
  push_cast; ring

/-- The Gaussian Fourier integral. -/
theorem integral_gauss {t : ℝ} (ht : 0 < t) (u : Fin 3 → ℝ) :
    ∫ p : Mom, ((Real.exp (-(t * eucl p ^ 2)) : ℝ) : ℂ) * wave p u ∂dbar =
      ((∏ a, heatG t (u a) : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have h1 : ∀ p : Mom, ((Real.exp (-(t * eucl p ^ 2)) : ℝ) : ℂ) * wave p u =
      Complex.exp (-∑ i, (t : ℂ) * (p i : ℂ) ^ 2 + ∑ i, (-(u i) * Complex.I : ℂ) * p i) := by
    intro p
    rw [wave, FreeFourier.eucl_sq, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [h1]
  rw [dbar, integral_smul_nnreal_measure,
    GaussianFourier.integral_cexp_neg_sum_mul_add (fun _ => by simpa using ht)]
  have h2 : ∀ a, ((Real.pi : ℂ) / t) ^ (1 / 2 : ℂ) *
      Complex.exp ((-(u a) * Complex.I : ℂ) ^ 2 / (4 * t)) =
        ((2 * Real.pi * heatG t (u a) : ℝ) : ℂ) := by
    intro a
    have h3 : ((Real.pi : ℂ) / t) ^ (1 / 2 : ℂ) = ((√(Real.pi / t) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      norm_num
    have h4 : (-(u a) * Complex.I : ℂ) ^ 2 / (4 * t) = ((-((u a) ^ 2 / (4 * t)) : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    have h5 : √(Real.pi / t) = 2 * Real.pi * (√(4 * Real.pi * t))⁻¹ := by
      rw [show Real.pi / t = (2 * Real.pi) ^ 2 / (4 * Real.pi * t) by field_simp; ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), div_eq_mul_inv]
    rw [h3, h4, ← Complex.ofReal_exp, ← Complex.ofReal_mul, h5, heatG]
    congr 1; ring
  simp_rw [h2]
  rw [← Complex.ofReal_prod, NNReal.smul_def, Real.coe_toNNReal _ (by positivity),
    Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

theorem integrable_gauss {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : Mom => Real.exp (-(t * eucl p ^ 2))) dbar := by
  have h1 := (GaussianFourier.integrable_cexp_neg_sum_mul_add (ι := Fin 3) (b := fun _ => (t : ℂ))
    (fun _ => by simpa using ht) fun _ => 0).norm
  have h2 : Integrable (fun p : Mom => Real.exp (-(t * eucl p ^ 2))) volume := by
    refine h1.congr (Eventually.of_forall fun p => ?_)
    simp only
    rw [Complex.norm_exp, FreeFourier.eucl_sq]
    congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero, Complex.neg_re, Complex.re_sum,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold dbar
  exact h2.smul_measure_nnreal

/-- **The free heat form.** -/
theorem free_heat {t : ℝ} (ht : 0 < t) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ∫ p : Mom, Real.exp (-(t * eucl p ^ 2)) * ‖fourier f p‖ ^ 2 ∂dbar =
      ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ), f z.1 * f z.2 * ∏ a, heatG t (z.1 a - z.2 a) := by
  have hfi : Integrable f := hf.1.continuous.integrable_of_hasCompactSupport hf.2
  have hff : Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => f z.1 * f z.2) volume := by
    rw [Measure.volume_eq_prod]; exact hfi.mul_prod hfi
  set F : Mom → (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℂ := fun p z =>
    wave p (z.1 - z.2) * (((Real.exp (-(t * eucl p ^ 2)) * (f z.1 * f z.2) : ℝ)) : ℂ) with hF
  have hint : Integrable (Function.uncurry F) (dbar.prod volume) := by
    have h1 : Integrable (fun w : Mom × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) =>
        ((Real.exp (-(t * eucl w.1 ^ 2)) * (f w.2.1 * f w.2.2) : ℝ) : ℂ)) (dbar.prod volume) :=
      ((integrable_gauss ht).mul_prod hff).ofReal
    refine h1.bdd_mul (c := 1) (Continuous.aestronglyMeasurable ?_)
      (Eventually.of_forall fun w => (norm_wave _ _).le)
    exact continuous_wave.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))
  have h2 := integral_integral_swap hint
  have h3 : ∀ p, ∫ z, F p z =
      ((Real.exp (-(t * eucl p ^ 2)) * ‖fourier f p‖ ^ 2 : ℝ) : ℂ) := by
    intro p
    rw [Complex.ofReal_mul, fourier_sq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hF]
    push_cast; ring
  have h4 : ∀ z : (Fin 3 → ℝ) × (Fin 3 → ℝ), ∫ p, F p z ∂dbar =
      ((f z.1 * f z.2 * ∏ a, heatG t (z.1 a - z.2 a) : ℝ) : ℂ) := by
    intro z
    have h5 := integral_gauss ht (z.1 - z.2)
    simp only [Pi.sub_apply] at h5
    rw [Complex.ofReal_mul, ← h5, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hF]
    push_cast; ring
  simp_rw [h3, h4] at h2
  rw [integral_complex_ofReal, integral_complex_ofReal] at h2
  exact_mod_cast h2

/-! ### Plancherel -/

theorem integrable_fourier_sq {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    Integrable (fun p => ‖fourier f p‖ ^ 2) dbar := by
  simpa using (FreeFourier.memLp_fourier hf).integrable_norm_pow two_ne_zero

theorem plancherel {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ∫ p, ‖fourier f p‖ ^ 2 ∂dbar = ∫ x, f x ^ 2 := by
  have hemb : MeasurableEmbedding FreeFourier.scale :=
    FreeFourier.continuous_scale.measurableEmbedding FreeFourier.scale_injective
  have hof : MeasurableEmbedding (WithLp.ofLp : FreeFourier.E3 → Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  simp_rw [FreeFourier.fourier_eq hf]
  rw [FreeFourier.measurePreserving_scale.integral_comp hemb
      (fun x => ‖(FourierTransform.fourier (FreeFourier.schw hf) :
        SchwartzMap FreeFourier.E3 ℂ) x‖ ^ 2),
    SchwartzMap.integral_norm_sq_fourier, ← (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp hof]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [FreeFourier.schw_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem gradient_form {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    Integrable (fun p => eucl p ^ 2 * ‖fourier f p‖ ^ 2) dbar ∧
      ∫ p, eucl p ^ 2 * ‖fourier f p‖ ^ 2 ∂dbar =
        ∫ x, ∑ b, fderiv ℝ f x (Pi.single b 1) ^ 2 := by
  have h := FreeFourier.energy_sum hf
  have e : (fun k => disp k * (struct k * ‖fourier f k‖ ^ 2)) =
      fun p => eucl p ^ 2 * ‖fourier f p‖ ^ 2 := by
    funext k; rw [← mul_assoc, FreeFourier.disp_mul_struct]
  rw [e] at h
  exact h

/-! ### Bounds for the tests -/

/-- The volume of the ball of radius `R`. -/
def ballVol (R : ℝ) : ℝ := volume.real {x : Fin 3 → ℝ | eucl x ≤ R}

theorem ballVol_nonneg (R : ℝ) : 0 ≤ ballVol R := measureReal_nonneg

theorem integral_ball_le {R M : ℝ} {g : (Fin 3 → ℝ) → ℝ} (h0 : ∀ x, R < eucl x → g x = 0)
    (h1 : ∀ x, |g x| ≤ M) : ∫ x, g x ≤ M * ballVol R := by
  have h2 : volume {x : Fin 3 → ℝ | eucl x ≤ R} < ∞ := by
    refine (measure_mono fun x hx => ?_).trans_lt
      (measure_closedBall_lt_top (x := (0 : Fin 3 → ℝ)) (r := max R 0))
    have hx' : eucl x ≤ R := hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    intro a
    refine le_trans ?_ (hx'.trans (le_max_left _ _))
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun a => x a ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x : Fin 3 → ℝ | eucl x ≤ R})
    fun x hx => h0 x (not_le.1 hx)]
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := g) (C := M) h2
    fun x _ => h1 x
  rw [Real.norm_eq_abs] at h3
  exact (le_abs_self _).trans h3

variable {R B : ℝ} {f : (Fin 3 → ℝ) → ℝ}

theorem test_l1 (hf : TestBound R B f) : ∫ x, |f x| ≤ B * ballVol R :=
  integral_ball_le (fun x hx => by rw [hf.2.1 x hx, abs_zero]) fun x => by
    rw [abs_abs]; exact hf.2.2.1 x

theorem test_l2 (hf : TestBound R B f) : ∫ x, f x ^ 2 ≤ B ^ 2 * ballVol R :=
  integral_ball_le (fun x hx => by rw [hf.2.1 x hx]; simp) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf.2.2.1 x) 2

theorem test_grad (hf : TestBound R B f) :
    ∫ x, ∑ b, fderiv ℝ f x (Pi.single b 1) ^ 2 ≤ 3 * B ^ 2 * ballVol R := by
  refine integral_ball_le (fun x hx => ?_) fun x => ?_
  · have hU : IsOpen {x : Fin 3 → ℝ | R < eucl x} :=
      isOpen_lt continuous_const FreeFourier.continuous_eucl
    have h1 : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hx] with x' hx'
      exact hf.2.1 x' hx'
    rw [h1.fderiv_eq]
    simp
  · rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc _ ≤ ∑ _b : Fin 3, B ^ 2 := Finset.sum_le_sum fun b _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf.2.2.2 x b) 2
      _ = 3 * B ^ 2 := by simp

end LandauDrag.Cov
