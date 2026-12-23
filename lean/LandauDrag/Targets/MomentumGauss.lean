-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CurrentSetup
public import LandauDrag.Targets.MomentumMass
public import LandauDrag.Targets.LimitTools

@[expose] public section

/-!
# The vector `X_G(k_h)` on Fock space

Its norm is the integral of `|ĥ|²` against the momentum density, and its pairing with an exponential
vector is the limit of the pairing of a local mean with `a(h) Ω`.
-/

noncomputable section

open MeasureTheory Filter Topology SchwartzMap FourierTransform
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.MomentumProof

open StaticProof CurrentProof FreeFourier

/-- Parseval's identity for tests. -/
theorem parseval {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) :
    ∫ k, conj (fourier f k) * fourier g k ∂dbar = ((∫ x, f x * g x : ℝ) : ℂ) := by
  have hemb : MeasurableEmbedding scale := continuous_scale.measurableEmbedding scale_injective
  have hof : MeasurableEmbedding (WithLp.ofLp : E3 → Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  have h1 := SchwartzMap.integral_inner_fourier_fourier (schw hf) (schw hg)
  have h2 : ∫ k, conj (fourier f k) * fourier g k ∂dbar =
      ∫ ξ, ⟪(𝓕 (schw hf) : 𝓢(E3, ℂ)) ξ, (𝓕 (schw hg) : 𝓢(E3, ℂ)) ξ⟫_ℂ := by
    rw [← measurePreserving_scale.integral_comp hemb]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only
    rw [← FreeFourier.fourier_eq hf, ← FreeFourier.fourier_eq hg, RCLike.inner_apply, mul_comm]
  rw [h2, h1, ← integral_complex_ofReal, ← (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp hof]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [schw_apply, RCLike.inner_apply, Complex.conj_ofReal]
  push_cast; ring

/-- The transform of a test is bounded. -/
theorem fourier_bound {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ‖fourier h k‖ ≤ B := by
  refine ⟨∫ x, ‖h x‖, integral_nonneg fun _ => norm_nonneg _, fun k => ?_⟩
  rw [Drag.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [norm_mul, Drag.norm_phase, one_mul, Complex.norm_real]

theorem memLp_current {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h) :
    MemLp (fun k => ((coef k : ℝ) : ℂ) * fourier h k) 2 dbar := by
  obtain ⟨B, hB0, hB⟩ := fourier_bound hh
  have hm : AEStronglyMeasurable (fun k => ((coef k : ℝ) : ℂ) * fourier h k) dbar :=
    ((Complex.measurable_ofReal.comp measurable_coef).aestronglyMeasurable).mul
      (Drag.continuous_fourier hh).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (integrable_dens.mul_const (B ^ 2)).mono' (hm.norm.pow 2) (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB k) 2) (dens_nonneg k)

theorem currentVector_coe {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h) :
    (currentVector h : Mom → ℂ) =ᵐ[dbar] fun k => ((coef k : ℝ) : ℂ) * fourier h k :=
  toL2_coe (memLp_current hh)

/-- **The norm of `X_G(k_h)`** is the integral of `|ĥ|²` against the momentum density. -/
theorem norm_current_sq {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h) :
    ‖currentVector h‖ ^ 2 = ∫ k, ‖fourier h k‖ ^ 2 * dens k ∂dbar := by
  have h1 : ((‖currentVector h‖ ^ 2 : ℝ) : ℂ) =
      ((∫ k, ‖fourier h k‖ ^ 2 * dens k ∂dbar : ℝ) : ℂ) := by
    rw [ofReal_norm_sq, L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [currentVector_coe hh] with k hk
    rw [← ofReal_norm_sq, hk, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_comm]
    rfl
  exact_mod_cast h1

theorem inner_oneParticle_current {w h : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (hh : IsTest h) :
    ⟪oneParticle w, currentVector h⟫_ℂ =
      (⟪oneParticle w, oneParticle h⟫_ℂ - ((∫ x, h x * w x : ℝ) : ℂ)) / 2 := by
  have hi1 : Integrable (fun k => conj (fourier w k) * fourier h k) dbar := by
    have := (memLp_fourier hw).star.integrable_mul (memLp_fourier hh)
    exact this
  have hi2 : Integrable (fun k => (struct k : ℂ) * (conj (fourier w k) * fourier h k)) dbar := by
    refine hi1.norm.mono' ((Complex.measurable_ofReal.comp measurable_struct).aestronglyMeasurable.mul
      hi1.aestronglyMeasurable) (Eventually.of_forall fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (struct_nonneg k)]
    exact mul_le_of_le_one_left (norm_nonneg _) (struct_le_one k)
  have hcomm : (∫ x, h x * w x) = ∫ x, w x * h x := by simp_rw [mul_comm]
  rw [inner_oneParticle hw hh, hcomm, ← parseval hw hh, ← integral_sub hi2 hi1, ← integral_div,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [FreeFourier.oneParticle_coe hw, currentVector_coe hh, ae_ne_zero] with k h1 h2 h3
  have hs := Real.sqrt_pos.2 (struct_pos h3)
  have h4 : √(struct k) * coef k = (struct k - 1) / 2 := by
    rw [coef]; field_simp
  have h5 : (√(struct k) : ℂ) * (coef k : ℂ) = ((struct k : ℂ) - 1) / 2 := by
    rw [← Complex.ofReal_mul, h4]; push_cast; ring
  rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  linear_combination (conj (fourier w k) * fourier h k) * h5

/-- **Gaussian differentiation**: the pairing of an exponential vector with `X_G(k_h)`. -/
theorem inner_fvec_current {w h : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (hh : IsTest h) :
    (⟪fvec (Complex.I • oneParticle w), xvec (oneParticle h)⟫_ℂ + Complex.I *
      ((∫ x, h x * w x : ℝ) * ((Real.exp (-‖oneParticle w‖ ^ 2 / 2) : ℝ) : ℂ))) / 2 =
      ⟪fvec (Complex.I • oneParticle w), xvec (currentVector h)⟫_ℂ := by
  have hn : ‖Complex.I • oneParticle w‖ = ‖oneParticle w‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [inner_fvec_xvec, inner_fvec_xvec, hn, inner_smul_left, inner_smul_left, Complex.conj_I,
    inner_oneParticle_current hw hh, neg_div]
  ring

end LandauDrag.MomentumProof
