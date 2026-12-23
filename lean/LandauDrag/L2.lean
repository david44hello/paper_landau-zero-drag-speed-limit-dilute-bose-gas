-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock

@[expose] public section

/-!
# Small facts about `L²` functions
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LandauDrag

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
variable {E : Type*} [NormedAddCommGroup E]

theorem enorm_sq_eq_lintegral (F : Lp E 2 ν) : ‖F‖ₑ ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 ∂ν := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable F), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- The pointwise norm of an `L²` function. -/
def absL (F : Lp E 2 ν) : Lp ℝ 2 ν := (Lp.memLp F).norm.toLp _

theorem absL_coe (F : Lp E 2 ν) : (absL F : Y → ℝ) =ᵐ[ν] fun x => ‖F x‖ :=
  (Lp.memLp F).norm.coeFn_toLp

theorem norm_absL (F : Lp E 2 ν) : ‖absL F‖ = ‖F‖ := by
  refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_) <;>
  · filter_upwards [absL_coe F] with x hx
    rw [hx, norm_norm]

/-- The function `M (|a| + |b|)`. -/
def majorant (M : ℝ) (a b : Lp E 2 ν) : Lp ℝ 2 ν := M • (absL a + absL b)

theorem majorant_coe (M : ℝ) (a b : Lp E 2 ν) :
    (majorant M a b : Y → ℝ) =ᵐ[ν] fun x => M * (‖a x‖ + ‖b x‖) := by
  filter_upwards [Lp.coeFn_smul M (absL a + absL b), Lp.coeFn_add (absL a) (absL b),
    absL_coe a, absL_coe b] with x h1 h2 h3 h4
  rw [majorant, h1, Pi.smul_apply, h2, Pi.add_apply, h3, h4, smul_eq_mul]

theorem norm_majorant_le {M : ℝ} (hM : 0 ≤ M) (a b : Lp E 2 ν) :
    ‖majorant M a b‖ ≤ M * (‖a‖ + ‖b‖) := by
  rw [majorant, norm_smul, Real.norm_of_nonneg hM]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hM
  rw [norm_absL, norm_absL]

theorem norm_le_of_ae_two {M : ℝ} (hM : 0 ≤ M) {f a b : Lp E 2 ν}
    (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ M * (‖a x‖ + ‖b x‖)) : ‖f‖ ≤ M * (‖a‖ + ‖b‖) := by
  refine (Lp.norm_le_norm_of_ae_le ?_).trans (norm_majorant_le hM a b)
  filter_upwards [h, majorant_coe M a b] with x h1 h2
  rw [h2]
  exact h1.trans (le_abs_self _)

theorem memLp_of_ae_two {M : ℝ} {f : Y → E} (hf : AEStronglyMeasurable f ν) {a b : Lp E 2 ν}
    (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ M * (‖a x‖ + ‖b x‖)) : MemLp f 2 ν := by
  refine (Lp.memLp (majorant M a b)).mono hf ?_
  filter_upwards [h, majorant_coe M a b] with x h1 h2
  rw [h2]
  exact h1.trans (le_abs_self _)

/-- Dominated convergence to zero in `L²`. -/
theorem tendsto_zero_of_dominated {R : ℕ → Lp E 2 ν} {B : Lp ℝ 2 ν}
    (hb : ∀ n, ∀ᵐ x ∂ν, ‖R n x‖ ≤ B x) (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => R n x) atTop (𝓝 0)) :
    Tendsto (fun n => ‖R n‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫⁻ x, ‖R n x‖ₑ ^ 2 ∂ν) atTop (𝓝 (∫⁻ _, 0 ∂ν)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖B x‖ₑ ^ 2)
      (fun n => (Lp.aestronglyMeasurable (R n)).enorm.pow_const 2) (fun n => ?_) ?_ ?_
    · filter_upwards [hb n] with x hx
      gcongr
      exact enorm_le_iff_norm_le.2 (hx.trans (le_abs_self _))
    · rw [← enorm_sq_eq_lintegral]
      exact ENNReal.pow_ne_top enorm_ne_top
    · filter_upwards [hlim] with x hx
      have := ((ENNReal.continuous_pow 2).tendsto _).comp hx.enorm
      simpa [Function.comp_def] using this
  simp_rw [← enorm_sq_eq_lintegral, lintegral_zero] at h1
  have h2 : Tendsto (fun n => ‖R n‖ ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [Function.comp_def, ENNReal.toReal_pow] using this
  have h3 := h2.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h3

/-- Differentiation under the integral sign with a constant bound. -/
theorem hasDerivAt_integral_of_bounded [IsFiniteMeasure ν] (F F' : ℝ → Y → ℂ) (b : ℝ)
    (hF : ∀ s, Integrable (F s) ν) (hF' : AEStronglyMeasurable (F' 0) ν)
    (hb : ∀ s x, ‖F' s x‖ ≤ b) (hd : ∀ x s, HasDerivAt (fun t => F t x) (F' s x) s) :
    HasDerivAt (fun t => ∫ x, F t x ∂ν) (∫ x, F' 0 x ∂ν) 0 :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => b)
    (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℝ))
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) (hF 0) hF'
    (Eventually.of_forall fun x s _ => hb s x) (integrable_const b)
    (Eventually.of_forall fun x s _ => hd x s)).2

/-- A convergent sequence in `L²` has a subsequence that converges almost everywhere. -/
theorem exists_subseq_ae {F : ℕ → Lp E 2 ν} {G : Lp E 2 ν} (h : Tendsto F atTop (𝓝 G)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂ν, Tendsto (fun n => F (φ n) x) atTop (𝓝 (G x)) :=
  (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae

end LandauDrag
