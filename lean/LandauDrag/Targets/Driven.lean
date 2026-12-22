-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Strong
public import LandauDrag.Targets.DrivenLimit

@[expose] public section

/-!
# The driven state converges to a coherent state

Section 5.1 of the paper.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

open StaticProof CurrentProof StrongProof DrivenProof

/-- The phase `θ(t) = -∫_0^t Re⟨u_{f_s}, z_s⟩ ds` of the limiting driven state. -/
def drivenPhase (f : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) : ℝ :=
  -∫ s in (0 : ℝ)..t, (⟪oneParticle (f s), amplitude f s⟫_ℂ).re

/-- The limiting driven state `e^{iθ(t)} |z_t⟩`. -/
def drivenLimit (f : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) : FockFamily :=
  Complex.exp (drivenPhase f t * Complex.I) • coherentState (amplitude f t)

/-- The amplitude solves `i z' = E z + u_{f_t}`, `z_0 = 0`, in integrated form, and it has moments
of every order in the momentum, uniformly on bounded time intervals. -/
theorem amplitude_facts {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) (T : ℝ) :
    (∀ t ∈ Set.Icc 0 T, (amplitude f t : Mom → ℂ) =ᵐ[dbar] fun k => -Complex.I * ∫ s in (0 : ℝ)..t,
      Complex.exp (-((t - s) * disp k : ℝ) * Complex.I) * ((√(struct k) : ℂ) * fourier (f s) k)) ∧
    ∀ n : ℕ, ∃ C, ∀ t ∈ Set.Icc 0 T,
      ∫⁻ k, ENNReal.ofReal ((1 + disp k) ^ n) * ‖amplitude f t k‖ₑ ^ 2 ∂dbar ≤ ENNReal.ofReal C := by
  refine ⟨fun t ht => ?_, fun n => ?_⟩
  · have hT : 0 ≤ T := ht.1.trans ht.2
    rw [amplitude_eq hT ht]
    filter_upwards [FreeTensor.toL2_coe (memLp_ampT hf hT t)] with k hk
    rw [hk, ampT]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le ht.1] at hr
    change Complex.exp _ * srcT hT f r k = Complex.exp _ * _
    rw [srcT, clampT_of_mem hT ⟨hr.1, hr.2.trans ht.2⟩]
  · by_cases hT : 0 ≤ T
    · obtain ⟨A, hA, h⟩ := exists_amp_bound hf hT n
      refine ⟨∫ k, (A * T * decay k) ^ 2 ∂dbar, fun t ht => ?_⟩
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_decay_sq _)
        (Eventually.of_forall fun k => sq_nonneg _), amplitude_eq hT ht]
      refine lintegral_mono_ae ?_
      filter_upwards [FreeTensor.toL2_coe (memLp_ampT hf hT t)] with k hk
      have hd := FreeFourier.disp_nonneg k
      have h0 : 1 ≤ (1 + disp k) ^ n := one_le_pow₀ (by linarith)
      rw [hk, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (1 + disp k) ^ n * ‖ampT hT f t k‖ ≤ A * T * decay k := by
        refine (h t k).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA)
          (decay_nonneg k))
        rw [abs_of_nonneg ht.1]
        exact ht.2
      calc (1 + disp k) ^ n * ‖ampT hT f t k‖ ^ 2 ≤ ((1 + disp k) ^ n * ‖ampT hT f t k‖) ^ 2 := by
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            nlinarith
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
    · exact ⟨0, fun t ht => absurd (ht.1.trans ht.2) hT⟩

/-- The intensity (1.1) is the squared modulus of the amplitude. -/
theorem intensity_eq {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) :
    intensity f T = dbar.withDensity fun k => ‖amplitude f T k‖ₑ ^ 2 := by
  rw [intensity]
  refine withDensity_congr_ae ?_
  rw [amplitude_eq hT ⟨hT, le_rfl⟩]
  filter_upwards [FreeTensor.toL2_coe (memLp_ampT hf hT T)] with k hk
  rw [hk, enorm_sq_eq_ofReal, ampT_factor]
  congr 1
  have h1 : (∫ r in (0 : ℝ)..T, Complex.exp ((r * disp k : ℝ) * Complex.I) * srcT hT f r k) =
      (√(struct k) : ℂ) * ∫ t in (0 : ℝ)..T,
        Complex.exp ((t * disp k : ℝ) * Complex.I) * fourier (f t) k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hT] at hr
    change Complex.exp _ * srcT hT f r k = (√(struct k) : ℂ) * (Complex.exp _ * _)
    rw [srcT, clampT_of_mem hT hr]
    ring
  rw [h1, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, ← Complex.ofReal_neg,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (FreeFourier.struct_nonneg k)]

/-- Multiplication by a density field on resolvents of Weyl sums, display (5.2). -/
theorem strongLim_field_resolvent {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) (hc : CurrentLaw I a) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {n : ℕ}
    (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) :
    StrongLim I a
      (fun x => fieldOp x.D f (funcH x.J (fun e => ((1 + e)⁻¹ : ℝ)) (weylSum x.D c w x.Ω)))
      (freeField (oneParticle f) (freeFunc (fun e => ((1 + e)⁻¹ : ℝ)) (freeWeylSum c w))) := by
  obtain ⟨v, hv⟩ := exists_root hf
  obtain ⟨y, hy, -⟩ := exists_field hv (isBosonic_sumVec c w)
  have h1 := sl_field_resolvent hI hg hs hc hf c hw hy
  rw [← strongLim_iff, hy, fop_coe (isMul_res one_pos), sumVec_coe] at h1
  exact h1

/-- **The driven state converges strongly**, at every time of the interval. -/
theorem driven_strong {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) (hc : CurrentLaw I a) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ}
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ), (∀ j, IsTest (w j)) ∧
      fockNormSq (drivenLimit f t - freeWeylSum c w) < ENNReal.ofReal (ε ^ 2) ∧
      ∀ᶠ x in posLimit I a, ∀ F, IsDriven x.J x.D f T x.Ω F →
        ‖F t - weylSum x.D c w x.Ω‖ < ε := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨z, u, y, v, hz, hu, cu, cy, dz, hy, hv, B, hB⟩ := exists_curves hf hT
  have hA : IsAmp z u y := ⟨cu, cy, dz, hy⟩
  have hz0 : z 0 = 0 := by
    rw [hz 0 ⟨le_rfl, hT⟩, amplitude]
    refine FreeTensor.toL2_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 dbar] with k hk
    rw [hk, intervalIntegral.integral_same, mul_zero]
    rfl
  have hstate : (stateC z u t : FockFamily) = drivenLimit f t := by
    have hphase : phaseC z u t = drivenPhase f t := by
      rw [phaseC, drivenPhase]
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le ht.1] at hr
      have hr' : r ∈ Set.Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
      change (⟪u r, z r⟫_ℂ).re = _
      rw [hu r hr', hz r hr']
    rw [stateC, lp.coeFn_smul, fvec_coe, hphase, hz t ht, drivenLimit]
  have key : ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ), (∀ j, IsTest (w j)) ∧
      ‖stateC z u t - sumVec c w‖ < ε ∧ ∀ᶠ x in posLimit I a, ∀ F,
        IsDriven x.J x.D f T x.Ω F → ‖F t - weylSum x.D c w x.Ω‖ < ε := by
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have h1 : SL I a (fun x => x.Ω) (stateC z u 0) := by
        have e : stateC z u 0 = fvec 0 := by
          rw [stateC, hz0, phaseC, intervalIntegral.integral_same]; simp
        rw [e, ← strongLim_iff, fvec_coe, coherentState_zero]
        exact strongLim_ground I a
      obtain ⟨n, c, w, hw, h2, h3⟩ := h1 ε hε
      refine ⟨n, c, w, hw, h2, ?_⟩
      filter_upwards [h3, eventually_positive I a] with x a1 a2 F hF
      rwa [driven_zero hT a2.1 hF]
    · exact driven_close hI hg hs hc hf h0 ht.2 hA hu hv hB hz0 hε
  obtain ⟨n, c, w, hw, h1, h2⟩ := key
  refine ⟨n, c, w, hw, ?_, h2⟩
  rw [← hstate, ← sumVec_coe]
  exact (fockNormSq_lt_iff _ _ hε).2 h1

end LandauDrag
