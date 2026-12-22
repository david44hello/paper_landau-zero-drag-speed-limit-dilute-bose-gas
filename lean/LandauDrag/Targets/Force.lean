-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Drag
public import LandauDrag.Targets.Work
public import LandauDrag.Targets.Part2Tools
public import LandauDrag.Targets.ForceAngle

@[expose] public section

/-!
# The instantaneous force

End of Section 6.1 of the paper: the force on the gas just before the potential is switched off. In
the gas limit it is the time derivative of the transferred momentum, and for a uniformly moving
profile it tends to the same drag force as the mean rate of momentum transfer.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

theorem gasForce_eq {K : ℝ} [Fact (0 < K)] {N : ℕ} (D : ℝ) (f : (Fin 3 → ℝ) → ℝ) (Ψ : H (L := K) N)
    (b : Fin 3) : gasForce D f Ψ b = -fieldMean D (partialD b f) Ψ := rfl

/-- **The gas limit of the instantaneous force** at the end `T` of the drive. -/
theorem gasForce_limit {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) (hc : CurrentLaw I a) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ}
    (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    GasEventually I a fun _ _ _ J D Ω => ∀ F, IsDriven J D f T Ω F →
      ∀ b, |gasForce D (f T) (F T) b - limitForce f T b| < ε := by
  have hTT : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  refine Part2Proof.driven_transfer hI hg hf hT
    (P := fun K _ N _ D _ Φ => ∀ b, |gasForce (K := K) (N := N) D (f T) Φ b - limitForce f T b| < ε)
    ?_ ?_
  · have h : ∀ b, ∀ᶠ x in posLimit I a, ∀ F, IsDriven x.J x.D f T x.Ω F →
        |gasForce x.D (f T) (F T) b - limitForce f T b| < ε := fun b => by
      refine (field_mean hI hg hs hc hf (Drag.isDrive_spaceDeriv hf b) hT hε).mono
        fun x hx F hF => ?_
      have h1 := hx F hF T hTT
      rw [WorkProof.spaceDeriv_eq hf hTT, ← abs_neg] at h1
      rw [gasForce_eq, limitForce]
      refine lt_of_eq_of_lt (congrArg _ ?_) h1
      ring
    filter_upwards [eventually_all.2 h] with x hx F hF b using hx b F hF
  · intro K hK N J D Ψ Φ θ hθ hθ1 _ h b
    have h1 : IsTest (partialD b (f T)) := by
      rw [← WorkProof.spaceDeriv_eq hf hTT]
      exact (Drag.isDrive_spaceDeriv hf b).isTest hTT
    have h2 : gasForce D (f T) (mulVec θ Φ) b = gasForce D (f T) Φ b := by
      rw [gasForce, gasForce, Part1Proof.fieldOp_phase hθ hθ1 D h1,
        Part1Proof.inner_phase hθ hθ1]
    rw [h2]
    exact h b

/-- The limiting force is the time derivative of the limiting mean momentum. -/
theorem hasDerivAt_momentum {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 < T)
    (b : Fin 3) :
    HasDerivAt (fun t => ∫ k : Mom, k b ∂intensity f t) (limitForce f T b) T := by
  have hT1 : (0 : ℝ) ≤ T + 1 := by linarith
  obtain ⟨z, _, _, _, hz, -, -, -, hzd, -⟩ := DrivenProof.exists_curves hf hT1
  obtain ⟨_, u, _, _, -, hu, cu, -⟩ :=
    DrivenProof.exists_curves (Drag.isDrive_spaceDeriv hf b) hT1
  have cz : Continuous z := continuous_iff_continuousAt.2 fun s => (hzd s).continuousAt
  have cψ : Continuous fun s => 2 * (⟪u s, z s⟫_ℂ).re :=
    continuous_const.mul (Complex.continuous_re.comp (cu.inner cz))
  have hψ : ∀ s ∈ Set.Icc 0 (T + 1), 2 * (⟪u s, z s⟫_ℂ).re =
      2 * (⟪oneParticle (partialD b (f s)), amplitude f s⟫_ℂ).re := fun s hs => by
    rw [hu s hs, hz s hs, WorkProof.spaceDeriv_eq hf hs]
  have h1 := (intervalIntegral.integral_hasDerivAt_right (cψ.intervalIntegrable 0 T)
    cψ.stronglyMeasurable.stronglyMeasurableAtFilter cψ.continuousAt).neg
  rw [hψ T ⟨hT.le, by linarith⟩] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hT (lt_add_one T)] with t ht
  rw [(limit_momentum hf ht.1.le b).2, Pi.neg_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht.1.le] at hs
  exact (hψ s ⟨hs.1, hs.2.trans ht.2.le⟩).symm

/-- The kernel `2 sin(T s) / s`, with its value `2 T` at zero. -/
def sineKern (T s : ℝ) : ℝ := if s = 0 then 2 * T else 2 * Real.sin (T * s) / s

namespace ForceProof

theorem sineKern_eq (T s : ℝ) : sineKern T s = ker T s := by
  rw [sineKern, ker]
  split_ifs with h
  · rw [h, mul_zero, Real.sinc_zero, mul_one]
  · rcases eq_or_ne T 0 with rfl | hT
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hT h)]
      field_simp

/-- The real part of the oscillatory time integral, `sin(T s) / s`. -/
theorem re_phase_integral (T s : ℝ) :
    2 * (∫ t in (0 : ℝ)..T, Complex.exp (-((T - t) * s : ℝ) * Complex.I)).re = sineKern T s := by
  have h1 : Continuous fun t : ℝ => Complex.exp (-((T - t) * s : ℝ) * Complex.I) := by fun_prop
  have h2 := Complex.reCLM.intervalIntegral_comp_comm (h1.intervalIntegrable (μ := volume) 0 T)
  have h3 : ∀ t : ℝ, Complex.reCLM (Complex.exp (-((T - t) * s : ℝ) * Complex.I)) =
      Real.cos ((T - t) * s) := fun t => by
    rw [← Complex.ofReal_neg, Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  simp_rw [h3] at h2
  rw [Complex.reCLM_apply] at h2
  rw [← h2, intervalIntegral.integral_comp_sub_left (fun t => Real.cos (t * s)) T, sub_self,
    sub_zero, sineKern]
  split_ifs with h
  · simp [h]
  · rw [intervalIntegral.integral_comp_mul_right (fun t => Real.cos t) h, integral_cos, zero_mul,
      Real.sin_zero, sub_zero, smul_eq_mul]
    field_simp

/-- The amplitude of a moving profile. -/
theorem yy_moving (U : (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ) (T : ℝ) (k : Mom) :
    WorkProof.yy (moving U v) T k = -Complex.I * ((√(struct k) : ℂ) * fourier (moving U v T) k *
      ∫ t in (0 : ℝ)..T, Complex.exp (-((T - t) * (disp k - dot v k) : ℝ) * Complex.I)) := by
  rw [WorkProof.yy, ← intervalIntegral.integral_const_mul
    ((√(struct k) : ℂ) * fourier (moving U v T) k)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [WorkProof.uu]
  rw [Drag.fourier_moving, Drag.fourier_moving]
  have h : Complex.exp (-((T - t) * disp k : ℝ) * Complex.I) *
      Complex.exp (-(t * dot v k : ℝ) * Complex.I) = Complex.exp (-(T * dot v k : ℝ) * Complex.I) *
        Complex.exp (-((T - t) * (disp k - dot v k) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination ((√(struct k) : ℂ) * fourier U k) * h

/-- The density of the force of a moving profile at the momentum `k`. -/
theorem pp_moving {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (v : Fin 3 → ℝ) {T : ℝ}
    (hTT : T ∈ Set.Icc 0 T) (b : Fin 3) (k : Mom) :
    -WorkProof.pp (Drag.spaceDeriv b (moving U v)) (moving U v) T k =
      k b * struct k * ‖fourier U k‖ ^ 2 * sineKern T (disp k - dot v k) := by
  have h1 : ‖fourier (moving U v T) k‖ = ‖fourier U k‖ := by
    rw [Drag.fourier_moving, norm_mul, WorkProof.norm_phase_exp, one_mul]
  rw [WorkProof.pp, WorkProof.uu, Drag.fourier_spaceDeriv (Drag.isDrive_moving hU v) b hTT,
    yy_moving, ← re_phase_integral, ← h1]
  generalize (∫ t in (0 : ℝ)..T,
    Complex.exp (-((T - t) * (disp k - dot v k) : ℝ) * Complex.I)) = J
  generalize fourier (moving U v T) k = w
  have h2 : ((√(struct k) : ℝ) : ℂ) * (√(struct k) : ℝ) = (struct k : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Drag.struct_nonneg k)]
  have h3 : conj w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h4 : conj ((√(struct k) : ℂ) * ((k b : ℂ) * Complex.I * w)) *
      (-Complex.I * ((√(struct k) : ℂ) * w * J)) =
      ((-(k b * struct k * ‖w‖ ^ 2) : ℝ) : ℂ) * J := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast at h2 h3 ⊢
    linear_combination (k b * J * Complex.I ^ 2 * (conj w * w)) * h2 +
      (k b * J * Complex.I ^ 2 * struct k) * h3 +
      (k b * J * struct k * ‖w‖ ^ 2) * Complex.I_sq
  rw [h4, Complex.re_ofReal_mul]
  ring

end ForceProof

/-- The limiting force of a uniformly moving profile as an integral over the momentum. -/
theorem limitForce_moving {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (v : Fin 3 → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (b : Fin 3) :
    limitForce (moving U v) T b =
      ∫ k : Mom, k b * struct k * ‖fourier U k‖ ^ 2 * sineKern T (disp k - dot v k) ∂dbar := by
  have hf := Drag.isDrive_moving hU v
  have hTT : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  rw [limitForce, ← WorkProof.spaceDeriv_eq hf hTT,
    WorkProof.pairing_eq (Drag.isDrive_spaceDeriv hf b) hf hT hTT, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  exact ForceProof.pp_moving hU v hTT b k

/-- **The instantaneous force tends to the drag force.** -/
theorem tendsto_limitForce {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) {v e₁ e₂ : Fin 3 → ℝ}
    (hv : IsFrame v e₁ e₂) (b : Fin 3) :
    Tendsto (fun T => limitForce (moving U v) T b) atTop (𝓝 (dragForce U v e₁ e₂ b)) := by
  have h1 : (fun T => Drag.norm3 * ∫ k, Drag.forceWeight U b k *
      ForceProof.ker T (Drag.detune v k)) =ᶠ[atTop] fun T => limitForce (moving U v) T b := by
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [limitForce_moving hU v hT b, dbar, integral_smul_nnreal_measure, NNReal.smul_def,
      Real.coe_toNNReal _ (by positivity), smul_eq_mul, Drag.norm3]
    simp_rw [ForceProof.sineKern_eq]
    rfl
  refine Tendsto.congr' h1 ?_
  rcases (Drag.eucl_nonneg v).eq_or_lt with h0 | h0
  · have hv0 : v = 0 := Drag.eucl_eq_zero.1 h0.symm
    have h2 : dragForce U v e₁ e₂ b = 0 := by
      rw [dragForce, ite_eq_left (h0 ▸ Drag.soundSpeed_pos.le)]
    rw [h2, hv0]
    simp_rw [ForceProof.integral_rest, mul_zero]
    exact tendsto_const_nhds
  · exact ForceProof.tendsto_forceWeight hU hv h0 b

end LandauDrag
