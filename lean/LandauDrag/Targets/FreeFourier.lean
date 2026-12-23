-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock
public import LandauDrag.Targets.FreeTensor

@[expose] public section

/-!
# The Fourier transform on momentum space

The transform `∫ e^{-ik·x} f(x) dx` of a test, with the measure `dk/(2π)³`, is Mathlib's Fourier
transform after a change of scale. Plancherel's theorem then gives the energy sum rule and shows
that the vectors `u_f` of real tests are total in the one-particle space.
-/

noncomputable section

open MeasureTheory Filter Topology SchwartzMap FourierTransform LineDeriv
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.FreeFourier

/-- Momentum space with the Euclidean norm. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

theorem compact_comp {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    HasCompactSupport fun x : E3 => ((f x.ofLp : ℝ) : ℂ) := by
  have h1 : HasCompactSupport (f ∘ (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph) :=
    hf.2.comp_homeomorph _
  exact h1.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero

theorem contDiff_comp {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ContDiff ℝ ∞ fun x : E3 => ((f x.ofLp : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (hf.1.comp (EuclideanSpace.equiv (Fin 3) ℝ).contDiff)

/-- A test as a Schwartz function. -/
def schw {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : 𝓢(E3, ℂ) :=
  (compact_comp hf).toSchwartzMap (contDiff_comp hf)

theorem schw_apply {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (x : E3) :
    schw hf x = ((f x.ofLp : ℝ) : ℂ) := rfl

/-- The change of scale `k ↦ k / 2π`. -/
def scale (k : Mom) : E3 := WithLp.toLp 2 ((2 * Real.pi)⁻¹ • k)

theorem scale_apply (k : Mom) (a : Fin 3) : scale k a = (2 * Real.pi)⁻¹ * k a := rfl

theorem scale_injective : Function.Injective scale := by
  intro k l h
  have h1 : (2 * Real.pi)⁻¹ • k = (2 * Real.pi)⁻¹ • l := congrArg WithLp.ofLp h
  exact smul_right_injective _ (by positivity : (2 * Real.pi)⁻¹ ≠ 0) h1

theorem measurePreserving_scale : MeasurePreserving scale dbar volume := by
  have h1 : MeasurePreserving (fun k : Mom => (2 * Real.pi)⁻¹ • k) dbar volume := by
    refine ⟨by fun_prop, ?_⟩
    have hpos : (0 : ℝ) < (2 * Real.pi) ^ 3 := by positivity
    rw [dbar, Measure.map_smul, Measure.map_addHaar_smul volume (by positivity),
      Module.finrank_fin_fun, ← Measure.coe_nnreal_smul, smul_smul]
    have : ((Real.toNNReal ((2 * Real.pi) ^ 3)⁻¹ : NNReal) : ℝ≥0∞) *
        ENNReal.ofReal |(((2 * Real.pi)⁻¹) ^ 3)⁻¹| = 1 := by
      rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity), inv_pow, inv_inv,
        abs_of_pos hpos, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
    · rw [this, one_smul]
    · fun_prop
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp h1

theorem fourier_eq {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (k : Mom) :
    fourier f k = 𝓕 (schw hf) (scale k) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', fourier,
    ← (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [schw_apply, smul_eq_mul]
  congr 3
  rw [PiLp.inner_apply]
  push_cast
  simp only [RCLike.inner_apply, conj_trivial, scale_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

theorem continuous_scale : Continuous scale :=
  (PiLp.continuous_toLp 2 _).comp (continuous_const_smul _)

theorem continuous_fourier {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : Continuous (fourier f) := by
  have : fourier f = (𝓕 (schw hf) : 𝓢(E3, ℂ)) ∘ scale := funext (fourier_eq hf)
  rw [this]
  exact (𝓕 (schw hf)).continuous.comp continuous_scale

theorem memLp_fourier {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : MemLp (fourier f) 2 dbar := by
  have : fourier f = (𝓕 (schw hf) : 𝓢(E3, ℂ)) ∘ scale := funext (fourier_eq hf)
  rw [this]
  exact ((𝓕 (schw hf)).memLp 2 volume).comp_measurePreserving measurePreserving_scale

/-! ### The dispersion and the structure factor -/

theorem continuous_eucl : Continuous eucl := by unfold eucl; fun_prop

theorem continuous_disp : Continuous disp := by
  have := continuous_eucl
  unfold disp; fun_prop

theorem measurable_struct : Measurable struct :=
  (continuous_eucl.measurable.pow_const 2).div continuous_disp.measurable

theorem eucl_nonneg (k : Mom) : 0 ≤ eucl k := Real.sqrt_nonneg _

theorem eucl_sq (k : Mom) : eucl k ^ 2 = ∑ a, k a ^ 2 := Real.sq_sqrt (by positivity)

theorem eucl_pos {k : Mom} (h : k ≠ 0) : 0 < eucl k := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  refine Real.sqrt_pos.2 (Finset.sum_pos' (fun b _ => sq_nonneg _) ⟨a, Finset.mem_univ a, ?_⟩)
  have hb : k a ≠ 0 := ha
  positivity

theorem soundSpeed_pos : 0 < soundSpeed := by unfold soundSpeed; positivity

theorem disp_nonneg (k : Mom) : 0 ≤ disp k := mul_nonneg (eucl_nonneg k) (Real.sqrt_nonneg _)

theorem disp_pos {k : Mom} (h : k ≠ 0) : 0 < disp k :=
  mul_pos (eucl_pos h) (Real.sqrt_pos.2 (by have := eucl_pos h; positivity))

theorem struct_nonneg (k : Mom) : 0 ≤ struct k := div_nonneg (sq_nonneg _) (disp_nonneg k)

theorem struct_pos {k : Mom} (h : k ≠ 0) : 0 < struct k :=
  div_pos (pow_pos (eucl_pos h) 2) (disp_pos h)

theorem struct_le_one (k : Mom) : struct k ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (disp_nonneg k)
  rw [disp, sq]
  refine mul_le_mul_of_nonneg_left ?_ (eucl_nonneg k)
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg soundSpeed]

theorem disp_mul_struct (k : Mom) : disp k * struct k = eucl k ^ 2 := by
  by_cases h : k = 0
  · have : eucl k = 0 := by rw [h, eucl]; simp
    rw [disp, this]; simp
  · rw [struct, mul_div_cancel₀ _ (disp_pos h).ne']

theorem eucl_neg (k : Mom) : eucl (-k) = eucl k := by simp [eucl]

theorem struct_neg (k : Mom) : struct (-k) = struct k := by rw [struct, struct, disp, disp, eucl_neg]

theorem memLp_sqrt_struct_mul {h : Mom → ℂ} (hh : MemLp h 2 dbar) :
    MemLp (fun k => (√(struct k) : ℂ) * h k) 2 dbar := by
  refine hh.mono ((Complex.measurable_ofReal.comp
    measurable_struct.sqrt).aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.2 (struct_le_one k))

theorem oneParticle_coe {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    (oneParticle f : Mom → ℂ) =ᵐ[dbar] fun k => (√(struct k) : ℂ) * fourier f k :=
  FreeTensor.toL2_coe (memLp_sqrt_struct_mul (memLp_fourier hf))

/-! ### Reality of the inner products -/

theorem measurePreserving_neg_dbar : MeasurePreserving (fun k : Mom => -k) dbar dbar := by
  have h := Measure.measurePreserving_neg (volume : Measure Mom)
  exact h.smul_measure _

theorem conj_fourier (f : (Fin 3 → ℝ) → ℝ) (k : Mom) : conj (fourier f k) = fourier f (-k) := by
  rw [fourier, ← integral_conj, fourier]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I,
    Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg, neg_neg]

theorem inner_oneParticle {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) :
    ⟪oneParticle f, oneParticle g⟫_ℂ =
      ∫ k, (struct k : ℂ) * (conj (fourier f k) * fourier g k) ∂dbar := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [oneParticle_coe hf, oneParticle_coe hg] with k h1 h2
  rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have h3 : (struct k : ℂ) = (√(struct k) : ℂ) * (√(struct k) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (struct_nonneg k)]
  rw [h3]
  ring

theorem conj_inner_oneParticle {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) :
    conj ⟪oneParticle f, oneParticle g⟫_ℂ = ⟪oneParticle f, oneParticle g⟫_ℂ := by
  rw [inner_oneParticle hf hg, ← integral_conj,
    ← measurePreserving_neg_dbar.integral_comp (MeasurableEquiv.neg Mom).measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [map_mul, Complex.conj_ofReal, struct_neg, conj_fourier, neg_neg]

/-! ### The energy sum rule -/

/-- The unit vector of the axis `a`. -/
def axis (a : Fin 3) : E3 := EuclideanSpace.single a 1

theorem lineDeriv_schw {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (a : Fin 3) (x : E3) :
    (∂_{axis a} (schw hf) : 𝓢(E3, ℂ)) x = ((fderiv ℝ f x.ofLp (Pi.single a 1) : ℝ) : ℂ) := by
  have h1 : HasFDerivAt f (fderiv ℝ f x.ofLp) x.ofLp :=
    (hf.1.differentiable (by simp) x.ofLp).hasFDerivAt
  have h2 := (EuclideanSpace.equiv (Fin 3) ℝ).hasFDerivAt (x := x)
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp x (HasFDerivAt.comp x h1 h2)
  have h4 : HasFDerivAt (schw hf) _ x := h3
  rw [lineDerivOp_apply_eq_fderiv, h4.fderiv]
  rfl

theorem fourier_lineDeriv {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (a : Fin 3) (k : Mom) :
    ‖(𝓕 (∂_{axis a} (schw hf)) : 𝓢(E3, ℂ)) (scale k)‖ ^ 2 = k a ^ 2 * ‖fourier f k‖ ^ 2 := by
  have hg : (inner ℝ · (axis a) : E3 → ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip (axis a)).hasTemperateGrowth
  rw [fourier_lineDerivOp_eq, _root_.smul_apply, smulLeftCLM_apply_apply hg, ← fourier_eq hf]
  have h1 : inner ℝ (scale k) (axis a) = (2 * Real.pi)⁻¹ * k a := by
    rw [axis, EuclideanSpace.inner_single_right, scale_apply]; simp
  have h2 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, mul_one,
      Real.norm_of_nonneg Real.pi_pos.le]
  have h3 : (2 * Real.pi) * (|(2 * Real.pi)⁻¹ * k a| * ‖fourier f k‖) = |k a| * ‖fourier f k‖ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  rw [h1, norm_smul, norm_smul, h2, Real.norm_eq_abs, h3, mul_pow, sq_abs]

theorem energy_sum {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    Integrable (fun k => disp k * (struct k * ‖fourier f k‖ ^ 2)) dbar ∧
      ∫ k, disp k * (struct k * ‖fourier f k‖ ^ 2) ∂dbar =
        ∫ x, ∑ b, fderiv ℝ f x (Pi.single b 1) ^ 2 := by
  have h1 : (fun k => disp k * (struct k * ‖fourier f k‖ ^ 2)) =
      fun k => ∑ a, ‖(𝓕 (∂_{axis a} (schw hf)) : 𝓢(E3, ℂ)) (scale k)‖ ^ 2 := by
    funext k
    simp_rw [fourier_lineDeriv hf]
    rw [← mul_assoc, disp_mul_struct, eucl_sq, Finset.sum_mul]
  have h2 : ∀ g : 𝓢(E3, ℂ), Integrable (fun x => ‖g x‖ ^ 2) volume := fun g => by
    simpa using (g.memLp 2 volume).integrable_norm_pow two_ne_zero
  have h3 : ∀ g : 𝓢(E3, ℂ), Integrable (fun k => ‖g (scale k)‖ ^ 2) dbar := fun g =>
    measurePreserving_scale.integrable_comp_of_integrable (h2 g)
  have hemb : MeasurableEmbedding scale :=
    (continuous_scale.measurableEmbedding scale_injective)
  have hof : MeasurableEmbedding (WithLp.ofLp : E3 → Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  have h4 : ∀ a, ∫ k, ‖(𝓕 (∂_{axis a} (schw hf)) : 𝓢(E3, ℂ)) (scale k)‖ ^ 2 ∂dbar =
      ∫ x, fderiv ℝ f x (Pi.single a 1) ^ 2 := fun a => by
    rw [measurePreserving_scale.integral_comp hemb
        (fun x => ‖(𝓕 (∂_{axis a} (schw hf)) : 𝓢(E3, ℂ)) x‖ ^ 2),
      integral_norm_sq_fourier, ← (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp hof]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [lineDeriv_schw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h5 : ∀ a, Integrable (fun x => fderiv ℝ f x (Pi.single a 1) ^ 2) volume := fun a => by
    rw [← (PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb hof]
    refine (h2 (∂_{axis a} (schw hf))).congr (Eventually.of_forall fun x => ?_)
    simp only [lineDeriv_schw, Complex.norm_real, Real.norm_eq_abs, sq_abs, Function.comp]
  rw [h1]
  refine ⟨integrable_finsetSum _ fun a _ => h3 _, ?_⟩
  rw [integral_finsetSum _ fun a _ => h3 _, integral_finsetSum _ fun a _ => h5 a]
  exact Finset.sum_congr rfl fun a _ => h4 a

/-! ### Totality of the one-particle vectors -/

/-- A square integrable function on Euclidean space whose Fourier transform is orthogonal to the
transforms of all real tests vanishes. -/
theorem eq_zero_of_fourier {h : Lp ℂ 2 (volume : Measure E3)}
    (hh : ∀ f (hf : IsTest f), ⟪(𝓕 (schw hf)).toLp 2 volume, h⟫_ℂ = 0) : h = 0 := by
  set g : Lp ℂ 2 (volume : Measure E3) := 𝓕⁻ h with hg
  have h1 : 𝓕 g = h := by rw [hg, FourierInvPair.fourier_fourierInv_eq]
  have h2 : ∀ f (hf : IsTest f), ⟪(schw hf).toLp 2 volume, g⟫_ℂ = 0 := fun f hf => by
    rw [← Lp.inner_fourier_eq, h1, SchwartzMap.toLp_fourier_eq]
    exact hh f hf
  have h3 : ∀ᵐ x ∂(volume : Measure E3), g x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp g).locallyIntegrable one_le_two) fun φ hφ hφc => ?_
    have hf : IsTest fun x : Fin 3 → ℝ => φ (WithLp.toLp 2 x) :=
      ⟨hφ.comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff,
        hφc.comp_homeomorph (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph⟩
    rw [← h2 _ hf, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(schw hf).coeFn_toLp 2 volume] with x hx
    rw [hx, schw_apply, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
  have h4 : g = 0 := by
    ext1
    filter_upwards [h3, Lp.coeFn_zero ℂ 2 (volume : Measure E3)] with x h5 h6
    rw [h5, h6]; rfl
  rw [← h1, h4]
  exact (Lp.fourierTransformₗᵢ E3 ℂ).map_zero

theorem ae_ne_zero : ∀ᵐ k ∂dbar, k ≠ 0 := by
  have : ∀ᵐ k ∂(volume : Measure Mom), k ≠ 0 := by
    simp [ae_iff]
  exact Measure.ae_smul_measure this _

/-- The vectors `u_f` of real tests are total in the one-particle space. -/
theorem oneParticle_total {Φ : Lp ℂ 2 dbar} (h : ∀ f, IsTest f → ⟪oneParticle f, Φ⟫_ℂ = 0) :
    Φ = 0 := by
  have hemb : MeasurableEmbedding scale :=
    (continuous_scale.measurableEmbedding scale_injective)
  have hP : MemLp (fun k => (√(struct k) : ℂ) * Φ k) 2 dbar :=
    memLp_sqrt_struct_mul (Lp.memLp Φ)
  set inv : E3 → Mom := fun x => (2 * Real.pi) • x.ofLp with hinv
  have hcont : Continuous inv := (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).fun_const_smul (2 * Real.pi)
  have hleft : ∀ k, inv (scale k) = k := fun k => by
    change (2 * Real.pi) • (2 * Real.pi)⁻¹ • k = k
    rw [smul_inv_smul₀ (by positivity)]
  have hright : ∀ x, scale (inv x) = x := fun x => by
    apply (WithLp.ofLp_injective 2)
    change (2 * Real.pi)⁻¹ • (2 * Real.pi) • x.ofLp = x.ofLp
    rw [inv_smul_smul₀ (by positivity)]
  have hmp : MeasurePreserving inv volume dbar := by
    refine ⟨hcont.measurable, ?_⟩
    rw [← measurePreserving_scale.map_eq,
      Measure.map_map hcont.measurable measurePreserving_scale.measurable]
    have : inv ∘ scale = id := funext hleft
    rw [this, Measure.map_id]
  have hQ : MemLp ((fun k => (√(struct k) : ℂ) * Φ k) ∘ inv) 2 volume :=
    hP.comp_measurePreserving hmp
  have hz : hQ.toLp _ = 0 := by
    refine eq_zero_of_fourier fun f hf => ?_
    rw [← h f hf, L2.inner_def, L2.inner_def, ← measurePreserving_scale.integral_comp hemb]
    refine integral_congr_ae ?_
    filter_upwards [measurePreserving_scale.quasiMeasurePreserving.ae hQ.coeFn_toLp,
      measurePreserving_scale.quasiMeasurePreserving.ae ((𝓕 (schw hf)).coeFn_toLp 2 volume),
      oneParticle_coe hf] with k h1 h2 h3
    rw [h1, h2, h3, Function.comp, hleft, ← fourier_eq hf, RCLike.inner_apply, RCLike.inner_apply,
      map_mul, Complex.conj_ofReal]
    ring
  ext1
  have h5 := measurePreserving_scale.quasiMeasurePreserving.ae hQ.coeFn_toLp
  have h6 := measurePreserving_scale.quasiMeasurePreserving.ae
    (Lp.coeFn_zero ℂ 2 (volume : Measure E3))
  rw [hz] at h5
  filter_upwards [h5, h6, ae_ne_zero, Lp.coeFn_zero ℂ 2 dbar] with k h1 h2 h3 h4
  rw [h4]
  rw [h2, Function.comp, hleft] at h1
  have h7 : (√(struct k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (struct_pos h3)).ne'
  exact (mul_eq_zero.1 h1.symm).resolve_left h7

theorem oneParticle_combination {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) (t : ℝ) :
    IsTest (fun x => f x + t * g x) ∧
      oneParticle (fun x => f x + t * g x) = oneParticle f + (t : ℂ) • oneParticle g := by
  have hs : IsTest (fun x => f x + t * g x) :=
    ⟨hf.1.add (contDiff_const.mul hg.1), hf.2.add (hg.2.mul_left)⟩
  refine ⟨hs, ?_⟩
  have hF : ∀ k, fourier (fun x => f x + t * g x) k = fourier f k + t * fourier g k := fun k => by
    rw [fourier_eq hs, fourier_eq hf, fourier_eq hg]
    have : schw hs = schw hf + (t : ℂ) • schw hg := by
      ext x
      simp [schw_apply]
    rw [this, FourierAdd.fourier_add, FourierSMul.fourier_smul]
    rfl
  ext1
  filter_upwards [oneParticle_coe hs, oneParticle_coe hf, oneParticle_coe hg,
    Lp.coeFn_add (oneParticle f) ((t : ℂ) • oneParticle g),
    Lp.coeFn_smul (t : ℂ) (oneParticle g)] with k h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h5, Pi.smul_apply, h2, h3, hF, smul_eq_mul]
  ring

end LandauDrag.FreeFourier
