-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.WorkDrive
public import LandauDrag.Targets.DragPeak

@[expose] public section

/-!
# The work and the momentum of the limiting coherent state

For fixed `k` the amplitude `y(t) = z_t(k)` solves `i y' = E y + u_t`. The identities for
`E |y|² + 2 Re (ū_t y)` and for `k_b |y|²` hold for every `k`, and the bounds on the Fourier
transform of the drive allow integration in `k`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.WorkProof

variable {f h : ℝ → (Fin 3 → ℝ) → ℝ}

/-- The one-particle function `√S f̂_t`. -/
def uu (f : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (k : Mom) : ℂ := (√(struct k) : ℂ) * fourier (f t) k

/-- The amplitude as a function. -/
def yy (f : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (k : Mom) : ℂ :=
  -Complex.I * ∫ s in (0 : ℝ)..t, Complex.exp (-((t - s) * disp k : ℝ) * Complex.I) * uu f s k

theorem amplitude_eq (f : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) : amplitude f t = toL2 dbar (yy f t) := rfl

/-! ### Measurability -/

theorem stronglyMeasurable_uu (hf : IsDrive f) :
    StronglyMeasurable fun p : ℝ × Mom => uu f p.1 p.2 := by
  have h1 : Continuous fun q : (ℝ × Mom) × (Fin 3 → ℝ) =>
      Complex.exp (-(∑ a, q.1.2 a * q.2 a : ℝ) * Complex.I) * (f q.1.1 q.2 : ℂ) := by
    have h2 : Continuous fun q : (ℝ × Mom) × (Fin 3 → ℝ) => f q.1.1 q.2 :=
      hf.1.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact (Complex.continuous_exp.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp h2)
  have h3 : StronglyMeasurable fun p : ℝ × Mom => fourier (f p.1) p.2 :=
    h1.stronglyMeasurable.integral_prod_right'
  have h4 : Measurable fun p : ℝ × Mom => (√(struct p.2) : ℂ) :=
    Complex.measurable_ofReal.comp (Drag.continuous_struct.measurable.sqrt.comp measurable_snd)
  exact h4.stronglyMeasurable.mul h3

theorem stronglyMeasurable_interval {G : ℝ × Mom → ℝ → ℂ}
    (hG : StronglyMeasurable (Function.uncurry G)) :
    StronglyMeasurable fun p : ℝ × Mom => ∫ s in (0 : ℝ)..p.1, G p s := by
  have key : ∀ {A : Set ((ℝ × Mom) × ℝ)}, MeasurableSet A →
      StronglyMeasurable fun p : ℝ × Mom => ∫ s, A.indicator (Function.uncurry G) (p, s) :=
    fun hA => (hG.indicator hA).integral_prod_right'
  have h1 : MeasurableSet {q : (ℝ × Mom) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have h2 : MeasurableSet {q : (ℝ × Mom) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ 0} :=
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have h3 : (fun p : ℝ × Mom => ∫ s in (0 : ℝ)..p.1, G p s) =
      (fun p => ∫ s, {q : (ℝ × Mom) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.1}.indicator (Function.uncurry G) (p, s)) -
        fun p => ∫ s, {q : (ℝ × Mom) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ 0}.indicator
          (Function.uncurry G) (p, s) := by
    funext p
    rw [Pi.sub_apply, intervalIntegral, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    rfl
  rw [h3]
  exact (key h1).sub (key h2)

theorem stronglyMeasurable_yy (hf : IsDrive f) :
    StronglyMeasurable fun p : ℝ × Mom => yy f p.1 p.2 := by
  refine StronglyMeasurable.const_mul (stronglyMeasurable_interval (G := fun p s =>
    Complex.exp (-((p.1 - s) * disp p.2 : ℝ) * Complex.I) * uu f s p.2) ?_) _
  have h1 : Continuous fun q : (ℝ × Mom) × ℝ =>
      Complex.exp (-((q.1.1 - q.2) * disp q.1.2 : ℝ) * Complex.I) := by
    have := Drag.continuous_disp
    fun_prop
  exact h1.stronglyMeasurable.mul ((stronglyMeasurable_uu hf).comp_measurable
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

theorem aesm_uu (hf : IsDrive f) (t : ℝ) : AEStronglyMeasurable (uu f t) dbar :=
  ((stronglyMeasurable_uu hf).comp_measurable
    (measurable_const.prodMk measurable_id : Measurable fun k : Mom => (t, k))).aestronglyMeasurable

theorem aesm_yy (hf : IsDrive f) (t : ℝ) : AEStronglyMeasurable (yy f t) dbar :=
  ((stronglyMeasurable_yy hf).comp_measurable
    (measurable_const.prodMk measurable_id : Measurable fun k : Mom => (t, k))).aestronglyMeasurable

/-! ### Decay -/

theorem sqrt_struct_le (k : Mom) : √(struct k) ≤ 1 := Real.sqrt_le_one.2 (Drag.struct_le_one k)

theorem uu_bound (hf : IsDrive f) (T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ k, ‖uu f t k‖ ≤ C / (1 + eucl k) ^ 3 := by
  obtain ⟨C, hC, h⟩ := Drag.drive_decay hf T 3
  refine ⟨C, hC, fun t ht k => ?_⟩
  have h0 := Drag.eucl_nonneg k
  rw [le_div_iff₀ (by positivity), uu, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc √(struct k) * ‖fourier (f t) k‖ * (1 + eucl k) ^ 3
      ≤ 1 * ‖fourier (f t) k‖ * (1 + eucl k) ^ 3 := by gcongr; exact sqrt_struct_le k
    _ = (1 + eucl k) ^ 3 * ‖fourier (f t) k‖ := by ring
    _ ≤ C := h t ht k

theorem norm_phase_exp (r : ℝ) : ‖Complex.exp (-(r : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _

theorem yy_bound (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ k, ‖yy f t k‖ ≤ C / (1 + eucl k) ^ 3 := by
  obtain ⟨C, hC, h⟩ := uu_bound hf T
  refine ⟨C * T, by positivity, fun t ht k => ?_⟩
  have h0 := Drag.eucl_nonneg k
  have h1 : ‖∫ s in (0 : ℝ)..t, Complex.exp (-((t - s) * disp k : ℝ) * Complex.I) * uu f s k‖ ≤
      C / (1 + eucl k) ^ 3 * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le ht.1] at hs
    rw [norm_mul, norm_phase_exp, one_mul]
    exact h s ⟨hs.1.le, hs.2.trans ht.2⟩ k
  rw [yy, norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine h1.trans ?_
  rw [sub_zero, abs_of_nonneg ht.1, div_mul_eq_mul_div]
  gcongr
  exact ht.2

theorem integrable_weight : Integrable (fun k : Mom => 1 / (1 + eucl k) ^ 4) dbar :=
  Drag.integrable_decay_mom.smul_measure_nnreal

/-- Two factors with cubic decay and one that grows at most quadratically. -/
theorem weight_bound {A B M a b m : ℝ} {k : Mom} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hM : 0 ≤ M)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (_hm0 : 0 ≤ m) (ha : a ≤ A / (1 + eucl k) ^ 3) (hb : b ≤ B / (1 + eucl k) ^ 3)
    (hm : m ≤ M * (1 + eucl k) ^ 2) : m * (a * b) ≤ M * A * B * (1 / (1 + eucl k) ^ 4) := by
  have h0 := Drag.eucl_nonneg k
  calc m * (a * b) ≤ M * (1 + eucl k) ^ 2 * (A / (1 + eucl k) ^ 3 * (B / (1 + eucl k) ^ 3)) := by
        gcongr
    _ = _ := by field_simp

theorem one_le_weight (k : Mom) : (1 : ℝ) ≤ 1 * (1 + eucl k) ^ 2 := by
  have h0 := Drag.eucl_nonneg k
  nlinarith

theorem coord_le_weight (k : Mom) (b : Fin 3) : |k b| ≤ 1 * (1 + eucl k) ^ 2 := by
  have h0 := Drag.eucl_nonneg k
  have h1 := Drag.abs_coord_le_eucl k b
  nlinarith

theorem disp_le_weight (k : Mom) : disp k ≤ (1 + soundSpeed) * (1 + eucl k) ^ 2 := by
  have h0 := Drag.eucl_nonneg k
  have hc := Drag.soundSpeed_pos
  have h1 : √(eucl k ^ 2 + soundSpeed ^ 2) ≤ eucl k + soundSpeed :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg h0 hc.le]⟩
  have h2 := mul_nonneg h0 hc.le
  have h3 := mul_nonneg hc.le (sq_nonneg (eucl k))
  calc disp k ≤ eucl k * (eucl k + soundSpeed) := mul_le_mul_of_nonneg_left h1 h0
    _ ≤ (1 + soundSpeed) * (1 + eucl k) ^ 2 := by nlinarith

theorem memLp_yy (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    MemLp (yy f t) 2 dbar := by
  obtain ⟨C, hC, h⟩ := yy_bound hf hT
  rw [memLp_two_iff_integrable_sq_norm (aesm_yy hf t)]
  refine (integrable_weight.const_mul (1 * C * C)).mono' ((aesm_yy hf t).norm.pow 2)
    (Eventually.of_forall fun k => ?_)
  have h1 := weight_bound (k := k) hC hC zero_le_one (norm_nonneg _) (norm_nonneg _) zero_le_one
    (h t ht k) (h t ht k) (one_le_weight k)
  rw [Real.norm_of_nonneg (by positivity), sq]
  linarith

theorem amplitude_coe (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (amplitude f t : Mom → ℂ) =ᵐ[dbar] yy f t := by
  rw [amplitude_eq]; exact FreeTensor.toL2_coe (memLp_yy hf hT ht)

/-! ### The equation for fixed momentum -/

theorem continuousOn_uu (hf : IsDrive f) (T : ℝ) (k : Mom) :
    ContinuousOn (fun t => uu f t k) (Set.Icc 0 T) := by
  obtain ⟨R, hR⟩ := hf.2 T
  suffices h : ContinuousOn (fun t => ∫ x : Fin 3 → ℝ,
      Complex.exp (-(∑ a, k a * x a : ℝ) * Complex.I) * (f t x : ℂ)) (Set.Icc 0 T) from
    continuousOn_const.mul h
  refine continuousOn_integral_of_compact_support (E := ℂ) (μ := volume)
    (f := fun (t : ℝ) (x : Fin 3 → ℝ) =>
      Complex.exp (-(∑ a, k a * x a : ℝ) * Complex.I) * (f t x : ℂ))
    (isCompact_closedBall (0 : Fin 3 → ℝ) R) (Continuous.continuousOn ?_) fun t x ht hx => ?_
  · have h2 : Continuous fun q : ℝ × (Fin 3 → ℝ) => f q.1 q.2 := hf.1.continuous
    exact (Complex.continuous_exp.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp h2)
  · rw [hR t ht x ((not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h)).trans_le
      (Drag.norm_le_eucl x))]
    simp

theorem hasDerivAt_uu (hf : IsDrive f) {T t : ℝ} (ht : t ∈ Set.Ioo 0 T) (k : Mom) :
    HasDerivAt (fun t => uu f t k) (uu (timeD f) t k) t := (hasDerivAt_fourier hf ht k).const_mul _

/-- The amplitude in the interaction picture. -/
theorem yy_eq (f : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (k : Mom) :
    yy f t k = -Complex.I * (Complex.exp (-(t * disp k : ℝ) * Complex.I) *
      ∫ s in (0 : ℝ)..t, Complex.exp ((s * disp k : ℝ) * Complex.I) * uu f s k) := by
  rw [yy]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem continuousOn_integrand (hf : IsDrive f) (T : ℝ) (k : Mom) :
    ContinuousOn (fun s => Complex.exp ((s * disp k : ℝ) * Complex.I) * uu f s k) (Set.Icc 0 T) :=
  (Continuous.continuousOn (by fun_prop)).mul (continuousOn_uu hf T k)

theorem hasDerivAt_yy (hf : IsDrive f) {T t : ℝ} (ht : t ∈ Set.Ioo 0 T) (k : Mom) :
    HasDerivAt (fun t => yy f t k) (-Complex.I * (disp k * yy f t k + uu f t k)) t := by
  have ht' := Set.Ioo_subset_Icc_self ht
  have hc := continuousOn_integrand hf T k
  have h1 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t,
      Complex.exp ((s * disp k : ℝ) * Complex.I) * uu f s k)
      (Complex.exp ((t * disp k : ℝ) * Complex.I) * uu f t k) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hc.continuousAt (Icc_mem_nhds ht.1 ht.2))
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht.1.le]
      exact hc.mono (Set.Icc_subset_Icc le_rfl ht.2.le)
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Set.Ioo_subset_Icc_self) t ht
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-(t * disp k : ℝ) * Complex.I))
      (Complex.exp (-(t * disp k : ℝ) * Complex.I) * (-(disp k : ℂ) * Complex.I)) t := by
    have h3 := ((((hasDerivAt_id t).mul_const (disp k)).ofReal_comp.neg).mul_const Complex.I).cexp
    simpa using h3
  refine ((h2.mul h1).const_mul (-Complex.I)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => yy_eq f t k) |>.congr_deriv ?_
  have h4 : Complex.exp (-(t * disp k : ℝ) * Complex.I) *
      Complex.exp ((t * disp k : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [yy_eq]
  linear_combination (-Complex.I * uu f t k) * h4

theorem continuousOn_yy (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (k : Mom) :
    ContinuousOn (fun t => yy f t k) (Set.Icc 0 T) := by
  have h1 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t,
      Complex.exp ((s * disp k : ℝ) * Complex.I) * uu f s k) (Set.Icc 0 T) := by
    have h2 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T) (μ := volume)
      (f := fun s => Complex.exp ((s * disp k : ℝ) * Complex.I) * uu f s k) (by
        rw [Set.uIcc_of_le hT]
        exact (continuousOn_integrand hf T k).integrableOn_compact isCompact_Icc)
    rwa [Set.uIcc_of_le hT] at h2
  simp_rw [yy_eq]
  exact continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul h1)

theorem yy_zero (f : ℝ → (Fin 3 → ℝ) → ℝ) (k : Mom) : yy f 0 k = 0 := by
  rw [yy, intervalIntegral.integral_same, mul_zero]

theorem hasDerivAt_conj {y : ℝ → ℂ} {y' : ℂ} {t : ℝ} (hy : HasDerivAt y y' t) :
    HasDerivAt (fun t => conj (y t)) (conj y') t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hy

theorem hasDerivAt_re {y : ℝ → ℂ} {y' : ℂ} {t : ℝ} (hy : HasDerivAt y y' t) :
    HasDerivAt (fun t => (y t).re) y'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hy

theorem normSq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (conj z * z).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp

/-- The density of the pairing `2 Re ⟨u_{h_s}, z_s⟩`. -/
def pp (h f : ℝ → (Fin 3 → ℝ) → ℝ) (s : ℝ) (k : Mom) : ℝ := 2 * (conj (uu h s k) * yy f s k).re

theorem continuousOn_pp (hh : IsDrive h) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (k : Mom) :
    ContinuousOn (fun s => pp h f s k) (Set.Icc 0 T) :=
  continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    ((Complex.continuous_conj.comp_continuousOn (continuousOn_uu hh T k)).mul
      (continuousOn_yy hf hT k)))

theorem intervalIntegrable_pp (hh : IsDrive h) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (k : Mom) :
    IntervalIntegrable (fun s => pp h f s k) volume 0 T := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hT]
  exact continuousOn_pp hh hf hT k

/-- The work identity for one momentum. -/
theorem energy_point (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (k : Mom) :
    disp k * ‖yy f T k‖ ^ 2 + pp f f T k = ∫ s in (0 : ℝ)..T, pp (timeD f) f s k := by
  set φ : ℝ → ℝ := fun t =>
    ((disp k : ℂ) * (conj (yy f t k) * yy f t k) + 2 * (conj (uu f t k) * yy f t k)).re with hφ
  have hval : ∀ t, φ t = disp k * ‖yy f t k‖ ^ 2 + pp f f t k := fun t => by
    rw [hφ, normSq_eq_re, pp]
    simp only [Complex.add_re, Complex.re_ofReal_mul]
    congr 1
    simp
  have hy := continuousOn_yy hf hT k
  have hu := continuousOn_uu hf T k
  have hc : ContinuousOn φ (Set.Icc 0 T) := by
    refine Complex.continuous_re.comp_continuousOn ((continuousOn_const.mul
      ((Complex.continuous_conj.comp_continuousOn hy).mul hy)).add (continuousOn_const.mul
        ((Complex.continuous_conj.comp_continuousOn hu).mul hy)))
  have hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ (pp (timeD f) f t k) t := fun t ht => by
    have h1 := hasDerivAt_yy hf ht k
    have h2 := hasDerivAt_uu hf ht k
    refine (hasDerivAt_re ((((hasDerivAt_conj h1).mul h1).const_mul (disp k : ℂ)).add
      (((hasDerivAt_conj h2).mul h1).const_mul 2))).congr_deriv ?_
    rw [pp]
    generalize yy f t k = y
    generalize uu f t k = u
    generalize uu (timeD f) t k = u'
    simp only [map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc hd
    (intervalIntegrable_pp (isDrive_timeD hf) hf hT k)
  rw [h1, hval, hval, yy_zero, pp, pp, yy_zero]
  simp

/-- The momentum identity for one momentum. -/
theorem momentum_point (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (b : Fin 3) (k : Mom) :
    k b * ‖yy f T k‖ ^ 2 = -∫ s in (0 : ℝ)..T, pp (Drag.spaceDeriv b f) f s k := by
  set φ : ℝ → ℝ := fun t => ((k b : ℂ) * (conj (yy f t k) * yy f t k)).re with hφ
  have hval : ∀ t, φ t = k b * ‖yy f t k‖ ^ 2 := fun t => by
    rw [hφ, normSq_eq_re]; simp only [Complex.re_ofReal_mul]
  have hy := continuousOn_yy hf hT k
  have hc : ContinuousOn φ (Set.Icc 0 T) := Complex.continuous_re.comp_continuousOn
    (continuousOn_const.mul ((Complex.continuous_conj.comp_continuousOn hy).mul hy))
  have hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ (-pp (Drag.spaceDeriv b f) f t k) t := fun t ht => by
    have h1 := hasDerivAt_yy hf ht k
    refine (hasDerivAt_re (((hasDerivAt_conj h1).mul h1).const_mul (k b : ℂ))).congr_deriv ?_
    have h2 : uu (Drag.spaceDeriv b f) t k = (k b : ℂ) * Complex.I * uu f t k := by
      rw [uu, uu, Drag.fourier_spaceDeriv hf b (Set.Ioo_subset_Icc_self ht)]; ring
    rw [pp, h2]
    generalize yy f t k = y
    generalize uu f t k = u
    simp only [map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc hd
    (intervalIntegrable_pp (Drag.isDrive_spaceDeriv hf b) hf hT k).neg
  rw [intervalIntegral.integral_neg, hval, hval, yy_zero] at h1
  rw [h1]
  simp

/-! ### Integration in the momentum -/

/-- The pairing is integrable in time and momentum. -/
theorem integrable_pp (hh : IsDrive h) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (Function.uncurry (pp h f)) ((volume.restrict (Set.Ioc 0 T)).prod dbar) := by
  obtain ⟨A, hA, h1⟩ := uu_bound hh T
  obtain ⟨B, hB, h2⟩ := yy_bound hf hT
  have hm : StronglyMeasurable (Function.uncurry (pp h f)) := by
    have h3 := (stronglyMeasurable_uu hh)
    have h4 := (stronglyMeasurable_yy hf)
    exact (Complex.continuous_re.comp_stronglyMeasurable
      ((Complex.continuous_conj.comp_stronglyMeasurable h3).mul h4)).const_mul 2
  have hi : Integrable (fun q : ℝ × Mom => 2 * (1 * A * B * (1 / (1 + eucl q.2) ^ 4)))
      ((volume.restrict (Set.Ioc 0 T)).prod dbar) :=
    ((integrable_weight.const_mul (1 * A * B)).const_mul 2).comp_snd _
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0 : ℝ)) (b := T)))]
    with q hq
  have hq' : q.1 ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hq
  have h5 := weight_bound (k := q.2) hA hB zero_le_one (norm_nonneg _) (norm_nonneg _) zero_le_one
    (h1 q.1 hq' q.2) (h2 q.1 hq' q.2) (one_le_weight q.2)
  change ‖2 * (conj (uu h q.1 q.2) * yy f q.1 q.2).re‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  linarith

/-- The pairing of the amplitude with a one-particle vector. -/
theorem pairing_eq (hh : IsDrive h) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {s : ℝ}
    (hs : s ∈ Set.Icc 0 T) :
    2 * (⟪oneParticle (h s), amplitude f s⟫_ℂ).re = ∫ k, pp h f s k ∂dbar := by
  have h1 := L2.integrable_inner (𝕜 := ℂ) (oneParticle (h s)) (amplitude f s)
  rw [L2.inner_def]
  have h2 : (∫ k, ⟪oneParticle (h s) k, amplitude f s k⟫_ℂ ∂dbar).re =
      ∫ k, (⟪oneParticle (h s) k, amplitude f s k⟫_ℂ).re ∂dbar := (integral_re h1).symm
  rw [h2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [oneParticle_coe (hh.isTest hs), amplitude_coe hf hT hs] with k a1 a2
  rw [a1, a2, RCLike.inner_apply, mul_comm (yy f s k)]
  rfl

/-- Integration of the pairing in time. -/
theorem integral_pairing (hh : IsDrive h) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => 2 * (⟪oneParticle (h s), amplitude f s⟫_ℂ).re) volume 0 T ∧
      Integrable (fun k => ∫ s in (0 : ℝ)..T, pp h f s k) dbar ∧
      ∫ s in (0 : ℝ)..T, 2 * (⟪oneParticle (h s), amplitude f s⟫_ℂ).re =
        ∫ k, (∫ s in (0 : ℝ)..T, pp h f s k) ∂dbar := by
  have hi := integrable_pp hh hf hT
  have h1 : ∀ s ∈ Set.Ioc 0 T, ∫ k, pp h f s k ∂dbar =
      2 * (⟪oneParticle (h s), amplitude f s⟫_ℂ).re := fun s hs =>
    (pairing_eq hh hf hT (Set.Ioc_subset_Icc_self hs)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine hi.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using h1 s hs
  · simp_rw [intervalIntegral.integral_of_le hT]
    exact hi.integral_prod_right
  · simp_rw [intervalIntegral.integral_of_le hT]
    rw [← integral_integral_swap hi]
    exact (setIntegral_congr_fun measurableSet_Ioc h1).symm

/-- The intensity is the squared modulus of the amplitude function. -/
theorem intensity_yy (f : ℝ → (Fin 3 → ℝ) → ℝ) (T : ℝ) :
    intensity f T = dbar.withDensity fun k => ENNReal.ofReal (‖yy f T k‖ ^ 2) := by
  rw [intensity]
  congr 1
  funext k
  congr 1
  have h1 : ∀ s : ℝ, Complex.exp ((s * disp k : ℝ) * Complex.I) * uu f s k =
      (√(struct k) : ℂ) * (Complex.exp ((s * disp k : ℝ) * Complex.I) * fourier (f s) k) := fun s => by
    rw [uu]; ring
  rw [yy_eq]
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I,
    norm_phase_exp, one_mul, one_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Drag.struct_nonneg k)]

/-- Integration against the intensity, for weights that grow at most quadratically. -/
theorem integral_intensity_yy (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {m : Mom → ℝ} (hm : Continuous m)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ k, |m k| ≤ M * (1 + eucl k) ^ 2) :
    Integrable (fun k => m k * ‖yy f T k‖ ^ 2) dbar ∧ Integrable m (intensity f T) ∧
      ∫ k, m k ∂intensity f T = ∫ k, m k * ‖yy f T k‖ ^ 2 ∂dbar := by
  obtain ⟨C, hC, h⟩ := yy_bound hf hT
  have hTT : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have h0 : Integrable (fun k => m k * ‖yy f T k‖ ^ 2) dbar := by
    refine (integrable_weight.const_mul (M * C * C)).mono'
      (hm.aestronglyMeasurable.mul ((aesm_yy hf T).norm.pow 2)) (Eventually.of_forall fun k => ?_)
    have h1 := weight_bound (k := k) hC hC hM (norm_nonneg _) (norm_nonneg _) (abs_nonneg _)
      (h T hTT k) (h T hTT k) (hb k)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖yy f T k‖), sq]
    exact h1
  have hmeas : Measurable fun k => ENNReal.ofReal (‖yy f T k‖ ^ 2) := by
    have h1 := (stronglyMeasurable_yy hf).comp_measurable
      (measurable_const.prodMk measurable_id : Measurable fun k : Mom => (T, k))
    exact ENNReal.measurable_ofReal.comp (h1.norm.measurable.pow_const 2)
  have hlt : ∀ᵐ k ∂dbar, ENNReal.ofReal (‖yy f T k‖ ^ 2) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hre : ∀ k, (ENNReal.ofReal (‖yy f T k‖ ^ 2)).toReal • m k = m k * ‖yy f T k‖ ^ 2 := fun k => by
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  refine ⟨h0, ?_, ?_⟩
  · rw [intensity_yy, integrable_withDensity_iff_integrable_smul' hmeas hlt]
    simp_rw [hre]; exact h0
  · rw [intensity_yy, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    simp_rw [hre]

/-- **The work identity of the coherent state.** -/
theorem coherent_work (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) :
    Integrable disp (intensity f T) ∧
      ∫ k, disp k ∂intensity f T + 2 * (⟪oneParticle (f T), amplitude f T⟫_ℂ).re =
        ∫ s in (0 : ℝ)..T, 2 * (⟪oneParticle (timeD f s), amplitude f s⟫_ℂ).re := by
  have hc := Drag.soundSpeed_pos
  obtain ⟨h1, h2, h3⟩ := integral_intensity_yy hf hT Drag.continuous_disp
    (M := 1 + soundSpeed) (by positivity) fun k => by
      rw [abs_of_nonneg (Drag.disp_nonneg k)]; exact disp_le_weight k
  refine ⟨h2, ?_⟩
  obtain ⟨-, h4, h5⟩ := integral_pairing (isDrive_timeD hf) hf hT
  have h6 : Integrable (fun k => pp f f T k) dbar := by
    refine (h4.sub h1).congr (Eventually.of_forall fun k => ?_)
    simp only [Pi.sub_apply]
    rw [← energy_point hf hT k]; ring
  rw [h5, h3, pairing_eq hf hf hT ⟨hT, le_rfl⟩, ← integral_add h1 h6]
  exact integral_congr_ae (Eventually.of_forall fun k => energy_point hf hT k)

/-- **The momentum identity of the coherent state.** -/
theorem coherent_momentum (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (b : Fin 3) :
    Integrable (fun k : Mom => k b) (intensity f T) ∧
      ∫ k : Mom, k b ∂intensity f T =
        -∫ s in (0 : ℝ)..T, 2 * (⟪oneParticle (partialD b (f s)), amplitude f s⟫_ℂ).re := by
  obtain ⟨h1, h2, h3⟩ := integral_intensity_yy hf hT (continuous_apply b) (M := 1) zero_le_one
    fun k => coord_le_weight k b
  refine ⟨h2, ?_⟩
  obtain ⟨-, h4, h5⟩ := integral_pairing (Drag.isDrive_spaceDeriv hf b) hf hT
  have h6 : ∫ s in (0 : ℝ)..T, 2 * (⟪oneParticle (partialD b (f s)), amplitude f s⟫_ℂ).re =
      ∫ s in (0 : ℝ)..T, 2 * (⟪oneParticle (Drag.spaceDeriv b f s), amplitude f s⟫_ℂ).re := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hT] at hs
    rw [spaceDeriv_eq hf hs]
  rw [h6, h5, h3, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun k => momentum_point hf hT b k)

end LandauDrag.WorkProof
