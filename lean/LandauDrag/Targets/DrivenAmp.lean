-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.FockField
public import LandauDrag.Targets.DragPeak
public import LandauDrag.Targets.DragFourier

@[expose] public section

/-!
# The amplitude of the driven state

The amplitude is a differentiable curve in the one-particle space. It solves
`i z' = E z + u_{f_t}`, and its moments are bounded on bounded time intervals.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DrivenProof

open StaticProof CurrentProof StrongProof

/-! ### Curves in `L²` given by functions of the momentum -/

theorem memLp_diff {φ ψ : Mom → ℂ} (h : MemLp φ 2 dbar) (h' : MemLp ψ 2 dbar) :
    MemLp (fun k => φ k - ψ k) 2 dbar := h.sub h'

theorem memLp_plus {φ ψ : Mom → ℂ} (h : MemLp φ 2 dbar) (h' : MemLp ψ 2 dbar) :
    MemLp (fun k => φ k + ψ k) 2 dbar := h.add h'

theorem norm_toL2_sq {φ : Mom → ℂ} (h : MemLp φ 2 dbar) : ‖toL2 dbar φ‖ ^ 2 = ∫ k, ‖φ k‖ ^ 2 ∂dbar := by
  rw [norm_sq_integral]
  refine integral_congr_ae ?_
  filter_upwards [toL2_coe h] with k hk
  rw [hk]

theorem toL2_sub {φ ψ : Mom → ℂ} (h : MemLp φ 2 dbar) (h' : MemLp ψ 2 dbar) :
    toL2 dbar φ - toL2 dbar ψ = toL2 dbar (fun k => φ k - ψ k) := by
  refine (FreeTensor.toL2_eq ?_).symm
  filter_upwards [Lp.coeFn_sub (toL2 dbar φ) (toL2 dbar ψ), toL2_coe h, toL2_coe h'] with k h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

theorem toL2_add {φ ψ : Mom → ℂ} (h : MemLp φ 2 dbar) (h' : MemLp ψ 2 dbar) :
    toL2 dbar φ + toL2 dbar ψ = toL2 dbar (fun k => φ k + ψ k) := by
  refine (FreeTensor.toL2_eq ?_).symm
  filter_upwards [Lp.coeFn_add (toL2 dbar φ) (toL2 dbar ψ), toL2_coe h, toL2_coe h'] with k h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

theorem toL2_smul {φ : Mom → ℂ} (h : MemLp φ 2 dbar) (c : ℂ) :
    c • toL2 dbar φ = toL2 dbar (fun k => c * φ k) := by
  refine (FreeTensor.toL2_eq ?_).symm
  filter_upwards [Lp.coeFn_smul c (toL2 dbar φ), toL2_coe h] with k h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

/-- Dominated convergence in `L²`. -/
theorem tendsto_toL2 {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ψ : ι → Mom → ℂ}
    {ψ₀ : Mom → ℂ} {G : Mom → ℝ} (hψ : ∀ i, MemLp (ψ i) 2 dbar) (hψ₀ : MemLp ψ₀ 2 dbar)
    (hG : Integrable (fun k => G k ^ 2) dbar) (hb : ∀ᶠ i in l, ∀ k, ‖ψ i k - ψ₀ k‖ ≤ G k)
    (hlim : ∀ k, Tendsto (fun i => ψ i k) l (𝓝 (ψ₀ k))) :
    Tendsto (fun i => toL2 dbar (ψ i)) l (𝓝 (toL2 dbar ψ₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun i => ∫ k, ‖ψ i k - ψ₀ k‖ ^ 2 ∂dbar) l (𝓝 (∫ _k : Mom, (0 : ℝ) ∂dbar)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => G k ^ 2)
      (Eventually.of_forall fun i => (((hψ i).sub hψ₀).aestronglyMeasurable.norm.pow 2)) ?_ hG
      (Eventually.of_forall fun k => ?_)
    · filter_upwards [hb] with i hi
      refine Eventually.of_forall fun k => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hi k) 2
    · have h2 := ((hlim k).sub_const (ψ₀ k)).norm.pow 2
      simpa using h2
  rw [integral_zero] at h1
  have h3 := h1.sqrt
  rw [Real.sqrt_zero] at h3
  refine h3.congr fun i => ?_
  rw [toL2_sub (hψ i) hψ₀, ← norm_toL2_sq (memLp_diff (hψ i) hψ₀), Real.sqrt_sq (norm_nonneg _)]

/-- The derivative of a curve in `L²`, from the derivative at each momentum. -/
theorem hasDerivAt_toL2 {φ φ' : ℝ → Mom → ℂ} {G : Mom → ℝ} {s : ℝ} (hφ : ∀ t, MemLp (φ t) 2 dbar)
    (hφ' : MemLp (φ' s) 2 dbar) (hd : ∀ t k, HasDerivAt (fun t => φ t k) (φ' t k) t)
    (hG : Integrable (fun k => G k ^ 2) dbar) (hb : ∀ t ∈ Metric.ball s 1, ∀ k, ‖φ' t k‖ ≤ G k) :
    HasDerivAt (fun t => toL2 dbar (φ t)) (toL2 dbar (φ' s)) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hs : s ∈ Metric.ball s 1 := Metric.mem_ball_self one_pos
  have h1 : ∀ t, slope (fun t => toL2 dbar (φ t)) s t =
      toL2 dbar fun k => (((t - s)⁻¹ : ℝ) : ℂ) * (φ t k - φ s k) := fun t => by
    rw [slope_def_module, toL2_sub (hφ t) (hφ s), ← toL2_smul (memLp_diff (hφ t) (hφ s))]
    rfl
  simp_rw [funext h1]
  refine tendsto_toL2 (G := fun k => 2 * G k) (fun t => (memLp_diff (hφ t) (hφ s)).const_mul _) hφ'
    ((hG.const_mul 4).congr (Eventually.of_forall fun k => by simp only; ring)) ?_ fun k => ?_
  · have hball : Metric.ball s 1 ∈ 𝓝[≠] s := mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s one_pos)
    filter_upwards [hball, self_mem_nhdsWithin] with t ht hts k
    have h2 := (convex_ball s 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hd r k).hasDerivWithinAt) (fun r hr => hb r hr k) hs ht
    have h3 : 0 < ‖t - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hts)
    have h4 : ‖(((t - s)⁻¹ : ℝ) : ℂ) * (φ t k - φ s k)‖ ≤ G k := by
      rw [norm_mul, Complex.norm_real, norm_inv, inv_mul_le_iff₀ h3, mul_comm]
      exact h2
    exact (norm_sub_le _ _).trans (by linarith [hb s hs k])
  · have h2 := hasDerivAt_iff_tendsto_slope.1 (hd s k)
    refine h2.congr fun t => ?_
    rw [slope_def_module]
    rfl

/-! ### The source -/

/-- The function `(1 + |k|)⁻²`, a common square integrable bound. -/
def decay (k : Mom) : ℝ := 1 / (1 + eucl k) ^ 2

theorem decay_nonneg (k : Mom) : 0 ≤ decay k := by
  have := FreeFourier.eucl_nonneg k
  unfold decay; positivity

theorem integrable_decay_sq (A : ℝ) : Integrable (fun k => (A * decay k) ^ 2) dbar := by
  refine ((Drag.integrable_decay_mom.const_mul (A ^ 2)).smul_measure_nnreal).congr
    (Eventually.of_forall fun k => ?_)
  have := FreeFourier.eucl_nonneg k
  simp only [decay]
  field_simp

theorem memLp_of_decay {φ : Mom → ℂ} (hφ : Continuous φ) {A : ℝ} (h : ∀ k, ‖φ k‖ ≤ A * decay k) :
    MemLp φ 2 dbar := by
  refine (memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).2 ?_
  refine (integrable_decay_sq A).mono' (hφ.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h k) 2

theorem norm_toL2_le {φ : Mom → ℂ} (hφ : Continuous φ) {A : ℝ} (h : ∀ k, ‖φ k‖ ≤ A * decay k) :
    ‖toL2 dbar φ‖ ≤ √(∫ k, (A * decay k) ^ 2 ∂dbar) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_toL2_sq (memLp_of_decay hφ h)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun k => sq_nonneg _) (integrable_decay_sq A)
    (Eventually.of_forall fun k => pow_le_pow_left₀ (norm_nonneg _) (h k) 2)

theorem one_add_disp_le (k : Mom) : 1 + disp k ≤ (1 + soundSpeed) * (1 + eucl k) ^ 2 := by
  have h0 := FreeFourier.eucl_nonneg k
  have hc := FreeFourier.soundSpeed_pos
  have h1 : √(eucl k ^ 2 + soundSpeed ^ 2) ≤ eucl k + soundSpeed :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg h0 hc.le]⟩
  have h2 : disp k ≤ eucl k * (eucl k + soundSpeed) := mul_le_mul_of_nonneg_left h1 h0
  nlinarith [mul_nonneg h0 hc.le, mul_nonneg (mul_nonneg h0 h0) hc.le]

/-- A drive, frozen outside of `[0, T]`. -/
def clampT {T : ℝ} (hT : 0 ≤ T) (r : ℝ) : ℝ := (Set.projIcc 0 T hT r : ℝ)

theorem clampT_mem {T : ℝ} (hT : 0 ≤ T) (r : ℝ) : clampT hT r ∈ Set.Icc 0 T :=
  (Set.projIcc 0 T hT r).2

theorem clampT_of_mem {T : ℝ} (hT : 0 ≤ T) {r : ℝ} (hr : r ∈ Set.Icc 0 T) : clampT hT r = r := by
  rw [clampT, Set.projIcc_of_mem hT hr]

theorem continuous_clampT {T : ℝ} (hT : 0 ≤ T) : Continuous (clampT hT) :=
  continuous_subtype_val.comp continuous_projIcc

section Source

variable {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T)

include hf in
theorem continuous_fourier_drive :
    Continuous fun p : ℝ × Mom => fourier (f (clampT hT p.1)) p.2 := by
  obtain ⟨R, hR⟩ := hf.2 T
  have h1 : Continuous (Function.uncurry fun (p : ℝ × Mom) (x : Fin 3 → ℝ) =>
      Drag.phase p.2 x * (f (clampT hT p.1) x : ℂ)) := by
    refine (Drag.continuous_phase.comp (by fun_prop : Continuous fun q : (ℝ × Mom) × (Fin 3 → ℝ) =>
      (q.1.2, q.2))).mul (Complex.continuous_ofReal.comp ?_)
    have h2 : Continuous fun q : (ℝ × Mom) × (Fin 3 → ℝ) => (clampT hT q.1.1, q.2) :=
      ((continuous_clampT hT).comp (by fun_prop)).prodMk (by fun_prop)
    exact hf.1.continuous.comp h2
  have h3 := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Fin 3 → ℝ))) h1
    (isCompact_closedBall (0 : Fin 3 → ℝ) R)
  refine h3.congr fun p => ?_
  rw [Drag.fourier_eq]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [hR _ (clampT_mem hT _) x, Complex.ofReal_zero, mul_zero]
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact hx.trans_le (Drag.norm_le_eucl x)

/-- The source `√S(k) f̂_r(k)`. -/
def srcT (f : ℝ → (Fin 3 → ℝ) → ℝ) (r : ℝ) (k : Mom) : ℂ :=
  (√(struct k) : ℂ) * fourier (f (clampT hT r)) k

include hf in
theorem continuous_srcT : Continuous fun p : ℝ × Mom => srcT hT f p.1 p.2 :=
  (Complex.continuous_ofReal.comp ((Drag.continuous_struct.comp continuous_snd).sqrt)).mul
    (continuous_fourier_drive hf hT)

include hf in
theorem srcT_time (k : Mom) : Continuous fun r : ℝ => srcT hT f r k := by
  have h := (continuous_srcT hf hT).comp (by fun_prop : Continuous fun r : ℝ => (r, k))
  exact h

include hf in
theorem srcT_mom (r : ℝ) : Continuous (srcT hT f r) := by
  have h := (continuous_srcT hf hT).comp (by fun_prop : Continuous fun k : Mom => (r, k))
  exact h

include hf in
/-- All the bounds on the source that are used, with one constant. -/
theorem exists_source_bound (n : ℕ) : ∃ A, 0 ≤ A ∧ ∀ r k,
    (1 + disp k) ^ n * ‖srcT hT f r k‖ ≤ A * decay k ∧
      (1 + disp k) ^ n * ‖fourier (f (clampT hT r)) k‖ ≤ A * decay k := by
  obtain ⟨C, hC, h⟩ := Drag.drive_decay hf T (2 * n + 2)
  have hc := FreeFourier.soundSpeed_pos
  refine ⟨(1 + soundSpeed) ^ n * C, by positivity, fun r k => ?_⟩
  have h0 := FreeFourier.eucl_nonneg k
  have hd := FreeFourier.disp_nonneg k
  have h1 := h _ (clampT_mem hT r) k
  have h2 : (1 + disp k) ^ n * ‖fourier (f (clampT hT r)) k‖ ≤
      (1 + soundSpeed) ^ n * C * decay k := by
    have h3 : (1 + disp k) ^ n ≤ ((1 + soundSpeed) * (1 + eucl k) ^ 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (one_add_disp_le k) n
    refine (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans ?_
    rw [decay, mul_one_div, le_div_iff₀ (by positivity)]
    calc ((1 + soundSpeed) * (1 + eucl k) ^ 2) ^ n * ‖fourier (f (clampT hT r)) k‖ * (1 + eucl k) ^ 2
        = (1 + soundSpeed) ^ n * ((1 + eucl k) ^ (2 * n + 2) * ‖fourier (f (clampT hT r)) k‖) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  refine ⟨le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2, h2⟩
  rw [srcT, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  exact Real.sqrt_le_one.2 (FreeFourier.struct_le_one k)

/-! ### The amplitude at each momentum -/

/-- The amplitude at the momentum `k`. -/
def ampT (f : ℝ → (Fin 3 → ℝ) → ℝ) (s : ℝ) (k : Mom) : ℂ :=
  -Complex.I * ∫ r in (0 : ℝ)..s, Complex.exp (-((s - r) * disp k : ℝ) * Complex.I) * srcT hT f r k

include hf in
theorem continuous_ampT : Continuous fun p : ℝ × Mom => ampT hT f p.1 p.2 := by
  refine continuous_const.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × Mom) (r : ℝ) =>
      Complex.exp (-((p.1 - r) * disp p.2 : ℝ) * Complex.I) * srcT hT f r p.2) ?_ continuous_fst
  have h1 : Continuous fun q : (ℝ × Mom) × ℝ => (q.1.1 - q.2) * disp q.1.2 :=
    (by fun_prop : Continuous fun q : (ℝ × Mom) × ℝ => q.1.1 - q.2).mul
      (FreeFourier.continuous_disp.comp (by fun_prop))
  refine (((Complex.continuous_ofReal.comp h1).neg.mul continuous_const).cexp).mul ?_
  exact (continuous_srcT hf hT).comp (by fun_prop : Continuous fun q : (ℝ × Mom) × ℝ => (q.2, q.1.2))

include hf in
theorem ampT_time (k : Mom) : Continuous fun r : ℝ => ampT hT f r k := by
  have h := (continuous_ampT hf hT).comp (by fun_prop : Continuous fun r : ℝ => (r, k))
  exact h

include hf in
theorem ampT_mom (r : ℝ) : Continuous (ampT hT f r) := by
  have h := (continuous_ampT hf hT).comp (by fun_prop : Continuous fun k : Mom => (r, k))
  exact h

theorem ampT_factor (s : ℝ) (k : Mom) : ampT hT f s k =
    -Complex.I * (Complex.exp (-(s * disp k : ℝ) * Complex.I) *
      ∫ r in (0 : ℝ)..s, Complex.exp ((r * disp k : ℝ) * Complex.I) * srcT hT f r k) := by
  rw [ampT, ← intervalIntegral.integral_const_mul (Complex.exp (-(s * disp k : ℝ) * Complex.I))]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  change _ = Complex.exp (-(s * disp k : ℝ) * Complex.I) * _
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

include hf in
/-- The equation `z' = -i (E z + u)` at each momentum. -/
theorem hasDerivAt_ampT (s : ℝ) (k : Mom) : HasDerivAt (fun s => ampT hT f s k)
    (-Complex.I * ((disp k : ℂ) * ampT hT f s k + srcT hT f s k)) s := by
  have hc : Continuous fun r : ℝ => Complex.exp ((r * disp k : ℝ) * Complex.I) * srcT hT f r k := by
    have e1 : Continuous fun r : ℝ => Complex.exp ((r * disp k : ℝ) * Complex.I) := by fun_prop
    exact e1.mul (srcT_time hf hT k)
  have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp (-(s * disp k : ℝ) * Complex.I))
      (Complex.exp (-(s * disp k : ℝ) * Complex.I) * (-(disp k : ℂ) * Complex.I)) s := by
    have h3 : HasDerivAt (fun s : ℝ => s * disp k) (disp k) s := by
      simpa using (hasDerivAt_id s).mul_const (disp k)
    exact (h3.ofReal_comp.neg.mul_const Complex.I).cexp
  have h4 := (h2.mul h1).const_mul (-Complex.I)
  have h5 : Complex.exp (-(s * disp k : ℝ) * Complex.I) * Complex.exp ((s * disp k : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ampT_factor hT s k)
  rw [ampT_factor]
  linear_combination -Complex.I * srcT hT f s k * h5

theorem norm_ampT_le {s : ℝ} {k : Mom} {B : ℝ} (h : ∀ r, ‖srcT hT f r k‖ ≤ B) :
    ‖ampT hT f s k‖ ≤ B * |s| := by
  rw [ampT, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s) (C := B)
    (f := fun r => Complex.exp (-((s - r) * disp k : ℝ) * Complex.I) * srcT hT f r k) fun r _ => by
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]; exact h r
  rwa [sub_zero] at h1

include hf in
theorem exists_amp_bound (n : ℕ) : ∃ A, 0 ≤ A ∧ ∀ s k,
    (1 + disp k) ^ n * ‖ampT hT f s k‖ ≤ A * |s| * decay k := by
  obtain ⟨A, hA, h⟩ := exists_source_bound hf hT n
  refine ⟨A, hA, fun s k => ?_⟩
  have hd := FreeFourier.disp_nonneg k
  have h1 : 0 < (1 + disp k) ^ n := by positivity
  have h2 := norm_ampT_le hT (s := s) (k := k) (B := A * decay k / (1 + disp k) ^ n) fun r => by
    rw [le_div_iff₀ h1, mul_comm]; exact (h r k).1
  calc (1 + disp k) ^ n * ‖ampT hT f s k‖
      ≤ (1 + disp k) ^ n * (A * decay k / (1 + disp k) ^ n * |s|) := mul_le_mul_of_nonneg_left h2 h1.le
    _ = _ := by field_simp

theorem amplitude_eq {s : ℝ} (hs : s ∈ Set.Icc 0 T) : amplitude f s = toL2 dbar (ampT hT f s) := by
  rw [amplitude]
  congr 1
  funext k
  rw [ampT]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le hs.1] at hr
  change Complex.exp _ * _ = Complex.exp _ * srcT hT f r k
  rw [srcT, clampT_of_mem hT ⟨hr.1, hr.2.trans hs.2⟩]

include hf in
theorem memLp_ampT (s : ℝ) : MemLp (ampT hT f s) 2 dbar := by
  obtain ⟨A, -, h⟩ := exists_amp_bound hf hT 0
  exact memLp_of_decay (ampT_mom hf hT s)
    fun k => by simpa using h s k

include hf hT in
/-- **The curves of the driven state** in the one-particle space: the amplitude `z`, the source `u`,
the energy vector `y = E z` and the vector `v` with `u = √E v`. -/
theorem exists_curves : ∃ z u y v : ℝ → Lp ℂ 2 dbar,
    (∀ s ∈ Set.Icc 0 T, z s = amplitude f s) ∧ (∀ s ∈ Set.Icc 0 T, u s = oneParticle (f s)) ∧
    Continuous u ∧ Continuous y ∧ (∀ s, HasDerivAt z (-(Complex.I • (y s + u s))) s) ∧
    (∀ s, (y s : Mom → ℂ) =ᵐ[dbar] fun k => (disp k : ℂ) * z s k) ∧ (∀ s, IsRoot (u s) (v s)) ∧
    ∃ B, ∀ s, ‖u s‖ ≤ B ∧ ‖v s‖ ≤ B := by
  obtain ⟨A₀, hA₀, h₀⟩ := exists_source_bound hf hT 0
  obtain ⟨A₁, hA₁, h₁⟩ := exists_amp_bound hf hT 1
  obtain ⟨A₂, hA₂, h₂⟩ := exists_amp_bound hf hT 0
  have hu : ∀ s k, ‖srcT hT f s k‖ ≤ A₀ * decay k := fun s k => by simpa using (h₀ s k).1
  have hy : ∀ s k, ‖(disp k : ℂ) * ampT hT f s k‖ ≤ A₁ * |s| * decay k := fun s k => by
    refine le_trans ?_ (h₁ s k)
    have hd := FreeFourier.disp_nonneg k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have cu : ∀ s, Continuous (srcT hT f s) := srcT_mom hf hT
  have cy : ∀ s, Continuous fun k => (disp k : ℂ) * ampT hT f s k := fun s =>
    (Complex.continuous_ofReal.comp FreeFourier.continuous_disp).mul (ampT_mom hf hT s)
  have mu : ∀ s, MemLp (srcT hT f s) 2 dbar := fun s => memLp_of_decay (cu s) (hu s)
  have my : ∀ s, MemLp (fun k => (disp k : ℂ) * ampT hT f s k) 2 dbar := fun s =>
    memLp_of_decay (cy s) (hy s)
  have mz := memLp_ampT hf hT
  -- the vector `v`
  set q : Mom → ℝ := fun k => (√(eucl k ^ 2 + soundSpeed ^ 2))⁻¹ with hq
  have hc := FreeFourier.soundSpeed_pos
  have hpos : ∀ k, 0 < √(eucl k ^ 2 + soundSpeed ^ 2) := fun k => Real.sqrt_pos.2 (by positivity)
  have cq : Continuous q := ((FreeFourier.continuous_eucl.pow 2).add continuous_const).sqrt.inv₀
    fun k => (hpos k).ne'
  have hq1 : ∀ k, |q k| ≤ soundSpeed⁻¹ := fun k => by
    rw [hq, abs_of_pos (inv_pos.2 (hpos k))]
    refine inv_anti₀ hc (Real.le_sqrt_of_sq_le ?_)
    nlinarith [sq_nonneg (eucl k)]
  set vv : ℝ → Mom → ℂ := fun s k => (q k : ℂ) * fourier (f (clampT hT s)) k with hvv
  have cv : ∀ s, Continuous (vv s) := fun s => by
    have h := (continuous_fourier_drive hf hT).comp (by fun_prop : Continuous fun k : Mom => (s, k))
    exact (Complex.continuous_ofReal.comp cq).mul h
  have hv : ∀ s k, ‖vv s k‖ ≤ soundSpeed⁻¹ * A₀ * decay k := fun s k => by
    rw [hvv]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul (hq1 k) ?_ (norm_nonneg _) (inv_nonneg.2 hc.le)
    simpa using (h₀ s k).2
  have mv : ∀ s, MemLp (vv s) 2 dbar := fun s => memLp_of_decay (cv s) (hv s)
  refine ⟨fun s => toL2 dbar (ampT hT f s), fun s => toL2 dbar (srcT hT f s),
    fun s => toL2 dbar fun k => (disp k : ℂ) * ampT hT f s k, fun s => toL2 dbar (vv s),
    fun s hs => (amplitude_eq hT hs).symm, fun s hs => ?_, ?_, ?_, fun s => ?_, fun s => ?_,
    fun s => ?_, ?_⟩
  · simp only
    rw [oneParticle, srcT_eq hT hs]
  · refine continuous_iff_continuousAt.2 fun s => ?_
    refine tendsto_toL2 (G := fun k => (2 * A₀) * decay k) mu (mu s) (integrable_decay_sq _)
      (Eventually.of_forall fun t k => ?_) fun k => ?_
    · exact (norm_sub_le _ _).trans (by linarith [hu t k, hu s k])
    · exact (srcT_time hf hT k).continuousAt
  · refine continuous_iff_continuousAt.2 fun s => ?_
    refine tendsto_toL2 (G := fun k => (A₁ * (|s| + 1) + A₁ * |s|) * decay k) my (my s)
      (integrable_decay_sq _) ?_ fun k => ?_
    · filter_upwards [Metric.ball_mem_nhds s one_pos] with t ht k
      have h3 : |t| ≤ |s| + 1 := by
        have h4 := abs_sub_abs_le_abs_sub t s
        rw [Metric.mem_ball, Real.dist_eq] at ht
        linarith
      have h5 : A₁ * |t| * decay k ≤ A₁ * (|s| + 1) * decay k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hA₁) (decay_nonneg k)
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      exact add_le_add ((hy t k).trans h5) (hy s k)
    · exact (continuous_const.mul (ampT_time hf hT k)).continuousAt
  · have h3 : -(Complex.I • (toL2 dbar (fun k => (disp k : ℂ) * ampT hT f s k) +
        toL2 dbar (srcT hT f s))) =
        toL2 dbar fun k => -Complex.I * ((disp k : ℂ) * ampT hT f s k + srcT hT f s k) := by
      rw [toL2_add (my s) (mu s), ← neg_smul, toL2_smul (memLp_plus (my s) (mu s))]
    rw [h3]
    refine hasDerivAt_toL2 (φ' := fun s k => -Complex.I *
      ((disp k : ℂ) * ampT hT f s k + srcT hT f s k))
      (G := fun k => (A₁ * (|s| + 1) + A₀) * decay k) mz ((memLp_plus (my s) (mu s)).const_mul _)
      (fun t k => hasDerivAt_ampT hf hT t k) (integrable_decay_sq _) fun t ht k => ?_
    have h4 : |t| ≤ |s| + 1 := by
      have h4 := abs_sub_abs_le_abs_sub t s
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith
    have h5 : A₁ * |t| * decay k ≤ A₁ * (|s| + 1) * decay k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hA₁) (decay_nonneg k)
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((hy t k).trans h5) (hu t k))
  · filter_upwards [toL2_coe (my s), toL2_coe (mz s)] with k a1 a2
    rw [a1, a2]
  · change (toL2 dbar (srcT hT f s) : Mom → ℂ) =ᵐ[dbar] _
    filter_upwards [toL2_coe (mu s), toL2_coe (mv s)] with k a1 a2
    rw [a1, a2, srcT, hvv]
    simp only
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    have h3 := hpos k
    have h4 : struct k = disp k * q k ^ 2 := by
      by_cases h0 : eucl k = 0
      · rw [struct, disp, h0]; simp
      · rw [struct, disp, hq]
        have h5 : 0 < eucl k := lt_of_le_of_ne (FreeFourier.eucl_nonneg k) (Ne.symm h0)
        field_simp
    rw [h4, Real.sqrt_mul (FreeFourier.disp_nonneg k), Real.sqrt_sq (inv_pos.2 h3).le]
  · refine ⟨max √(∫ k, (A₀ * decay k) ^ 2 ∂dbar) √(∫ k, (soundSpeed⁻¹ * A₀ * decay k) ^ 2 ∂dbar),
      fun s => ⟨(norm_toL2_le (cu s) (hu s)).trans (le_max_left _ _),
        (norm_toL2_le (cv s) (hv s)).trans (le_max_right _ _)⟩⟩
where
  srcT_eq {f : ℝ → (Fin 3 → ℝ) → ℝ} {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
      srcT hT f s = fun k => (√(struct k) : ℂ) * fourier (f s) k := by
    funext k
    rw [srcT, clampT_of_mem hT hs]

end Source

end LandauDrag.DrivenProof
