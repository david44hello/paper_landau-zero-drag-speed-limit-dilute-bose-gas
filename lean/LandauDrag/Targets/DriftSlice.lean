-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DriftKey

@[expose] public section

/-!
# Slices in the first particle

Integrals over all particles as iterated integrals, the local mean as an integral over the first
particle, and a comparison of a function with its local mean through a mollified function.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DriftProof

open LinearAux Ground

/-! ### Two inequalities for averages -/

section Average

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

theorem sq_lintegral_le {w f : T → ℝ≥0∞} (hw : Measurable w) (hf : AEMeasurable f μ)
    (h1 : ∫⁻ z, w z ∂μ = 1) : (∫⁻ z, w z * f z ∂μ) ^ 2 ≤ ∫⁻ z, w z * f z ^ 2 ∂μ := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have e1 : ∀ z, w z ^ (1 / 2 : ℝ) * (w z ^ (1 / 2 : ℝ) * f z) = w z * f z := fun z => by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hh hh]; norm_num
  have e2 : ∀ z, (w z ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w z := fun z => by
    rw [← ENNReal.rpow_mul]; norm_num
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun z => w z ^ (1 / 2 : ℝ)) (g := fun z => w z ^ (1 / 2 : ℝ) * f z)
    (hw.pow_const _).aemeasurable ((hw.pow_const _).aemeasurable.mul hf)
  simp only [Pi.mul_apply, e1, e2, h1, ENNReal.one_rpow, one_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.rpow_two] at h2
  calc (∫⁻ z, w z * f z ∂μ) ^ 2 ≤ ((∫⁻ z, w z * f z ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

/-- The distance from an average is at most the average distance. -/
theorem jensen {w : T → ℝ} (hw : Measurable w) (h0 : ∀ z, 0 ≤ w z) (hi : Integrable w μ)
    (h1 : ∫ z, w z ∂μ = 1) {v : T → ℂ} (hv : AEStronglyMeasurable v μ)
    (hwv : Integrable (fun z => (w z : ℂ) * v z) μ) (c : ℂ) :
    ‖c - ∫ z, (w z : ℂ) * v z ∂μ‖ₑ ^ 2 ≤ ∫⁻ z, ENNReal.ofReal (w z) * ‖c - v z‖ₑ ^ 2 ∂μ := by
  have e1 : c - ∫ z, (w z : ℂ) * v z ∂μ = ∫ z, (w z : ℂ) * (c - v z) ∂μ := by
    have hwc : Integrable (fun z => (w z : ℂ) * c) μ := hi.ofReal.mul_const c
    simp_rw [mul_sub]
    rw [integral_sub hwc hwv, integral_mul_const, integral_complex_ofReal, h1]
    simp
  have e2 : ∀ z, ‖(w z : ℂ) * (c - v z)‖ₑ = ENNReal.ofReal (w z) * ‖c - v z‖ₑ := fun z => by
    rw [enorm_mul]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (h0 z)]
  have e3 : ∫⁻ z, ENNReal.ofReal (w z) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0), h1, ENNReal.ofReal_one]
  rw [e1]
  refine le_trans (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2) ?_
  simp_rw [e2]
  exact sq_lintegral_le hw.ennreal_ofReal (aestronglyMeasurable_const.sub hv).enorm e3

theorem enorm_sub_sq_le (x y z u : ℂ) :
    ‖x - u‖ₑ ^ 2 ≤ 3 * (‖x - y‖ₑ ^ 2 + (‖y - z‖ₑ ^ 2 + ‖u - z‖ₑ ^ 2)) := by
  have h1 : ‖x - u‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖u - z‖ := by
    have h2 : x - u = (x - y) + (y - z) + -(u - z) := by ring
    rw [h2]
    refine norm_add₃_le.trans ?_
    rw [norm_neg]
  have h3 : ‖x - u‖ ^ 2 ≤ 3 * (‖x - y‖ ^ 2 + (‖y - z‖ ^ 2 + ‖u - z‖ ^ 2)) := by
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖x - y‖ - ‖y - z‖), sq_nonneg (‖y - z‖ - ‖u - z‖),
      sq_nonneg (‖x - y‖ - ‖u - z‖)]
  simp only [enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h3

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- A function `k(x, y)` is close to its mean in `x` if it is close to a function `a(x, y)` that
varies little in `x`. -/
theorem flat_abs {φ χ : T → ℝ≥0∞} (hφ : Measurable φ) (hχ : Measurable χ) (h1 : ∫⁻ z, χ z ∂μ = 1)
    {k a : T × Y → ℂ} (hk : Measurable k) (ha : Measurable a) {d : Y → ℂ}
    (hd : ∀ᵐ y ∂ν, ∀ x, ‖k (x, y) - d y‖ₑ ^ 2 ≤ ∫⁻ z, χ z * ‖k (x, y) - k (z, y)‖ₑ ^ 2 ∂μ) :
    ∫⁻ x, ∫⁻ y, φ x * ‖k (x, y) - d y‖ₑ ^ 2 ∂ν ∂μ ≤
      3 * ((∫⁻ x, ∫⁻ y, φ x * ‖k (x, y) - a (x, y)‖ₑ ^ 2 ∂ν ∂μ) +
        ((∫⁻ x, φ x * ∫⁻ z, χ z * ∫⁻ y, ‖a (x, y) - a (z, y)‖ₑ ^ 2 ∂ν ∂μ ∂μ) +
          (∫⁻ x, φ x ∂μ) * ∫⁻ z, ∫⁻ y, χ z * ‖k (z, y) - a (z, y)‖ₑ ^ 2 ∂ν ∂μ)) := by
  set A : ℝ≥0∞ := ∫⁻ z, ∫⁻ y, χ z * ‖k (z, y) - a (z, y)‖ₑ ^ 2 ∂ν ∂μ with hA
  have m1 : ∀ x, Measurable fun y => ‖k (x, y) - a (x, y)‖ₑ ^ 2 := fun x => by fun_prop
  have m2 : ∀ x, Measurable fun p : T × Y => χ p.1 * ‖a (x, p.2) - a (p.1, p.2)‖ₑ ^ 2 :=
    fun x => by fun_prop
  have m3 : Measurable fun p : T × Y => χ p.1 * ‖k (p.1, p.2) - a (p.1, p.2)‖ₑ ^ 2 := by fun_prop
  have key : ∀ x, ∫⁻ y, φ x * ‖k (x, y) - d y‖ₑ ^ 2 ∂ν ≤
      3 * ((∫⁻ y, φ x * ‖k (x, y) - a (x, y)‖ₑ ^ 2 ∂ν) +
        (φ x * (∫⁻ z, χ z * ∫⁻ y, ‖a (x, y) - a (z, y)‖ₑ ^ 2 ∂ν ∂μ) + φ x * A)) := fun x => by
    have s1 : ∀ᵐ y ∂ν, φ x * ‖k (x, y) - d y‖ₑ ^ 2 ≤ φ x * (3 * (‖k (x, y) - a (x, y)‖ₑ ^ 2 +
        ((∫⁻ z, χ z * ‖a (x, y) - a (z, y)‖ₑ ^ 2 ∂μ) +
          ∫⁻ z, χ z * ‖k (z, y) - a (z, y)‖ₑ ^ 2 ∂μ))) := by
      filter_upwards [hd] with y hy
      gcongr
      refine (hy x).trans ?_
      calc _ ≤ ∫⁻ z, 3 * (χ z * ‖k (x, y) - a (x, y)‖ₑ ^ 2 + (χ z * ‖a (x, y) - a (z, y)‖ₑ ^ 2 +
            χ z * ‖k (z, y) - a (z, y)‖ₑ ^ 2)) ∂μ := by
            refine lintegral_mono fun z => ?_
            refine (mul_le_mul_right (enorm_sub_sq_le (k (x, y)) (a (x, y)) (a (z, y)) (k (z, y)))
              (χ z)).trans (le_of_eq ?_)
            ring
        _ = _ := by
            rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
              lintegral_add_left (by fun_prop), lintegral_mul_const _ hχ, h1, one_mul]
    refine (lintegral_mono_ae s1).trans (le_of_eq ?_)
    have m4 : Measurable fun y => ∫⁻ z, χ z * ‖a (x, y) - a (z, y)‖ₑ ^ 2 ∂μ :=
      (m2 x).lintegral_prod_left'
    have m5 : Measurable fun y => ∫⁻ z, χ z * ‖k (z, y) - a (z, y)‖ₑ ^ 2 ∂μ :=
      m3.lintegral_prod_left'
    have s2 : ∫⁻ y, ∫⁻ z, χ z * ‖a (x, y) - a (z, y)‖ₑ ^ 2 ∂μ ∂ν =
        ∫⁻ z, χ z * ∫⁻ y, ‖a (x, y) - a (z, y)‖ₑ ^ 2 ∂ν ∂μ := by
      rw [lintegral_lintegral_swap (f := fun y z => χ z * ‖a (x, y) - a (z, y)‖ₑ ^ 2)
        ((m2 x).comp measurable_swap).aemeasurable]
      exact lintegral_congr fun z => lintegral_const_mul _ (by fun_prop)
    have s3 : ∫⁻ y, ∫⁻ z, χ z * ‖k (z, y) - a (z, y)‖ₑ ^ 2 ∂μ ∂ν = A :=
      lintegral_lintegral_swap (f := fun y z => χ z * ‖k (z, y) - a (z, y)‖ₑ ^ 2)
        (m3.comp measurable_swap).aemeasurable
    rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_add_left (m1 x), lintegral_add_left m4, s2, s3, lintegral_const_mul _ (m1 x)]
    ring
  refine (lintegral_mono key).trans (le_of_eq ?_)
  have m6 : Measurable fun x => ∫⁻ y, φ x * ‖k (x, y) - a (x, y)‖ₑ ^ 2 ∂ν := by
    have : Measurable fun p : T × Y => φ p.1 * ‖k (p.1, p.2) - a (p.1, p.2)‖ₑ ^ 2 := by fun_prop
    exact this.lintegral_prod_right'
  have m7 : Measurable fun x => φ x * ∫⁻ z, χ z * ∫⁻ y, ‖a (x, y) - a (z, y)‖ₑ ^ 2 ∂ν ∂μ := by
    refine hφ.mul ?_
    have m8 : Measurable fun p : (T × T) × Y => ‖a (p.1.1, p.2) - a (p.1.2, p.2)‖ₑ ^ 2 := by fun_prop
    have m9 : Measurable fun p : T × T => χ p.2 * ∫⁻ y, ‖a (p.1, y) - a (p.2, y)‖ₑ ^ 2 ∂ν :=
      (hχ.comp measurable_snd).mul m8.lintegral_prod_right'
    exact m9.lintegral_prod_right'
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left m6, lintegral_add_left m7,
    lintegral_mul_const _ hφ]

end Average

variable {K : ℝ} [Fact (0 < K)] {M : ℕ}

/-- The values of a vector with the first particle split off. -/
def sl (Ψ : H (L := K) (M + 1)) (z : Torus K × Config K M) : ℂ := Ψ (Fin.cons z.1 z.2)

theorem measurable_sl (Ψ : H (L := K) (M + 1)) : Measurable (sl Ψ) :=
  (Lp.stronglyMeasurable Ψ).measurable.comp measurePreserving_cons.measurable

theorem integrable_sl (Ψ : H (L := K) (M + 1)) :
    Integrable (sl Ψ) ((volume : Measure (Torus K)).prod (Measure.pi fun _ : Fin M => volume)) :=
  measurePreserving_cons.integrable_comp_of_integrable ((Lp.memLp Ψ).integrable one_le_two)

theorem ae_sl {Φ Ψ : Config K (M + 1) → ℂ}
    (h : Φ =ᵐ[Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))] Ψ) :
    ∀ᵐ z ∂((volume : Measure (Torus K)).prod (Measure.pi fun _ : Fin M => volume)),
      Φ (Fin.cons z.1 z.2) = Ψ (Fin.cons z.1 z.2) :=
  measurePreserving_cons.quasiMeasurePreserving.ae h

/-- The local norm as an iterated integral. -/
theorem loc_lintegral (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) :
    ENNReal.ofReal (loc p Ψ ^ 2) = ∫⁻ x, ∫⁻ y, ENNReal.ofReal |p x| * ‖sl Ψ (x, y)‖ₑ ^ 2
      ∂(Measure.pi fun _ : Fin M => (volume : Measure (Torus K))) := by
  have m1 : Measurable fun x : Config K (M + 1) => ENNReal.ofReal |p (x 0)| * ‖Ψ x‖ₑ ^ 2 := by
    have := (Lp.stronglyMeasurable Ψ).measurable
    fun_prop
  have h1 : ENNReal.ofReal (loc p Ψ ^ 2) = ∫⁻ x, ENNReal.ofReal |p (x 0)| * ‖Ψ x‖ₑ ^ 2
      ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) := by
    rw [loc, ← enorm_sq_eq_ofReal, enorm_sq_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [norm_mulF_rt p Ψ] with x hx
    rw [enorm_sq_eq_ofReal, hx, mul_pow, Real.sq_sqrt (abs_nonneg _),
      ENNReal.ofReal_mul (abs_nonneg _), enorm_sq_eq_ofReal]
  rw [h1, ← measurePreserving_cons.lintegral_comp m1]
  exact lintegral_prod _ (m1.comp measurePreserving_cons.measurable).aemeasurable

theorem integral_cons {F : Config K (M + 1) → ℂ} (hF : AEStronglyMeasurable F
    (Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K)))) :
    ∫ x, F x ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) =
      ∫ z : Torus K × Config K M, F (Fin.cons z.1 z.2)
        ∂((volume : Measure (Torus K)).prod (Measure.pi fun _ : Fin M => volume)) := by
  rw [← measurePreserving_cons.map_eq] at hF
  have h := integral_map measurePreserving_cons.measurable.aemeasurable hF
  rwa [measurePreserving_cons.map_eq] at h

/-- The local mean as an integral over the first particle. -/
theorem avg_coe (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) :
    (avg (mulF p Ψ) : Config K M → ℂ) =ᵐ[Measure.pi fun _ : Fin M => volume]
      fun y => ∫ z, (p z : ℂ) * sl Ψ (z, y) := by
  have hi : Integrable (fun z : Torus K × Config K M => (p z.1 : ℂ) * sl Ψ z)
      ((volume : Measure (Torus K)).prod (Measure.pi fun _ : Fin M => volume)) := by
    refine (integrable_sl Ψ).bdd_mul (c := ‖p‖) ?_ (Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Continuous fun z : Torus K × Config K M => (p z.1 : ℂ)).aestronglyMeasurable
    · rw [Complex.norm_real]; exact p.norm_coe_le_norm _
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp _).integrable one_le_two)
    hi.integral_prod_right fun A hA hAf => ?_
  rw [← L2.inner_indicatorConstLp_one (𝕜 := ℂ) hA hAf.ne, inner_avg, L2.inner_def]
  have h1 : ∫ x, ⟪emb (indicatorConstLp 2 hA hAf.ne (1 : ℂ)) x, mulF p Ψ x⟫_ℂ
      ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) =
      ∫ z, A.indicator (fun _ => (1 : ℂ)) z.2 * ((p z.1 : ℂ) * sl Ψ z)
        ∂((volume : Measure (Torus K)).prod (Measure.pi fun _ : Fin M => volume)) := by
    rw [integral_cons (L2.integrable_inner (𝕜 := ℂ) (emb (indicatorConstLp 2 hA hAf.ne (1 : ℂ)))
        (mulF p Ψ)).aestronglyMeasurable]
    · refine integral_congr_ae ?_
      filter_upwards [ae_sl (emb_coe (indicatorConstLp 2 hA hAf.ne (1 : ℂ))), ae_sl (mulF_coe p Ψ),
        Measure.quasiMeasurePreserving_snd.ae (indicatorConstLp_coeFn (p := 2) (hs := hA)
          (hμs := hAf.ne) (c := (1 : ℂ)))] with z a1 a2 a3
      rw [a1, a2, Fin.tail_cons, a3, Fin.cons_zero, RCLike.inner_apply, mul_comm]
      congr 1
      by_cases hz : z.2 ∈ A
      · simp [hz]
      · simp [hz]
  have hi2 : Integrable (fun z : Torus K × Config K M =>
      A.indicator (fun _ => (1 : ℂ)) z.2 * ((p z.1 : ℂ) * sl Ψ z))
      ((volume : Measure (Torus K)).prod (Measure.pi fun _ : Fin M => volume)) := by
    refine hi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun z => ?_)
    · exact ((measurable_const.indicator hA).comp measurable_snd).aestronglyMeasurable
    · by_cases hz : z.2 ∈ A
      · simp [hz]
      · simp [hz]
  rw [h1, integral_prod_symm _ hi2, ← integral_indicator hA]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_const_mul]
  by_cases hy : y ∈ A
  · simp [hy]
  · simp [hy]

end LandauDrag.DriftProof
