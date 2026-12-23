-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock
public import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.TightNormed

@[expose] public section

/-!
# Weak convergence from characteristic functions, along any filter

For a tight family of finite measures on energy and momentum, convergence of the characteristic
functions gives convergence of the integrals of bounded continuous functions. No countability of
the filter is used: a bounded continuous function is approximated on one large ball by a
trigonometric polynomial that keeps its bound outside of the ball.
-/

noncomputable section

open MeasureTheory Filter Topology BoundedContinuousFunction Polynomial
open scoped ENNReal ComplexConjugate

namespace LandauDrag.WeakChar

/-- Energy and momentum. -/
abbrev EM : Type := ℝ × Mom

/-- The pairing `s E + y · k`. -/
def pair : EM →ₗ[ℝ] EM →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun q w => w.1 * q.1 + ∑ b, w.2 b * q.2 b)
    (fun q q' w => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]; ring)
    (fun c q w => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun b _ => by ring)
    (fun q w w' => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]; ring)
    (fun c q w => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun b _ => by ring)

theorem pair_apply (q w : EM) : pair q w = w.1 * q.1 + ∑ b, w.2 b * q.2 b := rfl

theorem continuous_pair : Continuous fun p : EM × EM => pair p.1 p.2 := by
  simp only [pair_apply]; fun_prop

theorem continuous_probChar : Continuous Real.probChar := Circle.exp.continuous

theorem pair_ne_zero {q : EM} (hq : q ≠ 0) : pair q ≠ 0 := fun h => hq (by
  have h1 : pair q q = 0 := by rw [h]; rfl
  rw [pair_apply] at h1
  have h2 : 0 ≤ ∑ b, q.2 b * q.2 b := Finset.sum_nonneg fun b _ => mul_self_nonneg _
  have h3 := mul_self_nonneg q.1
  have h4 : q.1 = 0 := mul_self_eq_zero.1 (by linarith)
  have h5 : ∑ b, q.2 b * q.2 b = 0 := by linarith
  refine Prod.ext h4 (funext fun b => ?_)
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg _).1 h5 b
    (Finset.mem_univ b)))

theorem probChar_ne_one : Real.probChar ≠ 1 := fun h => by
  have h1 : (Circle.exp Real.pi : ℂ) = 1 := by
    have h2 : Real.probChar Real.pi = 1 := by rw [h]; rfl
    exact congrArg (fun z : Circle => (z : ℂ)) h2
  rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- Trigonometric polynomials. -/
def trig : StarSubalgebra ℂ (EM →ᵇ ℂ) := charPoly continuous_probChar continuous_pair

/-- Real trigonometric polynomials. -/
def realTrig : Subalgebra ℝ C(EM, ℝ) where
  carrier := {q | ∃ p ∈ trig, ∀ x, (q x : ℂ) = p x}
  mul_mem' := by
    rintro q q' ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    exact ⟨p * p', mul_mem hp hp', fun x => by
      rw [ContinuousMap.mul_apply, Complex.ofReal_mul, h, h']; rfl⟩
  add_mem' := by
    rintro q q' ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    exact ⟨p + p', add_mem hp hp', fun x => by
      rw [ContinuousMap.add_apply, Complex.ofReal_add, h, h']; rfl⟩
  algebraMap_mem' r := ⟨algebraMap ℂ _ (r : ℂ), Subalgebra.algebraMap_mem _ _, fun x => rfl⟩

theorem separates : realTrig.SeparatesPoints := by
  intro v v' hvv
  obtain ⟨_, ⟨p, ⟨p0, hp0, rfl⟩, rfl⟩, hne⟩ := separatesPoints_charPoly continuous_probChar
    probChar_ne_one continuous_pair (fun v hv => pair_ne_zero hv) hvv
  have hne' : p0 v ≠ p0 v' := hne
  have hp0' : p0 ∈ trig := hp0
  have hst : star p0 ∈ trig := star_mem hp0'
  by_cases hre : (p0 v).re = (p0 v').re
  · have him : (p0 v).im ≠ (p0 v').im := fun h => hne' (Complex.ext hre h)
    refine ⟨_, ⟨⟨fun x => (p0 x).im, Complex.continuous_im.comp p0.continuous⟩,
      ⟨(-Complex.I / 2) • (p0 - star p0), SMulMemClass.smul_mem _ (sub_mem hp0' hst),
        fun x => ?_⟩, rfl⟩, him⟩
    change (((p0 x).im : ℝ) : ℂ) = (-Complex.I / 2) * (p0 x - conj (p0 x))
    rw [Complex.sub_conj]
    push_cast
    linear_combination (((p0 x).im : ℝ) : ℂ) * Complex.I_mul_I
  · refine ⟨_, ⟨⟨fun x => (p0 x).re, Complex.continuous_re.comp p0.continuous⟩,
      ⟨(1 / 2 : ℂ) • (p0 + star p0), SMulMemClass.smul_mem _ (add_mem hp0' hst),
        fun x => ?_⟩, rfl⟩, hre⟩
    change (((p0 x).re : ℝ) : ℂ) = (1 / 2 : ℂ) * (p0 x + conj (p0 x))
    rw [Complex.add_conj]
    push_cast
    ring

/-- The cut at height `B`. -/
def clamp (B t : ℝ) : ℝ := max (-B) (min t B)

theorem clamp_of_abs_le {B t : ℝ} (h : |t| ≤ B) : clamp B t = t := by
  rw [abs_le] at h
  rw [clamp, min_eq_left h.2, max_eq_right h.1]

theorem abs_clamp_le {B : ℝ} (hB : 0 ≤ B) (t : ℝ) : |clamp B t| ≤ B :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem abs_clamp_sub_le (B s t : ℝ) : |clamp B s - clamp B t| ≤ |s - t| := by
  rw [clamp, clamp, max_comm, max_comm (-B)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

/-- A bounded continuous function is close to a real trigonometric polynomial on a ball, and the
polynomial keeps the bound of the function everywhere. -/
theorem exists_trig (g : EM →ᵇ ℝ) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ q ∈ realTrig, (∀ x, ‖x‖ ≤ R → |q x - g x| ≤ 2 * η) ∧ ∀ x, |q x| ≤ ‖g‖ + η := by
  obtain ⟨q0, ⟨p, hp, hpq⟩, h1⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints separates
      g.toContinuousMap (isCompact_closedBall (0 : EM) R) hη
  have hbd : ∀ x, |q0 x| ≤ ‖p‖ := fun x => by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hpq]
    exact p.norm_coe_le_norm x
  obtain ⟨r, hr⟩ := exists_polynomial_near_of_continuousOn (-‖p‖) ‖p‖ (clamp ‖g‖)
    (by unfold clamp; fun_prop) η hη
  have hval : ∀ x, (aeval q0 r) x = r.eval (q0 x) := fun x => by
    rw [aeval_continuousMap_apply]
  have hmem : ∀ x, q0 x ∈ Set.Icc (-‖p‖) ‖p‖ := fun x => abs_le.1 (hbd x)
  refine ⟨aeval q0 r, ?_, fun x hx => ?_, fun x => ?_⟩
  · have hq0 : q0 ∈ realTrig := ⟨p, hp, hpq⟩
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hq0) (aeval_mem_adjoin_singleton ℝ q0)
  · rw [hval]
    have h2 := (hr _ (hmem x)).le
    have h3 : |clamp ‖g‖ (q0 x) - clamp ‖g‖ (g x)| ≤ η :=
      (abs_clamp_sub_le _ _ _).trans (h1 x (mem_closedBall_zero_iff.2 hx)).le
    rw [clamp_of_abs_le (t := g x) (g.norm_coe_le_norm x)] at h3
    calc |r.eval (q0 x) - g x| = |(r.eval (q0 x) - clamp ‖g‖ (q0 x)) + (clamp ‖g‖ (q0 x) - g x)| := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * η := by linarith
  · rw [hval]
    have h2 := (hr _ (hmem x)).le
    have h3 := abs_clamp_le (norm_nonneg g) (q0 x)
    calc |r.eval (q0 x)| = |clamp ‖g‖ (q0 x) + (r.eval (q0 x) - clamp ‖g‖ (q0 x))| := by
          rw [add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h3 h2

/-- The error of an approximation that is good on a ball and bounded outside. -/
theorem integral_close {m : Measure EM} [IsFiniteMeasure m] {q g : EM → ℝ} (hq : Continuous q)
    (hg : Continuous g) {R η B M : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B)
    (h1 : ∀ x, ‖x‖ ≤ R → |q x - g x| ≤ 2 * η) (h2 : ∀ x, |q x| ≤ B + η) (h3 : ∀ x, |g x| ≤ B)
    (hM : m.real Set.univ ≤ M) (hR : m {x | R < ‖x‖} ≤ ENNReal.ofReal η) :
    |∫ x, q x ∂m - ∫ x, g x ∂m| ≤ 2 * η * M + (2 * B + η) * η := by
  have hms : MeasurableSet {x : EM | R < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have i1 : Integrable q m := Integrable.of_bound hq.aestronglyMeasurable (B + η)
    (Eventually.of_forall h2)
  have i2 : Integrable g m := Integrable.of_bound hg.aestronglyMeasurable B
    (Eventually.of_forall h3)
  have hR' : m.real {x | R < ‖x‖} ≤ η := ENNReal.toReal_le_of_le_ofReal hη hR
  rw [← integral_sub i1 i2]
  have hpt : ∀ x, |q x - g x| ≤ 2 * η + {x | R < ‖x‖}.indicator (fun _ => 2 * B + η) x := fun x => by
    by_cases hx : R < ‖x‖
    · rw [Set.indicator_of_mem (by exact hx)]
      have := (abs_sub (q x) (g x)).trans (add_le_add (h2 x) (h3 x))
      linarith
    · rw [Set.indicator_of_notMem (by exact hx), add_zero]
      exact h1 x (not_lt.1 hx)
  have i3 : Integrable ({x | R < ‖x‖}.indicator fun _ => 2 * B + η) m :=
    (integrable_const _).indicator hms
  calc |∫ x, (q x - g x) ∂m| ≤ ∫ x, |q x - g x| ∂m := abs_integral_le_integral_abs
    _ ≤ ∫ x, (2 * η + {x | R < ‖x‖}.indicator (fun _ => 2 * B + η) x) ∂m :=
        integral_mono (i1.sub i2).abs ((integrable_const _).add i3) hpt
    _ = 2 * η * m.real Set.univ + (2 * B + η) * m.real {x | R < ‖x‖} := by
        rw [integral_add (integrable_const _) i3, integral_const, integral_indicator hms,
          setIntegral_const, smul_eq_mul, smul_eq_mul]
        ring
    _ ≤ _ := by gcongr

variable {ι : Type*} {l : Filter ι} {μ : ι → Measure EM} {ν : Measure EM}

theorem trig_tendsto [IsFiniteMeasure ν] (hfin : ∀ᶠ j in l, IsFiniteMeasure (μ j))
    (h : ∀ (s : ℝ) (y : Fin 3 → ℝ), Tendsto (fun j =>
      ∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I) ∂μ j) l
        (𝓝 (∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I) ∂ν)))
    {p : EM →ᵇ ℂ} (hp : p ∈ trig) :
    Tendsto (fun j => ∫ q, p q ∂μ j) l (𝓝 (∫ q, p q ∂ν)) := by
  obtain ⟨w, hw⟩ := (mem_charPoly p).1 hp
  have h0 : ∀ q, p q = ∑ a ∈ w.coeff.support, w.coeff a *
      Complex.exp ((a.1 * q.1 + ∑ b, a.2 b * q.2 b : ℝ) * Complex.I) := fun q => by
    rw [hw]
    change w.coeff.sum _ = _
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.probChar_apply', pair_apply, Circle.coe_exp]
  have hint : ∀ (m : Measure EM) [IsFiniteMeasure m], ∫ q, p q ∂m = ∑ a ∈ w.coeff.support,
      w.coeff a * ∫ q, Complex.exp ((a.1 * q.1 + ∑ b, a.2 b * q.2 b : ℝ) * Complex.I) ∂m := by
    intro m _
    simp_rw [h0]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
    · intro a _
      refine (Integrable.of_bound (C := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun q => ?_)).const_mul _
      rw [Complex.norm_exp_ofReal_mul_I]
  rw [hint ν]
  refine (tendsto_finsetSum _ fun a _ => (h a.1 a.2).const_mul (w.coeff a)).congr' ?_
  filter_upwards [hfin] with j hj
  exact (hint (μ j)).symm

theorem weak_of_char_aux [IsFiniteMeasure ν] (hfin : ∀ᶠ j in l, IsFiniteMeasure (μ j))
    (htight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ j in l, μ j {q | R < ‖q‖} ≤ ENNReal.ofReal ε)
    (h : ∀ (s : ℝ) (y : Fin 3 → ℝ), Tendsto (fun j =>
      ∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I) ∂μ j) l
        (𝓝 (∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I) ∂ν)))
    (g : EM →ᵇ ℝ) : Tendsto (fun j => ∫ q, g q ∂μ j) l (𝓝 (∫ q, g q ∂ν)) := by
  have hmass : Tendsto (fun j => (μ j).real Set.univ) l (𝓝 (ν.real Set.univ)) := by
    have h1 := (Complex.continuous_re.tendsto _).comp (h 0 0)
    have h2 : ∀ m : Measure EM, (∫ q : EM, Complex.exp ((0 * q.1 +
        ∑ b, (0 : Fin 3 → ℝ) b * q.2 b : ℝ) * Complex.I) ∂m).re = m.real Set.univ := fun m => by
      simp
    simpa only [Function.comp_def, h2] using h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := ν.real Set.univ + 1 with hM
  have hM0 : 0 < M := by positivity
  set B : ℝ := ‖g‖ with hB
  have hB0 : 0 ≤ B := norm_nonneg g
  set η : ℝ := min 1 (ε / (4 * (2 * M + 2 * B + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hηε : 2 * η * M + (2 * B + η) * η ≤ ε / 4 := by
    have h1 : η ≤ ε / (4 * (2 * M + 2 * B + 1)) := min_le_right _ _
    have h2 : η ≤ 1 := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨R₁, hR₁⟩ := htight η hη0
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℝ, ν {q | R₂ < ‖q‖} ≤ ENNReal.ofReal η := by
    have h1 := tendsto_measure_norm_gt_of_isTightMeasureSet (isTightMeasureSet_singleton (μ := ν))
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at h1
    exact ((h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη0))).exists).imp fun _ h => h.le
  obtain ⟨q, ⟨p, hp, hpq⟩, hq1, hq2⟩ := exists_trig g (max R₁ R₂) hη0
  have hmono : ∀ (m : Measure EM) (r : ℝ), r ≤ max R₁ R₂ → m {q | r < ‖q‖} ≤ ENNReal.ofReal η →
      m {q | max R₁ R₂ < ‖q‖} ≤ ENNReal.ofReal η := fun m r hr hm =>
    (measure_mono fun x hx => hr.trans_lt hx).trans hm
  have hqlim : Tendsto (fun j => ∫ x, q x ∂μ j) l (𝓝 (∫ x, q x ∂ν)) := by
    have h1 := (Complex.continuous_re.tendsto _).comp (trig_tendsto hfin h hp)
    have h2 : ∀ m : Measure EM, (∫ x, p x ∂m).re = ∫ x, q x ∂m := fun m => by
      simp_rw [← hpq]
      rw [integral_complex_ofReal, Complex.ofReal_re]
    simpa only [Function.comp_def, h2] using h1
  have e2 := integral_close (m := ν) (M := M) q.continuous g.continuous hη0.le hB0 hq1 hq2 g.norm_coe_le_norm
    (by rw [hM]; linarith) (hmono ν R₂ (le_max_right _ _) hR₂)
  filter_upwards [hfin, hR₁, hmass.eventually (gt_mem_nhds (lt_add_one (ν.real Set.univ))),
    Metric.tendsto_nhds.1 hqlim (ε / 4) (by positivity)] with j hj1 hj2 hj3 hj4
  have e1 := integral_close (m := μ j) (M := M) q.continuous g.continuous hη0.le hB0 hq1 hq2
    g.norm_coe_le_norm hj3.le (hmono (μ j) R₁ (le_max_left _ _) hj2)
  rw [Real.dist_eq] at hj4 ⊢
  rw [abs_le] at e1 e2
  rw [abs_lt] at hj4 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hj4.1, hj4.2]

end LandauDrag.WeakChar
