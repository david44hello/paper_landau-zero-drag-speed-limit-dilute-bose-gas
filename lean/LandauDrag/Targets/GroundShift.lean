-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.EvolutionTranslate

@[expose] public section

/-!
# The derivative of simultaneous translations

For a vector `w` of the form domain the function `t ↦ ⟨v, T_{t e_a} w⟩` is differentiable, with
derivative `⟨v, T_{t e_a} ∑ᵢ ∂_{i,a} w⟩`. This holds for trial functions by differentiation
under the integral sign, and in general as a uniform limit.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.Ground

open Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- The translation by `t` in the coordinate direction `a`. -/
def axis (L : ℝ) (a : Fin 3) (t : ℝ) : Torus L := toTorus (Pi.single a t)

omit [Fact (0 < L)] in
theorem axis_zero (a : Fin 3) : axis L a 0 = 0 := by
  funext b; simp [axis, toTorus]

omit [Fact (0 < L)] in
theorem wrap_axis (y : Fin N → Fin 3 → ℝ) (a : Fin 3) (t : ℝ) :
    (wrap (y + t • ∑ i, unitVec i a) : Config L N) = wrap y + diag N (axis L a t) := by
  funext i b
  have h1 : (∑ j : Fin N, unitVec j a) i b = (Pi.single a 1 : Fin 3 → ℝ) b := by
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [unitVec]
    · intro j _ hj; simp [unitVec, Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  have h2 : (y + t • ∑ j : Fin N, unitVec j a) i b = y i b + (Pi.single a t : Fin 3 → ℝ) b := by
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h1]
    congr 1
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb]
  change (((y + t • ∑ j : Fin N, unitVec j a) i b : ℝ) : AddCircle L) = _
  rw [h2, AddCircle.coe_add]
  rfl

omit [Fact (0 < L)] in
/-- The derivative of a smooth function along simultaneous translations. -/
theorem hasDerivAt_axis {Φ : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => Φ (wrap y)) (a : Fin 3)
    (x : Config L N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Φ (x + diag N (axis L a t)))
      (∑ i, pderiv Φ i a (x + diag N (axis L a s))) s := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_wrap.surjective x
  have hd : HasFDerivAt (fun y => Φ (wrap y)) (fderiv ℝ (fun y => Φ (wrap y))
      (y + s • ∑ i, unitVec i a)) (y + s • ∑ i, unitVec i a) :=
    (h.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => y + t • ∑ i : Fin N, unitVec i a)
      (∑ i, unitVec i a) s := by
    simpa using ((hasDerivAt_id s).smul_const (∑ i : Fin N, unitVec i a)).const_add y
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => y + t • ∑ i : Fin N, unitVec i a) s
    hd hline
  rw [map_sum] at h1
  simp_rw [← pderiv_wrap h, wrap_axis] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, wrap_axis]

/-- The sum of the derivatives of all particles in the direction `a`. -/
def total (a : Fin 3) (w : GraphSpace L N) : H (L := L) N := ∑ i, w (.grad i a)

theorem total_coe (a : Fin 3) (w : GraphSpace L N) :
    (total a w : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => ∑ i, w (.grad i a) x := by
  have h := Lp.coeFn_finsetSum (p := 2)
    (μ := Measure.pi fun _ : Fin N => (volume : Measure (Torus L)))
    Finset.univ fun i => w (.grad i a)
  filter_upwards [h] with x hx
  rw [total, hx, Finset.sum_apply]

theorem tendsto_total {u : ℕ → GraphSpace L N} {w : GraphSpace L N} (h : Tendsto u atTop (𝓝 w))
    (a : Fin 3) : Tendsto (fun n => total a (u n)) atTop (𝓝 (total a w)) :=
  tendsto_finsetSum _ fun i _ => tendsto_component h (.grad i a)

/-- The derivative of translations on trial functions, in the weak sense. -/
theorem hasDerivAt_translate_trial {I : Interaction} {Φ : Config L N → ℂ} {u : GraphSpace L N}
    (hΦ : IsTrial I Φ) (hu : IsGraphOf I Φ u) (v : H (L := L) N) (a : Fin 3) (s : ℝ) :
    HasDerivAt (fun t => ⟪v, translate (axis L a t) (u .value)⟫_ℂ)
      ⟪v, translate (axis L a s) (total a u)⟫_ℂ s := by
  set D : Config L N → ℂ := fun x => ∑ i, pderiv Φ i a x with hDdef
  have hD : Continuous D := continuous_finsetSum _ fun i _ => continuous_pderiv hΦ.smooth i a
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  have hv : Integrable v (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) :=
    (Lp.memLp v).integrable one_le_two
  have hcont : ∀ {f : Config L N → ℂ}, Continuous f → ∀ t : ℝ,
      Continuous fun x : Config L N => f (x + diag N (axis L a t)) := fun hf t =>
    hf.comp (continuous_id.add continuous_const)
  have e1 : ∀ t : ℝ, ⟪v, translate (axis L a t) (u .value)⟫_ℂ =
      ∫ x, Φ (x + diag N (axis L a t)) * conj (v x)
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := fun t => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [translate_coe (axis L a t) (u .value),
      (measurePreserving_diag (N := N) (axis L a t)).quasiMeasurePreserving.ae hu.1] with x h1 h2
    rw [h1, h2, RCLike.inner_apply]
  have e2 : ⟪v, translate (axis L a s) (total a u)⟫_ℂ =
      ∫ x, D (x + diag N (axis L a s)) * conj (v x)
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hall : (total a u : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume] D := by
      filter_upwards [total_coe a u, ae_all_iff.2 fun i => hu.2.1 i a] with x h1 h2
      rw [h1, hDdef]
      exact Finset.sum_congr rfl fun i _ => h2 i
    filter_upwards [translate_coe (axis L a s) (total a u),
      (measurePreserving_diag (N := N) (axis L a s)).quasiMeasurePreserving.ae hall] with x h1 h2
    rw [h1, h2, RCLike.inner_apply]
  simp_rw [e1]
  rw [e2]
  have hconj : AEStronglyMeasurable (fun x => conj (v x))
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) :=
    Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.continuous.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => b * ‖v x‖)
    (F := fun (t : ℝ) (x : Config L N) => Φ (x + diag N (axis L a t)) * conj (v x))
    (F' := fun (t : ℝ) (x : Config L N) => D (x + diag N (axis L a t)) * conj (v x))
    (Filter.univ_mem : Set.univ ∈ 𝓝 s)
    (Eventually.of_forall fun t => (hcont hΦ.continuous t).aestronglyMeasurable.mul hconj) ?_
    ((hcont hD s).aestronglyMeasurable.mul hconj)
    (Eventually.of_forall fun x t _ => ?_) (hv.norm.const_mul b)
    (Eventually.of_forall fun x t _ => ?_)).2
  · refine (hv.norm.const_mul c).mono' ((hcont hΦ.continuous s).aestronglyMeasurable.mul hconj)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hc _ trivial) (norm_nonneg _)
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hb _ trivial) (norm_nonneg _)
  · exact (hasDerivAt_axis hΦ.smooth a x t).mul_const _

/-- The derivative of translations on the form domain, in the weak sense. -/
theorem hasDerivAt_translate {I : Interaction} {w : GraphSpace L N} (hw : w ∈ formDomain L I N)
    (v : H (L := L) N) (a : Fin 3) (s : ℝ) :
    HasDerivAt (fun t => ⟪v, translate (axis L a t) (w .value)⟫_ℂ)
      ⟪v, translate (axis L a s) (total a w)⟫_ℂ s := by
  obtain ⟨u, Φ, hu, hlim⟩ := exists_seq_of_mem hw
  refine hasDerivAt_of_tendstoUniformly (l := atTop)
    (f := fun n t => ⟪v, translate (axis L a t) (u n .value)⟫_ℂ)
    (f' := fun n t => ⟪v, translate (axis L a t) (total a (u n))⟫_ℂ)
    (g' := fun t => ⟪v, translate (axis L a t) (total a w)⟫_ℂ) ?_
    (Eventually.of_forall fun n t => hasDerivAt_translate_trial (hu n).1 (hu n).2 v a t)
    (fun t => ?_) s
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h1 : Tendsto (fun n => ‖v‖ * ‖total a w - total a (u n)‖) atTop (𝓝 0) := by
      have h2 := (tendsto_const_nhds (x := total a w)).sub (tendsto_total hlim a)
      simpa using h2.norm.const_mul ‖v‖
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn t
    rw [dist_eq_norm, ← inner_sub_right, ← map_sub]
    refine (norm_inner_le_norm _ _).trans_lt ?_
    rwa [LinearIsometry.norm_map]
  · exact tendsto_const_nhds.inner
      (((translate (axis L a t)).continuous.tendsto _).comp (tendsto_component hlim .value))

/-- If translations in the direction `a` act on `w` by `e^{i k t}`, then the sum of its derivatives
in this direction is `i k w`. -/
theorem total_eq {I : Interaction} {w : GraphSpace L N} (hw : w ∈ formDomain L I N) (a : Fin 3)
    (k : ℝ) (h : ∀ t : ℝ, translate (axis L a t) (w .value) =
      Complex.exp ((k * t : ℝ) * Complex.I) • w .value) :
    total a w = (k * Complex.I : ℂ) • w .value := by
  refine ext_inner_left ℂ fun v => ?_
  have h1 := hasDerivAt_translate hw v a 0
  rw [axis_zero, Evo.translate_zero] at h1
  simp_rw [h, inner_smul_right] at h1
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((k * t : ℝ) * Complex.I)) (k * Complex.I) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => ((k * t : ℝ) : ℂ) * Complex.I) (k * Complex.I) 0 := by
      have h4 := ((hasDerivAt_id (0 : ℝ)).const_mul k).ofReal_comp.mul_const Complex.I
      simpa using h4
    simpa using h3.cexp
  rw [inner_smul_right]
  exact h1.unique (h2.mul_const _)

end LandauDrag.Ground
