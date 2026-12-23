-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Trial

@[expose] public section

/-!
# Integration by parts and uniqueness of the weak gradient

A vector of the form domain is determined by its value. So the form domain is a space of
functions, and the form is closed.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff ComplexConjugate InnerProductSpace

namespace LandauDrag

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- The shift by `t` in the coordinate `a` of particle `i`. -/
def lineShift (L : ℝ) {N : ℕ} (i : Fin N) (a : Fin 3) (t : ℝ) : Config L N :=
  Pi.single i (Pi.single a (t : AddCircle L))

omit [Fact (0 < L)] in
theorem lineShift_zero (i : Fin N) (a : Fin 3) : lineShift L i a 0 = 0 := by
  simp [lineShift]

omit [Fact (0 < L)] in
theorem lineShift_add (i : Fin N) (a : Fin 3) (s t : ℝ) :
    lineShift L i a s + lineShift L i a t = lineShift L i a (s + t) := by
  rw [lineShift, lineShift, lineShift, ← Pi.single_add, ← Pi.single_add, ← AddCircle.coe_add]

omit [Fact (0 < L)] in
/-- The derivative along a coordinate line at any point of the line. -/
theorem hasDerivAt_line {f : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => f (wrap y))
    (i : Fin N) (a : Fin 3) (x : Config L N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + lineShift L i a t))
      (pderiv f i a (x + lineShift L i a s)) s := by
  have h1 : HasDerivAt (fun t : ℝ => f (x + lineShift L i a s + lineShift L i a t))
      (pderiv f i a (x + lineShift L i a s)) 0 := hasDerivAt_pderiv h _ i a
  rw [← sub_self s] at h1
  refine (HasDerivAt.comp_sub_const s s h1).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  change f _ = f _
  rw [add_assoc, lineShift_add, add_sub_cancel]

theorem integrable_of_continuous {g : Config L N → ℂ} (hg : Continuous g) :
    Integrable g (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) :=
  (memLp_of_continuous hg).integrable one_le_two

/-- Translations of the configuration torus preserve the integral. -/
theorem integral_translate (f : Config L N → ℂ) (c : Config L N) :
    ∫ x, f (x + c) ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) =
      ∫ x, f x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
  have : (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))).IsAddRightInvariant :=
    Measure.pi.isAddRightInvariant _
  exact integral_add_right_eq_self f c

/-- The integral of a derivative over the torus vanishes. -/
theorem integral_pderiv_eq_zero {f : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => f (wrap y))
    (i : Fin N) (a : Fin 3) :
    ∫ x, pderiv f i a x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) = 0 := by
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pderiv h i a).continuousOn
  have hcont : Continuous f := continuous_of_lift h.continuous
  have hF : ∀ s : ℝ, Integrable (fun x : Config L N => f (x + lineShift L i a s))
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := fun s =>
    integrable_of_continuous (hcont.comp (continuous_id.add continuous_const))
  have hF' : AEStronglyMeasurable (fun x : Config L N => pderiv f i a (x + lineShift L i a 0))
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) :=
    ((continuous_pderiv h i a).comp
      (continuous_id.add continuous_const)).aestronglyMeasurable
  have key := hasDerivAt_integral_of_bounded
    (fun (t : ℝ) (x : Config L N) => f (x + lineShift L i a t))
    (fun (t : ℝ) (x : Config L N) => pderiv f i a (x + lineShift L i a t)) b hF hF'
    (fun s x => hb (x + lineShift L i a s) trivial) (hasDerivAt_line h i a)
  have hconst : (fun t : ℝ => ∫ x, f (x + lineShift L i a t)
      ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L)))) =
      fun _ => ∫ x, f x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) :=
    funext fun t => integral_translate f _
  rw [hconst] at key
  have h0 := key.unique (hasDerivAt_const (0 : ℝ) _)
  simp only [lineShift_zero, add_zero] at h0
  exact h0

omit [Fact (0 < L)] in
theorem smooth_pderiv {Φ : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => Φ (wrap y))
    (i : Fin N) (a : Fin 3) : ContDiff ℝ ∞ fun y => pderiv Φ i a (wrap y) := by
  simp_rw [pderiv_wrap h]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Integration by parts on the torus. -/
theorem integral_parts {Φ Ψ : Config L N → ℂ} (hΦ : ContDiff ℝ ∞ fun y => Φ (wrap y))
    (hΨ : ContDiff ℝ ∞ fun y => Ψ (wrap y)) (i : Fin N) (a : Fin 3) :
    ∫ x, conj (pderiv Φ i a x) * Ψ x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) =
      -∫ x, conj (Φ x) * pderiv Ψ i a x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
  have hsm : ContDiff ℝ ∞ fun y => conj (Φ (wrap y)) * Ψ (wrap y) :=
    (Complex.conjCLE.contDiff.comp hΦ).mul hΨ
  have hd : ∀ x, pderiv (fun x => conj (Φ x) * Ψ x) i a x =
      conj (pderiv Φ i a x) * Ψ x + conj (Φ x) * pderiv Ψ i a x := fun x => by
    have h1 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_pderiv hΦ x i a)
    have h2 := (h1.mul (hasDerivAt_pderiv hΨ x i a)).deriv
    have hx : x + Pi.single i (Pi.single a ((0 : ℝ) : AddCircle L)) = x := by simp
    simp only [Function.comp_apply, hx] at h2
    exact h2
  have h0 := integral_pderiv_eq_zero (f := fun x => conj (Φ x) * Ψ x) hsm i a
  simp_rw [hd] at h0
  have c1 := continuous_pderiv hΦ i a
  have c2 := continuous_pderiv hΨ i a
  have c3 := continuous_of_lift hΦ.continuous
  have c4 := continuous_of_lift hΨ.continuous
  have i1 : Integrable (fun x => conj (pderiv Φ i a x) * Ψ x)
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) :=
    integrable_of_continuous ((Complex.continuous_conj.comp c1).mul c4)
  have i2 : Integrable (fun x => conj (Φ x) * pderiv Ψ i a x)
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) :=
    integrable_of_continuous ((Complex.continuous_conj.comp c3).mul c2)
  rw [integral_add i1 i2] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- The weak gradient of the zero function is zero. -/
theorem grad_eq_zero_of_value {I : Interaction} {w : GraphSpace L N} (h : w ∈ formDomain L I N)
    (h0 : w .value = 0) (i : Fin N) (a : Fin 3) : w (.grad i a) = 0 := by
  obtain ⟨u, Φ, hu, hlim⟩ := exists_seq_of_mem h
  have hv := tendsto_component hlim .value
  have hg := tendsto_component hlim (.grad i a)
  rw [h0] at hv
  have hm : ∀ m, ⟪w (.grad i a), u m (.grad i a)⟫_ℂ = 0 := by
    intro m
    let D : H (L := L) N := (memLp_of_continuous
      (continuous_pderiv (smooth_pderiv (hu m).1.smooth i a) i a)).toLp _
    have hD : (D : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
        pderiv (pderiv (Φ m) i a) i a := (memLp_of_continuous
      (continuous_pderiv (smooth_pderiv (hu m).1.smooth i a) i a)).coeFn_toLp
    have heq : ∀ n, ⟪u n (.grad i a), u m (.grad i a)⟫_ℂ = -⟪u n .value, D⟫_ℂ := by
      intro n
      rw [L2.inner_def, L2.inner_def]
      have e1 : ∫ x, ⟪u n (.grad i a) x, u m (.grad i a) x⟫_ℂ
          ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) =
          ∫ x, conj (pderiv (Φ n) i a x) * pderiv (Φ m) i a x
            ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
        refine integral_congr_ae ?_
        filter_upwards [(hu n).2.2.1 i a, (hu m).2.2.1 i a] with x a1 a2
        rw [a1, a2, RCLike.inner_apply, mul_comm]
      have e2 : ∫ x, ⟪u n .value x, D x⟫_ℂ
          ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) =
          ∫ x, conj (Φ n x) * pderiv (pderiv (Φ m) i a) i a x
            ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
        refine integral_congr_ae ?_
        filter_upwards [(hu n).2.1, hD] with x a1 a2
        rw [a1, a2, RCLike.inner_apply, mul_comm]
      rw [e1, e2]
      exact integral_parts (hu n).1.smooth (smooth_pderiv (hu m).1.smooth i a) i a
    have l1 : Tendsto (fun n => ⟪u n (.grad i a), u m (.grad i a)⟫_ℂ) atTop
        (𝓝 ⟪w (.grad i a), u m (.grad i a)⟫_ℂ) := hg.inner tendsto_const_nhds
    have l2 : Tendsto (fun n => -⟪u n .value, D⟫_ℂ) atTop (𝓝 0) := by
      have := (hv.inner (tendsto_const_nhds (x := D)) (𝕜 := ℂ)).neg
      simpa using this
    simp_rw [heq] at l1
    exact tendsto_nhds_unique l1 l2
  have l3 : Tendsto (fun m => ⟪w (.grad i a), u m (.grad i a)⟫_ℂ) atTop
      (𝓝 ⟪w (.grad i a), w (.grad i a)⟫_ℂ) := tendsto_const_nhds.inner hg
  simp_rw [hm] at l3
  exact inner_self_eq_zero.1 (tendsto_nhds_unique l3 tendsto_const_nhds)

/-- Two vectors of the form domain with the same value have the same weak gradient. -/
theorem grad_unique {I : Interaction} {w₁ w₂ : GraphSpace L N} (h₁ : w₁ ∈ formDomain L I N)
    (h₂ : w₂ ∈ formDomain L I N) (h : w₁ .value = w₂ .value) (i : Fin N) (a : Fin 3) :
    w₁ (.grad i a) = w₂ (.grad i a) := by
  have h0 := grad_eq_zero_of_value (Submodule.sub_mem _ h₁ h₂)
    (by rw [PiLp.sub_apply, h, sub_self]) i a
  rw [PiLp.sub_apply] at h0
  exact sub_eq_zero.1 h0

end LandauDrag
