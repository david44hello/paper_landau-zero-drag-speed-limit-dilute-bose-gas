-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.EvolutionJoint

@[expose] public section

/-!
# The resolvent in the eigenspaces and the equation of the form

The sum `∑ₑ (z + e)⁻¹ Pₑ Ψ` is in the form domain and solves the equation
`q(v, w) + (z - E₀) ⟨v, w⟩ = ⟨v, Ψ⟩` for all `v` in the form domain.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Ground

open Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

section Abstract

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The weight of a lift in the resolvent is bounded. -/
theorem weight_le {c z e : ℝ} (hc : 0 < c) (hz : 0 < z) (he : 0 ≤ e) :
    (z + e)⁻¹ ^ 2 * (c + e) ≤ (c / z + 1) * z⁻¹ := by
  have hze : 0 < z + e := add_pos_of_pos_of_nonneg hz he
  have h1 : c + e ≤ (c / z + 1) * (z + e) := by
    have h2 : (c / z + 1) * (z + e) = c + e + (z + c / z * e) := by field_simp; ring
    have h3 : 0 ≤ c / z * e := mul_nonneg (by positivity) he
    rw [h2]; linarith
  calc (z + e)⁻¹ ^ 2 * (c + e) ≤ (z + e)⁻¹ ^ 2 * ((c / z + 1) * (z + e)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (c / z + 1) * (z + e)⁻¹ := by field_simp
    _ ≤ (c / z + 1) * z⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact inv_anti₀ hz (le_add_of_nonneg_right he)

/-- The resolvent as a sum over the eigenspaces is in the range of `J` and solves its equation. -/
theorem exists_weighted {J : V →L[ℂ] G} {c z : ℝ} (hc : 0 < c) (hz : 0 < z)
    [∀ e, CompleteSpace (level J c e)] {Ψ Ψ' : G}
    (hΨ' : HasSum (fun e : NNReal => (level J c e).starProjection Ψ) Ψ') :
    ∃ w : V, HasSum (fun e : NNReal => (((z + e)⁻¹ : ℝ) : ℂ) • (level J c e).starProjection Ψ)
        (J w) ∧
      ∀ v, ⟪v, w⟫_ℂ + ((z - c : ℝ) : ℂ) * ⟪J v, J w⟫_ℂ = ⟪J v, Ψ'⟫_ℂ := by
  have hze : ∀ e : NNReal, 0 < z + (e : ℝ) := fun e => add_pos_of_pos_of_nonneg hz e.2
  have hortho : Pairwise fun e f : NNReal =>
      ⟪(((z + e)⁻¹ : ℝ) : ℂ) • lift J c Ψ e, (((z + f)⁻¹ : ℝ) : ℂ) • lift J c Ψ f⟫_ℂ = 0 :=
    fun e f hef => by
      simp only
      rw [inner_smul_left, inner_smul_right, ortho_lift hc Ψ hef, mul_zero, mul_zero]
  have hsum : Summable fun e : NNReal => ‖(((z + e)⁻¹ : ℝ) : ℂ) • lift J c Ψ e‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun e => sq_nonneg _) (fun e => ?_)
      ((summable_norm_proj (level_ortho (J := J) hc) Ψ).mul_left ((c / z + 1) * z⁻¹))
    rw [norm_smul, mul_pow, norm_lift hc, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.2 (hze e).le), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_le hc hz e.2) (sq_nonneg _)
  obtain ⟨w, hw⟩ := ortho_summable hortho hsum
  have hJw : HasSum (fun e : NNReal => (((z + e)⁻¹ : ℝ) : ℂ) • (level J c e).starProjection Ψ)
      (J w) := by
    have h1 := hw.mapL J
    simp_rw [map_smul, map_lift hc] at h1
    exact h1
  refine ⟨w, hJw, fun v => ?_⟩
  have s1 : HasSum (fun e : NNReal => ⟪v, (((z + e)⁻¹ : ℝ) : ℂ) • lift J c Ψ e⟫_ℂ) ⟪v, w⟫_ℂ :=
    hw.mapL (innerSL ℂ v)
  have s2 : HasSum (fun e : NNReal => ⟪J v, (((z + e)⁻¹ : ℝ) : ℂ) •
      (level J c e).starProjection Ψ⟫_ℂ) ⟪J v, J w⟫_ℂ := hJw.mapL (innerSL ℂ (J v))
  have s3 : HasSum (fun e : NNReal => ⟪J v, (level J c e).starProjection Ψ⟫_ℂ)
      ⟪J v, Ψ'⟫_ℂ := hΨ'.mapL (innerSL ℂ (J v))
  refine (s1.add (s2.mul_left ((z - c : ℝ) : ℂ))).unique (s3.congr_fun fun e => ?_)
  have h1 : ⟪v, lift J c Ψ e⟫_ℂ =
      ((c + e : ℝ) : ℂ) * ⟪J v, (level J c e).starProjection Ψ⟫_ℂ := by
    rw [← inner_conj_symm, inner_lift (J := J) (c := c), map_mul, Complex.conj_ofReal,
      inner_conj_symm]
  rw [inner_smul_right, inner_smul_right, h1]
  have h2 : (((z + e)⁻¹ : ℝ) : ℂ) * ((z + e : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hze e).ne', Complex.ofReal_one]
  push_cast at h2 ⊢
  linear_combination ⟪J v, (level J c e).starProjection Ψ⟫_ℂ * h2

end Abstract

/-- The eigenprojections resolve the projection onto the closure of the form domain. -/
theorem exists_hasSum_energy {I : Interaction} (hc : IsCompactOperator (resolvent L I N))
    (Ψ : H (L := L) N) : ∃ Ψ' : H (L := L) N,
      HasSum (fun e : NNReal => (energySpace L I N e).starProjection Ψ) Ψ' ∧
        ∀ v : formDomain L I N, ⟪embed L I N v, Ψ'⟫_ℂ = ⟪embed L I N v, Ψ⟫_ℂ := by
  have : CompleteSpace (ranClosure (embed L I N)) := isClosed_ranClosure.completeSpace_coe
  refine ⟨(ranClosure (embed L I N)).starProjection Ψ, ?_, fun v => ?_⟩
  · refine (hasSum_energy hc (Submodule.starProjection_apply_mem _ Ψ)).congr_fun fun e => ?_
    have hle : energySpace L I N e ≤ ranClosure (embed L I N) := level_le (one_add_pos I) e
    have h2 := Submodule.starProjection_comp_starProjection_of_le hle
    exact (congrArg (fun A : H (L := L) N →L[ℂ] H (L := L) N => A Ψ) h2).symm
  · rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (mem_ranClosure v)]

/-- **The equation of the form for the resolvent.** -/
theorem exists_solution {I : Interaction} (hc : IsCompactOperator (resolvent L I N)) {z : ℝ}
    (hz : 0 < z) (Ψ : H (L := L) N) :
    ∃ w ∈ formDomain L I N,
      HasSum (fun e : NNReal => (((z + e)⁻¹ : ℝ) : ℂ) • (energySpace L I N e).starProjection Ψ)
        (w .value) ∧
      ∀ v ∈ formDomain L I N, formInner v w +
        ((z - groundEnergy L I N : ℝ) : ℂ) * ⟪v .value, w .value⟫_ℂ = ⟪v .value, Ψ⟫_ℂ := by
  have : ∀ e, CompleteSpace (level (embed L I N) (1 + groundEnergy L I N) e) := fun e =>
    inferInstanceAs (CompleteSpace (energySpace L I N e))
  obtain ⟨Ψ', hΨ', hinner⟩ := exists_hasSum_energy hc Ψ
  obtain ⟨w, h1, h2⟩ := exists_weighted (J := embed L I N) (one_add_pos I) hz hΨ'
  refine ⟨w, w.2, h1, fun v hv => ?_⟩
  have h5 := h2 ⟨v, hv⟩
  rw [hinner, Submodule.coe_inner, inner_graph, embed_apply, embed_apply] at h5
  rw [← h5]
  push_cast
  ring

end LandauDrag.Ground
