-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.EvolutionEmbed

@[expose] public section

/-!
# Existence of a ground vector

If the resolvent is compact and the form domain is not zero, then its largest eigenvalue is attained,
and an eigenvector is a normalised minimiser of the form.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace LandauDrag.GasFacts

section Abstract

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- A compact operator `J J*` has the eigenvalue `‖J‖²`. -/
theorem exists_top_eigenvector {J : V →L[ℂ] G} (hJ : J ≠ 0) (hc : IsCompactOperator (Evo.res J)) :
    ∃ x : G, ‖x‖ = 1 ∧ J (J.adjoint x) = ((‖J‖ ^ 2 : ℝ) : ℂ) • x := by
  set T : G →L[ℂ] G := Evo.res J with hT
  have hsa : IsSelfAdjoint T := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 Evo.symm_res
  have hnorm : ‖T‖ = ‖J‖ ^ 2 := by
    have h1 := ContinuousLinearMap.norm_adjoint_comp_self J.adjoint
    rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map] at h1
    rw [hT, Evo.res, h1, sq]
  have hJ0 : 0 < ‖J‖ := norm_pos_iff.2 hJ
  have hT0 : 0 < ‖T‖ := by rw [hnorm]; positivity
  have : Nontrivial G := by
    obtain ⟨v, hv⟩ : ∃ v, J v ≠ 0 := by
      by_contra h
      push Not at h
      exact hJ (ContinuousLinearMap.ext h)
    exact ⟨⟨J v, 0, hv⟩⟩
  obtain ⟨m, hm, hmr⟩ := spectrum.exists_nnnorm_eq_spectralRadius T
  rw [hsa.spectralRadius_eq_nnnorm] at hmr
  have hmn : ‖m‖ = ‖T‖ := by
    have := ENNReal.coe_inj.1 hmr
    exact congrArg NNReal.toReal this
  have hm0 : m ≠ 0 := fun h => by rw [h, norm_zero] at hmn; exact hT0.ne hmn
  obtain ⟨x, hx⟩ := ((hc.hasEigenvalue_iff_mem_spectrum hm0).2 hm).exists_hasEigenvector
  have hx0 : x ≠ 0 := hx.2
  have hxe : J (J.adjoint x) = m • x := Module.End.mem_eigenspace_iff.1 hx.1
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  -- the eigenvalue is nonnegative
  have hmre : m = ((‖J‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : m * ((‖x‖ ^ 2 : ℝ) : ℂ) = ((‖J.adjoint x‖ ^ 2 : ℝ) : ℂ) := by
      have h := Evo.inner_res (J := J) x x
      rw [hxe, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
      push_cast; exact h.symm
    have h2 : m = ((‖J.adjoint x‖ ^ 2 / ‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, ← h1, mul_div_cancel_right₀]
      exact Complex.ofReal_ne_zero.2 (by positivity)
    have h3 : ‖m‖ = ‖J.adjoint x‖ ^ 2 / ‖x‖ ^ 2 := by
      rw [h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2, ← h3, hmn, hnorm]
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [map_smul, map_smul, hxe, ← hmre, smul_comm]

/-- The norm of `V` has a minimiser under the constraint `‖J v‖ = 1`. -/
theorem exists_minimiser {J : V →L[ℂ] G} (hJ : J ≠ 0) (hc : IsCompactOperator (Evo.res J)) :
    ∃ v : V, ‖J v‖ = 1 ∧ ∀ v', ‖J v'‖ = 1 → ‖v‖ ^ 2 ≤ ‖v'‖ ^ 2 := by
  obtain ⟨x, hx1, hx⟩ := exists_top_eigenvector hJ hc
  have hpos : 0 < ‖J‖ ^ 2 := by have := norm_pos_iff.2 hJ; positivity
  set s : ℝ := (‖J‖ ^ 2)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hpos
  have h1 : ‖J.adjoint x‖ ^ 2 = ‖J‖ ^ 2 := by
    have h2 := Evo.inner_res (J := J) x x
    rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hx1] at h2
    have h3 : ((‖J.adjoint x‖ ^ 2 : ℝ) : ℂ) = ((‖J‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      simpa using h2
    exact_mod_cast h3
  refine ⟨((s : ℝ) : ℂ) • J.adjoint x, ?_, fun v' hv' => ?_⟩
  · rw [map_smul, hx, smul_smul, ← Complex.ofReal_mul, hs, inv_mul_cancel₀ hpos.ne',
      Complex.ofReal_one, one_smul, hx1]
  · have e1 : ‖((s : ℝ) : ℂ) • J.adjoint x‖ ^ 2 = s := by
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le, h1, hs]
      field_simp
    have e4 : 1 ≤ ‖J‖ * ‖v'‖ := by
      have h := J.le_opNorm v'
      rwa [hv'] at h
    rw [e1, hs, inv_le_iff_one_le_mul₀ hpos]
    calc (1 : ℝ) ≤ (‖J‖ * ‖v'‖) ^ 2 := one_le_pow₀ e4
      _ = ‖v'‖ ^ 2 * ‖J‖ ^ 2 := by ring

end Abstract

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- **Existence of a ground vector.** -/
theorem exists_isGround {I : Interaction} (hc : IsCompactOperator (LandauDrag.resolvent L I N))
    {w₀ : GraphSpace L N} (hw₀ : w₀ ∈ formDomain L I N) (h0 : w₀ .value ≠ 0) :
    ∃ Ω : H (L := L) N, IsGround I Ω := by
  have hJ0 : embed L I N ≠ 0 := fun h => h0 <| by
    have h1 := Evo.embed_apply I (⟨w₀, hw₀⟩ : formDomain L I N)
    rw [h] at h1
    exact h1.symm
  obtain ⟨v, hv, hmin⟩ := exists_minimiser hJ0 hc
  refine ⟨(v : GraphSpace L N) .value, hv, v, v.2, rfl, fun w' hw' hn => ?_⟩
  have e0 : ‖(v : GraphSpace L N)‖ ^ 2 ≤ ‖w'‖ ^ 2 := hmin ⟨w', hw'⟩ hn
  have e1 := Evo.norm_graph (v : GraphSpace L N)
  have e2 := Evo.norm_graph w'
  have e3 : ‖(v : GraphSpace L N) .value‖ = 1 := hv
  rw [e3] at e1
  rw [hn] at e2
  linarith

end LandauDrag.GasFacts
