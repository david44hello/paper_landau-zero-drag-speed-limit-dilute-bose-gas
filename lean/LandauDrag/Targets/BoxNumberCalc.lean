-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock

@[expose] public section

/-!
# Quadratic forms and cutoffs of a self-adjoint operator

Two bounds for a cutoff `F(T)` of a self-adjoint operator `T`, and the inequality `T² ≤ m T` on an
invariant subspace on which `0 ≤ T ≤ m` as a quadratic form.
-/

noncomputable section

open scoped InnerProductSpace

namespace LandauDrag.BoxNum

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem re_inner_nonneg {A : G →L[ℂ] G} (h : 0 ≤ A) (x : G) : 0 ≤ (⟪x, A x⟫_ℂ).re :=
  ((ContinuousLinearMap.nonneg_iff_isPositive (f := A)).1 h).re_inner_nonneg_right x

theorem inner_symm {T : G →L[ℂ] G} (hT : IsSelfAdjoint T) (x y : G) :
    ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]

theorem re_inner_self (x : G) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

theorem isSelfAdjoint_opFun (F : ℝ → ℝ) (T : G →L[ℂ] G) : IsSelfAdjoint (opFun F T) :=
  cfc_predicate F T

/-- The form of `p(T)` on the range of `F(T)` is the form of `F(T)² p(T)`. -/
theorem inner_opFun {F p : ℝ → ℝ} (hF : Continuous F) (hp : Continuous p) (T : G →L[ℂ] G)
    (x : G) :
    ⟪opFun F T x, opFun p T (opFun F T x)⟫_ℂ = ⟪x, opFun (fun t => F t * (p t * F t)) T x⟫_ℂ := by
  have h : opFun (fun t => F t * (p t * F t)) T = opFun F T * (opFun p T * opFun F T) := by
    unfold opFun
    rw [cfc_mul F (fun t => p t * F t) T hF.continuousOn (hp.mul hF).continuousOn,
      cfc_mul p F T hp.continuousOn hF.continuousOn]
  rw [h, inner_symm (isSelfAdjoint_opFun F T)]
  rfl

/-- If `F` vanishes on `t ≤ m` then `m ‖F(T) x‖² ≤ ⟨F(T) x, T F(T) x⟩`. -/
theorem opFun_lower {F : ℝ → ℝ} (hF : Continuous F) {m : ℝ} (h0 : ∀ t ≤ m, F t = 0)
    {T : G →L[ℂ] G} (hT : IsSelfAdjoint T) (x : G) :
    m * ‖opFun F T x‖ ^ 2 ≤ (⟪opFun F T x, T (opFun F T x)⟫_ℂ).re := by
  have hp : Continuous fun t : ℝ => t - m := by fun_prop
  have h1 : opFun (fun t => t - m) T = T - (m : ℂ) • 1 := by
    unfold opFun
    rw [cfc_sub (fun t => t) (fun _ => m) T continuous_id.continuousOn continuousOn_const,
      cfc_id' ℝ T, cfc_const m T, Algebra.algebraMap_eq_smul_one]
    rfl
  have h2 : (0 : G →L[ℂ] G) ≤ opFun (fun t => F t * ((t - m) * F t)) T := by
    refine cfc_nonneg fun t _ => ?_
    rcases le_or_gt t m with h | h
    · rw [h0 t h, zero_mul]
    · nlinarith [mul_nonneg (sub_pos.2 h).le (sq_nonneg (F t))]
  have h3 := re_inner_nonneg h2 x
  rw [← inner_opFun hF hp T x, h1] at h3
  set y := opFun F T x
  have h4 : (T - (m : ℂ) • 1) y = T y - (m : ℂ) • y := rfl
  rw [h4, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
    re_inner_self] at h3
  linarith

/-- If `F` vanishes on `t ≥ m` and `T ≥ 0` then `‖T F(T) x‖² ≤ m ⟨F(T) x, T F(T) x⟩`. -/
theorem opFun_upper {F : ℝ → ℝ} (hF : Continuous F) {m : ℝ} (h0 : ∀ t ≥ m, F t = 0)
    {T : G →L[ℂ] G} (hT : 0 ≤ T) (x : G) :
    ‖T (opFun F T x)‖ ^ 2 ≤ m * (⟪opFun F T x, T (opFun F T x)⟫_ℂ).re := by
  have hsa : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT
  have hp : Continuous fun t : ℝ => m * t - t * t := by fun_prop
  have h1 : opFun (fun t => m * t - t * t) T = (m : ℂ) • T - T * T := by
    unfold opFun
    rw [cfc_sub (fun t => m * t) (fun t => t * t) T (by fun_prop) (by fun_prop),
      cfc_const_mul m (fun t => t) T continuous_id.continuousOn,
      cfc_mul (fun t => t) (fun t => t) T continuous_id.continuousOn continuous_id.continuousOn,
      cfc_id' ℝ T]
    rfl
  have h2 : (0 : G →L[ℂ] G) ≤ opFun (fun t => F t * ((m * t - t * t) * F t)) T := by
    refine cfc_nonneg fun t ht => ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hT ht
    rcases le_or_gt m t with h | h
    · rw [h0 t h, zero_mul]
    · nlinarith [mul_nonneg (mul_nonneg ht0 (sub_pos.2 h).le) (sq_nonneg (F t))]
  have h3 := re_inner_nonneg h2 x
  rw [← inner_opFun hF hp T x, h1] at h3
  set y := opFun F T x
  have h4 : ((m : ℂ) • T - T * T) y = (m : ℂ) • T y - T (T y) := rfl
  rw [h4, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
    ← inner_symm hsa y (T y), re_inner_self] at h3
  linarith

/-- If `0 ≤ T ≤ m` as a quadratic form on an invariant subspace then `T² ≤ m T` there. -/
theorem norm_sq_le_of_form {K : Submodule ℂ G} {T : G →L[ℂ] G} (hT : IsSelfAdjoint T)
    (hK : ∀ x ∈ K, T x ∈ K) {m : ℝ} (hm : 0 < m) (h0 : ∀ x ∈ K, 0 ≤ (⟪x, T x⟫_ℂ).re)
    (h1 : ∀ x ∈ K, (⟪x, T x⟫_ℂ).re ≤ m * ‖x‖ ^ 2) {x : G} (hx : x ∈ K) :
    ‖T x‖ ^ 2 ≤ m * (⟪x, T x⟫_ℂ).re := by
  have h2 := h0 _ (K.sub_mem (K.smul_mem (m : ℂ) hx) (hK x hx))
  have h3 := h1 _ (hK x hx)
  have h4 : (⟪(m : ℂ) • x - T x, T ((m : ℂ) • x - T x)⟫_ℂ).re =
      m * (m * (⟪x, T x⟫_ℂ).re) - 2 * (m * ‖T x‖ ^ 2) + (⟪T x, T (T x)⟫_ℂ).re := by
    have h5 : (⟪x, T (T x)⟫_ℂ).re = ‖T x‖ ^ 2 := by rw [← inner_symm hT, re_inner_self]
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal]
    simp only [Complex.sub_re, Complex.re_ofReal_mul, h5, re_inner_self]
    ring
  rw [h4] at h2
  have h6 : m * ‖T x‖ ^ 2 ≤ m * (m * (⟪x, T x⟫_ℂ).re) := by linarith
  exact le_of_mul_le_mul_left h6 hm

/-- The two squared cutoffs of a partition add up to the identity. -/
theorem opFun_add_eq_one {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hsum : ∀ t, f t + h t = 1) {T : G →L[ℂ] G} (hT : IsSelfAdjoint T) (x : G) :
    opFun f T x + opFun h T x = x := by
  have h1 : opFun f T + opFun h T = 1 := by
    unfold opFun
    rw [← cfc_add T f h hf.continuousOn hh.continuousOn, funext hsum, cfc_const_one ℝ T]
  exact congrArg (fun A : G →L[ℂ] G => A x) h1

end LandauDrag.BoxNum
