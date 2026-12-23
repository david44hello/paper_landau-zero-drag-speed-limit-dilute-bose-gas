-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.EvolutionForm
public import LandauDrag.Targets.EvolutionDriven

@[expose] public section

/-!
# The unitary group on the form domain

In the notation of `EvolutionForm`: `J : V → G` is the embedding of the form domain, `J J*` is
compact and its eigenspaces define the unitary group on `G`. The same group acts on `V`, strongly
continuously and isometrically. For a solution `S` of `i S' = A S + g` in the interaction picture
in `V` we compute the derivatives of `‖S‖²` and of `⟨J S, B J S⟩`. The second one uses that
`J* J S` is differentiable in `V`, although `S` is not.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace LandauDrag.WorkProof

open Evo

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The data of a closed form with discrete spectrum. -/
structure FormData (J : V →L[ℂ] G) (c : ℝ) : Prop where
  pos : 0 < c
  bound : ∀ v, c * ‖J v‖ ^ 2 ≤ ‖v‖ ^ 2
  inj : ∀ v, J v = 0 → v = 0
  compact : IsCompactOperator (res J)

/-- The eigenspaces inside `V`. -/
def vlevel (J : V →L[ℂ] G) (c : ℝ) (e : NNReal) : Submodule ℂ V :=
  (level J c e).comap J.toLinearMap

variable {J : V →L[ℂ] G} {c : ℝ}

theorem mem_vlevel {e : NNReal} {v : V} : v ∈ vlevel J c e ↔ J v ∈ level J c e := Iff.rfl

instance (e : NNReal) : CompleteSpace (level J c e) := (isClosed_level e).completeSpace_coe

instance (e : NNReal) : CompleteSpace (vlevel J c e) :=
  ((isClosed_level (J := J) (c := c) e).preimage J.continuous).completeSpace_coe

/-- The operator `J* J`, the resolvent on `V`. -/
def vres (J : V →L[ℂ] G) : V →L[ℂ] V := J.adjoint ∘L J

theorem inner_vres (v w : V) : ⟪v, vres J w⟫_ℂ = ⟪J v, J w⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right J v (J w)

theorem inner_vres_left (v w : V) : ⟪vres J v, w⟫_ℂ = ⟪J v, J w⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left J w (J v)

theorem vres_level (h : FormData J c) {e : NNReal} {v : V} (hv : v ∈ vlevel J c e) :
    vres J v = (((c + e)⁻¹ : ℝ) : ℂ) • v := by
  rw [← sub_eq_zero]
  refine h.inj _ ?_
  rw [map_sub, map_smul, sub_eq_zero]
  exact mem_level.1 hv

theorem inner_vlevel (h : FormData J c) {e : NNReal} {v : V} (hv : v ∈ vlevel J c e) (w : V) :
    ⟪v, w⟫_ℂ = ((c + e : ℝ) : ℂ) * ⟪J v, J w⟫_ℂ := by
  rw [← inner_vres_left, vres_level h hv, inner_smul_left, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (level_pos h.pos e).ne', Complex.ofReal_one, one_mul]

theorem vlevel_ortho (h : FormData J c) : Ortho (vlevel J c) := fun e f hef x hx y hy => by
  have h1 : ⟪J x, J y⟫_ℂ = 0 := level_ortho h.pos e f hef _ hx _ hy
  rw [inner_vlevel h hx, h1, mul_zero]

/-- The projections in `V` and in `G` agree. -/
theorem map_vproj (h : FormData J c) (e : NNReal) (v : V) :
    J ((vlevel J c e).starProjection v) = (level J c e).starProjection (J v) := by
  set u : V := ((c + e : ℝ) : ℂ) • J.adjoint ((level J c e).starProjection (J v)) with hu
  have hJu : J u = (level J c e).starProjection (J v) :=
    level_lift h.pos (Submodule.starProjection_apply_mem _ _)
  have huv : u ∈ vlevel J c e := by
    rw [mem_vlevel, hJu]; exact Submodule.starProjection_apply_mem _ _
  have h1 : (vlevel J c e).starProjection v = u := by
    refine (Submodule.eq_starProjection_of_mem_orthogonal huv ?_)
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [inner_vlevel h hx, map_sub, hJu]
    have h2 := (Submodule.mem_orthogonal _ _).1
      (Submodule.sub_starProjection_mem_orthogonal (K := level J c e) (J v)) (J x) hx
    rw [h2, mul_zero]
  rw [h1, hJu]

theorem hasSum_vproj (h : FormData J c) (v : V) :
    HasSum (fun e : NNReal => (vlevel J c e).starProjection v) v := by
  refine hasSum_proj (vlevel_ortho h) (W := ⊤) isClosed_univ (fun _ => le_top)
    (fun z _ hz => h.inj z ?_) Submodule.mem_top
  have h1 : ∀ e : NNReal, (level J c e).starProjection (J z) = 0 := fun e => by
    have h2 : (vlevel J c e).starProjection z = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
      exact hz e
    rw [← map_vproj h, h2, map_zero]
  have h3 := hasSum_level h.pos h.bound h.compact (mem_ranClosure (J := J) z)
  simp_rw [h1] at h3
  exact h3.unique hasSum_zero

/-- A vector of `V` is determined by its spectral components. -/
theorem eq_of_vproj (h : FormData J c) {v w : V}
    (hvw : ∀ e : NNReal, (vlevel J c e).starProjection v = (vlevel J c e).starProjection w) :
    v = w := by
  have h1 := hasSum_vproj h v
  simp_rw [hvw] at h1
  exact h1.unique (hasSum_vproj h w)

theorem vproj_vres (h : FormData J c) (e : NNReal) (v : V) :
    (vlevel J c e).starProjection (vres J v) =
      (((c + e)⁻¹ : ℝ) : ℂ) • (vlevel J c e).starProjection v := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)) ?_
  rw [Submodule.mem_orthogonal]
  intro x hx
  have h2 := (Submodule.mem_orthogonal _ _).1
    (Submodule.sub_starProjection_mem_orthogonal (K := vlevel J c e) v) x hx
  rw [inner_sub_right, sub_eq_zero] at h2
  rw [inner_sub_right, inner_smul_right, inner_vres, ← h2, inner_vlevel h hx, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (level_pos h.pos e).ne', Complex.ofReal_one, one_mul,
    sub_self]

/-! ### The group on `V` -/

/-- The unitary group on the form domain. -/
def vflow (h : FormData J c) (t : ℝ) : V →L[ℂ] V :=
  evolL (vlevel_ortho h) (fun e : NNReal => (e : ℝ)) t

theorem vflow_apply (h : FormData J c) (t : ℝ) (v : V) :
    vflow h t v = evol (vlevel J c) (fun e : NNReal => (e : ℝ)) t v := rfl

theorem isFlow_vflow (h : FormData J c) : IsFlow (vflow h) where
  add := evol_evol (vlevel_ortho h)
  le := norm_evol_le (vlevel_ortho h)
  cont := continuous_evol (vlevel_ortho h)

theorem vflow_zero (h : FormData J c) (v : V) : vflow h 0 v = v := evol_zero (hasSum_vproj h v)

theorem inner_vflow (h : FormData J c) (t : ℝ) (v w : V) :
    ⟪vflow h t v, vflow h t w⟫_ℂ = ⟪v, w⟫_ℂ := inner_evol (vlevel_ortho h) t v (hasSum_vproj h w)

theorem inner_vflow_left (h : FormData J c) (t : ℝ) (v w : V) :
    ⟪vflow h t v, w⟫_ℂ = ⟪v, vflow h (-t) w⟫_ℂ := inner_evol_left (vlevel_ortho h) t v w

theorem norm_vflow (h : FormData J c) (t : ℝ) (v : V) : ‖vflow h t v‖ = ‖v‖ := by
  have h1 := inner_vflow h t v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖vflow h t v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem vproj_vflow (h : FormData J c) (t : ℝ) (v : V) (e : NNReal) :
    (vlevel J c e).starProjection (vflow h t v) =
      phase t e • (vlevel J c e).starProjection v := proj_evol (vlevel_ortho h) t v e

/-- The embedding intertwines the two groups. -/
theorem map_vflow (h : FormData J c) (t : ℝ) (v : V) :
    J (vflow h t v) = evol (level J c) (fun e : NNReal => (e : ℝ)) t (J v) := by
  have h1 := (hasSum_evol (en := fun e : NNReal => (e : ℝ)) (vlevel_ortho h) t v).mapL J
  simp only [map_smul, map_vproj h] at h1
  exact h1.unique (hasSum_evol (level_ortho h.pos) t (J v))

/-! ### Solutions in the interaction picture -/

section Solution

variable (h : FormData J c) (Ψ : V) (g : ℝ → V)

omit [CompleteSpace V] in
theorem hasDerivAt_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (P : V →L[ℂ] W)
    {f : ℝ → V} {f' : V} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t => P (f t)) (P f') t :=
  (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

/-- The interaction picture `Ψ - i ∫_0^t U(-s) g(s) ds`. -/
def pic (t : ℝ) : V := Ψ - Complex.I • ∫ s in (0 : ℝ)..t, vflow h (-s) (g s)

/-- The solution `S(t) = U(t) (Ψ - i ∫_0^t U(-s) g(s) ds)`. -/
def sol (t : ℝ) : V := vflow h t (pic h Ψ g t)

variable {g}

theorem hasDerivAt_pic (hg : Continuous g) (t : ℝ) :
    HasDerivAt (pic h Ψ g) (-(Complex.I • vflow h (-t) (g t))) t := by
  have hk : Continuous fun s => vflow h (-s) (g s) := (isFlow_vflow h).comp continuous_neg hg
  have h1 := intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
    hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  exact (h1.const_smul Complex.I).const_sub Ψ

theorem continuous_pic (hg : Continuous g) : Continuous (pic h Ψ g) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_pic h Ψ hg t).continuousAt

theorem continuous_sol (hg : Continuous g) : Continuous (sol h Ψ g) :=
  (isFlow_vflow h).comp continuous_id (continuous_pic h Ψ hg)

variable (g) in
theorem sol_zero : sol h Ψ g 0 = Ψ := by
  rw [sol, vflow_zero, pic, intervalIntegral.integral_same, smul_zero, sub_zero]

variable (g) in
theorem vflow_neg_sol (t : ℝ) : vflow h (-t) (sol h Ψ g t) = pic h Ψ g t := by
  rw [sol, (isFlow_vflow h).add, neg_add_cancel, vflow_zero]

/-- **The derivative of the energy norm.** -/
theorem hasDerivAt_norm_sol (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun t => ‖sol h Ψ g t‖ ^ 2) (2 * (⟪sol h Ψ g t, g t⟫_ℂ).im) t := by
  have h1 := (hasDerivAt_pic h Ψ hg t).inner ℂ (hasDerivAt_pic h Ψ hg t)
  have h2 := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t h1
  have h3 : (fun t => ‖sol h Ψ g t‖ ^ 2) =
      Complex.reCLM ∘ fun t => ⟪pic h Ψ g t, pic h Ψ g t⟫_ℂ := by
    funext s
    rw [sol, norm_vflow, Function.comp_apply, inner_self_eq_norm_sq_to_K]
    change _ = ((‖pic h Ψ g s‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h3]
  refine h2.congr_deriv ?_
  have h4 : ⟪pic h Ψ g t, vflow h (-t) (g t)⟫_ℂ = ⟪sol h Ψ g t, g t⟫_ℂ := by
    rw [sol, inner_vflow_left]
  have h5 : ⟪vflow h (-t) (g t), pic h Ψ g t⟫_ℂ = conj ⟪sol h Ψ g t, g t⟫_ℂ := by
    rw [← h4, inner_conj_symm]
  rw [inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, h4, h5]
  have h6 : ∀ z : ℂ, (-(Complex.I * z) + -(conj Complex.I * conj z)).re = 2 * z.im := fun z => by
    simp; ring
  exact h6 _

/-- The velocity of `J* J S`. -/
def vel (t : ℝ) : V :=
  -(Complex.I • (sol h Ψ g t - (c : ℂ) • vres J (sol h Ψ g t) + vres J (g t)))

theorem continuous_vel (hg : Continuous g) : Continuous (vel h Ψ (g := g)) := by
  have h1 := continuous_sol h Ψ hg
  exact (((h1.sub (((vres J).continuous.comp h1).const_smul (c : ℂ))).add
    ((vres J).continuous.comp hg)).const_smul Complex.I).neg

theorem hasDerivAt_phase (w t : ℝ) :
    HasDerivAt (fun t => phase t w) (-(Complex.I * w) * phase t w) t := by
  have h1 : HasDerivAt (fun t : ℝ => (-(t * w : ℝ) : ℂ) * Complex.I) (-(w : ℂ) * Complex.I) t := by
    have h2 := (((hasDerivAt_id t).mul_const w).ofReal_comp.neg).mul_const Complex.I
    simpa using h2
  refine h1.cexp.congr_deriv ?_
  rw [phase]; ring

/-- **The vector `J* J S` is continuously differentiable in `V`.** -/
theorem hasDerivAt_vres_sol (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun t => vres J (sol h Ψ g t)) (vel h Ψ (g := g) t) t := by
  have hd := continuous_vel h Ψ hg
  have hZ : ∀ t, HasDerivAt (fun t => vres J Ψ + ∫ s in (0 : ℝ)..t, vel h Ψ (g := g) s)
      (vel h Ψ (g := g) t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable 0 t)
      hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt).const_add _
  have heq : (fun t => vres J (sol h Ψ g t)) =
      fun t => vres J Ψ + ∫ s in (0 : ℝ)..t, vel h Ψ (g := g) s := by
    funext t
    refine eq_of_vproj h fun e => ?_
    set P := (vlevel J c e).starProjection with hP
    have hce : ((c + e : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (level_pos h.pos e).ne'
    -- the component of the solution
    have hy : ∀ t, HasDerivAt (fun t => P (sol h Ψ g t))
        (-(Complex.I * (e : ℝ)) • P (sol h Ψ g t) - Complex.I • P (g t)) t := fun t => by
      have h1 := (hasDerivAt_phase (e : ℝ) t).smul
        (hasDerivAt_clm P (hasDerivAt_pic h Ψ hg t))
      have h2 : (fun t => P (sol h Ψ g t)) = (fun t => phase t (e : ℝ)) • (fun t => P (pic h Ψ g t)) := by
        funext s
        rw [sol, hP, vproj_vflow h]
        rfl
      rw [h2]
      refine h1.congr_deriv ?_
      simp only [map_neg, map_smul]
      rw [hP, vproj_vflow h, ← hP, smul_neg, smul_comm (phase t (e : ℝ)) Complex.I, smul_smul
        (phase t (e : ℝ)), phase_mul, add_neg_cancel, phase_zero, one_smul]
      have h3 : P (sol h Ψ g t) = phase t (e : ℝ) • P (pic h Ψ g t) := vproj_vflow h t _ e
      rw [h3, smul_smul]
      abel
    have hdiff : ∀ t, HasDerivAt (fun t => P (vres J (sol h Ψ g t)) -
        P (vres J Ψ + ∫ s in (0 : ℝ)..t, vel h Ψ (g := g) s)) 0 t := fun t => by
      have h1 := ((hy t).const_smul (((c + e)⁻¹ : ℝ) : ℂ)).sub
        (hasDerivAt_clm P (hZ t))
      have h2 : (fun t => P (vres J (sol h Ψ g t)) -
          P (vres J Ψ + ∫ s in (0 : ℝ)..t, vel h Ψ (g := g) s)) =
          ((((c + e)⁻¹ : ℝ) : ℂ) • fun t => P (sol h Ψ g t)) -
            fun t => P (vres J Ψ + ∫ s in (0 : ℝ)..t, vel h Ψ (g := g) s) := by
        funext s
        simp only [Pi.sub_apply, Pi.smul_apply, hP, vproj_vres h]
      rw [h2]
      refine h1.congr_deriv ?_
      rw [vel, map_neg, map_smul, map_add, map_sub, map_smul, hP, vproj_vres h, vproj_vres h, ← hP]
      have hinv : (((c + e)⁻¹ : ℝ) : ℂ) = ((c + e : ℝ) : ℂ)⁻¹ := by push_cast; rfl
      have hone : ((c + e : ℝ) : ℂ)⁻¹ * ((c : ℂ) + ((e : ℝ) : ℂ)) = 1 := by
        have : (c : ℂ) + ((e : ℝ) : ℂ) = ((c + e : ℝ) : ℂ) := by push_cast; rfl
        rw [this, inv_mul_cancel₀ hce]
      rw [hinv]
      simp only [smul_sub, smul_add, smul_smul, sub_neg_eq_add]
      have h3 : ((c + e : ℝ) : ℂ)⁻¹ * -(Complex.I * ((e : ℝ) : ℂ)) + Complex.I -
          Complex.I * ((c : ℂ) * ((c + e : ℝ) : ℂ)⁻¹) = 0 := by
        linear_combination (-Complex.I) * hone
      calc _ = (((c + e : ℝ) : ℂ)⁻¹ * -(Complex.I * ((e : ℝ) : ℂ)) + Complex.I -
          Complex.I * ((c : ℂ) * ((c + e : ℝ) : ℂ)⁻¹)) • P (sol h Ψ g t) := by
            rw [sub_smul, add_smul, mul_comm (((c + e : ℝ) : ℂ)⁻¹) Complex.I]
            abel
        _ = 0 := by rw [h3, zero_smul]
    have hconst := is_const_of_deriv_eq_zero (fun t => (hdiff t).differentiableAt)
      (fun t => (hdiff t).deriv) t 0
    simp only [sol_zero, intervalIntegral.integral_same, add_zero, sub_self] at hconst
    exact sub_eq_zero.1 hconst
  rw [heq]
  exact hZ t

omit [CompleteSpace V] in
/-- The derivative of a pairing in which one factor vanishes and the other one is only
continuous. -/
theorem hasDerivAt_inner_of_vanish {x y : ℝ → V} {x' : V} {t : ℝ} (hx : HasDerivAt x x' t)
    (hx0 : x t = 0) (hy : ContinuousAt y t) :
    HasDerivAt (fun s => ⟪x s, y s⟫_ℂ) ⟪x', y t⟫_ℂ t := by
  rw [hasDerivAt_iff_tendsto_slope] at hx ⊢
  have h1 := hx.inner (𝕜 := ℂ) (hy.tendsto.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ)))
  refine h1.congr fun s => ?_
  rw [slope_def_module, slope_def_module, hx0, inner_zero_left, sub_zero, sub_zero,
    ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.real_smul]

/-- **The derivative of a mean.** The operator `B` on `G` is symmetric and comes from an operator
`B'` on the form domain. -/
theorem hasDerivAt_mean (hg : Continuous g) {B : G →L[ℂ] G} {B' : V →L[ℂ] V}
    (hB : ∀ v, J (B' v) = B (J v)) (hsymm : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) (t : ℝ) :
    HasDerivAt (fun t => (⟪J (sol h Ψ g t), B (J (sol h Ψ g t))⟫_ℂ).re)
      (2 * ((⟪B' (sol h Ψ g t), sol h Ψ g t⟫_ℂ).im + (⟪B (J (sol h Ψ g t)), J (g t)⟫_ℂ).im)) t := by
  set S := sol h Ψ g with hS
  have hSc : Continuous S := continuous_sol h Ψ hg
  have hd := (hasDerivAt_vres_sol h Ψ hg t).sub_const (vres J (S t))
  have h1 : HasDerivAt (fun s => ⟪vres J (S s) - vres J (S t), B' (S s)⟫_ℂ)
      ⟪vel h Ψ (g := g) t, B' (S t)⟫_ℂ t :=
    hasDerivAt_inner_of_vanish hd (sub_self _) (B'.continuous.comp hSc).continuousAt
  have h2 : HasDerivAt (fun s => ⟪vres J (S s) - vres J (S t), B' (S t)⟫_ℂ)
      ⟪vel h Ψ (g := g) t, B' (S t)⟫_ℂ t :=
    hasDerivAt_inner_of_vanish hd (sub_self _) continuousAt_const
  have h3 := (((Complex.reCLM.hasFDerivAt).comp_hasDerivAt t h1).add
    ((Complex.reCLM.hasFDerivAt).comp_hasDerivAt t h2)).const_add (⟪J (S t), B (J (S t))⟫_ℂ).re
  have heq : (fun s => (⟪J (S s), B (J (S s))⟫_ℂ).re) = fun s => (⟪J (S t), B (J (S t))⟫_ℂ).re +
      ((Complex.reCLM ∘ fun s => ⟪vres J (S s) - vres J (S t), B' (S s)⟫_ℂ) +
        Complex.reCLM ∘ fun s => ⟪vres J (S s) - vres J (S t), B' (S t)⟫_ℂ) s := by
    funext s
    simp only [Pi.add_apply, Function.comp_apply, Complex.reCLM_apply, inner_sub_left,
      inner_vres_left, hB, Complex.sub_re]
    have h4 : (⟪J (S s), B (J (S t))⟫_ℂ).re = (⟪J (S t), B (J (S s))⟫_ℂ).re := by
      rw [← hsymm, ← inner_conj_symm, Complex.conj_re]
    rw [h4]; ring
  rw [heq]
  refine h3.congr_deriv ?_
  have h5 : (⟪vel h Ψ (g := g) t, B' (S t)⟫_ℂ).re =
      (⟪B' (S t), S t⟫_ℂ).im + (⟪B (J (S t)), J (g t)⟫_ℂ).im := by
    have h6 : (⟪B (J (S t)), J (S t)⟫_ℂ).im = 0 := by
      have h7 : conj ⟪B (J (S t)), J (S t)⟫_ℂ = ⟪B (J (S t)), J (S t)⟫_ℂ := by
        rw [inner_conj_symm, hsymm]
      exact Complex.conj_eq_iff_im.1 h7
    rw [← inner_conj_symm, Complex.conj_re, vel, inner_neg_right, inner_smul_right, inner_add_right,
      inner_sub_right, inner_smul_right, inner_vres, inner_vres, hB, ← hS]
    simp only [Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.add_im, Complex.sub_im,
      Complex.im_ofReal_mul, h6, mul_zero, sub_zero]
  simp only [Complex.reCLM_apply, h5]
  ring

end Solution

/-- A solution of the integrated equation in `V` in the interaction picture. -/
theorem solves_eq_sol (h : FormData J c) {A : ℝ → V →L[ℂ] V} (hA : Continuous A) {T : ℝ}
    (hT : 0 ≤ T) {Ψ : V} {F : ℝ → V} (hF : Solves (vflow h) A T Ψ F) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : F t = sol h Ψ (fun s => A s (extend hT F s)) t := by
  have hg : Continuous fun s => A s (extend hT F s) :=
    continuous_apply_family hA (continuous_extend hT hF.1)
  rw [hF.extended hT ht, duhamel_factor (isFlow_vflow h) hg, sol, pic, map_sub, map_smul]

/-- The embedding maps solutions in `V` to solutions in `G`. -/
theorem solves_map (h : FormData J c) {U B : ℝ → G →L[ℂ] G} (hU : ∀ t v, J (vflow h t v) = U t (J v))
    {A : ℝ → V →L[ℂ] V} (hA : Continuous A) (hAB : ∀ t v, J (A t v) = B t (J v)) {T : ℝ}
    (hT : 0 ≤ T) {Ψ : V} {F : ℝ → V} (hF : Solves (vflow h) A T Ψ F) :
    Solves U B T (J Ψ) fun t => J (F t) := by
  refine ⟨J.continuous.comp_continuousOn hF.1, fun t ht => ?_⟩
  have h1 : Continuous fun s => vflow h (t - s) (A s (extend hT F s)) :=
    (isFlow_vflow h).comp (continuous_const.sub continuous_id)
      (continuous_apply_family hA (continuous_extend hT hF.1))
  simp only
  rw [hF.extended hT ht, map_sub, map_smul, hU,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (h1.intervalIntegrable _ _)]
  congr 2
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht.1] at hs
  rw [hU, hAB, extend_mem hT F ⟨hs.1, hs.2.trans ht.2⟩]

end LandauDrag.WorkProof
