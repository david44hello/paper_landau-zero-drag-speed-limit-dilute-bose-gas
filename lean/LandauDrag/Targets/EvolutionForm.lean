-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.EvolutionHilbert

@[expose] public section

/-!
# The eigenspaces of an operator that is given by its form

Let `J : V → G` be a bounded injective map of Hilbert spaces with `c ‖J v‖² ≤ ‖v‖²`. The operator
`J J*` is the inverse of a self-adjoint operator `A ≥ c` on the closure of the range of `J`, and
the norm of `V` is the form of `A`. We describe the eigenspaces of `A` and the form in them.
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LandauDrag.Evo

/-! ### Commuting with a projection -/

section Commute

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- If `T` and its adjoint `T'` preserve `K`, then `T` commutes with the projection onto `K`. -/
theorem map_proj_of_invariant {K : Submodule ℂ G} [CompleteSpace K] {T T' : G →L[ℂ] G}
    (hadj : ∀ x y, ⟪T' x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (hT : ∀ x ∈ K, T x ∈ K) (hT' : ∀ x ∈ K, T' x ∈ K)
    (Ψ : G) : T (K.starProjection Ψ) = K.starProjection (T Ψ) := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal (u := T Ψ) (K := K)
    (hT _ (Submodule.starProjection_apply_mem K Ψ)) ?_).symm
  rw [← map_sub, Submodule.mem_orthogonal]
  intro u hu
  rw [← hadj]
  exact (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal Ψ) _
    (hT' u hu)

/-- Bessel's inequality for orthogonal vectors `x i` with `⟨x i, v⟩ = ‖x i‖²`. -/
theorem ortho_bessel {ι : Type*} {x : ι → G} (h : Pairwise fun i j => ⟪x i, x j⟫_ℂ = 0) {v : G}
    (hv : ∀ i, ⟪x i, v⟫_ℂ = ((‖x i‖ ^ 2 : ℝ) : ℂ)) : Summable fun i => ‖x i‖ ^ 2 := by
  refine summable_of_sum_le (c := ‖v‖ ^ 2) (fun i => sq_nonneg _) fun s => ?_
  have h1 := ortho_norm_sum h s
  have h2 : ⟪∑ i ∈ s, x i, v⟫_ℂ = ((∑ i ∈ s, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => hv i
  rw [← h1] at h2
  have h3 := norm_inner_le_norm (𝕜 := ℂ) (∑ i ∈ s, x i) v
  rw [h2, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq] at h3
  rw [← h1]
  by_cases h0 : ‖∑ i ∈ s, x i‖ = 0
  · rw [h0, zero_pow two_ne_zero]; exact sq_nonneg _
  · exact pow_le_pow_left₀ (norm_nonneg _)
      (le_of_mul_le_mul_left h3 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))) 2

end Commute

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The operator `J J*`. -/
def res (J : V →L[ℂ] G) : G →L[ℂ] G := J ∘L J.adjoint

/-- The eigenspace of `J J*` for the eigenvalue `(c + e)⁻¹`. -/
def level (J : V →L[ℂ] G) (c : ℝ) (e : NNReal) : Submodule ℂ G :=
  LinearMap.ker ((res J).toLinearMap - (((c + e)⁻¹ : ℝ) : ℂ) • LinearMap.id)

variable {J : V →L[ℂ] G} {c : ℝ}

theorem mem_level {e : NNReal} {Ψ : G} :
    Ψ ∈ level J c e ↔ J (J.adjoint Ψ) = (((c + e)⁻¹ : ℝ) : ℂ) • Ψ := by
  rw [level, LinearMap.mem_ker]
  exact sub_eq_zero

theorem inner_res (Φ Ψ : G) :
    ⟪J.adjoint Φ, J.adjoint Ψ⟫_ℂ = ⟪Φ, J (J.adjoint Ψ)⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_left]

theorem level_pos (hc : 0 < c) (e : NNReal) : 0 < c + (e : ℝ) := add_pos_of_pos_of_nonneg hc e.2

theorem level_ortho (_hc : 0 < c) : Ortho (level J c) := by
  intro e f hef x hx y hy
  rw [mem_level] at hx hy
  have h1 : ⟪J (J.adjoint x), y⟫_ℂ = ⟪x, J (J.adjoint y)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
  have h2 : (((c + e)⁻¹ : ℝ) : ℂ) - (((c + f)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
    intro h
    have h3 := inv_injective h
    exact hef (NNReal.eq (by linarith))
  have h4 : ((((c + e)⁻¹ : ℝ) : ℂ) - (((c + f)⁻¹ : ℝ) : ℂ)) * ⟪x, y⟫_ℂ = 0 := by
    rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.1 h4).resolve_left h2

/-- An eigenvector is in the range of `J`. -/
theorem level_lift (hc : 0 < c) {e : NNReal} {Ψ : G} (hΨ : Ψ ∈ level J c e) :
    J (((c + e : ℝ) : ℂ) • J.adjoint Ψ) = Ψ := by
  rw [map_smul, mem_level.1 hΨ, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (level_pos hc e).ne', Complex.ofReal_one, one_smul]

/-- The closure of the range of `J`. -/
def ranClosure (J : V →L[ℂ] G) : Submodule ℂ G :=
  (LinearMap.range J.toLinearMap).topologicalClosure

omit [CompleteSpace V] [CompleteSpace G] in
theorem isClosed_ranClosure : IsClosed (ranClosure J : Set G) :=
  Submodule.isClosed_topologicalClosure _

omit [CompleteSpace V] [CompleteSpace G] in
theorem mem_ranClosure (v : V) : J v ∈ ranClosure J :=
  Submodule.le_topologicalClosure _ ⟨v, rfl⟩

theorem level_le (hc : 0 < c) (e : NNReal) : level J c e ≤ ranClosure J := fun Ψ hΨ => by
  rw [← level_lift hc hΨ]; exact mem_ranClosure _

theorem isClosed_level (e : NNReal) : IsClosed (level J c e : Set G) := by
  have : (level J c e : Set G) = {Ψ | J (J.adjoint Ψ) = (((c + e)⁻¹ : ℝ) : ℂ) • Ψ} :=
    Set.ext fun Ψ => mem_level
  rw [this]
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem symm_res : (res J).toLinearMap.IsSymmetric := fun x y => by
  change ⟪J (J.adjoint x), y⟫_ℂ = ⟪x, J (J.adjoint y)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- A nonzero eigenvalue of `J J*` has the form `(c + e)⁻¹`. -/
theorem eigen_mem_level (hJ : ∀ v, c * ‖J v‖ ^ 2 ≤ ‖v‖ ^ 2) {m : ℂ} (hm : m ≠ 0)
    {x : G} (hx : J (J.adjoint x) = m • x) (hx0 : x ≠ 0) : ∃ e : NNReal, x ∈ level J c e := by
  have hn : 0 < ‖x‖ ^ 2 := by positivity
  have h1 : m * ((‖x‖ ^ 2 : ℝ) : ℂ) = ((‖J.adjoint x‖ ^ 2 : ℝ) : ℂ) := by
    have h := inner_res (J := J) x x
    rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    push_cast; exact h.symm
  set r : ℝ := ‖J.adjoint x‖ ^ 2 / ‖x‖ ^ 2 with hr
  have hmr : m = (r : ℂ) := by
    rw [hr, Complex.ofReal_div, ← h1, mul_div_cancel_right₀]
    exact Complex.ofReal_ne_zero.2 hn.ne'
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne (by positivity) fun h => hm ?_
    rw [hmr, ← h, Complex.ofReal_zero]
  have h2 : c * r ≤ 1 := by
    have h := hJ (J.adjoint x)
    rw [hx, hmr, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow] at h
    have h3 : ‖J.adjoint x‖ ^ 2 = r * ‖x‖ ^ 2 := by rw [hr]; field_simp
    rw [h3] at h
    have h4 : (c * r) * (r * ‖x‖ ^ 2) ≤ 1 * (r * ‖x‖ ^ 2) := by linarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  have h5 : c ≤ r⁻¹ := by rw [← one_div, le_div_iff₀ hr0]; exact h2
  refine ⟨⟨r⁻¹ - c, sub_nonneg.2 h5⟩, mem_level.2 ?_⟩
  rw [hx, hmr]
  congr 2
  change r = (c + (r⁻¹ - c))⁻¹
  rw [add_sub_cancel, inv_inv]

/-- The eigenspaces of a compact `J J*` span the closure of the range of `J`. -/
theorem hasSum_level (hc : 0 < c) (hJ : ∀ v, c * ‖J v‖ ^ 2 ≤ ‖v‖ ^ 2)
    [∀ e, CompleteSpace (level J c e)] (hcomp : IsCompactOperator (res J)) {Ψ : G}
    (hΨ : Ψ ∈ ranClosure J) :
    HasSum (fun e : NNReal => (level J c e).starProjection Ψ) Ψ := by
  refine hasSum_proj (level_ortho hc) isClosed_ranClosure (level_le hc) (fun z hz h => ?_) hΨ
  have h1 := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcomp symm_res
  rw [← Submodule.mem_bot ℂ, ← h1, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  intro m
  rw [Submodule.mem_orthogonal]
  intro x hx
  have hx' : J (J.adjoint x) = m • x := Module.End.mem_eigenspace_iff.1 hx
  by_cases hx0 : x = 0
  · rw [hx0, inner_zero_left]
  by_cases hm : m = 0
  · -- the kernel of `J J*` is orthogonal to the range of `J`
    have h2 : J.adjoint x = 0 := by
      have h3 := inner_res (J := J) x x
      rw [hx', hm, zero_smul, inner_zero_right] at h3
      exact inner_self_eq_zero.1 h3
    have h4 : ranClosure J ≤ (ℂ ∙ x)ᗮ := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      change ⟪x, J v⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left, h2, inner_zero_left]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h4 hz)
  · obtain ⟨e, he⟩ := eigen_mem_level hJ hm hx' hx0
    exact h e x he

/-- The vector of `V` over the component of `Ψ` in an eigenspace. -/
def lift (J : V →L[ℂ] G) (c : ℝ) [∀ e, CompleteSpace (level J c e)] (Ψ : G) (e : NNReal) : V :=
  ((c + e : ℝ) : ℂ) • J.adjoint ((level J c e).starProjection Ψ)

section Lift

variable [∀ e, CompleteSpace (level J c e)]

theorem map_lift (hc : 0 < c) (Ψ : G) (e : NNReal) :
    J (lift J c Ψ e) = (level J c e).starProjection Ψ :=
  level_lift hc (Submodule.starProjection_apply_mem _ _)

theorem inner_lift (Ψ : G) (e : NNReal) (v : V) :
    ⟪lift J c Ψ e, v⟫_ℂ = ((c + e : ℝ) : ℂ) * ⟪(level J c e).starProjection Ψ, J v⟫_ℂ := by
  rw [lift, inner_smul_left, Complex.conj_ofReal, ContinuousLinearMap.adjoint_inner_left]

theorem ortho_lift (hc : 0 < c) (Ψ : G) :
    Pairwise fun e f => ⟪lift J c Ψ e, lift J c Ψ f⟫_ℂ = 0 := fun e f hef => by
  simp only
  rw [inner_lift (J := J) (c := c), map_lift hc, proj_ortho (level_ortho hc) Ψ hef, mul_zero]

theorem norm_lift (hc : 0 < c) (Ψ : G) (e : NNReal) :
    ‖lift J c Ψ e‖ ^ 2 = (c + e) * ‖(level J c e).starProjection Ψ‖ ^ 2 := by
  have h := inner_lift (J := J) (c := c) Ψ e (lift J c Ψ e)
  rw [map_lift hc, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ((‖lift J c Ψ e‖ ^ 2 : ℝ) : ℂ) =
      (((c + e) * ‖(level J c e).starProjection Ψ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; push_cast at h; exact h
  exact Complex.ofReal_injective h2

/-- The norm of `V` in the eigenspaces. -/
theorem hasSum_norm_level (hc : 0 < c) (hinj : ∀ v, J v = 0 → v = 0) {v : V}
    (h : HasSum (fun e : NNReal => (level J c e).starProjection (J v)) (J v)) :
    HasSum (fun e : NNReal => (c + e) * ‖(level J c e).starProjection (J v)‖ ^ 2)
      (‖v‖ ^ 2) := by
  have h1 : Summable (lift J c (J v)) := by
    refine ortho_summable (ortho_lift hc _) (ortho_bessel (ortho_lift hc _) (v := v) fun e => ?_)
    rw [inner_lift (J := J) (c := c), norm_lift hc, inner_proj_self]
    push_cast; rfl
  obtain ⟨u, hu⟩ := h1
  have h2 : HasSum (fun e => J (lift J c (J v) e)) (J u) := hu.mapL J
  simp_rw [map_lift hc] at h2
  have h3 : u = v := by
    rw [← sub_eq_zero]
    refine hinj _ ?_
    rw [map_sub, h2.unique h, sub_self]
  rw [h3] at hu
  simpa only [norm_lift hc] using ortho_hasSum_norm (ortho_lift hc _) hu

/-- A vector with finite form lies in the range of `J`. -/
theorem exists_lift (hc : 0 < c) {Ψ : G}
    (h : HasSum (fun e : NNReal => (level J c e).starProjection Ψ) Ψ)
    (hs : Summable fun e : NNReal => (c + e) * ‖(level J c e).starProjection Ψ‖ ^ 2) :
    ∃ v, J v = Ψ := by
  have h1 : Summable (lift J c Ψ) := by
    refine ortho_summable (ortho_lift hc _) ?_
    simpa only [norm_lift hc] using hs
  obtain ⟨u, hu⟩ := h1
  have h2 : HasSum (fun e => J (lift J c Ψ e)) (J u) := hu.mapL J
  simp_rw [map_lift hc] at h2
  exact ⟨u, h2.unique h⟩

end Lift

/-- The weak eigenvalue equation for the lowest value `c`. -/
theorem mem_level_zero {w : V} (hc : 0 < c)
    (h : ∀ v, ⟪w, v⟫_ℂ = (c : ℂ) * ⟪J w, J v⟫_ℂ) : J w ∈ level J c 0 := by
  have h1 : J.adjoint (J w) = ((c⁻¹ : ℝ) : ℂ) • w := by
    refine ext_inner_right ℂ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, h v, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
  rw [mem_level, h1, map_smul, NNReal.coe_zero, add_zero]

/-- A symmetry `T` of `G` that comes from a symmetry `S` of `V` commutes with the projections
onto the eigenspaces. -/
theorem map_level_proj [∀ e, CompleteSpace (level J c e)] {T T' : G →L[ℂ] G} {S S' : V → V}
    (hT : ∀ x y, ⟪T' x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (hS : ∀ x y, ⟪S' x, y⟫_ℂ = ⟪x, S y⟫_ℂ)
    (h : ∀ v, J (S v) = T (J v)) (h' : ∀ v, J (S' v) = T' (J v)) (e : NNReal) (Ψ : G) :
    T ((level J c e).starProjection Ψ) = (level J c e).starProjection (T Ψ) := by
  have hTs : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T' y⟫_ℂ := fun x y => by
    rw [← inner_conj_symm, ← hT, inner_conj_symm]
  have hSs : ∀ x y, ⟪S x, y⟫_ℂ = ⟪x, S' y⟫_ℂ := fun x y => by
    rw [← inner_conj_symm, ← hS, inner_conj_symm]
  have k1 : ∀ x, J.adjoint (T x) = S (J.adjoint x) := fun x => by
    refine ext_inner_right ℂ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hTs, ← h', hSs,
      ContinuousLinearMap.adjoint_inner_left]
  have k2 : ∀ x, J.adjoint (T' x) = S' (J.adjoint x) := fun x => by
    refine ext_inner_right ℂ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hT, ← h, hS,
      ContinuousLinearMap.adjoint_inner_left]
  refine map_proj_of_invariant hT (fun x hx => ?_) (fun x hx => ?_) Ψ
  · rw [mem_level] at hx ⊢
    rw [k1, h, hx, map_smul]
  · rw [mem_level] at hx ⊢
    rw [k2, h', hx, map_smul]

end LandauDrag.Evo
