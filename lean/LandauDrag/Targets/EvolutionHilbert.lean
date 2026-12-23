-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock

@[expose] public section

/-!
# Orthogonal families of closed subspaces and the unitary group they define

For a family `U i` of mutually orthogonal closed subspaces of a Hilbert space and real numbers
`en i` we study `∑ i, e^{-i t en i} P_i Ψ`, where `P_i` is the projection onto `U i`.
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LandauDrag.Evo

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {ι : Type*}

/-! ### Orthogonal vectors -/

theorem ortho_family {x : ι → G} (h : Pairwise fun i j => ⟪x i, x j⟫_ℂ = 0) :
    OrthogonalFamily ℂ (fun i => (ℂ ∙ x i : Submodule ℂ G)) fun i => (ℂ ∙ x i).subtypeₗᵢ := by
  intro i j hij v w
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 v.2
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 w.2
  change ⟪(v : G), (w : G)⟫_ℂ = 0
  rw [← ha, ← hb, inner_smul_left, inner_smul_right, h hij, mul_zero, mul_zero]

theorem ortho_norm_sum {x : ι → G} (h : Pairwise fun i j => ⟪x i, x j⟫_ℂ = 0) (s : Finset ι) :
    ‖∑ i ∈ s, x i‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 :=
  (ortho_family h).norm_sum (fun i => ⟨x i, Submodule.mem_span_singleton_self _⟩) s

theorem ortho_summable [CompleteSpace G] {x : ι → G} (h : Pairwise fun i j => ⟪x i, x j⟫_ℂ = 0)
    (hs : Summable fun i => ‖x i‖ ^ 2) : Summable x :=
  ((ortho_family h).summable_iff_norm_sq_summable
    (fun i => ⟨x i, Submodule.mem_span_singleton_self _⟩)).2 hs

theorem ortho_hasSum_norm {x : ι → G} (h : Pairwise fun i j => ⟪x i, x j⟫_ℂ = 0) {y : G}
    (hs : HasSum x y) : HasSum (fun i => ‖x i‖ ^ 2) (‖y‖ ^ 2) := by
  have h1 : Tendsto (fun s : Finset ι => ‖∑ i ∈ s, x i‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2)) :=
    (Tendsto.norm hs).pow 2
  simp_rw [ortho_norm_sum h] at h1
  exact h1

/-! ### Orthogonal subspaces -/

section Family

variable {U : ι → Submodule ℂ G} [∀ i, CompleteSpace (U i)]

/-- Mutually orthogonal subspaces. -/
def Ortho (U : ι → Submodule ℂ G) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, ⟪x, y⟫_ℂ = 0

theorem proj_ortho (hU : Ortho U) (Ψ : G) :
    Pairwise fun i j => ⟪(U i).starProjection Ψ, (U j).starProjection Ψ⟫_ℂ = 0 :=
  fun i j hij => hU i j hij _ (Submodule.starProjection_apply_mem _ _) _
    (Submodule.starProjection_apply_mem _ _)

theorem inner_proj_self (K : Submodule ℂ G) [CompleteSpace K] (Ψ : G) :
    ⟪K.starProjection Ψ, Ψ⟫_ℂ = (‖K.starProjection Ψ‖ : ℂ) ^ 2 := by
  have h : K.starProjection (K.starProjection Ψ) = K.starProjection Ψ :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
  rw [← h, Submodule.inner_starProjection_left_eq_right, h]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _

theorem norm_sum_proj_le (hU : Ortho U) (Ψ : G) (s : Finset ι) :
    ‖∑ i ∈ s, (U i).starProjection Ψ‖ ≤ ‖Ψ‖ := by
  have h1 := ortho_norm_sum (proj_ortho hU Ψ) s
  have h2 : ⟪∑ i ∈ s, (U i).starProjection Ψ, Ψ⟫_ℂ =
      ((∑ i ∈ s, ‖(U i).starProjection Ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_proj_self, Complex.ofReal_pow]
  rw [← h1] at h2
  have h3 := norm_inner_le_norm (𝕜 := ℂ) (∑ i ∈ s, (U i).starProjection Ψ) Ψ
  rw [h2, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq] at h3
  by_cases h0 : ‖∑ i ∈ s, (U i).starProjection Ψ‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h3 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

theorem summable_norm_proj (hU : Ortho U) (Ψ : G) :
    Summable fun i => ‖(U i).starProjection Ψ‖ ^ 2 := by
  refine summable_of_sum_le (c := ‖Ψ‖ ^ 2) (fun i => sq_nonneg _) fun s => ?_
  rw [← ortho_norm_sum (proj_ortho hU Ψ)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_proj_le hU Ψ s) 2

variable [CompleteSpace G]

theorem summable_proj (hU : Ortho U) (Ψ : G) : Summable fun i => (U i).starProjection Ψ :=
  ortho_summable (proj_ortho hU Ψ) (summable_norm_proj hU Ψ)

/-- The projections resolve the identity on a closed subspace `W` that contains the family, if
no other vector of `W` is orthogonal to the family. -/
theorem hasSum_proj (hU : Ortho U) {W : Submodule ℂ G} (hW : IsClosed (W : Set G))
    (hUW : ∀ i, U i ≤ W) (hcomp : ∀ z ∈ W, (∀ i, ∀ x ∈ U i, ⟪x, z⟫_ℂ = 0) → z = 0)
    {Ψ : G} (hΨ : Ψ ∈ W) : HasSum (fun i => (U i).starProjection Ψ) Ψ := by
  classical
  obtain ⟨S, hS⟩ := summable_proj hU Ψ
  have hSW : S ∈ W := hW.mem_of_tendsto hS (Eventually.of_forall fun s =>
    Submodule.sum_mem _ fun i _ => hUW i (Submodule.starProjection_apply_mem _ _))
  have h0 : Ψ - S = 0 := by
    refine hcomp _ (Submodule.sub_mem _ hΨ hSW) fun i x hx => ?_
    have h1 : HasSum (fun j => ⟪x, (U j).starProjection Ψ⟫_ℂ) ⟪x, S⟫_ℂ :=
      hS.mapL (innerSL ℂ x)
    have h2 : HasSum (fun j => ⟪x, (U j).starProjection Ψ⟫_ℂ) ⟪x, (U i).starProjection Ψ⟫_ℂ :=
      hasSum_single i fun j hj => hU i j (Ne.symm hj) x hx _ (Submodule.starProjection_apply_mem _ _)
    have h3 : ⟪x, (U i).starProjection Ψ⟫_ℂ = ⟪x, Ψ⟫_ℂ := by
      rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hx]
    rw [inner_sub_right, h1.unique h2, h3, sub_self]
  rw [sub_eq_zero] at h0
  rwa [← h0] at hS

end Family

/-! ### The unitary group -/

/-- The phase `e^{-i t w}`. -/
def phase (t w : ℝ) : ℂ := Complex.exp (-(t * w : ℝ) * Complex.I)

theorem norm_phase (t w : ℝ) : ‖phase t w‖ = 1 := by
  rw [phase, ← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _

theorem phase_mul (s t w : ℝ) : phase s w * phase t w = phase (s + t) w := by
  rw [phase, phase, phase, ← Complex.exp_add]; congr 1; push_cast; ring

theorem phase_zero (w : ℝ) : phase 0 w = 1 := by simp [phase]

theorem conj_phase (t w : ℝ) : conj (phase t w) = phase (-t) w := by
  rw [phase, phase, ← Complex.exp_conj]; congr 1; simp

theorem continuous_phase (w : ℝ) : Continuous fun t => phase t w := by
  unfold phase; fun_prop

/-- The operators `∑ i, e^{-i t en i} P_i`. -/
def evol (U : ι → Submodule ℂ G) [∀ i, CompleteSpace (U i)] (en : ι → ℝ) (t : ℝ) (Ψ : G) : G :=
  ∑' i, phase t (en i) • (U i).starProjection Ψ

section Evol

variable {U : ι → Submodule ℂ G} [∀ i, CompleteSpace (U i)] {en : ι → ℝ}

theorem phase_ortho (hU : Ortho U) (t : ℝ) (Ψ : G) :
    Pairwise fun i j => ⟪phase t (en i) • (U i).starProjection Ψ,
      phase t (en j) • (U j).starProjection Ψ⟫_ℂ = 0 := fun i j hij => by
  simp only
  rw [inner_smul_left, inner_smul_right, proj_ortho hU Ψ hij, mul_zero, mul_zero]

variable [CompleteSpace G]

theorem hasSum_evol (hU : Ortho U) (t : ℝ) (Ψ : G) :
    HasSum (fun i => phase t (en i) • (U i).starProjection Ψ) (evol U en t Ψ) := by
  refine (ortho_summable (phase_ortho hU t Ψ) ?_).hasSum
  simp_rw [norm_smul, norm_phase, one_mul]
  exact summable_norm_proj hU Ψ

theorem evol_add (hU : Ortho U) (t : ℝ) (Φ Ψ : G) :
    evol U en t (Φ + Ψ) = evol U en t Φ + evol U en t Ψ := by
  refine (hasSum_evol hU t _).unique ?_
  have h := (hasSum_evol (en := en) hU t Φ).add (hasSum_evol (en := en) hU t Ψ)
  simpa only [map_add, smul_add] using h

theorem evol_smul (hU : Ortho U) (t : ℝ) (c : ℂ) (Ψ : G) :
    evol U en t (c • Ψ) = c • evol U en t Ψ := by
  refine (hasSum_evol hU t _).unique ?_
  have h := (hasSum_evol (en := en) hU t Ψ).const_smul c
  simpa only [map_smul, smul_comm c] using h

omit [CompleteSpace G] in
theorem proj_proj (hU : Ortho U) {i j : ι} (hij : i ≠ j) (Ψ : G) :
    (U i).starProjection ((U j).starProjection Ψ) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  exact fun u hu => hU i j hij u hu _ (Submodule.starProjection_apply_mem _ _)

theorem proj_evol (hU : Ortho U) (t : ℝ) (Ψ : G) (i : ι) :
    (U i).starProjection (evol U en t Ψ) = phase t (en i) • (U i).starProjection Ψ := by
  have h1 := (hasSum_evol (en := en) hU t Ψ).mapL (U i).starProjection
  refine h1.unique ?_
  have h2 : phase t (en i) • (U i).starProjection Ψ =
      (U i).starProjection (phase t (en i) • (U i).starProjection Ψ) := by
    rw [map_smul, Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
  rw [h2]
  refine hasSum_single i fun j hj => ?_
  rw [map_smul, proj_proj hU (Ne.symm hj), smul_zero]

theorem evol_evol (hU : Ortho U) (s t : ℝ) (Ψ : G) :
    evol U en s (evol U en t Ψ) = evol U en (s + t) Ψ := by
  refine (hasSum_evol hU s _).unique ?_
  simp_rw [proj_evol hU, smul_smul, phase_mul]
  exact hasSum_evol hU _ Ψ

theorem norm_evol_le (hU : Ortho U) (t : ℝ) (Ψ : G) : ‖evol U en t Ψ‖ ≤ ‖Ψ‖ := by
  have h1 := ortho_hasSum_norm (phase_ortho hU t Ψ) (hasSum_evol (en := en) hU t Ψ)
  have h2 : ‖evol U en t Ψ‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
    refine h1.tsum_eq ▸ h1.summable.tsum_le_of_sum_le fun s => ?_
    simp_rw [norm_smul, norm_phase, one_mul]
    rw [← ortho_norm_sum (proj_ortho hU Ψ)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_proj_le hU Ψ s) 2
  exact le_of_sq_le_sq h2 (norm_nonneg _)

/-- The operators as continuous linear maps. -/
def evolL (hU : Ortho U) (en : ι → ℝ) (t : ℝ) : G →L[ℂ] G :=
  LinearMap.mkContinuous
    { toFun := evol U en t
      map_add' := evol_add hU t
      map_smul' := evol_smul hU t } 1 fun Ψ => by
    rw [one_mul]; exact norm_evol_le hU t Ψ

theorem evolL_apply (hU : Ortho U) (t : ℝ) (Ψ : G) : evolL hU en t Ψ = evol U en t Ψ := rfl

theorem evol_of_mem (hU : Ortho U) (t : ℝ) {i : ι} {Ψ : G} (hΨ : Ψ ∈ U i) :
    evol U en t Ψ = phase t (en i) • Ψ := by
  refine (hasSum_evol hU t _).unique ?_
  have h : phase t (en i) • Ψ = phase t (en i) • (U i).starProjection Ψ := by
    rw [Submodule.starProjection_eq_self_iff.2 hΨ]
  rw [h]
  refine hasSum_single i fun j hj => ?_
  rw [← Submodule.starProjection_eq_self_iff.2 hΨ, proj_proj hU hj, smul_zero]

theorem evol_sum_proj (hU : Ortho U) (t : ℝ) {Ψ S : G}
    (hS : HasSum (fun i => (U i).starProjection Ψ) S) : evol U en t S = evol U en t Ψ := by
  have h := hS.mapL (evolL hU en t)
  refine h.unique ?_
  have h2 : ∀ i, evolL hU en t ((U i).starProjection Ψ) =
      phase t (en i) • (U i).starProjection Ψ := fun i =>
    evol_of_mem hU t (Submodule.starProjection_apply_mem _ _)
  simp_rw [h2]
  exact hasSum_evol hU t Ψ

theorem continuous_evol (hU : Ortho U) (Ψ : G) : Continuous fun t => evol U en t Ψ := by
  obtain ⟨S, hS⟩ := summable_proj hU Ψ
  have hunif : TendstoUniformly
      (fun (s : Finset ι) (t : ℝ) => evol U en t (∑ i ∈ s, (U i).starProjection Ψ))
      (fun t => evol U en t Ψ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h := (Metric.tendsto_nhds.1 hS) ε hε
    filter_upwards [h] with s hs t
    rw [← evol_sum_proj hU t hS, dist_comm, dist_eq_norm]
    change ‖evolL hU en t _ - evolL hU en t _‖ < ε
    rw [← map_sub]
    refine (norm_evol_le hU t _).trans_lt ?_
    rw [← dist_eq_norm]
    exact hs
  refine hunif.continuous (Frequently.of_forall fun s => ?_)
  have h2 : (fun t : ℝ => evol U en t (∑ i ∈ s, (U i).starProjection Ψ)) =
      fun t => ∑ i ∈ s, phase t (en i) • (U i).starProjection Ψ := by
    funext t
    change evolL hU en t _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => evol_of_mem hU t (Submodule.starProjection_apply_mem _ _)
  rw [h2]
  exact continuous_finsetSum _ fun i _ => (continuous_phase _).smul continuous_const

theorem evol_mem (hU : Ortho U) {W : Submodule ℂ G} (hW : IsClosed (W : Set G))
    (hUW : ∀ i, U i ≤ W) (t : ℝ) (Ψ : G) : evol U en t Ψ ∈ W :=
  hW.mem_of_tendsto (hasSum_evol hU t Ψ) (Eventually.of_forall fun _ =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (hUW i (Submodule.starProjection_apply_mem _ _)))

omit [CompleteSpace G] in
theorem evol_zero {Ψ : G} (h : HasSum (fun i => (U i).starProjection Ψ) Ψ) :
    evol U en 0 Ψ = Ψ := by
  rw [evol]
  simp_rw [phase_zero, one_smul]
  exact h.tsum_eq

theorem inner_evol_left (hU : Ortho U) (t : ℝ) (Φ Ψ : G) :
    ⟪evol U en t Φ, Ψ⟫_ℂ = ⟪Φ, evol U en (-t) Ψ⟫_ℂ := by
  have h1 : HasSum (fun i => ⟪Ψ, phase t (en i) • (U i).starProjection Φ⟫_ℂ)
      ⟪Ψ, evol U en t Φ⟫_ℂ := (hasSum_evol (en := en) hU t Φ).mapL (innerSL ℂ Ψ)
  have h2 : HasSum (fun i => ⟪Φ, phase (-t) (en i) • (U i).starProjection Ψ⟫_ℂ)
      ⟪Φ, evol U en (-t) Ψ⟫_ℂ := (hasSum_evol (en := en) hU (-t) Ψ).mapL (innerSL ℂ Φ)
  have h3 := h1.star
  simp only [← starRingEnd_apply, inner_conj_symm] at h3
  refine h3.unique ?_
  convert h2 using 2 with i
  rw [inner_smul_left, inner_smul_right, conj_phase, Submodule.inner_starProjection_left_eq_right]

theorem inner_evol (hU : Ortho U) (t : ℝ) (Φ : G) {Ψ : G}
    (h : HasSum (fun i => (U i).starProjection Ψ) Ψ) :
    ⟪evol U en t Φ, evol U en t Ψ⟫_ℂ = ⟪Φ, Ψ⟫_ℂ := by
  rw [inner_evol_left hU, evol_evol hU, neg_add_cancel, evol_zero h]

/-- An operator that commutes with the projections commutes with the group. -/
theorem map_evol (hU : Ortho U) (T : G →L[ℂ] G)
    (hT : ∀ i Ψ, T ((U i).starProjection Ψ) = (U i).starProjection (T Ψ)) (t : ℝ) (Ψ : G) :
    T (evol U en t Ψ) = evol U en t (T Ψ) := by
  have h := (hasSum_evol (en := en) hU t Ψ).mapL T
  simp only [map_smul, hT] at h
  exact h.unique (hasSum_evol hU t _)

end Evol

end LandauDrag.Evo
