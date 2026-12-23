-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Part1
public import LandauDrag.Targets.Driven
public import LandauDrag.Targets.LinearLift

@[expose] public section

/-!
# The driven state and the phase of the ground vector

The solution from `θ Ψ` is `θ` times the solution from the nonnegative ground vector `Ψ`. Both the
Hamiltonian and the drive leave the closed subspace of the occupied vectors invariant, and on that
subspace the multiplication by `θ` commutes with them.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Part2Proof

open Evo Part1Proof

variable {K : ℝ} [Fact (0 < K)] {N : ℕ} {J : Interaction}

/-- The occupied vectors as a subspace. -/
def occSub (J : Interaction) (Ψ : H (L := K) N) : Submodule ℂ (H (L := K) N) where
  carrier := occupied J Ψ
  add_mem' := fun {Φ Φ'} h h' => by
    refine ⟨Submodule.add_mem _ h.1 h'.1, ?_⟩
    filter_upwards [Lp.coeFn_add Φ Φ', h.2, h'.2] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2 h4, h3 h4, add_zero]
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin N => (volume : Measure (Torus K)))]
      with x h1 _
    rw [h1]; rfl
  smul_mem' := fun r Φ h => by
    refine ⟨Submodule.smul_mem _ _ h.1, ?_⟩
    filter_upwards [Lp.coeFn_smul r Φ, h.2] with x h1 h2 h4
    rw [h1, Pi.smul_apply, h2 h4, smul_zero]

theorem mem_occSub {Ψ Φ : H (L := K) N} : Φ ∈ occSub J Ψ ↔ Φ ∈ occupied J Ψ := Iff.rfl

theorem isClosed_occSub (Ψ : H (L := K) N) : IsClosed (occSub J Ψ : Set (H (L := K) N)) := by
  have hm : MeasurableSet {x : Config K N | Ψ x = 0} :=
    (Lp.stronglyMeasurable Ψ).measurable (measurableSet_singleton 0)
  have e : (occSub J Ψ : Set (H (L := K) N)) =
      (physSpace K J N : Set (H (L := K) N)) ∩ {Φ | cut {x | Ψ x = 0} hm Φ = 0} := by
    ext Φ
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      ext1
      filter_upwards [cut_coe _ hm Φ, h,
        Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin N => (volume : Measure (Torus K)))] with x h1 h2 h3
      rw [h1, h3]
      by_cases hx : x ∈ {x : Config K N | Ψ x = 0}
      · rw [Set.indicator_of_mem hx, h2 hx]; rfl
      · rw [Set.indicator_of_notMem hx]; rfl
    · intro h
      have h' : cut {x | Ψ x = 0} hm Φ = 0 := h
      have h0 := cut_coe _ hm Φ
      rw [h'] at h0
      filter_upwards [h0, Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin N => (volume : Measure (Torus K)))]
        with x h1 h2 h3
      rw [h2, Set.indicator_of_mem (by exact h3)] at h1
      exact h1.symm
  rw [e]
  exact (Submodule.isClosed_topologicalClosure _).inter
    (isClosed_eq (cut {x | Ψ x = 0} hm).continuous continuous_const)

instance (Ψ : H (L := K) N) : CompleteSpace (occSub J Ψ) :=
  (isClosed_occSub Ψ).completeSpace_coe

/-- **The phase of the driven state.** -/
theorem driven_phase (D : ℝ) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T)
    {Ψ : H (L := K) N} (hΨ : IsGround J Ψ) {θ : Config K N → ℂ} (hθ : Measurable θ)
    (hθ1 : ∀ x, ‖θ x‖ = 1)
    (hcomm : ∀ Φ ∈ occupied J Ψ, mulVec θ Φ ∈ occupied J Ψ ∧
      (∀ t, evolve J t Φ ∈ occupied J Ψ ∧ evolve J t (mulVec θ Φ) = mulVec θ (evolve J t Φ)) ∧
      ∀ y, translate y Φ ∈ occupied J Ψ ∧ translate y (mulVec θ Φ) = mulVec θ (translate y Φ))
    {F F' : ℝ → H (L := K) N} (hF : IsDriven J D f T (mulVec θ Ψ) F)
    (hF' : IsDriven J D f T Ψ F') {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    F' t ∈ occupied J Ψ ∧ F t = mulVec θ (F' t) := by
  have hUA := isFlow_flow (L := K) (N := N) J
  have hA := continuous_driveOp (L := K) (N := N) D hf hT
  set P := (occSub J Ψ).starProjection with hP
  have hPU : ∀ t x, P (flow J t x) = flow J t (P x) := fun t x =>
    (map_proj_of_invariant (T := flow J t) (T' := flow J (-t))
      (fun x y => by
        rw [flow_apply, flow_apply, inner_evolve_left, neg_neg])
      (fun x hx => ((hcomm x hx).2.1 t).1) (fun x hx => ((hcomm x hx).2.1 (-t)).1) x).symm
  have hocc : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ occSub J Ψ, driveOp N D hf hT s x ∈ occSub J Ψ :=
    fun s hs x hx => by
      rw [driveOp_apply D hf hT hs]
      exact fieldOp_occupied D (hf.isTest hs) hx
  have hPA : ∀ s ∈ Set.Icc 0 T, ∀ x, P (driveOp N D hf hT s x) = driveOp N D hf hT s (P x) :=
    fun s hs x => (map_proj_of_invariant (T := driveOp N D hf hT s) (T' := driveOp N D hf hT s)
      (driveOp_symm D hf hT s) (hocc s hs) (hocc s hs) x).symm
  have hPΨ : P Ψ = Ψ := Submodule.starProjection_eq_self_iff.2 (self_occupied hΨ)
  have hPm : ∀ x, P x ∈ occSub J Ψ := fun x => Submodule.starProjection_apply_mem _ _
  have hS := (isDriven_iff D hf hT).1 hF'
  -- the solution stays in the occupied vectors
  have h1 := hS.map hUA hA P hPU hPA
  rw [hPΨ] at h1
  have h2 := driven_unique D hf hF' ((isDriven_iff D hf hT).2 h1) ht
  have h3 : F' t ∈ occSub J Ψ := by
    have h4 := hPm (F' t)
    rwa [← show F' t = P (F' t) from h2] at h4
  -- the multiplication by the phase
  have hB : LinearAux.BM θ := ⟨hθ, 1, fun x => (hθ1 x).le⟩
  set M : H (L := K) N →L[ℂ] H (L := K) N := LinearAux.mulOp θ hB with hM
  have hMa : ∀ x, M x = mulVec θ x := fun x => LinearAux.mulOp_apply hB x
  have h5 := hS.map hUA hA (M ∘L P)
    (fun s x => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPU, hMa, hMa, flow_apply,
        flow_apply]
      exact ((hcomm _ (hPm x)).2.1 s).2.symm)
    (fun s hs x => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPA s hs, hMa, hMa,
        driveOp_apply D hf hT hs, driveOp_apply D hf hT hs]
      exact (fieldOp_phase hθ hθ1 D (hf.isTest hs) _).symm)
  rw [ContinuousLinearMap.comp_apply, hPΨ, hMa] at h5
  have h6 := driven_unique D hf hF ((isDriven_iff D hf hT).2 h5) ht
  refine ⟨h3, h6.trans ?_⟩
  change M (P (F' t)) = _
  rw [hMa, Submodule.starProjection_eq_self_iff.2 h3]

theorem norm_mulVec_phase {θ : Config K N → ℂ} (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (Φ : H (L := K) N) : ‖mulVec θ Φ‖ = ‖Φ‖ := by
  have h := inner_phase hθ hθ1 Φ Φ
  rw [← StaticProof.ofReal_norm_sq, ← StaticProof.ofReal_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (Complex.ofReal_injective h)

theorem weylSum_phase {θ : Config K N → ℂ} (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ = 1) (D : ℝ)
    {n : ℕ} (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j))
    (Φ : H (L := K) N) : weylSum D c w (mulVec θ Φ) = mulVec θ (weylSum D c w Φ) := by
  have hB : LinearAux.BM θ := ⟨hθ, 1, fun x => (hθ1 x).le⟩
  have hMa : ∀ x : H (L := K) N, LinearAux.mulOp θ hB x = mulVec θ x := fun x =>
    LinearAux.mulOp_apply hB x
  rw [← hMa (weylSum D c w Φ), weylSum, weylSum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hMa, weyl_phase hθ hθ1 D (hw j)]

/-- A property of the driven state that does not see the phase may be checked for nonnegative ground
vectors. -/
theorem driven_transfer {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T)
    {P : ∀ (K : ℝ) [Fact (0 < K)] (N : ℕ), Interaction → ℝ → H (L := K) N → H (L := K) N → Prop}
    (hpos : ∀ᶠ x : GasPoint in posLimit I a, ∀ F : ℝ → H (L := x.K) x.N,
      IsDriven x.J x.D f T x.Ω F → P x.K x.N x.J x.D x.Ω (F T))
    (htransfer : ∀ (K : ℝ) (_ : Fact (0 < K)) (N : ℕ) (J : Interaction) (D : ℝ)
      (Ψ Φ : H (L := K) N) (θ : Config K N → ℂ), Measurable θ → (∀ x, ‖θ x‖ = 1) →
      LandauDrag.jointLaw J (mulVec θ Φ) = LandauDrag.jointLaw J Φ → P K N J D Ψ Φ →
      P K N J D (mulVec θ Ψ) (mulVec θ Φ)) :
    GasEventually I a fun K _ N J D Ω => ∀ F, IsDriven J D f T Ω F → P K N J D Ω (F T) := by
  refine gasEventually_of_pos hI hg (P := fun K _ N J D Ω => ∀ F, IsDriven J D f T Ω F →
    P K N J D Ω (F T)) hpos ?_
  intro K hK N J D Ω Ψ _ hc _ hΨ hpair hP F hF
  obtain ⟨θ, hθ, hθ1, rfl, hcomm⟩ := id hpair
  obtain ⟨F', hF'⟩ := exists_driven hc D hf hT (ground_mem_physSpace hΨ.1)
  obtain ⟨h1, h2⟩ := driven_phase D hf hT hΨ.1 hθ hθ1 hcomm hF hF' (Set.right_mem_Icc.2 hT)
  rw [h2]
  exact htransfer K hK N J D Ψ (F' T) θ hθ hθ1 (hpair.jointLaw_eq hc hθ hθ1 hcomm h1) (hP F' hF')

end LandauDrag.Part2Proof
