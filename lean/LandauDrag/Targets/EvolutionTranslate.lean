-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.EvolutionEmbed

@[expose] public section

/-!
# Translations and the Hamiltonian

Simultaneous translations of all particles map trial functions to trial functions and preserve
the form. So they commute with the projections onto the energy spaces.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- The configuration with all particles at `y`. -/
def diag (N : ℕ) (y : Torus L) : Config L N := fun _ => y

theorem measurePreserving_diag (y : Torus L) :
    MeasurePreserving (fun x : Config L N => x + diag N y)
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L)))
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) :=
  haveI : (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))).IsAddRightInvariant :=
    Measure.pi.isAddRightInvariant _
  measurePreserving_add_right _ _

theorem translate_coe (y : Torus L) (Ψ : H (L := L) N) :
    (translate y Ψ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => Ψ (x + diag N y) :=
  Lp.coeFn_compMeasurePreserving Ψ (measurePreserving_diag y)

theorem translate_translate (y z : Torus L) (Ψ : H (L := L) N) :
    translate y (translate z Ψ) = translate (y + z) Ψ := by
  ext1
  filter_upwards [translate_coe y (translate z Ψ), translate_coe (y + z) Ψ,
    (measurePreserving_diag y).quasiMeasurePreserving.ae (translate_coe z Ψ)] with x h1 h2 h3
  rw [h1, h2, h3, add_assoc]
  rfl

theorem translate_zero (Ψ : H (L := L) N) : translate 0 Ψ = Ψ := by
  ext1
  filter_upwards [translate_coe 0 Ψ] with x h1
  rw [h1]
  congr 1
  exact add_zero x

theorem inner_translate (y : Torus L) (Φ Ψ : H (L := L) N) :
    ⟪translate (-y) Φ, Ψ⟫_ℂ = ⟪Φ, translate y Ψ⟫_ℂ := by
  rw [← (translate y).inner_map_map, translate_translate, add_neg_cancel, translate_zero]

/-! ### Trial functions -/

omit [Fact (0 < L)] in
theorem surjective_toTorus : Function.Surjective (toTorus : (Fin 3 → ℝ) → Torus L) := fun y => by
  choose z hz using fun a => QuotientAddGroup.mk_surjective (y a)
  exact ⟨z, funext hz⟩

omit [Fact (0 < L)] in
theorem mem_allowed_diag (I : Interaction) (y : Torus L) (x : Config L N) :
    x + diag N y ∈ I.allowed N ↔ x ∈ I.allowed N := by
  cases I with
  | hardCore r =>
    simp only [Interaction.allowed, Set.mem_ofPred_eq, torusDist, Pi.add_apply, diag,
      add_sub_add_right_eq_sub]
  | potential u => exact Iff.rfl

theorem energyAt_diag (I : Interaction) (y : Torus L) (x : Config L N) :
    I.energyAt (x + diag N y) = I.energyAt x := by
  cases I with
  | hardCore r => rfl
  | potential u =>
    simp only [Interaction.energyAt, Pi.add_apply, diag, add_sub_add_right_eq_sub]

omit [Fact (0 < L)] in
theorem _root_.LandauDrag.IsTrial.shift {I : Interaction} {Φ : Config L N → ℂ}
    (h : IsTrial I Φ) (y : Torus L) :
    IsTrial I fun x => Φ (x + diag N y) where
  smooth := by
    obtain ⟨z, rfl⟩ := surjective_toTorus y
    have h1 : (fun w : Fin N → Fin 3 → ℝ => Φ (wrap w + diag N (toTorus z))) =
        (fun w => Φ (wrap w)) ∘ fun w => w + fun _ => z := by
      funext w
      simp only [Function.comp_apply]
      congr 1
    rw [h1]
    exact h.smooth.comp (contDiff_id.add contDiff_const)
  support := by
    have h1 : tsupport (fun x => Φ (x + diag N y)) ⊆ (fun x => x + diag N y) ⁻¹' tsupport Φ :=
      closure_minimal (fun x hx => subset_tsupport Φ hx)
        ((isClosed_tsupport Φ).preimage (continuous_id.add continuous_const))
    exact fun x hx => (mem_allowed_diag I y x).1 (h.support (h1 hx))
  symmetric := fun σ x => h.symmetric σ (x + diag N y)

omit [Fact (0 < L)] in
theorem pderiv_diag (Φ : Config L N → ℂ) (y : Torus L) (i : Fin N) (a : Fin 3) (x : Config L N) :
    pderiv (fun x => Φ (x + diag N y)) i a x = pderiv Φ i a (x + diag N y) := by
  unfold pderiv
  congr 1
  funext t
  rw [add_right_comm]

/-- Translation of the graph. -/
def graphShift (y : Torus L) (w : GraphSpace L N) : GraphSpace L N :=
  WithLp.toLp 2 fun j => translate y (w j)

theorem graphShift_apply (y : Torus L) (w : GraphSpace L N) (j : FormIndex N) :
    graphShift y w j = translate y (w j) := rfl

theorem _root_.LandauDrag.IsGraphOf.shift {I : Interaction} {Φ : Config L N → ℂ} {w : GraphSpace L N}
    (h : IsGraphOf I Φ w) (y : Torus L) :
    IsGraphOf I (fun x => Φ (x + diag N y)) (graphShift y w) := by
  have hq := (measurePreserving_diag (N := N) y).quasiMeasurePreserving
  refine ⟨?_, fun i a => ?_, ?_⟩
  · filter_upwards [translate_coe y (w .value), hq.ae h.1] with x h1 h2
    rw [graphShift_apply, h1, h2]
  · filter_upwards [translate_coe y (w (.grad i a)), hq.ae (h.2.1 i a)] with x h1 h2
    rw [graphShift_apply, h1, h2, pderiv_diag]
  · filter_upwards [translate_coe y (w .pot), hq.ae h.2.2] with x h1 h2
    rw [graphShift_apply, h1, h2, energyAt_diag]

theorem graphShift_mem {I : Interaction} (y : Torus L) {w : GraphSpace L N}
    (h : w ∈ formDomain L I N) : graphShift y w ∈ formDomain L I N := by
  obtain ⟨u, Φ, hu, hlim⟩ := exists_seq_of_mem h
  have h1 : Tendsto (fun n => graphShift y (u n)) atTop (𝓝 (graphShift y w)) := by
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun j => ?_)
    exact ((translate y).continuous.tendsto _).comp (tendsto_component hlim j)
  exact (isClosed_formDomain I).mem_of_tendsto h1 (Eventually.of_forall fun n =>
    mem_formDomain_of_graph ((hu n).1.shift y) ((hu n).2.shift y))

/-- Translation on the form domain. -/
def formShift (I : Interaction) (y : Torus L) (w : formDomain L I N) : formDomain L I N :=
  ⟨graphShift y w, graphShift_mem y w.2⟩

theorem inner_formShift (I : Interaction) (y : Torus L) (v w : formDomain L I N) :
    ⟪formShift I (-y) v, w⟫_ℂ = ⟪v, formShift I y w⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => inner_translate y _ _

/-- Translations commute with the projections onto the energy spaces. -/
theorem translate_proj (I : Interaction) (y : Torus L) (e : NNReal) (Ψ : H (L := L) N) :
    translate y ((energySpace L I N e).starProjection Ψ) =
      (energySpace L I N e).starProjection (translate y Ψ) := by
  have : ∀ e, CompleteSpace (level (embed L I N) (1 + groundEnergy L I N) e) := fun e =>
    inferInstanceAs (CompleteSpace (energySpace L I N e))
  exact map_level_proj (J := embed L I N) (c := 1 + groundEnergy L I N)
    (T := (translate y).toContinuousLinearMap) (T' := (translate (-y)).toContinuousLinearMap)
    (S := formShift I y) (S' := formShift I (-y)) (inner_translate y) (inner_formShift I y)
    (fun _ => rfl) (fun _ => rfl) e Ψ

instance borelSpace_config : BorelSpace (Config L N) := Pi.borelSpace

theorem continuous_translate (Ψ : H (L := L) N) : Continuous fun y : Torus L => translate y Ψ := by
  let g : Torus L → C(Config L N, Config L N) := fun y => ⟨fun x => x + diag N y, by fun_prop⟩
  have hg : Continuous g := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : Torus L × Config L N => p.2 + diag N p.1
    exact continuous_snd.add (continuous_pi fun _ => continuous_fst)
  exact Continuous.compMeasurePreservingLp (f := fun _ : Torus L => Ψ) (g := g) continuous_const hg
    (fun y => measurePreserving_diag y) ENNReal.ofNat_ne_top

end LandauDrag.Evo
