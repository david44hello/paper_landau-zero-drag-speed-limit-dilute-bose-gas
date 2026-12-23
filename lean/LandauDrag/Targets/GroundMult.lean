-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.EvolutionField
public import LandauDrag.Targets.FreeTensor

@[expose] public section

/-!
# Bounded symmetric multipliers on the state space

Smooth functions on the configuration torus are dense in `L²`. So multiplication by a bounded
measurable symmetric function is a limit of multiplications by smooth symmetric functions on trial
functions, and it maps the closure of the form domain into itself.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.Ground

open Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-! ### Bounded measurable multipliers -/

theorem mulVec_memLp' {g : Config L N → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C)
    (Ψ : H (L := L) N) :
    MemLp (fun x => g x * Ψ x) 2 (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
  refine (Lp.memLp Ψ).of_le_mul (c := C)
    (hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable Ψ)) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem mulVec_coe' {g : Config L N → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C)
    (Ψ : H (L := L) N) :
    (mulVec g Ψ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume] fun x => g x * Ψ x := by
  rw [mulVec, toL2, dite_eq_left (mulVec_memLp' hg hC Ψ)]
  exact (mulVec_memLp' hg hC Ψ).coeFn_toLp

/-- Multiplication by a bounded measurable function as a bounded operator. -/
def mulB (g : Config L N → ℂ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    H (L := L) N →L[ℂ] H (L := L) N :=
  LinearMap.mkContinuous
    { toFun := mulVec g
      map_add' := fun F G => by
        ext1
        filter_upwards [mulVec_coe' hg hC (F + G), mulVec_coe' hg hC F,
          mulVec_coe' hg hC G, Lp.coeFn_add F G, Lp.coeFn_add (mulVec g F) (mulVec g G)]
          with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c F => by
        ext1
        filter_upwards [mulVec_coe' hg hC (c • F), mulVec_coe' hg hC F,
          Lp.coeFn_smul c F, Lp.coeFn_smul c (mulVec g F)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring } C fun F => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [mulVec_coe' hg hC F] with x h1
    change ‖mulVec g F x‖ ≤ _
    rw [h1, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem mulB_apply {g : Config L N → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C)
    (Ψ : H (L := L) N) : mulB g hg C hC Ψ = mulVec g Ψ := rfl

/-! ### Smooth functions are dense -/

/-- The smooth functions on the configuration torus. -/
def smoothAlg (L : ℝ) (N : ℕ) : StarSubalgebra ℂ C(Config L N, ℂ) where
  carrier := {g | ContDiff ℝ ∞ fun y => g (wrap y)}
  mul_mem' := fun hf hg => by
    rw [Set.mem_ofPred_eq] at hf hg ⊢; exact ContDiff.mul hf hg
  add_mem' := fun hf hg => by
    rw [Set.mem_ofPred_eq] at hf hg ⊢; exact ContDiff.add hf hg
  algebraMap_mem' := fun c => by
    rw [Set.mem_ofPred_eq]; exact contDiff_const (c := c)
  star_mem' := fun hf => by
    rw [Set.mem_ofPred_eq] at hf ⊢; exact Complex.conjCLE.contDiff.comp hf

omit [Fact (0 < L)] in
theorem mem_smoothAlg {g : C(Config L N, ℂ)} :
    g ∈ smoothAlg L N ↔ ContDiff ℝ ∞ fun y => g (wrap y) := Iff.rfl

/-- The character of one coordinate. -/
def coordChar (L : ℝ) {N : ℕ} (i : Fin N) (a : Fin 3) : C(Config L N, ℂ) :=
  ⟨fun x => _root_.fourier 1 (x i a), (_root_.fourier 1).continuous.comp
    ((continuous_apply a).comp (continuous_apply i))⟩

omit [Fact (0 < L)] in
theorem coordChar_mem (i : Fin N) (a : Fin 3) : coordChar L i a ∈ smoothAlg L N := by
  rw [mem_smoothAlg]
  have h1 : (fun y : Fin N → Fin 3 → ℝ => coordChar L i a (wrap y)) =
      fun y => Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * (y i a : ℝ) / L) :=
    funext fun y => fourier_coe_apply
  rw [h1]
  have h2 : ContDiff ℝ ∞ fun y : Fin N → Fin 3 → ℝ => ((y i a : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  exact ((contDiff_const.mul h2).div_const _).cexp

theorem smoothAlg_dense : (smoothAlg L N).topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hi
  refine ⟨coordChar L i a, ⟨coordChar L i a, coordChar_mem i a, rfl⟩, fun h => ha ?_⟩
  have h1 : (_root_.fourier 1 (x i a) : ℂ) = _root_.fourier 1 (y i a) := h
  rw [_root_.fourier_one, _root_.fourier_one] at h1
  exact AddCircle.injective_toCircle (Fact.out : 0 < L).ne' (Circle.coe_injective h1)

/-- A closed set of `L²` that contains the smooth functions contains everything. -/
theorem mem_of_smooth {A : Set (H (L := L) N)} (hA : IsClosed A)
    (h : ∀ g ∈ smoothAlg L N, ContinuousMap.toLp 2
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) ℂ g ∈ A) (F : H (L := L) N) :
    F ∈ A := by
  set J := ContinuousMap.toLp (E := ℂ) 2
    (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) ℂ with hJ
  have h1 : ∀ g : C(Config L N, ℂ), J g ∈ A := fun g => by
    have h2 : g ∈ (smoothAlg L N).topologicalClosure := by rw [smoothAlg_dense]; trivial
    have h3 : closure (smoothAlg L N : Set C(Config L N, ℂ)) ⊆ J ⁻¹' A :=
      closure_minimal h (hA.preimage J.continuous)
    exact h3 h2
  have h4 : DenseRange J := ContinuousMap.toLp_denseRange ℂ _ ℂ ENNReal.ofNat_ne_top
  have h5 : closure (Set.range J) ⊆ A := closure_minimal (Set.range_subset_iff.2 h1) hA
  exact h5 (h4 F)

/-! ### Symmetrisation -/

/-- The average of a function over all relabellings. -/
def symAvg (g : C(Config L N, ℂ)) : C(Config L N, ℂ) :=
  ((N.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin N),
    g.comp ⟨fun x i => x (σ i), continuous_pi fun i => continuous_apply (σ i)⟩

omit [Fact (0 < L)] in
theorem symAvg_apply (g : C(Config L N, ℂ)) (x : Config L N) :
    symAvg g x = (N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), g fun i => x (σ i) := by
  rw [symAvg, ContinuousMap.smul_apply, ContinuousMap.sum_apply]
  rfl

omit [Fact (0 < L)] in
theorem symAvg_symm (g : C(Config L N, ℂ)) (τ : Equiv.Perm (Fin N)) (x : Config L N) :
    symAvg g (fun i => x (τ i)) = symAvg g x := by
  rw [symAvg_apply, symAvg_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl

omit [Fact (0 < L)] in
theorem symAvg_smooth {g : C(Config L N, ℂ)} (hg : g ∈ smoothAlg L N) :
    ContDiff ℝ ∞ fun y => symAvg g (wrap y) := by
  have h1 : (fun y : Fin N → Fin 3 → ℝ => symAvg g (wrap y)) = fun y =>
      (N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), g (wrap fun i => y (σ i)) :=
    funext fun y => symAvg_apply g _
  rw [h1]
  refine contDiff_const.mul (ContDiff.sum fun σ _ => ?_)
  have h2 : ContDiff ℝ ∞ fun (y : Fin N → Fin 3 → ℝ) i => y (σ i) := by fun_prop
  exact (mem_smoothAlg.1 hg).comp h2

/-- Symmetrisation of a product with a symmetric function. -/
theorem symmetrize_mul {Φ : C(Config L N, ℂ)}
    (hΦ : ∀ (σ : Equiv.Perm (Fin N)) (x : Config L N), Φ (fun i => x (σ i)) = Φ x)
    (g : C(Config L N, ℂ)) {u : H (L := L) N}
    (hu : (u : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume] Φ) :
    symmetrize volume N (mulL Φ (ContinuousMap.toLp 2
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) ℂ g)) = mulL (symAvg g) u := by
  set F := mulL Φ (ContinuousMap.toLp 2
    (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) ℂ g) with hF
  have h1 : (F : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume] fun x => Φ x * g x := by
    filter_upwards [mulVec_coe Φ.continuous (ContinuousMap.toLp 2
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) ℂ g),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
        (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) g] with x a1 a2
    rw [hF, mulL_apply, a1, a2]
  rw [symmetrize, _root_.smul_apply, _root_.sum_apply]
  ext1
  have h2 : ∀ σ : Equiv.Perm (Fin N), (relabel volume N σ F : Config L N → ℂ)
      =ᵐ[Measure.pi fun _ : Fin N => volume] fun x => Φ x * g fun i => x (σ i) := fun σ => by
    filter_upwards [relabel_coe volume N σ F,
      (measurePreserving_relabel volume N σ).quasiMeasurePreserving.ae h1] with x a1 a2
    rw [a1, a2, hΦ]
  have h3 := Lp.coeFn_finsetSum (p := 2)
    (μ := Measure.pi fun _ : Fin N => (volume : Measure (Torus L)))
    Finset.univ fun σ : Equiv.Perm (Fin N) => relabel volume N σ F
  filter_upwards [Lp.coeFn_smul ((N.factorial : ℂ)⁻¹) (∑ σ : Equiv.Perm (Fin N),
    relabel volume N σ F), h3, ae_all_iff.2 h2, mulVec_coe (symAvg g).continuous u, hu]
    with x a1 a2 a3 a4 a5
  rw [a1, Pi.smul_apply, a2, Finset.sum_apply, mulL_apply, a4, a5, symAvg_apply, smul_eq_mul]
  simp_rw [a3]
  rw [← Finset.mul_sum]
  ring

/-! ### The state space -/

theorem relabel_of_trial {I : Interaction} {Φ : Config L N → ℂ} (h : IsTrial I Φ)
    {u : H (L := L) N} (hu : (u : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume] Φ) :
    IsBosonic volume u := fun σ => by
  ext1
  filter_upwards [relabel_coe volume N σ u, hu,
    (measurePreserving_relabel volume N σ).quasiMeasurePreserving.ae hu] with x a1 a2 a3
  rw [a1, a3, a2, h.symmetric]

/-- To show that a closed subspace contains the closure of the form domain it is enough to
consider trial functions. -/
theorem mem_of_trial {I : Interaction} {A : Set (H (L := L) N)} (hA : IsClosed A)
    (h : ∀ (Φ : Config L N → ℂ) (u : GraphSpace L N), IsTrial I Φ → IsGraphOf I Φ u →
      u .value ∈ A) {Ψ : H (L := L) N} (hΨ : Ψ ∈ ranClosure (embed L I N)) : Ψ ∈ A := by
  have h1 : (LinearMap.range (embed L I N).toLinearMap : Set (H (L := L) N)) ⊆ A := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, Φ, hu, hlim⟩ := exists_seq_of_mem v.2
    exact hA.mem_of_tendsto (tendsto_component hlim .value)
      (Eventually.of_forall fun n => h _ _ (hu n).1 (hu n).2)
  exact closure_minimal h1 hA hΨ

theorem isBosonic_of_ranClosure {I : Interaction} {Ψ : H (L := L) N}
    (h : Ψ ∈ ranClosure (embed L I N)) : IsBosonic volume Ψ := by
  have hA : IsClosed {F : H (L := L) N | IsBosonic volume F} := by
    have h1 : {F : H (L := L) N | IsBosonic volume F} =
        ⋂ σ : Equiv.Perm (Fin N), {F | relabel volume N σ F = F} := by
      ext F; simp [IsBosonic]
    rw [h1]
    exact isClosed_iInter fun σ => isClosed_eq (relabel volume N σ).continuous continuous_id
  exact mem_of_trial hA (fun Φ u hΦ hu => relabel_of_trial hΦ hu.1) h

/-- A bounded measurable multiplier that is symmetric almost everywhere maps the closure of the
form domain into itself. -/
theorem mulB_mem {I : Interaction} {g : Config L N → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) (hs : ∀ σ : Equiv.Perm (Fin N),
      ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
        g (fun i => x (σ i)) = g x)
    {Ψ : H (L := L) N} (h : Ψ ∈ ranClosure (embed L I N)) :
    mulB g hg C hC Ψ ∈ ranClosure (embed L I N) := by
  refine mem_of_trial (A := (mulB g hg C hC) ⁻¹' (ranClosure (embed L I N) : Set _))
    (isClosed_ranClosure.preimage (mulB g hg C hC).continuous) (fun Φ u hΦ hu => ?_) h
  let Φ' : C(Config L N, ℂ) := ⟨Φ, hΦ.continuous⟩
  -- the operator `F ↦ Sym (Φ F)`
  let A : H (L := L) N →L[ℂ] H (L := L) N := (symmetrize volume N).comp (mulL Φ')
  have h1 : ∀ F, A F ∈ ranClosure (embed L I N) := fun F => by
    refine mem_of_smooth (A := A ⁻¹' (ranClosure (embed L I N) : Set _))
      (isClosed_ranClosure.preimage A.continuous) (fun f hf => ?_) F
    change symmetrize volume N (mulL Φ' _) ∈ ranClosure (embed L I N)
    rw [symmetrize_mul (Φ := Φ') hΦ.symmetric f (u := u .value) hu.1]
    exact mulL_mem (symAvg_smooth hf) (symAvg_symm f)
      (mem_ranClosure (J := embed L I N) ⟨u, mem_formDomain_of_graph hΦ hu⟩)
  have hgL : MemLp g 2 (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) :=
    MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
  have h2 : A (hgL.toLp g) = mulB g hg C hC (u .value) := by
    have h3 : mulL Φ' (hgL.toLp g) = mulB g hg C hC (u .value) := by
      ext1
      filter_upwards [mulVec_coe Φ'.continuous (hgL.toLp g), hgL.coeFn_toLp,
        mulVec_coe' hg hC (u .value), hu.1] with x a1 a2 a3 a4
      rw [mulL_apply, mulB_apply, a1, a2, a3, a4]
      exact mul_comm _ _
    change symmetrize volume N (mulL Φ' (hgL.toLp g)) = _
    rw [h3]
    refine FreeTensor.symmetrize_of_bosonic volume fun σ => ?_
    ext1
    have h4 := (measurePreserving_relabel (volume : Measure (Torus L)) N σ).quasiMeasurePreserving
    filter_upwards [relabel_coe volume N σ (mulB g hg C hC (u .value)),
      h4.ae (mulVec_coe' hg hC (u .value)), mulVec_coe' hg hC (u .value), hu.1, h4.ae hu.1, hs σ]
      with x a1 a2 a3 a4 a5 a6
    rw [a1, mulB_apply, a2, a3, a4, a5, a6, hΦ.symmetric]
  change mulB g hg C hC (u .value) ∈ ranClosure (embed L I N)
  rw [← h2]
  exact h1 _

end LandauDrag.Ground
