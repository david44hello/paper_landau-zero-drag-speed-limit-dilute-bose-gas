-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock
public import LandauDrag.GroundForm
public import LandauDrag.Targets.EvolutionJoint
public import LandauDrag.Targets.EvolutionField
public import LandauDrag.Targets.EvolutionDriven

@[expose] public section

/-!
# The dynamics at fixed volume

The expansion in eigenspaces of the Hamiltonian, the unitary group, the joint law of energy and
momentum, and the driven equation. The only analytic hypothesis is that the resolvent is compact.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace LandauDrag

open Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- The closure in `L²` of the form domain, the state space of the gas. -/
def physSpace (L : ℝ) [Fact (0 < L)] (I : Interaction) (N : ℕ) : Submodule ℂ (H (L := L) N) :=
  (LinearMap.range (embed L I N).toLinearMap).topologicalClosure

/-! ### Eigenspaces and the unitary group -/

/-- A ground vector is an eigenvector of `H` for the energy zero. -/
theorem ground_mem_energySpace {I : Interaction} {Ω : H (L := L) N} (h : IsGround I Ω) :
    Ω ∈ energySpace L I N 0 := by
  obtain ⟨hnorm, w, hw, rfl, hmin⟩ := h
  refine mem_level_zero (J := embed L I N) (w := ⟨w, hw⟩) (one_add_pos I) fun v => ?_
  rw [Submodule.coe_inner, inner_graph, ground_equation_complex hw hnorm hmin v.2,
    formEnergy_ground hw hnorm hmin, embed_apply, embed_apply, Complex.ofReal_add,
    Complex.ofReal_one, add_mul, one_mul]

theorem ground_mem_physSpace {I : Interaction} {Ω : H (L := L) N} (h : IsGround I Ω) :
    Ω ∈ physSpace L I N :=
  level_le (one_add_pos I) 0 (ground_mem_energySpace h)

/-- The projections onto the energy spaces resolve the identity on the state space. -/
theorem hasSum_energySpace {I : Interaction} (hc : IsCompactOperator (resolvent L I N))
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N) :
    HasSum (fun e : NNReal => (energySpace L I N e).starProjection Ψ) Ψ :=
  hasSum_energy hc hΨ

/-- The series that defines the evolution converges for every vector. -/
theorem hasSum_evolve (I : Interaction) (t : ℝ) (Ψ : H (L := L) N) :
    HasSum (fun e : NNReal => Complex.exp (-(t * e : ℝ) * Complex.I) •
      (energySpace L I N e).starProjection Ψ) (evolve I t Ψ) :=
  hasSum_evol (en :=fun e : NNReal => (e : ℝ)) (energy_ortho I) t Ψ

theorem evolve_add_vec (I : Interaction) (t : ℝ) (Φ Ψ : H (L := L) N) :
    evolve I t (Φ + Ψ) = evolve I t Φ + evolve I t Ψ :=
  evol_add (en :=fun e : NNReal => (e : ℝ)) (energy_ortho I) t Φ Ψ

theorem evolve_smul (I : Interaction) (t : ℝ) (c : ℂ) (Ψ : H (L := L) N) :
    evolve I t (c • Ψ) = c • evolve I t Ψ :=
  evol_smul (en :=fun e : NNReal => (e : ℝ)) (energy_ortho I) t c Ψ

theorem evolve_evolve (I : Interaction) (s t : ℝ) (Ψ : H (L := L) N) :
    evolve I s (evolve I t Ψ) = evolve I (s + t) Ψ :=
  evol_evol (en :=fun e : NNReal => (e : ℝ)) (energy_ortho I) s t Ψ

theorem norm_evolve_le (I : Interaction) (t : ℝ) (Ψ : H (L := L) N) : ‖evolve I t Ψ‖ ≤ ‖Ψ‖ :=
  norm_evol_le (en :=fun e : NNReal => (e : ℝ)) (energy_ortho I) t Ψ

theorem continuous_evolve (I : Interaction) (Ψ : H (L := L) N) :
    Continuous fun t => evolve I t Ψ :=
  continuous_evol (en :=fun e : NNReal => (e : ℝ)) (energy_ortho I) Ψ

/-- The evolution maps every vector into the state space. -/
theorem evolve_mem_phys (I : Interaction) (t : ℝ) (Ψ : H (L := L) N) :
    evolve I t Ψ ∈ physSpace L I N :=
  evol_mem (en :=fun e : NNReal => (e : ℝ)) (energy_ortho I)
    (Submodule.isClosed_topologicalClosure _) (level_le (one_add_pos I)) t Ψ

theorem evolve_mem {I : Interaction} (t : ℝ) {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N) :
    evolve I t Ψ ∈ physSpace L I N :=
  have _ := hΨ
  evolve_mem_phys I t Ψ

theorem evolve_zero {I : Interaction} (hc : IsCompactOperator (resolvent L I N))
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N) : evolve I 0 Ψ = Ψ :=
  evol_zero (en :=fun e : NNReal => (e : ℝ)) (hasSum_energy hc hΨ)

theorem inner_evolve {I : Interaction} (hc : IsCompactOperator (resolvent L I N)) (t : ℝ)
    {Φ Ψ : H (L := L) N} (hΦ : Φ ∈ physSpace L I N) (hΨ : Ψ ∈ physSpace L I N) :
    ⟪evolve I t Φ, evolve I t Ψ⟫_ℂ = ⟪Φ, Ψ⟫_ℂ :=
  have _ := hΦ
  inner_evol (en :=fun e : NNReal => (e : ℝ)) (energy_ortho I) t Φ (hasSum_energy hc hΨ)

/-- The adjoint of the evolution is the evolution backwards in time. -/
theorem inner_evolve_left (I : Interaction) (t : ℝ) (Φ Ψ : H (L := L) N) :
    ⟪evolve I t Φ, Ψ⟫_ℂ = ⟪Φ, evolve I (-t) Ψ⟫_ℂ :=
  inner_evol_left (en :=fun e : NNReal => (e : ℝ)) (energy_ortho I) t Φ Ψ

theorem evolve_ground {I : Interaction} {Ω : H (L := L) N} (h : IsGround I Ω) (t : ℝ) :
    evolve I t Ω = Ω := by
  have h1 : evolve I t Ω = phase t ((0 : NNReal) : ℝ) • Ω :=
    evol_of_mem (en :=fun e : NNReal => (e : ℝ)) (energy_ortho I) t (ground_mem_energySpace h)
  rw [h1, phase, NNReal.coe_zero, mul_zero, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, one_smul]

/-- The energy form in the eigenspaces. -/
theorem formEnergy_eq_tsum {I : Interaction} (hc : IsCompactOperator (resolvent L I N))
    {w : GraphSpace L N} (hw : w ∈ formDomain L I N) :
    HasSum (fun e : NNReal => (e : ℝ) * ‖(energySpace L I N e).starProjection (w .value)‖ ^ 2)
      (formEnergy w - groundEnergy L I N * ‖w .value‖ ^ 2) := by
  have : ∀ e, CompleteSpace (level (embed L I N) (1 + groundEnergy L I N) e) := fun e =>
    inferInstanceAs (CompleteSpace (energySpace L I N e))
  have hs : HasSum (fun e : NNReal => (energySpace L I N e).starProjection (w .value))
      (w .value) := hasSum_energy hc (mem_ranClosure (J := embed L I N) ⟨w, hw⟩)
  have h1 : HasSum (fun e : NNReal => (1 + groundEnergy L I N + e) *
      ‖(energySpace L I N e).starProjection (w .value)‖ ^ 2) (‖w‖ ^ 2) :=
    hasSum_norm_level (J := embed L I N) (v := ⟨w, hw⟩) (one_add_pos I) (embed_injective I) hs
  have h2 := (ortho_hasSum_norm (proj_ortho (energy_ortho I) (w .value)) hs).mul_left
    (1 + groundEnergy L I N)
  have h3 := h1.sub h2
  rw [norm_graph] at h3
  convert h3 using 1
  · funext e; ring
  · ring

/-- A vector of finite energy lies in the form domain. -/
theorem mem_formDomain_of_summable {I : Interaction} (hc : IsCompactOperator (resolvent L I N))
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N)
    (hs : Summable fun e : NNReal => (e : ℝ) * ‖(energySpace L I N e).starProjection Ψ‖ ^ 2) :
    ∃ w ∈ formDomain L I N, w .value = Ψ := by
  have : ∀ e, CompleteSpace (level (embed L I N) (1 + groundEnergy L I N) e) := fun e =>
    inferInstanceAs (CompleteSpace (energySpace L I N e))
  have h1 : Summable fun e : NNReal => (1 + groundEnergy L I N + e) *
      ‖(energySpace L I N e).starProjection Ψ‖ ^ 2 := by
    refine (((summable_norm_proj (energy_ortho I) Ψ).mul_left
      (1 + groundEnergy L I N)).add hs).congr fun e => ?_
    ring
  obtain ⟨v, hv⟩ := exists_lift (J := embed L I N) (one_add_pos I) (hasSum_energy hc hΨ) h1
  exact ⟨v, v.2, hv⟩

/-! ### Translations and the joint law -/

theorem translate_evolve (I : Interaction) (y : Torus L) (t : ℝ) (Ψ : H (L := L) N) :
    translate y (evolve I t Ψ) = evolve I t (translate y Ψ) :=
  map_evol (en :=fun e : NNReal => (e : ℝ)) (energy_ortho I)
    (translate y).toContinuousLinearMap (fun e Φ => translate_proj I y e Φ) t Ψ

/-- The evolution as a continuous linear map. -/
def flow (I : Interaction) (t : ℝ) : H (L := L) N →L[ℂ] H (L := L) N :=
  evolL (energy_ortho I) (fun e : NNReal => (e : ℝ)) t

theorem flow_apply (I : Interaction) (t : ℝ) (Ψ : H (L := L) N) : flow I t Ψ = evolve I t Ψ := rfl

/-- Evolution and translation in a joint eigenspace. -/
theorem evolve_translate_joint (I : Interaction) (s : ℝ) (y : Fin 3 → ℝ)
    (p : NNReal × (Fin 3 → ℤ)) {Φ : H (L := L) N} (hΦ : Φ ∈ jointSpace L I N p) :
    evolve I (-s) (translate (toTorus y) Φ) =
      Complex.exp ((s * p.1 + ∑ b, y b * momentum L p.2 b : ℝ) * Complex.I) • Φ := by
  have h1 : evolve I (-s) Φ = phase (-s) (p.1 : ℝ) • Φ :=
    evol_of_mem (en :=fun e : NNReal => (e : ℝ)) (energy_ortho I) (-s) hΦ.1
  rw [mem_momentumSpace.1 hΦ.2 y, evolve_smul, h1, smul_smul, phase, ← Complex.exp_add]
  congr 2
  simp_rw [mul_comm (y _)]
  push_cast
  ring

/-- The characteristic function as a sum over the joint eigenspaces. -/
theorem hasSum_characteristic {I : Interaction} (hc : IsCompactOperator (resolvent L I N))
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N) (s : ℝ) (y : Fin 3 → ℝ) :
    HasSum (fun p : NNReal × (Fin 3 → ℤ) => ‖(jointSpace L I N p).starProjection Ψ‖ ^ 2 •
      Complex.exp ((s * p.1 + ∑ b, y b * momentum L p.2 b : ℝ) * Complex.I))
      ⟪Ψ, evolve I (-s) (translate (toTorus y) Ψ)⟫_ℂ := by
  have h1 := ((hasSum_joint hc hΨ).mapL
    ((flow I (-s)).comp (translate (toTorus y)).toContinuousLinearMap)).mapL (innerSL ℂ Ψ)
  refine h1.congr_fun fun p => ?_
  change _ = ⟪Ψ, evolve I (-s) (translate (toTorus y) ((jointSpace L I N p).starProjection Ψ))⟫_ℂ
  rw [evolve_translate_joint I s y p (Submodule.starProjection_apply_mem _ _), inner_smul_right,
    ← inner_conj_symm, inner_proj_self, ← Complex.ofReal_pow, Complex.conj_ofReal,
    Complex.real_smul, mul_comm]

/-- The characteristic function of the joint law of energy and momentum. -/
theorem integral_exp_jointLaw {I : Interaction} (hc : IsCompactOperator (resolvent L I N))
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N) (s : ℝ) (y : Fin 3 → ℝ) :
    ∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I) ∂jointLaw I Ψ =
      ⟪Ψ, evolve I (-s) (translate (toTorus y) Ψ)⟫_ℂ := by
  have hg : Continuous fun q : ℝ × (Fin 3 → ℝ) =>
      Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I) := by fun_prop
  have h1 := hasSum_integral_point (x := fun p : NNReal × (Fin 3 → ℤ) =>
      ((p.1 : ℝ), momentum L p.2))
    (c := fun p => ‖(jointSpace L I N p).starProjection Ψ‖ₑ ^ 2) hg.stronglyMeasurable
    (fun p => ENNReal.pow_ne_top enorm_ne_top) (by
      simp_rw [enorm_sq_toReal, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (hasSum_norm_joint hc hΨ).summable)
  simp_rw [enorm_sq_toReal] at h1
  rw [jointLaw_eq]
  exact h1.unique (hasSum_characteristic hc hΨ s y)

theorem jointLaw_univ {I : Interaction} (hc : IsCompactOperator (resolvent L I N))
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N) :
    jointLaw I Ψ Set.univ = ‖Ψ‖ₑ ^ 2 := by
  have h1 := hasSum_norm_joint hc hΨ
  have h2 : ∀ v : H (L := L) N, ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := fun v => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [jointLaw_eq, Measure.sum_apply _ MeasurableSet.univ, h2 Ψ, ← h1.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun p => sq_nonneg _) h1.summable]
  refine tsum_congr fun p => ?_
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, h2]

/-- The first energy moment of the joint law is the energy above the ground energy. -/
theorem integral_fst_jointLaw {I : Interaction} (hc : IsCompactOperator (resolvent L I N))
    {w : GraphSpace L N} (hw : w ∈ formDomain L I N) :
    Integrable Prod.fst (jointLaw I (w .value)) ∧
      ∫ q, q.1 ∂jointLaw I (w .value) =
        formEnergy w - groundEnergy L I N * ‖w .value‖ ^ 2 := by
  have h1 := hasSum_energy_joint I (w .value) (formEnergy_eq_tsum hc hw)
  have hg : StronglyMeasurable (Prod.fst : ℝ × (Fin 3 → ℝ) → ℝ) :=
    continuous_fst.stronglyMeasurable
  have hfin : ∀ p : NNReal × (Fin 3 → ℤ),
      ‖(jointSpace L I N p).starProjection (w .value)‖ₑ ^ 2 ≠ ⊤ := fun p =>
    ENNReal.pow_ne_top enorm_ne_top
  have h2 : Summable fun p : NNReal × (Fin 3 → ℤ) =>
      (‖(jointSpace L I N p).starProjection (w .value)‖ₑ ^ 2).toReal *
        ‖Prod.fst ((p.1 : ℝ), momentum L p.2)‖ := by
    simp_rw [enorm_sq_toReal, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact h1.summable
  rw [jointLaw_eq]
  refine ⟨integrable_sum_point hg hfin h2, ?_⟩
  have h3 := hasSum_integral_point hg hfin h2
  simp_rw [enorm_sq_toReal, smul_eq_mul] at h3
  exact h3.unique h1

/-! ### The density field and the driven equation -/

theorem continuous_periodize {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    Continuous (periodize f : Torus L → ℝ) :=
  continuous_periodize' hf

theorem contDiff_periodize {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ContDiff ℝ ∞ fun y : Fin 3 → ℝ => periodize (L := L) f (toTorus y) :=
  contDiff_periodize' hf

theorem fieldOp_coe (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Ψ : H (L := L) N) :
    (fieldOp D f Ψ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => (field D f x : ℂ) * Ψ x :=
  mulVec_coe (fieldC D hf).continuous Ψ

theorem weyl_coe (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Ψ : H (L := L) N) :
    (weyl D f Ψ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => Complex.exp (field D f x * Complex.I) * Ψ x :=
  mulVec_coe (weylC D hf).continuous Ψ

theorem norm_weyl (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Ψ : H (L := L) N) :
    ‖weyl D f Ψ‖ = ‖Ψ‖ := by
  have h : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ‖weyl D f Ψ x‖ = ‖Ψ x‖ := by
    filter_upwards [weyl_coe D hf Ψ] with x hx
    rw [hx, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun x hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun x hx => hx.ge))

theorem fieldOp_mem {I : Interaction} (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N) : fieldOp D f Ψ ∈ physSpace L I N :=
  fieldC_mem D hf hΨ

theorem weyl_mem {I : Interaction} (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N) : weyl D f Ψ ∈ physSpace L I N :=
  weylC_mem D hf hΨ

theorem isFlow_flow (I : Interaction) : IsFlow (flow (L := L) (N := N) I) where
  add := evolve_evolve I
  le := norm_evolve_le I
  cont := continuous_evolve I

/-- The driven equation in the abstract form. -/
theorem isDriven_iff {I : Interaction} (D : ℝ) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ}
    (hT : 0 ≤ T) {Ψ : H (L := L) N} {F : ℝ → H (L := L) N} :
    IsDriven I D f T Ψ F ↔ Solves (flow I) (driveOp N D hf hT) T Ψ F := by
  refine and_congr_right fun _ => forall₂_congr fun t ht => ?_
  have h : ∫ s in (0 : ℝ)..t, evolve I (t - s) (fieldOp D (f s) (F s)) =
      ∫ s in (0 : ℝ)..t, flow I (t - s) (driveOp N D hf hT s (F s)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    rw [driveOp_apply D hf hT ⟨hs.1, hs.2.trans ht.2⟩, flow_apply]
  rw [h]
  exact Iff.rfl

/-- The driven equation has a solution. -/
theorem exists_driven {I : Interaction} (hc : IsCompactOperator (resolvent L I N)) (D : ℝ)
    {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {Ψ : H (L := L) N}
    (hΨ : Ψ ∈ physSpace L I N) : ∃ F, IsDriven I D f T Ψ F := by
  have _ := hc
  have _ := hΨ
  obtain ⟨M, hM⟩ := exists_bound_driveOp (L := L) (N := N) D hf hT
  obtain ⟨F, hF⟩ := exists_solves (isFlow_flow I) (continuous_driveOp D hf hT) hM hT Ψ
  exact ⟨F, (isDriven_iff D hf hT).2 hF⟩

/-- The driven equation has only one solution. -/
theorem driven_unique {I : Interaction} (D : ℝ) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f)
    {T : ℝ} {Ψ : H (L := L) N} {F G : ℝ → H (L := L) N} (hF : IsDriven I D f T Ψ F)
    (hG : IsDriven I D f T Ψ G) : Set.EqOn F G (Set.Icc 0 T) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨M, hM⟩ := exists_bound_driveOp (L := L) (N := N) D hf hT
  exact solves_unique (isFlow_flow I) (continuous_driveOp D hf hT) hM
    ((isDriven_iff D hf hT).1 hF) ((isDriven_iff D hf hT).1 hG) ht

instance (I : Interaction) : CompleteSpace (physSpace L I N) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The projection onto the orthogonal complement of the state space. -/
def physCompl (L : ℝ) [Fact (0 < L)] (I : Interaction) (N : ℕ) : H (L := L) N →L[ℂ] H (L := L) N :=
  ContinuousLinearMap.id ℂ _ - (physSpace L I N).starProjection

theorem physCompl_apply (I : Interaction) (Ψ : H (L := L) N) :
    physCompl L I N Ψ = Ψ - (physSpace L I N).starProjection Ψ := rfl

theorem physCompl_eq_zero {I : Interaction} {Ψ : H (L := L) N} :
    physCompl L I N Ψ = 0 ↔ Ψ ∈ physSpace L I N := by
  rw [physCompl_apply, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

theorem physCompl_flow (I : Interaction) (t : ℝ) (Ψ : H (L := L) N) :
    physCompl L I N (flow I t Ψ) = flow I t (physCompl L I N Ψ) := by
  have h := map_proj_of_invariant (K := physSpace L I N) (T := flow I t) (T' := flow I (-t))
    (fun x y => by rw [flow_apply, inner_evolve_left, neg_neg]; rfl)
    (fun x _ => evolve_mem_phys I t x) (fun x _ => evolve_mem_phys I (-t) x) Ψ
  rw [physCompl_apply, physCompl_apply, map_sub, h]

theorem driveOp_symm (D : ℝ) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T)
    (t : ℝ) (Φ Ψ : H (L := L) N) :
    ⟪driveOp N D hf hT t Φ, Ψ⟫_ℂ = ⟪Φ, driveOp N D hf hT t Ψ⟫_ℂ :=
  inner_mulL (fun _ => Complex.conj_ofReal _) Φ Ψ

theorem driveOp_mem {I : Interaction} (D : ℝ) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ}
    (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N) :
    driveOp N D hf hT t Ψ ∈ physSpace L I N := by
  rw [driveOp_apply D hf hT ht]
  exact fieldOp_mem D (hf.isTest ht) hΨ

theorem physCompl_driveOp (I : Interaction) (D : ℝ) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (Ψ : H (L := L) N) :
    physCompl L I N (driveOp N D hf hT t Ψ) = driveOp N D hf hT t (physCompl L I N Ψ) := by
  have h := map_proj_of_invariant (K := physSpace L I N) (T := driveOp N D hf hT t)
    (T' := driveOp N D hf hT t) (driveOp_symm D hf hT t) (fun x hx => driveOp_mem D hf hT ht hx)
    (fun x hx => driveOp_mem D hf hT ht hx) Ψ
  rw [physCompl_apply, physCompl_apply, map_sub, h]

theorem driven_mem {I : Interaction} (D : ℝ) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f)
    {T : ℝ} {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N) {F : ℝ → H (L := L) N}
    (hF : IsDriven I D f T Ψ F) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : F t ∈ physSpace L I N := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨M, hM⟩ := exists_bound_driveOp (L := L) (N := N) D hf hT
  exact physCompl_eq_zero.1 (((isDriven_iff D hf hT).1 hF).ker (isFlow_flow I)
    (continuous_driveOp D hf hT) hM (physCompl L I N) (physCompl_flow I)
    (fun s hs => physCompl_driveOp I D hf hT hs) (physCompl_eq_zero.2 hΨ) ht)

/-- The driven evolution preserves the norm. -/
theorem driven_norm {I : Interaction} (hc : IsCompactOperator (resolvent L I N)) (D : ℝ)
    {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} {Ψ : H (L := L) N}
    (hΨ : Ψ ∈ physSpace L I N) {F : ℝ → H (L := L) N} (hF : IsDriven I D f T Ψ F)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ‖F t‖ = ‖Ψ‖ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  refine ((isDriven_iff D hf hT).1 hF).norm (isFlow_flow I) (continuous_driveOp D hf hT)
    (inner_evolve_left I) (physCompl L I N)
    (fun s x => physCompl_eq_zero.2 (evolve_mem_phys I s x)) (fun s x hx => ?_)
    (fun s _ => driveOp_symm D hf hT s) (physCompl_eq_zero.2 hΨ) ht
  have hx' := physCompl_eq_zero.1 hx
  have h1 := inner_evolve hc s hx' hx'
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖evolve I s x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

end LandauDrag
