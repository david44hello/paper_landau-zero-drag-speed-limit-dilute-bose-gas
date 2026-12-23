-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock
public import LandauDrag.L2

@[expose] public section

/-!
# Trial functions and their graphs
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace LandauDrag

variable {L : ℝ} {N : ℕ}

theorem isOpenQuotientMap_wrap :
    IsOpenQuotientMap (wrap : (Fin N → Fin 3 → ℝ) → Config L N) :=
  IsOpenQuotientMap.piMap fun _ => IsOpenQuotientMap.piMap fun _ =>
    QuotientAddGroup.isOpenQuotientMap_mk

theorem continuous_of_lift {Φ : Config L N → ℂ} (h : Continuous fun y => Φ (wrap y)) :
    Continuous Φ :=
  isOpenQuotientMap_wrap.isQuotientMap.continuous_iff.2 h

/-- The unit vector of the coordinate `a` of particle `i`. -/
def unitVec (i : Fin N) (a : Fin 3) : Fin N → Fin 3 → ℝ := Pi.single i (Pi.single a 1)

theorem wrap_add_single (y : Fin N → Fin 3 → ℝ) (i : Fin N) (a : Fin 3) (t : ℝ) :
    (wrap (y + t • unitVec i a) : Config L N) =
      wrap y + Pi.single i (Pi.single a (t : AddCircle L)) := by
  ext j b
  by_cases hj : j = i
  · subst hj
    by_cases hb : b = a
    · subst hb; simp [wrap, unitVec]
    · simp [wrap, unitVec, hb]
  · simp [wrap, unitVec, hj]

theorem hasDerivAt_shift {Φ : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => Φ (wrap y))
    (y : Fin N → Fin 3 → ℝ) (i : Fin N) (a : Fin 3) :
    HasDerivAt (fun t : ℝ => Φ (wrap y + Pi.single i (Pi.single a (t : AddCircle L))))
      (fderiv ℝ (fun y => Φ (wrap y)) y (unitVec i a)) 0 := by
  have hd : HasFDerivAt (fun y => Φ (wrap y)) (fderiv ℝ (fun y => Φ (wrap y)) y)
      (y + (0 : ℝ) • unitVec i a) := by
    rw [zero_smul, add_zero]
    exact (h.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => y + t • unitVec i a)
      (unitVec i a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (unitVec i a)).const_add y
  have := hd.comp_hasDerivAt (0 : ℝ) hline
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, wrap_add_single]

theorem pderiv_wrap {Φ : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => Φ (wrap y))
    (y : Fin N → Fin 3 → ℝ) (i : Fin N) (a : Fin 3) :
    pderiv Φ i a (wrap y) = fderiv ℝ (fun y => Φ (wrap y)) y (unitVec i a) :=
  (hasDerivAt_shift h y i a).deriv

theorem hasDerivAt_pderiv {Φ : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => Φ (wrap y))
    (x : Config L N) (i : Fin N) (a : Fin 3) :
    HasDerivAt (fun t : ℝ => Φ (x + Pi.single i (Pi.single a (t : AddCircle L))))
      (pderiv Φ i a x) 0 := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_wrap.surjective x
  rw [pderiv_wrap h]
  exact hasDerivAt_shift h y i a

theorem continuous_pderiv {Φ : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => Φ (wrap y))
    (i : Fin N) (a : Fin 3) : Continuous (pderiv Φ i a) := by
  refine continuous_of_lift ?_
  simp_rw [pderiv_wrap h]
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

theorem IsTrial.continuous {I : Interaction} {Φ : Config L N → ℂ} (h : IsTrial I Φ) :
    Continuous Φ := continuous_of_lift h.smooth.continuous

/-- A smooth function of two trial functions that vanishes at the origin is a trial function. -/
theorem IsTrial.comp₂ {I : Interaction} {Φ Ψ : Config L N → ℂ} (hΦ : IsTrial I Φ)
    (hΨ : IsTrial I Ψ) {T : ℂ × ℂ → ℂ} (hT : ContDiff ℝ ∞ T) (h0 : T 0 = 0) :
    IsTrial I fun x => T (Φ x, Ψ x) where
  smooth := hT.comp (hΦ.smooth.prodMk hΨ.smooth)
  support := by
    have h : tsupport (fun x => T (Φ x, Ψ x)) ⊆ tsupport Φ ∪ tsupport Ψ := by
      refine closure_minimal (fun x hx => ?_)
        ((isClosed_tsupport Φ).union (isClosed_tsupport Ψ))
      by_contra hc
      rw [Set.mem_union, not_or] at hc
      refine hx ?_
      change T (Φ x, Ψ x) = 0
      rw [image_eq_zero_of_notMem_tsupport hc.1, image_eq_zero_of_notMem_tsupport hc.2]
      exact h0
    exact h.trans (Set.union_subset hΦ.support hΨ.support)
  symmetric := fun σ x => by rw [hΦ.symmetric σ x, hΨ.symmetric σ x]

theorem pderiv_comp₂ {Φ Ψ : Config L N → ℂ} (hΦ : ContDiff ℝ ∞ fun y => Φ (wrap y))
    (hΨ : ContDiff ℝ ∞ fun y => Ψ (wrap y)) {T : ℂ × ℂ → ℂ} (hT : ContDiff ℝ ∞ T)
    (i : Fin N) (a : Fin 3) (x : Config L N) :
    pderiv (fun x => T (Φ x, Ψ x)) i a x =
      fderiv ℝ T (Φ x, Ψ x) (pderiv Φ i a x, pderiv Ψ i a x) := by
  have h1 := (hasDerivAt_pderiv hΦ x i a).prodMk (hasDerivAt_pderiv hΨ x i a)
  have h2 : HasFDerivAt T (fderiv ℝ T (Φ x, Ψ x))
      (Φ (x + Pi.single i (Pi.single a ((0 : ℝ) : AddCircle L))),
        Ψ (x + Pi.single i (Pi.single a ((0 : ℝ) : AddCircle L)))) := by
    have hx : x + Pi.single i (Pi.single a ((0 : ℝ) : AddCircle L)) = x := by simp
    rw [hx]
    exact (hT.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) h1).deriv

/-- The potential energy is measurable and bounded. -/
def Interaction.Regular (L : ℝ) [Fact (0 < L)] (N : ℕ) (I : Interaction) : Prop :=
  Measurable (I.energyAt : Config L N → ℝ) ∧ ∃ b, ∀ x : Config L N, I.energyAt x ≤ b

theorem regular_hardCore [Fact (0 < L)] (r : ℝ) : (Interaction.hardCore r).Regular L N :=
  ⟨measurable_const, 0, fun _ => le_rfl⟩

variable [Fact (0 < L)]

theorem memLp_of_continuous {Φ : Config L N → ℂ} (h : Continuous Φ) :
    MemLp Φ 2 (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact MemLp.of_bound h.aestronglyMeasurable b (Eventually.of_forall fun x => hb x trivial)

theorem memLp_pot {I : Interaction} (hI : I.Regular L N) {Φ : Config L N → ℂ}
    (h : Continuous Φ) :
    MemLp (fun x => (√(I.energyAt x) : ℂ) * Φ x) 2
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
  obtain ⟨hm, b, hb⟩ := hI
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  refine MemLp.of_bound ?_ (√b * c) (Eventually.of_forall fun x => ?_)
  · exact ((Complex.measurable_ofReal.comp hm.sqrt).mul h.measurable).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (hb x)) (hc x trivial) (norm_nonneg _) (Real.sqrt_nonneg _)

/-- The graph of a trial function exists. -/
theorem exists_graph {I : Interaction} (hI : I.Regular L N) {Φ : Config L N → ℂ}
    (h : IsTrial I Φ) : ∃ w : GraphSpace L N, IsGraphOf I Φ w := by
  refine ⟨WithLp.toLp 2 fun j => match j with
    | .value => (memLp_of_continuous h.continuous).toLp Φ
    | .grad i a => (memLp_of_continuous (continuous_pderiv h.smooth i a)).toLp (pderiv Φ i a)
    | .pot => (memLp_pot hI h.continuous).toLp _, ?_, fun i a => ?_, ?_⟩
  · exact (memLp_of_continuous h.continuous).coeFn_toLp
  · exact (memLp_of_continuous (continuous_pderiv h.smooth i a)).coeFn_toLp
  · exact (memLp_pot hI h.continuous).coeFn_toLp

/-- The graphs of trial functions form a subspace. -/
def trialGraphs (L : ℝ) [Fact (0 < L)] (I : Interaction) (N : ℕ) : Submodule ℂ (GraphSpace L N) where
  carrier := {w | ∃ Φ : Config L N → ℂ, IsTrial I Φ ∧ IsGraphOf I Φ w}
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨contDiff_const, ?_, fun _ _ => rfl⟩, ?_, fun i a => ?_, ?_⟩
    · have : tsupport (fun _ : Config L N => (0 : ℂ)) = ∅ := by
        rw [tsupport_eq_empty_iff]; rfl
      rw [this]; exact Set.empty_subset _
    · exact Lp.coeFn_zero _ _ _
    · filter_upwards [Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin N => (volume : Measure (Torus L)))]
        with x hx
      rw [PiLp.zero_apply, hx]; simp [pderiv]
    · filter_upwards [Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin N => (volume : Measure (Torus L)))]
        with x hx
      rw [PiLp.zero_apply, hx]; simp
  add_mem' := by
    rintro w₁ w₂ ⟨Φ, hΦ, h1, h2, h3⟩ ⟨Ψ, hΨ, k1, k2, k3⟩
    have hT : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 + p.2 := contDiff_fst.add contDiff_snd
    refine ⟨fun x => Φ x + Ψ x, hΦ.comp₂ hΨ hT (by simp), ?_, fun i a => ?_, ?_⟩
    · filter_upwards [h1, k1, Lp.coeFn_add (w₁ .value) (w₂ .value)] with x a1 a2 a3
      rw [PiLp.add_apply, a3, Pi.add_apply, a1, a2]
    · filter_upwards [h2 i a, k2 i a, Lp.coeFn_add (w₁ (.grad i a)) (w₂ (.grad i a))]
        with x a1 a2 a3
      rw [PiLp.add_apply, a3, Pi.add_apply, a1, a2]
      exact ((hasDerivAt_pderiv hΦ.smooth x i a).add (hasDerivAt_pderiv hΨ.smooth x i a)).deriv.symm
    · filter_upwards [h3, k3, Lp.coeFn_add (w₁ .pot) (w₂ .pot)] with x a1 a2 a3
      rw [PiLp.add_apply, a3, Pi.add_apply, a1, a2, mul_add]
  smul_mem' := by
    rintro c w ⟨Φ, hΦ, h1, h2, h3⟩
    have hT : ContDiff ℝ ∞ fun p : ℂ × ℂ => c * p.1 := contDiff_const.mul contDiff_fst
    refine ⟨fun x => c * Φ x, hΦ.comp₂ hΦ hT (by simp), ?_, fun i a => ?_, ?_⟩
    · filter_upwards [h1, Lp.coeFn_smul c (w .value)] with x a1 a2
      rw [PiLp.smul_apply, a2, Pi.smul_apply, a1, smul_eq_mul]
    · filter_upwards [h2 i a, Lp.coeFn_smul c (w (.grad i a))] with x a1 a2
      rw [PiLp.smul_apply, a2, Pi.smul_apply, a1, smul_eq_mul]
      exact ((hasDerivAt_pderiv hΦ.smooth x i a).const_mul c).deriv.symm
    · filter_upwards [h3, Lp.coeFn_smul c (w .pot)] with x a1 a2
      rw [PiLp.smul_apply, a2, Pi.smul_apply, a1, smul_eq_mul]; ring

theorem formDomain_eq (I : Interaction) :
    formDomain L I N = (trialGraphs L I N).topologicalClosure := by
  rw [formDomain]
  congr 1
  exact Submodule.span_eq (trialGraphs L I N)

/-- Every vector of the form domain is a limit of graphs of trial functions. -/
theorem exists_seq_of_mem {I : Interaction} {w : GraphSpace L N} (h : w ∈ formDomain L I N) :
    ∃ (u : ℕ → GraphSpace L N) (Φ : ℕ → Config L N → ℂ),
      (∀ n, IsTrial I (Φ n) ∧ IsGraphOf I (Φ n) (u n)) ∧ Tendsto u atTop (𝓝 w) := by
  rw [formDomain_eq, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    mem_closure_iff_seq_limit] at h
  obtain ⟨u, hu, hlim⟩ := h
  choose Φ hΦ using hu
  exact ⟨u, Φ, hΦ, hlim⟩

theorem mem_formDomain_of_graph {I : Interaction} {w : GraphSpace L N} {Φ : Config L N → ℂ}
    (h : IsTrial I Φ) (hw : IsGraphOf I Φ w) : w ∈ formDomain L I N := by
  rw [formDomain_eq]
  exact Submodule.le_topologicalClosure _ ⟨Φ, h, hw⟩

theorem tendsto_component {u : ℕ → GraphSpace L N} {w : GraphSpace L N}
    (h : Tendsto u atTop (𝓝 w)) (j : FormIndex N) :
    Tendsto (fun n => u n j) atTop (𝓝 (w j)) :=
  ((PiLp.continuous_apply 2 _ j).tendsto w).comp h

end LandauDrag
