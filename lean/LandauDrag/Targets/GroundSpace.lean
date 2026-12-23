-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Evolution
public import LandauDrag.Fock
public import LandauDrag.Targets.GroundPhase
public import LandauDrag.Targets.GroundTranslate
public import LandauDrag.Targets.GroundResolvent

@[expose] public section

/-!
# The ground space at fixed volume

Ground vectors are translation invariant, the resolvent of the shifted Hamiltonian keeps bounded
multiples of a nonnegative ground vector bounded, and the phase of a ground vector commutes with
the evolution (Section 1.4 of the paper). No uniqueness of the ground vector is used.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace LandauDrag

open Evo Ground

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- Vectors of the state space are bosonic. -/
theorem isBosonic_of_mem {I : Interaction} {Ψ : H (L := L) N} (h : Ψ ∈ physSpace L I N) :
    IsBosonic volume Ψ :=
  isBosonic_of_ranClosure h

/-- A bounded symmetric measurable multiplier maps the state space into itself. -/
theorem mulVec_mem {I : Interaction} {Ψ : H (L := L) N} (h : Ψ ∈ physSpace L I N)
    {g : Config L N → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C)
    (hs : ∀ (σ : Equiv.Perm (Fin N)) x, g (fun i => x (σ i)) = g x) :
    mulVec g Ψ ∈ physSpace L I N :=
  mulB_mem hg hC (fun σ => Eventually.of_forall (hs σ)) h

/-- **Every ground vector is invariant under simultaneous translations.** -/
theorem translate_ground {I : Interaction} (hI : I.Regular L N) {Φ : H (L := L) N}
    (h : IsGround I Φ) (y : Torus L) : translate y Φ = Φ :=
  translate_of_mem_zero hI (ground_mem_energySpace h) y

/-! ### Functions of the Hamiltonian -/

/-- The function `b(H)` of the shifted Hamiltonian, by the expansion in eigenspaces. -/
def funcH (I : Interaction) (b : ℝ → ℂ) (Ψ : H (L := L) N) : H (L := L) N :=
  ∑' e : NNReal, b e • (energySpace L I N e).starProjection Ψ

theorem funcH_ortho (I : Interaction) (b : ℝ → ℂ) (Ψ : H (L := L) N) :
    Pairwise fun e f : NNReal => ⟪b e • (energySpace L I N e).starProjection Ψ,
      b f • (energySpace L I N f).starProjection Ψ⟫_ℂ = 0 := fun e f hef => by
  simp only
  rw [inner_smul_left, inner_smul_right, proj_ortho (energy_ortho I) Ψ hef, mul_zero, mul_zero]

theorem norm_term_le (I : Interaction) {b : ℝ → ℂ} {C : ℝ} (hb : ∀ e ≥ 0, ‖b e‖ ≤ C)
    (Ψ : H (L := L) N) (e : NNReal) :
    ‖b e • (energySpace L I N e).starProjection Ψ‖ ^ 2 ≤
      C ^ 2 * ‖(energySpace L I N e).starProjection Ψ‖ ^ 2 := by
  rw [norm_smul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb e e.2) 2) (sq_nonneg _)

theorem hasSum_funcH (I : Interaction) {b : ℝ → ℂ} {C : ℝ} (hb : ∀ e ≥ 0, ‖b e‖ ≤ C)
    (Ψ : H (L := L) N) :
    HasSum (fun e : NNReal => b e • (energySpace L I N e).starProjection Ψ) (funcH I b Ψ) := by
  refine (ortho_summable (funcH_ortho I b Ψ) ?_).hasSum
  refine Summable.of_nonneg_of_le (fun e => sq_nonneg _) (norm_term_le I hb Ψ)
    ((summable_norm_proj (energy_ortho I) Ψ).mul_left (C ^ 2))

theorem norm_funcH_le (I : Interaction) {b : ℝ → ℂ} {C : ℝ} (hb : ∀ e ≥ 0, ‖b e‖ ≤ C)
    (Ψ : H (L := L) N) : ‖funcH I b Ψ‖ ≤ C * ‖Ψ‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 le_rfl)
  have h1 := ortho_hasSum_norm (funcH_ortho I b Ψ) (hasSum_funcH I hb Ψ)
  have h2 : ‖funcH I b Ψ‖ ^ 2 ≤ (C * ‖Ψ‖) ^ 2 := by
    refine h1.tsum_eq ▸ h1.summable.tsum_le_of_sum_le fun s => ?_
    calc ∑ e ∈ s, ‖b e • (energySpace L I N e).starProjection Ψ‖ ^ 2
        ≤ ∑ e ∈ s, C ^ 2 * ‖(energySpace L I N e).starProjection Ψ‖ ^ 2 :=
          Finset.sum_le_sum fun e _ => norm_term_le I hb Ψ e
      _ = C ^ 2 * ‖∑ e ∈ s, (energySpace L I N e).starProjection Ψ‖ ^ 2 := by
          rw [← Finset.mul_sum, ortho_norm_sum (proj_ortho (energy_ortho I) Ψ)]
      _ ≤ C ^ 2 * ‖Ψ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_proj_le (energy_ortho I) Ψ s) 2
      _ = (C * ‖Ψ‖) ^ 2 := by ring
  exact le_of_sq_le_sq h2 (by positivity)

/-- The operator `b(H)` for a bounded function `b`. -/
def funcL (I : Interaction) {b : ℝ → ℂ} {C : ℝ} (hb : ∀ e ≥ 0, ‖b e‖ ≤ C) :
    H (L := L) N →L[ℂ] H (L := L) N :=
  LinearMap.mkContinuous
    { toFun := funcH I b
      map_add' := fun Φ Ψ => by
        refine (hasSum_funcH I hb _).unique ?_
        simpa only [map_add, smul_add] using (hasSum_funcH I hb Φ).add (hasSum_funcH I hb Ψ)
      map_smul' := fun c Ψ => by
        refine (hasSum_funcH I hb _).unique ?_
        simpa only [map_smul, smul_comm c, RingHom.id_apply] using
          (hasSum_funcH I hb Ψ).const_smul c } C
    (norm_funcH_le I hb)

theorem funcL_apply (I : Interaction) {b : ℝ → ℂ} {C : ℝ} (hb : ∀ e ≥ 0, ‖b e‖ ≤ C)
    (Ψ : H (L := L) N) : funcL I hb Ψ = funcH I b Ψ := rfl

theorem funcH_of_mem_zero (I : Interaction) {b : ℝ → ℂ} {C : ℝ} (hb : ∀ e ≥ 0, ‖b e‖ ≤ C)
    {Ω : H (L := L) N} (h : Ω ∈ energySpace L I N 0) : funcH I b Ω = b 0 • Ω := by
  refine (hasSum_funcH I hb Ω).unique ?_
  have h1 : b 0 • Ω = b ((0 : NNReal) : ℝ) • (energySpace L I N 0).starProjection Ω := by
    rw [Submodule.starProjection_eq_self_iff.2 h, NNReal.coe_zero]
  rw [h1]
  refine hasSum_single 0 fun e he => ?_
  rw [← Submodule.starProjection_eq_self_iff.2 h, proj_proj (energy_ortho I) he, smul_zero]

theorem norm_resolvent_symbol {z : ℝ} (hz : 0 < z) :
    ∀ e ≥ (0 : ℝ), ‖(((z + e)⁻¹ : ℝ) : ℂ)‖ ≤ z⁻¹ := fun e he => by
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (add_nonneg hz.le he))]
  exact inv_anti₀ hz (le_add_of_nonneg_right he)

/-- The resolvent `(z + H)⁻¹` solves the equation of the form. -/
theorem resolvent_equation {I : Interaction} (hc : IsCompactOperator (LandauDrag.resolvent L I N))
    {z : ℝ} (hz : 0 < z) {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N) :
    ∃ w ∈ formDomain L I N, w .value = funcH I (fun e => ((z + e)⁻¹ : ℝ)) Ψ ∧
      (∀ v ∈ formDomain L I N, formInner v w +
        ((z - groundEnergy L I N : ℝ) : ℂ) * ⟪v .value, w .value⟫_ℂ = ⟪v .value, Ψ⟫_ℂ) ∧
      formEnergy w - groundEnergy L I N * ‖w .value‖ ^ 2 ≤ ‖Ψ‖ ^ 2 / z := by
  have _ := hΨ
  obtain ⟨w, hw, h1, h2⟩ := exists_solution hc hz Ψ
  refine ⟨w, hw, h1.unique (hasSum_funcH I (norm_resolvent_symbol hz) Ψ), h2, ?_⟩
  have h3 := congrArg Complex.re (h2 w hw)
  have h4 : (⟪w .value, w .value⟫_ℂ).re = ‖w .value‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (w .value)
  rw [Complex.add_re, Complex.re_ofReal_mul, formInner_self, h4] at h3
  have h5 : (⟪w .value, Ψ⟫_ℂ).re ≤ ‖w .value‖ * ‖Ψ‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [le_div_iff₀ hz]
  have h6 : formEnergy w - groundEnergy L I N * ‖w .value‖ ^ 2 ≤
      ‖w .value‖ * ‖Ψ‖ - z * ‖w .value‖ ^ 2 := by linarith
  have h7 := mul_le_mul_of_nonneg_right h6 hz.le
  nlinarith [sq_nonneg (z * ‖w .value‖ - ‖Ψ‖), sq_nonneg (z * ‖w .value‖), sq_nonneg ‖Ψ‖]

/-- The resolvent preserves positivity. -/
theorem positive_funcL {I : Interaction} (hI : I.Regular L N)
    (hc : IsCompactOperator (LandauDrag.resolvent L I N)) {z : ℝ} (hz : 0 < z) :
    Positive (funcL (L := L) (N := N) I (norm_resolvent_symbol hz)) := fun f hf => by
  obtain ⟨w, hw, h1, h2⟩ := exists_solution hc hz f
  have h3 : funcL I (norm_resolvent_symbol hz) f = w .value :=
    (hasSum_funcH I (norm_resolvent_symbol hz) f).unique h1
  rw [h3]
  exact nonneg_of_equation hI (r := z - groundEnergy L I N) (by linarith) hw hf h2

/-- **The supremum bound.** If `|F| ≤ C` then `(z + H)⁻¹ (F Ω) = G Ω` with `|G| ≤ C / z`. -/
theorem resolvent_sup {I : Interaction} (hI : I.Regular L N)
    (hc : IsCompactOperator (LandauDrag.resolvent L I N)) {Ω : H (L := L) N}
    (hΩ : IsPositiveGround I Ω) {z : ℝ} (hz : 0 < z) {F : Config L N → ℂ} {C : ℝ}
    (hF : ∀ x, ‖F x‖ ≤ C) {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N)
    (hΨF : (Ψ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume] fun x => F x * Ω x) :
    ∃ G : Config L N → ℂ, Measurable G ∧ (∀ x, ‖G x‖ ≤ C / z) ∧
      (funcH I (fun e => ((z + e)⁻¹ : ℝ)) Ψ : Config L N → ℂ)
        =ᵐ[Measure.pi fun _ : Fin N => volume] fun x => G x * Ω x := by
  have _ := hΨ
  have hC : 0 ≤ C := (norm_nonneg _).trans (hF fun _ _ => 0)
  have hCz : 0 ≤ C / z := div_nonneg hC hz.le
  set W : H (L := L) N := funcH I (fun e => ((z + e)⁻¹ : ℝ)) Ψ with hW
  -- the bound `|(z + H)⁻¹ (F Ω)| ≤ (z + H)⁻¹ (C Ω) = (C / z) Ω`
  have h1 := (positive_funcL hI hc hz).bound (f := Ψ) (g := (C : ℂ) • Ω) (by
    filter_upwards [hΨF, hΩ.2, Lp.coeFn_smul (C : ℂ) Ω] with x a1 a2 a3
    have h2 : ‖Ω x‖ = (Ω x).re := by
      have h3 : Ω x = ((Ω x).re : ℂ) := Complex.ext (by simp) (by simp [a2.2])
      rw [h3, Complex.norm_real, Real.norm_of_nonneg a2.1, Complex.ofReal_re]
    rw [a3, Pi.smul_apply, smul_eq_mul, a1, norm_mul, h2, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, a2.2, mul_zero]
    exact ⟨mul_le_mul_of_nonneg_right (hF x) a2.1, rfl⟩)
  rw [map_smul, funcL_apply, funcL_apply, ← hW,
    funcH_of_mem_zero I (norm_resolvent_symbol hz) (ground_mem_energySpace hΩ.1), smul_smul,
    ← Complex.ofReal_mul, add_zero, ← div_eq_mul_inv] at h1
  have h4 : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ‖W x‖ ≤ C / z * ‖Ω x‖ := by
    filter_upwards [h1, Lp.coeFn_smul ((C / z : ℝ) : ℂ) Ω] with x a1 a2
    rw [a2, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] at a1
    exact a1.1.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hCz)
  have mW : Measurable (W : Config L N → ℂ) := (Lp.stronglyMeasurable W).measurable
  have mΩ : Measurable (Ω : Config L N → ℂ) := (Lp.stronglyMeasurable Ω).measurable
  classical
  refine ⟨fun x => if ‖W x‖ ≤ C / z * ‖Ω x‖ then W x / Ω x else 0,
    Measurable.ite (measurableSet_le mW.norm (mΩ.norm.const_mul _)) (mW.div mΩ)
      measurable_const, fun x => ?_, ?_⟩
  · beta_reduce
    split_ifs with hx
    · by_cases h0 : Ω x = 0
      · rw [h0, div_zero, norm_zero]; exact hCz
      · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]; exact hx
    · rw [norm_zero]; exact hCz
  · filter_upwards [h4] with x hx
    rw [ite_eq_left hx]
    by_cases h0 : Ω x = 0
    · rw [h0, norm_zero, mul_zero] at hx
      rw [h0, mul_zero, norm_le_zero_iff.1 hx]
    · rw [div_mul_cancel₀ _ h0]

/-! ### Removal of the phase -/

/-- The vectors of the state space that vanish where `Ψ` vanishes. -/
def occupied (I : Interaction) (Ψ : H (L := L) N) : Set (H (L := L) N) :=
  {Φ | Φ ∈ physSpace L I N ∧
    ∀ᵐ x ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus L)), Ψ x = 0 → Φ x = 0}

/-- `Ω` is `Ψ` times a phase that commutes with the evolution and with translations, on the vectors
that live on the occupied components. -/
def PhasePair (I : Interaction) (Ω Ψ : H (L := L) N) : Prop :=
  ∃ θ : Config L N → ℂ, Measurable θ ∧ (∀ x, ‖θ x‖ = 1) ∧ mulVec θ Ψ = Ω ∧
    ∀ Φ ∈ occupied I Ψ, mulVec θ Φ ∈ occupied I Ψ ∧
      (∀ t, evolve I t Φ ∈ occupied I Ψ ∧ evolve I t (mulVec θ Φ) = mulVec θ (evolve I t Φ)) ∧
      ∀ y, translate y Φ ∈ occupied I Ψ ∧
        translate y (mulVec θ Φ) = mulVec θ (translate y Φ)

/-- The quotient of two functions of the same modulus, as a phase that is defined everywhere. -/
def quotientPhase (Ω Ψ : H (L := L) N) (x : Config L N) : ℂ :=
  open Classical in if ‖Ω x / Ψ x‖ = 1 then Ω x / Ψ x else 1

theorem measurable_quotientPhase (Ω Ψ : H (L := L) N) : Measurable (quotientPhase Ω Ψ) := by
  have h1 : Measurable fun x => Ω x / Ψ x :=
    (Lp.stronglyMeasurable Ω).measurable.div (Lp.stronglyMeasurable Ψ).measurable
  classical
  have h2 : quotientPhase Ω Ψ = fun x => if ‖Ω x / Ψ x‖ = 1 then Ω x / Ψ x else 1 := by
    funext x; unfold quotientPhase; congr
  rw [h2]
  exact Measurable.ite (h1.norm (measurableSet_singleton 1)) h1 measurable_const

theorem norm_quotientPhase (Ω Ψ : H (L := L) N) (x : Config L N) : ‖quotientPhase Ω Ψ x‖ = 1 := by
  unfold quotientPhase
  split_ifs with h
  · exact h
  · exact norm_one

theorem quotientPhase_congr {Ω Ψ : H (L := L) N} {x y : Config L N} (h1 : Ω x = Ω y)
    (h2 : Ψ x = Ψ y) : quotientPhase Ω Ψ x = quotientPhase Ω Ψ y := by
  unfold quotientPhase; rw [h1, h2]

theorem quotientPhase_mul {Ω Ψ : H (L := L) N}
    (h : ∀ᵐ x ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus L)), ‖Ω x‖ = ‖Ψ x‖) :
    mulVec (quotientPhase Ω Ψ) Ψ = Ω := by
  ext1
  filter_upwards [mulVec_coe' (measurable_quotientPhase Ω Ψ)
    (fun x => (norm_quotientPhase Ω Ψ x).le) Ψ, h] with x a1 a2
  rw [a1]
  by_cases h0 : Ψ x = 0
  · rw [h0, norm_zero] at a2
    rw [h0, mul_zero, norm_eq_zero.1 a2]
  · have h1 : ‖Ω x / Ψ x‖ = 1 := by rw [norm_div, a2, div_self (norm_ne_zero_iff.2 h0)]
    rw [quotientPhase, ite_eq_left h1, div_mul_cancel₀ _ h0]

/-- The phase is symmetric almost everywhere. -/
theorem quotientPhase_symm {Ω Ψ : H (L := L) N} (hΩ : IsBosonic volume Ω)
    (hΨ : IsBosonic volume Ψ) (σ : Equiv.Perm (Fin N)) :
    ∀ᵐ x ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus L)),
      quotientPhase Ω Ψ (fun i => x (σ i)) = quotientPhase Ω Ψ x := by
  have h1 := relabel_coe volume N σ Ω
  have h2 := relabel_coe volume N σ Ψ
  rw [hΩ σ] at h1
  rw [hΨ σ] at h2
  filter_upwards [h1, h2] with x a1 a2
  exact quotientPhase_congr a1.symm a2.symm

/-- **The phase of a ground vector commutes with the dynamics.** -/
theorem exists_phase {I : Interaction} (hI : I.Regular L N)
    (hc : IsCompactOperator (LandauDrag.resolvent L I N)) {Ω Ψ : H (L := L) N}
    (hΩ : IsGround I Ω) (hΨ : IsPositiveGround I Ψ)
    (h : ∀ᵐ x ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus L)), ‖Ω x‖ = ‖Ψ x‖) :
    PhasePair I Ω Ψ := by
  have _ := hc
  have hθ := measurable_quotientPhase Ω Ψ
  have hθ1 := norm_quotientPhase Ω Ψ
  have hle : ∀ x, ‖quotientPhase Ω Ψ x‖ ≤ 1 := fun x => (hθ1 x).le
  have hmul := quotientPhase_mul h
  have hΨ0 := ground_mem_energySpace hΨ.1
  have hsymm := quotientPhase_symm (isBosonic_of_mem (ground_mem_physSpace hΩ))
    (isBosonic_of_mem (ground_mem_physSpace hΨ.1))
  refine ⟨quotientPhase Ω Ψ, hθ, hθ1, hmul, fun Φ hΦ => ⟨⟨mulB_mem hθ hle hsymm hΦ.1, ?_⟩,
    fun t => ?_, fun y => ?_⟩⟩
  · filter_upwards [mulVec_coe' hθ hle Φ, hΦ.2] with x a1 a2 a3
    rw [a1, a2 a3, mul_zero]
  · have hΩ0 : mulVec (quotientPhase Ω Ψ) Ψ ∈ energySpace L I N 0 := by
      rw [hmul]; exact ground_mem_energySpace hΩ
    have h1 := evolve_phase hI hΨ.2 hΨ0 hθ hθ1 hΩ0 hΦ.2 t
    exact ⟨⟨evolve_mem t hΦ.1, h1.1⟩, h1.2⟩
  · have hq := (measurePreserving_diag (N := N) y).quasiMeasurePreserving
    have tΨ := translate_coe y Ψ
    have tΩ := translate_coe y Ω
    rw [translate_ground hI hΨ.1 y] at tΨ
    rw [translate_ground hI hΩ y] at tΩ
    refine ⟨⟨translate_mem y hΦ.1, ?_⟩, ?_⟩
    · filter_upwards [translate_coe y Φ, tΨ, hq.ae hΦ.2] with x a1 a2 a3 a4
      rw [a1, a3 (a2 ▸ a4)]
    · ext1
      filter_upwards [translate_coe y Φ, translate_coe y (mulVec (quotientPhase Ω Ψ) Φ),
        mulVec_coe' hθ hle (translate y Φ), hq.ae (mulVec_coe' hθ hle Φ), tΨ, tΩ]
        with x a1 a2 a3 a4 a5 a6
      rw [a2, a4, a3, a1, quotientPhase_congr a6 a5]

end LandauDrag
