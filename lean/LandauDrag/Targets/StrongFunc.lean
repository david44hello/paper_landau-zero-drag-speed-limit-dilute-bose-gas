-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.FockCore
public import LandauDrag.Targets.CurrentIdentity
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section

/-!
# Functions of the Hamiltonian on strong limits

The resolvent of a Weyl sum is compared with a second Weyl sum `P`: the difference of the two is a
bounded test of bounded energy, and the form of the shifted Hamiltonian on this difference is
controlled by the current law. Polynomials of the resolvent and a density argument give all bounded
continuous functions.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.StrongProof

open StaticProof CurrentProof

/-! ### Functions of the Hamiltonian at fixed volume -/

section Fixed

variable {L : ℝ} [Fact (0 < L)] {N : ℕ} {I : Interaction} {b b' : ℝ → ℂ} {C C' : ℝ}

theorem proj_funcH (hb : ∀ e ≥ 0, ‖b e‖ ≤ C) (Ψ : H (L := L) N) (e : NNReal) :
    (energySpace L I N e).starProjection (funcH I b Ψ) =
      b e • (energySpace L I N e).starProjection Ψ := by
  have h1 := (hasSum_funcH I hb Ψ).mapL (energySpace L I N e).starProjection
  refine h1.unique ?_
  have h2 : b e • (energySpace L I N e).starProjection Ψ =
      (energySpace L I N e).starProjection (b e • (energySpace L I N e).starProjection Ψ) := by
    rw [map_smul, Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
  rw [h2]
  refine hasSum_single e fun e' he' => ?_
  rw [map_smul, Evo.proj_proj (Evo.energy_ortho I) (Ne.symm he'), smul_zero]

theorem funcH_sub (hb : ∀ e ≥ 0, ‖b e‖ ≤ C) (Φ Ψ : H (L := L) N) :
    funcH I b (Φ - Ψ) = funcH I b Φ - funcH I b Ψ := by
  refine (hasSum_funcH I hb _).unique ?_
  simpa only [map_sub, smul_sub] using (hasSum_funcH I hb Φ).sub (hasSum_funcH I hb Ψ)

theorem funcH_funcH (hb : ∀ e ≥ 0, ‖b e‖ ≤ C) (hb' : ∀ e ≥ 0, ‖b' e‖ ≤ C') (Ψ : H (L := L) N) :
    funcH I b (funcH I b' Ψ) = funcH I (fun e => b e * b' e) Ψ := by
  refine (hasSum_funcH I hb _).unique ?_
  have h : ∀ e ≥ 0, ‖b e * b' e‖ ≤ C * C' := fun e he => by
    rw [norm_mul]
    exact mul_le_mul (hb e he) (hb' e he) (norm_nonneg _) ((norm_nonneg _).trans (hb e he))
  simp_rw [proj_funcH hb', smul_smul]
  exact hasSum_funcH I h Ψ

theorem funcH_add_fun (hb : ∀ e ≥ 0, ‖b e‖ ≤ C) (hb' : ∀ e ≥ 0, ‖b' e‖ ≤ C') (Ψ : H (L := L) N) :
    funcH I (fun e => b e + b' e) Ψ = funcH I b Ψ + funcH I b' Ψ := by
  have h : ∀ e ≥ 0, ‖b e + b' e‖ ≤ C + C' := fun e he =>
    (norm_add_le _ _).trans (add_le_add (hb e he) (hb' e he))
  refine (hasSum_funcH I h _).unique ?_
  simpa only [add_smul] using (hasSum_funcH I hb Ψ).add (hasSum_funcH I hb' Ψ)

theorem funcH_smul_fun (r : ℂ) (hb : ∀ e ≥ 0, ‖b e‖ ≤ C) (Ψ : H (L := L) N) :
    funcH I (fun e => r * b e) Ψ = r • funcH I b Ψ := by
  have h : ∀ e ≥ 0, ‖r * b e‖ ≤ ‖r‖ * C := fun e he => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb e he) (norm_nonneg _)
  refine (hasSum_funcH I h _).unique ?_
  simpa only [smul_smul] using (hasSum_funcH I hb Ψ).const_smul r

/-- Uniformly close functions give close vectors. -/
theorem norm_funcH_sub_fun (hb : ∀ e ≥ 0, ‖b e‖ ≤ C) (hb' : ∀ e ≥ 0, ‖b' e‖ ≤ C') {δ : ℝ}
    (h : ∀ e ≥ 0, ‖b e - b' e‖ ≤ δ) (Ψ : H (L := L) N) :
    ‖funcH I b Ψ - funcH I b' Ψ‖ ≤ δ * ‖Ψ‖ := by
  have h1 : funcH I b Ψ - funcH I b' Ψ = funcH I (fun e => b e - b' e) Ψ := by
    refine HasSum.unique ?_ (hasSum_funcH I h Ψ)
    simpa only [sub_smul] using (hasSum_funcH I hb Ψ).sub (hasSum_funcH I hb' Ψ)
  rw [h1]
  exact norm_funcH_le I h Ψ

/-- The energy above the ground energy, as a quadratic form. -/
def excess (I : Interaction) (w : GraphSpace L N) : ℝ :=
  formEnergy w - groundEnergy L I N * ‖w .value‖ ^ 2

theorem excess_nonneg {w : GraphSpace L N} (hw : w ∈ formDomain L I N) : 0 ≤ excess I w :=
  sub_nonneg.2 (Evo.groundEnergy_le hw)

theorem excess_sub_le {w v : GraphSpace L N} (hw : w ∈ formDomain L I N) (hv : v ∈ formDomain L I N) :
    excess I (w - v) ≤ 2 * excess I w + 2 * excess I v := by
  have e : ∀ u : GraphSpace L N, excess I u = ‖u‖ ^ 2 - (1 + groundEnergy L I N) * ‖u .value‖ ^ 2 :=
    fun u => by rw [Evo.norm_graph, excess]; ring
  have h0 := excess_nonneg (Submodule.add_mem _ hw hv)
  have h1 := parallelogram_law_with_norm ℂ w v
  have h2 := parallelogram_law_with_norm ℂ (w .value) (v .value)
  rw [e] at h0 ⊢
  rw [e, e]
  rw [PiLp.add_apply] at h0
  rw [PiLp.sub_apply]
  have h3 := congrArg (fun t => (1 + groundEnergy L I N) * t) h2
  simp only at h3
  linarith

theorem excess_smul (r : ℂ) (w : GraphSpace L N) : excess I (r • w) = ‖r‖ ^ 2 * excess I w := by
  have e : ∀ u : GraphSpace L N, excess I u = ‖u‖ ^ 2 - (1 + groundEnergy L I N) * ‖u .value‖ ^ 2 :=
    fun u => by rw [Evo.norm_graph, excess]; ring
  rw [e, e, PiLp.smul_apply, norm_smul, norm_smul]
  ring

theorem formInner_eq (w v : GraphSpace L N) :
    formInner w v = ⟪w, v⟫_ℂ - ⟪w .value, v .value⟫_ℂ := by rw [Evo.inner_graph]; ring

/-- The form of `r + H`. -/
def shiftForm (I : Interaction) (r : ℝ) (w v : GraphSpace L N) : ℂ :=
  formInner w v + ((r - groundEnergy L I N : ℝ) : ℂ) * ⟪w .value, v .value⟫_ℂ

theorem shiftForm_sub (r : ℝ) (u w v : GraphSpace L N) :
    shiftForm I r u (w - v) = shiftForm I r u w - shiftForm I r u v := by
  simp only [shiftForm, formInner_eq, PiLp.sub_apply, inner_sub_right]
  ring

theorem shiftForm_sum (r : ℝ) (u : GraphSpace L N) {n : ℕ} (c : Fin n → ℂ) (v : Fin n → GraphSpace L N) :
    shiftForm I r u (∑ j, c j • v j) = ∑ j, c j * shiftForm I r u (v j) := by
  have h : (∑ j, c j • v j) .value = ∑ j, c j • v j .value := by
    simp [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [shiftForm, formInner_eq, h, inner_sum, inner_smul_right, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem shiftForm_self (r : ℝ) (w : GraphSpace L N) :
    (shiftForm I r w w).re = excess I w + r * ‖w .value‖ ^ 2 := by
  have h1 : (⟪w .value, w .value⟫_ℂ).re = ‖w .value‖ ^ 2 := by
    rw [← ofReal_norm_sq, Complex.ofReal_re]
  have h2 : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by rw [← ofReal_norm_sq, Complex.ofReal_re]
  rw [shiftForm, formInner_eq, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, h1, h2,
    Evo.norm_graph, excess]
  ring

/-- A Weyl sum is a bounded multiple of the vector it acts on. -/
theorem weylSum_multiple (D : ℝ) {n : ℕ} (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ}
    (hw : ∀ j, IsTest (w j)) (Φ : H (L := L) N) :
    (∀ y : Config L N, ‖∑ j, c j * Complex.exp (field D (w j) y * Complex.I)‖ ≤ ∑ j, ‖c j‖) ∧
      (weylSum D c w Φ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
        fun y => (∑ j, c j * Complex.exp (field D (w j) y * Complex.I)) * Φ y := by
  refine ⟨fun y => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_), ?_⟩
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  · have h1 : ∀ᵐ y ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))), ∀ j,
        (c j • weyl D (w j) Φ) y = c j * (Complex.exp (field D (w j) y * Complex.I) * Φ y) :=
      ae_all_iff.2 fun j => by
        filter_upwards [weyl_coe D (hw j) Φ, Lp.coeFn_smul (c j) (weyl D (w j) Φ)] with y a1 a2
        rw [a2, Pi.smul_apply, a1, smul_eq_mul]
    filter_upwards [h1, Lp.coeFn_finsetSum Finset.univ fun j => c j • weyl D (w j) Φ] with y a1 a2
    rw [weylSum, a2, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [a1 j, mul_assoc]

theorem weylSum_mem (D : ℝ) {n : ℕ} (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ}
    (hw : ∀ j, IsTest (w j)) {Φ : H (L := L) N} (hΦ : Φ ∈ physSpace L I N) :
    weylSum D c w Φ ∈ physSpace L I N :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (weyl_mem D (hw j) hΦ)

end Fixed

/-! ### The free side -/

/-- A bounded function of the free Hamiltonian. -/
def fop (b : ℝ → ℂ) (g : FockSpace) : FockSpace :=
  open Classical in if h : ∃ C, IsMul (funcMul b) C then mulOp h.choose_spec g else 0

theorem fop_eq {b : ℝ → ℂ} {C : ℝ} (h : IsMul (funcMul b) C) (g : FockSpace) :
    fop b g = mulOp h g := by
  rw [fop, dite_eq_left ⟨C, h⟩]
  exact lp.ext rfl

theorem fop_coe {b : ℝ → ℂ} {C : ℝ} (h : IsMul (funcMul b) C) (g : FockSpace) :
    (fop b g : FockFamily) = freeFunc b g := by rw [fop_eq h]; rfl

theorem norm_fop_le {b : ℝ → ℂ} {C : ℝ} (h : IsMul (funcMul b) C) (g : FockSpace) :
    ‖fop b g‖ ≤ C * ‖g‖ := by rw [fop_eq h]; exact norm_mulOp_le h g

theorem fop_sub {b : ℝ → ℂ} {C : ℝ} (h : IsMul (funcMul b) C) (g g' : FockSpace) :
    fop b (g - g') = fop b g - fop b g' := by rw [fop_eq h, fop_eq h, fop_eq h, map_sub]

theorem fop_fop {b b' : ℝ → ℂ} {C C' C'' : ℝ} (h : IsMul (funcMul b) C) (h' : IsMul (funcMul b') C')
    (h'' : IsMul (funcMul fun e => b e * b' e) C'') (g : FockSpace) :
    fop b (fop b' g) = fop (fun e => b e * b' e) g := by
  rw [fop_eq h, fop_eq h', fop_eq h'']
  exact lp.ext (mulFam_mulFam h h' g)

theorem fop_ext {b : ℝ → ℂ} {C : ℝ} (h : IsMul (funcMul b) C) {g g' : FockSpace}
    (hg : ∀ m, (g' m : (Fin m → Mom) → ℂ) =ᵐ[Measure.pi fun _ : Fin m => dbar]
      fun k => b (total k) * g m k) : fop b g = g' := by
  rw [fop_eq h]
  exact lp.ext (funext fun m => FreeTensor.toL2_eq (hg m))

theorem fop_add_fun {b b' : ℝ → ℂ} {C C' C'' : ℝ} (h : IsMul (funcMul b) C) (h' : IsMul (funcMul b') C')
    (h'' : IsMul (funcMul fun e => b e + b' e) C'') (g : FockSpace) :
    fop (fun e => b e + b' e) g = fop b g + fop b' g := by
  refine fop_ext h'' fun m => ?_
  rw [fop_eq h, fop_eq h', lp.coeFn_add]
  filter_upwards [Lp.coeFn_add (mulOp h g m) (mulOp h' g m), h.coe g m, h'.coe g m] with k h1 h2 h3
  rw [Pi.add_apply, h1, Pi.add_apply, mulOp_coe, mulOp_coe, h2, h3]
  change b (total k) * _ + b' (total k) * _ = _
  ring

theorem fop_smul_fun {b : ℝ → ℂ} {C C' : ℝ} (r : ℂ) (h : IsMul (funcMul b) C)
    (h' : IsMul (funcMul fun e => r * b e) C') (g : FockSpace) :
    fop (fun e => r * b e) g = r • fop b g := by
  refine fop_ext h' fun m => ?_
  rw [fop_eq h, lp.coeFn_smul]
  filter_upwards [Lp.coeFn_smul r (mulOp h g m), h.coe g m] with k h1 h2
  rw [Pi.smul_apply, h1, Pi.smul_apply, mulOp_coe, h2, smul_eq_mul]
  change r * (b (total k) * _) = _
  ring

theorem norm_fop_sub_fun {b b' : ℝ → ℂ} {C C' δ : ℝ} (h : IsMul (funcMul b) C)
    (h' : IsMul (funcMul b') C') (h'' : IsMul (funcMul fun e => b e - b' e) δ) (g : FockSpace) :
    ‖fop b g - fop b' g‖ ≤ δ * ‖g‖ := by
  have h1 : fop b g - fop b' g = fop (fun e => b e - b' e) g := by
    refine (fop_ext h'' fun m => ?_).symm
    rw [fop_eq h, fop_eq h', lp.coeFn_sub]
    filter_upwards [Lp.coeFn_sub (mulOp h g m) (mulOp h' g m), h.coe g m, h'.coe g m] with k h1 h2 h3
    rw [Pi.sub_apply, h1, Pi.sub_apply, mulOp_coe, mulOp_coe, h2, h3]
    change b (total k) * _ - b' (total k) * _ = _
    ring
  rw [h1]
  exact norm_fop_le h'' g

/-- The function `e ↦ (r + e)⁻¹`. -/
def resFun (r : ℝ) : ℝ → ℂ := fun e => ((r + e)⁻¹ : ℝ)

theorem resFun_bound {r : ℝ} (hr : 0 < r) : ∀ e ≥ 0, ‖resFun r e‖ ≤ r⁻¹ := fun e he => by
  have he' : (0 : ℝ) ≤ e := he
  rw [resFun, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ hr (by linarith)

theorem resFun_cont {r : ℝ} (hr : 0 < r) : ContinuousOn (resFun r) (Set.Ici 0) := by
  refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.inv₀ (by fun_prop) fun e he => ?_)
  have he' : (0 : ℝ) ≤ e := he
  positivity

theorem isMul_res {r : ℝ} (hr : 0 < r) : IsMul (funcMul (resFun r)) r⁻¹ :=
  isMul_func (resFun_cont hr) (resFun_bound hr)

theorem fop_res_tvec {r : ℝ} (hr : 0 < r) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    fop (resFun r) (tvec r f) = fvec (Complex.I • oneParticle f) := by
  refine fop_ext (isMul_res hr) fun m => ?_
  filter_upwards [tvec_coe hf r m] with k hk
  rw [hk, fvec_coe, ← mul_assoc, resFun, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by linarith [total_nonneg k]), Complex.ofReal_one, one_mul]

theorem fop_res_sum {r : ℝ} (hr : 0 < r) {n : ℕ} (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ}
    (hw : ∀ j, IsTest (w j)) : fop (resFun r) (∑ j, c j • tvec r (w j)) = sumVec c w := by
  rw [fop_eq (isMul_res hr), map_sum, sumVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← fop_eq (isMul_res hr), fop_res_tvec hr (hw j)]

theorem isBosonic_sumVec {n : ℕ} (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ) (m : ℕ) :
    IsBosonic dbar (sumVec c w m) := fun σ => by
  rw [sumVec, lp.coeFn_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, map_smul]
  exact congrArg (c j • ·) (isBosonic_coherent _ m σ)

theorem isBosonic_sum_tvec (r : ℝ) {n : ℕ} (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ) (m : ℕ) :
    IsBosonic dbar ((∑ j, c j • tvec r (w j) : FockSpace) m) := fun σ => by
  rw [lp.coeFn_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, map_smul]
  exact congrArg (c j • ·) (isBosonic_tvec r (w j) m σ)

/-! ### The resolvent of a Weyl sum -/

variable {I : Interaction} {a : ℝ}

theorem eventually_excess_sum (hI : IsGas a I) (hs : StaticLaw I a) {n : ℕ} (c : Fin n → ℂ)
    {f : Fin n → (Fin 3 → ℝ) → ℝ} (hf : ∀ j, IsTest (f j)) :
    ∃ B : ℝ, ∀ᶠ x : GasPoint in posLimit I a, ∀ ω : GraphSpace x.K x.N,
      ω ∈ formDomain x.K x.J x.N → ω .value = x.Ω → excess x.J (∑ j, c j • phaseGraph x.D (hf j) ω) ≤ B := by
  classical
  have h1 : ∀ᶠ x : GasPoint in posLimit I a, ∀ j, ∀ ω : GraphSpace x.K x.N,
      ω ∈ formDomain x.K x.J x.N → ω .value = x.Ω → excess x.J (phaseGraph x.D (hf j) ω) ≤ 2 * (gradSq (f j) + 1) := by
    refine eventually_all.2 fun j => ?_
    filter_upwards [(eventually_regular hI).filter_mono (posLimit_le I a),
      (gradient_count hI hs (hf j) one_pos).filter_mono (posLimit_le I a),
      (density_limit I a 0).filter_mono (posLimit_le I a), eventually_positive I a]
      with x hreg hcount hD hpos ω hω hωΩ
    have h2 := weyl_energy hreg hD.1 (hf j) hpos hω (phaseGraph_mem x.D (hf j) hω) rfl
      (F := fun _ => 1) (C := 1) (fun _ => by simp)
      (Eventually.of_forall fun y => by simp only [hωΩ, one_mul])
    have h3 : formEnergy ω - groundEnergy x.K x.J x.N * ‖ω .value‖ ^ 2 = 0 := by
      obtain ⟨hnorm, ω', hω', hω'Ω, hmin⟩ := hpos.1
      obtain rfl : ω' = ω := form_ext hω' hω (hω'Ω.trans hωΩ.symm)
      have h4 : ‖ω' .value‖ = 1 := by rw [hωΩ]; exact hnorm
      rw [Evo.formEnergy_ground hω h4 hmin, h4]
      ring
    rw [h3] at h2
    refine h2.trans ?_
    rw [mul_zero, zero_add, one_pow, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcount.2.le zero_le_two
  have key : ∀ s : Finset (Fin n), ∃ B : ℝ, ∀ᶠ x : GasPoint in posLimit I a,
      ∀ ω : GraphSpace x.K x.N, ω ∈ formDomain x.K x.J x.N → ω .value = x.Ω → excess x.J (∑ j ∈ s, c j • phaseGraph x.D (hf j) ω) ≤ B := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, Eventually.of_forall fun x ω _ _ => ?_⟩
      simp [excess, formEnergy]
    | insert i s hi ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨2 * (‖c i‖ ^ 2 * (2 * (gradSq (f i) + 1))) + 2 * B, ?_⟩
      filter_upwards [hB, h1] with x hx1 hx2 ω hω hωΩ
      rw [Finset.sum_insert hi]
      have hm1 : c i • phaseGraph x.D (hf i) ω ∈ formDomain x.K x.J x.N :=
        Submodule.smul_mem _ _ (phaseGraph_mem x.D (hf i) hω)
      have hm2 : ∑ j ∈ s, c j • phaseGraph x.D (hf j) ω ∈ formDomain x.K x.J x.N :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (phaseGraph_mem x.D (hf j) hω)
      have h5 := excess_sub_le (I := x.J) hm1 (Submodule.neg_mem _ hm2)
      have h6 : excess x.J (-∑ j ∈ s, c j • phaseGraph x.D (hf j) ω) =
          excess x.J (∑ j ∈ s, c j • phaseGraph x.D (hf j) ω) := by
        rw [← neg_one_smul ℂ, excess_smul]; simp
      rw [sub_neg_eq_add, h6, excess_smul] at h5
      refine h5.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (hx1 ω hω hωΩ) zero_le_two))
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hx2 i ω hω hωΩ) (sq_nonneg _)) zero_le_two
  exact key Finset.univ

/-- **The resolvent keeps the strong limit of a Weyl sum.** -/
theorem resolvent_strong (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a)
    (hc : CurrentLaw I a) {r : ℝ} (hr : 0 < r) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) :
    SL I a (fun x => funcH x.J (resFun r) (weylSum x.D c w x.Ω)) (fop (resFun r) (sumVec c w)) := by
  intro ε hε
  have hrε : 0 < r * ε := mul_pos hr hε
  obtain ⟨m, d, f, hf, hd⟩ := core_approx hr (isBosonic_sumVec c w) (by positivity : 0 < r * ε / 8)
  set A : ℝ := ∑ j, ‖c j‖ with hA
  set A' : ℝ := ∑ j, ‖d j‖ with hA'
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA'0 : 0 ≤ A' := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨m, d, f, hf, ?_, ?_⟩
  · rw [← fop_res_sum hr d hf, ← fop_sub (isMul_res hr)]
    refine (norm_fop_le (isMul_res hr) _).trans_lt ?_
    rw [inv_mul_lt_iff₀ hr]
    linarith
  -- the constants
  obtain ⟨B, hB⟩ := eventually_excess_sum hI hs d hf
  set M : ℝ := A + 1 with hM
  set C : ℝ := (A * r⁻¹ + A') + (2 * (M ^ 2 / r) + 2 * |B|) + 1 with hCdef
  have hC : 0 < C := by positivity
  set η : ℝ := min (r * ε / (8 * (A' + 1))) (r * ε ^ 2 / (4 * (A' + 1) * (C + 1))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : A' * η ≤ r * ε / 8 := by
    have h1 : η ≤ r * ε / (8 * (A' + 1)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hη2 : A' * ((C + 1) * η) ≤ r * ε ^ 2 / 4 := by
    have h1 : η ≤ r * ε ^ 2 / (4 * (A' + 1) * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_pos (by positivity : 0 < C + 1) hη0]
  choose k q p hp hq using fun j => field_approx (energyVector (f j)) hη0
  have hdist : ∀ j, currentDistance (f j) (q j) (p j) < η := fun j => hq j
  -- the free side of the generator
  set T : FockSpace := sumVec c w - ∑ j, d j • ((r : ℂ) • fvec (Complex.I • oneParticle (f j)) +
    (Complex.I • sumVec (q j) (fun i => f j + p j i) +
      (gradSq (f j) : ℂ) • fvec (Complex.I • oneParticle (f j)))) with hT
  have hTn : ‖T‖ < r * ε / 2 := by
    have e1 : T = (sumVec c w - ∑ j, d j • tvec r (f j)) + ∑ j, d j • (tvec 0 (f j) -
        (Complex.I • sumVec (q j) (fun i => f j + p j i) +
          (gradSq (f j) : ℂ) • fvec (Complex.I • oneParticle (f j)))) := by
      rw [hT, sub_add, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_sub]
      congr 1
      rw [tvec, tvec, Complex.ofReal_zero, zero_smul, zero_add]
      abel
    have e2 : ‖∑ j, d j • (tvec 0 (f j) - (Complex.I • sumVec (q j) (fun i => f j + p j i) +
        (gradSq (f j) : ℂ) • fvec (Complex.I • oneParticle (f j))))‖ ≤ A' * η := by
      refine (norm_sum_le _ _).trans ?_
      rw [hA', Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, generator_norm (hf j) (q j) (hp j), ← fockNorm_coe, lp.coeFn_sub, xvec_coe,
        sumVec_coe]
      exact mul_le_mul_of_nonneg_left (hq j).le (norm_nonneg _)
    rw [e1]
    refine (norm_add_le _ _).trans_lt ?_
    have : 0 < r * ε := by positivity
    linarith
  have hTlim : SL I a (fun x => weylSum x.D c w x.Ω - ∑ j, d j • ((r : ℂ) • weyl x.D (f j) x.Ω +
      currentTarget x.D (f j) (q j) (p j) x.Ω)) T := by
    have s1 : ∀ j, SL I a (fun x => weyl x.D (f j) x.Ω) (fvec (Complex.I • oneParticle (f j))) :=
      fun j => by
        have h := sl_sum (I := I) (a := a) (fun _ : Fin 1 => (1 : ℂ)) (w := fun _ => f j) fun _ => hf j
        simpa [weylSum, sumVec] using h
    have s2 : ∀ j, SL I a (fun x => currentTarget x.D (f j) (q j) (p j) x.Ω)
        (Complex.I • sumVec (q j) (fun i => f j + p j i) +
          (gradSq (f j) : ℂ) • fvec (Complex.I • oneParticle (f j))) := fun j => by
      refine (((sl_sum (q j) fun i => isTest_add (hf j) (hp j i)).smul Complex.I).add
        ((s1 j).smul (gradSq (f j) : ℂ))).congr (Eventually.of_forall fun x => ?_)
      rw [currentTarget, weyl_add x.D (hf j), weyl_smul x.D (hf j), weyl_smul x.D (hf j),
        weyl_weylSum x.D (hf j) (q j) (hp j)]
    exact (sl_sum c hw).sub (SL.finsum _ fun j _ => (((s1 j).smul (r : ℂ)).add (s2 j)).smul (d j))
  -- the estimate at one point of the limit
  have hcur : ∀ᶠ x in posLimit I a, ∀ j, ∀ g, IsBoundedTest x C g → ∀ v ∈ formDomain x.K x.J x.N,
      v .value = weyl x.D (f j) x.Ω →
        ‖currentError x.J g v (currentTarget x.D (f j) (q j) (p j) x.Ω)‖ ≤ (C + 1) * η := by
    refine eventually_all.2 fun j => ?_
    filter_upwards [(hc (f j) (hf j) (k j) (q j) (p j) (hp j) C hC η hη0).filter_mono
      (posLimit_le I a), eventually_positive I a] with x hx hpos g hg v hv hvf
    refine (hx hpos g hg v hv hvf).trans ?_
    nlinarith [hdist j]
  filter_upwards [hB, hcur, (hTlim.norm_lim hs).eventually (gt_mem_nhds hTn),
    (eventually_regular hI).filter_mono (posLimit_le I a), Filter.Eventually.filter_mono
      (posLimit_le I a) hg, eventually_positive I a] with x hxB hxc hxT hreg hmod hpos
  obtain ⟨ω, hω, hωΩ, -⟩ := hpos.1.2
  have hΩm : x.Ω ∈ physSpace x.K x.J x.N := ground_mem_physSpace hpos.1
  have hQm := weylSum_mem (I := x.J) x.D c hw hΩm
  obtain ⟨hQb, hQF⟩ := weylSum_multiple x.D c hw x.Ω
  obtain ⟨u, hu, huv, hueq, huen⟩ := resolvent_equation hmod.1 hr hQm
  obtain ⟨G, -, hGb, hGF⟩ := resolvent_sup hreg hmod.1 hpos hr hQb hQm hQF
  obtain ⟨hPb, hPF⟩ := weylSum_multiple x.D d hf x.Ω
  set P : GraphSpace x.K x.N := ∑ j, d j • phaseGraph x.D (hf j) ω with hP
  have hPm : P ∈ formDomain x.K x.J x.N :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (phaseGraph_mem x.D (hf j) hω)
  have hPv : P .value = weylSum x.D d f x.Ω := by
    have h : P .value = ∑ j, d j • phaseGraph x.D (hf j) ω .value := by
      simp [hP, WithLp.ofLp_sum, Finset.sum_apply]
    rw [h, weylSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change d j • weyl x.D (f j) (ω .value) = _
    rw [hωΩ]
  set g : GraphSpace x.K x.N := u - P with hgdef
  have hgm : g ∈ formDomain x.K x.J x.N := Submodule.sub_mem _ hu hPm
  have hgv : g .value = funcH x.J (resFun r) (weylSum x.D c w x.Ω) - weylSum x.D d f x.Ω := by
    rw [hgdef, PiLp.sub_apply, huv, hPv]; rfl
  have hQn : ‖weylSum x.D c w x.Ω‖ ≤ M := by
    have h1 : ‖weylSum x.D c w x.Ω‖ ≤ A * ‖x.Ω‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [hQF] with y hy
      rw [hy, norm_mul]
      exact mul_le_mul_of_nonneg_right (hQb y) (norm_nonneg _)
    rw [hpos.1.1, mul_one] at h1
    linarith
  have hgt : IsBoundedTest x C g := by
    refine ⟨hgm, ⟨fun y => G y - ∑ j, d j * Complex.exp (field x.D (f j) y * Complex.I),
      fun y => ?_, ?_⟩, ?_⟩
    · refine (norm_sub_le _ _).trans ((add_le_add (hGb y) (hPb y)).trans ?_)
      have : 0 ≤ 2 * (M ^ 2 / r) + 2 * |B| := by positivity
      rw [hCdef, div_eq_mul_inv]
      linarith
    · rw [hgv]
      filter_upwards [Lp.coeFn_sub (funcH x.J (resFun r) (weylSum x.D c w x.Ω))
        (weylSum x.D d f x.Ω), hGF, hPF] with y a1 a2 a3
      have a2' : funcH x.J (resFun r) (weylSum x.D c w x.Ω) y = G y * x.Ω y := a2
      rw [a1, Pi.sub_apply, a2', a3, sub_mul]
    · have h1 : excess x.J u ≤ M ^ 2 / r := by
        refine huen.trans ?_
        gcongr
      have h2 : excess x.J P ≤ |B| := (hxB ω hω hωΩ).trans (le_abs_self B)
      have h3 := excess_sub_le (I := x.J) hu hPm
      have h4 : 0 ≤ A * r⁻¹ + A' := by positivity
      change excess x.J g ≤ C
      rw [hCdef]
      linarith
  -- the form of `r + H` on the difference
  set Tx := weylSum x.D c w x.Ω - ∑ j, d j • ((r : ℂ) • weyl x.D (f j) x.Ω +
    currentTarget x.D (f j) (q j) (p j) x.Ω) with hTx
  have hform : shiftForm x.J r g g = ⟪g .value, Tx⟫_ℂ - ∑ j, d j *
      currentError x.J g (phaseGraph x.D (hf j) ω) (currentTarget x.D (f j) (q j) (p j) x.Ω) := by
    have h1 : shiftForm x.J r g u = ⟪g .value, weylSum x.D c w x.Ω⟫_ℂ := hueq g hgm
    have h2 : ∀ j, shiftForm x.J r g (phaseGraph x.D (hf j) ω) =
        ⟪g .value, (r : ℂ) • weyl x.D (f j) x.Ω + currentTarget x.D (f j) (q j) (p j) x.Ω⟫_ℂ +
        currentError x.J g (phaseGraph x.D (hf j) ω) (currentTarget x.D (f j) (q j) (p j) x.Ω) :=
      fun j => by
        have h3 : phaseGraph x.D (hf j) ω .value = weyl x.D (f j) x.Ω := by rw [← hωΩ]; rfl
        rw [shiftForm, currentError, valueOf, valueOf, h3, inner_add_right, inner_smul_right]
        push_cast
        ring
    conv_lhs => rw [hgdef]
    rw [← hgdef, shiftForm_sub, h1, hP, shiftForm_sum]
    simp_rw [h2]
    rw [hTx, inner_sub_right, inner_sum]
    simp only [inner_smul_right, mul_add, Finset.sum_add_distrib]
    ring
  have hlow : r * ‖g .value‖ ^ 2 ≤ ‖g .value‖ * (r * ε / 2) + r * ε ^ 2 / 4 := by
    have h1 := shiftForm_self (I := x.J) r g
    have h2 := excess_nonneg (I := x.J) hgm
    have h3 : (shiftForm x.J r g g).re ≤ ‖g .value‖ * (r * ε / 2) + r * ε ^ 2 / 4 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [hform]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hxT.le (norm_nonneg _))
      · refine (norm_sum_le _ _).trans (le_trans ?_ hη2)
        rw [hA', Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left (hxc j g hgt _ (phaseGraph_mem x.D (hf j) hω) ?_)
          (norm_nonneg _)
        rw [← hωΩ]; rfl
    linarith
  rw [← hgv]
  by_contra hcon
  have hge : ε ≤ ‖g .value‖ := not_lt.1 hcon
  have h5 : ‖g .value‖ ^ 2 ≤ ‖g .value‖ * ε / 2 + ε ^ 2 / 4 := by
    have h6 : r * ‖g .value‖ ^ 2 ≤ r * (‖g .value‖ * ε / 2 + ε ^ 2 / 4) := by linarith
    exact le_of_mul_le_mul_left h6 hr
  nlinarith

end LandauDrag.StrongProof
