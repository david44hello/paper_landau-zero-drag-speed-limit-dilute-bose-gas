-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DrivenCurve
public import LandauDrag.Targets.DrivenStep

@[expose] public section

/-!
# The driven state converges along a finite time mesh

On each step of a finite mesh the driven state is compared with a segment between two resolvents of
Weyl sums. The residual converges strongly at every time, and it is equicontinuous in time along the
gas limit, so finitely many times control it on the whole step.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DrivenProof

open StaticProof CurrentProof StrongProof

/-! ### Differences of a drive are uniformly bounded tests -/

section Drive

variable {f : ℝ → (Fin 3 → ℝ) → ℝ}

theorem drive_bounded (hf : IsDrive f) (T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, ∀ x, |f t x| ≤ M := by
  obtain ⟨R, hR⟩ := hf.2 T
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Fin 3 → ℝ) R)).exists_bound_of_continuousOn
    (f := fun p : ℝ × (Fin 3 → ℝ) => f p.1 p.2) (s := Set.Icc 0 T ×ˢ Metric.closedBall 0 R)
    hf.1.continuous.continuousOn
  refine ⟨|M|, abs_nonneg _, fun t ht x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : Fin 3 → ℝ) R
  · exact (hM (t, x) ⟨ht, hx⟩).trans (le_abs_self M)
  · rw [mem_closedBall_zero_iff, not_le] at hx
    rw [hR t ht x (hx.trans_le (Drag.norm_le_eucl x)), abs_zero]
    exact abs_nonneg _

theorem fderiv_drive (hf : IsDrive f) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) (b : Fin 3) (x : Fin 3 → ℝ) :
    fderiv ℝ (f t) x (Pi.single b 1) = Drag.spaceDeriv b f t x := by
  have hd : DifferentiableAt ℝ (f t) x := (hf.isTest ht).1.differentiable (by simp) x
  rw [← hd.lineDeriv_eq_fderiv]
  exact (Drag.hasLineDerivAt_drive hf b t x).lineDeriv

theorem testBound_diff (hf : IsDrive f) (T : ℝ) : ∃ R > 0, ∃ B > 0, ∀ s ∈ Set.Icc 0 T,
    ∀ t ∈ Set.Icc 0 T, TestBound R B (f s - f t) := by
  obtain ⟨R, hR⟩ := hf.2 T
  obtain ⟨M, hM0, hM⟩ := drive_bounded hf T
  choose M' hM'0 hM' using fun b => drive_bounded (Drag.isDrive_spaceDeriv hf b) T
  have hsum : ∀ b, M' b ≤ ∑ b, M' b := fun b =>
    Finset.single_le_sum (f := M') (fun b _ => hM'0 b) (Finset.mem_univ b)
  have hS : 0 ≤ ∑ b, M' b := Finset.sum_nonneg fun b _ => hM'0 b
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), 2 * M + 2 * ∑ b, M' b + 1,
    by positivity, fun s hs t ht => ⟨isTest_sub (hf.isTest ht) (hf.isTest hs), fun x hx => ?_,
      fun x => ?_, fun x b => ?_⟩⟩
  · have h := (le_max_left R 1).trans_lt hx
    rw [Pi.sub_apply, hR s hs x h, hR t ht x h, sub_zero]
  · rw [Pi.sub_apply]
    exact (abs_sub _ _).trans (by linarith [hM s hs x, hM t ht x])
  · have d1 : DifferentiableAt ℝ (f s) x := (hf.isTest hs).1.differentiable (by simp) x
    have d2 : DifferentiableAt ℝ (f t) x := (hf.isTest ht).1.differentiable (by simp) x
    rw [fderiv_sub d1 d2, ContinuousLinearMap.sub_apply, fderiv_drive hf hs, fderiv_drive hf ht]
    exact (abs_sub _ _).trans (by linarith [hM' b s hs x, hM' b t ht x, hsum b])

/-- The fields of a drive at two close times are close on the ground vector, uniformly along the
gas limit. -/
theorem field_diff_small {I : Interaction} {a : ℝ} (hs : StaticLaw I a) (hf : IsDrive f) {T : ℝ}
    {u : ℝ → Lp ℂ 2 dbar} (cu : Continuous u) (hu : ∀ s ∈ Set.Icc 0 T, u s = oneParticle (f s))
    {κ : ℝ} (hκ : 0 < κ) : ∃ ρ > 0, ∀ᶠ x in posLimit I a, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      |s - t| < ρ → ‖fieldOp x.D (f s - f t) x.Ω‖ ≤ κ := by
  obtain ⟨R, hR, B, hB, hRB⟩ := testBound_diff hf T
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous
    cu.continuousOn
  obtain ⟨ρ, hρ, h1⟩ := Metric.uniformContinuousOn_iff.1 huc (κ / 2) (half_pos hκ)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [(hs R hR B hB (κ ^ 2 / 2) (by positivity)).filter_mono (posLimit_le I a)]
    with x hx s hs' t ht hst
  have h2 := (hx _ (hRB s hs' t ht)).2
  have h3 := h1 s hs' t ht (by rwa [Real.dist_eq])
  rw [dist_eq_norm, hu s hs', hu t ht, ← oneParticle_sub (hf.isTest ht) (hf.isTest hs')] at h3
  have h4 : groundMean x (fun y => (field x.D (f s - f t) y ^ 2 : ℝ)) =
      ((‖fieldOp x.D (f s - f t) x.Ω‖ ^ 2 : ℝ) : ℂ) :=
    (mean_sq x.D (hRB s hs' t ht).1 x.Ω).symm
  rw [h4, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
  have h5 := (abs_lt.1 h2).2
  refine le_of_sq_le_sq ?_ hκ.le
  nlinarith [norm_nonneg (oneParticle (f s - f t))]

theorem fieldOp_sub {L : ℝ} [Fact (0 < L)] {N : ℕ} (D : ℝ) {g h : (Fin 3 → ℝ) → ℝ} (hg : IsTest g)
    (hh : IsTest h) (Φ : H (L := L) N) : fieldOp D g Φ - fieldOp D h Φ = fieldOp D (g - h) Φ := by
  ext1
  filter_upwards [Lp.coeFn_sub (fieldOp D g Φ) (fieldOp D h Φ), fieldOp_coe D hg Φ,
    fieldOp_coe D hh Φ, fieldOp_coe D (isTest_sub hh hg) Φ] with y a1 a2 a3 a4
  have h1 := field_add D (isTest_sub hh hg) hh y
  rw [sub_add_cancel] at h1
  rw [a1, Pi.sub_apply, a2, a3, a4, h1]
  push_cast
  ring

end Drive

/-! ### From finitely many times to all times -/

theorem eventually_uniform {ι : Type*} {l : Filter ι} {φ : ι → ℝ → ℝ} {S : Set ℝ} (hS : IsCompact S)
    {δ κ : ℝ} (h1 : ∀ s ∈ S, ∀ᶠ x in l, φ x s < δ)
    (h2 : ∃ ρ > 0, ∀ᶠ x in l, ∀ s ∈ S, ∀ t ∈ S, |s - t| < ρ → φ x s ≤ φ x t + κ) :
    ∀ᶠ x in l, ∀ s ∈ S, φ x s < δ + κ := by
  obtain ⟨ρ, hρ, h2⟩ := h2
  obtain ⟨t, htS, hfin, hcov⟩ := hS.finite_cover_balls hρ
  have h3 : ∀ᶠ x in l, ∀ r ∈ t, φ x r < δ := (eventually_all_finite hfin).2 fun r hr => h1 r (htS hr)
  filter_upwards [h2, h3] with x a1 a2 s hs
  obtain ⟨r, hr, hsr⟩ := Set.mem_iUnion₂.1 (hcov hs)
  rw [Metric.mem_ball, Real.dist_eq] at hsr
  linarith [a1 s hs r (htS hr) hsr, a2 r hr]

/-! ### The comparison -/

section Main

variable {I : Interaction} {a : ℝ} {f : ℝ → (Fin 3 → ℝ) → ℝ} {z u y v : ℝ → Lp ℂ 2 dbar}

theorem norm_smul_I (h : ℝ) (hh : 0 ≤ h) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (x : G) :
    ‖(Complex.I * (h : ℂ)) • x‖ = h * ‖x‖ := by
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hh]

/-- The velocity of the limiting state on one step, up to the modulus of continuity. -/
theorem velocity_close (h : IsAmp z u y) {p q δ : ℝ} (hpq : p < q) {σ s : ℝ}
    (hV : ∀ r ∈ Set.Icc p q, ‖velC z u y σ s - velC z u y r r‖ ≤ δ) :
    ‖velC z u y σ s - (Complex.I * ((q - p)⁻¹ : ℝ)) • (stateC z u q - stateC z u p)‖ ≤ δ := by
  have hqp : 0 < q - p := sub_pos.2 hpq
  have hc : Continuous fun r => velC z u y r r := by
    have hd : Continuous fun r : ℝ => ((r, r) : ℝ × ℝ) := continuous_id.prodMk continuous_id
    have hv := h.continuous_vel.comp hd
    exact hv
  have e1 : (Complex.I * ((q - p)⁻¹ : ℝ)) • (stateC z u q - stateC z u p) =
      (((q - p)⁻¹ : ℝ) : ℂ) • ∫ r in p..q, velC z u y r r := by
    rw [h.increment, smul_neg, smul_smul, ← neg_smul]
    congr 1
    linear_combination (-((q - p)⁻¹ : ℝ) : ℂ) * Complex.I_mul_I
  have e2 : velC z u y σ s = (((q - p)⁻¹ : ℝ) : ℂ) • ∫ _r in p..q, velC z u y σ s := by
    rw [intervalIntegral.integral_const]
    change _ = (((q - p)⁻¹ : ℝ) : ℂ) • (((q - p : ℝ) : ℂ) • velC z u y σ s)
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hqp.ne', Complex.ofReal_one, one_smul]
  have e3 : velC z u y σ s - (((q - p)⁻¹ : ℝ) : ℂ) • ∫ r in p..q, velC z u y r r =
      (((q - p)⁻¹ : ℝ) : ℂ) • ∫ r in p..q, (velC z u y σ s - velC z u y r r) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), smul_sub, ← e2]
  rw [e1, e3, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hqp.le),
    inv_mul_le_iff₀ hqp]
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (C := δ)
    (f := fun r => velC z u y σ s - velC z u y r r) fun r hr => by
      rw [Set.uIoc_of_le hpq.le] at hr
      exact hV r (Set.Ioc_subset_Icc_self hr)
  rwa [abs_of_pos hqp, mul_comm] at h4

/-- One vector of the approximation: a Weyl sum `P` close to `(1 + H_G) F_s`. -/
structure Node (z u y : ℝ → Lp ℂ 2 dbar) (η s : ℝ) where
  n : ℕ
  c : Fin n → ℂ
  w : Fin n → (Fin 3 → ℝ) → ℝ
  test : ∀ j, IsTest (w j)
  close : ‖coreC z u y s - sumVec c w‖ < η

namespace Node

variable {η s : ℝ}

/-- The Weyl sum at a gas point. -/
def vec (P : Node z u y η s) (x : GasPoint) : H (L := x.K) x.N := weylSum x.D P.c P.w x.Ω

/-- Its limit. -/
def lim (P : Node z u y η s) : FockSpace := sumVec P.c P.w

/-- The resolvent of the limit. -/
def res (P : Node z u y η s) : FockSpace := fop (resFun 1) P.lim

theorem bos (P : Node z u y η s) : Bos P.lim := isBosonic_sumVec _ _

theorem res_close (h : IsAmp z u y) (P : Node z u y η s) : ‖stateC z u s - P.res‖ ≤ η := by
  rw [← h.res_core, res, ← fop_sub (isMul_res one_pos)]
  refine (norm_fop_le (isMul_res one_pos) _).trans ?_
  rw [inv_one, one_mul]
  exact P.close.le

theorem sl_vec (P : Node z u y η s) : SL I a P.vec P.lim := sl_sum P.c P.test

theorem sl_res (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a) (hc : CurrentLaw I a)
    (P : Node z u y η s) : SL I a (fun x => resH x.J (P.vec x)) P.res :=
  resolvent_strong hI hg hs hc one_pos P.c P.test

end Node

/-- The residual at one end of a step at a gas point. -/
def residual (f : ℝ → (Fin 3 → ℝ) → ℝ) (h : ℝ) {η s s₀ s₁ : ℝ} (P : Node z u y η s)
    (P₀ : Node z u y η s₀) (P₁ : Node z u y η s₁) (x : GasPoint) (σ : ℝ) : H (L := x.K) x.N :=
  (P.vec x - resH x.J (P.vec x)) + fieldOp x.D (f σ) (resH x.J (P.vec x)) -
    (Complex.I * (h⁻¹ : ℝ)) • (resH x.J (P₁.vec x) - resH x.J (P₀.vec x))

/-- **The residual is small on a whole step**, along the gas limit. -/
theorem residual_small (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a)
    (hc : CurrentLaw I a) (hf : IsDrive f) {T : ℝ} (hA : IsAmp z u y)
    (hu : ∀ s ∈ Set.Icc 0 T, u s = oneParticle (f s)) (hv : ∀ s, IsRoot (u s) (v s)) {B : ℝ}
    (hB : ∀ s, ‖u s‖ ≤ B ∧ ‖v s‖ ≤ B) {p q δ η : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T)
    (hδ : 0 < δ) (hη : (2 * (q - p)⁻¹ + 2 + 3 * B) * η ≤ δ) {s : ℝ}
    (hV : ∀ σ ∈ Set.Icc p q, ∀ r ∈ Set.Icc p q, ‖velC z u y σ s - velC z u y r r‖ ≤ δ)
    (P : Node z u y η s) (P₀ : Node z u y η p) (P₁ : Node z u y η q) :
    ∀ᶠ x in posLimit I a, ∀ σ ∈ Set.Icc p q, ‖residual f (q - p) P P₀ P₁ x σ‖ < 4 * δ := by
  have hqp : 0 < q - p := sub_pos.2 hpq
  have hh : 0 ≤ (q - p)⁻¹ := (inv_pos.2 hqp).le
  have hη0 : 0 ≤ η := (norm_nonneg _).trans P.close.le
  have hsub : Set.Icc p q ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hp hq
  choose Y hY _ _ _ using fun σ : ℝ => exists_field (hv σ) P.bos
  -- the limit of the residual is small
  have hlim : ∀ σ ∈ Set.Icc p q, ‖(P.lim - P.res) + Y σ -
      (Complex.I * ((q - p)⁻¹ : ℝ)) • (P₁.res - P₀.res)‖ ≤ 2 * δ := fun σ hσ => by
    have h1 := velocity_close hA hpq (hV σ hσ)
    have h2 : ‖Y σ - fieldC z u σ s‖ ≤ 3 * B * η := by
      have h3 := field_close (hv σ) P.bos (bos_core (z := z) (u := u) (y := y) s) (hY σ)
        (x' := fieldC z u σ s) (by rw [hA.res_core]; exact field_state σ s)
      refine h3.trans ?_
      have h4 : ‖P.lim - coreC z u y s‖ ≤ η := by rw [norm_sub_rev]; exact P.close.le
      refine mul_le_mul ?_ h4 (norm_nonneg _) ?_
      · linarith [(hB σ).1, (hB σ).2]
      · linarith [(hB σ).1, norm_nonneg (u σ)]
    have h5 := P.res_close hA
    have h6 := P₀.res_close hA
    have h7 := P₁.res_close hA
    have h8 := P.close.le
    have e : (P.lim - P.res) + Y σ - (Complex.I * ((q - p)⁻¹ : ℝ)) • (P₁.res - P₀.res) =
        (velC z u y σ s - (Complex.I * ((q - p)⁻¹ : ℝ)) • (stateC z u q - stateC z u p)) +
          (-(coreC z u y s - P.lim) + (stateC z u s - P.res) + (Y σ - fieldC z u σ s) +
            (Complex.I * ((q - p)⁻¹ : ℝ)) • ((stateC z u q - P₁.res) - (stateC z u p - P₀.res))) := by
      rw [velC, coreC]
      module
    rw [e]
    have h9 : ‖(stateC z u q - P₁.res) - (stateC z u p - P₀.res)‖ ≤ 2 * η :=
      (norm_sub_le _ _).trans (by linarith)
    calc _ ≤ δ + (η + η + 3 * B * η + (q - p)⁻¹ * (2 * η)) := by
          refine (norm_add_le _ _).trans (add_le_add h1 ?_)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ h5)) h2)
            rw [norm_neg]; exact h8
          · rw [norm_smul_I _ hh]
            exact mul_le_mul_of_nonneg_left h9 hh
      _ ≤ 2 * δ := by nlinarith
  -- strong convergence at every time
  have hpt : ∀ σ ∈ Set.Icc p q, ∀ᶠ x in posLimit I a, ‖residual f (q - p) P P₀ P₁ x σ‖ < 3 * δ :=
    fun σ hσ => by
      have h1 : SL I a (fun x => fieldOp x.D (f σ) (resH x.J (P.vec x))) (Y σ) :=
        sl_field_resolvent hI hg hs hc (hf.isTest (hsub hσ)) P.c P.test
          (by rw [← hu σ (hsub hσ)]; exact hY σ)
      have h2 := ((P.sl_vec (I := I) (a := a)).sub (P.sl_res hI hg hs hc)).add h1
      have h3 := h2.sub (((P₁.sl_res hI hg hs hc).sub (P₀.sl_res hI hg hs hc)).smul
        (Complex.I * ((q - p)⁻¹ : ℝ)))
      exact (h3.norm_lim hs).eventually (gt_mem_nhds ((hlim σ hσ).trans_lt (by linarith)))
  -- equicontinuity in time
  set A : ℝ := ∑ j, ‖P.c j‖ with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h34 : 4 * δ = 3 * δ + δ := by ring
  rw [h34]
  refine eventually_uniform (φ := fun x σ => ‖residual f (q - p) P P₀ P₁ x σ‖) isCompact_Icc hpt ?_
  obtain ⟨ρ, hρ, h1⟩ := field_diff_small (I := I) (a := a) hs hf hA.cu hu
    (κ := δ / (A + 1)) (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [h1, eventually_multiple hI hg P.c P.test] with x a1 ⟨G, hG, hGR⟩ σ hσ τ hτ hστ
  have b1 := a1 σ (hsub hσ) τ (hsub hτ) hστ
  have tσ := hf.isTest (hsub hσ)
  have tτ := hf.isTest (hsub hτ)
  have b2 := field_multiple' x.D (isTest_sub tτ tσ) hG hGR
  have b3 : residual f (q - p) P P₀ P₁ x σ - residual f (q - p) P P₀ P₁ x τ =
      fieldOp x.D (f σ - f τ) (resH x.J (P.vec x)) := by
    rw [← fieldOp_sub x.D tσ tτ, residual, residual]
    abel
  have b4 : A * ‖fieldOp x.D (f σ - f τ) x.Ω‖ ≤ δ := by
    rw [le_div_iff₀ (by positivity)] at b1
    nlinarith [norm_nonneg (fieldOp x.D (f σ - f τ) x.Ω)]
  have b5 := norm_sub_norm_le (residual f (q - p) P P₀ P₁ x σ) (residual f (q - p) P P₀ P₁ x τ)
  rw [b3] at b5
  have b6 : ‖fieldOp x.D (f σ - f τ) (resH x.J (P.vec x))‖ ≤ δ := b2.trans b4
  linarith

/-- The driven state starts at the ground vector. -/
theorem driven_zero {L : ℝ} [Fact (0 < L)] {N : ℕ} {J : Interaction} {D T : ℝ} (hT : 0 ≤ T)
    {Ω : H (L := L) N} (hΩ : IsGround J Ω) {F : ℝ → H (L := L) N} (hF : IsDriven J D f T Ω F) :
    F 0 = Ω := by
  rw [hF.2 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same, smul_zero, sub_zero, evolve_ground hΩ]

theorem exists_node (z u y : ℝ → Lp ℂ 2 dbar) {η : ℝ} (hη : 0 < η) (s : ℝ) : Nonempty (Node z u y η s) := by
  obtain ⟨n, c, w, hw, h⟩ := weyl_approx (bos_core (z := z) (u := u) (y := y) s) hη
  exact ⟨⟨n, c, w, hw, h⟩⟩

/-- **The driven state converges strongly** at a positive time. -/
theorem driven_close (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a)
    (hc : CurrentLaw I a) (hf : IsDrive f) {T t : ℝ} (ht : 0 < t) (htT : t ≤ T) (hA : IsAmp z u y)
    (hu : ∀ s ∈ Set.Icc 0 T, u s = oneParticle (f s)) (hv : ∀ s, IsRoot (u s) (v s)) {B : ℝ}
    (hB : ∀ s, ‖u s‖ ≤ B ∧ ‖v s‖ ≤ B) (hz : z 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ), (∀ j, IsTest (w j)) ∧
      ‖stateC z u t - sumVec c w‖ < ε ∧
      ∀ᶠ x in posLimit I a, ∀ F, IsDriven x.J x.D f T x.Ω F → ‖F t - weylSum x.D c w x.Ω‖ < ε := by
  have hT : 0 ≤ T := ht.le.trans htT
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  set δ : ℝ := ε / (16 * (t + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδt : 4 * δ * t ≤ ε / 4 := by
    rw [hδdef, mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the mesh
  have hK : IsCompact (Set.Icc 0 T ×ˢ Set.Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨ρ, hρ, hVρ⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hA.continuous_vel.continuousOn) δ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (t / ρ)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  set h : ℝ := t / M with hh
  have hh0 : 0 < h := by positivity
  have hhρ : h < ρ := by
    rw [hh, div_lt_iff₀ hM0, mul_comm]
    exact (div_lt_iff₀ hρ).1 hM
  set s : ℕ → ℝ := fun i => i * h with hsdef
  have hsM : s M = t := by rw [hsdef]; simp only; rw [hh]; field_simp
  have hstep : ∀ i, s (i + 1) - s i = h := fun i => by rw [hsdef]; push_cast; ring
  have hs0 : ∀ i, 0 ≤ s i := fun i => by rw [hsdef]; positivity
  have hsT : ∀ i, i ≤ M → s i ≤ T := fun i hi => by
    refine le_trans ?_ (hsM.le.trans htT)
    rw [hsdef]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh0.le
  set η : ℝ := min (ε / 16) (δ / (2 * h⁻¹ + 2 + 3 * B)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ ε / 16 := min_le_left _ _
  have hη2 : (2 * h⁻¹ + 2 + 3 * B) * η ≤ δ := by
    have h1 : η ≤ δ / (2 * h⁻¹ + 2 + 3 * B) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have node : ∀ i : ℕ, Node z u y η (s i) := fun i => (exists_node z u y hη (s i)).some
  -- the residuals on all steps
  have hres : ∀ i < M, ∀ᶠ x in posLimit I a, ∀ σ ∈ Set.Icc (s i) (s (i + 1)),
      ‖residual f (s (i + 1) - s i) (node i) (node i) (node (i + 1)) x σ‖ < 4 * δ ∧
      ‖residual f (s (i + 1) - s i) (node (i + 1)) (node i) (node (i + 1)) x σ‖ < 4 * δ :=
    fun i hi => by
      have hlt : s i < s (i + 1) := by linarith [hstep i]
      have hT1 := hsT (i + 1) hi
      have hin : ∀ r ∈ Set.Icc (s i) (s (i + 1)), r ∈ Set.Icc 0 T := fun r hr =>
        ⟨(hs0 i).trans hr.1, hr.2.trans hT1⟩
      have hVV : ∀ s' ∈ Set.Icc (s i) (s (i + 1)), ∀ σ ∈ Set.Icc (s i) (s (i + 1)),
          ∀ r ∈ Set.Icc (s i) (s (i + 1)), ‖velC z u y σ s' - velC z u y r r‖ ≤ δ :=
        fun s' hs' σ hσ r hr => by
          have hd : ∀ b ∈ Set.Icc (s i) (s (i + 1)), dist b r < ρ := fun b hb => by
            rw [Real.dist_eq]
            refine lt_of_le_of_lt ?_ hhρ
            rw [abs_le]
            constructor <;> linarith [hb.1, hb.2, hr.1, hr.2, hstep i]
          have h1 := hVρ (σ, s') ⟨hin σ hσ, hin s' hs'⟩ (r, r) ⟨hin r hr, hin r hr⟩ (by
            rw [Prod.dist_eq]
            exact max_lt (hd σ hσ) (hd s' hs'))
          rw [dist_eq_norm] at h1
          exact h1.le
      have hη3 : (2 * (s (i + 1) - s i)⁻¹ + 2 + 3 * B) * η ≤ δ := by rw [hstep]; exact hη2
      filter_upwards [residual_small hI hg hs hc hf hA hu hv hB (hs0 i) hlt hT1 hδ hη3
          (hVV (s i) ⟨le_rfl, hlt.le⟩) (node i) (node i) (node (i + 1)),
        residual_small hI hg hs hc hf hA hu hv hB (hs0 i) hlt hT1 hδ hη3
          (hVV (s (i + 1)) ⟨hlt.le, le_rfl⟩) (node (i + 1)) (node i) (node (i + 1))]
        with x a1 a2 σ hσ
      exact ⟨a1 σ hσ, a2 σ hσ⟩
  have hall : ∀ᶠ x in posLimit I a, ∀ i ∈ Finset.range M, ∀ σ ∈ Set.Icc (s i) (s (i + 1)),
      ‖residual f (s (i + 1) - s i) (node i) (node i) (node (i + 1)) x σ‖ < 4 * δ ∧
      ‖residual f (s (i + 1) - s i) (node (i + 1)) (node i) (node (i + 1)) x σ‖ < 4 * δ :=
    (Filter.eventually_all_finset _).2 fun i hi => hres i (Finset.mem_range.1 hi)
  -- the start
  have hstart : ∀ᶠ x in posLimit I a, ‖x.Ω - resH x.J ((node 0).vec x)‖ < 2 * η := by
    have h1 : SL I a (fun x => x.Ω) (fvec 0) := by
      rw [← strongLim_iff, fvec_coe, coherentState_zero]
      exact strongLim_ground I a
    have h2 : stateC z u (s 0) = fvec 0 := by
      have e0 : s 0 = 0 := by rw [hsdef]; simp
      rw [e0, stateC, hz, phaseC, intervalIntegral.integral_same]
      simp
    have h3 := (node 0).res_close hA
    rw [h2] at h3
    exact ((h1.sub ((node 0).sl_res hI hg hs hc)).norm_lim hs).eventually
      (gt_mem_nhds (h3.trans_lt (by linarith)))
  -- the end
  obtain ⟨n, c, w, hw, e1, e2⟩ := (node M).sl_res (I := I) (a := a) hI hg hs hc (ε / 4) (by positivity)
  refine ⟨n, c, w, hw, ?_, ?_⟩
  · have h0 : stateC z u t = stateC z u (s M) := by rw [hsM]
    have h1 : ‖stateC z u t - (node M).res‖ ≤ η := by rw [h0]; exact (node M).res_close hA
    calc ‖stateC z u t - sumVec c w‖ = ‖(stateC z u t - (node M).res) + ((node M).res - sumVec c w)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ η + ε / 4 := (norm_add_le _ _).trans (add_le_add h1 e1.le)
      _ < ε := by linarith
  filter_upwards [hall, hstart, e2, Filter.Eventually.filter_mono (posLimit_le I a) hg,
    eventually_positive I a] with x a1 a2 a3 hmod hpos F hF
  have hΩ := ground_mem_physSpace hpos.1
  have hmem : ∀ i, (node i).vec x ∈ physSpace x.K x.J x.N := fun i =>
    weylSum_mem x.D (node i).c (node i).test hΩ
  have hind : ∀ i ≤ M, ‖F (s i) - resH x.J ((node i).vec x)‖ ≤ 2 * η + 4 * δ * s i := fun i => by
    induction i with
    | zero =>
      intro _
      have e0 : s 0 = 0 := by rw [hsdef]; simp
      have e4 : F (s 0) = x.Ω := by rw [e0]; exact driven_zero hT hpos.1 hF
      rw [e4]
      have e5 : 0 ≤ 4 * δ * s 0 := mul_nonneg (by positivity) (hs0 0)
      linarith
    | succ i ih =>
      intro hi
      have hlt : s i < s (i + 1) := by linarith [hstep i]
      have h1 := driven_step hmod.1 x.D hf hΩ hF (hs0 i) hlt (hsT (i + 1) hi) (hmem i)
        (hmem (i + 1)) (ε := 4 * δ)
        (fun σ hσ => (a1 i (Finset.mem_range.2 hi) σ hσ).1.le)
        (fun σ hσ => (a1 i (Finset.mem_range.2 hi) σ hσ).2.le)
      have h2 := ih (by omega)
      linarith
  have h0 : F t = F (s M) := by rw [hsM]
  have h1 : ‖F t - resH x.J ((node M).vec x)‖ ≤ 2 * η + 4 * δ * t := by
    rw [h0]
    exact (hind M le_rfl).trans (by rw [hsM])
  calc ‖F t - weylSum x.D c w x.Ω‖ = ‖(F t - resH x.J ((node M).vec x)) +
        (resH x.J ((node M).vec x) - weylSum x.D c w x.Ω)‖ := by rw [sub_add_sub_cancel]
    _ ≤ (2 * η + 4 * δ * t) + ε / 4 := (norm_add_le _ _).trans (add_le_add h1 a3.le)
    _ < ε := by linarith

end Main

end LandauDrag.DrivenProof
