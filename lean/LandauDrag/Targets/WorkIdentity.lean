-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.WorkMomentum
public import LandauDrag.Targets.WorkZero

@[expose] public section

/-!
# The identities for energy, momentum and flux of the driven state

The integrated forms of the derivatives computed in the form domain.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.WorkProof

open CurrentProof StaticProof

variable {L : ℝ} [Fact (0 < L)] {N : ℕ} {I : Interaction} {f : ℝ → (Fin 3 → ℝ) → ℝ}

/-- The driven state as a continuous curve in the form domain. -/
structure Curve (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (D : ℝ) (hf : IsDrive f)
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → H (L := L) N) (w : formDomain L I N) (g : ℝ → formDomain L I N) :
    Prop where
  cont : Continuous g
  eq : ∀ t ∈ Set.Icc 0 T, embed L I N (sol (formData hc) w g t) = F t
  source : ∀ t ∈ Set.Icc 0 T, g t = driveForm I D hf hT t (sol (formData hc) w g t)

theorem exists_curve (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (D : ℝ)
    (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {Ω : H (L := L) N} (hΩ : IsGround I Ω)
    {F : ℝ → H (L := L) N} (hF : IsDriven I D f T Ω F) :
    ∃ (w : formDomain L I N) (g : ℝ → formDomain L I N), embed L I N w = Ω ∧ excess w = 0 ∧
      Curve hc D hf hT F w g := by
  obtain ⟨hnorm, w, hw, rfl, hmin⟩ := hΩ
  obtain ⟨g, h1, h2⟩ := exists_form_solution hc D hf hT (w := ⟨w, hw⟩) hF
  refine ⟨⟨w, hw⟩, g, rfl, ?_, ⟨h1, fun t ht => (h2 t ht).1, fun t ht => (h2 t ht).2⟩⟩
  rw [excess_eq, Evo.formEnergy_ground hw hnorm hmin, hnorm]
  ring

section Curve

variable {hc : IsCompactOperator (LandauDrag.resolvent L I N)} {D : ℝ} {hf : IsDrive f} {T : ℝ}
  {hT : 0 ≤ T} {F : ℝ → H (L := L) N} {w : formDomain L I N} {g : ℝ → formDomain L I N}

/-- The mean of the field of a second drive `h` along the curve. -/
def meanC (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (D : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (w : formDomain L I N) (g : ℝ → formDomain L I N) {h : ℝ → (Fin 3 → ℝ) → ℝ} (hh : IsDrive h)
    (s : ℝ) : ℝ :=
  (⟪embed L I N (sol (formData hc) w g s),
    Evo.mulL (driveC N D hh hT s) (embed L I N (sol (formData hc) w g s))⟫_ℂ).re

theorem Curve.continuous_sol (h : Curve hc D hf hT F w g) :
    Continuous (sol (formData hc) w g) := WorkProof.continuous_sol (formData hc) w h.cont

theorem Curve.continuous_mean (h : Curve hc D hf hT F w g) {k : ℝ → (Fin 3 → ℝ) → ℝ}
    (hk : IsDrive k) : Continuous (meanC hc D hT w g hk) := by
  have h1 := (embed L I N).continuous.comp h.continuous_sol
  have h2 : Continuous fun s => Evo.mulL (driveC (L := L) N D hk hT s) :=
    Evo.continuous_mulL.comp (continuous_driveC D hk hT)
  exact Complex.continuous_re.comp (h1.inner (h2.clm_apply h1))

theorem Curve.mean_eq (h : Curve hc D hf hT F w g) {k : ℝ → (Fin 3 → ℝ) → ℝ} (hk : IsDrive k)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    meanC hc D hT w g hk t = (⟪F t, fieldOp D (k t) (F t)⟫_ℂ).re := by
  rw [meanC, h.eq t ht, driveC_eq D hk hT ht]; rfl

/-- The pairing with a multiplier that vanishes at one time. -/
theorem hasDerivAt_vanish {y : ℝ → H (L := L) N} (hy : Continuous y) {k : ℝ → C(Config L N, ℂ)}
    {k' : C(Config L N, ℂ)} {t : ℝ} (hk : HasDerivAt k k' t) (hk0 : k t = 0) :
    HasDerivAt (fun s => (⟪y s, Evo.mulL (k s) (y s)⟫_ℂ).re) (⟪y t, Evo.mulL k' (y t)⟫_ℂ).re t := by
  have hj : Continuous fun p : C(Config L N, ℂ) × H (L := L) N =>
      (⟪p.2, Evo.mulL p.1 p.2⟫_ℂ).re :=
    Complex.continuous_re.comp (continuous_snd.inner
      ((Evo.continuous_mulL.comp continuous_fst).clm_apply continuous_snd))
  rw [hasDerivAt_iff_tendsto_slope] at hk ⊢
  have h1 : Tendsto (fun s => (slope k t s, y s)) (𝓝[≠] t) (𝓝 (k', y t)) :=
    hk.prodMk_nhds (hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ((hj.tendsto _).comp h1).congr fun s => ?_
  have hz : Evo.mulL (0 : C(Config L N, ℂ)) = 0 := map_zero mulLin
  rw [Function.comp_apply, slope_def_module, slope_def_module, hk0, hz, sub_zero,
    ← Complex.coe_smul, mulL_smul_left, inner_smul_right, Complex.re_ofReal_mul]
  simp

/-- **The derivative of the total energy**: only the explicit time dependence contributes. -/
theorem Curve.hasDerivAt_total (h : Curve hc D hf hT F w g) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s => ‖sol (formData hc) w g s‖ ^ 2 + meanC hc D hT w g hf s)
      (meanC hc D hT w g (isDrive_timeD hf) t) t := by
  have ht' := Set.Ioo_subset_Icc_self ht
  set y : ℝ → H (L := L) N := fun s => embed L I N (sol (formData hc) w g s) with hy
  have hyc : Continuous y := (embed L I N).continuous.comp h.continuous_sol
  have h1 := hasDerivAt_energy hc D hf hT w h.cont h.source ht'
  have h2 := hasDerivAt_mult hc D hf hT w h.cont h.source (keeps_drive I D hf hT t)
    (conj_driveC D hf hT t) ht'
  have h3 := hasDerivAt_vanish hyc ((hasDerivAt_driveC (L := L) (N := N) D hf hT ht).sub_const
    (driveC N D hf hT t)) (sub_self _)
  have h4 := h1.add (h2.add h3)
  refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · have h5 : Evo.mulL (driveC (L := L) N D hf hT s) (y s) =
        Evo.mulL (driveC N D hf hT t) (y s) +
          Evo.mulL (driveC N D hf hT s - driveC N D hf hT t) (y s) := by
      rw [← mulL_add_left, add_sub_cancel]
    change ‖sol (formData hc) w g s‖ ^ 2 +
      (⟪y s, Evo.mulL (driveC (L := L) N D hf hT s) (y s)⟫_ℂ).re =
      ‖sol (formData hc) w g s‖ ^ 2 + ((⟪y s, Evo.mulL (driveC N D hf hT t) (y s)⟫_ℂ).re +
        (⟪y s, Evo.mulL (driveC N D hf hT s - driveC N D hf hT t) (y s)⟫_ℂ).re)
    rw [h5, inner_add_right, Complex.add_re]
  · rw [meanC]
    ring

/-- The energy above the ground energy along the curve. -/
theorem Curve.excess_eq (h : Curve hc D hf hT F w g) (hw : IsGround I (embed L I N w))
    (hF : IsDriven I D f T (embed L I N w) F) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    excess (sol (formData hc) w g t) =
      ‖sol (formData hc) w g t‖ ^ 2 - (1 + groundEnergy L I N) := by
  rw [excess, h.eq t ht, driven_norm hc D hf (ground_mem_physSpace hw) hF ht, hw.1]
  ring

/-- The energy moment of the driven state. -/
theorem Curve.mean_energy (h : Curve hc D hf hT F w g) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Integrable Prod.fst (jointLaw I (F t)) ∧
      ∫ q, q.1 ∂jointLaw I (F t) = excess (sol (formData hc) w g t) := by
  rw [← h.eq t ht]; exact mean_excess hc _

theorem Curve.continuous_excess (h : Curve hc D hf hT F w g) :
    Continuous fun s => excess (sol (formData hc) w g s) := by
  have h1 := h.continuous_sol
  exact (h1.norm.pow 2).sub (continuous_const.mul
    (((embed L I N).continuous.comp h1).norm.pow 2))

theorem Curve.continuous_gradMean (h : Curve hc D hf hT F w g)
    {dm : ℝ → Fin N → Fin 3 → C(Config L N, ℂ)} (hdm : ∀ i b, Continuous fun s => dm s i b) :
    Continuous fun s => gradMean (dm s) (embed L I N (sol (formData hc) w g s)) := by
  have h1 := (embed L I N).continuous.comp h.continuous_sol
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun b _ => ?_
  have h2 : Continuous fun s => Evo.mulL (dm s i b) := Evo.continuous_mulL.comp (hdm i b)
  exact ((h2.clm_apply h1).norm).pow 2

theorem Curve.continuous_flux (h : Curve hc D hf hT F w g)
    {dm : ℝ → Fin N → Fin 3 → C(Config L N, ℂ)} (hdm : ∀ i b, Continuous fun s => dm s i b) :
    Continuous fun s => flux (dm s) (sol (formData hc) w g s).1 := by
  have h1 := (embed L I N).continuous.comp h.continuous_sol
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun b _ => ?_
  have h2 : Continuous fun s => Evo.mulL (dm s i b) := Evo.continuous_mulL.comp (hdm i b)
  have h3 : Continuous fun s => (sol (formData hc) w g s).1 (.grad i b) :=
    (PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp h.continuous_sol)
  exact Complex.continuous_im.comp ((h2.clm_apply h1).inner h3)

end Curve

/-! ### The integrated identities -/

omit [Fact (0 < L)] in
theorem abs_integral_le {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hv : Continuous v)
    (h : ∀ r ∈ Set.Ioc a b, |u r| ≤ v r) : |∫ r in a..b, u r| ≤ ∫ r in a..b, v r :=
  intervalIntegral.norm_integral_le_of_norm_le (f := u) (g := v) (μ := volume) hab
    (Eventually.of_forall h) (hv.intervalIntegrable _ _)

section Integrated

variable {D T : ℝ} {Ω : H (L := L) N} {F : ℝ → H (L := L) N}

/-- The work identity. -/
theorem work (hI : I.Regular L N) (hc : IsCompactOperator (LandauDrag.resolvent L I N))
    (hN : D = N / L ^ 3) (hf : IsDrive f) (hΩ : IsGround I Ω) (hF : IsDriven I D f T Ω F) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    Integrable Prod.fst (jointLaw I (F t)) ∧
      ∫ q, q.1 ∂jointLaw I (F t) + (⟪F t, fieldOp D (f t) (F t)⟫_ℂ).re =
        ∫ s in (0 : ℝ)..t, (⟪F s, fieldOp D (timeD f s) (F s)⟫_ℂ).re := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨w, g, rfl, hw0, h⟩ := exists_curve hc D hf hT hΩ hF
  obtain ⟨h1, h2⟩ := h.mean_energy ht
  refine ⟨h1, ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hcm := h.continuous_mean (isDrive_timeD hf)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (f := fun s => ‖sol (formData hc) w g s‖ ^ 2 + meanC hc D hT w g hf s)
    ((h.continuous_sol.norm.pow 2).add (h.continuous_mean hf)).continuousOn
    (fun s hs => h.hasDerivAt_total ⟨hs.1, hs.2.trans_le ht.2⟩) (hcm.intervalIntegrable _ _)
  have hint : ∫ s in (0 : ℝ)..t, (⟪F s, fieldOp D (timeD f s) (F s)⟫_ℂ).re =
      ∫ s in (0 : ℝ)..t, meanC hc D hT w g (isDrive_timeD hf) s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact (h.mean_eq (isDrive_timeD hf) ⟨hs.1, hs.2.trans ht.2⟩).symm
  have hF0 : F 0 = embed L I N w := by rw [← h.eq 0 h0, sol_zero]
  have hm0 : meanC hc D hT w g hf 0 = 0 := by
    rw [h.mean_eq hf h0, hF0]
    exact mean_field_ground hI hΩ hN (hf.isTest h0)
  have he0 : ‖sol (formData hc) w g 0‖ ^ 2 = 1 + groundEnergy L I N := by
    have h3 := h.excess_eq hΩ hF h0
    rw [sol_zero] at h3 ⊢
    linarith
  rw [h2, hint, hftc, h.excess_eq hΩ hF ht, ← h.mean_eq hf ht, hm0, he0]
  ring

/-- The momentum identity. -/
theorem momentum_mean (hI : I.Regular L N) (hc : IsCompactOperator (LandauDrag.resolvent L I N))
    (hf : IsDrive f) (hΩ : IsGround I Ω) (hF : IsDriven I D f T Ω F) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (b : Fin 3) :
    Integrable (fun q : ℝ × Mom => q.2 b) (jointLaw I (F t)) ∧
      ∫ q, q.2 b ∂jointLaw I (F t) =
        -∫ s in (0 : ℝ)..t, (⟪F s, fieldOp D (partialD b (f s)) (F s)⟫_ℂ).re := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨w, g, rfl, hw0, h⟩ := exists_curve hc D hf hT hΩ hF
  have h1 := mean_momentum hc (sol (formData hc) w g t) b
  rw [h.eq t ht] at h1
  refine ⟨h1.1, h1.2.trans ?_⟩
  have hd := Drag.isDrive_spaceDeriv hf b
  have hcm := h.continuous_mean hd
  have hint : ∫ s in (0 : ℝ)..t, (⟪F s, fieldOp D (partialD b (f s)) (F s)⟫_ℂ).re =
      ∫ s in (0 : ℝ)..t, meanC hc D hT w g hd s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [h.mean_eq hd hs', spaceDeriv_eq hf hs']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => (⟪embed L I N (sol (formData hc) w g s),
      totalD L N b (sol (formData hc) w g s).1⟫_ℂ).im)
    (f' := fun s => -meanC hc D hT w g hd s) (a := 0) (b := t)
    (fun s hs => by
      rw [Set.uIcc_of_le ht.1] at hs
      have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      refine (hasDerivAt_momentum hc D hf hT w h.cont h.source b hs').congr_deriv ?_
      rw [h.mean_eq hd hs', spaceDeriv_eq hf hs', h.eq s hs'])
    (hcm.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, sol_zero, totalD_ground hI hΩ w.2 b, Complex.zero_im, sub_zero,
    h.eq t ht] at hftc
  rw [hint, hftc]

/-- **The flux bound** for `ψ(X(k))`. -/
theorem flux_bound_fun (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (hf : IsDrive f)
    (hΩ : IsGround I Ω) (hF : IsDriven I D f T Ω F) {k : (Fin 3 → ℝ) → ℝ} (hk : IsTest k)
    {ψ ψ' : ℝ → ℝ} (hd : ∀ r, HasDerivAt ψ (ψ' r) r) (hψ : Continuous ψ) (hψ' : Continuous ψ')
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    |(⟪F t, Evo.mulL (funC D hk hψ) (F t)⟫_ℂ).re - (⟪F s, Evo.mulL (funC D hk hψ) (F s)⟫_ℂ).re| ≤
      2 * ∫ r in s..t, √(∫ q, q.1 ∂jointLaw I (F r)) *
        √(gradMean (fun i b => funC D hk hψ' * dfield D hk i b) (F r)) := by
  have hT : 0 ≤ T := hs.trans (hst.trans ht)
  obtain ⟨w, g, rfl, hw0, h⟩ := exists_curve hc D hf hT hΩ hF
  set dm : Fin N → Fin 3 → C(Config L N, ℂ) := fun i b => funC D hk hψ' * dfield D hk i b with hdm
  have hs' : s ∈ Set.Icc 0 T := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Set.Icc 0 T := ⟨hs.trans hst, ht⟩
  have hflux := h.continuous_flux (dm := fun _ => dm) fun _ _ => continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => (⟪embed L I N (sol (formData hc) w g s),
      Evo.mulL (funC D hk hψ) (embed L I N (sol (formData hc) w g s))⟫_ℂ).re)
    (f' := fun s => 2 * flux dm (sol (formData hc) w g s).1) (a := s) (b := t)
    (fun r hr => by
      rw [Set.uIcc_of_le hst] at hr
      exact hasDerivAt_mult hc D hf hT w h.cont h.source (keeps_fun D hk hd hψ hψ')
        (fun x => Complex.conj_ofReal _) ⟨hs.trans hr.1, hr.2.trans ht⟩)
    ((continuous_const.mul hflux).intervalIntegrable _ _)
  have hrhs : ∫ r in s..t, √(∫ q, q.1 ∂jointLaw I (F r)) * √(gradMean dm (F r)) =
      ∫ r in s..t, √(excess (sol (formData hc) w g r)) *
        √(gradMean dm (embed L I N (sol (formData hc) w g r))) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hst] at hr
    have hr' : r ∈ Set.Icc 0 T := ⟨hs.trans hr.1, hr.2.trans ht⟩
    rw [(h.mean_energy hr').2, h.eq r hr']
  have hcr : Continuous fun r => √(excess (sol (formData hc) w g r)) *
      √(gradMean dm (embed L I N (sol (formData hc) w g r))) :=
    (h.continuous_excess.sqrt).mul
      ((h.continuous_gradMean (dm := fun _ => dm) fun _ _ => continuous_const).sqrt)
  rw [h.eq t ht', h.eq s hs'] at hftc
  rw [← hftc, hrhs, ← intervalIntegral.integral_const_mul]
  refine abs_integral_le hst (continuous_const.mul hcr) fun r _ => ?_
  rw [abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (flux_le D hk hd hψ hψ' _) zero_le_two

/-- **The growth of the energy.** -/
theorem energy_growth (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (hf : IsDrive f)
    (hΩ : IsGround I Ω) (hF : IsDriven I D f T Ω F) (hT : 0 ≤ T) :
    ∃ e G : ℝ → ℝ, Continuous e ∧ Continuous G ∧ (∀ t ∈ Set.Icc 0 T,
      0 ≤ e t ∧ e t = ∫ q, q.1 ∂jointLaw I (F t)) ∧
      (∀ t (ht : t ∈ Set.Icc 0 T), G t = gradMean (dfield D (hf.isTest ht)) (F t)) ∧
      ∀ t ∈ Set.Icc 0 T, e t ≤ 2 * ∫ r in (0 : ℝ)..t, √(e r) * √(G r) := by
  obtain ⟨w, g, rfl, hw0, h⟩ := exists_curve hc D hf hT hΩ hF
  have hG := h.continuous_gradMean (dm := driveG N D hf hT) (continuous_driveG D hf hT)
  refine ⟨fun s => excess (sol (formData hc) w g s),
    fun s => gradMean (driveG N D hf hT s) (embed L I N (sol (formData hc) w g s)),
    h.continuous_excess, hG, fun t ht => ⟨excess_nonneg _, (h.mean_energy ht).2.symm⟩,
    fun t ht => ?_, fun t ht => ?_⟩
  · simp only
    rw [h.eq t ht]
    congr 1
    funext i b
    exact driveG_eq D hf hT ht i b
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have hflux := h.continuous_flux (dm := driveG N D hf hT) (continuous_driveG D hf hT)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => ‖sol (formData hc) w g s‖ ^ 2)
      (f' := fun s => -(2 * flux (driveG N D hf hT s) (sol (formData hc) w g s).1)) (a := 0) (b := t)
      (fun r hr => by
        rw [Set.uIcc_of_le ht.1] at hr
        exact hasDerivAt_energy hc D hf hT w h.cont h.source ⟨hr.1, hr.2.trans ht.2⟩)
      ((continuous_const.mul hflux).neg.intervalIntegrable _ _)
    have h1 : excess (sol (formData hc) w g t) =
        ∫ s in (0 : ℝ)..t, -(2 * flux (driveG N D hf hT s) (sol (formData hc) w g s).1) := by
      have h2 := h.excess_eq hΩ hF h0
      rw [sol_zero, hw0] at h2
      rw [hftc, h.excess_eq hΩ hF ht, sol_zero]
      linarith
    simp only
    rw [h1, ← intervalIntegral.integral_const_mul]
    refine (le_abs_self _).trans (abs_integral_le ht.1
      (continuous_const.mul (h.continuous_excess.sqrt.mul hG.sqrt)) fun r hr => ?_)
    have hr' : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
    have hone : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r) ((fun _ => 1) r) r := fun r => hasDerivAt_id r
    have h3 := flux_le D (hf.isTest hr') hone continuous_id continuous_const
      (sol (formData hc) w g r)
    have h4 : (fun i b => funC (L := L) (N := N) D (hf.isTest hr') (ψ := fun _ => 1)
        continuous_const * dfield D (hf.isTest hr') i b) = driveG N D hf hT r := by
      funext i b
      rw [driveG_eq D hf hT hr']
      ext x
      simp [funC_apply]
    rw [h4] at h3
    rw [abs_neg, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left h3 zero_le_two

end Integrated

end LandauDrag.WorkProof
