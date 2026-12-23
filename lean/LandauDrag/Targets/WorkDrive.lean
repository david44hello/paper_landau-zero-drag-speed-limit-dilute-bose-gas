-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.WorkMult

@[expose] public section

/-!
# Drives, their time derivatives and their density fields

The time derivative of a drive is a drive. The density field of a drive and its gradient are
continuous curves of multipliers, and the first one is differentiable inside the time interval.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.WorkProof

open CurrentProof StaticProof

variable {f : ℝ → (Fin 3 → ℝ) → ℝ}

/-- The time derivative of a drive. -/
def timeD (f : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ := deriv (fun r => f r x) t

theorem hasDerivAt_fderiv (hf : IsDrive f) (t : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun r => f r x)
      (fderiv ℝ (fun p : ℝ × (Fin 3 → ℝ) => f p.1 p.2) (t, x) (1, 0)) t := by
  have h1 : HasFDerivAt (fun p : ℝ × (Fin 3 → ℝ) => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × (Fin 3 → ℝ) => f p.1 p.2) (t, x)) (t, x) :=
    (hf.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : Fin 3 → ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact h1.comp_hasDerivAt t h2

theorem timeD_eq (hf : IsDrive f) (t : ℝ) (x : Fin 3 → ℝ) :
    timeD f t x = fderiv ℝ (fun p : ℝ × (Fin 3 → ℝ) => f p.1 p.2) (t, x) (1, 0) :=
  (hasDerivAt_fderiv hf t x).deriv

theorem hasDerivAt_timeD (hf : IsDrive f) (t : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun r => f r x) (timeD f t x) t := by
  rw [timeD_eq hf]; exact hasDerivAt_fderiv hf t x

theorem isDrive_timeD (hf : IsDrive f) : IsDrive (timeD f) := by
  refine ⟨?_, fun T => ?_⟩
  · have h : (fun p : ℝ × (Fin 3 → ℝ) => timeD f p.1 p.2) =
        fun p => fderiv ℝ (fun p : ℝ × (Fin 3 → ℝ) => f p.1 p.2) p (1, 0) :=
      funext fun p => timeD_eq hf p.1 p.2
    rw [h]
    exact (hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · obtain ⟨R, hR⟩ := hf.2 (T + 1)
    refine ⟨R, fun t ht x hx => ?_⟩
    -- the function vanishes on the right of `t`
    have h1 := (hasDerivAt_timeD hf t x).hasDerivWithinAt (s := Set.Icc t (t + 1))
    have h2 : HasDerivWithinAt (fun r => f r x) 0 (Set.Icc t (t + 1)) t := by
      refine (hasDerivWithinAt_const t _ (0 : ℝ)).congr (fun r hr => ?_) ?_
      · exact hR r ⟨ht.1.trans hr.1, hr.2.trans (by linarith [ht.2])⟩ x hx
      · exact hR t ⟨ht.1, ht.2.trans (by linarith)⟩ x hx
    exact (uniqueDiffOn_Icc (by linarith) t (Set.left_mem_Icc.2 (by linarith))).eq_deriv _ h1 h2

theorem spaceDeriv_eq (hf : IsDrive f) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) (b : Fin 3) :
    Drag.spaceDeriv b f t = partialD b (f t) := funext fun x =>
  HasLineDerivAt.unique (Drag.hasLineDerivAt_drive hf b t x)
    (((hf.isTest ht).1.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _)

/-- A drive is supported in one ball and bounded, uniformly on a time interval. -/
theorem drive_bound (hf : IsDrive f) (T : ℝ) : ∃ R > 0, ∃ B > 0, ∀ t ∈ Set.Icc 0 T,
    (∀ x, R < eucl x → f t x = 0) ∧ ∀ x, |f t x| ≤ B := by
  obtain ⟨R, hR⟩ := hf.2 T
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Fin 3 → ℝ) R) :
    IsCompact (Set.Icc 0 T ×ˢ Metric.closedBall (0 : Fin 3 → ℝ) R)).exists_bound_of_continuousOn
      hf.1.continuous.continuousOn
  refine ⟨max R 1, by positivity, max M 1, by positivity, fun t ht =>
    ⟨fun x hx => hR t ht x ((le_max_left _ _).trans_lt hx), fun x => ?_⟩⟩
  by_cases hx : R < eucl x
  · rw [hR t ht x hx, abs_zero]; positivity
  · refine (hM (t, x) ⟨ht, ?_⟩).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff]
    exact (Drag.norm_le_eucl x).trans (not_lt.1 hx)

/-- The tests of a drive have a common bound. -/
theorem drive_testBound (hf : IsDrive f) (T : ℝ) :
    ∃ R > 0, ∃ B > 0, ∀ t ∈ Set.Icc 0 T, TestBound R B (f t) := by
  obtain ⟨R, hR, B, hB, h⟩ := drive_bound hf T
  choose R' hR' B' hB' h' using fun b => drive_bound (Drag.isDrive_spaceDeriv hf b) T
  refine ⟨R, hR, B + ∑ b, B' b, add_pos_of_pos_of_nonneg hB
    (Finset.sum_nonneg fun b _ => (hB' b).le), fun t ht => ⟨hf.isTest ht, (h t ht).1, fun x => ?_,
    fun x b => ?_⟩⟩
  · exact ((h t ht).2 x).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => (hB' b).le))
  · have h1 := (h' b t ht).2 x
    rw [spaceDeriv_eq hf ht] at h1
    refine h1.trans ((Finset.single_le_sum (f := B') (fun b _ => (hB' b).le)
      (Finset.mem_univ b)).trans (le_add_of_nonneg_left hB.le))

/-- Integrals of a drive against a bounded continuous function are differentiable in time. -/
theorem hasDerivAt_integral_drive (hf : IsDrive f) {φ : (Fin 3 → ℝ) → ℂ} (hφ : Continuous φ)
    (hφ1 : ∀ x, ‖φ x‖ ≤ 1) {T t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun r => ∫ x, φ x * (f r x : ℂ)) (∫ x, φ x * (timeD f t x : ℂ)) t := by
  obtain ⟨R, hR, M, hM, h⟩ := drive_bound (isDrive_timeD hf) T
  have hf' := isDrive_timeD hf
  have hcd : ∀ {g : ℝ → (Fin 3 → ℝ) → ℝ}, IsDrive g → ∀ r, Continuous fun x => φ x * (g r x : ℂ) :=
    fun hg r => hφ.mul (Complex.continuous_ofReal.comp (Drag.continuous_drive hg r))
  have hs : Set.Ioo 0 T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  obtain ⟨R₁, hR₁⟩ := hf.2 T
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun r x => φ x * (f r x : ℂ)) (F' := fun r x => φ x * (timeD f r x : ℂ))
    (bound := (Metric.closedBall (0 : Fin 3 → ℝ) R).indicator fun _ => M) hs
    (Eventually.of_forall fun r => (hcd hf r).aestronglyMeasurable) ?_
    (hcd hf' t).aestronglyMeasurable ?_ ?_ ?_).2
  · refine (hcd hf t).integrable_of_hasCompactSupport ?_
    exact ((Drag.hasCompactSupport_drive (hR₁ t (Set.Ioo_subset_Icc_self ht))).comp_left
      (g := fun y : ℝ => (y : ℂ)) (by simp)).mul_left
  · refine Eventually.of_forall fun x r hr => ?_
    have hr' := Set.Ioo_subset_Icc_self hr
    by_cases hx : x ∈ Metric.closedBall (0 : Fin 3 → ℝ) R
    · rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_real]
      calc _ ≤ 1 * M := mul_le_mul (hφ1 x) ((h r hr').2 x) (abs_nonneg _) zero_le_one
        _ = M := one_mul _
    · have h0 : timeD f r x = 0 := by
        refine (h r hr').1 x ((not_le.1 fun hc => hx ?_).trans_le (Drag.norm_le_eucl x))
        exact mem_closedBall_zero_iff.2 hc
      rw [h0]
      simp [hx]
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  · exact Eventually.of_forall fun x r _ => ((hasDerivAt_timeD hf r x).ofReal_comp).const_mul (φ x)

theorem hasDerivAt_fourier (hf : IsDrive f) {T t : ℝ} (ht : t ∈ Set.Ioo 0 T) (k : Mom) :
    HasDerivAt (fun r => fourier (f r) k) (fourier (timeD f t) k) t :=
  hasDerivAt_integral_drive hf (φ := Drag.phase k)
    (Drag.continuous_phase.comp (by fun_prop : Continuous fun x : Fin 3 → ℝ => (k, x)))
    (fun x => (Drag.norm_phase k x).le) ht

theorem hasDerivAt_mass (hf : IsDrive f) {T t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun r => ∫ x, f r x) (∫ x, timeD f t x) t := by
  have h := hasDerivAt_fourier hf ht 0
  simp only [Drag.fourier_zero] at h
  have h2 := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t h
  exact h2

/-! ### The field of a drive -/

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

theorem hasDerivAt_periodize_time (hf : IsDrive f) {T t : ℝ} (ht : t ∈ Set.Ioo 0 T) (y : Torus L) :
    HasDerivAt (fun r => periodize (f r) y) (periodize (timeD f t) y) t := by
  obtain ⟨R, hR⟩ := hf.2 T
  obtain ⟨R', hR'⟩ := (isDrive_timeD hf).2 T
  have hfin := (Evo.locallyFinite_shift (L := L) (max R R')).point_finite fun a => rep (y a)
  have hz : ∀ z ∉ hfin.toFinset, max R R' < eucl fun a => rep (y a) + L * z a := fun z hz =>
    not_le.1 fun hc => hz (hfin.mem_toFinset.2 hc)
  have h1 : ∀ r ∈ Set.Ioo 0 T, periodize (f r) y =
      ∑ z ∈ hfin.toFinset, f r fun a => rep (y a) + L * z a := fun r hr =>
    tsum_eq_sum fun z hz' =>
      hR r (Set.Ioo_subset_Icc_self hr) _ ((le_max_left _ _).trans_lt (hz z hz'))
  have h2 : periodize (timeD f t) y =
      ∑ z ∈ hfin.toFinset, timeD f t fun a => rep (y a) + L * z a :=
    tsum_eq_sum fun z hz' =>
      hR' t (Set.Ioo_subset_Icc_self ht) _ ((le_max_right _ _).trans_lt (hz z hz'))
  rw [h2]
  refine (HasDerivAt.fun_sum fun z _ => hasDerivAt_timeD hf t _).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using h1 r hr

theorem hasDerivAt_field_time (D : ℝ) (hf : IsDrive f) {T t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (x : Config L N) :
    HasDerivAt (fun r => field D (f r) x) (field D (timeD f t) x) t :=
  ((HasDerivAt.fun_sum fun j _ => hasDerivAt_periodize_time hf ht (x j)).sub
    ((hasDerivAt_mass hf ht).const_mul D)).const_mul _

/-- The field of a drive as a curve of multipliers, constant outside `[0, T]`. -/
def driveC (N : ℕ) (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : C(Config L N, ℂ) :=
  (ContinuousMap.curry ⟨fun p : Set.Icc 0 T × Config L N => (field D (f p.1) p.2 : ℂ),
    Complex.continuous_ofReal.comp (Evo.continuous_drive_field D hf T)⟩) (Set.projIcc 0 T hT t)

theorem driveOp_eq (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    Evo.driveOp (L := L) N D hf hT t = Evo.mulL (driveC N D hf hT t) := rfl

theorem continuous_driveC (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (driveC (L := L) N D hf hT) :=
  (ContinuousMap.continuous _).comp continuous_projIcc

theorem driveC_eq (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    driveC (L := L) N D hf hT t = Evo.fieldC D (hf.isTest ht) := by
  rw [driveC, Set.projIcc_of_mem hT ht]; rfl

theorem driveC_apply (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (x : Config L N) : driveC N D hf hT t x = (field D (f t) x : ℂ) := by
  rw [driveC_eq D hf hT ht]; rfl

theorem conj_driveC (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) (x : Config L N) :
    conj (driveC N D hf hT t x) = driveC N D hf hT t x := Complex.conj_ofReal _

/-- A drive at the position of one particle. -/
theorem continuous_point_drive (hf : IsDrive f) (T : ℝ) (i : Fin N) :
    Continuous fun p : Set.Icc 0 T × Config L N => (periodize (f p.1) (p.2 i) : ℂ) := by
  obtain ⟨R, hR⟩ := hf.2 T
  have hc : Continuous fun p : Set.Icc 0 T × (Fin 3 → ℝ) => f p.1 p.2 :=
    hf.1.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have h1 := Evo.continuous_periodize_param (L := L) (X := Set.Icc 0 T) (g := fun t => f t) hc
    (fun t => hR t t.2)
  exact Complex.continuous_ofReal.comp
    (h1.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))

/-- The gradient of the field of a drive. -/
def driveG (N : ℕ) (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) (i : Fin N) (b : Fin 3) :
    C(Config L N, ℂ) :=
  (((√D)⁻¹ : ℝ) : ℂ) • (ContinuousMap.curry
    ⟨_, continuous_point_drive (L := L) (Drag.isDrive_spaceDeriv hf b) T i⟩) (Set.projIcc 0 T hT t)

theorem continuous_driveG (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (i : Fin N) (b : Fin 3) :
    Continuous fun t => driveG (L := L) N D hf hT t i b := by
  have h : Continuous fun t => (ContinuousMap.curry
      ⟨_, continuous_point_drive (L := L) (Drag.isDrive_spaceDeriv hf b) T i⟩)
        (Set.projIcc 0 T hT t) := (ContinuousMap.continuous _).comp continuous_projIcc
  exact h.const_smul (((√D)⁻¹ : ℝ) : ℂ)

theorem driveG_eq (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (i : Fin N) (b : Fin 3) :
    driveG (L := L) N D hf hT t i b = dfield D (hf.isTest ht) i b := by
  rw [driveG, Set.projIcc_of_mem hT ht]
  ext x
  rw [dfield_apply, Complex.ofReal_mul, ← spaceDeriv_eq hf ht]
  rfl

theorem driveC_proj (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    driveC (L := L) N D hf hT t = driveC N D hf hT (Set.projIcc 0 T hT t) := by
  rw [driveC, driveC, Set.projIcc_val]

theorem driveG_proj (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) (i : Fin N) (b : Fin 3) :
    driveG (L := L) N D hf hT t i b = driveG N D hf hT (Set.projIcc 0 T hT t) i b := by
  rw [driveG, driveG, Set.projIcc_val]

theorem keeps_drive (I : Interaction) (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    Keeps (L := L) I (driveC N D hf hT t) (driveG N D hf hT t) := by
  have ht := (Set.projIcc 0 T hT t).2
  refine (keeps_field D (hf.isTest ht)).congr ?_ fun i b => ?_
  · rw [driveC_proj, driveC_eq D hf hT ht]
  · rw [driveG_proj, driveG_eq D hf hT ht]

/-- **The field of a drive is differentiable in time**, uniformly in the configuration. -/
theorem hasDerivAt_driveC (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) : HasDerivAt (driveC (L := L) N D hf hT)
      (driveC N D (isDrive_timeD hf) hT t) t := by
  set c' := driveC (L := L) N D (isDrive_timeD hf) hT with hc'
  have hcc : Continuous c' := continuous_driveC D (isDrive_timeD hf) hT
  have h1 : HasDerivAt (fun s => driveC (L := L) N D hf hT 0 + ∫ r in (0 : ℝ)..s, c' r) (c' t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hcc.intervalIntegrable 0 t)
      hcc.stronglyMeasurable.stronglyMeasurableAtFilter hcc.continuousAt).const_add _
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  ext x
  have h2 : (∫ r in (0 : ℝ)..s, c' r) x = ∫ r in (0 : ℝ)..s, c' r x :=
    ((ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm (hcc.intervalIntegrable 0 s)).symm
  have h3 : ∫ r in (0 : ℝ)..s, c' r x =
      driveC (L := L) N D hf hT s x - driveC (L := L) N D hf hT 0 x := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le
      (f := fun r => driveC (L := L) N D hf hT r x) ?_ (fun r hr => ?_) ?_
    · exact ((ContinuousMap.evalCLM ℝ x).continuous.comp (continuous_driveC D hf hT)).continuousOn
    · have hr' : r ∈ Set.Ioo 0 T := ⟨hr.1, hr.2.trans hs.2⟩
      rw [hc', driveC_apply D (isDrive_timeD hf) hT (Set.Ioo_subset_Icc_self hr')]
      refine (hasDerivAt_field_time D hf hr' x).ofReal_comp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hr'] with q hq
      exact driveC_apply D hf hT (Set.Ioo_subset_Icc_self hq) x
    · exact ((ContinuousMap.evalCLM ℝ x).continuous.comp hcc).intervalIntegrable _ _
  rw [ContinuousMap.add_apply, h2, h3, add_sub_cancel]

end LandauDrag.WorkProof
