-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.FieldBound
public import LandauDrag.Targets.Linear
public import LandauDrag.Targets.Covariance

@[expose] public section

/-!
# The coherent curve in one sector

Section 2.3 of the paper for one box, one centre and one number `n` of particles in the box. The
coherent coordinate of `e^{itA} ξ` is a curve to which `field_curve_bound` applies. Its error terms
are continuous in the time and in the coherent parameter.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

namespace Sector

open LinearAux
open FieldProof (Below vec)

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-! ### Norms of families with finitely many components -/

theorem normSqF_eq_sq {M : ℕ} {Ψ : Family L} (h : Below M Ψ) :
    normSqF Ψ = ENNReal.ofReal (normF Ψ ^ 2) := by
  have h1 : normSqF Ψ = ENNReal.ofReal (nrm Ψ) := normSqF_eq (K := M + 1) h
  rw [normF, h1, ENNReal.toReal_ofReal (nrm_nonneg _), Real.sq_sqrt (nrm_nonneg _)]

theorem normF_nonneg (Ψ : Family L) : 0 ≤ normF Ψ := Real.sqrt_nonneg _

theorem normF_add_le {M : ℕ} {Φ Ψ : Family L} (h : Below M Φ) (h' : Below M Ψ) :
    normF (Φ + Ψ) ≤ normF Φ + normF Ψ := by
  rw [FieldProof.normF_eq (h.add h'), FieldProof.normF_eq h, FieldProof.normF_eq h',
    FieldProof.vec_add h h']
  exact norm_add_le _ _

theorem norm_innerF_le {M : ℕ} {Φ Ψ : Family L} (h : Below M Φ) (h' : Below M Ψ) :
    ‖innerF Φ Ψ‖ ≤ normF Φ * normF Ψ := by
  rw [← FieldProof.inner_vec h h', FieldProof.normF_eq h, FieldProof.normF_eq h']
  exact norm_inner_le_norm _ _

theorem below_coherent (u : Lp ℂ 2 (volume : Measure (Torus L))) (z : ℂ) (F : H (L := L) N) :
    Below N (coherent u z F) := fs_coherent u z F

theorem isBosonic_coherent' {u : Lp ℂ 2 (volume : Measure (Torus L))} (hu : ‖u‖ = 1) (z : ℂ)
    {F : H (L := L) N} (hF : IsBosonic volume F) (m : ℕ) :
    IsBosonic volume (coherent u z F m) := by
  have h0 : IsBosF (Pi.single N F : Family L) := by
    intro j
    by_cases hj : j = N
    · subst hj
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj]
      exact isBosonic_zero volume j
  unfold coherent
  refine isBosonic_smul volume _ (isBosonic_sum volume _ fun j => isBosonic_smul volume _ ?_)
  rw [vacProj_eq hu (isBosF_annF_iter h0 j) le_rfl, vacS, Finset.sum_apply]
  refine isBosonic_sum volume _ fun i => ?_
  rw [Pi.smul_apply]
  exact isBosonic_smul volume _ (isBosF_creF_iter (isBosF_annF_iter (isBosF_annF_iter h0 j) i) i m)

/-! ### Continuity in the time and in the coherent parameter -/

section Joint

variable {T : Type*} [TopologicalSpace T]

theorem continuous_annF_iter (u : Lp ℂ 2 (volume : Measure (Torus L))) (j : ℕ) :
    ∀ {Ψ : T → Family L}, (∀ m, Continuous fun x => Ψ x m) →
      ∀ m, Continuous fun x => (annF u)^[j] (Ψ x) m := by
  induction j with
  | zero => intro Ψ h m; exact h m
  | succ j ih =>
    intro Ψ h m
    simp only [Function.iterate_succ_apply]
    exact ih (Ψ := fun x => annF u (Ψ x))
      (fun m => (ann volume u m).continuous.comp (h (m + 1))) m

theorem continuous_coherent_joint (u : Lp ℂ 2 (volume : Measure (Torus L))) {ζ : T → ℂ}
    (hζ : Continuous ζ) {F : T → H (L := L) N} (hF : Continuous F) (m : ℕ) :
    Continuous fun x => coherent u (ζ x) (F x) m := by
  have h1 : Continuous fun x => (Real.exp (-‖ζ x‖ ^ 2 / 2) : ℂ) := by fun_prop
  have hs : ∀ m, Continuous fun x => (Pi.single N (F x) : Family L) m := by
    intro m
    by_cases h : m = N
    · subst h
      simpa only [Pi.single_eq_same] using hF
    · simp only [Pi.single_eq_of_ne h]
      exact continuous_const
  unfold coherent
  exact h1.smul (continuous_finsetSum _ fun j _ =>
    (((Complex.continuous_conj.comp hζ).pow j).div_const _).smul
      ((vacProj u m).continuous.comp (continuous_annF_iter u j hs m)))

theorem continuous_creF (κ : Lp ℂ 2 (volume : Measure (Torus L))) {Ψ : T → Family L}
    (h : ∀ m, Continuous fun x => Ψ x m) (m : ℕ) : Continuous fun x => creF κ (Ψ x) m := by
  cases m with
  | zero => exact continuous_const
  | succ m => exact (cre volume κ m).continuous.comp (h m)

theorem continuous_annF (κ : Lp ℂ 2 (volume : Measure (Torus L))) {Ψ : T → Family L}
    (h : ∀ m, Continuous fun x => Ψ x m) (m : ℕ) : Continuous fun x => annF κ (Ψ x) m :=
  (ann volume κ m).continuous.comp (h (m + 1))

theorem continuous_fieldF_smul (κ : Lp ℂ 2 (volume : Measure (Torus L))) {ζ : T → ℂ}
    (hζ : Continuous ζ) {Ψ : T → Family L} (h : ∀ m, Continuous fun x => Ψ x m) (m : ℕ) :
    Continuous fun x => fieldF (ζ x • κ) (Ψ x) m := by
  have h1 : (fun x => fieldF (ζ x • κ) (Ψ x) m) =
      fun x => ζ x • creF κ (Ψ x) m + conj (ζ x) • annF κ (Ψ x) m := by
    funext x
    rw [fieldF, creF_smul_left, annF_smul_left]
    rfl
  rw [h1]
  exact (hζ.smul (continuous_creF κ h m)).add
    ((Complex.continuous_conj.comp hζ).smul (continuous_annF κ h m))

theorem measurable_normSqF_joint [MeasurableSpace T] [OpensMeasurableSpace T] {Ψ : T → Family L}
    (h : ∀ m, Continuous fun x => Ψ x m) : Measurable fun x => normSqF (Ψ x) :=
  Measurable.tsum fun m => (h m).enorm.measurable.pow_const 2

end Joint

/-- One component of the coherent projection as a continuous linear map. -/
def cohC (u : Lp ℂ 2 (volume : Measure (Torus L))) (z : ℂ) (N m : ℕ) :
    H (L := L) N →L[ℂ] H (L := L) m where
  toLinearMap := LinearMap.proj m ∘ₗ cohL u z N
  cont := (continuous_coherent_joint u (T := H (L := L) N) (continuous_const (y := z))
    continuous_id m).congr fun F => congrFun (coherent_eq u z F) m

theorem cohC_apply (u : Lp ℂ 2 (volume : Measure (Torus L))) (z : ℂ) (m : ℕ) (F : H (L := L) N) :
    cohC u z N m F = coherent u z F m := (congrFun (coherent_eq u z F) m).symm

/-! ### The group of the box field -/

theorem boxExp_zero (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (ξ : H (L := L) N) :
    boxExp D g 0 ξ = ξ := by
  rw [boxExp_eq D hg]
  ext1
  filter_upwards [mulOp_coe (bm_exp D hg 0) ξ] with x hx
  rw [hx]
  simp

theorem norm_boxExp (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (t : ℝ) (ξ : H (L := L) N) :
    ‖boxExp D g t ξ‖ = ‖ξ‖ := by
  have h : ∀ᵐ x ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus L)),
      ‖boxExp D g t ξ x‖ = ‖ξ x‖ := by
    rw [boxExp_eq D hg]
    filter_upwards [mulOp_coe (bm_exp D hg t) ξ] with x hx
    rw [hx, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.ge))

theorem continuous_boxExp (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (ξ : H (L := L) N) :
    Continuous fun t => boxExp D g t ξ :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_boxExp D hg ξ t).continuousAt

theorem hasCount_boxExp (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (t : ℝ) {E : ℕ}
    {β : Fin 3 → ℕ} {n : ℕ} {ξ : H (L := L) N} (h : HasCount E β n ξ) :
    HasCount E β n (boxExp D g t ξ) := by
  rw [boxExp_eq D hg]
  exact hasCount_mulOp _ h

/-! ### The remainder of the linearisation -/

/-- The difference between the box field and its linearisation in coherent coordinates. -/
def rho (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) (g : (Fin 3 → ℝ) → ℝ) (z : ℂ) (η : H (L := L) N) :
    Family L :=
  coherent (mode E β 0) z (fieldOp D g η) -
    fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β g) (coherent (mode E β 0) z η)

theorem below_sub {M : ℕ} {Φ Ψ : Family L} (h : Below M Φ) (h' : Below M Ψ) : Below M (Φ - Ψ) :=
  fun m hm => by rw [Pi.sub_apply, h m hm, h' m hm, sub_zero]

theorem below_rho (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) (g : (Fin 3 → ℝ) → ℝ) (z : ℂ)
    (η : H (L := L) N) : Below (N + 1) (rho D E β g z η) :=
  below_sub ((below_coherent _ z _).mono N.le_succ) ((below_coherent _ z _).fieldF _)

theorem continuous_rho {T : Type*} [TopologicalSpace T] (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ)
    {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) {ζ : T → ℂ} (hζ : Continuous ζ)
    {F : T → H (L := L) N} (hF : Continuous F) (m : ℕ) :
    Continuous fun x => rho D E β g (ζ x) (F x) m := by
  have h1 : Continuous fun x => fieldOp D g (F x) := by
    simp only [fieldOp_eq_mulOp D hg]
    exact (mulOp _ (bm_field D hg)).continuous.comp hF
  exact (continuous_coherent_joint _ hζ h1 m).sub
    (continuous_fieldF_smul _ (hζ.div_const _) (continuous_coherent_joint _ hζ hF) m)

theorem hasDerivAt_curve (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g)
    (z : ℂ) (ξ : H (L := L) N) (t : ℝ) (m : ℕ) :
    HasDerivAt (fun s => coherent (mode E β 0) z (boxExp D g s ξ) m)
      (Complex.I • (fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β g)
        (coherent (mode E β 0) z (boxExp D g t ξ)) m + rho D E β g z (boxExp D g t ξ) m)) t := by
  have h := ((cohC (mode (L := L) E β 0) z N m).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_boxExp D hg ξ t)
  have h1 : (cohC (mode (L := L) E β 0) z N m).restrictScalars ℝ
      (Complex.I • fieldOp D g (boxExp D g t ξ)) =
      Complex.I • (fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β g)
        (coherent (mode E β 0) z (boxExp D g t ξ)) m + rho D E β g z (boxExp D g t ξ) m) := by
    rw [ContinuousLinearMap.coe_restrictScalars', map_smul, cohC_apply, rho, Pi.sub_apply,
      add_sub_cancel]
  rw [h1] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (cohC_apply _ z m _).symm

/-! ### The two bounds for one coherent parameter -/

section Point

variable {X : BoxChoice} {τ : (Fin 3 → ℕ) → ℝ} {D : ℝ} {E : ℕ} {β : Fin 3 → ℕ}
  {g : (Fin 3 → ℝ) → ℝ} {z : ℂ} {w : ℝ}

theorem curve_region (hu : ‖mode (L := L) E β 0‖ = 1) (hg : IsTest g)
    (hs : splitAnn X τ D E β g z + splitCre X τ D E β g z =
      (z / (√(D * E ^ 3) : ℝ)) • boxOrbital (L := L) E β g)
    (hw : ‖splitAnn (L := L) X τ D E β g z‖ ^ 2 - ‖splitCre (L := L) X τ D E β g z‖ ^ 2 = w)
    (hw0 : 0 ≤ w) {ξ : H (L := L) N} (hξ : IsBosonic volume ξ) :
    ‖innerF (coherent (mode E β 0) z ξ) (coherent (mode E β 0) z (boxExp D g 1 ξ)) -
        (Real.exp (-(w / 2)) * normF (coherent (mode E β 0) z ξ) ^ 2 : ℝ)‖ ≤
      2 * normF (coherent (mode E β 0) z ξ) *
          normF (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ)) +
        normF (coherent (mode E β 0) z ξ) *
          ∫ s in (0 : ℝ)..1, normF (rho D E β g z (boxExp D g s ξ)) := by
  have h := field_curve_bound (κ₁ := splitAnn (L := L) X τ D E β g z)
    (κ₂ := splitCre (L := L) X τ D E β g z) (σ := √w) (by rw [hw, Real.sq_sqrt hw0]) (M := N)
    (v := fun t => coherent (mode E β 0) z (boxExp D g t ξ))
    (ρ := fun t => rho D E β g z (boxExp D g t ξ))
    (fun t m => isBosonic_coherent' hu z (isBosonic_boxExp D hg t hξ) m)
    (fun t => below_coherent _ z _)
    (fun t m => by rw [hs]; exact hasDerivAt_curve D E β hg z ξ t m)
    (fun m => continuous_rho D E β hg continuous_const (continuous_boxExp D hg ξ) m)
    (t := 1) zero_le_one
  simp only [boxExp_zero D hg, one_pow, one_mul, mul_one, Real.sq_sqrt hw0] at h
  exact h

theorem field_region (hu : ‖mode (L := L) E β 0‖ = 1)
    (hs : splitAnn X τ D E β g z + splitCre X τ D E β g z =
      (z / (√(D * E ^ 3) : ℝ)) • boxOrbital (L := L) E β g)
    (hw : ‖splitAnn (L := L) X τ D E β g z‖ ^ 2 - ‖splitCre (L := L) X τ D E β g z‖ ^ 2 = w)
    (hw0 : 0 ≤ w) {ξ : H (L := L) N} (hξ : IsBosonic volume ξ) :
    normF (fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β g) (coherent (mode E β 0) z ξ)) ≤
      √w * normF (coherent (mode E β 0) z ξ) +
        2 * normF (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ)) := by
  have h := field_norm_bound (κ₁ := splitAnn (L := L) X τ D E β g z)
    (κ₂ := splitCre (L := L) X τ D E β g z) (σ := √w) (Real.sqrt_nonneg _)
    (by rw [hw, Real.sq_sqrt hw0]) (M := N) (ξ := coherent (mode E β 0) z ξ)
    (fun m => isBosonic_coherent' hu z hξ m) (below_coherent _ z _)
  rw [hs] at h
  have h1 := (abs_le.1 h).2
  change _ ≤ 2 * normF (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ)) at h1
  linarith

end Point

/-! ### The Gaussian weight on the coherent parameters -/

/-- The measure `d²z/π`. -/
def gw : Measure ℂ := ENNReal.ofReal Real.pi⁻¹ • volume

instance : SFinite gw := by
  unfold gw
  infer_instance

theorem lintegral_gw (F : ℂ → ℝ≥0∞) :
    ∫⁻ z, F z ∂gw = ∫⁻ z : ℂ, ENNReal.ofReal Real.pi⁻¹ * F z := by
  rw [gw, lintegral_smul_measure, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul]

theorem lintegral_gw_set (s : Set ℂ) (F : ℂ → ℝ≥0∞) :
    ∫⁻ z in s, F z ∂gw = ∫⁻ z in s, ENNReal.ofReal Real.pi⁻¹ * F z := by
  rw [gw, Measure.restrict_smul, lintegral_smul_measure,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul]

theorem lintegral_coherent {u : Lp ℂ 2 (volume : Measure (Torus L))} (hu : ‖u‖ = 1)
    {F : H (L := L) N} (hF : IsBosonic volume F) :
    ∫⁻ z, normSqF (coherent u z F) ∂gw = ENNReal.ofReal (‖F‖ ^ 2) := by
  rw [lintegral_gw, ← integral_nrm hu hF, ← lintegral_pi (integrable_nrm F) fun z => nrm_nonneg _]
  exact lintegral_congr fun z => by rw [normSqF_eq (fs_coherent u z F)]

/-! ### The remainder integrated over the time -/

theorem young {x y η : ℝ} (hη : 0 < η) : x * y ≤ η * x ^ 2 + η⁻¹ * y ^ 2 := by
  have h : η * x ^ 2 + η⁻¹ * y ^ 2 - x * y = η * (x - y * η⁻¹ / 2) ^ 2 + 3 / 4 * η⁻¹ * y ^ 2 := by
    field_simp
    ring
  have h1 : 0 ≤ η * (x - y * η⁻¹ / 2) ^ 2 + 3 / 4 * η⁻¹ * y ^ 2 := by positivity
  linarith

theorem continuous_normF_rho (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) {g : (Fin 3 → ℝ) → ℝ}
    (hg : IsTest g) (z : ℂ) (ξ : H (L := L) N) :
    Continuous fun s => normF (rho D E β g z (boxExp D g s ξ)) := by
  have h : (fun s => normF (rho D E β g z (boxExp D g s ξ))) =
      fun s => ‖vec (rho D E β g z (boxExp D g s ξ))‖ :=
    funext fun s => FieldProof.normF_eq (below_rho D E β g z _)
  rw [h]
  exact (FieldProof.continuous_vec (fun s => below_rho D E β g z _)
    fun m => continuous_rho D E β hg continuous_const (continuous_boxExp D hg ξ) m).norm

theorem time_young (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (z : ℂ)
    (ξ : H (L := L) N) (x : ℝ) {η : ℝ} (hη : 0 < η) :
    x * ∫ s in (0 : ℝ)..1, normF (rho D E β g z (boxExp D g s ξ)) ≤
      η * x ^ 2 + η⁻¹ * ∫ s in (0 : ℝ)..1, normF (rho D E β g z (boxExp D g s ξ)) ^ 2 := by
  have hc := continuous_normF_rho D E β hg z ξ
  have h1 : IntervalIntegrable (fun s => normF (rho D E β g z (boxExp D g s ξ)) ^ 2) volume 0 1 :=
    (hc.pow 2).intervalIntegrable 0 1
  have h2 : ∫ s in (0 : ℝ)..1, (η * x ^ 2 + η⁻¹ * normF (rho D E β g z (boxExp D g s ξ)) ^ 2) =
      η * x ^ 2 + η⁻¹ * ∫ s in (0 : ℝ)..1, normF (rho D E β g z (boxExp D g s ξ)) ^ 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (h1.const_mul _),
      intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_const_mul]
  rw [← h2, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((hc.const_mul x).intervalIntegrable 0 1) (intervalIntegrable_const.add (h1.const_mul _))
    fun s _ => young hη

theorem ofReal_time (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (z : ℂ)
    (ξ : H (L := L) N) :
    ENNReal.ofReal (∫ s in (0 : ℝ)..1, normF (rho D E β g z (boxExp D g s ξ)) ^ 2) =
      ∫⁻ s in Set.Ioc (0 : ℝ) 1, normSqF (rho D E β g z (boxExp D g s ξ)) := by
  have hc : Continuous fun s => normF (rho D E β g z (boxExp D g s ξ)) ^ 2 :=
    (continuous_normF_rho D E β hg z ξ).pow 2
  rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (Eventually.of_forall fun s => sq_nonneg _)]
  exact lintegral_congr fun s => (normSqF_eq_sq (below_rho D E β g z _)).symm

theorem measurable_rho_joint (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) {g : (Fin 3 → ℝ) → ℝ}
    (hg : IsTest g) (ξ : H (L := L) N) :
    Measurable fun p : ℂ × ℝ => normSqF (rho D E β g p.1 (boxExp D g p.2 ξ)) :=
  measurable_normSqF_joint fun m => continuous_rho D E β hg continuous_fst
    ((continuous_boxExp D hg ξ).comp continuous_snd) m

/-- The remainder, integrated over the time and the coherent parameter. -/
theorem lintegral_rho_time (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) {g : (Fin 3 → ℝ) → ℝ}
    (hg : IsTest g) (ξ : H (L := L) N) {b : ℝ≥0∞}
    (h : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∫⁻ z, normSqF (rho D E β g z (boxExp D g s ξ)) ∂gw ≤ b) :
    ∫⁻ z, (∫⁻ s in Set.Ioc (0 : ℝ) 1, normSqF (rho D E β g z (boxExp D g s ξ))) ∂gw ≤ b := by
  rw [lintegral_lintegral_swap (measurable_rho_joint D E β hg ξ).aemeasurable]
  refine (setLIntegral_mono' measurableSet_Ioc h).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

end Sector

end LandauDrag
