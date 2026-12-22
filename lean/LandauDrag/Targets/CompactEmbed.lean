-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DriftSlice
public import LandauDrag.Targets.GasesPotential

@[expose] public section

/-!
# The embedding of the form domain into `L²` is compact

For every interaction. A small translation moves a vector of the form domain by at most the size
of the translation times the norm of the gradient. So the embedding is a norm limit of averages
with a continuous kernel, and these are compact by the theorem of Arzelà and Ascoli.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BoundedContinuousFunction

namespace LandauDrag.CompactEmbed

/-! ### Averages with a continuous kernel -/

section Kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The operator `f ↦ (x ↦ ⟪K x, f⟫)` into the bounded continuous functions. -/
def pairing (K : C(X, E)) : E →L[ℂ] (X →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.mkOfCompact
        ⟨fun x => ⟪K x, f⟫_ℂ, K.continuous.inner continuous_const⟩
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by ext x; simp } ‖K‖ fun f => by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
    refine (norm_inner_le_norm (𝕜 := ℂ) (K x) f).trans ?_
    gcongr
    exact K.norm_coe_le_norm x

theorem pairing_apply (K : C(X, E)) (f : E) (x : X) : pairing K f x = ⟪K x, f⟫_ℂ := rfl

theorem isCompactOperator_pairing (K : C(X, E)) : IsCompactOperator (pairing K) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (pairing K : E →ₗ[ℂ] (X →ᵇ ℂ)) one_pos).2
    ⟨{g | (∀ x, g x ∈ Metric.closedBall (0 : ℂ) ‖K‖) ∧ ∀ x y, ‖g x - g y‖ ≤ ‖K x - K y‖}, ?_, ?_⟩
  · refine BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall 0 ‖K‖)
      (isCompact_closedBall _ _) _ ?_ (fun f x hf => hf.1 x) ?_
    · have e1 : IsClosed (⋂ x, {g : X →ᵇ ℂ | g x ∈ Metric.closedBall (0 : ℂ) ‖K‖}) :=
        isClosed_iInter fun x => Metric.isClosed_closedBall.preimage
          (continuous_eval_const x)
      have e2 : IsClosed (⋂ x, ⋂ y, {g : X →ᵇ ℂ | ‖g x - g y‖ ≤ ‖K x - K y‖}) :=
        isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le
          ((continuous_eval_const x).sub
            (continuous_eval_const y)).norm continuous_const
      convert e1.inter e2 using 1
      ext g
      simp
    · intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      have h1 : Tendsto (fun y => ‖K x - K y‖) (𝓝 x) (𝓝 0) := by
        have h2 : Continuous fun y => ‖K x - K y‖ := (continuous_const.sub K.continuous).norm
        have h3 := h2.tendsto x
        rwa [sub_self, norm_zero] at h3
      filter_upwards [h1.eventually (gt_mem_nhds hε)] with y hy g
      rw [dist_eq_norm]
      exact (g.2.2 x y).trans_lt hy
  · rintro _ ⟨f, hf, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := by simpa using hf
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · rw [mem_closedBall_zero_iff]
      change ‖⟪K x, f⟫_ℂ‖ ≤ _
      calc _ ≤ ‖K x‖ * ‖f‖ := norm_inner_le_norm _ _
        _ ≤ ‖K‖ * 1 := by gcongr; exact K.norm_coe_le_norm x
        _ = ‖K‖ := mul_one _
    · change ‖⟪K x, f⟫_ℂ - ⟪K y, f⟫_ℂ‖ ≤ _
      rw [← inner_sub_left]
      calc _ ≤ ‖K x - K y‖ * ‖f‖ := norm_inner_le_norm _ _
        _ ≤ ‖K x - K y‖ * 1 := by gcongr
        _ = _ := mul_one _

end Kernel

variable {L : ℝ} {N : ℕ}

/-- The measure on the configurations. -/
abbrev conf (L : ℝ) [Fact (0 < L)] (N : ℕ) : Measure (Config L N) :=
  Measure.pi fun _ : Fin N => (volume : Measure (Torus L))

/-! ### Small translations -/

theorem wrap_add (y z : Fin N → Fin 3 → ℝ) : (wrap (y + z) : Config L N) = wrap y + wrap z := by
  ext i a; simp [wrap]

theorem wrap_zero : (wrap (0 : Fin N → Fin 3 → ℝ) : Config L N) = 0 := by
  ext i a; simp [wrap]

theorem continuous_wrap : Continuous (wrap : (Fin N → Fin 3 → ℝ) → Config L N) :=
  isOpenQuotientMap_wrap.continuous

theorem eq_sum_unitVec (t : Fin N → Fin 3 → ℝ) : t = ∑ i, ∑ a, t i a • unitVec i a := by
  ext j b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitVec]
  rw [Finset.sum_eq_single j (fun i _ hi => Finset.sum_eq_zero fun a _ => by
    rw [Pi.single_eq_of_ne hi.symm]; simp) (by simp),
    Finset.sum_eq_single b (fun a _ ha => by
      rw [Pi.single_eq_same, Pi.single_eq_of_ne ha.symm, mul_zero]) (by simp)]
  simp

/-- The derivative in the direction `t`. -/
def dirD (f : Config L N → ℂ) (t : Fin N → Fin 3 → ℝ) (x : Config L N) : ℂ :=
  ∑ i, ∑ a, (t i a : ℂ) * pderiv f i a x

theorem continuous_dirD {f : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => f (wrap y))
    (t : Fin N → Fin 3 → ℝ) : Continuous (dirD f t) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
    continuous_const.mul (continuous_pderiv h i a)

theorem hasDerivAt_ray {f : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => f (wrap y))
    (x : Config L N) (t : Fin N → Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + wrap (s • t))) (dirD f t (x + wrap (s • t))) s := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_wrap.surjective x
  have h1 : HasDerivAt (fun s : ℝ => y + s • t) t s := by
    simpa using ((hasDerivAt_id s).smul_const t).const_add y
  have h2 := ((h.differentiable (by simp)).differentiableAt (x := y + s • t)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt s h1
  have h4 : fderiv ℝ (fun y => f (wrap y)) (y + s • t) t = dirD f t (wrap y + wrap (s • t)) := by
    conv_lhs => rw [eq_sum_unitVec t]
    simp only [map_sum, map_smul, dirD]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← wrap_add, pderiv_wrap h, ← eq_sum_unitVec, Complex.real_smul]
  rw [h4] at h3
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [Function.comp_apply, wrap_add]

variable [Fact (0 < L)]

instance : (conf L N).IsAddRightInvariant := Measure.pi.isAddRightInvariant _

/-- A translation moves a smooth function by at most the derivative in this direction. -/
theorem lintegral_shift_le {f : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => f (wrap y))
    (t : Fin N → Fin 3 → ℝ) :
    ∫⁻ x, ‖f (x + wrap t) - f x‖ₑ ^ 2 ∂conf L N ≤ ∫⁻ x, ‖dirD f t x‖ₑ ^ 2 ∂conf L N := by
  have hc := continuous_dirD h t
  have hw : Continuous fun s : ℝ => (wrap (s • t) : Config L N) :=
    (continuous_wrap (L := L) (N := N)).comp (continuous_id.smul continuous_const)
  have hsum : Continuous fun p : Config L N × ℝ => p.1 + (wrap (p.2 • t) : Config L N) :=
    continuous_fst.add (hw.comp continuous_snd)
  have hray : Continuous fun p : Config L N × ℝ => dirD f t (p.1 + wrap (p.2 • t)) :=
    hc.comp hsum
  have hpt : ∀ x : Config L N, ‖f (x + wrap t) - f x‖ₑ ^ 2 ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) 1, ‖dirD f t (x + wrap (s • t))‖ₑ ^ 2 := fun x => by
    have hcx : Continuous fun s : ℝ => dirD f t (x + wrap (s • t)) :=
      hc.comp (continuous_const.add hw)
    have h1 : ∫ s in (0 : ℝ)..1, dirD f t (x + wrap (s • t)) =
        f (x + wrap ((1 : ℝ) • t)) - f (x + wrap ((0 : ℝ) • t)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => f (x + wrap (s • t)))
        (f' := fun s : ℝ => dirD f t (x + wrap (s • t)))
        (fun s _ => hasDerivAt_ray h x t s) (hcx.intervalIntegrable 0 1)
    rw [one_smul, zero_smul, wrap_zero, add_zero, intervalIntegral.integral_of_le zero_le_one] at h1
    rw [← h1]
    calc _ ≤ (∫⁻ s in Set.Ioc (0 : ℝ) 1, 1 * ‖dirD f t (x + wrap (s • t))‖ₑ) ^ 2 := by
          simp_rw [one_mul]
          gcongr
          exact enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ s in Set.Ioc (0 : ℝ) 1, 1 * ‖dirD f t (x + wrap (s • t))‖ₑ ^ 2 :=
          DriftProof.sq_lintegral_le measurable_const hcx.enorm.measurable.aemeasurable (by simp)
      _ = _ := by simp_rw [one_mul]
  calc _ ≤ ∫⁻ x, (∫⁻ s in Set.Ioc (0 : ℝ) 1, ‖dirD f t (x + wrap (s • t))‖ₑ ^ 2) ∂conf L N :=
        lintegral_mono hpt
    _ = ∫⁻ s in Set.Ioc (0 : ℝ) 1, ∫⁻ x, ‖dirD f t (x + wrap (s • t))‖ₑ ^ 2 ∂conf L N :=
        lintegral_lintegral_swap (μ := conf L N) (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))
          (f := fun x s => ‖dirD f t (x + wrap (s • t))‖ₑ ^ 2)
          (hray.enorm.measurable.pow_const 2).aemeasurable
    _ = ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ∫⁻ x, ‖dirD f t x‖ₑ ^ 2 ∂conf L N := by
        refine lintegral_congr fun s => ?_
        exact lintegral_add_right_eq_self (μ := conf L N) (fun x => ‖dirD f t x‖ₑ ^ 2)
          (wrap (s • t))
    _ = _ := by simp

/-- The sum of the norms of the partial derivatives. -/
def gradSum (w : GraphSpace L N) : ℝ := ∑ i, ∑ a, ‖w (.grad i a)‖

theorem gradSum_nonneg (w : GraphSpace L N) : 0 ≤ gradSum w := by unfold gradSum; positivity

theorem gradSum_le (w : GraphSpace L N) : gradSum w ≤ 3 * N * ‖w‖ := by
  calc gradSum w ≤ ∑ _i : Fin N, ∑ _a : Fin 3, ‖w‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => PiLp.norm_apply_le w _
    _ = _ := by simp; ring

theorem continuous_gradSum : Continuous (gradSum : GraphSpace L N → ℝ) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
    (PiLp.continuous_apply 2 _ (FormIndex.grad i a)).norm

/-- The translation estimate for the graph of a trial function. -/
theorem shift_trial {I : Interaction} {f : Config L N → ℂ} {w : GraphSpace L N}
    (hf : IsTrial I f) (hw : IsGraphOf I f w) {t : Fin N → Fin 3 → ℝ} {δ : ℝ}
    (ht : ∀ i a, |t i a| ≤ δ) :
    ∫⁻ x, ‖f (x + wrap t) - f x‖ₑ ^ 2 ∂conf L N ≤ ENNReal.ofReal (δ * gradSum w) ^ 2 := by
  refine (lintegral_shift_le hf.smooth t).trans ?_
  set V : H (L := L) N := ∑ i, ∑ a, (t i a : ℂ) • w (.grad i a) with hV
  have h1 : (V : Config L N → ℂ) =ᵐ[conf L N] dirD f t := by
    have e1 : ∀ᵐ x ∂conf L N, V x = ∑ i, (∑ a, (t i a : ℂ) • w (.grad i a) : H (L := L) N) x := by
      filter_upwards [Lp.coeFn_finsetSum Finset.univ
        fun i => (∑ a, (t i a : ℂ) • w (.grad i a) : H (L := L) N)] with x hx
      rw [hV, hx, Finset.sum_apply]
    have e2 : ∀ᵐ x ∂conf L N, ∀ i, (∑ a, (t i a : ℂ) • w (.grad i a) : H (L := L) N) x =
        ∑ a, ((t i a : ℂ) • w (.grad i a) : H (L := L) N) x := by
      rw [ae_all_iff]
      intro i
      filter_upwards [Lp.coeFn_finsetSum Finset.univ
        fun a => ((t i a : ℂ) • w (.grad i a) : H (L := L) N)] with x hx
      rw [hx, Finset.sum_apply]
    have e3 : ∀ᵐ x ∂conf L N, ∀ i a, ((t i a : ℂ) • w (.grad i a) : H (L := L) N) x =
        (t i a : ℂ) * pderiv f i a x := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro a
      filter_upwards [Lp.coeFn_smul (t i a : ℂ) (w (.grad i a)), hw.2.1 i a] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [e1, e2, e3] with x h1 h2 h3
    rw [h1, dirD]
    exact Finset.sum_congr rfl fun i _ => by
      rw [h2 i]; exact Finset.sum_congr rfl fun a _ => h3 i a
  have h2 : ‖V‖ ≤ δ * gradSum w := by
    rw [gradSum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ht i a) (norm_nonneg _)
  calc _ = ∫⁻ x, ‖V x‖ₑ ^ 2 ∂conf L N :=
        lintegral_congr_ae (h1.mono fun x hx => by simp only [hx])
    _ = ‖V‖ₑ ^ 2 := (enorm_sq_eq_lintegral V).symm
    _ ≤ _ := by
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal h2

omit [Fact (0 < L)] in
/-- Every configuration has real coordinates of the same size. -/
theorem exists_lift (c : Config L N) :
    ∃ t : Fin N → Fin 3 → ℝ, wrap t = c ∧ ∀ i a, |t i a| ≤ ‖c‖ := by
  have h1 : ∀ z : AddCircle L, ∃ t : ℝ, (t : AddCircle L) = z ∧ |t| = ‖z‖ := fun z => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨x - round (L⁻¹ * x) * L, ?_, (AddCircle.norm_eq L).symm⟩
    rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round (L⁻¹ * x), by rw [zsmul_eq_mul]⟩
  choose t ht1 ht2 using fun i a => h1 (c i a)
  refine ⟨t, by ext i a; exact ht1 i a, fun i a => ?_⟩
  rw [ht2]
  exact (norm_le_pi_norm (c i) a).trans (norm_le_pi_norm c i)

/-! ### The kernel -/

/-- A continuous function on the configurations, positive for `‖c‖ < δ` and zero elsewhere. -/
def bump (δ : ℝ) (c : Config L N) : ℝ := max 0 (δ - ‖c‖)

omit [Fact (0 < L)] in
theorem continuous_bump (δ : ℝ) : Continuous (bump δ : Config L N → ℝ) :=
  continuous_const.max (continuous_const.sub continuous_norm)

omit [Fact (0 < L)] in
theorem bump_nonneg (δ : ℝ) (c : Config L N) : 0 ≤ bump δ c := le_max_left _ _

theorem integrable_real {g : Config L N → ℝ} (hg : Continuous g) : Integrable g (conf L N) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

theorem integral_bump_pos {δ : ℝ} (hδ : 0 < δ) : 0 < ∫ c, bump δ c ∂conf L N := by
  refine (continuous_bump δ).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun c => bump_nonneg δ c) (x := 0) ?_
  simp [bump, hδ.ne', hδ.le]

/-- The kernel: `bump δ`, divided by its integral. -/
def kern (δ : ℝ) (c : Config L N) : ℝ := bump δ c / ∫ c, bump δ c ∂conf L N

theorem continuous_kern (δ : ℝ) : Continuous (kern δ : Config L N → ℝ) :=
  (continuous_bump δ).div_const _

theorem kern_nonneg (δ : ℝ) (c : Config L N) : 0 ≤ kern δ c :=
  div_nonneg (bump_nonneg δ c) (integral_nonneg fun c => bump_nonneg δ c)

theorem integral_kern {δ : ℝ} (hδ : 0 < δ) : ∫ c, kern δ c ∂conf L N = 1 := by
  simp only [kern, integral_div]
  exact div_self (integral_bump_pos hδ).ne'

theorem kern_eq_zero {δ : ℝ} {c : Config L N} (h : δ ≤ ‖c‖) : kern δ c = 0 := by
  rw [kern, bump, max_eq_left (by linarith), zero_div]

/-- The kernel as a continuous family of vectors `y ↦ kern δ (y - x)`. -/
def kernVec (L : ℝ) [Fact (0 < L)] (N : ℕ) (δ : ℝ) : C(Config L N, H (L := L) N) :=
  ⟨fun x => ContinuousMap.toLp 2 (conf L N) ℂ
      (ContinuousMap.curry ⟨fun p : Config L N × Config L N => (kern δ (p.2 - p.1) : ℂ),
        Complex.continuous_ofReal.comp ((continuous_kern δ).comp
          (continuous_snd.sub continuous_fst))⟩ x),
    (ContinuousMap.toLp 2 (conf L N) ℂ).continuous.comp (ContinuousMap.continuous _)⟩

theorem kernVec_coe (δ : ℝ) (x : Config L N) :
    (kernVec L N δ x : Config L N → ℂ) =ᵐ[conf L N] fun y => (kern δ (y - x) : ℂ) :=
  ContinuousMap.coeFn_toLp _ _

/-- The average with the kernel, as an operator in `L²`. -/
def avg (L : ℝ) [Fact (0 < L)] (N : ℕ) (δ : ℝ) : H (L := L) N →L[ℂ] H (L := L) N :=
  (BoundedContinuousFunction.toLp 2 (conf L N) ℂ).comp (pairing (kernVec L N δ))

theorem isCompactOperator_avg (δ : ℝ) : IsCompactOperator (avg L N δ) :=
  (isCompactOperator_pairing (kernVec L N δ)).clm_comp
    (BoundedContinuousFunction.toLp 2 (conf L N) ℂ)

theorem pairing_eq (δ : ℝ) {f : Config L N → ℂ} {F : H (L := L) N}
    (hF : (F : Config L N → ℂ) =ᵐ[conf L N] f) (x : Config L N) :
    pairing (kernVec L N δ) F x = ∫ c, (kern δ c : ℂ) * f (x + c) ∂conf L N := by
  have h1 : pairing (kernVec L N δ) F x = ∫ y, (kern δ (y - x) : ℂ) * f y ∂conf L N := by
    rw [pairing_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [kernVec_coe δ x, hF] with y h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  rw [h1, ← integral_add_right_eq_self (μ := conf L N) _ x]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  simp only [add_sub_cancel_right, add_comm x c]

/-- The average is close to the function, for the graph of a trial function. -/
theorem avg_trial {I : Interaction} {f : Config L N → ℂ} {w : GraphSpace L N}
    (hf : IsTrial I f) (hw : IsGraphOf I f w) {δ : ℝ} (hδ : 0 < δ) :
    ‖w .value - avg L N δ (w .value)‖ ≤ δ * gradSum w := by
  have hfc := hf.continuous
  have hG : 0 ≤ δ * gradSum w := mul_nonneg hδ.le (gradSum_nonneg w)
  have h1 : ∀ᵐ x ∂conf L N, ‖(w .value - avg L N δ (w .value) : H (L := L) N) x‖ₑ ^ 2 ≤
      ∫⁻ c, ENNReal.ofReal (kern δ c) * ‖f x - f (x + c)‖ₑ ^ 2 ∂conf L N := by
    filter_upwards [Lp.coeFn_sub (w .value) (avg L N δ (w .value)), hw.1,
      BoundedContinuousFunction.coeFn_toLp 2 (conf L N) ℂ (pairing (kernVec L N δ) (w .value))]
      with x a1 a2 a3
    have a4 : avg L N δ (w .value) x = ∫ c, (kern δ c : ℂ) * f (x + c) ∂conf L N := by
      rw [← pairing_eq δ hw.1 x]; exact a3
    rw [a1, Pi.sub_apply, a2, a4]
    have hv : Continuous fun c => f (x + c) := hfc.comp (continuous_const.add continuous_id)
    exact DriftProof.jensen (continuous_kern δ).measurable (kern_nonneg δ)
      (integrable_real (continuous_kern δ)) (integral_kern hδ) hv.aestronglyMeasurable
      (integrable_of_continuous ((Complex.continuous_ofReal.comp (continuous_kern δ)).mul hv)) _
  have hm : Measurable fun p : Config L N × Config L N =>
      ENNReal.ofReal (kern δ p.2) * ‖f p.1 - f (p.1 + p.2)‖ₑ ^ 2 := by
    have m1 : Continuous fun p : Config L N × Config L N => f p.1 - f (p.1 + p.2) :=
      (hfc.comp continuous_fst).sub (hfc.comp (continuous_fst.add continuous_snd))
    exact (((continuous_kern δ).comp continuous_snd).measurable.ennreal_ofReal).mul
      (m1.enorm.measurable.pow_const 2)
  have h2 : ‖w .value - avg L N δ (w .value)‖ₑ ^ 2 ≤ ENNReal.ofReal (δ * gradSum w) ^ 2 := by
    rw [enorm_sq_eq_lintegral]
    calc _ ≤ ∫⁻ x, ∫⁻ c, ENNReal.ofReal (kern δ c) * ‖f x - f (x + c)‖ₑ ^ 2
            ∂conf L N ∂conf L N := lintegral_mono_ae h1
      _ = ∫⁻ c, ∫⁻ x, ENNReal.ofReal (kern δ c) * ‖f x - f (x + c)‖ₑ ^ 2
            ∂conf L N ∂conf L N := lintegral_lintegral_swap hm.aemeasurable
      _ ≤ ∫⁻ c, ENNReal.ofReal (kern δ c) * ENNReal.ofReal (δ * gradSum w) ^ 2 ∂conf L N := by
          refine lintegral_mono fun c => ?_
          simp only
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rcases le_or_gt δ ‖c‖ with hc | hc
          · rw [kern_eq_zero hc, ENNReal.ofReal_zero, zero_mul, zero_mul]
          · obtain ⟨t, rfl, ht⟩ := exists_lift c
            gcongr
            refine (lintegral_congr fun x => ?_).trans_le
              (shift_trial hf hw fun i a => (ht i a).trans hc.le)
            rw [enorm_sub_rev]
      _ = _ := by
          rw [lintegral_mul_const _ (continuous_kern δ).measurable.ennreal_ofReal,
            ← ofReal_integral_eq_lintegral_ofReal (integrable_real (continuous_kern δ))
              (Eventually.of_forall (kern_nonneg δ)), integral_kern hδ, ENNReal.ofReal_one, one_mul]
  have h3 := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hG] at h3

/-- An estimate between continuous functions holds on the form domain if it holds for the graphs
of trial functions. -/
theorem le_of_trial {I : Interaction} {A B : GraphSpace L N → ℝ} (hA : Continuous A)
    (hB : Continuous B) (h : ∀ f w, IsTrial I f → IsGraphOf I f w → A w ≤ B w)
    {w : GraphSpace L N} (hw : w ∈ formDomain L I N) : A w ≤ B w := by
  obtain ⟨u, f, hu, hlim⟩ := exists_seq_of_mem hw
  exact le_of_tendsto_of_tendsto' ((hA.tendsto w).comp hlim) ((hB.tendsto w).comp hlim)
    fun n => h _ _ (hu n).1 (hu n).2

theorem continuous_value : Continuous fun w : GraphSpace L N => w .value :=
  PiLp.continuous_apply 2 _ FormIndex.value

theorem avg_form {I : Interaction} {w : GraphSpace L N} (hw : w ∈ formDomain L I N) {δ : ℝ}
    (hδ : 0 < δ) : ‖w .value - avg L N δ (w .value)‖ ≤ δ * gradSum w :=
  le_of_trial (A := fun w => ‖w .value - avg L N δ (w .value)‖) (B := fun w => δ * gradSum w)
    (continuous_value.sub ((avg L N δ).continuous.comp continuous_value)).norm
    (continuous_const.mul continuous_gradSum) (fun _ _ hf hg => avg_trial hf hg hδ) hw

/-! ### The theorem -/

/-- **The embedding of the form domain into `L²` is compact**, for every interaction. -/
theorem isCompactOperator_embed (I : Interaction) : IsCompactOperator (embed L I N) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun n : ℕ => (avg L N (1 / ((n : ℝ) + 1))).comp (embed L I N)) ?_
    (Eventually.of_forall fun n => (isCompactOperator_avg _).comp_clm (embed L I N))
  refine (tendsto_iff_norm_sub_tendsto_zero (E := formDomain L I N →L[ℂ] H (L := L) N)).2 ?_
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * (3 * N)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (3 * (N : ℝ))
  refine squeeze_zero (fun _ => ContinuousLinearMap.opNorm_nonneg _) (fun n => ?_) hlim
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 : ((avg L N (1 / ((n : ℝ) + 1))).comp (embed L I N) - embed L I N) w =
      -((w : GraphSpace L N) .value -
        avg L N (1 / ((n : ℝ) + 1)) ((w : GraphSpace L N) .value)) := by
    rw [neg_sub]; rfl
  rw [h1, norm_neg]
  calc _ ≤ 1 / ((n : ℝ) + 1) * gradSum (w : GraphSpace L N) := avg_form w.2 (hpos n)
    _ ≤ 1 / ((n : ℝ) + 1) * (3 * N * ‖(w : GraphSpace L N)‖) := by
        gcongr
        exact gradSum_le _
    _ = _ := by rw [show ‖(w : GraphSpace L N)‖ = ‖w‖ from rfl]; ring

/-- **The resolvent is compact**, for every interaction. -/
theorem isCompactOperator_resolvent (I : Interaction) : IsCompactOperator (resolvent L I N) :=
  (isCompactOperator_embed I).comp_clm (embed L I N).adjoint

end LandauDrag.CompactEmbed
