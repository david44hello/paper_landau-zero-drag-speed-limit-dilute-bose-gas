-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.EvolutionTranslate

@[expose] public section

/-!
# The density field

The periodised function of a smooth function with compact support is smooth, and it depends
continuously on parameters. Multiplication by a smooth symmetric function maps the closure of the
form domain into itself.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate Manifold

namespace LandauDrag.Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-! ### Periodised functions -/

omit [Fact (0 < L)] in
theorem isOpenQuotientMap_toTorus :
    IsOpenQuotientMap (toTorus : (Fin 3 → ℝ) → Torus L) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem exists_rep (y : ℝ) : ∃ n : ℤ, rep (y : AddCircle L) = y + L * n := by
  have h1 : ((rep (y : AddCircle L) - y : ℝ) : AddCircle L) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]; exact AddCircle.coe_equivIco
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff L).1 h1
  refine ⟨n, ?_⟩
  rw [zsmul_eq_mul] at hn
  linarith

/-- The periodised function does not depend on the choice of the representative. -/
theorem periodize_toTorus (f : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) :
    periodize (L := L) f (toTorus y) = ∑' z : Fin 3 → ℤ, f fun a => y a + L * z a := by
  choose n hn using fun a => exists_rep (L := L) (y a)
  rw [periodize, ← (Equiv.addRight n).tsum_eq fun z : Fin 3 → ℤ => f fun a => y a + L * z a]
  refine tsum_congr fun z => ?_
  congr 1
  funext a
  change rep (y a : AddCircle L) + L * z a = y a + L * ((z a + n a : ℤ) : ℝ)
  rw [hn]; push_cast; ring

theorem abs_le_eucl (x : Fin 3 → ℝ) (a : Fin 3) : |x a| ≤ eucl x :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun a => x a ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ a))

theorem continuous_eucl : Continuous eucl := by unfold eucl; fun_prop

theorem locallyFinite_shift (R : ℝ) : LocallyFinite fun z : Fin 3 → ℤ =>
    {y : Fin 3 → ℝ | eucl (fun a => y a + L * z a) ≤ R} := by
  have hL : 0 < L := Fact.out
  intro y₀
  refine ⟨Metric.ball y₀ 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
  set K : ℤ := ⌈(R + (‖y₀‖ + 1)) / L⌉ with hK
  refine (Set.finite_Icc (fun _ : Fin 3 => -K) fun _ => K).subset ?_
  rintro z ⟨y, hy, hball⟩
  have h : ∀ a, |(z a : ℝ)| ≤ K := fun a => by
    refine le_trans ?_ (Int.le_ceil _)
    rw [le_div_iff₀ hL]
    have h1 : |y a + L * z a| ≤ R := (abs_le_eucl (fun a => y a + L * z a) a).trans hy
    have h2 : |y a| ≤ ‖y₀‖ + 1 := by
      have h3 : ‖y‖ ≤ ‖y₀‖ + 1 := by
        have h4 := norm_le_norm_add_norm_sub' y y₀
        rw [Metric.mem_ball, dist_eq_norm] at hball
        linarith
      exact (norm_le_pi_norm y a).trans h3
    calc |(z a : ℝ)| * L = |L * z a| := by rw [abs_mul, abs_of_pos hL, mul_comm]
      _ = |(y a + L * z a) - y a| := by ring_nf
      _ ≤ |y a + L * z a| + |y a| := abs_sub _ _
      _ ≤ _ := add_le_add h1 h2
  rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun a => by exact_mod_cast (abs_le.1 (h a)).1, fun a => by exact_mod_cast (abs_le.1 (h a)).2⟩

/-- A periodised function that depends continuously on a parameter. -/
theorem continuous_periodize_param {X : Type*} [TopologicalSpace X] {g : X → (Fin 3 → ℝ) → ℝ}
    (hg : Continuous fun p : X × (Fin 3 → ℝ) => g p.1 p.2) {R : ℝ}
    (hR : ∀ x y, R < eucl y → g x y = 0) :
    Continuous fun p : X × Torus L => periodize (g p.1) p.2 := by
  have hq : IsOpenQuotientMap (Prod.map id toTorus : X × (Fin 3 → ℝ) → X × Torus L) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_toTorus
  rw [hq.isQuotientMap.continuous_iff]
  have hlf : LocallyFinite fun z : Fin 3 → ℤ => Function.support
      fun p : X × (Fin 3 → ℝ) => g p.1 fun a => p.2 a + L * z a := by
    refine ((locallyFinite_shift (L := L) R).preimage_continuous
      (continuous_snd (X := X))).subset fun z p hp => ?_
    by_contra hc
    exact hp (hR _ _ (not_le.1 hc))
  have h1 : (fun p : X × Torus L => periodize (g p.1) p.2) ∘ Prod.map id toTorus =
      fun p : X × (Fin 3 → ℝ) => ∑ᶠ z : Fin 3 → ℤ, g p.1 fun a => p.2 a + L * z a := by
    funext p
    change periodize (g p.1) (toTorus p.2) = _
    rw [periodize_toTorus, tsum_eq_finsum (hlf.point_finite p)]
  rw [h1]
  refine continuous_finsum (fun z => ?_) hlf
  have h2 : Continuous fun p : X × (Fin 3 → ℝ) => (p.1, fun a => p.2 a + L * z a) := by fun_prop
  exact hg.comp h2

theorem _root_.LandauDrag.IsTest.exists_radius {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ∃ R, ∀ y, R < eucl y → f y = 0 := by
  obtain ⟨R, hR⟩ := hf.2.exists_bound_of_continuousOn continuous_eucl.continuousOn
  refine ⟨R, fun y hy => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  exact absurd ((le_abs_self _).trans (hR y h)) (not_le.2 hy)

theorem continuous_periodize' {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    Continuous (periodize f : Torus L → ℝ) := by
  obtain ⟨R, hR⟩ := hf.exists_radius
  have h := continuous_periodize_param (L := L) (X := Unit) (g := fun _ => f)
    (hf.1.continuous.comp continuous_snd) (fun _ => hR)
  exact h.comp (continuous_const.prodMk continuous_id : Continuous fun x : Torus L => ((), x))

theorem contDiff_periodize' {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ContDiff ℝ ∞ fun y : Fin 3 → ℝ => periodize (L := L) f (toTorus y) := by
  obtain ⟨R, hR⟩ := hf.exists_radius
  have hlf : LocallyFinite fun z : Fin 3 → ℤ => Function.support
      fun y : Fin 3 → ℝ => f fun a => y a + L * z a :=
    (locallyFinite_shift (L := L) R).subset fun z p hp => by
      by_contra hc
      exact hp (hR _ (not_le.1 hc))
  have h1 : (fun y : Fin 3 → ℝ => periodize (L := L) f (toTorus y)) =
      fun y => ∑ᶠ z : Fin 3 → ℤ, f fun a => y a + L * z a := by
    funext y
    rw [periodize_toTorus, tsum_eq_finsum (hlf.point_finite y)]
  rw [h1, ← contMDiff_iff_contDiff]
  refine contMDiff_finsum (fun z => ?_) hlf
  rw [contMDiff_iff_contDiff]
  have h2 : ContDiff ℝ ∞ fun y : Fin 3 → ℝ => fun a => y a + L * (z a : ℝ) := by fun_prop
  exact hf.1.comp h2

/-! ### The field as a function of the configuration -/

theorem continuous_field (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    Continuous (field D f : Config L N → ℝ) := by
  have h := continuous_periodize' (L := L) hf
  unfold field
  fun_prop

theorem contDiff_field (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ContDiff ℝ ∞ fun y : Fin N → Fin 3 → ℝ => field D f (wrap y : Config L N) := by
  have h := contDiff_periodize' (L := L) hf
  have h1 : ∀ j : Fin N, ContDiff ℝ ∞ fun y : Fin N → Fin 3 → ℝ =>
      periodize (L := L) f (toTorus (y j)) := fun j => by
    have h2 : ContDiff ℝ ∞ fun y : Fin N → Fin 3 → ℝ => y j := by fun_prop
    exact h.comp h2
  exact contDiff_const.mul ((ContDiff.sum fun j _ => h1 j).sub contDiff_const)

theorem field_symm (D : ℝ) (f : (Fin 3 → ℝ) → ℝ) (σ : Equiv.Perm (Fin N)) (x : Config L N) :
    field D f (fun i => x (σ i)) = field D f x := by
  rw [field, field, Equiv.sum_comp σ fun i => periodize f (x i)]

/-! ### Multiplication operators -/

theorem mulVec_memLp {g : Config L N → ℂ} (hg : Continuous g) (Ψ : H (L := L) N) :
    MemLp (fun x => g x * Ψ x) 2 (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine (Lp.memLp Ψ).of_le_mul (c := c)
    (hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable Ψ)) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc x trivial) (norm_nonneg _)

theorem mulVec_coe {g : Config L N → ℂ} (hg : Continuous g) (Ψ : H (L := L) N) :
    (mulVec g Ψ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume] fun x => g x * Ψ x := by
  rw [mulVec, toL2, dite_eq_left (mulVec_memLp hg Ψ)]
  exact (mulVec_memLp hg Ψ).coeFn_toLp

/-- Multiplication by a continuous function as a bounded operator. -/
def mulL (g : C(Config L N, ℂ)) : H (L := L) N →L[ℂ] H (L := L) N :=
  LinearMap.mkContinuous
    { toFun := mulVec g
      map_add' := fun F G => by
        ext1
        filter_upwards [mulVec_coe g.continuous (F + G), mulVec_coe g.continuous F,
          mulVec_coe g.continuous G, Lp.coeFn_add F G, Lp.coeFn_add (mulVec g F) (mulVec g G)]
          with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c F => by
        ext1
        filter_upwards [mulVec_coe g.continuous (c • F), mulVec_coe g.continuous F,
          Lp.coeFn_smul c F, Lp.coeFn_smul c (mulVec g F)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring } ‖g‖ fun F => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [mulVec_coe g.continuous F] with x h1
    change ‖mulVec g F x‖ ≤ _
    rw [h1, norm_mul]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _)

theorem mulL_apply (g : C(Config L N, ℂ)) (Ψ : H (L := L) N) : mulL g Ψ = mulVec g Ψ := rfl

theorem norm_mulL_le (g : C(Config L N, ℂ)) : ‖mulL g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem mulL_sub (g h : C(Config L N, ℂ)) : mulL g - mulL h = mulL (g - h) := by
  ext1 Ψ
  ext1
  rw [_root_.sub_apply, mulL_apply, mulL_apply, mulL_apply]
  filter_upwards [mulVec_coe g.continuous Ψ, mulVec_coe h.continuous Ψ,
    mulVec_coe (g - h).continuous Ψ, Lp.coeFn_sub (mulVec g Ψ) (mulVec h Ψ)] with x h1 h2 h3 h4
  rw [h4, Pi.sub_apply, h1, h2, h3, ContinuousMap.sub_apply, sub_mul]

theorem continuous_mulL : Continuous (mulL : C(Config L N, ℂ) → _) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun g h => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, mulL_sub, NNReal.coe_one, one_mul]
  exact norm_mulL_le _

/-- Multiplication by a real function is symmetric. -/
theorem inner_mulL {g : C(Config L N, ℂ)} (hg : ∀ x, conj (g x) = g x) (Φ Ψ : H (L := L) N) :
    ⟪mulL g Φ, Ψ⟫_ℂ = ⟪Φ, mulL g Ψ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulVec_coe g.continuous Φ, mulVec_coe g.continuous Ψ] with x h1 h2
  rw [mulL_apply, mulL_apply, h1, h2, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left,
    inner_smul_right, hg]

omit [Fact (0 < L)] in
theorem _root_.LandauDrag.IsTrial.mul {I : Interaction} {Φ g : Config L N → ℂ} (h : IsTrial I Φ)
    (hs : ContDiff ℝ ∞ fun y => g (wrap y))
    (hσ : ∀ (σ : Equiv.Perm (Fin N)) (x : Config L N), g (fun i => x (σ i)) = g x) :
    IsTrial I fun x => g x * Φ x where
  smooth := hs.mul h.smooth
  support := (tsupport_mul_subset_right (f := g) (g := Φ)).trans h.support
  symmetric := fun σ x => by rw [hσ, h.symmetric]

/-- Multiplication by a smooth symmetric function preserves the closure of the form domain. -/
theorem mulL_mem {I : Interaction} {g : C(Config L N, ℂ)}
    (hs : ContDiff ℝ ∞ fun y => g (wrap y))
    (hσ : ∀ (σ : Equiv.Perm (Fin N)) (x : Config L N), g (fun i => x (σ i)) = g x)
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ ranClosure (embed L I N)) :
    mulL g Ψ ∈ ranClosure (embed L I N) := by
  have hle : ranClosure (embed L I N) ≤
      (ranClosure (embed L I N)).comap (mulL g).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (isClosed_ranClosure.preimage (mulL g).continuous)
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, Φ, hu, hlim⟩ := exists_seq_of_mem v.2
    have h1 : Tendsto (fun n => mulL g (u n .value)) atTop (𝓝 (mulL g ((v : GraphSpace L N) .value))) :=
      ((mulL g).continuous.tendsto _).comp (tendsto_component hlim .value)
    refine isClosed_ranClosure.mem_of_tendsto h1 (Eventually.of_forall fun n => ?_)
    have ht := (hu n).1.mul hs hσ
    have hd : ∀ i a, MemLp (pderiv (fun x => g x * Φ n x) i a) 2
        (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := fun i a =>
      memLp_of_continuous (continuous_pderiv (Φ := fun x => g x * Φ n x) ht.smooth i a)
    -- the graph of the product
    let w : GraphSpace L N := WithLp.toLp 2 fun j => match j with
      | .value => mulL g (u n .value)
      | .grad i a => (hd i a).toLp _
      | .pot => mulL g (u n .pot)
    have hw : IsGraphOf I (fun x => g x * Φ n x) w := by
      refine ⟨?_, fun i a => ?_, ?_⟩
      · filter_upwards [mulVec_coe g.continuous (u n .value), (hu n).2.1] with x h2 h3
        change mulVec g (u n .value) x = _
        rw [h2, h3]
      · exact (hd i a).coeFn_toLp
      · filter_upwards [mulVec_coe g.continuous (u n .pot), (hu n).2.2.2] with x h2 h3
        change mulVec g (u n .pot) x = _
        rw [h2, h3]; ring
    exact mem_ranClosure (J := embed L I N) ⟨w, mem_formDomain_of_graph ht hw⟩
  exact hle hΨ

/-! ### The field operators -/

/-- The field as a complex continuous function. -/
def fieldC (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : C(Config L N, ℂ) :=
  ⟨fun x => (field D f x : ℂ), Complex.continuous_ofReal.comp (continuous_field D hf)⟩

/-- The phase factor of the Weyl operator. -/
def weylC (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : C(Config L N, ℂ) :=
  ⟨fun x => Complex.exp (field D f x * Complex.I), Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_field D hf)).mul continuous_const)⟩

theorem fieldOp_eq (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Ψ : H (L := L) N) :
    fieldOp D f Ψ = mulL (fieldC D hf) Ψ := rfl

theorem weyl_eq (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Ψ : H (L := L) N) :
    weyl D f Ψ = mulL (weylC D hf) Ψ := rfl

theorem conj_fieldC (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (x : Config L N) :
    conj (fieldC D hf x) = fieldC D hf x := Complex.conj_ofReal _

theorem fieldC_mem {I : Interaction} (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ ranClosure (embed L I N)) :
    mulL (fieldC D hf) Ψ ∈ ranClosure (embed L I N) :=
  mulL_mem (Complex.ofRealCLM.contDiff.comp (contDiff_field D hf))
    (fun σ x => congrArg (fun r : ℝ => (r : ℂ)) (field_symm D f σ x)) hΨ

theorem weylC_mem {I : Interaction} (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ ranClosure (embed L I N)) :
    mulL (weylC D hf) Ψ ∈ ranClosure (embed L I N) :=
  mulL_mem (((Complex.ofRealCLM.contDiff.comp (contDiff_field D hf)).mul contDiff_const).cexp)
    (fun σ x => congrArg (fun r : ℝ => Complex.exp (r * Complex.I)) (field_symm D f σ x)) hΨ

/-! ### The field of a drive -/

theorem _root_.LandauDrag.IsDrive.isTest {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : IsTest (f t) := by
  obtain ⟨R, hR⟩ := hf.2 T
  refine ⟨hf.1.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max R 0))
    fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro a
  by_contra hc
  refine hx (hR t ht x ?_)
  exact (le_max_left R 0).trans_lt ((not_le.1 hc).trans_le (abs_le_eucl x a))

/-- The field of a drive depends continuously on time and configuration. -/
theorem continuous_drive_field (D : ℝ) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) (T : ℝ) :
    Continuous fun p : Set.Icc 0 T × Config L N => field D (f p.1) p.2 := by
  obtain ⟨R, hR⟩ := hf.2 T
  have hc : Continuous fun p : Set.Icc 0 T × (Fin 3 → ℝ) => f p.1 p.2 :=
    hf.1.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have h1 := continuous_periodize_param (L := L) (X := Set.Icc 0 T) (g := fun t => f t) hc
    (fun t => hR t t.2)
  have h2 : ∀ j : Fin N, Continuous fun p : Set.Icc 0 T × Config L N =>
      periodize (f p.1) (p.2 j) := fun j =>
    h1.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
  have h3 : Continuous fun t : Set.Icc 0 T => ∫ y, f t y := by
    have h4 := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun (t : Set.Icc 0 T) y => f t y) hc
      (isCompact_closedBall (0 : Fin 3 → ℝ) (max R 0))
    refine h4.congr fun t => setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    refine hR t t.2 y ?_
    by_contra hcc
    refine hy ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    exact fun a => (abs_le_eucl y a).trans ((not_lt.1 hcc).trans (le_max_left _ _))
  exact continuous_const.mul ((continuous_finsetSum _ fun j _ => h2 j).sub
    (continuous_const.mul (h3.comp continuous_fst)))

/-- The field operators of a drive on `[0, T]`, constant outside this interval. -/
def driveOp (N : ℕ) (D : ℝ) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T)
    (t : ℝ) : H (L := L) N →L[ℂ] H (L := L) N :=
  mulL ((ContinuousMap.curry ⟨fun p : Set.Icc 0 T × Config L N => (field D (f p.1) p.2 : ℂ),
    Complex.continuous_ofReal.comp (continuous_drive_field D hf T)⟩) (Set.projIcc 0 T hT t))

theorem continuous_driveOp (D : ℝ) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ}
    (hT : 0 ≤ T) : Continuous (driveOp (L := L) N D hf hT) :=
  continuous_mulL.comp ((ContinuousMap.continuous _).comp continuous_projIcc)

theorem exists_bound_driveOp (D : ℝ) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ}
    (hT : 0 ≤ T) : ∃ M, ∀ t, ‖driveOp (L := L) N D hf hT t‖ ≤ M :=
  ⟨_, fun _ => (norm_mulL_le _).trans (ContinuousMap.norm_coe_le_norm _ _)⟩

theorem driveOp_apply (D : ℝ) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (Ψ : H (L := L) N) :
    driveOp N D hf hT t Ψ = fieldOp D (f t) Ψ := by
  rw [driveOp, Set.projIcc_of_mem hT ht]
  rfl

end LandauDrag.Evo
