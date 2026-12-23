-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.StrongKeep
public import LandauDrag.Targets.LinearTest

@[expose] public section

/-!
# The energy of a density insertion

The vector `X(f) Ω` lies in the form domain, its energy above the ground energy is the expectation of
`D⁻¹ ∑_j |∇f(x_j)|²`, and by translation invariance this is `∫ |∇f|²`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Part1Proof

open StaticProof CurrentProof StrongProof

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-! ### Multiplication by the field on the form domain -/

/-- The vector `(X Φ, X ∇Φ + ∇X Φ, X √V Φ)`. -/
def fieldGraph (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (w : GraphSpace L N) : GraphSpace L N :=
  WithLp.toLp 2 fun j => match j with
    | .value => fieldOp D f (w .value)
    | .grad i b => fieldOp D f (w (.grad i b)) + (((√D)⁻¹ : ℝ) : ℂ) •
        Evo.mulL (pointC (isTest_partialD b hf) i) (w .value)
    | .pot => fieldOp D f (w .pot)

theorem fieldGraph_mem {I : Interaction} (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    {w : GraphSpace L N} (hw : w ∈ formDomain L I N) : fieldGraph D hf w ∈ formDomain L I N := by
  obtain ⟨u, Φ, hu, hlim⟩ := exists_seq_of_mem hw
  have hW : Continuous fun Φ : H (L := L) N => fieldOp D f Φ := (Evo.mulL (Evo.fieldC D hf)).continuous
  have hT : Tendsto (fun n => fieldGraph D hf (u n)) atTop (𝓝 (fieldGraph D hf w)) := by
    have hpi : Tendsto (fun n => WithLp.ofLp (fieldGraph D hf (u n))) atTop
        (𝓝 (WithLp.ofLp (fieldGraph D hf w))) := by
      rw [tendsto_pi_nhds]
      intro j
      cases j with
      | value => exact (hW.tendsto _).comp (tendsto_component hlim .value)
      | grad i b =>
        exact ((hW.tendsto _).comp (tendsto_component hlim (.grad i b))).add
          ((((Evo.mulL (pointC (isTest_partialD b hf) i)).continuous.tendsto _).comp
            (tendsto_component hlim .value)).const_smul _)
      | pot => exact (hW.tendsto _).comp (tendsto_component hlim .pot)
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hpi
  refine (isClosed_formDomain I).mem_of_tendsto hT (Eventually.of_forall fun n => ?_)
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun y => Evo.fieldC (L := L) (N := N) D hf (wrap y) :=
    Complex.ofRealCLM.contDiff.comp (Evo.contDiff_field D hf)
  have ht : IsTrial I fun x => Evo.fieldC D hf x * Φ n x := (hu n).1.mul hs fun σ x =>
    congrArg (fun r : ℝ => (r : ℂ)) (Evo.field_symm D f σ x)
  refine mem_formDomain_of_graph ht ⟨?_, fun i b => ?_, ?_⟩
  · filter_upwards [fieldOp_coe D hf (u n .value), (hu n).2.1] with x a1 a2
    change fieldOp D f (u n .value) x = _
    rw [a1, a2]; rfl
  · filter_upwards [fieldOp_coe D hf (u n (.grad i b)), (hu n).2.1, (hu n).2.2.1 i b,
      Lp.coeFn_add (fieldOp D f (u n (.grad i b))) ((((√D)⁻¹ : ℝ) : ℂ) •
        Evo.mulL (pointC (isTest_partialD b hf) i) (u n .value)),
      Lp.coeFn_smul (((√D)⁻¹ : ℝ) : ℂ) (Evo.mulL (pointC (isTest_partialD b hf) i) (u n .value)),
      Evo.mulVec_coe (pointC (isTest_partialD b hf) i).continuous (u n .value)]
      with x a1 a2 a3 a4 a5 a6
    change (fieldOp D f _ + _ : H (L := L) N) x = _
    have hd0 : HasDerivAt (fun t : ℝ => Evo.fieldC D hf (x + lineShift L i b t))
        (((√D)⁻¹ * periodize (partialD b f) (x i) : ℝ) : ℂ) 0 := (hasDerivAt_field D hf x i b).ofReal_comp
    have hd := (hd0.mul (hasDerivAt_config (hu n).1.smooth x i b)).deriv
    simp only [lineShift_zero, add_zero] at hd
    refine Eq.trans ?_ hd.symm
    rw [a4, Pi.add_apply, a1, a5, Pi.smul_apply, Evo.mulL_apply, a6, a2, a3, smul_eq_mul]
    change (field D f x : ℂ) * _ + _ * ((periodize (partialD b f) (x i) : ℂ) * _) =
      _ + (field D f x : ℂ) * _
    push_cast
    ring
  · filter_upwards [fieldOp_coe D hf (u n .pot), (hu n).2.2.2] with x a1 a2
    change fieldOp D f (u n .pot) x = _
    rw [a1, a2]
    change (field D f x : ℂ) * _ = _ * ((field D f x : ℂ) * _)
    ring

/-! ### The density of an invariant state -/

theorem integral_periodize {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsTest χ) {R : ℝ}
    (hR : ∀ v, R < eucl v → χ v = 0) (hL : 2 * R < L) :
    ∫ v : Torus L, periodize χ v = ∫ v, χ v := by
  have hL0 : 0 < L := Fact.out
  set c : Fin 3 → ℝ := fun _ => (L - 1) / 2 with hc
  set g : (Fin 3 → ℝ) → ℝ := fun v => χ (v + -c) with hg
  have hgt : IsTest g := isTest_shift hχ (-c)
  have hshift : ∀ v : Torus L, periodize χ (v + toTorus (-c)) = periodize g v := fun v => by
    obtain ⟨u, rfl⟩ := Evo.isOpenQuotientMap_toTorus.surjective v
    have h2 : (toTorus u + toTorus (-c) : Torus L) = toTorus (u + -c) := by
      funext a; simp [toTorus]
    rw [h2, Evo.periodize_toTorus, Evo.periodize_toTorus]
    refine tsum_congr fun z => ?_
    rw [hg]
    congr 1
    funext a
    simp only [Pi.add_apply]
    ring
  have hzero : ∀ (v : Fin 3 → ℝ) (a : Fin 3), L / 2 ≤ |v a - (L - 1) / 2| → g v = 0 := fun v a h => by
    refine hR _ (lt_of_lt_of_le ?_ (Evo.abs_le_eucl _ a))
    have h3 : (v + -c) a = v a - (L - 1) / 2 := by simp [hc, sub_eq_add_neg]
    rw [h3]
    linarith
  have hrep : ∀ v : Torus L, periodize g v = g fun a => rep (v a) := fun v => by
    rw [periodize, tsum_eq_single 0 fun z hz => ?_]
    · congr 1; funext a; simp
    · obtain ⟨a, ha⟩ := Function.ne_iff.1 hz
      refine hzero _ a ?_
      have h4 := LinearAux.rep_mem (v a)
      have h5 : (1 : ℝ) ≤ |(z a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
      rcases le_abs.1 h5 with h6 | h6
      · refine le_trans ?_ (le_abs_self _)
        nlinarith [h4.1]
      · refine le_trans ?_ (neg_le_abs _)
        nlinarith [h4.2]
  have hcube : ∀ v ∉ LinearAux.cube L, g v = 0 := fun v hv => by
    by_contra hne
    refine hv fun a _ => ?_
    have h6 : |v a - (L - 1) / 2| < L / 2 := not_le.1 fun h => hne (hzero v a h)
    rw [abs_lt] at h6
    constructor <;> linarith [h6.1, h6.2]
  have hm := LinearAux.measurePreserving_rep3 (L := L)
  calc ∫ v : Torus L, periodize χ v = ∫ v : Torus L, periodize χ (v + toTorus (-c)) :=
        (integral_add_right_eq_self (fun v : Torus L => periodize χ v) (toTorus (-c))).symm
    _ = ∫ v : Torus L, g fun a => rep (v a) := by simp_rw [hshift, hrep]
    _ = ∫ v in LinearAux.cube L, g v := by
        rw [← hm.map_eq, integral_map hm.measurable.aemeasurable]
        exact hgt.1.continuous.aestronglyMeasurable
    _ = ∫ v, g v := setIntegral_eq_integral_of_forall_compl_eq_zero hcube
    _ = ∫ v, χ v := integral_add_right_eq_self χ (-c)

theorem volume_torus : (volume : Measure (Torus L)).real Set.univ = L ^ 3 := by
  have hL0 : 0 < L := Fact.out
  rw [Measure.real, volume_pi, Measure.pi_univ]
  simp [hL0.le]

/-- The one-particle density of an invariant vector is constant. -/
theorem density_const {Φ : H (L := L) N} (h : ∀ y : Torus L, translate y Φ = Φ) {q : Torus L → ℝ}
    (hq : Continuous q) (i : Fin N) :
    L ^ 3 * ∫ y, q (y i) * ‖Φ y‖ ^ 2 ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) =
      (∫ v, q v) * ‖Φ‖ ^ 2 := by
  set μN := Measure.pi fun _ : Fin N => (volume : Measure (Torus L)) with hμ
  have h1 : ∀ v : Torus L, ∫ y, q (y i + v) * ‖Φ y‖ ^ 2 ∂μN = ∫ y, q (y i) * ‖Φ y‖ ^ 2 ∂μN := fun v => by
    have hmp := Evo.measurePreserving_diag (L := L) (N := N) v
    have h2 : ∫ y, q ((y + Evo.diag N v) i) * ‖Φ (y + Evo.diag N v)‖ ^ 2 ∂μN =
        ∫ y, q (y i) * ‖Φ y‖ ^ 2 ∂μN := by
      have : μN.IsAddRightInvariant := Measure.pi.isAddRightInvariant _
      exact integral_add_right_eq_self (μ := μN) (fun y : Config L N => q (y i) * ‖Φ y‖ ^ 2) (Evo.diag N v)
    rw [← h2]
    refine integral_congr_ae ?_
    have h3 := Evo.translate_coe v Φ
    rw [h v] at h3
    filter_upwards [h3] with y hy
    rw [← hy]
    rfl
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  have hint : Integrable (Function.uncurry fun (v : Torus L) (y : Config L N) =>
      q (y i + v) * ‖Φ y‖ ^ 2) (volume.prod μN) := by
    have h4 : Integrable (fun p : Torus L × Config L N => C * ‖Φ p.2‖ ^ 2) (volume.prod μN) :=
      ((integrable_sq Φ).comp_snd volume).const_mul C
    refine h4.mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable (f := fun p : Torus L × Config L N => q (p.2 i + p.1))
        (by fun_prop) |>.mul ?_
      exact ((integrable_sq Φ).comp_snd (volume : Measure (Torus L))).aestronglyMeasurable
    · change ‖q (p.2 i + p.1) * ‖Φ p.2‖ ^ 2‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖Φ p.2‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (hC _ trivial) (by positivity)
  have h5 := integral_integral_swap hint
  simp_rw [h1] at h5
  rw [integral_const, volume_torus, smul_eq_mul] at h5
  rw [h5, norm_sq_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_mul_const]
  congr 1
  simp_rw [add_comm (y i)]
  exact integral_add_right_eq_self q (y i)

theorem partialD_support {f : (Fin 3 → ℝ) → ℝ} {R : ℝ} (h : ∀ x, R < eucl x → f x = 0) (b : Fin 3)
    (x : Fin 3 → ℝ) (hx : R < eucl x) : partialD b f x = 0 := by
  have h1 : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const Evo.continuous_eucl).mem_nhds hx] with y hy
    exact h y hy
  rw [partialD, h1.fderiv_eq, fderiv_fun_const]
  rfl

/-- The energy of `X(f) Ω`. -/
theorem energy_field_aux {K : ℝ} [Fact (0 < K)] {I : Interaction} (hI : I.Regular K N)
    (hc : IsCompactOperator (LandauDrag.resolvent K I N)) {Ω : H (L := K) N}
    (hΩ : IsPositiveGround I Ω) {D : ℝ} (hD : 0 < D) (hN : D = N / K ^ 3)
    {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {R : ℝ}
    (hsupp : ∀ x, R < eucl x → f x = 0) (hK : 2 * R < K) :
    Integrable Prod.fst (jointLaw I (fieldOp D f Ω)) ∧
      ∫ q, q.1 ∂jointLaw I (fieldOp D f Ω) = gradSq f := by
  have hK0 : 0 < K := Fact.out
  have hinv : ∀ y : Torus K, translate y Ω = Ω := translate_ground hI hΩ.1
  obtain ⟨⟨hnorm, ω, hω, rfl, hmin⟩, hpos⟩ := hΩ
  have hpos' : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus K))),
      0 ≤ (ω .value x).re ∧ ((ω .value x).re : ℂ) = ω .value x := by
    filter_upwards [hpos] with x hx
    exact ⟨hx.1, Complex.ext rfl (by simp [hx.2])⟩
  have hv := fieldGraph_mem (I := I) D hf hω
  obtain ⟨h1, h2⟩ := integral_fst_jointLaw hc hv
  refine ⟨h1, ?_⟩
  change ∫ q, q.1 ∂jointLaw I (fieldGraph D hf ω .value) = _
  rw [h2]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Evo.fieldC (L := K) (N := N) D hf).continuous.continuousOn
  obtain ⟨-, e1⟩ := energy_identity hI hω hnorm hmin hpos' hv (F := fun x => (field D f x : ℂ))
    (fun x => hC x trivial) (fieldOp_coe D hf (ω .value))
  rw [Evo.formEnergy_ground hω hnorm hmin] at e1
  rw [← e1]
  set χ : (Fin 3 → ℝ) → ℝ := fun v => ∑ b, partialD b f v ^ 2 with hχ
  have hd2 : ∀ b, IsTest fun v => partialD b f v ^ 2 := fun b =>
    ⟨(isTest_partialD b hf).1.pow 2,
      (isTest_partialD b hf).2.comp_left (g := fun s : ℝ => s ^ 2) (by simp)⟩
  have hs2 : ((√D)⁻¹) ^ 2 = D⁻¹ := by rw [inv_pow, Real.sq_sqrt hD.le]
  have hterm : ∀ i b, ∫ x, ‖fieldGraph D hf ω (.grad i b) x - (field D f x : ℂ) * ω (.grad i b) x‖ ^ 2
      ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus K))) =
      D⁻¹ * ((K ^ 3)⁻¹ * ∫ v, partialD b f v ^ 2) := fun i b => by
    have hq : Continuous fun v : Torus K => periodize (partialD b f) v ^ 2 :=
      (Evo.continuous_periodize' (isTest_partialD b hf)).pow 2
    have h3 := density_const hinv hq i
    have h4 : ∫ v : Torus K, periodize (partialD b f) v ^ 2 = ∫ v, partialD b f v ^ 2 := by
      rw [← integral_periodize (L := K) (hd2 b) (R := R)
        (fun v hv => by rw [partialD_support hsupp b v hv]; simp) hK]
      exact integral_congr_ae (Eventually.of_forall fun v =>
        periodize_sq (partialD_support hsupp b) hK v)
    rw [h4, hnorm, one_pow, mul_one] at h3
    rw [← h3, inv_mul_cancel_left₀ (by positivity), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [fieldOp_coe D hf (ω (.grad i b)),
      Lp.coeFn_add (fieldOp D f (ω (.grad i b))) ((((√D)⁻¹ : ℝ) : ℂ) •
        Evo.mulL (pointC (isTest_partialD b hf) i) (ω .value)),
      Lp.coeFn_smul (((√D)⁻¹ : ℝ) : ℂ) (Evo.mulL (pointC (isTest_partialD b hf) i) (ω .value)),
      Evo.mulVec_coe (pointC (isTest_partialD b hf) i).continuous (ω .value)] with x a1 a2 a3 a4
    change ‖(fieldOp D f (ω (.grad i b)) + _ : H (L := K) N) x - _‖ ^ 2 = _
    rw [a2, Pi.add_apply, a1, a3, Pi.smul_apply, Evo.mulL_apply, a4, add_sub_cancel_left, smul_eq_mul]
    change ‖_ * ((periodize (partialD b f) (x i) : ℂ) * _)‖ ^ 2 = _
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, hs2]
  have hgrad : gradSq f = ∑ b, ∫ v, partialD b f v ^ 2 :=
    integral_finsetSum _ fun b _ => (hd2 b).1.continuous.integrable_of_hasCompactSupport (hd2 b).2
  have hN0 : (N : ℝ) = D * K ^ 3 := by rw [hN]; field_simp
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, ← hgrad, hN0]
  field_simp

end LandauDrag.Part1Proof
