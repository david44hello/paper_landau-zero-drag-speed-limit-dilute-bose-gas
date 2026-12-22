-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.CovarianceModes

@[expose] public section

/-!
# The average over the centre of the test

Young's inequality for the Neumann coefficients of a translated test: for vectors `ξ_q` that do
not depend on the centre `y`,
`∫ ‖∑_q k_q(y) ξ_q‖² dy ≤ ‖f‖₁² ∑_q ‖ξ_q‖²`.
Fatou's lemma carries this over to infinitely many modes.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Annih

open LandauDrag.Cov

/-! ### The set of centres and the size of the tests -/

theorem centres_eq (E : ℕ) (β : Fin 3 → ℕ) :
    centres E β = Set.univ.pi fun b =>
      Set.Ioo (-(1 / 2) + (E : ℝ) * β b + √E) (-(1 / 2) + (E : ℝ) * (β b + 1) - √E) := by
  ext y
  simp only [centres, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioo]

theorem measurableSet_centres (E : ℕ) (β : Fin 3 → ℕ) : MeasurableSet (centres E β) := by
  rw [centres_eq]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo

/-- The centres fill at least one eighth of the box. -/
theorem centres_inv_le {E : ℕ} (hE : 16 ≤ (E : ℝ)) (β : Fin 3 → ℕ) :
    (volume (centres E β))⁻¹ ≤ ENNReal.ofReal (8 / (E : ℝ) ^ 3) := by
  have hE0 : (0 : ℝ) < E := by linarith
  have h1 : √(E : ℝ) * 4 ≤ E := by
    have h2 : (4 : ℝ) ≤ √(E : ℝ) := Real.le_sqrt_of_sq_le (by
      rw [show (4 : ℝ) ^ 2 = 16 by norm_num]; exact hE)
    nlinarith [Real.mul_self_sqrt hE0.le, Real.sqrt_nonneg (E : ℝ)]
  have h3 : ENNReal.ofReal ((E / 2 : ℝ) ^ 3) ≤ volume (centres E β) := by
    rw [centres_eq, Real.volume_pi_Ioo, ENNReal.ofReal_pow (by positivity)]
    calc ENNReal.ofReal (E / 2 : ℝ) ^ 3 = ∏ _b : Fin 3, ENNReal.ofReal (E / 2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod fun b _ => ENNReal.ofReal_le_ofReal (by linarith)
  refine (ENNReal.inv_le_inv.2 h3).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp
  norm_num

theorem mem_Icc_of_ne_zero {f : (Fin 3 → ℝ) → ℝ} {R : ℝ} (hf0 : ∀ x, R < eucl x → f x = 0)
    {x : Fin 3 → ℝ} (hx : f x ≠ 0) : x ∈ Set.Icc (fun _ : Fin 3 => -R) fun _ => R := by
  have h1 : eucl x ≤ R := not_lt.1 fun h => hx (hf0 x h)
  exact ⟨fun a => (abs_le.1 ((Evo.abs_le_eucl x a).trans h1)).1,
    fun a => (abs_le.1 ((Evo.abs_le_eucl x a).trans h1)).2⟩

theorem lintegral_test_le {f : (Fin 3 → ℝ) → ℝ} {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hf : TestBound R B f) : ∫⁻ x, ‖f x‖ₑ ≤ ENNReal.ofReal (B * (2 * R) ^ 3) := by
  calc ∫⁻ x, ‖f x‖ₑ ≤ ∫⁻ x, (Set.Icc (fun _ : Fin 3 => -R) fun _ => R).indicator
        (fun _ => ENNReal.ofReal B) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : f x = 0
        · simp [hx]
        · rw [Set.indicator_of_mem (mem_Icc_of_ne_zero hf.2.1 hx), ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hf.2.2.1 x)
    _ = _ := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_mul hB.le,
          ← ENNReal.ofReal_pow (by linarith)]
        congr 3
        ring

theorem integral_test_sq_le {f : (Fin 3 → ℝ) → ℝ} {R B : ℝ} (hR : 0 < R)
    (hf : TestBound R B f) : ∫ x, f x ^ 2 ≤ B ^ 2 * (2 * R) ^ 3 := by
  have h1 : ∫ x, (Set.Icc (fun _ : Fin 3 => -R) fun _ => R).indicator (fun _ => B ^ 2) x =
      B ^ 2 * (2 * R) ^ 3 := by
    rw [integral_indicator_const _ measurableSet_Icc, measureReal_def,
      Real.volume_Icc_pi_toReal fun _ => by linarith, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  have hc : Continuous fun x => f x * f x := hf.1.1.continuous.mul hf.1.1.continuous
  have h2 : Integrable fun x => f x * f x :=
    hc.integrable_of_hasCompactSupport hf.1.2.mul_right
  have h3 : Integrable ((Set.Icc (fun _ : Fin 3 => -R) fun _ => R).indicator
      fun _ => B ^ 2) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  rw [← h1]
  simp_rw [sq (f _)]
  refine integral_mono h2 h3 fun x => ?_
  change f x * f x ≤ _
  by_cases hx : f x = 0
  · rw [hx, zero_mul]
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg B) x
  · rw [Set.indicator_of_mem (mem_Icc_of_ne_zero hf.2.1 hx), ← abs_mul_abs_self, sq]
    exact mul_self_le_mul_self (abs_nonneg _) (hf.2.2.1 x)

/-! ### Products of three cosines -/

/-- The product of three normalised cosines. -/
def cosP (E : ℕ) (q : Fin 3 → ℕ) (u : Fin 3 → ℝ) : ℝ := ∏ a, cosR E (q a) (u a)

/-- The cube `[0, E)³`. -/
def cube (E : ℕ) : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) E

theorem measurableSet_cube (E : ℕ) : MeasurableSet (cube E) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem continuous_cosP (E : ℕ) (q : Fin 3 → ℕ) : Continuous (cosP E q) :=
  continuous_finsetProd _ fun a _ => (continuous_cosR E (q a)).comp (continuous_apply a)

theorem integral_cosP {E : ℕ} (hE : 0 < E) (p q : Fin 3 → ℕ) :
    ∫ u in cube E, cosP E p u * cosP E q u = if p = q then 1 else 0 := by
  have h1 : (volume : Measure (Fin 3 → ℝ)).restrict (cube E) =
      Measure.pi fun _ => volume.restrict (Set.Ico (0 : ℝ) E) := by
    rw [cube, volume_pi, Measure.restrict_pi_pi]
  rw [h1]
  simp_rw [cosP, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun a s => cosR E (p a) s * cosR E (q a) s)]
  have h2 : ∀ a, ∫ s in Set.Ico (0 : ℝ) E, cosR E (p a) s * cosR E (q a) s =
      if p a = q a then 1 else 0 := fun a => by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (Nat.cast_nonneg _),
      integral_cosR hE]
  simp_rw [h2]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

theorem integrableOn_cube {G : Type*} [NormedAddCommGroup G] {F : (Fin 3 → ℝ) → G}
    (hF : Continuous F) (E : ℕ) : IntegrableOn F (cube E) :=
  (hF.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
    (Set.pi_mono fun _ _ => Set.Ico_subset_Icc_self)

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem continuous_cosSum (E : ℕ) (S : Finset (Fin 3 → ℕ)) (ξ : (Fin 3 → ℕ) → G) :
    Continuous fun u => ∑ q ∈ S, (cosP E q u : ℂ) • ξ q :=
  continuous_finsetSum _ fun q _ =>
    (Complex.continuous_ofReal.comp (continuous_cosP E q)).smul continuous_const

/-- Orthonormality of the cosines, for sums with vector coefficients. -/
theorem lintegral_cosSum {E : ℕ} (hE : 0 < E) (S : Finset (Fin 3 → ℕ)) (ξ : (Fin 3 → ℕ) → G) :
    ∫⁻ u in cube E, ‖∑ q ∈ S, (cosP E q u : ℂ) • ξ q‖ₑ ^ 2 = ∑ q ∈ S, ‖ξ q‖ₑ ^ 2 := by
  have h1 : ∀ u, ‖∑ q ∈ S, (cosP E q u : ℂ) • ξ q‖ ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, cosP E p u * cosP E q u * (⟪ξ p, ξ q⟫_ℂ).re := by
    intro u
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
    exact Complex.re_ofReal_mul _ _
  have hint : ∀ p q, IntegrableOn
      (fun u => cosP E p u * cosP E q u * (⟪ξ p, ξ q⟫_ℂ).re) (cube E) := fun p q =>
    integrableOn_cube (((continuous_cosP E p).mul (continuous_cosP E q)).mul continuous_const) E
  have hc : Continuous fun u => ‖∑ q ∈ S, (cosP E q u : ℂ) • ξ q‖ ^ 2 :=
    (continuous_cosSum E S ξ).norm.pow 2
  have hi := integrableOn_cube hc E
  simp_rw [enorm_sq_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun u => sq_nonneg _), ← ENNReal.ofReal_sum_of_nonneg
    fun q _ => sq_nonneg _]
  congr 1
  simp_rw [h1]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum _ fun q _ => hint p q]
  simp_rw [integral_mul_const, integral_cosP hE]
  rw [Finset.sum_eq_single p]
  · rw [ite_eq_left rfl, one_mul]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (ξ p)
  · intro q _ hq
    rw [ite_eq_right (Ne.symm hq), zero_mul]
  · exact fun h => absurd hp h

/-! ### Young's inequality -/

/-- The Cauchy-Schwarz inequality with a weight. -/
theorem lintegral_mul_sq_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a b : Y → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ∂μ) * ∫⁻ x, a x * b x ^ 2 ∂μ := by
  have h0 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h0' : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (p := 1 / 2) (q := 1 / 2) ha
    (ha.mul (hb.pow_const 2)) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ∀ x, a x ^ (1 / 2 : ℝ) * (a * fun x => b x ^ 2) x ^ (1 / 2 : ℝ) = a x * b x := by
    intro x
    rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h0', ← mul_assoc, ← sq, h0]
  simp_rw [h2] at h1
  refine (pow_le_pow_left' h1 2).trans (le_of_eq ?_)
  rw [mul_pow, h0, h0]
  rfl

variable {E : ℕ} {f : (Fin 3 → ℝ) → ℝ} {R : ℝ}

/-- A finite sum of coefficients as an integral over the cube. -/
theorem sum_coef [CompleteSpace G] (hf : IsTest f) {w : Fin 3 → ℝ}
    (hw : ∀ u, f (u - w) ≠ 0 → u ∈ cube E) (S : Finset (Fin 3 → ℕ)) (ξ : (Fin 3 → ℕ) → G) :
    ∑ q ∈ S, (coef E w f q : ℂ) • ξ q =
      ∫ u in cube E, (f (u - w) : ℂ) • ∑ q ∈ S, (cosP E q u : ℂ) • ξ q := by
  have hc : Continuous fun u : Fin 3 → ℝ => f (u - w) :=
    hf.1.continuous.comp (continuous_id.sub continuous_const)
  have hs : HasCompactSupport fun u : Fin 3 → ℝ => f (u - w) :=
    hf.2.comp_homeomorph (Homeomorph.subRight w)
  have hint : ∀ q, Integrable fun u : Fin 3 → ℝ => ((f (u - w) * cosP E q u : ℝ) : ℂ) := fun q =>
    ((hc.mul (continuous_cosP E q)).integrable_of_hasCompactSupport hs.mul_right).ofReal
  have h1 : ∀ q, (coef E w f q : ℂ) = ∫ u, ((f (u - w) * cosP E q u : ℝ) : ℂ) := by
    intro q
    have h2 := integral_add_right_eq_self (μ := (volume : Measure (Fin 3 → ℝ)))
      (fun u => f (u - w) * cosP E q u) w
    rw [integral_complex_ofReal, ← h2, coef]
    simp only [add_sub_cancel_right, cosP, Pi.add_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [h1, ← integral_smul_const]
    rw [← integral_finsetSum _ fun q _ => (hint q).smul_const _]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [Finset.smul_sum, smul_smul, Complex.ofReal_mul]
  · intro u hu
    by_cases h : f (u - w) = 0
    · rw [h, Complex.ofReal_zero, zero_smul]
    · exact absurd (hw u h) hu

theorem measurable_coef (hf : IsTest f) (E : ℕ) (β q : Fin 3 → ℕ) :
    Measurable fun y => coef E (y - corner E β) f q := by
  have h1 : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      f p.2 * ∏ a, cosR E (q a) (p.2 a + (p.1 - corner E β) a) := by
    refine (hf.1.continuous.comp continuous_snd).mul (continuous_finsetProd _ fun a _ =>
      (continuous_cosR E (q a)).comp ?_)
    fun_prop
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- **Young's inequality** for the coefficients of the translated test. -/
theorem young [CompleteSpace G] (hE : 0 < E) (hf : IsTest f) (hRE : R < √(E : ℝ))
    (hf0 : ∀ x, R < eucl x → f x = 0) (β : Fin 3 → ℕ) (S : Finset (Fin 3 → ℕ))
    (ξ : (Fin 3 → ℕ) → G) :
    ∫⁻ y in centres E β, ‖∑ q ∈ S, (coef E (y - corner E β) f q : ℂ) • ξ q‖ₑ ^ 2 ≤
      (∫⁻ x, ‖f x‖ₑ) ^ 2 * ∑ q ∈ S, ‖ξ q‖ₑ ^ 2 := by
  set A : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ with hA
  set P : (Fin 3 → ℝ) → ℝ≥0∞ := fun u => ‖∑ q ∈ S, (cosP E q u : ℂ) • ξ q‖ₑ with hP
  have hPm : Measurable P := (continuous_cosSum E S ξ).enorm.measurable
  have hfe : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      ‖f (p.2 - (p.1 - corner E β))‖ₑ :=
    (hf.1.continuous.comp (by fun_prop)).enorm
  have hfy : ∀ y, Measurable fun u : Fin 3 → ℝ => ‖f (u - (y - corner E β))‖ₑ := fun y =>
    (hf.1.continuous.comp (by fun_prop)).enorm.measurable
  have h1 : ∀ y ∈ centres E β,
      ‖∑ q ∈ S, (coef E (y - corner E β) f q : ℂ) • ξ q‖ₑ ^ 2 ≤
        A * ∫⁻ u in cube E, ‖f (u - (y - corner E β))‖ₑ * P u ^ 2 := by
    intro y hy
    rw [sum_coef hf (fun u hu a _ => cube_of_ne_zero hRE hy hf0 hu a) S ξ]
    have h2 : ‖∫ u in cube E, (f (u - (y - corner E β)) : ℂ) •
        ∑ q ∈ S, (cosP E q u : ℂ) • ξ q‖ₑ ≤
        ∫⁻ u in cube E, ‖f (u - (y - corner E β))‖ₑ * P u := by
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      refine lintegral_congr fun u => ?_
      rw [enorm_smul, ← ofReal_norm (f _ : ℂ), Complex.norm_real, ofReal_norm]
    refine (pow_le_pow_left' h2 2).trans ?_
    refine (lintegral_mul_sq_le (hfy y).aemeasurable hPm.aemeasurable).trans ?_
    gcongr
    calc _ ≤ ∫⁻ u, ‖f (u - (y - corner E β))‖ₑ := setLIntegral_le_lintegral _ _
      _ = A := lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ) _
  calc _ ≤ ∫⁻ y in centres E β, A * ∫⁻ u in cube E, ‖f (u - (y - corner E β))‖ₑ * P u ^ 2 := by
        exact setLIntegral_mono' (measurableSet_centres E β) h1
    _ ≤ ∫⁻ y, A * ∫⁻ u in cube E, ‖f (u - (y - corner E β))‖ₑ * P u ^ 2 :=
        setLIntegral_le_lintegral _ _
    _ = A * ∫⁻ y, ∫⁻ u in cube E, ‖f (u - (y - corner E β))‖ₑ * P u ^ 2 := by
        refine lintegral_const_mul _ (Measurable.lintegral_prod_right'
          (f := fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
            ‖f (p.2 - (p.1 - corner E β))‖ₑ * P p.2 ^ 2) ?_)
        exact hfe.measurable.mul ((hPm.comp measurable_snd).pow_const 2)
    _ = A * ∫⁻ u in cube E, ∫⁻ y, ‖f (u - (y - corner E β))‖ₑ * P u ^ 2 := by
        rw [lintegral_lintegral_swap]
        exact (hfe.measurable.mul ((hPm.comp measurable_snd).pow_const 2)).aemeasurable
    _ = A * ∫⁻ u in cube E, A * P u ^ 2 := by
        congr 1
        refine lintegral_congr fun u => ?_
        have h3 : Measurable fun y : Fin 3 → ℝ => ‖f (u - (y - corner E β))‖ₑ :=
          (hf.1.continuous.comp (by fun_prop)).enorm.measurable
        rw [lintegral_mul_const _ h3]
        congr 1
        have h4 := lintegral_sub_left_eq_self (μ := (volume : Measure (Fin 3 → ℝ)))
          (fun x => ‖f x‖ₑ) (u + corner E β)
        rw [hA, ← h4]
        refine lintegral_congr fun y => ?_
        congr 2
        abel
    _ = _ := by
        rw [lintegral_const_mul _ (hPm.pow_const 2), hP, lintegral_cosSum hE, sq, mul_assoc]

/-! ### Fatou's lemma for the sum over the modes -/

section Fatou

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

theorem measurable_partial {ι : Type*} {K : ι → Y → ℂ} (hK : ∀ q, Measurable (K q)) {ζ : ι → Z → G}
    (hζ : ∀ q, StronglyMeasurable (ζ q)) (S : Finset ι) :
    Measurable fun p : Y × Z => ‖∑ q ∈ S, K q p.1 • ζ q p.2‖ₑ ^ 2 := by
  have h1 : StronglyMeasurable fun p : Y × Z => ∑ q ∈ S, K q p.1 • ζ q p.2 :=
    Finset.stronglyMeasurable_fun_sum _ fun q _ =>
      ((hK q).comp measurable_fst).stronglyMeasurable.smul ((hζ q).comp_measurable measurable_snd)
  exact h1.enorm.pow_const 2

/-- Fatou's lemma for the average: nonnegative functions `T_j` with averages at most `M b` and
pointwise limits `V`. -/
theorem avg_limit {μ : Measure Y} {ν : Measure Z} [SFinite μ] [SFinite ν] {A : Set Y} {B : Set Z}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {T : ℕ → ℕ → Y × Z → ℝ≥0∞}
    (hT : ∀ j m, Measurable (T j m)) {M : ℝ≥0∞} (hM : M ≠ ⊤) {b : ℕ → Z → ℝ≥0∞}
    (hY : ∀ j m z, ∫⁻ y in A, T j m (y, z) ∂μ ≤ M * b m z) {V : Y → Z → ℕ → ℝ≥0∞}
    (hV : ∀ y ∈ A, ∀ z ∈ B, ∀ m, Tendsto (fun j => T j m (y, z)) atTop (𝓝 (V y z m)))
    (c : ℝ≥0∞) :
    AEMeasurable (fun y => ∫⁻ z in B, c * ∑' m, V y z m ∂ν) (μ.restrict A) ∧
      ∫⁻ y in A, ∫⁻ z in B, c * ∑' m, V y z m ∂ν ∂μ ≤ M * ∫⁻ z in B, c * ∑' m, b m z ∂ν := by
  set F : Y × Z → ℝ≥0∞ := fun p => c * ∑' m, liminf (fun j => T j m p) atTop with hF
  have hFm : Measurable F :=
    (Measurable.tsum fun m => Measurable.liminf fun j => hT j m).const_mul c
  have heq : ∀ y ∈ A, ∀ z ∈ B, c * ∑' m, V y z m = F (y, z) := by
    intro y hy z hz
    rw [hF]
    congr 1
    exact tsum_congr fun m => (hV y hy z hz m).liminf_eq.symm
  have h1 : ∀ y ∈ A, ∫⁻ z in B, c * ∑' m, V y z m ∂ν = ∫⁻ z in B, F (y, z) ∂ν :=
    fun y hy => setLIntegral_congr_fun hB fun z hz => heq y hy z hz
  refine ⟨⟨fun y => ∫⁻ z in B, F (y, z) ∂ν, hFm.lintegral_prod_right', ?_⟩, ?_⟩
  · filter_upwards [ae_restrict_mem hA] with y hy
    exact h1 y hy
  rw [setLIntegral_congr_fun hA h1, lintegral_lintegral_swap (f := fun y z => F (y, z))
    hFm.aemeasurable, ← lintegral_const_mul' _ _ hM]
  refine lintegral_mono fun z => ?_
  have hTz : ∀ j m, Measurable fun y => T j m (y, z) := fun j m =>
    (hT j m).comp (measurable_id.prodMk measurable_const)
  have hL : ∀ m, Measurable fun y => liminf (fun j => T j m (y, z)) atTop := fun m =>
    Measurable.liminf fun j => hTz j m
  calc ∫⁻ y in A, F (y, z) ∂μ = c * ∑' m, ∫⁻ y in A, liminf (fun j => T j m (y, z)) atTop ∂μ := by
        rw [hF, lintegral_const_mul _ (Measurable.tsum hL),
          lintegral_tsum fun m => (hL m).aemeasurable]
    _ ≤ c * ∑' m, M * b m z := by
        gcongr with m
        refine (lintegral_liminf_le fun j => hTz j m).trans ?_
        exact (liminf_le_liminf (Eventually.of_forall fun j => hY j m z)).trans
          (le_of_eq (liminf_const _))
    _ = M * (c * ∑' m, b m z) := by
        rw [ENNReal.tsum_mul_left, mul_left_comm]

/-- An estimate of the average for the finite partial sums holds for the full sum. -/
theorem avg_fatou {μ : Measure Y} {ν : Measure Z} {ι : Type*} [SFinite μ] [SFinite ν] [Countable ι]
    {W : ℕ → Type*} [∀ m, NormedAddCommGroup (W m)] [∀ m, InnerProductSpace ℂ (W m)] {A : Set Y}
    {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) {K : ι → Y → ℂ}
    (hK : ∀ q, Measurable (K q)) {ζ : ι → (m : ℕ) → Z → W m}
    (hζ : ∀ q m, StronglyMeasurable (ζ q m)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hY : ∀ (S : Finset ι) (z : Z) (m : ℕ), ∫⁻ y in A, ‖∑ q ∈ S, K q y • ζ q m z‖ₑ ^ 2 ∂μ ≤
      M * ∑ q ∈ S, ‖ζ q m z‖ₑ ^ 2)
    {Θ : Y → Z → (m : ℕ) → W m}
    (hΘ : ∀ y ∈ A, ∀ z ∈ B, ∀ m, HasSum (fun q => K q y • ζ q m z) (Θ y z m)) (c : ℝ≥0∞) :
    AEMeasurable (fun y => ∫⁻ z in B, c * ∑' m, ‖Θ y z m‖ₑ ^ 2 ∂ν) (μ.restrict A) ∧
      ∫⁻ y in A, ∫⁻ z in B, c * ∑' m, ‖Θ y z m‖ₑ ^ 2 ∂ν ∂μ ≤
        M * ∫⁻ z in B, c * ∑' q, ∑' m, ‖ζ q m z‖ₑ ^ 2 ∂ν := by
  obtain ⟨S, hS⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  have h1 := avg_limit (μ := μ) (ν := ν) hA hB (M := M)
    (T := fun j m p => ‖∑ q ∈ S j, K q p.1 • ζ q m p.2‖ₑ ^ 2)
    (fun j m => measurable_partial hK (fun q => hζ q m) (S j)) hM
    (b := fun m z => ∑' q, ‖ζ q m z‖ₑ ^ 2)
    (fun j m z => (hY (S j) z m).trans (by gcongr; exact ENNReal.sum_le_tsum _))
    (V := fun y z m => ‖Θ y z m‖ₑ ^ 2)
    (fun y hy z hz m => ((ENNReal.continuous_pow 2).tendsto _).comp
      ((continuous_enorm.tendsto _).comp ((hΘ y hy z hz m).comp hS))) c
  simp_rw [ENNReal.tsum_comm (α := ι)]
  exact h1

end Fatou

end LandauDrag.Annih
