-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock

@[expose] public section

/-!
# The Poisson sum

Mass, mean and energy-zero mass of the law `e^{-ν(1)} ∑_n ν^{*n} / n!`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace LandauDrag.Drag

/-! ### Convolution powers -/

theorem isFiniteMeasure_convPow (ν : Measure (ℝ × Mom)) [IsFiniteMeasure ν] (n : ℕ) :
    IsFiniteMeasure (convPow ν n) := by
  induction n with
  | zero => rw [convPow]; infer_instance
  | succ n ih => rw [convPow]; infer_instance

theorem convPow_univ (ν : Measure (ℝ × Mom)) [IsFiniteMeasure ν] (n : ℕ) :
    convPow ν n Set.univ = ν Set.univ ^ n := by
  induction n with
  | zero => simp [convPow]
  | succ n ih =>
    have := isFiniteMeasure_convPow ν n
    rw [convPow, Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, ih, pow_succ]

theorem convPow_real_univ (ν : Measure (ℝ × Mom)) [IsFiniteMeasure ν] (n : ℕ) :
    (convPow ν n).real Set.univ = ν.real Set.univ ^ n := by
  rw [Measure.real, convPow_univ, ENNReal.toReal_pow, Measure.real]

theorem integrable_conv {μ ν : Measure (ℝ × Mom)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {l : ℝ × Mom →L[ℝ] ℝ} (hμ : Integrable l μ) (hν : Integrable l ν) :
    Integrable l (μ.conv ν) ∧
      ∫ q, l q ∂μ.conv ν = ν.real Set.univ * ∫ q, l q ∂μ + μ.real Set.univ * ∫ q, l q ∂ν ∧
      ∫ q, ‖l q‖ ∂μ.conv ν ≤
        ν.real Set.univ * ∫ q, ‖l q‖ ∂μ + μ.real Set.univ * ∫ q, ‖l q‖ ∂ν := by
  have h1 : Integrable (fun z : (ℝ × Mom) × (ℝ × Mom) => l z.1) (μ.prod ν) := hμ.comp_fst ν
  have h2 : Integrable (fun z : (ℝ × Mom) × (ℝ × Mom) => l z.2) (μ.prod ν) := hν.comp_snd μ
  have h3 : Integrable (fun z : (ℝ × Mom) × (ℝ × Mom) => l (z.1 + z.2)) (μ.prod ν) := by
    refine (h1.add h2).congr (Eventually.of_forall fun z => ?_)
    simp [map_add]
  have hl : Continuous l := l.continuous
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.conv, integrable_map_measure hl.aestronglyMeasurable measurable_add.aemeasurable]
    exact h3
  · rw [Measure.conv, integral_map measurable_add.aemeasurable hl.aestronglyMeasurable]
    simp_rw [map_add]
    rw [integral_add h1 h2, integral_fun_fst (fun x => l x), integral_fun_snd (fun x => l x)]
    simp [smul_eq_mul]
  · rw [Measure.conv, integral_map measurable_add.aemeasurable hl.norm.aestronglyMeasurable]
    calc ∫ z : (ℝ × Mom) × (ℝ × Mom), ‖l (z.1 + z.2)‖ ∂μ.prod ν
        ≤ ∫ z : (ℝ × Mom) × (ℝ × Mom), (‖l z.1‖ + ‖l z.2‖) ∂μ.prod ν := by
          refine integral_mono h3.norm (h1.norm.add h2.norm) fun z => ?_
          change ‖l (z.1 + z.2)‖ ≤ ‖l z.1‖ + ‖l z.2‖
          rw [map_add]
          exact norm_add_le _ _
      _ = _ := by
          rw [integral_add h1.norm h2.norm, integral_fun_fst (fun x => ‖l x‖),
            integral_fun_snd (fun x => ‖l x‖)]
          simp [smul_eq_mul]

theorem integral_convPow (ν : Measure (ℝ × Mom)) [IsFiniteMeasure ν] {l : ℝ × Mom →L[ℝ] ℝ}
    (hl : Integrable l ν) (n : ℕ) :
    Integrable l (convPow ν n) ∧
      ∫ q, l q ∂convPow ν n = n * ν.real Set.univ ^ (n - 1) * ∫ q, l q ∂ν ∧
      ∫ q, ‖l q‖ ∂convPow ν n ≤ n * ν.real Set.univ ^ (n - 1) * ∫ q, ‖l q‖ ∂ν := by
  induction n with
  | zero =>
    rw [convPow]
    refine ⟨integrable_dirac (by simp), ?_, ?_⟩ <;> simp
  | succ n ih =>
    have := isFiniteMeasure_convPow ν n
    obtain ⟨h1, h2, h3⟩ := integrable_conv ih.1 hl
    have hn : (ν.real Set.univ) * (n * ν.real Set.univ ^ (n - 1)) = n * ν.real Set.univ ^ n := by
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [convPow]
    refine ⟨h1, ?_, ?_⟩
    · rw [h2, ih.2.1, convPow_real_univ, ← mul_assoc, hn, Nat.add_sub_cancel]
      push_cast; ring
    · refine h3.trans ?_
      rw [convPow_real_univ, Nat.add_sub_cancel]
      have h4 := mul_le_mul_of_nonneg_left ih.2.2 (measureReal_nonneg (μ := ν) (s := Set.univ))
      rw [← mul_assoc, hn] at h4
      push_cast
      linarith

/-! ### The law of the sum -/

theorem hasSum_weight (c : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (n * c ^ (n - 1))) (Real.exp c) := by
  have h := NormedSpace.expSeries_div_hasSum_exp c
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 : HasSum (fun n : ℕ => (((n + 1).factorial : ℝ))⁻¹ * ((n + 1 : ℕ) * c ^ (n + 1 - 1)))
      (Real.exp c) := by
    convert h using 2 with n
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have h3 := (hasSum_nat_add_iff (f := fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (n * c ^ (n - 1)))
    1).1 h2
  simpa using h3

theorem poissonSum_univ (ν : Measure (ℝ × Mom)) [IsFiniteMeasure ν] :
    poissonSum ν Set.univ = 1 := by
  have h : ∀ n : ℕ, (((n.factorial : ℝ≥0∞))⁻¹ • convPow ν n) Set.univ =
      ENNReal.ofReal ((ν Set.univ).toReal ^ n / n.factorial) := by
    intro n
    rw [Measure.smul_apply, convPow_univ, smul_eq_mul, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_natCast, mul_comm, ENNReal.div_eq_inv_mul, mul_comm]
  have h2 := NormedSpace.expSeries_div_hasSum_exp (ν Set.univ).toReal
  rw [← Real.exp_eq_exp_ℝ] at h2
  rw [poissonSum, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_congr h,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h2.summable, h2.tsum_eq, smul_eq_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

theorem poissonSum_mean (ν : Measure (ℝ × Mom)) [IsFiniteMeasure ν] {l : ℝ × Mom →L[ℝ] ℝ}
    (hl : Integrable l ν) :
    Integrable l (poissonSum ν) ∧ ∫ q, l q ∂poissonSum ν = ∫ q, l q ∂ν := by
  have hc : ∀ n : ℕ, ((n.factorial : ℝ≥0∞))⁻¹ ≠ ⊤ := fun n =>
    ENNReal.inv_ne_top.2 (by exact_mod_cast n.factorial_ne_zero)
  have hr : ∀ n : ℕ, (((n.factorial : ℝ≥0∞))⁻¹).toReal = ((n.factorial : ℝ))⁻¹ := fun n => by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hw := hasSum_weight (ν.real Set.univ)
  have h1 : Integrable l (Measure.sum fun n : ℕ => ((n.factorial : ℝ≥0∞))⁻¹ • convPow ν n) := by
    refine integrable_sum_measure (fun n => (integral_convPow ν hl n).1.smul_measure (hc n)) ?_
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (hw.summable.mul_right (∫ q, ‖l q‖ ∂ν))
    rw [integral_smul_measure, hr, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_convPow ν hl n).2.2 (by positivity)
  refine ⟨h1.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  have h2 : ∀ n : ℕ, ∫ q, l q ∂(((n.factorial : ℝ≥0∞))⁻¹ • convPow ν n) =
      ((n.factorial : ℝ))⁻¹ * (n * ν.real Set.univ ^ (n - 1)) * ∫ q, l q ∂ν := by
    intro n
    rw [integral_smul_measure, hr, (integral_convPow ν hl n).2.1, smul_eq_mul]
    ring
  rw [poissonSum, integral_smul_measure, integral_sum_measure h1, tsum_congr h2,
    (hw.mul_right _).tsum_eq, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← mul_assoc,
    ← Real.exp_add, Measure.real, neg_add_cancel, Real.exp_zero, one_mul]

/-! ### The mass at energy zero -/

theorem convPow_nonneg_energy {ν : Measure (ℝ × Mom)} [IsFiniteMeasure ν]
    (h : ∀ᵐ q ∂ν, 0 < q.1) (n : ℕ) :
    (∀ᵐ q ∂convPow ν n, 0 ≤ q.1) ∧ ∀ᵐ q ∂convPow ν (n + 1), 0 < q.1 := by
  have key : ∀ μ : Measure (ℝ × Mom), IsFiniteMeasure μ → (∀ᵐ q ∂μ, 0 ≤ q.1) →
      ∀ᵐ q ∂μ.conv ν, 0 < q.1 := by
    intro μ _ hμ
    have hs : MeasurableSet {q : ℝ × Mom | 0 < q.1} := measurableSet_lt measurable_const
      measurable_fst
    rw [Measure.conv, ae_map_iff measurable_add.aemeasurable hs]
    have h1 : ∀ᵐ z ∂μ.prod ν, 0 ≤ z.1.1 := Measure.quasiMeasurePreserving_fst.ae hμ
    have h2 : ∀ᵐ z ∂μ.prod ν, 0 < z.2.1 := Measure.quasiMeasurePreserving_snd.ae h
    filter_upwards [h1, h2] with z h1 h2
    exact add_pos_of_nonneg_of_pos h1 h2
  have h0 : ∀ n, ∀ᵐ q ∂convPow ν n, 0 ≤ q.1 := by
    intro n
    induction n with
    | zero =>
      rw [convPow, ae_dirac_iff (measurableSet_le measurable_const measurable_fst)]
      exact le_rfl
    | succ n ih =>
      rw [convPow]
      filter_upwards [key _ (isFiniteMeasure_convPow ν n) ih] with q hq using hq.le
  exact ⟨h0 n, by rw [convPow]; exact key _ (isFiniteMeasure_convPow ν n) (h0 n)⟩

theorem poissonSum_energy_zero {ν : Measure (ℝ × Mom)} [IsFiniteMeasure ν]
    (h : ∀ᵐ q ∂ν, 0 < q.1) :
    (poissonSum ν).real {q | q.1 = 0} = Real.exp (-(ν Set.univ).toReal) := by
  have hs : MeasurableSet {q : ℝ × Mom | q.1 = 0} := measurable_fst (measurableSet_singleton 0)
  have h0 : ∀ n : ℕ, n ≠ 0 →
      (((n.factorial : ℝ≥0∞))⁻¹ • convPow ν n) {q : ℝ × Mom | q.1 = 0} = 0 := by
    intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h1 := (convPow_nonneg_energy h n).2
    have h2 : convPow ν (n + 1) {q : ℝ × Mom | q.1 = 0} = 0 := by
      refine measure_mono_null (fun q hq => ?_) (ae_iff.1 h1)
      simp only [Set.mem_ofPred_eq] at hq ⊢
      rw [hq]; exact lt_irrefl _
    rw [Measure.smul_apply, h2, smul_zero]
  have h1 : convPow ν 0 {q : ℝ × Mom | q.1 = 0} = 1 := by
    rw [convPow, Measure.dirac_apply' _ hs]
    simp
  rw [Measure.real, poissonSum, Measure.smul_apply, Measure.sum_apply _ hs, tsum_eq_single 0 h0,
    Measure.smul_apply, h1]
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

end LandauDrag.Drag
