-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.CovarianceFree
public import LandauDrag.Targets.CovarianceModes

@[expose] public section

/-!
# The heat forms of the cube and of the whole space

The heat form of the Neumann modes is a double integral with the Neumann kernel. For a test far
from the faces it differs from the free heat form by the contribution of the images.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Cov

variable {R B : ℝ} {f : (Fin 3 → ℝ) → ℝ} {E : ℕ} {w : Fin 3 → ℝ}

theorem freq_sq (E : ℕ) (q : Fin 3 → ℕ) : freq E q ^ 2 = ∑ a, (Real.pi * q a / E) ^ 2 :=
  FreeFourier.eucl_sq _

theorem freq_nonneg (E : ℕ) (q : Fin 3 → ℕ) : 0 ≤ freq E q := Real.sqrt_nonneg _

theorem exp_freq (t : ℝ) (E : ℕ) (q : Fin 3 → ℕ) :
    Real.exp (-(t * freq E q ^ 2)) = ∏ a, Real.exp (-(t * (Real.pi * q a / E) ^ 2)) := by
  rw [freq_sq, ← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]

theorem integrable_test (hf : IsTest f) : Integrable f :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

theorem integrable_pair (hf : IsTest f) :
    Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => f z.1 * f z.2) volume := by
  rw [Measure.volume_eq_prod]; exact (integrable_test hf).mul_prod (integrable_test hf)

theorem integral_abs_pair (f : (Fin 3 → ℝ) → ℝ) :
    ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ), |f z.1 * f z.2| = (∫ x, |f x|) ^ 2 := by
  simp_rw [abs_mul]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x => |f x|) (fun x => |f x|), sq]

/-! ### The heat form of the modes -/

/-- One term of the kernel expansion. -/
def heatTerm (t : ℝ) (E : ℕ) (w : Fin 3 → ℝ) (q : Fin 3 → ℕ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  ∏ a, (Real.exp (-(t * (Real.pi * q a / E) ^ 2)) *
    (cosR E (q a) (z.1 a + w a) * cosR E (q a) (z.2 a + w a)))

theorem continuous_heatTerm (t : ℝ) (E : ℕ) (w : Fin 3 → ℝ) (q : Fin 3 → ℕ) :
    Continuous (heatTerm t E w q) := by
  unfold heatTerm
  refine continuous_finsetProd _ fun a _ => continuous_const.mul ?_
  have h := continuous_cosR E (q a)
  exact (h.comp (by fun_prop)).mul (h.comp (by fun_prop))

/-- The bound of a term. -/
def termBound (t : ℝ) (E : ℕ) (q : Fin 3 → ℕ) : ℝ :=
  ∏ a, (Real.exp (-(t * (Real.pi * q a / E) ^ 2)) * (2 / E))

theorem abs_heatTerm_le (hE : 0 < E) (t : ℝ) (w : Fin 3 → ℝ) (q : Fin 3 → ℕ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : |heatTerm t E w q z| ≤ termBound t E q := by
  rw [heatTerm, Finset.abs_prod, termBound]
  exact Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => abs_heatN_term_le hE _ _ _

theorem summable_termBound {t : ℝ} (ht : 0 < t) (hE : 0 < E) : Summable (termBound t E) := by
  have h := (hasSum_pi_prod (m := 3)
    (g := fun _ n => Real.exp (-(t * (Real.pi * n / E) ^ 2)) * (2 / (E : ℝ))) fun _ =>
      ((summable_exp_nat ht hE).mul_right _).abs).1
  exact h.of_abs

theorem coef_sq (t : ℝ) (E : ℕ) (w : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℕ) :
    Real.exp (-(t * freq E q ^ 2)) * coef E w f q ^ 2 =
      ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ), heatTerm t E w q z * (f z.1 * f z.2) := by
  rw [pow_two (coef E w f q), coef, Measure.volume_eq_prod, ← integral_prod_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [heatTerm, Finset.prod_mul_distrib, exp_freq]
  ring

theorem tsum_heatTerm {t : ℝ} (ht : 0 < t) (hE : 0 < E) (w : Fin 3 → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ∑' q, heatTerm t E w q z = ∏ a, heatN t E (z.1 a + w a) (z.2 a + w a) :=
  (hasSum_pi_prod (m := 3) (g := fun a n => Real.exp (-(t * (Real.pi * n / E) ^ 2)) *
    (cosR E n (z.1 a + w a) * cosR E n (z.2 a + w a))) fun _ =>
      summable_heatN_term ht hE _ _).2

/-- **The heat form of the modes** is a double integral with the Neumann kernel. -/
theorem heat_sum {t : ℝ} (ht : 0 < t) (hE : 0 < E) (hf : IsTest f) (w : Fin 3 → ℝ) :
    ∑' q : Fin 3 → ℕ, Real.exp (-(t * freq E q ^ 2)) * coef E w f q ^ 2 =
      ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (∏ a, heatN t E (z.1 a + w a) (z.2 a + w a)) * (f z.1 * f z.2) := by
  simp_rw [coef_sq]
  have hp := integrable_pair hf
  have hint : ∀ q, Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      heatTerm t E w q z * (f z.1 * f z.2)) volume := fun q =>
    hp.bdd_mul (c := termBound t E q) (continuous_heatTerm t E w q).aestronglyMeasurable
      (Eventually.of_forall fun z => abs_heatTerm_le hE t w q z)
  rw [integral_tsum_of_summable_integral_norm hint]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [tsum_mul_right, tsum_heatTerm ht hE]
  · refine Summable.of_nonneg_of_le (fun q => integral_nonneg fun z => norm_nonneg _) (fun q => ?_)
      ((summable_termBound ht hE).mul_right (∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ), |f z.1 * f z.2|))
    rw [← integral_const_mul]
    refine integral_mono (hint q).norm (hp.abs.const_mul _) fun z => ?_
    simp only
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_heatTerm_le hE t w q z) (abs_nonneg _)

/-! ### The comparison -/

theorem abs_heatN_le {t : ℝ} (ht : 0 < t) (hE : 0 < E) :
    ∃ C, ∀ s s', |heatN t E s s'| ≤ C := by
  refine ⟨∑' n : ℕ, Real.exp (-(t * (Real.pi * n / E) ^ 2)) * (2 / (E : ℝ)), fun s s' => ?_⟩
  have h := tsum_of_norm_bounded (f := fun n : ℕ =>
    Real.exp (-(t * (Real.pi * n / E) ^ 2)) * (cosR E n s * cosR E n s'))
    ((summable_exp_nat ht hE).mul_right (2 / (E : ℝ))).hasSum fun n => abs_heatN_term_le hE n s s'
  exact h

theorem continuous_prod_heatN {t : ℝ} (ht : 0 < t) (hE : 0 < E) (w : Fin 3 → ℝ) :
    Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      ∏ a, heatN t E (z.1 a + w a) (z.2 a + w a) := by
  have h : ∀ a : Fin 3, Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      heatN t E (z.1 a + w a) (z.2 a + w a) := by
    intro a
    have h1 : Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => z.1 a + w a := by fun_prop
    have h2 : Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => z.2 a + w a := by fun_prop
    exact (continuous_heatN ht hE).comp₂ h1 h2
  exact continuous_finsetProd _ fun a _ => h a

theorem integrable_heatN {t : ℝ} (ht : 0 < t) (hE : 0 < E) (hf : IsTest f) (w : Fin 3 → ℝ) :
    Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (∏ a, heatN t E (z.1 a + w a) (z.2 a + w a)) * (f z.1 * f z.2)) volume := by
  obtain ⟨C, hC⟩ := abs_heatN_le ht hE
  refine (integrable_pair hf).bdd_mul (c := ∏ _a : Fin 3, C)
    (continuous_prod_heatN ht hE w).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => hC _ _

theorem integrable_heatG {t : ℝ} (ht : 0 < t) (hf : IsTest f) :
    Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (∏ a, heatG t (z.1 a - z.2 a)) * (f z.1 * f z.2)) volume := by
  refine (integrable_pair hf).bdd_mul (c := ∏ _a : Fin 3, (√(4 * Real.pi * t))⁻¹)
    (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun z => ?_)
  · unfold heatG; fun_prop
  · rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => ?_
    rw [abs_of_nonneg (heatG_nonneg _ _)]
    exact heatG_le_diag ht _

/-- The product kernels are close on the support of a test far from the faces. -/
theorem kernel_near {t : ℝ} (ht : 0 < t) (hR : 0 < R) (hE : 0 < E) (hRE : R < √(E : ℝ))
    (hw : Inside E w) {x x' : Fin 3 → ℝ} (hx : eucl x ≤ R) (hx' : eucl x' ≤ R) :
    |∏ a, heatN t E (x a + w a) (x' a + w a) - ∏ a, heatG t (x a - x' a)| ≤
      heatErr t (√(E : ℝ) - R) := by
  have hk := kap_nonneg ht (√(E : ℝ) - R)
  refine prod_three_sub_le (by positivity) hk (fun a => ?_) fun a => ?_
  · rw [abs_of_nonneg (heatG_nonneg _ _)]
    exact heatG_le_diag ht _
  · have h1 := abs_le.1 ((Evo.abs_le_eucl x a).trans hx)
    have h2 := abs_le.1 ((Evo.abs_le_eucl x' a).trans hx')
    have h3 := hw a
    have e : x a - x' a = (x a + w a) - (x' a + w a) := by ring
    rw [e]
    refine heatN_near ht hR.le hE hRE ?_ ?_ ?_
    · rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · linarith [h1.1, h2.1, h3.1]
    · linarith [h1.2, h2.2, h3.2]

/-- **Comparison of the heat forms.** -/
theorem heat_compare {t : ℝ} (ht : 0 < t) (hR : 0 < R) (hE : 0 < E) (hRE : R < √(E : ℝ))
    (hw : Inside E w) (hf : TestBound R B f) :
    |∑' q : Fin 3 → ℕ, Real.exp (-(t * freq E q ^ 2)) * coef E w f q ^ 2 -
        ∫ p : Mom, Real.exp (-(t * eucl p ^ 2)) * ‖fourier f p‖ ^ 2 ∂dbar| ≤
      (B * ballVol R) ^ 2 * heatErr t (√(E : ℝ) - R) := by
  have hrr := heatErr_nonneg ht (√(E : ℝ) - R)
  have e : ∀ z : (Fin 3 → ℝ) × (Fin 3 → ℝ), f z.1 * f z.2 * ∏ a, heatG t (z.1 a - z.2 a) =
      (∏ a, heatG t (z.1 a - z.2 a)) * (f z.1 * f z.2) := fun z => mul_comm _ _
  rw [heat_sum ht hE hf.1, free_heat ht hf.1]
  simp_rw [e]
  rw [← integral_sub (integrable_heatN ht hE hf.1 w) (integrable_heatG ht hf.1)]
  have h1 : ∀ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      ‖(∏ a, heatN t E (z.1 a + w a) (z.2 a + w a)) * (f z.1 * f z.2) -
        (∏ a, heatG t (z.1 a - z.2 a)) * (f z.1 * f z.2)‖ ≤
          heatErr t (√(E : ℝ) - R) * |f z.1 * f z.2| := by
    intro z
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    by_cases h : f z.1 * f z.2 = 0
    · rw [h, abs_zero, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine kernel_near ht hR hE hRE hw ?_ ?_
      · exact not_lt.1 fun hc => h (by rw [hf.2.1 _ hc, zero_mul])
      · exact not_lt.1 fun hc => h (by rw [hf.2.1 _ hc, mul_zero])
  refine (norm_integral_le_of_norm_le ((integrable_pair hf.1).abs.const_mul _)
    (Eventually.of_forall h1)).trans ?_
  rw [integral_const_mul, integral_abs_pair, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hrr
  exact pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) (test_l1 hf) 2

/-! ### The error for long boxes and for short times -/

theorem tendsto_sqrt_sub (R : ℝ) : Tendsto (fun E : ℕ => √(E : ℝ) - R) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_heatErr (t R : ℝ) :
    Tendsto (fun E : ℕ => heatErr t (√(E : ℝ) - R)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun E : ℕ => t / (√(E : ℝ) - R) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_sqrt_sub R)).const_div_atTop t
  have h2 : Tendsto (fun E : ℕ => kap t (√(E : ℝ) - R)) atTop (𝓝 0) := by
    have := (h1.pow 3).const_mul (12 * wtSum)
    simpa [kap] using this
  have h3 := ((h2.mul ((h2.const_add 1).pow 2))).const_mul (3 * (√(4 * Real.pi * t))⁻¹ ^ 3)
  simpa [heatErr] using h3

theorem heatErr_zero (ρ : ℝ) : heatErr 0 ρ = 0 := by simp [heatErr]

/-- The distance `√E - R` is bounded below over the integers `E > R²`. -/
theorem exists_gap (hR : 0 < R) : ∃ ρ > 0, ∀ E : ℕ, R < √(E : ℝ) → ρ ≤ √(E : ℝ) - R := by
  have h1 : R < √((⌊R ^ 2⌋₊ + 1 : ℕ) : ℝ) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have h := Nat.lt_floor_add_one (R ^ (2 : ℕ))
    push_cast
    exact h
  refine ⟨_, sub_pos.2 h1, fun E hE => sub_le_sub_right (Real.sqrt_le_sqrt ?_) R⟩
  have h2 : R ^ 2 < E := by
    have := pow_lt_pow_left₀ hE hR.le two_ne_zero
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this
  exact_mod_cast Nat.succ_le_of_lt ((Nat.floor_lt (sq_nonneg R)).2 h2)

theorem heatErr_short (hR : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : ℕ) (t : ℝ), R < √(E : ℝ) → 0 < t →
    t ≤ 1 → heatErr t (√(E : ℝ) - R) ≤ C * t := by
  obtain ⟨ρ, hρ, hgap⟩ := exists_gap hR
  have hz := wtSum_nonneg
  set A : ℝ := 12 * wtSum * (1 / ρ ^ 2) ^ 3 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨3 * (A * (1 + A) ^ 2), by positivity, fun E t hE ht ht1 => ?_⟩
  have h1 : kap t (√(E : ℝ) - R) ≤ A * t ^ 3 := by
    have h2 : t / (√(E : ℝ) - R) ^ 2 ≤ t / ρ ^ 2 :=
      div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_left₀ hρ.le (hgap E hE) 2)
    calc kap t (√(E : ℝ) - R) ≤ 12 * wtSum * (t / ρ ^ 2) ^ 3 := by
          unfold kap
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 3) (by positivity)
      _ = A * t ^ 3 := by rw [hA]; ring
  have hk := kap_nonneg ht (√(E : ℝ) - R)
  have h3 : A * t ^ 3 ≤ A := mul_le_of_le_one_right hA0 (pow_le_one₀ ht.le ht1)
  have h4 : kap t (√(E : ℝ) - R) * (1 + kap t (√(E : ℝ) - R)) ^ 2 ≤ A * t ^ 3 * (1 + A) ^ 2 :=
    mul_le_mul h1 (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (by positivity)
  set g : ℝ := (√(4 * Real.pi * t))⁻¹ with hg
  have hg0 : 0 ≤ g := by positivity
  have hπ : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  have h5 : g ^ 2 * t ≤ 1 := by
    rw [hg, inv_pow, Real.sq_sqrt (by positivity), inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have h6 : g * t ≤ 1 := by
    have h7 : (g * t) ^ 2 ≤ 1 := by
      calc (g * t) ^ 2 = g ^ 2 * t * t := by ring
        _ ≤ 1 * 1 := mul_le_mul h5 ht1 ht.le zero_le_one
        _ = 1 := one_mul 1
    exact (sq_le_one_iff₀ (by positivity)).1 h7
  have h8 : g ^ 3 * t ^ 3 ≤ t := by
    calc g ^ 3 * t ^ 3 = (g ^ 2 * t) * (g * t) * t := by ring
      _ ≤ 1 * 1 * t := by
          refine mul_le_mul_of_nonneg_right ?_ ht.le
          exact mul_le_mul h5 h6 (by positivity) zero_le_one
      _ = t := by ring
  calc heatErr t (√(E : ℝ) - R) ≤ 3 * g ^ 3 * (A * t ^ 3 * (1 + A) ^ 2) := by
        unfold heatErr
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 3 * (A * (1 + A) ^ 2) * (g ^ 3 * t ^ 3) := by ring
    _ ≤ 3 * (A * (1 + A) ^ 2) * t := mul_le_mul_of_nonneg_left h8 (by positivity)

end LandauDrag.Cov
