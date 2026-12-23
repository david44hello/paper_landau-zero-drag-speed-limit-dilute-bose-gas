-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.CovarianceCompare
public import LandauDrag.Targets.CovarianceStruct

@[expose] public section

/-!
# Forms of the Neumann coefficients for long boxes

Bounds for the low and the high frequencies, and the limit of the form of a multiplier that is a
uniform limit of polynomials in `e^{-r²}`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LandauDrag.Cov

/-- A test far from the faces of the cube `[0, E]³`, with Parseval's identity. -/
structure Good (R B : ℝ) (E : ℕ) (w : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) : Prop where
  pos : 0 < E
  long : R < √(E : ℝ)
  inside : Inside E w
  test : TestBound R B f
  parseval : HasSum (fun q : Fin 3 → ℕ => coef E w f q ^ 2) (∫ x, f x ^ 2)

variable {R B : ℝ} {E : ℕ} {w : Fin 3 → ℝ} {f : (Fin 3 → ℝ) → ℝ}

/-- The bound of the square integral of the tests. -/
def massBound (R B : ℝ) : ℝ := B ^ 2 * ballVol R

theorem massBound_nonneg (R B : ℝ) : 0 ≤ massBound R B :=
  mul_nonneg (sq_nonneg B) (ballVol_nonneg R)

theorem Good.sum_le (h : Good R B E w f) : ∑' q, coef E w f q ^ 2 ≤ massBound R B := by
  rw [h.parseval.tsum_eq]; exact test_l2 h.test

theorem fourier_mass_le (h : TestBound R B f) : ∫ p, ‖fourier f p‖ ^ 2 ∂dbar ≤ massBound R B := by
  rw [plancherel h.1]; exact test_l2 h

/-! ### Multipliers -/

theorem Good.summable_mul (h : Good R B E w f) {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ r, 0 ≤ r → |g r| ≤ C) :
    Summable fun q : Fin 3 → ℕ => g (freq E q) * coef E w f q ^ 2 := by
  refine Summable.of_norm_bounded (h.parseval.summable.mul_left C) fun q => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (coef E w f q))]
  exact mul_le_mul_of_nonneg_right (hg _ (freq_nonneg E q)) (sq_nonneg _)

theorem Good.abs_sum_le (h : Good R B E w f) {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ r, 0 ≤ r → |g r| ≤ C) :
    |∑' q : Fin 3 → ℕ, g (freq E q) * coef E w f q ^ 2| ≤ C * massBound R B := by
  have h1 := tsum_of_norm_bounded (f := fun q : Fin 3 → ℕ => g (freq E q) * coef E w f q ^ 2)
    (h.parseval.summable.mul_left C).hasSum fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (coef E w f q))]
      exact mul_le_mul_of_nonneg_right (hg _ (freq_nonneg E q)) (sq_nonneg _)
  rw [tsum_mul_left] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h.sum_le hC)

theorem integrable_mul (hf : IsTest f) {g : ℝ → ℝ} (hm : Measurable g) {C : ℝ}
    (hg : ∀ r, 0 ≤ r → |g r| ≤ C) :
    Integrable (fun p : Mom => g (eucl p) * ‖fourier f p‖ ^ 2) dbar :=
  (integrable_fourier_sq hf).bdd_mul (c := C)
    (hm.comp FreeFourier.continuous_eucl.measurable).aestronglyMeasurable
    (Eventually.of_forall fun p => hg _ (FreeFourier.eucl_nonneg p))

theorem abs_integral_mul_le (hf : TestBound R B f) {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ r, 0 ≤ r → |g r| ≤ C) :
    |∫ p : Mom, g (eucl p) * ‖fourier f p‖ ^ 2 ∂dbar| ≤ C * massBound R B := by
  have h1 := norm_integral_le_of_norm_le (f := fun p : Mom => g (eucl p) * ‖fourier f p‖ ^ 2)
    ((integrable_fourier_sq hf.1).const_mul C) (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖fourier f p‖)]
      exact mul_le_mul_of_nonneg_right (hg _ (FreeFourier.eucl_nonneg p)) (sq_nonneg _))
  rw [integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (fourier_mass_le hf) hC)

/-- The difference between the form of the modes and the free form of a multiplier. -/
def formDiff (g : ℝ → ℝ) (E : ℕ) (w : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑' q : Fin 3 → ℕ, g (freq E q) * coef E w f q ^ 2 -
    ∫ p : Mom, g (eucl p) * ‖fourier f p‖ ^ 2 ∂dbar

/-- Multipliers that are uniformly close have close forms. -/
theorem Good.formDiff_le (h : Good R B E w f) {g g' : ℝ → ℝ} (hm : Measurable g)
    (hm' : Measurable g') {C C' η : ℝ} (hη : 0 ≤ η) (hg : ∀ r, 0 ≤ r → |g r| ≤ C)
    (hg' : ∀ r, 0 ≤ r → |g' r| ≤ C') (hd : ∀ r, 0 ≤ r → |g r - g' r| ≤ η) :
    |formDiff g E w f| ≤ |formDiff g' E w f| + 2 * (η * massBound R B) := by
  have h1 := h.abs_sum_le (g := fun r => g r - g' r) hη hd
  have h2 := abs_integral_mul_le h.test (g := fun r => g r - g' r) hη hd
  simp only [sub_mul] at h1 h2
  rw [(h.summable_mul hg).tsum_sub (h.summable_mul hg')] at h1
  rw [integral_sub (integrable_mul h.test.1 hm hg) (integrable_mul h.test.1 hm' hg')] at h2
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  have h5 := abs_le.1 (le_refl |formDiff g' E w f|)
  unfold formDiff at h5 ⊢
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

/-! ### Polynomials in the heat semigroup -/

theorem abs_exp_le_one {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : |Real.exp (-(t * r ^ 2))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have : 0 ≤ t * r ^ 2 := by positivity
  linarith

theorem Good.heat (h : Good R B E w f) (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) :
    |formDiff (fun r => Real.exp (-(t * r ^ 2))) E w f| ≤
      (B * ballVol R) ^ 2 * heatErr t (√(E : ℝ) - R) := by
  rcases ht.eq_or_lt with h0 | h0
  · subst h0
    unfold formDiff
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
    rw [h.parseval.tsum_eq, plancherel h.test.1, sub_self, abs_zero, heatErr_zero, mul_zero]
  · exact heat_compare h0 hR h.pos h.long h.inside h.test

/-- The error for a polynomial in the heat semigroup. -/
def polyErr (R B : ℝ) (P : Polynomial ℝ) (E : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    |P.coeff j| * ((B * ballVol R) ^ 2 * heatErr j (√(E : ℝ) - R))

theorem tendsto_polyErr (R B : ℝ) (P : Polynomial ℝ) :
    Tendsto (polyErr R B P) atTop (𝓝 0) := by
  have h1 : Tendsto (fun E : ℕ => ∑ j ∈ Finset.range (P.natDegree + 1),
      |P.coeff j| * ((B * ballVol R) ^ 2 * heatErr j (√(E : ℝ) - R))) atTop
      (𝓝 (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * ((B * ballVol R) ^ 2 * 0))) :=
    tendsto_finsetSum _ fun j _ => ((tendsto_heatErr j R).const_mul _).const_mul _
  simp only [mul_zero, Finset.sum_const_zero] at h1
  exact h1

theorem eval_exp (P : Polynomial ℝ) (r : ℝ) : P.eval (Real.exp (-r ^ 2)) =
    ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * Real.exp (-((j : ℝ) * r ^ 2)) := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Real.exp_nat_mul]
  congr 2; ring

theorem Good.poly (h : Good R B E w f) (hR : 0 < R) (P : Polynomial ℝ) :
    |formDiff (fun r => P.eval (Real.exp (-r ^ 2))) E w f| ≤ polyErr R B P E := by
  have hs : ∀ j ∈ Finset.range (P.natDegree + 1), Summable fun q : Fin 3 → ℕ =>
      P.coeff j * (Real.exp (-((j : ℝ) * freq E q ^ 2)) * coef E w f q ^ 2) := fun j _ =>
    (h.summable_mul (g := fun r => Real.exp (-((j : ℝ) * r ^ 2)))
      fun r _ => abs_exp_le_one (Nat.cast_nonneg j) r).mul_left _
  have hi : ∀ j ∈ Finset.range (P.natDegree + 1), Integrable (fun p : Mom =>
      P.coeff j * (Real.exp (-((j : ℝ) * eucl p ^ 2)) * ‖fourier f p‖ ^ 2)) dbar := fun j _ =>
    (integrable_mul h.test.1 (g := fun r => Real.exp (-((j : ℝ) * r ^ 2))) (by fun_prop)
      fun r _ => abs_exp_le_one (Nat.cast_nonneg j) r).const_mul _
  have e : formDiff (fun r => P.eval (Real.exp (-r ^ 2))) E w f =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * formDiff (fun r => Real.exp (-((j : ℝ) * r ^ 2))) E w f := by
    unfold formDiff
    simp only [eval_exp, Finset.sum_mul, mul_assoc]
    rw [Summable.tsum_finsetSum hs, integral_finsetSum _ hi, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_left, integral_const_mul, mul_sub]
  rw [e, polyErr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.heat hR (Nat.cast_nonneg j)) (abs_nonneg _)

/-- **The limit of the form of a multiplier** that is a uniform limit of polynomials in the heat
semigroup. -/
theorem form_limit (hR : 0 < R) {g : ℝ → ℝ} (hm : Measurable g) (hg : ∀ r, 0 ≤ r → |g r| ≤ 1)
    (hP : ∀ η > 0, ∃ P : Polynomial ℝ, ∀ r, 0 ≤ r → |P.eval (Real.exp (-r ^ 2)) - g r| ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E₁ : ℕ, ∀ (E : ℕ) (w : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ), E₁ ≤ E → Good R B E w f →
      |formDiff g E w f| ≤ ε := by
  have hM := massBound_nonneg R B
  set η : ℝ := ε / (4 * (massBound R B + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨P, hP⟩ := hP η hη0
  obtain ⟨E₁, hE₁⟩ := eventually_atTop.1
    ((tendsto_polyErr R B P).eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨E₁, fun E w f hE h => ?_⟩
  have h1 := h.formDiff_le (g := g) (g' := fun r => P.eval (Real.exp (-r ^ 2))) hm
    (P.continuous.measurable.comp (by fun_prop)) (C := 1) (C' := 1 + η) hη0.le hg
    (fun r hr => by
      have := abs_add_le (P.eval (Real.exp (-r ^ 2)) - g r) (g r)
      rw [sub_add_cancel] at this
      linarith [hP r hr, hg r hr])
    (fun r hr => by rw [abs_sub_comm]; exact hP r hr)
  have h2 := (h.poly hR P).trans (hE₁ E hE).le
  have h3 : 2 * (η * massBound R B) ≤ ε / 2 := by
    have h4 : η * (4 * (massBound R B + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  linarith

/-- **The structure multiplier**, uniformly for `α` in a compact interval. -/
theorem str_limit (hR : 0 < R) {α₁ α₂ : ℝ} (hα : 0 < α₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ E₁ : ℕ, ∀ (E : ℕ) (w : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (α : ℝ), E₁ ≤ E →
      Good R B E w f → α ∈ Set.Icc α₁ α₂ → |formDiff (str α) E w f| ≤ ε := by
  have hM := massBound_nonneg R B
  have key : ∃ E₁ : ℕ, ∀ α ∈ Set.Icc α₁ α₂, ∀ (E : ℕ) (w : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ),
      E₁ ≤ E → Good R B E w f → |formDiff (str α) E w f| ≤ ε := by
    refine isCompact_Icc.induction_on
      (p := fun s : Set ℝ => ∃ E₁ : ℕ, ∀ α ∈ s, ∀ (E : ℕ) (w : Fin 3 → ℝ)
        (f : (Fin 3 → ℝ) → ℝ), E₁ ≤ E → Good R B E w f → |formDiff (str α) E w f| ≤ ε)
      ⟨0, fun α h => absurd h (Set.notMem_empty α)⟩ ?_ ?_ ?_
    · rintro s t hst ⟨E₁, h⟩
      exact ⟨E₁, fun α hα => h α (hst hα)⟩
    · rintro s t ⟨E₁, h₁⟩ ⟨E₂, h₂⟩
      refine ⟨max E₁ E₂, fun α hα E w f hE => ?_⟩
      rcases hα with hα | hα
      · exact h₁ α hα E w f ((le_max_left _ _).trans hE)
      · exact h₂ α hα E w f ((le_max_right _ _).trans hE)
    · intro α₀ hα₀
      have hpos : 0 < α₀ := hα.trans_le hα₀.1
      obtain ⟨E₁, h₁⟩ := form_limit (R := R) (B := B) hR (measurable_str α₀)
        (fun r hr => abs_str_le_one hpos hr) (fun η hη => str_poly hpos hη) (half_pos hε)
      set δ : ℝ := α₁ * (ε / (4 * (massBound R B + 1))) with hδ
      have hδ0 : 0 < δ := by positivity
      refine ⟨Set.Icc α₁ α₂ ∩ Metric.ball α₀ δ,
        inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hδ0), E₁, fun α hα' E w f hE h => ?_⟩
      have hα1 := hα'.1.1
      have hd : |α - α₀| < δ := by
        have := hα'.2
        rwa [Metric.mem_ball, Real.dist_eq] at this
      set η : ℝ := ε / (4 * (massBound R B + 1)) with hη
      have hη0 : 0 < η := by positivity
      have h2 := h.formDiff_le (measurable_str α) (measurable_str α₀) (C := 1) (C' := 1) hη0.le
        (fun r hr => abs_str_le_one (hα.trans_le hα1) hr) (fun r hr => abs_str_le_one hpos hr)
        (fun r hr => (str_lip hα hα1 hα₀.1 hr).trans (by
          rw [div_le_iff₀ hα, mul_comm]; exact hd.le))
      have h3 : 2 * (η * massBound R B) ≤ ε / 2 := by
        have h4 : η * (4 * (massBound R B + 1)) = ε := div_mul_cancel₀ _ (by positivity)
        nlinarith
      linarith [h₁ E w f hE h]
  obtain ⟨E₁, h⟩ := key
  exact ⟨E₁, fun E w f α hE hg hα => h α hα E w f hE hg⟩

/-! ### Low and high frequencies -/

theorem abs_coef_le (hE : 0 < E) (hf : TestBound R B f) (w : Fin 3 → ℝ) (q : Fin 3 → ℕ) :
    coef E w f q ^ 2 ≤ (2 / (E : ℝ)) ^ 3 * (B * ballVol R) ^ 2 := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  set c : ℝ := (√(E : ℝ))⁻¹ * √2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = 2 / E := by
    rw [hc, mul_pow, inv_pow, Real.sq_sqrt hE'.le, Real.sq_sqrt zero_le_two]; ring
  have h1 : ∀ x, ‖f x * ∏ a, cosR E (q a) (x a + w a)‖ ≤ c ^ 3 * |f x| := by
    intro x
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc ∏ a, |cosR E (q a) (x a + w a)| ≤ ∏ _a : Fin 3, c :=
          Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => abs_cosR_le _ _ _
      _ = c ^ 3 := by simp
  have h2 : |coef E w f q| ≤ c ^ 3 * (B * ballVol R) := by
    have h3 := norm_integral_le_of_norm_le ((integrable_test hf.1).abs.const_mul (c ^ 3))
      (Eventually.of_forall h1)
    rw [integral_const_mul] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (test_l1 hf) (by positivity))
  calc coef E w f q ^ 2 = |coef E w f q| ^ 2 := (sq_abs _).symm
    _ ≤ (c ^ 3 * (B * ballVol R)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ = (c ^ 2) ^ 3 * (B * ballVol R) ^ 2 := by ring
    _ = _ := by rw [hc2]

/-- **Low frequencies.** -/
theorem low_coef (hE : 0 < E) (hf : TestBound R B f) (w : Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∑' q : {q : Fin 3 → ℕ // freq E q ≤ δ}, coef E w f q ^ 2 ≤
      8 * (B * ballVol R) ^ 2 * (δ + (E : ℝ)⁻¹) ^ 3 := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  set n : ℕ := ⌊(E : ℝ) * δ⌋₊ + 1 with hn
  set S : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => Finset.range n with hS
  have h1 : ∀ q : Fin 3 → ℕ, freq E q ≤ δ → q ∈ S := by
    intro q hq
    rw [hS, Fintype.mem_piFinset]
    intro a
    rw [Finset.mem_range, hn, Nat.lt_succ_iff, Nat.le_floor_iff (by positivity)]
    have h2 : |Real.pi * q a / E| ≤ δ :=
      (Evo.abs_le_eucl (fun a => Real.pi * q a / E) a).trans hq
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hE'] at h2
    have h3 : (q a : ℝ) ≤ Real.pi * q a :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [Real.pi_gt_three])
    linarith
  have h2 : ∑' q : {q : Fin 3 → ℕ // freq E q ≤ δ}, coef E w f q ^ 2 =
      ∑' q : Fin 3 → ℕ, {q | freq E q ≤ δ}.indicator (fun q => coef E w f q ^ 2) q :=
    tsum_subtype {q : Fin 3 → ℕ | freq E q ≤ δ} fun q => coef E w f q ^ 2
  have h0 : ∀ q ∉ S, {q | freq E q ≤ δ}.indicator (fun q => coef E w f q ^ 2) q = 0 := fun q hq =>
    Set.indicator_of_notMem (s := {q | freq E q ≤ δ}) (fun h => hq (h1 q h)) _
  rw [h2, tsum_eq_sum h0]
  have h3 : ∀ q ∈ S, {q | freq E q ≤ δ}.indicator (fun q => coef E w f q ^ 2) q ≤
      (2 / (E : ℝ)) ^ 3 * (B * ballVol R) ^ 2 := fun q _ =>
    (Set.indicator_le_self' (fun q _ => sq_nonneg _) q).trans (abs_coef_le hE hf w q)
  refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
  have h4 : (S.card : ℝ) ≤ ((E : ℝ) * δ + 1) ^ 3 := by
    rw [hS, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_range, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3
    rw [hn]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ (E : ℝ) * δ)]
  rw [nsmul_eq_mul]
  calc (S.card : ℝ) * ((2 / (E : ℝ)) ^ 3 * (B * ballVol R) ^ 2)
      ≤ ((E : ℝ) * δ + 1) ^ 3 * ((2 / (E : ℝ)) ^ 3 * (B * ballVol R) ^ 2) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by field_simp; ring

/-- **High frequencies**, by the heat form at the time `1 / Λ²`. -/
theorem high_coef (hR : 0 < R) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (E : ℕ) (w : Fin 3 → ℝ)
    (f : (Fin 3 → ℝ) → ℝ) (Λ : ℝ), Good R B E w f → 0 < Λ →
      ∑' q : {q : Fin 3 → ℕ // Λ < freq E q}, coef E w f q ^ 2 ≤ C' / Λ ^ 2 := by
  obtain ⟨C, hC, hshort⟩ := heatErr_short hR
  have hM := massBound_nonneg R B
  have hV := ballVol_nonneg R
  set A : ℝ := 2 * (3 * B ^ 2 * ballVol R + (B * ballVol R) ^ 2 * C) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨massBound R B + A, by positivity, fun E w f Λ h hΛ => ?_⟩
  have e : ∑' q : {q : Fin 3 → ℕ // Λ < freq E q}, coef E w f q ^ 2 =
      ∑' q : Fin 3 → ℕ, {q | Λ < freq E q}.indicator (fun q => coef E w f q ^ 2) q :=
    tsum_subtype {q : Fin 3 → ℕ | Λ < freq E q} fun q => coef E w f q ^ 2
  have hsi : Summable fun q : Fin 3 → ℕ =>
      {q | Λ < freq E q}.indicator (fun q => coef E w f q ^ 2) q := h.parseval.summable.indicator _
  rw [e]
  rcases lt_or_ge Λ 1 with h1 | h1
  · have h2 : ∑' q : Fin 3 → ℕ, {q | Λ < freq E q}.indicator (fun q => coef E w f q ^ 2) q ≤
        massBound R B :=
      (hsi.tsum_le_tsum (fun q => Set.indicator_le_self' (fun q _ => sq_nonneg _) q)
        h.parseval.summable).trans h.sum_le
    refine h2.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h3 : Λ ^ 2 ≤ 1 := pow_le_one₀ hΛ.le h1.le
    nlinarith
  · set t : ℝ := 1 / Λ ^ 2 with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by positivity)]; exact one_le_pow₀ h1
    have hexp : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    set g : ℝ → ℝ := fun r => Real.exp (-(t * r ^ 2)) with hg
    have hg1 : ∀ r, 0 ≤ r → |g r| ≤ 1 := fun r _ => abs_exp_le_one ht0.le r
    have hsg := h.summable_mul hg1
    -- the high modes lose at least half of their mass
    have h2 : ∑' q : Fin 3 → ℕ, {q | Λ < freq E q}.indicator (fun q => coef E w f q ^ 2) q ≤
        2 * ((∫ x, f x ^ 2) - ∑' q : Fin 3 → ℕ, g (freq E q) * coef E w f q ^ 2) := by
      rw [← h.parseval.tsum_eq, ← h.parseval.summable.tsum_sub hsg, ← tsum_mul_left]
      refine hsi.tsum_le_tsum (fun q => ?_) ((h.parseval.summable.sub hsg).mul_left 2)
      have h3 := sq_nonneg (coef E w f q)
      by_cases hq : Λ < freq E q
      · rw [Set.indicator_of_mem (s := {q | Λ < freq E q}) hq]
        have h4 : g (freq E q) ≤ 1 / 2 := by
          refine le_trans (Real.exp_le_exp.2 ?_) hexp
          have h5 : Λ ^ 2 ≤ freq E q ^ 2 := pow_le_pow_left₀ hΛ.le hq.le 2
          have h6 : 1 ≤ t * freq E q ^ 2 := by
            rw [ht, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
            exact h5
          linarith
        nlinarith
      · rw [Set.indicator_of_notMem (s := {q | Λ < freq E q}) hq]
        have h4 := (le_abs_self _).trans (hg1 _ (freq_nonneg E q))
        nlinarith
    have h3 := (abs_le.1 (h.heat hR ht0.le)).1
    have h4 := hshort E t h.long ht0 ht1
    obtain ⟨hgi, hgr⟩ := gradient_form h.test.1
    have h5 : (∫ x, f x ^ 2) - ∫ p : Mom, g (eucl p) * ‖fourier f p‖ ^ 2 ∂dbar ≤
        t * (3 * B ^ 2 * ballVol R) := by
      have hig := integrable_mul h.test.1 (g := g) (by fun_prop) hg1
      have hif := integrable_fourier_sq h.test.1
      rw [← plancherel h.test.1, ← integral_sub hif hig]
      calc ∫ p : Mom, (‖fourier f p‖ ^ 2 - g (eucl p) * ‖fourier f p‖ ^ 2) ∂dbar
          ≤ ∫ p : Mom, t * (eucl p ^ 2 * ‖fourier f p‖ ^ 2) ∂dbar := by
            refine integral_mono (hif.sub hig) (hgi.const_mul t) fun p => ?_
            simp only
            have h6 : 1 - t * eucl p ^ 2 ≤ g (eucl p) := by
              have := Real.add_one_le_exp (-(t * eucl p ^ 2))
              simp only [hg]
              linarith
            nlinarith [sq_nonneg ‖fourier f p‖]
        _ = t * ∫ x, ∑ b, fderiv ℝ f x (Pi.single b 1) ^ 2 := by rw [integral_const_mul, hgr]
        _ ≤ _ := mul_le_mul_of_nonneg_left (test_grad h.test) ht0.le
    have h7 : (B * ballVol R) ^ 2 * heatErr t (√(E : ℝ) - R) ≤ (B * ballVol R) ^ 2 * (C * t) :=
      mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    unfold formDiff at h3
    have h8 : (massBound R B + A) / Λ ^ 2 = massBound R B * t + A * t := by rw [ht]; ring
    rw [h8]
    have h9 : 0 ≤ massBound R B * t := by positivity
    have h10 : A * t = 2 * (t * (3 * B ^ 2 * ballVol R) + (B * ballVol R) ^ 2 * (C * t)) := by
      rw [hA]; ring
    rw [h10]
    simp only [hg] at h2 h5
    linarith

/-- Two weights that are close at the middle frequencies and bounded elsewhere. -/
theorem Good.weights (h : Good R B E w f) {W S : (Fin 3 → ℕ) → ℝ} {η K δ Λ : ℝ} (hη : 0 ≤ η)
    (hS : ∀ q, |S q| ≤ 1) (hK : ∀ q, |W q - S q| ≤ K)
    (hmid : ∀ q, δ < freq E q → freq E q ≤ Λ → |W q - S q| ≤ η) :
    |∑' q, W q * coef E w f q ^ 2 - ∑' q, S q * coef E w f q ^ 2| ≤ η * massBound R B +
      K * (∑' q : {q : Fin 3 → ℕ // freq E q ≤ δ}, coef E w f q ^ 2 +
        ∑' q : {q : Fin 3 → ℕ // Λ < freq E q}, coef E w f q ^ 2) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hs := h.parseval.summable
  have hW : ∀ q, |W q| ≤ K + 1 := fun q => by
    have := abs_add_le (W q - S q) (S q)
    rw [sub_add_cancel] at this
    linarith [hK q, hS q]
  have sm : ∀ {V : (Fin 3 → ℕ) → ℝ} {C : ℝ}, (∀ q, |V q| ≤ C) →
      Summable fun q => V q * coef E w f q ^ 2 := fun {V C} hV => by
    refine Summable.of_norm_bounded (hs.mul_left C) fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (coef E w f q))]
    exact mul_le_mul_of_nonneg_right (hV q) (sq_nonneg _)
  have e1 : ∑' q : {q : Fin 3 → ℕ // freq E q ≤ δ}, coef E w f q ^ 2 =
      ∑' q : Fin 3 → ℕ, {q | freq E q ≤ δ}.indicator (fun q => coef E w f q ^ 2) q :=
    tsum_subtype {q : Fin 3 → ℕ | freq E q ≤ δ} fun q => coef E w f q ^ 2
  have e2 : ∑' q : {q : Fin 3 → ℕ // Λ < freq E q}, coef E w f q ^ 2 =
      ∑' q : Fin 3 → ℕ, {q | Λ < freq E q}.indicator (fun q => coef E w f q ^ 2) q :=
    tsum_subtype {q : Fin 3 → ℕ | Λ < freq E q} fun q => coef E w f q ^ 2
  have s1 : Summable fun q : Fin 3 → ℕ =>
      {q | freq E q ≤ δ}.indicator (fun q => coef E w f q ^ 2) q := hs.indicator _
  have s2 : Summable fun q : Fin 3 → ℕ =>
      {q | Λ < freq E q}.indicator (fun q => coef E w f q ^ 2) q := hs.indicator _
  have hb := tsum_of_norm_bounded
    (f := fun q => W q * coef E w f q ^ 2 - S q * coef E w f q ^ 2)
    ((hs.mul_left η).add ((s1.add s2).mul_left K)).hasSum fun q => by
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (coef E w f q))]
      have h0 := sq_nonneg (coef E w f q)
      have h1 : 0 ≤ {q | freq E q ≤ δ}.indicator (fun q => coef E w f q ^ 2) q :=
        Set.indicator_nonneg (fun q _ => sq_nonneg _) q
      have h2 : 0 ≤ {q | Λ < freq E q}.indicator (fun q => coef E w f q ^ 2) q :=
        Set.indicator_nonneg (fun q _ => sq_nonneg _) q
      have h3 := mul_le_mul_of_nonneg_right (hK q) h0
      have h4 := mul_nonneg hη h0
      by_cases hq1 : freq E q ≤ δ
      · have h5 : {q | freq E q ≤ δ}.indicator (fun q => coef E w f q ^ 2) q =
            coef E w f q ^ 2 := Set.indicator_of_mem (s := {q | freq E q ≤ δ}) hq1 _
        rw [h5]
        have h6 := mul_nonneg hK0 h2
        linarith
      · by_cases hq2 : Λ < freq E q
        · have h5 : {q | Λ < freq E q}.indicator (fun q => coef E w f q ^ 2) q =
              coef E w f q ^ 2 := Set.indicator_of_mem (s := {q | Λ < freq E q}) hq2 _
          rw [h5]
          have h6 := mul_nonneg hK0 h1
          linarith
        · have h7 := mul_le_mul_of_nonneg_right (hmid q (not_le.1 hq1) (not_lt.1 hq2)) h0
          have h6 := mul_nonneg hK0 (add_nonneg h1 h2)
          linarith
  rw [(sm hW).tsum_sub (sm hS), (hs.mul_left η).tsum_add ((s1.add s2).mul_left K), tsum_mul_left,
    tsum_mul_left, s1.tsum_add s2, ← e1, ← e2] at hb
  refine hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left h.sum_le hη) _)

end LandauDrag.Cov
