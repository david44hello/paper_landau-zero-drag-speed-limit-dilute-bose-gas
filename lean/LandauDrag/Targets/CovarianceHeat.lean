-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.FockCosine

@[expose] public section

/-!
# The Neumann heat kernel of an interval

The heat kernel of the interval `[0, E]` with Neumann conditions is the sum of the free kernel over
the reflected images (Poisson summation). Far from the ends it is close to the free kernel, with an
error that is small both for a long interval and for a short time.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LandauDrag.Cov

/-- The free heat kernel on the line. -/
def heatG (t u : ℝ) : ℝ := (√(4 * Real.pi * t))⁻¹ * Real.exp (-(u ^ 2 / (4 * t)))

/-- The Neumann heat kernel on the interval `[0, E]`. -/
def heatN (t : ℝ) (E : ℕ) (s s' : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-(t * (Real.pi * n / E) ^ 2)) * (cosR E n s * cosR E n s')

theorem heatG_nonneg (t u : ℝ) : 0 ≤ heatG t u := by unfold heatG; positivity

theorem heatG_neg (t u : ℝ) : heatG t (-u) = heatG t u := by unfold heatG; rw [neg_sq]

theorem heatG_le_diag {t : ℝ} (ht : 0 < t) (u : ℝ) : heatG t u ≤ (√(4 * Real.pi * t))⁻¹ := by
  unfold heatG
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ u ^ 2 / (4 * t) := by positivity
  linarith

/-! ### Poisson summation -/

theorem hasSum_cos {t : ℝ} (ht : 0 < t) {E : ℝ} (hE : 0 < E) (u : ℝ) :
    HasSum (fun n : ℤ => Real.exp (-(t * (Real.pi * n / E) ^ 2)) * Real.cos (Real.pi * n / E * u))
      (2 * E * ∑' m : ℤ, heatG t (2 * E * m - u)) := by
  have hπ := Real.pi_pos
  have hπ' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
  have hE' : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hE.ne'
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  set a : ℝ := t * Real.pi / E ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set b : ℂ := Complex.I * u / (2 * E) with hb
  have h1 : ∀ n : ℤ, Complex.exp (-Real.pi * a * n ^ 2 + 2 * Real.pi * b * n) =
      (Real.exp (-(t * (Real.pi * n / E) ^ 2)) : ℂ) *
        Complex.exp ((Real.pi * n / E * u : ℝ) * Complex.I) := by
    intro n
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [hb, ha]; push_cast; field_simp
  have h2 : HasSum (fun n : ℤ => Complex.exp (-Real.pi * a * n ^ 2 + 2 * Real.pi * b * n))
      (∑' n : ℤ, Complex.exp (-Real.pi * a * n ^ 2 + 2 * Real.pi * b * n)) := by
    refine Summable.hasSum ?_
    have h3 := (hasSum_jacobiTheta₂_term (-Complex.I * b) (τ := Complex.I * a) (by simpa using ha0)).summable
    refine h3.congr fun n => ?_
    rw [jacobiTheta₂_term]
    congr 1
    linear_combination (-2 * Real.pi * n * b + Real.pi * n ^ 2 * a : ℂ) * Complex.I_sq
  have h4 : ∀ n : ℤ, Complex.exp (-Real.pi / a * (n + Complex.I * b) ^ 2) =
      ((Real.exp (-((2 * E * n - u) ^ 2 / (4 * t))) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1
    have h5 : Complex.I * b = -(u / (2 * E) : ℂ) := by
      rw [hb]; linear_combination (u / (2 * E) : ℂ) * Complex.I_sq
    rw [h5, ha]; push_cast; field_simp; ring
  rw [Complex.tsum_exp_neg_quadratic (by simpa using ha0) b] at h2
  simp_rw [h4] at h2
  have h6 : (1 / (a : ℂ) ^ (1 / 2 : ℂ)) = (((√a)⁻¹ : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_inv, Complex.ofReal_cpow ha0.le, one_div]
    norm_num
  rw [h6, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at h2
  have h7 := Complex.hasSum_re h2
  rw [Complex.ofReal_re] at h7
  convert h7 using 1
  · funext n
    rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · unfold heatG
    rw [tsum_mul_left, ← mul_assoc]
    congr 1
    have h8 : √a = √(4 * Real.pi * t) / (2 * E) := by
      rw [ha, show t * Real.pi / E ^ 2 = 4 * Real.pi * t / (2 * E) ^ 2 by field_simp; ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    rw [h8, inv_div, div_eq_mul_inv]

theorem cosR_mul (E n : ℕ) (hE : 0 < E) (s s' : ℝ) :
    cosR E n s * cosR E n s' = (2 * (E : ℝ))⁻¹ * ((if n = 0 then 1 else 2) *
      (Real.cos (Real.pi * n / E * (s - s')) + Real.cos (Real.pi * n / E * (s + s')))) := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have e3 : (√(E : ℝ))⁻¹ * (√(E : ℝ))⁻¹ = (E : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hE'.le]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [mul_sub (Real.pi * n / E), mul_add (Real.pi * n / E), Real.cos_sub, Real.cos_add, cosR, cosR,
    mul_inv]
  split_ifs with h
  · linear_combination (Real.cos (Real.pi * n / E * s) * Real.cos (Real.pi * n / E * s')) * e3
  · linear_combination (√2 * √2 * Real.cos (Real.pi * n / E * s) *
      Real.cos (Real.pi * n / E * s')) * e3 + ((E : ℝ)⁻¹ * Real.cos (Real.pi * n / E * s) *
      Real.cos (Real.pi * n / E * s')) * h2

/-- **The method of images.** -/
theorem hasSum_heatN {t : ℝ} (ht : 0 < t) {E : ℕ} (hE : 0 < E) (s s' : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-(t * (Real.pi * n / E) ^ 2)) * (cosR E n s * cosR E n s'))
      (∑' m : ℤ, heatG t (2 * E * m - (s - s')) + ∑' m : ℤ, heatG t (2 * E * m - (s + s'))) := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have h1 := ((hasSum_cos ht hE' (s - s')).add (hasSum_cos ht hE' (s + s'))).nat_add_neg
  have h2 := (h1.sub (hasSum_ite_eq (0 : ℕ) (2 : ℝ))).mul_left (2 * (E : ℝ))⁻¹
  convert h2 using 1
  · funext n
    rw [cosR_mul E n hE]
    have e1 : ∀ v : ℝ, Real.cos (Real.pi * ((-(n : ℤ) : ℤ) : ℝ) / E * v) =
        Real.cos (Real.pi * n / E * v) := fun v => by
      rw [← Real.cos_neg]; congr 1; push_cast; ring
    have e2 : (Real.pi * ((-(n : ℤ) : ℤ) : ℝ) / E) ^ 2 = (Real.pi * n / E) ^ 2 := by
      push_cast; ring
    rw [e1, e1, e2]
    push_cast
    by_cases h : n = 0
    · subst h
      simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, Real.cos_zero, ite_true]
      norm_num
    · simp only [h, ite_false]; ring
  · simp only [Int.cast_zero, mul_zero, zero_div, zero_mul, Real.cos_zero]
    norm_num
    field_simp

/-! ### The images are far away -/

/-- The weight `1 / max(1, |m|)²` of the image `m`. -/
def wt (m : ℤ) : ℝ := ((max 1 |(m : ℝ)|) ^ 2)⁻¹

theorem summable_wt : Summable wt := by
  have h1 : Summable fun m : ℤ => 1 / (m : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  refine (summable_congr_cofinite ?_).1 h1
  have h2 : ∀ᶠ m : ℤ in cofinite, m ≠ 0 := (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
  filter_upwards [h2] with m hm
  have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rw [wt, max_eq_right h3, sq_abs, one_div]

/-- The sum of the weights. -/
def wtSum : ℝ := ∑' m, wt m

theorem wt_nonneg (m : ℤ) : 0 ≤ wt m := by unfold wt; positivity

theorem wtSum_nonneg : 0 ≤ wtSum := tsum_nonneg wt_nonneg

theorem heatG_le {t ρ u : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (m : ℤ)
    (hu : 2 * ρ * max 1 |(m : ℝ)| ≤ |u|) :
    heatG t u ≤ (√(4 * Real.pi * t))⁻¹ * (6 * (t / ρ ^ 2) ^ 3) * wt m := by
  set k : ℝ := max 1 |(m : ℝ)| with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk0 : 0 < k := one_pos.trans_le hk1
  have h0 : 0 < ρ ^ 2 * k ^ 2 / t := by positivity
  have h1 : ρ ^ 2 * k ^ 2 / t ≤ u ^ 2 / (4 * t) := by
    rw [div_le_div_iff₀ ht (by positivity)]
    have h2 : (2 * ρ * k) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (by positivity) hu 2
    nlinarith
  have h3 := Real.pow_div_factorial_le_exp _ h0.le 3
  have h4 : Real.exp (-(u ^ 2 / (4 * t))) ≤ 6 * (t / ρ ^ 2) ^ 3 * (k ^ 2)⁻¹ := by
    calc Real.exp (-(u ^ 2 / (4 * t))) ≤ Real.exp (-(ρ ^ 2 * k ^ 2 / t)) :=
          Real.exp_le_exp.2 (neg_le_neg h1)
      _ = (Real.exp (ρ ^ 2 * k ^ 2 / t))⁻¹ := Real.exp_neg _
      _ ≤ ((ρ ^ 2 * k ^ 2 / t) ^ 3 / (Nat.factorial 3 : ℕ))⁻¹ := inv_anti₀ (by positivity) h3
      _ = 6 * (t / ρ ^ 2) ^ 3 * (k ^ 6)⁻¹ := by
          rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]]
          field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
          exact pow_le_pow_right₀ hk1 (by norm_num)
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (√(4 * Real.pi * t))⁻¹)
  rw [← mul_assoc] at h5
  exact h5

/-- The relative size of all images. -/
def kap (t ρ : ℝ) : ℝ := 12 * wtSum * (t / ρ ^ 2) ^ 3

theorem kap_nonneg {t : ℝ} (ht : 0 < t) (ρ : ℝ) : 0 ≤ kap t ρ := by
  have := wtSum_nonneg
  unfold kap; positivity

/-- Far from the ends of the interval the Neumann kernel is close to the free kernel. -/
theorem heatN_near {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) {E : ℕ} (hE : 0 < E) (hRE : R < √(E : ℝ))
    {s s' : ℝ} (h1 : |s - s'| ≤ 2 * R) (h2 : 2 * (√(E : ℝ) - R) ≤ s + s')
    (h3 : s + s' ≤ 2 * E - 2 * (√(E : ℝ) - R)) :
    |heatN t E s s' - heatG t (s - s')| ≤ (√(4 * Real.pi * t))⁻¹ * kap t (√(E : ℝ) - R) := by
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hsq : √(E : ℝ) ≤ E := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  set ρ : ℝ := √(E : ℝ) - R with hρ
  have hρ0 : 0 < ρ := sub_pos.2 hRE
  set A : ℝ := (√(4 * Real.pi * t))⁻¹ * (6 * (t / ρ ^ 2) ^ 3) with hA
  have hsum : Summable fun m => A * wt m := summable_wt.mul_left A
  have b1 : ∀ m : ℤ, m ≠ 0 → heatG t (2 * E * m - (s - s')) ≤ A * wt m := by
    intro m hm
    refine heatG_le ht hρ0 m ?_
    have h4 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    rw [max_eq_right h4]
    have h5 : |2 * (E : ℝ) * m| - |s - s'| ≤ |2 * E * m - (s - s')| := abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * E)] at h5
    refine le_trans ?_ h5
    have h6 : 2 * R ≤ 2 * R * |(m : ℝ)| := le_mul_of_one_le_right (by positivity) h4
    have h7 : √(E : ℝ) * |(m : ℝ)| ≤ E * |(m : ℝ)| :=
      mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
    rw [hρ]; nlinarith
  have b2 : ∀ m : ℤ, heatG t (2 * E * m - (s + s')) ≤ A * wt m := by
    intro m
    refine heatG_le ht hρ0 m ?_
    have hρE : ρ ≤ E := by rw [hρ]; linarith
    rcases le_or_gt m 0 with hm | hm
    · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      rw [abs_of_nonpos hm']
      have h4 : max 1 (-(m : ℝ)) ≤ 1 + -(m : ℝ) :=
        max_le (by linarith) (by linarith)
      have h5 : -(2 * E * m - (s + s')) ≤ |2 * E * m - (s + s')| := neg_le_abs _
      refine le_trans ?_ h5
      have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * ρ)
      have h7 : ρ * -(m : ℝ) ≤ E * -(m : ℝ) := mul_le_mul_of_nonneg_right hρE (by linarith)
      nlinarith
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith), max_eq_right hm']
      refine le_trans ?_ (le_abs_self _)
      have h7 : ρ * ((m : ℝ) - 1) ≤ E * ((m : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hρE (by linarith)
      nlinarith
  have s2 : Summable fun m : ℤ => heatG t (2 * E * m - (s + s')) :=
    Summable.of_nonneg_of_le (fun m => heatG_nonneg _ _) b2 hsum
  have s1' : Summable fun m : ℤ => if m = 0 then 0 else heatG t (2 * E * m - (s - s')) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hsum
    · split_ifs
      · exact le_rfl
      · exact heatG_nonneg _ _
    · split_ifs with h
      · have := wt_nonneg m; positivity
      · exact b1 m h
  have s1 : Summable fun m : ℤ => heatG t (2 * E * m - (s - s')) := by
    refine (summable_congr_cofinite ?_).1 s1'
    have h2 : ∀ᶠ m : ℤ in cofinite, m ≠ 0 := (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
    filter_upwards [h2] with m hm
    simp only [hm, ite_false]
  have e0 : heatG t (2 * E * ((0 : ℤ) : ℝ) - (s - s')) = heatG t (s - s') := by
    rw [Int.cast_zero, mul_zero, zero_sub, heatG_neg]
  rw [heatN, (hasSum_heatN ht hE s s').tsum_eq, s1.tsum_eq_add_tsum_ite 0, e0]
  have c1 : ∑' m : ℤ, (if m = 0 then 0 else heatG t (2 * E * m - (s - s'))) ≤ A * wtSum := by
    rw [wtSum, ← tsum_mul_left]
    refine s1'.tsum_le_tsum (fun m => ?_) hsum
    split_ifs with h
    · have := wt_nonneg m; positivity
    · exact b1 m h
  have c2 : ∑' m : ℤ, heatG t (2 * E * m - (s + s')) ≤ A * wtSum := by
    rw [wtSum, ← tsum_mul_left]
    exact s2.tsum_le_tsum b2 hsum
  have c3 : 0 ≤ ∑' m : ℤ, (if m = 0 then 0 else heatG t (2 * E * m - (s - s'))) :=
    tsum_nonneg fun m => by
      split_ifs
      · exact le_rfl
      · exact heatG_nonneg _ _
  have c4 : 0 ≤ ∑' m : ℤ, heatG t (2 * E * m - (s + s')) := tsum_nonneg fun m => heatG_nonneg _ _
  have e1 : (√(4 * Real.pi * t))⁻¹ * kap t ρ = A * wtSum + A * wtSum := by
    rw [hA, kap]; ring
  rw [e1, abs_le]
  constructor <;> linarith

/-! ### Products over the coordinates -/

/-- The error for the product of three kernels. -/
def heatErr (t ρ : ℝ) : ℝ := 3 * (√(4 * Real.pi * t))⁻¹ ^ 3 * (kap t ρ * (1 + kap t ρ) ^ 2)

theorem heatErr_nonneg {t : ℝ} (ht : 0 < t) (ρ : ℝ) : 0 ≤ heatErr t ρ := by
  have := kap_nonneg ht ρ
  unfold heatErr; positivity

theorem prod_three_sub_le {a b : Fin 3 → ℝ} {g η : ℝ} (hg : 0 ≤ g) (hη : 0 ≤ η)
    (hb : ∀ i, |b i| ≤ g) (hab : ∀ i, |a i - b i| ≤ g * η) :
    |∏ i, a i - ∏ i, b i| ≤ 3 * g ^ 3 * (η * (1 + η) ^ 2) := by
  have ha : ∀ i, |a i| ≤ g * (1 + η) := fun i => by
    have := abs_add_le (a i - b i) (b i)
    rw [sub_add_cancel] at this
    linarith [hab i, hb i]
  have hb' : ∀ i, |b i| ≤ g * (1 + η) := fun i => (hb i).trans (by nlinarith)
  have hM : 0 ≤ g * (1 + η) := by positivity
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have e : a 0 * a 1 * a 2 - b 0 * b 1 * b 2 =
      (a 0 - b 0) * a 1 * a 2 + b 0 * (a 1 - b 1) * a 2 + b 0 * b 1 * (a 2 - b 2) := by ring
  rw [e]
  have h1 : |(a 0 - b 0) * a 1 * a 2| ≤ g * η * (g * (1 + η)) * (g * (1 + η)) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hab 0) (ha 1) (abs_nonneg _) (by positivity)) (ha 2)
      (abs_nonneg _) (by positivity)
  have h2 : |b 0 * (a 1 - b 1) * a 2| ≤ g * (1 + η) * (g * η) * (g * (1 + η)) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hb' 0) (hab 1) (abs_nonneg _) (by positivity)) (ha 2)
      (abs_nonneg _) (by positivity)
  have h3 : |b 0 * b 1 * (a 2 - b 2)| ≤ g * (1 + η) * (g * (1 + η)) * (g * η) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hb' 0) (hb' 1) (abs_nonneg _) (by positivity)) (hab 2)
      (abs_nonneg _) (by positivity)
  refine (abs_add_three _ _ _).trans ((add_le_add_three h1 h2 h3).trans (le_of_eq ?_))
  ring

/-- A multi-index as its first entry and the others. -/
def consE (m : ℕ) : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv fun _ => ℕ

theorem prod_consE {m : ℕ} (g : Fin (m + 1) → ℕ → ℝ) (p : ℕ × (Fin m → ℕ)) :
    ∏ a, g a (consE m p a) = g 0 p.1 * ∏ a : Fin m, g a.succ (p.2 a) := by
  rw [Fin.prod_univ_succ]; rfl

theorem tsum_mul_aux {ι : Type*} (f : ℕ → ℝ) (g : ι → ℝ) (hf : Summable fun n => |f n|)
    (hg : Summable fun x => |g x|) :
    (Summable fun p : ℕ × ι => |f p.1 * g p.2|) ∧
      (∑' n, f n) * ∑' x, g x = ∑' p : ℕ × ι, f p.1 * g p.2 := by
  have hf' : Summable fun n => ‖f n‖ := hf
  have hg' : Summable fun x => ‖g x‖ := hg
  exact ⟨(summable_mul_of_summable_norm hf' hg').abs, tsum_mul_tsum_of_summable_norm hf' hg'⟩

/-- Sums over multi-indices of products are products of sums. -/
theorem hasSum_pi_prod {m : ℕ} : ∀ {g : Fin m → ℕ → ℝ}, (∀ a, Summable fun n => |g a n|) →
    (Summable fun q : Fin m → ℕ => |∏ a, g a (q a)|) ∧
      ∑' q : Fin m → ℕ, ∏ a, g a (q a) = ∏ a, ∑' n, g a n := by
  induction m with
  | zero =>
    intro g _
    refine ⟨(hasSum_unique _).summable, ?_⟩
    rw [tsum_eq_single (default : Fin 0 → ℕ) fun q hq => absurd (Subsingleton.elim q _) hq]
    simp
  | succ m ih =>
    intro g hg
    obtain ⟨h1, h2⟩ := ih (g := fun a => g a.succ) fun a => hg a.succ
    obtain ⟨h3, h4⟩ := tsum_mul_aux (g 0) (fun q : Fin m → ℕ => ∏ a : Fin m, g a.succ (q a))
      (hg 0) h1
    constructor
    · refine (consE m).summable_iff.1 (h3.congr fun p => ?_)
      exact congrArg abs (prod_consE g p).symm
    · rw [Fin.prod_univ_succ, ← h2, h4, ← (consE m).tsum_eq]
      exact tsum_congr (prod_consE g)

theorem summable_exp_nat {t : ℝ} (ht : 0 < t) {E : ℕ} (hE : 0 < E) :
    Summable fun n : ℕ => Real.exp (-(t * (Real.pi * n / E) ^ 2)) := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have h := (hasSum_cos ht hE' 0).summable
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  exact h.comp_injective Nat.cast_injective

theorem abs_cosR_mul_le {E : ℕ} (hE : 0 < E) (n : ℕ) (s s' : ℝ) :
    |cosR E n s * cosR E n s'| ≤ 2 / E := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  rw [abs_mul]
  refine (mul_le_mul (abs_cosR_le E n s) (abs_cosR_le E n s') (abs_nonneg _)
    (by positivity)).trans (le_of_eq ?_)
  have e3 : (√(E : ℝ))⁻¹ * (√(E : ℝ))⁻¹ = (E : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hE'.le]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  calc _ = ((√(E : ℝ))⁻¹ * (√(E : ℝ))⁻¹) * (√2 * √2) := by ring
    _ = _ := by rw [e3, h2]; ring

theorem abs_heatN_term_le {t : ℝ} {E : ℕ} (hE : 0 < E) (n : ℕ) (s s' : ℝ) :
    |Real.exp (-(t * (Real.pi * n / E) ^ 2)) * (cosR E n s * cosR E n s')| ≤
      Real.exp (-(t * (Real.pi * n / E) ^ 2)) * (2 / E) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_cosR_mul_le hE n s s') (Real.exp_pos _).le

theorem summable_heatN_term {t : ℝ} (ht : 0 < t) {E : ℕ} (hE : 0 < E) (s s' : ℝ) :
    Summable fun n : ℕ =>
      |Real.exp (-(t * (Real.pi * n / E) ^ 2)) * (cosR E n s * cosR E n s')| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => abs_heatN_term_le hE n s s')
    ((summable_exp_nat ht hE).mul_right _)

theorem continuous_heatN {t : ℝ} (ht : 0 < t) {E : ℕ} (hE : 0 < E) :
    Continuous fun p : ℝ × ℝ => heatN t E p.1 p.2 := by
  refine continuous_tsum (fun n => ?_) ((summable_exp_nat ht hE).mul_right (2 / (E : ℝ)))
    fun n p => abs_heatN_term_le hE n p.1 p.2
  have h1 := continuous_cosR E n
  exact continuous_const.mul ((h1.comp continuous_fst).mul (h1.comp continuous_snd))

end LandauDrag.Cov
