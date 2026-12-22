-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.StaticSetup

@[expose] public section

/-!
# The multiplier `r / √(r² + 16 π α)`

It is Lipschitz in `α`, a uniform limit of polynomials in `e^{-r²}`, and the limit of the weights
`s τ / √(τ² + 2 t τ)` of the modes on every compact annulus.
-/

noncomputable section

open Filter Topology

namespace LandauDrag.Cov

/-- The multiplier `r / √(r² + 16 π α)`. -/
def str (α r : ℝ) : ℝ := r / √(r ^ 2 + 16 * Real.pi * α)

theorem str_nonneg (α : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ str α r := by unfold str; positivity

theorem str_le_one {α r : ℝ} (hα : 0 < α) : str α r ≤ 1 := by
  have h0 : 0 < 16 * Real.pi * α := by positivity
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem abs_str_le_one {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) : |str α r| ≤ 1 := by
  rw [abs_of_nonneg (str_nonneg α hr)]; exact str_le_one hα

theorem measurable_str (α : ℝ) : Measurable (str α) := by unfold str; fun_prop

theorem sqrt_div_lip {t a b m : ℝ} (ht : 0 ≤ t) (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |t / √(t ^ 2 + a) - t / √(t ^ 2 + b)| ≤ |a - b| / m := by
  have ha0 : 0 < t ^ 2 + a := by have := sq_nonneg t; linarith
  have hb0 : 0 < t ^ 2 + b := by have := sq_nonneg t; linarith
  set p := √(t ^ 2 + a) with hp
  set q := √(t ^ 2 + b) with hq
  have hp0 : 0 < p := Real.sqrt_pos.2 ha0
  have hq0 : 0 < q := Real.sqrt_pos.2 hb0
  have hp2 : p ^ 2 = t ^ 2 + a := Real.sq_sqrt ha0.le
  have hq2 : q ^ 2 = t ^ 2 + b := Real.sq_sqrt hb0.le
  have htp : t ≤ p := Real.le_sqrt_of_sq_le (by linarith)
  have e : t / p - t / q = -(t * (a - b)) / (p * q * (p + q)) := by
    rw [div_sub_div _ _ hp0.ne' hq0.ne', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(t * p * q)) * (hp2 - hq2)
  have h1 : t * m ≤ p * q * (p + q) := by
    calc t * m ≤ p * q ^ 2 := by
          rw [hq2]
          exact mul_le_mul htp (by have := sq_nonneg t; linarith) hm.le hp0.le
      _ ≤ p * q * (p + q) := by nlinarith [mul_pos (mul_pos hp0 hq0) hp0]
  rw [e, abs_div, abs_neg, abs_mul, abs_of_nonneg ht,
    abs_of_pos (by positivity : 0 < p * q * (p + q)), div_le_div_iff₀ (by positivity) hm]
  calc t * |a - b| * m = |a - b| * (t * m) := by ring
    _ ≤ |a - b| * (p * q * (p + q)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem str_lip {α α' α₁ r : ℝ} (h₁ : 0 < α₁) (h : α₁ ≤ α) (h' : α₁ ≤ α') (hr : 0 ≤ r) :
    |str α r - str α' r| ≤ |α - α'| / α₁ := by
  have hπ := Real.pi_pos
  have h1 := sqrt_div_lip (t := r) (a := 16 * Real.pi * α) (b := 16 * Real.pi * α')
    (m := 16 * Real.pi * α₁) hr (by positivity) (mul_le_mul_of_nonneg_left h (by positivity))
    (mul_le_mul_of_nonneg_left h' (by positivity))
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 16 * Real.pi),
    mul_div_mul_left _ _ (by positivity)] at h1
  exact h1

/-! ### Approximation by polynomials in `e^{-r²}` -/

/-- The function `1 / (c - log x)`, zero at `x = 0`. -/
def invLog (c : ℝ) : ℝ → ℝ := Function.update (fun x => (c - Real.log x)⁻¹) 0 0

theorem continuousOn_invLog {c : ℝ} (hc : 0 < c) : ContinuousOn (invLog c) (Set.Icc 0 1) := by
  intro x hx
  by_cases h : x = 0
  · subst h
    refine continuousWithinAt_update_same.2 ?_
    have h1 : Tendsto (fun x => c - Real.log x) (𝓝[>] 0) atTop := by
      simp_rw [sub_eq_add_neg]
      exact tendsto_atTop_add_const_left _ _
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    refine (tendsto_inv_atTop_zero.comp h1).mono_left (nhdsWithin_mono _ fun y hy => ?_)
    exact lt_of_le_of_ne hy.1.1 (Ne.symm hy.2)
  · refine ContinuousAt.continuousWithinAt ((continuousAt_update_of_ne h).2 ?_)
    have h1 : Real.log x ≤ 0 := Real.log_nonpos hx.1 hx.2
    have h2 : c - Real.log x ≠ 0 := by linarith
    exact (continuousAt_const.sub (Real.continuousAt_log h)).inv₀ h2

theorem str_eq_invLog {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    √(1 - 16 * Real.pi * α * invLog (16 * Real.pi * α) (Real.exp (-r ^ 2))) = str α r := by
  have hc : 0 < 16 * Real.pi * α := by positivity
  have h0 : 0 < r ^ 2 + 16 * Real.pi * α := by positivity
  rw [invLog, Function.update_of_ne (Real.exp_pos _).ne', Real.log_exp]
  have e : 1 - 16 * Real.pi * α * (16 * Real.pi * α - -r ^ 2)⁻¹ =
      r ^ 2 / (r ^ 2 + 16 * Real.pi * α) := by
    rw [sub_neg_eq_add, add_comm (16 * Real.pi * α) (r ^ 2)]
    field_simp
    ring
  rw [e, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr, str]

/-- **Uniform approximation by polynomials in `e^{-r²}`.** -/
theorem str_poly {α : ℝ} (hα : 0 < α) {η : ℝ} (hη : 0 < η) :
    ∃ P : Polynomial ℝ, ∀ r, 0 ≤ r → |P.eval (Real.exp (-r ^ 2)) - str α r| ≤ η := by
  have hc : 0 < 16 * Real.pi * α := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun x => √(1 - 16 * Real.pi * α * invLog (16 * Real.pi * α) x))
    ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_invLog hc))).sqrt) η hη
  refine ⟨P, fun r hr => ?_⟩
  have h1 := hP (Real.exp (-r ^ 2)) ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by
    have := sq_nonneg r; linarith)⟩
  rw [str_eq_invLog hα hr] at h1
  exact h1.le

/-! ### The weights of the modes on a compact annulus -/

/-- The weight `s x / √(x² + 2 (s v) x)`. -/
def wgt (s x v : ℝ) : ℝ := s * (x / √(x ^ 2 + 2 * (s * v) * x))

theorem wgt_one {α r : ℝ} (hr : 0 < r) : wgt 1 (r ^ 2) (8 * Real.pi * α) = str α r := by
  have e : (r ^ 2) ^ 2 + 2 * (1 * (8 * Real.pi * α)) * r ^ 2 =
      r ^ 2 * (r ^ 2 + 16 * Real.pi * α) := by ring
  rw [wgt, e, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, one_mul, str, sq r,
    mul_div_mul_left _ _ hr.ne']

theorem wgt_uniform {a A m M η : ℝ} (ha : 0 < a) (hm : 0 < m) (hη : 0 < η) :
    ∃ δ > 0, ∀ s x v x₀ v₀ : ℝ, a ≤ x₀ → x₀ ≤ A → m ≤ v₀ → v₀ ≤ M → |s - 1| ≤ δ → |x - x₀| ≤ δ →
      |v - v₀| ≤ δ → |wgt s x v - wgt 1 x₀ v₀| ≤ η := by
  set K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (1 / 2) 2 ×ˢ (Set.Icc (a / 2) (A + 1) ×ˢ Set.Icc (m / 2) (M + 1)) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ => wgt p.1 p.2.1 p.2.2) K := by
    unfold wgt
    refine continuousOn_fst.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, h3, -⟩ := hp
    have h1' : 0 < p.1 := by linarith
    have h2' : 0 < p.2.1 := by linarith
    have h3' : 0 < p.2.2 := by linarith
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hcont) η hη
  refine ⟨min (δ / 2) (min (1 / 2) (min (a / 2) (m / 2))), by positivity,
    fun s x v x₀ v₀ hx₁ hx₂ hv₁ hv₂ hs hx hv => ?_⟩
  have g1 : ∀ {d : ℝ}, |d| ≤ min (δ / 2) (min (1 / 2) (min (a / 2) (m / 2))) →
      |d| < δ ∧ -(1 / 2) ≤ d ∧ d ≤ 1 / 2 ∧ -(a / 2) ≤ d ∧ -(m / 2) ≤ d := fun {d} hd => by
    have h1 := hd.trans (min_le_left _ _)
    have h2 := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h3 := hd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h4 := hd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨by linarith, (abs_le.1 h2).1, (abs_le.1 h2).2, (abs_le.1 h3).1, (abs_le.1 h4).1⟩
  obtain ⟨s1, s2, s3, -, -⟩ := g1 hs
  obtain ⟨x1, -, x3, x4, -⟩ := g1 hx
  obtain ⟨v1, -, v3, -, v5⟩ := g1 hv
  have hp : (s, x, v) ∈ K := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩
  have hp₀ : ((1 : ℝ), x₀, v₀) ∈ K := ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩
  have h5 := h _ hp _ hp₀ (by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt s1 (max_lt x1 v1))
  rw [Real.dist_eq] at h5
  exact h5.le

end LandauDrag.Cov
