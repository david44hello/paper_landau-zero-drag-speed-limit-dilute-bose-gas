-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.ChainRule
public import LandauDrag.Unique

@[expose] public section

/-!
# Quotients of vectors of the form domain

For `|v| ≤ C |u|` the function `|v|² / |u|² · u` of two vectors of the form domain is again in
the form domain. This is done with the smooth functions
`T_ε(u, v) = |v|² / (ε² + |u|² + ε |v|²) · u` and dominated convergence. No positivity of the
ground function beyond `Ω ≥ 0` is used, so the argument also covers the hard core.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace LandauDrag

/-- The denominator `ε² + |u|² + ε |v|²`. -/
def coneDen (ε : ℝ) (p : ℂ × ℂ) : ℝ := ε ^ 2 + ‖p.1‖ ^ 2 + ε * ‖p.2‖ ^ 2

/-- The function `T_ε(u, v) = |v|² / (ε² + |u|² + ε |v|²) · u`. -/
def coneT (ε : ℝ) (p : ℂ × ℂ) : ℂ := ((‖p.2‖ ^ 2 / coneDen ε p : ℝ) : ℂ) * p.1

theorem coneDen_pos {ε : ℝ} (hε : 0 < ε) (p : ℂ × ℂ) : 0 < coneDen ε p := by
  unfold coneDen; positivity

theorem coneT_zero (ε : ℝ) : coneT ε 0 = 0 := by simp [coneT]

theorem contDiff_coneT {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (coneT ε) := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => ‖p.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
  have h2 : ContDiff ℝ ∞ (coneDen ε) :=
    (contDiff_const.add (contDiff_fst.norm_sq ℝ)).add (contDiff_const.mul h1)
  exact (Complex.ofRealCLM.contDiff.comp (h1.div h2 fun p => (coneDen_pos hε p).ne')).mul
    contDiff_fst

/-- The coefficient of `u` in the derivative of `T_ε`. -/
def coneCoef (ε : ℝ) (p q : ℂ × ℂ) : ℝ :=
  (2 * ⟪p.2, q.2⟫_ℝ * coneDen ε p -
    ‖p.2‖ ^ 2 * (2 * ⟪p.1, q.1⟫_ℝ + ε * (2 * ⟪p.2, q.2⟫_ℝ))) / coneDen ε p ^ 2

theorem fderiv_coneT {ε : ℝ} (hε : 0 < ε) (p q : ℂ × ℂ) :
    fderiv ℝ (coneT ε) p q =
      (coneCoef ε p q : ℂ) * p.1 + ((‖p.2‖ ^ 2 / coneDen ε p : ℝ) : ℂ) * q.1 := by
  have hu : HasDerivAt (fun t : ℝ => p.1 + t • q.1) q.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q.1).const_add p.1
  have hv : HasDerivAt (fun t : ℝ => p.2 + t • q.2) q.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q.2).const_add p.2
  have hU := hu.norm_sq
  have hV := hv.norm_sq
  simp only [zero_smul, add_zero] at hU hV
  have hA : HasDerivAt (fun t : ℝ => coneDen ε (p + t • q))
      (2 * ⟪p.1, q.1⟫_ℝ + ε * (2 * ⟪p.2, q.2⟫_ℝ)) 0 :=
    (hU.const_add (ε ^ 2)).add (hV.const_mul ε)
  have h0 : p + (0 : ℝ) • q = p := by simp
  have hq : HasDerivAt (fun t : ℝ => ‖p.2 + t • q.2‖ ^ 2 / coneDen ε (p + t • q))
      (coneCoef ε p q) 0 := by
    have h := hV.div hA (coneDen_pos hε _).ne'
    simp only [zero_smul, add_zero] at h
    exact h
  have hT : HasDerivAt (fun t : ℝ => coneT ε (p + t • q))
      ((coneCoef ε p q : ℂ) * p.1 + ((‖p.2‖ ^ 2 / coneDen ε p : ℝ) : ℂ) * q.1) 0 := by
    have h := hq.ofReal_comp.mul hu
    simp only [zero_smul, add_zero] at h
    exact h
  have hline : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
  have hF : HasFDerivAt (coneT ε) (fderiv ℝ (coneT ε) p) (p + (0 : ℝ) • q) := by
    rw [h0]
    exact ((contDiff_coneT hε).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp : HasDerivAt (coneT ε ∘ fun t : ℝ => p + t • q) (fderiv ℝ (coneT ε) p q) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := coneT ε) (f := fun t : ℝ => p + t • q) (0 : ℝ) hF hline
  exact hcomp.unique hT

/-- A bound for the derivative of `T_ε` at a point, from four bounds on the point. -/
theorem fderiv_coneT_le {ε : ℝ} (hε : 0 < ε) {p : ℂ × ℂ} {c₀ c₁ c₂ c₃ : ℝ}
    (h0 : ‖p.2‖ ^ 2 ≤ c₀ * coneDen ε p) (h1 : ‖p.2‖ * ‖p.1‖ ≤ c₁ * coneDen ε p)
    (h2 : ‖p.2‖ ^ 2 * ‖p.1‖ ^ 2 ≤ c₂ * coneDen ε p ^ 2)
    (h3 : ε * (‖p.2‖ ^ 3 * ‖p.1‖) ≤ c₃ * coneDen ε p ^ 2) (q : ℂ × ℂ) :
    ‖fderiv ℝ (coneT ε) p q‖ ≤ (2 * c₁ + 2 * c₂ + 2 * c₃ + c₀) * (‖q.1‖ + ‖q.2‖) := by
  have hA := coneDen_pos hε p
  set A := coneDen ε p with hAdef
  have c0 : 0 ≤ c₀ := by
    by_contra hc; push Not at hc; nlinarith [sq_nonneg ‖p.2‖, mul_neg_of_neg_of_pos hc hA]
  have c1 : 0 ≤ c₁ := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (norm_nonneg p.2) (norm_nonneg p.1), mul_neg_of_neg_of_pos hc hA]
  have c2 : 0 ≤ c₂ := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sq_nonneg ‖p.2‖) (sq_nonneg ‖p.1‖),
      mul_neg_of_neg_of_pos hc (pow_pos hA 2)]
  have c3 : 0 ≤ c₃ := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hε.le (mul_nonneg (pow_nonneg (norm_nonneg p.2) 3) (norm_nonneg p.1)),
      mul_neg_of_neg_of_pos hc (pow_pos hA 2)]
  have i1 := abs_real_inner_le_norm p.1 q.1
  have i2 := abs_real_inner_le_norm p.2 q.2
  have n1 := norm_nonneg p.1
  have n2 := norm_nonneg p.2
  have m1 := norm_nonneg q.1
  have m2 := norm_nonneg q.2
  rw [fderiv_coneT hε]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) hA.le)]
  have hr : ‖p.2‖ ^ 2 / A ≤ c₀ := (div_le_iff₀ hA).2 h0
  have hcoef : |coneCoef ε p q| * ‖p.1‖ ≤
      2 * c₁ * ‖q.2‖ + 2 * c₂ * ‖q.1‖ + 2 * c₃ * ‖q.2‖ := by
    rw [coneCoef, ← hAdef, abs_div, abs_of_pos (pow_pos hA 2), div_mul_eq_mul_div,
      div_le_iff₀ (pow_pos hA 2)]
    have hnum : |2 * ⟪p.2, q.2⟫_ℝ * A -
        ‖p.2‖ ^ 2 * (2 * ⟪p.1, q.1⟫_ℝ + ε * (2 * ⟪p.2, q.2⟫_ℝ))| ≤
        2 * (‖p.2‖ * ‖q.2‖) * A +
          ‖p.2‖ ^ 2 * (2 * (‖p.1‖ * ‖q.1‖) + ε * (2 * (‖p.2‖ * ‖q.2‖))) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_two, abs_of_pos hA]; gcongr
      · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖p.2‖)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (sq_nonneg _)
        · rw [abs_mul, abs_two]; gcongr
        · rw [abs_mul, abs_mul, abs_two, abs_of_pos hε]; gcongr
    calc _ ≤ (2 * (‖p.2‖ * ‖q.2‖) * A +
          ‖p.2‖ ^ 2 * (2 * (‖p.1‖ * ‖q.1‖) + ε * (2 * (‖p.2‖ * ‖q.2‖)))) * ‖p.1‖ := by gcongr
      _ = 2 * ‖q.2‖ * A * (‖p.2‖ * ‖p.1‖) + 2 * ‖q.1‖ * (‖p.2‖ ^ 2 * ‖p.1‖ ^ 2) +
          2 * ‖q.2‖ * (ε * (‖p.2‖ ^ 3 * ‖p.1‖)) := by ring
      _ ≤ 2 * ‖q.2‖ * A * (c₁ * A) + 2 * ‖q.1‖ * (c₂ * A ^ 2) + 2 * ‖q.2‖ * (c₃ * A ^ 2) := by
          gcongr
      _ = _ := by ring
  have hlast : ‖p.2‖ ^ 2 / A * ‖q.1‖ ≤ c₀ * ‖q.1‖ := by gcongr
  nlinarith [mul_nonneg c0 m2, mul_nonneg c1 m1, mul_nonneg c2 m2, mul_nonneg c3 m1]

/-- For fixed `ε` the derivative of `T_ε` is bounded. -/
theorem fderiv_coneT_global {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M, ∀ p, ‖fderiv ℝ (coneT ε) p‖ ≤ M := by
  refine ⟨2 * (7 * ε⁻¹), fun p => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_⟩
  have hA := coneDen_pos hε p
  have hinv : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
  have hi : 0 < ε⁻¹ := inv_pos.2 hε
  have hU : ‖p.1‖ ^ 2 ≤ coneDen ε p := by
    unfold coneDen; nlinarith [mul_nonneg hε.le (sq_nonneg ‖p.2‖)]
  have hV : ε * ‖p.2‖ ^ 2 ≤ coneDen ε p := by
    unfold coneDen; nlinarith [sq_nonneg ‖p.1‖]
  have hV' : ‖p.2‖ ^ 2 ≤ ε⁻¹ * coneDen ε p := by
    calc ‖p.2‖ ^ 2 = ε⁻¹ * (ε * ‖p.2‖ ^ 2) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ _ := by gcongr
  have hUV : ‖p.2‖ * ‖p.1‖ ≤ ε⁻¹ * coneDen ε p := by
    have h1 : ‖p.1‖ ^ 2 ≤ ε⁻¹ * coneDen ε p :=
      hU.trans (le_mul_of_one_le_left hA.le ((one_le_inv₀ hε).2 hε1))
    nlinarith [sq_nonneg (‖p.2‖ - ‖p.1‖)]
  have h := fderiv_coneT_le hε (c₀ := ε⁻¹) (c₁ := ε⁻¹) (c₂ := ε⁻¹) (c₃ := ε⁻¹) hV' hUV
    (by calc ‖p.2‖ ^ 2 * ‖p.1‖ ^ 2 ≤ (ε⁻¹ * coneDen ε p) * coneDen ε p := by gcongr
          _ = _ := by ring)
    (by calc ε * (‖p.2‖ ^ 3 * ‖p.1‖) = (ε * ‖p.2‖ ^ 2) * (‖p.2‖ * ‖p.1‖) := by ring
          _ ≤ coneDen ε p * (ε⁻¹ * coneDen ε p) := by gcongr
          _ = _ := by ring) q
  have hq : ‖q.1‖ + ‖q.2‖ ≤ 2 * ‖q‖ := by
    linarith [norm_fst_le q, norm_snd_le q]
  calc _ ≤ _ := h
    _ ≤ (2 * ε⁻¹ + 2 * ε⁻¹ + 2 * ε⁻¹ + ε⁻¹) * (2 * ‖q‖) := by gcongr
    _ = _ := by ring

/-- On the cone `|v| ≤ C |u|` the derivative is bounded uniformly in `ε`. -/
theorem fderiv_coneT_cone {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {C : ℝ} (hC : 0 ≤ C) {p : ℂ × ℂ}
    (hp : ‖p.2‖ ≤ C * ‖p.1‖) (q : ℂ × ℂ) :
    ‖fderiv ℝ (coneT ε) p q‖ ≤ (2 * C + 3 * C ^ 2 + 2 * C ^ 3) * (‖q.1‖ + ‖q.2‖) := by
  have hA := coneDen_pos hε p
  have n1 := norm_nonneg p.1
  have n2 := norm_nonneg p.2
  have hU : ‖p.1‖ ^ 2 ≤ coneDen ε p := by
    unfold coneDen; nlinarith [mul_nonneg hε.le (sq_nonneg ‖p.2‖)]
  have hV2 : ‖p.2‖ ^ 2 ≤ C ^ 2 * ‖p.1‖ ^ 2 := by
    rw [← mul_pow]; gcongr
  have hV3 : ‖p.2‖ ^ 3 ≤ C ^ 3 * ‖p.1‖ ^ 3 := by
    rw [← mul_pow]; gcongr
  have h := fderiv_coneT_le hε (c₀ := C ^ 2) (c₁ := C) (c₂ := C ^ 2) (c₃ := C ^ 3)
    (hV2.trans (by gcongr))
    (by calc ‖p.2‖ * ‖p.1‖ ≤ C * ‖p.1‖ * ‖p.1‖ := by gcongr
          _ = C * ‖p.1‖ ^ 2 := by ring
          _ ≤ _ := by gcongr)
    (by calc ‖p.2‖ ^ 2 * ‖p.1‖ ^ 2 ≤ C ^ 2 * ‖p.1‖ ^ 2 * ‖p.1‖ ^ 2 := by gcongr
          _ = C ^ 2 * (‖p.1‖ ^ 2) ^ 2 := by ring
          _ ≤ _ := by gcongr)
    (by calc ε * (‖p.2‖ ^ 3 * ‖p.1‖) ≤ 1 * (C ^ 3 * ‖p.1‖ ^ 3 * ‖p.1‖) := by gcongr
          _ = C ^ 3 * (‖p.1‖ ^ 2) ^ 2 := by ring
          _ ≤ _ := by gcongr) q
  calc _ ≤ _ := h
    _ = _ := by ring

theorem coneT_cone {ε : ℝ} (hε : 0 < ε) {C : ℝ} {p : ℂ × ℂ}
    (hp : ‖p.2‖ ≤ C * ‖p.1‖) : ‖coneT ε p‖ ≤ C ^ 2 * ‖p.1‖ := by
  have hA := coneDen_pos hε p
  have hU : ‖p.1‖ ^ 2 ≤ coneDen ε p := by
    unfold coneDen; nlinarith [mul_nonneg hε.le (sq_nonneg ‖p.2‖)]
  rw [coneT, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hA.le)]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hA).2 ?_) (norm_nonneg _)
  calc ‖p.2‖ ^ 2 ≤ (C * ‖p.1‖) ^ 2 := by gcongr
    _ = C ^ 2 * ‖p.1‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- The limit of `T_ε` on the cone. -/
def coneLim (p : ℂ × ℂ) : ℂ := ((‖p.2‖ ^ 2 / ‖p.1‖ ^ 2 : ℝ) : ℂ) * p.1

/-- The limit of the derivative of `T_ε` on the cone. -/
def coneLimD (p q : ℂ × ℂ) : ℂ :=
  (((2 * ⟪p.2, q.2⟫_ℝ * ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 * (2 * ⟪p.1, q.1⟫_ℝ)) / (‖p.1‖ ^ 2) ^ 2 : ℝ) : ℂ) *
    p.1 + ((‖p.2‖ ^ 2 / ‖p.1‖ ^ 2 : ℝ) : ℂ) * q.1

theorem tendsto_coneDen (p : ℂ × ℂ) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => coneDen (e n) p) atTop (𝓝 (‖p.1‖ ^ 2)) := by
  have := ((he.pow 2).add_const (‖p.1‖ ^ 2)).add (he.mul_const (‖p.2‖ ^ 2))
  simpa [coneDen] using this

theorem tendsto_coneT {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (p : ℂ × ℂ) :
    Tendsto (fun n => coneT (e n) p) atTop (𝓝 (coneLim p)) := by
  by_cases hu : p.1 = 0
  · simp only [coneT, coneLim, hu, mul_zero]; exact tendsto_const_nhds
  · have hne : ‖p.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.div (tendsto_coneDen p he) hne)).mul_const _

theorem tendsto_fderiv_coneT {e : ℕ → ℝ} (hpos : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    {C : ℝ} {p : ℂ × ℂ} (hp : ‖p.2‖ ≤ C * ‖p.1‖) (q : ℂ × ℂ) :
    Tendsto (fun n => fderiv ℝ (coneT (e n)) p q) atTop (𝓝 (coneLimD p q)) := by
  simp_rw [fderiv_coneT (hpos _)]
  by_cases hu : p.1 = 0
  · have hv : p.2 = 0 := by
      rw [hu, norm_zero, mul_zero] at hp
      exact norm_le_zero_iff.1 hp
    simp only [coneCoef, coneLimD, hu, hv]; simp
  · have hne : ‖p.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
    have hA := tendsto_coneDen p he
    have h1 : Tendsto (fun n => coneCoef (e n) p q) atTop
        (𝓝 ((2 * ⟪p.2, q.2⟫_ℝ * ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 * (2 * ⟪p.1, q.1⟫_ℝ)) /
          (‖p.1‖ ^ 2) ^ 2)) := by
      refine Tendsto.div ((hA.const_mul _).sub (Tendsto.const_mul _ ?_)) (hA.pow 2)
        (pow_ne_zero 2 hne)
      simpa using (he.mul_const (2 * ⟪p.2, q.2⟫_ℝ)).const_add (2 * ⟪p.1, q.1⟫_ℝ)
    exact (((Complex.continuous_ofReal.tendsto _).comp h1).mul_const _).add
      (((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.div hA hne)).mul_const _)

end LandauDrag
