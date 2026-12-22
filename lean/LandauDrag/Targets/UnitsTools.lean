-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Gases
public import LandauDrag.Targets.GroundSpace
public import LandauDrag.Targets.Covariance
public import LandauDrag.Targets.StaticLimits

@[expose] public section

/-!
# Tools for the change of units

Section 1.4 of the paper: the rounding of the torus to a multiple of the box length, the constants
of the box estimates, the count tail from the exponential moment bound, and the law of the density
field after a dilation.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace LandauDrag

namespace Aux

/-! ### Scales -/

theorem nested_bounds {bu bw D u w : ℝ} (hbu : 0 < bu) (hbw : 0 < bw) (hD : 1 ≤ D) (hw : 0 < w)
    (hwu : w ≤ u) :
    bu * D ^ u ≤ nestedLength bu bw D u w ∧
      (nestedLength bu bw D u w : ℝ) ≤ (bu + bw + 1) * D ^ u := by
  have hD0 : 0 < D := by linarith
  have h1 : 0 < D ^ u := Real.rpow_pos_of_pos hD0 _
  have h2 : 0 < D ^ w := Real.rpow_pos_of_pos hD0 _
  have h3 : D ^ w ≤ D ^ u := Real.rpow_le_rpow_of_exponent_le hD hwu
  have h4 : 1 ≤ D ^ u := Real.one_le_rpow hD (hw.le.trans hwu)
  have hR : 0 < ⌈bw * D ^ w⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hR1 : ((⌈bw * D ^ w⌉₊ : ℕ) : ℝ) < bw * D ^ w + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [nestedLength, Nat.cast_mul]
  set R : ℕ := ⌈bw * D ^ w⌉₊
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have h5 : (R : ℝ) * (bu * D ^ u / R) = bu * D ^ u := mul_div_cancel₀ _ hR0.ne'
  constructor
  · calc bu * D ^ u = R * (bu * D ^ u / R) := h5.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hR0.le
  · have h6 : ((⌈bu * D ^ u / R⌉₊ : ℕ) : ℝ) ≤ bu * D ^ u / R + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    calc (R : ℝ) * ⌈bu * D ^ u / R⌉₊ ≤ R * (bu * D ^ u / R + 1) :=
          mul_le_mul_of_nonneg_left h6 hR0.le
      _ = bu * D ^ u + R := by rw [mul_add, h5, mul_one]
      _ ≤ bu * D ^ u + (bw * D ^ w + 1) := by linarith
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h3 hbw.le]

theorem rpow_near {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hu' : u ≤ 1)
    (h : x ≤ 2 * y) : x ^ u ≤ 2 * y ^ u := by
  calc x ^ u ≤ (2 * y) ^ u := Real.rpow_le_rpow hx.le h hu.le
    _ = 2 ^ u * y ^ u := Real.mul_rpow zero_le_two hy.le
    _ ≤ 2 ^ (1 : ℝ) * y ^ u := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le one_le_two hu') (Real.rpow_nonneg hy.le _)
    _ = 2 * y ^ u := by rw [Real.rpow_one]

theorem near (ρ s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ' s' : ℝ, |ρ' - ρ| < δ → |s' - s| < δ →
      |ρ' * s' ^ 3 - ρ * s ^ 3| < ε ∧ |ρ' * s' ^ 2 - ρ * s ^ 2| < ε := by
  have h1 : Continuous fun p : ℝ × ℝ => p.1 * p.2 ^ 3 := by fun_prop
  have h2 : Continuous fun p : ℝ × ℝ => p.1 * p.2 ^ 2 := by fun_prop
  obtain ⟨δ₁, hδ₁, h3⟩ := Metric.continuous_iff.1 h1 (ρ, s) ε hε
  obtain ⟨δ₂, hδ₂, h4⟩ := Metric.continuous_iff.1 h2 (ρ, s) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ρ' s' h5 h6 => ?_⟩
  have h7 : dist (ρ', s') (ρ, s) < min δ₁ δ₂ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt h5 h6
  have h8 := h3 (ρ', s') (h7.trans_le (min_le_left _ _))
  have h9 := h4 (ρ', s') (h7.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h8 h9
  exact ⟨h8, h9⟩

/-- The torus side is close to a multiple of the box length, for a length unit close to `σ₀`. -/
theorem round_side {σ₀ δ : ℝ} (hσ : 0 < σ₀) {E : ℕ} (hE : 0 < E) (hδ : 0 < δ) (K₀ : ℕ) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∃ k : ℕ, 0 < k ∧ K₀ ≤ E * k ∧ 0 < L / ((E * k : ℕ) : ℝ) ∧
      k * |L / ((E * k : ℕ) : ℝ) / σ₀ - 1| ≤ 1 / 2 ∧ |L / ((E * k : ℕ) : ℝ) - σ₀| < δ := by
  have hE0 : (0 : ℝ) < E := Nat.cast_pos.2 hE
  have hT : (0 : ℝ) < K₀ + 1 + σ₀ / δ := by positivity
  refine ⟨σ₀ * E * (K₀ + 1 + σ₀ / δ), by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  set t := L / (σ₀ * E) with ht
  have ht1 : (K₀ : ℝ) + 1 + σ₀ / δ ≤ t := by
    rw [ht, le_div_iff₀ (by positivity)]
    linarith
  have ht0 : 0 < t := by linarith
  have h1 : ((⌊t + 1 / 2⌋₊ : ℕ) : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by positivity)
  have h2 : t + 1 / 2 < (⌊t + 1 / 2⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  set k : ℕ := ⌊t + 1 / 2⌋₊
  have hsd : 0 < σ₀ / δ := by positivity
  have hk1 : (K₀ : ℝ) + σ₀ / δ < k := by linarith
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) < k := by linarith
  have hk : 0 < k := Nat.cast_pos.1 hk0
  have h3 : L = t * (σ₀ * E) := by rw [ht, div_mul_cancel₀ _ (by positivity)]
  have h4 : L / ((E * k : ℕ) : ℝ) = σ₀ * (t / k) := by
    rw [h3, Nat.cast_mul]
    field_simp
  have h5 : |t - k| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have h6 : t / k - 1 = (t - k) / k := by field_simp
  refine ⟨k, hk, ?_, ?_, ?_, ?_⟩
  · have h7 : K₀ < k := by
      have : (K₀ : ℝ) < k := by linarith
      exact_mod_cast this
    exact h7.le.trans (Nat.le_mul_of_pos_left k hE)
  · rw [h4]
    positivity
  · rw [h4, mul_div_cancel_left₀ _ hσ.ne', h6, abs_div, abs_of_pos hk0, mul_div_cancel₀ _ hk0.ne']
    exact h5
  · have h8 : σ₀ * (t / k) - σ₀ = σ₀ * ((t - k) / k) := by rw [← h6]; ring
    rw [h4, h8, abs_mul, abs_div, abs_of_pos hσ, abs_of_pos hk0, ← mul_div_assoc,
      div_lt_iff₀ hk0]
    have h9 : σ₀ < δ * k := by
      have : σ₀ / δ < k := by linarith
      rw [div_lt_iff₀ hδ] at this
      linarith
    nlinarith [abs_nonneg (t - k)]

/-- The torus of the box estimates for a gas with density near `ρ`. -/
theorem choose_torus {ρ σ₀ : ℝ} (hσ₀ : 0 < σ₀) {E : ℕ} (hE : 0 < E) {ε : ℝ}
    (hε : 0 < ε) (K₀ : ℕ) :
    ∃ δ > 0, ∃ L₀ : ℝ, ∀ (N : ℕ) (L : ℝ), L₀ ≤ L → |N / L ^ 3 - ρ| < δ →
      ∃ (k : ℕ) (σ : ℝ), 0 < k ∧ K₀ ≤ E * k ∧ 0 < σ ∧ L = σ * ((E * k : ℕ) : ℝ) ∧
        k * |σ / σ₀ - 1| ≤ 1 / 2 ∧ |σ - σ₀| < ε ∧
        |N / ((E * k : ℕ) : ℝ) ^ 3 - ρ * σ₀ ^ 3| < ε ∧
        |N / ((E * k : ℕ) : ℝ) ^ 3 * σ⁻¹ - ρ * σ₀ ^ 2| < ε := by
  obtain ⟨δ, hδ, h1⟩ := near ρ σ₀ hε
  obtain ⟨L₀, -, h2⟩ := round_side hσ₀ hE (lt_min hδ hε) K₀
  refine ⟨δ, hδ, L₀, fun N L hL hN => ?_⟩
  obtain ⟨k, hk, hK, hσ, hk', hs⟩ := h2 L hL
  have hEk : (0 : ℝ) < ((E * k : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos hE hk)
  obtain ⟨h3, h4⟩ := h1 (N / L ^ 3) (L / ((E * k : ℕ) : ℝ)) hN (hs.trans_le (min_le_left _ _))
  refine ⟨k, L / ((E * k : ℕ) : ℝ), hk, hK, hσ, (div_mul_cancel₀ _ hEk.ne').symm, hk',
    hs.trans_le (min_le_right _ _), ?_, ?_⟩
  all_goals set S := ((E * k : ℕ) : ℝ)
  all_goals have hL0 : 0 < L := (div_pos_iff_of_pos_right hEk).1 hσ
  · have h5 : (N : ℝ) / S ^ 3 = N / L ^ 3 * (L / S) ^ 3 := by field_simp
    rw [h5]
    exact h3
  · have h5 : (N : ℝ) / S ^ 3 * (L / S)⁻¹ = N / L ^ 3 * (L / S) ^ 2 := by field_simp
    rw [h5]
    exact h4

/-! ### Constants -/

theorem admissible_mono {X : BoxChoice} {c c' C C' D r a : ℝ} {E : ℕ}
    (h : X.Admissible c C D E r a) (hc : c' ≤ c) (hC : C ≤ C') (hD : 0 < D) (ha : 0 ≤ a) :
    X.Admissible c' C' D E r a where
  J_lower := (mul_le_mul_of_nonneg_right hc (by positivity)).trans h.J_lower
  J_upper := h.J_upper.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  M_pos := h.M_pos
  M_lower := (mul_le_mul_of_nonneg_right hc (by positivity)).trans h.M_lower
  M_upper := h.M_upper.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  squares := h.squares
  f_one := h.f_one
  f_zero := h.f_zero
  f_lip s t := (h.f_lip s t).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hC (Nat.cast_nonneg _)) (abs_nonneg _))
  h_lip s t := (h.h_lip s t).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hC (Nat.cast_nonneg _)) (abs_nonneg _))
  g_integrable := h.g_integrable
  g_nonneg := h.g_nonneg
  g_radial := h.g_radial
  g_support := h.g_support
  g_mass := h.g_mass.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC ha)
    (by positivity))

theorem displays_mono {X : BoxChoice} {τ : (Fin 3 → ℕ) → ℝ} {C C' D : ℝ} {E k : ℕ} {L : ℝ}
    [Fact (0 < L)] {N : ℕ} {Φ : H (L := L) N} (h : PaperBoxDisplays X τ C D E k Φ) (hC : C ≤ C')
    (hD : 0 < D) : PaperBoxDisplays X τ C' D E k Φ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → C * x * y ≤ C' * x * y := fun hx hy =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hx) hy
  exact ⟨h1.trans (ENNReal.ofReal_le_ofReal (h5 (inv_nonneg.2 hD.le) (by positivity))),
    h2.trans (ENNReal.ofReal_le_ofReal (h5 (by positivity) (by positivity))),
    h3.trans (ENNReal.ofReal_le_ofReal (h5 (by positivity) (by positivity))),
    h4.trans (ENNReal.ofReal_le_ofReal (h5 (by positivity) (by positivity)))⟩

theorem scales_mk {u c C α₁ α₂ D₀ D r a c₁ C₁ bu bw w A : ℝ} {E : ℕ} {X : BoxChoice}
    {τ : (Fin 3 → ℕ) → ℝ} (hE : E = nestedLength bu bw D₀ u w) (hbu : 0 < bu) (hbw : 0 < bw)
    (hw : 0 < w) (hwu : w ≤ u) (hu : u ≤ 1) (hD₀ : 1 ≤ D₀) (hD : |D - D₀| < D₀ / 2)
    (hadm : X.Admissible c₁ C₁ D E r a) (ha : 0 ≤ a) (hr : D * r ≤ A) (hα₁ : α₁ ≤ D * a)
    (hα₂ : D * a ≤ α₂) (hc : c ≤ c₁) (hc2 : c ≤ bu / 2) (hc3 : c ≤ 1 / 4) (hC : C₁ ≤ C)
    (hC2 : 2 * (bu + bw + 1) ≤ C) (hC3 : A ≤ C)
    (hτ : ∀ q, (q ≠ 0 → 1 / 4 * freq E q ^ 2 ≤ τ q) ∧ τ q ≤ freq E q ^ 2 ∧
      (freq E q ≤ X.J / E → freq E q ^ 2 - 2 / E ^ 2 ≤ τ q)) :
    BoxScales u c C α₁ α₂ D E r a X τ := by
  have h0 : 0 < D₀ := by linarith
  obtain ⟨h1, h2⟩ := abs_lt.1 hD
  have hDpos : 0 < D := by linarith
  obtain ⟨h3, h4⟩ := nested_bounds hbu hbw hD₀ hw hwu
  rw [← hE] at h3 h4
  have hu0 : 0 < u := hw.trans_le hwu
  have h5 : D ^ u ≤ 2 * D₀ ^ u := rpow_near hDpos h0 hu0 hu (by linarith)
  have h6 : D₀ ^ u ≤ 2 * D ^ u := rpow_near h0 hDpos hu0 hu (by linarith)
  have h7 : 0 < D ^ u := Real.rpow_pos_of_pos hDpos _
  have hC4 : 2 ≤ C := by linarith
  refine ⟨hDpos, ?_, ?_, ?_, hα₁, hα₂, admissible_mono hadm hc hC hDpos ha, ?_, fun q => (hτ q).2.1,
    ?_⟩
  · calc c * D ^ u ≤ bu / 2 * D ^ u := mul_le_mul_of_nonneg_right hc2 h7.le
      _ ≤ bu / 2 * (2 * D₀ ^ u) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = bu * D₀ ^ u := by ring
      _ ≤ E := h3
  · calc (E : ℝ) ≤ (bu + bw + 1) * D₀ ^ u := h4
      _ ≤ (bu + bw + 1) * (2 * D ^ u) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 2 * (bu + bw + 1) * D ^ u := by ring
      _ ≤ C * D ^ u := mul_le_mul_of_nonneg_right hC2 h7.le
  · rw [le_div_iff₀ hDpos]
    linarith
  · intro q hq
    exact (mul_le_mul_of_nonneg_right hc3 (sq_nonneg _)).trans ((hτ q).1 hq)
  · intro q _ hlow
    have h8 : 2 / (E : ℝ) ^ 2 ≤ C / (E : ℝ) ^ 2 := div_le_div_of_nonneg_right hC4 (sq_nonneg _)
    linarith [(hτ q).2.2 hlow]

/-- The length unit of the hard spheres for the limiting density `ρ`. -/
theorem hard_unit {α₀ ρ a M : ℝ} (hα₀ : 0 < α₀) (hρ : 0 < ρ) (ha : 0 < a) (hM : 0 < M)
    (h : ρ < α₀ / (a * (M * a / α₀) ^ 2)) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ρ * σ₀ ^ 2 * a = α₀ ∧ M ≤ ρ * σ₀ ^ 3 := by
  have hσ₀ : 0 < √(α₀ / (ρ * a)) := Real.sqrt_pos.2 (by positivity)
  have hσ₀2 : √(α₀ / (ρ * a)) ^ 2 = α₀ / (ρ * a) := Real.sq_sqrt (by positivity)
  set σ₀ := √(α₀ / (ρ * a))
  have hρσ : ρ * σ₀ ^ 2 * a = α₀ := by
    rw [hσ₀2]
    field_simp
  refine ⟨σ₀, hσ₀, hρσ, ?_⟩
  have h1 : M * a / α₀ ≤ σ₀ := by
    refine (abs_le_of_sq_le_sq' ?_ hσ₀.le).2
    rw [hσ₀2, le_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have h2 : ρ * σ₀ ^ 3 * a = α₀ * σ₀ := by rw [← hρσ]; ring
  rw [div_le_iff₀ hα₀] at h1
  have h3 : M * a ≤ ρ * σ₀ ^ 3 * a := by rw [h2]; linarith
  exact le_of_mul_le_mul_right h3 ha

/-- The length unit of the bounded potential for the limiting density `ρ`. -/
theorem soft_unit {B₀ ρ M : ℝ} (hB₀ : 0 < B₀) (hρ : 0 < ρ) (hM : 0 < M)
    (h : ρ < (B₀ ^ 3 / M) ^ 2) :
    0 < ρ ^ (-(1 / 2) : ℝ) ∧ ρ * (B₀ * ρ ^ (-(1 / 2) : ℝ)) ^ 3 = B₀ ^ 3 * ρ ^ (-(1 / 2) : ℝ) ∧
      ρ * (B₀ * ρ ^ (-(1 / 2) : ℝ)) ^ 2 = B₀ ^ 2 ∧ M ≤ B₀ ^ 3 * ρ ^ (-(1 / 2) : ℝ) := by
  have hs0 : 0 < ρ ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hρ _
  have hs2 : ρ * (ρ ^ (-(1 / 2) : ℝ)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le,
      show (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      mul_inv_cancel₀ hρ.ne']
  set s := ρ ^ (-(1 / 2) : ℝ)
  refine ⟨hs0, by linear_combination B₀ ^ 3 * s * hs2, by linear_combination B₀ ^ 2 * hs2, ?_⟩
  have h1 : M / B₀ ^ 3 ≤ s := by
    refine (abs_le_of_sq_le_sq' ?_ hs0.le).2
    have h2 : s ^ 2 = ρ⁻¹ := (inv_eq_of_mul_eq_one_right hs2).symm
    rw [h2, div_pow, le_inv_comm₀ (by positivity) hρ, inv_div, ← div_pow]
    exact h.le
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

/-- The band ratio is at least three for long boxes. -/
theorem three_le_band {c₁ J : ℝ} {E : ℕ} (hc₁ : 0 < c₁) (hE : ⌈3 / c₁⌉₊ + 1 ≤ E)
    (hJ : c₁ * (E : ℝ) ^ 100 ≤ J) : 3 ≤ J := by
  refine le_trans ?_ hJ
  have h1 : (3 / c₁ : ℝ) ≤ E := by
    refine (Nat.le_ceil _).trans ?_
    have : ⌈3 / c₁⌉₊ ≤ E := by omega
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ E := by
    have : 1 ≤ E := by omega
    exact_mod_cast this
  rw [div_le_iff₀ hc₁] at h1
  calc (3 : ℝ) ≤ c₁ * E := by linarith
    _ ≤ c₁ * (E : ℝ) ^ 100 := mul_le_mul_of_nonneg_left (le_self_pow₀ h2 (by norm_num)) hc₁.le

/-! ### The count tail for hard spheres -/

theorem norm_coe_le {K : ℝ} (hK : 0 < K) (t : ℝ) : ‖(t : AddCircle K)‖ ≤ |t| := by
  rw [AddCircle.norm_eq]
  have h1 := round_le (K⁻¹ * t) 0
  rw [Int.cast_zero, sub_zero] at h1
  have h2 : t - round (K⁻¹ * t) * K = K * (K⁻¹ * t - round (K⁻¹ * t)) := by
    field_simp
  have h3 : |t| = K * |K⁻¹ * t| := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hK), ← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
  rw [h2, abs_mul, abs_of_pos hK, h3]
  exact mul_le_mul_of_nonneg_left h1 hK.le

theorem torusDist_site_le {K : ℝ} [hK : Fact (0 < K)] {q : Fin 3 → ℕ} {x : Torus K}
    (hx : x ∈ cell K 1 q) : torusDist x (site K fun b => (q b : ℤ)) ≤ 1 := by
  have h1 : ∀ b, ‖x b - site K (fun b => (q b : ℤ)) b‖ ≤ 1 / 2 := by
    intro b
    have h2 : x b - site K (fun b => (q b : ℤ)) b = ((rep (x b) - q b : ℝ) : AddCircle K) := by
      rw [AddCircle.coe_sub, site, Int.cast_natCast]
      congr 1
      exact (AddCircle.coe_equivIco (p := K) (a := -(1 / 2))).symm
    rw [h2]
    refine (norm_coe_le hK.out _).trans ?_
    obtain ⟨h3, h4⟩ := hx b
    rw [abs_le]
    constructor <;> linarith
  rw [torusDist, eucl]
  refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
  rw [one_pow]
  calc ∑ b, ‖x b - site K (fun b => (q b : ℤ)) b‖ ^ 2 ≤ ∑ _b : Fin 3, (1 / 2 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (h1 b) 2
    _ ≤ 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num

theorem third_le_exp : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by norm_num))

/-- The number of particles in a cell and the moment function of the cell. -/
theorem count_le_moment {K : ℝ} [Fact (0 < K)] {N : ℕ} (q : Fin 3 → ℕ) (x : Config K N) :
    (countIn (cell K 1 q) x : ℝ) / 3 ≤
      ∑ i, Real.exp (-torusDist (x i) (site K fun b => (q b : ℤ))) := by
  rw [countIn, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : x i ∈ cell K 1 q
  · rw [Set.indicator_of_mem h, Nat.cast_one]
    exact third_le_exp.trans (Real.exp_le_exp.2 (neg_le_neg (torusDist_site_le h)))
  · rw [Set.indicator_of_notMem h, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

theorem tail_of_moment {K : ℝ} [Fact (0 < K)] {N : ℕ} {Φ : H (L := K) N} {C₂ D : ℝ}
    (h : ∀ v : Fin 3 → ℤ,
      configMean (fun x => Real.exp (1 * ∑ i, Real.exp (-torusDist (x i) (site K v)))) Φ ≤
        ENNReal.ofReal (Real.exp (C₂ * 1 * D))) (q : Fin 3 → ℕ) {b : ℝ} (hb : 6 * C₂ * D ≤ b) :
    configMean ({x | b ≤ countIn (cell K 1 q) x}.indicator fun _ => 1) Φ ≤
      ENNReal.ofReal (Real.exp (-(1 / 6 * b))) := by
  have h1 : configMean ({x | b ≤ countIn (cell K 1 q) x}.indicator fun _ => 1) Φ ≤
      ENNReal.ofReal (Real.exp (-(b / 3))) * configMean (fun x => Real.exp (1 * ∑ i,
        Real.exp (-torusDist (x i) (site K fun b => (q b : ℤ))))) Φ := by
    rw [configMean, configMean, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    by_cases hx : b ≤ countIn (cell K 1 q) x
    · rw [Set.indicator_of_mem (show x ∈ {x | b ≤ countIn (cell K 1 q) x} from hx)]
      refine Real.one_le_exp ?_
      linarith [count_le_moment q x]
    · rw [Set.indicator_of_notMem (show x ∉ {x | b ≤ countIn (cell K 1 q) x} from hx)]
      exact (Real.exp_pos _).le
  refine h1.trans ((mul_le_mul_right (h _) _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  linarith

/-! ### The law of the density field after a dilation -/

theorem rescale_comp (I : Interaction) {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) :
    (I.rescale ℓ).rescale s = I.rescale (ℓ * s) := by
  cases I with
  | hardCore r =>
    simp only [Interaction.rescale]
    rw [div_div]
  | potential u =>
    simp only [Interaction.rescale]
    congr 1
    funext x
    simp only [scaled, smul_smul]
    ring

theorem isTest_dilate {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (c : ℝ) {s : ℝ} (hs : 0 < s) :
    IsTest fun x => c * f (s • x) :=
  ⟨contDiff_const.mul (hf.1.comp (contDiff_const_smul s)), (hf.2.comp_smul hs.ne').mul_left⟩

/-- The vector of the box estimates: the dilated ground vector, made nonnegative. The density field
has the same law in it. -/
theorem exists_aux_vector {I : Interaction} {a : ℝ} (ha : 0 < a) {N : ℕ} {L K D : ℝ}
    {hK : Fact (0 < K)} {J : Interaction} {Ω : H (L := K) N}
    (hx : IsGasPoint I a N L ⟨K, hK, N, J, D, Ω⟩) {L' σ : ℝ} [Fact (0 < L')] (hσ : 0 < σ)
    (hL : L = σ * L')
    (hmod : ∀ Φ : H (L := L') N, IsGround (I.rescale σ) Φ → ∃ Ψ : H (L := L') N,
      IsPositiveGround (I.rescale σ) Ψ ∧
        ∀ᵐ y ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus L')), ‖Φ y‖ = ‖Ψ y‖) :
    ∃ Φ : H (L := L') N, IsPositiveGround (I.rescale σ) Φ ∧ ∀ f, IsTest f →
      groundMean ⟨K, hK, N, J, D, Ω⟩ (fun y => Complex.exp (field D f y * Complex.I)) =
        ⟪Φ, weyl (N / L' ^ 3) (fun v => (N / L' ^ 3 * (a / σ)) ^ (3 / 4 : ℝ) *
          f (√(N / L' ^ 3 * (a / σ)) • v)) Φ⟫_ℂ ∧
      groundMean ⟨K, hK, N, J, D, Ω⟩ (fun y => (field D f y ^ 2 : ℝ)) =
        (‖fieldOp (N / L' ^ 3) (fun v => (N / L' ^ 3 * (a / σ)) ^ (3 / 4 : ℝ) *
          f (√(N / L' ^ 3 * (a / σ)) • v)) Φ‖ ^ 2 : ℝ) := by
  obtain ⟨h1, -, h3, h4, h5⟩ := hx
  dsimp only at h1 h3 h4 h5
  have hK0 : 0 < K := hK.out
  rw [h1] at hK0
  obtain ⟨hρ, hL0⟩ := GasFacts.density_pos ha hK0
  have hℓ := GasFacts.healing_pos hρ ha
  have hℓ2 := GasFacts.healing_sq hρ ha
  have hL' : 0 < L' := Fact.out
  set ρ : ℝ := N / L ^ 3 with hρdef
  set ℓ := healing ρ a
  have hs : 0 < σ / ℓ := div_pos hσ hℓ
  have hKs : K = σ / ℓ * L' := by rw [h1, hL]; ring
  obtain ⟨U, hU1, -, -, hU4⟩ := exists_dilation hs hKs J N
  have hJ : J.rescale (σ / ℓ) = I.rescale σ := by
    rw [h3, rescale_comp I hℓ hs, mul_div_cancel₀ _ hℓ.ne']
  obtain ⟨Ψ, hΨ, hmod'⟩ := hmod (U Ω) (by rw [← hJ]; exact (hU1 Ω).1 h5)
  have hD' : D * (σ / ℓ) ^ 3 = N / L' ^ 3 := by
    rw [h4, hρdef, hL]
    field_simp
  have hs2 : (N : ℝ) / L' ^ 3 * (a / σ) = (σ / ℓ) ^ 2 := by
    have h6 : (N : ℝ) / L' ^ 3 = ρ * σ ^ 3 := by
      rw [hρdef, hL]
      field_simp
    rw [h6, div_pow, eq_div_iff (by positivity)]
    have h7 : ρ * σ ^ 3 * (a / σ) = σ ^ 2 * (ρ * a) := by field_simp
    rw [h7]
    linear_combination σ ^ 2 * hℓ2
  have hs3 : ((σ / ℓ) ^ 2) ^ (3 / 4 : ℝ) = (σ / ℓ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  refine ⟨Ψ, hΨ, fun f hf => ?_⟩
  rw [hs2, Real.sqrt_sq hs.le, hs3]
  set s := σ / ℓ
  have hg : IsTest fun v => s ^ (3 / 2 : ℝ) * f (s • v) := isTest_dilate hf _ hs
  have key : ∀ G : ℝ → ℂ, groundMean ⟨K, hK, N, J, D, Ω⟩ (fun y => G (field D f y)) =
      ∫ y, G (field (N / L' ^ 3) (fun v => s ^ (3 / 2 : ℝ) * f (s • v)) y) * (‖Ψ y‖ ^ 2 : ℝ)
        ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus L')) := by
    intro G
    refine (hU4 Ω fun y => G (field D f y)).trans ?_
    refine integral_congr_ae ?_
    filter_upwards [hmod'] with y hy
    rw [field_stretch hs hKs D hf y, hD', hy]
  constructor
  · rw [StaticProof.mean_exp _ hg Ψ]
    exact key fun t => Complex.exp (t * Complex.I)
  · rw [StaticProof.mean_sq _ hg Ψ]
    exact key fun t => ((t ^ 2 : ℝ) : ℂ)

end Aux

end LandauDrag
