-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.StaticSector

@[expose] public section

/-!
# The characteristic function in one sector

The pointwise bound of the previous file is integrated over the coherent parameter.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

namespace Sector

open LinearAux
open FieldProof (Below vec)

/-- The side of the boxes is large when `D` is large. -/
theorem exists_side {c u R : ℝ} (hc : 0 < c) (hu : 0 < u) :
    ∃ D₁ : ℝ, ∀ D ≥ D₁, ∀ E : ℕ, c * D ^ u ≤ E → 1 ≤ D ∧ 0 < E ∧ R < √(E : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Cov.eventually_long R)
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 (Cov.eventually_side hc hu N₀)
  refine ⟨max 1 D₁, fun D hD E hE => ⟨(le_max_left _ _).trans hD, ?_⟩⟩
  exact hN₀ E (hD₁ D ((le_max_right _ _).trans hD) E hE)

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

theorem innerF_self {M : ℕ} {Ψ : Family L} (h : Below M Ψ) :
    innerF Ψ Ψ = ((normF Ψ ^ 2 : ℝ) : ℂ) := by
  rw [← FieldProof.inner_vec h h, FieldProof.normF_eq h, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The scalar product as an integral over the coherent parameter, with the Gaussian value taken
off. -/
theorem enorm_inner_sub_le {u : Lp ℂ 2 (volume : Measure (Torus L))} (hu : ‖u‖ = 1)
    {ξ ζ : H (L := L) N} (hξ : IsBosonic volume ξ) (hζ : IsBosonic volume ζ) (e : ℝ) :
    ‖⟪ξ, ζ⟫_ℂ - ((e * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ₑ ≤
      ∫⁻ z, ‖innerF (coherent u z ξ) (coherent u z ζ) -
        ((e * normF (coherent u z ξ) ^ 2 : ℝ) : ℂ)‖ₑ ∂gw := by
  obtain ⟨h1, h2⟩ := integral_coherent_inner hu hξ hζ
  obtain ⟨h3, h4⟩ := integral_coherent_inner hu hξ hξ
  have h5 : ⟪ξ, ζ⟫_ℂ - ((e * ‖ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ z : ℂ, (Real.pi⁻¹ : ℂ) * (innerF (coherent u z ξ) (coherent u z ζ) -
        ((e * normF (coherent u z ξ) ^ 2 : ℝ) : ℂ)) := by
    have h6 : ((e * ‖ξ‖ ^ 2 : ℝ) : ℂ) = (e : ℂ) * ⟪ξ, ξ⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [h6, ← h2, ← h4, ← integral_const_mul, ← integral_sub (h1.const_mul _)
      ((h3.const_mul _).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [innerF_self (below_coherent u z ξ)]
    push_cast
    ring
  rw [h5]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  rw [lintegral_gw]
  refine lintegral_congr fun z => ?_
  rw [enorm_mul]
  congr 1
  rw [← ofReal_norm, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 Real.pi_pos)]

/-- The remainder of the linearisation in one sector, for all times. -/
theorem rho_sector {R B : ℝ} (hR : 0 < R) (hB : 0 < B) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (D : ℝ) (E k n N : ℕ) (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ)
      (y : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (ξ : H (L := L) N) (s : ℝ),
      1 ≤ D → 0 < E → R < √E → L = E * k → (∀ b, β b < k) → y ∈ centres E β → TestBound R B f →
      (n : ℝ) ≤ 6 * D * E ^ 3 → IsBosonic volume ξ → HasCount E β n ξ → s ∈ Set.Icc (0 : ℝ) 1 →
        ∫⁻ z, normSqF (rho D E β (shift f y) z (boxExp D (shift f y) s ξ)) ∂gw ≤
          ENNReal.ofReal (C' * (D * (n / (D * E ^ 3) - 1) ^ 2 * ‖ξ‖ ^ 2 +
            ‖ξ + nPlus E β N ξ‖ ^ 2 / D)) := by
  obtain ⟨C₁, h1⟩ := linearise hR hB
  obtain ⟨C₂, h2⟩ := nPlus_boxExp hR hB
  refine ⟨|C₁| * (1 + C₂ ^ 2), by positivity, ?_⟩
  intro D E k n N L _ β y f ξ s hD hE hRE hL hβ hy hf hn hξ hc hs
  have hg : IsTest (shift f y) := isTest_shift hf.1 y
  have h3 := h1 D E k n N L inferInstance β y f (boxExp D (shift f y) s ξ) hD hE hRE hL hβ hy hf hn
    (isBosonic_boxExp D hg s hξ) (hasCount_boxExp D hg s hc)
  have h4 := h2 D E k n N L inferInstance β y f ξ s hD hE hRE hL hβ hy hf hn hξ hc hs
  rw [norm_boxExp D hg] at h3
  rw [lintegral_gw]
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hD0 : 0 < D := by linarith
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  rw [mul_pow] at h5
  set q := ‖ξ + nPlus E β N ξ‖ ^ 2
  set q' := ‖boxExp D (shift f y) s ξ + nPlus E β N (boxExp D (shift f y) s ξ)‖ ^ 2
  set A := D * ((n : ℝ) / (D * E ^ 3) - 1) ^ 2 * ‖ξ‖ ^ 2
  have hA : 0 ≤ A := by positivity
  have hq : 0 ≤ q := sq_nonneg _
  have hq' : 0 ≤ q' := sq_nonneg _
  have h6 : q' / D ≤ C₂ ^ 2 * (q / D) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h5 hD0.le
  have h7 : 0 ≤ q / D := div_nonneg hq hD0.le
  calc C₁ * (A + q' / D) ≤ |C₁| * (A + q' / D) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg hA (div_nonneg hq' hD0.le))
    _ ≤ |C₁| * ((1 + C₂ ^ 2) * (A + q / D)) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith [mul_nonneg (sq_nonneg C₂) hA]
    _ = _ := by ring

theorem lintegral_spread (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) (ξ : H (L := L) N) :
    ∫⁻ z : ℂ, ENNReal.ofReal ((‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
        normSqF (coherent (mode E β 0) z ξ) ∂gw =
      ∫⁻ z : ℂ, ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
        normSqF (coherent (mode E β 0) z ξ) := by
  rw [lintegral_gw]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le), mul_assoc]

theorem measurableSet_low (n : ℕ) : MeasurableSet {z : ℂ | ‖z‖ ^ 2 ≤ 2 * n} :=
  measurableSet_le (by fun_prop) measurable_const

theorem middle_pos {D : ℝ} {E n : ℕ} (hS : 0 < D * (E : ℝ) ^ 3) (hn : n ∈ middle D E) :
    0 < n ∧ (n : ℝ) ≤ 6 * D * E ^ 3 := by
  refine ⟨?_, hn.2⟩
  have h : (0 : ℝ) < n := lt_of_lt_of_le (by linarith) hn.1
  exact_mod_cast h

theorem lintegral_comb5 {f₁ f₂ f₃ f₄ f₅ : ℂ → ℝ≥0∞} (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (h₃ : Measurable f₃) (h₄ : Measurable f₄) (k₁ k₂ k₃ k₄ k₅ : ℝ) :
    ∫⁻ z, (ENNReal.ofReal k₁ * f₁ z + ENNReal.ofReal k₂ * f₂ z + ENNReal.ofReal k₃ * f₃ z +
        ENNReal.ofReal k₄ * f₄ z + ENNReal.ofReal k₅ * f₅ z) ∂gw =
      ENNReal.ofReal k₁ * ∫⁻ z, f₁ z ∂gw + ENNReal.ofReal k₂ * ∫⁻ z, f₂ z ∂gw +
        ENNReal.ofReal k₃ * ∫⁻ z, f₃ z ∂gw + ENNReal.ofReal k₄ * ∫⁻ z, f₄ z ∂gw +
        ENNReal.ofReal k₅ * ∫⁻ z, f₅ z ∂gw := by
  have m₁ : Measurable fun z => ENNReal.ofReal k₁ * f₁ z := h₁.const_mul _
  have m₂ : Measurable fun z => ENNReal.ofReal k₁ * f₁ z + ENNReal.ofReal k₂ * f₂ z :=
    m₁.add (h₂.const_mul _)
  have m₃ : Measurable fun z => ENNReal.ofReal k₁ * f₁ z + ENNReal.ofReal k₂ * f₂ z +
      ENNReal.ofReal k₃ * f₃ z := m₂.add (h₃.const_mul _)
  have m₄ : Measurable fun z => ENNReal.ofReal k₁ * f₁ z + ENNReal.ofReal k₂ * f₂ z +
      ENNReal.ofReal k₃ * f₃ z + ENNReal.ofReal k₄ * f₄ z := m₃.add (h₄.const_mul _)
  rw [lintegral_add_left m₄, lintegral_add_left m₃, lintegral_add_left m₂, lintegral_add_left m₁]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem lintegral_comb6 {f₁ f₂ f₃ f₄ f₅ f₆ : ℂ → ℝ≥0∞} (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (h₃ : Measurable f₃) (h₄ : Measurable f₄) (h₅ : Measurable f₅) (k₁ k₂ k₃ k₄ k₅ k₆ : ℝ) :
    ∫⁻ z, (ENNReal.ofReal k₁ * f₁ z + ENNReal.ofReal k₂ * f₂ z + ENNReal.ofReal k₃ * f₃ z +
        ENNReal.ofReal k₄ * f₄ z + ENNReal.ofReal k₅ * f₅ z + ENNReal.ofReal k₆ * f₆ z) ∂gw =
      ENNReal.ofReal k₁ * ∫⁻ z, f₁ z ∂gw + ENNReal.ofReal k₂ * ∫⁻ z, f₂ z ∂gw +
        ENNReal.ofReal k₃ * ∫⁻ z, f₃ z ∂gw + ENNReal.ofReal k₄ * ∫⁻ z, f₄ z ∂gw +
        ENNReal.ofReal k₅ * ∫⁻ z, f₅ z ∂gw + ENNReal.ofReal k₆ * ∫⁻ z, f₆ z ∂gw := by
  have m₅ : Measurable fun z => ENNReal.ofReal k₁ * f₁ z + ENNReal.ofReal k₂ * f₂ z +
      ENNReal.ofReal k₃ * f₃ z + ENNReal.ofReal k₄ * f₄ z + ENNReal.ofReal k₅ * f₅ z :=
    (((((h₁.const_mul _).add (h₂.const_mul _)).add (h₃.const_mul _)).add (h₄.const_mul _)).add
      (h₅.const_mul _))
  rw [lintegral_add_left m₅, lintegral_comb5 h₁ h₂ h₃ h₄,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The characteristic function of the box field in one sector. -/
theorem char_sector {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ K D₁ : ℝ, 0 ≤ K ∧ ∀ (D r a : ℝ) (E k n N : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ) (y : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ)
      (ξ : H (L := L) N),
      D₁ ≤ D → BoxScales u c C α₁ α₂ D E r a X τ → L = E * k → (∀ b, β b < k) →
      y ∈ centres E β → TestBound R B f → n ∈ middle D E → IsBosonic volume ξ →
      HasCount E β n ξ →
        ‖⟪ξ, boxExp D (shift f y) 1 ξ⟫_ℂ -
            ((Real.exp (-(cov (D * a) f / 2)) * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ₑ ≤
          ENNReal.ofReal (ε * ‖ξ‖ ^ 2) +
            ENNReal.ofReal K * secErr X τ D E β (shift f y) n ξ := by
  have hη : 0 < ε / 4 := by positivity
  obtain ⟨C₁, hC₁, h1⟩ := rho_sector hR hB
  obtain ⟨C₂, D₂, h2⟩ := split_facts (α₂ := α₂) hc hC hu hu' hα hR hB
  obtain ⟨D₃, δ, hδ, h3⟩ := boxVar_limit (α₂ := α₂) hc hC hu hu' hα hR hB hη
  obtain ⟨C₄, h4⟩ := cov_facts (α₂ := α₂) hR hB hα
  obtain ⟨D₅, h5⟩ := exists_side (R := R) hc hu
  set η := ε / 4 with hηdef
  have hη' : 0 < η⁻¹ := inv_pos.2 hη
  set k₁ := δ⁻¹ ^ 2 + 2 * (η⁻¹ + 1)
  set k₂ := 8 * (η⁻¹ + 1)
  have hk₁ : 0 ≤ k₁ := by positivity
  have hk₂ : 0 ≤ k₂ := by positivity
  have hk₃ : 0 ≤ η⁻¹ * C₁ := by positivity
  refine ⟨k₁ + k₂ + η⁻¹ + η⁻¹ * C₁, max D₂ (max D₃ D₅), by positivity, ?_⟩
  intro D r a E k n N X τ L _ β y f ξ hD hX hL hβ hy hf hn hξ hcount
  have hD2 : D₂ ≤ D := (le_max_left _ _).trans hD
  have hD3 : D₃ ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans hD
  have hD5 : D₅ ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans hD
  obtain ⟨hD1, hE, hRE⟩ := h5 D hD5 E hX.side_lower
  have hD0 : 0 < D := by linarith
  have hE1 : (0 : ℝ) < E := by exact_mod_cast hE
  have hS : 0 < D * (E : ℝ) ^ 3 := by positivity
  have hg : IsTest (shift f y) := isTest_shift hf.1 y
  have hmode : ‖mode (L := L) E β 0‖ = 1 := norm_mode hE hL hβ
  obtain ⟨hn0, hn6⟩ := middle_pos hS hn
  have hwin : D * a ∈ Set.Icc α₁ α₂ := ⟨hX.alpha_lower, hX.alpha_upper⟩
  have hV : 0 ≤ cov (D * a) f := (h4 f hf (D * a) hwin (D * a) hwin).1
  have hz12 : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 2 * n → ‖z‖ ^ 2 ≤ 12 * D * E ^ 3 := fun z hz => by linarith
  have hsplit := fun z (hz : ‖z‖ ^ 2 ≤ 2 * n) =>
    h2 D r a E k X τ z L inferInstance β y f hD2 hX (hz12 z hz) hL hβ hy hf
  have hpt := fun z => char_point (X := X) (τ := τ) hmode hg hS hV hη hδ
    (fun z hz => (hsplit z hz).1) (fun z hz => (hsplit z hz).2.1)
    (fun z hz => (hsplit z hz).2.2.1)
    (fun z hz => h3 D r a E k X τ z L inferInstance β y f hD3 hX hz hL hβ hy hf) hξ z
  have hW : IsBosonic volume (boxExp D (shift f y) 1 ξ) := isBosonic_boxExp D hg 1 hξ
  refine (enorm_inner_sub_le hmode hξ hW _).trans ((lintegral_mono hpt).trans ?_)
  have m1 : Measurable fun z => normSqF (coherent (mode (L := L) E β 0) z ξ) :=
    measurable_normSqF (continuous_coherent _ ξ)
  have m2 : Measurable fun z =>
      normSqF (coherent (mode (L := L) E β 0) z (boxExp D (shift f y) 1 ξ)) :=
    measurable_normSqF (continuous_coherent _ _)
  have m3 : Measurable fun z : ℂ => ENNReal.ofReal ((‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
      normSqF (coherent (mode (L := L) E β 0) z ξ) :=
    Measurable.mul (Measurable.ennreal_ofReal (by fun_prop)) m1
  have m5 : Measurable fun z => ∫⁻ s in Set.Ioc (0 : ℝ) 1,
      normSqF (rho D E β (shift f y) z (boxExp D (shift f y) s ξ)) :=
    (measurable_rho_joint D E β hg ξ).lintegral_prod_right'
  rw [lintegral_comb6 m1 m2 m3 m1 m5, lintegral_indicator (measurableSet_low n),
    lintegral_gw_set, lintegral_coherent hmode hξ, lintegral_coherent hmode hW,
    norm_boxExp D hg, lintegral_spread]
  have hT5 : ∫⁻ z, (∫⁻ s in Set.Ioc (0 : ℝ) 1,
      normSqF (rho D E β (shift f y) z (boxExp D (shift f y) s ξ))) ∂gw ≤ _ :=
    lintegral_rho_time D E β hg ξ fun s hs =>
      h1 D E k n N L inferInstance β y f ξ s hD1 hE hRE hL hβ hy hf hn6 hξ hcount ⟨hs.1.le, hs.2⟩
  rw [secErr]
  set Co := ∫⁻ z : ℂ, ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
      normSqF (coherent (mode (L := L) E β 0) z ξ)
  set An := ∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * n}, ENNReal.ofReal Real.pi⁻¹ *
      normSqF (boxAnn X τ D E β (shift f y) z (coherent (mode (L := L) E β 0) z ξ))
  set T5 := ∫⁻ z, (∫⁻ s in Set.Ioc (0 : ℝ) 1,
      normSqF (rho D E β (shift f y) z (boxExp D (shift f y) s ξ))) ∂gw
  set b2 := ((n : ℝ) / (D * E ^ 3) - 1) ^ 2
  have hb2 : 0 ≤ b2 := sq_nonneg _
  set q := ‖ξ + nPlus E β N ξ‖ ^ 2 / D
  have hq : 0 ≤ q := by positivity
  set R0 := D * b2 * ‖ξ‖ ^ 2 + q
  have hbp : 0 ≤ b2 * ‖ξ‖ ^ 2 := by positivity
  have hbp' : b2 * ‖ξ‖ ^ 2 ≤ R0 := by
    have : b2 * ‖ξ‖ ^ 2 ≤ D * (b2 * ‖ξ‖ ^ 2) := le_mul_of_one_le_left hbp hD1
    change _ ≤ D * b2 * ‖ξ‖ ^ 2 + q
    linarith
  have hR0 : 0 ≤ R0 := hbp.trans hbp'
  set K := k₁ + k₂ + η⁻¹ + η⁻¹ * C₁
  have e1 : ENNReal.ofReal (3 * η) * ENNReal.ofReal (‖ξ‖ ^ 2) +
      ENNReal.ofReal η * ENNReal.ofReal (‖ξ‖ ^ 2) = ENNReal.ofReal (ε * ‖ξ‖ ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hη.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [hηdef]
    ring
  have e2 : ENNReal.ofReal (k₂ * b2) * ENNReal.ofReal (‖ξ‖ ^ 2) + ENNReal.ofReal η⁻¹ * T5 ≤
      ENNReal.ofReal K * ENNReal.ofReal R0 := by
    have e3 : ENNReal.ofReal η⁻¹ * T5 ≤ ENNReal.ofReal (η⁻¹ * (C₁ * R0)) := by
      rw [ENNReal.ofReal_mul hη'.le]
      exact mul_le_mul_right hT5 _
    refine (add_le_add le_rfl e3).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e4 : k₂ * (b2 * ‖ξ‖ ^ 2) ≤ k₂ * R0 := mul_le_mul_of_nonneg_left hbp' hk₂
    have e5 : 0 ≤ (k₁ + η⁻¹) * R0 := by positivity
    change _ ≤ (k₁ + k₂ + η⁻¹ + η⁻¹ * C₁) * R0
    linarith
  have e6 : ENNReal.ofReal k₁ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (by
    change k₁ ≤ k₁ + k₂ + η⁻¹ + η⁻¹ * C₁
    linarith)
  have e7 : ENNReal.ofReal η⁻¹ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (by
    change η⁻¹ ≤ k₁ + k₂ + η⁻¹ + η⁻¹ * C₁
    linarith)
  calc _ = (ENNReal.ofReal (3 * η) * ENNReal.ofReal (‖ξ‖ ^ 2) +
        ENNReal.ofReal η * ENNReal.ofReal (‖ξ‖ ^ 2)) + (ENNReal.ofReal k₁ * Co +
          ENNReal.ofReal η⁻¹ * An + (ENNReal.ofReal (k₂ * b2) * ENNReal.ofReal (‖ξ‖ ^ 2) +
            ENNReal.ofReal η⁻¹ * T5)) := by ring
    _ ≤ ENNReal.ofReal (ε * ‖ξ‖ ^ 2) + (ENNReal.ofReal K * Co + ENNReal.ofReal K * An +
          ENNReal.ofReal K * ENNReal.ofReal R0) := by
        rw [e1]
        exact add_le_add le_rfl (add_le_add (add_le_add (mul_le_mul_left e6 _)
          (mul_le_mul_left e7 _)) e2)
    _ = _ := by ring

end Sector

end LandauDrag
