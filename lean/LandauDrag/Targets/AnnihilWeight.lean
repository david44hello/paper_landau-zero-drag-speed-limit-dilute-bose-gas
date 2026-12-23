-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.StaticSetup
public import LandauDrag.Targets.FockAlgebra

@[expose] public section

/-!
# The weights of the averaged annihilation estimate

The algebra of one Bogoliubov mode in terms of the ratio `ρ = τ / D_p`, and the size of the
Fourier transform of the scattering weight `g` at the scales of a box.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Annih

/-! ### One mode -/

theorem quasi_sq {τ t : ℝ} (hτ : 0 < τ) (h : 0 < τ + 2 * t) :
    quasiEnergy τ t ^ 2 = τ * (τ + 2 * t) := by
  have h1 : 0 < τ * (τ + 2 * t) := mul_pos hτ h
  rw [quasiEnergy, Real.sq_sqrt (by nlinarith)]
  ring

theorem quasi_pos {τ t : ℝ} (hτ : 0 < τ) (h : 0 < τ + 2 * t) : 0 < quasiEnergy τ t := by
  have h1 : 0 < τ * (τ + 2 * t) := mul_pos hτ h
  exact Real.sqrt_pos.2 (by nlinarith)

/-- The coefficient `β` in terms of the ratio `ρ = τ / D_p`. -/
theorem bogCoeff_eq {τ t : ℝ} (hτ : 0 < τ) (h : 0 < τ + 2 * t) :
    bogCoeff τ t = (1 - τ / quasiEnergy τ t) / (1 + τ / quasiEnergy τ t) := by
  have hD := quasi_pos hτ h
  have hs := quasi_sq hτ h
  set d := quasiEnergy τ t with hd
  have hdt : d + τ ≠ 0 := by positivity
  have h2 : (1 - τ / d) / (1 + τ / d) = (d - τ) / (d + τ) := by
    field_simp
  rw [h2, bogCoeff, ← hd]
  by_cases ht : t = 0
  · subst ht
    have h3 : d = τ := by
      have h4 : (d - τ) * (d + τ) = 0 := by nlinarith
      have h5 := (mul_eq_zero.1 h4).resolve_right hdt
      linarith
    rw [h3]; simp
  · rw [div_eq_div_iff ht hdt]
    nlinarith

theorem ratio_pos {τ t : ℝ} (hτ : 0 < τ) (h : 0 < τ + 2 * t) : 0 < τ / quasiEnergy τ t :=
  div_pos hτ (quasi_pos hτ h)

theorem sqrt_one_sub_bog {τ t : ℝ} (hτ : 0 < τ) (h : 0 < τ + 2 * t) :
    √(1 - bogCoeff τ t ^ 2) =
      2 * √(τ / quasiEnergy τ t) / (1 + τ / quasiEnergy τ t) := by
  have hρ := ratio_pos hτ h
  rw [bogCoeff_eq hτ h]
  set ρ := τ / quasiEnergy τ t
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  have h1 : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ.le
  field_simp
  nlinarith

/-- The weight of a mode: `√(s ρ) / √(1 - β²) = √s (1 + ρ) / 2`. -/
theorem weight_eq {τ t s : ℝ} (hτ : 0 < τ) (h : 0 < τ + 2 * t) (hs : 0 ≤ s) :
    √(s * (τ / quasiEnergy τ t)) * (√(1 - bogCoeff τ t ^ 2))⁻¹ =
      √s * (1 + τ / quasiEnergy τ t) / 2 := by
  have hρ := ratio_pos hτ h
  rw [sqrt_one_sub_bog hτ h, Real.sqrt_mul hs]
  set ρ := τ / quasiEnergy τ t
  have h1 : √ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  field_simp

/-- The weight times `β`: `√s (1 - ρ) / 2`. -/
theorem weight_mul_bog {τ t s : ℝ} (hτ : 0 < τ) (h : 0 < τ + 2 * t) (hs : 0 ≤ s) :
    √(s * (τ / quasiEnergy τ t)) * (√(1 - bogCoeff τ t ^ 2))⁻¹ * bogCoeff τ t =
      √s * (1 - τ / quasiEnergy τ t) / 2 := by
  have hρ := ratio_pos hτ h
  rw [weight_eq hτ h hs, bogCoeff_eq hτ h]
  set ρ := τ / quasiEnergy τ t
  field_simp

/-! ### The scales -/

theorem eucl_nonneg (x : Fin 3 → ℝ) : 0 ≤ eucl x := Real.sqrt_nonneg _

theorem eucl_sq (x : Fin 3 → ℝ) : eucl x ^ 2 = ∑ a, x a ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem freq_nonneg (E : ℕ) (q : Fin 3 → ℕ) : 0 ≤ freq E q := eucl_nonneg _

theorem freq_pos {E : ℕ} (hE : 0 < E) {q : Fin 3 → ℕ} (hq : q ≠ 0) : 0 < freq E q := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hq
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have ha' : (0 : ℝ) < q a := by exact_mod_cast Nat.pos_of_ne_zero ha
  refine Real.sqrt_pos.2 (Finset.sum_pos' (fun b _ => sq_nonneg _) ⟨a, Finset.mem_univ a, ?_⟩)
  positivity

/-- At large density the box side is large, the low band is small compared with `D`, and `D E` is
large. -/
theorem scales_large {c C α₁ α₂ u : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ),
      D₁ ≤ D → BoxScales u c C α₁ α₂ D E r a X τ →
        1 ≤ D ∧ 1 ≤ (E : ℝ) ∧ M ≤ E ∧ X.J / E ≤ ε * D ∧ (D * E)⁻¹ ≤ ε := by
  have h1 : Tendsto (fun D : ℝ => c * D ^ u) atTop atTop :=
    (tendsto_rpow_atTop hu).const_mul_atTop hc
  have h2 : Tendsto (fun D : ℝ => C ^ 100 * D ^ (-(901 / 1000 : ℝ))) atTop (𝓝 (C ^ 100 * 0)) :=
    (tendsto_rpow_neg_atTop (by norm_num)).const_mul _
  rw [mul_zero] at h2
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 ((h1.eventually_ge_atTop (max 1 M)).and
    ((h2.eventually_le_const hε).and ((eventually_ge_atTop (1 : ℝ)).and
      (eventually_ge_atTop ε⁻¹))))
  refine ⟨D₁, fun D r a E X τ hD hS => ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := hD₁ D hD
  have hE1 : max 1 M ≤ (E : ℝ) := h3.trans hS.side_lower
  have hE : (1 : ℝ) ≤ E := (le_max_left _ _).trans hE1
  have hE0 : (0 : ℝ) < E := by linarith
  have hD0 : 0 < D := hS.D_pos
  refine ⟨h5, hE, (le_max_right _ _).trans hE1, ?_, ?_⟩
  · have h7 : D ^ u ≤ D ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h5 hu'
    have h8 : (E : ℝ) ≤ C * D ^ (1 / 1000 : ℝ) :=
      hS.side_upper.trans (mul_le_mul_of_nonneg_left h7 hC.le)
    have h9 : (E : ℝ) ^ 99 ≤ C ^ 99 * D ^ (99 / 1000 : ℝ) := by
      refine (pow_le_pow_left₀ hE0.le h8 99).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast (D ^ (1 / 1000 : ℝ)), ← Real.rpow_mul hD0.le]
      norm_num
    have h10 : X.J / E ≤ C * (E : ℝ) ^ 99 := by
      rw [div_le_iff₀ hE0]
      calc X.J ≤ C * (E : ℝ) ^ 100 := hS.choice.J_upper
        _ = _ := by ring
    have h11 : D ^ (99 / 1000 : ℝ) = D ^ (-(901 / 1000 : ℝ)) * D := by
      conv_rhs => rw [← Real.rpow_add_one hD0.ne']
      norm_num
    calc X.J / E ≤ C * (C ^ 99 * D ^ (99 / 1000 : ℝ)) :=
          h10.trans (mul_le_mul_of_nonneg_left h9 hC.le)
      _ = C ^ 100 * D ^ (-(901 / 1000 : ℝ)) * D := by rw [h11]; ring
      _ ≤ ε * D := mul_le_mul_of_nonneg_right h4 hD0.le
  · refine inv_le_of_inv_le₀ hε (h6.trans ?_)
    nlinarith

/-- The band edge `J / E` is at least `c E`. -/
theorem band_edge {c C α₁ α₂ u D r a : ℝ} {E : ℕ} {X : BoxChoice} {τ : (Fin 3 → ℕ) → ℝ}
    (hc : 0 < c) (hE : 1 ≤ (E : ℝ)) (hS : BoxScales u c C α₁ α₂ D E r a X τ) :
    c * E ≤ X.J / E ∧ c * E ^ 2 ≤ X.J := by
  have hE0 : (0 : ℝ) < E := by linarith
  have h1 : c * (E : ℝ) ^ 2 ≤ X.J :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE (by norm_num)) hc.le).trans hS.choice.J_lower
  refine ⟨?_, h1⟩
  rw [le_div_iff₀ hE0]
  linarith [h1, sq (E : ℝ)]

/-! ### The Fourier transform of the scattering weight -/

/-- The scattering weight `g ≥ 0` with support in the ball of radius `ρ`: its cosine transform
differs from its integral by at most `|p|² ρ² ∫ g / 2`. -/
theorem cosTransform_sub {g : (Fin 3 → ℝ) → ℝ} (hg : Integrable g) (h0 : ∀ x, 0 ≤ g x) {ρ : ℝ}
    (hs : ∀ x, g x ≠ 0 → eucl x ≤ ρ) (E : ℕ) (q : Fin 3 → ℕ) :
    |cosTransform g E q - ∫ x, g x| ≤ (freq E q * ρ) ^ 2 / 2 * ∫ x, g x := by
  have hm : AEStronglyMeasurable
      (fun x : Fin 3 → ℝ => Real.cos (∑ a, Real.pi * q a / E * x a)) volume :=
    (by fun_prop : Continuous fun x : Fin 3 → ℝ =>
      Real.cos (∑ a, Real.pi * q a / E * x a)).aestronglyMeasurable
  have h1 : Integrable fun x : Fin 3 → ℝ => g x * Real.cos (∑ a, Real.pi * q a / E * x a) :=
    hg.mul_bdd (c := 1) hm (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [cosTransform, ← integral_sub h1 hg, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hg.const_mul _) (Eventually.of_forall fun x => ?_)
  by_cases hx : g x = 0
  · simp [hx]
  · have h2 : (∑ a, Real.pi * q a / E * x a) ^ 2 ≤ (freq E q * ρ) ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      rw [mul_pow, freq, eucl_sq, ← eucl_sq x]
      gcongr
      · exact eucl_nonneg x
      · exact hs x hx
    have h3 := Real.one_sub_sq_div_two_le_cos (x := ∑ a, Real.pi * q a / E * x a)
    have h4 := Real.cos_le_one (∑ a, Real.pi * q a / E * x a)
    have h5 : g x * Real.cos (∑ a, Real.pi * q a / E * x a) - g x =
        -(g x * (1 - Real.cos (∑ a, Real.pi * q a / E * x a))) := by ring
    rw [h5, norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 x) (by linarith)), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (h0 x)

theorem abs_cosTransform_le {g : (Fin 3 → ℝ) → ℝ} (hg : Integrable g) (h0 : ∀ x, 0 ≤ g x)
    (E : ℕ) (q : Fin 3 → ℕ) : |cosTransform g E q| ≤ ∫ x, g x := by
  rw [cosTransform, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hg (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
  exact mul_le_of_le_one_right (h0 x) (Real.abs_cos_le_one _)

/-- The estimates for `D ĝ` with explicit constants. -/
theorem transform_bounds {c C α₁ α₂ u D r a : ℝ} {E : ℕ} {X : BoxChoice} {τ : (Fin 3 → ℕ) → ℝ}
    (hC : 0 < C) (hα : 0 < α₁) (hD : 1 ≤ D) (hE : 1 ≤ (E : ℝ))
    (hS : BoxScales u c C α₁ α₂ D E r a X τ) (q : Fin 3 → ℕ) :
    |D * cosTransform X.g E q| ≤ (8 * Real.pi + C) * α₂ ∧
      |D * cosTransform X.g E q - 8 * Real.pi * (D * a)| ≤
        C * α₂ * (D * E)⁻¹ + (8 * Real.pi + C) * α₂ * C ^ 2 * (freq E q / D) ^ 2 := by
  have hD0 : 0 < D := hS.D_pos
  have hE0 : (0 : ℝ) < E := by linarith
  have hα₂ : 0 < α₂ := hα.trans_le (hS.alpha_lower.trans hS.alpha_upper)
  have hX := hS.choice
  have hG0 : 0 ≤ ∫ x, X.g x := integral_nonneg hX.g_nonneg
  have h1 : |D * (∫ x, X.g x) - 8 * Real.pi * (D * a)| ≤ C * α₂ * (D * E)⁻¹ := by
    have h2 : D * (∫ x, X.g x) - 8 * Real.pi * (D * a) =
        D * ((∫ x, X.g x) - 8 * Real.pi * a) := by ring
    rw [h2, abs_mul, abs_of_pos hD0]
    calc D * |(∫ x, X.g x) - 8 * Real.pi * a| ≤ D * (C * a / (D * E)) :=
          mul_le_mul_of_nonneg_left hX.g_mass hD0.le
      _ = C * (D * a) * (D * E)⁻¹ := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := by
          have := hS.alpha_upper
          gcongr
  have hinv : (D * E)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hD hE)
  have h3 : D * (∫ x, X.g x) ≤ (8 * Real.pi + C) * α₂ := by
    have h4 := (abs_le.1 h1).2
    have h5 : 8 * Real.pi * (D * a) ≤ 8 * Real.pi * α₂ :=
      mul_le_mul_of_nonneg_left hS.alpha_upper (by positivity)
    have h6 : C * α₂ * (D * E)⁻¹ ≤ C * α₂ * 1 := mul_le_mul_of_nonneg_left hinv (by positivity)
    linarith
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_pos hD0]
    exact (mul_le_mul_of_nonneg_left (abs_cosTransform_le hX.g_integrable hX.g_nonneg E q)
      hD0.le).trans h3
  · have hsupp : ∀ x, X.g x ≠ 0 → eucl x ≤ C / D := fun x hx =>
      (not_lt.1 fun h => hx (hX.g_support x h)).trans hS.range_le
    have h7 := cosTransform_sub hX.g_integrable hX.g_nonneg hsupp E q
    have h8 : |D * cosTransform X.g E q - D * ∫ x, X.g x| ≤
        (8 * Real.pi + C) * α₂ * C ^ 2 * (freq E q / D) ^ 2 := by
      rw [← mul_sub, abs_mul, abs_of_pos hD0]
      calc D * |cosTransform X.g E q - ∫ x, X.g x| ≤
            D * ((freq E q * (C / D)) ^ 2 / 2 * ∫ x, X.g x) :=
            mul_le_mul_of_nonneg_left h7 hD0.le
        _ = (D * ∫ x, X.g x) * (C ^ 2 * (freq E q / D) ^ 2 / 2) := by ring
        _ ≤ (8 * Real.pi + C) * α₂ * (C ^ 2 * (freq E q / D) ^ 2) := by
            refine mul_le_mul h3 ?_ (by positivity) (by positivity)
            have : 0 ≤ C ^ 2 * (freq E q / D) ^ 2 := by positivity
            linarith
        _ = _ := by ring
    calc _ = |(D * cosTransform X.g E q - D * ∫ x, X.g x) +
          (D * (∫ x, X.g x) - 8 * Real.pi * (D * a))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- The five bounds for one mode. In the low band `t ≥ 0` and `s ≤ K (τ + 2 t)`, in the high band
`4 |t| ≤ τ`. -/
theorem mode_bounds {τ t s j K : ℝ} (hτ : 0 < τ) (h : 0 < τ + 2 * t)
    (h1 : τ ≤ 2 * (τ + 2 * t)) (hs : s ≤ 12) (hj : 0 < j)
    (h2 : j * s ≤ K * (τ + 2 * t)) :
    τ / quasiEnergy τ t ≤ 2 ∧ s * (τ / quasiEnergy τ t) ≤ K * (quasiEnergy τ t / j) ∧
      s * (τ / quasiEnergy τ t) ≤ 24 := by
  have hD := quasi_pos hτ h
  have hsq := quasi_sq hτ h
  set d := quasiEnergy τ t
  have h3 : τ / d ≤ 2 := by
    rw [div_le_iff₀ hD]
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  refine ⟨h3, ?_, ?_⟩
  · rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hD hj]
    calc s * τ * j = (j * s) * τ := by ring
      _ ≤ (K * (τ + 2 * t)) * τ := mul_le_mul_of_nonneg_right h2 hτ.le
      _ = K * d ^ 2 := by rw [hsq]; ring
      _ = K * d * d := by ring
  · calc s * (τ / d) ≤ 12 * 2 := mul_le_mul hs h3 (div_pos hτ hD).le (by norm_num)
      _ = 24 := by norm_num

end LandauDrag.Annih
