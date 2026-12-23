-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.StaticChar

@[expose] public section

/-!
# The second moment in one sector

The same argument as for the characteristic function, with `field_norm_bound` in place of the curve
bound and `coherent_tail` for the large coherent parameters.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

namespace Sector

open LinearAux
open FieldProof (Below vec)

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

theorem isBosonic_fieldOp (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) {ξ : H (L := L) N}
    (h : IsBosonic volume ξ) : IsBosonic volume (fieldOp D g ξ) := by
  rw [fieldOp_eq_mulOp D hg]
  exact isBosonic_mulOp _ (fun σ x => by rw [field_symm]) h

section Point

variable {X : BoxChoice} {τ : (Fin 3 → ℕ) → ℝ} {D : ℝ} {E : ℕ} {β : Fin 3 → ℕ}
  {g : (Fin 3 → ℝ) → ℝ} {n : ℕ} {V M η δ : ℝ}

/-- The pointwise bound in the coherent parameter. -/
theorem second_point (hu : ‖mode (L := L) E β 0‖ = 1) (hV : 0 ≤ V) (hM : 0 ≤ M) (hη : 0 < η)
    (hδ : 0 < δ)
    (hs : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 2 * n → splitAnn X τ D E β g z + splitCre X τ D E β g z =
      (z / (√(D * E ^ 3) : ℝ)) • boxOrbital (L := L) E β g)
    (hw : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 2 * n → ‖splitAnn (L := L) X τ D E β g z‖ ^ 2 -
      ‖splitCre (L := L) X τ D E β g z‖ ^ 2 = boxVar L X τ D E β g z)
    (hw0 : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 2 * n → 0 ≤ boxVar L X τ D E β g z)
    (hwM : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 2 * n → boxVar L X τ D E β g z ≤ M)
    (hlim : ∀ z : ℂ, |‖z‖ ^ 2 / (D * E ^ 3) - 1| ≤ δ → |boxVar L X τ D E β g z - V| ≤ η)
    {ξ : H (L := L) N} (hξ : IsBosonic volume ξ) (z : ℂ) :
    normSqF (coherent (mode E β 0) z (fieldOp D g ξ)) ≤
      ENNReal.ofReal ((1 + η) * (V + η)) * normSqF (coherent (mode E β 0) z ξ) +
        ENNReal.ofReal ((1 + η) * M * δ⁻¹ ^ 2) *
          (ENNReal.ofReal ((‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
            normSqF (coherent (mode E β 0) z ξ)) +
        ENNReal.ofReal (8 * (1 + η⁻¹) + 2) * normSqF (rho D E β g z ξ) +
        ENNReal.ofReal (8 * (1 + η⁻¹) + 2) * {z : ℂ | 2 * (n : ℝ) < ‖z‖ ^ 2}.indicator (fun z =>
          normSqF (fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β g)
            (coherent (mode E β 0) z ξ))) z +
        ENNReal.ofReal (8 * (1 + η⁻¹) + 2) * {z : ℂ | ‖z‖ ^ 2 ≤ 2 * n}.indicator (fun z =>
          normSqF (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ))) z := by
  have hb0 : Below N (coherent (mode E β 0) z ξ) := below_coherent _ z _
  have hbA : Below N (coherent (mode E β 0) z (fieldOp D g ξ)) := below_coherent _ z _
  have hbr : Below (N + 1) (rho D E β g z ξ) := below_rho D E β g z ξ
  have hbl : Below (N + 1) (fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β g)
    (coherent (mode E β 0) z ξ)) := hb0.fieldF _
  have hbc : Below (N + 1) (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ)) := hb0.low
  have hx0 := normF_nonneg (coherent (mode E β 0) z ξ)
  have hxA := normF_nonneg (coherent (mode E β 0) z (fieldOp D g ξ))
  have hxr := normF_nonneg (rho D E β g z ξ)
  have hxl := normF_nonneg (fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β g)
    (coherent (mode E β 0) z ξ))
  have hxc := normF_nonneg (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ))
  have hη' : 0 < η⁻¹ := inv_pos.2 hη
  have h1 : normF (coherent (mode E β 0) z (fieldOp D g ξ)) ≤ normF (rho D E β g z ξ) +
      normF (fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β g)
        (coherent (mode E β 0) z ξ)) := by
    refine le_trans (le_of_eq ?_) (normF_add_le hbr hbl)
    rw [rho, sub_add_cancel]
  rw [normSqF_eq_sq hbA, normSqF_eq_sq hb0, normSqF_eq_sq hbr,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  by_cases hz : ‖z‖ ^ 2 ≤ 2 * n
  · rw [Set.indicator_of_notMem (show z ∉ {z : ℂ | 2 * (n : ℝ) < ‖z‖ ^ 2} from not_lt.2 hz),
      Set.indicator_of_mem (show z ∈ {z : ℂ | ‖z‖ ^ 2 ≤ 2 * n} from hz), mul_zero, add_zero,
      normSqF_eq_sq hbc, ← ENNReal.ofReal_mul (by positivity)]
    have h2 := field_region hu (hs z hz) (hw z hz) (hw0 z hz) hξ
    have h3 := split_small (x := boxVar L X τ D E β g z) (e := V + η) (M := M) hδ (by positivity)
      hM (fun h => by linarith [(abs_le.1 (hlim z h)).2]) (hwM z hz)
    have h4 := Real.sq_sqrt (hw0 z hz)
    have h5 := Real.sqrt_nonneg (boxVar L X τ D E β g z)
    set x0 := normF (coherent (mode E β 0) z ξ)
    set xA := normF (coherent (mode E β 0) z (fieldOp D g ξ))
    set xr := normF (rho D E β g z ξ)
    set xl := normF (fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β g)
      (coherent (mode E β 0) z ξ))
    set xc := normF (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ))
    set a := ‖z‖ ^ 2 / (D * E ^ 3) - 1
    set w := boxVar L X τ D E β g z
    have h6 : xA ≤ √w * x0 + (xr + 2 * xc) := by linarith
    have h7 := pow_le_pow_left₀ hxA h6 2
    have h8 := young2 (x := √w * x0) (y := xr + 2 * xc) hη
    have h9 : (xr + 2 * xc) ^ 2 ≤ 8 * (xr ^ 2 + xc ^ 2) := by
      nlinarith [sq_nonneg (xr - 2 * xc), sq_nonneg xr]
    have h10 : (1 + η⁻¹) * (xr + 2 * xc) ^ 2 ≤ (1 + η⁻¹) * (8 * (xr ^ 2 + xc ^ 2)) :=
      mul_le_mul_of_nonneg_left h9 (by positivity)
    have h11 : (1 + η) * x0 ^ 2 * w ≤ (1 + η) * x0 ^ 2 * (V + η + M * (δ⁻¹ ^ 2 * a ^ 2)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h12 : (√w * x0) ^ 2 = w * x0 ^ 2 := by rw [mul_pow, h4]
    have h13 : xA ^ 2 ≤ (1 + η) * (V + η) * x0 ^ 2 + (1 + η) * M * δ⁻¹ ^ 2 * (a ^ 2 * x0 ^ 2) +
        (8 * (1 + η⁻¹) + 2) * xr ^ 2 + (8 * (1 + η⁻¹) + 2) * xc ^ 2 := by
      have h14 : (√w * x0 + (xr + 2 * xc)) ^ 2 = w * x0 ^ 2 + 2 * (√w * x0) * (xr + 2 * xc) +
          (xr + 2 * xc) ^ 2 := by rw [← h12]; ring
      rw [h14] at h7
      rw [h12] at h8
      have h15 : 0 ≤ 2 * xr ^ 2 + 2 * xc ^ 2 := by positivity
      linarith
    refine (ENNReal.ofReal_le_ofReal h13).trans ?_
    exact ENNReal.ofReal_add_le.trans (add_le_add_left (ENNReal.ofReal_add_le.trans
      (add_le_add_left ENNReal.ofReal_add_le _)) _)
  · rw [Set.indicator_of_mem (show z ∈ {z : ℂ | 2 * (n : ℝ) < ‖z‖ ^ 2} from not_le.1 hz),
      Set.indicator_of_notMem (show z ∉ {z : ℂ | ‖z‖ ^ 2 ≤ 2 * n} from hz), mul_zero, add_zero,
      normSqF_eq_sq hbl, ← ENNReal.ofReal_mul (by positivity)]
    set x0 := normF (coherent (mode E β 0) z ξ)
    set xA := normF (coherent (mode E β 0) z (fieldOp D g ξ))
    set xr := normF (rho D E β g z ξ)
    set xl := normF (fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β g)
      (coherent (mode E β 0) z ξ))
    set a := ‖z‖ ^ 2 / (D * E ^ 3) - 1
    have h7 := pow_le_pow_left₀ hxA h1 2
    have h13 : xA ^ 2 ≤ (1 + η) * (V + η) * x0 ^ 2 + (1 + η) * M * δ⁻¹ ^ 2 * (a ^ 2 * x0 ^ 2) +
        (8 * (1 + η⁻¹) + 2) * xr ^ 2 + (8 * (1 + η⁻¹) + 2) * xl ^ 2 := by
      have h8 : 0 ≤ (1 + η) * (V + η) * x0 ^ 2 := by positivity
      have h9 : 0 ≤ (1 + η) * M * δ⁻¹ ^ 2 * (a ^ 2 * x0 ^ 2) := by positivity
      have h10 : 0 ≤ 8 * (1 + η⁻¹) * (xr ^ 2 + xl ^ 2) := by positivity
      nlinarith [sq_nonneg (xr - xl)]
    refine (ENNReal.ofReal_le_ofReal h13).trans ?_
    exact ENNReal.ofReal_add_le.trans (add_le_add_left (ENNReal.ofReal_add_le.trans
      (add_le_add_left ENNReal.ofReal_add_le _)) _)

end Point

/-- The linearised field for large coherent parameters. -/
theorem tail_sector {R B : ℝ} (hR : 0 < R) (hB : 0 < B) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (D : ℝ) (E k n N : ℕ) (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ)
      (y : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (ξ : H (L := L) N),
      1 ≤ D → 0 < E → R < √E → L = E * k → (∀ b, β b < k) → y ∈ centres E β → TestBound R B f →
      0 < n → IsBosonic volume ξ → HasCount E β n ξ →
        ∫⁻ z in {z : ℂ | 2 * (n : ℝ) < ‖z‖ ^ 2}, normSqF
            (fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β (shift f y))
              (coherent (mode E β 0) z ξ)) ∂gw ≤
          ENNReal.ofReal (C' * (‖ξ + nPlus E β N ξ‖ ^ 2 / D)) := by
  obtain ⟨C₁, h1⟩ := coherent_tail
  obtain ⟨C₂, h2⟩ := boxOrbital_facts hR hB
  refine ⟨|C₁| * C₂ ^ 2, by positivity, ?_⟩
  intro D E k n N L _ β y f ξ hD hE hRE hL hβ hy hf hn hξ hc
  obtain ⟨h3, h4, h5⟩ := h2 E k L inferInstance β y f hE hRE hL hβ hy hf
  have hD0 : 0 < D := by linarith
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hS : D ≤ D * (E : ℝ) ^ 3 := le_mul_of_one_le_right hD0.le (one_le_pow₀ hE1)
  have hS0 : 0 < D * (E : ℝ) ^ 3 := by linarith
  set κ := boxOrbital (L := L) E β (shift f y)
  set s : ℂ := ((√(D * (E : ℝ) ^ 3) : ℝ) : ℂ)⁻¹
  have h6 := h1 E k n N L inferInstance β ξ (s • κ) hE hL hβ hn hξ hc
    (by rw [inner_smul_right, h3, mul_zero])
    (by
      filter_upwards [h5, Lp.coeFn_smul s κ] with x hx hx' hxc
      rw [hx', Pi.smul_apply, hx hxc, smul_zero])
  have h7 : ∀ z : ℂ, (z / ((√(D * (E : ℝ) ^ 3) : ℝ) : ℂ)) • κ = z • s • κ := fun z => by
    rw [smul_smul, div_eq_mul_inv]
  simp only [h7]
  rw [lintegral_gw_set]
  refine h6.trans (ENNReal.ofReal_le_ofReal ?_)
  have h8 : ‖s • κ‖ ^ 2 ≤ C₂ ^ 2 / D := by
    have h9 : ‖s‖ ^ 2 = (D * (E : ℝ) ^ 3)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hS0.le]
    rw [norm_smul, mul_pow, h9, inv_mul_eq_div]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h4 2) hD0 hS
  set q := ‖ξ + nPlus E β N ξ‖ ^ 2
  have hq : 0 ≤ q := sq_nonneg _
  calc C₁ * ‖s • κ‖ ^ 2 * q ≤ |C₁| * ‖s • κ‖ ^ 2 * q := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) ?_) hq
        positivity
    _ ≤ |C₁| * (C₂ ^ 2 / D) * q := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 (abs_nonneg _)) hq
    _ = |C₁| * C₂ ^ 2 * (q / D) := by ring

/-- The second moment of the box field in one sector. -/
theorem second_sector {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ K D₁ : ℝ, 0 ≤ K ∧ ∀ (D r a : ℝ) (E k n N : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ) (y : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ)
      (ξ : H (L := L) N),
      D₁ ≤ D → BoxScales u c C α₁ α₂ D E r a X τ → L = E * k → (∀ b, β b < k) →
      y ∈ centres E β → TestBound R B f → n ∈ middle D E → IsBosonic volume ξ →
      HasCount E β n ξ →
        ENNReal.ofReal (‖fieldOp D (shift f y) ξ‖ ^ 2) ≤
          ENNReal.ofReal ((cov (D * a) f + ε) * ‖ξ‖ ^ 2) +
            ENNReal.ofReal K * secErr X τ D E β (shift f y) n ξ := by
  obtain ⟨C₄, h4⟩ := cov_facts (α₂ := α₂) hR hB hα
  obtain ⟨η, hη, hη1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η * (|C₄| + 2) ≤ ε := by
    refine ⟨min 1 (ε / (|C₄| + 2)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  obtain ⟨C₁, hC₁, h1⟩ := rho_sector hR hB
  obtain ⟨C₆, hC₆, h6⟩ := tail_sector hR hB
  obtain ⟨C₂, D₂, h2⟩ := split_facts (α₂ := α₂) hc hC hu hu' hα hR hB
  obtain ⟨D₃, δ, hδ, h3⟩ := boxVar_limit (α₂ := α₂) hc hC hu hu' hα hR hB hη
  obtain ⟨D₅, h5⟩ := exists_side (R := R) hc hu
  have hη' : 0 < η⁻¹ := inv_pos.2 hη
  set k₁ := (1 + η) * |C₂| * δ⁻¹ ^ 2
  set k₂ := 8 * (1 + η⁻¹) + 2
  have hk₁ : 0 ≤ k₁ := by positivity
  have hk₂ : 0 ≤ k₂ := by positivity
  refine ⟨k₁ + k₂ + k₂ * (C₁ + C₆), max D₂ (max D₃ D₅), by positivity, ?_⟩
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
  obtain ⟨hV, hVC, -⟩ := h4 f hf (D * a) hwin (D * a) hwin
  have hz12 : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 2 * n → ‖z‖ ^ 2 ≤ 12 * D * E ^ 3 := fun z hz => by linarith
  have hsplit := fun z (hz : ‖z‖ ^ 2 ≤ 2 * n) =>
    h2 D r a E k X τ z L inferInstance β y f hD2 hX (hz12 z hz) hL hβ hy hf
  have hpt := fun z => second_point (X := X) (τ := τ) hmode hV (abs_nonneg C₂) hη hδ
    (fun z hz => (hsplit z hz).1) (fun z hz => (hsplit z hz).2.1)
    (fun z hz => (hsplit z hz).2.2.1) (fun z hz => (hsplit z hz).2.2.2.trans (le_abs_self _))
    (fun z hz => h3 D r a E k X τ z L inferInstance β y f hD3 hX hz hL hβ hy hf) hξ z
  rw [← lintegral_coherent hmode (isBosonic_fieldOp D hg hξ)]
  refine (lintegral_mono hpt).trans ?_
  have m1 : Measurable fun z => normSqF (coherent (mode (L := L) E β 0) z ξ) :=
    measurable_normSqF (continuous_coherent _ ξ)
  have m2 : Measurable fun z : ℂ => ENNReal.ofReal ((‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
      normSqF (coherent (mode (L := L) E β 0) z ξ) :=
    Measurable.mul (Measurable.ennreal_ofReal (by fun_prop)) m1
  have m3 : Measurable fun z : ℂ => normSqF (rho D E β (shift f y) z ξ) :=
    measurable_normSqF fun m => continuous_rho D E β hg continuous_id continuous_const m
  have hms : MeasurableSet {z : ℂ | 2 * (n : ℝ) < ‖z‖ ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have m4 : Measurable ({z : ℂ | 2 * (n : ℝ) < ‖z‖ ^ 2}.indicator fun z =>
      normSqF (fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β (shift f y))
        (coherent (mode (L := L) E β 0) z ξ))) :=
    Measurable.indicator (measurable_normSqF fun m => continuous_fieldF_smul _
      (continuous_id.div_const _) (continuous_coherent _ ξ) m) hms
  rw [lintegral_comb5 m1 m2 m3 m4, lintegral_indicator (measurableSet_low n),
    lintegral_indicator hms,
    lintegral_gw_set {z : ℂ | ‖z‖ ^ 2 ≤ 2 * n}, lintegral_coherent hmode hξ, lintegral_spread]
  have hT3 := h1 D E k n N L inferInstance β y f ξ 0 hD1 hE hRE hL hβ hy hf hn6 hξ hcount
    ⟨le_rfl, zero_le_one⟩
  simp only [boxExp_zero D hg] at hT3
  have hT4 := h6 D E k n N L inferInstance β y f ξ hD1 hE hRE hL hβ hy hf hn0 hξ hcount
  rw [secErr]
  set Co := ∫⁻ z : ℂ, ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
      normSqF (coherent (mode (L := L) E β 0) z ξ)
  set An := ∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * n}, ENNReal.ofReal Real.pi⁻¹ *
      normSqF (boxAnn X τ D E β (shift f y) z (coherent (mode (L := L) E β 0) z ξ))
  set T3 := ∫⁻ z, normSqF (rho D E β (shift f y) z ξ) ∂gw
  set T4 := ∫⁻ z in {z : ℂ | 2 * (n : ℝ) < ‖z‖ ^ 2}, normSqF
    (fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β (shift f y))
      (coherent (mode (L := L) E β 0) z ξ)) ∂gw
  set b2 := ((n : ℝ) / (D * E ^ 3) - 1) ^ 2
  have hb2 : 0 ≤ b2 := sq_nonneg _
  set q := ‖ξ + nPlus E β N ξ‖ ^ 2 / D
  have hq : 0 ≤ q := by positivity
  set R0 := D * b2 * ‖ξ‖ ^ 2 + q
  have hDb : 0 ≤ D * b2 * ‖ξ‖ ^ 2 := by positivity
  have hqR : q ≤ R0 := by
    change q ≤ D * b2 * ‖ξ‖ ^ 2 + q
    linarith
  have hR0 : 0 ≤ R0 := hq.trans hqR
  set K := k₁ + k₂ + k₂ * (C₁ + C₆)
  have e1 : ENNReal.ofReal ((1 + η) * (cov (D * a) f + η)) * ENNReal.ofReal (‖ξ‖ ^ 2) ≤
      ENNReal.ofReal ((cov (D * a) f + ε) * ‖ξ‖ ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have h7 : cov (D * a) f ≤ |C₄| := hVC.trans (le_abs_self _)
    have h8 : η * cov (D * a) f ≤ η * |C₄| := mul_le_mul_of_nonneg_left h7 hη.le
    nlinarith
  have e2 : ENNReal.ofReal k₂ * T3 + ENNReal.ofReal k₂ * T4 ≤
      ENNReal.ofReal K * ENNReal.ofReal R0 := by
    have e3 : ENNReal.ofReal k₂ * T3 ≤ ENNReal.ofReal (k₂ * (C₁ * R0)) := by
      rw [ENNReal.ofReal_mul hk₂]
      exact mul_le_mul_right hT3 _
    have e4 : ENNReal.ofReal k₂ * T4 ≤ ENNReal.ofReal (k₂ * (C₆ * R0)) := by
      rw [ENNReal.ofReal_mul hk₂]
      exact mul_le_mul_right (hT4.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hqR hC₆))) _
    refine (add_le_add e3 e4).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e5 : 0 ≤ (k₁ + k₂) * R0 := by positivity
    change _ ≤ (k₁ + k₂ + k₂ * (C₁ + C₆)) * R0
    linarith
  have hk₃ : 0 ≤ k₂ * (C₁ + C₆) := by positivity
  have e6 : ENNReal.ofReal k₁ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (by
    change k₁ ≤ k₁ + k₂ + k₂ * (C₁ + C₆)
    linarith)
  have e7 : ENNReal.ofReal k₂ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (by
    change k₂ ≤ k₁ + k₂ + k₂ * (C₁ + C₆)
    linarith)
  calc _ = ENNReal.ofReal ((1 + η) * (cov (D * a) f + η)) * ENNReal.ofReal (‖ξ‖ ^ 2) +
        (ENNReal.ofReal k₁ * Co + ENNReal.ofReal k₂ * An +
          (ENNReal.ofReal k₂ * T3 + ENNReal.ofReal k₂ * T4)) := by ring
    _ ≤ ENNReal.ofReal ((cov (D * a) f + ε) * ‖ξ‖ ^ 2) + (ENNReal.ofReal K * Co +
          ENNReal.ofReal K * An + ENNReal.ofReal K * ENNReal.ofReal R0) :=
        add_le_add e1 (add_le_add (add_le_add (mul_le_mul_left e6 _) (mul_le_mul_left e7 _)) e2)
    _ = _ := by ring

end Sector

end LandauDrag
