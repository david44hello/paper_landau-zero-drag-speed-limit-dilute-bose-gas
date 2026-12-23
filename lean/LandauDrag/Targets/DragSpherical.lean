-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DragFourier

@[expose] public section

/-!
# Spherical coordinates with a given polar axis

The map `(r, φ, z) ↦ r ω(z, φ)` carries the measure `r² dr dφ dz` on
`(0, ∞) × (-π, π) × (-1, 1)` to Lebesgue measure on momentum space.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LandauDrag.Drag

/-! ### Frames -/

theorem dot_direction {v e₁ e₂ : Fin 3 → ℝ} (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) (z φ : ℝ) :
    dot v (direction v e₁ e₂ z φ) = eucl v * z := by
  have h1 := hv.orth_one
  have h2 := hv.orth_two
  have h3 := eucl_sq v
  simp only [dot, direction, Fin.sum_univ_three] at *
  have h4 : v 0 * (v 0 / eucl v) + v 1 * (v 1 / eucl v) + v 2 * (v 2 / eucl v) = eucl v := by
    field_simp
    linarith
  linear_combination z * h4 + √(1 - z ^ 2) * Real.cos φ * h1 + √(1 - z ^ 2) * Real.sin φ * h2

theorem eucl_direction {v e₁ e₂ : Fin 3 → ℝ} (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) {z : ℝ}
    (hz : z ^ 2 ≤ 1) (φ : ℝ) : eucl (direction v e₁ e₂ z φ) = 1 := by
  have h1 := hv.orth_one
  have h2 := hv.orth_two
  have h3 := eucl_sq v
  have h4 := eucl_sq e₁
  have h5 := eucl_sq e₂
  have h6 := hv.orth
  rw [hv.one] at h4
  rw [hv.two] at h5
  have h7 : √(1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
  have h8 := Real.sin_sq_add_cos_sq φ
  simp only [dot, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6
  have h9 : (v 0 / eucl v) ^ 2 + (v 1 / eucl v) ^ 2 + (v 2 / eucl v) ^ 2 = 1 := by
    field_simp
    linarith
  have h10 : e₁ 0 * (v 0 / eucl v) + e₁ 1 * (v 1 / eucl v) + e₁ 2 * (v 2 / eucl v) = 0 := by
    field_simp
    linarith
  have h11 : e₂ 0 * (v 0 / eucl v) + e₂ 1 * (v 1 / eucl v) + e₂ 2 * (v 2 / eucl v) = 0 := by
    field_simp
    linarith
  rw [eucl, Real.sqrt_eq_one]
  simp only [direction, Fin.sum_univ_three]
  generalize √(1 - z ^ 2) = s at *
  generalize Real.sin φ = a at *
  generalize Real.cos φ = c at *
  generalize v 0 / eucl v = w0 at *
  generalize v 1 / eucl v = w1 at *
  generalize v 2 / eucl v = w2 at *
  linear_combination z ^ 2 * h9 + 2 * z * s * c * h10 + 2 * z * s * a * h11 - s ^ 2 * c ^ 2 * h4 -
    s ^ 2 * a ^ 2 * h5 + 2 * s ^ 2 * c * a * h6 + s ^ 2 * h8 + h7

theorem exists_frame {v : Fin 3 → ℝ} (h0 : 0 < eucl v) : ∃ e₁ e₂, IsFrame v e₁ e₂ := by
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun b => v b / eucl v
  have hn : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = eucl fun b => x b := fun x => by
    rw [EuclideanSpace.norm_eq, eucl]
    simp
  have hi : ∀ x y : EuclideanSpace ℝ (Fin 3), inner ℝ x y = dot (fun b => x b) fun b => y b :=
    fun x y => by
      rw [PiLp.inner_apply, dot]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [mul_comm]
  have hw : ‖w‖ = 1 := by
    have h1 : (fun b => w b) = fun b => (eucl v)⁻¹ * v b := by
      funext b
      simp [w, div_eq_inv_mul]
    rw [hn, h1, eucl_smul (inv_nonneg.2 h0.le), inv_mul_cancel₀ h0.ne']
  have ho : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict fun _ => w) := by
    refine ⟨fun i => hw, fun i j hij => (hij ?_).elim⟩
    exact Subtype.ext (i.2.trans j.2.symm)
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb2 : b 2 = w := hb 2 rfl
  have hv : v = fun a => eucl v * (b 2) a := by
    funext a
    rw [hb2]
    simp only [w]
    field_simp
  have hd : ∀ i : Fin 3, i ≠ 2 → dot (fun a => b i a) v = 0 := by
    intro i hi2
    have h1 := b.orthonormal.2 hi2
    simp only [hi] at h1
    have h2 : dot (fun a => b i a) v = eucl v * dot (fun a => b i a) (fun a => b 2 a) := by
      conv_lhs => rw [hv]
      simp only [dot, Fin.sum_univ_three]
      ring
    rw [h2, h1, mul_zero]
  refine ⟨fun a => b 0 a, fun a => b 1 a, ?_, ?_, ?_, hd 0 (by decide), hd 1 (by decide)⟩
  · rw [← hn]; exact b.orthonormal.1 0
  · rw [← hn]; exact b.orthonormal.1 1
  · rw [← hi]; exact b.orthonormal.2 (by decide)

/-! ### Cartesian coordinates of a frame -/

theorem measurePreserving_split : MeasurePreserving (fun x : Fin 3 → ℝ => (x 2, (x 0, x 1)))
    volume (volume : Measure (ℝ × (ℝ × ℝ))) := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  exact h2.comp h1

theorem lintegral_frame {v e₁ e₂ : Fin 3 → ℝ} (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v)
    {g : Mom → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ k, g k = ∫⁻ x : ℝ, ∫⁻ y : ℝ × ℝ,
      g fun b => x * (v b / eucl v) + (y.1 * e₁ b + y.2 * e₂ b) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun b j => ![e₁ b, e₂ b, v b / eucl v] j
  have h1 := hv.orth_one
  have h2 := hv.orth_two
  have h3 := eucl_sq v
  have h4 := eucl_sq e₁
  have h5 := eucl_sq e₂
  have h6 := hv.orth
  rw [hv.one] at h4
  rw [hv.two] at h5
  simp only [dot, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6
  have hM : M.transpose * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> linarith
  have hdet : M.det * M.det = 1 := by
    have := congrArg Matrix.det hM
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hdet0 : M.det ≠ 0 := fun h => by simp [h] at hdet
  have habs : |(M.det)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.1 hdet with h | h <;> simp [h]
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet0
  rw [habs, ENNReal.ofReal_one, one_smul] at hmap
  have hG : Measurable fun p : ℝ × (ℝ × ℝ) =>
      g fun b => p.1 * (v b / eucl v) + (p.2.1 * e₁ b + p.2.2 * e₂ b) :=
    hg.comp (by fun_prop)
  have hlin : Measurable (Matrix.toLin' M) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  calc ∫⁻ k, g k = ∫⁻ k, g k ∂Measure.map (Matrix.toLin' M) volume := by rw [hmap]
    _ = ∫⁻ x, g (Matrix.toLin' M x) := lintegral_map hg hlin
    _ = ∫⁻ x : Fin 3 → ℝ, (fun p : ℝ × (ℝ × ℝ) =>
          g fun b => p.1 * (v b / eucl v) + (p.2.1 * e₁ b + p.2.2 * e₂ b)) (x 2, (x 0, x 1)) := by
        refine lintegral_congr fun x => ?_
        simp only
        congr 1
        funext b
        rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        simp [M]
        ring
    _ = ∫⁻ p : ℝ × (ℝ × ℝ), g fun b => p.1 * (v b / eucl v) + (p.2.1 * e₁ b + p.2.2 * e₂ b) :=
        measurePreserving_split.lintegral_comp hG
    _ = _ := lintegral_prod _ hG.aemeasurable

/-! ### Polar coordinates -/

theorem lintegral_polar {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal r * F (r * Real.cos θ, r * Real.sin θ) := by
  have h : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (p.1 * Real.cos p.2,
      p.1 * Real.sin p.2) := by
    refine Measurable.mul (by fun_prop) (hF.comp (by fun_prop))
  rw [← lintegral_comp_polarCoord_symm F, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, ← lintegral_prod _ h.aemeasurable]
  rfl

theorem cos_image : Real.cos '' Set.Ioo 0 Real.pi = Set.Ioo (-1) 1 := by
  ext z
  constructor
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
    constructor
    · rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨h1.le, h2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ h2
    · rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h1.le, h2.le⟩ h1
  · rintro ⟨h1, h2⟩
    refine ⟨Real.arccos z, ⟨Real.arccos_pos.2 h2, ?_⟩, Real.cos_arccos h1.le h2.le⟩
    refine lt_of_le_of_ne (Real.arccos_le_pi z) fun h => ?_
    rw [Real.arccos_eq_pi] at h
    linarith

theorem lintegral_cos (h : ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ θ in Set.Ioo 0 Real.pi, ENNReal.ofReal (Real.sin θ) * h (Real.cos θ) (Real.sin θ) =
      ∫⁻ z in Set.Ioo (-1 : ℝ) 1, h z √(1 - z ^ 2) := by
  rw [← cos_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.injOn_cos.mono Set.Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  rw [abs_neg, abs_of_pos (Real.sin_pos_of_mem_Ioo hθ),
    ← Real.sin_eq_sqrt_one_sub_cos_sq hθ.1.le hθ.2.le]

/-- Spherical coordinates in the half plane: `ρ dρ dx = r² dr dz` for `x = r z`,
`ρ = r √(1 - z²)`. -/
theorem lintegral_half_plane {H : ℝ → ℝ → ℝ≥0∞} (hH : Measurable fun p : ℝ × ℝ => H p.1 p.2) :
    ∫⁻ x : ℝ, ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * H x ρ =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
        ∫⁻ z in Set.Ioo (-1 : ℝ) 1, H (r * z) (r * √(1 - z ^ 2)) := by
  let K : ℝ × ℝ → ℝ≥0∞ :=
    {p : ℝ × ℝ | 0 < p.2}.indicator fun p => ENNReal.ofReal p.2 * H p.1 p.2
  have hK : Measurable K := by
    refine Measurable.indicator (Measurable.mul (by fun_prop) hH) ?_
    exact measurableSet_lt measurable_const measurable_snd
  have h1 : ∫⁻ x : ℝ, ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * H x ρ = ∫⁻ p, K p := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hK.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_indicator measurableSet_Ioi]
    rfl
  rw [h1, lintegral_polar hK]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  rw [← lintegral_cos fun c s => H (r * c) (r * s), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun θ => ?_
  by_cases hθ : θ ∈ Set.Ioo 0 Real.pi
  · have hs := Real.sin_pos_of_mem_Ioo hθ
    have hθ' : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ']
    have hp : (r * Real.cos θ, r * Real.sin θ) ∈ {p : ℝ × ℝ | 0 < p.2} := mul_pos hr hs
    simp only [K]
    rw [Set.indicator_of_mem hp, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 2
    ring
  · rw [Set.indicator_of_notMem hθ]
    by_cases hθ' : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hθ']
      have h2 : θ ≤ 0 := not_lt.1 fun h => hθ ⟨h, hθ'.2⟩
      have h3 := Real.sin_nonpos_of_nonpos_of_neg_pi_le h2 hθ'.1.le
      simp only [K]
      rw [Set.indicator_of_notMem, mul_zero]
      exact not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hr.le h3)
    · rw [Set.indicator_of_notMem hθ']

/-! ### Spherical coordinates -/

/-- The measure `r² dr` on the half line. -/
def radial : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity fun r => ENNReal.ofReal (r ^ 2)

/-- The azimuth, Lebesgue measure on `(-π, π)`. -/
def azimuth : Measure ℝ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)

/-- The cosine of the polar angle, Lebesgue measure on `(-1, 1)`. -/
def cosine : Measure ℝ := volume.restrict (Set.Ioo (-1) 1)

instance : SigmaFinite radial := by
  unfold radial
  exact SigmaFinite.withDensity_ofReal _

instance : IsFiniteMeasure azimuth := by unfold azimuth; infer_instance

instance : IsFiniteMeasure cosine := by unfold cosine; infer_instance

/-- The point with radius `r`, azimuth `φ` and cosine `z` of the polar angle. -/
def sph (v e₁ e₂ : Fin 3 → ℝ) (p : (ℝ × ℝ) × ℝ) : Mom :=
  fun b => p.1.1 * direction v e₁ e₂ p.2 p.1.2 b

theorem continuous_sph (v e₁ e₂ : Fin 3 → ℝ) : Continuous (sph v e₁ e₂) := by
  unfold sph direction; fun_prop

theorem map_sph {v e₁ e₂ : Fin 3 → ℝ} (hv : IsFrame v e₁ e₂) (h0 : 0 < eucl v) :
    MeasurePreserving (sph v e₁ e₂) ((radial.prod azimuth).prod cosine) volume := by
  refine ⟨(continuous_sph v e₁ e₂).measurable, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  have hgs : Measurable fun p => g (sph v e₁ e₂ p) := hg.comp (continuous_sph v e₁ e₂).measurable
  rw [lintegral_map hg (continuous_sph v e₁ e₂).measurable, lintegral_prod _ hgs.aemeasurable]
  have hin : Measurable fun p : ℝ × ℝ => ∫⁻ z, g (sph v e₁ e₂ (p, z)) ∂cosine :=
    hgs.lintegral_prod_right'
  rw [lintegral_prod_symm _ hin.aemeasurable, lintegral_frame hv h0 hg]
  have hG : Measurable fun p : (ℝ × ℝ) × ℝ => g fun b => p.1.1 * (v b / eucl v) +
      (p.2 * Real.cos p.1.2 * e₁ b + p.2 * Real.sin p.1.2 * e₂ b) := hg.comp (by fun_prop)
  have h1 : ∀ x : ℝ, ∫⁻ y : ℝ × ℝ, g (fun b => x * (v b / eucl v) + (y.1 * e₁ b + y.2 * e₂ b)) =
      ∫⁻ φ, (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * g (fun b => x * (v b / eucl v) +
        (ρ * Real.cos φ * e₁ b + ρ * Real.sin φ * e₂ b))) ∂azimuth := by
    intro x
    have h2 : Measurable fun y : ℝ × ℝ =>
        g fun b => x * (v b / eucl v) + (y.1 * e₁ b + y.2 * e₂ b) := hg.comp (by fun_prop)
    rw [lintegral_polar h2, lintegral_lintegral_swap]
    · rfl
    · refine Measurable.aemeasurable (Measurable.mul (by fun_prop) (hg.comp ?_))
      fun_prop
  simp_rw [h1]
  have h3 : Measurable (Function.uncurry fun (x φ : ℝ) => ∫⁻ ρ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ρ * g fun b => x * (v b / eucl v) +
        (ρ * Real.cos φ * e₁ b + ρ * Real.sin φ * e₂ b)) := by
    refine Measurable.lintegral_prod_right' (f := fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal p.2 *
      g fun b => p.1.1 * (v b / eucl v) +
        (p.2 * Real.cos p.1.2 * e₁ b + p.2 * Real.sin p.1.2 * e₂ b)) ?_
    exact Measurable.mul (by fun_prop) hG
  rw [lintegral_lintegral_swap h3.aemeasurable]
  · refine lintegral_congr fun φ => ?_
    rw [lintegral_half_plane (H := fun x ρ => g fun b => x * (v b / eucl v) +
        (ρ * Real.cos φ * e₁ b + ρ * Real.sin φ * e₂ b)) (hg.comp (by fun_prop)), radial,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)]
    · refine lintegral_congr fun r => ?_
      simp only [Pi.mul_apply]
      congr 1
      refine lintegral_congr fun z => ?_
      congr 1
      funext b
      simp only [sph, direction]
      ring
    · exact hin.comp (by fun_prop : Measurable fun r : ℝ => (r, φ))

end LandauDrag.Drag
