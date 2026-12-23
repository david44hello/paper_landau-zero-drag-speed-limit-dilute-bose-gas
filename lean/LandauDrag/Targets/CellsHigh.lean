-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.CellsField

@[expose] public section

/-!
# The clipped observable on one vector and its average over the centres

For a symmetric function `ξ` and a set of configurations on which all counts near the centre are at
most `C D`, the observable cut to this set is bounded by a sum over the unit cells near the centre
of the count penalty, the excitation number of the cell and the norm of `ξ`. A cell is near a
fraction of order `E⁻³` of the centres. The second part collects the rules for the averages, the
translation of the observable and the limits of the scales.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.CellAux

open LinearAux

variable {L : ℝ} [Fact (0 < L)] {E k N : ℕ} {β : Fin 3 → ℕ} {R B : ℝ} {f : (Fin 3 → ℝ) → ℝ}
  {y : Fin 3 → ℝ}

/-! ### One centre -/

/-- The cost of the unit cell `δ` of the box `β` on the vector `ξ`. -/
def cellCost (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) (ξ : H (L := L) N) (δ : Fin 3 → Fin E) : ℝ≥0∞ :=
  countMean (cell L 1 (subCell E β δ)) (fun n => D * hh (n / D - 1)) ξ +
    (ENNReal.ofReal (⟪ξ, nPlus 1 (subCell E β δ) N ξ⟫_ℂ).re + ‖ξ‖ₑ ^ 2)

theorem enorm_ofReal_mul_sq (t : ℝ) (z : ℂ) :
    ‖(t : ℂ) * z‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) * ‖z‖ₑ ^ 2 := by
  rw [enorm_mul, mul_pow, enorm_sq_eq_ofReal (t : ℂ), Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem hh_nonneg (s : ℝ) : 0 ≤ hh s := by rw [hh]; positivity

/-- Below the clipping level the square of the fluctuation is bounded by the count penalty. -/
theorem sq_le_penalty {C D n : ℝ} (hC : 0 < C) (hD : 0 < D) (hn : 0 ≤ n) (h : n ≤ C * D) :
    D⁻¹ * (n - D) ^ 2 ≤ (2 + C) * (D * hh (n / D - 1)) := by
  set s : ℝ := n / D - 1 with hs
  have h1 : n - D = D * s := by rw [hs]; field_simp
  have h2 : 0 ≤ n / D := by positivity
  have h3 : n / D ≤ C := by rwa [div_le_iff₀ hD]
  have h4 : |s| ≤ 1 + C := by rw [abs_le]; constructor <;> linarith
  have h5 : s ^ 2 ≤ (2 + C) * hh s := by
    rw [hh, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg s]
  have h6 : D⁻¹ * (D * s) ^ 2 = D * s ^ 2 := by field_simp
  rw [h1, h6]
  calc D * s ^ 2 ≤ D * ((2 + C) * hh s) := by gcongr
    _ = _ := by ring

theorem measurableSet_countLe {A : Set (Torus L)} (hA : MeasurableSet A) (M : ℝ) :
    MeasurableSet {x : Config L N | (countIn A x : ℝ) ≤ M} :=
  (measurable_countIn hA) (MeasurableSet.of_discrete (s := {n : ℕ | (n : ℝ) ≤ M}))

section Point

variable (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
  (hy : y ∈ centres E β)

include hf hR hL hβ hy

/-- The remainder of one cell on one vector. -/
theorem remainder_cell (hB : 0 < B) {ξ : H (L := L) N} (h : IsBosonic volume ξ) {M : ℝ}
    (hM : 0 ≤ M) (δ : Fin 3 → Fin E) :
    ‖cut {x : Config L N | (countIn (cell L 1 (subCell E β δ)) x : ℝ) ≤ M}
        (measurableSet_countLe (measurableSet_cell _ _) M)
        (∑ i, gAt (bm_cellRest (L := L) hf hR hL hβ hy δ) i ξ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (9 * M * (2 * B) ^ 2) *
        (ENNReal.ofReal (⟪ξ, nPlus 1 (subCell E β δ) N ξ⟫_ℂ).re + ‖ξ‖ₑ ^ 2) := by
  have h1 : ∀ hs, ‖cut {x : Config L N |
      (countIn (cell L ((1 : ℕ) : ℝ) (subCell E β δ)) x : ℝ) ≤ M} hs
        (∑ i, gAt (bm_cellRest (L := L) hf hR hL hβ hy δ) i ξ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (9 * M * (2 * B) ^ 2) *
        (ENNReal.ofReal (⟪ξ, nPlus 1 (subCell E β δ) N ξ⟫_ℂ).re + ‖ξ‖ₑ ^ 2) := fun hs => by
    refine remainder_le (norm_const_mode hL (subCell_lt hβ δ))
      (bm_cellRest (L := L) hf hR hL hβ hy δ) (fun t => Complex.conj_ofReal _) (fun t ht => ?_)
      (by positivity) (fun t => ?_) (cellRest_mean hf hR hL hβ hy δ) h hM hs
    · rw [cell_one] at ht
      rw [cellRest, Set.indicator_of_notMem ht, Complex.ofReal_zero]
    · rw [Complex.norm_real]
      exact abs_cellRest_le hf hR hL hβ hy δ t
  rw [cell_one] at h1
  exact h1 _

/-- **The clipped observable on one vector.** -/
theorem clipped_point (hR0 : 0 < R) (hB : 0 < B) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) {S : Set (Config L N)} (hS : MeasurableSet S)
    (hclip : ∀ x ∈ S, ∀ δ ∈ nearCells L E β R y,
      (countIn (cell L 1 (subCell E β δ)) x : ℝ) ≤ C * D) :
    ‖cut S hS (fieldOp D (shift f y) ξ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * (2 * R + 3) ^ 3 * (B ^ 2 * (2 + C) + 36 * C * B ^ 2)) *
        ∑ δ ∈ nearCells L E β R y, cellCost D E β ξ δ := by
  set K : ℝ := (2 * R + 3) ^ 3 with hK
  have hK0 : 0 ≤ K := by positivity
  set Z : (Fin 3 → Fin E) → H (L := L) N := fun δ =>
    cut {x : Config L N | (countIn (cell L 1 (subCell E β δ)) x : ℝ) ≤ C * D}
      (measurableSet_countLe (measurableSet_cell _ _) _)
      (∑ i, gAt (bm_cellRest (L := L) hf hR hL hβ hy δ) i ξ) with hZ
  set w : (Fin 3 → Fin E) → Config L N → ℝ := fun δ x =>
    D * hh ((countIn (cell L 1 (subCell E β δ)) x : ℝ) / D - 1) with hw
  have hw0 : ∀ δ x, 0 ≤ w δ x := fun δ x => mul_nonneg hD.le (hh_nonneg _)
  have hZae : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))), ∀ δ,
      (countIn (cell L 1 (subCell E β δ)) x : ℝ) ≤ C * D →
        Z δ x = ((∑ j, cellRest L E β (shift f y) δ (x j) : ℝ) : ℂ) * ξ x := by
    refine ae_all_iff.2 fun δ => ?_
    filter_upwards [cut_coe _ (measurableSet_countLe (N := N)
        (measurableSet_cell (L := L) 1 (subCell E β δ)) (C * D))
        (∑ i, gAt (bm_cellRest (L := L) hf hR hL hβ hy δ) i ξ),
      Lp.coeFn_fun_finsetSum Finset.univ
        fun i : Fin N => gAt (bm_cellRest (L := L) hf hR hL hβ hy δ) i ξ,
      ae_all_iff.2 fun i : Fin N =>
        mulOp_coe ((bm_cellRest (L := L) hf hR hL hβ hy δ).eval i) ξ] with x h1 h2 h3 hx
    have h4 : ∀ i : Fin N, gAt (bm_cellRest (L := L) hf hR hL hβ hy δ) i ξ x =
        (cellRest L E β (shift f y) δ (x i) : ℂ) * ξ x := h3
    rw [hZ]
    simp only
    rw [h1, Set.indicator_of_mem (show x ∈ {x : Config L N |
      (countIn (cell L 1 (subCell E β δ)) x : ℝ) ≤ C * D} from hx), h2,
      Finset.sum_congr rfl fun i _ => h4 i, ← Finset.sum_mul, Complex.ofReal_sum]
  -- the pointwise estimate
  have hpt : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ‖cut S hS (fieldOp D (shift f y) ξ) x‖ₑ ^ 2 ≤ ∑ δ ∈ nearCells L E β R y,
        (ENNReal.ofReal (2 * K * (B ^ 2 * (2 + C))) * (ENNReal.ofReal (w δ x) * ‖ξ x‖ₑ ^ 2) +
          ENNReal.ofReal (2 * K * D⁻¹) * ‖Z δ x‖ₑ ^ 2) := by
    filter_upwards [cut_coe S hS (fieldOp D (shift f y) ξ),
      mulOp_coe (bm_field (L := L) (N := N) D (isTest_shift hf.1 y)) ξ, hZae] with x h1 h2 h3
    have h2' : fieldOp D (shift f y) ξ x = (field D (shift f y) x : ℂ) * ξ x := h2
    rw [h1]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, h2']
      set a : (Fin 3 → Fin E) → ℝ := fun δ => cellMean L E β (shift f y) δ *
        (countIn (cell L 1 (subCell E β δ)) x - D) with ha
      set b : (Fin 3 → Fin E) → ℝ := fun δ => ∑ j, cellRest L E β (shift f y) δ (x j) with hb
      have h4 : field D (shift f y) x ^ 2 ≤ ∑ δ ∈ nearCells L E β R y,
          (2 * K * (B ^ 2 * (2 + C)) * w δ x + 2 * K * D⁻¹ * b δ ^ 2) := by
        have h5 : field D (shift f y) x = (√D)⁻¹ * ∑ δ ∈ nearCells L E β R y, (a δ + b δ) :=
          field_eq_sum hf hR hL hβ hy D x
        have h6 : (√D)⁻¹ ^ 2 = D⁻¹ := by rw [inv_pow, Real.sq_sqrt hD.le]
        have h7 : (∑ δ ∈ nearCells L E β R y, (a δ + b δ)) ^ 2 ≤
            K * ∑ δ ∈ nearCells L E β R y, (a δ + b δ) ^ 2 :=
          sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right
            (card_nearCells_le hR0 hR hL hβ hy) (Finset.sum_nonneg fun δ _ => sq_nonneg _))
        rw [h5, mul_pow, h6]
        refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun δ hδ => ?_
        have h8 := sq_le_penalty hC hD (Nat.cast_nonneg _) (hclip x hx δ hδ)
        have h9 : cellMean L E β (shift f y) δ ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_cellMean_le hf hR hL hβ hy δ) 2
        have h10 : D⁻¹ * a δ ^ 2 ≤ B ^ 2 * (2 + C) * w δ x := by
          calc D⁻¹ * a δ ^ 2 = cellMean L E β (shift f y) δ ^ 2 *
                (D⁻¹ * (countIn (cell L 1 (subCell E β δ)) x - D) ^ 2) := by rw [ha]; ring
            _ ≤ B ^ 2 * ((2 + C) * w δ x) := by
                refine mul_le_mul h9 h8 (by positivity) (sq_nonneg _)
            _ = _ := by ring
        have h11 : (a δ + b δ) ^ 2 ≤ 2 * (a δ ^ 2 + b δ ^ 2) := by nlinarith [sq_nonneg (a δ - b δ)]
        calc D⁻¹ * (K * (a δ + b δ) ^ 2) ≤ D⁻¹ * (K * (2 * (a δ ^ 2 + b δ ^ 2))) := by gcongr
          _ = 2 * K * (D⁻¹ * a δ ^ 2) + 2 * K * D⁻¹ * b δ ^ 2 := by ring
          _ ≤ 2 * K * (B ^ 2 * (2 + C) * w δ x) + 2 * K * D⁻¹ * b δ ^ 2 := by gcongr
          _ = _ := by ring
      have hsq : ∀ t : ℝ, ‖((t : ℝ) : ℂ) * ξ x‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) * ‖ξ x‖ₑ ^ 2 :=
        fun t => enorm_ofReal_mul_sq t _
      rw [hsq]
      refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal h4) _).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_sum_of_nonneg fun δ _ => add_nonneg
        (mul_nonneg (by positivity) (hw0 δ x)) (by positivity), Finset.sum_mul]
      refine Finset.sum_congr rfl fun δ hδ => ?_
      have hbδ : ∑ j, cellRest L E β (shift f y) δ (x j) = b δ := rfl
      rw [h3 δ (hclip x hx δ hδ), hsq, hbδ,
        ENNReal.ofReal_add (mul_nonneg (by positivity) (hw0 δ x)) (by positivity),
        ENNReal.ofReal_mul (p := 2 * K * (B ^ 2 * (2 + C))) (by positivity),
        ENNReal.ofReal_mul (p := 2 * K * D⁻¹) (by positivity)]
      ring
    · rw [Set.indicator_of_notMem hx]
      simp
  have hm1 : ∀ δ, AEMeasurable (fun x : Config L N => ENNReal.ofReal (2 * K * (B ^ 2 * (2 + C))) *
      (ENNReal.ofReal (w δ x) * ‖ξ x‖ₑ ^ 2)) (Measure.pi fun _ : Fin N => volume) := fun δ => by
    refine (AEMeasurable.mul ?_ ((Lp.aestronglyMeasurable ξ).enorm.pow_const 2)).const_mul _
    have h1 : Measurable fun n : ℕ => ENNReal.ofReal (D * hh ((n : ℝ) / D - 1)) :=
      Measurable.of_discrete
    exact (h1.comp (measurable_countIn (measurableSet_cell 1 (subCell E β δ)))).aemeasurable
  have hm2 : ∀ δ, AEMeasurable (fun x : Config L N => ENNReal.ofReal (2 * K * D⁻¹) * ‖Z δ x‖ₑ ^ 2)
      (Measure.pi fun _ : Fin N => volume) := fun δ =>
    ((Lp.aestronglyMeasurable (Z δ)).enorm.pow_const 2).const_mul _
  have hm3 : ∀ δ, AEMeasurable (fun x : Config L N =>
      ENNReal.ofReal (2 * K * (B ^ 2 * (2 + C))) * (ENNReal.ofReal (w δ x) * ‖ξ x‖ₑ ^ 2) +
        ENNReal.ofReal (2 * K * D⁻¹) * ‖Z δ x‖ₑ ^ 2) (Measure.pi fun _ : Fin N => volume) :=
    fun δ => (hm1 δ).add (hm2 δ)
  rw [enorm_sq_eq_lintegral]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_finsetSum' _ fun δ _ => hm3 δ, Finset.mul_sum]
  refine Finset.sum_le_sum fun δ _ => ?_
  rw [lintegral_add_left' (hm1 δ), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← enorm_sq_eq_lintegral]
  have h1 := remainder_cell hf hR hL hβ hy hB h (M := C * D) (by positivity) δ
  set r : ℝ≥0∞ := ENNReal.ofReal (⟪ξ, nPlus 1 (subCell E β δ) N ξ⟫_ℂ).re + ‖ξ‖ₑ ^ 2 with hr
  have h2 : ENNReal.ofReal (2 * K * D⁻¹) * ‖Z δ‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * K * (36 * C * B ^ 2)) * r := by
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
    ring
  have h3 : ∫⁻ x, ENNReal.ofReal (w δ x) * ‖ξ x‖ₑ ^ 2 ∂(Measure.pi fun _ : Fin N => volume) =
      countMean (cell L 1 (subCell E β δ)) (fun n => D * hh (n / D - 1)) ξ := rfl
  rw [h3]
  calc _ ≤ ENNReal.ofReal (2 * K * (B ^ 2 * (2 + C))) *
          countMean (cell L 1 (subCell E β δ)) (fun n => D * hh (n / D - 1)) ξ +
        ENNReal.ofReal (2 * K * (36 * C * B ^ 2)) * r := by gcongr
    _ ≤ ENNReal.ofReal (2 * K * (B ^ 2 * (2 + C) + 36 * C * B ^ 2)) *
          countMean (cell L 1 (subCell E β δ)) (fun n => D * hh (n / D - 1)) ξ +
        ENNReal.ofReal (2 * K * (B ^ 2 * (2 + C) + 36 * C * B ^ 2)) * r := by
        have e1 : 0 ≤ B ^ 2 * (2 + C) := by positivity
        have e2 : 0 ≤ 36 * C * B ^ 2 := by positivity
        gcongr
        · linarith
        · linarith
    _ = _ := by rw [← mul_add]; rfl

end Point

/-! ### The average over the centres -/

theorem volume_centres (E : ℕ) (β : Fin 3 → ℕ) :
    volume (centres E β) = ENNReal.ofReal ((E : ℝ) - 2 * √E) ^ 3 := by
  have h1 : centres E β = Set.univ.pi fun b => Set.Ioo (-(1 / 2) + (E : ℝ) * β b + √E)
      (-(1 / 2) + (E : ℝ) * (β b + 1) - √E) := by
    ext y; simp [centres]
  rw [h1, Real.volume_pi_Ioo, Finset.prod_congr rfl fun b _ => by
    rw [show -(1 / 2) + (E : ℝ) * (β b + 1) - √E - (-(1 / 2) + (E : ℝ) * β b + √E) =
      (E : ℝ) - 2 * √E by ring], Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem half_le {E : ℕ} (hE : (16 : ℝ) ≤ E) : (E : ℝ) / 2 ≤ E - 2 * √E := by
  have h1 : √(E : ℝ) ≤ E / 4 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

theorem volume_centres_ne_zero (hE : (16 : ℝ) ≤ E) (β : Fin 3 → ℕ) :
    volume (centres E β) ≠ 0 := by
  rw [volume_centres]
  exact pow_ne_zero _ (ENNReal.ofReal_pos.2 (by linarith [half_le hE])).ne'

theorem volume_centres_ne_top (E : ℕ) (β : Fin 3 → ℕ) : volume (centres E β) ≠ ∞ := by
  rw [volume_centres]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem measurableSet_centres (E : ℕ) (β : Fin 3 → ℕ) : MeasurableSet (centres E β) := by
  have h1 : centres E β = Set.univ.pi fun b => Set.Ioo (-(1 / 2) + (E : ℝ) * β b + √E)
      (-(1 / 2) + (E : ℝ) * (β b + 1) - √E) := by
    ext y; simp [centres]
  rw [h1]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem inv_volume_centres_le (hE : (16 : ℝ) ≤ E) (β : Fin 3 → ℕ) :
    (volume (centres E β))⁻¹ ≤ ENNReal.ofReal (8 * ((E : ℝ) ^ 3)⁻¹) := by
  have hE0 : (0 : ℝ) < E := by linarith
  have h1 : ENNReal.ofReal (((E : ℝ) / 2) ^ 3) ≤ volume (centres E β) := by
    rw [volume_centres, ENNReal.ofReal_pow (by positivity)]
    gcongr
    exact half_le hE
  refine (ENNReal.inv_le_inv.2 h1).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp
  norm_num

/-- **The average over the centres of one box.** A unit cell is near a fraction of order `E⁻³` of
the centres. -/
theorem clipped_box (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hE : (16 : ℝ) ≤ E) (hR0 : 0 < R) (hB : 0 < B) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) {S : (Fin 3 → ℝ) → Set (Config L N)}
    (hS : ∀ y, MeasurableSet (S y))
    (hclip : ∀ y ∈ centres E β, ∀ x ∈ S y, ∀ δ ∈ nearCells L E β R y,
      (countIn (cell L 1 (subCell E β δ)) x : ℝ) ≤ C * D) :
    (volume (centres E β))⁻¹ * ∫⁻ y in centres E β,
        ‖cut (S y) (hS y) (fieldOp D (shift f y) ξ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (8 * (2 * (R + 1)) ^ 3 *
          (2 * (2 * R + 3) ^ 3 * (B ^ 2 * (2 + C) + 36 * C * B ^ 2))) *
        (ENNReal.ofReal (((E : ℝ) ^ 3)⁻¹) * ∑ δ : Fin 3 → Fin E, cellCost D E β ξ δ) := by
  set K : ℝ := 2 * (2 * R + 3) ^ 3 * (B ^ 2 * (2 + C) + 36 * C * B ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hE0 : (0 : ℝ) < E := by linarith
  set T : (Fin 3 → Fin E) → Set (Fin 3 → ℝ) := fun δ =>
    Set.Icc (fun a => ((subCell E β δ a : ℕ) : ℝ) - (R + 1))
      fun a => ((subCell E β δ a : ℕ) : ℝ) + (R + 1) with hT
  have h1 : ∀ y ∈ centres E β, ‖cut (S y) (hS y) (fieldOp D (shift f y) ξ)‖ₑ ^ 2 ≤
      ENNReal.ofReal K * ∑ δ : Fin 3 → Fin E, (T δ).indicator (fun _ => cellCost D E β ξ δ) y := by
    intro y hy
    refine (clipped_point hf hR hL hβ hy hR0 hB hC hD h (hS y) (hclip y hy)).trans ?_
    refine mul_le_mul_right ?_ _
    calc _ ≤ ∑ δ ∈ nearCells L E β R y, (T δ).indicator (fun _ => cellCost D E β ξ δ) y := by
          refine Finset.sum_le_sum fun δ hδ => ?_
          rw [Set.indicator_of_mem]
          have h2 := fun a => abs_le.1 (near_of_mem hR hL hβ hy hδ a)
          exact ⟨fun a => by simp only; linarith [(h2 a).2], fun a => by
            simp only; linarith [(h2 a).1]⟩
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 : ∫⁻ y in centres E β, ‖cut (S y) (hS y) (fieldOp D (shift f y) ξ)‖ₑ ^ 2 ≤
      ENNReal.ofReal K * (ENNReal.ofReal ((2 * (R + 1)) ^ 3) *
        ∑ δ : Fin 3 → Fin E, cellCost D E β ξ δ) := by
    refine (setLIntegral_mono' (measurableSet_centres E β) h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans ?_) _
    rw [lintegral_finsetSum _ fun δ _ => measurable_const.indicator measurableSet_Icc,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun δ _ => ?_
    rw [lintegral_indicator_const measurableSet_Icc, volume_ball (by linarith), mul_comm]
  refine (mul_le_mul' (inv_volume_centres_le hE β) h2).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8 * (2 * (R + 1)) ^ 3),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
  ring

/-- The sum of the costs over the unit cells of a box. -/
theorem sum_cellCost_le (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) (D : ℝ)
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    ∑ δ : Fin 3 → Fin E, cellCost D E β ξ δ ≤
      256 * ((∑' q : {q : Fin 3 → ℕ // q ≠ 0}, ENNReal.ofReal (min (freq E q ^ 2) 1) *
          occMean (mode E β q) ξ) +
        ∑ δ : Fin 3 → Fin E, countMean (cell L 1 fun a => E * β a + δ a)
          (fun n => D * hh (n / D - 1)) ξ) + ENNReal.ofReal ((E : ℝ) ^ 3) * ‖ξ‖ₑ ^ 2 := by
  have h1 := sum_nPlus_le hE hL hβ h
  have h2 : ∑ _δ : Fin 3 → Fin E, ‖ξ‖ₑ ^ 2 = ENNReal.ofReal ((E : ℝ) ^ 3) * ‖ξ‖ₑ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  set cs := ∑ δ : Fin 3 → Fin E, countMean (cell L 1 fun a => E * β a + δ a)
    (fun n => D * hh (n / D - 1)) ξ with hcs
  have h3 : ∑ δ : Fin 3 → Fin E, cellCost D E β ξ δ = cs +
      (∑ δ : Fin 3 → Fin E, ENNReal.ofReal (⟪ξ, nPlus 1 (subCell E β δ) N ξ⟫_ℂ).re +
        ENNReal.ofReal ((E : ℝ) ^ 3) * ‖ξ‖ₑ ^ 2) := by
    rw [← h2, ← Finset.sum_add_distrib, hcs, ← Finset.sum_add_distrib]
    rfl
  rw [h3, mul_add, ← add_assoc, add_comm cs]
  gcongr
  exact le_mul_of_one_le_left bot_le (by norm_num)

/-! ### Rules for the averages -/

omit [Fact (0 < L)] in
theorem boxAvg_mono {F G : (Fin 3 → ℕ) → ℝ≥0∞} (h : ∀ β, (∀ b, β b < k) → F β ≤ G β) :
    boxAvg k F ≤ boxAvg k G :=
  mul_le_mul_right (Finset.sum_le_sum fun β _ => h _ fun b => (β b).2) _

theorem boxAvg_add (F G : (Fin 3 → ℕ) → ℝ≥0∞) :
    boxAvg k (fun β => F β + G β) = boxAvg k F + boxAvg k G := by
  rw [boxAvg, Finset.sum_add_distrib, mul_add]; rfl

theorem boxAvg_const_mul (c : ℝ≥0∞) (F : (Fin 3 → ℕ) → ℝ≥0∞) :
    boxAvg k (fun β => c * F β) = c * boxAvg k F := by
  rw [boxAvg, boxAvg, ← Finset.mul_sum]; ring

theorem boxAvg_const (hk : 0 < k) (c : ℝ≥0∞) : boxAvg k (fun _ => c) = c := by
  have hk3 : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  rw [boxAvg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.cast_pow]
  have h1 : ((k : ℝ≥0∞)) ^ 3 = ENNReal.ofReal ((k : ℝ) ^ 3) := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [h1, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hk3).ne' ENNReal.ofReal_ne_top, one_mul]

theorem centreAvg_mono {F G : (Fin 3 → ℕ) → (Fin 3 → ℝ) → ℝ≥0∞}
    (h : ∀ β, (∀ b, β b < k) → ∀ y ∈ centres E β, F β y ≤ G β y) :
    centreAvg E k F ≤ centreAvg E k G :=
  boxAvg_mono fun β hβ =>
    mul_le_mul_right (setLIntegral_mono' (measurableSet_centres E β) (h β hβ)) _

theorem centreAvg_fst (hE : (16 : ℝ) ≤ E) (F : (Fin 3 → ℕ) → ℝ≥0∞) :
    centreAvg E k (fun β _ => F β) = boxAvg k F := by
  rw [centreAvg]
  congr 1
  funext β
  rw [setLIntegral_const, mul_comm (F β), ← mul_assoc,
    ENNReal.inv_mul_cancel (volume_centres_ne_zero hE β) (volume_centres_ne_top E β), one_mul]

theorem centreAvg_add {F G : (Fin 3 → ℕ) → (Fin 3 → ℝ) → ℝ≥0∞}
    (hF : ∀ β, (∀ b, β b < k) → AEMeasurable (F β) (volume.restrict (centres E β))) :
    centreAvg E k (fun β y => F β y + G β y) = centreAvg E k F + centreAvg E k G := by
  rw [centreAvg, centreAvg, centreAvg, ← boxAvg_add]
  refine le_antisymm (boxAvg_mono fun β hβ => ?_) (boxAvg_mono fun β hβ => ?_) <;>
  · rw [lintegral_add_left' (hF β hβ), mul_add]

theorem centreAvg_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (F : (Fin 3 → ℕ) → (Fin 3 → ℝ) → ℝ≥0∞) :
    centreAvg E k (fun β y => c * F β y) = c * centreAvg E k F := by
  rw [centreAvg, centreAvg, ← boxAvg_const_mul]
  congr 1
  funext β
  rw [lintegral_const_mul' _ _ hc]; ring

/-! ### Translation of the observable and measurability in the centre -/

theorem periodize_translate (f : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) (t : Torus L) :
    periodize (shift f y) (t + toTorus y) = periodize f t := by
  have h1 : t + toTorus y = (toTorus ((fun a => rep (t a)) + y) : Torus L) := by
    funext a
    change t a + ((y a : ℝ) : AddCircle L) = ((rep (t a) + y a : ℝ) : AddCircle L)
    rw [AddCircle.coe_add]
    congr 1
    exact AddCircle.coe_equivIco.symm
  rw [h1, Evo.periodize_toTorus, periodize]
  refine tsum_congr fun z => ?_
  rw [shift]
  congr 1
  funext a
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- On a translation invariant vector the norm of the observable does not depend on the centre. -/
theorem norm_fieldOp_shift {Φ : H (L := L) N} (hΦ : ∀ z : Torus L, translate z Φ = Φ) (D : ℝ)
    (hf : IsTest f) (y : Fin 3 → ℝ) : ‖fieldOp D (shift f y) Φ‖ = ‖fieldOp D f Φ‖ := by
  have h1 : translate (toTorus y) (fieldOp D (shift f y) Φ) = fieldOp D f Φ := by
    have h2 : (fieldOp D (shift f y) Φ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => (field D (shift f y) x : ℂ) * Φ x := mulOp_coe (bm_field D (isTest_shift hf y)) Φ
    have h3 : (fieldOp D f Φ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => (field D f x : ℂ) * Φ x := mulOp_coe (bm_field D hf) Φ
    have h4 := Evo.translate_coe (toTorus y) Φ
    rw [hΦ] at h4
    ext1
    filter_upwards [Evo.translate_coe (toTorus y) (fieldOp D (shift f y) Φ),
      (Evo.measurePreserving_diag (toTorus y)).quasiMeasurePreserving.ae h2, h3, h4]
      with x h5 h6 h7 h8
    rw [h5, h6, h7, h8]
    congr 2
    rw [field, field, shift_integral]
    congr 2
    exact Finset.sum_congr rfl fun j _ => periodize_translate f y (x j)
  rw [← h1, LinearIsometry.norm_map]

theorem aemeasurable_centre (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k)
    (hβ : ∀ b, β b < k) (D : ℝ) (ξ : H (L := L) N) :
    AEMeasurable (fun y => ‖fieldOp D (shift f y) ξ‖ₑ ^ 2) (volume.restrict (centres E β)) := by
  set G : (Fin 3 → ℝ) × Config L N → ℝ := fun p =>
    (√D)⁻¹ * (∑ j, f ((fun a => rep (p.2 j a)) - p.1) - D * ∫ v, f v) with hG
  have hGm : Measurable G := by
    refine ((Finset.measurable_sum _ fun j _ => hf.1.1.continuous.measurable.comp ?_).sub
      measurable_const).const_mul _
    refine Measurable.sub ?_ measurable_fst
    exact measurable_pi_iff.2 fun a => measurable_rep.comp
      ((measurable_pi_apply a).comp ((measurable_pi_apply j).comp measurable_snd))
  have hm : Measurable fun p : (Fin 3 → ℝ) × Config L N => ENNReal.ofReal (G p ^ 2) *
      ‖ξ p.2‖ₑ ^ 2 :=
    (ENNReal.measurable_ofReal.comp (hGm.pow_const 2)).mul
      (((Lp.stronglyMeasurable ξ).measurable.comp measurable_snd).enorm.pow_const 2)
  have h1 : Measurable fun y => ∫⁻ x, ENNReal.ofReal (G (y, x) ^ 2) * ‖ξ x‖ₑ ^ 2
      ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := hm.lintegral_prod_right'
  refine h1.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_centres E β)] with y hy
  rw [enorm_sq_eq_lintegral]
  refine lintegral_congr_ae ?_
  have h2 : (fieldOp D (shift f y) ξ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => (field D (shift f y) x : ℂ) * ξ x := mulOp_coe (bm_field D (isTest_shift hf.1 y)) ξ
  filter_upwards [h2] with x hx
  have h3 : field D (shift f y) x = G (y, x) := by
    rw [field, shift_integral, hG]
    congr 2
    exact Finset.sum_congr rfl fun j _ => periodize_shift hf hR hL hβ hy (x j)
  rw [hx, h3, enorm_ofReal_mul_sq]

/-! ### The scales -/

theorem large_side {c u : ℝ} (hc : 0 < c) (hu : 0 < u) {p : ℝ → Prop}
    (hp : ∀ᶠ t in atTop, p t) : ∀ᶠ D : ℝ in atTop, ∀ E : ℕ, c * D ^ u ≤ E → p E := by
  have h1 : Tendsto (fun D : ℝ => c * D ^ u) atTop atTop :=
    (tendsto_rpow_atTop hu).const_mul_atTop hc
  filter_upwards [h1.eventually (eventually_forall_ge_atTop.2 hp)] with D hD E hE
  exact hD _ hE

theorem small_side (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, K * t ^ (-(1 / 5) : ℝ) ≤ ε := by
  have h1 := (tendsto_rpow_neg_atTop (y := 1 / 5) (by norm_num)).const_mul K
  rw [mul_zero] at h1
  exact (h1.eventually (gt_mem_nhds hε)).mono fun t ht => ht.le

theorem small_density {C u : ℝ} (hC : 0 < C) (hu' : u ≤ 1 / 1000) (K : ℝ) (hK : 0 ≤ K) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ D : ℝ in atTop, ∀ E : ℕ, (E : ℝ) ≤ C * D ^ u →
      K * (D⁻¹ * (E : ℝ) ^ (402 - 1 / 5 : ℝ)) ≤ ε := by
  have h1 := (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).const_mul
    (K * C ^ (402 - 1 / 5 : ℝ))
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with D hD hD1 E hE
  have hD0 : 0 < D := by linarith
  refine le_trans ?_ hD.le
  have h2 : (E : ℝ) ^ (402 - 1 / 5 : ℝ) ≤ C ^ (402 - 1 / 5 : ℝ) * D ^ (u * (402 - 1 / 5)) := by
    rw [Real.rpow_mul hD0.le, ← Real.mul_rpow hC.le (by positivity)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hE (by norm_num)
  have h3 : D⁻¹ * D ^ (u * (402 - 1 / 5)) ≤ D ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hD0]
    exact Real.rpow_le_rpow_of_exponent_le hD1 (by nlinarith)
  have h4 : 0 ≤ C ^ (402 - 1 / 5 : ℝ) := by positivity
  calc K * (D⁻¹ * (E : ℝ) ^ (402 - 1 / 5 : ℝ))
      ≤ K * (D⁻¹ * (C ^ (402 - 1 / 5 : ℝ) * D ^ (u * (402 - 1 / 5)))) := by gcongr
    _ = K * C ^ (402 - 1 / 5 : ℝ) * (D⁻¹ * D ^ (u * (402 - 1 / 5))) := by ring
    _ ≤ _ := by gcongr

theorem small_tail (K : ℝ) {b : ℝ} (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, K * (D * Real.exp (-(b * D))) ≤ ε := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).const_mul K
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with D hD
  rw [Real.rpow_one, neg_mul] at hD
  exact hD.le

end LandauDrag.CellAux
