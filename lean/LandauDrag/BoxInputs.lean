-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CountCommute
public import LandauDrag.Fock

@[expose] public section

/-!
# From the cited box estimate to the displays (2.1), (2.2), (2.3) and (2.5) of the paper

The paper averages over the boxes instead of summing over them and dividing by the volume.
For the quantities below the additional average over the centre `y` is trivial, because the
restricted vectors do not depend on the centre.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LandauDrag

variable {L : ℝ} [Fact (0 < L)]

/-- The average over the `k³` boxes. -/
def boxAvg (k : ℕ) (F : (Fin 3 → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal ((k : ℝ) ^ 3))⁻¹ * ∑ β : Fin 3 → Fin k, F fun a => β a

omit [Fact (0 < L)] in
/-- A sum over the boxes of at most `C L³ x` is an average of at most `C v x`, `v = E³`. -/
theorem boxAvg_le {E k : ℕ} (hk : 0 < k) (hL : L = E * k) (F : (Fin 3 → ℕ) → ℝ≥0∞) (C x : ℝ)
    (h : ∑ β : Fin 3 → Fin k, F (fun a => β a) ≤ ENNReal.ofReal (C * L ^ 3 * x)) :
    boxAvg k F ≤ ENNReal.ofReal (C * E ^ 3 * x) := by
  have hk3 : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  have h0 : ENNReal.ofReal ((k : ℝ) ^ 3) ≠ 0 := (ENNReal.ofReal_pos.2 hk3).ne'
  have hrw : C * L ^ 3 * x = (k : ℝ) ^ 3 * (C * E ^ 3 * x) := by rw [hL]; ring
  rw [hrw, ENNReal.ofReal_mul hk3.le] at h
  calc boxAvg k F ≤ (ENNReal.ofReal ((k : ℝ) ^ 3))⁻¹ *
        (ENNReal.ofReal ((k : ℝ) ^ 3) * ENNReal.ofReal (C * E ^ 3 * x)) :=
        mul_le_mul_right h _
    _ = ENNReal.ofReal (C * E ^ 3 * x) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]

/-- An expectation of a function of the box count, as a sum over the values of the count. -/
theorem countMean_eq_tsum (E : ℕ) (β : Fin 3 → ℕ) (w : ℕ → ℝ) {N : ℕ} (Φ : H (L := L) N) :
    countMean (cell L E β) w Φ =
      ∑' n : ℕ, ENNReal.ofReal (w n) * ‖cutCount E β {n} N Φ‖ₑ ^ 2 := by
  have hmeas : ∀ n : ℕ, MeasurableSet {x : Config L N | countIn (cell L E β) x ∈ ({n} : Set ℕ)} :=
    fun n => measurable_countIn (measurableSet_cell (E : ℝ) β) MeasurableSet.of_discrete
  have hterm : ∀ n : ℕ, ENNReal.ofReal (w n) * ‖cutCount E β {n} N Φ‖ₑ ^ 2 =
      ∫⁻ x, {x : Config L N | countIn (cell L E β) x ∈ ({n} : Set ℕ)}.indicator
        (fun x => ENNReal.ofReal (w n) * ‖Φ x‖ₑ ^ 2) x ∂Measure.pi fun _ : Fin N => volume := by
    intro n
    rw [enorm_sq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [cut_coe _ (hmeas n) Φ] with x hx
    rw [cutCount, hx]
    by_cases h : x ∈ {x : Config L N | countIn (cell L E β) x ∈ ({n} : Set ℕ)}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
  simp_rw [hterm]
  rw [← lintegral_tsum, countMean]
  · refine lintegral_congr fun x => ?_
    rw [tsum_eq_single (countIn (cell L E β) x)]
    · rw [Set.indicator_of_mem (by rfl)]
    · intro n hn
      exact Set.indicator_of_notMem (fun h => hn h.symm) _
  · intro n
    refine AEMeasurable.indicator ?_ (hmeas n)
    exact ((Lp.aestronglyMeasurable Φ).enorm.pow_const 2).const_mul _

theorem cutCount_opFun (F : ℝ → ℝ) (E : ℕ) (J : ℝ) (β : Fin 3 → ℕ) (S : Set ℕ) {N : ℕ}
    (Φ : H (L := L) N) :
    cutCount E β S N (opFun F (nLow E J β N) Φ) = opFun F (nLow E J β N) (cutCount E β S N Φ) :=
  (congrArg (fun A : H (L := L) N →L[ℂ] H (L := L) N => A Φ)
    (opFun_commute F (nLow_cutCount (L := L) E J β S N)).eq).symm

/-- A cutoff in the number of excitations does not raise the expectation of a nonnegative
function of the box count. -/
theorem countMean_piece_le (F : ℝ → ℝ) (hF : ∀ t, |F t| ≤ 1) (E : ℕ) (J : ℝ) (β : Fin 3 → ℕ)
    (S : Set ℕ) (w : ℕ → ℝ) {N : ℕ} (Φ : H (L := L) N) :
    countMean (cell L E β) w (piece F E J β S Φ) ≤
      countMean (cell L E β) w (cutCount E β S N Φ) := by
  rw [countMean_eq_tsum, countMean_eq_tsum]
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul_right ?_ _
  rw [piece, cutCount_opFun]
  gcongr
  have hF2 : ∀ t, |F t ^ 2| ≤ 1 := fun t => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hF t)
  have h := (opFun (fun t => F t ^ 2) (nLow (L := L) E J β N)).le_of_opNorm_le
    (norm_opFun_le _ _ hF2) (cutCount E β {n} N (cutCount E β S N Φ))
  rw [one_mul] at h
  exact enorm_le_iff_norm_le.2 h

/-- Restricting the count to `S` amounts to restricting the weight. -/
theorem countMean_cutCount_le (E : ℕ) (β : Fin 3 → ℕ) (S : Set ℕ) (w w' : ℕ → ℝ)
    (h : ∀ n ∈ S, w n ≤ w' n) {N : ℕ} (Φ : H (L := L) N) :
    countMean (cell L E β) w (cutCount E β S N Φ) ≤ countMean (cell L E β) w' Φ := by
  refine lintegral_mono_ae ?_
  filter_upwards [cut_coe {x : Config L N | countIn (cell L E β) x ∈ S}
    (measurable_countIn (measurableSet_cell (E : ℝ) β) (MeasurableSet.of_discrete (s := S))) Φ]
    with x hx
  rw [cutCount, hx]
  by_cases hS : x ∈ {x : Config L N | countIn (cell L E β) x ∈ S}
  · rw [Set.indicator_of_mem hS]
    gcongr
    exact h _ hS
  · rw [Set.indicator_of_notMem hS]; simp

/-- On the bounded middle range the function `hh` is comparable with the square. -/
theorem sq_le_hh {s : ℝ} (h1 : -(1 / 2) ≤ s) (h2 : s ≤ 5) : s ^ 2 ≤ 6 * hh s := by
  have habs : |s| ≤ 5 := abs_le.2 ⟨by linarith, h2⟩
  rw [hh, mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg s]

/-- **Display (2.1).** The weight outside the middle range and the variance of the box count on
the low piece. -/
theorem display_counts {E k N : ℕ} (hE : 0 < E) (hk : 0 < k) (hL : L = E * k) {D C : ℝ}
    (hD : 0 < D) (hC : 0 ≤ C) (X : BoxChoice) (hf : ∀ t, |X.f t| ≤ 1) (Φ : H (L := L) N)
    (h1 : sumCounts D E k Φ ≤ ENNReal.ofReal (C * L ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)))
    (h4 : sumOuter D E k Φ ≤ ENNReal.ofReal (C * L ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ))) :
    boxAvg k (fun β => ‖cutCount E β (middle D E)ᶜ N Φ‖ₑ ^ 2 +
        countMean (cell L E β) (fun n => (n / (D * E ^ 3) - 1) ^ 2)
          (piece X.f E X.J β (middle D E) Φ)) ≤
      ENNReal.ofReal (7 * C * D⁻¹ * (E : ℝ) ^ (-(1 / 5) : ℝ)) := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hv : 0 < D * (E : ℝ) ^ 3 := by positivity
  set x : ℝ := (E : ℝ) ^ (-(1 / 5) : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hLpos : 0 < L := Fact.out
  have houter : ∀ β : Fin 3 → ℕ, ‖cutCount E β (middle D E)ᶜ N Φ‖ₑ ^ 2 ≤
      ENNReal.ofReal (D * E ^ 3)⁻¹ * countMean (cell L E β) (fun n => n + D * E ^ 3)
        (cutCount E β (middle D E)ᶜ N Φ) := by
    intro β
    rw [enorm_sq_eq_lintegral, countMean, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine le_mul_of_one_le_left bot_le ?_
    rw [ENNReal.one_le_ofReal, inv_mul_eq_div, le_div_iff₀ hv, one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlow : ∀ β : Fin 3 → ℕ, countMean (cell L E β) (fun n => (n / (D * E ^ 3) - 1) ^ 2)
      (piece X.f E X.J β (middle D E) Φ) ≤
      ENNReal.ofReal (6 * (D * E ^ 3)⁻¹) * countMean (cell L E β)
        (fun n => D * E ^ 3 * hh (n / (D * E ^ 3) - 1)) Φ := by
    intro β
    refine (countMean_piece_le X.f hf E X.J β _ _ Φ).trans ?_
    have h := countMean_cutCount_le E β (middle D E) (fun n => ((n : ℝ) / (D * E ^ 3) - 1) ^ 2)
      (fun n => 6 * hh (n / (D * E ^ 3) - 1)) (fun n hn => ?_) Φ
    · refine h.trans (le_of_eq ?_)
      rw [countMean, countMean, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    · obtain ⟨hn1, hn2⟩ := hn
      refine sq_le_hh ?_ ?_
      · have : 1 / 2 ≤ (n : ℝ) / (D * E ^ 3) := by rw [le_div_iff₀ hv]; linarith
        linarith
      · have : (n : ℝ) / (D * E ^ 3) ≤ 6 := by rw [div_le_iff₀ hv]; linarith
        linarith
  have hsum : ∑ β : Fin 3 → Fin k,
      (‖cutCount E (fun a => (β a : ℕ)) (middle D E)ᶜ N Φ‖ₑ ^ 2 +
        countMean (cell L E fun a => (β a : ℕ)) (fun n => (n / (D * E ^ 3) - 1) ^ 2)
          (piece X.f E X.J (fun a => (β a : ℕ)) (middle D E) Φ)) ≤
      ENNReal.ofReal (7 * C * (D * E ^ 3)⁻¹ * L ^ 3 * x) := by
    calc _ ≤ ∑ β : Fin 3 → Fin k,
          (ENNReal.ofReal (D * E ^ 3)⁻¹ * countMean (cell L E fun a => (β a : ℕ))
              (fun n => n + D * E ^ 3) (cutCount E (fun a => (β a : ℕ)) (middle D E)ᶜ N Φ) +
            ENNReal.ofReal (6 * (D * E ^ 3)⁻¹) * countMean (cell L E fun a => (β a : ℕ))
              (fun n => D * E ^ 3 * hh (n / (D * E ^ 3) - 1)) Φ) :=
          Finset.sum_le_sum fun β _ => add_le_add (houter _) (hlow _)
      _ = ENNReal.ofReal (D * E ^ 3)⁻¹ * sumOuter D E k Φ +
            ENNReal.ofReal (6 * (D * E ^ 3)⁻¹) * sumCounts D E k Φ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      _ ≤ ENNReal.ofReal (D * E ^ 3)⁻¹ * ENNReal.ofReal (C * L ^ 3 * x) +
            ENNReal.ofReal (6 * (D * E ^ 3)⁻¹) * ENNReal.ofReal (C * L ^ 3 * x) := by
          gcongr
      _ = ENNReal.ofReal (7 * C * (D * E ^ 3)⁻¹ * L ^ 3 * x) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine (boxAvg_le hk hL _ (7 * C * (D * E ^ 3)⁻¹) x hsum).trans (le_of_eq ?_)
  congr 1
  field_simp

/-- **Display (2.2).** Kinetic energy and cell counts on the high piece. -/
theorem display_high {E k N : ℕ} (hk : 0 < k) (hL : L = E * k) {D C : ℝ}
    (X : BoxChoice) (Φ : H (L := L) N)
    (h2 : sumHigh X D E k Φ ≤ ENNReal.ofReal (C * L ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ))) :
    boxAvg k (fun β => (∑' q : {q : Fin 3 → ℕ // q ≠ 0}, ENNReal.ofReal (min (freq E q ^ 2) 1) *
          occMean (mode E β q) (piece X.h E X.J β (middle D E) Φ)) +
        ∑ δ : Fin 3 → Fin E, countMean (cell L 1 fun a => E * β a + δ a)
          (fun n => D * hh (n / D - 1)) (piece X.h E X.J β (middle D E) Φ)) ≤
      ENNReal.ofReal (C * E ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) :=
  boxAvg_le hk hL _ C _ h2

/-- **Display (2.3).** The number of excitations on the low piece. -/
theorem display_number {E k N : ℕ} (hE : 0 < E) (hk : 0 < k) (hL : L = E * k) {D C : ℝ}
    (X : BoxChoice) (Φ : H (L := L) N)
    (h3 : sumNumber X D E k Φ ≤ ENNReal.ofReal (C * L ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ))) :
    boxAvg k (fun β => excitations X.J E β (piece X.f E X.J β (middle D E) Φ)) ≤
      ENNReal.ofReal (C * E ^ 3 * (E : ℝ) ^ (2 - 1 / 5 : ℝ)) := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hpow : (E : ℝ) ^ (2 - 1 / 5 : ℝ) = (E : ℝ) ^ 2 * (E : ℝ) ^ (-(1 / 5) : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hE']; norm_num
  refine boxAvg_le hk hL _ C _ ?_
  have hsq : ENNReal.ofReal ((E : ℝ) ^ 2) * ENNReal.ofReal (((E : ℝ) ^ 2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  calc _ = ENNReal.ofReal ((E : ℝ) ^ 2) * sumNumber X D E k Φ := by
        rw [sumNumber, ← Finset.mul_sum, ← mul_assoc, hsq, one_mul]
    _ ≤ ENNReal.ofReal ((E : ℝ) ^ 2) * ENNReal.ofReal (C * L ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), hpow]; congr 1; ring

/-- **Display (2.5).** The quasiparticle energy on the low piece. -/
theorem display_quasi {E k N : ℕ} (hk : 0 < k) (hL : L = E * k) {D C : ℝ}
    (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (Φ : H (L := L) N)
    (h5 : sumQuasi X τ D E k Φ ≤ ENNReal.ofReal (C * L ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ))) :
    boxAvg k (fun β => ∑' n : middle D E,
      ∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * (n : ℕ)}, ENNReal.ofReal Real.pi⁻¹ *
        ∑' q : {q : Fin 3 → ℕ // q ≠ 0},
          ENNReal.ofReal (quasiEnergy (τ q) (‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q) /
            (if freq E q ≤ X.J / E then 1 else X.J)) *
          normSqF (quasiAnn (mode E β q) (τ q) (‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q) z
            (coherent (mode E β 0) z (piece X.f E X.J β {(n : ℕ)} Φ)))) ≤
      ENNReal.ofReal (C * E ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) :=
  boxAvg_le hk hL _ C _ h5

/-- The displays (2.1), (2.2), (2.3) and (2.5) of the paper for one vector `Φ`, with a common
constant `C`. -/
def PaperBoxDisplays (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (C D : ℝ) (E k : ℕ) {N : ℕ}
    (Φ : H (L := L) N) : Prop :=
  boxAvg k (fun β => ‖cutCount E β (middle D E)ᶜ N Φ‖ₑ ^ 2 +
      countMean (cell L E β) (fun n => (n / (D * E ^ 3) - 1) ^ 2)
        (piece X.f E X.J β (middle D E) Φ)) ≤
    ENNReal.ofReal (C * D⁻¹ * (E : ℝ) ^ (-(1 / 5) : ℝ)) ∧
  boxAvg k (fun β => (∑' q : {q : Fin 3 → ℕ // q ≠ 0}, ENNReal.ofReal (min (freq E q ^ 2) 1) *
        occMean (mode E β q) (piece X.h E X.J β (middle D E) Φ)) +
      ∑ δ : Fin 3 → Fin E, countMean (cell L 1 fun a => E * β a + δ a)
        (fun n => D * hh (n / D - 1)) (piece X.h E X.J β (middle D E) Φ)) ≤
    ENNReal.ofReal (C * E ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) ∧
  boxAvg k (fun β => excitations X.J E β (piece X.f E X.J β (middle D E) Φ)) ≤
    ENNReal.ofReal (C * E ^ 3 * (E : ℝ) ^ (2 - 1 / 5 : ℝ)) ∧
  boxAvg k (fun β => ∑' n : middle D E,
    ∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * (n : ℕ)}, ENNReal.ofReal Real.pi⁻¹ *
      ∑' q : {q : Fin 3 → ℕ // q ≠ 0},
        ENNReal.ofReal (quasiEnergy (τ q) (‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q) /
          (if freq E q ≤ X.J / E then 1 else X.J)) *
        normSqF (quasiAnn (mode E β q) (τ q) (‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q) z
          (coherent (mode E β 0) z (piece X.f E X.J β {(n : ℕ)} Φ)))) ≤
    ENNReal.ofReal (C * E ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ))

/-- The four displays follow from the conclusion of the cited estimate. -/
theorem paperBoxDisplays_of_boxBounds {E k N : ℕ} (hE : 0 < E) (hk : 0 < k) (hL : L = E * k)
    {D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (X : BoxChoice) (hX : ∀ t, X.f t ^ 2 + X.h t ^ 2 = 1)
    (τ : (Fin 3 → ℕ) → ℝ) (Φ : H (L := L) N) (h : BoxBounds X τ C D E k Φ) :
    PaperBoxDisplays X τ (7 * C) D E k Φ := by
  obtain ⟨h1, h2, h3, h5, h4⟩ := h
  have hf : ∀ t, |X.f t| ≤ 1 := fun t =>
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hX t, sq_nonneg (X.h t)])
  have hC7 : C ≤ 7 * C := by linarith
  refine ⟨display_counts hE hk hL hD hC X hf Φ h1 h4, (display_high hk hL X Φ h2).trans ?_,
    (display_number hE hk hL X Φ h3).trans ?_, (display_quasi hk hL X τ Φ h5).trans ?_⟩ <;>
  · apply ENNReal.ofReal_le_ofReal
    gcongr

/-- **The box inputs of the paper for hard spheres**, from [Hard, Lemma 4.2] alone. -/
theorem hard_box_inputs (hin : HardBoxEstimate) :
    ∃ αmin : ℝ, 0 < αmin ∧ ∀ α₀ ≥ αmin, ∀ umax > 0, ∃ u w : ℝ,
      0 < w ∧ w < u / 10000 ∧ u < umax ∧
      ∃ c C Dmin : ℝ, 0 < c ∧ 0 < C ∧ 0 < Dmin ∧
        ∀ D₀ ≥ Dmin, ∀ α₁ ∈ Set.Icc (α₀ / 2) (2 * α₀), ∃ δ > 0, ∃ K₀ : ℕ, ∀ k N : ℕ, ∀ r : ℝ,
          let E := nestedLength (α₀ ^ (-(1 + 3 * u) / 2)) (α₀ ^ (-(1 + 3 * w) / 2)) D₀ u w
          ∀ (_ : Fact (0 < ((E * k : ℕ) : ℝ))),
            let D : ℝ := N / ((E * k : ℕ) : ℝ) ^ 3
            K₀ ≤ E * k → |D - D₀| < δ → |D * r - α₁| < δ →
            D * r ∈ Set.Icc (α₀ / 2) (2 * α₀) →
              ∃ X : BoxChoice, X.Admissible c C D E r r ∧
                ∀ Φ : H (L := ((E * k : ℕ) : ℝ)) N, IsGround (.hardCore r) Φ →
                  PaperBoxDisplays X (tauHard X.J E) (7 * C) D E k Φ := by
  obtain ⟨αmin, hα, h⟩ := hin
  refine ⟨αmin, hα, fun α₀ hα₀ umax humax => ?_⟩
  obtain ⟨u, w, hw, hwu, hu, c, C, Dmin, hc, hC, hDmin, h⟩ := h α₀ hα₀ umax humax
  refine ⟨u, w, hw, hwu, hu, c, C, Dmin, hc, hC, hDmin, fun D₀ hD₀ α₁ hα₁ => ?_⟩
  obtain ⟨δ, hδ, K₀, h⟩ := h D₀ hD₀ α₁ hα₁
  refine ⟨min δ D₀, lt_min hδ (hDmin.trans_le hD₀), K₀, ?_⟩
  intro k N r E hfact D hK hD hr hrI
  obtain ⟨X, hX, hΦ⟩ := h k N r hfact hK (hD.trans_le (min_le_left _ _))
    (hr.trans_le (min_le_left _ _)) hrI
  have hEk : 0 < E * k := by exact_mod_cast hfact.out
  have hDpos : 0 < D := by
    have h1 := (abs_lt.1 (hD.trans_le (min_le_right δ D₀))).1
    linarith
  exact ⟨X, hX, fun Φ hg => paperBoxDisplays_of_boxBounds (Nat.pos_of_mul_pos_right hEk)
    (Nat.pos_of_mul_pos_left hEk) (Nat.cast_mul E k) hDpos hC.le X hX.squares _ Φ (hΦ Φ hg)⟩

/-- **The box inputs of the paper for bounded potentials**, from [Soft, Lemma 3.4] alone. -/
theorem soft_box_inputs (hin : SoftBoxEstimate) (v φ : (Fin 3 → ℝ) → ℝ) (a : ℝ)
    (hv : IsPairPotential v) (hφ : IsScattering v φ a) :
    ∃ Bmin : ℝ, 0 < Bmin ∧ ∀ B₀ ≥ Bmin, ∀ umax > 0, ∃ u w : ℝ, 0 < w ∧ w < u / 10000 ∧ u < umax ∧
      ∃ c C ρmax rng : ℝ, 0 < c ∧ 0 < C ∧ 0 < ρmax ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < ρmax → ∃ δ > 0, ∃ K₀ : ℕ, ∀ k N : ℕ, ∀ σ : ℝ,
          let E := nestedLength 1 1 (B₀ ^ 3 * ρ ^ (-(1 / 2) : ℝ)) u w
          ∀ (_ : Fact (0 < ((E * k : ℕ) : ℝ))),
            let D : ℝ := N / ((E * k : ℕ) : ℝ) ^ 3
            K₀ ≤ E * k → 0 < σ → k * |σ / (B₀ * ρ ^ (-(1 / 2) : ℝ)) - 1| ≤ 1 / 2 →
            |D - B₀ ^ 3 * ρ ^ (-(1 / 2) : ℝ)| < δ →
              ∃ X : BoxChoice, X.Admissible c C D E (rng / σ) (a / σ) ∧
                (∀ x, X.g x = scaled v σ x * φ (σ • x)) ∧
                ∀ Φ : H (L := ((E * k : ℕ) : ℝ)) N,
                  IsGround (.potential (scaled v σ)) Φ →
                    PaperBoxDisplays X (tauSoft X.J E) (7 * C) D E k Φ := by
  obtain ⟨Bmin, hBmin, h⟩ := hin v φ a hv hφ
  refine ⟨Bmin, hBmin, fun B₀ hB₀ umax humax => ?_⟩
  have hB : 0 < B₀ := hBmin.trans_le hB₀
  obtain ⟨u, w, hw, hwu, hu, c, C, ρmax, rng, hc, hC, hρmax, h⟩ := h B₀ hB₀ umax humax
  refine ⟨u, w, hw, hwu, hu, c, C, ρmax, rng, hc, hC, hρmax, fun ρ hρ hρ' => ?_⟩
  obtain ⟨δ, hδ, K₀, h⟩ := h ρ hρ hρ'
  have hD0 : 0 < B₀ ^ 3 * ρ ^ (-(1 / 2) : ℝ) := by positivity
  refine ⟨min δ (B₀ ^ 3 * ρ ^ (-(1 / 2) : ℝ)), lt_min hδ hD0, K₀, ?_⟩
  intro k N σ E hfact D hK hσ hσ' hD
  obtain ⟨X, hX, hg, hΦ⟩ := h k N σ hfact hK hσ hσ'
    (hD.trans_le (min_le_left _ _))
  have hEk : 0 < E * k := by exact_mod_cast hfact.out
  have hDpos : 0 < D := by
    have h1 := (abs_lt.1 (hD.trans_le (min_le_right δ _))).1
    linarith
  exact ⟨X, hX, hg, fun Φ hgr => paperBoxDisplays_of_boxBounds (Nat.pos_of_mul_pos_right hEk)
    (Nat.pos_of_mul_pos_left hEk) (Nat.cast_mul E k) hDpos hC.le X hX.squares _ Φ (hΦ Φ hgr)⟩

end LandauDrag
