-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.StaticSecond
public import LandauDrag.Targets.StaticSums

@[expose] public section

/-!
# The low pieces

The sector bounds are summed over the numbers in the middle window and averaged over boxes and
centres: concentration of the coherent coordinate, the characteristic function and the second
moment on the low pieces.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

namespace Sector

open LinearAux
open FieldProof (Below vec)

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

theorem enorm_sq_ofReal {G : Type*} [SeminormedAddCommGroup G] (x : G) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ### The low piece of a unit vector -/

theorem abs_f_le {X : BoxChoice} (hX : ∀ t, X.f t ^ 2 + X.h t ^ 2 = 1) (t : ℝ) : |X.f t| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [hX t, sq_nonneg (X.h t)]

theorem norm_low_le {X : BoxChoice} (hX : ∀ t, X.f t ^ 2 + X.h t ^ 2 = 1) (D : ℝ) (E : ℕ)
    (β : Fin 3 → ℕ) {Φ : H (L := L) N} (h1 : ‖Φ‖ = 1) :
    ‖piece X.f E X.J β (middle D E) Φ‖ ≤ 1 := by
  refine (norm_piece_le (abs_f_le hX) E X.J β (middle D E) Φ).trans ?_
  refine ((cutCount E β (middle D E) N).le_opNorm Φ).trans ?_
  rw [h1, mul_one]
  exact norm_cut_le _ _

theorem continuous_of_lip {F : ℝ → ℝ} {K : ℝ} (h : ∀ s t, |F s - F t| ≤ K * |s - t|) :
    Continuous F := by
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun s t => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  exact (h s t).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (abs_nonneg _))

/-- The low piece of a unit vector has almost norm one. -/
theorem one_sub_low_le {X : BoxChoice} {c C D : ℝ} {E : ℕ} {r a : ℝ}
    (hX : X.Admissible c C D E r a) (β : Fin 3 → ℕ) {Φ : H (L := L) N} (h1 : ‖Φ‖ = 1) {η : ℝ}
    (hη : 0 < η) :
    ENNReal.ofReal (1 - ‖piece X.f E X.J β (middle D E) Φ‖ ^ 2) ≤
      ENNReal.ofReal η + ENNReal.ofReal (4 * η⁻¹) * rest X D E β Φ := by
  have h2 := sum_pieces hX.squares (continuous_of_lip hX.f_lip) (continuous_of_lip hX.h_lip) D E β Φ
  have h3 := norm_low_le hX.squares D E β h1
  rw [rest, enorm_sq_ofReal, enorm_sq_ofReal, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hη.le (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 1 ≤ ‖piece X.f E X.J β (middle D E) Φ‖ + ‖piece X.h E X.J β (middle D E) Φ‖ +
      ‖cutCount E β (middle D E)ᶜ N Φ‖ := by
    have h5 := (norm_add_le (piece X.f E X.J β (middle D E) Φ +
      piece X.h E X.J β (middle D E) Φ) (cutCount E β (middle D E)ᶜ N Φ)).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    rwa [h2, h1] at h5
  have h5 := norm_nonneg (piece X.f E X.J β (middle D E) Φ)
  set x := ‖piece X.f E X.J β (middle D E) Φ‖
  set b := ‖piece X.h E X.J β (middle D E) Φ‖
  set d := ‖cutCount E β (middle D E)ᶜ N Φ‖
  have hb : 0 ≤ b := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have h6 := young2 (x := 1) (y := b) (half_pos hη)
  have h7 := young2 (x := 1) (y := d) (half_pos hη)
  have h8 : (η / 2)⁻¹ = 2 * η⁻¹ := by rw [inv_div]; ring
  rw [h8] at h6 h7
  have h9 : 1 - x ^ 2 ≤ 2 * (b + d) := by nlinarith
  have h10 : 0 ≤ 2 * η⁻¹ * (b ^ 2 + d ^ 2) := by positivity
  linarith

/-! ### Sums over the sectors -/

section Box

variable {X : BoxChoice} {D : ℝ} {E : ℕ} {β : Fin 3 → ℕ}

theorem norm_low_sq (F : ℝ → ℝ) (J : ℝ) (Φ : H (L := L) N) :
    ‖piece F E J β (middle D E) Φ‖ ^ 2 = ∑ n ∈ mid D E, ‖piece F E J β {n} Φ‖ ^ 2 := by
  rw [piece_sum, norm_sum_count (E := E) (β := β) _ fun n => hasCount_piece F E J β n Φ]

theorem inner_low (F : ℝ → ℝ) (J : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (Φ : H (L := L) N) :
    ⟪piece F E J β (middle D E) Φ, boxExp D g 1 (piece F E J β (middle D E) Φ)⟫_ℂ =
      ∑ n ∈ mid D E, ⟪piece F E J β {n} Φ, boxExp D g 1 (piece F E J β {n} Φ)⟫_ℂ := by
  rw [piece_sum]
  simp only [boxExp_eq D hg]
  rw [map_sum, inner_sum_count (E := E) (β := β) _ (fun n => hasCount_piece F E J β n Φ)
    fun n => hasCount_mulOp _ (hasCount_piece F E J β n Φ)]

theorem fieldOp_low (F : ℝ → ℝ) (J : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (Φ : H (L := L) N) :
    ‖fieldOp D g (piece F E J β (middle D E) Φ)‖ ^ 2 =
      ∑ n ∈ mid D E, ‖fieldOp D g (piece F E J β {n} Φ)‖ ^ 2 := by
  rw [piece_sum]
  simp only [fieldOp_eq_mulOp D hg]
  rw [map_sum, norm_sum_count (E := E) (β := β) _
    fun n => hasCount_mulOp _ (hasCount_piece F E J β n Φ)]

theorem number_low (hu : ‖mode (L := L) E β 0‖ = 1) (F : ℝ → ℝ) (J : ℝ) (Φ : H (L := L) N) :
    ‖piece F E J β (middle D E) Φ + nPlus E β N (piece F E J β (middle D E) Φ)‖ ^ 2 =
      ∑ n ∈ mid D E, ‖piece F E J β {n} Φ + nPlus E β N (piece F E J β {n} Φ)‖ ^ 2 := by
  rw [piece_sum, map_sum, ← Finset.sum_add_distrib, norm_sum_count (E := E) (β := β) _ fun n =>
    hasCount_add (hasCount_piece F E J β n Φ) (hasCount_nPlus hu (hasCount_piece F E J β n Φ))]

theorem sum_ofReal (s : Finset ℕ) {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) :
    ∑ n ∈ s, ENNReal.ofReal (F n) = ENNReal.ofReal (∑ n ∈ s, F n) :=
  (ENNReal.ofReal_sum_of_nonneg fun n _ => hF n).symm

/-- The linearisation errors of the sectors add up to the number errors of the low piece. -/
theorem sum_num_le (hu : ‖mode (L := L) E β 0‖ = 1) (hD : 0 < D) (Φ : H (L := L) N) :
    ∑ n ∈ mid D E, ENNReal.ofReal (D * (n / (D * E ^ 3) - 1) ^ 2 * ‖piece X.f E X.J β {n} Φ‖ ^ 2 +
      ‖piece X.f E X.J β {n} Φ + nPlus E β N (piece X.f E X.J β {n} Φ)‖ ^ 2 / D) ≤
      numErr X D E β Φ := by
  have h1 : ∀ n ∈ mid D E, ENNReal.ofReal (D * (n / (D * E ^ 3) - 1) ^ 2 *
      ‖piece X.f E X.J β {n} Φ‖ ^ 2 +
        ‖piece X.f E X.J β {n} Φ + nPlus E β N (piece X.f E X.J β {n} Φ)‖ ^ 2 / D) =
      ENNReal.ofReal D * (ENNReal.ofReal ((n / (D * E ^ 3) - 1) ^ 2) *
        ‖cutCount E β {n} N (piece X.f E X.J β (middle D E) Φ)‖ₑ ^ 2) +
      ENNReal.ofReal D⁻¹ * ENNReal.ofReal
        (‖piece X.f E X.J β {n} Φ + nPlus E β N (piece X.f E X.J β {n} Φ)‖ ^ 2) := by
    intro n hn
    rw [cutCount_piece X.f E X.J β (mem_mid.1 hn) Φ, enorm_sq_ofReal,
      ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc, ENNReal.ofReal_mul hD.le,
      ENNReal.ofReal_mul (sq_nonneg _),
      div_eq_inv_mul (‖piece X.f E X.J β {n} Φ + nPlus E β N (piece X.f E X.J β {n} Φ)‖ ^ 2) D, ENNReal.ofReal_mul (inv_nonneg.2 hD.le)]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_ofReal _ fun n => sq_nonneg _, ← number_low hu, ← enorm_sq_ofReal, numErr,
    countMean_eq_tsum]
  exact add_le_add (mul_le_mul_right (ENNReal.sum_le_tsum _) _) le_rfl

end Box

/-! ### Concentration of the coherent coordinate -/

/-- One sector. -/
theorem conc_sector : ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : ℝ) (E k n N : ℕ) (L : ℝ) (_ : Fact (0 < L))
    (β : Fin 3 → ℕ) (ξ : H (L := L) N), 1 ≤ D → 0 < E → L = E * k → (∀ b, β b < k) →
      (n : ℝ) ≤ 6 * D * E ^ 3 → IsBosonic volume ξ → HasCount E β n ξ →
      ∫⁻ z : ℂ, ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
          normSqF (coherent (mode E β 0) z ξ) ≤
        ENNReal.ofReal K * (ENNReal.ofReal (D⁻¹ * ‖ξ‖ ^ 2) + ENNReal.ofReal
          (D * (n / (D * E ^ 3) - 1) ^ 2 * ‖ξ‖ ^ 2 + ‖ξ + nPlus E β N ξ‖ ^ 2 / D)) := by
  obtain ⟨C₁, h1⟩ := coherent_spread
  refine ⟨14 * |C₁| + 2, by positivity, ?_⟩
  intro D E k n N L _ β ξ hD hE hL hβ hn hξ hc
  have hmode : ‖mode (L := L) E β 0‖ = 1 := norm_mode hE hL hβ
  have h2 := h1 E k n N L inferInstance β ξ hE hL hβ hξ hc
  have hD0 : 0 < D := by linarith
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hSD : D ≤ D * (E : ℝ) ^ 3 := le_mul_of_one_le_right hD0.le (one_le_pow₀ hE1)
  have hS1 : 1 ≤ D * (E : ℝ) ^ 3 := hD.trans hSD
  have hn' : (n : ℝ) ≤ 6 * (D * (E : ℝ) ^ 3) := by rw [← mul_assoc]; exact hn
  set S := D * (E : ℝ) ^ 3
  have hS0 : 0 < S := by linarith
  set b := (n : ℝ) / S - 1
  have h3 : ∀ z : ℂ, ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 / S - 1) ^ 2) *
      normSqF (coherent (mode (L := L) E β 0) z ξ) ≤
      ENNReal.ofReal (2 * S⁻¹ ^ 2) * (ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 - n) ^ 2) *
          normSqF (coherent (mode (L := L) E β 0) z ξ)) +
        ENNReal.ofReal (2 * b ^ 2) * (ENNReal.ofReal Real.pi⁻¹ *
          normSqF (coherent (mode (L := L) E β 0) z ξ)) := by
    intro z
    have hpi : 0 < Real.pi⁻¹ := inv_pos.2 Real.pi_pos
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h4 : ‖z‖ ^ 2 / S - 1 = S⁻¹ * (‖z‖ ^ 2 - n) + b := by
      change _ = S⁻¹ * (‖z‖ ^ 2 - n) + (n / S - 1)
      ring
    have h5 : (S⁻¹ * (‖z‖ ^ 2 - n) + b) ^ 2 ≤ 2 * (S⁻¹ ^ 2 * (‖z‖ ^ 2 - n) ^ 2) + 2 * b ^ 2 := by
      nlinarith [sq_nonneg (S⁻¹ * (‖z‖ ^ 2 - n) - b)]
    rw [h4]
    calc Real.pi⁻¹ * (S⁻¹ * (‖z‖ ^ 2 - n) + b) ^ 2 ≤
          Real.pi⁻¹ * (2 * (S⁻¹ ^ 2 * (‖z‖ ^ 2 - n) ^ 2) + 2 * b ^ 2) :=
          mul_le_mul_of_nonneg_left h5 hpi.le
      _ = _ := by ring
  have m1 : Measurable fun z : ℂ => ENNReal.ofReal (2 * S⁻¹ ^ 2) *
      (ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 - n) ^ 2) *
        normSqF (coherent (mode (L := L) E β 0) z ξ)) :=
    Measurable.const_mul (Measurable.mul (Measurable.ennreal_ofReal (by fun_prop))
      (measurable_normSqF (continuous_coherent _ ξ))) _
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_gw, lintegral_coherent hmode hξ]
  refine (add_le_add (mul_le_mul_right h2 _) le_rfl).trans ?_
  have hb0 : 0 ≤ b ^ 2 := sq_nonneg _
  set p := ‖ξ‖ ^ 2
  have hp : 0 ≤ p := sq_nonneg _
  set q := ‖ξ + nPlus E β N ξ‖ ^ 2
  have hq : 0 ≤ q := sq_nonneg _
  have hRHS : ENNReal.ofReal (14 * |C₁| + 2) * (ENNReal.ofReal (D⁻¹ * p) +
      ENNReal.ofReal (D * b ^ 2 * p + q / D)) =
      ENNReal.ofReal ((14 * |C₁| + 2) * (D⁻¹ * p + (D * b ^ 2 * p + q / D))) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [hRHS, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine (add_le_add (ENNReal.ofReal_le_ofReal (q := 14 * |C₁| * (D⁻¹ * p + q / D)) ?_)
    le_rfl).trans ?_
  · have h6 : S⁻¹ ≤ D⁻¹ := inv_anti₀ hD0 hSD
    have h7 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
    have h8 : 0 < S⁻¹ := inv_pos.2 hS0
    have h9 : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0.ne'
    have h10 : S⁻¹ ^ 2 * ((n + 1) * p + q) ≤ 7 * (D⁻¹ * p + q / D) := by
      have h11 : S⁻¹ ^ 2 * ((n : ℝ) + 1) ≤ 7 * D⁻¹ := by
        have h12 : S⁻¹ ^ 2 * ((n : ℝ) + 1) ≤ S⁻¹ ^ 2 * (7 * S) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h13 : S⁻¹ ^ 2 * (7 * S) = 7 * S⁻¹ := by
          rw [pow_two]
          linear_combination 7 * S⁻¹ * h9
        linarith
      have h14 : S⁻¹ ^ 2 ≤ D⁻¹ := by
        rw [pow_two]
        exact (mul_le_of_le_one_left h8.le h7).trans h6
      have h15 := mul_le_mul_of_nonneg_right h11 hp
      have h16 := mul_le_mul_of_nonneg_right h14 hq
      have h17 : 0 ≤ D⁻¹ * q := by positivity
      rw [div_eq_inv_mul]
      linarith
    calc 2 * S⁻¹ ^ 2 * (C₁ * ((n + 1) * p + q)) = 2 * (C₁ * (S⁻¹ ^ 2 * ((n + 1) * p + q))) := by ring
      _ ≤ 2 * (|C₁| * (S⁻¹ ^ 2 * ((n + 1) * p + q))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) ?_) zero_le_two
          positivity
      _ ≤ 2 * (|C₁| * (7 * (D⁻¹ * p + q / D))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h10 (abs_nonneg _)) zero_le_two
      _ = _ := by ring
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h18 : b ^ 2 * p ≤ D * (b ^ 2 * p) := le_mul_of_one_le_left (by positivity) hD
    have h19 : 0 ≤ |C₁| * (D * (b ^ 2 * p)) := by positivity
    have h20 : 0 ≤ D⁻¹ * p := by positivity
    have h21 : 0 ≤ q / D := by positivity
    linarith

theorem conc_box : ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : ℝ) (E k N : ℕ) (X : BoxChoice) (L : ℝ)
    (_ : Fact (0 < L)) (β : Fin 3 → ℕ) (Φ : H (L := L) N), 1 ≤ D → 0 < E → L = E * k →
      (∀ b, β b < k) → (∀ t, X.f t ^ 2 + X.h t ^ 2 = 1) → IsBosonic volume Φ → ‖Φ‖ = 1 →
      ∑ n ∈ mid D E, ∫⁻ z : ℂ, ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
          normSqF (coherent (mode E β 0) z (piece X.f E X.J β {n} Φ)) ≤
        ENNReal.ofReal K * (ENNReal.ofReal D⁻¹ + numErr X D E β Φ) := by
  obtain ⟨K, hK, h1⟩ := conc_sector
  refine ⟨K, hK, ?_⟩
  intro D E k N X L _ β Φ hD hE hL hβ hX hΦ hΦ1
  have hD0 : 0 < D := by linarith
  have hmode : ‖mode (L := L) E β 0‖ = 1 := norm_mode hE hL hβ
  refine (Finset.sum_le_sum fun n hn => h1 D E k n N L inferInstance β (piece X.f E X.J β {n} Φ) hD
    hE hL hβ (mem_mid.1 hn).2 (isBosonic_piece X.f E X.J β {n} hΦ)
    (hasCount_piece X.f E X.J β n Φ)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine mul_le_mul_right (add_le_add ?_ (sum_num_le hmode hD0 Φ)) _
  rw [sum_ofReal _ fun n => by positivity, ← Finset.mul_sum, ← norm_low_sq]
  refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (inv_nonneg.2 hD0.le) ?_)
  exact pow_le_one₀ (norm_nonneg _) (norm_low_le hX D E β hΦ1)

theorem ofReal_mul_div_le {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ENNReal.ofReal K * ENNReal.ofReal (ε / (K + 1)) ≤ ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_mul hK]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

theorem concentration_low {c C α₁ α₂ u : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ →
        boxAvg k (fun β => ∑' n : middle D E, ∫⁻ z : ℂ,
          ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
            normSqF (coherent (mode E β 0) z (piece X.f E X.J β {(n : ℕ)} Φ))) ≤
          ENNReal.ofReal ε := by
  obtain ⟨K, hK, h1⟩ := conc_box
  obtain ⟨D₁, h2⟩ := basic_small (α₁ := α₁) (α₂ := α₂) hc hC hu hu'
    (div_pos hε (by positivity : 0 < K + 1))
  obtain ⟨D₂, h3⟩ := exists_side (R := 1) hc hu
  refine ⟨max D₁ D₂, ?_⟩
  intro D r a E k X τ L _ N Φ hD hX
  obtain ⟨hD1, hE, -⟩ := h3 D ((le_max_right _ _).trans hD) E hX.side_lower
  have h4 := h2 D r a E k X τ L inferInstance N Φ ((le_max_left _ _).trans hD) hX
  refine le_trans (boxAvg_mono (G := fun β => ENNReal.ofReal K *
    (ENNReal.ofReal D⁻¹ + (numErr X D E β Φ + rest X D E β Φ))) fun β hβ => ?_) ?_
  · rw [tsum_middle D E fun n => ∫⁻ z : ℂ,
      ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
        normSqF (coherent (mode E β 0) z (piece X.f E X.J β {n} Φ))]
    refine (h1 D E k N X L inferInstance β Φ hD1 hE hX.side hβ hX.choice.squares hX.bosonic
      hX.norm_one).trans (mul_le_mul_right (add_le_add le_rfl le_self_add) _)
  · rw [boxAvg_const_mul, boxAvg_add]
    refine (mul_le_mul_right (add_le_add (boxAvg_const_le k _) le_rfl) _).trans ?_
    rw [add_comm]
    exact (mul_le_mul_right h4 _).trans (ofReal_mul_div_le hK hε)

/-! ### All errors of the low pieces -/

/-- The errors of all sectors of one box and one centre, and the part that is not in the low
piece. -/
def boxErr (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ)
    (g : (Fin 3 → ℝ) → ℝ) (Φ : H (L := L) N) : ℝ≥0∞ :=
  ∑ n ∈ mid D E, secErr X τ D E β g n (piece X.f E X.J β {n} Φ) + rest X D E β Φ

theorem boxErr_small {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f →
        centreAvg E k (fun β y => boxErr X τ D E β (shift f y) Φ) ≤ ENNReal.ofReal ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨D₁, h1⟩ := concentration_low (α₁ := α₁) (α₂ := α₂) hc hC hu hu' hε3
  obtain ⟨D₂, h2⟩ := basic_small (α₁ := α₁) (α₂ := α₂) hc hC hu hu' hε3
  obtain ⟨C₃, D₃, h3⟩ := annihilation_avg (α₂ := α₂) hc hC hu hu' hα hR hB
  obtain ⟨D₄, h4⟩ := scales_small hc hC hu hu' (div_pos hε3 (by positivity : 0 < |C₃| + 1))
  refine ⟨max (max D₁ D₂) (max D₃ D₄), ?_⟩
  intro D r a E k X τ L _ N Φ f hD hX hf
  have hD1 := ((le_max_left D₁ D₂).trans (le_max_left _ (max D₃ D₄))).trans hD
  have hD2 := ((le_max_right D₁ D₂).trans (le_max_left _ (max D₃ D₄))).trans hD
  have hD3 := ((le_max_left D₃ D₄).trans (le_max_right (max D₁ D₂) _)).trans hD
  have hD4 := ((le_max_right D₃ D₄).trans (le_max_right (max D₁ D₂) _)).trans hD
  obtain ⟨hD5, hE, h5, -, -⟩ := h4 D hD4 E hX.side_lower hX.side_upper
  have h6 := h1 D r a E k X τ L inferInstance N Φ hD1 hX
  have h7 := h2 D r a E k X τ L inferInstance N Φ hD2 hX
  have h8 := h3 D r a E k X τ L inferInstance N Φ f hD3 hX hf
  have hD0 : 0 < D := by linarith
  refine (centreAvg_le (G := fun β => (∑' n : middle D E, ∫⁻ z : ℂ,
      ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
        normSqF (coherent (mode E β 0) z (piece X.f E X.J β {(n : ℕ)} Φ))) +
      (numErr X D E β Φ + rest X D E β Φ)) (c := 1)
    (H' := fun β y => ∑' n : middle D E,
      ∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * (n : ℕ)}, ENNReal.ofReal Real.pi⁻¹ *
        normSqF (boxAnn X τ D E β (shift f y) z
          (coherent (mode E β 0) z (piece X.f E X.J β {(n : ℕ)} Φ))))
    ENNReal.one_ne_top fun β hβ y _ => ?_).trans ?_
  · have hmode : ‖mode (L := L) E β 0‖ = 1 := norm_mode hE hX.side hβ
    rw [tsum_middle D E fun n => ∫⁻ z : ℂ,
        ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
          normSqF (coherent (mode E β 0) z (piece X.f E X.J β {n} Φ)),
      tsum_middle D E fun n => ∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * (n : ℕ)}, ENNReal.ofReal Real.pi⁻¹ *
        normSqF (boxAnn X τ D E β (shift f y) z
          (coherent (mode E β 0) z (piece X.f E X.J β {n} Φ)))]
    rw [boxErr]
    simp only [secErr]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, one_mul]
    refine le_trans (add_le_add (add_le_add le_rfl (sum_num_le hmode hD0 Φ)) le_rfl) ?_
    exact le_of_eq (by ring)
  · rw [boxAvg_add, one_mul]
    have h9 : ENNReal.ofReal (C₃ * (E : ℝ) ^ (-(1 / 5) : ℝ)) ≤ ENNReal.ofReal (ε / 3) := by
      refine le_trans (ENNReal.ofReal_le_ofReal (q := |C₃| * (ε / 3 / (|C₃| + 1))) ?_) ?_
      · exact (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
            (mul_le_mul_of_nonneg_left h5 (abs_nonneg _))
      · rw [ENNReal.ofReal_mul (abs_nonneg _)]
        exact ofReal_mul_div_le (abs_nonneg C₃) hε3
    refine (add_le_add (add_le_add h6 (le_self_add.trans h7)) (h8.trans h9)).trans ?_
    rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- From a bound for each box and each centre to the average. -/
theorem average_bound {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {K : ℝ} (hK : 0 ≤ K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ)
      (F : (Fin 3 → ℕ) → (Fin 3 → ℝ) → ℝ≥0∞) (m : ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f → 0 ≤ m →
      (∀ β, (∀ b, β b < k) → ∀ y ∈ centres E β,
        F β y ≤ ENNReal.ofReal m + ENNReal.ofReal K * boxErr X τ D E β (shift f y) Φ) →
        centreAvg E k F ≤ ENNReal.ofReal (m + ε) := by
  obtain ⟨D₁, h1⟩ := boxErr_small (α₂ := α₂) hc hC hu hu' hα hR hB
    (div_pos hε (by positivity : 0 < K + 1))
  refine ⟨D₁, ?_⟩
  intro D r a E k X τ L _ N Φ f F m hD hX hf hm h
  refine (centreAvg_le ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.ofReal_add hm hε.le]
  exact add_le_add (boxAvg_const_le k _) ((mul_le_mul_right
    (h1 D r a E k X τ L inferInstance N Φ f hD hX hf) _).trans (ofReal_mul_div_le hK hε))

/-! ### The characteristic function and the second moment on the low pieces -/

theorem char_low {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f →
        centreAvg E k (fun β y =>
          ‖⟪piece X.f E X.J β (middle D E) Φ,
              boxExp D (shift f y) 1 (piece X.f E X.J β (middle D E) Φ)⟫_ℂ -
            (Real.exp (-(cov (D * a) f / 2)) : ℂ)‖ₑ) ≤ ENNReal.ofReal ε := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨K, D₁, hK, h1⟩ := char_sector (α₂ := α₂) hc hC hu hu' hα hR hB hε4
  have hK' : 0 ≤ K + 4 * (ε / 4)⁻¹ := by positivity
  obtain ⟨D₂, h2⟩ := average_bound (α₂ := α₂) hc hC hu hu' hα hR hB hK' (half_pos hε)
  obtain ⟨C₃, h3⟩ := cov_facts (α₂ := α₂) hR hB hα
  refine ⟨max D₁ D₂, ?_⟩
  intro D r a E k X τ L _ N Φ f hD hX hf
  rw [show ε = ε / 2 + ε / 2 by ring]
  refine h2 D r a E k X τ L inferInstance N Φ f _ (ε / 2) ((le_max_right _ _).trans hD) hX hf
    (by positivity) fun β hβ y hy => ?_
  have hg : IsTest (shift f y) := isTest_shift hf.1 y
  have hwin : D * a ∈ Set.Icc α₁ α₂ := ⟨hX.alpha_lower, hX.alpha_upper⟩
  have hV : 0 ≤ cov (D * a) f := (h3 f hf (D * a) hwin (D * a) hwin).1
  have he1 : Real.exp (-(cov (D * a) f / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 := Real.exp_pos (-(cov (D * a) f / 2))
  have hlow := norm_low_le hX.choice.squares D E β hX.norm_one
  have hlow2 : ‖piece X.f E X.J β (middle D E) Φ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hlow
  set e := Real.exp (-(cov (D * a) f / 2))
  set φ := piece X.f E X.J β (middle D E) Φ
  -- the sum over the sectors
  have h4 : ‖⟪φ, boxExp D (shift f y) 1 φ⟫_ℂ - ((e * ‖φ‖ ^ 2 : ℝ) : ℂ)‖ₑ ≤
      ENNReal.ofReal (ε / 4) + ENNReal.ofReal K *
        ∑ n ∈ mid D E, secErr X τ D E β (shift f y) n (piece X.f E X.J β {n} Φ) := by
    have h5 : ⟪φ, boxExp D (shift f y) 1 φ⟫_ℂ - ((e * ‖φ‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ mid D E, (⟪piece X.f E X.J β {n} Φ,
          boxExp D (shift f y) 1 (piece X.f E X.J β {n} Φ)⟫_ℂ -
            ((e * ‖piece X.f E X.J β {n} Φ‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Finset.sum_sub_distrib, ← inner_low X.f X.J hg Φ, ← Complex.ofReal_sum, ← Finset.mul_sum,
        ← norm_low_sq]
    rw [h5]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn =>
      h1 D r a E k n N X τ L inferInstance β y f (piece X.f E X.J β {n} Φ)
        ((le_max_left _ _).trans hD) hX.toBoxScales hX.side hβ hy hf (mem_mid.1 hn)
        (isBosonic_piece X.f E X.J β {n} hX.bosonic) (hasCount_piece X.f E X.J β n Φ)).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ofReal _ fun n => by positivity,
      ← Finset.mul_sum, ← norm_low_sq]
    exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hε4.le hlow2)) le_rfl
  -- the norm of the low piece
  have h6 : ‖((e * ‖φ‖ ^ 2 : ℝ) : ℂ) - (e : ℂ)‖ₑ ≤ ENNReal.ofReal (ε / 4) +
      ENNReal.ofReal (4 * (ε / 4)⁻¹) * rest X D E β Φ := by
    refine le_trans ?_ (one_sub_low_le hX.choice β hX.norm_one hε4)
    rw [← ofReal_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith
  have h7 : ⟪φ, boxExp D (shift f y) 1 φ⟫_ℂ - (e : ℂ) =
      (⟪φ, boxExp D (shift f y) 1 φ⟫_ℂ - ((e * ‖φ‖ ^ 2 : ℝ) : ℂ)) +
        (((e * ‖φ‖ ^ 2 : ℝ) : ℂ) - (e : ℂ)) := by ring
  rw [h7]
  refine (enorm_add_le _ _).trans ((add_le_add h4 h6).trans ?_)
  have h8 : ENNReal.ofReal K ≤ ENNReal.ofReal (K + 4 * (ε / 4)⁻¹) :=
    ENNReal.ofReal_le_ofReal (by linarith [inv_pos.2 hε4])
  have h9 : ENNReal.ofReal (4 * (ε / 4)⁻¹) ≤ ENNReal.ofReal (K + 4 * (ε / 4)⁻¹) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  calc _ = (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) + (ENNReal.ofReal K *
        ∑ n ∈ mid D E, secErr X τ D E β (shift f y) n (piece X.f E X.J β {n} Φ) +
          ENNReal.ofReal (4 * (ε / 4)⁻¹) * rest X D E β Φ) := by ring
    _ ≤ ENNReal.ofReal (ε / 2) + (ENNReal.ofReal (K + 4 * (ε / 4)⁻¹) *
        ∑ n ∈ mid D E, secErr X τ D E β (shift f y) n (piece X.f E X.J β {n} Φ) +
          ENNReal.ofReal (K + 4 * (ε / 4)⁻¹) * rest X D E β Φ) := by
        refine add_le_add (le_of_eq ?_) (add_le_add (mul_le_mul_left h8 _) (mul_le_mul_left h9 _))
        rw [← ENNReal.ofReal_add hε4.le hε4.le]
        congr 1
        ring
    _ = _ := by rw [boxErr, mul_add]

theorem second_low {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f →
        centreAvg E k (fun β y =>
          ‖fieldOp D (shift f y) (piece X.f E X.J β (middle D E) Φ)‖ₑ ^ 2) ≤
            ENNReal.ofReal (cov (D * a) f + ε) := by
  obtain ⟨K, D₁, hK, h1⟩ := second_sector (α₂ := α₂) hc hC hu hu' hα hR hB (half_pos hε)
  obtain ⟨D₂, h2⟩ := average_bound (α₂ := α₂) hc hC hu hu' hα hR hB hK (half_pos hε)
  obtain ⟨C₃, h3⟩ := cov_facts (α₂ := α₂) hR hB hα
  refine ⟨max D₁ D₂, ?_⟩
  intro D r a E k X τ L _ N Φ f hD hX hf
  have hwin : D * a ∈ Set.Icc α₁ α₂ := ⟨hX.alpha_lower, hX.alpha_upper⟩
  have hV : 0 ≤ cov (D * a) f := (h3 f hf (D * a) hwin (D * a) hwin).1
  rw [show cov (D * a) f + ε = cov (D * a) f + ε / 2 + ε / 2 by ring]
  refine h2 D r a E k X τ L inferInstance N Φ f _ (cov (D * a) f + ε / 2)
    ((le_max_right _ _).trans hD) hX hf (by positivity) fun β hβ y hy => ?_
  have hg : IsTest (shift f y) := isTest_shift hf.1 y
  have hlow := norm_low_le hX.choice.squares D E β hX.norm_one
  have hlow2 : ‖piece X.f E X.J β (middle D E) Φ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hlow
  rw [enorm_sq_ofReal, fieldOp_low X.f X.J hg Φ, ← sum_ofReal _ fun n => sq_nonneg _]
  refine (Finset.sum_le_sum fun n hn =>
    h1 D r a E k n N X τ L inferInstance β y f (piece X.f E X.J β {n} Φ)
      ((le_max_left _ _).trans hD) hX.toBoxScales hX.side hβ hy hf (mem_mid.1 hn)
      (isBosonic_piece X.f E X.J β {n} hX.bosonic) (hasCount_piece X.f E X.J β n Φ)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ofReal _ fun n => by positivity,
    ← Finset.mul_sum, ← norm_low_sq]
  refine add_le_add (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hlow2))
    (mul_le_mul_right ?_ _)
  rw [boxErr]
  exact le_self_add

/-! ### The characteristic function on the whole vector -/

theorem const_le_centreAvg {E k : ℕ} (hE : (16 : ℝ) < E) (hk : 0 < k) (x : ℝ≥0∞) :
    x ≤ centreAvg E k fun _ _ => x := by
  have hE0 : (0 : ℝ) < E := by linarith
  have h1 : ∀ β : Fin 3 → ℕ, (volume (centres E β))⁻¹ * ∫⁻ _ in centres E β, x = x := by
    intro β
    have h2 : √(E : ℝ) * 4 ≤ E := by
      have h3 : (4 : ℝ) ≤ √(E : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
      nlinarith [Real.mul_self_sqrt hE0.le, Real.sqrt_nonneg (E : ℝ)]
    have h4 : centres E β = Set.univ.pi fun b => Set.Ioo (-(1 / 2) + (E : ℝ) * β b + √E)
        (-(1 / 2) + (E : ℝ) * (β b + 1) - √E) := by
      ext y
      simp [centres]
    have h5 : volume (centres E β) ≠ 0 := by
      rw [h4, Real.volume_pi_Ioo]
      refine Finset.prod_ne_zero_iff.2 fun b _ => ?_
      rw [ENNReal.ofReal_ne_zero_iff]
      linarith
    have h6 : volume (centres E β) ≠ ∞ := by
      rw [h4, Real.volume_pi_Ioo]
      exact ENNReal.prod_ne_top fun b _ => ENNReal.ofReal_ne_top
    rw [setLIntegral_const, mul_comm x, ← mul_assoc, ENNReal.inv_mul_cancel h5 h6, one_mul]
  rw [centreAvg]
  simp only [h1]
  rw [boxAvg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have h7 : ENNReal.ofReal ((k : ℝ) ^ 3) = ((k ^ 3 : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
  rw [h7, ENNReal.inv_mul_cancel (by exact_mod_cast (pow_pos hk 3).ne') (ENNReal.natCast_ne_top _),
    one_mul]

/-- Replacing the vector by its low piece changes the characteristic function by twice the
distance. -/
theorem char_replace (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) {Φ φ : H (L := L) N}
    (h1 : ‖Φ‖ ≤ 1) (h2 : ‖φ‖ ≤ 1) :
    ‖⟪Φ, boxExp D g 1 Φ⟫_ℂ - ⟪φ, boxExp D g 1 φ⟫_ℂ‖ ≤ 2 * ‖Φ - φ‖ := by
  have h3 : ⟪Φ, boxExp D g 1 Φ⟫_ℂ - ⟪φ, boxExp D g 1 φ⟫_ℂ =
      ⟪Φ - φ, boxExp D g 1 Φ⟫_ℂ + ⟪φ, boxExp D g 1 (Φ - φ)⟫_ℂ := by
    rw [boxExp_eq D hg, boxExp_eq D hg, boxExp_eq D hg, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  have h4 : ‖⟪Φ - φ, boxExp D g 1 Φ⟫_ℂ‖ ≤ ‖Φ - φ‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_boxExp D hg]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  have h5 : ‖⟪φ, boxExp D g 1 (Φ - φ)⟫_ℂ‖ ≤ ‖Φ - φ‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_boxExp D hg]
    exact mul_le_of_le_one_left (norm_nonneg _) h2
  linarith

/-- The distance to the low piece. -/
theorem dist_low_le {X : BoxChoice} {c C D : ℝ} {E : ℕ} {r a : ℝ}
    (hX : X.Admissible c C D E r a) (β : Fin 3 → ℕ) (Φ : H (L := L) N) {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal (2 * ‖Φ - piece X.f E X.J β (middle D E) Φ‖) ≤
      ENNReal.ofReal η + ENNReal.ofReal (4 * η⁻¹) * rest X D E β Φ := by
  have h2 := sum_pieces hX.squares (continuous_of_lip hX.f_lip) (continuous_of_lip hX.h_lip) D E β Φ
  rw [rest, enorm_sq_ofReal, enorm_sq_ofReal, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hη.le (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : ‖Φ - piece X.f E X.J β (middle D E) Φ‖ ≤ ‖piece X.h E X.J β (middle D E) Φ‖ +
      ‖cutCount E β (middle D E)ᶜ N Φ‖ := by
    refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
    rw [sub_eq_iff_eq_add]
    conv_lhs => rw [← h2]
    abel
  set b := ‖piece X.h E X.J β (middle D E) Φ‖
  set d := ‖cutCount E β (middle D E)ᶜ N Φ‖
  have h6 := young2 (x := 1) (y := b) (half_pos hη)
  have h7 := young2 (x := 1) (y := d) (half_pos hη)
  have h8 : (η / 2)⁻¹ = 2 * η⁻¹ := by rw [inv_div]; ring
  rw [h8] at h6 h7
  have h10 : 0 ≤ 2 * η⁻¹ * (b ^ 2 + d ^ 2) := by positivity
  linarith

/-- The characteristic function on the whole vector, for a vector whose law does not depend on the
centre. -/
theorem char_full {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ) (w : ℂ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f →
      (∀ y, ⟪Φ, boxExp D (shift f y) 1 Φ⟫_ℂ = w) →
        ‖w - (Real.exp (-(cov (D * a) f / 2)) : ℂ)‖ ≤ ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨D₁, h1⟩ := char_low (α₂ := α₂) hc hC hu hu' hα hR hB hε3
  have hK : 0 ≤ 4 * (ε / 3)⁻¹ := by positivity
  obtain ⟨D₂, h2⟩ := basic_small (α₁ := α₁) (α₂ := α₂) hc hC hu hu'
    (div_pos hε3 (by positivity : 0 < 4 * (ε / 3)⁻¹ + 1))
  obtain ⟨D₃, h3⟩ := exists_side (R := 4) hc hu
  refine ⟨max D₁ (max D₂ D₃), ?_⟩
  intro D r a E k X τ L _ N Φ f w hD hX hf hw
  have hD1 := (le_max_left _ _).trans hD
  have hD2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hD
  have hD3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hD
  obtain ⟨-, hE, hE4⟩ := h3 D hD3 E hX.side_lower
  have hE16 : (16 : ℝ) < E := by
    have := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 4)).1 hE4
    linarith
  have h4 := h1 D r a E k X τ L inferInstance N Φ f hD1 hX hf
  have h5 := h2 D r a E k X τ L inferInstance N Φ hD2 hX
  set e : ℂ := (Real.exp (-(cov (D * a) f / 2)) : ℂ)
  have h6 : ‖w - e‖ₑ ≤ ENNReal.ofReal ε := by
    refine (const_le_centreAvg hE16 hX.k_pos _).trans ((centreAvg_le (G := fun β =>
      ENNReal.ofReal (ε / 3) + ENNReal.ofReal (4 * (ε / 3)⁻¹) *
        (numErr X D E β Φ + rest X D E β Φ)) (c := 1) (H' := fun β y =>
          ‖⟪piece X.f E X.J β (middle D E) Φ,
              boxExp D (shift f y) 1 (piece X.f E X.J β (middle D E) Φ)⟫_ℂ - e‖ₑ)
      ENNReal.one_ne_top fun β hβ y hy => ?_).trans ?_)
    · have h7 : w - e = (⟪Φ, boxExp D (shift f y) 1 Φ⟫_ℂ - ⟪piece X.f E X.J β (middle D E) Φ,
          boxExp D (shift f y) 1 (piece X.f E X.J β (middle D E) Φ)⟫_ℂ) +
          (⟪piece X.f E X.J β (middle D E) Φ,
            boxExp D (shift f y) 1 (piece X.f E X.J β (middle D E) Φ)⟫_ℂ - e) := by
        rw [hw y]
        ring
      rw [h7, one_mul]
      refine (enorm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (char_replace D (isTest_shift hf.1 y) hX.norm_one.le
        (norm_low_le hX.choice.squares D E β hX.norm_one))).trans ?_
      exact (dist_low_le hX.choice β Φ hε3).trans
        (add_le_add le_rfl (mul_le_mul_right le_add_self _))
    · rw [boxAvg_add, boxAvg_const_mul, one_mul]
      refine (add_le_add (add_le_add (boxAvg_const_le k _) ((mul_le_mul_right
        (le_self_add.trans h5) _).trans (ofReal_mul_div_le hK hε3))) h4).trans ?_
      rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [← ofReal_norm] at h6
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 h6

end Sector

end LandauDrag
