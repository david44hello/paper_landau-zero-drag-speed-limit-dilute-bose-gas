-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.StaticSector
public import LandauDrag.Targets.BoxNumbers

@[expose] public section

/-!
# Sums over the sectors and averages over the boxes

The low piece of the vector is an orthogonal sum over the numbers `n` in the middle window. The
errors of the sectors, summed over `n` and averaged over boxes and centres, tend to zero.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

namespace Sector

open LinearAux
open FieldProof (Below vec)

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-! ### The decomposition into sectors -/

section Count

variable {E : ℕ} {β : Fin 3 → ℕ}

theorem hasCount_cutCount (n : ℕ) (ξ : H (L := L) N) : HasCount E β n (cutCount E β {n} N ξ) := by
  rw [hasCount_iff]
  filter_upwards [cutCount_coe (E := E) (β := β) n ξ] with x hx hn
  rw [hx, ite_eq_right hn]

theorem inner_count_ne {m n : ℕ} (hmn : n ≠ m) {ξ ζ : H (L := L) N} (h1 : HasCount E β n ξ)
    (h2 : HasCount E β m ζ) : ⟪ξ, ζ⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have h : (fun x => ⟪ξ x, ζ x⟫_ℂ) =ᵐ[Measure.pi fun _ : Fin N => (volume : Measure (Torus L))]
      fun _ => 0 := by
    filter_upwards [hasCount_iff.1 h1, hasCount_iff.1 h2] with x h3 h4
    by_cases hx : countIn (cell L E β) x = n
    · rw [h4 (by rw [hx]; exact hmn), inner_zero_right]
    · rw [h3 hx, inner_zero_left]
  rw [integral_congr_ae h, integral_zero]

theorem inner_sum_count (s : Finset ℕ) {a b : ℕ → H (L := L) N} (ha : ∀ n, HasCount E β n (a n))
    (hb : ∀ n, HasCount E β n (b n)) :
    ⟪∑ n ∈ s, a n, ∑ n ∈ s, b n⟫_ℂ = ∑ n ∈ s, ⟪a n, b n⟫_ℂ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem n hn]
  intro m _ hmn
  exact inner_count_ne hmn.symm (ha n) (hb m)

theorem norm_sum_count (s : Finset ℕ) {a : ℕ → H (L := L) N} (ha : ∀ n, HasCount E β n (a n)) :
    ‖∑ n ∈ s, a n‖ ^ 2 = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  have h := inner_sum_count s ha ha
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem cutCount_ind (S : Set ℕ) (ξ : H (L := L) N) :
    (cutCount E β S N ξ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      {x : Config L N | countIn (cell L E β) x ∈ S}.indicator ξ :=
  cut_coe _ _ ξ

theorem cutCount_finset (s : Finset ℕ) (ξ : H (L := L) N) :
    cutCount E β (s : Set ℕ) N ξ = ∑ n ∈ s, cutCount E β {n} N ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    ext1
    filter_upwards [cutCount_ind (E := E) (β := β) ((∅ : Finset ℕ) : Set ℕ) ξ,
      Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin N => (volume : Measure (Torus L)))] with x h1 h2
    rw [h1, h2, Set.indicator_of_notMem (by simp)]
    rfl
  | insert n s hn ih =>
    rw [Finset.sum_insert hn, ← ih]
    ext1
    filter_upwards [cutCount_ind (E := E) (β := β) ((insert n s : Finset ℕ) : Set ℕ) ξ,
      cutCount_ind (E := E) (β := β) {n} ξ, cutCount_ind (E := E) (β := β) (s : Set ℕ) ξ,
      Lp.coeFn_add (cutCount E β {n} N ξ) (cutCount E β (s : Set ℕ) N ξ)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]
    by_cases hx : countIn (cell L E β) x = n
    · rw [Set.indicator_of_mem (by simp [hx]), Set.indicator_of_mem (by simp [hx]),
        Set.indicator_of_notMem (by simpa [hx] using hn), add_zero]
    · by_cases hs : countIn (cell L E β) x ∈ s
      · rw [Set.indicator_of_mem (by simp [hs]), Set.indicator_of_notMem (by simpa using hx),
          Set.indicator_of_mem (by simpa using hs), zero_add]
      · rw [Set.indicator_of_notMem (by simp [hx, hs]), Set.indicator_of_notMem (by simpa using hx),
          Set.indicator_of_notMem (by simpa using hs), add_zero]

end Count

theorem middle_finite (D : ℝ) (E : ℕ) : (middle D E).Finite :=
  (Set.finite_Iic ⌊6 * D * (E : ℝ) ^ 3⌋₊).subset fun _ hn => Nat.le_floor hn.2

/-- The numbers in the middle window as a finite set. -/
def mid (D : ℝ) (E : ℕ) : Finset ℕ := (middle_finite D E).toFinset

theorem mem_mid {D : ℝ} {E n : ℕ} : n ∈ mid D E ↔ n ∈ middle D E := (middle_finite D E).mem_toFinset

theorem coe_mid (D : ℝ) (E : ℕ) : (mid D E : Set ℕ) = middle D E := (middle_finite D E).coe_toFinset

theorem tsum_middle (D : ℝ) (E : ℕ) (F : ℕ → ℝ≥0∞) :
    ∑' n : middle D E, F n = ∑ n ∈ mid D E, F n := by
  rw [← Finset.tsum_subtype' (mid D E) F, coe_mid]

theorem piece_sum (F : ℝ → ℝ) (D : ℝ) (E : ℕ) (J : ℝ) (β : Fin 3 → ℕ) (Φ : H (L := L) N) :
    piece F E J β (middle D E) Φ = ∑ n ∈ mid D E, piece F E J β {n} Φ := by
  unfold piece
  rw [← coe_mid, cutCount_finset, map_sum]

theorem hasCount_piece (F : ℝ → ℝ) (E : ℕ) (J : ℝ) (β : Fin 3 → ℕ) (n : ℕ) (Φ : H (L := L) N) :
    HasCount E β n (piece F E J β {n} Φ) := by
  change cutCount E β {n} N (piece F E J β {n} Φ) = piece F E J β {n} Φ
  unfold piece
  rw [cutCount_opFun, show cutCount E β {n} N (cutCount E β {n} N Φ) = cutCount E β {n} N Φ from
    hasCount_cutCount n Φ]

/-! ### Averages over boxes and centres -/

theorem boxAvg_mono {k : ℕ} {F G : (Fin 3 → ℕ) → ℝ≥0∞} (h : ∀ β, (∀ b, β b < k) → F β ≤ G β) :
    boxAvg k F ≤ boxAvg k G :=
  mul_le_mul_right (Finset.sum_le_sum fun β _ => h _ fun b => (β b).2) _

theorem boxAvg_add (k : ℕ) (F G : (Fin 3 → ℕ) → ℝ≥0∞) :
    boxAvg k (fun β => F β + G β) = boxAvg k F + boxAvg k G := by
  rw [boxAvg, boxAvg, boxAvg, Finset.sum_add_distrib, mul_add]

theorem boxAvg_const_mul (k : ℕ) (c : ℝ≥0∞) (F : (Fin 3 → ℕ) → ℝ≥0∞) :
    boxAvg k (fun β => c * F β) = c * boxAvg k F := by
  rw [boxAvg, boxAvg, ← Finset.mul_sum]
  ring

theorem boxAvg_const_le (k : ℕ) (c : ℝ≥0∞) : boxAvg k (fun _ => c) ≤ c := by
  rw [boxAvg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have h : ENNReal.ofReal ((k : ℝ) ^ 3) = ((k ^ 3 : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
  rw [h]
  exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

theorem measurableSet_centres (E : ℕ) (β : Fin 3 → ℕ) : MeasurableSet (centres E β) := by
  have h : centres E β = ⋂ b, {y : Fin 3 → ℝ | -(1 / 2) + (E : ℝ) * β b + √E < y b ∧
      y b < -(1 / 2) + (E : ℝ) * (β b + 1) - √E} := by
    ext y
    simp [centres]
  rw [h]
  refine MeasurableSet.iInter fun b => ?_
  exact (measurableSet_lt measurable_const (measurable_pi_apply b)).inter
    (measurableSet_lt (measurable_pi_apply b) measurable_const)

/-- An average over the centres of a function bounded by a part that depends only on the box and a
multiple of another function. -/
theorem centreAvg_le {E k : ℕ} {F H' : (Fin 3 → ℕ) → (Fin 3 → ℝ) → ℝ≥0∞}
    {G : (Fin 3 → ℕ) → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ β, (∀ b, β b < k) → ∀ y ∈ centres E β, F β y ≤ G β + c * H' β y) :
    centreAvg E k F ≤ boxAvg k G + c * centreAvg E k H' := by
  rw [centreAvg, centreAvg, ← boxAvg_const_mul, ← boxAvg_add]
  refine boxAvg_mono fun β hβ => ?_
  refine (mul_le_mul_right (setLIntegral_mono' (measurableSet_centres E β) (h β hβ)) _).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ hc, setLIntegral_const, mul_add]
  refine add_le_add ?_ (le_of_eq (by ring))
  rw [mul_comm (G β), ← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

/-! ### The scales -/

theorem scales_small {c C u : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u) (hu' : u ≤ 1 / 1000)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ D ≥ D₁, ∀ E : ℕ, c * D ^ u ≤ E → (E : ℝ) ≤ C * D ^ u →
      1 ≤ D ∧ 0 < E ∧ (E : ℝ) ^ (-(1 / 5) : ℝ) ≤ ε ∧ D⁻¹ * (E : ℝ) ^ (402 : ℝ) ≤ ε ∧ D⁻¹ ≤ ε := by
  have h1 : Tendsto (fun E : ℕ => (E : ℝ) ^ (-(1 / 5) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds hε))
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 (Cov.eventually_side hc hu (max 1 N₀))
  have h2 : Tendsto (fun D : ℝ => C ^ (402 : ℝ) * D ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (C ^ (402 : ℝ))
    rwa [mul_zero] at this
  obtain ⟨D₂, hD₂⟩ := eventually_atTop.1 (h2.eventually (ge_mem_nhds hε))
  obtain ⟨D₃, hD₃⟩ := eventually_atTop.1 (tendsto_inv_atTop_zero.eventually (ge_mem_nhds hε))
  refine ⟨max 1 (max D₁ (max D₂ D₃)), fun D hD E hE hE' => ?_⟩
  have hD1 : 1 ≤ D := (le_max_left _ _).trans hD
  have hD0 : 0 < D := by linarith
  have h3 := hD₁ D (((le_max_left _ _).trans (le_max_right _ _)).trans hD) E hE
  have h4 := hD₂ D (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hD)
  have h5 := hD₃ D (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hD)
  refine ⟨hD1, lt_of_lt_of_le one_pos ((le_max_left _ _).trans h3),
    hN₀ E ((le_max_right _ _).trans h3), le_trans ?_ h4, h5⟩
  have h6 : (E : ℝ) ^ (402 : ℝ) ≤ C ^ (402 : ℝ) * D ^ (1 / 2 : ℝ) := by
    calc (E : ℝ) ^ (402 : ℝ) ≤ (C * D ^ u) ^ (402 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hE' (by norm_num)
      _ = C ^ (402 : ℝ) * D ^ (u * 402) := by
          rw [Real.mul_rpow hC.le (Real.rpow_nonneg hD0.le _), ← Real.rpow_mul hD0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)) (Real.rpow_nonneg hC.le _)
  calc D⁻¹ * (E : ℝ) ^ (402 : ℝ) ≤ D⁻¹ * (C ^ (402 : ℝ) * D ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hD0.le)
    _ = C ^ (402 : ℝ) * (D ^ (-1 : ℝ) * D ^ (1 / 2 : ℝ)) := by
        rw [Real.rpow_neg_one]
        ring
    _ = C ^ (402 : ℝ) * D ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_add hD0]
        norm_num

/-! ### The errors that depend only on the box -/

/-- The part of the vector that is not in the low piece. -/
def rest (X : BoxChoice) (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) (Φ : H (L := L) N) : ℝ≥0∞ :=
  ‖piece X.h E X.J β (middle D E) Φ‖ₑ ^ 2 + ‖cutCount E β (middle D E)ᶜ N Φ‖ₑ ^ 2

/-- The number errors of the low piece. -/
def numErr (X : BoxChoice) (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) (Φ : H (L := L) N) : ℝ≥0∞ :=
  ENNReal.ofReal D * countMean (cell L E β) (fun n => (n / (D * E ^ 3) - 1) ^ 2)
      (piece X.f E X.J β (middle D E) Φ) +
    ENNReal.ofReal D⁻¹ * ‖piece X.f E X.J β (middle D E) Φ +
      nPlus E β N (piece X.f E X.J β (middle D E) Φ)‖ₑ ^ 2

theorem basic_small {c C α₁ α₂ u : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ →
        boxAvg k (fun β => numErr X D E β Φ + rest X D E β Φ) + ENNReal.ofReal D⁻¹ ≤
          ENNReal.ofReal ε := by
  obtain ⟨C₁, D₁, h1⟩ := high_small (α₁ := α₁) (α₂ := α₂) hc hC hu
  obtain ⟨C₂, D₂, h2⟩ := number_small (α₁ := α₁) (α₂ := α₂) hc hC hu
  have hK : 0 < 1 + |C₁| + C + 2 * |C₂| := by positivity
  obtain ⟨D₃, h3⟩ := scales_small hc hC hu hu' (div_pos hε hK)
  refine ⟨max D₁ (max D₂ D₃), ?_⟩
  intro D r a E k X τ L _ N Φ hD hX
  obtain ⟨hD1, hE, h4, h5, h6⟩ := h3 D (((le_max_right _ _).trans (le_max_right _ _)).trans hD) E
    hX.side_lower hX.side_upper
  have h7 := h1 D r a E k X τ L inferInstance N Φ ((le_max_left _ _).trans hD) hX
  have h8 := h2 D r a E k X τ L inferInstance N Φ
    (((le_max_left _ _).trans (le_max_right _ _)).trans hD) hX
  have h9 := hX.displays.1
  have hD0 : 0 < D := by linarith
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hE0 : (0 : ℝ) < E := by linarith
  set e := ε / (1 + |C₁| + C + 2 * |C₂|)
  have he : 0 < e := div_pos hε hK
  -- the high piece
  have h10 : boxAvg k (fun β => ‖piece X.h E X.J β (middle D E) Φ‖ₑ ^ 2) ≤
      ENNReal.ofReal (|C₁| * e) := by
    refine h7.trans (ENNReal.ofReal_le_ofReal ?_)
    have h11 : (E : ℝ) ^ (402 - 1 / 5 : ℝ) ≤ (E : ℝ) ^ (402 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)
    have h12 : 0 ≤ (E : ℝ) ^ (402 - 1 / 5 : ℝ) := Real.rpow_nonneg hE0.le _
    calc C₁ * D⁻¹ * (E : ℝ) ^ (402 - 1 / 5 : ℝ) = C₁ * (D⁻¹ * (E : ℝ) ^ (402 - 1 / 5 : ℝ)) := by ring
      _ ≤ |C₁| * (D⁻¹ * (E : ℝ) ^ (402 - 1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₁| * e := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left h11 (inv_nonneg.2 hD0.le)).trans h5) (abs_nonneg _)
  -- the numbers of particles
  have h13 : boxAvg k (fun β => ENNReal.ofReal D * countMean (cell L E β)
      (fun n => (n / (D * E ^ 3) - 1) ^ 2) (piece X.f E X.J β (middle D E) Φ) +
        ‖cutCount E β (middle D E)ᶜ N Φ‖ₑ ^ 2) ≤ ENNReal.ofReal (C * e) := by
    have h14 : boxAvg k (fun β => ENNReal.ofReal D * countMean (cell L E β)
        (fun n => (n / (D * E ^ 3) - 1) ^ 2) (piece X.f E X.J β (middle D E) Φ) +
          ‖cutCount E β (middle D E)ᶜ N Φ‖ₑ ^ 2) ≤
        ENNReal.ofReal D * boxAvg k (fun β => ‖cutCount E β (middle D E)ᶜ N Φ‖ₑ ^ 2 +
          countMean (cell L E β) (fun n => (n / (D * E ^ 3) - 1) ^ 2)
            (piece X.f E X.J β (middle D E) Φ)) := by
      rw [← boxAvg_const_mul]
      refine boxAvg_mono fun β _ => ?_
      rw [mul_add, add_comm]
      refine add_le_add (le_mul_of_one_le_left' ?_) le_rfl
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hD1
    refine h14.trans ((mul_le_mul_right h9 _).trans ?_)
    rw [← ENNReal.ofReal_mul hD0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc D * (C * D⁻¹ * (E : ℝ) ^ (-(1 / 5) : ℝ)) = C * (E : ℝ) ^ (-(1 / 5) : ℝ) := by
          field_simp
      _ ≤ C * e := mul_le_mul_of_nonneg_left h4 hC.le
  -- the excitations
  have h15 : boxAvg k (fun β => ENNReal.ofReal D⁻¹ * ‖piece X.f E X.J β (middle D E) Φ +
      nPlus E β N (piece X.f E X.J β (middle D E) Φ)‖ₑ ^ 2) ≤ ENNReal.ofReal (2 * |C₂| * e) := by
    rw [boxAvg_const_mul]
    refine (mul_le_mul_right h8 _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hD0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h16 : D⁻¹ * (E : ℝ) ^ 5 ≤ e := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hD0.le)) h5
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)
    have h17 : (E : ℝ) ^ (-(92 : ℝ)) ≤ e :=
      (Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)).trans h4
    have h18 : 0 ≤ D⁻¹ * (E : ℝ) ^ 5 := by positivity
    have h19 : 0 ≤ (E : ℝ) ^ (-(92 : ℝ)) := Real.rpow_nonneg hE0.le _
    calc D⁻¹ * (C₂ * ((E : ℝ) ^ 5 + D * (E : ℝ) ^ (-(92 : ℝ)))) =
          C₂ * (D⁻¹ * (E : ℝ) ^ 5 + (E : ℝ) ^ (-(92 : ℝ))) := by field_simp
      _ ≤ |C₂| * (D⁻¹ * (E : ℝ) ^ 5 + (E : ℝ) ^ (-(92 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₂| * (e + e) := mul_le_mul_of_nonneg_left (add_le_add h16 h17) (abs_nonneg _)
      _ = 2 * |C₂| * e := by ring
  have h20 : boxAvg k (fun β => numErr X D E β Φ + rest X D E β Φ) =
      boxAvg k (fun β => ENNReal.ofReal D * countMean (cell L E β)
        (fun n => (n / (D * E ^ 3) - 1) ^ 2) (piece X.f E X.J β (middle D E) Φ) +
          ‖cutCount E β (middle D E)ᶜ N Φ‖ₑ ^ 2) +
      boxAvg k (fun β => ENNReal.ofReal D⁻¹ * ‖piece X.f E X.J β (middle D E) Φ +
        nPlus E β N (piece X.f E X.J β (middle D E) Φ)‖ₑ ^ 2) +
      boxAvg k (fun β => ‖piece X.h E X.J β (middle D E) Φ‖ₑ ^ 2) := by
    rw [← boxAvg_add, ← boxAvg_add]
    congr 1
    funext β
    rw [numErr, rest]
    ring
  rw [h20]
  refine (add_le_add (add_le_add (add_le_add h13 h15) h10) (ENNReal.ofReal_le_ofReal h6)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) he.le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h21 : e * (1 + |C₁| + C + 2 * |C₂|) = ε := div_mul_cancel₀ ε hK.ne'
  linarith

end Sector

end LandauDrag
