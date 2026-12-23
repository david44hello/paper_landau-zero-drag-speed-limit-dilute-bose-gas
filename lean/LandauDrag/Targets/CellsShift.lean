-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.FockCosine

@[expose] public section

/-!
# Oscillation of cosine sums on unit cells

A finite sum `G` of Neumann cosines of the cube `[0, E]³` extends to an even periodic function on
`ℝ³`. A translation by `h` multiplies the inner products of the cosines by cosines of `h`, so
`∫ |G(z + h) - G(z)|² dz ≤ 32 ∑ min(|p|², 1) |c_p|²` over a period, for `|h_a| ≤ 1`. The mean over
the translations between two points of a unit cell gives a Poincaré inequality on the unit cells.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace LandauDrag.CellAux

/-! ### One variable -/

theorem integral_cos_period {E : ℕ} (hE : 0 < E) (j : ℤ) (φ : ℝ) :
    ∫ s in (-(E : ℝ))..E, Real.cos (Real.pi * j / E * s + φ) =
      if j = 0 then 2 * E * Real.cos φ else 0 := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  split_ifs with hj
  · subst hj
    simp only [Int.cast_zero, mul_zero, zero_div, zero_mul, zero_add,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj
    have hω : Real.pi * j / E ≠ 0 :=
      div_ne_zero (mul_ne_zero Real.pi_ne_zero hj') hE'.ne'
    rw [intervalIntegral.integral_comp_mul_add (fun x => Real.cos x) hω, integral_cos]
    have h1 : Real.pi * j / E * E + φ = (Real.pi * j / E * -(E : ℝ) + φ) + j * (2 * Real.pi) := by
      field_simp
      ring
    rw [h1, Real.sin_add_int_mul_two_pi, sub_self, smul_zero]

theorem integral_cosR_shift {E : ℕ} (hE : 0 < E) (n k : ℕ) (h h' : ℝ) :
    ∫ s in (-(E : ℝ))..E, cosR E n (s + h) * cosR E k (s + h') =
      if n = k then 2 * Real.cos (Real.pi * n / E * (h - h')) else 0 := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  set c : ℕ → ℝ := fun n => if n = 0 then 1 else √2 with hc
  have h1 : ∀ s, cosR E n (s + h) * cosR E k (s + h') = ((E : ℝ)⁻¹ * (c n * c k) / 2) *
      (Real.cos (Real.pi * ((n : ℤ) - (k : ℤ) : ℤ) / E * s +
          (Real.pi * n / E * h - Real.pi * k / E * h')) +
        Real.cos (Real.pi * ((n : ℤ) + (k : ℤ) : ℤ) / E * s +
          (Real.pi * n / E * h + Real.pi * k / E * h'))) := by
    intro s
    have h2 : Real.pi * ((n : ℤ) - (k : ℤ) : ℤ) / E * s +
        (Real.pi * n / E * h - Real.pi * k / E * h') =
        Real.pi * n / E * (s + h) - Real.pi * k / E * (s + h') := by
      push_cast; ring
    have h3 : Real.pi * ((n : ℤ) + (k : ℤ) : ℤ) / E * s +
        (Real.pi * n / E * h + Real.pi * k / E * h') =
        Real.pi * n / E * (s + h) + Real.pi * k / E * (s + h') := by
      push_cast; ring
    have h4 : (√(E : ℝ))⁻¹ * (√(E : ℝ))⁻¹ = (E : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hE'.le]
    rw [h2, h3, Real.cos_sub, Real.cos_add, ← h4]
    simp only [cosR, hc]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_cos_period hE, integral_cos_period hE]
  by_cases hnk : n = k
  · subst hnk
    rw [ite_eq_left rfl, ite_eq_left (sub_self _)]
    by_cases hn : n = 0
    · subst hn
      simp [hc]
      field_simp
      norm_num
    · have h5 : ((n : ℤ) + (n : ℤ)) ≠ 0 := by omega
      have h6 : c n * c n = 2 := by
        simp only [hc, ite_eq_right hn]; exact Real.mul_self_sqrt zero_le_two
      rw [ite_eq_right h5, h6]
      field_simp
      ring_nf
  · have h5 : ((n : ℤ) + (k : ℤ)) ≠ 0 := by omega
    have h6 : ((n : ℤ) - (k : ℤ)) ≠ 0 := by omega
    rw [ite_eq_right hnk, ite_eq_right h5, ite_eq_right h6]
    ring

/-! ### Three variables -/

/-- The product of three normalised cosines. -/
def cos3 (E : ℕ) (q : Fin 3 → ℕ) (z : Fin 3 → ℝ) : ℝ := ∏ a, cosR E (q a) (z a)

theorem continuous_cos3 (E : ℕ) (q : Fin 3 → ℕ) : Continuous (cos3 E q) :=
  continuous_finsetProd _ fun a _ => (continuous_cosR E (q a)).comp (continuous_apply a)

/-- The period cube `(-E, E]³`. -/
def period (E : ℕ) : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Ioc (-(E : ℝ)) E

theorem measurableSet_period (E : ℕ) : MeasurableSet (period E) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem period_subset (E : ℕ) :
    period E ⊆ Set.Icc (fun _ => -(E : ℝ)) (fun _ => (E : ℝ)) := fun z hz =>
  ⟨fun a => (hz a (Set.mem_univ a)).1.le, fun a => (hz a (Set.mem_univ a)).2⟩

theorem integrableOn_period {F : (Fin 3 → ℝ) → ℝ} (hF : Continuous F) (E : ℕ) :
    IntegrableOn F (period E) :=
  (hF.continuousOn.integrableOn_compact isCompact_Icc).mono_set (period_subset E)

theorem integral_cos3_shift {E : ℕ} (hE : 0 < E) (p q : Fin 3 → ℕ) (h h' : Fin 3 → ℝ) :
    ∫ z in period E, cos3 E p (z + h) * cos3 E q (z + h') =
      if p = q then 8 * ∏ a, Real.cos (Real.pi * p a / E * (h a - h' a)) else 0 := by
  have h1 : ∀ z : Fin 3 → ℝ, cos3 E p (z + h) * cos3 E q (z + h') =
      ∏ a, cosR E (p a) (z a + h a) * cosR E (q a) (z a + h' a) := fun z => by
    rw [cos3, cos3, ← Finset.prod_mul_distrib]; rfl
  simp_rw [h1]
  have h2 : (volume : Measure (Fin 3 → ℝ)).restrict (period E) =
      Measure.pi fun _ : Fin 3 => volume.restrict (Set.Ioc (-(E : ℝ)) E) :=
    Measure.restrict_pi_pi _ _
  rw [h2, integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun a s => cosR E (p a) (s + h a) * cosR E (q a) (s + h' a))]
  have hle : -(E : ℝ) ≤ E := by linarith [Nat.cast_nonneg (α := ℝ) E]
  have h3 : ∀ a, ∫ s in Set.Ioc (-(E : ℝ)) E,
      cosR E (p a) (s + h a) * cosR E (q a) (s + h' a) =
      if p a = q a then 2 * Real.cos (Real.pi * p a / E * (h a - h' a)) else 0 := fun a => by
    rw [← intervalIntegral.integral_of_le hle]
    exact integral_cosR_shift hE _ _ _ _
  simp_rw [h3]
  rw [Finset.prod_ite_zero]
  by_cases hpq : p = q
  · rw [ite_eq_left hpq, ite_eq_left fun a _ => congrFun hpq a, Finset.prod_mul_distrib]
    norm_num
  · rw [ite_eq_right hpq, ite_eq_right fun h => hpq (funext fun a => h a (Finset.mem_univ a))]

theorem integral_cos3_diff {E : ℕ} (hE : 0 < E) (p q : Fin 3 → ℕ) (h : Fin 3 → ℝ) :
    ∫ z in period E, (cos3 E p (z + h) - cos3 E p z) * (cos3 E q (z + h) - cos3 E q z) =
      if p = q then 16 * (1 - ∏ a, Real.cos (Real.pi * p a / E * h a)) else 0 := by
  have hc : ∀ (q : Fin 3 → ℕ) (h : Fin 3 → ℝ), Continuous fun z => cos3 E q (z + h) := fun q h =>
    (continuous_cos3 E q).comp (continuous_id.add continuous_const)
  have hi : ∀ h h' : Fin 3 → ℝ, Integrable (fun z => cos3 E p (z + h) * cos3 E q (z + h'))
      (volume.restrict (period E)) := fun h h' => integrableOn_period ((hc p h).mul (hc q h')) E
  have h1 : ∀ z, (cos3 E p (z + h) - cos3 E p z) * (cos3 E q (z + h) - cos3 E q z) =
      (cos3 E p (z + h) * cos3 E q (z + h) - cos3 E p (z + h) * cos3 E q (z + 0)) -
        (cos3 E p (z + 0) * cos3 E q (z + h) - cos3 E p (z + 0) * cos3 E q (z + 0)) := fun z => by
    rw [add_zero]; ring
  simp_rw [h1]
  have h2 : ∀ g : Fin 3 → ℝ, Integrable (fun z => cos3 E p (z + g) * cos3 E q (z + h) -
      cos3 E p (z + g) * cos3 E q (z + 0)) (volume.restrict (period E)) := fun g =>
    (hi g h).sub (hi g 0)
  rw [integral_sub (h2 h) (h2 0), integral_sub (hi _ _) (hi _ _), integral_sub (hi _ _) (hi _ _)]
  simp_rw [integral_cos3_shift hE]
  by_cases hpq : p = q
  · simp only [ite_eq_left hpq, sub_self, mul_zero, Real.cos_zero, Finset.prod_const_one, Pi.zero_apply,
      sub_zero, zero_sub, mul_neg, Real.cos_neg]
    ring
  · simp only [ite_eq_right hpq, sub_self]

theorem one_sub_prod_cos_le (θ : Fin 3 → ℝ) :
    1 - ∏ a, Real.cos (θ a) ≤ 2 * min (∑ a, θ a ^ 2) 1 := by
  rw [Fin.prod_univ_three, Fin.sum_univ_three]
  have h1 : ∀ a, 1 - Real.cos (θ a) ≤ θ a ^ 2 / 2 := fun a => by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ a)]
  have h2 : ∀ a, 0 ≤ 1 - Real.cos (θ a) := fun a => by linarith [Real.cos_le_one (θ a)]
  have h3 : ∀ a, |Real.cos (θ a)| ≤ 1 := fun a => Real.abs_cos_le_one _
  have h4 : |Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (h3 0) (abs_nonneg _) (h3 1)) (abs_nonneg _) (h3 2)
  have h5 : |Real.cos (θ 0) * Real.cos (θ 1)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (h3 0) (abs_nonneg _) (h3 1)
  rcases le_total (θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2) 1 with h | h
  · rw [min_eq_left h]
    have h6 : 1 - Real.cos (θ 0) * Real.cos (θ 1) * Real.cos (θ 2) =
        (1 - Real.cos (θ 0)) + Real.cos (θ 0) * (1 - Real.cos (θ 1)) +
          Real.cos (θ 0) * Real.cos (θ 1) * (1 - Real.cos (θ 2)) := by ring
    have h7 : Real.cos (θ 0) * (1 - Real.cos (θ 1)) ≤ 1 * (1 - Real.cos (θ 1)) :=
      mul_le_mul_of_nonneg_right (Real.cos_le_one _) (h2 1)
    have h8 : Real.cos (θ 0) * Real.cos (θ 1) * (1 - Real.cos (θ 2)) ≤
        1 * (1 - Real.cos (θ 2)) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans h5) (h2 2)
    rw [h6]
    nlinarith [h1 0, h1 1, h1 2, sq_nonneg (θ 0), sq_nonneg (θ 1), sq_nonneg (θ 2)]
  · rw [min_eq_right h]
    linarith [(abs_le.1 h4).1]

/-- A finite sum of cosines. -/
def cosSum (E : ℕ) (S : Finset (Fin 3 → ℕ)) (c : (Fin 3 → ℕ) → ℂ) (z : Fin 3 → ℝ) : ℂ :=
  ∑ q ∈ S, c q * (cos3 E q z : ℂ)

theorem continuous_cosSum (E : ℕ) (S : Finset (Fin 3 → ℕ)) (c : (Fin 3 → ℕ) → ℂ) :
    Continuous (cosSum E S c) :=
  continuous_finsetSum _ fun q _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_cos3 E q))

theorem freq_sq (E : ℕ) (q : Fin 3 → ℕ) : freq E q ^ 2 = ∑ a, (Real.pi * q a / E) ^ 2 := by
  rw [freq, eucl, Real.sq_sqrt (by positivity)]

/-- The translation estimate for a finite sum of cosines. -/
theorem integral_shift_le {E : ℕ} (hE : 0 < E) (S : Finset (Fin 3 → ℕ)) (c : (Fin 3 → ℕ) → ℂ)
    {h : Fin 3 → ℝ} (hh : ∀ a, |h a| ≤ 1) :
    ∫ z in period E, ‖cosSum E S c (z + h) - cosSum E S c z‖ ^ 2 ≤
      32 * ∑ q ∈ S, min (freq E q ^ 2) 1 * ‖c q‖ ^ 2 := by
  set d : (Fin 3 → ℕ) → (Fin 3 → ℝ) → ℝ := fun q z => cos3 E q (z + h) - cos3 E q z with hd
  have hdc : ∀ q, Continuous (d q) := fun q =>
    ((continuous_cos3 E q).comp (continuous_id.add continuous_const)).sub (continuous_cos3 E q)
  have h1 : ∀ z, ((‖cosSum E S c (z + h) - cosSum E S c z‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ q ∈ S, (c p * conj (c q)) * ((d p z * d q z : ℝ) : ℂ) := by
    intro z
    have h2 : cosSum E S c (z + h) - cosSum E S c z = ∑ q ∈ S, c q * (d q z : ℂ) := by
      rw [cosSum, cosSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hd]; push_cast; ring
    rw [h2, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  have hint : ∀ p q, Integrable (fun z => (c p * conj (c q)) * ((d p z * d q z : ℝ) : ℂ))
      (volume.restrict (period E)) := fun p q =>
    (integrableOn_period ((hdc p).mul (hdc q)) E).ofReal.const_mul _
  have h3 : ((∫ z in period E, ‖cosSum E S c (z + h) - cosSum E S c z‖ ^ 2 : ℝ) : ℂ) =
      ((∑ q ∈ S, ‖c q‖ ^ 2 * (16 * (1 - ∏ a, Real.cos (Real.pi * q a / E * h a))) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [h1]
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_finsetSum _ fun q _ => hint p q]
    simp_rw [integral_const_mul, integral_complex_ofReal]
    have h4 : ∀ q, ∫ z in period E, d p z * d q z =
        if p = q then 16 * (1 - ∏ a, Real.cos (Real.pi * p a / E * h a)) else 0 := fun q =>
      integral_cos3_diff hE p q h
    simp_rw [h4]
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [ite_eq_right (Ne.symm hq)]; simp)
      (fun h => (h hp).elim), ite_eq_left rfl, Complex.mul_conj']
    push_cast; ring
  rw [Complex.ofReal_injective h3, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have h5 := one_sub_prod_cos_le fun a => Real.pi * q a / E * h a
  have h6 : min (∑ a, (Real.pi * q a / E * h a) ^ 2) 1 ≤ min (freq E q ^ 2) 1 := by
    refine min_le_min_right _ ?_
    rw [freq_sq]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_pow]
    have h7 : h a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hh a)
    exact mul_le_of_le_one_right (sq_nonneg _) h7
  nlinarith [sq_nonneg ‖c q‖, mul_le_mul_of_nonneg_left (h5.trans
    (mul_le_mul_of_nonneg_left h6 zero_le_two)) (sq_nonneg ‖c q‖)]

/-! ### The unit cells -/

/-- The unit cube `[0, 1)³`. -/
def unitCube : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1

theorem measurableSet_unitCube : MeasurableSet unitCube :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_unitCube : volume unitCube = 1 := by
  rw [unitCube, Real.volume_pi_Ico]
  simp

/-- The integer corner of a cell. -/
def corn {E : ℕ} (δ : Fin 3 → Fin E) : Fin 3 → ℝ := fun a => ((δ a : ℕ) : ℝ)

/-- The sum of the integrals over the unit cells of the cube is at most the integral over a
period. -/
theorem sum_cells_le {E : ℕ} (F : (Fin 3 → ℝ) → ℝ≥0∞) :
    ∑ δ : Fin 3 → Fin E, ∫⁻ t in unitCube, F (corn δ + t) ≤
      ∫⁻ z in Set.Icc (fun _ => (0 : ℝ)) (fun _ : Fin 3 => (E : ℝ)), F z := by
  set T : (Fin 3 → Fin E) → Set (Fin 3 → ℝ) := fun δ => (fun z => -corn δ + z) ⁻¹' unitCube with hT
  have hTm : ∀ δ, MeasurableSet (T δ) := fun δ => (measurable_const_add _) measurableSet_unitCube
  have h1 : ∀ δ, ∫⁻ t in unitCube, F (corn δ + t) = ∫⁻ z in T δ, F z := by
    intro δ
    rw [← lintegral_indicator measurableSet_unitCube, ← lintegral_indicator (hTm δ),
      ← lintegral_add_left_eq_self ((T δ).indicator F) (corn δ)]
    refine lintegral_congr fun t => ?_
    have h2 : corn δ + t ∈ T δ ↔ t ∈ unitCube := by
      rw [hT, Set.mem_preimage, neg_add_cancel_left]
    by_cases ht : t ∈ unitCube
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (h2.2 ht)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem fun h => ht (h2.1 h)]
  have hmem : ∀ δ z, z ∈ T δ → ∀ a, ((δ a : ℕ) : ℝ) ≤ z a ∧ z a < (δ a : ℕ) + 1 := by
    intro δ z hz a
    have h2 := hz a (Set.mem_univ a)
    simp only [Pi.add_apply, Pi.neg_apply, corn, Set.mem_Ico] at h2
    constructor <;> linarith [h2.1, h2.2]
  have hdis : ((Finset.univ : Finset (Fin 3 → Fin E)) :
      Set (Fin 3 → Fin E)).PairwiseDisjoint T := by
    intro δ _ δ' _ hne
    refine Set.disjoint_left.2 fun z hz hz' => hne (funext fun a => Fin.ext ?_)
    have h2 := hmem δ z hz a
    have h3 := hmem δ' z hz' a
    have h4 : ((δ a : ℕ) : ℝ) < (δ' a : ℕ) + 1 := h2.1.trans_lt h3.2
    have h5 : ((δ' a : ℕ) : ℝ) < (δ a : ℕ) + 1 := h3.1.trans_lt h2.2
    have h6 : (δ a : ℕ) < (δ' a : ℕ) + 1 := by exact_mod_cast h4
    have h7 : (δ' a : ℕ) < (δ a : ℕ) + 1 := by exact_mod_cast h5
    omega
  simp_rw [h1]
  rw [← lintegral_biUnion_finset hdis fun δ _ => hTm δ]
  refine lintegral_mono_set ?_
  intro z hz
  simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion] at hz
  obtain ⟨δ, hδ⟩ := hz
  refine ⟨fun a => (Nat.cast_nonneg _).trans (hmem δ z hδ a).1, fun a => ?_⟩
  have h2 : ((δ a : ℕ) : ℝ) + 1 ≤ E := by exact_mod_cast (δ a).2
  exact (hmem δ z hδ a).2.le.trans h2

/-- **Poincaré inequality on the unit cells** for a finite sum of cosines, with the sharp behaviour
at high frequencies. -/
theorem osc_le {E : ℕ} (hE : 0 < E) (S : Finset (Fin 3 → ℕ)) (c : (Fin 3 → ℕ) → ℂ) :
    ∑ δ : Fin 3 → Fin E, ∫⁻ t in unitCube, ∫⁻ s in unitCube,
        ‖cosSum E S c (corn δ + s) - cosSum E S c (corn δ + t)‖ₑ ^ 2 ≤
      ENNReal.ofReal (256 * ∑ q ∈ S, min (freq E q ^ 2) 1 * ‖c q‖ ^ 2) := by
  set G := cosSum E S c with hG
  have hGc : Continuous G := continuous_cosSum E S c
  set W : Set (Fin 3 → ℝ) := Set.Icc (fun _ => (-1 : ℝ)) (fun _ => 1) with hW
  have hWm : MeasurableSet W := measurableSet_Icc
  set Φ : (Fin 3 → ℝ) → ℝ≥0∞ := fun z => ∫⁻ h in W, ‖G (z + h) - G z‖ₑ ^ 2 with hΦ
  -- the inner integral as an integral over translations
  have h1 : ∀ δ : Fin 3 → Fin E, ∀ t ∈ unitCube, ∫⁻ s in unitCube,
      ‖G (corn δ + s) - G (corn δ + t)‖ₑ ^ 2 ≤ Φ (corn δ + t) := by
    intro δ t ht
    rw [← lintegral_indicator measurableSet_unitCube, ← lintegral_add_left_eq_self _ t, hΦ]
    simp only
    rw [← lintegral_indicator hWm]
    refine lintegral_mono fun h => ?_
    by_cases hth : t + h ∈ unitCube
    · have hhW : h ∈ W := by
        refine ⟨fun a => ?_, fun a => ?_⟩ <;>
        · have h2 := hth a (Set.mem_univ a)
          have h3 := ht a (Set.mem_univ a)
          simp only [Pi.add_apply, Set.mem_Ico] at h2 h3
          simp only
          linarith [h2.1, h2.2, h3.1, h3.2]
      rw [Set.indicator_of_mem hth, Set.indicator_of_mem hhW, add_assoc]
    · rw [Set.indicator_of_notMem hth]; exact bot_le
  have hmeas : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => ‖G (p.1 + p.2) - G p.1‖ₑ ^ 2 := by
    have h2 : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => G (p.1 + p.2) - G p.1 := by fun_prop
    exact h2.measurable.enorm.pow_const 2
  set K : ℝ := 32 * ∑ q ∈ S, min (freq E q ^ 2) 1 * ‖c q‖ ^ 2 with hK
  -- the integral over a period for a fixed translation
  have h2 : ∀ h ∈ W, ∫⁻ z in period E, ‖G (z + h) - G z‖ₑ ^ 2 ≤ ENNReal.ofReal K := by
    intro h hh
    have hc : Continuous fun z => ‖G (z + h) - G z‖ ^ 2 := by fun_prop
    have h3 : ∀ z, ‖G (z + h) - G z‖ₑ ^ 2 = ENNReal.ofReal (‖G (z + h) - G z‖ ^ 2) := fun z => by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [h3]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_period hc E)
      (Eventually.of_forall fun z => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_shift_le hE S c fun a => abs_le.2 ⟨hh.1 a, hh.2 a⟩)
  have hae : (Set.Icc (fun _ => (0 : ℝ)) (fun _ : Fin 3 => (E : ℝ))) ≤ᵐ[volume] period E := by
    have h3 : period E =ᵐ[volume] Set.Icc (fun _ => -(E : ℝ)) (fun _ : Fin 3 => (E : ℝ)) :=
      Measure.univ_pi_Ioc_ae_eq_Icc
    have h4 : Set.Icc (fun _ => (0 : ℝ)) (fun _ : Fin 3 => (E : ℝ)) ⊆
        Set.Icc (fun _ => -(E : ℝ)) (fun _ : Fin 3 => (E : ℝ)) :=
      Set.Icc_subset_Icc_left fun a => by
        simp only [Left.neg_nonpos_iff]; exact Nat.cast_nonneg _
    filter_upwards [h3] with z hz hz'
    exact (Eq.symm hz).mp (h4 hz')
  calc ∑ δ : Fin 3 → Fin E, ∫⁻ t in unitCube, ∫⁻ s in unitCube,
        ‖G (corn δ + s) - G (corn δ + t)‖ₑ ^ 2
      ≤ ∑ δ : Fin 3 → Fin E, ∫⁻ t in unitCube, Φ (corn δ + t) :=
        Finset.sum_le_sum fun δ _ => setLIntegral_mono' measurableSet_unitCube (h1 δ)
    _ ≤ ∫⁻ z in Set.Icc (fun _ => (0 : ℝ)) (fun _ : Fin 3 => (E : ℝ)), Φ z := sum_cells_le Φ
    _ ≤ ∫⁻ z in period E, Φ z := lintegral_mono' (Measure.restrict_mono_ae hae) le_rfl
    _ = ∫⁻ h in W, ∫⁻ z in period E, ‖G (z + h) - G z‖ₑ ^ 2 :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ _h in W, ENNReal.ofReal K := setLIntegral_mono' hWm h2
    _ = ENNReal.ofReal (256 * ∑ q ∈ S, min (freq E q ^ 2) 1 * ‖c q‖ ^ 2) := by
        have h3 : volume W = ENNReal.ofReal 8 := by
          rw [hW, Real.volume_Icc_pi]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (by norm_num)]
          norm_num
        have hK0 : 0 ≤ K := by
          rw [hK]
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ =>
            mul_nonneg (le_min (sq_nonneg _) zero_le_one) (sq_nonneg _))
        rw [setLIntegral_const, h3, ← ENNReal.ofReal_mul hK0]
        congr 1
        rw [hK]; ring

end LandauDrag.CellAux
