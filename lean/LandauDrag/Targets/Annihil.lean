-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.StaticSetup
public import LandauDrag.Targets.FockAlgebra
public import LandauDrag.Targets.AnnihilSplit

@[expose] public section

/-!
# The averaged annihilation estimate

Displays (2.7) and (2.8) of the paper: the operator `c_z` splits the field `L_z`, and averaging the
centre of the test turns the energy bound (2.5) into a bound for `c_z φ_z`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

/-- On the low band `D ĝ(p)` is bounded below, everywhere it is bounded, and `D ĝ(0)` is close to
`8 π α`. The support radius `C/D` of `g` and `J/E = o(D)` are used. -/
theorem weight_facts {c C α₁ α₂ u : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u) (hu' : u ≤ 1 / 1000)
    (hα : 0 < α₁) :
    ∃ c' C' D₁ : ℝ, 0 < c' ∧ ∀ (D r a : ℝ) (E : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ),
      D₁ ≤ D → BoxScales u c C α₁ α₂ D E r a X τ →
        (∀ q, freq E q ≤ X.J / E → c' ≤ D * cosTransform X.g E q) ∧
        (∀ q, |D * cosTransform X.g E q| ≤ C') ∧
        ∀ q, |D * cosTransform X.g E q - 8 * Real.pi * (D * a)| ≤
          C' * ((D * E)⁻¹ + (freq E q / D) ^ 2) := by
  set P := (8 * Real.pi + C) * α₂ with hP
  set C' := |P| + |C * α₂| + |P * C ^ 2| with hC'
  have hC0 : 0 ≤ C' := by positivity
  set ε := min 1 (α₁ / (2 * C' + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : C' * (ε + ε ^ 2) ≤ α₁ := by
    have h1 : ε * (2 * C' + 1) ≤ α₁ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : ε ^ 2 ≤ ε := by nlinarith
    nlinarith
  obtain ⟨D₁, h⟩ := Annih.scales_large (α₁ := α₁) (α₂ := α₂) hc hC hu hu' 1 hε0
  refine ⟨α₁, C', D₁, hα, fun D r a E X τ hD hS => ?_⟩
  obtain ⟨h1, h2, -, h3, h4⟩ := h D r a E X τ hD hS
  have hD0 : 0 < D := hS.D_pos
  have hE0 : (0 : ℝ) < E := by linarith
  have hb := Annih.transform_bounds hC hα h1 h2 hS
  have hdiff : ∀ q, |D * cosTransform X.g E q - 8 * Real.pi * (D * a)| ≤
      C' * ((D * E)⁻¹ + (freq E q / D) ^ 2) := by
    intro q
    refine (hb q).2.trans ?_
    have h5 : C * α₂ ≤ C' := by
      have := le_abs_self (C * α₂); have := abs_nonneg P; have := abs_nonneg (P * C ^ 2)
      linarith
    have h6 : P * C ^ 2 ≤ C' := by
      have := le_abs_self (P * C ^ 2); have := abs_nonneg P; have := abs_nonneg (C * α₂)
      linarith
    rw [mul_add]
    gcongr
  refine ⟨fun q hq => ?_, fun q => (hb q).1.trans ?_, hdiff⟩
  · have h5 := (abs_le.1 (hdiff q)).1
    have h6 : freq E q / D ≤ ε := by rw [div_le_iff₀ hD0]; exact hq.trans h3
    have h7 : C' * ((D * E)⁻¹ + (freq E q / D) ^ 2) ≤ α₁ := by
      refine le_trans ?_ hε2
      have h8 : 0 ≤ freq E q / D := div_nonneg (Annih.freq_nonneg E q) hD0.le
      gcongr
    have h9 : 3 * α₁ ≤ Real.pi * (D * a) :=
      mul_le_mul Real.pi_gt_three.le hS.alpha_lower hα.le Real.pi_pos.le
    linarith
  · have := le_abs_self P; have := abs_nonneg (C * α₂); have := abs_nonneg (P * C ^ 2)
    linarith

/-- For `|z|² ≤ 12 D v` every mode has a positive quasiparticle energy, and display (2.7) holds:
`s τ_p / (D_p D̃_p)` is bounded. -/
theorem weight_bound {c C α₁ α₂ u : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u) (hu' : u ≤ 1 / 1000)
    (hα : 0 < α₁) :
    ∃ C' D₁ : ℝ, ∀ (D r a : ℝ) (E : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (z : ℂ),
      D₁ ≤ D → BoxScales u c C α₁ α₂ D E r a X τ → ‖z‖ ^ 2 ≤ 12 * D * E ^ 3 →
        ∀ q ≠ 0, 0 < τ q ∧ 0 < τ q + 2 * potTerm X E z q ∧
          τ q / quasiEnergy (τ q) (potTerm X E z q) ≤ C' ∧
          ‖z‖ ^ 2 / (D * E ^ 3) * (τ q / quasiEnergy (τ q) (potTerm X E z q)) ≤
            C' * (quasiEnergy (τ q) (potTerm X E z q) / (if freq E q ≤ X.J / E then 1 else X.J)) ∧
          ‖z‖ ^ 2 / (D * E ^ 3) * (τ q / quasiEnergy (τ q) (potTerm X E z q)) ≤ C' := by
  obtain ⟨c', Cw, D₂, hc', hw⟩ := weight_facts (α₂ := α₂) hc hC hu hu' hα
  obtain ⟨D₃, hs⟩ := Annih.scales_large (α₁ := α₁) (α₂ := α₂) hc hC hu hu'
    (48 * |Cw| / c ^ 3) one_pos
  refine ⟨24 + 24 / c ^ 2 + 1 / c', max D₂ D₃, fun D r a E X τ z hD hS hz q hq => ?_⟩
  obtain ⟨hlow, hall, -⟩ := hw D r a E X τ ((le_max_left _ _).trans hD) hS
  obtain ⟨-, hE1, hEM, -, -⟩ := hs D r a E X τ ((le_max_right _ _).trans hD) hS
  have hD0 : 0 < D := hS.D_pos
  have hE0 : (0 : ℝ) < E := by linarith
  have hfreq : 0 < freq E q := Annih.freq_pos (by exact_mod_cast hE0) hq
  have hτ : 0 < τ q := lt_of_lt_of_le (by positivity) (hS.tau_lower q hq)
  set s : ℝ := ‖z‖ ^ 2 / (D * E ^ 3) with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hs12 : s ≤ 12 := by
    rw [hsdef, div_le_iff₀ (by positivity)]
    linarith
  have ht : potTerm X E z q = s * (D * cosTransform X.g E q) := by
    rw [potTerm, hsdef]
    field_simp
  set t := potTerm X E z q with htdef
  obtain ⟨hedge, -⟩ := Annih.band_edge hc hE1 hS
  -- the two bands
  have hband : 0 < τ q + 2 * t ∧ τ q ≤ 2 * (τ q + 2 * t) ∧
      0 < (if freq E q ≤ X.J / E then 1 else X.J) ∧
      (if freq E q ≤ X.J / E then 1 else X.J) * s ≤
        (24 / c ^ 2 + 1 / c') * (τ q + 2 * t) := by
    by_cases hq' : freq E q ≤ X.J / E
    · have h1 : c' * s ≤ t := by
        rw [ht, mul_comm]
        exact mul_le_mul_of_nonneg_left (hlow q hq') hs0
      have h2 : 0 ≤ t := le_trans (by positivity) h1
      have h3 : 0 < τ q + 2 * t := by linarith
      simp only [hq', ite_true, one_mul]
      refine ⟨h3, by linarith, one_pos, ?_⟩
      have h4 : s ≤ 1 / c' * (τ q + 2 * t) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc']
        linarith
      have h5 : 0 ≤ 24 / c ^ 2 * (τ q + 2 * t) := by positivity
      linarith
    · have hq2 : X.J / E < freq E q := not_le.1 hq'
      set j := X.J / E with hj
      have hj0 : 0 < j := lt_of_lt_of_le (by positivity) hedge
      have hJ : X.J = j * E := by rw [hj]; field_simp
      have h1 : c * j ^ 2 ≤ τ q :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj0.le hq2.le 2) hc.le).trans
          (hS.tau_lower q hq)
      have h2 : 48 * |Cw| ≤ τ q := by
        have h3 : 48 * |Cw| ≤ E * c ^ 3 := (div_le_iff₀ (by positivity)).1 hEM
        have h4 : (c * E) ^ 2 ≤ j ^ 2 := pow_le_pow_left₀ (by positivity) hedge 2
        have h5 : (E : ℝ) ≤ E ^ 2 := by nlinarith
        calc 48 * |Cw| ≤ E * c ^ 3 := h3
          _ ≤ E ^ 2 * c ^ 3 := by gcongr
          _ = c * (c * E) ^ 2 := by ring
          _ ≤ c * j ^ 2 := by gcongr
          _ ≤ τ q := h1
      have h6 : |t| ≤ 12 * |Cw| := by
        rw [ht, abs_mul, abs_of_nonneg hs0]
        exact mul_le_mul hs12 ((hall q).trans (le_abs_self _)) (abs_nonneg _) (by norm_num)
      have h7 := (abs_le.1 h6).1
      have h8 : τ q ≤ 2 * (τ q + 2 * t) := by linarith
      have h9 : 0 < τ q + 2 * t := by linarith
      simp only [hq', ite_false]
      refine ⟨h9, h8, by rw [hJ]; positivity, ?_⟩
      have h10 : X.J * s ≤ 24 / c ^ 2 * (τ q + 2 * t) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), hJ]
        have h11 : c ^ 2 * (j * E) ≤ c * j ^ 2 := by
          have := mul_le_mul_of_nonneg_left hedge (by positivity : 0 ≤ c * j)
          nlinarith
        calc j * E * s * c ^ 2 = c ^ 2 * (j * E) * s := by ring
          _ ≤ τ q * 12 := mul_le_mul (h11.trans h1) hs12 hs0 hτ.le
          _ ≤ 24 * (τ q + 2 * t) := by linarith
      have h12 : 0 ≤ 1 / c' * (τ q + 2 * t) := by positivity
      linarith
  obtain ⟨h1, h2, h3, h4⟩ := hband
  obtain ⟨h5, h6, h7⟩ := Annih.mode_bounds hτ h1 h2 hs12 h3 h4
  have h8 : 0 ≤ 24 / c ^ 2 := by positivity
  have h9 : 0 ≤ 1 / c' := by positivity
  have h10 := Annih.quasi_pos hτ h1
  refine ⟨hτ, h1, by linarith, h6.trans ?_, by linarith⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (div_pos h10 h3).le

/-- The facts about scales and weights in the form used below. -/
theorem Annih.setup {c C α₁ α₂ u : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (R : ℝ) :
    ∃ K D₁ : ℝ, 0 < K ∧ ∀ (D r a : ℝ) (E : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ),
      D₁ ≤ D → BoxScales u c C α₁ α₂ D E r a X τ →
        16 ≤ (E : ℝ) ∧ R < √(E : ℝ) ∧ ∀ z : ℂ, ‖z‖ ^ 2 ≤ 12 * D * E ^ 3 → Annih.Good X τ E z K ∧
          ∀ q ≠ 0, ‖z‖ ^ 2 / (D * E ^ 3) * (τ q / quasiEnergy (τ q) (potTerm X E z q)) ≤
              K * (quasiEnergy (τ q) (potTerm X E z q) / (if freq E q ≤ X.J / E then 1 else X.J)) ∧
            ‖z‖ ^ 2 / (D * E ^ 3) * (τ q / quasiEnergy (τ q) (potTerm X E z q)) ≤ K := by
  obtain ⟨K₀, D₂, hw⟩ := weight_bound (α₂ := α₂) hc hC hu hu' hα
  obtain ⟨D₃, hs⟩ := Annih.scales_large (α₁ := α₁) (α₂ := α₂) hc hC hu hu'
    (16 + (|R| + 1) ^ 2) one_pos
  refine ⟨|K₀| + 1, max D₂ D₃, by positivity, fun D r a E X τ hD hS => ?_⟩
  obtain ⟨-, -, hE, -, -⟩ := hs D r a E X τ ((le_max_right _ _).trans hD) hS
  have hle : K₀ ≤ |K₀| + 1 := (le_abs_self _).trans (by linarith)
  refine ⟨by nlinarith [sq_nonneg (|R| + 1)], ?_, fun z hz => ?_⟩
  · have h1 : |R| + 1 ≤ √(E : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    linarith [le_abs_self R]
  · have h := hw D r a E X τ z ((le_max_left _ _).trans hD) hS hz
    refine ⟨fun q hq => ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2.1.trans hle⟩, fun q hq => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := h q hq
    refine ⟨h4.trans (mul_le_mul_of_nonneg_right hle ?_), h5.trans hle⟩
    refine div_nonneg (Annih.quasi_pos h1 h2).le ?_
    split_ifs
    · exact zero_le_one
    · have hJ := hS.choice.J_lower
      exact le_trans (by positivity) hJ

/-- The two parts add up to the orbital of the field `L_z`, and their norms give the variance. -/
theorem split_facts {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) :
    ∃ C' D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (z : ℂ)
      (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ) (y : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxScales u c C α₁ α₂ D E r a X τ → ‖z‖ ^ 2 ≤ 12 * D * E ^ 3 →
      L = E * k → (∀ b, β b < k) → y ∈ centres E β → TestBound R B f →
        splitAnn X τ D E β (shift f y) z + splitCre X τ D E β (shift f y) z =
          (z / (√(D * E ^ 3) : ℝ)) • boxOrbital (L := L) E β (shift f y) ∧
        ‖splitAnn (L := L) X τ D E β (shift f y) z‖ ^ 2 -
            ‖splitCre (L := L) X τ D E β (shift f y) z‖ ^ 2 =
          boxVar L X τ D E β (shift f y) z ∧
        0 ≤ boxVar L X τ D E β (shift f y) z ∧ boxVar L X τ D E β (shift f y) z ≤ C' := by
  obtain ⟨K, D₁, hK, h⟩ := Annih.setup (α₂ := α₂) hc hC hu hu' hα R
  refine ⟨K * (B ^ 2 * (2 * R) ^ 3), D₁, ?_⟩
  intro D r a E k X τ z L hL0 β y f hD hS hz hL hβ hy hf
  obtain ⟨hE16, hRE, h⟩ := h D r a E X τ hD hS
  obtain ⟨hgood, hbd⟩ := h z hz
  have hE : 0 < E := by
    have : (0 : ℝ) < E := by linarith
    exact_mod_cast this
  have hg : ∀ᵐ x, x ∉ cell L E β → testOrbital (L := L) (shift f y) x = 0 := by
    filter_upwards [Cov.testOrbital_coe (L := L) hf.1 hRE hL hβ hy hf.2.1] with x hx hxc
    rw [hx, Cov.not_cell hRE hy hf.2.1 hxc, Complex.ofReal_zero]
  have hnorm : ‖testOrbital (L := L) (shift f y)‖ ^ 2 = ∫ x, f x ^ 2 := by
    have h4 := Cov.inner_test_test (L := L) hf.1 hRE hL hβ hy hf.2.1
    rw [inner_self_eq_norm_sq_to_K] at h4
    refine Complex.ofReal_injective ?_
    rw [← h4, Complex.ofReal_pow]
    rfl
  have hv := Annih.boxVar_bounds (L := L) (g := shift f y) hE hL hβ hS.D_pos hgood
    fun q hq => (hbd q hq).2
  refine ⟨Annih.split_add hE hL hβ hS.D_pos hgood hg, Annih.split_var hE hL hβ hS.D_pos hgood,
    hv.1, hv.2.trans ?_⟩
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (Annih.integral_test_sq_le hR hf) hK.le

/-- The estimate for one box: the average over the centres of `‖c_z φ_z‖²` is bounded by the
quasiparticle energy of the box. -/
theorem Annih.one_box {R B K D : ℝ} {E k : ℕ} {X : BoxChoice} {τ : (Fin 3 → ℕ) → ℝ} {L : ℝ}
    [Fact (0 < L)] {N : ℕ} (P : ℕ → H (L := L) N) {f : (Fin 3 → ℝ) → ℝ} {β : Fin 3 → ℕ}
    (hR : 0 < R) (hB : 0 < B) (hK : 0 < K) (hD : 0 < D) (hE16 : 16 ≤ (E : ℝ))
    (hRE : R < √(E : ℝ)) (hL : L = E * k) (hβ : ∀ b, β b < k) (hf : TestBound R B f)
    (h : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 12 * D * E ^ 3 → Annih.Good X τ E z K ∧
      ∀ q ≠ 0, ‖z‖ ^ 2 / (D * E ^ 3) * (τ q / quasiEnergy (τ q) (potTerm X E z q)) ≤
        K * (quasiEnergy (τ q) (potTerm X E z q) / (if freq E q ≤ X.J / E then 1 else X.J))) :
    (volume (centres E β))⁻¹ * ∫⁻ y in centres E β, ∑' n : middle D E,
        ∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * (n : ℕ)}, ENNReal.ofReal Real.pi⁻¹ *
          normSqF (boxAnn X τ D E β (shift f y) z (coherent (mode E β 0) z (P n))) ≤
      ENNReal.ofReal (8 / (E : ℝ) ^ 3 * ((B * (2 * R) ^ 3) ^ 2 * K)) *
        ∑' n : middle D E, ∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * (n : ℕ)}, ENNReal.ofReal Real.pi⁻¹ *
          ∑' q : {q : Fin 3 → ℕ // q ≠ 0},
            ENNReal.ofReal (quasiEnergy (τ q) (‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q) /
              (if freq E q ≤ X.J / E then 1 else X.J)) *
            normSqF (quasiAnn (mode E β q) (τ q) (‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q) z
              (coherent (mode E β 0) z (P n))) := by
  have hE : 0 < E := by
    have : (0 : ℝ) < E := by linarith
    exact_mod_cast this
  set M : ℝ≥0∞ := ENNReal.ofReal ((B * (2 * R) ^ 3) ^ 2) with hM
  have hA : (∫⁻ x, ‖f x‖ₑ) ^ 2 ≤ M := by
    rw [hM, ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' (Annih.lintegral_test_le hR hB hf) 2
  have hball : ∀ n : ℕ, MeasurableSet {z : ℂ | ‖z‖ ^ 2 ≤ 2 * (n : ℕ)} := fun n =>
    measurableSet_le (measurable_norm.pow_const 2) measurable_const
  have hrange : ∀ n : middle D E, ∀ z ∈ {z : ℂ | ‖z‖ ^ 2 ≤ 2 * ((n : ℕ) : ℝ)},
      ‖z‖ ^ 2 ≤ 12 * D * E ^ 3 := by
    intro n z hz
    have h1 : ‖z‖ ^ 2 ≤ 2 * ((n : ℕ) : ℝ) := hz
    have h2 := n.2.2
    linarith
  have hstep : ∀ n : middle D E, _ := fun n =>
    Annih.avg_fatou (μ := (volume : Measure (Fin 3 → ℝ))) (ν := (volume : Measure ℂ))
      (W := fun m => H (L := L) m) (measurableSet_centres E β) (hball n)
      (K := fun (q : {q : Fin 3 → ℕ // q ≠ 0}) y => (Cov.coef E (y - Cov.corner E β) f q : ℂ))
      (fun q => Complex.measurable_ofReal.comp (Annih.measurable_coef hf.1 E β q))
      (ζ := fun q m z => Annih.term X τ D E β (fun z => coherent (mode E β 0) z (P n)) q m z)
      (fun q m => Annih.stronglyMeasurable_term X τ D E β
        (fun m => Annih.continuous_coherent (mode E β 0) (P n) m) q m)
      (M := M) ENNReal.ofReal_ne_top
      (fun S z m => by
        have h1 := Annih.young hE hf.1 hRE hf.2.1 β (S.map (Function.Embedding.subtype _))
          fun q => Annih.term X τ D E β (fun z => coherent (mode E β 0) z (P n)) q m z
        simp only [Finset.sum_map, Function.Embedding.subtype_apply] at h1
        exact h1.trans (mul_le_mul_left hA _))
      (Θ := fun y z => boxAnn X τ D E β (shift f y) z (coherent (mode E β 0) z (P n)))
      (fun y hy z hz m => Annih.boxAnn_hasSum hE hL hβ hD (h z (hrange n z hz)).1
        (fun z => coherent (mode E β 0) z (P n))
        (fun q => Cov.inner_mode_test hf.1 hRE hL hβ hy hf.2.1 q) m)
      (ENNReal.ofReal Real.pi⁻¹)
  have hterm : ∀ n : middle D E, ∀ z ∈ {z : ℂ | ‖z‖ ^ 2 ≤ 2 * ((n : ℕ) : ℝ)},
      ENNReal.ofReal Real.pi⁻¹ * ∑' q : {q : Fin 3 → ℕ // q ≠ 0}, ∑' m,
        ‖Annih.term X τ D E β (fun z => coherent (mode E β 0) z (P n)) q m z‖ₑ ^ 2 ≤
      ENNReal.ofReal K * (ENNReal.ofReal Real.pi⁻¹ * ∑' q : {q : Fin 3 → ℕ // q ≠ 0},
        ENNReal.ofReal (quasiEnergy (τ q) (‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q) /
          (if freq E q ≤ X.J / E then 1 else X.J)) *
        normSqF (quasiAnn (mode E β q) (τ q) (‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q) z
          (coherent (mode E β 0) z (P n)))) := by
    intro n z hz
    obtain ⟨hgood, hbd⟩ := h z (hrange n z hz)
    rw [mul_left_comm, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal K)]
    gcongr with q
    rw [Annih.tsum_term hD hgood _ q.2, ← mul_assoc, ← ENNReal.ofReal_mul hK.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbd q q.2)) _
  have hsum : ∫⁻ y in centres E β, ∑' n : middle D E,
        ∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * (n : ℕ)}, ENNReal.ofReal Real.pi⁻¹ *
          normSqF (boxAnn X τ D E β (shift f y) z (coherent (mode E β 0) z (P n))) ≤
      M * (ENNReal.ofReal K * ∑' n : middle D E, ∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * (n : ℕ)},
        ENNReal.ofReal Real.pi⁻¹ * ∑' q : {q : Fin 3 → ℕ // q ≠ 0},
          ENNReal.ofReal (quasiEnergy (τ q) (‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q) /
            (if freq E q ≤ X.J / E then 1 else X.J)) *
          normSqF (quasiAnn (mode E β q) (τ q) (‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q) z
            (coherent (mode E β 0) z (P n)))) := by
    refine (le_of_eq (lintegral_tsum fun n => (hstep n).1)).trans ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => (hstep n).2.trans ?_
    gcongr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' (hball n) (hterm n)
  refine (mul_le_mul' (Annih.centres_inv_le hE16 β) hsum).trans (le_of_eq ?_)
  rw [hM, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), mul_assoc (8 / (E : ℝ) ^ 3)]

/-- **Display (2.8).** The average of `‖c_z φ_z‖²` over boxes, centres, box counts and coherent
coordinates is at most `C E^{-1/5}`. -/
theorem annihilation_avg {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) :
    ∃ C' D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f →
        centreAvg E k (fun β y => ∑' n : middle D E,
            ∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * (n : ℕ)}, ENNReal.ofReal Real.pi⁻¹ *
              normSqF (boxAnn X τ D E β (shift f y) z
                (coherent (mode E β 0) z (piece X.f E X.J β {(n : ℕ)} Φ)))) ≤
          ENNReal.ofReal (C' * (E : ℝ) ^ (-(1 / 5) : ℝ)) := by
  obtain ⟨K, D₁, hK, h⟩ := Annih.setup (α₂ := α₂) hc hC hu hu' hα R
  refine ⟨8 * ((B * (2 * R) ^ 3) ^ 2 * K) * C, D₁, ?_⟩
  intro D r a E k X τ L hL0 N Φ f hD hS hf
  obtain ⟨hE16, hRE, h⟩ := h D r a E X τ hD hS.toBoxScales
  have hE0 : (0 : ℝ) < E := by linarith
  have hD0 : 0 < D := hS.D_pos
  set Γ : ℝ := 8 / (E : ℝ) ^ 3 * ((B * (2 * R) ^ 3) ^ 2 * K) with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  have hbox := fun β : Fin 3 → Fin k => Annih.one_box (X := X) (τ := τ) (β := fun a => (β a : ℕ))
    (fun n => piece X.f E X.J (fun a => (β a : ℕ)) {n} Φ) hR hB hK hD0 hE16 hRE hS.side
    (fun b => (β b).2) hf fun z hz => ⟨(h z hz).1, fun q hq => ((h z hz).2 q hq).1⟩
  have hdisp := hS.displays.2.2.2
  rw [centreAvg, boxAvg]
  refine (mul_le_mul_right (Finset.sum_le_sum fun β _ => hbox β) _).trans ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine (mul_le_mul_right hdisp _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hΓ0]
  congr 1
  rw [hΓ]
  field_simp

end LandauDrag
