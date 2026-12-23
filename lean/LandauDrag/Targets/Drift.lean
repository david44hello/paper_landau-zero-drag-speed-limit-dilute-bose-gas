-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CurrentSetup
public import LandauDrag.Targets.Momentum
public import LandauDrag.Targets.CurrentIdentity
public import LandauDrag.Targets.Gases
public import LandauDrag.Targets.LimitTools
public import LandauDrag.Targets.DriftPoint

@[expose] public section

/-!
# The drift term on bounded tests of bounded energy

Section 3.2 of the paper: on a fixed cube such a test is constant in the first particle up to an
error `o(√D)`, and the drift is therefore given by the vector `a(-Δf) Ω`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

namespace DriftProof

open StaticProof CurrentProof

/-- One bound for the integrals and the suprema of all periodised functions that belong to a test. -/
theorem test_bounds {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ∃ B K₀ : ℝ, 0 ≤ B ∧ ∀ (K : ℝ) (_ : Fact (0 < K)), K₀ < K →
      (mass (perC K hf) ≤ B ∧ ‖perC K hf‖ ≤ B) ∧
      (∀ b, mass (perC K (isTest_partialD b hf)) ≤ B ∧ ‖perC K (isTest_partialD b hf)‖ ≤ B) ∧
      ∀ b, mass (perC K (isTest_partialD b (isTest_partialD b hf))) ≤ B := by
  obtain ⟨B₀, K₀, h0, h1⟩ := perC_bound hf
  choose B₁ K₁ h2 h3 using fun b => perC_bound (isTest_partialD b hf)
  choose B₂ K₂ h4 h5 using fun b => perC_bound (isTest_partialD b (isTest_partialD b hf))
  have s1 : ∀ b, B₁ b ≤ ∑ a, B₁ a := fun b =>
    Finset.single_le_sum (fun a _ => h2 a) (Finset.mem_univ b)
  have s2 : ∀ b, B₂ b ≤ ∑ a, B₂ a := fun b =>
    Finset.single_le_sum (fun a _ => h4 a) (Finset.mem_univ b)
  have s3 : 0 ≤ ∑ a, B₁ a := Finset.sum_nonneg fun a _ => h2 a
  have s4 : 0 ≤ ∑ a, B₂ a := Finset.sum_nonneg fun a _ => h4 a
  have t1 : ∀ b, |K₁ b| ≤ ∑ a, |K₁ a| := fun b =>
    Finset.single_le_sum (fun a _ => abs_nonneg (K₁ a)) (Finset.mem_univ b)
  have t2 : ∀ b, |K₂ b| ≤ ∑ a, |K₂ a| := fun b =>
    Finset.single_le_sum (fun a _ => abs_nonneg (K₂ a)) (Finset.mem_univ b)
  have t3 : 0 ≤ ∑ a, |K₁ a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have t4 : 0 ≤ ∑ a, |K₂ a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  refine ⟨B₀ + ∑ a, B₁ a + ∑ a, B₂ a, |K₀| + ∑ a, |K₁ a| + ∑ a, |K₂ a|, by positivity,
    fun K hK h => ⟨?_, fun b => ?_, fun b => ?_⟩⟩
  · have := le_abs_self K₀
    obtain ⟨a1, a2⟩ := h1 K hK (by linarith)
    constructor <;> linarith
  · have := le_abs_self (K₁ b)
    have := abs_nonneg K₀
    obtain ⟨a1, a2⟩ := h3 b K hK (by linarith [t1 b])
    constructor <;> linarith [s1 b]
  · have := le_abs_self (K₂ b)
    have := abs_nonneg K₀
    linarith [(h5 b K hK (by linarith [t2 b])).1, s2 b]

/-- The choice of the bound `w` for the increments. -/
theorem choose_w {B Q ε : ℝ} (hB : 0 ≤ B) (hQ : 0 < Q) (hε : 0 < ε) :
    ∃ w > 0, 3 * (√(w * B) * Q) < ε := by
  have h1 : Tendsto (fun w : ℝ => 3 * (√(w * B) * Q)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun w : ℝ => 3 * (√(w * B) * Q) := by fun_prop
    have h3 := h2.tendsto 0
    simp only [zero_mul, Real.sqrt_zero, mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨w, h4, h5⟩ := ((h1.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  exact ⟨w, h5, h4⟩

/-- The choice of a small positive number whose square times a constant is small. -/
theorem choose_small (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ t > 0, A * t ^ 2 ≤ ε := by
  have h1 : Tendsto (fun t : ℝ => A * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun t : ℝ => A * t ^ 2 := by fun_prop
    have h3 := h2.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h4, h5⟩ := ((h1.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  exact ⟨t, h5, h4.le⟩

theorem momMass_mono {K : ℝ} [Fact (0 < K)] {N : ℕ} {A A' : Set Mom} (h : A ⊆ A') (Φ : H (L := K) N) :
    momMass A Φ ≤ momMass A' Φ := by
  refine mul_le_mul_right ?_ _
  have e : ∀ S : Set Mom, ∑' n : {n : Fin 3 → ℤ // n ≠ 0 ∧ momentum K n ∈ S}, occMean (planeWave K n) Φ =
      ∑' n, {n : Fin 3 → ℤ | n ≠ 0 ∧ momentum K n ∈ S}.indicator (fun n => occMean (planeWave K n) Φ) n :=
    fun S => tsum_subtype {n : Fin 3 → ℤ | n ≠ 0 ∧ momentum K n ∈ S} fun n => occMean (planeWave K n) Φ
  rw [e, e]
  have hs : {n : Fin 3 → ℤ | n ≠ 0 ∧ momentum K n ∈ A} ⊆ {n | n ≠ 0 ∧ momentum K n ∈ A'} :=
    fun k hk => ⟨hk.1, h hk.2⟩
  exact ENNReal.tsum_le_tsum fun n => Set.indicator_le_indicator_of_subset hs (fun _ => zero_le) n

/-- For large density a multiple of `√D` is at most a small multiple of `D`. -/
theorem sqrt_le_density {A a D : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hD : (A / a) ^ 2 < D) :
    A * √D ≤ a * D := by
  have h0 : 0 ≤ D := (sq_nonneg _).trans hD.le
  have h1 : A / a ≤ √D := Real.le_sqrt_of_sq_le hD.le
  rw [div_le_iff₀ ha] at h1
  calc A * √D ≤ √D * a * √D := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = a * (√D * √D) := by ring
    _ = a * D := by rw [Real.mul_self_sqrt h0]

end DriftProof

open StaticProof CurrentProof DriftProof

/-- **The drift term.** In the gas limit, for nonnegative ground vectors, the drift differs from the pairing of the
local mean of the test with `a(-Δf) Ω` by less than any `ε > 0`, uniformly for bounded tests of bounded energy. -/
theorem drift_limit {I : Interaction} {a : ℝ} (hI : IsGas a I) (hs : StaticLaw I a)
    (hd : DepletionLaw I a) (he : EnergyLaw I a) {χ f : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ)
    (hf : IsTest f) {C : ℝ} (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, ∀ g, IsBoundedTest x C g →
      ∀ ω ∈ formDomain x.K x.J x.N, ω .value = x.Ω →
        ‖drift x.D f (g .value) ω -
          ⟪localMean x.D χ (g .value), annN (orbital x.K (negLaplace f)) x.Ω⟫_ℂ‖ < ε := by
  obtain ⟨E₁, hE₁⟩ := he
  obtain ⟨C₂, hC₂⟩ := momMass_le hI hd
  set κ : ℝ := max E₁ 0 with hκdef
  have hκ : 0 ≤ κ := le_max_right _ _
  set C₁ : ℝ := max C₂ 0 with hC₁def
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  set m : ℝ := 8 / (3 * √Real.pi) + 1 with hmdef
  have hm0 : 0 ≤ m := by positivity
  -- the tests
  obtain ⟨Rf, hRf⟩ := hf.exists_radius
  obtain ⟨Rχ, hRχ⟩ := hχ.1.exists_radius
  set R : ℝ := max Rf Rχ with hRdef
  have hfR : ∀ v, R < eucl v → f v = 0 := fun v hv => hRf v ((le_max_left _ _).trans_lt hv)
  have hχR : ∀ v, R < eucl v → χ v = 0 := fun v hv => hRχ v ((le_max_right _ _).trans_lt hv)
  obtain ⟨Bf, Kf, hBf0, hBf⟩ := test_bounds hf
  obtain ⟨Bχ, Kχ, hBχ0, hBχ⟩ := test_bounds hχ.1
  set B : ℝ := max Bf Bχ with hBdef
  have hB0 : 0 ≤ B := hBf0.trans (le_max_left _ _)
  have hBf' : Bf ≤ B := le_max_left _ _
  have hBχ' : Bχ ≤ B := le_max_right _ _
  -- the size of the increments, then the length of the translation
  have hG0 : 0 ≤ gradC C κ B B := gradC_nonneg hC.le _ _
  obtain ⟨w, hw0, hw⟩ := choose_w (Q := 1 + gradC C κ B B + 2 * C * √B) hB0 (by positivity) hε
  obtain ⟨Λ₀, hΛ₀⟩ := momMass_tight hI hs hd (ε := w / 8) (by positivity)
  set Λ : ℝ := max Λ₀ 0 with hΛdef
  have hΛ : 0 ≤ Λ := le_max_right _ _
  obtain ⟨t, ht, htw⟩ := choose_small (Λ ^ 2 * C₁) (ε := w / 2) (by positivity)
  -- the mollifier
  obtain ⟨δ, hδ, hδt⟩ := choose_small (27 * (1 + B) * gradC C κ B B ^ 2) (ε := t ^ 2 / 2)
    (by positivity)
  obtain ⟨ρ, hρ, hρ0, hρ1, hρR⟩ := exists_mollifier hδ
  obtain ⟨B', Kρ, hB'0, hBρ⟩ := test_bounds hρ
  set A : ℝ := 108 * B * keyC C κ m B' B' B' * R ^ 2 with hAdef
  have hA0 : 0 ≤ A := by
    have := keyC_nonneg (κ := κ) (S := B') hC.le hm0 hB'0 hB'0
    positivity
  set b₀ : ℝ := 1 + (A / (t ^ 2 / 2)) ^ 2 + |Kf| + |Kχ| + |Kρ| + |2 * R| + |2 * δ| with hb₀
  filter_upwards [hC₂, hΛ₀, (eventually_regular hI).filter_mono (posLimit_le I a),
    (density_limit I a b₀).filter_mono (posLimit_le I a), hE₁.filter_mono (posLimit_le I a),
    (hd 1 one_pos).filter_mono (posLimit_le I a), eventually_positive I a]
    with x x1 x2 hreg x3 x4 x5 hpos g hg ω hω hωΩ
  obtain ⟨K, hK, N, J, D, Ω⟩ := x
  simp only at x1 x2 hreg x3 x4 x5 hpos g hg ω hω hωΩ ⊢
  obtain ⟨hDb, hKb, hN, hDN⟩ := x3
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨hgd, ⟨F, hF, hgF⟩, hgE⟩ := hg
  have p1 := abs_nonneg Kf
  have p2 := abs_nonneg Kχ
  have p3 := abs_nonneg Kρ
  have p4 := abs_nonneg (2 * R)
  have p5 := abs_nonneg (2 * δ)
  have p6 : 0 ≤ (A / (t ^ 2 / 2)) ^ 2 := sq_nonneg _
  have q1 := le_abs_self Kf
  have q2 := le_abs_self Kχ
  have q3 := le_abs_self Kρ
  have q4 := le_abs_self (2 * R)
  have q5 := le_abs_self (2 * δ)
  obtain ⟨-, f1, f2⟩ := hBf K hK (by linarith)
  obtain ⟨f3, -, -⟩ := hBχ K hK (by linarith)
  obtain ⟨f4, f5, -⟩ := hBρ K hK (by linarith)
  have hNpos : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hEn : groundEnergy K J (M + 1) ≤ κ * ((M + 1 : ℕ) : ℝ) :=
    x4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNpos)
  have hocc : D * (1 - (occMean (constMode K) Ω).toReal / ((M + 1 : ℕ) : ℝ)) ≤ m := by
    have := (abs_lt.1 x5).2
    rw [hmdef]; linarith
  have hinv : ∀ y : Torus K, translate y Ω = Ω := translate_ground hreg hpos.1
  have hbΩ : IsBosonic volume Ω := hωΩ ▸ isBosonic_form hω
  have hmod : ∀ b, ∀ u ∈ Set.Icc 0 t,
      (K ^ 3)⁻¹ * ((M + 1) * ‖sh (Ground.axis K b u) Ω - Ω‖ ^ 2) ≤ w := fun b u hu => by
    have h1 : momMass {p | Λ < eucl p} Ω ≤ ENNReal.ofReal (w / 8) := by
      refine (momMass_mono (fun p hp => ?_) Ω).trans x2
      exact lt_of_le_of_lt (le_max_left Λ₀ 0) hp
    have h2 := increment_modulus hbΩ hinv b (u := u) hΛ hC₁ (by positivity : 0 ≤ w / 8)
      (x1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) h1
    refine h2.trans ?_
    have h3 : (Λ * u) ^ 2 * C₁ ≤ Λ ^ 2 * C₁ * t ^ 2 := by
      have := pow_le_pow_left₀ hu.1 hu.2 2
      calc (Λ * u) ^ 2 * C₁ = Λ ^ 2 * C₁ * u ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith
  have hD0 : 0 ≤ D := by linarith
  have hz : 27 * (1 + B) * gradC C κ B B ^ 2 * δ ^ 2 * D +
      108 * B * keyC C κ m B' B' B' * R ^ 2 * √D ≤ t ^ 2 * D := by
    have h1 := sqrt_le_density (D := D) hA0 (by positivity : 0 < t ^ 2 / 2) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hδt hD0
    linarith
  have hfin := drift_point hreg hpos hω hωΩ hgd hC.le hF hgF hgE (by linarith : 1 ≤ D) hDN hκ hm0
    hEn hocc hχ hf hρ hρ0 hρ1 hδ.le hχR hfR hρR (by linarith) (by linarith) hB0
    ⟨f3.1.trans hBχ', f3.2.trans hBχ'⟩ (fun b => ⟨(f1 b).1.trans hBf', (f1 b).2.trans hBf'⟩)
    (fun b => (f2 b).trans hBf') f4 (fun b => (f5 b).1) ht hw0.le hmod ht.le hz
  rw [div_self ht.ne'] at hfin
  exact hfin.trans_lt hw

end LandauDrag
