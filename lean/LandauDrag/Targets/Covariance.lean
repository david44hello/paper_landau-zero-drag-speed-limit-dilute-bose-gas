-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.StaticSetup
public import LandauDrag.Targets.FockAlgebra
public import LandauDrag.Targets.Annihil
public import LandauDrag.Targets.CovarianceLimits

@[expose] public section

/-!
# The limiting covariance

The variance `σ_z²` of the box field tends to `C_α(f, f)` when `|z|²/(D v) → 1` and `D → ∞`. No
state of the gas occurs here, only the Neumann modes of a large cube and a test far from its faces.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

/-- The multiplier `S_α(p) = |p| / √(|p|² + 16 π α)` as a function of `|p|`. -/
def structOf (α t : ℝ) : ℝ := t / √(t ^ 2 + 16 * Real.pi * α)

namespace Cov

theorem structOf_eq (α t : ℝ) : structOf α t = str α t := rfl

section Box

variable {R B : ℝ} {L : ℝ} [Fact (0 < L)] {E k : ℕ} {β : Fin 3 → ℕ} {y : Fin 3 → ℝ}
  {f : (Fin 3 → ℝ) → ℝ}

theorem good_box (hE : 0 < E) (hRE : R < √(E : ℝ)) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) (hf : TestBound R B f) : Good R B E (y - corner E β) f :=
  ⟨hE, hRE, inside_of_centres hy, hf, hasSum_coef (L := L) hE hf.1 hRE hL hβ hy hf.2.1⟩

theorem norm_inner_box (hRE : R < √(E : ℝ)) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) (hf : TestBound R B f) (q : Fin 3 → ℕ) :
    ‖⟪mode (L := L) E β q, testOrbital (shift f y)⟫_ℂ‖ ^ 2 = coef E (y - corner E β) f q ^ 2 := by
  rw [inner_mode_test hf.1 hRE hL hβ hy hf.2.1, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Box

theorem cov_eq (α : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    cov α f = ∫ p : Mom, str α (eucl p) * ‖fourier f p‖ ^ 2 ∂dbar :=
  integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem eventually_long (R : ℝ) : ∀ᶠ E : ℕ in atTop, 0 < E ∧ R < √(E : ℝ) := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_sqrt_sub R).eventually_gt_atTop 0] with E h1 h2
  exact ⟨h1, sub_pos.1 h2⟩

end Cov

/-- The form of the Neumann modes: high frequencies cost at most `‖∇f‖² / Λ²`. -/
theorem high_modes {R B : ℝ} (hR : 0 < R) (hB : 0 < B) :
    ∃ C' : ℝ, ∀ (E k : ℕ) (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ) (y : Fin 3 → ℝ)
      (f : (Fin 3 → ℝ) → ℝ) (Λ : ℝ), 0 < E → R < √E → L = E * k → (∀ b, β b < k) →
      y ∈ centres E β → TestBound R B f → 0 < Λ →
        Summable (fun q : Fin 3 → ℕ => ‖⟪mode (L := L) E β q, testOrbital (shift f y)⟫_ℂ‖ ^ 2) ∧
        ∑' q : {q : Fin 3 → ℕ // Λ < freq E q},
          ‖⟪mode (L := L) E β q, testOrbital (shift f y)⟫_ℂ‖ ^ 2 ≤ C' / Λ ^ 2 := by
  obtain ⟨C', -, h⟩ := Cov.high_coef (R := R) (B := B) hR
  refine ⟨C', fun E k L _ β y f Λ hE hRE hL hβ hy hf hΛ => ?_⟩
  have hg := Cov.good_box hE hRE hL hβ hy hf
  simp_rw [Cov.norm_inner_box hRE hL hβ hy hf]
  exact ⟨hg.parseval.summable, h E _ f Λ hg hΛ⟩

/-- Low frequencies: the modes `0 < |p| ≤ δ` carry at most `C (δ + 1/E)³`. -/
theorem low_modes {R B : ℝ} (hR : 0 < R) (hB : 0 < B) :
    ∃ C' : ℝ, ∀ (E k : ℕ) (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ) (y : Fin 3 → ℝ)
      (f : (Fin 3 → ℝ) → ℝ) (δ : ℝ), 0 < E → R < √E → L = E * k → (∀ b, β b < k) →
      y ∈ centres E β → TestBound R B f → 0 < δ →
        ∑' q : {q : Fin 3 → ℕ // freq E q ≤ δ},
          ‖⟪mode (L := L) E β q, testOrbital (shift f y)⟫_ℂ‖ ^ 2 ≤ C' * (δ + (E : ℝ)⁻¹) ^ 3 := by
  refine ⟨8 * (B * Cov.ballVol R) ^ 2, fun E k L _ β y f δ hE hRE hL hβ hy hf hδ => ?_⟩
  simp_rw [Cov.norm_inner_box hRE hL hβ hy hf]
  exact Cov.low_coef hE hf _ hδ

/-- The heat semigroup of the cube with Neumann conditions is close to the free one on tests far
from the faces: the reflected Gaussian kernel differs by the images, at distance at least
`2 (√E - R)`. -/
theorem heat_modes {R B : ℝ} (hR : 0 < R) (hB : 0 < B) {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ E₁ : ℕ, ∀ (E k : ℕ) (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ) (y : Fin 3 → ℝ)
      (f : (Fin 3 → ℝ) → ℝ), E₁ ≤ E → L = E * k → (∀ b, β b < k) → y ∈ centres E β →
      TestBound R B f →
        |∑' q : Fin 3 → ℕ, Real.exp (-(t * freq E q ^ 2)) *
              ‖⟪mode (L := L) E β q, testOrbital (shift f y)⟫_ℂ‖ ^ 2 -
            ∫ p : Mom, Real.exp (-(t * eucl p ^ 2)) * ‖fourier f p‖ ^ 2 ∂dbar| ≤ ε := by
  have h1 := (Cov.tendsto_heatErr t R).const_mul ((B * Cov.ballVol R) ^ 2)
  rw [mul_zero] at h1
  obtain ⟨E₁, h₁⟩ := eventually_atTop.1
    ((h1.eventually (gt_mem_nhds hε)).and (Cov.eventually_long R))
  refine ⟨E₁, fun E k L _ β y f hE₁ hL hβ hy hf => ?_⟩
  obtain ⟨h2, hE, hRE⟩ := h₁ E hE₁
  simp_rw [Cov.norm_inner_box hRE hL hβ hy hf]
  exact (Cov.heat_compare ht hR hE hRE (Cov.inside_of_centres hy) hf).trans h2.le

/-- The quadratic form of `S_α(√(-Δ))` with Neumann conditions tends to the free one, uniformly for
`α` in a compact interval. -/
theorem struct_modes {R B α₁ α₂ : ℝ} (hR : 0 < R) (hB : 0 < B) (hα : 0 < α₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ E₁ : ℕ, ∀ (E k : ℕ) (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ) (y : Fin 3 → ℝ)
      (f : (Fin 3 → ℝ) → ℝ) (α : ℝ), E₁ ≤ E → L = E * k → (∀ b, β b < k) → y ∈ centres E β →
      TestBound R B f → α ∈ Set.Icc α₁ α₂ →
        |∑' q : Fin 3 → ℕ, structOf α (freq E q) *
              ‖⟪mode (L := L) E β q, testOrbital (shift f y)⟫_ℂ‖ ^ 2 - cov α f| ≤ ε := by
  obtain ⟨E₁, h₁⟩ := Cov.str_limit (R := R) (B := B) (α₂ := α₂) hR hα hε
  obtain ⟨E₂, h₂⟩ := eventually_atTop.1 (Cov.eventually_long R)
  refine ⟨max E₁ E₂, fun E k L _ β y f α hE₁ hL hβ hy hf hα' => ?_⟩
  obtain ⟨hE, hRE⟩ := h₂ E ((le_max_right _ _).trans hE₁)
  simp_rw [Cov.norm_inner_box hRE hL hβ hy hf]
  rw [Cov.cov_eq]
  exact h₁ E _ f α ((le_max_left _ _).trans hE₁) (Cov.good_box hE hRE hL hβ hy hf) hα'

namespace Cov

/-- The variance of the box field as a sum over all modes. -/
theorem boxVar_eq {R B : ℝ} {L : ℝ} [Fact (0 < L)] {E k : ℕ} {β : Fin 3 → ℕ} {y : Fin 3 → ℝ}
    {f : (Fin 3 → ℝ) → ℝ} (hRE : R < √(E : ℝ)) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) (hf : TestBound R B f) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (D : ℝ)
    (z : ℂ) :
    boxVar L X τ D E β (shift f y) z = ∑' q : Fin 3 → ℕ,
      (if q = 0 then 0 else ‖z‖ ^ 2 / (D * E ^ 3) *
        (τ q / quasiEnergy (τ q) (potTerm X E z q))) * coef E (y - corner E β) f q ^ 2 := by
  rw [boxVar]
  simp_rw [norm_inner_box hRE hL hβ hy hf]
  have e := tsum_subtype {q : Fin 3 → ℕ | q ≠ 0} fun q => coef E (y - corner E β) f q ^ 2 *
    (τ q / quasiEnergy (τ q) (potTerm X E z q))
  refine (congrArg (fun s => ‖z‖ ^ 2 / (D * E ^ 3) * s) e).trans ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun q => ?_
  by_cases hq : q = 0
  · rw [Set.indicator_of_notMem (s := {q : Fin 3 → ℕ | q ≠ 0}) (fun h => h hq)]
    simp [hq]
  · rw [Set.indicator_of_mem (s := {q : Fin 3 → ℕ | q ≠ 0}) hq]
    simp only [hq, ite_false]
    ring

/-- The weight of a mode in terms of `s = |z|²/(D v)`, `τ_p` and `D ĝ(p)`. -/
theorem weight_eq {X : BoxChoice} {D : ℝ} (hD : 0 < D) (E : ℕ) (z : ℂ) (q : Fin 3 → ℕ) (x : ℝ) :
    ‖z‖ ^ 2 / (D * E ^ 3) * (x / quasiEnergy x (potTerm X E z q)) =
      wgt (‖z‖ ^ 2 / (D * E ^ 3)) x (D * cosTransform X.g E q) := by
  have e : potTerm X E z q = ‖z‖ ^ 2 / (D * E ^ 3) * (D * cosTransform X.g E q) := by
    rw [potTerm]
    rcases eq_or_ne ((E : ℝ) ^ 3) 0 with h | h
    · rw [h]; simp
    · field_simp
  rw [quasiEnergy, wgt, e]

/-- The side of the box tends to infinity with `D`. -/
theorem eventually_side {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (N : ℕ) :
    ∀ᶠ D : ℝ in atTop, ∀ E : ℕ, c * D ^ u ≤ E → N ≤ E := by
  filter_upwards [((tendsto_rpow_atTop hu).const_mul_atTop hc).eventually_ge_atTop (N : ℝ)]
    with D hD E hE
  exact_mod_cast hD.trans hE

theorem eventually_inv_le {x : ℝ} (hx : 0 < x) : ∀ᶠ E : ℕ in atTop, ((E : ℝ))⁻¹ ≤ x :=
  ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hx)).mono
    fun _ h => le_of_lt h

theorem eventually_div_sq_le (C : ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ E : ℕ in atTop, C / (E : ℝ) ^ 2 ≤ x :=
  ((((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_div_atTop
    C).eventually (gt_mem_nhds hx)).mono fun _ h => le_of_lt h

theorem freq_zero (E : ℕ) : freq E 0 = 0 := by simp [freq, eucl]

/-- A cut frequency beyond which the modes carry little mass. -/
theorem exists_cut {K C ε : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ K * (C / Λ ^ 2) ≤ ε := by
  have h0 : 0 ≤ K * C / ε := by positivity
  refine ⟨K * C / ε + 1, by linarith, ?_⟩
  set Λ : ℝ := K * C / ε + 1 with hΛ
  have h1 : 1 ≤ Λ := by linarith
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h2 : K * C = ε * (Λ - 1) := by rw [hΛ]; field_simp; ring
  have h3 : Λ - 1 ≤ Λ ^ 2 := by nlinarith
  rw [h2]
  exact mul_le_mul_of_nonneg_left h3 hε.le

/-- A small scale `x` with `K x³ ≤ ε`. -/
theorem exists_scale {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) : ∃ x : ℝ, 0 < x ∧ K * x ^ 3 ≤ ε := by
  refine ⟨min 1 (ε / (K + 1)), by positivity, ?_⟩
  set x : ℝ := min 1 (ε / (K + 1)) with hx
  have h0 : 0 < x := by positivity
  have h1 : x ≤ 1 := min_le_left _ _
  have h2 : x * (K + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h3 : x ^ 3 ≤ x := by
    calc x ^ 3 = x * x ^ 2 := by ring
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0.le h1) h0.le
      _ = x := mul_one x
  nlinarith

/-- The middle range of the frequencies lies in the low band. -/
theorem cut_le_band {c Λ J : ℝ} {E : ℕ} (hc : 0 < c) (hΛ : 0 < Λ) (hE : (1 : ℝ) ≤ E)
    (hJ : c * (E : ℝ) ^ 100 ≤ J) (h : (E : ℝ)⁻¹ ≤ c / Λ) : Λ ≤ J / E := by
  have hE0 : (0 : ℝ) < E := one_pos.trans_le hE
  rw [le_div_iff₀ hE0]
  refine le_trans ?_ hJ
  have h1 : Λ ≤ c * E := by
    rw [inv_le_iff_one_le_mul₀ hE0, div_mul_eq_mul_div, le_div_iff₀ hΛ, one_mul] at h
    exact h
  calc Λ * E ≤ c * E * E := mul_le_mul_of_nonneg_right h1 hE0.le
    _ = c * (E : ℝ) ^ 2 := by ring
    _ ≤ c * (E : ℝ) ^ 100 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE (by norm_num)) hc.le

/-- The error of `D ĝ(p)` is small for large `D`. -/
theorem pot_err {C Λ D δ p : ℝ} {E : ℕ} (hδ : 0 < δ) (hD : 1 ≤ D) (hE : (1 : ℝ) ≤ E)
    (hp : 0 ≤ p) (hpΛ : p ≤ Λ) (h : |C| * (1 + Λ ^ 2) / δ ≤ D) :
    C * ((D * E)⁻¹ + (p / D) ^ 2) ≤ δ := by
  have hD0 : 0 < D := one_pos.trans_le hD
  have h1 : (D * E)⁻¹ + (p / D) ^ 2 ≤ (1 + Λ ^ 2) / D := by
    have h2 : (D * E)⁻¹ ≤ 1 / D := by
      rw [one_div]
      exact inv_anti₀ hD0 (le_mul_of_one_le_right hD0.le hE)
    have h3 : (p / D) ^ 2 ≤ Λ ^ 2 / D := by
      rw [div_pow]
      refine div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hp hpΛ 2) hD0 ?_
      nlinarith
    calc _ ≤ 1 / D + Λ ^ 2 / D := add_le_add h2 h3
      _ = _ := by ring
  rw [div_le_iff₀ hδ] at h
  calc C * ((D * E)⁻¹ + (p / D) ^ 2) ≤ |C| * ((D * E)⁻¹ + (p / D) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C| * ((1 + Λ ^ 2) / D) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |C| * (1 + Λ ^ 2) / D := (mul_div_assoc _ _ _).symm
    _ ≤ δ := by rw [div_le_iff₀ hD0]; linarith

/-- The errors of the three ranges of frequencies add up to at most `ε`. -/
theorem collect {R B ε K C₃ x Λ v v₀ : ℝ} {E : ℕ} {w : Fin 3 → ℝ} {f : (Fin 3 → ℝ) → ℝ}
    (hε : 0 < ε) (hK : 0 ≤ K) (hx : 0 < x) (hg : Good R B E w f) (hEx : (E : ℝ)⁻¹ ≤ x / 2)
    (hlow : K * (8 * (B * ballVol R) ^ 2) * x ^ 3 ≤ ε / 8) (hΛ : K * (C₃ / Λ ^ 2) ≤ ε / 8)
    (hh : ∑' q : {q : Fin 3 → ℕ // Λ < freq E q}, coef E w f q ^ 2 ≤ C₃ / Λ ^ 2) {S : ℝ}
    (hmain : |v - S| ≤ ε / (8 * (massBound R B + 1)) * massBound R B +
      K * (∑' q : {q : Fin 3 → ℕ // freq E q ≤ x / 2}, coef E w f q ^ 2 +
        ∑' q : {q : Fin 3 → ℕ // Λ < freq E q}, coef E w f q ^ 2))
    (hfree : |S - v₀| ≤ ε / 2) : |v - v₀| ≤ ε := by
  have hM := massBound_nonneg R B
  have hl := low_coef hg.pos hg.test w (half_pos hx)
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hg.pos
  have hl' : K * ∑' q : {q : Fin 3 → ℕ // freq E q ≤ x / 2}, coef E w f q ^ 2 ≤ ε / 8 := by
    refine (mul_le_mul_of_nonneg_left hl hK).trans (le_trans ?_ hlow)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 3) (by positivity)
    linarith
  have hh' := (mul_le_mul_of_nonneg_left hh hK).trans hΛ
  have hηM : ε / (8 * (massBound R B + 1)) * massBound R B ≤ ε / 8 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [mul_add K] at hmain
  have h1 := abs_sub_le v S v₀
  linarith

end Cov

/-- **The limiting covariance.** -/
theorem boxVar_limit {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∃ δ > 0, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (z : ℂ)
      (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ) (y : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxScales u c C α₁ α₂ D E r a X τ → |‖z‖ ^ 2 / (D * E ^ 3) - 1| ≤ δ →
      L = E * k → (∀ b, β b < k) → y ∈ centres E β → TestBound R B f →
        |boxVar L X τ D E β (shift f y) z - cov (D * a) f| ≤ ε := by
  have hM := Cov.massBound_nonneg R B
  have hπ := Real.pi_pos
  obtain ⟨c', C₁, Da, -, hfacts⟩ := weight_facts (α₂ := α₂) hc hC hu hu' hα
  obtain ⟨C₂, Db, hbound⟩ := weight_bound (α₂ := α₂) hc hC hu hu' hα
  obtain ⟨C₃, hC₃, hhigh⟩ := Cov.high_coef (R := R) (B := B) hR
  set K : ℝ := max C₂ 0 + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  set Kl : ℝ := 8 * (B * Cov.ballVol R) ^ 2 with hKl
  have hKl0 : 0 ≤ Kl := by positivity
  set η : ℝ := ε / (8 * (Cov.massBound R B + 1)) with hη
  have hη0 : 0 < η := by positivity
  -- the cut frequencies
  obtain ⟨Λ, hΛ1, hΛ⟩ := Cov.exists_cut hK0 hC₃ (by positivity : 0 < ε / 8)
  obtain ⟨x₀, hx₀, hlow⟩ := Cov.exists_scale (mul_nonneg hK0 hKl0) (by positivity : 0 < ε / 8)
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ1
  -- uniform convergence of the weights between them
  obtain ⟨δ₁, hδ₁, hwgt⟩ := Cov.wgt_uniform (a := (x₀ / 2) ^ 2) (A := Λ ^ 2)
    (m := 8 * Real.pi * α₁) (M := 8 * Real.pi * α₂) (by positivity) (by positivity) hη0
  obtain ⟨E₁, hstr⟩ := Cov.str_limit (R := R) (B := B) (α₂ := α₂) hR hα (half_pos hε)
  -- the scales
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Cov.eventually_long R).and
    ((Cov.eventually_inv_le (half_pos hx₀)).and ((Cov.eventually_div_sq_le C hδ₁).and
      ((Cov.eventually_inv_le (div_pos hc hΛ0)).and (eventually_ge_atTop E₁)))))
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 ((Cov.eventually_side hc hu N).and
    ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (|C₁| * (1 + Λ ^ 2) / δ₁)).and
      ((eventually_ge_atTop Da).and (eventually_ge_atTop Db)))))
  refine ⟨D₁, min δ₁ 1, by positivity,
    fun D r a E k X τ z L _ β y f hD hsc hs hL hβ hy hf => ?_⟩
  obtain ⟨hNE, hD1, hDδ, hDa, hDb⟩ := hD₁ D hD
  obtain ⟨⟨hE, hRE⟩, hEx, hEC, hEΛ, hEE₁⟩ := hN E (hNE E hsc.side_lower)
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hE0 : (0 : ℝ) < E := one_pos.trans_le hE'
  have hD0 : 0 < D := hsc.D_pos
  have hg := Cov.good_box hE hRE hL hβ hy hf
  set w := y - Cov.corner E β with hw
  set s : ℝ := ‖z‖ ^ 2 / (D * E ^ 3) with hsdef
  have hs1 : |s - 1| ≤ δ₁ := hs.trans (min_le_left _ _)
  have hs2 : s ≤ 2 := by linarith [(abs_le.1 (hs.trans (min_le_right _ _))).2]
  have hz : ‖z‖ ^ 2 ≤ 12 * D * E ^ 3 := by
    have h1 : ‖z‖ ^ 2 = s * (D * E ^ 3) := (div_mul_cancel₀ _ (by positivity)).symm
    have h2 : 0 < D * (E : ℝ) ^ 3 := by positivity
    rw [h1]; nlinarith
  obtain ⟨-, -, hpot⟩ := hfacts D r a E X τ hDa hsc
  have hwb := hbound D r a E X τ z hDb hsc hz
  have hαm : D * a ∈ Set.Icc α₁ α₂ := ⟨hsc.alpha_lower, hsc.alpha_upper⟩
  have hαp : 0 < D * a := hα.trans_le hsc.alpha_lower
  -- the middle range lies in the low band
  have hJ : Λ ≤ X.J / E := Cov.cut_le_band hc hΛ0 hE' hsc.choice.J_lower hEΛ
  set W : (Fin 3 → ℕ) → ℝ := fun q => if q = 0 then 0 else
    s * (τ q / quasiEnergy (τ q) (potTerm X E z q)) with hW
  have hW0 : ∀ q, 0 ≤ W q ∧ W q ≤ max C₂ 0 := by
    intro q
    by_cases hq : q = 0
    · simp [hW, hq]
    · simp only [hW, hq, ite_false]
      obtain ⟨h1, -, -, -, h2⟩ := hwb q hq
      refine ⟨?_, h2.trans (le_max_left _ _)⟩
      have h3 : 0 ≤ quasiEnergy (τ q) (potTerm X E z q) := Real.sqrt_nonneg _
      positivity
  have hS : ∀ q, 0 ≤ Cov.str (D * a) (freq E q) ∧ Cov.str (D * a) (freq E q) ≤ 1 := fun q =>
    ⟨Cov.str_nonneg _ (Cov.freq_nonneg E q), Cov.str_le_one hαp⟩
  have hmain := hg.weights (W := W) (S := fun q => Cov.str (D * a) (freq E q)) (K := K)
    (δ := x₀ / 2) (Λ := Λ) hη0.le (fun q => abs_le.2 ⟨by linarith [(hS q).1], (hS q).2⟩)
    (fun q => abs_le.2 ⟨by linarith [(hW0 q).1, (hS q).2, le_max_right C₂ 0],
      by linarith [(hW0 q).2, (hS q).1]⟩)
    (fun q hq1 hq2 => by
      have hp : 0 < freq E q := (half_pos hx₀).trans hq1
      have hq : q ≠ 0 := fun h => by rw [h, Cov.freq_zero] at hp; exact lt_irrefl _ hp
      simp only [hW, hq, ite_false]
      rw [hsdef, Cov.weight_eq hD0, ← Cov.wgt_one hp]
      refine hwgt _ _ _ _ _ (pow_le_pow_left₀ (half_pos hx₀).le hq1.le 2)
        (pow_le_pow_left₀ hp.le hq2 2)
        (mul_le_mul_of_nonneg_left hsc.alpha_lower (by positivity))
        (mul_le_mul_of_nonneg_left hsc.alpha_upper (by positivity)) hs1 ?_ ?_
      · have h1 := hsc.tau_low q hq (hq2.trans hJ)
        have h2 := hsc.tau_upper q
        rw [abs_le]
        constructor <;> linarith
      · exact (hpot q).trans (Cov.pot_err hδ₁ hD1 hE' hp.le hq2 hDδ))
  have hfree := hstr E w f (D * a) hEE₁ hg hαm
  rw [Cov.formDiff, ← Cov.cov_eq] at hfree
  rw [Cov.boxVar_eq hRE hL hβ hy hf]
  exact Cov.collect hε hK0 hx₀ hg hEx hlow hΛ (hhigh E w f Λ hg hΛ0) hmain hfree

/-- The covariance is bounded and depends continuously on `α`, uniformly for the tests. -/
theorem cov_facts {R B α₁ α₂ : ℝ} (hR : 0 < R) (hB : 0 < B) (hα : 0 < α₁) :
    ∃ C' : ℝ, ∀ f, TestBound R B f → ∀ α ∈ Set.Icc α₁ α₂, ∀ α' ∈ Set.Icc α₁ α₂,
      0 ≤ cov α f ∧ cov α f ≤ C' ∧ |cov α f - cov α' f| ≤ C' * |α - α'| := by
  have hM := Cov.massBound_nonneg R B
  refine ⟨Cov.massBound R B + Cov.massBound R B / α₁, fun f hf α hα1 α' hα2 => ?_⟩
  have hp : 0 < α := hα.trans_le hα1.1
  have hp' : 0 < α' := hα.trans_le hα2.1
  have hq : 0 ≤ Cov.massBound R B / α₁ := by positivity
  have h1 := Cov.abs_integral_mul_le hf (g := Cov.str α) zero_le_one
    fun r hr => Cov.abs_str_le_one hp hr
  have h2 := Cov.abs_integral_mul_le hf (g := fun r => Cov.str α r - Cov.str α' r)
    (C := |α - α'| / α₁) (by positivity) fun r hr => Cov.str_lip hα hα1.1 hα2.1 hr
  simp only [sub_mul] at h2
  rw [integral_sub
    (Cov.integrable_mul hf.1 (Cov.measurable_str α) fun r hr => Cov.abs_str_le_one hp hr)
    (Cov.integrable_mul hf.1 (Cov.measurable_str α') fun r hr => Cov.abs_str_le_one hp' hr)] at h2
  rw [Cov.cov_eq, Cov.cov_eq]
  refine ⟨integral_nonneg fun p => mul_nonneg (Cov.str_nonneg _ (FreeFourier.eucl_nonneg p))
    (sq_nonneg _), ?_, ?_⟩
  · have := (le_abs_self _).trans h1
    linarith
  · refine h2.trans ?_
    have h3 : |α - α'| / α₁ * Cov.massBound R B = Cov.massBound R B / α₁ * |α - α'| := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end LandauDrag
