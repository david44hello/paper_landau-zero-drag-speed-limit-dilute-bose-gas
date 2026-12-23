-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DriftModulus

@[expose] public section

/-!
# The drift at one point of the gas limit

All estimates together for one torus and one ground vector, with explicit constants, and the
existence of mollifiers.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DriftProof

open LinearAux Ground StaticProof

/-- Nonnegative tests of integral one with small support. -/
theorem exists_mollifier {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ, IsTest ρ ∧ (∀ v, 0 ≤ ρ v) ∧ ∫ v, ρ v = 1 ∧ ∀ v, δ < eucl v → ρ v = 0 := by
  let β : ContDiffBump (0 : Fin 3 → ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨β.normed volume, ⟨β.contDiff_normed, β.hasCompactSupport_normed⟩, β.nonneg_normed,
    β.integral_normed, fun v hv => ?_⟩
  have h1 : eucl v ≤ 2 * ‖v‖ := by
    rw [eucl, Real.sqrt_le_left (by positivity)]
    calc ∑ a, v a ^ 2 ≤ ∑ _a : Fin 3, ‖v‖ ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v a) 2
      _ ≤ (2 * ‖v‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          nlinarith [sq_nonneg ‖v‖]
  by_contra hne
  have h2 : v ∈ Function.support (β.normed volume) := hne
  rw [β.support_normed_eq, mem_ball_zero_iff] at h2
  have h3 : ‖v‖ < δ / 2 := h2
  linarith

variable {K : ℝ} [Fact (0 < K)] {M : ℕ}

theorem perC_nonneg {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (h : ∀ v, 0 ≤ f v) (x : Torus K) :
    0 ≤ perC K hf x := tsum_nonneg fun _ => h _

/-- The local norm of the increments of `√N Ω`. -/
theorem loc_increment {Ω : H (L := K) (M + 1)} (hinv : ∀ y : Torus K, translate y Ω = Ω)
    (y : Torus K) {w : ℝ} (hw : (K ^ 3)⁻¹ * ((M + 1) * ‖sh y Ω - Ω‖ ^ 2) ≤ w) (r : C(Torus K, ℝ)) :
    loc r (sh y (((√(M + 1 : ℝ) : ℝ) : ℂ) • Ω) - ((√(M + 1 : ℝ) : ℝ) : ℂ) • Ω) ^ 2 ≤ w * mass r := by
  have h1 : sh y (((√(M + 1 : ℝ) : ℝ) : ℂ) • Ω) - ((√(M + 1 : ℝ) : ℝ) : ℂ) • Ω =
      ((√(M + 1 : ℝ) : ℝ) : ℂ) • (sh y Ω - Ω) := by rw [map_smul, smul_sub]
  have h2 : ∀ z : Torus K, translate z (((√(M + 1 : ℝ) : ℝ) : ℂ) • (sh y Ω - Ω)) =
      ((√(M + 1 : ℝ) : ℝ) : ℂ) • (sh y Ω - Ω) := fun z => by
    rw [map_smul, map_sub, translate_sh, hinv z]
  rw [h1, loc_invariant r h2, norm_root_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right hw (mass_nonneg r)

/-- **The drift at one gas point.** The numbers `B` and `B'` bound the integrals and the suprema of
the periodised tests and of the mollifier, `R` and `δ` are the radii of the supports. -/
theorem drift_point {I : Interaction} (hI : I.Regular K (M + 1)) {Ω : H (L := K) (M + 1)}
    (hΩ : IsPositiveGround I Ω) {ω : GraphSpace K (M + 1)} (hω : ω ∈ formDomain K I (M + 1))
    (hωΩ : ω .value = Ω) {g : GraphSpace K (M + 1)} (hg : g ∈ formDomain K I (M + 1)) {C : ℝ}
    (hC : 0 ≤ C) {F : Config K (M + 1) → ℂ} (hF : ∀ x, ‖F x‖ ≤ C)
    (hgF : (g .value : Config K (M + 1) → ℂ) =ᵐ[Measure.pi fun _ : Fin (M + 1) => volume]
      fun x => F x * Ω x)
    (hE : formEnergy g - groundEnergy K I (M + 1) * ‖g .value‖ ^ 2 ≤ C)
    {D κ m : ℝ} (hD : 1 ≤ D) (hDN : D = ((M + 1 : ℕ) : ℝ) / K ^ 3) (hκ : 0 ≤ κ) (hm0 : 0 ≤ m)
    (hEn : groundEnergy K I (M + 1) ≤ κ * ((M + 1 : ℕ) : ℝ))
    (hm : D * (1 - (occMean (constMode K) Ω).toReal / ((M + 1 : ℕ) : ℝ)) ≤ m)
    {χ f ρ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) (hf : IsTest f) (hρ : IsTest ρ)
    (hρ0 : ∀ v, 0 ≤ ρ v) (hρ1 : ∫ v, ρ v = 1) {R δ : ℝ} (hδ : 0 ≤ δ)
    (hχR : ∀ v, R < eucl v → χ v = 0) (hfR : ∀ v, R < eucl v → f v = 0)
    (hρR : ∀ v, δ < eucl v → ρ v = 0) (hKR : 2 * R < K) (hKδ : 2 * δ < K) {B B' : ℝ}
    (hB0 : 0 ≤ B)
    (hBχ : mass (perC K hχ.1) ≤ B ∧ ‖perC K hχ.1‖ ≤ B)
    (hBp : ∀ b, mass (perC K (isTest_partialD b hf)) ≤ B ∧ ‖perC K (isTest_partialD b hf)‖ ≤ B)
    (hBq : ∀ b, mass (perC K (isTest_partialD b (isTest_partialD b hf))) ≤ B)
    (hBρ : mass (perC K hρ) ≤ B' ∧ ‖perC K hρ‖ ≤ B')
    (hBρ' : ∀ b, mass (perC K (isTest_partialD b hρ)) ≤ B') {t w z : ℝ} (ht : 0 < t) (hw0 : 0 ≤ w)
    (hw : ∀ b, ∀ u ∈ Set.Icc 0 t, (K ^ 3)⁻¹ * ((M + 1) * ‖sh (axis K b u) Ω - Ω‖ ^ 2) ≤ w)
    (hz0 : 0 ≤ z)
    (hz : 27 * (1 + B) * gradC C κ B B ^ 2 * δ ^ 2 * D +
      108 * B * keyC C κ m B' B' B' * R ^ 2 * √D ≤ z ^ 2 * D) :
    ‖drift D f (g .value) ω -
      ⟪localMean D χ (g .value), annN (orbital K (negLaplace f)) Ω⟫_ℂ‖ ≤
      3 * (√(w * B) * (z / t + gradC C κ B B + 2 * C * √B)) := by
  have hinv : ∀ y : Torus K, translate y Ω = Ω := translate_ground hI hΩ.1
  have hS := state_of_ground hI hΩ hω hωΩ hD hDN hEn hm
  have hT := test_of_bounded hI hΩ hω hωΩ hg hC hF hgF hE
  have hbΩ : IsBosonic volume Ω := hωΩ ▸ isBosonic_form hω
  have hbg := isBosonic_form hg
  have hχ0 : ∀ x : Torus K, 0 ≤ perC K hχ.1 x := perC_nonneg hχ.1 hχ.2.1
  have hχ1 : ∫ x, perC K hχ.1 x = 1 :=
    (Part1Proof.integral_periodize (L := K) hχ.1 hχR hKR).trans hχ.2.2
  have hρ1' : ∫ x, perC K hρ x = 1 := (Part1Proof.integral_periodize (L := K) hρ hρR hKδ).trans hρ1
  have hmχ : mass (perC K hχ.1) = 1 :=
    (integral_congr_ae (Eventually.of_forall fun x => abs_of_nonneg (hχ0 x))).trans hχ1
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hflat : ∀ b, loc (perC K (isTest_partialD b hf))
      (((√(M + 1 : ℝ) : ℝ) : ℂ) • g .value -
        emb (avg (mulF (perC K hχ.1) (((√(M + 1 : ℝ) : ℝ) : ℂ) • g .value)))) ≤ z * √D := fun b => by
    have h1 := flat hS hT hκ hm0 (φ := perC K (isTest_partialD b hf)) (χ := perC K hχ.1)
      (ρ := perC K hρ) hχ0 hχ1 (perC_nonneg hρ hρ0) hρ1' (isDer_perC hρ)
      (k₀ := keyC C κ m B' B' B') (G₀ := gradC C κ B B) (P₀ := B) (R := R) (δ := δ)
      (fun a => keyC_mono hC hκ hm0 (mass_nonneg _) (mass_nonneg _) hBρ.1 (hBρ' a) hBρ.2)
      (hBp b).1 (gradC_mono hC hκ (hBp b).1 (hBp b).2) (gradC_mono hC hκ hBχ.1 hBχ.2) hδ
      (fun v hv => near_of_perC hρ hρR hv)
      (fun v hv => near_of_perC _ (fun u hu => Part1Proof.partialD_support hfR b u hu) hv)
      (fun v hv => near_of_perC _ hχR hv)
    refine le_of_sq_le_sq ?_ (mul_nonneg hz0 (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt hD0]
    exact h1.trans hz
  have h2 := drift_fixed hS hT hκ hmχ (p := fun b => perC K (isTest_partialD b hf))
    (q := fun b => perC K (isTest_partialD b (isTest_partialD b hf)))
    (fun b => isDer_perC (isTest_partialD b hf) b) (negLaplace_perC hf) (P₀ := B)
    (G₀ := gradC C κ B B) (t := t) (ω := w) (z := z) (fun b => (hBp b).1) hBq
    (fun b => gradC_mono hC hκ (hBp b).1 (hBp b).2) ht hw0
    (fun b u hu r => loc_increment hinv _ (hw b u hu) r) hflat
  rw [drift_eq hω hbg D hf, inner_means hbΩ hbg D hχ.1 hf]
  exact h2

end LandauDrag.DriftProof
