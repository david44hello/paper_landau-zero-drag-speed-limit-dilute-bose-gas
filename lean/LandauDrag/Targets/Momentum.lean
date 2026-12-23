-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CurrentSetup
public import LandauDrag.Targets.StaticLimits
public import LandauDrag.Targets.FockAlgebra
public import LandauDrag.Targets.GroundSpace
public import LandauDrag.Targets.Gases
public import LandauDrag.Targets.MomentumWeak

@[expose] public section

/-!
# The momentum distribution and the saturation lemma

Section 3.1 of the paper with `α = 1`. The cube of the paper is replaced by a smooth weight `χ`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

open MomentumProof in
/-- The ground vectors along the gas limit satisfy the assumptions of the estimates. -/
theorem MomentumProof.good_of_gas {I : Interaction} {a : ℝ} (hI : IsGas a I)
    (hd : DepletionLaw I a) : ∀ᶠ x in posLimit I a, Good (√(total + 1)) x :=
  eventually_good (eventually_regular hI) hd

/-- For an invariant vector the one-body density matrix is diagonal in plane waves. -/
theorem norm_annN_sq {K : ℝ} [Fact (0 < K)] {N : ℕ} {Φ : H (L := K) N} (hb : IsBosonic volume Φ)
    (h : ∀ y : Torus K, translate y Φ = Φ) (u : Lp ℂ 2 (volume : Measure (Torus K))) :
    HasSum (fun n : Fin 3 → ℤ => ‖⟪planeWave K n, u⟫_ℂ‖ ^ 2 * ‖annN (planeWave K n) Φ‖ ^ 2)
      (‖annN u Φ‖ ^ 2) := by
  exact MomentumProof.hasSum_annN hb h u

/-- **Display (3.2).** The momentum mass is bounded along the gas limit. -/
theorem momMass_le {I : Interaction} {a : ℝ} (hI : IsGas a I) (hd : DepletionLaw I a) :
    ∃ C : ℝ, ∀ᶠ x in posLimit I a, momMass Set.univ x.Ω ≤ ENNReal.ofReal C := by
  exact MomentumProof.mass_le_of (MomentumProof.good_of_gas hI hd) hd

/-- **Display (3.4).** The local means of bounded multiples of the ground vector. -/
theorem localMean_inner {I : Interaction} {a : ℝ} (hI : IsGas a I) (hs : StaticLaw I a)
    (hd : DepletionLaw I a) {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, ∀ G, IsBoundedMultiple x C G →
      ‖⟪localMean x.D χ G, localMean x.D χ (weylSum x.D c w x.Ω)⟫_ℂ -
        ⟪G, weylSum x.D c w x.Ω⟫_ℂ‖ < ε := by
  exact MomentumProof.localMean_inner_of (MomentumProof.good_of_gas hI hd) hs hχ c hw C hε

theorem norm_localMean_le {I : Interaction} {a : ℝ} (hI : IsGas a I) {χ : (Fin 3 → ℝ) → ℝ}
    (hχ : IsWeight χ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ x in posLimit I a, ∀ G, IsBoundedMultiple x C G → ‖localMean x.D χ G‖ ≤ C := by
  have _ := hC
  exact MomentumProof.norm_localMean_of
    (MomentumProof.eventually_exists_good (eventually_regular hI)) hχ

/-- **Lemma 3.1, saturation (3.5).** For a test `h` of mean zero and nonnegative ground
vectors, the distance of `a(h) Ω` to a local mean of a Weyl sum is in the gas limit at most the distance of
`X_G(k_h)` to that sum, plus any `ε > 0`. -/
theorem saturation {I : Interaction} {a : ℝ} (hI : IsGas a I) (hs : StaticLaw I a)
    (hd : DepletionLaw I a) {χ h : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) (hh : IsTest h)
    (h0 : ∫ x, h x = 0) {n : ℕ} (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ}
    (hw : ∀ j, IsTest (w j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a,
      ‖annN (orbital x.K h) x.Ω - localMean x.D χ (weylSum x.D c w x.Ω)‖ ≤
        fockNorm (freeField (currentVector h) vacuum - freeWeylSum c w) + ε := by
  exact MomentumProof.saturation_of (MomentumProof.good_of_gas hI hd) hs hd hχ hh h0 c hw hε

/-- **Lemma 3.1, tightness.** No momentum mass escapes to large momenta. -/
theorem momMass_tight {I : Interaction} {a : ℝ} (hI : IsGas a I) (hs : StaticLaw I a)
    (hd : DepletionLaw I a) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, ∀ᶠ x in posLimit I a, momMass {p | Λ < eucl p} x.Ω ≤ ENNReal.ofReal ε := by
  exact MomentumProof.mass_tight_of (MomentumProof.good_of_gas hI hd) hs hd hε

end LandauDrag
