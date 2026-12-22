-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.GasLimit
public import LandauDrag.Targets.DilationForm

@[expose] public section

/-!
# Change of the length unit

The dilation from the torus of side `L = ℓ K` to the torus of side `K`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal Pointwise

namespace LandauDrag

variable {L K ℓ : ℝ} [Fact (0 < L)] [Fact (0 < K)] {N : ℕ}

/-- The dilation `(U Φ)(x) = ℓ^{3N/2} Φ(ℓ x)` is unitary, maps ground vectors to ground vectors of
the rescaled interaction and keeps the occupation of the constant orbital. Expectations change
by the substitution. -/
theorem exists_dilation (hℓ : 0 < ℓ) (hK : L = ℓ * K) (I : Interaction) (N : ℕ) :
    ∃ U : H (L := L) N ≃ₗᵢ[ℂ] H (L := K) N,
      (∀ Φ, IsGround I Φ ↔ IsGround (I.rescale ℓ) (U Φ)) ∧
      (∀ Φ, IsPositiveGround I Φ ↔ IsPositiveGround (I.rescale ℓ) (U Φ)) ∧
      (∀ Φ, occMean (constMode L) Φ = occMean (constMode K) (U Φ)) ∧
      ∀ (Φ : H (L := L) N) (g : Config L N → ℂ),
        ∫ x, g x * (‖Φ x‖ ^ 2 : ℝ) ∂Measure.pi (fun _ : Fin N => volume) =
          ∫ y, g (fun i => stretch L ℓ (y i)) * (‖U Φ y‖ ^ 2 : ℝ)
            ∂Measure.pi (fun _ : Fin N => volume) :=
  ⟨Dil.dil hℓ hK N, Dil.isGround_iff hℓ hK I, Dil.isPositiveGround_iff hℓ hK I,
    Dil.occMean_dil hℓ hK, Dil.integral_dil hℓ hK⟩

/-- The ground energy scales with the square of the length unit. -/
theorem groundEnergy_rescale (hℓ : 0 < ℓ) (hK : L = ℓ * K) (I : Interaction) (N : ℕ) :
    groundEnergy K (I.rescale ℓ) N = ℓ ^ 2 * groundEnergy L I N := by
  have h : {s | ∃ w ∈ formDomain K (I.rescale ℓ) N, ‖w .value‖ = 1 ∧ formEnergy w = s} =
      ℓ ^ 2 • {s | ∃ w ∈ formDomain L I N, ‖w .value‖ = 1 ∧ formEnergy w = s} := by
    ext s
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨w, hw, h1, rfl⟩
      refine ⟨_, ⟨_, Dil.graphMap_mem' hℓ hK hw, ?_, rfl⟩, ?_⟩
      · rw [Dil.graphMap_value, LinearIsometry.norm_map, h1]
      · rw [Dil.formEnergy_graphMap, smul_eq_mul, inv_pow, mul_inv_cancel_left₀ (by positivity)]
    · rintro ⟨_, ⟨w, hw, h1, rfl⟩, rfl⟩
      refine ⟨_, Dil.graphMap_mem hℓ hK hw, ?_, Dil.formEnergy_graphMap hℓ hK w⟩
      rw [Dil.graphMap_value, LinearIsometry.norm_map, h1]
  rw [groundEnergy, h, Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul]
  rfl

/-- The density field changes by a dilation of the test. -/
theorem field_stretch (hℓ : 0 < ℓ) (hK : L = ℓ * K) (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    (y : Config K N) :
    field D f (fun i => stretch L ℓ (y i)) =
      field (D * ℓ ^ 3) (fun x => ℓ ^ (3 / 2 : ℝ) * f (ℓ • x)) y := by
  have h0 : 0 < ℓ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hℓ _
  have h1 : √(D * ℓ ^ 3) = √D * ℓ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_eq_rpow (ℓ ^ 3), ← Real.rpow_natCast,
      ← Real.rpow_mul hℓ.le]
    norm_num
  have h2 : ∫ x, f (ℓ • x) = (ℓ ^ 3)⁻¹ * ∫ x, f x := by
    rw [Measure.integral_comp_smul, Module.finrank_fin_fun, abs_of_pos (by positivity),
      smul_eq_mul]
  simp only [field, Dil.periodize_stretch hK, integral_const_mul, h1, h2, ← Finset.mul_sum]
  field_simp

end LandauDrag
