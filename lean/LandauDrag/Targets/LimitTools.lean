-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.FormPhase
public import LandauDrag.Targets.GroundSpace

@[expose] public section

/-!
# Weyl sums, field vectors and bounded multiples along the gas limit

Sums and multiples of Weyl sums, linearity of the field vector in the orbital, the limit filter for
nonnegative ground vectors, bounded multiples of the ground vector.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.CurrentProof

open StaticProof

theorem weylSum_add {L : ℝ} [Fact (0 < L)] {N : ℕ} (D : ℝ) {n m : ℕ} (c : Fin n → ℂ)
    (w : Fin n → (Fin 3 → ℝ) → ℝ) (c' : Fin m → ℂ) (w' : Fin m → (Fin 3 → ℝ) → ℝ)
    (Φ : H (L := L) N) :
    weylSum D (Fin.append c c') (Fin.append w w') Φ = weylSum D c w Φ + weylSum D c' w' Φ := by
  simp [weylSum, Fin.sum_univ_add]

theorem weylSum_smul {L : ℝ} [Fact (0 < L)] {N : ℕ} (D : ℝ) {n : ℕ} (r : ℂ) (c : Fin n → ℂ)
    (w : Fin n → (Fin 3 → ℝ) → ℝ) (Φ : H (L := L) N) :
    weylSum D (r • c) w Φ = r • weylSum D c w Φ := by
  simp only [weylSum, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem sumVec_add {n m : ℕ} (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ) (c' : Fin m → ℂ)
    (w' : Fin m → (Fin 3 → ℝ) → ℝ) :
    sumVec (Fin.append c c') (Fin.append w w') = sumVec c w + sumVec c' w' := by
  simp [sumVec, Fin.sum_univ_add]

/-! ### The field vector is linear in the orbital -/

theorem inner_xvec (u v : Lp ℂ 2 dbar) : ⟪xvec u, xvec v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_single 1 fun m hm => ?_]
  · rw [xvec_coe, xvec_coe, field_one, field_one]
    conv_lhs => rw [cre]
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪vacuum 0, ann dbar u 0 (cre dbar v 0 (vacuum 0))⟫_ℂ = _
    rw [ann_cre_zero, inner_smul_right, inner_vac, mul_one]
  · rw [xvec_coe, field_support u hm, inner_zero_left]

theorem xvec_sub_smul (u v : Lp ℂ 2 dbar) (r : ℂ) : xvec (u - r • v) = xvec u - r • xvec v := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_xvec]
  ring

theorem posLimit_le (I : Interaction) (a : ℝ) : posLimit I a ≤ gasLimit I a := inf_le_left

theorem eventually_positive (I : Interaction) (a : ℝ) :
    ∀ᶠ x in posLimit I a, IsPositiveGround x.J x.Ω :=
  Filter.mem_inf_of_right (Filter.mem_principal_self _)

theorem norm_multiple_le {x : GasPoint} {C : ℝ} {G : H (L := x.K) x.N} (hC : 0 ≤ C)
    (hΩ : ‖x.Ω‖ = 1) (h : IsBoundedMultiple x C G) : ‖G‖ ≤ C := by
  obtain ⟨-, F, hF, hG⟩ := h
  have h1 : ‖G‖ ≤ C * ‖x.Ω‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hG] with y hy
    rw [hy, norm_mul]
    exact mul_le_mul_of_nonneg_right (hF y) (norm_nonneg _)
  rwa [hΩ, mul_one] at h1

/-- A bounded test is a bounded multiple of the ground vector. -/
theorem isBoundedMultiple_of_test {x : GasPoint} {C : ℝ} {g : GraphSpace x.K x.N}
    (hg : g ∈ formDomain x.K x.J x.N) {F : Config x.K x.N → ℂ} (hF : ∀ y, ‖F y‖ ≤ C)
    (hgF : (g .value : Config x.K x.N → ℂ) =ᵐ[Measure.pi fun _ : Fin x.N => volume]
      fun y => F y * x.Ω y) : IsBoundedMultiple x C (g .value) := by
  have h1 : (g .value : H (L := x.K) x.N) ∈ physSpace x.K x.J x.N :=
    Submodule.le_topologicalClosure _ ⟨⟨g, hg⟩, rfl⟩
  exact ⟨isBosonic_of_mem h1, F, hF, hgF⟩

end LandauDrag.CurrentProof
