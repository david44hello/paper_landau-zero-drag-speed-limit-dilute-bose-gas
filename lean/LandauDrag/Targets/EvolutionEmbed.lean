-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock
public import LandauDrag.GroundForm
public import LandauDrag.Targets.EvolutionForm

@[expose] public section

/-!
# The form domain as a Hilbert space over `L²`

The scalar product of the form domain is the one of `L²` plus the form, the embedding into `L²` is
injective, and the ground energy is the best constant in the bound from below. Translations of the
torus act on the form domain.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- The components of the graph space in a row. -/
def formIndexEquiv (N : ℕ) : FormIndex N ≃ Unit ⊕ ((Fin N × Fin 3) ⊕ Unit) where
  toFun
    | .value => .inl ()
    | .grad i a => .inr (.inl (i, a))
    | .pot => .inr (.inr ())
  invFun
    | .inl _ => .value
    | .inr (.inl p) => .grad p.1 p.2
    | .inr (.inr _) => .pot
  left_inv j := by cases j <;> rfl
  right_inv j := by rcases j with _ | _ | _ <;> rfl

theorem sum_formIndex {M : Type*} [AddCommMonoid M] (f : FormIndex N → M) :
    ∑ j, f j = f .value + ((∑ i, ∑ a, f (.grad i a)) + f .pot) := by
  rw [← (formIndexEquiv N).symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp [formIndexEquiv]

theorem inner_graph (w v : GraphSpace L N) :
    ⟪w, v⟫_ℂ = ⟪w .value, v .value⟫_ℂ + formInner w v := by
  rw [PiLp.inner_apply, sum_formIndex, formInner]

theorem norm_graph (w : GraphSpace L N) : ‖w‖ ^ 2 = ‖w .value‖ ^ 2 + formEnergy w := by
  rw [PiLp.norm_sq_eq_of_L2, sum_formIndex, formEnergy]

theorem embed_apply (I : Interaction) (w : formDomain L I N) :
    embed L I N w = (w : GraphSpace L N) .value := rfl

theorem embed_injective (I : Interaction) (w : formDomain L I N) (h : embed L I N w = 0) :
    w = 0 := by
  rw [embed_apply] at h
  have h1 := pot_eq_of_mem w.2
  ext1
  refine PiLp.ext fun j => ?_
  cases j with
  | value => exact h
  | grad i a => exact grad_eq_zero_of_value w.2 h i a
  | pot =>
    change (w : GraphSpace L N) .pot = 0
    ext1
    rw [h] at h1
    filter_upwards [h1, Lp.coeFn_zero ℂ 2
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L)))] with x a1 a2
    rw [a1, a2]; simp

theorem groundEnergy_nonneg (I : Interaction) : 0 ≤ groundEnergy L I N :=
  Real.sInf_nonneg fun _ ⟨w, _, _, h⟩ => h ▸ formEnergy_nonneg w

theorem formEnergy_smul (r : ℝ) (v : GraphSpace L N) :
    formEnergy ((r : ℂ) • v) = r ^ 2 * formEnergy v := by
  have hn : ∀ b : H (L := L) N, ‖(r : ℂ) • b‖ ^ 2 = r ^ 2 * ‖b‖ ^ 2 := fun b => by
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [formEnergy, PiLp.smul_apply, hn, Finset.mul_sum, mul_add]

/-- The ground energy bounds the form from below. -/
theorem groundEnergy_le {I : Interaction} {v : GraphSpace L N} (hv : v ∈ formDomain L I N) :
    groundEnergy L I N * ‖v .value‖ ^ 2 ≤ formEnergy v := by
  by_cases h0 : ‖v .value‖ = 0
  · rw [h0]; simpa using formEnergy_nonneg v
  · have h1 : groundEnergy L I N ≤ ‖v .value‖⁻¹ ^ 2 * formEnergy v := by
      refine csInf_le ⟨0, fun s ⟨w, _, _, h⟩ => h ▸ formEnergy_nonneg w⟩
        ⟨((‖v .value‖⁻¹ : ℝ) : ℂ) • v, Submodule.smul_mem _ _ hv, ?_, formEnergy_smul _ _⟩
      rw [PiLp.smul_apply, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    calc groundEnergy L I N * ‖v .value‖ ^ 2
        ≤ ‖v .value‖⁻¹ ^ 2 * formEnergy v * ‖v .value‖ ^ 2 := by gcongr
      _ = formEnergy v := by field_simp

theorem embed_bound (I : Interaction) (w : formDomain L I N) :
    (1 + groundEnergy L I N) * ‖embed L I N w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have h1 := groundEnergy_le w.2
  have h2 := norm_graph (w : GraphSpace L N)
  rw [embed_apply, Submodule.norm_coe, add_mul, one_mul] at *
  linarith

theorem one_add_pos (I : Interaction) : 0 < 1 + groundEnergy L I N :=
  add_pos_of_pos_of_nonneg one_pos (groundEnergy_nonneg I)

/-- The eigenspaces of the Hamiltonian in the notation of forms. -/
theorem energySpace_eq (I : Interaction) (e : NNReal) :
    energySpace L I N e = level (embed L I N) (1 + groundEnergy L I N) e := rfl

/-- The minimal energy of a ground vector is the ground energy. -/
theorem formEnergy_ground {I : Interaction} {w : GraphSpace L N} (hw : w ∈ formDomain L I N)
    (hnorm : ‖w .value‖ = 1)
    (hmin : ∀ w' ∈ formDomain L I N, ‖w' .value‖ = 1 → formEnergy w ≤ formEnergy w') :
    formEnergy w = groundEnergy L I N :=
  le_antisymm (le_csInf ⟨_, w, hw, hnorm, rfl⟩ fun _ ⟨w', h1, h2, h3⟩ => h3 ▸ hmin w' h1 h2)
    (csInf_le ⟨0, fun _ ⟨w, _, _, h⟩ => h ▸ formEnergy_nonneg w⟩ ⟨w, hw, hnorm, rfl⟩)

theorem formInner_smul_right (w v : GraphSpace L N) (c : ℂ) :
    formInner w (c • v) = c * formInner w v := by
  simp only [formInner, PiLp.smul_apply, inner_smul_right, Finset.mul_sum, mul_add]

/-- The ground state equation for the complex form. -/
theorem ground_equation_complex {I : Interaction} {w : GraphSpace L N}
    (hw : w ∈ formDomain L I N) (hnorm : ‖w .value‖ = 1)
    (hmin : ∀ w' ∈ formDomain L I N, ‖w' .value‖ = 1 → formEnergy w ≤ formEnergy w')
    {v : GraphSpace L N} (hv : v ∈ formDomain L I N) :
    formInner w v = (formEnergy w : ℂ) * ⟪w .value, v .value⟫_ℂ := by
  refine Complex.ext ?_ ?_
  · rw [ground_equation hw hnorm hmin hv, Complex.re_ofReal_mul]
  · have h := ground_equation hw hnorm hmin (Submodule.smul_mem _ Complex.I hv)
    rw [formInner_smul_right, PiLp.smul_apply, inner_smul_right, Complex.I_mul_re,
      Complex.I_mul_re] at h
    rw [Complex.im_ofReal_mul]
    linarith

end LandauDrag.Evo
