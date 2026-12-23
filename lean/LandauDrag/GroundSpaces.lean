-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock

@[expose] public section

/-!
# The ground space of the two gases

Two statements that the cited papers prove as well. They are not inputs here. The proofs are in
`LandauDrag.Targets.GroundInputs`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LandauDrag

/-- The ground space of hard spheres for `0 < 2 r < L`, as in [Hard, Lemma 2.1]: the resolvent is
compact, and the modulus of a ground vector is a ground vector. -/
def HardGroundSpace : Prop :=
  ∀ (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (r : ℝ), 0 < r → 2 * r < L →
    IsCompactOperator (resolvent L (.hardCore r) N) ∧
      ∀ Φ : H (L := L) N, IsGround (.hardCore r) Φ → ∃ Ψ : H (L := L) N,
        IsPositiveGround (.hardCore r) Ψ ∧
          (∀ᵐ x ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus L)), ‖Φ x‖ = ‖Ψ x‖)

/-- The ground space for a bounded pair potential, as in [Soft, Section 2.1]: the resolvent is
compact, and there is a positive ground function, unique up to a phase. -/
def SoftGroundSpace : Prop :=
  ∀ (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (u : (Fin 3 → ℝ) → ℝ), IsPairPotential u →
    IsCompactOperator (resolvent L (.potential u) N) ∧
      ∃ Ψ : H (L := L) N, IsGround (.potential u) Ψ ∧
        (∀ᵐ x ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus L)),
          0 < (Ψ x).re ∧ (Ψ x).im = 0) ∧
        ∀ Φ : H (L := L) N, IsGround (.potential u) Φ → ∃ θ : ℂ, ‖θ‖ = 1 ∧ Φ = θ • Ψ

end LandauDrag
