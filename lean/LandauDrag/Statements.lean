-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Drag
public import LandauDrag.Targets.Gases
public import LandauDrag.Targets.Units
public import LandauDrag.Targets.CurrentMain
public import LandauDrag.Targets.Part1
public import LandauDrag.Targets.Part2
public import LandauDrag.Targets.Force
public import LandauDrag.Targets.Survival

@[expose] public section

/-!
# The compared theorems

Theorem 1.1, Theorem 1.2, the instantaneous force and the survival probability, for hard spheres and
for fixed bounded pair potentials. Each of these theorems carries the cited inputs as a hypothesis.
That ground vectors exist in the gas limit is proved without them.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LandauDrag

/-! ### The three laws behind all theorems: ground space, statics and current -/

/-- What Sections 2 and 3 of the paper give for one gas. -/
structure GasLaws (I : Interaction) (a : ℝ) : Prop where
  gas : IsGas a I
  ground : GroundLaw I a
  static : StaticLaw I a
  current : CurrentLaw I a

theorem gasLaws_hard {a : ℝ} (ha : 0 < a) (h : HardInputs a) : GasLaws (.hardCore a) a := by
  have hI : IsGas a (.hardCore a) := ⟨ha, rfl⟩
  have hs : StaticLaw (.hardCore a) a := staticLaw_of_aux (auxPicture_hard ha h)
  exact ⟨hI, groundLaw_hard ha GroundInputs.hardGroundSpace, hs, currentLaw_of_static hI hs
    (depletionLaw_of_depletion hI h.depletion) (energyLaw_hard ha h.energy)⟩

theorem gasLaws_soft {u : (Fin 3 → ℝ) → ℝ} {a : ℝ} (hu : IsGas a (.potential u))
    (h : SoftInputs u a) : GasLaws (.potential u) a := by
  have hs : StaticLaw (.potential u) a := staticLaw_of_aux (auxPicture_soft hu h)
  exact ⟨hu, groundLaw_soft hu GroundInputs.softGroundSpace, hs, currentLaw_of_static hu hs
    (depletionLaw_of_depletion hu h.depletion) (energyLaw_soft hu)⟩

namespace GasLaws

variable {I : Interaction} {a : ℝ}

theorem theorem11 (h : GasLaws I a) : Theorem11 I a :=
  ⟨part1_of_laws h.gas h.ground h.static h.current, part2_of_laws h.gas h.ground h.static h.current⟩

theorem theorem12 (h : GasLaws I a) : Theorem12 I a := Drag.theorem12_of_part2 h.theorem11.2

theorem force (h : GasLaws I a) : ForceLaw I a := fun _ hU _ _ _ hv =>
  ⟨fun _ hT _ hε => gasForce_limit h.gas h.ground h.static h.current (Drag.isDrive_moving hU _) hT hε,
    fun _ hT b => hasDerivAt_momentum (Drag.isDrive_moving hU _) hT b,
    fun b => tendsto_limitForce hU hv b⟩

theorem survival (h : GasLaws I a) : SurvivalLaw I a :=
  ⟨survival_of_laws h.gas h.ground h.static h.current, fun _ hU _ hv => Drag.sonic_count hU hv⟩

end GasLaws

/-! ### The compared theorems -/

/-- **Theorem 1.1** for hard spheres of exclusion distance `a`: real-time density fluctuations on the
healing scale converge to the free field, and the energy and momentum law of the driven gas to that of a Poisson sum. -/
theorem theorem_1_1_hard {a : ℝ} (ha : 0 < a) (h : HardInputs a) : Theorem11 (.hardCore a) a :=
  (gasLaws_hard ha h).theorem11

/-- **Theorem 1.1** for a fixed bounded pair potential with scattering length `a`. -/
theorem theorem_1_1_soft {u : (Fin 3 → ℝ) → ℝ} {a : ℝ} (hu : IsGas a (.potential u))
    (h : SoftInputs u a) : Theorem11 (.potential u) a := (gasLaws_soft hu h).theorem11

/-- **Theorem 1.2** for hard spheres: the drag law, the threshold and the behaviour at the threshold. -/
theorem theorem_1_2_hard {a : ℝ} (ha : 0 < a) (h : HardInputs a) : Theorem12 (.hardCore a) a :=
  (gasLaws_hard ha h).theorem12

/-- **Theorem 1.2** for a fixed bounded pair potential. -/
theorem theorem_1_2_soft {u : (Fin 3 → ℝ) → ℝ} {a : ℝ} (hu : IsGas a (.potential u))
    (h : SoftInputs u a) : Theorem12 (.potential u) a := (gasLaws_soft hu h).theorem12

/-- The threshold of Theorem 1.2: `c = 4 √π` in units of `1 / ℓ` is `4 √(π ρ a)` in physical units, for `ρ a > 0`. -/
theorem threshold_physical {ρ a : ℝ} (hρa : 0 < ρ * a) : soundSpeed / healing ρ a = 4 * √(Real.pi * ρ * a) := by
  have _ := hρa
  rw [soundSpeed, healing, div_inv_eq_mul, mul_assoc, ← Real.sqrt_mul Real.pi_pos.le, mul_assoc]

/-- The instantaneous force for hard spheres. -/
theorem force_hard {a : ℝ} (ha : 0 < a) (h : HardInputs a) : ForceLaw (.hardCore a) a :=
  (gasLaws_hard ha h).force

/-- The instantaneous force for a fixed bounded pair potential. -/
theorem force_soft {u : (Fin 3 → ℝ) → ℝ} {a : ℝ} (hu : IsGas a (.potential u))
    (h : SoftInputs u a) : ForceLaw (.potential u) a := (gasLaws_soft hu h).force

/-- The survival probability of the ground space for hard spheres. -/
theorem survival_hard {a : ℝ} (ha : 0 < a) (h : HardInputs a) : SurvivalLaw (.hardCore a) a :=
  (gasLaws_hard ha h).survival

/-- The survival probability of the ground space for a fixed bounded pair potential. -/
theorem survival_soft {u : (Fin 3 → ℝ) → ℝ} {a : ℝ} (hu : IsGas a (.potential u))
    (h : SoftInputs u a) : SurvivalLaw (.potential u) a := (gasLaws_soft hu h).survival

/-- Ground vectors exist for hard spheres in the gas limit. No cited input is needed. -/
theorem ground_exists_hard {a : ℝ} (ha : 0 < a) : GroundExists (.hardCore a) a :=
  groundExists_hard ha GroundInputs.hardGroundSpace

/-- Ground vectors exist for a fixed bounded pair potential in the gas limit. No cited input is needed. -/
theorem ground_exists_soft {u : (Fin 3 → ℝ) → ℝ} {a : ℝ} (hu : IsGas a (.potential u)) :
    GroundExists (.potential u) a := groundExists_soft hu GroundInputs.softGroundSpace

end LandauDrag
