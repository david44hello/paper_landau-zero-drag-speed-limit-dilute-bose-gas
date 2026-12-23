-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# The definitions

All definitions that the compared theorems use, in one file: wave functions of identical particles, the Bose gas on
the flat torus, the cited box estimates, the dynamics, the limiting free field and the statements of the theorems.
A few lemmas stand here because a definition needs them.

The comments give the meaning in the range where the theorems use a definition. Outside of it Lean fills in the value 0:
for an integral or a sum that does not converge, for the class `toL2` of a function that is not square integrable, for a
derivative that does not exist. The dynamics is meant for vectors in the closure of the form domain.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff ComplexConjugate InnerProductSpace BoundedContinuousFunction

namespace LandauDrag

/-! ## Wave functions of `m` identical particles. On symmetric functions `ann` and `cre` are the bosonic operators -/

section Fock

/-- The function `F` of a self-adjoint operator `T`, by the continuous functional calculus. -/
def opFun {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] (F : ℝ → ℝ)
    (T : G →L[ℂ] G) : G →L[ℂ] G := cfc F T

variable {X : Type*} [MeasurableSpace X]

/-- Square integrable functions of `m` points of `X`. -/
abbrev HN (μ : Measure X) (m : ℕ) : Type _ := Lp ℂ 2 (Measure.pi fun _ : Fin m => μ)

/-- The function `1_s F` as a vector of `L²`. -/
def cutFun {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (s : Set Y) (hs : MeasurableSet s) (F : Lp ℂ 2 ν) :
    Lp ℂ 2 ν := ((Lp.memLp F).indicator hs.nullMeasurableSet).toLp (s.indicator F)

/-- Multiplication by an indicator function is linear and does not increase the norm. -/
theorem cutFun_spec {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (s : Set Y) (hs : MeasurableSet s) :
    IsLinearMap ℂ (cutFun (ν := ν) s hs) ∧ ∀ F : Lp ℂ 2 ν, ‖cutFun s hs F‖ ≤ 1 * ‖F‖ := by
  refine ⟨⟨fun F G => ?_, fun c F => ?_⟩, fun F => ?_⟩
  · ext1
    filter_upwards [((Lp.memLp (F + G)).indicator hs.nullMeasurableSet).coeFn_toLp,
      Lp.coeFn_add F G,
      Lp.coeFn_add (((Lp.memLp F).indicator hs.nullMeasurableSet).toLp _)
        (((Lp.memLp G).indicator hs.nullMeasurableSet).toLp _),
      ((Lp.memLp F).indicator hs.nullMeasurableSet).coeFn_toLp,
      ((Lp.memLp G).indicator hs.nullMeasurableSet).coeFn_toLp]
      with x h1 h2 h3 h4 h5
    simp only [cutFun]
    rw [h1, h3, Pi.add_apply, h4, h5]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2,
        Pi.add_apply]
    · simp [hx]
  · ext1
    filter_upwards [((Lp.memLp (c • F)).indicator hs.nullMeasurableSet).coeFn_toLp,
      Lp.coeFn_smul c F,
      Lp.coeFn_smul c (((Lp.memLp F).indicator hs.nullMeasurableSet).toLp _),
      ((Lp.memLp F).indicator hs.nullMeasurableSet).coeFn_toLp] with x h1 h2 h3 h4
    simp only [cutFun]
    rw [h1, h3, Pi.smul_apply, h4]
    by_cases hx : x ∈ s
    · simp [hx, h2]
    · simp [hx]
  · rw [one_mul, cutFun, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) (eLpNorm_indicator_le _ hs.nullMeasurableSet)

/-- Multiplication by the indicator function of a measurable set `s`. -/
def cut {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (s : Set Y) (hs : MeasurableSet s) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := ((cutFun_spec s hs).1.mk' _).mkContinuous 1 (cutFun_spec s hs).2

variable (μ : Measure X) [SigmaFinite μ]

/-- Relabelling the particles by a permutation is measure preserving. -/
theorem measurePreserving_relabel (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun x : Fin m → X => fun i => x (σ i))
      (Measure.pi fun _ : Fin m => μ) (Measure.pi fun _ : Fin m => μ) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin m => μ) σ.symm
  convert h using 2 with x
  ext i
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin m => X) σ.symm x (σ i)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

/-- Relabelling of the particles. -/
def relabel (m : ℕ) (σ : Equiv.Perm (Fin m)) : HN μ m →L[ℂ] HN μ m :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Fin m → X => fun i => x (σ i))
    (measurePreserving_relabel μ m σ)).toContinuousLinearMap

/-- Symmetrisation, the average over all relabellings. -/
def symmetrize (m : ℕ) : HN μ m →L[ℂ] HN μ m := ((m.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin m), relabel μ m σ

/-- Forgetting the first particle respects null sets. -/
theorem tail_quasi (m : ℕ) :
    QuasiMeasurePreserving (Fin.tail : (Fin (m + 1) → X) → (Fin m → X))
      (Measure.pi fun _ : Fin (m + 1) => μ) (Measure.pi fun _ : Fin m => μ) := by
  have h := Measure.quasiMeasurePreserving_snd.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).quasiMeasurePreserving
  exact h

theorem tensor_memLp (m : ℕ) (f : Lp ℂ 2 μ) (F : HN μ m) :
    MemLp (fun x : Fin (m + 1) → X => f (x 0) * F (Fin.tail x)) 2
      (Measure.pi fun _ : Fin (m + 1) => μ) ∧
    eLpNorm (fun x : Fin (m + 1) → X => f (x 0) * F (Fin.tail x)) 2
      (Measure.pi fun _ : Fin (m + 1) => μ) =
      eLpNorm f 2 μ * eLpNorm F 2 (Measure.pi fun _ : Fin m => μ) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
  have hprod : AEStronglyMeasurable (fun z : X × (Fin m → X) => f z.1 * F z.2)
      (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
    (Lp.aestronglyMeasurable f).comp_fst.mul (Lp.aestronglyMeasurable F).comp_snd
  have hcomp : (fun x : Fin (m + 1) → X => f (x 0) * F (Fin.tail x)) =
      (fun z : X × (Fin m → X) => f z.1 * F z.2) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0) := rfl
  have hnorm : eLpNorm (fun z : X × (Fin m → X) => f z.1 * F z.2) 2
      (μ.prod (Measure.pi fun _ : Fin m => μ)) =
      eLpNorm f 2 μ * eLpNorm F 2 (Measure.pi fun _ : Fin m => μ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hprod,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable f),
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable F),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    rw [← lintegral_prod_mul]
    · refine lintegral_congr fun z => ?_
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    · exact (Lp.aestronglyMeasurable f).enorm.pow_const _
    · exact (Lp.aestronglyMeasurable F).enorm.pow_const _
  have hprod' : AEStronglyMeasurable (fun z : X × (Fin m → X) => f z.1 * F z.2)
      (Measure.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0)
        (Measure.pi fun _ : Fin (m + 1) => μ)) := by
    rw [hmp.map_eq]; exact hprod
  have hval : eLpNorm (fun x : Fin (m + 1) → X => f (x 0) * F (Fin.tail x)) 2
      (Measure.pi fun _ : Fin (m + 1) => μ) =
      eLpNorm f 2 μ * eLpNorm F 2 (Measure.pi fun _ : Fin m => μ) := by
    rw [hcomp, ← hnorm]
    exact eLpNorm_comp_measurePreserving hprod hmp
  refine ⟨?_, hval⟩
  rw [memLp_iff, hval]
  exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top f) (Lp.eLpNorm_lt_top F)

/-- The product `f(x₀) F(x₁, …, x_m)` as a vector of `L²`. -/
def tensorFun (m : ℕ) (f : Lp ℂ 2 μ) (F : HN μ m) : HN μ (m + 1) := (tensor_memLp μ m f F).1.toLp _

/-- The product with an orbital is linear in the other factor and bounded. -/
theorem tensorFun_spec (m : ℕ) (f : Lp ℂ 2 μ) :
    IsLinearMap ℂ (tensorFun μ m f) ∧ ∀ F : HN μ m, ‖tensorFun μ m f F‖ ≤ ‖f‖ * ‖F‖ := by
  refine ⟨⟨fun F G => ?_, fun c F => ?_⟩, fun F => ?_⟩
  · ext1
    filter_upwards [(tensor_memLp μ m f (F + G)).1.coeFn_toLp,
      QuasiMeasurePreserving.ae (tail_quasi μ m) (Lp.coeFn_add F G),
      Lp.coeFn_add ((tensor_memLp μ m f F).1.toLp _) ((tensor_memLp μ m f G).1.toLp _),
      (tensor_memLp μ m f F).1.coeFn_toLp, (tensor_memLp μ m f G).1.coeFn_toLp]
      with x h1 h2 h3 h4 h5
    simp only [tensorFun]
    rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, mul_add]
  · ext1
    filter_upwards [(tensor_memLp μ m f (c • F)).1.coeFn_toLp,
      QuasiMeasurePreserving.ae (tail_quasi μ m) (Lp.coeFn_smul c F),
      Lp.coeFn_smul c ((tensor_memLp μ m f F).1.toLp _),
      (tensor_memLp μ m f F).1.coeFn_toLp] with x h1 h2 h3 h4
    simp only [tensorFun]
    rw [h1, h3, Pi.smul_apply, h4, h2, Pi.smul_apply]
    simp only [smul_eq_mul]; ring
  · rw [tensorFun, Lp.norm_toLp, (tensor_memLp μ m f F).2, ENNReal.toReal_mul, Lp.norm_def, Lp.norm_def]

/-- The product `f ⊗ F` of an orbital with an `m`-particle function, as an operator in `F`. -/
def tensorWith (m : ℕ) (f : Lp ℂ 2 μ) : HN μ m →L[ℂ] HN μ (m + 1) :=
  ((tensorFun_spec μ m f).1.mk' _).mkContinuous ‖f‖ (tensorFun_spec μ m f).2

/-- Annihilation of a particle in the orbital `f`. -/
def ann (f : Lp ℂ 2 μ) (m : ℕ) : HN μ (m + 1) →L[ℂ] HN μ m :=
  ((Real.sqrt (m + 1) : ℝ) : ℂ) • ((tensorWith μ m f).adjoint ∘L symmetrize μ (m + 1))

/-- Creation of a particle in the orbital `f`. -/
def cre (f : Lp ℂ 2 μ) (m : ℕ) : HN μ m →L[ℂ] HN μ (m + 1) := (ann μ f m).adjoint

/-- The occupation number `a*(f) a(f)` on `m` particles. -/
def occ (f : Lp ℂ 2 μ) : (m : ℕ) → HN μ m →L[ℂ] HN μ m
  | 0 => 0
  | m + 1 => cre μ f m ∘L ann μ f m

end Fock

/-! ## The Bose gas on the flat torus: closed quadratic form and ground vectors -/

/-- The flat torus of side `L`. -/
abbrev Torus (L : ℝ) : Type := Fin 3 → AddCircle L

/-- The positions of `N` labelled particles. -/
abbrev Config (L : ℝ) (N : ℕ) : Type := Fin N → Torus L

/-- Euclidean length. -/
def eucl (x : Fin 3 → ℝ) : ℝ := √(∑ a, x a ^ 2)

variable {L : ℝ}

/-- Distance on the torus. -/
def torusDist (x y : Torus L) : ℝ := eucl fun a => ‖x a - y a‖

/-- The configuration on the torus given by `3N` real coordinates. -/
def wrap {N : ℕ} (y : Fin N → Fin 3 → ℝ) : Config L N := fun i a => (y i a : AddCircle L)

/-- The derivative in the coordinate `a` of particle `i`. -/
def pderiv {N : ℕ} (Φ : Config L N → ℂ) (i : Fin N) (a : Fin 3) (x : Config L N) : ℂ :=
  deriv (fun t : ℝ => Φ (x + Pi.single i (Pi.single a (t : AddCircle L)))) 0

/-- The representative in `[-1/2, L-1/2)` of a point of the circle. -/
def rep [Fact (0 < L)] (x : AddCircle L) : ℝ := (AddCircle.equivIco L (-(1 / 2)) x : ℝ)

/-- The periodised function `∑_z u(x + Lz)`. -/
def periodize [Fact (0 < L)] (u : (Fin 3 → ℝ) → ℝ) (x : Torus L) : ℝ :=
  ∑' z : Fin 3 → ℤ, u fun a => rep (x a) + L * z a

/-- The two kinds of pair interaction: a hard core with exclusion distance `r`, or a pair potential `u`. -/
inductive Interaction where
  | hardCore (r : ℝ)
  | potential (u : (Fin 3 → ℝ) → ℝ)

/-- The open set of allowed configurations. -/
def Interaction.allowed (N : ℕ) : Interaction → Set (Config L N)
  | .hardCore r => {x | ∀ i j, i ≠ j → r < torusDist (x i) (x j)}
  | .potential _ => Set.univ

/-- The potential energy of a configuration. The hard core has none on its allowed set. -/
def Interaction.energyAt [Fact (0 < L)] {N : ℕ} : Interaction → Config L N → ℝ
  | .hardCore _, _ => 0
  | .potential u, x => ∑ i, ∑ j ∈ Finset.Ioi i, periodize u (x i - x j)

/-- Trial functions: smooth symmetric functions with compact support in the allowed set. -/
structure IsTrial (I : Interaction) {N : ℕ} (Φ : Config L N → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ fun y : Fin N → Fin 3 → ℝ => Φ (wrap y)
  support : tsupport Φ ⊆ I.allowed N
  symmetric : ∀ (σ : Equiv.Perm (Fin N)) (x : Config L N), Φ (fun i => x (σ i)) = Φ x

/-- The components of a vector of the form domain: the function, its `3N` partial derivatives, and its product with the
square root of the potential energy. -/
inductive FormIndex (N : ℕ) where
  | value
  | grad (i : Fin N) (a : Fin 3)
  | pot
  deriving DecidableEq, Fintype

/-- The Hilbert space `L²` of `N` particles on the torus. -/
abbrev H [Fact (0 < L)] (N : ℕ) : Type := HN (volume : Measure (Torus L)) N

/-- The space that contains the graph `Φ ↦ (Φ, ∇Φ, √W Φ)`. -/
abbrev GraphSpace (L : ℝ) [Fact (0 < L)] (N : ℕ) : Type := PiLp 2 fun _ : FormIndex N => H (L := L) N

/-- The graph of a trial function. -/
def IsGraphOf [Fact (0 < L)] (I : Interaction) {N : ℕ} (Φ : Config L N → ℂ)
    (w : GraphSpace L N) : Prop :=
  (w .value : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume] Φ ∧
  (∀ i a, (w (.grad i a) : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume] pderiv Φ i a) ∧
  (w .pot : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
    fun x => (√(I.energyAt x) : ℂ) * Φ x

/-- The form domain, the closure of the trial functions in the form norm. -/
def formDomain (L : ℝ) [Fact (0 < L)] (I : Interaction) (N : ℕ) :
    Submodule ℂ (GraphSpace L N) :=
  (Submodule.span ℂ {w | ∃ Φ : Config L N → ℂ, IsTrial I Φ ∧ IsGraphOf I Φ w}).topologicalClosure

/-- The value of the quadratic form on the form domain, `∫ (∑ |∇_j Φ|² + W |Φ|²)` for `W ≥ 0`. -/
def formEnergy [Fact (0 < L)] {N : ℕ} (w : GraphSpace L N) : ℝ := (∑ i, ∑ a, ‖w (.grad i a)‖ ^ 2) + ‖w .pot‖ ^ 2

/-- A ground vector: a normalised function in the form domain with the least energy. -/
def IsGround [Fact (0 < L)] (I : Interaction) {N : ℕ} (Φ : H (L := L) N) : Prop :=
  ‖Φ‖ = 1 ∧ ∃ w ∈ formDomain L I N, w .value = Φ ∧
    ∀ w' ∈ formDomain L I N, ‖w' .value‖ = 1 → formEnergy w ≤ formEnergy w'

/-! ## Boxes, Neumann modes and the four sums of the box estimate

The torus of side `L = E k` is cut into `k³` boxes of side `E`, with all faces at `-1/2 + E ℤ`. All operators act on
functions of all `N` particles. Orbitals of a box vanish outside it, so the particles outside the box are left alone, and
the sum over the sectors "which particles are in the box" is contained in the norm of `L²`. -/

variable [Fact (0 < L)]

theorem measurable_rep : Measurable (rep : AddCircle L → ℝ) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco L (-(1 / 2))).measurable

/-- The cell with index `β` of the partition into cubes of side `l`, for an integer `L / l` and `β a < L / l`. -/
def cell (L : ℝ) [Fact (0 < L)] (l : ℝ) (β : Fin 3 → ℕ) : Set (Torus L) :=
  {x | ∀ a, -(1 / 2) + l * β a ≤ rep (x a) ∧ rep (x a) < -(1 / 2) + l * (β a + 1)}

theorem measurableSet_cell (l : ℝ) (β : Fin 3 → ℕ) : MeasurableSet (cell L l β) := by
  have h : cell L l β = ⋂ a, (fun x : Torus L => rep (x a)) ⁻¹'
      Set.Ico (-(1 / 2) + l * β a) (-(1 / 2) + l * (β a + 1)) := by
    ext x; simp [cell]
  rw [h]
  exact MeasurableSet.iInter fun a => (measurable_rep.comp (measurable_pi_apply a)) measurableSet_Ico

/-- The number of particles in the set `A`. -/
def countIn (A : Set (Torus L)) {N : ℕ} (x : Config L N) : ℕ := ∑ i, A.indicator (fun _ => 1) (x i)

theorem measurable_countIn {L : ℝ} {A : Set (Torus L)} (hA : MeasurableSet A) {N : ℕ} :
    Measurable (countIn A : Config L N → ℕ) :=
  Finset.measurable_sum _ fun i _ => (measurable_const.indicator hA).comp (measurable_pi_apply i)

/-- Restriction to the configurations for which the number of particles in the box `β` of side `E` lies in `S`. -/
def cutCount (E : ℕ) (β : Fin 3 → ℕ) (S : Set ℕ) (N : ℕ) : H (L := L) N →L[ℂ] H (L := L) N :=
  cut {x | countIn (cell L E β) x ∈ S}
    (measurable_countIn (measurableSet_cell (E : ℝ) β) (MeasurableSet.of_discrete (s := S)))

/-- The frequency `|p|` of the mode `p = π q / E`. -/
def freq (E : ℕ) (q : Fin 3 → ℕ) : ℝ := eucl fun a => Real.pi * q a / E

/-- The Neumann cosine `u_p`, `p = π q / E`, of the box `β`, extended by zero. -/
def cosine (E : ℕ) (β q : Fin 3 → ℕ) : Torus L → ℂ :=
  (cell L E β).indicator fun x =>
    ((√((E : ℝ) ^ 3))⁻¹ * ∏ a, (if q a = 0 then 1 else √2) *
      Real.cos (Real.pi * q a / E * (rep (x a) - (-(1 / 2) + E * β a))) : ℝ)

theorem measurable_cosine (E : ℕ) (β q : Fin 3 → ℕ) : Measurable (cosine (L := L) E β q) := by
  refine Measurable.indicator ?_ (measurableSet_cell _ _)
  refine Complex.measurable_ofReal.comp (measurable_const.mul ?_)
  refine Finset.measurable_prod _ fun a _ => measurable_const.mul ?_
  exact Real.measurable_cos.comp (measurable_const.mul
    ((measurable_rep.comp (measurable_pi_apply a)).sub measurable_const))

theorem cosine_bound (E : ℕ) (β q : Fin 3 → ℕ) (x : Torus L) :
    ‖cosine E β q x‖ ≤ (√((E : ℝ) ^ 3))⁻¹ * ∏ _a : Fin 3, √2 := by
  have hnn : 0 ≤ (√((E : ℝ) ^ 3))⁻¹ * ∏ _a : Fin 3, √2 := by positivity
  by_cases hx : x ∈ cell L E β
  · rw [cosine, Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√((E : ℝ) ^ 3))⁻¹), Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => ?_
    rw [abs_mul]
    have h1 : |if q a = 0 then (1 : ℝ) else √2| ≤ √2 := by
      split_ifs
      · rw [abs_one]; exact Real.one_le_sqrt.2 one_le_two
      · rw [abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc _ ≤ √2 * 1 := mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (Real.sqrt_nonneg 2)
      _ = √2 := mul_one _
  · rw [cosine, Set.indicator_of_notMem hx, norm_zero]; exact hnn

/-- The Neumann cosines are square integrable. -/
theorem cosine_memLp (E : ℕ) (β q : Fin 3 → ℕ) :
    MemLp (cosine (L := L) E β q) 2 (volume : Measure (Torus L)) :=
  MemLp.of_bound (measurable_cosine E β q).aestronglyMeasurable _
    (Filter.Eventually.of_forall (cosine_bound E β q))

/-- The Neumann cosine as a vector of `L²`. -/
def mode (E : ℕ) (β q : Fin 3 → ℕ) : Lp ℂ 2 (volume : Measure (Torus L)) := (cosine_memLp E β q).toLp (cosine E β q)

/-- The low band `0 < |p| ≤ J / E`. -/
def lowBand (E : ℕ) (J : ℝ) : Finset (Fin 3 → ℕ) :=
  open Classical in
  (Fintype.piFinset fun _ => Finset.range (⌈J⌉₊ + 1)).filter fun q => q ≠ 0 ∧ freq E q ≤ J / E

/-- The number `n_L` of particles in the low band of the box `β`. -/
def nLow (E : ℕ) (J : ℝ) (β : Fin 3 → ℕ) (N : ℕ) : H (L := L) N →L[ℂ] H (L := L) N :=
  ∑ q ∈ lowBand E J, occ volume (mode E β q) N

/-- The middle range `D v / 2 ≤ n ≤ 6 D v` of the number of particles in a box, `v = E³`. -/
def middle (D : ℝ) (E : ℕ) : Set ℕ := {n | D * E ^ 3 / 2 ≤ n ∧ (n : ℝ) ≤ 6 * D * E ^ 3}

/-- The piece `F(n_L)² 1[n ∈ S] Φ` of `Φ` for the cutoff function `F`. With `F = f` this is the low piece and with `F =
h` the high piece. -/
def piece (F : ℝ → ℝ) (E : ℕ) (J : ℝ) (β : Fin 3 → ℕ) (S : Set ℕ) {N : ℕ} (Φ : H (L := L) N) :
    H (L := L) N := opFun (fun t => F t ^ 2) (nLow E J β N) (cutCount E β S N Φ)

/-- The function `s² / (1 + |s|)`. -/
def hh (s : ℝ) : ℝ := s ^ 2 / (1 + |s|)

/-- The expectation of a nonnegative function `w` of the number of particles in `A`. -/
def countMean (A : Set (Torus L)) (w : ℕ → ℝ) {N : ℕ} (Φ : H (L := L) N) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (w (countIn A x)) * ‖Φ x‖ₑ ^ 2 ∂Measure.pi fun _ : Fin N => volume

/-- The expectation of the occupation number `a*(u) a(u)`, which is `‖a(u) Φ‖²`. -/
def occMean (u : Lp ℂ 2 (volume : Measure (Torus L))) : {N : ℕ} → H (L := L) N → ℝ≥0∞
  | 0, _ => 0
  | m + 1, Φ => ‖ann volume u m Φ‖ₑ ^ 2

/-- Families with one function for every particle number. -/
abbrev Family (L : ℝ) [Fact (0 < L)] : Type := ∀ m : ℕ, H (L := L) m

/-- Annihilation on families. -/
def annF (u : Lp ℂ 2 (volume : Measure (Torus L))) (Ψ : Family L) : Family L := fun m => ann volume u m (Ψ (m + 1))

/-- Creation on families. -/
def creF (u : Lp ℂ 2 (volume : Measure (Torus L))) (Ψ : Family L) : Family L
  | 0 => 0
  | m + 1 => cre volume u m (Ψ m)

/-- The squared norm of a family. -/
def normSqF (Ψ : Family L) : ℝ≥0∞ := ∑' m, ‖Ψ m‖ₑ ^ 2

/-- On symmetric functions the projection onto those without a particle in the normalised orbital `u`. -/
def vacProj (u : Lp ℂ 2 (volume : Measure (Torus L))) : (m : ℕ) → H (L := L) m →L[ℂ] H (L := L) m
  | 0 => ContinuousLinearMap.id ℂ _
  | m + 1 => (LinearMap.ker (ann volume u m).toLinearMap).starProjection

/-- The coherent projection `⟨z|Ψ⟩` in the orbital `u` of an `N`-particle function. Here `|z⟩ = e^{-|z|²/2} ∑ z^j |j⟩ /
√(j!)` and `⟨j| = ⟨0| a(u)^j / √(j!)`. -/
def coherent (u : Lp ℂ 2 (volume : Measure (Torus L))) (z : ℂ) {N : ℕ} (Ψ : H (L := L) N) :
    Family L :=
  fun m => (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) • ∑ j ∈ Finset.range (N + 1),
    (conj z ^ j / (j.factorial : ℂ)) • vacProj u m ((annF u)^[j] (Pi.single N Ψ) m)

/-- The Fourier transform of a real even function `g` at the frequency `p = π q / E`. -/
def cosTransform (g : (Fin 3 → ℝ) → ℝ) (E : ℕ) (q : Fin 3 → ℕ) : ℝ :=
  ∫ x : Fin 3 → ℝ, g x * Real.cos (∑ a, Real.pi * q a / E * x a)

/-- The quasiparticle energy `√(τ² + 2 t τ)`, for `τ > 0` and `τ + 2 t > 0`. -/
def quasiEnergy (τ t : ℝ) : ℝ := √(τ ^ 2 + 2 * t * τ)

/-- The coefficient `β = (τ + t - √(τ² + 2 t τ)) / t`, zero for `t = 0`. -/
def bogCoeff (τ t : ℝ) : ℝ := (τ + t - quasiEnergy τ t) / t

/-- The quasiparticle annihilator `(a(u) + ζ² β a*(u)) / √(1 - β²)`, with `ζ = z / |z|` and `ζ = 1` at `z = 0`. This is
the operator of [Hard, (3.26)]. The operator `b_p` of the paper is this one times the phase `conj ζ`, so the norms in
(2.5) are the same. -/
def quasiAnn (u : Lp ℂ 2 (volume : Measure (Torus L))) (τ t : ℝ) (z : ℂ) (Ψ : Family L) :
    Family L :=
  ((√(1 - bogCoeff τ t ^ 2))⁻¹ : ℂ) •
    (annF u Ψ + ((if z = 0 then 1 else z / (‖z‖ : ℂ)) ^ 2 * (bogCoeff τ t : ℂ)) • creF u Ψ)

/-- The data chosen in the box estimate: the ratio `J` between the bands, the cutoff level `M`, the two cutoff functions
`f` and `h`, and the scattering weight `g`. -/
structure BoxChoice where
  J : ℝ
  M : ℕ
  f : ℝ → ℝ
  h : ℝ → ℝ
  g : (Fin 3 → ℝ) → ℝ

/-- What the sources say about the choice. `r` is the range of the interaction, `a` its scattering length, `c` and `C`
are the constants of comparison. Here `g` is any integrable, nonnegative and radial weight with this range and nearly
the mass `8 π a`. The sources take it from the scattering solution, which lies between `0` and `1`, see [Soft, Section
3.4]. Only `SoftBoxEstimate` fixes it, `g = v φ`. -/
structure BoxChoice.Admissible (X : BoxChoice) (c C D : ℝ) (E : ℕ) (r a : ℝ) : Prop where
  J_lower : c * (E : ℝ) ^ 100 ≤ X.J
  J_upper : X.J ≤ C * (E : ℝ) ^ 100
  M_pos : 0 < X.M
  M_lower : c * (D * E ^ 3 / (E : ℝ) ^ 400) ≤ X.M
  M_upper : (X.M : ℝ) ≤ C * (D * E ^ 3 / (E : ℝ) ^ 400)
  squares : ∀ t, X.f t ^ 2 + X.h t ^ 2 = 1
  f_one : ∀ t ≤ (X.M : ℝ) / 8, X.f t = 1
  f_zero : ∀ t ≥ (X.M : ℝ) / 4, X.f t = 0
  f_lip : ∀ s t, |X.f s - X.f t| ≤ C / X.M * |s - t|
  h_lip : ∀ s t, |X.h s - X.h t| ≤ C / X.M * |s - t|
  g_integrable : Integrable X.g
  g_nonneg : ∀ x, 0 ≤ X.g x
  g_radial : ∀ x y, eucl x = eucl y → X.g x = X.g y
  g_support : ∀ x, r < eucl x → X.g x = 0
  g_mass : |(∫ x, X.g x) - 8 * Real.pi * a| ≤ C * a / (D * E)

/-- The first sum: the count penalty of the boxes on the original vector. -/
def sumCounts (D : ℝ) (E k : ℕ) {N : ℕ} (Φ : H (L := L) N) : ℝ≥0∞ :=
  ∑ β : Fin 3 → Fin k, countMean (cell L E fun a => β a)
    (fun n => D * E ^ 3 * hh (n / (D * E ^ 3) - 1)) Φ

/-- The second sum: kinetic energy, cut off at one, and count penalty of the unit cells on the high pieces. -/
def sumHigh (X : BoxChoice) (D : ℝ) (E k : ℕ) {N : ℕ} (Φ : H (L := L) N) : ℝ≥0∞ :=
  ∑ β : Fin 3 → Fin k,
    ((∑' q : {q : Fin 3 → ℕ // q ≠ 0}, ENNReal.ofReal (min (freq E q ^ 2) 1) *
        occMean (mode E (fun a => β a) q) (piece X.h E X.J (fun a => β a) (middle D E) Φ)) +
      ∑ δ : Fin 3 → Fin E, countMean (cell L 1 fun a => E * β a + δ a)
        (fun n => D * hh (n / D - 1)) (piece X.h E X.J (fun a => β a) (middle D E) Φ))

/-- The expectation of `n_+ + J n_H` in the box `β`. -/
def excitations (J : ℝ) (E : ℕ) (β : Fin 3 → ℕ) {N : ℕ} (Φ : H (L := L) N) : ℝ≥0∞ :=
  (∑' q : {q : Fin 3 → ℕ // q ≠ 0}, occMean (mode E β q) Φ) +
    ENNReal.ofReal J * ∑' q : {q : Fin 3 → ℕ // q ≠ 0 ∧ J / E < freq E q}, occMean (mode E β q) Φ

/-- The third sum, first part: `E⁻² (n_+ + J n_H)` on the low pieces. -/
def sumNumber (X : BoxChoice) (D : ℝ) (E k : ℕ) {N : ℕ} (Φ : H (L := L) N) : ℝ≥0∞ :=
  ∑ β : Fin 3 → Fin k, ENNReal.ofReal (((E : ℝ) ^ 2)⁻¹) *
    excitations X.J E (fun a => β a) (piece X.f E X.J (fun a => β a) (middle D E) Φ)

/-- The third sum, second part: the quasiparticle energy on the low pieces. The number `n` of particles in the box is
fixed first, since the domain `|z|² ≤ 2 n` depends on it. -/
def sumQuasi (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (D : ℝ) (E k : ℕ) {N : ℕ}
    (Φ : H (L := L) N) : ℝ≥0∞ :=
  ∑ β : Fin 3 → Fin k, ∑' n : middle D E,
    ∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * (n : ℕ)}, ENNReal.ofReal Real.pi⁻¹ *
      ∑' q : {q : Fin 3 → ℕ // q ≠ 0},
        ENNReal.ofReal (quasiEnergy (τ q) (‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q) /
          (if freq E q ≤ X.J / E then 1 else X.J)) *
        normSqF (quasiAnn (mode E (fun a => β a) q) (τ q)
          (‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q) z
          (coherent (mode E (fun a => β a) 0) z
            (piece X.f E X.J (fun a => β a) {(n : ℕ)} Φ)))

/-- The fourth sum: the weight of the sectors outside the middle range. -/
def sumOuter (D : ℝ) (E k : ℕ) {N : ℕ} (Φ : H (L := L) N) : ℝ≥0∞ :=
  ∑ β : Fin 3 → Fin k, countMean (cell L E fun a => β a) (fun n => n + D * E ^ 3)
    (cutCount E (fun a => β a) (middle D E)ᶜ N Φ)

/-- The conclusion of the box estimate: each sum is at most `C V E^{-1/5}`. -/
def BoxBounds (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (C D : ℝ) (E k : ℕ) {N : ℕ}
    (Φ : H (L := L) N) : Prop :=
  sumCounts D E k Φ ≤ ENNReal.ofReal (C * L ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) ∧
  sumHigh X D E k Φ ≤ ENNReal.ofReal (C * L ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) ∧
  sumNumber X D E k Φ ≤ ENNReal.ofReal (C * L ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) ∧
  sumQuasi X τ D E k Φ ≤ ENNReal.ofReal (C * L ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) ∧
  sumOuter D E k Φ ≤ ENNReal.ofReal (C * L ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ))

/-! ## The cited box estimates

[Hard] is *Quantum depletion and momentum distribution in the dilute hard-sphere Bose gas*, [Soft] is *Quantum depletion
for fixed bounded repulsive potentials* (both October 5, 2026). The inputs are propositions about ground vectors and never
axioms: a theorem that uses one carries it as a hypothesis. The sources take the volume to infinity at a fixed limiting
density first. This is `∃ δ > 0, ∃ K₀` below, after the limiting density. All constants are chosen before it. -/

/-- The corrected kinetic energy of the mode `q` in [Hard, (3.25)]: `p² - π/(2E²) - (J/E²) 1[|p| > J/E]`. -/
def tauHard (J : ℝ) (E : ℕ) (q : Fin 3 → ℕ) : ℝ :=
  freq E q ^ 2 - Real.pi / (2 * E ^ 2) - (if freq E q ≤ J / E then 0 else J / E ^ 2)

/-- The corrected kinetic energy of the mode `q` in [Soft, Section 3.4]: `p² - (1 + J 1[p high]) / E²`. -/
def tauSoft (J : ℝ) (E : ℕ) (q : Fin 3 → ℕ) : ℝ := freq E q ^ 2 - (1 + if freq E q ≤ J / E then 0 else J) / E ^ 2

/-- The nested integer length `B = R ⌈b_u D^u / R⌉` with `R = ⌈b_w D^w⌉`. -/
def nestedLength (bu bw D u w : ℝ) : ℕ := ⌈bw * D ^ w⌉₊ * ⌈bu * D ^ u / ⌈bw * D ^ w⌉₊⌉₊

/-- **[Hard, Lemma 4.2]** for the larger box scale and unit cells. For every sufficiently large `α₀` there are
arbitrarily small exponents `u`, and `w < u / 10000`, with constants such that the following holds. Let the limiting
density `D₀` be large and the limiting value `α₁` of density times exclusion distance lie in `[α₀/2, 2α₀]`. Then for all
large tori whose side is a multiple of the box length, and all particle numbers and exclusion distances close to these
limits, with the actual product `D r` in the same interval, there are a band ratio, a cutoff level, cutoff functions and
a scattering weight as in the source, such that the four sums are at most `C V B^{-1/5}` for every ground vector. -/
def HardBoxEstimate : Prop :=
  ∃ αmin : ℝ, 0 < αmin ∧ ∀ α₀ ≥ αmin, ∀ umax > 0, ∃ u w : ℝ, 0 < w ∧ w < u / 10000 ∧ u < umax ∧
    ∃ c C Dmin : ℝ, 0 < c ∧ 0 < C ∧ 0 < Dmin ∧
      ∀ D₀ ≥ Dmin, ∀ α₁ ∈ Set.Icc (α₀ / 2) (2 * α₀), ∃ δ > 0, ∃ K₀ : ℕ, ∀ k N : ℕ, ∀ r : ℝ,
        let E := nestedLength (α₀ ^ (-(1 + 3 * u) / 2)) (α₀ ^ (-(1 + 3 * w) / 2)) D₀ u w
        ∀ (_ : Fact (0 < ((E * k : ℕ) : ℝ))),
          let D : ℝ := N / ((E * k : ℕ) : ℝ) ^ 3
          K₀ ≤ E * k → |D - D₀| < δ → |D * r - α₁| < δ →
          D * r ∈ Set.Icc (α₀ / 2) (2 * α₀) →
            ∃ X : BoxChoice, X.Admissible c C D E r r ∧
              ∀ Φ : H (L := ((E * k : ℕ) : ℝ)) N, IsGround (.hardCore r) Φ →
                BoxBounds X (tauHard X.J E) C D E k Φ

/-- The scattering length `a` of a bounded pair potential `v` of finite range: there is a bounded solution `φ` of the
zero-energy equation `(-Δ + v/2) φ = 0` with `φ → 1`, written as the integral equation `φ(x) = 1 - (1/8π) ∫ v(y) φ(y) /
|x - y| dy`, and `8 π a = ∫ v φ`. Outside the range of a radial `v` this solution is `1 - a / |x|`. -/
def IsScattering (v φ : (Fin 3 → ℝ) → ℝ) (a : ℝ) : Prop :=
  Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
    (∀ x, φ x = 1 - (8 * Real.pi)⁻¹ * ∫ y, v y * φ y / eucl (x - y)) ∧
    8 * Real.pi * a = ∫ y, v y * φ y

/-- The pair potentials of the paper: bounded, measurable, radial, nonnegative, of finite range and not almost
everywhere equal to zero. -/
structure IsPairPotential (v : (Fin 3 → ℝ) → ℝ) : Prop where
  measurable : Measurable v
  bounded : ∃ b, ∀ x, v x ≤ b
  nonneg : ∀ x, 0 ≤ v x
  radial : ∀ x y, eucl x = eucl y → v x = v y
  range : ∃ R, ∀ x, R < eucl x → v x = 0
  nonzero : ¬ v =ᵐ[volume] 0

/-- The scaled potential `σ² v(σ ·)`. -/
def scaled (v : (Fin 3 → ℝ) → ℝ) (σ : ℝ) (x : Fin 3 → ℝ) : ℝ := σ ^ 2 * v (σ • x)

/-- **[Soft, Lemma 3.4]** for the larger box scale and unit cells. Let `v` be a pair potential with scattering solution
`φ` and scattering length `a`. For every large constant `B₀` there are arbitrarily small exponents such that the four
sums are at most `C V B^{-1/5}`, for the ground vectors of the potential `σ² v(σ ·)`, once the density `ρ` is small and
the torus is large. As in the source the side `E k` of the scaled torus is the multiple of the box length `E` nearest to
`L / σ₀`, where `σ₀ = B₀ ρ^{-1/2}` and `L = E k σ` is the physical side. In terms of the length unit `σ` this says `k
|σ/σ₀ - 1| ≤ 1/2`. The scattering weight is `g(x) = σ² v(σx) φ(σx)` itself. -/
def SoftBoxEstimate : Prop :=
  ∀ (v φ : (Fin 3 → ℝ) → ℝ) (a : ℝ), IsPairPotential v → IsScattering v φ a →
  ∃ Bmin : ℝ, 0 < Bmin ∧ ∀ B₀ ≥ Bmin, ∀ umax > 0, ∃ u w : ℝ, 0 < w ∧ w < u / 10000 ∧ u < umax ∧
    ∃ c C ρmax rng : ℝ, 0 < c ∧ 0 < C ∧ 0 < ρmax ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρmax → ∃ δ > 0, ∃ K₀ : ℕ, ∀ k N : ℕ, ∀ σ : ℝ,
        let E := nestedLength 1 1 (B₀ ^ 3 * ρ ^ (-(1 / 2) : ℝ)) u w
        ∀ (_ : Fact (0 < ((E * k : ℕ) : ℝ))),
          let D : ℝ := N / ((E * k : ℕ) : ℝ) ^ 3
          K₀ ≤ E * k → 0 < σ → k * |σ / (B₀ * ρ ^ (-(1 / 2) : ℝ)) - 1| ≤ 1 / 2 →
          |D - B₀ ^ 3 * ρ ^ (-(1 / 2) : ℝ)| < δ →
            ∃ X : BoxChoice, X.Admissible c C D E (rng / σ) (a / σ) ∧
              (∀ x, X.g x = scaled v σ x * φ (σ • x)) ∧
              ∀ Φ : H (L := ((E * k : ℕ) : ℝ)) N, IsGround (.potential (scaled v σ)) Φ →
                BoxBounds X (tauSoft X.J E) C D E k Φ

/-! ## Hamiltonian, total momentum, density field and driven state at fixed volume

The Hamiltonian is given by its resolvent `(1 + H_abs)⁻¹ = J J*`, with the embedding `J` of the form domain into `L²`. -/

/-- The class in `L²` of a function, and zero if the function is not square integrable. -/
def toL2 {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (g : Y → ℂ) : Lp ℂ 2 ν :=
  open Classical in if h : MemLp g 2 ν then h.toLp g else 0

variable {N : ℕ}

/-- Multiplication of a wave function by a function of the configuration. -/
def mulVec (g : Config L N → ℂ) (Ψ : H (L := L) N) : H (L := L) N :=
  toL2 (Measure.pi fun _ : Fin N => volume) fun x => g x * Ψ x

/-! ### The Hamiltonian -/

instance completeSpace_formDomain (I : Interaction) : CompleteSpace (formDomain L I N) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The embedding of the form domain into `L²`. -/
def embed (L : ℝ) [Fact (0 < L)] (I : Interaction) (N : ℕ) :
    formDomain L I N →L[ℂ] H (L := L) N :=
  (PiLp.proj 2 (fun _ : FormIndex N => H (L := L) N) .value).comp (formDomain L I N).subtypeL

/-- The resolvent `(1 + H_abs)⁻¹` of the Hamiltonian `H_abs` of the closed form, on the closure of the form domain in
`L²`. On the orthogonal complement of this closure it is zero. -/
def resolvent (L : ℝ) [Fact (0 < L)] (I : Interaction) (N : ℕ) : H (L := L) N →L[ℂ] H (L := L) N :=
  embed L I N ∘L (embed L I N).adjoint

/-- The ground energy. If the form domain is zero, there is no ground vector, and this value is 0. -/
def groundEnergy (L : ℝ) [Fact (0 < L)] (I : Interaction) (N : ℕ) : ℝ :=
  sInf {s | ∃ w ∈ formDomain L I N, ‖w .value‖ = 1 ∧ formEnergy w = s}

/-- The eigenspace of `H = H_abs - E₀` for the energy `e ≥ 0`. -/
def energySpace (L : ℝ) [Fact (0 < L)] (I : Interaction) (N : ℕ) (e : NNReal) :
    Submodule ℂ (H (L := L) N) :=
  LinearMap.ker ((resolvent L I N).toLinearMap -
    (((1 + groundEnergy L I N + e)⁻¹ : ℝ) : ℂ) • LinearMap.id)

theorem isClosed_energySpace (I : Interaction) (e : NNReal) :
    IsClosed (energySpace L I N e : Set (H (L := L) N)) := by
  have : (energySpace L I N e : Set (H (L := L) N)) =
      {Ψ | resolvent L I N Ψ - (((1 + groundEnergy L I N + e)⁻¹ : ℝ) : ℂ) • Ψ = 0} := rfl
  rw [this]
  exact isClosed_eq (by fun_prop) continuous_const

instance completeSpace_energySpace (I : Interaction) (e : NNReal) :
    CompleteSpace (energySpace L I N e) :=
  (isClosed_energySpace I e).completeSpace_coe

/-- The evolution `e^{-itH}`, by the expansion in eigenspaces of `H`. -/
def evolve (I : Interaction) (t : ℝ) (Ψ : H (L := L) N) : H (L := L) N :=
  ∑' e : NNReal, Complex.exp (-(t * e : ℝ) * Complex.I) • (energySpace L I N e).starProjection Ψ

/-! ### Total momentum -/

/-- Simultaneous translation of all particles, `(T Ψ)(x) = Ψ(x + y)`. -/
def translate (y : Torus L) : H (L := L) N →ₗᵢ[ℂ] H (L := L) N :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Config L N => x + fun _ => y)
    (haveI : (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))).IsAddRightInvariant :=
      Measure.pi.isAddRightInvariant _
    measurePreserving_add_right _ _)

/-- The vector with coordinates `y` as a point of the torus. -/
def toTorus (y : Fin 3 → ℝ) : Torus L := fun a => (y a : AddCircle L)

/-- The momentum `2π n / L`. -/
def momentum (L : ℝ) (n : Fin 3 → ℤ) : Fin 3 → ℝ := fun a => 2 * Real.pi * n a / L

/-- The eigenspace of the total momentum for the value `2π n / L`: the functions with `Ψ(x + y) = e^{i k · y} Ψ(x)`. -/
def momentumSpace (L : ℝ) [Fact (0 < L)] (N : ℕ) (n : Fin 3 → ℤ) : Submodule ℂ (H (L := L) N) :=
  ⨅ y : Fin 3 → ℝ, LinearMap.ker ((translate (toTorus y) : H (L := L) N →ₗᵢ[ℂ] _).toLinearMap -
    Complex.exp ((∑ a, momentum L n a * y a : ℝ) * Complex.I) • LinearMap.id)

theorem isClosed_momentumSpace (n : Fin 3 → ℤ) :
    IsClosed (momentumSpace L N n : Set (H (L := L) N)) := by
  rw [momentumSpace, Submodule.coe_iInf]
  refine isClosed_iInter fun y => ?_
  have : (LinearMap.ker ((translate (toTorus y) : H (L := L) N →ₗᵢ[ℂ] _).toLinearMap -
      Complex.exp ((∑ a, momentum L n a * y a : ℝ) * Complex.I) • LinearMap.id) :
      Set (H (L := L) N)) = {Ψ | translate (toTorus y) Ψ -
        Complex.exp ((∑ a, momentum L n a * y a : ℝ) * Complex.I) • Ψ = 0} := rfl
  rw [this]
  exact isClosed_eq (((translate (toTorus y)).continuous).sub (continuous_const_smul _))
    continuous_const

instance completeSpace_joint (I : Interaction) (e : NNReal) (n : Fin 3 → ℤ) :
    CompleteSpace (energySpace L I N e ⊓ momentumSpace L N n : Submodule ℂ (H (L := L) N)) :=
  ((isClosed_energySpace I e).inter (isClosed_momentumSpace n)).completeSpace_coe

/-- The joint law of `(H, P_tot)` in the vector `Ψ`: the point masses `‖Π Ψ‖²` at `(e, k)`, with `Π` the projection onto
the joint eigenspace. -/
def jointLaw (I : Interaction) (Ψ : H (L := L) N) : Measure (ℝ × (Fin 3 → ℝ)) :=
  Measure.sum fun p : NNReal × (Fin 3 → ℤ) =>
    ‖(energySpace L I N p.1 ⊓ momentumSpace L N p.2).starProjection Ψ‖ₑ ^ 2 •
      Measure.dirac ((p.1 : ℝ), momentum L p.2)

/-! ### The density field and the driven state -/

/-- The centred density field `X(f) = D^{-1/2} (∑_j f(x_j) - D ∫ f)`, with `f` periodised. -/
def field (D : ℝ) (f : (Fin 3 → ℝ) → ℝ) (x : Config L N) : ℝ := (√D)⁻¹ * (∑ j, periodize f (x j) - D * ∫ y, f y)

/-- The multiplication operator `X(f)`. -/
def fieldOp (D : ℝ) (f : (Fin 3 → ℝ) → ℝ) (Ψ : H (L := L) N) : H (L := L) N := mulVec (fun x => (field D f x : ℂ)) Ψ

/-- The Weyl operator `W(f) = e^{i X(f)}`. -/
def weyl (D : ℝ) (f : (Fin 3 → ℝ) → ℝ) (Ψ : H (L := L) N) : H (L := L) N :=
  mulVec (fun x => Complex.exp (field D f x * Complex.I)) Ψ

/-- `F` solves `i ∂_t F = (H + X(f_t)) F` on `[0, T]` with `F(0) = Ψ`, in integrated form `F(t) = e^{-itH} Ψ - i ∫_0^t
e^{-i(t-s)H} X(f_s) F(s) ds`. -/
def IsDriven (I : Interaction) (D : ℝ) (f : ℝ → (Fin 3 → ℝ) → ℝ) (T : ℝ) (Ψ : H (L := L) N)
    (F : ℝ → H (L := L) N) : Prop :=
  ContinuousOn F (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
    F t = evolve I t Ψ - Complex.I • ∫ s in (0 : ℝ)..t, evolve I (t - s) (fieldOp D (f s) (F s))

/-! ## The limiting free field, with the one-particle space `L²(ℝ³, dk/(2π)³)` -/

/-- Momentum space. -/
abbrev Mom : Type := Fin 3 → ℝ

/-- The measure `dk / (2π)³`. -/
def dbar : Measure Mom := (Real.toNNReal ((2 * Real.pi) ^ 3)⁻¹) • volume

instance sigmaFinite_dbar : SigmaFinite dbar := SMul.sigmaFinite _

/-- The speed of sound `c = 4 √π` in the units of the paper. -/
def soundSpeed : ℝ := 4 * √Real.pi

/-- The dispersion `E(k) = |k| √(|k|² + c²)`. -/
def disp (k : Mom) : ℝ := eucl k * √(eucl k ^ 2 + soundSpeed ^ 2)

/-- The structure factor `S(k) = |k|² / E(k)`, zero at the origin. -/
def struct (k : Mom) : ℝ := eucl k ^ 2 / disp k

/-- The Fourier transform `∫ e^{-ik·x} f(x) dx`. -/
def fourier (f : (Fin 3 → ℝ) → ℝ) (k : Mom) : ℂ := ∫ x, Complex.exp (-(∑ a, k a * x a : ℝ) * Complex.I) * f x

/-- The one-particle vector `u_f = √S f̂`. -/
def oneParticle (f : (Fin 3 → ℝ) → ℝ) : Lp ℂ 2 dbar := toL2 dbar fun k => (√(struct k) : ℂ) * fourier f k

/-- Families with one function of `m` momenta for every `m`. Fock space consists of those with symmetric functions and
finite `fockNormSq`. -/
abbrev FockFamily : Type := ∀ m : ℕ, HN dbar m

/-- The squared Fock norm. -/
def fockNormSq (Ψ : FockFamily) : ℝ≥0∞ := ∑' m, ‖Ψ m‖ₑ ^ 2

/-- The vacuum. -/
def vacuum : FockFamily := Pi.single 0 (toL2 _ fun _ => 1)

/-- The vacuum expectation `⟨Ω_G, Ψ⟩`. -/
def vacuumPart (Ψ : FockFamily) : ℂ := inner ℂ (vacuum 0) (Ψ 0)

/-- The field `X_G(u) = a*(u) + a(u)`. -/
def freeField (u : Lp ℂ 2 dbar) (Ψ : FockFamily) : FockFamily
  | 0 => ann dbar u 0 (Ψ 1)
  | m + 1 => cre dbar u m (Ψ m) + ann dbar u (m + 1) (Ψ (m + 2))

/-- The field exponential `W_G(u) = e^{i X_G(u)}`, as the power series in every sector. -/
def freeWeyl (u : Lp ℂ 2 dbar) (Ψ : FockFamily) : FockFamily :=
  fun m => ∑' n : ℕ, (Complex.I ^ n / (n.factorial : ℂ)) • ((freeField u)^[n] Ψ) m

/-- The free evolution `e^{-itH_G}`, `H_G = dΓ(E)`. -/
def freeEvolve (t : ℝ) (Ψ : FockFamily) : FockFamily :=
  fun m => toL2 _ fun k => Complex.exp (-(t * ∑ j, disp (k j) : ℝ) * Complex.I) * Ψ m k

/-- The normalised coherent state `e^{-‖z‖²/2} ⊕_m z^{⊗m} / √(m!)`. -/
def coherentState (z : Lp ℂ 2 dbar) : FockFamily :=
  fun m => ((Real.exp (-‖z‖ ^ 2 / 2) / √(m.factorial) : ℝ) : ℂ) • toL2 _ fun k => ∏ j, z (k j)

/-- The amplitude `z_T(k) = -i ∫_0^T e^{-i(T-t)E(k)} √S(k) f̂_t(k) dt` of the driven state. -/
def amplitude (f : ℝ → (Fin 3 → ℝ) → ℝ) (T : ℝ) : Lp ℂ 2 dbar :=
  toL2 dbar fun k => -Complex.I * ∫ t in (0 : ℝ)..T,
    Complex.exp (-((T - t) * disp k : ℝ) * Complex.I) * ((√(struct k) : ℂ) * fourier (f t) k)

/-- The intensity `dλ_T(k) = S(k) |∫_0^T e^{itE(k)} f̂_t(k) dt|² dk/(2π)³` of (1.1). -/
def intensity (f : ℝ → (Fin 3 → ℝ) → ℝ) (T : ℝ) : Measure Mom :=
  dbar.withDensity fun k => ENNReal.ofReal (struct k *
    ‖∫ t in (0 : ℝ)..T, Complex.exp ((t * disp k : ℝ) * Complex.I) * fourier (f t) k‖ ^ 2)

/-- The pair `(E(k), k)`. -/
def energyMomentum (k : Mom) : ℝ × Mom := (disp k, k)

/-- The `n`-fold convolution power of a measure. -/
def convPow (ν : Measure (ℝ × Mom)) : ℕ → Measure (ℝ × Mom)
  | 0 => Measure.dirac 0
  | n + 1 => (convPow ν n).conv ν

/-- The law of the sum of the points of a Poisson process with finite intensity `ν`: `e^{-ν(1)} ∑_n ν^{*n} / n!`. -/
def poissonSum (ν : Measure (ℝ × Mom)) : Measure (ℝ × Mom) :=
  ENNReal.ofReal (Real.exp (-(ν Set.univ).toReal)) •
    Measure.sum fun n : ℕ => ((n.factorial : ℝ≥0∞))⁻¹ • convPow ν n

/-! ## The statements of the theorems

`N` particles on the torus of side `L`, with a hard core of exclusion distance `a` or a fixed pair potential with
scattering length `a`. With `ρ = N / L³` the healing length is `ℓ = (ρ a)^{-1/2}`. All operators are those of the
rescaled gas, on the torus of side `L / ℓ` with density `D = ρ ℓ³`. -/

/-- The interactions of the paper, with their scattering length `a`. -/
def IsGas (a : ℝ) : Interaction → Prop
  | .hardCore r => 0 < a ∧ r = a
  | .potential u => IsPairPotential u ∧ ∃ φ, IsScattering u φ a

/-- The interaction in units of the length `ℓ`. -/
def Interaction.rescale (ℓ : ℝ) : Interaction → Interaction
  | .hardCore r => .hardCore (r / ℓ)
  | .potential u => .potential (scaled u ℓ)

/-- The healing length `(ρ a)^{-1/2}`, for `ρ a > 0`. -/
def healing (ρ a : ℝ) : ℝ := (√(ρ * a))⁻¹

/-- A property of the rescaled gas and a ground vector holds in the gas limit: for every small density `ρ`, for all
large tori with density close to `ρ`, and for every ground vector. The arguments of `P` are the side of the torus, the
particle number, the rescaled interaction, the density `D` and the ground vector. -/
def GasEventually (I : Interaction) (a : ℝ)
    (P : ∀ (K : ℝ) [Fact (0 < K)] (N : ℕ), Interaction → ℝ → H (L := K) N → Prop) : Prop :=
  ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∃ δ > 0, ∃ L₀ : ℝ, ∀ (N : ℕ) (L : ℝ), L₀ ≤ L →
    |N / L ^ 3 - ρ| < δ → ∀ _ : Fact (0 < L / healing (N / L ^ 3) a),
      ∀ Ω : H (L := L / healing (N / L ^ 3) a) N,
        IsGround (I.rescale (healing (N / L ^ 3) a)) Ω →
          P (L / healing (N / L ^ 3) a) N (I.rescale (healing (N / L ^ 3) a))
            (N / L ^ 3 * healing (N / L ^ 3) a ^ 3) Ω

/-- A smooth test function with compact support. -/
def IsTest (f : (Fin 3 → ℝ) → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

/-- A smooth real drive with common compact support on every time interval `[0, T]`. -/
def IsDrive (f : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) => f p.1 p.2) ∧
    ∀ T, ∃ R, ∀ t ∈ Set.Icc 0 T, ∀ x, R < eucl x → f t x = 0

/-- The ordered product of the operators `e^{itH} W(f) e^{-itH}` applied to `Ψ`. -/
def weylProduct {K : ℝ} [Fact (0 < K)] {N : ℕ} (I : Interaction) (D : ℝ)
    (l : List (ℝ × ((Fin 3 → ℝ) → ℝ))) (Ψ : H (L := K) N) : H (L := K) N :=
  l.foldr (fun p Φ => evolve I (-p.1) (weyl D p.2 (evolve I p.1 Φ))) Ψ

/-- The same product for the free field, applied to the vacuum. -/
def freeWeylProduct (l : List (ℝ × ((Fin 3 → ℝ) → ℝ))) : FockFamily :=
  l.foldr (fun p Φ => freeEvolve (-p.1) (freeWeyl (oneParticle p.2) (freeEvolve p.1 Φ))) vacuum

/-- The finite sum `∑ c_j W(w_j) Ω`. -/
def weylSum {K : ℝ} [Fact (0 < K)] {N : ℕ} (D : ℝ) {n : ℕ} (c : Fin n → ℂ)
    (w : Fin n → (Fin 3 → ℝ) → ℝ) (Ω : H (L := K) N) : H (L := K) N := ∑ j, c j • weyl D (w j) Ω

/-- The same sum for the free field, applied to the vacuum. -/
def freeWeylSum {n : ℕ} (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ) : FockFamily :=
  ∑ j, c j • freeWeyl (oneParticle (w j)) vacuum

/-- **Theorem 1.1, part 1.** Products of time translates of Weyl operators, and the joint energy and momentum law of a
single density insertion with its first energy moment. -/
def Theorem11Part1 (I : Interaction) (a : ℝ) : Prop :=
  (∀ l : List (ℝ × ((Fin 3 → ℝ) → ℝ)), (∀ p ∈ l, IsTest p.2) → ∀ ε > 0,
    GasEventually I a fun _ _ _ J D Ω =>
      ‖inner ℂ Ω (weylProduct J D l Ω) - vacuumPart (freeWeylProduct l)‖ < ε) ∧
  ∀ f, IsTest f →
    let ν : Measure (ℝ × Mom) := (dbar.withDensity fun k =>
      ENNReal.ofReal (struct k * ‖fourier f k‖ ^ 2)).map energyMomentum
    (∀ (g : (ℝ × Mom) →ᵇ ℝ), ∀ ε > 0, GasEventually I a fun _ _ _ J D Ω =>
      |∫ p, g p ∂jointLaw J (fieldOp D f Ω) - ∫ p, g p ∂ν| < ε) ∧
    Integrable Prod.fst ν ∧
    ∀ ε > 0, GasEventually I a fun _ _ _ J D Ω =>
      Integrable Prod.fst (jointLaw J (fieldOp D f Ω)) ∧
        |∫ p, p.1 ∂jointLaw J (fieldOp D f Ω) - ∫ p, p.1 ∂ν| < ε

/-- **Theorem 1.1, part 2.** The driven state at time `T`: it exists, its joint energy and momentum law converges to the
law of the Poisson sum with intensity (1.1), the means converge, and the state converges strongly to a coherent state up
to a phase. -/
def Theorem11Part2 (I : Interaction) (a : ℝ) : Prop :=
  ∀ f, IsDrive f → ∀ T : ℝ, 0 ≤ T →
    (GasEventually I a fun _ _ _ J D Ω => ∃ F, IsDriven J D f T Ω F) ∧
    (∀ (g : (ℝ × Mom) →ᵇ ℝ), ∀ ε > 0, GasEventually I a fun _ _ _ J D Ω =>
      ∀ F, IsDriven J D f T Ω F →
        |∫ p, g p ∂jointLaw J (F T) -
          ∫ p, g p ∂poissonSum ((intensity f T).map energyMomentum)| < ε) ∧
    (Integrable disp (intensity f T) ∧ ∀ b, Integrable (fun k : Mom => k b) (intensity f T)) ∧
    (∀ ε > 0, GasEventually I a fun _ _ _ J D Ω => ∀ F, IsDriven J D f T Ω F →
      Integrable Prod.fst (jointLaw J (F T)) ∧
      |∫ p, p.1 ∂jointLaw J (F T) - ∫ k, disp k ∂intensity f T| < ε ∧
      ∀ b, Integrable (fun p : ℝ × Mom => p.2 b) (jointLaw J (F T)) ∧
        |∫ p, p.2 b ∂jointLaw J (F T) - ∫ k, k b ∂intensity f T| < ε) ∧
    ∃ θ : ℝ, ∀ ε > 0, ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ),
      (∀ j, IsTest (w j)) ∧
      fockNormSq (Complex.exp (θ * Complex.I) • coherentState (amplitude f T) - freeWeylSum c w) <
        ENNReal.ofReal (ε ^ 2) ∧
      GasEventually I a fun _ _ _ J D Ω => ∀ F, IsDriven J D f T Ω F →
        ‖F T - weylSum D c w Ω‖ < ε

/-- **Theorem 1.1** for the interaction `I` with scattering length `a`. The initial state is any ground vector. For
mixtures of ground vectors the paper uses linearity. This step is not formalized. -/
def Theorem11 (I : Interaction) (a : ℝ) : Prop := Theorem11Part1 I a ∧ Theorem11Part2 I a

/-! ### Theorem 1.2 -/

/-- The scalar product. -/
def dot (x y : Fin 3 → ℝ) : ℝ := ∑ b, x b * y b

/-- `e₁`, `e₂` and, for `v ≠ 0`, `v / |v|` are orthonormal. -/
structure IsFrame (v e₁ e₂ : Fin 3 → ℝ) : Prop where
  one : eucl e₁ = 1
  two : eucl e₂ = 1
  orth : dot e₁ e₂ = 0
  orth_one : dot e₁ v = 0
  orth_two : dot e₂ v = 0

/-- The unit vector with polar axis `v / |v|`, cosine `z ∈ [-1, 1]` of the polar angle and azimuth `φ`. -/
def direction (v e₁ e₂ : Fin 3 → ℝ) (z φ : ℝ) : Fin 3 → ℝ :=
  fun b => z * (v b / eucl v) + √(1 - z ^ 2) * (Real.cos φ * e₁ b + Real.sin φ * e₂ b)

/-- The function `B(r) = √(r² + c²)`. -/
def speedB (r : ℝ) : ℝ := √(r ^ 2 + soundSpeed ^ 2)

/-- The resonant direction `ω(B(r)/|v|, φ)`, for `B(r) ≤ |v|`. -/
def resonant (v e₁ e₂ : Fin 3 → ℝ) (r φ : ℝ) : Fin 3 → ℝ := direction v e₁ e₂ (speedB r / eucl v) φ

/-- The power `𝒫(v)` of (1.2), as the angular integral (6.1), zero for `|v| ≤ c`. -/
def dragPower (U : (Fin 3 → ℝ) → ℝ) (v e₁ e₂ : Fin 3 → ℝ) : ℝ :=
  if eucl v ≤ soundSpeed then 0 else (4 * Real.pi ^ 2 * eucl v)⁻¹ *
    ∫ r in (0 : ℝ)..√(eucl v ^ 2 - soundSpeed ^ 2), r ^ 3 *
      ∫ φ in (0 : ℝ)..2 * Real.pi, ‖fourier U fun b => r * resonant v e₁ e₂ r φ b‖ ^ 2

/-- The force `ℱ(v)` of (1.2), as the angular integral (6.1), zero for `|v| ≤ c`. -/
def dragForce (U : (Fin 3 → ℝ) → ℝ) (v e₁ e₂ : Fin 3 → ℝ) : Fin 3 → ℝ := fun b =>
  if eucl v ≤ soundSpeed then 0 else (4 * Real.pi ^ 2 * eucl v)⁻¹ *
    ∫ r in (0 : ℝ)..√(eucl v ^ 2 - soundSpeed ^ 2), r ^ 3 *
      ∫ φ in (0 : ℝ)..2 * Real.pi, ‖fourier U fun b' => r * resonant v e₁ e₂ r φ b'‖ ^ 2 *
        (resonant v e₁ e₂ r φ b / speedB r)

/-- The moving profile `f_t(x) = U(x - v t)`. -/
def moving (U : (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ := U fun b => x b - v b * t

/-- `m`, `e` and `p` are the gas limits, for the drive `f` on `[0, T]`, of the joint energy and momentum law, of the
mean energy and of the mean momentum, and `e` and `p` are the means of the limiting law `m`. -/
def IsGasLimit (I : Interaction) (a : ℝ) (f : ℝ → (Fin 3 → ℝ) → ℝ) (T : ℝ)
    (m : Measure (ℝ × Mom)) (e : ℝ) (p : Mom) : Prop :=
  IsProbabilityMeasure m ∧
  (Integrable Prod.fst m ∧ e = ∫ q, q.1 ∂m) ∧
  (∀ b, Integrable (fun q : ℝ × Mom => q.2 b) m ∧ p b = ∫ q, q.2 b ∂m) ∧
  (GasEventually I a fun _ _ _ J D Ω => ∃ F, IsDriven J D f T Ω F) ∧
  (∀ (g : (ℝ × Mom) →ᵇ ℝ), ∀ ε > 0, GasEventually I a fun _ _ _ J D Ω =>
    ∀ F, IsDriven J D f T Ω F → |∫ q, g q ∂jointLaw J (F T) - ∫ q, g q ∂m| < ε) ∧
  ∀ ε > 0, GasEventually I a fun _ _ _ J D Ω => ∀ F, IsDriven J D f T Ω F →
    Integrable Prod.fst (jointLaw J (F T)) ∧ |∫ q, q.1 ∂jointLaw J (F T) - e| < ε ∧
    ∀ b, Integrable (fun q : ℝ × Mom => q.2 b) (jointLaw J (F T)) ∧
      |∫ q, q.2 b ∂jointLaw J (F T) - p b| < ε

/-- **Theorem 1.2** for the interaction `I` with scattering length `a`. The gas limits exist for every duration `T`, and
the statements about long times concern these limits. For the threshold in physical units see `threshold_physical`. -/
def Theorem12 (I : Interaction) (a : ℝ) : Prop :=
  ∀ U, IsTest U → ∀ v e₁ e₂ : Fin 3 → ℝ, IsFrame v e₁ e₂ →
    ∃ (m : ℝ → Measure (ℝ × Mom)) (e : ℝ → ℝ) (p : ℝ → Mom),
      (∀ T, 0 ≤ T → IsGasLimit I a (moving U v) T (m T) (e T) (p T)) ∧
      Tendsto (fun T => e T / T) atTop (𝓝 (dragPower U v e₁ e₂)) ∧
      (∀ b, Tendsto (fun T => p T b / T) atTop (𝓝 (dragForce U v e₁ e₂ b))) ∧
      dragPower U v e₁ e₂ = dot v (dragForce U v e₁ e₂) ∧
      (∫ x, U x ≠ 0 → soundSpeed < eucl v → 0 < dragPower U v e₁ e₂) ∧
      (eucl v = soundSpeed →
        (∃ C, ∀ T, 0 ≤ T → e T ≤ C) ∧
        (∀ T, 0 ≤ T → 0 < (m T).real {q | q.1 = 0}) ∧
        Tendsto (fun T => Real.log ((m T).real {q | q.1 = 0}) / Real.log T) atTop
          (𝓝 (-(‖fourier U 0‖ ^ 2 / (3 * Real.pi ^ 2 * soundSpeed)))))

/-! ### Existence, the instantaneous force and the survival probability -/

/-- Ground vectors exist in the gas limit. Then the statements about them are not empty. -/
def GroundExists (I : Interaction) (a : ℝ) : Prop :=
  ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∃ δ > 0, ∃ L₀ : ℝ, ∀ (N : ℕ) (L : ℝ), L₀ ≤ L →
    |N / L ^ 3 - ρ| < δ → ∃ _ : Fact (0 < L / healing (N / L ^ 3) a),
      ∃ Ω : H (L := L / healing (N / L ^ 3) a) N, IsGround (I.rescale (healing (N / L ^ 3) a)) Ω

/-- The partial derivative of a test. -/
def partialD (b : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ := fderiv ℝ f x (Pi.single b 1)

/-- The force on the gas along the axis `b` in the state `Ψ`, while the potential `f` acts: minus the mean of the field
of `∂_b f`. By the momentum identity it is the time derivative of the mean momentum. -/
def gasForce {K : ℝ} [Fact (0 < K)] {N : ℕ} (D : ℝ) (f : (Fin 3 → ℝ) → ℝ) (Ψ : H (L := K) N)
    (b : Fin 3) : ℝ := -(⟪Ψ, fieldOp D (partialD b f) Ψ⟫_ℂ).re

/-- The force of the limiting coherent state at the time `T`. -/
def limitForce (f : ℝ → (Fin 3 → ℝ) → ℝ) (T : ℝ) (b : Fin 3) : ℝ :=
  -(2 * (⟪oneParticle (partialD b (f T)), amplitude f T⟫_ℂ).re)

/-- **The instantaneous force** just before the moving potential is switched off (Section 6.1). Its gas limit is
`limitForce`, this is the time derivative of the limiting mean momentum, and for long times it tends to the drag force
of Theorem 1.2. -/
def ForceLaw (I : Interaction) (a : ℝ) : Prop :=
  ∀ U, IsTest U → ∀ v e₁ e₂ : Fin 3 → ℝ, IsFrame v e₁ e₂ →
    (∀ T, 0 ≤ T → ∀ ε > 0, GasEventually I a fun _ _ _ J D Ω => ∀ F, IsDriven J D (moving U v) T Ω F →
      ∀ b, |gasForce D (moving U v T) (F T) b - limitForce (moving U v) T b| < ε) ∧
    (∀ T, 0 < T → ∀ b, HasDerivAt (fun t => ∫ k : Mom, k b ∂intensity (moving U v) t)
      (limitForce (moving U v) T b) T) ∧
    ∀ b, Tendsto (fun T => limitForce (moving U v) T b) atTop (𝓝 (dragForce U v e₁ e₂ b))

/-- **The survival probability** of the ground space, the mass of the joint law at zero energy (Section 5.1). Its gas
limit is `e^{-λ_T(ℝ³)}`. At the speed of sound `λ_T(ℝ³) / log T` tends to the exponent of Theorem 1.2. For a profile
with nonzero integral this is a power law. -/
def SurvivalLaw (I : Interaction) (a : ℝ) : Prop :=
  (∀ f, IsDrive f → ∀ T : ℝ, 0 ≤ T → ∀ ε > 0, GasEventually I a fun _ _ _ J D Ω =>
    ∀ F, IsDriven J D f T Ω F →
      |(jointLaw J (F T)).real {q | q.1 = 0} - Real.exp (-(intensity f T).real Set.univ)| < ε) ∧
  ∀ U, IsTest U → ∀ v : Fin 3 → ℝ, eucl v = soundSpeed →
    Tendsto (fun T => (intensity (moving U v) T).real Set.univ / Real.log T) atTop
      (𝓝 (‖fourier U 0‖ ^ 2 / (3 * Real.pi ^ 2 * soundSpeed)))

/-! ## The other cited inputs: local counts, total depletion and energy per particle -/

/-- A ground vector that is nonnegative almost everywhere. -/
def IsPositiveGround {K : ℝ} [Fact (0 < K)] (I : Interaction) {N : ℕ} (Φ : H (L := K) N) : Prop :=
  IsGround I Φ ∧ ∀ᵐ x ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus K)),
    0 ≤ (Φ x).re ∧ (Φ x).im = 0

/-- The expectation of a nonnegative function of the configuration. -/
def configMean {K : ℝ} [Fact (0 < K)] {N : ℕ} (w : Config K N → ℝ) (Φ : H (L := K) N) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (w x) * ‖Φ x‖ₑ ^ 2 ∂Measure.pi fun _ : Fin N => volume

/-- The centre `v` of a unit cell. -/
def site (K : ℝ) (v : Fin 3 → ℤ) : Torus K := fun b => ((v b : ℝ) : AddCircle K)

/-- **[Hard, Proposition 2.4]** for a single site: the exponential moment bound `log ∫ e^{z f_v} dμ ≤ C z D` for `f_v =
∑_i e^{-d(x_i, v)}` and `0 ≤ z ≤ 1`, uniformly for nonnegative ground vectors, large `α₀`, integer sides `K ≥ 100`,
large density and `D r ∈ [α₀/2, 2α₀]`. -/
def HardCounts : Prop :=
  ∃ αmin : ℝ, 0 < αmin ∧ ∀ α₀ ≥ αmin, ∃ C Dmin : ℝ, 0 < C ∧ 0 < Dmin ∧
    ∀ (K N : ℕ) (r : ℝ) (_ : Fact (0 < (K : ℝ))), 100 ≤ K → Dmin ≤ N / (K : ℝ) ^ 3 →
      N / (K : ℝ) ^ 3 * r ∈ Set.Icc (α₀ / 2) (2 * α₀) →
      ∀ Φ : H (L := (K : ℝ)) N, IsPositiveGround (.hardCore r) Φ →
        ∀ (v : Fin 3 → ℤ), ∀ z ∈ Set.Icc (0 : ℝ) 1,
          configMean (fun x => Real.exp (z * ∑ i, Real.exp (-torusDist (x i) (site K v)))) Φ ≤
            ENNReal.ofReal (Real.exp (C * z * (N / (K : ℝ) ^ 3)))

/-- **[Soft, Lemma 2.2]**, the upper count tail for a single unit cell, in the units and with the choice of the torus of
`SoftBoxEstimate`. -/
def SoftCounts : Prop :=
  ∀ (v φ : (Fin 3 → ℝ) → ℝ) (a : ℝ), IsPairPotential v → IsScattering v φ a →
  ∃ Bmin : ℝ, 0 < Bmin ∧ ∀ B₀ ≥ Bmin, ∃ umax > 0, ∀ u w : ℝ, 0 < w → w < u / 10000 → u < umax →
    ∃ c C ρmax : ℝ, 0 < c ∧ 0 < C ∧ 0 < ρmax ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρmax → ∃ δ > 0, ∃ K₀ : ℕ, ∀ k N : ℕ, ∀ σ : ℝ,
        let E := nestedLength 1 1 (B₀ ^ 3 * ρ ^ (-(1 / 2) : ℝ)) u w
        ∀ (_ : Fact (0 < ((E * k : ℕ) : ℝ))),
          let D : ℝ := N / ((E * k : ℕ) : ℝ) ^ 3
          K₀ ≤ E * k → 0 < σ → k * |σ / (B₀ * ρ ^ (-(1 / 2) : ℝ)) - 1| ≤ 1 / 2 →
          |D - B₀ ^ 3 * ρ ^ (-(1 / 2) : ℝ)| < δ →
            ∀ Φ : H (L := ((E * k : ℕ) : ℝ)) N, IsPositiveGround (.potential (scaled v σ)) Φ →
              ∀ (q : Fin 3 → ℕ) (b : ℝ), C * D ≤ b →
                configMean ({x | b ≤ countIn (cell _ 1 q) x}.indicator fun _ => 1) Φ ≤
                  ENNReal.ofReal (C * Real.exp (-(c * b)))

/-- The normalised constant function on the torus. -/
def constMode (K : ℝ) [Fact (0 < K)] : Lp ℂ 2 (volume : Measure (Torus K)) :=
  toL2 volume fun _ => ((√(K ^ 3))⁻¹ : ℝ)

/-- **[Hard, Corollary 1.2]** and **[Soft, Theorem 1.1]**: in the thermodynamic limit, and then for small density, the
fraction of particles outside the constant orbital is `(8 / (3 √π)) √(ρ a³) (1 + o(1))`, uniformly in the ground vector.
-/
def Depletion (I : Interaction) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∃ δ > 0, ∃ L₀ : ℝ, ∀ (N : ℕ) (L : ℝ), L₀ ≤ L →
    |N / L ^ 3 - ρ| < δ → ∀ _ : Fact (0 < L), ∀ Ω : H (L := L) N, IsGround I Ω →
      |(1 - (occMean (constMode L) Ω).toReal / N) / √(ρ * a ^ 3) - 8 / (3 * √Real.pi)| ≤ ε

/-- **[Hard, (2.11)]** for `m = N`, with zero vacuum energy: `E_N ≤ C α N`, in the range of `HardCounts`. -/
def HardEnergyBound : Prop :=
  ∃ αmin : ℝ, 0 < αmin ∧ ∀ α₀ ≥ αmin, ∃ C Dmin : ℝ, 0 < C ∧ 0 < Dmin ∧
    ∀ (K N : ℕ) (r : ℝ) (_ : Fact (0 < (K : ℝ))), 100 ≤ K → Dmin ≤ N / (K : ℝ) ^ 3 →
      N / (K : ℝ) ^ 3 * r ∈ Set.Icc (α₀ / 2) (2 * α₀) →
        groundEnergy (K : ℝ) (.hardCore r) N ≤ C * (N / (K : ℝ) ^ 3 * r) * N

/-- The cited inputs for hard spheres of exclusion distance `a`. -/
structure HardInputs (a : ℝ) : Prop where
  box : HardBoxEstimate
  counts : HardCounts
  depletion : Depletion (.hardCore a) a
  energy : HardEnergyBound

/-- The cited inputs for the fixed pair potential `u` with scattering length `a`. -/
structure SoftInputs (u : (Fin 3 → ℝ) → ℝ) (a : ℝ) : Prop where
  box : SoftBoxEstimate
  counts : SoftCounts
  depletion : Depletion (.potential u) a

end LandauDrag
