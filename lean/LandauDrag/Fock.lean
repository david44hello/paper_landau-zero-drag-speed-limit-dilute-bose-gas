-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Defs
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Pi.Interval
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Metrizable.ContinuousMap

@[expose] public section

/-!
# First properties of the operators on wave functions
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LandauDrag

section Calculus

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem opFun_commute (F : ℝ → ℝ) {T S : G →L[ℂ] G} (h : Commute T S) : Commute (opFun F T) S :=
  h.cfc_real F

theorem norm_opFun_le (F : ℝ → ℝ) (T : G →L[ℂ] G) (h : ∀ t, |F t| ≤ 1) : ‖opFun F T‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun x _ => h x

end Calculus

section Cut

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem cut_coe (s : Set Y) (hs : MeasurableSet s) (F : Lp ℂ 2 ν) :
    (cut s hs F : Y → ℂ) =ᵐ[ν] s.indicator F :=
  ((Lp.memLp F).indicator hs.nullMeasurableSet).coeFn_toLp

theorem norm_cut_le (s : Set Y) (hs : MeasurableSet s) :
    ‖(cut s hs : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Cut

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

theorem relabel_coe (m : ℕ) (σ : Equiv.Perm (Fin m)) (F : HN μ m) :
    (relabel μ m σ F : (Fin m → X) → ℂ) =ᵐ[Measure.pi fun _ : Fin m => μ]
      fun x => F (fun i => x (σ i)) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_relabel μ m σ)

/-- A wave function is bosonic when it is unchanged by every relabelling. -/
def IsBosonic {m : ℕ} (F : HN μ m) : Prop := ∀ σ : Equiv.Perm (Fin m), relabel μ m σ F = F

theorem tensorWith_coe (m : ℕ) (f : Lp ℂ 2 μ) (F : HN μ m) :
    (tensorWith μ m f F : (Fin (m + 1) → X) → ℂ) =ᵐ[Measure.pi fun _ : Fin (m + 1) => μ]
      fun x => f (x 0) * F (Fin.tail x) :=
  (tensor_memLp μ m f F).1.coeFn_toLp

end LandauDrag
