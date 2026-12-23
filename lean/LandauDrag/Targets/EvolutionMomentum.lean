-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.EvolutionHilbert

@[expose] public section

/-!
# Unitary representations of a torus

Let `T` be a strongly continuous unitary representation of `(ℝ / ℤ)^d`. A closed invariant
subspace is spanned by the vectors with `T(x) Ψ = e^{2 π i n · x} Ψ`, `n ∈ ℤ^d`. The components are
the averages of `e^{-2 π i n · x} T(x) Ψ`, and all averages vanish only for `Ψ = 0`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LandauDrag.Evo

/-- The normalised measure on the circle. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open UnitAddTorus

variable {d : Type*} [Fintype d]

theorem mFourier_add_arg (n : d → ℤ) (x y : UnitAddTorus d) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul]

/-- A continuous function on the torus whose Fourier coefficients vanish is zero. -/
theorem eq_zero_of_mFourierCoeff (f : C(UnitAddTorus d, ℂ))
    (h : ∀ n, ∫ t, mFourier (-n) t • f t = 0) : f = 0 := by
  have h0 : mFourierCoeff f = fun _ => 0 := funext h
  have h1 : Summable (mFourierCoeff f) := by rw [h0]; exact summable_zero
  ext x
  have h2 := hasSum_mFourier_series_apply_of_summable h1 x
  have h3 : (fun n => mFourierCoeff f n • mFourier n x) = fun _ => 0 := funext fun n => by
    rw [congrFun h0 n, smul_eq_mul, zero_mul]
  rw [h3] at h2
  rw [h2.unique hasSum_zero, ContinuousMap.zero_apply]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- A strongly continuous unitary representation of the torus. -/
structure IsTorusRep (T : UnitAddTorus d → G →L[ℂ] G) : Prop where
  add : ∀ x y v, T x (T y v) = T (x + y) v
  zero : ∀ v, T 0 v = v
  inner : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ
  cont : ∀ v, Continuous fun x => T x v

variable {T : UnitAddTorus d → G →L[ℂ] G}

/-- Components with different `n` are orthogonal. -/
theorem IsTorusRep.ortho (hT : IsTorusRep T) {n m : d → ℤ} (hnm : n ≠ m) {u v : G}
    (hu : ∀ x, T x u = mFourier n x • u) (hv : ∀ x, T x v = mFourier m x • v) :
    ⟪u, v⟫_ℂ = 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hnm
  have hc : ((m i - n i : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.2 (Ne.symm hi)
  set r : ℝ := ((m i - n i : ℤ) : ℝ)⁻¹ / 2 with hr
  set x : UnitAddTorus d := Pi.single i ((r : ℝ) : UnitAddCircle) with hx
  have hval : ∀ k : d → ℤ, mFourier k x = Complex.exp (2 * Real.pi * Complex.I * k i * r) := by
    intro k
    simp only [mFourier, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single i]
    · rw [hx, Pi.single_eq_same, fourier_coe_apply]; simp
    · intro j _ hj
      rw [hx, Pi.single_eq_of_ne hj, fourier_eval_zero]
    · simp
  have h1 := hT.inner x u v
  rw [hu, hv, inner_smul_left, inner_smul_right, hval, hval, ← Complex.exp_conj, ← mul_assoc,
    ← Complex.exp_add] at h1
  have h2 : conj (2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) * (r : ℂ)) +
      2 * Real.pi * Complex.I * m i * r = Real.pi * Complex.I := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_intCast]
    have h3 : ((m i : ℂ) - n i) * r = 1 / 2 := by
      have h4 : ((m i - n i : ℤ) : ℝ) * r = 1 / 2 := by rw [hr]; field_simp
      have h5 := congrArg (fun s : ℝ => (s : ℂ)) h4
      push_cast at h5
      exact h5
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * h3
  rw [h2, Complex.exp_pi_mul_I] at h1
  have h3 : (2 : ℂ) * ⟪u, v⟫_ℂ = 0 := by linear_combination -h1
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

variable [CompleteSpace G]

/-- The component of `Ψ` for the character `n`. -/
def average (T : UnitAddTorus d → G →L[ℂ] G) (n : d → ℤ) (Ψ : G) : G :=
  ∫ t, mFourier (-n) t • T t Ψ

omit [CompleteSpace G] in
theorem IsTorusRep.integrable (hT : IsTorusRep T) (n : d → ℤ) (Ψ : G) :
    Integrable fun t => mFourier (-n) t • T t Ψ :=
  ((mFourier (-n)).continuous.smul (hT.cont Ψ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem IsTorusRep.apply_average (hT : IsTorusRep T) (n : d → ℤ) (Ψ : G) (x : UnitAddTorus d) :
    T x (average T n Ψ) = mFourier n x • average T n Ψ := by
  rw [average, ← ContinuousLinearMap.integral_comp_comm _ (hT.integrable n Ψ)]
  have h1 : ∀ t, T x (mFourier (-n) t • T t Ψ) =
      mFourier n x • (mFourier (-n) (x + t) • T (x + t) Ψ) := fun t => by
    rw [map_smul, hT.add, mFourier_add_arg, smul_smul, ← mul_assoc]
    congr 1
    have h2 : mFourier n x * mFourier (-n) x = 1 := by
      rw [← mFourier_add, add_neg_cancel, mFourier_zero]; rfl
    rw [h2, one_mul]
  simp_rw [h1]
  rw [integral_smul, integral_add_left_eq_self (fun t => mFourier (-n) t • T t Ψ) x]

/-- In a closed invariant subspace only zero is orthogonal to all components. -/
theorem IsTorusRep.eq_zero (hT : IsTorusRep T) {W : Submodule ℂ G} (hW : IsClosed (W : Set G))
    (hTW : ∀ x, ∀ v ∈ W, T x v ∈ W) {Ψ : G} (hΨ : Ψ ∈ W)
    (h : ∀ n, ∀ v ∈ W, (∀ x, T x v = mFourier n x • v) → ⟪v, Ψ⟫_ℂ = 0) : Ψ = 0 := by
  have : CompleteSpace W := hW.completeSpace_coe
  have hmem : ∀ n, average T n Ψ ∈ W := fun n => by
    rw [← Submodule.starProjection_eq_self_iff, average,
      ← ContinuousLinearMap.integral_comp_comm _ (hT.integrable n Ψ)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.smul_mem _ _ (hTW t Ψ hΨ))
  let f : C(UnitAddTorus d, ℂ) := ⟨fun t => ⟪Ψ, T t Ψ⟫_ℂ, continuous_const.inner (hT.cont Ψ)⟩
  have hf : f = 0 := by
    refine eq_zero_of_mFourierCoeff f fun n => ?_
    have h1 : ∫ t, mFourier (-n) t • f t = ⟪Ψ, average T n Ψ⟫_ℂ := by
      rw [average, ← integral_inner (hT.integrable n Ψ)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      rw [inner_smul_right]; rfl
    rw [h1, ← inner_conj_symm, h n _ (hmem n) (hT.apply_average n Ψ), map_zero]
  have h0 : ⟪Ψ, T 0 Ψ⟫_ℂ = 0 := congrArg (fun g : C(UnitAddTorus d, ℂ) => g 0) hf
  rw [hT.zero] at h0
  exact inner_self_eq_zero.1 h0

end LandauDrag.Evo
