-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.GroundModulus

@[expose] public section

/-!
# Resolvents preserve positivity

Let `w` solve `q(v, w) + r ⟨v, w⟩ = ⟨v, f⟩` for all `v` in the form domain, with `r + E₀ > 0`. The
solution minimises `q(v) + r ‖v‖² - 2 Re ⟨v, f⟩`. For `f ≥ 0` the modulus `|w|` has at most the same
value, so `w = |w| ≥ 0`. An operator that preserves positivity satisfies `|S f| ≤ S g` whenever
`|f| ≤ g`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Ground

open Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- A nonnegative function. -/
def Nonneg (f : H (L := L) N) : Prop :=
  ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))), 0 ≤ (f x).re ∧ (f x).im = 0

theorem re_inner_eq (u v : H (L := L) N) : (⟪u, v⟫_ℂ).re = ∫ x, (⟪u x, v x⟫_ℂ).re
    ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
  rw [L2.inner_def]
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) u v)).symm

theorem integrable_re_inner (u v : H (L := L) N) : Integrable (fun x => (⟪u x, v x⟫_ℂ).re)
    (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) :=
  (L2.integrable_inner (𝕜 := ℂ) u v).re

theorem formInner_self (w : GraphSpace L N) : (formInner w w).re = formEnergy w := by
  have h : ∀ v : H (L := L) N, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v =>
    inner_self_eq_norm_sq (𝕜 := ℂ) v
  simp only [formInner, formEnergy, Complex.add_re, Complex.re_sum, h]

/-- **The solution operator of the form preserves positivity.** -/
theorem nonneg_of_equation {I : Interaction} (hI : I.Regular L N) {r : ℝ}
    (hr : 0 < groundEnergy L I N + r) {w : GraphSpace L N} (hw : w ∈ formDomain L I N)
    {f : H (L := L) N} (hf : Nonneg f)
    (h : ∀ v ∈ formDomain L I N,
      formInner v w + (r : ℂ) * ⟪v .value, w .value⟫_ℂ = ⟪v .value, f⟫_ℂ) :
    Nonneg (w .value) := by
  obtain ⟨m, hm⟩ := exists_modulus hI hw
  have e1 := congrArg Complex.re (h m hm.mem)
  have e2 := congrArg Complex.re (h w hw)
  rw [Complex.add_re, Complex.re_ofReal_mul] at e1 e2
  have e2' : (⟪w .value, w .value⟫_ℂ).re = ‖w .value‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (w .value)
  rw [formInner_self, e2'] at e2
  have e3 : (⟪w .value, f⟫_ℂ).re ≤ (⟪m .value, f⟫_ℂ).re := by
    rw [re_inner_eq, re_inner_eq]
    refine integral_mono_ae (integrable_re_inner _ _) (integrable_re_inner _ _) ?_
    filter_upwards [hm.value, hf] with x a1 a2
    rw [a1, RCLike.inner_apply, RCLike.inner_apply, Complex.conj_ofReal, Complex.mul_re,
      Complex.mul_re, a2.2, zero_mul, zero_mul, sub_zero, sub_zero, Complex.ofReal_re,
      Complex.conj_re]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) a2.1
  set d : GraphSpace L N := m + ((-1 : ℝ) : ℂ) • w with hd
  have hdm : d ∈ formDomain L I N := Submodule.add_mem _ hm.mem (Submodule.smul_mem _ _ hw)
  have e4 : formEnergy d = formEnergy m + 2 * (-1) * (formInner m w).re +
      (-1) ^ 2 * formEnergy w := formEnergy_add_smul m w (-1)
  have e5 : ‖d .value‖ ^ 2 = ‖w .value‖ ^ 2 - 2 * (⟪m .value, w .value⟫_ℂ).re +
      ‖w .value‖ ^ 2 := by
    have h1 : d .value = m .value - w .value := by
      rw [hd, PiLp.add_apply, PiLp.smul_apply]
      push_cast
      rw [neg_one_smul, sub_eq_add_neg]
    rw [h1, @norm_sub_sq ℂ, hm.norm_value]
    rfl
  have e6 := groundEnergy_le hdm
  have e7 := hm.energy_le hw
  have e8 : (groundEnergy L I N + r) * ‖d .value‖ ^ 2 ≤ 0 := by
    have : r * ‖d .value‖ ^ 2 = r * ‖w .value‖ ^ 2 - 2 * (r * (⟪m .value, w .value⟫_ℂ).re) +
      r * ‖w .value‖ ^ 2 := by rw [e5]; ring
    linarith
  have e9 : ‖d .value‖ ^ 2 ≤ 0 := by
    by_contra hc
    exact absurd e8 (not_le.2 (mul_pos hr (not_le.1 hc)))
  have e10 : ‖m .value - w .value‖ = 0 := by
    have h1 : d .value = m .value - w .value := by
      rw [hd, PiLp.add_apply, PiLp.smul_apply]
      push_cast
      rw [neg_one_smul, sub_eq_add_neg]
    rw [← h1]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm e9 (sq_nonneg _))
  have e11 : m .value = w .value := sub_eq_zero.1 (norm_eq_zero.1 e10)
  have h2 := hm.value
  rw [e11] at h2
  filter_upwards [h2] with x hx
  rw [hx]
  exact ⟨by rw [Complex.ofReal_re]; exact norm_nonneg _, Complex.ofReal_im _⟩

/-! ### Operators that preserve positivity -/

/-- The operator maps nonnegative functions to nonnegative functions. -/
def Positive (S : H (L := L) N →L[ℂ] H (L := L) N) : Prop := ∀ f, Nonneg f → Nonneg (S f)

/-- The modulus of a complex number from its real parts in a dense set of directions. -/
theorem norm_le_of_dense {u : ℂ} {b : ℝ}
    (h : ∀ n, (TopologicalSpace.denseSeq ℂ n * u).re ≤ ‖TopologicalSpace.denseSeq ℂ n‖ * b) :
    ‖u‖ ≤ b := by
  have hclosed : IsClosed {c : ℂ | (c * u).re ≤ ‖c‖ * b} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hall : ∀ c : ℂ, (c * u).re ≤ ‖c‖ * b := fun c =>
    (closure_minimal (Set.range_subset_iff.2 h) hclosed)
      (TopologicalSpace.denseRange_denseSeq ℂ c)
  by_cases hu : u = 0
  · have h1 := hall 1
    simpa [hu] using h1
  · have h1 := hall (conj u)
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.norm_conj, Complex.normSq_eq_norm_sq,
      sq] at h1
    exact le_of_mul_le_mul_left h1 (norm_pos_iff.2 hu)

/-- **Domination.** If `|f| ≤ g` then `|S f| ≤ S g`. -/
theorem Positive.bound {S : H (L := L) N →L[ℂ] H (L := L) N} (hS : Positive S)
    {f g : H (L := L) N}
    (h : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ‖f x‖ ≤ (g x).re ∧ (g x).im = 0) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ‖S f x‖ ≤ (S g x).re ∧ (S g x).im = 0 := by
  have hg : Nonneg g := by
    filter_upwards [h] with x hx using ⟨(norm_nonneg _).trans hx.1, hx.2⟩
  -- the nonnegative functions `2 |c| g - 2 Re (c f)`
  have h1 : ∀ c : ℂ, ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      0 ≤ (((2 * ‖c‖ : ℝ) : ℂ) * S g x - (c * S f x + conj c * S (star f) x)).re ∧
        (((2 * ‖c‖ : ℝ) : ℂ) * S g x - (c * S f x + conj c * S (star f) x)).im = 0 := fun c => by
    have h2 : Nonneg (((2 * ‖c‖ : ℝ) : ℂ) • g - (c • f + conj c • star f)) := by
      filter_upwards [h, Lp.coeFn_sub (((2 * ‖c‖ : ℝ) : ℂ) • g) (c • f + conj c • star f),
        Lp.coeFn_smul ((2 * ‖c‖ : ℝ) : ℂ) g, Lp.coeFn_add (c • f) (conj c • star f),
        Lp.coeFn_smul c f, Lp.coeFn_smul (conj c) (star f), Lp.coeFn_star f]
        with x a1 a2 a3 a4 a5 a6 a7
      have h3 : (((2 * ‖c‖ : ℝ) : ℂ) • g - (c • f + conj c • star f) : H (L := L) N) x =
          ((2 * ‖c‖ * (g x).re - 2 * (c * f x).re : ℝ) : ℂ) := by
        rw [a2, Pi.sub_apply, a3, a4, Pi.add_apply, a5, a6, Pi.smul_apply, Pi.smul_apply,
          Pi.smul_apply, a7, Pi.star_apply]
        have h4 : (g x : ℂ) = ((g x).re : ℂ) := Complex.ext (by simp) (by simp [a1.2])
        rw [h4]
        apply Complex.ext
        · simp; ring
        · simp; ring
      rw [h3]
      refine ⟨?_, Complex.ofReal_im _⟩
      rw [Complex.ofReal_re]
      have h5 : (c * f x).re ≤ ‖c‖ * (g x).re :=
        (Complex.re_le_norm _).trans (by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left a1.1 (norm_nonneg _))
      linarith
    have h6 := hS _ h2
    rw [map_sub, map_add, map_smul, map_smul, map_smul] at h6
    filter_upwards [h6, Lp.coeFn_sub (((2 * ‖c‖ : ℝ) : ℂ) • S g) (c • S f + conj c • S (star f)),
      Lp.coeFn_smul ((2 * ‖c‖ : ℝ) : ℂ) (S g), Lp.coeFn_add (c • S f) (conj c • S (star f)),
      Lp.coeFn_smul c (S f), Lp.coeFn_smul (conj c) (S (star f))] with x a1 a2 a3 a4 a5 a6
    rw [a2, Pi.sub_apply, a3, a4, Pi.add_apply, a5, a6] at a1
    exact a1
  filter_upwards [hS g hg, h1 1, h1 Complex.I,
    ae_all_iff.2 fun n => h1 (TopologicalSpace.denseSeq ℂ n)] with x a1 a2 a3 a4
  refine ⟨norm_le_of_dense fun n => ?_, a1.2⟩
  -- `S` commutes with complex conjugation
  have h2 : S (star f) x = conj (S f x) := by
    have b1 := a2.2
    have b2 := a3.2
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      a1.2, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, map_one, Complex.one_re,
      Complex.one_im] at b1 b2
    apply Complex.ext
    · rw [Complex.conj_re]; linarith
    · rw [Complex.conj_im]; linarith
  have h3 := (a4 n).1
  rw [h2] at h3
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im] at h3
  rw [Complex.mul_re]
  linarith

/-- The resolvent `(1 + H_abs)⁻¹` preserves positivity. -/
theorem positive_resolvent {I : Interaction} (hI : I.Regular L N) :
    Positive (resolvent L I N) := fun f hf => by
  set w : formDomain L I N := (embed L I N).adjoint f with hw
  change Nonneg ((w : GraphSpace L N) .value)
  refine nonneg_of_equation hI (r := 1) ?_ w.2 hf fun v hv => ?_
  · linarith [one_add_pos (L := L) (N := N) I]
  · have h1 : ⟪(⟨v, hv⟩ : formDomain L I N), w⟫_ℂ = ⟪embed L I N ⟨v, hv⟩, f⟫_ℂ := by
      rw [hw, ContinuousLinearMap.adjoint_inner_right]
    rw [Submodule.coe_inner, inner_graph, embed_apply] at h1
    rw [Complex.ofReal_one, one_mul, add_comm]
    exact h1

end LandauDrag.Ground
