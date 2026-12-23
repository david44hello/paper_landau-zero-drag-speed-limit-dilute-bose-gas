-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.GroundModulus
public import LandauDrag.Targets.GroundShift
public import LandauDrag.Targets.EvolutionJoint

@[expose] public section

/-!
# Vectors of least energy have total momentum zero

Let `χ` have the least energy and total momentum `k`. The modulus `|χ|` has the same norm and at
most the same energy, so the energies agree and `conj χ ∇ᵢ χ` is real for every particle. But
`∑ᵢ ∇ᵢ χ = i k χ`, so `k |χ|² = 0`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Ground

open Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

section Abstract

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- A vector of the lowest eigenspace is in the range of `J`, and its form is `c ‖χ‖²`. -/
theorem exists_lift_zero {J : V →L[ℂ] G} {c : ℝ} (hc : 0 < c) {χ : G} (h : χ ∈ level J c 0) :
    ∃ v, J v = χ ∧ ‖v‖ ^ 2 = c * ‖χ‖ ^ 2 := by
  have h1 := level_lift hc h
  rw [NNReal.coe_zero, add_zero] at h1
  refine ⟨(c : ℂ) • J.adjoint χ, h1, ?_⟩
  have h2 : ⟪(c : ℂ) • J.adjoint χ, (c : ℂ) • J.adjoint χ⟫_ℂ = (c : ℂ) * ⟪χ, χ⟫_ℂ := by
    rw [inner_smul_left, Complex.conj_ofReal, ContinuousLinearMap.adjoint_inner_left, h1]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  have h3 : ((‖(c : ℂ) • J.adjoint χ‖ ^ 2 : ℝ) : ℂ) = ((c * ‖χ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; exact h2
  exact Complex.ofReal_injective h3

end Abstract

/-- A vector of the lowest energy space is in the form domain and has the least energy. -/
theorem exists_form_zero {I : Interaction} {χ : H (L := L) N} (h : χ ∈ energySpace L I N 0) :
    ∃ w ∈ formDomain L I N, w .value = χ ∧ formEnergy w = groundEnergy L I N * ‖χ‖ ^ 2 := by
  obtain ⟨v, h1, h3⟩ := exists_lift_zero (J := embed L I N) (one_add_pos I) h
  have h4 := norm_graph (v : GraphSpace L N)
  rw [embed_apply] at h1
  rw [h1] at h4
  have h5 : ‖(v : GraphSpace L N)‖ ^ 2 = (1 + groundEnergy L I N) * ‖χ‖ ^ 2 := h3
  exact ⟨v, v.2, h1, by linarith⟩

theorem momentum_ne_zero {n : Fin 3 → ℤ} {a : Fin 3} (h : n a ≠ 0) : momentum L n a ≠ 0 := by
  have hL : L ≠ 0 := (Fact.out : 0 < L).ne'
  have h1 : (n a : ℝ) ≠ 0 := Int.cast_ne_zero.2 h
  have h2 := Real.pi_ne_zero
  rw [momentum]
  positivity

/-- **A vector of least energy has no component with a total momentum other than zero.** -/
theorem eq_zero_of_momentum {I : Interaction} (hI : I.Regular L N) {n : Fin 3 → ℤ} (hn : n ≠ 0)
    {χ : H (L := L) N} (h : χ ∈ jointSpace L I N (0, n)) : χ = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hn
  have hk := momentum_ne_zero (L := L) (n := n) (a := a) ha
  set k := momentum L n a with hkdef
  obtain ⟨w, hw, rfl, he⟩ := exists_form_zero h.1
  obtain ⟨m, hm⟩ := exists_modulus hI hw
  have hem : formEnergy w ≤ formEnergy m := by
    have h1 := groundEnergy_le hm.mem
    rwa [hm.norm_value, ← he] at h1
  have htr : ∀ t : ℝ, translate (axis L a t) (w .value) =
      Complex.exp ((k * t : ℝ) * Complex.I) • w .value := fun t => by
    have h1 := mem_momentumSpace.1 h.2 (Pi.single a t)
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero])
      (fun hc => absurd (Finset.mem_univ a) hc), Pi.single_eq_same] at h1
    exact h1
  have htot := total_eq hw a k htr
  have hc := total_coe a w
  rw [htot] at hc
  ext1
  filter_upwards [hc, Lp.coeFn_smul (k * Complex.I : ℂ) (w .value),
    ae_all_iff.2 fun i => hm.im_grad hw hem i a,
    Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin N => (volume : Measure (Torus L)))]
    with x a1 a2 a3 a4
  rw [a4, Pi.zero_apply]
  rw [a2, Pi.smul_apply, smul_eq_mul] at a1
  have h2 : (conj (w .value x) * (k * Complex.I * w .value x)).im = 0 := by
    rw [a1, Finset.mul_sum, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => a3 i
  have h3 : conj (w .value x) * (k * Complex.I * w .value x) =
      ((k * ‖w .value x‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    have h4 : conj (w .value x) * w .value x = ((‖w .value x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, ← h4]; ring
  rw [h3, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h2).resolve_left hk))

/-- **Vectors of least energy are invariant under translations.** -/
theorem translate_of_mem_zero {I : Interaction} (hI : I.Regular L N) {Φ : H (L := L) N}
    (h : Φ ∈ energySpace L I N 0) (y : Torus L) : translate y Φ = Φ := by
  have h1 := hasSum_momentum I 0 Φ
  rw [Submodule.starProjection_eq_self_iff.2 h] at h1
  have h2 : HasSum (fun n : Fin 3 → ℤ => (jointSpace L I N (0, n)).starProjection Φ)
      ((jointSpace L I N (0, 0)).starProjection Φ) :=
    hasSum_single 0 fun n hn => eq_zero_of_momentum hI hn (Submodule.starProjection_apply_mem _ _)
  have h3 : Φ ∈ jointSpace L I N (0, 0) := by
    rw [h1.unique h2]; exact Submodule.starProjection_apply_mem _ _
  obtain ⟨s, rfl⟩ := surjective_toTorus y
  rw [mem_momentumSpace.1 h3.2 s]
  simp [momentum]

/-- Translations map the closure of the form domain into itself. -/
theorem translate_mem {I : Interaction} (y : Torus L) {Φ : H (L := L) N}
    (h : Φ ∈ ranClosure (embed L I N)) : translate y Φ ∈ ranClosure (embed L I N) := by
  have h1 : (LinearMap.range (embed L I N).toLinearMap : Set (H (L := L) N)) ⊆
      (translate y) ⁻¹' (ranClosure (embed L I N) : Set (H (L := L) N)) := by
    rintro _ ⟨v, rfl⟩
    exact mem_ranClosure (J := embed L I N) (formShift I y v)
  exact closure_minimal h1 (isClosed_ranClosure.preimage (translate y).continuous) h

end LandauDrag.Ground
