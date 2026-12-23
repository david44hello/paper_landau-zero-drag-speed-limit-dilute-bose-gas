-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CurrentSetup
public import LandauDrag.Targets.FreeFacts
public import LandauDrag.Targets.FockAlgebra

@[expose] public section

/-!
# Field vectors and Weyl sums in Fock space

The one-particle vector `X_G(u) Ω_G`, its distance to the difference quotient of the exponential
vectors, and the Gram matrix of the exponential vectors.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.StaticProof

theorem ofReal_norm_sq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (x : G) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- A coherent state as a vector of the Hilbert space. -/
def fvec (z : Lp ℂ 2 dbar) : FockSpace := ⟨coherentState z, (memℓp_iff _).2 (summable_coherentState z)⟩

theorem fvec_coe (z : Lp ℂ 2 dbar) : (fvec z : FockFamily) = coherentState z := rfl

theorem fockNorm_coe (x : FockSpace) : fockNorm (x : FockFamily) = ‖x‖ := by
  rw [fockNorm, fockNormSq_coe, ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq (norm_nonneg _)]

theorem fockInner_coe (x y : FockSpace) : fockInner (x : FockFamily) (y : FockFamily) = ⟪x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, fockInner]

theorem inner_fvec (z w : Lp ℂ 2 dbar) : ⟪fvec z, fvec w⟫_ℂ =
    Complex.exp (⟪z, w⟫_ℂ - (‖z‖ ^ 2 : ℝ) / 2 - (‖w‖ ^ 2 : ℝ) / 2) := by
  rw [← fockInner_coe, fvec_coe, fvec_coe, fockInner_coherentState]

/-- The vector of a Weyl sum. -/
def sumVec {n : ℕ} (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ) : FockSpace :=
  ∑ j, c j • fvec (Complex.I • oneParticle (w j))

theorem sumVec_coe {n : ℕ} (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ) :
    (sumVec c w : FockFamily) = freeWeylSum c w := by
  rw [sumVec, lp.coeFn_sum, freeWeylSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lp.coeFn_smul, freeWeyl_vacuum, fvec_coe]

/-! ### The field on the vacuum -/

theorem field_zero (u : Lp ℂ 2 dbar) : freeField u vacuum 0 = 0 := by
  change ann dbar u 0 (vacuum 1) = 0
  rw [vacuum, Pi.single_eq_of_ne one_ne_zero, map_zero]

theorem field_one (u : Lp ℂ 2 dbar) : freeField u vacuum 1 = cre dbar u 0 (vacuum 0) := by
  change cre dbar u 0 (vacuum 0) + ann dbar u 1 (vacuum 2) = _
  rw [vacuum, Pi.single_eq_of_ne (by decide : (2 : ℕ) ≠ 0), map_zero, add_zero]

theorem field_high (u : Lp ℂ 2 dbar) (m : ℕ) : freeField u vacuum (m + 2) = 0 := by
  change cre dbar u (m + 1) (vacuum (m + 1)) + ann dbar u (m + 2) (vacuum (m + 3)) = 0
  rw [vacuum, Pi.single_eq_of_ne (Nat.succ_ne_zero m), Pi.single_eq_of_ne (Nat.succ_ne_zero _),
    map_zero, map_zero, add_zero]

theorem field_support (u : Lp ℂ 2 dbar) {m : ℕ} (hm : m ≠ 1) : freeField u vacuum m = 0 := by
  rcases m with _ | _ | m
  · exact field_zero u
  · exact absurd rfl hm
  · exact field_high u m

/-- The vector `X_G(u) Ω_G`. -/
def xvec (u : Lp ℂ 2 dbar) : FockSpace := ⟨freeField u vacuum, (memℓp_iff _).2
  (summable_of_ne_finset_zero (s := {1}) fun m hm => by
    rw [field_support u (by simpa using hm)]; simp)⟩

theorem xvec_coe (u : Lp ℂ 2 dbar) : (xvec u : FockFamily) = freeField u vacuum := rfl

theorem inner_vac : ⟪vacuum 0, vacuum 0⟫_ℂ = 1 := by
  have h := inner_coherentState 0 0 0
  rw [coherentState_zero] at h
  simpa using h

theorem inner_fvec_xvec (z u : Lp ℂ 2 dbar) :
    ⟪fvec z, xvec u⟫_ℂ = ⟪z, u⟫_ℂ * (Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) := by
  rw [lp.inner_eq_tsum, tsum_eq_single 1 fun m hm => ?_]
  · rw [fvec_coe, xvec_coe, field_one, cre, ContinuousLinearMap.adjoint_inner_right]
    have h1 := FreeCoherent.ann_curve u z 0 0
    rw [FreeCoherent.curve_zero] at h1
    have h2 := inner_coherentState z 0 0
    rw [coherentState_zero] at h2
    change ⟪ann dbar u 0 (coherentState z 1), vacuum 0⟫_ℂ = _
    rw [h1, inner_smul_left, h2]
    simp
  · rw [xvec_coe, field_support u hm, inner_zero_right]

theorem norm_xvec_sq (u : Lp ℂ 2 dbar) : ‖xvec u‖ ^ 2 = ‖u‖ ^ 2 := by
  have h : ((‖xvec u‖ ^ 2 : ℝ) : ℂ) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_norm_sq, lp.inner_eq_tsum, tsum_eq_single 1 fun m hm => ?_]
    · rw [xvec_coe, field_one]
      conv_lhs => rw [cre]
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪vacuum 0, ann dbar u 0 (cre dbar u 0 (vacuum 0))⟫_ℂ = _
      rw [ann_cre_zero, inner_smul_right, inner_vac, mul_one, ofReal_norm_sq]
    · rw [xvec_coe, field_support u hm, inner_zero_right]
  exact_mod_cast h

theorem norm_fvec (z : Lp ℂ 2 dbar) : ‖fvec z‖ ^ 2 = 1 := by
  have : ((‖fvec z‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [ofReal_norm_sq, inner_fvec, ← ofReal_norm_sq, sub_sub, add_halves, sub_self,
      Complex.exp_zero]
  exact_mod_cast this

/-- The symmetric difference quotient of the exponential vectors is close to the field vector. -/
theorem norm_quot_sub_xvec {t : ℝ} (ht : t ≠ 0) (u : Lp ℂ 2 dbar) :
    ‖(2 * Complex.I * t)⁻¹ • (fvec (Complex.I • (t : ℂ) • u) - fvec (Complex.I • ((-t : ℝ) : ℂ) • u)) -
      xvec u‖ ^ 2 ≤ t ^ 2 * ‖u‖ ^ 4 := by
  have hn : ∀ r : ℝ, ‖Complex.I • (r : ℂ) • u‖ ^ 2 = r ^ 2 * ‖u‖ ^ 2 := fun r => by
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  set e : ℝ := Real.exp (-(t ^ 2 * ‖u‖ ^ 2 / 2)) with he
  set d : ℝ := Real.exp (-(2 * (t ^ 2 * ‖u‖ ^ 2))) with hd
  have a1 : ⟪fvec (Complex.I • (t : ℂ) • u), fvec (Complex.I • ((-t : ℝ) : ℂ) • u)⟫_ℂ = (d : ℂ) := by
    rw [inner_fvec, hn, hn, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      ← ofReal_norm_sq, Complex.conj_I, Complex.conj_ofReal, hd, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination ((t : ℂ) ^ 2 * (‖u‖ : ℂ) ^ 2) * Complex.I_mul_I
  have a4 : ‖fvec (Complex.I • (t : ℂ) • u) - fvec (Complex.I • ((-t : ℝ) : ℂ) • u)‖ ^ 2 =
      2 * (1 - d) := by
    rw [@norm_sub_sq ℂ, norm_fvec, norm_fvec, a1]
    simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]; ring
  have a5 : ⟪(2 * Complex.I * (t : ℂ))⁻¹ • (fvec (Complex.I • (t : ℂ) • u) -
      fvec (Complex.I • ((-t : ℝ) : ℂ) • u)), xvec u⟫_ℂ = ((‖u‖ ^ 2 * e : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_sub_left, inner_fvec_xvec, inner_fvec_xvec, hn, hn, neg_sq, ← he,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, ← ofReal_norm_sq, map_inv₀,
      map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, map_ofNat]
    push_cast
    field_simp
    ring
  rw [@norm_sub_sq ℂ, norm_smul, mul_pow, a4, a5, norm_xvec_sq, norm_inv, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, inv_pow, mul_pow, sq_abs]
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re, Complex.norm_ofNat]
  have h1 : 1 - e ≤ t ^ 2 * ‖u‖ ^ 2 / 2 := by
    have := Real.add_one_le_exp (-(t ^ 2 * ‖u‖ ^ 2 / 2)); linarith
  have h0 : 1 - d ≤ 2 * (t ^ 2 * ‖u‖ ^ 2) := by
    have := Real.add_one_le_exp (-(2 * (t ^ 2 * ‖u‖ ^ 2))); linarith
  have ht2 : 0 < t ^ 2 := by positivity
  have h2 : (2 ^ 2 * t ^ 2)⁻¹ * (2 * (1 - d)) ≤ ‖u‖ ^ 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖u‖)]

end LandauDrag.StaticProof
