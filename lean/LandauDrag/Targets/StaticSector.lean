-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.StaticCurve

@[expose] public section

/-!
# The Gaussian law in one sector

Section 2.3 of the paper for one box, one centre and one number `n` of particles in the box: the
characteristic function and the second moment of the box field in a vector `ξ` of this sector, up to
the error `secErr`, which is small after the sum over `n` and the average over boxes and centres.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

namespace Sector

open LinearAux
open FieldProof (Below vec)

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- The error of one sector: the spread of the coherent coordinate, the approximate annihilation and
the error of the linearisation. -/
def secErr (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ)
    (g : (Fin 3 → ℝ) → ℝ) (n : ℕ) (ξ : H (L := L) N) : ℝ≥0∞ :=
  (∫⁻ z : ℂ, ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
      normSqF (coherent (mode E β 0) z ξ)) +
    (∫⁻ z in {z : ℂ | ‖z‖ ^ 2 ≤ 2 * n}, ENNReal.ofReal Real.pi⁻¹ *
      normSqF (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ))) +
    ENNReal.ofReal (D * (n / (D * E ^ 3) - 1) ^ 2 * ‖ξ‖ ^ 2 + ‖ξ + nPlus E β N ξ‖ ^ 2 / D)

/-! ### Elementary inequalities -/

theorem young2 {x y η : ℝ} (hη : 0 < η) : 2 * x * y ≤ η * x ^ 2 + η⁻¹ * y ^ 2 := by
  have h : η * x ^ 2 + η⁻¹ * y ^ 2 - 2 * x * y = η * (x - y * η⁻¹) ^ 2 := by
    field_simp
    ring
  have h1 : 0 ≤ η * (x - y * η⁻¹) ^ 2 := by positivity
  linarith

theorem ofReal_five {r a b c d e : ℝ} (h : r ≤ a + b + c + d + e) :
    ENNReal.ofReal r ≤ ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d +
      ENNReal.ofReal e :=
  (ENNReal.ofReal_le_ofReal h).trans <| ENNReal.ofReal_add_le.trans <| add_le_add_left
    (ENNReal.ofReal_add_le.trans <| add_le_add_left (ENNReal.ofReal_add_le.trans <|
      add_le_add_left ENNReal.ofReal_add_le _) _) _

theorem ofReal_six {r a b c d e f : ℝ} (h : r ≤ a + b + c + d + e + f) :
    ENNReal.ofReal r ≤ ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d +
      ENNReal.ofReal e + ENNReal.ofReal f :=
  (ENNReal.ofReal_le_ofReal h).trans <| ENNReal.ofReal_add_le.trans <| add_le_add_left
    (ofReal_five le_rfl) _

/-- Two exponentials of nonpositive numbers. -/
theorem exp_diff {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.exp (-(s / 2)) - Real.exp (-(t / 2))| ≤ |s - t| ∧
      |Real.exp (-(s / 2)) - Real.exp (-(t / 2))| ≤ 1 := by
  have h1 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      0 ≤ Real.exp (-(x / 2)) - Real.exp (-(y / 2)) ∧
        Real.exp (-(x / 2)) - Real.exp (-(y / 2)) ≤ y - x := by
    intro x y hx hxy
    have h2 : Real.exp (-(y / 2)) ≤ Real.exp (-(x / 2)) := Real.exp_le_exp.2 (by linarith)
    refine ⟨sub_nonneg.2 h2, ?_⟩
    have h3 : Real.exp (-(y / 2)) = Real.exp (-(x / 2)) * Real.exp (-((y - x) / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 : 1 - (y - x) / 2 ≤ Real.exp (-((y - x) / 2)) := by
      have := Real.add_one_le_exp (-((y - x) / 2))
      linarith
    have h5 : Real.exp (-(x / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h6 := Real.exp_pos (-(x / 2))
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h4 h6.le,
      mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ (y - x) / 2)]
  have h7 : ∀ {x : ℝ}, 0 ≤ x → 0 < Real.exp (-(x / 2)) ∧ Real.exp (-(x / 2)) ≤ 1 := fun hx =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
  constructor
  · rcases le_total s t with h | h
    · obtain ⟨h2, h3⟩ := h1 hs h
      rw [abs_of_nonneg h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact h3
    · obtain ⟨h2, h3⟩ := h1 ht h
      rw [abs_sub_comm, abs_of_nonneg h2, abs_of_nonneg (sub_nonneg.2 h)]
      exact h3
  · rw [abs_le]
    obtain ⟨h2, h3⟩ := h7 hs
    obtain ⟨h4, h5⟩ := h7 ht
    constructor <;> linarith

/-- A quantity that is small for `|a| ≤ δ` and bounded by `M` is small up to a multiple of `a²`. -/
theorem split_small {x e M δ a : ℝ} (hδ : 0 < δ) (he : 0 ≤ e) (hM : 0 ≤ M)
    (h1 : |a| ≤ δ → x ≤ e) (h2 : x ≤ M) : x ≤ e + M * (δ⁻¹ ^ 2 * a ^ 2) := by
  by_cases h : |a| ≤ δ
  · have : 0 ≤ M * (δ⁻¹ ^ 2 * a ^ 2) := by positivity
    linarith [h1 h]
  · have h3 : 1 ≤ δ⁻¹ ^ 2 * a ^ 2 := by
      rw [← mul_pow, ← sq_abs, abs_mul, abs_of_pos (inv_pos.2 hδ)]
      have h4 : 1 ≤ δ⁻¹ * |a| := by
        rw [inv_mul_eq_div, one_le_div hδ]
        exact (not_le.1 h).le
      exact one_le_pow₀ h4
    nlinarith

/-- Outside the region `|z|² ≤ 2n` one of the two spreads is large. -/
theorem tail_weight {t n S : ℝ} (hS : 0 < S) (h : 2 * n < t) :
    1 ≤ 2 * (t / S - 1) ^ 2 + 8 * (n / S - 1) ^ 2 := by
  have h1 : 2 * (n / S) < t / S := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right h hS
  nlinarith [sq_nonneg ((t / S - 1) + 2 * (n / S - 1))]

/-! ### The characteristic function in one sector -/

section Char

variable {X : BoxChoice} {τ : (Fin 3 → ℕ) → ℝ} {D : ℝ} {E : ℕ} {β : Fin 3 → ℕ}
  {g : (Fin 3 → ℝ) → ℝ} {n : ℕ} {V η δ : ℝ}

/-- The pointwise bound in the coherent parameter. -/
theorem char_point (hu : ‖mode (L := L) E β 0‖ = 1) (hg : IsTest g) (hS : 0 < D * (E : ℝ) ^ 3)
    (hV : 0 ≤ V) (hη : 0 < η) (hδ : 0 < δ)
    (hs : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 2 * n → splitAnn X τ D E β g z + splitCre X τ D E β g z =
      (z / (√(D * E ^ 3) : ℝ)) • boxOrbital (L := L) E β g)
    (hw : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 2 * n → ‖splitAnn (L := L) X τ D E β g z‖ ^ 2 -
      ‖splitCre (L := L) X τ D E β g z‖ ^ 2 = boxVar L X τ D E β g z)
    (hw0 : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 2 * n → 0 ≤ boxVar L X τ D E β g z)
    (hlim : ∀ z : ℂ, |‖z‖ ^ 2 / (D * E ^ 3) - 1| ≤ δ → |boxVar L X τ D E β g z - V| ≤ η)
    {ξ : H (L := L) N} (hξ : IsBosonic volume ξ) (z : ℂ) :
    ‖innerF (coherent (mode E β 0) z ξ) (coherent (mode E β 0) z (boxExp D g 1 ξ)) -
        ((Real.exp (-(V / 2)) * normF (coherent (mode E β 0) z ξ) ^ 2 : ℝ) : ℂ)‖ₑ ≤
      ENNReal.ofReal (3 * η) * normSqF (coherent (mode E β 0) z ξ) +
        ENNReal.ofReal η * normSqF (coherent (mode E β 0) z (boxExp D g 1 ξ)) +
        ENNReal.ofReal (δ⁻¹ ^ 2 + 2 * (η⁻¹ + 1)) *
          (ENNReal.ofReal ((‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
            normSqF (coherent (mode E β 0) z ξ)) +
        ENNReal.ofReal (8 * (η⁻¹ + 1) * (n / (D * E ^ 3) - 1) ^ 2) *
          normSqF (coherent (mode E β 0) z ξ) +
        ENNReal.ofReal η⁻¹ *
          (∫⁻ s in Set.Ioc (0 : ℝ) 1, normSqF (rho D E β g z (boxExp D g s ξ))) +
        ENNReal.ofReal η⁻¹ * {z : ℂ | ‖z‖ ^ 2 ≤ 2 * n}.indicator (fun z =>
          normSqF (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ))) z := by
  have hb0 : Below N (coherent (mode E β 0) z ξ) := below_coherent _ z _
  have hb1 : Below N (coherent (mode E β 0) z (boxExp D g 1 ξ)) := below_coherent _ z _
  have hbc : Below (N + 1) (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ)) := hb0.low
  have hx0 := normF_nonneg (coherent (mode E β 0) z ξ)
  have hx1 := normF_nonneg (coherent (mode E β 0) z (boxExp D g 1 ξ))
  have hxc := normF_nonneg (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ))
  have hI : 0 ≤ ∫ s in (0 : ℝ)..1, normF (rho D E β g z (boxExp D g s ξ)) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
  have hη' : 0 < η⁻¹ := inv_pos.2 hη
  rw [← ofReal_norm, ← ofReal_time D E β hg z ξ, normSqF_eq_sq hb0, normSqF_eq_sq hb1,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hη.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hη'.le]
  by_cases hz : ‖z‖ ^ 2 ≤ 2 * n
  · rw [Set.indicator_of_mem (show z ∈ {z : ℂ | ‖z‖ ^ 2 ≤ 2 * n} from hz), normSqF_eq_sq hbc,
      ← ENNReal.ofReal_mul hη'.le]
    refine ofReal_six ?_
    have h1 := curve_region hu hg (hs z hz) (hw z hz) (hw0 z hz) hξ
    have h2 := time_young D E β hg z ξ (normF (coherent (mode E β 0) z ξ)) hη
    have h3 := young2 (x := normF (coherent (mode E β 0) z ξ))
      (y := normF (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ))) hη
    have h4 := split_small (x := |Real.exp (-(boxVar L X τ D E β g z / 2)) - Real.exp (-(V / 2))|)
      (M := 1) hδ hη.le zero_le_one (fun h => ((exp_diff (hw0 z hz) hV).1.trans (hlim z h)))
      (exp_diff (hw0 z hz) hV).2
    set x0 := normF (coherent (mode E β 0) z ξ)
    set x1 := normF (coherent (mode E β 0) z (boxExp D g 1 ξ))
    set xc := normF (boxAnn X τ D E β g z (coherent (mode E β 0) z ξ))
    set a := ‖z‖ ^ 2 / (D * E ^ 3) - 1
    set b := (n : ℝ) / (D * E ^ 3) - 1
    set w := boxVar L X τ D E β g z
    have h5 : ‖((Real.exp (-(w / 2)) * x0 ^ 2 : ℝ) : ℂ) - ((Real.exp (-(V / 2)) * x0 ^ 2 : ℝ) : ℂ)‖ ≤
        (η + 1 * (δ⁻¹ ^ 2 * a ^ 2)) * x0 ^ 2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul,
        abs_of_nonneg (sq_nonneg x0)]
      exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    have h6 := norm_sub_le_norm_sub_add_norm_sub
      (innerF (coherent (mode E β 0) z ξ) (coherent (mode E β 0) z (boxExp D g 1 ξ)))
      ((Real.exp (-(w / 2)) * x0 ^ 2 : ℝ) : ℂ) ((Real.exp (-(V / 2)) * x0 ^ 2 : ℝ) : ℂ)
    have h7 : 0 ≤ η * x1 ^ 2 := by positivity
    have h8 : 0 ≤ 2 * (η⁻¹ + 1) * (a ^ 2 * x0 ^ 2) := by positivity
    have h9 : 0 ≤ 8 * (η⁻¹ + 1) * b ^ 2 * x0 ^ 2 := by positivity
    refine h6.trans ((add_le_add h1 h5).trans ?_)
    linarith
  · rw [Set.indicator_of_notMem (show z ∉ {z : ℂ | ‖z‖ ^ 2 ≤ 2 * n} from hz), mul_zero, add_zero]
    refine ofReal_five ?_
    have h1 := norm_innerF_le hb0 hb1
    have h2 := young (x := normF (coherent (mode E β 0) z (boxExp D g 1 ξ)))
      (y := normF (coherent (mode E β 0) z ξ)) hη
    have h3 := tail_weight hS (not_le.1 hz)
    set x0 := normF (coherent (mode E β 0) z ξ)
    set x1 := normF (coherent (mode E β 0) z (boxExp D g 1 ξ))
    set a := ‖z‖ ^ 2 / (D * E ^ 3) - 1
    set b := (n : ℝ) / (D * E ^ 3) - 1
    set I := ∫ s in (0 : ℝ)..1, normF (rho D E β g z (boxExp D g s ξ)) ^ 2
    have h5 : ‖((Real.exp (-(V / 2)) * x0 ^ 2 : ℝ) : ℂ)‖ ≤ x0 ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h6 : Real.exp (-(V / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      exact mul_le_of_le_one_left (sq_nonneg _) h6
    have h6 : (η⁻¹ + 1) * x0 ^ 2 * 1 ≤ (η⁻¹ + 1) * x0 ^ 2 * (2 * a ^ 2 + 8 * b ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h7 : 0 ≤ 3 * η * x0 ^ 2 := by positivity
    have h8 : 0 ≤ δ⁻¹ ^ 2 * (a ^ 2 * x0 ^ 2) := by positivity
    have h9 : 0 ≤ η⁻¹ * I := mul_nonneg hη'.le hI
    refine (norm_sub_le _ _).trans ((add_le_add h1 h5).trans ?_)
    linarith

end Char

end Sector

end LandauDrag
