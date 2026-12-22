-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.GasesGround
public import LandauDrag.Targets.EvolutionField

@[expose] public section

/-!
# A trial function for the hard core

The smooth periodic function `g(x) = ∑_b (1 - cos (2 π x_b / L))` is comparable to the squared
distance from the origin. A product of smooth steps in `g(x_i - x_j)` is a symmetric trial function
for the hard core. It is not zero if the particles fit on a grid of spacing `2 r`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace LandauDrag.GasFacts

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- The function `∑_b (1 - cos (2 π x_b / L))` on the torus. -/
def gap (x : Torus L) : ℝ := ∑ b, (1 - ((AddCircle.toCircle (x b) : Circle) : ℂ).re)

omit [Fact (0 < L)] in
theorem gap_toTorus (y : Fin 3 → ℝ) :
    gap (toTorus y : Torus L) = ∑ b, (1 - Real.cos (2 * Real.pi / L * y b)) := by
  refine Finset.sum_congr rfl fun b _ => ?_
  change 1 - ((AddCircle.toCircle (y b : AddCircle L) : Circle) : ℂ).re = _
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

omit [Fact (0 < L)] in
theorem continuous_gap : Continuous (gap : Torus L → ℝ) := by
  refine Evo.isOpenQuotientMap_toTorus.isQuotientMap.continuous_iff.2 ?_
  have h : (gap : Torus L → ℝ) ∘ toTorus =
      fun y => ∑ b, (1 - Real.cos (2 * Real.pi / L * y b)) := funext gap_toTorus
  rw [h]
  fun_prop

/-- A representative of smallest modulus. -/
theorem exists_small_rep (c : AddCircle L) :
    ∃ t : ℝ, c = (t : AddCircle L) ∧ |t| = ‖c‖ ∧ |t| ≤ L / 2 := by
  have hL : 0 < L := Fact.out
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
  have h1 : |y - round (L⁻¹ * y) * L| = ‖(y : AddCircle L)‖ := (AddCircle.norm_eq L).symm
  refine ⟨y - round (L⁻¹ * y) * L, ?_, h1, ?_⟩
  · change (y : AddCircle L) = _
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨round (L⁻¹ * y), by rw [zsmul_eq_mul]; ring⟩
  · rw [h1]
    have h2 := AddCircle.norm_le_half_period L (x := (y : AddCircle L)) hL.ne'
    rwa [abs_of_pos hL] at h2

theorem gap_coord (c : AddCircle L) :
    8 * ‖c‖ ^ 2 / L ^ 2 ≤ 1 - ((AddCircle.toCircle c : Circle) : ℂ).re ∧
      1 - ((AddCircle.toCircle c : Circle) : ℂ).re ≤ 2 * Real.pi ^ 2 * ‖c‖ ^ 2 / L ^ 2 := by
  have hL : 0 < L := Fact.out
  obtain ⟨t, rfl, h1, h2⟩ := exists_small_rep c
  rw [← h1, sq_abs, AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have h3 : |2 * Real.pi / L * t| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / L)]
    calc 2 * Real.pi / L * |t| ≤ 2 * Real.pi / L * (L / 2) := by gcongr
      _ = Real.pi := by field_simp
  have h4 := Real.cos_le_one_sub_mul_cos_sq h3
  have h5 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / L * t)
  constructor
  · have h6 : 2 / Real.pi ^ 2 * (2 * Real.pi / L * t) ^ 2 = 8 * t ^ 2 / L ^ 2 := by
      field_simp; ring
    linarith
  · have h6 : (2 * Real.pi / L * t) ^ 2 / 2 = 2 * Real.pi ^ 2 * t ^ 2 / L ^ 2 := by
      field_simp
    linarith

theorem gap_bounds (x y : Torus L) :
    8 * torusDist x y ^ 2 / L ^ 2 ≤ gap (x - y) ∧
      gap (x - y) ≤ 2 * Real.pi ^ 2 * torusDist x y ^ 2 / L ^ 2 := by
  have h : torusDist x y ^ 2 = ∑ b, ‖(x - y) b‖ ^ 2 := by
    rw [torusDist, eucl, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  rw [h, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun b _ => (gap_coord _).1, Finset.sum_le_sum fun b _ => (gap_coord _).2⟩

/-- The product of smooth steps in the pair distances. -/
def hardTrial (A : ℝ) (x : Config L N) : ℂ :=
  ((∏ i, ∏ j, if i = j then 1 else Real.smoothTransition (gap (x i - x j) - A) : ℝ) : ℂ)

omit [Fact (0 < L)] in
theorem hardTrial_ne_zero {A : ℝ} {x : Config L N} :
    hardTrial A x ≠ 0 ↔ ∀ i j, i ≠ j → A < gap (x i - x j) := by
  rw [hardTrial, Complex.ofReal_ne_zero, Finset.prod_ne_zero_iff]
  refine forall_congr' fun i => ?_
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_imp_iff]
  refine forall_congr' fun j => ?_
  by_cases h : i = j
  · simp [h]
  · simp only [h, ite_false, ne_eq, not_false_eq_true, true_imp_iff]
    rw [Real.smoothTransition.zero_iff_nonpos, not_le, sub_pos]

omit [Fact (0 < L)] in
theorem contDiff_hardTrial (A : ℝ) :
    ContDiff ℝ ∞ fun y : Fin N → Fin 3 → ℝ => hardTrial A (wrap y : Config L N) := by
  have h1 : ∀ (y : Fin N → Fin 3 → ℝ) (i j : Fin N), gap ((wrap y : Config L N) i - wrap y j) =
      ∑ b, (1 - Real.cos (2 * Real.pi / L * (y i b - y j b))) := fun y i j => by
    have h2 : (wrap y : Config L N) i - wrap y j = toTorus fun b => y i b - y j b := by
      funext b; exact (AddCircle.coe_sub ..).symm
    rw [h2, gap_toTorus]
  simp only [hardTrial, h1]
  have h3 : ContDiff ℝ ∞ fun y : Fin N → Fin 3 → ℝ => ∏ i, ∏ j, if i = j then (1 : ℝ) else
      Real.smoothTransition (∑ b, (1 - Real.cos (2 * Real.pi / L * (y i b - y j b))) - A) := by
    refine contDiff_prod fun i _ => contDiff_prod fun j _ => ?_
    by_cases h : i = j
    · simp only [h, ite_true]; exact contDiff_const
    · simp only [h, ite_false]
      refine Real.smoothTransition.contDiff.comp ?_
      fun_prop
  exact Complex.ofRealCLM.contDiff.comp h3

theorem isTrial_hardTrial {A r : ℝ} (hA : 2 * Real.pi ^ 2 * r ^ 2 / L ^ 2 < A) :
    IsTrial (.hardCore r) (hardTrial A : Config L N → ℂ) where
  smooth := contDiff_hardTrial A
  support := by
    have hL : 0 < L := Fact.out
    have hcl : IsClosed {x : Config L N | ∀ i j, i ≠ j → A ≤ gap (x i - x j)} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const
        (continuous_gap.comp ((continuous_apply i).sub (continuous_apply j)))
    have h1 : tsupport (hardTrial A : Config L N → ℂ) ⊆
        {x : Config L N | ∀ i j, i ≠ j → A ≤ gap (x i - x j)} :=
      closure_minimal (fun x hx i j hij => (hardTrial_ne_zero.1 hx i j hij).le) hcl
    intro x hx i j hij
    by_contra h
    have h2 : torusDist (x i) (x j) ≤ r := not_lt.1 h
    have h3 := (gap_bounds (x i) (x j)).2
    have h0 : 0 ≤ torusDist (x i) (x j) := Real.sqrt_nonneg _
    have h4 : 2 * Real.pi ^ 2 * torusDist (x i) (x j) ^ 2 / L ^ 2 ≤
        2 * Real.pi ^ 2 * r ^ 2 / L ^ 2 := by gcongr
    linarith [h1 hx i j hij]
  symmetric σ x := by
    simp only [hardTrial]
    congr 1
    rw [← Equiv.prod_comp σ fun i => ∏ j, if i = j then (1 : ℝ) else
      Real.smoothTransition (gap (x i - x j) - A)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Equiv.prod_comp σ fun j => if σ i = j then (1 : ℝ) else
      Real.smoothTransition (gap (x (σ i) - x j) - A)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [σ.injective.eq_iff]

/-- Particles on a grid with `m` points in each direction. -/
theorem exists_grid {m : ℕ} (hm : 0 < m) (hN : N ≤ m ^ 3) :
    ∃ x : Config L N, ∀ i j, i ≠ j → L / m ≤ torusDist (x i) (x j) := by
  have hL : 0 < L := Fact.out
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨e⟩ : Nonempty (Fin N ↪ (Fin 3 → Fin m)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hN)
  refine ⟨fun i b => ((L / m * (e i b : ℕ) : ℝ) : AddCircle L), fun i j hij => ?_⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 fun h => hij (e.injective h)
  have h1 := Evo.abs_le_eucl (fun a => ‖((L / m * (e i a : ℕ) : ℝ) : AddCircle L) -
    ((L / m * (e j a : ℕ) : ℝ) : AddCircle L)‖) b
  refine le_trans ?_ ((le_abs_self _).trans h1)
  rw [← AddCircle.coe_sub, AddCircle.norm_eq' L hL]
  set k : ℤ := ((e i b : ℕ) : ℤ) - ((e j b : ℕ) : ℤ) with hk
  have h2 : L⁻¹ * (L / m * (e i b : ℕ) - L / m * (e j b : ℕ)) = (k : ℝ) / m := by
    rw [hk]; push_cast; field_simp
  rw [h2]
  set q : ℤ := round ((k : ℝ) / m) with hq
  have h3 : k - m * q ≠ 0 := fun h => by
    have hd : (m : ℤ) ∣ k := ⟨q, by linarith⟩
    have hi := (e i b).2
    have hj := (e j b).2
    have hk0 : k = 0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
    exact hb (Fin.ext (by omega))
  have h4 : (1 : ℝ) ≤ |(k : ℝ) - m * q| := by exact_mod_cast Int.one_le_abs h3
  have h5 : |(k : ℝ) / m - q| = |(k : ℝ) - m * q| / m := by
    rw [← abs_of_pos hm', ← abs_div, abs_of_pos hm']
    congr 1
    field_simp
  rw [h5, div_eq_mul_one_div]
  gcongr

/-- A ground vector of the hard core exists if the particles fit with distances `2 r`. -/
theorem exists_isGround_hard {r : ℝ} (hr : 0 < r)
    (hc : IsCompactOperator (LandauDrag.resolvent L (.hardCore r) N)) {x : Config L N}
    (hx : ∀ i j, i ≠ j → 2 * r ≤ torusDist (x i) (x j)) :
    ∃ Ω : H (L := L) N, IsGround (.hardCore r) Ω := by
  have hL : 0 < L := Fact.out
  have hrL : 0 < r ^ 2 / L ^ 2 := by positivity
  have hpi : Real.pi ^ 2 < 10 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  have hA : 2 * Real.pi ^ 2 * r ^ 2 / L ^ 2 < 25 * (r ^ 2 / L ^ 2) := by
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) hrL
  have htr : IsTrial (.hardCore r) (hardTrial (25 * (r ^ 2 / L ^ 2)) : Config L N → ℂ) :=
    isTrial_hardTrial hA
  have hne : hardTrial (25 * (r ^ 2 / L ^ 2)) x ≠ 0 := hardTrial_ne_zero.2 fun i j hij => by
    refine lt_of_lt_of_le ?_ (gap_bounds (x i) (x j)).1
    calc 25 * (r ^ 2 / L ^ 2) < 8 * (2 * r) ^ 2 / L ^ 2 := by
          rw [show 8 * (2 * r) ^ 2 / L ^ 2 = 32 * (r ^ 2 / L ^ 2) by ring]
          linarith
      _ ≤ _ := by gcongr; exact hx i j hij
  obtain ⟨w, hw⟩ := exists_graph (regular_hardCore r) htr
  refine exists_isGround hc (mem_formDomain_of_graph htr hw) fun h0 => hne ?_
  have h1 := hw.1
  rw [h0] at h1
  have h2 : (hardTrial (25 * (r ^ 2 / L ^ 2)) : Config L N → ℂ) =ᵐ[
      Measure.pi fun _ : Fin N => (volume : Measure (Torus L))] fun _ => 0 :=
    h1.symm.trans (Lp.coeFn_zero _ _ _)
  exact congrFun ((Continuous.ae_eq_iff_eq _ htr.continuous continuous_const).1 h2) x

end LandauDrag.GasFacts
