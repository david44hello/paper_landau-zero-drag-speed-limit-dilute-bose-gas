-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.StaticSetup
public import LandauDrag.Targets.FockAlgebra
public import LandauDrag.Targets.EvolutionField

@[expose] public section

/-!
# The Neumann coefficients of a test far from the faces of its box

The inner products of a translated test with the modes of a box are integrals over `ℝ³` with real
cosines, and their squares sum to the integral of the square of the test.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Cov

/-- The corner of the box `β`. -/
def corner (E : ℕ) (β : Fin 3 → ℕ) : Fin 3 → ℝ := fun b => -(1 / 2) + (E : ℝ) * β b

/-- The Neumann coefficient of the test `f` with centre at `w` in the cube `[0, E]³`. -/
def coef (E : ℕ) (w : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℕ) : ℝ :=
  ∫ x : Fin 3 → ℝ, f x * ∏ a, cosR E (q a) (x a + w a)

/-- The point `w` has distance more than `√E` from the faces of `[0, E]³`. -/
def Inside (E : ℕ) (w : Fin 3 → ℝ) : Prop := ∀ b, √(E : ℝ) < w b ∧ w b < E - √(E : ℝ)

theorem inside_of_centres {E : ℕ} {β : Fin 3 → ℕ} {y : Fin 3 → ℝ} (hy : y ∈ centres E β) :
    Inside E (y - corner E β) := fun b => by
  have h := hy b
  simp only [Pi.sub_apply, corner]
  constructor <;> linarith [h.1, h.2]

variable {L : ℝ} [Fact (0 < L)] {E k : ℕ} {β : Fin 3 → ℕ} {y : Fin 3 → ℝ} {R : ℝ}
  {f : (Fin 3 → ℝ) → ℝ}

/-- The support of the translated test lies in the cube. -/
theorem mem_of_ne_zero (hRE : R < √(E : ℝ)) (hy : y ∈ centres E β)
    (hf : ∀ x, R < eucl x → f x = 0) {u : Fin 3 → ℝ} (hu : f (u - y) ≠ 0) (a : Fin 3) :
    u a ∈ Set.Ico (-(1 / 2) + (E : ℝ) * β a) (-(1 / 2) + (E : ℝ) * (β a + 1)) := by
  have h1 : eucl (u - y) ≤ R := not_lt.1 fun h => hu (hf _ h)
  have h2 := abs_le.1 ((Evo.abs_le_eucl (u - y) a).trans h1)
  rw [Pi.sub_apply] at h2
  have h3 := hy a
  exact ⟨by linarith [h2.1, h3.1], by linarith [h2.2, h3.2]⟩

theorem rep_mem (x : AddCircle L) : rep x ∈ Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L) :=
  (AddCircle.equivIco L (-(1 / 2)) x).2

theorem periodize_shift (hRE : R < √(E : ℝ)) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) (hf : ∀ x, R < eucl x → f x = 0) (x : Torus L) :
    periodize (shift f y) x = f ((fun a => rep (x a)) - y) := by
  have hL0 : 0 < L := Fact.out
  rw [periodize, tsum_eq_single 0]
  · rw [shift]
    congr 2
    funext a
    simp
  · intro z hz
    by_contra h
    refine hz (funext fun a => ?_)
    have h1 := arc_subset hL (hβ a) (mem_of_ne_zero hRE hy hf (u := fun a => rep (x a) + L * z a) h a)
    have h2 := rep_mem (x a)
    simp only [Set.mem_Ico] at h1 h2
    have h3 : L * z a < L * 1 := by linarith [h1.2, h2.1]
    have h4 : L * (-1) < L * z a := by linarith [h1.1, h2.2]
    have h5 := lt_of_mul_lt_mul_left h3 hL0.le
    have h6 := lt_of_mul_lt_mul_left h4 hL0.le
    have h7 : z a < 1 := by exact_mod_cast h5
    have h8 : -1 < z a := by exact_mod_cast h6
    have h9 : z a = 0 := by omega
    exact h9

/-- The parametrisation of a box by the cube `[0, E)³`. -/
theorem measurePreserving_cell (hL : L = E * k) (hβ : ∀ b, β b < k) :
    MeasurePreserving (fun (s : Fin 3 → ℝ) (a : Fin 3) => arcMap L E (β a) (s a))
      (volume.restrict (Set.univ.pi fun _ : Fin 3 => Set.Ico (0 : ℝ) E))
      (volume.restrict (cell L E β)) := by
  have h1 := measurePreserving_pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) E))
    (fun a : Fin 3 => (volume : Measure (AddCircle L)).restrict (arc L E (β a)))
    (f := fun a => arcMap L E (β a)) fun a => measurePreserving_arcMap hL (hβ a)
  rw [← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi] at h1
  have h2 : cell L E β = Set.univ.pi fun a => arc L E (β a) := by
    ext x; rw [mem_cell_iff, Set.mem_univ_pi]
  rw [h2]
  exact h1

/-- An integral over a box as an integral over `ℝ³`. -/
theorem integral_cell (hL : L = E * k) (hβ : ∀ b, β b < k) {G : (Fin 3 → ℝ) → ℂ}
    (hG : Measurable G) (hG0 : ∀ u, G u ≠ 0 → ∀ a, u a ∈ Set.Ico (0 : ℝ) E) :
    ∫ x in cell L E β, G ((fun a => rep (x a)) - corner E β) = ∫ u, G u := by
  have h := measurePreserving_cell (L := L) hL hβ
  have hm : Measurable fun x : Torus L => G ((fun a => rep (x a)) - corner E β) :=
    hG.comp ((measurable_pi_iff.2 fun a => measurable_rep.comp (measurable_pi_apply a)).sub
      measurable_const)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
  have h1 : ∫ s in Set.univ.pi fun _ : Fin 3 => Set.Ico (0 : ℝ) E,
      G ((fun a => rep (arcMap L E (β a) (s a))) - corner E β) =
      ∫ s in Set.univ.pi fun _ : Fin 3 => Set.Ico (0 : ℝ) E, G s := by
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun s hs => ?_
    refine congrArg G ?_
    funext a
    rw [Pi.sub_apply, rep_arcMap hL (hβ a) (hs a (Set.mem_univ a)), corner]
    ring
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
  by_contra h2
  exact hu fun a _ => hG0 u h2 a

theorem isTest_shift (hf : IsTest f) (y : Fin 3 → ℝ) : IsTest (shift f y) := by
  refine ⟨hf.1.comp (contDiff_id.sub contDiff_const), ?_⟩
  have h : shift f y = f ∘ (Homeomorph.addRight (-y)) := by
    funext x; simp [shift, sub_eq_add_neg]
  rw [h]
  exact hf.2.comp_homeomorph _

theorem memLp_test (hf : IsTest f) (y : Fin 3 → ℝ) :
    MemLp (fun x : Torus L => (periodize (shift f y) x : ℂ)) 2 volume := by
  have hc := Evo.continuous_periodize' (L := L) (isTest_shift hf y)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound (Complex.continuous_ofReal.comp hc).aestronglyMeasurable C
    (Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real]
  exact hC x (Set.mem_univ x)

theorem testOrbital_coe (hf : IsTest f) (hRE : R < √(E : ℝ)) (hL : L = E * k)
    (hβ : ∀ b, β b < k) (hy : y ∈ centres E β) (hf0 : ∀ x, R < eucl x → f x = 0) :
    (testOrbital (L := L) (shift f y) : Torus L → ℂ) =ᵐ[volume]
      fun x => (f ((fun a => rep (x a)) - y) : ℂ) := by
  filter_upwards [toL2_coe (memLp_test (L := L) hf y)] with x hx
  rw [testOrbital, hx, periodize_shift hRE hL hβ hy hf0]

theorem not_cell (hRE : R < √(E : ℝ)) (hy : y ∈ centres E β)
    (hf0 : ∀ x, R < eucl x → f x = 0) {x : Torus L} (hx : x ∉ cell L E β) :
    f ((fun a => rep (x a)) - y) = 0 := by
  by_contra h
  exact hx fun a => mem_of_ne_zero hRE hy hf0 (u := fun a => rep (x a)) h a

theorem cube_of_ne_zero (hRE : R < √(E : ℝ)) (hy : y ∈ centres E β)
    (hf0 : ∀ x, R < eucl x → f x = 0) {u : Fin 3 → ℝ} (hu : f (u - (y - corner E β)) ≠ 0)
    (a : Fin 3) : u a ∈ Set.Ico (0 : ℝ) E := by
  rw [show u - (y - corner E β) = (u + corner E β) - y by abel] at hu
  have h := mem_of_ne_zero hRE hy hf0 hu a
  simp only [Pi.add_apply, corner, Set.mem_Ico] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **The Neumann coefficients are integrals over `ℝ³`.** -/
theorem inner_mode_test (hf : IsTest f) (hRE : R < √(E : ℝ)) (hL : L = E * k)
    (hβ : ∀ b, β b < k) (hy : y ∈ centres E β) (hf0 : ∀ x, R < eucl x → f x = 0)
    (q : Fin 3 → ℕ) :
    ⟪mode (L := L) E β q, testOrbital (shift f y)⟫_ℂ = (coef E (y - corner E β) f q : ℂ) := by
  set w := y - corner E β with hw
  set G : (Fin 3 → ℝ) → ℂ := fun u => ((f (u - w) * ∏ a, cosR E (q a) (u a) : ℝ) : ℂ) with hG
  have hcos : Continuous fun u : Fin 3 → ℝ => ∏ a, cosR E (q a) (u a) :=
    continuous_finsetProd _ fun a _ => (continuous_cosR E (q a)).comp (continuous_apply a)
  have hGc : Continuous G := Complex.continuous_ofReal.comp
    ((hf.1.continuous.comp (continuous_id.sub continuous_const)).mul hcos)
  have h1 : ⟪mode (L := L) E β q, testOrbital (shift f y)⟫_ℂ =
      ∫ x in cell L E β, G ((fun a => rep (x a)) - corner E β) := by
    rw [L2.inner_def, ← integral_indicator (measurableSet_cell _ _)]
    refine integral_congr_ae ?_
    filter_upwards [mode_coe (L := L) E β q, testOrbital_coe (L := L) hf hRE hL hβ hy hf0]
      with x h2 h3
    rw [h2, h3, cosine_eq_prod]
    by_cases hx : x ∈ cell L E β
    · rw [Set.indicator_of_mem hx, hG]
      have h4 : ∀ a, arcCos L E (β a) (q a) (x a) =
          ((cosR E (q a) (rep (x a) - (-(1 / 2) + E * β a)) : ℝ) : ℂ) := fun a => by
        rw [arcCos, Set.indicator_of_mem (mem_cell_iff.1 hx a)]
      rw [Finset.prod_congr rfl fun a _ => h4 a, ← Complex.ofReal_prod, RCLike.inner_apply,
        Complex.conj_ofReal, ← Complex.ofReal_mul]
      simp only [hw, Pi.sub_apply, corner]
      congr 3
      funext a
      simp only [Pi.sub_apply]
      ring
    · rw [Set.indicator_of_notMem hx, not_cell hRE hy hf0 hx, Complex.ofReal_zero, inner_zero_right]
  rw [h1, integral_cell hL hβ hGc.measurable]
  · rw [hG, integral_complex_ofReal, coef]
    congr 1
    rw [← integral_add_right_eq_self (μ := volume) _ w]
    simp only [add_sub_cancel_right, Pi.add_apply]
  · intro u hu
    refine cube_of_ne_zero hRE hy hf0 fun h => hu ?_
    rw [hG]
    simp only
    rw [h, zero_mul, Complex.ofReal_zero]

theorem inner_test_test (hf : IsTest f) (hRE : R < √(E : ℝ)) (hL : L = E * k)
    (hβ : ∀ b, β b < k) (hy : y ∈ centres E β) (hf0 : ∀ x, R < eucl x → f x = 0) :
    ⟪testOrbital (L := L) (shift f y), testOrbital (shift f y)⟫_ℂ = ((∫ x, f x ^ 2 : ℝ) : ℂ) := by
  set w := y - corner E β with hw
  set G : (Fin 3 → ℝ) → ℂ := fun u => ((f (u - w) ^ 2 : ℝ) : ℂ) with hG
  have hGc : Continuous G := Complex.continuous_ofReal.comp
    ((hf.1.continuous.comp (continuous_id.sub continuous_const)).pow 2)
  have h1 : ⟪testOrbital (L := L) (shift f y), testOrbital (shift f y)⟫_ℂ =
      ∫ x in cell L E β, G ((fun a => rep (x a)) - corner E β) := by
    rw [L2.inner_def, ← integral_indicator (measurableSet_cell _ _)]
    refine integral_congr_ae ?_
    filter_upwards [testOrbital_coe (L := L) hf hRE hL hβ hy hf0] with x h3
    rw [h3]
    by_cases hx : x ∈ cell L E β
    · rw [Set.indicator_of_mem hx, hG, RCLike.inner_apply, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      simp only
      rw [show (fun a => rep (x a)) - corner E β - w = (fun a => rep (x a)) - y by rw [hw]; abel, sq]
    · rw [Set.indicator_of_notMem hx, not_cell hRE hy hf0 hx, Complex.ofReal_zero, inner_zero_right]
  rw [h1, integral_cell hL hβ hGc.measurable]
  · rw [hG, integral_complex_ofReal]
    congr 1
    rw [← integral_add_right_eq_self (μ := volume) _ w]
    simp only [add_sub_cancel_right]
  · intro u hu
    refine cube_of_ne_zero hRE hy hf0 fun h => hu ?_
    rw [hG]
    simp only
    rw [h, zero_pow two_ne_zero, Complex.ofReal_zero]

theorem cut_mode (E : ℕ) (β q : Fin 3 → ℕ) :
    cut (cell L E β) (measurableSet_cell (L := L) (E : ℝ) β) (mode (L := L) E β q) = mode E β q := by
  ext1
  filter_upwards [cut_coe (cell L E β) (measurableSet_cell (L := L) (E : ℝ) β) (mode (L := L) E β q),
    mode_support (L := L) E β q] with x h5 h6
  rw [h5]
  by_cases hx : x ∈ cell L E β
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    by_contra h7
    exact hx (h6 fun h8 => h7 h8.symm)

/-- Parseval's identity for the modes of a box. -/
theorem hasSum_modes (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    {g : Lp ℂ 2 (volume : Measure (Torus L))} (hg : ∀ᵐ x, x ∉ cell L E β → g x = 0) :
    HasSum (fun q : Fin 3 → ℕ => ‖⟪mode (L := L) E β q, g⟫_ℂ‖ ^ 2) (‖g‖ ^ 2) := by
  have hort := orthonormal_mode (L := L) hE hL hβ
  have hcell := measurableSet_cell (L := L) (E : ℝ) β
  have hs : Summable fun q : Fin 3 → ℕ => ⟪mode (L := L) E β q, g⟫_ℂ • mode (L := L) E β q :=
    (hort.orthogonalFamily.summable_iff_norm_sq_summable fun q =>
      ⟪mode (L := L) E β q, g⟫_ℂ).2 (hort.inner_products_summable g)
  obtain ⟨P, hP⟩ := hs
  have h1 : ∀ p, ⟪mode (L := L) E β p, P⟫_ℂ = ⟪mode (L := L) E β p, g⟫_ℂ := by
    intro p
    have h2 := hP.mapL (innerSL ℂ (mode (L := L) E β p))
    refine h2.unique ?_
    convert hasSum_ite_eq p ⟪mode (L := L) E β p, g⟫_ℂ using 1
    funext q
    rw [innerSL_apply_apply, inner_smul_right, inner_mode_mode hE hL hβ]
    by_cases h : q = p
    · subst h; simp
    · simp only [h, Ne.symm h, ite_false, mul_zero]
  have h3 : cut (cell L E β) hcell P = P := by
    refine (hP.mapL (cut (cell L E β) hcell)).unique ?_
    simp only [map_smul, cut_mode]
    exact hP
  have h4 : g - P = 0 := by
    refine mode_complete hE hL hβ ?_ fun q => ?_
    · have h5 := cut_coe (cell L E β) hcell P
      rw [h3] at h5
      filter_upwards [hg, h5, Lp.coeFn_sub g P] with x h6 h7 h8 hx
      rw [h8, Pi.sub_apply, h6 hx, h7, Set.indicator_of_notMem hx, sub_zero]
    · rw [inner_sub_right, h1, sub_self]
  rw [← sub_eq_zero.1 h4] at hP
  have h5 := Complex.hasSum_re (hP.mapL (innerSL ℂ g))
  convert h5 using 1
  · funext q
    rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm g, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K]
    norm_cast

theorem hasSum_coef (hE : 0 < E) (hf : IsTest f) (hRE : R < √(E : ℝ)) (hL : L = E * k)
    (hβ : ∀ b, β b < k) (hy : y ∈ centres E β) (hf0 : ∀ x, R < eucl x → f x = 0) :
    HasSum (fun q : Fin 3 → ℕ => coef E (y - corner E β) f q ^ 2) (∫ x, f x ^ 2) := by
  have h1 : ∀ᵐ x, x ∉ cell L E β → testOrbital (L := L) (shift f y) x = 0 := by
    filter_upwards [testOrbital_coe (L := L) hf hRE hL hβ hy hf0] with x hx h
    rw [hx, not_cell hRE hy hf0 h, Complex.ofReal_zero]
  have h2 := hasSum_modes hE hL hβ h1
  have h3 : ‖testOrbital (L := L) (shift f y)‖ ^ 2 = ∫ x, f x ^ 2 := by
    have h4 := inner_test_test (L := L) hf hRE hL hβ hy hf0
    rw [inner_self_eq_norm_sq_to_K] at h4
    refine Complex.ofReal_injective ?_
    rw [← h4, Complex.ofReal_pow]
    rfl
  rw [h3] at h2
  convert h2 using 1
  funext q
  rw [inner_mode_test hf hRE hL hβ hy hf0, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end LandauDrag.Cov
