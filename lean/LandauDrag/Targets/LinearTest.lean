-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.LinearNumber

@[expose] public section

/-!
# The periodised test function in a box

For a test supported in the ball of radius `R < √E` around a centre of the box, the periodised test
vanishes outside the box. Its integral, its norm in `L²` and its product with the constant mode are
computed here.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.LinearAux

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-! ### Periodised tests are bounded and measurable -/

theorem rep_mem (x : AddCircle L) : rep x ∈ Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L) :=
  (AddCircle.equivIco L (-(1 / 2)) x).2

theorem periodize_finite {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    ∃ S : Finset (Fin 3 → ℤ), ∀ x : Torus L,
      periodize g x = ∑ z ∈ S, g fun a => rep (x a) + L * z a := by
  have hL : 0 < L := Fact.out
  obtain ⟨ρ, hρ⟩ := hg.2.isCompact.isBounded.exists_norm_le
  set K : ℤ := ⌈(ρ + L + 1) / L⌉ with hK
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-K) K, fun x => ?_⟩
  refine tsum_eq_sum fun z hz => ?_
  by_contra hne
  refine hz (Fintype.mem_piFinset.2 fun a => ?_)
  have h1 := hρ _ (subset_tsupport _ (Function.mem_support.2 hne))
  have h2 : |rep (x a) + L * z a| ≤ ρ :=
    (norm_le_pi_norm (fun a => rep (x a) + L * (z a : ℝ)) a).trans h1
  have h3 := rep_mem (x a)
  have h4 : |(z a : ℝ)| ≤ (ρ + L + 1) / L := by
    rw [le_div_iff₀ hL, ← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
    rw [abs_le] at h2 ⊢
    constructor <;> nlinarith [h3.1, h3.2, h2.1, h2.2]
  have h5 := h4.trans (Int.le_ceil _)
  rw [← hK] at h5
  rw [Finset.mem_Icc, ← abs_le]
  exact_mod_cast h5

theorem measurable_periodize {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    Measurable (periodize g : Torus L → ℝ) := by
  obtain ⟨S, hS⟩ := periodize_finite (L := L) hg
  rw [show (periodize g : Torus L → ℝ) = fun x => ∑ z ∈ S, g fun a => rep (x a) + L * z a from
    funext hS]
  refine Finset.measurable_sum _ fun z _ => hg.1.continuous.measurable.comp ?_
  exact Measurable.of_eval fun a =>
    (measurable_rep.comp (measurable_pi_apply a)).add measurable_const

theorem bounded_periodize {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    ∃ C, ∀ x : Torus L, |periodize g x| ≤ C := by
  obtain ⟨S, hS⟩ := periodize_finite (L := L) hg
  obtain ⟨C, hC⟩ := hg.2.exists_bound_of_continuous hg.1.continuous
  refine ⟨∑ _z ∈ S, C, fun x => ?_⟩
  rw [hS]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => hC _)

theorem bm_periodize {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    BM fun x : Torus L => (periodize g x : ℂ) := by
  obtain ⟨C, hC⟩ := bounded_periodize (L := L) hg
  exact ⟨Complex.measurable_ofReal.comp (measurable_periodize hg), C, fun x => by
    rw [Complex.norm_real]; exact hC x⟩

theorem measurable_field (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    Measurable (field D g : Config L N → ℝ) :=
  ((Finset.measurable_sum _ fun j _ => (measurable_periodize hg).comp
    (measurable_pi_apply j)).sub measurable_const).const_mul _

theorem bounded_field (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    ∃ C, ∀ x : Config L N, |field D g x| ≤ C := by
  obtain ⟨C, hC⟩ := bounded_periodize (L := L) hg
  refine ⟨|(√D)⁻¹| * (∑ _j : Fin N, C + |D * ∫ y, g y|), fun x => ?_⟩
  rw [field, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) (abs_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hC _)

theorem bm_field (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    BM fun x : Config L N => (field D g x : ℂ) := by
  obtain ⟨C, hC⟩ := bounded_field (L := L) (N := N) D hg
  exact ⟨Complex.measurable_ofReal.comp (measurable_field D hg), C, fun x => by
    rw [Complex.norm_real]; exact hC x⟩

theorem field_symm (D : ℝ) (g : (Fin 3 → ℝ) → ℝ) (σ : Equiv.Perm (Fin N)) (x : Config L N) :
    field D g (fun i => x (σ i)) = field D g x := by
  rw [field, field, Equiv.sum_comp σ fun i => periodize g (x i)]

/-- Multiplication by a symmetric function keeps the bosonic symmetry. -/
theorem isBosonic_mulOp {G : Config L N → ℂ} (hG : BM G)
    (hs : ∀ (σ : Equiv.Perm (Fin N)) x, G (fun i => x (σ i)) = G x) {ξ : H (L := L) N}
    (h : IsBosonic volume ξ) : IsBosonic volume (mulOp G hG ξ) := by
  intro σ
  have h1 := relabel_coe volume N σ ξ
  rw [h] at h1
  ext1
  filter_upwards [relabel_coe volume N σ (mulOp G hG ξ),
    (measurePreserving_relabel (volume : Measure (Torus L)) N σ).quasiMeasurePreserving.ae
      (mulOp_coe hG ξ), mulOp_coe hG ξ, h1] with x h2 h3 h4 h5
  rw [h2, h3, h4, hs, ← h5]

/-! ### The observable as a sum over the particles -/

/-- The orbital multiplication operator in the observable. -/
theorem fieldOp_eq (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (ξ : H (L := L) N) :
    fieldOp D g ξ = (((√D)⁻¹ : ℝ) : ℂ) •
      (∑ i, gAt (bm_periodize hg) i ξ - ((D * ∫ y, g y : ℝ) : ℂ) • ξ) := by
  change mulOp (fun x : Config L N => (field D g x : ℂ)) (bm_field D hg) ξ = _
  ext1
  filter_upwards [mulOp_coe (bm_field (L := L) (N := N) D hg) ξ,
    Lp.coeFn_smul (((√D)⁻¹ : ℝ) : ℂ)
      (∑ i, gAt (bm_periodize hg) i ξ - ((D * ∫ y, g y : ℝ) : ℂ) • ξ),
    Lp.coeFn_sub (∑ i, gAt (bm_periodize hg) i ξ) (((D * ∫ y, g y : ℝ) : ℂ) • ξ),
    Lp.coeFn_smul ((D * ∫ y, g y : ℝ) : ℂ) ξ,
    Lp.coeFn_fun_finsetSum Finset.univ fun i => gAt (bm_periodize hg) i ξ,
    ae_all_iff.2 fun i : Fin N => mulOp_coe ((bm_periodize (L := L) hg).eval i) ξ]
    with x h1 h2 h3 h4 h5 h6
  have h7 : ∀ i : Fin N, gAt (bm_periodize hg) i ξ x = (periodize g (x i) : ℂ) * ξ x := h6
  rw [h1, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, Pi.smul_apply,
    Finset.sum_congr rfl fun i _ => h7 i, ← Finset.sum_mul, field, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-! ### The support of the test -/

theorem abs_le_eucl (v : Fin 3 → ℝ) (a : Fin 3) : |v a| ≤ eucl v := by
  rw [eucl, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun a => v a ^ 2) (fun b _ => sq_nonneg _)
    (Finset.mem_univ a))

theorem isTest_shift {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (y : Fin 3 → ℝ) :
    IsTest (shift f y) := by
  refine ⟨hf.1.comp (contDiff_id.sub contDiff_const), ?_⟩
  exact hf.2.comp_homeomorph (Homeomorph.subRight y)

variable {E k : ℕ} {β : Fin 3 → ℕ} {R B : ℝ} {f : (Fin 3 → ℝ) → ℝ} {y : Fin 3 → ℝ}

theorem shift_support (hf : TestBound R B f) {v : Fin 3 → ℝ} (hv : shift f y v ≠ 0) (a : Fin 3) :
    |v a - y a| ≤ R := by
  by_contra h
  refine hv (hf.2.1 _ ((not_le.1 h).trans_le ?_))
  exact abs_le_eucl (v - y) a

theorem shift_support_box (hf : TestBound R B f) (hR : R < √E) (hy : y ∈ centres E β)
    {v : Fin 3 → ℝ} (hv : shift f y v ≠ 0) (a : Fin 3) :
    -(1 / 2) + (E : ℝ) * β a ≤ v a ∧ v a < -(1 / 2) + (E : ℝ) * (β a + 1) := by
  have h1 := abs_le.1 (shift_support hf hv a)
  have h2 := hy a
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem periodize_shift (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) (x : Torus L) :
    periodize (shift f y) x = shift f y fun a => rep (x a) := by
  have hL0 : 0 < L := Fact.out
  rw [periodize, tsum_eq_single 0]
  · congr 1
    funext a
    simp
  · intro z hz
    by_contra hv
    refine hz (funext fun a => ?_)
    have h1 := shift_support_box hf hR hy hv a
    have h2 := arc_subset hL (hβ a) h1
    have h3 := rep_mem (x a)
    have h4 : |(z a : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]
    have h5 : |z a| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 h5

theorem periodize_shift_zero (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k)
    (hβ : ∀ b, β b < k) (hy : y ∈ centres E β) {x : Torus L} (hx : x ∉ cell L E β) :
    periodize (shift f y) x = 0 := by
  rw [periodize_shift hf hR hL hβ hy]
  by_contra hv
  exact hx fun a => shift_support_box hf hR hy hv a

theorem periodize_shift_le (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k)
    (hβ : ∀ b, β b < k) (hy : y ∈ centres E β) (x : Torus L) : |periodize (shift f y) x| ≤ B := by
  rw [periodize_shift hf hR hL hβ hy]
  exact hf.2.2.1 _

/-! ### Integrals over the torus -/

theorem measurePreserving_rep :
    MeasurePreserving (rep : AddCircle L → ℝ) volume
      (volume.restrict (Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L))) := by
  have h1 := AddCircle.measurePreserving_mk L (-(1 / 2))
  refine ⟨measurable_rep, ?_⟩
  rw [← h1.map_eq, Measure.map_map measurable_rep h1.measurable,
    ← Measure.restrict_congr_set (μ := (volume : Measure ℝ)) Ico_ae_eq_Ioc]
  have h2 : (rep ∘ ((↑) : ℝ → AddCircle L)) =ᵐ[volume.restrict
      (Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L))] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact rep_coe ht
  rw [Measure.map_congr h2, Measure.map_id]

variable (L) in
/-- The cube of side `L` that contains the representatives. -/
def cube : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L)

theorem measurePreserving_rep3 :
    MeasurePreserving (fun (x : Torus L) a => rep (x a)) volume (volume.restrict (cube L)) := by
  have h := measurePreserving_pi (fun _ : Fin 3 => (volume : Measure (AddCircle L)))
    (fun _ : Fin 3 => volume.restrict (Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L)))
    (f := fun _ => rep) fun _ => measurePreserving_rep
  rw [← Measure.restrict_pi_pi] at h
  exact h

theorem support_cube (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) {v : Fin 3 → ℝ} (hv : v ∉ cube L) : shift f y v = 0 := by
  by_contra h
  exact hv fun a _ => arc_subset hL (hβ a) (shift_support_box hf hR hy h a)

theorem integral_periodize_shift (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k)
    (hβ : ∀ b, β b < k) (hy : y ∈ centres E β) :
    ∫ x : Torus L, periodize (shift f y) x = ∫ v, f v := by
  have hc : Continuous (shift f y) := (isTest_shift hf.1 y).1.continuous
  have h := measurePreserving_rep3 (L := L)
  calc ∫ x : Torus L, periodize (shift f y) x
      = ∫ x : Torus L, shift f y fun a => rep (x a) :=
        integral_congr_ae (Eventually.of_forall fun x => periodize_shift hf hR hL hβ hy x)
    _ = ∫ v in cube L, shift f y v := by
        rw [← h.map_eq, integral_map h.measurable.aemeasurable]
        exact hc.aestronglyMeasurable
    _ = ∫ v, shift f y v :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => support_cube hf hR hL hβ hy hv
    _ = ∫ v, f v := integral_sub_right_eq_self f y

theorem volume_ball (hR : 0 ≤ R) (y : Fin 3 → ℝ) :
    volume (Set.Icc (fun a => y a - R) fun a => y a + R) = ENNReal.ofReal ((2 * R) ^ 3) := by
  rw [Real.volume_Icc_pi, Finset.prod_congr rfl fun a _ => by
    rw [show y a + R - (y a - R) = 2 * R by ring], Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]

theorem abs_integral_le (hR : 0 ≤ R) (hf : TestBound R B f) :
    |∫ v, f v| ≤ B * (2 * R) ^ 3 := by
  set s : Set (Fin 3 → ℝ) := Set.Icc (fun _ => (0 : ℝ) - R) fun _ => (0 : ℝ) + R with hs
  have hv : volume s = ENNReal.ofReal ((2 * R) ^ 3) := volume_ball hR fun _ => 0
  have h1 : ∫ v in s, f v = ∫ v, f v := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
    by_contra h
    have h2 : ∀ a, |v a| ≤ R := fun a => by
      by_contra h3
      exact h (hf.2.1 v ((not_le.1 h3).trans_le (abs_le_eucl v a)))
    exact hv ⟨fun a => by have := (abs_le.1 (h2 a)).1; simp only; linarith,
      fun a => by have := (abs_le.1 (h2 a)).2; simp only; linarith⟩
  rw [← h1]
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := s) (f := f) (C := B)
    (by rw [hv]; exact ENNReal.ofReal_lt_top) fun x _ => hf.2.2.1 x
  rwa [measureReal_def, hv, ENNReal.toReal_ofReal (by positivity)] at h3

theorem testOrbital_coe {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    (testOrbital g : Torus L → ℂ) =ᵐ[volume] fun x => (periodize g x : ℂ) := by
  obtain ⟨hm, C, hC⟩ := bm_periodize (L := L) hg
  exact toL2_coe (MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC))

theorem norm_testOrbital_sq_le (hR0 : 0 ≤ R) (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k)
    (hβ : ∀ b, β b < k) (hy : y ∈ centres E β) :
    ‖(testOrbital (shift f y) : Lp ℂ 2 (volume : Measure (Torus L)))‖ ^ 2 ≤
      B ^ 2 * (2 * R) ^ 3 := by
  have hc : Continuous (shift f y) := (isTest_shift hf.1 y).1.continuous
  have h := measurePreserving_rep3 (L := L)
  set s : Set (Fin 3 → ℝ) := Set.Icc (fun a => y a - R) fun a => y a + R with hs
  have h1 : ‖(testOrbital (shift f y) : Lp ℂ 2 (volume : Measure (Torus L)))‖ₑ ^ 2 ≤
      ENNReal.ofReal (B ^ 2 * (2 * R) ^ 3) := by
    calc ‖(testOrbital (shift f y) : Lp ℂ 2 (volume : Measure (Torus L)))‖ₑ ^ 2
        = ∫⁻ x : Torus L, ENNReal.ofReal (shift f y (fun a => rep (x a)) ^ 2) := by
          rw [enorm_sq_eq_lintegral]
          refine lintegral_congr_ae ?_
          filter_upwards [testOrbital_coe (L := L) (isTest_shift hf.1 y)] with x hx
          rw [hx, periodize_shift hf hR hL hβ hy, enorm_sq_eq_ofReal, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
      _ = ∫⁻ v in cube L, ENNReal.ofReal (shift f y v ^ 2) :=
          h.lintegral_comp (f := fun v => ENNReal.ofReal (shift f y v ^ 2)) (by fun_prop)
      _ ≤ ∫⁻ v, ENNReal.ofReal (shift f y v ^ 2) := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ v, s.indicator (fun _ => ENNReal.ofReal (B ^ 2)) v := by
          refine lintegral_mono fun v => ?_
          by_cases hv : v ∈ s
          · rw [Set.indicator_of_mem hv]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hf.2.2.1 _) 2
          · rw [Set.indicator_of_notMem hv]
            have h2 : shift f y v = 0 := by
              by_contra h3
              refine hv ⟨fun a => ?_, fun a => ?_⟩ <;>
              · have := abs_le.1 (shift_support hf h3 a)
                simp only
                linarith [this.1, this.2]
            simp [h2]
      _ = ENNReal.ofReal (B ^ 2 * (2 * R) ^ 3) := by
          rw [lintegral_indicator_const measurableSet_Icc, volume_ball hR0,
            ← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [enorm_sq_eq_ofReal] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-! ### Products with the constant mode -/

variable (E) in
/-- The value `v^{-1/2}` of the constant mode. -/
def modeVal : ℝ := (√((E : ℝ) ^ 3))⁻¹

theorem mode_zero_coe (E : ℕ) (β : Fin 3 → ℕ) :
    ∀ᵐ x : Torus L, x ∈ cell L E β → mode (L := L) E β 0 x = (modeVal E : ℂ) := by
  filter_upwards [mode_coe (L := L) E β 0] with x hx h
  rw [hx, cosine, Set.indicator_of_mem h]
  simp [modeVal]

theorem mulOp_mode (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) :
    mulOp _ (bm_periodize (L := L) (isTest_shift hf.1 y)) (mode E β 0) =
      (modeVal E : ℂ) • testOrbital (shift f y) := by
  ext1
  filter_upwards [mulOp_coe (bm_periodize (L := L) (isTest_shift hf.1 y)) (mode E β 0),
    Lp.coeFn_smul (modeVal E : ℂ) (testOrbital (L := L) (shift f y)), mode_zero_coe (L := L) E β,
    testOrbital_coe (L := L) (isTest_shift hf.1 y)] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h4, smul_eq_mul]
  by_cases hx : x ∈ cell L E β
  · rw [h3 hx, mul_comm]
  · rw [periodize_shift_zero hf hR hL hβ hy hx]; simp

theorem inner_mode_test (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) :
    ⟪mode (L := L) E β 0, testOrbital (shift f y)⟫_ℂ = ((modeVal E * ∫ v, f v : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have h1 : ∫ x : Torus L, ⟪mode (L := L) E β 0 x, testOrbital (L := L) (shift f y) x⟫_ℂ =
      ∫ x : Torus L, ((modeVal E * periodize (shift f y) x : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [mode_zero_coe (L := L) E β, testOrbital_coe (L := L) (isTest_shift hf.1 y)]
      with x h3 h4
    rw [h4, RCLike.inner_apply]
    by_cases hx : x ∈ cell L E β
    · rw [h3 hx, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
    · rw [periodize_shift_zero hf hR hL hβ hy hx]; simp
  rw [h1, integral_complex_ofReal, integral_const_mul, integral_periodize_shift hf hR hL hβ hy]

theorem inBox_testOrbital (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) : InBox E β (testOrbital (L := L) (shift f y)) := by
  filter_upwards [testOrbital_coe (L := L) (isTest_shift hf.1 y)] with x h1 hx
  rw [h1, periodize_shift_zero hf hR hL hβ hy hx, Complex.ofReal_zero]

theorem boxOrbital_eq (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) :
    boxOrbital (L := L) E β (shift f y) = boxQ E β (testOrbital (shift f y)) := by
  rw [boxQ_apply, boxOne_apply (inBox_testOrbital hf hR hL hβ hy)]
  rfl

theorem inBox_boxOrbital (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) : InBox E β (boxOrbital (L := L) E β (shift f y)) := by
  filter_upwards [inBox_testOrbital (L := L) hf hR hL hβ hy, inBox_mode (L := L) E β 0,
    Lp.coeFn_sub (testOrbital (L := L) (shift f y))
      (⟪mode (L := L) E β 0, testOrbital (shift f y)⟫_ℂ • mode E β 0),
    Lp.coeFn_smul ⟪mode (L := L) E β 0, testOrbital (shift f y)⟫_ℂ (mode (L := L) E β 0)]
    with x h1 h2 h3 h4 hx
  rw [boxOrbital, h3, Pi.sub_apply, h4, Pi.smul_apply, h1 hx, h2 hx, smul_zero, sub_zero]

theorem mixed_eq (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) :
    mixed E β (bm_periodize (L := L) (isTest_shift hf.1 y)) =
      (modeVal E : ℂ) • boxOrbital E β (shift f y) := by
  rw [mixed, mulOp_mode hf hR hL hβ hy, map_smul, boxOrbital_eq hf hR hL hβ hy]

theorem modeVal_sq (E : ℕ) : modeVal E ^ 2 = ((E : ℝ) ^ 3)⁻¹ := by
  rw [modeVal, inv_pow, Real.sq_sqrt (by positivity)]

theorem coef_eq (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) :
    ⟪mode E β 0, mulOp _ (bm_periodize (L := L) (isTest_shift hf.1 y)) (mode E β 0)⟫_ℂ =
      (((∫ v, f v) / (E : ℝ) ^ 3 : ℝ) : ℂ) := by
  rw [mulOp_mode hf hR hL hβ hy, inner_smul_right, inner_mode_test hf hR hL hβ hy,
    ← Complex.ofReal_mul, ← mul_assoc, ← sq, modeVal_sq, inv_mul_eq_div]

theorem norm_boxOrbital_le (hu : ‖mode (L := L) E β 0‖ = 1) (hR0 : 0 ≤ R) (hB : 0 ≤ B)
    (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) :
    ‖boxOrbital (L := L) E β (shift f y)‖ ≤ B * √((2 * R) ^ 3) := by
  have h1 := norm_testOrbital_sq_le (L := L) hR0 hf hR hL hβ hy
  rw [boxOrbital_eq hf hR hL hβ hy]
  refine (norm_proj_le (boxQ_adjoint E β) (boxQ_boxQ hu) _).trans ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h1.trans (le_of_eq ?_))
  rw [mul_pow B, Real.sq_sqrt (by positivity)]

theorem shift_integral (f : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) :
    ∫ v, shift f y v = ∫ v, f v := integral_sub_right_eq_self f y

end LandauDrag.LinearAux
