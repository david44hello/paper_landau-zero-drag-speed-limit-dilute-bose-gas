-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.GroundPositive
public import LandauDrag.Targets.GroundMult
public import LandauDrag.Targets.EvolutionJoint

@[expose] public section

/-!
# The phase of a ground vector

Let `S` preserve positivity, `S Ψ = κ Ψ` with `Ψ ≥ 0` and `S (θ Ψ) = κ θ Ψ` with `|θ| = 1`. For
`0 ≤ f ≤ Ψ` we have `|S (θ f)| ≤ S f` and `|S (θ (Ψ - f))| ≤ S (Ψ - f)`, and the sum of the two
functions on the left is `θ` times the sum on the right. So there is equality, `S (θ f) = θ S f`.
By linearity and density this holds for every `f` that vanishes where `Ψ` vanishes. Then `θ`
commutes with the eigenprojections of `S` and with the evolution.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Ground

open Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- The case of equality in the triangle inequality. -/
theorem eq_of_sum_eq {θ a b A B : ℂ} (hθ : ‖θ‖ = 1) (ha : ‖a‖ ≤ A.re) (hA : A.im = 0)
    (hb : ‖b‖ ≤ B.re) (h : a + b = θ * (A + B)) : a = θ * A := by
  have h1 : conj θ * θ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ]; simp
  have h2 : conj θ * a + conj θ * b = A + B := by
    rw [← mul_add, h, ← mul_assoc, h1, one_mul]
  have n1 : ‖conj θ * a‖ ≤ A.re := by rwa [norm_mul, Complex.norm_conj, hθ, one_mul]
  have n2 : ‖conj θ * b‖ ≤ B.re := by rwa [norm_mul, Complex.norm_conj, hθ, one_mul]
  have r1 := Complex.re_le_norm (conj θ * a)
  have r2 := Complex.re_le_norm (conj θ * b)
  have h3 := congrArg Complex.re h2
  rw [Complex.add_re, Complex.add_re] at h3
  have h4 : (conj θ * a).re = A.re := by linarith
  have h5 : (conj θ * a).im = 0 := by
    have h6 : ‖conj θ * a‖ ^ 2 = A.re ^ 2 := by
      rw [le_antisymm n1 (h4 ▸ r1)]
    rw [Complex.sq_norm, Complex.normSq_apply, h4] at h6
    have h7 : (conj θ * a).im ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 h7
  have h8 : conj θ * a = A := Complex.ext h4 (by rw [h5, hA])
  rw [← h8, ← mul_assoc, mul_comm θ, h1, one_mul]

/-! ### The set where the positive function vanishes -/

/-- The set where the function vanishes. -/
def zeroSet (Ψ : H (L := L) N) : Set (Config L N) := {x | Ψ x = 0}

theorem measurableSet_zeroSet (Ψ : H (L := L) N) : MeasurableSet (zeroSet Ψ) :=
  (Lp.stronglyMeasurable Ψ).measurable (measurableSet_singleton 0)

/-- Restriction to the set where `Ψ` does not vanish. -/
def onSupp (Ψ : H (L := L) N) : H (L := L) N →L[ℂ] H (L := L) N :=
  cut (zeroSet Ψ)ᶜ (measurableSet_zeroSet Ψ).compl

/-- The function `Φ` vanishes where `Ψ` vanishes. -/
def Lives (Ψ Φ : H (L := L) N) : Prop :=
  ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))), Ψ x = 0 → Φ x = 0

theorem lives_iff {Ψ Φ : H (L := L) N} : Lives Ψ Φ ↔ onSupp Ψ Φ = Φ := by
  have hc := cut_coe (zeroSet Ψ)ᶜ (measurableSet_zeroSet Ψ).compl Φ
  constructor
  · intro h
    ext1
    filter_upwards [hc, h] with x a1 a2
    rw [onSupp, a1]
    by_cases hx : x ∈ (zeroSet Ψ)ᶜ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, a2 (not_not.1 hx)]
  · intro h
    rw [← h]
    filter_upwards [hc] with x a1 hx
    rw [onSupp, a1, Set.indicator_of_notMem (Set.notMem_compl_iff.2 (show x ∈ zeroSet Ψ from hx))]

theorem lives_onSupp (Ψ Φ : H (L := L) N) : Lives Ψ (onSupp Ψ Φ) := by
  filter_upwards [cut_coe (zeroSet Ψ)ᶜ (measurableSet_zeroSet Ψ).compl Φ] with x a1 hx
  rw [onSupp, a1, Set.indicator_of_notMem (Set.notMem_compl_iff.2 (show x ∈ zeroSet Ψ from hx))]

theorem inner_onSupp (Ψ f g : H (L := L) N) : ⟪onSupp Ψ f, g⟫_ℂ = ⟪f, onSupp Ψ g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cut_coe (zeroSet Ψ)ᶜ (measurableSet_zeroSet Ψ).compl f,
    cut_coe (zeroSet Ψ)ᶜ (measurableSet_zeroSet Ψ).compl g] with x a1 a2
  rw [onSupp, a1, a2]
  by_cases hx : x ∈ (zeroSet Ψ)ᶜ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, inner_zero_left, inner_zero_right]

/-- Functions that vanish where `Ψ ≥ 0` vanishes are limits of functions bounded by multiples
of `Ψ`. -/
theorem mem_of_bounded {Ψ : H (L := L) N} (hpos : Nonneg Ψ) {A : Set (H (L := L) N)}
    (hA : IsClosed A) (h : ∀ (n : ℕ) (f : H (L := L) N),
      (∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
        ‖f x‖ ≤ n * (Ψ x).re) → f ∈ A) {Φ : H (L := L) N} (hΦ : Lives Ψ Φ) : Φ ∈ A := by
  have hm : ∀ n : ℕ, MeasurableSet {x : Config L N | ‖Φ x‖ ≤ n * (Ψ x).re} := fun n =>
    measurableSet_le (Lp.stronglyMeasurable Φ).measurable.norm
      ((Complex.measurable_re.comp (Lp.stronglyMeasurable Ψ).measurable).const_mul _)
  set f : ℕ → H (L := L) N := fun n => cut _ (hm n) Φ with hf
  have h1 : ∀ n, f n ∈ A := fun n => by
    refine h n _ ?_
    filter_upwards [cut_coe _ (hm n) Φ, hpos] with x a1 a2
    rw [hf]
    simp only
    rw [a1]
    by_cases hx : x ∈ {x : Config L N | ‖Φ x‖ ≤ n * (Ψ x).re}
    · rw [Set.indicator_of_mem hx]; exact hx
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg n) a2.1
  refine hA.mem_of_tendsto (f := f) (b := atTop) ?_ (Eventually.of_forall h1)
  have hval : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))), ∀ n,
      (f n - Φ : H (L := L) N) x =
        {x : Config L N | ‖Φ x‖ ≤ n * (Ψ x).re}.indicator Φ x - Φ x := by
    rw [ae_all_iff]
    intro n
    filter_upwards [Lp.coeFn_sub (f n) Φ, cut_coe _ (hm n) Φ] with x a1 a2
    rw [a1, Pi.sub_apply, hf]
    simp only
    rw [a2]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_dominated (B := absL Φ) (fun n => ?_) ?_
  · filter_upwards [hval, absL_coe Φ] with x a1 a2
    rw [a1, a2]
    by_cases hx : x ∈ {x : Config L N | ‖Φ x‖ ≤ n * (Ψ x).re}
    · rw [Set.indicator_of_mem hx, sub_self, norm_zero]; exact norm_nonneg _
    · rw [Set.indicator_of_notMem hx, zero_sub, norm_neg]
  · filter_upwards [hval, hpos, hΦ] with x a1 a2 a3
    simp_rw [a1]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ‖Φ x‖ ≤ n₀ * (Ψ x).re := by
      by_cases h0 : Ψ x = 0
      · exact ⟨0, by rw [a3 h0, h0]; simp⟩
      · have h2 : 0 < (Ψ x).re := lt_of_le_of_ne a2.1 fun hc => h0 (Complex.ext hc.symm a2.2)
        obtain ⟨k, hk⟩ := exists_nat_ge (‖Φ x‖ / (Ψ x).re)
        exact ⟨k, (div_le_iff₀ h2).1 hk⟩
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hx : x ∈ {x : Config L N | ‖Φ x‖ ≤ n * (Ψ x).re} := by
      refine hn₀.trans (mul_le_mul_of_nonneg_right ?_ a2.1)
      exact_mod_cast hn
    rw [Set.indicator_of_mem hx, sub_self]

/-! ### The phase and a positive operator -/

section Operator

variable {S : H (L := L) N →L[ℂ] H (L := L) N} {Ψ : H (L := L) N} {κ : ℝ}
  {θ : Config L N → ℂ}

/-- `S` maps functions that vanish where `Ψ` vanishes to such functions. -/
theorem Positive.lives (hS : Positive S) (hpos : Nonneg Ψ) (hSΨ : S Ψ = (κ : ℂ) • Ψ)
    {Φ : H (L := L) N} (hΦ : Lives Ψ Φ) : Lives Ψ (S Φ) := by
  rw [lives_iff]
  refine mem_of_bounded (A := {f | onSupp Ψ (S f) = S f}) hpos
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun n f hf => ?_) hΦ
  refine lives_iff.1 ?_
  have h1 := hS.bound (f := f) (g := (n : ℂ) • Ψ) (by
    filter_upwards [hf, hpos, Lp.coeFn_smul (n : ℂ) Ψ] with x a1 a2 a3
    rw [a3, Pi.smul_apply, smul_eq_mul]
    refine ⟨by simpa using a1, by simp [a2.2]⟩)
  rw [map_smul, hSΨ, smul_smul] at h1
  filter_upwards [h1, Lp.coeFn_smul ((n : ℂ) * (κ : ℂ)) Ψ] with x a1 a2 hx
  rw [a2, Pi.smul_apply, hx, smul_zero, Complex.zero_re] at a1
  exact norm_le_zero_iff.1 a1.1

variable (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ = 1)

/-- The case `0 ≤ f ≤ Ψ`. -/
theorem Positive.phase_between (hS : Positive S) (hSΨ : S Ψ = (κ : ℂ) • Ψ)
    (hSθ : S (mulB θ hθ 1 (fun x => (hθ1 x).le) Ψ) =
      (κ : ℂ) • mulB θ hθ 1 (fun x => (hθ1 x).le) Ψ) {f : H (L := L) N}
    (hf : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      (0 ≤ (f x).re ∧ (f x).im = 0) ∧ (f x).re ≤ (Ψ x).re ∧ (Ψ x).im = 0) :
    S (mulB θ hθ 1 (fun x => (hθ1 x).le) f) = mulB θ hθ 1 (fun x => (hθ1 x).le) (S f) := by
  set M := mulB θ hθ 1 (fun x => (hθ1 x).le) with hM
  have hMc : ∀ g : H (L := L) N, (M g : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => θ x * g x := fun g => mulVec_coe' hθ (fun x => (hθ1 x).le) g
  have hn : ∀ c : ℂ, 0 ≤ c.re → c.im = 0 → ‖c‖ = c.re := fun c h1 h2 => by
    have h3 : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [h2])
    rw [h3, Complex.norm_real, Real.norm_of_nonneg h1, Complex.ofReal_re]
  have h1 := hS.bound (f := M f) (g := f) (by
    filter_upwards [hMc f, hf] with x a1 a2
    rw [a1, norm_mul, hθ1, one_mul]
    exact ⟨(hn _ a2.1.1 a2.1.2).le, a2.1.2⟩)
  have h2 := hS.bound (f := M (Ψ - f)) (g := Ψ - f) (by
    filter_upwards [hMc (Ψ - f), hf, Lp.coeFn_sub Ψ f] with x a1 a2 a3
    rw [a1, norm_mul, hθ1, one_mul, a3, Pi.sub_apply]
    have h3 : (Ψ x - f x).im = 0 := by rw [Complex.sub_im, a2.1.2, a2.2.2, sub_zero]
    have h4 : 0 ≤ (Ψ x - f x).re := by rw [Complex.sub_re]; linarith [a2.2.1]
    exact ⟨(hn _ h4 h3).le, h3⟩)
  have e1 : S (M f) + S (M (Ψ - f)) = (κ : ℂ) • M Ψ := by
    rw [← map_add, ← map_add, add_sub_cancel, hSθ]
  have e2 : S f + S (Ψ - f) = (κ : ℂ) • Ψ := by rw [← map_add, add_sub_cancel, hSΨ]
  ext1
  have c1 := Lp.coeFn_add (S (M f)) (S (M (Ψ - f)))
  have c2 := Lp.coeFn_add (S f) (S (Ψ - f))
  rw [e1] at c1
  rw [e2] at c2
  filter_upwards [h1, h2, c1, c2, hMc (S f), hMc Ψ, Lp.coeFn_smul (κ : ℂ) (M Ψ),
    Lp.coeFn_smul (κ : ℂ) Ψ] with x a1 a2 a3 a4 a5 a6 a7 a8
  rw [a5]
  refine eq_of_sum_eq (hθ1 x) a1.1 a1.2 a2.1 (b := S (M (Ψ - f)) x) ?_
  rw [← Pi.add_apply, ← a3, ← Pi.add_apply (S f : Config L N → ℂ), ← a4, a7, a8, Pi.smul_apply,
    Pi.smul_apply, a6, smul_eq_mul, smul_eq_mul]
  ring

/-- **The phase commutes with `S`** on functions that vanish where `Ψ` vanishes. -/
theorem Positive.phase_commute (hS : Positive S) (hpos : Nonneg Ψ) (hSΨ : S Ψ = (κ : ℂ) • Ψ)
    (hSθ : S (mulB θ hθ 1 (fun x => (hθ1 x).le) Ψ) =
      (κ : ℂ) • mulB θ hθ 1 (fun x => (hθ1 x).le) Ψ) {Φ : H (L := L) N} (hΦ : Lives Ψ Φ) :
    S (mulB θ hθ 1 (fun x => (hθ1 x).le) Φ) = mulB θ hθ 1 (fun x => (hθ1 x).le) (S Φ) := by
  have key := fun {f} => hS.phase_between hθ hθ1 hSΨ hSθ (f := f)
  set M := mulB θ hθ 1 (fun x => (hθ1 x).le) with hM
  let K : Submodule ℂ (H (L := L) N) := LinearMap.ker ((S.comp M) - (M.comp S)).toLinearMap
  have hK : ∀ f, f ∈ K ↔ S (M f) = M (S f) := fun f => by
    rw [LinearMap.mem_ker]; exact sub_eq_zero
  refine mem_of_bounded (A := {f | S (M f) = M (S f)}) hpos
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun n f hf => ?_) hΦ
  -- the real and the imaginary part, scaled and shifted into `[0, Ψ]`
  set r : ℂ := ((1 / (4 * ((n : ℝ) + 1)) : ℝ) : ℂ) with hr
  have hr0 : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
  have hre : ∀ t p : ℝ, 0 ≤ p → |t| ≤ n * p →
      0 ≤ p / 2 + 1 / (4 * ((n : ℝ) + 1)) * (2 * t) ∧
        p / 2 + 1 / (4 * ((n : ℝ) + 1)) * (2 * t) ≤ p := fun t p hp ht => by
    have h1 : |1 / (4 * ((n : ℝ) + 1)) * (2 * t)| ≤ p / 2 := by
      rw [abs_mul, abs_mul, abs_two, abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul,
        div_le_iff₀ hr0]
      nlinarith
    have h2 := abs_le.1 h1
    constructor <;> linarith [h2.1, h2.2]
  have k1 : (1 / 2 : ℂ) • Ψ + r • (f + star f) ∈ K := by
    refine (hK _).2 (key ?_)
    filter_upwards [hf, hpos, Lp.coeFn_add ((1 / 2 : ℂ) • Ψ) (r • (f + star f)),
      Lp.coeFn_smul (1 / 2 : ℂ) Ψ, Lp.coeFn_smul r (f + star f), Lp.coeFn_add f (star f),
      Lp.coeFn_star f] with x a1 a2 a3 a4 a5 a6 a7
    have h1 : ((1 / 2 : ℂ) • Ψ + r • (f + star f) : H (L := L) N) x =
        (((Ψ x).re / 2 + 1 / (4 * ((n : ℝ) + 1)) * (2 * (f x).re) : ℝ) : ℂ) := by
      rw [a3, Pi.add_apply, a4, a5, Pi.smul_apply, Pi.smul_apply, a6, Pi.add_apply, a7,
        Pi.star_apply]
      have h4 : (Ψ x : ℂ) = ((Ψ x).re : ℂ) := Complex.ext (by simp) (by simp [a2.2])
      have h5 : f x + star (f x) = ((2 * (f x).re : ℝ) : ℂ) := Complex.add_conj _
      rw [h4, h5, hr, smul_eq_mul, smul_eq_mul, Complex.ofReal_re]
      push_cast; ring
    have h2 := hre (f x).re (Ψ x).re a2.1 ((Complex.abs_re_le_norm _).trans a1)
    rw [h1, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨⟨h2.1, rfl⟩, h2.2, a2.2⟩
  have k2 : (1 / 2 : ℂ) • Ψ + (r * -Complex.I) • (f - star f) ∈ K := by
    refine (hK _).2 (key ?_)
    filter_upwards [hf, hpos, Lp.coeFn_add ((1 / 2 : ℂ) • Ψ) ((r * -Complex.I) • (f - star f)),
      Lp.coeFn_smul (1 / 2 : ℂ) Ψ, Lp.coeFn_smul (r * -Complex.I) (f - star f),
      Lp.coeFn_sub f (star f), Lp.coeFn_star f] with x a1 a2 a3 a4 a5 a6 a7
    have h1 : ((1 / 2 : ℂ) • Ψ + (r * -Complex.I) • (f - star f) : H (L := L) N) x =
        (((Ψ x).re / 2 + 1 / (4 * ((n : ℝ) + 1)) * (2 * (f x).im) : ℝ) : ℂ) := by
      rw [a3, Pi.add_apply, a4, a5, Pi.smul_apply, Pi.smul_apply, a6, Pi.sub_apply, a7,
        Pi.star_apply]
      have h4 : (Ψ x : ℂ) = ((Ψ x).re : ℂ) := Complex.ext (by simp) (by simp [a2.2])
      have h5 : f x - star (f x) = ((2 * (f x).im : ℝ) : ℂ) * Complex.I := Complex.sub_conj _
      rw [h4, h5, hr, smul_eq_mul, smul_eq_mul, Complex.ofReal_re]
      push_cast
      linear_combination (-(1 / (4 * ((n : ℂ) + 1)) * (2 * ((f x).im : ℂ)))) * Complex.I_mul_I
    have h2 := hre (f x).im (Ψ x).re a2.1 ((Complex.abs_im_le_norm _).trans a1)
    rw [h1, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨⟨h2.1, rfl⟩, h2.2, a2.2⟩
  have k3 : Ψ ∈ K := (hK _).2 (by rw [hSθ, hSΨ, map_smul])
  have hr1 : (2 * r)⁻¹ * (2 * r) = 1 := by
    refine inv_mul_cancel₀ (mul_ne_zero two_ne_zero ?_)
    rw [hr, Complex.ofReal_ne_zero]; positivity
  have h3 : f = (2 * r)⁻¹ • (((1 / 2 : ℂ) • Ψ + r • (f + star f)) +
      Complex.I • ((1 / 2 : ℂ) • Ψ + (r * -Complex.I) • (f - star f)) -
        ((1 + Complex.I) / 2) • Ψ) := by
    have h4 : ((1 / 2 : ℂ) • Ψ + r • (f + star f)) +
        Complex.I • ((1 / 2 : ℂ) • Ψ + (r * -Complex.I) • (f - star f)) -
          ((1 + Complex.I) / 2) • Ψ = (2 * r) • f := by
      have h5 : Complex.I * (r * -Complex.I) = r := by
        linear_combination (-r) * Complex.I_mul_I
      rw [smul_add Complex.I, smul_smul, smul_smul, h5]
      module
    rw [h4, smul_smul, hr1, one_smul]
  refine (hK f).1 ?_
  rw [h3]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _ k1
    (Submodule.smul_mem _ _ k2)) (Submodule.smul_mem _ _ k3))

end Operator

/-! ### The evolution -/

theorem inner_resolvent (I : Interaction) (x y : H (L := L) N) :
    ⟪resolvent L I N x, y⟫_ℂ = ⟪x, resolvent L I N y⟫_ℂ := symm_res (J := embed L I N) x y

/-- An operator that commutes with the resolvent commutes with the evolution. -/
theorem evolve_comm {I : Interaction} {T : H (L := L) N →L[ℂ] H (L := L) N}
    (h : ∀ f, T (resolvent L I N f) = resolvent L I N (T f)) (t : ℝ) (Φ : H (L := L) N) :
    T (evolve I t Φ) = evolve I t (T Φ) := by
  have hadj : ∀ f, T.adjoint (resolvent L I N f) = resolvent L I N (T.adjoint f) := fun f => by
    refine ext_inner_right ℂ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_resolvent, inner_resolvent,
      ContinuousLinearMap.adjoint_inner_left, h]
  have hmem : ∀ (R : H (L := L) N →L[ℂ] H (L := L) N)
      (_ : ∀ f, R (resolvent L I N f) = resolvent L I N (R f)) (e : NNReal),
      ∀ f ∈ energySpace L I N e, R f ∈ energySpace L I N e := fun R hR e f hf => by
    have h1 : resolvent L I N f = (((1 + groundEnergy L I N + e)⁻¹ : ℝ) : ℂ) • f :=
      sub_eq_zero.1 hf
    have h2 : resolvent L I N (R f) = (((1 + groundEnergy L I N + e)⁻¹ : ℝ) : ℂ) • R f := by
      rw [← hR, h1, map_smul]
    exact sub_eq_zero.2 h2
  exact map_evol (en := fun e : NNReal => (e : ℝ)) (energy_ortho I) T (fun e f =>
    map_proj_of_invariant (T' := T.adjoint)
      (fun x y => ContinuousLinearMap.adjoint_inner_left _ _ _) (hmem T h e)
      (hmem T.adjoint hadj e) f) t Φ

/-- An energy vector for the energy zero is an eigenvector of the resolvent. -/
theorem resolvent_of_mem_zero {I : Interaction} {Ω : H (L := L) N}
    (h : Ω ∈ energySpace L I N 0) :
    resolvent L I N Ω = (((1 + groundEnergy L I N)⁻¹ : ℝ) : ℂ) • Ω := by
  have h1 : resolvent L I N Ω = (((1 + groundEnergy L I N + ((0 : NNReal) : ℝ))⁻¹ : ℝ) : ℂ) • Ω :=
    sub_eq_zero.1 h
  rwa [NNReal.coe_zero, add_zero] at h1

/-- **The phase of a ground vector commutes with the evolution** on functions that vanish where
the positive ground vector vanishes, and the evolution preserves these functions. -/
theorem evolve_phase {I : Interaction} (hI : I.Regular L N) {Ψ : H (L := L) N}
    (hpos : Nonneg Ψ) (hΨ : Ψ ∈ energySpace L I N 0) {θ : Config L N → ℂ} (hθ : Measurable θ)
    (hθ1 : ∀ x, ‖θ x‖ = 1) (hΩ : mulVec θ Ψ ∈ energySpace L I N 0) {Φ : H (L := L) N}
    (hΦ : Lives Ψ Φ) (t : ℝ) :
    Lives Ψ (evolve I t Φ) ∧ evolve I t (mulVec θ Φ) = mulVec θ (evolve I t Φ) := by
  set S := resolvent L I N with hSdef
  set M := mulB θ hθ 1 (fun x => (hθ1 x).le) with hM
  have hS : Positive S := positive_resolvent hI
  have hSΨ := resolvent_of_mem_zero hΨ
  have hSθ : S (M Ψ) = _ := resolvent_of_mem_zero hΩ
  have hlive : ∀ {f}, Lives Ψ f → Lives Ψ (S f) := fun hf => hS.lives hpos hSΨ hf
  have hcomm : ∀ {f}, Lives Ψ f → S (M f) = M (S f) := fun hf =>
    hS.phase_commute hθ hθ1 hpos hSΨ hSθ hf
  -- restriction to the support of `Ψ` commutes with `S`
  have hP : ∀ f, onSupp Ψ (S f) = S (onSupp Ψ f) := fun f => by
    have h1 : ∀ f, onSupp Ψ (S (onSupp Ψ f)) = S (onSupp Ψ f) := fun f =>
      lives_iff.1 (hlive (lives_onSupp Ψ f))
    refine ext_inner_right ℂ fun v => ?_
    calc ⟪onSupp Ψ (S f), v⟫_ℂ = ⟪f, S (onSupp Ψ v)⟫_ℂ := by rw [inner_onSupp, inner_resolvent]
      _ = ⟪f, onSupp Ψ (S (onSupp Ψ v))⟫_ℂ := by rw [h1]
      _ = ⟪onSupp Ψ (S (onSupp Ψ f)), v⟫_ℂ := by
        rw [← inner_onSupp, ← inner_resolvent, ← inner_onSupp]
      _ = ⟪S (onSupp Ψ f), v⟫_ℂ := by rw [h1]
  have hT : ∀ f, (M.comp (onSupp Ψ)) (S f) = S ((M.comp (onSupp Ψ)) f) := fun f => by
    change M (onSupp Ψ (S f)) = S (M (onSupp Ψ f))
    rw [hP, hcomm (lives_onSupp Ψ f)]
  have hΦ' := lives_iff.1 hΦ
  have e1 : onSupp Ψ (evolve I t Φ) = evolve I t Φ := by rw [evolve_comm hP, hΦ']
  refine ⟨lives_iff.2 e1, ?_⟩
  have e2 := evolve_comm hT t Φ
  change M (onSupp Ψ (evolve I t Φ)) = evolve I t (M (onSupp Ψ Φ)) at e2
  rw [e1, hΦ'] at e2
  exact e2.symm

end LandauDrag.Ground
