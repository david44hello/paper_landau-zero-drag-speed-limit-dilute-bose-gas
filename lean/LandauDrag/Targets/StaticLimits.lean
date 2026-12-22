-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CurrentSetup
public import LandauDrag.Targets.StaticFock
public import LandauDrag.Targets.Evolution
public import LandauDrag.Targets.Gases
public import LandauDrag.Targets.DragFourier

@[expose] public section

/-!
# Consequences of the static law

Norms of combinations of Weyl operators and density fields converge to the norms in the Gaussian
space, local counts converge, and fields are limits of Weyl sums.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff

namespace LandauDrag

namespace StaticProof

/-! ### One vector at fixed volume -/

section Fixed

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

local notation "μN" => Measure.pi fun _ : Fin N => (volume : Measure (Torus L))

theorem norm_sq_eq (F : H (L := L) N) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μN := by
  have h : ((‖F‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖F x‖ ^ 2 ∂μN : ℝ) : ℂ) := by
    rw [ofReal_norm_sq, L2.inner_def, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun x => (ofReal_norm_sq (F x)).symm)
  exact_mod_cast h

theorem integrable_sq (F : H (L := L) N) : Integrable (fun x => ‖F x‖ ^ 2) μN :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)

theorem mean_exp (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Φ : H (L := L) N) :
    ⟪Φ, weyl D f Φ⟫_ℂ =
      ∫ y, Complex.exp (field D f y * Complex.I) * (‖Φ y‖ ^ 2 : ℝ) ∂μN := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [weyl_coe D hf Φ] with y hy
  rw [hy, ← smul_eq_mul (a := Complex.exp _), inner_smul_right, ofReal_norm_sq]

theorem mean_sq (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Φ : H (L := L) N) :
    ((‖fieldOp D f Φ‖ ^ 2 : ℝ) : ℂ) =
      ∫ y, ((field D f y ^ 2 : ℝ) : ℂ) * (‖Φ y‖ ^ 2 : ℝ) ∂μN := by
  rw [norm_sq_eq, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [fieldOp_coe D hf Φ] with y hy
  rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Complex.ofReal_mul]

theorem field_smul (D t : ℝ) (f : (Fin 3 → ℝ) → ℝ) (y : Config L N) :
    field D (t • f) y = t * field D f y := by
  have h1 : ∀ v : Torus L, periodize (t • f) v = t * periodize f v := fun v => by
    simp only [periodize, Pi.smul_apply, smul_eq_mul]; exact tsum_mul_left
  simp only [field, h1, Pi.smul_apply, smul_eq_mul, integral_const_mul, ← Finset.mul_sum]
  ring

theorem isTest_smul (t : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : IsTest (t • f) :=
  ⟨contDiff_const.smul hf.1, hf.2.smul_left (f := fun _ => t)⟩

theorem isTest_zero : IsTest (0 : (Fin 3 → ℝ) → ℝ) := ⟨contDiff_const, HasCompactSupport.zero⟩

theorem isTest_sub {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) : IsTest (g - f) :=
  ⟨hg.1.sub hf.1, hg.2.sub hf.2⟩

theorem summable_periodize {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (v : Torus L) :
    Summable fun z : Fin 3 → ℤ => f fun a => rep (v a) + L * z a := by
  obtain ⟨R, hR⟩ := hf.exists_radius
  have h := (Evo.locallyFinite_shift (L := L) R).point_finite fun a => rep (v a)
  refine summable_of_ne_finset_zero (s := h.toFinset) fun z hz => hR _ (not_le.1 fun hc => hz ?_)
  exact h.mem_toFinset.2 hc

theorem weyl_zero (D : ℝ) (Φ : H (L := L) N) : weyl D 0 Φ = Φ := by
  ext1
  filter_upwards [weyl_coe D isTest_zero Φ] with y hy
  have : field D (0 : (Fin 3 → ℝ) → ℝ) y = 0 := by simpa using field_smul D 0 0 y
  rw [hy, this]; simp

/-- The elementary inequality behind the approximation of `X` by `sin(tX)/t`. -/
theorem elementary (y : ℝ) : (y - Real.sin y) ^ 2 ≤ 2 * (y ^ 2 - Real.sin y ^ 2) := by
  have key : ∀ z : ℝ, 0 ≤ z → (z - Real.sin z) ^ 2 ≤ 2 * (z ^ 2 - Real.sin z ^ 2) := by
    intro z hz
    have h1 := Real.sin_le hz
    have h2 : -(3 * Real.sin z) ≤ z := by
      rcases le_or_gt z Real.pi with h | h
      · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hz h]
      · linarith [Real.neg_one_le_sin z, Real.pi_gt_three]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ z + 3 * Real.sin z)]
  rcases le_total 0 y with h | h
  · exact key y h
  · have := key (-y) (by linarith)
    rw [Real.sin_neg] at this
    nlinarith

/-- The Weyl sum `(W(t h) - W(-t h)) / (2 i t)`. -/
def quotC (t : ℝ) : Fin 2 → ℂ := ![(2 * Complex.I * t)⁻¹, -(2 * Complex.I * t)⁻¹]

def quotW (h : (Fin 3 → ℝ) → ℝ) (t : ℝ) : Fin 2 → (Fin 3 → ℝ) → ℝ := ![t • h, (-t) • h]

theorem isTest_quotW {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h) (t : ℝ) (j : Fin 2) :
    IsTest (quotW h t j) := by
  fin_cases j
  · exact isTest_smul t hh
  · exact isTest_smul (-t) hh

theorem quot_sum (D t : ℝ) (h : (Fin 3 → ℝ) → ℝ) (Φ : H (L := L) N) :
    weylSum D (quotC t) (quotW h t) Φ =
      (2 * Complex.I * t)⁻¹ • (weyl D (t • h) Φ - weyl D ((-t) • h) Φ) := by
  rw [weylSum, Fin.sum_univ_two, smul_sub, sub_eq_add_neg, ← neg_smul]
  rfl

/-- `X(h) Φ` is close to the symmetric difference quotient. -/
theorem norm_field_sub_quot (D : ℝ) {t : ℝ} (ht : t ≠ 0) {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h)
    {Φ : H (L := L) N} (h1 : ‖Φ‖ = 1) :
    ‖fieldOp D h Φ - weylSum D (quotC t) (quotW h t) Φ‖ ^ 2 ≤
      2 * (‖fieldOp D h Φ‖ ^ 2 - (1 - (⟪Φ, weyl D ((2 * t) • h) Φ⟫_ℂ).re) / (2 * t ^ 2)) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hpt : ∀ᵐ y ∂μN, ‖(fieldOp D h Φ - weylSum D (quotC t) (quotW h t) Φ) y‖ ^ 2 ≤
      2 * (‖fieldOp D h Φ y‖ ^ 2 - (‖Φ y‖ ^ 2 -
        (Complex.exp (field D ((2 * t) • h) y * Complex.I) * (‖Φ y‖ ^ 2 : ℝ)).re) / (2 * t ^ 2)) := by
    rw [quot_sum]
    filter_upwards [Lp.coeFn_sub (fieldOp D h Φ) ((2 * Complex.I * (t : ℂ))⁻¹ •
        (weyl D (t • h) Φ - weyl D ((-t) • h) Φ)),
      Lp.coeFn_smul (2 * Complex.I * (t : ℂ))⁻¹ (weyl D (t • h) Φ - weyl D ((-t) • h) Φ),
      Lp.coeFn_sub (weyl D (t • h) Φ) (weyl D ((-t) • h) Φ), fieldOp_coe D hh Φ,
      weyl_coe D (isTest_smul t hh) Φ, weyl_coe D (isTest_smul (-t) hh) Φ] with y a1 a2 a3 a4 a5 a6
    set X := field D h y with hX
    have hs : (Complex.exp ((t * X : ℝ) * Complex.I) - Complex.exp ((-t * X : ℝ) * Complex.I)) =
        2 * Complex.I * (Real.sin (t * X) : ℝ) := by
      have h0 : ((-t * X : ℝ) : ℂ) * Complex.I = -((t * X : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.ofReal_sin, Complex.sin, h0]
      linear_combination (Complex.exp (((t * X : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((t * X : ℝ) : ℂ) * Complex.I)) * Complex.I_mul_I
    have hval : (X : ℂ) * Φ y - (2 * Complex.I * (t : ℂ))⁻¹ *
        (Complex.exp ((t * X : ℝ) * Complex.I) * Φ y -
          Complex.exp ((-t * X : ℝ) * Complex.I) * Φ y) =
        (((t * X - Real.sin (t * X)) / t : ℝ) : ℂ) * Φ y := by
      rw [← sub_mul, hs]
      push_cast
      field_simp
    rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, Pi.sub_apply, a4, a5, a6, smul_eq_mul, field_smul,
      field_smul, field_smul, ← hX, hval, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, Complex.re_mul_ofReal,
      Complex.exp_ofReal_mul_I_re]
    have h2 : Real.cos (2 * t * X) = 1 - 2 * Real.sin (t * X) ^ 2 := by
      rw [mul_assoc, Real.cos_two_mul, Real.cos_sq']; ring
    have h3 := elementary (t * X)
    have ht2 : 0 < t ^ 2 := by positivity
    have h4 : ((t * X - Real.sin (t * X)) / t) ^ 2 ≤ 2 * (X ^ 2 - Real.sin (t * X) ^ 2 / t ^ 2) := by
      rw [div_pow, div_le_iff₀ ht2]
      refine h3.trans (le_of_eq ?_)
      field_simp
    calc _ ≤ 2 * (X ^ 2 - Real.sin (t * X) ^ 2 / t ^ 2) * ‖Φ y‖ ^ 2 := by gcongr
      _ = _ := by rw [h2]; field_simp; ring
  have hi1 := integrable_sq (fieldOp D h Φ)
  have hi2 := integrable_sq Φ
  have hi3 : Integrable (fun y => Complex.exp (field D ((2 * t) • h) y * Complex.I) *
      ((‖Φ y‖ ^ 2 : ℝ) : ℂ)) μN := by
    refine hi2.mono' ?_ (Eventually.of_forall fun y => ?_)
    · refine Continuous.aestronglyMeasurable ?_ |>.mul hi2.ofReal.aestronglyMeasurable
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (Evo.continuous_field D (isTest_smul _ hh))).mul continuous_const)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
  have hi4 : Integrable (fun y => (Complex.exp (field D ((2 * t) • h) y * Complex.I) *
      ((‖Φ y‖ ^ 2 : ℝ) : ℂ)).re) μN := hi3.re
  have hi5 : Integrable (fun y => (‖Φ y‖ ^ 2 - (Complex.exp (field D ((2 * t) • h) y * Complex.I) *
      ((‖Φ y‖ ^ 2 : ℝ) : ℂ)).re) / (2 * t ^ 2)) μN := (hi2.sub hi4).div_const _
  have he : ∫ y, (Complex.exp (field D ((2 * t) • h) y * Complex.I) *
      ((‖Φ y‖ ^ 2 : ℝ) : ℂ)).re ∂μN = (⟪Φ, weyl D ((2 * t) • h) Φ⟫_ℂ).re := by
    rw [mean_exp D (isTest_smul _ hh)]; exact integral_re hi3
  rw [norm_sq_eq]
  refine (integral_mono_ae (integrable_sq _) ((hi1.sub hi5).const_mul 2) hpt).trans (le_of_eq ?_)
  simp only [Pi.sub_apply]
  rw [integral_const_mul, integral_sub hi1 hi5, integral_div, integral_sub hi2 hi4, he,
    ← norm_sq_eq, ← norm_sq_eq, h1, one_pow]

end Fixed

/-! ### Along the gas limit -/

section Limit

variable {I : Interaction} {a : ℝ}

theorem eventually_ground (I : Interaction) (a : ℝ) : ∀ᶠ x in gasLimit I a, IsGround x.J x.Ω :=
  ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos, 0, fun _ _ _ _ _ hx => hx.2.2.2.2⟩⟩

theorem test_bound {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : ∃ R > 0, ∃ B > 0, TestBound R B f := by
  obtain ⟨R, hR⟩ := hf.exists_radius
  obtain ⟨b, hb⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have h1 : ∀ i : Fin 3, ∃ c, ∀ x, ‖fderiv ℝ f x (Pi.single i 1)‖ ≤ c := fun i => by
    have hc : Continuous fun x => fderiv ℝ f x (Pi.single i 1) :=
      (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hf.2.fderiv_apply (𝕜 := ℝ) _).exists_bound_of_continuous hc
  choose c hc using h1
  refine ⟨max R 1, by positivity, max b (∑ i, |c i|) + 1, by positivity, hf,
    fun x hx => hR x ((le_max_left _ _).trans_lt hx), fun x => ?_, fun x i => ?_⟩
  · exact ((hb x).trans (le_max_left _ _)).trans (by linarith)
  · refine ((hc i x).trans (le_abs_self _)).trans ?_
    have := Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    exact (this.trans (le_max_right _ _)).trans (by linarith)

theorem oneParticle_smul {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (t : ℝ) :
    oneParticle (t • f) = (t : ℂ) • oneParticle f := by
  have h := (FreeFourier.oneParticle_combination isTest_zero hf t).2
  have h0 : oneParticle (0 : (Fin 3 → ℝ) → ℝ) = 0 := by
    have h1 := (FreeFourier.oneParticle_combination isTest_zero isTest_zero 1).2
    have h2 : (fun x : Fin 3 → ℝ => (0 : (Fin 3 → ℝ) → ℝ) x + 1 * (0 : (Fin 3 → ℝ) → ℝ) x) = 0 := by
      funext x; simp
    rw [h2, Complex.ofReal_one, one_smul] at h1
    exact left_eq_add.1 h1
  rw [h0, zero_add] at h
  rw [← h]
  congr 1
  funext x
  simp

theorem oneParticle_sub {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) :
    oneParticle (g - f) = oneParticle g - oneParticle f := by
  have h := (FreeFourier.oneParticle_combination hg hf (-1)).2
  rw [sub_eq_add_neg (oneParticle g)]
  convert h using 2
  · funext x; simp [sub_eq_add_neg]
  · push_cast; rw [neg_smul, one_smul]

theorem char_limit (hs : StaticLaw I a) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    Tendsto (fun x : GasPoint => ⟪x.Ω, weyl x.D f x.Ω⟫_ℂ) (gasLimit I a)
      (𝓝 (Real.exp (-‖oneParticle f‖ ^ 2 / 2) : ℝ)) := by
  obtain ⟨R, hR, B, hB, hRB⟩ := test_bound hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hs R hR B hB ε hε] with x hx
  rw [dist_eq_norm, mean_exp x.D hf]
  exact (hx f hRB).1

theorem square_limit (hs : StaticLaw I a) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    Tendsto (fun x : GasPoint => ‖fieldOp x.D f x.Ω‖ ^ 2) (gasLimit I a)
      (𝓝 (‖oneParticle f‖ ^ 2)) := by
  obtain ⟨R, hR, B, hB, hRB⟩ := test_bound hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hs R hR B hB ε hε] with x hx
  have h := (hx f hRB).2
  rw [groundMean, ← mean_sq x.D hf, ← Complex.ofReal_sub, Complex.norm_real] at h
  rwa [dist_eq_norm]

/-- The inner product of two Weyl vectors. -/
theorem inner_weyl {L : ℝ} [Fact (0 < L)] {N : ℕ} (D : ℝ) {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    (hg : IsTest g) (Φ : H (L := L) N) :
    ⟪weyl D f Φ, weyl D g Φ⟫_ℂ = ⟪Φ, weyl D (g - f) Φ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [weyl_coe D hf Φ, weyl_coe D hg Φ, weyl_coe D (isTest_sub hf hg) Φ] with y a1 a2 a3
  have h1 : field D (g - f) y = field D g y - field D f y := by
    have p1 := Evo.continuous_periodize' (L := L) hf
    have h2 : ∀ v : Torus L, periodize (g - f) v = periodize g v - periodize f v := fun v => by
      obtain ⟨w, rfl⟩ := Evo.isOpenQuotientMap_toTorus.surjective v
      simp only [periodize, Pi.sub_apply]
      exact (summable_periodize hg _).tsum_sub (summable_periodize hf _)
    simp only [field, h2, Finset.sum_sub_distrib, Pi.sub_apply]
    rw [integral_sub (hg.1.continuous.integrable_of_hasCompactSupport hg.2)
      (hf.1.continuous.integrable_of_hasCompactSupport hf.2)]
    ring
  have he : conj (Complex.exp (field D f y * Complex.I)) * Complex.exp (field D g y * Complex.I) =
      Complex.exp (field D (g - f) y * Complex.I) := by
    rw [← Complex.exp_conj, ← Complex.exp_add, h1]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [a1, a2, a3]
  simp only [RCLike.inner_apply, map_mul]
  linear_combination (Φ y * conj (Φ y)) * he

/-- Gram matrices converge. -/
theorem gram_limit (hs : StaticLaw I a) {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) :
    Tendsto (fun x : GasPoint => ⟪weyl x.D f x.Ω, weyl x.D g x.Ω⟫_ℂ) (gasLimit I a)
      (𝓝 ⟪fvec (Complex.I • oneParticle f), fvec (Complex.I • oneParticle g)⟫_ℂ) := by
  have h1 := char_limit hs (isTest_sub hf hg)
  have h2 : ((Real.exp (-‖oneParticle (g - f)‖ ^ 2 / 2) : ℝ) : ℂ) =
      ⟪fvec (Complex.I • oneParticle f), fvec (Complex.I • oneParticle g)⟫_ℂ := by
    have h3 : ((⟪oneParticle f, oneParticle g⟫_ℂ).re : ℂ) = ⟪oneParticle f, oneParticle g⟫_ℂ :=
      Complex.ext rfl (by simpa using (inner_oneParticle_real hf hg).symm)
    have h4 : ‖oneParticle (g - f)‖ ^ 2 = ‖oneParticle g‖ ^ 2 -
        2 * (⟪oneParticle f, oneParticle g⟫_ℂ).re + ‖oneParticle f‖ ^ 2 := by
      rw [oneParticle_sub hf hg, @norm_sub_sq ℂ, inner_re_symm]
      rfl
    rw [inner_fvec, neg_div, h4, Complex.ofReal_exp, inner_smul_left, inner_smul_right,
      Complex.conj_I, norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul, ← h3]
    congr 1
    push_cast
    linear_combination (((⟪oneParticle f, oneParticle g⟫_ℂ).re : ℂ)) * Complex.I_mul_I
  rw [← h2]
  exact h1.congr fun x => (inner_weyl x.D hf hg x.Ω).symm

/-- Inner products of Weyl sums converge. -/
theorem sum_inner_limit (hs : StaticLaw I a) {n m : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) (c' : Fin m → ℂ)
    {w' : Fin m → (Fin 3 → ℝ) → ℝ} (hw' : ∀ j, IsTest (w' j)) :
    Tendsto (fun x : GasPoint => ⟪weylSum x.D c w x.Ω, weylSum x.D c' w' x.Ω⟫_ℂ) (gasLimit I a)
      (𝓝 ⟪sumVec c w, sumVec c' w'⟫_ℂ) := by
  simp only [weylSum, sumVec, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  exact tendsto_finsetSum _ fun j _ => (tendsto_finsetSum _ fun i _ =>
    (gram_limit hs (hw i) (hw' j)).const_mul _).const_mul _

theorem sum_norm_limit (hs : StaticLaw I a) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) :
    Tendsto (fun x : GasPoint => ‖weylSum x.D c w x.Ω‖) (gasLimit I a) (𝓝 ‖sumVec c w‖) := by
  have h1 := (Complex.continuous_re.tendsto _).comp (sum_inner_limit hs c hw c hw)
  have h2 : ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (v : G),
      √((⟪v, v⟫_ℂ).re) = ‖v‖ := fun v => by
    rw [← ofReal_norm_sq, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
  have h3 := h1.sqrt
  rw [h2] at h3
  exact h3.congr fun x => h2 _

/-- Differences of Weyl sums are Weyl sums. -/
theorem weylSum_sub {L : ℝ} [Fact (0 < L)] {N : ℕ} (D : ℝ) {n m : ℕ} (c : Fin n → ℂ)
    (w : Fin n → (Fin 3 → ℝ) → ℝ) (c' : Fin m → ℂ) (w' : Fin m → (Fin 3 → ℝ) → ℝ)
    (Φ : H (L := L) N) :
    weylSum D (Fin.append c (-c')) (Fin.append w w') Φ = weylSum D c w Φ - weylSum D c' w' Φ := by
  simp [weylSum, Fin.sum_univ_add, sub_eq_add_neg]

theorem sumVec_sub {n m : ℕ} (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ) (c' : Fin m → ℂ)
    (w' : Fin m → (Fin 3 → ℝ) → ℝ) :
    sumVec (Fin.append c (-c')) (Fin.append w w') = sumVec c w - sumVec c' w' := by
  simp [sumVec, Fin.sum_univ_add, sub_eq_add_neg]

theorem isTest_append {n m : ℕ} {w : Fin n → (Fin 3 → ℝ) → ℝ} {w' : Fin m → (Fin 3 → ℝ) → ℝ}
    (hw : ∀ j, IsTest (w j)) (hw' : ∀ j, IsTest (w' j)) (j : Fin (n + m)) :
    IsTest (Fin.append w w' j) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact hw i
  · rw [Fin.append_right]; exact hw' i

theorem sumVec_quot {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h) (t : ℝ) :
    sumVec (quotC t) (quotW h t) = (2 * Complex.I * t)⁻¹ •
      (fvec (Complex.I • (t : ℂ) • oneParticle h) -
        fvec (Complex.I • ((-t : ℝ) : ℂ) • oneParticle h)) := by
  rw [sumVec, Fin.sum_univ_two, smul_sub, sub_eq_add_neg, ← neg_smul, ← oneParticle_smul hh,
    ← oneParticle_smul hh]
  rfl

/-- **A field vector is close to one fixed Weyl sum**, along the gas limit and on Fock space. -/
theorem field_near_sum (hs : StaticLaw I a) {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h) {ε : ℝ}
    (hε : 0 < ε) : ∃ t : ℝ, ‖sumVec (quotC t) (quotW h t) - xvec (oneParticle h)‖ < ε ∧
      ∀ᶠ x in gasLimit I a, ‖fieldOp x.D h x.Ω - weylSum x.D (quotC t) (quotW h t) x.Ω‖ < ε := by
  set v : ℝ := ‖oneParticle h‖ with hv
  have hv0 : 0 ≤ v := norm_nonneg _
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t * (2 * v ^ 2 + 1) < ε :=
    ⟨ε / (2 * (2 * v ^ 2 + 1)), by positivity, by field_simp; linarith⟩
  have hsmall : t ^ 2 * v ^ 4 < ε ^ 2 := by
    have h1 : t * v ^ 2 < ε := by nlinarith [mul_nonneg ht0.le (sq_nonneg v)]
    calc t ^ 2 * v ^ 4 = (t * v ^ 2) ^ 2 := by ring
      _ < ε ^ 2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  have hsmall' : 2 * (v ^ 2 - (1 - Real.exp (-(2 * t * v) ^ 2 / 2)) / (2 * t ^ 2)) < ε ^ 2 := by
    have h1 : 1 - Real.exp (-(2 * t * v) ^ 2 / 2) ≥
        (2 * t * v) ^ 2 / 2 - ((2 * t * v) ^ 2 / 2) ^ 2 := by
      set q := (2 * t * v) ^ 2 / 2 with hq
      have hq0 : 0 ≤ q := by positivity
      have h2 : Real.exp (-(2 * t * v) ^ 2 / 2) ≤ (1 + q)⁻¹ := by
        rw [neg_div, ← hq, Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp q])
      have h3 : (1 + q)⁻¹ ≤ 1 - q + q ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [pow_nonneg hq0 3]
      linarith
    have h2 : v ^ 2 - (1 - Real.exp (-(2 * t * v) ^ 2 / 2)) / (2 * t ^ 2) ≤ 2 * t ^ 2 * v ^ 4 := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith
    have h3 : t * (2 * v ^ 2) < ε := by nlinarith
    have h4 : (t * (2 * v ^ 2)) ^ 2 < ε ^ 2 := pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
    nlinarith
  refine ⟨t, ?_, ?_⟩
  · rw [sumVec_quot hh]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le
      ((norm_quot_sub_xvec ht0.ne' (oneParticle h)).trans_lt hsmall)
  · have h1 := ((square_limit hs hh).sub (((((Complex.continuous_re.tendsto _).comp
      (char_limit hs (isTest_smul (2 * t) hh))).const_sub 1).div_const (2 * t ^ 2)))).const_mul 2
    have h2 : ‖oneParticle ((2 * t) • h)‖ = 2 * t * v := by
      rw [oneParticle_smul hh, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [Complex.ofReal_re, h2] at h1
    filter_upwards [h1.eventually (gt_mem_nhds hsmall'), eventually_ground I a] with x hx hg
    exact lt_of_pow_lt_pow_left₀ 2 hε.le
      ((norm_field_sub_quot x.D ht0.ne' hh hg.1).trans_lt hx)

end Limit

end StaticProof

open StaticProof

namespace StaticProof

theorem gas_scale {ρ a D q : ℝ} (hq : 0 < q) (hq2 : q ^ 2 = ρ * a) (ha : 0 < a) {b : ℝ}
    (hb : 0 < b) (hsmall : ρ * a < (a * b)⁻¹ ^ 2) (hD : D = ρ * q⁻¹ ^ 3) : b < D := by
  have h1 : q < (a * b)⁻¹ := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rwa [hq2])
  have h2 : ρ = q ^ 2 / a := by rw [hq2]; field_simp
  have h3 : D = (a * q)⁻¹ := by rw [hD, h2]; field_simp
  rw [h3, lt_inv_comm₀ hb (by positivity)]
  calc a * q < a * (a * b)⁻¹ := by gcongr
    _ = b⁻¹ := by field_simp

theorem isGas_pos {I : Interaction} {a : ℝ} (hI : IsGas a I) : 0 < a := by
  cases I with
  | hardCore r => exact hI.1
  | potential u => obtain ⟨hu, φ, hφ⟩ := hI; exact scattering_pos hu hφ

/-- Periodised copies of a function with small support do not overlap. -/
theorem periodize_sq {L R : ℝ} [Fact (0 < L)] {g : (Fin 3 → ℝ) → ℝ}
    (hR : ∀ v, R < eucl v → g v = 0) (hL : 2 * R < L) (y : Torus L) :
    periodize g y ^ 2 = periodize (fun v => g v ^ 2) y := by
  have hL0 : 0 < L := Fact.out
  set p : (Fin 3 → ℤ) → (Fin 3 → ℝ) := fun z a => rep (y a) + L * z a with hp
  by_cases h : ∃ z, g (p z) ≠ 0
  · obtain ⟨z, hz⟩ := h
    have huniq : ∀ z', z' ≠ z → g (p z') = 0 := by
      intro z' hne
      by_contra h'
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
      have h1 := (Evo.abs_le_eucl (p z) a).trans (not_lt.1 fun h => hz (hR _ h))
      have h2 := (Evo.abs_le_eucl (p z') a).trans (not_lt.1 fun h => h' (hR _ h))
      have h3 : (1 : ℝ) ≤ |(z' a : ℝ) - z a| := by
        have : (1 : ℤ) ≤ |z' a - z a| := Int.one_le_abs (sub_ne_zero.2 ha)
        exact_mod_cast this
      have h4 : L * |(z' a : ℝ) - z a| ≤ 2 * R := by
        calc L * |(z' a : ℝ) - z a| = |p z' a - p z a| := by
              rw [show p z' a - p z a = L * ((z' a : ℝ) - z a) by simp only [hp]; ring, abs_mul,
                abs_of_pos hL0]
          _ ≤ |p z' a| + |p z a| := abs_sub _ _
          _ ≤ 2 * R := by linarith
      nlinarith
    rw [periodize, periodize, tsum_eq_single z huniq,
      tsum_eq_single z fun z' hz' => by rw [show g _ = 0 from huniq z' hz']; simp]
  · push Not at h
    have h0 : ∀ z : Fin 3 → ℤ, g (fun a => rep (y a) + L * z a) = 0 := h
    simp only [periodize, h0]
    simp

/-- Density and side of the torus along the limit. For `a ≤ 0` there are no gas points. -/
theorem density_limit (I : Interaction) (a b : ℝ) :
    ∀ᶠ x in gasLimit I a, b < x.D ∧ b < x.K ∧ 0 < x.N ∧ x.D = (x.N : ℝ) / x.K ^ 3 := by
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨1, one_pos, fun ρ hρ _ => ⟨ρ, hρ, 0, fun N L _ hN x hx => ?_⟩⟩
    exfalso
    have h1 : N / L ^ 3 * a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [(abs_lt.1 hN).1]) ha
    have h2 := x.pos.out
    rw [hx.1, healing, Real.sqrt_eq_zero_of_nonpos h1, inv_zero, div_zero] at h2
    exact lt_irrefl _ h2
  set b' : ℝ := |b| + 1 with hb'
  have hb0 : 0 < b' := by positivity
  have hbb : b < b' := by have := le_abs_self b; linarith
  refine ⟨(a * b')⁻¹ ^ 2 / (2 * a), by positivity, fun ρ hρ hρ0 => ⟨ρ / 2, by positivity,
    b' / √(ρ * a / 2) + 1, fun N L hL hN x hx => ?_⟩⟩
  obtain ⟨hK, hNx, -, hD, -⟩ := hx
  set r : ℝ := N / L ^ 3 with hr
  have hr1 : ρ / 2 < r := by linarith [(abs_lt.1 hN).1]
  have hr2 : r < 3 * ρ / 2 := by linarith [(abs_lt.1 hN).2]
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < √(ρ * a / 2) := Real.sqrt_pos.2 (by positivity)
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  set q : ℝ := √(r * a) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = r * a := Real.sq_sqrt (by positivity)
  have hK' : x.K = L * q := by rw [hK, healing, div_inv_eq_mul]
  have hD' : x.D = r * q⁻¹ ^ 3 := hD
  refine ⟨hbb.trans (gas_scale hq0 hq2 ha hb0 ?_ hD'), hbb.trans ?_, ?_, ?_⟩
  · have h1 : ρ * (2 * a) < (a * b')⁻¹ ^ 2 := by rwa [lt_div_iff₀ (by positivity)] at hρ0
    nlinarith
  · have h1 : √(ρ * a / 2) ≤ q := Real.sqrt_le_sqrt (by nlinarith)
    have h2 : b' / √(ρ * a / 2) < L := by linarith
    rw [div_lt_iff₀ hs0] at h2
    rw [hK']
    exact h2.trans_le (by gcongr)
  · rw [hNx]
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [hr, h0, Nat.cast_zero, zero_div] at hr0
    exact lt_irrefl _ hr0
  · rw [hD', hK', hNx, hr]
    field_simp

theorem isTest_partialD (b : Fin 3) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : IsTest (partialD b f) :=
  ⟨(hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, hf.2.fderiv_apply (𝕜 := ℝ) _⟩

/-! ### Weyl sums near a field vector -/

theorem fvec_approx (z : Lp ℂ 2 dbar) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ), (∀ j, IsTest (w j)) ∧
      ‖fvec z - sumVec c w‖ < ε := by
  obtain ⟨n, c, w, hw, h⟩ := coherentState_approx z hε
  refine ⟨n, c, w, hw, ?_⟩
  rw [← fvec_coe, ← sumVec_coe, ← lp.coeFn_sub, fockNormSq_coe,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h

theorem sumVec_smul {n : ℕ} (r : ℂ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ) :
    sumVec (r • c) w = r • sumVec c w := by
  simp only [sumVec, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

/-! ### The Fourier transform of derivatives -/

theorem isTest_sum {g : Fin 3 → (Fin 3 → ℝ) → ℝ} (hg : ∀ b, IsTest (g b)) :
    IsTest fun x => ∑ b, g b x := by
  refine ⟨ContDiff.sum fun b _ => (hg b).1, ?_⟩
  simp only [Fin.sum_univ_three]
  exact ((hg 0).2.add (hg 1).2).add (hg 2).2

theorem negLaplace_eq (f : (Fin 3 → ℝ) → ℝ) :
    negLaplace f = (-1 : ℝ) • fun x => ∑ b, partialD b (partialD b f) x := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, neg_one_mul]
  rfl

theorem isTest_negLaplace {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : IsTest (negLaplace f) := by
  rw [negLaplace_eq]
  exact isTest_smul _ (isTest_sum fun b => isTest_partialD b (isTest_partialD b hf))

theorem fourier_partialD {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (b : Fin 3) (k : Mom) :
    fourier (partialD b f) k = (k b : ℂ) * Complex.I * fourier f k := by
  have h0 : Drag.spaceDeriv b (fun _ => f) 0 = partialD b f := funext fun x =>
    HasLineDerivAt.unique (Drag.hasLineDerivAt_drive (Drag.isDrive_const hf) b 0 x)
      ((hf.1.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _)
  rw [← h0]
  exact Drag.fourier_spaceDeriv (Drag.isDrive_const hf) b (Set.left_mem_Icc.2 le_rfl) k

theorem fourier_negLaplace {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (k : Mom) :
    fourier (negLaplace f) k = ((eucl k ^ 2 : ℝ) : ℂ) * fourier f k := by
  have h := fun b => isTest_partialD b (isTest_partialD b hf)
  have h1 : ∀ b, ∫ x, Drag.phase k x * (partialD b (partialD b f) x : ℂ) =
      -((k b ^ 2 : ℝ) : ℂ) * fourier f k := fun b => by
    rw [← Drag.fourier_eq, fourier_partialD (isTest_partialD b hf), fourier_partialD hf]
    push_cast
    linear_combination ((k b : ℂ) ^ 2 * fourier f k) * Complex.I_mul_I
  have h2 : (fun x => Drag.phase k x * (negLaplace f x : ℂ)) =
      fun x => -∑ b, Drag.phase k x * (partialD b (partialD b f) x : ℂ) := by
    funext x
    rw [negLaplace_eq, Pi.smul_apply, smul_eq_mul, neg_one_mul]
    push_cast
    rw [mul_neg, Finset.mul_sum]
  rw [Drag.fourier_eq, h2, integral_neg, integral_finsetSum _ fun b _ =>
    Drag.integrable_phase_mul (h b).1.continuous (h b).2 k, FreeFourier.eucl_sq]
  simp_rw [h1]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem memLp_disp_fourier {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    MemLp (fun k => (disp k : ℂ) * fourier f k) 2 dbar := by
  have h1 := (FreeFourier.memLp_fourier (isTest_negLaplace hf)).add
    ((FreeFourier.memLp_fourier hf).const_mul ((soundSpeed ^ 2 : ℝ) : ℂ))
  refine h1.mono ((Complex.continuous_ofReal.comp FreeFourier.continuous_disp).mul
    (FreeFourier.continuous_fourier hf)).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  simp only [Pi.add_apply]
  rw [fourier_negLaplace hf, ← add_mul, ← Complex.ofReal_add, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (FreeFourier.disp_nonneg k),
    Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h2 : eucl k ≤ √(eucl k ^ 2 + soundSpeed ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg soundSpeed])
  calc disp k ≤ √(eucl k ^ 2 + soundSpeed ^ 2) * √(eucl k ^ 2 + soundSpeed ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by positivity)

theorem memLp_energy {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    MemLp (fun k => ((√(struct k) * disp k : ℝ) : ℂ) * fourier f k) 2 dbar := by
  refine (FreeFourier.memLp_sqrt_struct_mul (memLp_disp_fourier hf)).congr_norm
    (((Complex.measurable_ofReal.comp (FreeFourier.measurable_struct.sqrt.mul
      FreeFourier.continuous_disp.measurable)).aestronglyMeasurable).mul
      (FreeFourier.continuous_fourier hf).aestronglyMeasurable) (Eventually.of_forall fun k => ?_)
  congr 1
  push_cast
  ring

/-- The integrand of `k_h` for `h = -Δ f`. -/
theorem current_integrand {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (k : Mom) :
    (((struct k - 1) / (2 * √(struct k)) : ℝ) : ℂ) * fourier (negLaplace f) k =
      (((struct k - 1) / 2 : ℝ) : ℂ) * (((√(struct k) * disp k : ℝ) : ℂ) * fourier f k) := by
  have h : (struct k - 1) / (2 * √(struct k)) * eucl k ^ 2 =
      (struct k - 1) / 2 * (√(struct k) * disp k) := by
    have h1 : √(struct k) * √(struct k) = struct k := Real.mul_self_sqrt (FreeFourier.struct_nonneg k)
    rw [← FreeFourier.disp_mul_struct]
    by_cases h0 : √(struct k) = 0
    · rw [h0]; simp
    · rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination (-(struct k - 1) * disp k) * h1
  rw [fourier_negLaplace hf, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h]

theorem current_coe {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    (currentVector (negLaplace f) : Mom → ℂ) =ᵐ[dbar] fun k =>
      (((struct k - 1) / 2 : ℝ) : ℂ) * (((√(struct k) * disp k : ℝ) : ℂ) * fourier f k) := by
  have hm : MemLp (fun k => (((struct k - 1) / 2 : ℝ) : ℂ) *
      (((√(struct k) * disp k : ℝ) : ℂ) * fourier f k)) 2 dbar := by
    refine (memLp_energy hf).mono ((Complex.measurable_ofReal.comp
      ((FreeFourier.measurable_struct.sub_const 1).div_const 2)).aestronglyMeasurable.mul
      (memLp_energy hf).aestronglyMeasurable) (Eventually.of_forall fun k => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [FreeFourier.struct_nonneg k, FreeFourier.struct_le_one k]
  rw [currentVector, funext (current_integrand hf)]
  exact FreeTensor.toL2_coe hm

/-! ### Quadratic counts -/

theorem mean_real_sq {L : ℝ} [Fact (0 < L)] {N : ℕ} {g : Config L N → ℝ} (hg : Continuous g)
    (Φ : H (L := L) N) : ‖mulVec (fun y => (g y : ℂ)) Φ‖ ^ 2 =
      ∫ y, g y ^ 2 * ‖Φ y‖ ^ 2 ∂Measure.pi fun _ : Fin N => volume := by
  rw [norm_sq_eq]
  refine integral_congr_ae ?_
  filter_upwards [Evo.mulVec_coe (Complex.continuous_ofReal.comp hg) Φ] with y hy
  have hy' : mulVec (fun y => (g y : ℂ)) Φ y = (g y : ℂ) * Φ y := hy
  rw [hy', norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem integrable_real_sq {L : ℝ} [Fact (0 < L)] {N : ℕ} {g : Config L N → ℝ} (hg : Continuous g)
    (Φ : H (L := L) N) : Integrable (fun y => g y ^ 2 * ‖Φ y‖ ^ 2)
      (Measure.pi fun _ : Fin N => volume) := by
  refine (integrable_sq (mulVec (fun y => (g y : ℂ)) Φ)).congr ?_
  filter_upwards [Evo.mulVec_coe (Complex.continuous_ofReal.comp hg) Φ] with y hy
  have hy' : mulVec (fun y => (g y : ℂ)) Φ y = (g y : ℂ) * Φ y := hy
  rw [hy', norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

end StaticProof

/-- Every field vector is a limit of Weyl sums. -/
theorem field_approx (u : Lp ℂ 2 dbar) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ), (∀ j, IsTest (w j)) ∧
      fockNorm (freeField u vacuum - freeWeylSum c w) < ε := by
  set v : ℝ := ‖u‖ with hv
  have hv0 : 0 ≤ v := norm_nonneg _
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t * v ^ 2 < ε / 2 := by
    refine ⟨ε / (2 * (v ^ 2 + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨n, c, w, hw, h1⟩ := fvec_approx (Complex.I • (t : ℂ) • u) (by positivity : 0 < t * ε / 2)
  obtain ⟨m, c', w', hw', h2⟩ :=
    fvec_approx (Complex.I • ((-t : ℝ) : ℂ) • u) (by positivity : 0 < t * ε / 2)
  set r : ℂ := (2 * Complex.I * t)⁻¹ with hr
  have hrn : ‖r‖ = (2 * t)⁻¹ := by
    rw [hr, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_of_nonneg ht0.le]
  refine ⟨n + m, Fin.append (r • c) (-(r • c')), Fin.append w w', isTest_append hw hw', ?_⟩
  rw [← xvec_coe, ← sumVec_coe, ← lp.coeFn_sub, fockNorm_coe, sumVec_sub, sumVec_smul, sumVec_smul]
  have h3 : ‖r • (fvec (Complex.I • (t : ℂ) • u) - fvec (Complex.I • ((-t : ℝ) : ℂ) • u)) -
      xvec u‖ < ε / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ((norm_quot_sub_xvec ht0.ne' u).trans_lt ?_)
    calc t ^ 2 * ‖u‖ ^ 4 = (t * v ^ 2) ^ 2 := by rw [hv]; ring
      _ < (ε / 2) ^ 2 := pow_lt_pow_left₀ ht (by positivity) two_ne_zero
  have h4 : ‖r • ((fvec (Complex.I • (t : ℂ) • u) - sumVec c w) -
      (fvec (Complex.I • ((-t : ℝ) : ℂ) • u) - sumVec c' w'))‖ < ε / 2 := by
    rw [norm_smul, hrn, inv_mul_lt_iff₀ (by positivity)]
    calc _ ≤ _ := norm_sub_le _ _
      _ < t * ε / 2 + t * ε / 2 := add_lt_add h1 h2
      _ = 2 * t * (ε / 2) := by ring
  calc ‖xvec u - (r • sumVec c w - r • sumVec c' w')‖
      = ‖r • ((fvec (Complex.I • (t : ℂ) • u) - sumVec c w) -
          (fvec (Complex.I • ((-t : ℝ) : ℂ) • u) - sumVec c' w')) -
        (r • (fvec (Complex.I • (t : ℂ) • u) - fvec (Complex.I • ((-t : ℝ) : ℂ) • u)) -
          xvec u)‖ := by
        congr 1
        simp only [smul_sub]
        abel
    _ ≤ _ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h4 h3
    _ = ε := add_halves ε

/-- `S^{1/2} ĥ - 2 k_h = E √S f̂` for `h = -Δ f`. -/
theorem energyVector_eq {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    energyVector f = oneParticle (negLaplace f) - (2 : ℂ) • currentVector (negLaplace f) := by
  have h0 : (energyVector f : Mom → ℂ) =ᵐ[dbar] _ := FreeTensor.toL2_coe (memLp_energy hf)
  ext1
  filter_upwards [h0, oneParticle_coe (isTest_negLaplace hf), current_coe hf,
    Lp.coeFn_sub (oneParticle (negLaplace f)) ((2 : ℂ) • currentVector (negLaplace f)),
    Lp.coeFn_smul (2 : ℂ) (currentVector (negLaplace f))] with k a1 a2 a3 a4 a5
  rw [a1, a4, Pi.sub_apply, a2, a5, Pi.smul_apply, a3, fourier_negLaplace hf,
    ← FreeFourier.disp_mul_struct, smul_eq_mul]
  push_cast
  ring

/-- **Display (3.1).** The norm of `(X(h) - P) Ω` tends to the Gaussian norm of `X_G(h) - P_G`. -/
theorem static_dist {I : Interaction} {a : ℝ} (hs : StaticLaw I a) {h : (Fin 3 → ℝ) → ℝ}
    (hh : IsTest h) {n : ℕ} (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in gasLimit I a, |‖fieldOp x.D h x.Ω - weylSum x.D c w x.Ω‖ -
      fockNorm (freeField (oneParticle h) vacuum - freeWeylSum c w)| < ε := by
  obtain ⟨t, h1, h2⟩ := field_near_sum hs hh (by positivity : (0 : ℝ) < ε / 4)
  have h3 := sum_norm_limit hs (Fin.append (quotC t) (-c)) (isTest_append (isTest_quotW hh t) hw)
  rw [Metric.tendsto_nhds] at h3
  filter_upwards [h2, h3 (ε / 4) (by positivity)] with x a1 a2
  rw [weylSum_sub, sumVec_sub, Real.dist_eq] at a2
  rw [← xvec_coe, ← sumVec_coe, ← lp.coeFn_sub, fockNorm_coe]
  have b1 := abs_norm_sub_norm_le (fieldOp x.D h x.Ω - weylSum x.D c w x.Ω)
    (weylSum x.D (quotC t) (quotW h t) x.Ω - weylSum x.D c w x.Ω)
  have b2 := abs_norm_sub_norm_le (sumVec (quotC t) (quotW h t) - sumVec c w)
    (xvec (oneParticle h) - sumVec c w)
  rw [sub_sub_sub_cancel_right] at b1 b2
  rw [abs_lt] at a2 ⊢
  rw [abs_le] at b1 b2
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, a2.1, a2.2]

/-- Inner products of Weyl sums converge. -/
theorem static_inner {I : Interaction} {a : ℝ} (hs : StaticLaw I a) {n m : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) (c' : Fin m → ℂ)
    {w' : Fin m → (Fin 3 → ℝ) → ℝ} (hw' : ∀ j, IsTest (w' j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in gasLimit I a, ‖⟪weylSum x.D c w x.Ω, weylSum x.D c' w' x.Ω⟫_ℂ -
      fockInner (freeWeylSum c w) (freeWeylSum c' w')‖ < ε := by
  have h := Metric.tendsto_nhds.1 (sum_inner_limit hs c hw c' hw') ε hε
  rw [← sumVec_coe, ← sumVec_coe, fockInner_coe]
  filter_upwards [h] with x hx
  rwa [← dist_eq_norm]

/-- The local count law in mean square: `D⁻¹ ∑_j χ(x_j) → ∫ χ`. -/
theorem count_law {I : Interaction} {a : ℝ} (hs : StaticLaw I a) {χ : (Fin 3 → ℝ) → ℝ}
    (hχ : IsTest χ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in gasLimit I a,
      ‖mulVec (fun y => ((x.D⁻¹ * ∑ j, periodize χ (y j) - ∫ v, χ v : ℝ) : ℂ)) x.Ω‖ < ε := by
  set v : ℝ := ‖oneParticle χ‖ ^ 2 with hv
  have hv0 : 0 ≤ v := by positivity
  filter_upwards [(square_limit hs hχ).eventually (gt_mem_nhds (lt_add_one v)),
    density_limit I a ((v + 1) / ε ^ 2)] with x h1 h2
  have hD : 0 < x.D := lt_of_le_of_lt (by positivity) h2.1
  have hcont : Continuous fun y : Config x.K x.N =>
      ((x.D⁻¹ * ∑ j, periodize χ (y j) - ∫ v, χ v : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (Evo.continuous_periodize' hχ).comp (continuous_apply j))).sub continuous_const)
  have h3 : mulVec (fun y : Config x.K x.N =>
      ((x.D⁻¹ * ∑ j, periodize χ (y j) - ∫ v, χ v : ℝ) : ℂ)) x.Ω =
      (((√x.D)⁻¹ : ℝ) : ℂ) • fieldOp x.D χ x.Ω := by
    ext1
    filter_upwards [Evo.mulVec_coe hcont x.Ω, Lp.coeFn_smul (((√x.D)⁻¹ : ℝ) : ℂ)
      (fieldOp x.D χ x.Ω), fieldOp_coe x.D hχ x.Ω] with y a1 a2 a3
    rw [a1, a2, Pi.smul_apply, a3, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    rw [field, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hD.le]
    field_simp
  rw [h3, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt hD.le, inv_mul_lt_iff₀ hD]
  have h4 := h2.1
  rw [div_lt_iff₀ (by positivity)] at h4
  linarith


/-- The count of the squared gradient: `D⁻¹ ∑_j |∇f(x_j)|² Ω → b_f Ω`, for the periodised partial
derivatives, together with its expectation. -/
theorem gradient_count {I : Interaction} {a : ℝ} (hI : IsGas a I) (hs : StaticLaw I a)
    {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in gasLimit I a,
      ‖mulVec (fun y => ((x.D⁻¹ * ∑ i, ∑ b, periodize (partialD b f) (y i) ^ 2 : ℝ) : ℂ)) x.Ω -
        (gradSq f : ℂ) • x.Ω‖ < ε ∧
      x.D⁻¹ * ∑ i, ∑ b, ‖mulVec (fun y => (periodize (partialD b f) (y i) : ℂ)) x.Ω‖ ^ 2 <
        gradSq f + ε := by
  set χ : (Fin 3 → ℝ) → ℝ := fun v => ∑ b, partialD b f v ^ 2 with hχ
  have hd := fun b => isTest_partialD b hf
  have hd2 : ∀ b, IsTest fun v => partialD b f v ^ 2 := fun b =>
    ⟨(hd b).1.pow 2, (hd b).2.comp_left (g := fun s : ℝ => s ^ 2) (by simp)⟩
  have hχt : IsTest χ := isTest_sum hd2
  have hint : ∫ v, χ v = gradSq f := rfl
  choose R hR using fun b => (hd b).exists_radius
  filter_upwards [count_law hs hχt hε, density_limit I a (2 * ∑ b, |R b|),
    eventually_ground I a, density_limit I a 0] with x h1 h2 hg h0
  have hD : 0 < x.D := h0.1
  have hper : ∀ v : Torus x.K, ∑ b, periodize (partialD b f) v ^ 2 = periodize χ v := fun v => by
    have hb : ∀ b, periodize (partialD b f) v ^ 2 = periodize (fun v => partialD b f v ^ 2) v :=
      fun b => periodize_sq (hR b) (by
        have h3 := Finset.single_le_sum (f := fun b => |R b|) (fun b _ => abs_nonneg _)
          (Finset.mem_univ b)
        have h4 : R b ≤ ∑ b, |R b| := (le_abs_self _).trans h3
        linarith [h2.2.1]) v
    rw [Finset.sum_congr rfl fun b _ => hb b]
    simp only [periodize, hχ]
    exact (Summable.tsum_finsetSum fun b _ => summable_periodize (hd2 b) v).symm
  have hc : ∀ (i : Fin x.N) (b : Fin 3),
      Continuous fun y : Config x.K x.N => periodize (partialD b f) (y i) := fun i b =>
    (Evo.continuous_periodize' (hd b)).comp (continuous_apply i)
  set T : Config x.K x.N → ℝ := fun y =>
    x.D⁻¹ * ∑ i, ∑ b, periodize (partialD b f) (y i) ^ 2 with hT
  have hTc : Continuous T := continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun b _ => (hc i b).pow 2)
  have hTe : ∀ y, T y = x.D⁻¹ * ∑ i, periodize χ (y i) := fun y => by
    simp only [hT, hper]
  have hcount : mulVec (fun y => (T y : ℂ)) x.Ω - (gradSq f : ℂ) • x.Ω =
      mulVec (fun y => ((x.D⁻¹ * ∑ j, periodize χ (y j) - ∫ v, χ v : ℝ) : ℂ)) x.Ω := by
    have hcont : Continuous fun y : Config x.K x.N =>
        ((x.D⁻¹ * ∑ j, periodize χ (y j) - ∫ v, χ v : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_finsetSum _ fun j _ =>
        (Evo.continuous_periodize' hχt).comp (continuous_apply j))).sub continuous_const)
    ext1
    filter_upwards [Evo.mulVec_coe hcont x.Ω, Evo.mulVec_coe (Complex.continuous_ofReal.comp hTc) x.Ω,
      Lp.coeFn_sub (mulVec (fun y => (T y : ℂ)) x.Ω) ((gradSq f : ℂ) • x.Ω),
      Lp.coeFn_smul (gradSq f : ℂ) x.Ω] with y a1 a2 a3 a4
    have a2' : mulVec (fun y => (T y : ℂ)) x.Ω y = (T y : ℂ) * x.Ω y := a2
    rw [a1, a3, Pi.sub_apply, a2', a4, Pi.smul_apply, smul_eq_mul, hTe, hint]
    push_cast
    ring
  have hfirst : ‖mulVec (fun y => (T y : ℂ)) x.Ω - (gradSq f : ℂ) • x.Ω‖ < ε := by
    rw [hcount]; exact h1
  refine ⟨hfirst, ?_⟩
  have hmean : x.D⁻¹ * ∑ i, ∑ b, ‖mulVec (fun y => (periodize (partialD b f) (y i) : ℂ)) x.Ω‖ ^ 2 =
      (⟪x.Ω, mulVec (fun y => (T y : ℂ)) x.Ω⟫_ℂ).re := by
    have e1 : ⟪x.Ω, mulVec (fun y => (T y : ℂ)) x.Ω⟫_ℂ =
        ((∫ y, T y * ‖x.Ω y‖ ^ 2 ∂Measure.pi fun _ : Fin x.N => volume : ℝ) : ℂ) := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [Evo.mulVec_coe (Complex.continuous_ofReal.comp hTc) x.Ω] with y hy
      have hy' : mulVec (fun y => (T y : ℂ)) x.Ω y = (T y : ℂ) * x.Ω y := hy
      rw [hy', ← smul_eq_mul (a := (T y : ℂ)), inner_smul_right, ← ofReal_norm_sq,
        ← Complex.ofReal_mul]
    have e2 : (fun y => T y * ‖x.Ω y‖ ^ 2) = fun y =>
        x.D⁻¹ * ∑ i, ∑ b, periodize (partialD b f) (y i) ^ 2 * ‖x.Ω y‖ ^ 2 := by
      funext y
      simp only [hT, mul_assoc, Finset.sum_mul]
    rw [e1, Complex.ofReal_re, e2, integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun b _ => integrable_real_sq (hc i b) x.Ω]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun b _ => integrable_real_sq (hc i b) x.Ω]
    exact Finset.sum_congr rfl fun b _ => mean_real_sq (hc i b) x.Ω
  have hsplit : (⟪x.Ω, mulVec (fun y => (T y : ℂ)) x.Ω⟫_ℂ).re = gradSq f +
      (⟪x.Ω, mulVec (fun y => (T y : ℂ)) x.Ω - (gradSq f : ℂ) • x.Ω⟫_ℂ).re := by
    rw [inner_sub_right, inner_smul_right, ← ofReal_norm_sq, hg.1, one_pow, Complex.ofReal_one,
      mul_one, Complex.sub_re, Complex.ofReal_re]
    ring
  have hcs := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x.Ω
    (mulVec (fun y => (T y : ℂ)) x.Ω - (gradSq f : ℂ) • x.Ω))
  rw [hg.1, one_mul] at hcs
  rw [hmean, hsplit]
  linarith

/-- The density tends to infinity along the gas limit, and so does the side of the torus. -/
theorem tendsto_density {I : Interaction} {a : ℝ} (hI : IsGas a I) (b : ℝ) :
    ∀ᶠ x in gasLimit I a, b < x.D ∧ b < x.K ∧ 0 < x.N ∧ x.D = (x.N : ℝ) / x.K ^ 3   :=
  density_limit I a b

end LandauDrag
