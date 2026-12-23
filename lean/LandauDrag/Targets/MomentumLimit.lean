-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.MomentumPoint
public import LandauDrag.Targets.MomentumGauss

@[expose] public section

/-!
# The limits of the local means

The displays (3.4) and (3.6) of the paper along the gas limit. The filter is not countably
generated, so every limit uses finitely many tests.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.MomentumProof

open StaticProof CurrentProof

variable {I : Interaction} {a m : ℝ}

/-! ### Large points -/

theorem eventually_large (I : Interaction) (a b : ℝ) :
    ∀ᶠ x in posLimit I a, b < √x.D ∧ b < x.K ∧ 0 < √x.D := by
  filter_upwards [(density_limit I a (b ^ 2)).filter_mono (posLimit_le I a),
    (density_limit I a b).filter_mono (posLimit_le I a),
    (density_limit I a 0).filter_mono (posLimit_le I a)] with x h1 h2 h3
  exact ⟨Real.lt_sqrt_of_sq_lt h1.1, h2.2.1, Real.sqrt_pos.2 h3.1⟩

theorem eventually_div (I : Interaction) (a A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, A / √x.D < ε := by
  filter_upwards [eventually_large I a (A / ε)] with x hx
  rw [div_lt_iff₀ hx.2.2, mul_comm]
  exact (div_lt_iff₀ hε).1 hx.1

theorem test_abs_bound {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) : ∃ B, 0 ≤ B ∧ ∀ v, |w v| ≤ B := by
  obtain ⟨B, hB⟩ := hw.2.exists_bound_of_continuous hw.1.continuous
  exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩

/-! ### Linearity -/

theorem annN_sum {K : ℝ} [Fact (0 < K)] {N n : ℕ} (u : Lp ℂ 2 (volume : Measure (Torus K)))
    (c : Fin n → ℂ) (F : Fin n → H (L := K) N) : annN u (∑ j, c j • F j) = ∑ j, c j • annN u (F j) := by
  cases N with
  | zero =>
    have h : ∀ Φ : H (L := K) 0, annN u Φ = 0 := fun _ => rfl
    simp [h]
  | succ M =>
    change ann volume u M (∑ j, c j • F j) = ∑ j, c j • ann volume u M (F j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

theorem localMean_weylSum (x : GasPoint) (χ : (Fin 3 → ℝ) → ℝ) {n : ℕ} (c : Fin n → ℂ)
    (w : Fin n → (Fin 3 → ℝ) → ℝ) : localMean x.D χ (weylSum x.D c w x.Ω) =
      ∑ j, c j • localMean x.D χ (weyl x.D (w j) x.Ω) := by
  simp only [localMean, weylSum, annN_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem isBoundedMultiple_weylSum {x : GasPoint} (hx : Good m x) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) :
    IsBoundedMultiple x (∑ j, ‖c j‖) (weylSum x.D c w x.Ω) := by
  refine ⟨fun σ => ?_, fun y => ∑ j, c j * Complex.exp (field x.D (w j) y * Complex.I), fun y => ?_, ?_⟩
  · rw [weylSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, isBosonic_weyl x.D (hw j) hx.bosonic σ]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun j => c j • weyl x.D (w j) x.Ω,
      ae_all_iff.2 fun j => Lp.coeFn_smul (c j) (weyl x.D (w j) x.Ω),
      ae_all_iff.2 fun j => weyl_coe x.D (hw j) x.Ω] with y h1 h2 h3
    rw [weylSum, h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2, Pi.smul_apply, h3, smul_eq_mul, mul_assoc]

/-! ### Display (3.4) -/

theorem localMean_inner_weyl (hg : ∀ᶠ x in posLimit I a, Good m x) (hs : StaticLaw I a)
    {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) {C : ℝ}
    (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, ∀ G, IsBoundedMultiple x C G →
      ‖⟪localMean x.D χ G, localMean x.D χ (weyl x.D w x.Ω)⟫_ℂ - ⟪G, weyl x.D w x.Ω⟫_ℂ‖ < ε := by
  obtain ⟨R₁, h1⟩ := hχ.1.exists_radius
  obtain ⟨R₂, h2⟩ := hw.exists_radius
  obtain ⟨B, hB0, hB⟩ := test_abs_bound hw
  set R := max R₁ R₂ with hR
  filter_upwards [hg, eventually_large I a (2 * R),
    eventually_div I a (2 * C * (B + m)) (half_pos hε),
    (count_law hs hχ.1 (by positivity : 0 < ε / (2 * (C + 1)))).filter_mono (posLimit_le I a)]
    with x hx a1 a2 a3 G hG
  refine (hx.state.localMean_weyl hC a1.2.1 hχ (fun v hv => h1 v ((le_max_left _ _).trans_lt hv)) hw
    (fun v hv => h2 v ((le_max_right _ _).trans_lt hv)) hB hG).trans_lt ?_
  have h3 : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left a3.le hC
  linarith

theorem localMean_inner_of (hg : ∀ᶠ x in posLimit I a, Good m x) (hs : StaticLaw I a)
    {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, ∀ G, IsBoundedMultiple x C G →
      ‖⟪localMean x.D χ G, localMean x.D χ (weylSum x.D c w x.Ω)⟫_ℂ -
        ⟪G, weylSum x.D c w x.Ω⟫_ℂ‖ < ε := by
  rcases lt_or_ge C 0 with hC | hC
  · refine Eventually.of_forall fun x G hG => ?_
    obtain ⟨-, F, hF, -⟩ := hG
    exact absurd ((norm_nonneg _).trans (hF 0)) (not_le.2 hC)
  · set s : ℝ := ∑ j, ‖c j‖ with hsdef
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hδ : 0 < ε / (s + 1) := by positivity
    filter_upwards [eventually_all.2 fun j => localMean_inner_weyl hg hs hχ (hw j) hC hδ]
      with x hx G hG
    have h1 : ⟪localMean x.D χ G, localMean x.D χ (weylSum x.D c w x.Ω)⟫_ℂ -
        ⟪G, weylSum x.D c w x.Ω⟫_ℂ = ∑ j, c j * (⟪localMean x.D χ G,
          localMean x.D χ (weyl x.D (w j) x.Ω)⟫_ℂ - ⟪G, weyl x.D (w j) x.Ω⟫_ℂ) := by
      rw [localMean_weylSum, weylSum, inner_sum, inner_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, inner_smul_right, mul_sub]
    rw [h1]
    calc _ ≤ ∑ j, ‖c j‖ * (ε / (s + 1)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hx j G hG).le (norm_nonneg _)
      _ = s * (ε / (s + 1)) := by rw [← Finset.sum_mul]
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith

/-- The squared norm of the local mean of a Weyl sum. -/
theorem tendsto_localMean_sq (hg : ∀ᶠ x in posLimit I a, Good m x) (hs : StaticLaw I a)
    {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) :
    Tendsto (fun x : GasPoint => ‖localMean x.D χ (weylSum x.D c w x.Ω)‖ ^ 2) (posLimit I a)
      (𝓝 (‖sumVec c w‖ ^ 2)) := by
  have h1 := ((sum_norm_limit hs c hw).pow 2).mono_left (posLimit_le I a)
  have h2 : Tendsto (fun x : GasPoint => ‖localMean x.D χ (weylSum x.D c w x.Ω)‖ ^ 2 -
      ‖weylSum x.D c w x.Ω‖ ^ 2) (posLimit I a) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hg, localMean_inner_of hg hs hχ c hw (∑ j, ‖c j‖) hε] with x hx h3
    have h4 := h3 _ (isBoundedMultiple_weylSum hx c hw)
    rw [← ofReal_norm_sq, ← ofReal_norm_sq, ← Complex.ofReal_sub, Complex.norm_real] at h4
    rwa [dist_zero_right]
  simpa using h2.add h1

/-! ### Display (3.6) -/

/-- The static law for the pairing of a Weyl vector with a field vector. -/
theorem tendsto_weyl_field (hs : StaticLaw I a) {w f : (Fin 3 → ℝ) → ℝ} (hw : IsTest w)
    (hf : IsTest f) : Tendsto (fun x : GasPoint => ⟪weyl x.D w x.Ω, fieldOp x.D f x.Ω⟫_ℂ)
      (posLimit I a) (𝓝 ⟪fvec (Complex.I • oneParticle w), xvec (oneParticle f)⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t, h1, h2⟩ := field_near_sum hs hf (by positivity : (0 : ℝ) < ε / 4)
  have h3 := sum_inner_limit hs (fun _ : Fin 1 => (1 : ℂ)) (w := fun _ => w) (fun _ => hw) (quotC t)
    (isTest_quotW hf t)
  have h4 : ∀ x : GasPoint, weylSum x.D (fun _ : Fin 1 => (1 : ℂ)) (fun _ => w) x.Ω =
      weyl x.D w x.Ω := fun x => by simp [weylSum]
  have h5 : sumVec (fun _ : Fin 1 => (1 : ℂ)) (fun _ => w) = fvec (Complex.I • oneParticle w) := by
    simp [sumVec]
  simp only [h4, h5] at h3
  filter_upwards [h2.filter_mono (posLimit_le I a), eventually_positive I a,
    (Metric.tendsto_nhds.1 h3 (ε / 4) (by positivity)).filter_mono (posLimit_le I a)] with x a1 a2 a3
  rw [dist_eq_norm] at a3 ⊢
  set P := weyl x.D w x.Ω
  set S := weylSum x.D (quotC t) (quotW f t) x.Ω
  set P' := fvec (Complex.I • oneParticle w)
  set S' := sumVec (quotC t) (quotW f t)
  have hP : ‖P‖ = 1 := by rw [norm_weyl x.D hw, a2.1.1]
  have hP' : ‖P'‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (norm_fvec _)
  have b1 : ‖⟪P, fieldOp x.D f x.Ω - S⟫_ℂ‖ ≤ ε / 4 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hP, one_mul]; exact a1.le
  have b2 : ‖⟪P', S' - xvec (oneParticle f)⟫_ℂ‖ ≤ ε / 4 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hP', one_mul]; exact h1.le
  have b3 : ⟪P, fieldOp x.D f x.Ω⟫_ℂ - ⟪P', xvec (oneParticle f)⟫_ℂ =
      ⟪P, fieldOp x.D f x.Ω - S⟫_ℂ + (⟪P, S⟫_ℂ - ⟪P', S'⟫_ℂ) +
        ⟪P', S' - xvec (oneParticle f)⟫_ℂ := by
    rw [inner_sub_right, inner_sub_right]; ring
  rw [b3]
  refine (norm_add_le _ _).trans_lt ?_
  have b4 := norm_add_le ⟪P, fieldOp x.D f x.Ω - S⟫_ℂ (⟪P, S⟫_ℂ - ⟪P', S'⟫_ℂ)
  linarith

theorem tendsto_weyl_ground (hs : StaticLaw I a) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) :
    Tendsto (fun x : GasPoint => ⟪weyl x.D w x.Ω, x.Ω⟫_ℂ) (posLimit I a)
      (𝓝 ((Real.exp (-‖oneParticle w‖ ^ 2 / 2) : ℝ) : ℂ)) := by
  have h1 := ((Complex.continuous_conj.tendsto _).comp (char_limit hs hw)).mono_left
    (posLimit_le I a)
  rw [Complex.conj_ofReal] at h1
  exact h1.congr fun x => inner_conj_symm _ _

/-- A test that is one on the support of a given test. -/
theorem exists_one_on {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ∃ ψ, IsTest ψ ∧ ∀ v, ψ v * f v = f v := by
  obtain ⟨R, hR⟩ := hf.exists_radius
  let b : ContDiffBump (0 : Fin 3 → ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩, fun v => ?_⟩
  by_cases hv : R < eucl v
  · rw [hR v hv, mul_zero]
  · have h1 : v ∈ Metric.closedBall (0 : Fin 3 → ℝ) (|R| + 1) := by
      rw [mem_closedBall_zero_iff]
      linarith [Drag.norm_le_eucl v, not_lt.1 hv, le_abs_self R]
    have h2 : b v = 1 := b.one_of_mem_closedBall h1
    rw [h2, one_mul]

/-- **The limit of the pairing of a local mean with `a(f) Ω`.** -/
theorem tendsto_current_weyl (hg : ∀ᶠ x in posLimit I a, Good m x) (hs : StaticLaw I a)
    {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) {w f : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (hf : IsTest f)
    (h0 : ∫ v, f v = 0) :
    Tendsto (fun x : GasPoint =>
      ⟪localMean x.D χ (weyl x.D w x.Ω), annN (orbital x.K f) x.Ω⟫_ℂ) (posLimit I a)
      (𝓝 ⟪fvec (Complex.I • oneParticle w), xvec (currentVector f)⟫_ℂ) := by
  have h1 := ((tendsto_weyl_field hs hw hf).add (((tendsto_weyl_ground hs hw).const_mul
    ((∫ v, f v * w v : ℝ) : ℂ)).const_mul Complex.I)).div_const 2
  rw [inner_fvec_current hw hf] at h1
  obtain ⟨ψ, hψ, hψf⟩ := exists_one_on hf
  obtain ⟨R₁, r1⟩ := hχ.1.exists_radius
  obtain ⟨R₂, r2⟩ := hw.exists_radius
  obtain ⟨R₃, r3⟩ := hf.exists_radius
  obtain ⟨R₄, r4⟩ := hψ.exists_radius
  obtain ⟨B, hB0, hB⟩ := test_abs_bound hw
  set R := max (max R₁ R₂) (max R₃ R₄) with hR
  have q1 : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have q2 : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have q3 : R₃ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have q4 : R₄ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have h2 : Tendsto (fun x : GasPoint =>
      ⟪localMean x.D χ (weyl x.D w x.Ω), annN (orbital x.K f) x.Ω⟫_ℂ -
      (⟪weyl x.D w x.Ω, fieldOp x.D f x.Ω⟫_ℂ +
        Complex.I * ((∫ v, f v * w v : ℝ) * ⟪weyl x.D w x.Ω, x.Ω⟫_ℂ)) / 2) (posLimit I a) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hg, eventually_large I a (2 * R), eventually_large I a B,
      eventually_div I a (√(∫ v, f v * f v) * √(∫ v, ψ v * ψ v) *
        (m * (B + m) + (m ^ 2 + B ^ 2) / 2)) (half_pos hε),
      (count_law hs (isTest_mul hf hw) hε).filter_mono (posLimit_le I a)] with x hx a1 a2 a3 a4
    rw [dist_zero_right]
    refine (hx.state.localMean_current a1.2.1 hχ (fun v hv => r1 v (q1.trans_lt hv)) hf
      (fun v hv => r3 v (q3.trans_lt hv)) hψ (fun v hv => r4 v (q4.trans_lt hv)) hψf h0 hw
      (fun v hv => r2 v (q2.trans_lt hv)) hB a2.1.le).trans_lt ?_
    linarith
  simpa using h2.add h1

theorem tendsto_current_sum (hg : ∀ᶠ x in posLimit I a, Good m x) (hs : StaticLaw I a)
    {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    (h0 : ∫ v, f v = 0) :
    Tendsto (fun x : GasPoint =>
      ⟪localMean x.D χ (weylSum x.D c w x.Ω), annN (orbital x.K f) x.Ω⟫_ℂ) (posLimit I a)
      (𝓝 ⟪sumVec c w, xvec (currentVector f)⟫_ℂ) := by
  simp only [localMean_weylSum, sumVec, sum_inner, inner_smul_left]
  exact tendsto_finsetSum _ fun j _ => (tendsto_current_weyl hg hs hχ (hw j) hf h0).const_mul _

theorem norm_sub_sq_re {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (u v : G) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪v, u⟫_ℂ).re + ‖v‖ ^ 2 := by
  have h : (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := by rw [← inner_conj_symm u v, Complex.conj_re]
  rw [@norm_sub_sq ℂ, RCLike.re_eq_complex_re, h]

/-- **Display (3.6), the lower bound.** -/
theorem lower_bound (hg : ∀ᶠ x in posLimit I a, Good m x) (hs : StaticLaw I a)
    {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (h0 : ∫ v, f v = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a,
      ‖currentVector f‖ ^ 2 - ε < ‖annN (orbital x.K f) x.Ω‖ ^ 2 := by
  let b : ContDiffBump (0 : Fin 3 → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : IsWeight (b.normed volume) := ⟨⟨b.contDiff_normed, b.hasCompactSupport_normed⟩,
    b.nonneg_normed, b.integral_normed⟩
  obtain ⟨n, c, w, hw, h1⟩ := field_approx (currentVector f) (Real.sqrt_pos.2 (half_pos hε))
  rw [← xvec_coe, ← sumVec_coe, ← lp.coeFn_sub, fockNorm_coe] at h1
  have h2 : ‖xvec (currentVector f) - sumVec c w‖ ^ 2 < ε / 2 := by
    have := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (half_pos hε).le] at this
  rw [norm_sub_sq_re, norm_xvec_sq] at h2
  have h3 := (((Complex.continuous_re.tendsto _).comp (tendsto_current_sum hg hs hχ c hw hf h0)).const_mul
    2).sub (tendsto_localMean_sq hg hs hχ c hw)
  have h4 : ‖currentVector f‖ ^ 2 - ε / 2 <
      2 * (⟪sumVec c w, xvec (currentVector f)⟫_ℂ).re - ‖sumVec c w‖ ^ 2 := by linarith
  filter_upwards [h3.eventually (lt_mem_nhds h4)] with x hx
  have h5 := norm_sub_sq_re (annN (orbital x.K f) x.Ω)
    (localMean x.D (b.normed volume) (weylSum x.D c w x.Ω))
  have h6 := sq_nonneg ‖annN (orbital x.K f) x.Ω -
    localMean x.D (b.normed volume) (weylSum x.D c w x.Ω)‖
  simp only [Function.comp_apply] at hx
  linarith

end LandauDrag.MomentumProof
