-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.WorkBounds
public import LandauDrag.Targets.Driven

@[expose] public section

/-!
# Convergence of the mean of the density field in the driven state

For a fixed time and a fixed test the field is replaced by `sin(τ X) / τ`, a combination of Weyl
operators, up to a small error controlled by the tail. The means are Lipschitz in time, uniformly
along the gas limit, so the convergence is uniform on the time interval.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.WorkProof

open CurrentProof StaticProof

variable {I : Interaction} {a : ℝ} {f g : ℝ → (Fin 3 → ℝ) → ℝ} {T : ℝ}

/-! ### The characteristic function in a coherent state -/

theorem fockInner_smul (c d : ℂ) (Φ Ψ : FockFamily) :
    fockInner (c • Φ) (d • Ψ) = conj c * d * fockInner Φ Ψ := by
  simp only [fockInner, Pi.smul_apply, inner_smul_left, inner_smul_right]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  ring

theorem coherent_char (z v : Lp ℂ 2 dbar) {c : ℂ} (hc : ‖c‖ = 1) :
    fockInner (c • coherentState z) (freeWeyl v (c • coherentState z)) =
      Complex.exp (((2 * (⟪v, z⟫_ℂ).re : ℝ) : ℂ) * Complex.I + ((-(‖v‖ ^ 2 / 2) : ℝ) : ℂ)) := by
  have hcc : conj c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]; simp
  rw [freeWeyl_smul, freeWeyl_coherentState, smul_smul, fockInner_smul, fockInner_coherentState,
    ← mul_assoc, hcc, one_mul, ← Complex.exp_add]
  congr 1
  have h1 : ‖z + Complex.I • v‖ ^ 2 = ‖z‖ ^ 2 + 2 * (⟪v, z⟫_ℂ).im + ‖v‖ ^ 2 := by
    rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, Complex.norm_I, one_mul]
    have h2 : (⟪z, v⟫_ℂ).im = -(⟪v, z⟫_ℂ).im := inner_im_symm (𝕜 := ℂ) _ _
    simp only [RCLike.re_eq_complex_re, Complex.I_mul_re, h2]
    ring
  have h3 : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := (ofReal_norm_sq z).symm
  have h4 : ⟪z, v⟫_ℂ = ((⟪v, z⟫_ℂ).re : ℂ) - ((⟪v, z⟫_ℂ).im : ℂ) * Complex.I := by
    refine Complex.ext ?_ ?_
    · simpa using inner_re_symm (𝕜 := ℂ) z v
    · simpa using inner_im_symm (𝕜 := ℂ) z v
  rw [inner_add_right, inner_smul_right, h1, h3, h4]
  push_cast
  linear_combination (-((⟪v, z⟫_ℂ).im : ℂ)) * Complex.I_mul_I

/-! ### The driven states as one family -/

open Classical in
/-- The driven state at time `t`, chosen at every point of the gas limit. -/
def drivenAt (f : ℝ → (Fin 3 → ℝ) → ℝ) (T t : ℝ) (x : GasPoint) : H (L := x.K) x.N :=
  if h : ∃ F, IsDriven x.J x.D f T x.Ω F then h.choose t else 0

theorem drivenAt_eq (hf : IsDrive f) {t : ℝ} (ht : t ∈ Set.Icc 0 T) {x : GasPoint}
    {F : ℝ → H (L := x.K) x.N} (hF : IsDriven x.J x.D f T x.Ω F) : F t = drivenAt f T t x := by
  have h : ∃ F, IsDriven x.J x.D f T x.Ω F := ⟨F, hF⟩
  rw [drivenAt, dite_eq_left h]
  exact driven_unique x.D hf hF h.choose_spec ht

theorem Good.exists_driven {x : GasPoint} (hx : Good x) (hf : IsDrive f) (hT : 0 ≤ T) :
    ∃ F, IsDriven x.J x.D f T x.Ω F :=
  LandauDrag.exists_driven hx.compact x.D hf hT (ground_mem_physSpace hx.ground)

theorem strongLim_driven (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a)
    (hc : CurrentLaw I a) (hf : IsDrive f) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    StrongLim I a (drivenAt f T t)
      (Complex.exp (drivenPhase f t * Complex.I) • coherentState (amplitude f t)) := by
  intro ε hε
  obtain ⟨n, c, w, hw, h1, h2⟩ := driven_strong hI hg hs hc hf ht hε
  refine ⟨n, c, w, hw, h1, ?_⟩
  filter_upwards [h2, eventually_good hI hg] with x hx hgood
  obtain ⟨F, hF⟩ := hgood.exists_driven hf hT
  rw [← drivenAt_eq hf ht hF]
  exact hx F hF

/-- The characteristic function of a field in the driven state. -/
theorem char_driven (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a)
    (hc : CurrentLaw I a) (hf : IsDrive f) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in posLimit I a, ∀ F, IsDriven x.J x.D f T x.Ω F →
      ‖⟪F t, weyl x.D h (F t)⟫_ℂ -
        Complex.exp (((2 * (⟪oneParticle h, amplitude f t⟫_ℂ).re : ℝ) : ℂ) * Complex.I +
          ((-(‖oneParticle h‖ ^ 2 / 2) : ℝ) : ℂ))‖ < δ := by
  have h1 := strongLim_driven hI hg hs hc hf hT ht
  have h2 := StrongLim.inner hs h1 (h1.weyl hh) hδ
  rw [coherent_char _ _ (Complex.norm_exp_ofReal_mul_I _)] at h2
  filter_upwards [h2] with x hx F hF
  rw [drivenAt_eq hf ht hF]
  exact hx

/-! ### The sine of a field -/

section Sine

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

theorem avg_sub {q q' : Config L N → ℝ} (hq : Continuous q) (hq' : Continuous q')
    (Φ : H (L := L) N) : avg (fun x => q x - q' x) Φ = avg q Φ - avg q' Φ := by
  rw [avg, avg, avg, ← integral_sub (integrable_avg hq Φ) (integrable_avg hq' Φ)]
  simp only [sub_mul]

/-- The mean of the sine of a field is the imaginary part of the mean of a Weyl operator. -/
theorem im_inner_weyl (D τ : ℝ) {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h) (Φ : H (L := L) N) :
    (⟪Φ, weyl D (τ • h) Φ⟫_ℂ).im = avg (fun y => Real.sin (τ * field D h y)) Φ := by
  have hX := Evo.continuous_field (L := L) (N := N) D hh
  have h1 : Continuous fun y : Config L N => Real.cos (τ * field D h y) := by fun_prop
  have h2 : Continuous fun y : Config L N => Real.sin (τ * field D h y) := by fun_prop
  set mc : C(Config L N, ℂ) := ⟨fun y => (Real.cos (τ * field D h y) : ℂ),
    Complex.continuous_ofReal.comp h1⟩ with hmc
  set ms : C(Config L N, ℂ) := ⟨fun y => (Real.sin (τ * field D h y) : ℂ),
    Complex.continuous_ofReal.comp h2⟩ with hms
  have h3 : weyl D (τ • h) Φ = Evo.mulL mc Φ + Complex.I • Evo.mulL ms Φ := by
    rw [Evo.weyl_eq D (isTest_smul τ hh), ← mulL_smul_left, ← mulL_add_left]
    congr 2
    ext y
    change Complex.exp (field D (τ • h) y * Complex.I) =
      (Real.cos (τ * field D h y) : ℂ) + Complex.I * (Real.sin (τ * field D h y) : ℂ)
    rw [field_smul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have h4 : ⟪Φ, Evo.mulL mc Φ⟫_ℂ = _ := inner_real_eq h1 Φ
  have h5 : ⟪Φ, Evo.mulL ms Φ⟫_ℂ = _ := inner_real_eq h2 Φ
  rw [h3, inner_add_right, inner_smul_right, h4, h5]
  simp

end Sine

theorem abs_sub_sin_le (s : ℝ) : |s - Real.sin s| ≤ |s| ^ 3 / 2 := by
  have h1 := (convex_Icc (-|s|) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => r - Real.sin r) (f' := fun r => 1 - Real.cos r) (C := |s| ^ 2 / 2)
    (fun r _ => ((hasDerivAt_id r).sub (Real.hasDerivAt_sin r)).hasDerivWithinAt)
    (fun r hr => by
      rw [Real.norm_of_nonneg (by linarith [Real.cos_le_one r])]
      have h2 := Real.one_sub_sq_div_two_le_cos (x := r)
      have h3 : r ^ 2 ≤ |s| ^ 2 := sq_le_sq' hr.1 hr.2
      linarith)
    (⟨by linarith [abs_nonneg s], abs_nonneg s⟩ : (0 : ℝ) ∈ Set.Icc (-|s|) |s|)
    ⟨neg_abs_le s, le_abs_self s⟩
  simp only [Real.sin_zero, sub_zero, Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  ring

theorem abs_sin_le (s : ℝ) : |Real.sin s| ≤ |s| := by
  have h1 := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sin) (f' := Real.cos) (C := 1)
    (fun r _ => (Real.hasDerivAt_sin r).hasDerivWithinAt)
    (fun r _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one r) (Set.mem_univ 0) (Set.mem_univ s)
  simpa using h1

/-- The error of the replacement of `s` by `sin(τ s) / τ`. -/
theorem sine_error {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (s : ℝ) :
    |s - τ⁻¹ * Real.sin (τ * s)| ≤ 4 * τ ^ 2 * ρ ^ 3 + 4 * max (|s| - ρ) 0 := by
  have h1 : s - τ⁻¹ * Real.sin (τ * s) = τ⁻¹ * (τ * s - Real.sin (τ * s)) := by field_simp
  have h0 : 0 ≤ max (|s| - ρ) 0 := le_max_right _ _
  rcases le_or_gt |s| (2 * ρ) with h | h
  · have h2 : |s - τ⁻¹ * Real.sin (τ * s)| ≤ τ ^ 2 * |s| ^ 3 / 2 := by
      rw [h1, abs_mul, abs_of_pos (inv_pos.2 hτ)]
      calc τ⁻¹ * |τ * s - Real.sin (τ * s)| ≤ τ⁻¹ * (|τ * s| ^ 3 / 2) :=
            mul_le_mul_of_nonneg_left (abs_sub_sin_le _) (inv_nonneg.2 hτ.le)
        _ = τ ^ 2 * |s| ^ 3 / 2 := by
            rw [abs_mul, abs_of_pos hτ]; field_simp
    have h3 : |s| ^ 3 ≤ (2 * ρ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h 3
    have h4 : τ ^ 2 * |s| ^ 3 ≤ τ ^ 2 * (2 * ρ) ^ 3 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    nlinarith
  · have h2 : |τ⁻¹ * Real.sin (τ * s)| ≤ |s| := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hτ), inv_mul_le_iff₀ hτ]
      calc |Real.sin (τ * s)| ≤ |τ * s| := abs_sin_le _
        _ = τ * |s| := by rw [abs_mul, abs_of_pos hτ]
    have h3 := abs_sub s (τ⁻¹ * Real.sin (τ * s))
    have h4 : |s| - ρ ≤ max (|s| - ρ) 0 := le_max_left _ _
    have h5 : 0 ≤ 4 * τ ^ 2 * ρ ^ 3 := by positivity
    linarith

/-- The limit of the mean of `sin(τ X) / τ` as `τ → 0`. -/
theorem tendsto_sine (v r : ℝ) :
    Tendsto (fun τ : ℝ => τ⁻¹ * (Real.exp (-(τ ^ 2 * v / 2)) * Real.sin (2 * (τ * r)))) (𝓝[>] 0)
      (𝓝 (2 * r)) := by
  have h1 : HasDerivAt (fun τ : ℝ => Real.exp (-(τ ^ 2 * v / 2)) * Real.sin (2 * (τ * r)))
      (2 * r) 0 := by
    have h2 : HasDerivAt (fun τ : ℝ => Real.exp (-(τ ^ 2 * v / 2)))
        (Real.exp (-((0 : ℝ) ^ 2 * v / 2)) * -(((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) * v / 2)) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const v).div_const 2).neg.exp
    have h3 : HasDerivAt (fun τ : ℝ => Real.sin (2 * (τ * r)))
        (Real.cos (2 * (0 * r)) * (2 * (1 * r))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const r).const_mul 2).sin
    refine (h2.mul h3).congr_deriv ?_
    simp
  have h4 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left
    (nhdsWithin_mono 0 fun τ (hτ : 0 < τ) => hτ.ne' : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0)
  refine h4.congr fun τ => ?_
  rw [slope_def_field]
  simp [div_eq_inv_mul]

/-! ### Convergence at a fixed time -/

/-- The mean of one field converges at one time. -/
theorem mean_fixed (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a)
    (hc : CurrentLaw I a) (hf : IsDrive f) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, ∀ F, IsDriven x.J x.D f T x.Ω F →
      |avg (field x.D h) (F t) - 2 * (⟪oneParticle h, amplitude f t⟫_ℂ).re| < ε := by
  obtain ⟨R, hR, B, hB, hRB⟩ := test_bound hh
  obtain ⟨ρ, hρ, htail⟩ := tail_small hI hg hs hf hT hR hB (by positivity : 0 < ε / 16)
  set v : ℝ := ‖oneParticle h‖ ^ 2 with hv
  set r : ℝ := (⟪oneParticle h, amplitude f t⟫_ℂ).re with hr
  have hsmall : Tendsto (fun τ : ℝ => 4 * τ ^ 2 * ρ ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun τ : ℝ => 4 * τ ^ 2 * ρ ^ 3 := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h2
  obtain ⟨τ, ⟨h1, h2⟩, hτ⟩ := (((hsmall.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and
    ((Metric.tendsto_nhds.1 (tendsto_sine v r)) (ε / 4) (by positivity))).and
      self_mem_nhdsWithin).exists
  have hτ' : 0 < τ := hτ
  have hτh := isTest_smul τ hh
  filter_upwards [htail, eventually_good hI hg,
    char_driven hI hg hs hc hf hT ht hτh (by positivity : 0 < τ * (ε / 4))] with x a1 hx a2 F hF
  have hX := Evo.continuous_field (L := x.K) (N := x.N) x.D hh
  have hnorm : ‖F t‖ = 1 := by
    rw [driven_norm hx.compact x.D hf (ground_mem_physSpace hx.ground) hF ht, hx.ground.1]
  have hsc : Continuous fun y : Config x.K x.N => Real.sin (τ * field x.D h y) := by fun_prop
  -- the replacement of the field by the sine
  have b1 : |avg (field x.D h) (F t) - τ⁻¹ * avg (fun y => Real.sin (τ * field x.D h y)) (F t)| <
      ε / 4 + ε / 4 := by
    have c1 : Continuous fun y : Config x.K x.N => τ⁻¹ * Real.sin (τ * field x.D h y) :=
      continuous_const.mul hsc
    have c2 : Continuous fun y : Config x.K x.N => 4 * max (|field x.D h y| - ρ) 0 :=
      continuous_const.mul ((hX.abs.sub continuous_const).max continuous_const)
    rw [← avg_mul, ← avg_sub hX c1]
    refine (abs_avg_le _ _).trans_lt ?_
    have e1 : avg (fun y => |field x.D h y - τ⁻¹ * Real.sin (τ * field x.D h y)|) (F t) ≤
        avg (fun y => 4 * τ ^ 2 * ρ ^ 3 + 4 * max (|field x.D h y| - ρ) 0) (F t) :=
      avg_mono (hX.sub c1).abs (continuous_const.add c2) (fun y => sine_error hτ' hρ _) _
    rw [avg_add continuous_const c2, avg_const, avg_mul, hnorm] at e1
    have e2 := a1 F hF h hRB t ht
    linarith
  -- the characteristic function
  have b2 : |τ⁻¹ * avg (fun y => Real.sin (τ * field x.D h y)) (F t) -
      τ⁻¹ * (Real.exp (-(τ ^ 2 * v / 2)) * Real.sin (2 * (τ * r)))| < ε / 4 := by
    have e1 := (Complex.abs_im_le_norm _).trans_lt (a2 F hF)
    have e2 : ‖oneParticle (τ • h)‖ ^ 2 = τ ^ 2 * v := by
      rw [oneParticle_smul hh, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have e3 : (⟪oneParticle (τ • h), amplitude f t⟫_ℂ).re = τ * r := by
      rw [oneParticle_smul hh, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    rw [Complex.sub_im, im_inner_weyl x.D τ hh, e2, e3, Complex.exp_add, ← Complex.ofReal_exp,
      mul_comm (Complex.exp _), Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at e1
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hτ'), inv_mul_lt_iff₀ hτ']
    exact e1
  rw [Real.dist_eq] at h2
  have b3 := abs_sub_abs_le_abs_sub (avg (field x.D h) (F t) - 2 * r) 0
  have b4 : avg (field x.D h) (F t) - 2 * r =
      (avg (field x.D h) (F t) - τ⁻¹ * avg (fun y => Real.sin (τ * field x.D h y)) (F t)) +
      (τ⁻¹ * avg (fun y => Real.sin (τ * field x.D h y)) (F t) -
        τ⁻¹ * (Real.exp (-(τ ^ 2 * v / 2)) * Real.sin (2 * (τ * r)))) +
      (τ⁻¹ * (Real.exp (-(τ ^ 2 * v / 2)) * Real.sin (2 * (τ * r))) - 2 * r) := by ring
  rw [b4]
  refine (abs_add_three _ _ _).trans_lt ?_
  linarith

/-! ### Uniform convergence in time -/

/-- The difference quotients in time of a drive are tests with common bounds. -/
theorem drive_quotient (hg : IsDrive g) (T : ℝ) : ∃ R > 0, ∃ B > 0,
    (∀ t ∈ Set.Icc 0 T, TestBound R B (g t)) ∧ ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, s < t →
      TestBound R B ((t - s)⁻¹ • (g t - g s)) := by
  obtain ⟨R, hR, B, hB, h⟩ := drive_testBound hg T
  obtain ⟨_, _, B₁, hB₁, h₁⟩ := drive_bound (isDrive_timeD hg) T
  choose _ _ B₂ hB₂ h₂ using fun b =>
    drive_bound (isDrive_timeD (Drag.isDrive_spaceDeriv hg b)) T
  have hsum : 0 ≤ ∑ b, B₂ b := Finset.sum_nonneg fun b _ => (hB₂ b).le
  -- the mean value inequality in time
  have hmvt : ∀ {k : ℝ → (Fin 3 → ℝ) → ℝ}, IsDrive k → ∀ {C : ℝ},
      (∀ t ∈ Set.Icc 0 T, ∀ x, |timeD k t x| ≤ C) → ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, s < t →
        ∀ x, |(t - s)⁻¹ * (k t x - k s x)| ≤ C := by
    intro k hk C hC s hs t ht hst x
    have h3 := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => k r x)
      (f' := fun r => timeD k r x) (C := C) (fun r _ => (hasDerivAt_timeD hk r x).hasDerivWithinAt)
      (fun r hr => hC r hr x) hs ht
    have hpos : 0 < t - s := sub_pos.2 hst
    simp only [Real.norm_eq_abs, abs_of_pos hpos] at h3
    rw [abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos]
    linarith
  refine ⟨R, hR, B + B₁ + ∑ b, B₂ b, by positivity, fun t ht => ⟨(h t ht).1, (h t ht).2.1,
    fun x => ((h t ht).2.2.1 x).trans (by linarith),
    fun x b => ((h t ht).2.2.2 x b).trans (by linarith)⟩, fun s hs t ht hst => ⟨?_, fun x hx => ?_,
      fun x => ?_, fun x b => ?_⟩⟩
  · exact isTest_smul _ (isTest_sub (h s hs).1 (h t ht).1)
  · rw [Pi.smul_apply, Pi.sub_apply, (h t ht).2.1 x hx, (h s hs).2.1 x hx, sub_self, smul_zero]
  · refine (hmvt hg (fun t ht => (h₁ t ht).2) s hs t ht hst x).trans ?_
    linarith
  · have hd1 := (h t ht).1.1.differentiable (by simp) x
    have hd2 := (h s hs).1.1.differentiable (by simp) x
    have h3 : fderiv ℝ ((t - s)⁻¹ • (g t - g s)) x (Pi.single b 1) =
        (t - s)⁻¹ * (Drag.spaceDeriv b g t x - Drag.spaceDeriv b g s x) := by
      rw [spaceDeriv_eq hg ht, spaceDeriv_eq hg hs, ((hd1.hasFDerivAt.sub hd2.hasFDerivAt).const_smul
        (t - s)⁻¹).fderiv]
      rfl
    rw [h3]
    refine (hmvt (Drag.isDrive_spaceDeriv hg b) (fun t ht => (h₂ b t ht).2) s hs t ht hst x).trans ?_
    have h4 := Finset.single_le_sum (f := B₂) (fun b _ => (hB₂ b).le) (Finset.mem_univ b)
    linarith

theorem field_sub {L : ℝ} [Fact (0 < L)] {N : ℕ} (D : ℝ) {h k : (Fin 3 → ℝ) → ℝ} (hh : IsTest h)
    (hk : IsTest k) (y : Config L N) : field D (h - k) y = field D h y - field D k y := by
  have h2 : ∀ v : Torus L, periodize (h - k) v = periodize h v - periodize k v := fun v => by
    simp only [periodize, Pi.sub_apply]
    exact (summable_periodize hh _).tsum_sub (summable_periodize hk _)
  simp only [field, h2, Finset.sum_sub_distrib, Pi.sub_apply]
  rw [integral_sub (hh.1.continuous.integrable_of_hasCompactSupport hh.2)
    (hk.1.continuous.integrable_of_hasCompactSupport hk.2)]
  ring

/-- The mean of the field of a drive is Lipschitz in time, uniformly along the gas limit. -/
theorem mean_lipschitz (hI : IsGas a I) (hgl : GroundLaw I a) (hs : StaticLaw I a) (hf : IsDrive f)
    (hg : IsDrive g) (hT : 0 ≤ T) : ∃ C, 0 < C ∧ ∀ᶠ x in posLimit I a, Good x ∧
      ∀ F, IsDriven x.J x.D f T x.Ω F → ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        |avg (field x.D (g t)) (F t) - avg (field x.D (g s)) (F s)| ≤ C * |t - s| := by
  obtain ⟨R, hR, B, hB, h1, h2⟩ := drive_quotient hg T
  obtain ⟨C, hC, h⟩ := apriori hI hgl hs hf hT hR hB
  refine ⟨2 * C, by positivity, h.mono fun x hx => ⟨hx.1, fun F hF => ?_⟩⟩
  have key : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, s < t →
      |avg (field x.D (g t)) (F t) - avg (field x.D (g s)) (F s)| ≤ 2 * C * |t - s| := by
    intro s hs' t ht hst
    have hpos : 0 < t - s := sub_pos.2 hst
    have hb := (hx.2 F hF).2
    have e1 := (hb _ (h1 t ht)).2.1 s t hs'.1 hst.le ht.2
    have e2 := (hb _ (h2 s hs' t ht hst)).1 s hs'
    have c1 := Evo.continuous_field (L := x.K) (N := x.N) x.D (h1 t ht).1
    have c2 := Evo.continuous_field (L := x.K) (N := x.N) x.D (h1 s hs').1
    have e3 : avg (field x.D (g t)) (F s) - avg (field x.D (g s)) (F s) =
        (t - s) * avg (field x.D ((t - s)⁻¹ • (g t - g s))) (F s) := by
      rw [← avg_sub c1 c2, ← avg_mul]
      congr 1
      funext y
      rw [field_smul, field_sub x.D (h1 t ht).1 (h1 s hs').1, ← mul_assoc,
        mul_inv_cancel₀ hpos.ne', one_mul]
    have e4 : |avg (field x.D (g t)) (F s) - avg (field x.D (g s)) (F s)| ≤ (t - s) * C := by
      rw [e3, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left ((abs_avg_le _ _).trans e2) hpos.le
    have e5 := abs_sub_le (avg (field x.D (g t)) (F t)) (avg (field x.D (g t)) (F s))
      (avg (field x.D (g s)) (F s))
    rw [abs_of_pos hpos]
    linarith
  intro s hs' t ht
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact key s hs' t ht hst
  · simp
  · rw [abs_sub_comm, abs_sub_comm t s]; exact key t ht s hs' hst

/-- **The mean of the field of a drive converges uniformly in time.** -/
theorem mean_uniform (hI : IsGas a I) (hgl : GroundLaw I a) (hs : StaticLaw I a)
    (hc : CurrentLaw I a) (hf : IsDrive f) (hg : IsDrive g) (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, ∀ F, IsDriven x.J x.D f T x.Ω F → ∀ t ∈ Set.Icc 0 T,
      |avg (field x.D (g t)) (F t) - 2 * (⟪oneParticle (g t), amplitude f t⟫_ℂ).re| < ε := by
  rcases eq_or_neBot (posLimit I a) with hbot | hne
  · rw [hbot]; exact eventually_bot
  set l : ℝ → ℝ := fun t => 2 * (⟪oneParticle (g t), amplitude f t⟫_ℂ).re with hl
  obtain ⟨C, hC, hlip⟩ := mean_lipschitz hI hgl hs hf hg hT
  have hpt : ∀ t ∈ Set.Icc 0 T, ∀ δ > 0, ∀ᶠ x in posLimit I a, ∀ F, IsDriven x.J x.D f T x.Ω F →
      |avg (field x.D (g t)) (F t) - l t| < δ := fun t ht δ hδ =>
    mean_fixed hI hgl hs hc hf hT ht (hg.isTest ht) hδ
  -- the limit is Lipschitz
  have hll : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |l t - l s| ≤ C * |t - s| := by
    intro s hs' t ht
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨x, hx1, hx2, hx3⟩ := (hlip.and ((hpt s hs' (δ / 2) (by positivity)).and
      (hpt t ht (δ / 2) (by positivity)))).exists
    obtain ⟨F, hF⟩ := hx1.1.exists_driven hf hT
    have e1 := hx1.2 F hF s hs' t ht
    have e2 := hx2 F hF
    have e3 := hx3 F hF
    rw [abs_le] at e1 ⊢
    rw [abs_lt] at e2 e3
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  -- a finite mesh
  obtain ⟨S, hS, hfin, hcov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).finite_cover_balls
    (by positivity : 0 < ε / (4 * C))
  have hmesh : ∀ᶠ x in posLimit I a, ∀ s ∈ S, ∀ F, IsDriven x.J x.D f T x.Ω F →
      |avg (field x.D (g s)) (F s) - l s| < ε / 4 :=
    (eventually_all_finite hfin).2 fun s hs' => hpt s (hS hs') _ (by positivity)
  filter_upwards [hlip, hmesh] with x hx1 hx2 F hF t ht
  obtain ⟨s, hsS, hts⟩ := Set.mem_iUnion₂.1 (hcov ht)
  have hs' := hS hsS
  rw [Metric.mem_ball, Real.dist_eq] at hts
  have e0 : C * |t - s| < ε / 4 := by
    calc C * |t - s| < C * (ε / (4 * C)) := mul_lt_mul_of_pos_left hts hC
      _ = ε / 4 := by field_simp
  have e1 := hx1.2 F hF s hs' t ht
  have e2 := hx2 s hsS F hF
  have e3 := hll s hs' t ht
  change |avg (field x.D (g t)) (F t) - l t| < ε
  rw [abs_le] at e1 e3
  rw [abs_lt] at e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- The time integral of the mean converges. -/
theorem integral_mean (hI : IsGas a I) (hgl : GroundLaw I a) (hs : StaticLaw I a)
    (hc : CurrentLaw I a) (hf : IsDrive f) (hg : IsDrive g) (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, ∀ F, IsDriven x.J x.D f T x.Ω F →
      |(∫ s in (0 : ℝ)..T, avg (field x.D (g s)) (F s)) -
        ∫ s in (0 : ℝ)..T, 2 * (⟪oneParticle (g s), amplitude f s⟫_ℂ).re| < ε := by
  have hδ : 0 < ε / (T + 1) := by positivity
  filter_upwards [mean_uniform hI hgl hs hc hf hg hT hδ] with x hx F hF
  have h1 : IntervalIntegrable (fun s => avg (field x.D (g s)) (F s)) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT]
    have h2 : ContinuousOn (fun s => (⟪F s, Evo.mulL (driveC x.N x.D hg hT s) (F s)⟫_ℂ).re)
        (Set.Icc 0 T) := by
      have h3 : Continuous fun s => Evo.mulL (driveC (L := x.K) x.N x.D hg hT s) :=
        Evo.continuous_mulL.comp (continuous_driveC x.D hg hT)
      exact Complex.continuous_re.comp_continuousOn (hF.1.inner (h3.continuousOn.clm_apply hF.1))
    refine h2.congr fun s hs' => ?_
    simp only [driveC_eq x.D hg hT hs']
    exact (congrArg Complex.re
      (inner_real_eq (Evo.continuous_field x.D (hg.isTest hs')) (F s))).symm
  rw [← intervalIntegral.integral_sub h1 (integral_pairing hg hf hT).1]
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
    (C := ε / (T + 1)) (f := fun s => avg (field x.D (g s)) (F s) -
      2 * (⟪oneParticle (g s), amplitude f s⟫_ℂ).re) fun s hs' => by
    rw [Set.uIoc_of_le hT] at hs'
    exact (hx F hF s (Set.Ioc_subset_Icc_self hs')).le
  rw [sub_zero, abs_of_nonneg hT, Real.norm_eq_abs] at h4
  refine h4.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

end LandauDrag.WorkProof
