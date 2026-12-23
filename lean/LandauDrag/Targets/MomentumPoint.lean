-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.MomentumCurrent
public import LandauDrag.Targets.MomentumCoeff
public import LandauDrag.Targets.LimitTools

@[expose] public section

/-!
# The estimates at one point of the gas limit

The displays (3.4) and (3.6) in terms of the count of the particles, and the state of the first
particle for a nonnegative ground vector.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.MomentumProof

open StaticProof CurrentProof

/-! ### Counts at fixed volume -/

section Fixed

variable {K : ℝ} [Fact (0 < K)] {M N : ℕ} {D m : ℝ} {Ω : H (L := K) (M + 1)}

local notation "μM" m => Measure.pi fun _ : Fin m => (volume : Measure (Torus K))

theorem isBosonic_mulL {g : C(Config K N, ℂ)}
    (hs : ∀ (σ : Equiv.Perm (Fin N)) x, g (fun i => x (σ i)) = g x) {Ψ : H (L := K) N}
    (h : IsBosonic volume Ψ) : IsBosonic volume (Evo.mulL g Ψ) := by
  intro σ
  have h1 := relabel_coe volume N σ Ψ
  rw [h σ] at h1
  ext1
  filter_upwards [relabel_coe volume N σ (Evo.mulL g Ψ),
    (measurePreserving_relabel (volume : Measure (Torus K)) N σ).quasiMeasurePreserving.ae
      (Evo.mulVec_coe g.continuous Ψ), Evo.mulVec_coe g.continuous Ψ, h1] with x h2 h3 h4 h5
  have h4' : Evo.mulL g Ψ x = g x * Ψ x := h4
  have h3' : Evo.mulL g Ψ (fun i => x (σ i)) = g (fun i => x (σ i)) * Ψ fun i => x (σ i) := h3
  rw [h2, h3', h4', hs, ← h5]

theorem isBosonic_weyl (D : ℝ) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) {Ψ : H (L := K) N}
    (h : IsBosonic volume Ψ) : IsBosonic volume (weyl D w Ψ) :=
  isBosonic_mulL (g := Evo.weylC D hw)
    (fun σ x => congrArg (fun r : ℝ => Complex.exp (r * Complex.I)) (Evo.field_symm D w σ x)) h

/-- The function `α ∑_j u(x_j) - r`. -/
def cntC {u : (Fin 3 → ℝ) → ℝ} (hu : IsTest u) (α r : ℝ) : C(Config K N, ℂ) :=
  ⟨fun y => ((α * ∑ j, periodize u (y j) - r : ℝ) : ℂ), Complex.continuous_ofReal.comp
    ((continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (Evo.continuous_periodize' hu).comp (continuous_apply j))).sub continuous_const)⟩

theorem inner_count {u : (Fin 3 → ℝ) → ℝ} (hu : IsTest u) (α r : ℝ) {F Ψ : H (L := K) (M + 1)}
    (hF : IsBosonic volume F) (hΨ : IsBosonic volume Ψ) :
    ⟪F, Evo.mulL (cntC hu α r) Ψ⟫_ℂ =
      ((α * (M + 1) : ℝ) : ℂ) * ⟪F, mh (perC hu) Ψ⟫_ℂ - (r : ℂ) * ⟪F, Ψ⟫_ℂ := by
  have hc : Continuous fun y : Config K (M + 1) => ((∑ j, periodize u (y j) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_finsetSum _ fun j _ =>
      (Evo.continuous_periodize' hu).comp (continuous_apply j))
  have h1 : Evo.mulL (cntC hu α r) Ψ = (α : ℂ) •
      mulVec (fun y => ((∑ j, periodize u (y j) : ℝ) : ℂ)) Ψ - (r : ℂ) • Ψ := by
    ext1
    filter_upwards [Evo.mulVec_coe (cntC hu α r).continuous Ψ, Evo.mulVec_coe hc Ψ,
      Lp.coeFn_sub ((α : ℂ) • mulVec (fun y => ((∑ j, periodize u (y j) : ℝ) : ℂ)) Ψ) ((r : ℂ) • Ψ),
      Lp.coeFn_smul (α : ℂ) (mulVec (fun y => ((∑ j, periodize u (y j) : ℝ) : ℂ)) Ψ),
      Lp.coeFn_smul (r : ℂ) Ψ] with y a1 a2 a3 a4 a5
    have a1' : Evo.mulL (cntC hu α r) Ψ y =
      ((α * ∑ j, periodize u (y j) - r : ℝ) : ℂ) * Ψ y := a1
    rw [a1', a3, Pi.sub_apply, a4, a5, Pi.smul_apply, Pi.smul_apply, a2, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  obtain ⟨C, hC⟩ := LinearAux.bounded_periodize (L := K) hu
  have h2 := inner_mulVec_sum (Evo.continuous_periodize' hu).measurable hC hF hΨ
  have h3 : mulVec (fun x : Config K (M + 1) => (periodize u (x 0) : ℂ)) Ψ = mh (perC hu) Ψ := rfl
  rw [h1, inner_sub_right, inner_smul_right, inner_smul_right, h2, h3]
  push_cast; ring

theorem norm_mulL_weyl (D : ℝ) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (g : C(Config K N, ℂ))
    (Ψ : H (L := K) N) : ‖Evo.mulL g (weyl D w Ψ)‖ = ‖Evo.mulL g Ψ‖ := by
  refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_) <;>
  · filter_upwards [Evo.mulVec_coe g.continuous (weyl D w Ψ), weyl_coe D hw Ψ,
      Evo.mulVec_coe g.continuous Ψ] with x h1 h2 h3
    have h1' : Evo.mulL g (weyl D w Ψ) x = g x * weyl D w Ψ x := h1
    have h3' : Evo.mulL g Ψ x = g x * Ψ x := h3
    rw [h1', h2, h3', norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Display (3.4)**, with the count of the weight. -/
theorem IsState.localMean_weyl (h : IsState D m Ω) {C : ℝ} (hC : 0 ≤ C) {G : H (L := K) (M + 1)}
    (hb : IsBosonic volume G) (hG : ∀ᵐ x ∂μM (M + 1), ‖G x‖ ≤ C * ‖Ω x‖) {R : ℝ} (hK : 2 * R < K)
    {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) (hχR : ∀ v, R < eucl v → χ v = 0)
    {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (hwR : ∀ v, R < eucl v → w v = 0) {B : ℝ}
    (hB : ∀ v, |w v| ≤ B) :
    ‖⟪localMean D χ G, localMean D χ (weyl D w Ω)⟫_ℂ - ⟪G, weyl D w Ω⟫_ℂ‖ ≤
      2 * C * (B + m) / √D + C * ‖Evo.mulL (cntC hχ.1 D⁻¹ (∫ v, χ v)) Ω‖ := by
  have hχt : IsTest χ := hχ.1
  have hρ := isRootW_rootC hK hχ hχR
  have hρχ := rootC_mul (K := K) hχ
  have hPb := isBosonic_weyl D hw h.bosonic
  have h1 := h.pair_weyl hG hρ hw (abs_periodize_le hK hwR hB)
  have h2 := inner_count hχt D⁻¹ (∫ v, χ v) hb hPb
  rw [hχ.2.2, Complex.ofReal_one, one_mul] at h2
  have h3 := inner_localMean (φ := rootC hχ.1 * rootC hχ.1) h.D_pos
    ((orbital_eq hχ.1).trans (by rw [hρχ])) hb hPb
  have hGn : ‖G‖ ≤ C := by
    have := Lp.norm_le_mul_norm_of_ae_le_mul hG
    rwa [h.norm_one, mul_one] at this
  have h4 : ‖⟪G, Evo.mulL (cntC hχt D⁻¹ 1) (weyl D w Ω)⟫_ℂ‖ ≤
      C * ‖Evo.mulL (cntC hχt D⁻¹ (∫ v, χ v)) Ω‖ := by
    rw [hχ.2.2]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_mulL_weyl D hw]
    exact mul_le_mul_of_nonneg_right hGn (norm_nonneg _)
  have hpos : 0 ≤ D⁻¹ * ((M : ℝ) + 1) := by have := h.D_pos; positivity
  have h5 : ⟪localMean D χ G, localMean D χ (weyl D w Ω)⟫_ℂ - ⟪G, weyl D w Ω⟫_ℂ =
      ((D⁻¹ * (M + 1) : ℝ) : ℂ) * (⟪adj (cvec (rootC hχ.1 * rootC hχ.1)) G,
        adj (cvec (rootC hχ.1 * rootC hχ.1)) (weyl D w Ω)⟫_ℂ -
          ⟪G, mh (rootC hχ.1 * rootC hχ.1) (weyl D w Ω)⟫_ℂ) +
        ⟪G, Evo.mulL (cntC hχt D⁻¹ 1) (weyl D w Ω)⟫_ℂ := by
    rw [h3, h2, hρχ]; ring
  rw [h5]
  refine (norm_add_le _ _).trans (add_le_add ?_ h4)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
  exact h1

/-- **The pairing of a local mean with `a(h) Ω`**, with the count of `h w`. -/
theorem IsState.localMean_current (h : IsState D m Ω) {R : ℝ} (hK : 2 * R < K)
    {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) (hχR : ∀ v, R < eucl v → χ v = 0)
    {f ψ : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hfR : ∀ v, R < eucl v → f v = 0)
    (hψ : IsTest ψ) (hψR : ∀ v, R < eucl v → ψ v = 0) (hs : ∀ v, ψ v * f v = f v)
    (h0 : ∫ v, f v = 0) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (hwR : ∀ v, R < eucl v → w v = 0)
    {B : ℝ} (hB : ∀ v, |w v| ≤ B) (hBD : B ≤ √D) :
    ‖⟪localMean D χ (weyl D w Ω), annN (orbital K f) Ω⟫_ℂ -
      (⟪weyl D w Ω, fieldOp D f Ω⟫_ℂ +
        Complex.I * ((∫ v, f v * w v : ℝ) * ⟪weyl D w Ω, Ω⟫_ℂ)) / 2‖ ≤
      √(∫ v, f v * f v) * √(∫ v, ψ v * ψ v) * (m * (B + m) + (m ^ 2 + B ^ 2) / 2) / √D +
        ‖Evo.mulL (cntC (isTest_mul hf hw) D⁻¹ (∫ v, f v * w v)) Ω‖ / 2 := by
  have hD := h.D_pos
  have hρ := isRootW_rootC hK hχ hχR
  have hρχ := rootC_mul (K := K) hχ
  have hPb := isBosonic_weyl D hw h.bosonic
  have hsC : (perC hf : C(Torus K, ℂ)) = perC hψ * perC hf := by
    rw [← perC_mul hK hψ hf hψR hfR]
    ext v
    rw [perC_apply, perC_apply]
    congr 2
    exact (funext hs).symm
  have hi : ∫ v : Torus K, perC hf v = 0 := by rw [integral_perC hK hf hfR, h0, Complex.ofReal_zero]
  have h1 := h.pair_current hρ (star_perC hf) (star_perC hψ) hsC hi (norm_perC hK hf hfR).le
    (norm_perC hK hψ hψR).le hw (abs_periodize_le hK hwR hB) hBD
  have h2 := inner_count (isTest_mul hf hw) D⁻¹ (∫ v, f v * w v) hPb h.bosonic
  rw [perC_mul hK hf hw hfR hwR] at h2
  have h3 : ⟪weyl D w Ω, fieldOp D f Ω⟫_ℂ =
      (((√D)⁻¹ * (M + 1) : ℝ) : ℂ) * ⟪weyl D w Ω, mh (perC hf) Ω⟫_ℂ := by
    have h4 := inner_count hf (√D)⁻¹ 0 hPb h.bosonic
    rw [Complex.ofReal_zero, zero_mul, sub_zero] at h4
    rw [← h4, Evo.fieldOp_eq D hf]
    congr 2
    have : Evo.fieldC D hf = (cntC hf (√D)⁻¹ 0 : C(Config K (M + 1), ℂ)) := by
      ext y
      change ((field D f y : ℝ) : ℂ) = (((√D)⁻¹ * ∑ j, periodize f (y j) - 0 : ℝ) : ℂ)
      rw [field, h0, mul_zero, sub_zero, sub_zero]
    rw [this]
  have h5 : ⟪localMean D χ (weyl D w Ω), annN (orbital K f) Ω⟫_ℂ =
      (((√D)⁻¹ * (M + 1) : ℝ) : ℂ) * ⟪adj (cvec (rootC hχ.1 * rootC hχ.1)) (weyl D w Ω),
        adj (cvec (perC hf)) Ω⟫_ℂ := by
    rw [localMean_eq D χ (φ := rootC hχ.1 * rootC hχ.1) ((orbital_eq hχ.1).trans (by rw [hρχ])) hPb,
      annN_eq _ h.bosonic, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, orbital_eq hf]
    congr 2
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
  have h6 : ‖⟪weyl D w Ω, Evo.mulL (cntC (isTest_mul hf hw) D⁻¹ (∫ v, f v * w v)) Ω⟫_ℂ‖ ≤
      ‖Evo.mulL (cntC (isTest_mul hf hw) D⁻¹ (∫ v, f v * w v)) Ω‖ := by
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_weyl D hw, h.norm_one, one_mul]
  have h7 : ⟪localMean D χ (weyl D w Ω), annN (orbital K f) Ω⟫_ℂ -
      (⟪weyl D w Ω, fieldOp D f Ω⟫_ℂ +
        Complex.I * ((∫ v, f v * w v : ℝ) * ⟪weyl D w Ω, Ω⟫_ℂ)) / 2 =
      ((((√D)⁻¹ * (M + 1) : ℝ) : ℂ) * ⟪adj (cvec (rootC hχ.1 * rootC hχ.1)) (weyl D w Ω),
        adj (cvec (perC hf)) Ω⟫_ℂ -
      ((((√D)⁻¹ * (M + 1) : ℝ) : ℂ) * ⟪weyl D w Ω, mh (perC hf) Ω⟫_ℂ +
        Complex.I * (((D⁻¹ * (M + 1) : ℝ) : ℂ) *
          ⟪weyl D w Ω, mh (perC hf * perC hw) Ω⟫_ℂ)) / 2) +
      Complex.I * ⟪weyl D w Ω, Evo.mulL (cntC (isTest_mul hf hw) D⁻¹ (∫ v, f v * w v)) Ω⟫_ℂ / 2 := by
    rw [h5, h3, h2]; ring
  rw [h7]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right h6 zero_le_two

/-- The two parts of a vector are orthogonal. -/
theorem norm_epart_sq (Ω : H (L := K) (M + 1)) :
    ‖epart Ω‖ ^ 2 = ‖Ω‖ ^ 2 - ‖adj (cvec oneC) Ω‖ ^ 2 := by
  set g := adj (cvec oneC) Ω with hg
  have h1 : ⟪Ω, cpart Ω⟫_ℂ = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    rw [cpart, cst, ← adj_inner_left, ← hg, ofReal_norm_sq]
  have h2 : ‖cpart Ω‖ = ‖g‖ := by
    rw [cpart, cst, norm_tensorWith, norm_oneC, one_mul]
  rw [epart, @norm_sub_sq ℂ, h1, h2]
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
  ring

theorem occMean_const (Ω : H (L := K) (M + 1)) (hb : IsBosonic volume Ω) :
    (occMean (constMode K) Ω).toReal = (M + 1) * ‖adj (cvec oneC) Ω‖ ^ 2 := by
  rw [enorm_annN, ENNReal.toReal_ofReal (sq_nonneg _), constMode_eq, annN_eq _ hb, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]

/-- **The total momentum mass is the depletion per volume.** -/
theorem massInt_one {Φ : H (L := K) N} (hN : 0 < N) (hb : IsBosonic volume Φ) (h1 : ‖Φ‖ = 1)
    {D : ℝ} (hD : D = N / K ^ 3) :
    massInt (fun _ => 1) Φ = D * (1 - (occMean (constMode K) Φ).toReal / N) := by
  have hK : 0 < K := Fact.out
  have hs := hasSum_wt hN hb
  have h2 := hs.summable.tsum_eq_add_tsum_ite 0
  rw [hs.tsum_eq, h1, one_pow, mul_one] at h2
  have h3 : massInt (fun _ => 1) Φ = ∑' n, if n = 0 then 0 else wt Φ n :=
    tsum_congr fun n => by split_ifs <;> simp
  have hκ : kap K ^ 2 * N = D := by
    rw [hD, eq_div_iff (by positivity), mul_right_comm, kap_sq, one_mul]
  have h4 : wt Φ 0 = kap K ^ 2 * (occMean (constMode K) Φ).toReal := by
    rw [wt, enorm_annN, ENNReal.toReal_ofReal (sq_nonneg _), planeWave_zero, constMode_eq]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h5 : D * ((occMean (constMode K) Φ).toReal / N) =
      kap K ^ 2 * (occMean (constMode K) Φ).toReal := by rw [← hκ]; field_simp
  rw [h3, mul_sub, mul_one, h5, ← h4]
  linarith

end Fixed

/-! ### Points of the gas limit -/

/-- The vector of the point is a state in the sense of `IsState`. -/
def StateAt (m : ℝ) : GasPoint → Prop
  | ⟨_, _, 0, _, _, _⟩ => False
  | ⟨K, pos, M + 1, _, D, Ω⟩ => @IsState K pos M D m Ω

/-- What is known about the points of the gas limit. -/
structure Good (m : ℝ) (x : GasPoint) : Prop where
  state : StateAt m x
  N_pos : 0 < x.N
  D_pos : 0 < x.D
  density : x.D = x.N / x.K ^ 3
  bosonic : IsBosonic volume x.Ω
  norm_one : ‖x.Ω‖ = 1
  invariant : ∀ y : Torus x.K, translate y x.Ω = x.Ω

/-- The number `8 / (3 √π)`. -/
def total : ℝ := 8 / (3 * √Real.pi)

theorem total_nonneg : 0 ≤ total := by unfold total; positivity

variable {I : Interaction} {a : ℝ}

/-- A nonnegative ground vector is a state, with any bound of its depletion per volume. -/
theorem good_at {x : GasPoint} (hpos : IsPositiveGround x.J x.Ω) (hr : x.J.Regular x.K x.N)
    (hx : 0 < x.D ∧ 0 < x.K ∧ 0 < x.N ∧ x.D = (x.N : ℝ) / x.K ^ 3) {m : ℝ} (hm : 0 ≤ m)
    (hmass : x.D * (1 - (occMean (constMode x.K) x.Ω).toReal / x.N) ≤ m ^ 2) : Good m x := by
  obtain ⟨hD, hK, hN, hDN⟩ := hx
  have hinv : ∀ y : Torus x.K, translate y x.Ω = x.Ω := fun y => translate_ground hr hpos.1 y
  have hb : IsBosonic volume x.Ω := by
    obtain ⟨-, w, hw, hwΩ, -⟩ := hpos.1
    have h1 : (w .value : H (L := x.K) x.N) ∈ physSpace x.K x.J x.N :=
      Submodule.le_topologicalClosure _ ⟨⟨w, hw⟩, rfl⟩
    rw [hwΩ] at h1
    exact isBosonic_of_mem h1
  refine ⟨?_, hN, hD, hDN, hb, hpos.1.1, hinv⟩
  obtain ⟨K, pos, N, J, D, Ω⟩ := x
  cases N with
  | zero => exact absurd hN (lt_irrefl 0)
  | succ M =>
    have hK' : (0 : ℝ) < K := hK
    simp only at hD hDN hmass hb hinv hpos
    have hocc := occMean_const Ω hb
    refine ⟨hD, ?_, hb, hpos.1.1, hinv, ?_, hm, ?_⟩
    · rw [hDN]; push_cast; field_simp
    · ext1
      filter_upwards [Lp.coeFn_star Ω, hpos.2] with y h1 h2
      rw [h1, Pi.star_apply]
      exact Complex.conj_eq_iff_im.2 h2.2
    · refine le_of_sq_le_sq ?_ hm
      rw [hocc] at hmass
      have h3 : ((M : ℝ) + 1) * ‖adj (cvec oneC) Ω‖ ^ 2 / ((M + 1 : ℕ) : ℝ) =
          ‖adj (cvec oneC) Ω‖ ^ 2 := by push_cast; field_simp
      have h4 : ‖Ω‖ = 1 := hpos.1.1
      rw [h3] at hmass
      rwa [mul_pow, Real.sq_sqrt hD.le, norm_epart_sq, h4, one_pow]

theorem eventually_good (hreg : ∀ᶠ x in gasLimit I a, x.J.Regular x.K x.N) (hd : DepletionLaw I a) :
    ∀ᶠ x in posLimit I a, Good (√(total + 1)) x := by
  filter_upwards [eventually_positive I a, hreg.filter_mono (posLimit_le I a),
    (hd 1 one_pos).filter_mono (posLimit_le I a),
    (density_limit I a 0).filter_mono (posLimit_le I a)] with x hpos hr hdx hx
  refine good_at hpos hr hx (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (by linarith [total_nonneg])]
  have h1 := (abs_lt.1 hdx).2
  have h2 : total = 8 / (3 * √Real.pi) := rfl
  linarith

/-- Without the depletion law the bound depends on the point. -/
theorem eventually_exists_good (hreg : ∀ᶠ x in gasLimit I a, x.J.Regular x.K x.N) :
    ∀ᶠ x in posLimit I a, ∃ m, Good m x := by
  filter_upwards [eventually_positive I a, hreg.filter_mono (posLimit_le I a),
    (density_limit I a 0).filter_mono (posLimit_le I a)] with x hpos hr hx
  refine ⟨√|x.D * (1 - (occMean (constMode x.K) x.Ω).toReal / x.N)|,
    good_at hpos hr hx (Real.sqrt_nonneg _) ?_⟩
  rw [Real.sq_sqrt (abs_nonneg _)]
  exact le_abs_self _

theorem multiple_ae {x : GasPoint} {C : ℝ} {G : H (L := x.K) x.N} (h : IsBoundedMultiple x C G) :
    ∀ᵐ y ∂Measure.pi fun _ : Fin x.N => (volume : Measure (Torus x.K)), ‖G y‖ ≤ C * ‖x.Ω y‖ := by
  obtain ⟨-, F, hF, hG⟩ := h
  filter_upwards [hG] with y hy
  rw [hy, norm_mul]
  exact mul_le_mul_of_nonneg_right (hF y) (norm_nonneg _)

theorem StateAt.norm_localMean {m : ℝ} {x : GasPoint} (hx : StateAt m x) {R C : ℝ}
    (hK : 2 * R < x.K) {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) (hχR : ∀ v, R < eucl v → χ v = 0)
    {G : H (L := x.K) x.N} (hG : IsBoundedMultiple x C G) : ‖localMean x.D χ G‖ ≤ C := by
  have hae := multiple_ae hG
  have hb := hG.1
  clear hG
  obtain ⟨K, pos, N, J, D, Ω⟩ := x
  cases N with
  | zero => exact hx.elim
  | succ M =>
    have hs : IsState D m Ω := hx
    exact hs.norm_localMean hb hae (isRootW_rootC hK hχ hχR)
      ((orbital_eq hχ.1).trans (by rw [rootC_mul hχ]))

theorem StateAt.localMean_weyl {m : ℝ} {x : GasPoint} (hx : StateAt m x) {R C : ℝ} (hC : 0 ≤ C)
    (hK : 2 * R < x.K) {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) (hχR : ∀ v, R < eucl v → χ v = 0)
    {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (hwR : ∀ v, R < eucl v → w v = 0) {B : ℝ}
    (hB : ∀ v, |w v| ≤ B) {G : H (L := x.K) x.N} (hG : IsBoundedMultiple x C G) :
    ‖⟪localMean x.D χ G, localMean x.D χ (weyl x.D w x.Ω)⟫_ℂ - ⟪G, weyl x.D w x.Ω⟫_ℂ‖ ≤
      2 * C * (B + m) / √x.D +
        C * ‖mulVec (fun y => ((x.D⁻¹ * ∑ j, periodize χ (y j) - ∫ v, χ v : ℝ) : ℂ)) x.Ω‖ := by
  have hae := multiple_ae hG
  have hb := hG.1
  clear hG
  obtain ⟨K, pos, N, J, D, Ω⟩ := x
  cases N with
  | zero => exact hx.elim
  | succ M =>
    have hs : IsState D m Ω := hx
    exact hs.localMean_weyl hC hb hae hK hχ hχR hw hwR hB

theorem StateAt.localMean_current {m : ℝ} {x : GasPoint} (hx : StateAt m x) {R : ℝ}
    (hK : 2 * R < x.K) {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) (hχR : ∀ v, R < eucl v → χ v = 0)
    {f ψ : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hfR : ∀ v, R < eucl v → f v = 0)
    (hψ : IsTest ψ) (hψR : ∀ v, R < eucl v → ψ v = 0) (hs : ∀ v, ψ v * f v = f v)
    (h0 : ∫ v, f v = 0) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (hwR : ∀ v, R < eucl v → w v = 0)
    {B : ℝ} (hB : ∀ v, |w v| ≤ B) (hBD : B ≤ √x.D) :
    ‖⟪localMean x.D χ (weyl x.D w x.Ω), annN (orbital x.K f) x.Ω⟫_ℂ -
      (⟪weyl x.D w x.Ω, fieldOp x.D f x.Ω⟫_ℂ +
        Complex.I * ((∫ v, f v * w v : ℝ) * ⟪weyl x.D w x.Ω, x.Ω⟫_ℂ)) / 2‖ ≤
      √(∫ v, f v * f v) * √(∫ v, ψ v * ψ v) * (m * (B + m) + (m ^ 2 + B ^ 2) / 2) / √x.D +
        ‖mulVec (fun y => ((x.D⁻¹ * ∑ j, periodize (fun v => f v * w v) (y j) -
          ∫ v, f v * w v : ℝ) : ℂ)) x.Ω‖ / 2 := by
  obtain ⟨K, pos, N, J, D, Ω⟩ := x
  cases N with
  | zero => exact hx.elim
  | succ M =>
    have hst : IsState D m Ω := hx
    exact hst.localMean_current hK hχ hχR hf hfR hψ hψR hs h0 hw hwR hB hBD

end LandauDrag.MomentumProof
