-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.MomentumFixed

@[expose] public section

/-!
# The pairing of a local mean with `a(h) Ω`, at fixed volume

For `h` of integral zero and a Weyl factor `W`,
`⟨J W, a(h)⟩ = (E[W̄ X(h)] + i E[W̄ D⁻¹ ∑_j (h w)(x_j)]) / 2` up to an error of order `D^{-1/2}`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.MomentumProof

open StaticProof CurrentProof

variable {K : ℝ} [Fact (0 < K)] {M : ℕ} {D m : ℝ} {Ω : H (L := K) (M + 1)}

local notation "μM" m => Measure.pi fun _ : Fin m => (volume : Measure (Torus K))

/-- The mixed terms agree, because `c` and `η` are real. -/
theorem IsState.mixed (h : IsState D m Ω) (g : C(Config K M, ℂ)) (φ : C(Torus K, ℂ)) :
    ⟪mt g (epart Ω), mh φ (cpart Ω)⟫_ℂ = ⟪mt g (cpart Ω), mh φ (epart Ω)⟫_ℂ := by
  have r1 := Lp.coeFn_star (cpart Ω)
  have r2 := Lp.coeFn_star (epart Ω)
  rw [h.cpart_real] at r1
  rw [h.epart_real] at r2
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [r1, r2, mt_coe g (epart Ω), mt_coe g (cpart Ω), mh_coe φ (epart Ω),
    mh_coe φ (cpart Ω)] with x a1 a2 a3 a4 a5 a6
  have b1 : conj (cpart Ω x) = cpart Ω x := a1.symm
  have b2 : conj (epart Ω x) = epart Ω x := a2.symm
  rw [a3, a4, a5, a6, RCLike.inner_apply, RCLike.inner_apply, map_mul, map_mul, b1, b2]
  ring

/-- The remainder of the phase of the first particle after the linear term. -/
def remC (D : ℝ) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) : C(Torus K, ℂ) :=
  headPhase D hw - 1 - (Complex.I * ((√D)⁻¹ : ℝ)) • perC hw

theorem headPhase_eq (D : ℝ) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) :
    (headPhase D hw : C(Torus K, ℂ)) = 1 + (Complex.I * ((√D)⁻¹ : ℝ)) • perC hw + remC D hw := by
  rw [remC]; abel

theorem norm_remC {w : (Fin 3 → ℝ) → ℝ} (hD : 0 < D) (hw : IsTest w) {B : ℝ}
    (hB : ∀ v : Torus K, |periodize w v| ≤ B) (hBD : B ≤ √D) (v : Torus K) :
    ‖remC D hw v‖ ≤ B ^ 2 / D := by
  have hs : 0 < √D := Real.sqrt_pos.2 hD
  set z : ℂ := (((√D)⁻¹ * periodize w v : ℝ) : ℂ) * Complex.I with hz
  have h1 : remC D hw v = Complex.exp z - 1 - z := by
    change Complex.exp z - 1 - (Complex.I * ((√D)⁻¹ : ℝ)) * (periodize w v : ℂ) = _
    rw [hz]; push_cast; ring
  have h2 : ‖z‖ = (√D)⁻¹ * |periodize w v| := by
    rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.2 hs)]
  have h3 : ‖z‖ ≤ (√D)⁻¹ * B := by
    rw [h2]; exact mul_le_mul_of_nonneg_left (hB v) (inv_pos.2 hs).le
  have h4 : ‖z‖ ≤ 1 := h3.trans (by rw [inv_mul_le_iff₀ hs, mul_one]; exact hBD)
  rw [h1]
  refine (Complex.norm_exp_sub_one_sub_id_le h4).trans ?_
  calc ‖z‖ ^ 2 ≤ ((√D)⁻¹ * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = B ^ 2 / D := by rw [mul_pow, inv_pow, Real.sq_sqrt hD.le]; ring

/-- **The expansion of the first coordinate with an explicit error.** The function `h` has integral
zero and `ψ = 1` on its support. -/
theorem IsState.pair_current (h : IsState D m Ω) {ρ : C(Torus K, ℂ)} (hρ : IsRootW ρ)
    {φ ψ : C(Torus K, ℂ)} (hφ : star φ = φ) (hψ : star ψ = ψ) (hs : φ = ψ * φ)
    (h0 : ∫ v, φ v = 0) {a b : ℝ} (ha : ‖cvec φ‖ ≤ a) (hb : ‖cvec ψ‖ ≤ b)
    {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) {B : ℝ} (hB : ∀ v : Torus K, |periodize w v| ≤ B)
    (hBD : B ≤ √D) :
    ‖(((√D)⁻¹ * (M + 1) : ℝ) : ℂ) * ⟪adj (cvec (ρ * ρ)) (weyl D w Ω), adj (cvec φ) Ω⟫_ℂ -
      ((((√D)⁻¹ * (M + 1) : ℝ) : ℂ) * ⟪weyl D w Ω, mh φ Ω⟫_ℂ +
        Complex.I * (((D⁻¹ * (M + 1) : ℝ) : ℂ) * ⟪weyl D w Ω, mh (φ * perC hw) Ω⟫_ℂ)) / 2‖ ≤
      a * b * (m * (B + m) + (m ^ 2 + B ^ 2) / 2) / √D := by
  have hD := h.D_pos
  have hsD : 0 < √D := Real.sqrt_pos.2 hD
  have hk := kap_pos (K := K)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hm0 := h.m_nonneg
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set θ := Evo.weylC (L := K) (N := M) D hw with hθ
  set P := weyl D w Ω with hP
  set c := cpart Ω with hc
  set η := epart Ω with hη
  have hη1 : ‖η‖ ≤ m / √D := by rw [le_div_iff₀ hsD, mul_comm]; exact h.mass
  -- the three error terms
  set X1 : ℂ := ⟪adj (cvec (ρ * ρ)) (P - wc D hw Ω), adj (cvec φ) η⟫_ℂ with hX1
  set X2 : ℂ := ⟪mt θ η, mh φ η⟫_ℂ with hX2
  set X3 : ℂ := ⟪P, mh (φ * remC D hw) Ω⟫_ℂ with hX3
  set T : ℂ := ⟪wc D hw Ω, mh φ Ω⟫_ℂ with hT
  have hwc : wc D hw Ω = mt θ c := by rw [hc, cpart, mt_cst]; rfl
  have e0 : adj (cvec φ) c = 0 := by rw [hc, cpart, adj_cst, h0, map_zero, mul_zero, zero_smul]
  have e1 : adj (cvec φ) Ω = adj (cvec φ) η := by
    conv_lhs => rw [split_eq Ω]
    rw [map_add, ← hc, e0, zero_add]
  have e2 : ⟪adj (cvec (ρ * ρ)) (wc D hw Ω), adj (cvec φ) Ω⟫_ℂ = T := by
    rw [wc, adj_cst, hρ.mean, map_one, mul_one, inner_smul_left, Complex.conj_ofReal,
      adj_cst_inner, mh_inner, hφ]
    rfl
  have e3 : ⟪adj (cvec (ρ * ρ)) P, adj (cvec φ) Ω⟫_ℂ = X1 + T := by
    rw [hX1, map_sub, inner_sub_left, ← e1, e2]; ring
  have e4 : ⟪wc D hw Ω, mh φ c⟫_ℂ = 0 := by rw [wc, hc, cpart, inner_cst_mh φ h0]
  have e5 : T = ⟪mt θ c, mh φ η⟫_ℂ := by
    rw [hT]
    conv_lhs => rw [split_eq Ω, map_add]
    rw [inner_add_right, ← hc]
    have : wc D hw (c + epart Ω) = wc D hw Ω := by rw [hc, ← split_eq]
    rw [this, e4, zero_add, hwc]
  have e6 : ⟪mt θ Ω, mh φ Ω⟫_ℂ = 2 * T + X2 := by
    have e7 : ⟪mt θ c, mh φ c⟫_ℂ = 0 := by rw [← hwc]; exact e4
    have e8 := h.mixed θ φ
    rw [← hc, ← hη] at e8
    calc ⟪mt θ Ω, mh φ Ω⟫_ℂ = ⟪mt θ (c + η), mh φ (c + η)⟫_ℂ := by rw [hc, hη, ← split_eq]
      _ = ⟪mt θ c, mh φ c⟫_ℂ + ⟪mt θ c, mh φ η⟫_ℂ + (⟪mt θ η, mh φ c⟫_ℂ + ⟪mt θ η, mh φ η⟫_ℂ) := by
          rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right]
      _ = _ := by rw [e7, e8, ← e5]; ring
  have e9 : ⟪mt θ Ω, mh φ Ω⟫_ℂ = ⟪P, mh (φ * headPhase D hw) Ω⟫_ℂ := by
    rw [hP, weyl_split D hw, mh_inner, ← mh_mul]
    congr 2
    have : star (headPhase D hw) * (φ * headPhase D hw) = φ := by
      ext v
      have h1 : conj (headPhase D hw v) * headPhase D hw v = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_headPhase]; simp
      change conj (headPhase D hw v) * (φ v * headPhase D hw v) = φ v
      linear_combination φ v * h1
    rw [this]
  have e10 : ⟪mt θ Ω, mh φ Ω⟫_ℂ = ⟪P, mh φ Ω⟫_ℂ +
      (Complex.I * ((√D)⁻¹ : ℝ)) * ⟪P, mh (φ * perC hw) Ω⟫_ℂ + X3 := by
    rw [e9, headPhase_eq, mul_add, mul_add, mul_one, mul_smul_comm, mh_add, mh_add, mh_smul,
      inner_add_right, inner_add_right, inner_smul_right]
  -- the bounds
  have hψφ : ∀ (r : C(Torus K, ℂ)) (F G : H (L := K) (M + 1)),
      ‖⟪F, mh (φ * r) G⟫_ℂ‖ ≤ ‖mh ψ F‖ * ‖mh (φ * r) G‖ := fun r F G => by
    have h1 : φ * r = ψ * (φ * r) := by rw [← mul_assoc, ← hs]
    conv_lhs => rw [h1, mh_mul]
    rw [← hψ, ← mh_inner, hψ]
    exact norm_inner_le_norm _ _
  have hadj : ‖adj (cvec φ) η‖ ≤ a * (kap K * b * (m / √D)) := by
    have h1 : adj (cvec φ) η = adj (cvec φ) (mh ψ η) := by
      conv_lhs => rw [hs, adj_mul, hψ]
    rw [h1]
    refine (norm_adj_le _ _).trans (mul_le_mul ha ?_ (norm_nonneg _) ha0)
    rw [h.norm_mh_epart]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb hk.le) hη1 (norm_nonneg _) (by positivity)
  have b1 : ‖X1‖ ≤ kap K * ((B + m) / √D) * (a * (kap K * b * (m / √D))) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ hadj (norm_nonneg _) (by positivity))
    have h1 := h.norm_weyl_sub hw hB ρ
    rw [hρ.norm, mul_one] at h1
    exact (hρ.norm_adj_le _).trans h1
  have b2 : ‖X2‖ ≤ kap K * b * (m / √D) * (kap K * a * (m / √D)) := by
    have h1 := hψφ 1 (mt θ η) η
    rw [mul_one] at h1
    refine h1.trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · rw [norm_mh_mt ψ (norm_weylC D hw), h.norm_mh_epart]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb hk.le) hη1 (norm_nonneg _) (by positivity)
    · rw [h.norm_mh_epart]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha hk.le) hη1 (norm_nonneg _) (by positivity)
  have b3 : ‖X3‖ ≤ kap K * b * (B ^ 2 / D * (kap K * a)) := by
    refine (hψφ (remC D hw) P Ω).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · rw [hP, norm_mh_weyl D hw, h.norm_mh]
      exact mul_le_mul_of_nonneg_left hb hk.le
    · have h2 : ‖mh (φ * remC D hw) Ω‖ ≤ B ^ 2 / D * ‖mh φ Ω‖ := by
        refine norm_mh_le (Eventually.of_forall fun x => ?_)
        rw [ContinuousMap.mul_apply, norm_mul, norm_mul, norm_mul]
        have := norm_remC hD hw hB hBD (x 0)
        calc ‖φ (x 0)‖ * ‖remC D hw (x 0)‖ * ‖Ω x‖ ≤ ‖φ (x 0)‖ * (B ^ 2 / D) * ‖Ω x‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (norm_nonneg _))
                (norm_nonneg _)
          _ = _ := by ring
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [h.norm_mh]
      exact mul_le_mul_of_nonneg_left ha hk.le
  -- the identity
  have key : (((√D)⁻¹ * (M + 1) : ℝ) : ℂ) * ⟪adj (cvec (ρ * ρ)) P, adj (cvec φ) Ω⟫_ℂ -
      ((((√D)⁻¹ * (M + 1) : ℝ) : ℂ) * ⟪P, mh φ Ω⟫_ℂ +
        Complex.I * (((D⁻¹ * (M + 1) : ℝ) : ℂ) * ⟪P, mh (φ * perC hw) Ω⟫_ℂ)) / 2 =
      (((√D)⁻¹ * (M + 1) : ℝ) : ℂ) * (X1 + (X3 - X2) / 2) := by
    have h1 : ((D⁻¹ * (M + 1) : ℝ) : ℂ) =
        (((√D)⁻¹ * (M + 1) : ℝ) : ℂ) * (((√D)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      have : D⁻¹ = (√D)⁻¹ * (√D)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hD.le]
      rw [this]; ring
    have h2 := e10.symm.trans e6
    rw [e3, h1]
    linear_combination (-(((√D)⁻¹ * (M + 1) : ℝ) : ℂ) / 2) * h2
  rw [key, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have b4 : ‖X1 + (X3 - X2) / 2‖ ≤ ‖X1‖ + (‖X3‖ + ‖X2‖) / 2 := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
  have hkd := h.kap_density
  have hDs : D = √D * √D := (Real.mul_self_sqrt hD.le).symm
  calc (√D)⁻¹ * (M + 1) * ‖X1 + (X3 - X2) / 2‖
      ≤ (√D)⁻¹ * (M + 1) * (kap K * ((B + m) / √D) * (a * (kap K * b * (m / √D))) +
        (kap K * b * (B ^ 2 / D * (kap K * a)) +
          kap K * b * (m / √D) * (kap K * a * (m / √D))) / 2) := by
        refine mul_le_mul_of_nonneg_left (b4.trans ?_) (by positivity)
        linarith
    _ = (√D)⁻¹ * (kap K ^ 2 * (M + 1)) * (a * b * ((B + m) * m / (√D * √D) +
          (B ^ 2 / D + m ^ 2 / (√D * √D)) / 2)) := by field_simp
    _ = a * b * (m * (B + m) + (m ^ 2 + B ^ 2) / 2) / √D := by
        rw [hkd, ← hDs]; field_simp; ring

end LandauDrag.MomentumProof
