-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.MomentumLocal

@[expose] public section

/-!
# The comparison in the remaining coordinates, at fixed volume

`Ω = c + η` with `c` independent of the first particle and `η` of small norm. A Weyl factor `W` is a
phase of the first particle, close to one, times a function of the other particles. These two facts
give the displays (3.4) and (3.6) with explicit errors of order `D^{-1/2}`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.MomentumProof

open StaticProof CurrentProof

variable {K : ℝ} [Fact (0 < K)] {M : ℕ}

local notation "μM" m => Measure.pi fun _ : Fin m => (volume : Measure (Torus K))

/-- The part of a vector that does not depend on the first particle. -/
def cpart (Ω : H (L := K) (M + 1)) : H (L := K) (M + 1) := cst (adj (cvec oneC) Ω)

/-- The other part. -/
def epart (Ω : H (L := K) (M + 1)) : H (L := K) (M + 1) := Ω - cpart Ω

/-- What is used of the ground vector at fixed volume. The number `m²` bounds the momentum mass. -/
structure IsState (D m : ℝ) (Ω : H (L := K) (M + 1)) : Prop where
  D_pos : 0 < D
  density : D * K ^ 3 = M + 1
  bosonic : IsBosonic volume Ω
  norm_one : ‖Ω‖ = 1
  invariant : ∀ y : Torus K, translate y Ω = Ω
  real : star Ω = Ω
  m_nonneg : 0 ≤ m
  mass : √D * ‖epart Ω‖ ≤ m

variable {D m : ℝ} {Ω : H (L := K) (M + 1)}

theorem IsState.kap_density (h : IsState D m Ω) : kap K ^ 2 * (M + 1) = D := by
  rw [← h.density, mul_left_comm, kap_sq, mul_one]

theorem split_eq (Ω : H (L := K) (M + 1)) : Ω = cpart Ω + epart Ω := by rw [epart]; abel

theorem IsState.epart_inv (h : IsState D m Ω) (y : Torus K) : translate y (epart Ω) = epart Ω := by
  have h1 : shiftC y (oneC : C(Torus K, ℂ)) = oneC := rfl
  rw [epart, map_sub, h.invariant, cpart, translate_cst, translate_adj _ _ (h.invariant y), h1]

theorem IsState.cpart_real (h : IsState D m Ω) : star (cpart Ω) = cpart Ω := by
  rw [cpart, star_cst, star_adj_one h.real]

theorem IsState.epart_real (h : IsState D m Ω) : star (epart Ω) = epart Ω := by
  rw [epart, star_sub_eq, h.real, h.cpart_real]

theorem IsState.norm_mh (h : IsState D m Ω) (φ : C(Torus K, ℂ)) :
    ‖mh φ Ω‖ = kap K * ‖cvec φ‖ := by rw [norm_mh_inv φ h.invariant, h.norm_one, mul_one]

theorem IsState.norm_mh_epart (h : IsState D m Ω) (φ : C(Torus K, ℂ)) :
    ‖mh φ (epart Ω)‖ = kap K * ‖cvec φ‖ * ‖epart Ω‖ := norm_mh_inv φ h.epart_inv

/-! ### The local mean -/

theorem localMean_eq (D : ℝ) (χ : (Fin 3 → ℝ) → ℝ) {φ : C(Torus K, ℂ)}
    (hφ : orbital K χ = cvec φ) {G : H (L := K) (M + 1)} (hG : IsBosonic volume G) :
    localMean D χ G = (((√D)⁻¹ * √(M + 1) : ℝ) : ℂ) • adj (cvec φ) G := by
  rw [localMean, hφ, annN_eq _ hG, smul_smul, ← Complex.ofReal_mul]

/-- A root of the weight: a real function `ρ` with `∫ ρ² = 1`. -/
structure IsRootW (ρ : C(Torus K, ℂ)) : Prop where
  real : star ρ = ρ
  mean : ∫ v, (ρ * ρ) v = 1

theorem IsRootW.norm {ρ : C(Torus K, ℂ)} (h : IsRootW ρ) : ‖cvec ρ‖ = 1 := by
  have h1 : ((‖cvec ρ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [ofReal_norm_sq, cvec_inner, ← h.mean]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have h2 : conj (ρ v) = ρ v := congrArg (fun g : C(Torus K, ℂ) => g v) h.real
    simp only [h2, ContinuousMap.mul_apply]
  have h3 : ‖cvec ρ‖ ^ 2 = 1 := by exact_mod_cast h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3

theorem IsRootW.norm_adj_le {ρ : C(Torus K, ℂ)} (h : IsRootW ρ) (Ψ : H (L := K) (M + 1)) :
    ‖adj (cvec (ρ * ρ)) Ψ‖ ≤ ‖mh ρ Ψ‖ := by
  rw [adj_mul, h.real]
  exact (MomentumProof.norm_adj_le _ _).trans (by rw [h.norm, one_mul])

theorem mh_root {ρ : C(Torus K, ℂ)} (h : IsRootW ρ) (Φ Ψ : H (L := K) (M + 1)) :
    ⟪mh ρ Φ, mh ρ Ψ⟫_ℂ = ⟪Φ, mh (ρ * ρ) Ψ⟫_ℂ := by rw [mh_inner, h.real, mh_mul]

/-- The local means of `G` and `Ψ` pair like `G` and `Ψ` with the weight, up to the part of `Ψ` that
depends on the first particle. -/
theorem pair_diff {ρ : C(Torus K, ℂ)} (h : IsRootW ρ) (G Ψ : H (L := K) (M + 1)) (g : H (L := K) M) :
    ‖⟪adj (cvec (ρ * ρ)) G, adj (cvec (ρ * ρ)) Ψ⟫_ℂ - ⟪G, mh (ρ * ρ) Ψ⟫_ℂ‖ ≤
      2 * (‖mh ρ G‖ * ‖mh ρ (Ψ - cst g)‖) := by
  have h1 : ⟪adj (cvec (ρ * ρ)) G, adj (cvec (ρ * ρ)) (cst g)⟫_ℂ = ⟪G, mh (ρ * ρ) (cst g)⟫_ℂ := by
    rw [adj_cst, h.mean, map_one, mul_one, inner_smul_right, adj_inner_left, mh_cst,
      inner_smul_right]
  have h2 : ⟪adj (cvec (ρ * ρ)) G, adj (cvec (ρ * ρ)) Ψ⟫_ℂ - ⟪G, mh (ρ * ρ) Ψ⟫_ℂ =
      ⟪adj (cvec (ρ * ρ)) G, adj (cvec (ρ * ρ)) (Ψ - cst g)⟫_ℂ - ⟪mh ρ G, mh ρ (Ψ - cst g)⟫_ℂ := by
    rw [mh_root h, map_sub, map_sub, inner_sub_right, inner_sub_right, h1]; ring
  rw [h2, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_inner_le_norm _ _))
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (h.norm_adj_le _) (h.norm_adj_le _) (norm_nonneg _) (norm_nonneg _))

/-! ### Weyl factors -/

/-- A periodised test as a continuous function. -/
def perC {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) : C(Torus K, ℂ) :=
  ⟨fun v => (periodize w v : ℂ), Complex.continuous_ofReal.comp (Evo.continuous_periodize' hw)⟩

theorem perC_apply {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (v : Torus K) :
    perC hw v = (periodize w v : ℂ) := rfl

theorem star_perC {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) :
    star (perC hw : C(Torus K, ℂ)) = perC hw := ContinuousMap.ext fun _ => Complex.conj_ofReal _

theorem orbital_eq {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) : orbital K w = cvec (perC hw) := rfl

/-- The phase of the first particle. -/
def headPhase (D : ℝ) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) : C(Torus K, ℂ) :=
  ⟨fun v => Complex.exp (((√D)⁻¹ * periodize w v : ℝ) * Complex.I), by
    have := Evo.continuous_periodize' (L := K) hw
    fun_prop⟩

theorem weyl_split (D : ℝ) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (Ψ : H (L := K) (M + 1)) :
    weyl D w Ψ = mh (headPhase D hw) (mt (Evo.weylC D hw) Ψ) := by
  ext1
  filter_upwards [weyl_coe D hw Ψ, mh_coe (headPhase D hw) (mt (Evo.weylC D hw) Ψ),
    mt_coe (Evo.weylC D hw) Ψ] with x h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc]
  congr 1
  change _ = Complex.exp (((√D)⁻¹ * periodize w (x 0) : ℝ) * Complex.I) *
    Complex.exp (field D w (Fin.tail x) * Complex.I)
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 3
  rw [field, field, Fin.sum_univ_succ]
  simp only [Fin.tail]
  ring

theorem norm_weylC (D : ℝ) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (y : Config K M) :
    ‖Evo.weylC D hw y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem norm_headPhase (D : ℝ) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (v : Torus K) :
    ‖headPhase D hw v‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The vector `W_Y c`. -/
def wc (D : ℝ) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (Ω : H (L := K) (M + 1)) :
    H (L := K) (M + 1) := cst (Evo.mulL (Evo.weylC D hw) (adj (cvec oneC) Ω))

theorem mt_split (D : ℝ) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (Ω : H (L := K) (M + 1)) :
    mt (Evo.weylC D hw) Ω = wc D hw Ω + mt (Evo.weylC D hw) (epart Ω) := by
  conv_lhs => rw [split_eq Ω]
  rw [map_add, cpart, mt_cst]; rfl

theorem norm_mh_weyl (D : ℝ) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (φ : C(Torus K, ℂ))
    (Ψ : H (L := K) (M + 1)) : ‖mh φ (weyl D w Ψ)‖ = ‖mh φ Ψ‖ := by
  refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_) <;>
  · filter_upwards [mh_coe φ (weyl D w Ψ), weyl_coe D hw Ψ, mh_coe φ Ψ] with x h1 h2 h3
    rw [h1, h2, h3, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `W Ω` is locally close to `W_Y c`. -/
theorem IsState.norm_weyl_sub (h : IsState D m Ω) {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) {B : ℝ}
    (hB : ∀ v : Torus K, |periodize w v| ≤ B) (φ : C(Torus K, ℂ)) :
    ‖mh φ (weyl D w Ω - wc D hw Ω)‖ ≤ kap K * ‖cvec φ‖ * ((B + m) / √D) := by
  have hD : 0 < √D := Real.sqrt_pos.2 h.D_pos
  have h1 : weyl D w Ω - wc D hw Ω =
      (weyl D w Ω - mt (Evo.weylC D hw) Ω) + mt (Evo.weylC D hw) (epart Ω) := by
    rw [mt_split]; abel
  have h2 : ‖mh φ (weyl D w Ω - mt (Evo.weylC D hw) Ω)‖ ≤ (√D)⁻¹ * B * ‖mh φ Ω‖ := by
    rw [weyl_split D hw]
    refine norm_mh_le ?_
    filter_upwards [mh_coe (headPhase D hw) (mt (Evo.weylC D hw) Ω), mt_coe (Evo.weylC D hw) Ω,
      Lp.coeFn_sub (mh (headPhase D hw) (mt (Evo.weylC D hw) Ω)) (mt (Evo.weylC D hw) Ω)]
      with x a1 a2 a3
    rw [a3, Pi.sub_apply, a1, a2]
    have a4 : φ (x 0) * (headPhase D hw (x 0) * (Evo.weylC D hw (Fin.tail x) * Ω x) -
        Evo.weylC D hw (Fin.tail x) * Ω x) =
        (headPhase D hw (x 0) - 1) * Evo.weylC D hw (Fin.tail x) * (φ (x 0) * Ω x) := by ring
    have a5 : ‖headPhase D hw (x 0) - 1‖ ≤ (√D)⁻¹ * B := by
      have a6 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (√D)⁻¹ * periodize w (x 0))
      rw [mul_comm Complex.I] at a6
      refine a6.trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hD)]
      exact mul_le_mul_of_nonneg_left (hB _) (inv_pos.2 hD).le
    rw [a4, norm_mul, norm_mul, norm_weylC, mul_one]
    exact mul_le_mul_of_nonneg_right a5 (norm_nonneg _)
  have h3 : ‖epart Ω‖ ≤ m / √D := by
    rw [le_div_iff₀ hD, mul_comm]; exact h.mass
  rw [h1, map_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mh_mt φ (norm_weylC D hw), h.norm_mh_epart]
  rw [h.norm_mh] at h2
  have h4 : 0 ≤ kap K * ‖cvec φ‖ := mul_nonneg kap_pos.le (norm_nonneg _)
  calc _ ≤ (√D)⁻¹ * B * (kap K * ‖cvec φ‖) + kap K * ‖cvec φ‖ * (m / √D) :=
        add_le_add h2 (mul_le_mul_of_nonneg_left h3 h4)
    _ = _ := by field_simp

/-! ### Display (3.4) at fixed volume -/

/-- A vector with the pointwise bound `C` relative to `Ω` has local norms bounded by those of `Ω`. -/
theorem IsState.norm_mh_multiple (h : IsState D m Ω) {C : ℝ} {G : H (L := K) (M + 1)}
    (hG : ∀ᵐ x ∂μM (M + 1), ‖G x‖ ≤ C * ‖Ω x‖) (φ : C(Torus K, ℂ)) :
    ‖mh φ G‖ ≤ C * (kap K * ‖cvec φ‖) := by
  rw [← h.norm_mh]
  refine norm_mh_le ?_
  filter_upwards [hG] with x hx
  rw [norm_mul, norm_mul]
  calc ‖φ (x 0)‖ * ‖G x‖ ≤ ‖φ (x 0)‖ * (C * ‖Ω x‖) :=
        mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = _ := by ring

theorem IsState.norm_localMean (h : IsState D m Ω) {C : ℝ} {G : H (L := K) (M + 1)}
    (hb : IsBosonic volume G) (hG : ∀ᵐ x ∂μM (M + 1), ‖G x‖ ≤ C * ‖Ω x‖) {χ : (Fin 3 → ℝ) → ℝ}
    {ρ : C(Torus K, ℂ)} (hρ : IsRootW ρ) (hχ : orbital K χ = cvec (ρ * ρ)) :
    ‖localMean D χ G‖ ≤ C := by
  have hD : 0 < √D := Real.sqrt_pos.2 h.D_pos
  have h1 : (√D)⁻¹ * √(M + 1) * kap K = 1 := by
    have h2 : √((M : ℝ) + 1) * kap K = √D := by
      rw [← h.kap_density, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq kap_pos.le, mul_comm]
    rw [mul_assoc, h2, inv_mul_cancel₀ hD.ne']
  rw [localMean_eq D χ hχ hb, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (√D)⁻¹ * √(M + 1) * ‖adj (cvec (ρ * ρ)) G‖
      ≤ (√D)⁻¹ * √(M + 1) * (C * (kap K * 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hρ.norm]
        exact (hρ.norm_adj_le _).trans (h.norm_mh_multiple hG ρ)
    _ = C * ((√D)⁻¹ * √(M + 1) * kap K) := by ring
    _ = C := by rw [h1, mul_one]

theorem inner_localMean {χ : (Fin 3 → ℝ) → ℝ} {φ : C(Torus K, ℂ)} (hD : 0 < D)
    (hφ : orbital K χ = cvec φ) {G G' : H (L := K) (M + 1)} (hG : IsBosonic volume G)
    (hG' : IsBosonic volume G') :
    ⟪localMean D χ G, localMean D χ G'⟫_ℂ =
      ((D⁻¹ * (M + 1) : ℝ) : ℂ) * ⟪adj (cvec φ) G, adj (cvec φ) G'⟫_ℂ := by
  rw [localMean_eq D χ hφ hG, localMean_eq D χ hφ hG', inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have h1 := Real.mul_self_sqrt hD.le
  have h2 := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ M + 1)
  have h3 : √D ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  calc (√D)⁻¹ * √(M + 1) * ((√D)⁻¹ * √(M + 1)) = (√D * √D)⁻¹ * (√(M + 1) * √(M + 1)) := by
        rw [mul_inv]; ring
    _ = _ := by rw [h1, h2]

/-- **Display (3.4) with an explicit error.** -/
theorem IsState.pair_weyl (h : IsState D m Ω) {C : ℝ} {G : H (L := K) (M + 1)}
    (hG : ∀ᵐ x ∂μM (M + 1), ‖G x‖ ≤ C * ‖Ω x‖) {ρ : C(Torus K, ℂ)} (hρ : IsRootW ρ)
    {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) {B : ℝ} (hB : ∀ v : Torus K, |periodize w v| ≤ B) :
    D⁻¹ * (M + 1) * ‖⟪adj (cvec (ρ * ρ)) G, adj (cvec (ρ * ρ)) (weyl D w Ω)⟫_ℂ -
      ⟪G, mh (ρ * ρ) (weyl D w Ω)⟫_ℂ‖ ≤ 2 * C * (B + m) / √D := by
  have hD := h.D_pos
  have hs : 0 < √D := Real.sqrt_pos.2 hD
  have h1 := pair_diff hρ G (weyl D w Ω) (Evo.mulL (Evo.weylC D hw) (adj (cvec oneC) Ω))
  have h2 := h.norm_mh_multiple hG ρ
  have h3 := h.norm_weyl_sub hw hB ρ
  rw [hρ.norm, mul_one] at h2 h3
  have h4 : ‖mh ρ G‖ * ‖mh ρ (weyl D w Ω - wc D hw Ω)‖ ≤ C * kap K * (kap K * ((B + m) / √D)) :=
    mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)
  have h5 := h.kap_density
  calc _ ≤ D⁻¹ * (M + 1) * (2 * (C * kap K * (kap K * ((B + m) / √D)))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left h4 zero_le_two
    _ = D⁻¹ * (kap K ^ 2 * (M + 1)) * (2 * C * (B + m) / √D) := by ring
    _ = _ := by rw [h5, inv_mul_cancel₀ hD.ne', one_mul]

end LandauDrag.MomentumProof
