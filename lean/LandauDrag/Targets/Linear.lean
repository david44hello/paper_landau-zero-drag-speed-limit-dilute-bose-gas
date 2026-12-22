-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.StaticSetup
public import LandauDrag.Targets.FockAlgebra
public import LandauDrag.Targets.LinearCoherent
public import LandauDrag.Targets.LinearTest

@[expose] public section

/-!
# Linearisation of the box observable, and the coherent coordinates

One box `β`, one centre `y` and one value `n` of the box count are fixed. All constants depend only
on the support radius `R` and the bound `B` of the test.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- The unitary group `e^{itA}` of the box observable. -/
def boxExp (D : ℝ) (g : (Fin 3 → ℝ) → ℝ) (t : ℝ) (ξ : H (L := L) N) : H (L := L) N :=
  mulVec (fun x => Complex.exp ((t * field D g x : ℝ) * Complex.I)) ξ

namespace LinearAux

theorem bm_exp (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (t : ℝ) :
    BM fun x : Config L N => Complex.exp ((t * field D g x : ℝ) * Complex.I) := by
  refine ⟨Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
    ((measurable_field D hg).const_mul t)).mul_const _), 1, fun x => ?_⟩
  rw [Complex.norm_exp_ofReal_mul_I]

theorem boxExp_eq (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (t : ℝ) (ξ : H (L := L) N) :
    boxExp D g t ξ = mulOp _ (bm_exp D hg t) ξ := rfl

theorem fieldOp_eq_mulOp (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (ξ : H (L := L) N) :
    fieldOp D g ξ = mulOp _ (bm_field D hg) ξ := rfl

theorem hasCount_mulOp {E : ℕ} {β : Fin 3 → ℕ} {n : ℕ} {G : Config L N → ℂ} (hG : BM G)
    {ξ : H (L := L) N} (h : HasCount E β n ξ) : HasCount E β n (mulOp G hG ξ) := by
  rw [hasCount_iff] at h ⊢
  filter_upwards [h, mulOp_coe hG ξ] with x h1 h2 hn
  rw [h2, h1 hn, mul_zero]

theorem norm_mode {E k : ℕ} (hE : 0 < E) (hL : L = E * k) {β : Fin 3 → ℕ} (hβ : ∀ b, β b < k) :
    ‖mode (L := L) E β 0‖ = 1 := (orthonormal_mode hE hL hβ).1 0

end LinearAux

open LinearAux

theorem isBosonic_boxExp (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (t : ℝ)
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) : IsBosonic volume (boxExp D g t ξ) := by
  rw [boxExp_eq D hg]
  exact isBosonic_mulOp _ (fun σ x => by rw [field_symm]) h

theorem hasDerivAt_boxExp (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (ξ : H (L := L) N)
    (t : ℝ) :
    HasDerivAt (fun s => boxExp D g s ξ) (Complex.I • fieldOp D g (boxExp D g t ξ)) t := by
  obtain ⟨C, hC⟩ := bounded_field (L := L) (N := N) D hg
  have hC1 : 0 < |C| + 1 := by positivity
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_pow_sub_sub t one_lt_two)
  refine Asymptotics.IsBigO.of_bound ((|C| + 1) ^ 2 * ‖ξ‖) ?_
  have hev : ∀ᶠ s in 𝓝 t, |s - t| < (|C| + 1)⁻¹ := by
    have h1 : Tendsto (fun s : ℝ => |s - t|) (𝓝 t) (𝓝 |t - t|) :=
      ((continuous_id.sub continuous_const).abs).tendsto t
    rw [sub_self, abs_zero] at h1
    exact h1.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev] with s hs
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖s - t‖ ^ 2), mul_right_comm,
    ← mul_pow]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  have hsm : ∀ (c : ℝ) (V : H (L := L) N), c • V = (c : ℂ) • V := fun c V =>
    RCLike.real_smul_eq_coe_smul (K := ℂ) c V
  rw [hsm, smul_smul]
  filter_upwards [Lp.coeFn_sub (boxExp D g s ξ - boxExp D g t ξ)
      ((((s - t : ℝ) : ℂ) * Complex.I) • fieldOp D g (boxExp D g t ξ)),
    Lp.coeFn_sub (boxExp D g s ξ) (boxExp D g t ξ),
    Lp.coeFn_smul (((s - t : ℝ) : ℂ) * Complex.I) (fieldOp D g (boxExp D g t ξ)),
    mulOp_coe (bm_field D hg) (boxExp D g t ξ), mulOp_coe (bm_exp D hg s) ξ,
    mulOp_coe (bm_exp D hg t) ξ] with x h1 h2 h3 h4 h5 h6
  have h4' : fieldOp D g (boxExp D g t ξ) x = (field D g x : ℂ) * boxExp D g t ξ x := h4
  have h5' : boxExp D g s ξ x = Complex.exp ((s * field D g x : ℝ) * Complex.I) * ξ x := h5
  have h6' : boxExp D g t ξ x = Complex.exp ((t * field D g x : ℝ) * Complex.I) * ξ x := h6
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4', h5', h6', smul_eq_mul]
  set a := field D g x with ha
  have h7 : Complex.exp ((s * a : ℝ) * Complex.I) =
      Complex.exp ((t * a : ℝ) * Complex.I) * Complex.exp (((s - t) * a : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h8 : Complex.exp ((s * a : ℝ) * Complex.I) * ξ x -
      Complex.exp ((t * a : ℝ) * Complex.I) * ξ x -
      ((s - t : ℝ) : ℂ) * Complex.I * ((a : ℂ) * (Complex.exp ((t * a : ℝ) * Complex.I) * ξ x)) =
      Complex.exp ((t * a : ℝ) * Complex.I) * ((Complex.exp (((s - t) * a : ℝ) * Complex.I) - 1 -
        ((s - t) * a : ℝ) * Complex.I) * ξ x) := by
    rw [h7]
    push_cast
    ring
  rw [h8, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h9 : ‖(((s - t) * a : ℝ) : ℂ) * Complex.I‖ = |s - t| * |a| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h10 : |a| ≤ |C| + 1 := (hC x).trans ((le_abs_self C).trans (by linarith))
  have h11 : |s - t| * |a| ≤ (|C| + 1) * |s - t| := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h10 (abs_nonneg _)
  have h12 : (|C| + 1) * |s - t| ≤ 1 := by
    calc (|C| + 1) * |s - t| ≤ (|C| + 1) * (|C| + 1)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hC1.ne'
  refine (Complex.norm_exp_sub_one_sub_id_le (by rw [h9]; exact h11.trans h12)).trans ?_
  rw [h9, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) h11 2

/-- The orbital of the test is orthogonal to the constant mode, bounded by the test, and lives in
the box. -/
theorem boxOrbital_facts {R B : ℝ} (hR : 0 < R) (hB : 0 < B) :
    ∃ C' : ℝ, ∀ (E k : ℕ) (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ) (y : Fin 3 → ℝ)
      (f : (Fin 3 → ℝ) → ℝ), 0 < E → R < √E → L = E * k → (∀ b, β b < k) → y ∈ centres E β →
      TestBound R B f →
        ⟪mode E β 0, boxOrbital (L := L) E β (shift f y)⟫_ℂ = 0 ∧
        ‖boxOrbital (L := L) E β (shift f y)‖ ≤ C' ∧
        ∀ᵐ x, x ∉ cell L E β → boxOrbital (L := L) E β (shift f y) x = 0 := by
  refine ⟨B * √((2 * R) ^ 3), ?_⟩
  intro E k L hF β y f hE hRE hL hβ hy hf
  have hu := norm_mode hE hL hβ
  refine ⟨?_, norm_boxOrbital_le hu hR.le hB.le hf hRE hL hβ hy, inBox_boxOrbital hf hRE hL hβ hy⟩
  rw [boxOrbital_eq hf hRE hL hβ hy]
  exact inner_boxQ hu _

namespace LinearAux

theorem cre_smul (c : ℂ) (κ : Lp ℂ 2 (volume : Measure (Torus L))) (m : ℕ) :
    cre volume (c • κ) m = c • cre volume κ m := by
  rw [cre, cre, ann_smul, map_smulₛₗ, Complex.conj_conj]

theorem creF_smul_left (c : ℂ) (κ : Lp ℂ 2 (volume : Measure (Torus L))) (Ψ : Family L) :
    creF (c • κ) Ψ = c • creF κ Ψ := by
  funext m
  cases m with
  | zero => exact (smul_zero (A := H (L := L) 0) c).symm
  | succ m => rw [creF_apply_succ, cre_smul, Pi.smul_apply, creF_apply_succ]; rfl

theorem annF_smul_left (c : ℂ) (κ : Lp ℂ 2 (volume : Measure (Torus L))) (Ψ : Family L) :
    annF (c • κ) Ψ = conj c • annF κ Ψ := by
  funext m
  rw [annF_apply, ann_smul, Pi.smul_apply, annF_apply]
  rfl

theorem coherent_zero (u : Lp ℂ 2 (volume : Measure (Torus L))) (z : ℂ) :
    coherent u z (0 : H (L := L) N) = 0 := by rw [coherent_eq, map_zero]

/-- The coherent projection of `a*(u) a(κ) ξ`. -/
theorem coherent_hop {u κ : Lp ℂ 2 (volume : Measure (Torus L))} (hu : ‖u‖ = 1)
    (hκ : ⟪u, κ⟫_ℂ = 0) (z : ℂ) {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    coherent u z (hop volume u κ N ξ) = conj z • annF κ (coherent u z ξ) := by
  cases N with
  | zero =>
    rw [hop_zero, coherent_zero]
    funext m
    rw [Pi.smul_apply, annF_apply, coherent_apply_zero z ξ (Nat.succ_pos m), map_zero, smul_zero]
    rfl
  | succ m =>
    rw [hop_succ, coherent_cre hu z (isBosonic_ann volume κ m ξ), annF_coherent hu hκ z h]

/-- The integral of the sum of a coherent projection and a defect. -/
theorem lintegral_coherent_add_shift {u : Lp ℂ 2 (volume : Measure (Torus L))} (hu : ‖u‖ = 1)
    (d : ℝ) {ζ : H (L := L) N} (hζ : IsBosonic volume ζ) {χ : H (L := L) (N + 1)}
    (hχ : IsBosonic volume χ) :
    ∫⁻ z : ℂ, ENNReal.ofReal Real.pi⁻¹ * normSqF ((d : ℂ) • (coherent u z ζ +
      (coherent u z (ann volume u N χ) - z • coherent u z χ))) ≤
      ENNReal.ofReal (d ^ 2 * (2 * (‖ζ‖ ^ 2 + ‖χ‖ ^ 2))) := by
  have h1 : ∀ z : ℂ, ENNReal.ofReal Real.pi⁻¹ * normSqF ((d : ℂ) • (coherent u z ζ +
      (coherent u z (ann volume u N χ) - z • coherent u z χ))) ≤
      ENNReal.ofReal (d ^ 2 * 2) * (ENNReal.ofReal Real.pi⁻¹ * normSqF (coherent u z ζ) +
        ENNReal.ofReal Real.pi⁻¹ *
          normSqF (coherent u z (ann volume u N χ) - z • coherent u z χ)) := fun z => by
    have h2 : ‖(d : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (d ^ 2) := by
      rw [enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [normSqF_smul, h2, ENNReal.ofReal_mul (sq_nonneg d), ENNReal.ofReal_ofNat, ← mul_add,
      mul_left_comm, mul_assoc, mul_left_comm (2 : ℝ≥0∞)]
    gcongr
    exact normSqF_add_le _ _
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left
    ((measurable_normSqF (continuous_coherent u ζ)).const_mul _), lintegral_coherent hu hζ,
    lintegral_shift hu hχ, enorm_sq_eq_ofReal, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem norm_le_one_add {E : ℕ} {β : Fin 3 → ℕ} (hu : ‖mode (L := L) E β 0‖ = 1)
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    ‖nPlus E β N ξ‖ ^ 2 ≤ ‖ξ + nPlus E β N ξ‖ ^ 2 ∧
      (⟪ξ, nPlus E β N ξ⟫_ℂ).re + ‖ξ‖ ^ 2 ≤ ‖ξ + nPlus E β N ξ‖ ^ 2 := by
  have h1 := re_inner_nPlus_nonneg (E := E) (β := β) hu h
  rw [norm_one_add]
  constructor <;> nlinarith [sq_nonneg ‖ξ‖, sq_nonneg ‖nPlus E β N ξ‖]

theorem norm_cre_excited_le {E : ℕ} {β : Fin 3 → ℕ} (hu : ‖mode (L := L) E β 0‖ = 1)
    {κ : Lp ℂ 2 (volume : Measure (Torus L))} (hκ : boxQ E β κ = κ) {ξ : H (L := L) N}
    (h : IsBosonic volume ξ) :
    ‖cre volume κ N ξ‖ ^ 2 ≤ ‖κ‖ ^ 2 * ‖ξ + nPlus E β N ξ‖ ^ 2 := by
  rw [norm_cre_sq volume κ N h]
  calc _ ≤ ‖κ‖ ^ 2 * (⟪ξ, nPlus E β N ξ⟫_ℂ).re + ‖κ‖ ^ 2 * ‖ξ‖ ^ 2 :=
        add_le_add (annSq_le hu hκ h) le_rfl
    _ = ‖κ‖ ^ 2 * ((⟪ξ, nPlus E β N ξ⟫_ℂ).re + ‖ξ‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_one_add hu h).2 (sq_nonneg _)

/-- The arithmetic of the three error terms. -/
theorem linear_bound {D v cf M B b X Z C W n : ℝ} (hD : 0 < D) (hv : 0 < v) (hcf : |cf| ≤ M)
    (hX : 0 ≤ X) (h3 : Z ≤ 2 * ((cf / v * n - D * cf) ^ 2 * X) + 2 * ((B + M) ^ 2 * W ^ 2))
    (h5 : C ≤ b ^ 2 * W ^ 2) :
    D⁻¹ * (2 * (Z + C)) ≤ (4 * M ^ 2 + 4 * (B + M) ^ 2 + 2 * b ^ 2) *
      (D * (n / (D * v) - 1) ^ 2 * X + W ^ 2 / D) := by
  have h6 : D⁻¹ * (cf / v * n - D * cf) ^ 2 = cf ^ 2 * (D * (n / (D * v) - 1) ^ 2) := by
    field_simp
  have h7 : cf ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcf 2
  set S := D * (n / (D * v) - 1) ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have hDi : 0 ≤ D⁻¹ := by positivity
  calc D⁻¹ * (2 * (Z + C))
      ≤ D⁻¹ * (2 * ((2 * ((cf / v * n - D * cf) ^ 2 * X) + 2 * ((B + M) ^ 2 * W ^ 2)) +
          b ^ 2 * W ^ 2)) := by gcongr
    _ = 4 * (D⁻¹ * (cf / v * n - D * cf) ^ 2) * X +
          (4 * (B + M) ^ 2 + 2 * b ^ 2) * (W ^ 2 / D) := by rw [div_eq_mul_inv]; ring
    _ = 4 * cf ^ 2 * (S * X) + (4 * (B + M) ^ 2 + 2 * b ^ 2) * (W ^ 2 / D) := by rw [h6]; ring
    _ ≤ 4 * M ^ 2 * (S * X) + (4 * (B + M) ^ 2 + 2 * b ^ 2) * (W ^ 2 / D) := by gcongr
    _ ≤ (4 * M ^ 2 + 4 * (B + M) ^ 2 + 2 * b ^ 2) * (S * X + W ^ 2 / D) := by
        have h10 : 0 ≤ (4 * (B + M) ^ 2 + 2 * b ^ 2) * (S * X) := by positivity
        have h11 : 0 ≤ 4 * M ^ 2 * (W ^ 2 / D) := by positivity
        linarith

theorem modeVal_le_one {E : ℕ} (hE : 0 < E) : modeVal E ^ 2 ≤ 1 := by
  rw [modeVal_sq]
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  exact_mod_cast hE

end LinearAux

/-- **Display (2.6).** The coherent projection turns the observable into the field
`L_z = (z a*(k) + z̄ a(k)) / √(D v)`. -/
theorem linearise {R B : ℝ} (hR : 0 < R) (hB : 0 < B) :
    ∃ C' : ℝ, ∀ (D : ℝ) (E k n N : ℕ) (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ)
      (y : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (ξ : H (L := L) N),
      1 ≤ D → 0 < E → R < √E → L = E * k → (∀ b, β b < k) → y ∈ centres E β → TestBound R B f →
      (n : ℝ) ≤ 6 * D * E ^ 3 → IsBosonic volume ξ → cutCount E β {n} N ξ = ξ →
        ∫⁻ z : ℂ, ENNReal.ofReal Real.pi⁻¹ *
            normSqF (coherent (mode E β 0) z (fieldOp D (shift f y) ξ) -
              fieldF ((z / (√(D * E ^ 3) : ℝ)) • boxOrbital E β (shift f y))
                (coherent (mode E β 0) z ξ)) ≤
          ENNReal.ofReal (C' * (D * (n / (D * E ^ 3) - 1) ^ 2 * ‖ξ‖ ^ 2 +
            ‖ξ + nPlus E β N ξ‖ ^ 2 / D)) := by
  set M : ℝ := B * (2 * R) ^ 3 with hM
  refine ⟨4 * M ^ 2 + 4 * (B + M) ^ 2 + 2 * (B * √((2 * R) ^ 3)) ^ 2, ?_⟩
  intro D E k n N L hF β y f ξ hD hE hRE hL hβ hy hf _ hξ hc
  have hu : ‖mode (L := L) E β 0‖ = 1 := norm_mode hE hL hβ
  have hc' : HasCount E β n ξ := hc
  have hD0 : 0 < D := by linarith
  have hE1 : (1 : ℝ) ≤ (E : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hE)
  have hE0 : (0 : ℝ) < (E : ℝ) ^ 3 := by linarith
  have hM0 : 0 ≤ M := by positivity
  set g := shift f y with hg
  have hgt : IsTest g := isTest_shift hf.1 y
  set hb := bm_periodize (L := L) hgt with hhb
  set κ := boxOrbital (L := L) E β g with hκ
  set κ' := mixed E β hb with hκ'
  have hκκ : κ' = (modeVal E : ℂ) • κ := mixed_eq hf hRE hL hβ hy
  have hQ : boxQ E β κ' = κ' := congrArg
    (fun A : Lp ℂ 2 (volume : Measure (Torus L)) →L[ℂ] _ => A (mulOp _ hb (mode E β 0)))
    (boxQ_boxQ hu)
  have hort : ⟪mode E β 0, κ'⟫_ℂ = 0 := inner_boxQ hu _
  set cf : ℝ := ∫ v, f v with hcf
  have hcfM : |cf| ≤ M := abs_integral_le hR.le hf
  set d : ℝ := (√D)⁻¹ with hd
  have hd2 : d ^ 2 = D⁻¹ := by rw [hd, inv_pow, Real.sq_sqrt hD0.le]
  have hbos := isBosonic_nPlus' hc' hξ
  -- the vectors of the splitting
  have hsum := sum_gAt (E := E) (β := β) hb (fun x => Complex.conj_ofReal _)
    (fun x hx => by rw [periodize_shift_zero hf hRE hL hβ hy hx, Complex.ofReal_zero]) hξ
  have hcoef : ⟪mode E β 0, mulOp _ hb (mode E β 0)⟫_ℂ = ((cf / (E : ℝ) ^ 3 : ℝ) : ℂ) :=
    coef_eq hf hRE hL hβ hy
  set G := excited E β hb ξ with hG
  set ζ : H (L := L) N := ((cf / (E : ℝ) ^ 3 * n - D * cf : ℝ) : ℂ) • ξ +
    (G - ((cf / (E : ℝ) ^ 3 : ℝ) : ℂ) • nPlus E β N ξ) with hζ
  set χ : H (L := L) (N + 1) := cre volume κ' N ξ with hχ
  have hχb : IsBosonic volume χ := isBosonic_cre volume κ' N ξ
  have hann : ann volume (mode E β 0) N χ = hop volume κ' (mode E β 0) N ξ := by
    rw [hχ, ann_cre_hop volume _ _ N hξ, hort, zero_smul, add_zero]
  have hint : ∫ v, g v = cf := shift_integral f y
  have hfield : fieldOp D g ξ = (d : ℂ) • (ζ + ann volume (mode E β 0) N χ +
      hop volume (mode E β 0) κ' N ξ) := by
    rw [fieldOp_eq D hgt, hsum, hcoef, ← occ_eq_hop, hann, hζ, hint]
    congr 1
    have h1 := nPlus_of_count hc'
    rw [← occ_eq_hop] at h1
    rw [h1]
    push_cast
    module
  have hGb : IsBosonic volume G := by
    have h1 : G = ∑ i, gAt hb i ξ -
        (((cf / (E : ℝ) ^ 3 : ℝ) : ℂ) • hop volume (mode E β 0) (mode E β 0) N ξ +
          hop volume κ' (mode E β 0) N ξ + hop volume (mode E β 0) κ' N ξ) := by
      rw [hsum, hcoef]; abel
    rw [h1]
    exact isBosonic_sub _ (isBosonic_sum_gAt hb hξ) (isBosonic_add _ (isBosonic_add _
      (isBosonic_smul _ _ (isBosonic_hop _ _ _ _ _)) (isBosonic_hop _ _ _ _ _))
      (isBosonic_hop _ _ _ _ _))
  have hζb : IsBosonic volume ζ := isBosonic_add _ (isBosonic_smul _ _ hξ)
    (isBosonic_sub _ hGb (isBosonic_smul _ _ hbos))
  -- the field of the coherent projection
  have hkey : ∀ z : ℂ, coherent (mode E β 0) z (fieldOp D g ξ) -
      fieldF ((z / (√(D * E ^ 3) : ℝ)) • κ) (coherent (mode E β 0) z ξ) =
      (d : ℂ) • (coherent (mode E β 0) z ζ + (coherent (mode E β 0) z
        (ann volume (mode E β 0) N χ) - z • coherent (mode E β 0) z χ)) := fun z => by
    have h1 : (z / (√(D * E ^ 3) : ℝ)) • κ = ((d : ℂ) * z) • κ' := by
      rw [hκκ, smul_smul, Real.sqrt_mul hD0.le, hd, modeVal]
      congr 1
      push_cast
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [h1, fieldF, creF_smul_left, annF_smul_left, creF_coherent hu hort z hξ, map_mul,
      Complex.conj_ofReal, mul_smul, mul_smul, ← coherent_hop hu hort z hξ, hfield, coherent_smul,
      coherent_add, coherent_add]
    module
  simp_rw [hkey]
  refine (lintegral_coherent_add_shift hu d hζb hχb).trans (ENNReal.ofReal_le_ofReal ?_)
  -- the norms
  set W := ‖ξ + nPlus E β N ξ‖ with hW
  have hNW : ‖nPlus E β N ξ‖ ≤ W :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (norm_le_one_add hu hξ).1
  have hGW : ‖G‖ ≤ B * W := by
    refine (norm_excited_le hu hb hB.le (fun x => ?_) hξ).trans
      (mul_le_mul_of_nonneg_left hNW hB.le)
    rw [Complex.norm_real]
    exact periodize_shift_le hf hRE hL hβ hy x
  have hcv : |cf / (E : ℝ) ^ 3| ≤ M := by
    rw [abs_div, abs_of_pos hE0]
    exact (div_le_self (abs_nonneg _) hE1).trans hcfM
  have h2 : ‖G - ((cf / (E : ℝ) ^ 3 : ℝ) : ℂ) • nPlus E β N ξ‖ ≤ (B + M) * W := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, add_mul]
    exact add_le_add hGW (mul_le_mul hcv hNW (norm_nonneg _) hM0)
  have h3 : ‖ζ‖ ^ 2 ≤ 2 * ((cf / (E : ℝ) ^ 3 * n - D * cf) ^ 2 * ‖ξ‖ ^ 2) +
      2 * ((B + M) ^ 2 * W ^ 2) := by
    have h4 : ‖ζ‖ ≤ |cf / (E : ℝ) ^ 3 * n - D * cf| * ‖ξ‖ + (B + M) * W := by
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) h2)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    rw [← sq_abs (cf / (E : ℝ) ^ 3 * n - D * cf), ← mul_pow, ← mul_pow]
    nlinarith [sq_nonneg (|cf / (E : ℝ) ^ 3 * n - D * cf| * ‖ξ‖ - (B + M) * W)]
  have h5 : ‖χ‖ ^ 2 ≤ (B * √((2 * R) ^ 3)) ^ 2 * W ^ 2 := by
    refine (norm_cre_excited_le hu hQ hξ).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [hκκ, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    calc modeVal E ^ 2 * ‖κ‖ ^ 2 ≤ 1 * (B * √((2 * R) ^ 3)) ^ 2 :=
          mul_le_mul (modeVal_le_one hE) (pow_le_pow_left₀ (norm_nonneg _)
            (norm_boxOrbital_le hu hR.le hB.le hf hRE hL hβ hy) 2) (sq_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [hd2]
  exact linear_bound hD0 hE0 hcfM (sq_nonneg _) h3 h5

namespace LinearAux

/-- Gronwall's inequality for the norm of a curve in a Hilbert space. -/
theorem norm_le_exp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedSpace ℝ G]
    {K : ℝ} {ψ ψ' : ℝ → G} (hd : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hb : ∀ t, (⟪ψ t, ψ' t⟫_ℂ).re ≤ K * ‖ψ t‖ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖ψ t‖ ≤ Real.exp (K * t) * ‖ψ 0‖ := by
  have h1 : ∀ s, HasDerivAt (fun s => ‖ψ s‖ ^ 2) (2 * (⟪ψ s, ψ' s⟫_ℂ).re) s := fun s => by
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hd s).inner ℂ (hd s))
    have h3 : (fun s => ‖ψ s‖ ^ 2) = Complex.reCLM ∘ fun s => ⟪ψ s, ψ s⟫_ℂ :=
      funext fun s => (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ s)).symm
    have h4 : Complex.reCLM (⟪ψ s, ψ' s⟫_ℂ + ⟪ψ' s, ψ s⟫_ℂ) = 2 * (⟪ψ s, ψ' s⟫_ℂ).re := by
      rw [← inner_conj_symm (ψ' s) (ψ s), Complex.reCLM_apply, Complex.add_re, Complex.conj_re]
      ring
    rw [h3, ← h4]
    exact h2
  have h5 : ∀ s, HasDerivAt (fun s => Real.exp (-(2 * K) * s) * ‖ψ s‖ ^ 2)
      (Real.exp (-(2 * K) * s) * (-(2 * K)) * ‖ψ s‖ ^ 2 +
        Real.exp (-(2 * K) * s) * (2 * (⟪ψ s, ψ' s⟫_ℂ).re)) s := fun s => by
    have h6 : HasDerivAt (fun s : ℝ => Real.exp (-(2 * K) * s))
        (Real.exp (-(2 * K) * s) * (-(2 * K))) s := by
      simpa using ((hasDerivAt_id s).const_mul (-(2 * K))).exp
    exact h6.mul (h1 s)
  have h7 : Antitone fun s => Real.exp (-(2 * K) * s) * ‖ψ s‖ ^ 2 := by
    refine antitone_of_deriv_nonpos (fun s => (h5 s).differentiableAt) fun s => ?_
    rw [(h5 s).deriv]
    have h8 := mul_le_mul_of_nonneg_left (hb s) (Real.exp_pos (-(2 * K) * s)).le
    nlinarith
  have h9 := h7 ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h9
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h10 : Real.exp (K * t) ^ 2 * Real.exp (-(2 * K) * t) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    push_cast
    ring
  calc ‖ψ t‖ ^ 2 = Real.exp (K * t) ^ 2 * (Real.exp (-(2 * K) * t) * ‖ψ t‖ ^ 2) := by
        rw [← mul_assoc, h10, one_mul]
    _ ≤ Real.exp (K * t) ^ 2 * ‖ψ 0‖ ^ 2 := by gcongr
    _ = _ := by ring

end LinearAux

/-- The number of excitations grows at most by a constant factor along `e^{itA}`, `0 ≤ t ≤ 1`. -/
theorem nPlus_boxExp {R B : ℝ} (hR : 0 < R) (hB : 0 < B) :
    ∃ C' : ℝ, ∀ (D : ℝ) (E k n N : ℕ) (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ)
      (y : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (ξ : H (L := L) N) (t : ℝ),
      1 ≤ D → 0 < E → R < √E → L = E * k → (∀ b, β b < k) → y ∈ centres E β → TestBound R B f →
      (n : ℝ) ≤ 6 * D * E ^ 3 → IsBosonic volume ξ → cutCount E β {n} N ξ = ξ →
      t ∈ Set.Icc (0 : ℝ) 1 →
        ‖boxExp D (shift f y) t ξ + nPlus E β N (boxExp D (shift f y) t ξ)‖ ≤
          C' * ‖ξ + nPlus E β N ξ‖ := by
  set b : ℝ := B * √((2 * R) ^ 3) with hbdef
  have hb0 : 0 ≤ b := by positivity
  refine ⟨Real.exp (6 * b), ?_⟩
  intro D E k n N L hF β y f ξ t hD hE hRE hL hβ hy hf hn hξ hc ht
  have hu : ‖mode (L := L) E β 0‖ = 1 := norm_mode hE hL hβ
  have hD0 : 0 < D := by linarith
  have hE0 : (0 : ℝ) < (E : ℝ) ^ 3 := by positivity
  set g := shift f y with hg
  have hgt : IsTest g := isTest_shift hf.1 y
  set hbm := bm_periodize (L := L) hgt with hhb
  set κ := boxOrbital (L := L) E β g with hκ
  set κ' := mixed E β hbm with hκ'
  have hκκ : κ' = (modeVal E : ℂ) • κ := mixed_eq hf hRE hL hβ hy
  have hQ : boxQ E β κ' = κ' := congrArg
    (fun A : Lp ℂ 2 (volume : Measure (Torus L)) →L[ℂ] _ => A (mulOp _ hbm (mode E β 0)))
    (boxQ_boxQ hu)
  have hbox : InBox E β κ' := by
    filter_upwards [inBox_boxOrbital (L := L) hf hRE hL hβ hy,
      Lp.coeFn_smul (modeVal E : ℂ) κ] with x h1 h2 hx
    rw [hκκ, h2, Pi.smul_apply, h1 hx, smul_zero]
  have hκb : ‖κ'‖ ^ 2 = ((E : ℝ) ^ 3)⁻¹ * ‖κ‖ ^ 2 := by
    rw [hκκ, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, modeVal_sq]
  have hκle : ‖κ‖ ≤ b := norm_boxOrbital_le hu hR.le hB.le hf hRE hL hβ hy
  set d : ℝ := (√D)⁻¹ with hd
  have hd0 : 0 ≤ d := by positivity
  have hd2 : d ^ 2 = D⁻¹ := by rw [hd, inv_pow, Real.sq_sqrt hD0.le]
  set η : ℝ → H (L := L) N := fun s => boxExp D g s ξ with hη
  have hηb : ∀ s, IsBosonic volume (η s) := fun s => isBosonic_boxExp D hgt s hξ
  have hηc : ∀ s, HasCount E β n (η s) := fun s => hasCount_mulOp (bm_exp D hgt s) hc
  set P : H (L := L) N →L[ℂ] H (L := L) N := ContinuousLinearMap.id ℂ _ + nPlus E β N with hP
  have hPa : ∀ x, P x = x + nPlus E β N x := fun x => rfl
  set A : H (L := L) N →L[ℂ] H (L := L) N := mulOp _ (bm_field D hgt) with hA
  have hAf : ∀ x, fieldOp D g x = A x := fun x => rfl
  -- the commutator
  set r : ℝ → H (L := L) N := fun s => (d : ℂ) • (hop volume κ' (mode E β 0) N (η s) -
    hop volume (mode E β 0) κ' N (η s)) with hr
  have hcomm : ∀ s, P (A (η s)) = A (P (η s)) + r s := fun s => by
    have h1 := nPlus_comm (E := E) (β := β) hbm (fun x => Complex.conj_ofReal _)
      (fun x hx => by rw [periodize_shift_zero hf hRE hL hβ hy hx, Complex.ofReal_zero]) (hηb s)
    have h2 : ∀ x : H (L := L) N, A x = (d : ℂ) •
        (∑ i, gAt hbm i x - ((D * ∫ y, g y : ℝ) : ℂ) • x) := fun x => fieldOp_eq D hgt x
    rw [hPa, hPa, map_add, h2 (nPlus E β N (η s)), h2 (η s), map_smul, map_sub, map_smul, h1]
    simp only [hr]
    module
  have hsmall : ∀ (s : ℝ) (x : H (L := L) N),
      ‖x‖ ^ 2 ≤ n * (‖κ'‖ ^ 2 * ‖P (η s)‖ ^ 2) → ‖(d : ℂ) • x‖ ≤ 3 * b * ‖P (η s)‖ := by
    intro s x hx
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, hd2]
    have h1 : D⁻¹ * n * ((E : ℝ) ^ 3)⁻¹ ≤ 6 := by
      rw [mul_right_comm, ← mul_inv, inv_mul_le_iff₀ (by positivity)]
      linarith
    calc D⁻¹ * ‖x‖ ^ 2 ≤ D⁻¹ * (n * (‖κ'‖ ^ 2 * ‖P (η s)‖ ^ 2)) := by gcongr
      _ = D⁻¹ * n * ((E : ℝ) ^ 3)⁻¹ * (‖κ‖ ^ 2 * ‖P (η s)‖ ^ 2) := by rw [hκb]; ring
      _ ≤ 6 * (b ^ 2 * ‖P (η s)‖ ^ 2) := by gcongr
      _ ≤ (3 * b * ‖P (η s)‖) ^ 2 := by nlinarith [sq_nonneg (b * ‖P (η s)‖)]
  have hrle : ∀ s, ‖r s‖ ≤ 6 * b * ‖P (η s)‖ := fun s => by
    have h1 := hsmall s (hop volume κ' (mode E β 0) N (η s)) (norm_hop_left_le hu hbox hQ (hηb s) (hηc s))
    have h2 := hsmall s (hop volume (mode E β 0) κ' N (η s)) (norm_hop_right_le hu hbox hQ (hηb s) (hηc s))
    simp only [hr]
    rw [smul_sub]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hderiv : ∀ s, HasDerivAt (fun s => P (η s)) (P (Complex.I • A (η s))) s := fun s =>
    (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_boxExp D hgt ξ s)
  have hAs : A.adjoint = A := mulOp_adjoint _ fun x => Complex.conj_ofReal _
  have hbound : ∀ s, (⟪P (η s), P (Complex.I • A (η s))⟫_ℂ).re ≤ 6 * b * ‖P (η s)‖ ^ 2 := by
    intro s
    have h1 : (⟪P (η s), A (P (η s))⟫_ℂ).im = 0 := by
      have h2 := inner_self_real hAs (P (η s))
      exact Complex.conj_eq_iff_im.1 h2
    rw [map_smul, hcomm, inner_smul_right, inner_add_right, mul_add, Complex.add_re,
      Complex.I_mul_re, h1, neg_zero, zero_add]
    calc (Complex.I * ⟪P (η s), r s⟫_ℂ).re ≤ ‖Complex.I * ⟪P (η s), r s⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖⟪P (η s), r s⟫_ℂ‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ ‖P (η s)‖ * ‖r s‖ := norm_inner_le_norm _ _
      _ ≤ ‖P (η s)‖ * (6 * b * ‖P (η s)‖) := by gcongr; exact hrle s
      _ = _ := by ring
  have hfin := norm_le_exp hderiv hbound ht.1
  have h0 : η 0 = ξ := by
    simp only [hη]
    rw [boxExp_eq D hgt]
    ext1
    filter_upwards [mulOp_coe (bm_exp D hgt 0) ξ] with x hx
    rw [hx]
    simp
  rw [h0] at hfin
  refine hfin.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
  exact mul_le_of_le_one_right (by positivity) ht.2

/-! ### The law of the coherent coordinate -/

/-- The coherent projection preserves inner products. -/
theorem integral_coherent_inner {u : Lp ℂ 2 (volume : Measure (Torus L))} (hu : ‖u‖ = 1)
    {Φ Ψ : H (L := L) N} (hΦ : IsBosonic volume Φ) (hΨ : IsBosonic volume Ψ) :
    Integrable (fun z : ℂ => innerF (coherent u z Φ) (coherent u z Ψ)) ∧
      ∫ z : ℂ, (Real.pi⁻¹ : ℂ) * innerF (coherent u z Φ) (coherent u z Ψ) = ⟪Φ, Ψ⟫_ℂ := by
  exact ⟨integrable_innerF Φ Ψ, integral_innerF hu hΦ hΨ⟩

/-- The coordinate `|z|²` is concentrated at the box count `n`. The left side is
`⟨(1 - N₊)² + n₀ + 1⟩` with `n₀ = n - N₊`. -/
theorem coherent_spread :
    ∃ C' : ℝ, ∀ (E k n N : ℕ) (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ) (ξ : H (L := L) N),
      0 < E → L = E * k → (∀ b, β b < k) → IsBosonic volume ξ → cutCount E β {n} N ξ = ξ →
        ∫⁻ z : ℂ, ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 - n) ^ 2) *
            normSqF (coherent (mode E β 0) z ξ) ≤
          ENNReal.ofReal (C' * ((n + 1) * ‖ξ‖ ^ 2 + ‖ξ + nPlus E β N ξ‖ ^ 2)) := by
  refine ⟨2, ?_⟩
  intro E k n N L hF β ξ hE hL hβ hξ hc
  have hu : ‖mode (L := L) E β 0‖ = 1 := norm_mode hE hL hβ
  have hc' : HasCount E β n ξ := hc
  have h1 : ∀ z : ℂ, ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 - n) ^ 2) *
      normSqF (coherent (mode E β 0) z ξ) = ENNReal.ofReal Real.pi⁻¹ *
        ENNReal.ofReal ((‖z‖ ^ 2 - n) ^ 2 * nrm (coherent (mode E β 0) z ξ)) := fun z => by
    rw [normSqF_eq (fs_coherent _ z ξ), ENNReal.ofReal_mul (by positivity), mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [h1]
  rw [lintegral_pi (integrable_spread hu n hξ) fun z => mul_nonneg (sq_nonneg _) (nrm_nonneg _),
    integral_spread_count hu n hξ hc']
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := re_inner_nPlus_nonneg (E := E) (β := β) hu hξ
  have h3 := (norm_le_one_add hu hξ).1
  have h4 : 0 ≤ (n : ℝ) * ‖ξ‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖ξ‖, sq_nonneg ‖ξ + nPlus E β N ξ‖]

namespace LinearAux

variable {E : ℕ} {β : Fin 3 → ℕ}

/-- `N₊ a*(u₀) = a*(u₀) N₊`. -/
theorem nPlus_cre_mode (hu : ‖mode (L := L) E β 0‖ = 1) {n : ℕ} {χ : H (L := L) N}
    (h : IsBosonic volume χ) (hc : HasCount E β n χ) :
    nPlus E β (N + 1) (cre volume (mode E β 0) N χ) =
      cre volume (mode E β 0) N (nPlus E β N χ) := by
  rw [nPlus_of_count (HasCount.cre (inBox_mode E β 0) hc), nPlus_of_count hc, hop_succ,
    ann_cre_hop volume _ _ N h, inner_self_eq_norm_sq_to_K, hu, map_sub, map_add, map_smul, map_smul]
  push_cast
  module

/-- `N₊ a*(κ) = a*(κ) (N₊ + 1)` for an excited orbital `κ`. -/
theorem nPlus_cre {κ : Lp ℂ 2 (volume : Measure (Torus L))} (hb : InBox E β κ)
    (h0 : ⟪mode E β 0, κ⟫_ℂ = 0) {n : ℕ} {ξ : H (L := L) N} (h : IsBosonic volume ξ)
    (hc : HasCount E β n ξ) :
    nPlus E β (N + 1) (cre volume κ N ξ) = cre volume κ N (ξ + nPlus E β N ξ) := by
  rw [nPlus_of_count (HasCount.cre hb hc), nPlus_of_count hc, ← cre_hop volume h0 N h, map_add,
    map_sub, map_smul]
  push_cast
  module

/-- `N₊ a(κ) = a(κ) (N₊ - 1)` for an excited orbital `κ`. -/
theorem nPlus_ann {κ : Lp ℂ 2 (volume : Measure (Torus L))} (hb : InBox E β κ)
    (h0 : ⟪mode E β 0, κ⟫_ℂ = 0) {n : ℕ} {ξ : H (L := L) (N + 1)}
    (hc : HasCount E β (n + 1) ξ) :
    nPlus E β N (ann volume κ N ξ) = ann volume κ N (nPlus E β (N + 1) ξ - ξ) := by
  rw [nPlus_of_count (HasCount.ann hb hc), nPlus_of_count hc,
    ← ann_hop volume (inner_eq_zero_symm.1 h0) N, map_sub, map_sub, map_smul]
  push_cast
  module

theorem norm_cre_mode_le (hu : ‖mode (L := L) E β 0‖ = 1) {n : ℕ} {χ : H (L := L) N}
    (h : IsBosonic volume χ) (hc : HasCount E β n χ) :
    ‖cre volume (mode E β 0) N χ‖ ^ 2 ≤ (n + 1) * ‖χ‖ ^ 2 := by
  rw [norm_cre_sq volume _ N h, annSq_mode hc, hu]
  have := re_inner_nPlus_nonneg (E := E) (β := β) hu h
  linarith

theorem hasCount_nPlus (hu : ‖mode (L := L) E β 0‖ = 1) {n : ℕ} {ξ : H (L := L) N}
    (hc : HasCount E β n ξ) : HasCount E β n (nPlus E β N ξ) := by
  have h1 := hasCount_iff.1 hc
  have h2 : HasCount E β n (hop volume (mode E β 0) (mode E β 0) N ξ) := by
    have h3 := (occ_cutCount (L := L) E β 0 {n} N).eq
    have h4 := congrArg (fun A : H (L := L) N →L[ℂ] H (L := L) N => A ξ) h3
    change occ volume (mode E β 0) N (cutCount E β {n} N ξ) =
      cutCount E β {n} N (occ volume (mode E β 0) N ξ) at h4
    rw [show cutCount E β {n} N ξ = ξ from hc, occ_eq_hop] at h4
    exact h4.symm
  rw [nPlus_of_count hc]
  change cutCount E β {n} N _ = _
  rw [map_sub, map_smul, show cutCount E β {n} N ξ = ξ from hc,
    show cutCount E β {n} N (hop volume (mode E β 0) (mode E β 0) N ξ) = _ from h2]

theorem hasCount_add {n : ℕ} {ξ η : H (L := L) N} (h : HasCount E β n ξ) (h' : HasCount E β n η) :
    HasCount E β n (ξ + η) := by
  change cutCount E β {n} N _ = _
  rw [map_add, show cutCount E β {n} N ξ = ξ from h, show cutCount E β {n} N η = η from h']

theorem hasCount_sub {n : ℕ} {ξ η : H (L := L) N} (h : HasCount E β n ξ) (h' : HasCount E β n η) :
    HasCount E β n (ξ - η) := by
  change cutCount E β {n} N _ = _
  rw [map_sub, show cutCount E β {n} N ξ = ξ from h, show cutCount E β {n} N η = η from h']

theorem eq_zero_of_count {n : ℕ} (hn : 0 < n) {ξ : H (L := L) 0} (h : HasCount E β n ξ) :
    ξ = 0 := by
  ext1
  filter_upwards [hasCount_iff.1 h, Lp.coeFn_zero ℂ 2
    (Measure.pi fun _ : Fin 0 => (volume : Measure (Torus L)))] with x h1 h2
  rw [h2, h1 (by have := countIn_le (cell L E β) x; omega)]
  rfl

/-- The second moment of `|z|² - n` in the part of the field that creates. -/
theorem spread_cre_le (hu : ‖mode (L := L) E β 0‖ = 1)
    {κ : Lp ℂ 2 (volume : Measure (Torus L))} (hb : InBox E β κ) (h0 : ⟪mode E β 0, κ⟫_ℂ = 0)
    {n : ℕ} (hn : 0 < n) {ξ : H (L := L) N} (h : IsBosonic volume ξ) (hc : HasCount E β n ξ) :
    ∫ z : ℂ, Real.pi⁻¹ * ((‖z‖ ^ 2 - n) ^ 2 * nrm (coherent (mode E β 0) z
      (cre volume (mode E β 0) (N + 1) (cre volume κ N ξ)))) ≤
      45 * n ^ 2 * (‖κ‖ ^ 2 * ‖ξ + nPlus E β N ξ‖ ^ 2) := by
  have hQ := boxQ_eq_self hb h0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hχb := isBosonic_cre volume κ N ξ
  have hχc := HasCount.cre hb hc
  have hηb : IsBosonic volume (ξ + nPlus E β N ξ) := isBosonic_add _ h (isBosonic_nPlus' hc h)
  have hηc : HasCount E β n (ξ + nPlus E β N ξ) := hasCount_add hc (hasCount_nPlus hu hc)
  have hψb := isBosonic_cre volume (mode (L := L) E β 0) (N + 1) (cre volume κ N ξ)
  have hψc := HasCount.cre (inBox_mode (L := L) E β 0) hχc
  rw [integral_spread_count hu n hψb hψc, nPlus_cre_mode hu hχb hχc, nPlus_cre hb h0 h hc]
  have h1 := re_inner_nPlus_nonneg (E := E) (β := β) hu hψb
  rw [nPlus_cre_mode hu hχb hχc, nPlus_cre hb h0 h hc] at h1
  have h2 := norm_cre_mode_le hu hχb hχc
  have h3 := norm_cre_excited_le hu hQ h
  have h4 := norm_cre_mode_le hu (isBosonic_cre volume κ N (ξ + nPlus E β N ξ))
    (HasCount.cre hb hηc)
  have h5 : ‖cre volume κ N (ξ + nPlus E β N ξ)‖ ^ 2 ≤
      (n + 1) * (‖κ‖ ^ 2 * ‖ξ + nPlus E β N ξ‖ ^ 2) := by
    rw [norm_cre_sq volume κ N hηb]
    have h6 := annSq_le hu hQ hηb
    have h7 := mul_le_mul_of_nonneg_left (re_inner_nPlus_le hηc) (sq_nonneg ‖κ‖)
    linarith
  set w := ‖κ‖ ^ 2 * ‖ξ + nPlus E β N ξ‖ ^ 2 with hw
  have hw0 : 0 ≤ w := by positivity
  set a := ‖cre volume (mode E β 0) (N + 1) (cre volume κ N ξ)‖ ^ 2 with ha
  set c := ‖cre volume (mode E β 0) (N + 1) (cre volume κ N (ξ + nPlus E β N ξ))‖ ^ 2 with hcdef
  push_cast at h2 h4 ⊢
  have h8 : a ≤ 3 * n * w := by
    calc a ≤ (n + 1 + 1) * ‖cre volume κ N ξ‖ ^ 2 := h2
      _ ≤ (n + 1 + 1) * w := by gcongr
      _ ≤ 3 * n * w := by gcongr; linarith
  have h9 : c ≤ 6 * n ^ 2 * w := by
    calc c ≤ (n + 1 + 1) * ‖cre volume κ N (ξ + nPlus E β N ξ)‖ ^ 2 := h4
      _ ≤ (n + 1 + 1) * ((n + 1) * w) := by gcongr
      _ ≤ (3 * n) * ((2 * n) * w) := by gcongr <;> linarith
      _ = 6 * n ^ 2 * w := by ring
  have h10 : ((n : ℝ) + 12) * a ≤ 13 * n * (3 * n * w) := by
    refine mul_le_mul (by linarith) h8 (sq_nonneg _) (by positivity)
  have h11 : ((n : ℝ) + 1 + 1 + 1 - n) ^ 2 + (n + 1 + 1 + 1) = n + 12 := by ring
  have h12 : (2 * ((n : ℝ) + 1 + 1 + 1 - n) + 1) = 7 := by ring
  rw [h11, h12]
  linarith

/-- The second moment of `|z|² - n` in the part of the field that annihilates. -/
theorem spread_ann_le (hu : ‖mode (L := L) E β 0‖ = 1)
    {κ : Lp ℂ 2 (volume : Measure (Torus L))} (hb : InBox E β κ) (h0 : ⟪mode E β 0, κ⟫_ℂ = 0)
    {n : ℕ} {ξ : H (L := L) (N + 1)} (h : IsBosonic volume ξ) (hc : HasCount E β (n + 1) ξ) :
    ∫ z : ℂ, Real.pi⁻¹ * ((‖z‖ ^ 2 - (n + 1 : ℕ)) ^ 2 * nrm (coherent (mode E β 0) z
      (cre volume (mode E β 0) N (ann volume κ N ξ)))) ≤
      4 * (n + 1 : ℕ) ^ 2 * (‖κ‖ ^ 2 * ‖ξ + nPlus E β (N + 1) ξ‖ ^ 2) := by
  have hQ := boxQ_eq_self hb h0
  have hχb := isBosonic_ann volume κ N ξ
  have hχc := HasCount.ann hb hc
  have hηb : IsBosonic volume (nPlus E β (N + 1) ξ - ξ) := isBosonic_sub _ (isBosonic_nPlus' hc h) h
  have hηc : HasCount E β (n + 1) (nPlus E β (N + 1) ξ - ξ) :=
    hasCount_sub (hasCount_nPlus hu hc) hc
  have hψb := isBosonic_cre volume (mode (L := L) E β 0) N (ann volume κ N ξ)
  have hψc := HasCount.cre (inBox_mode (L := L) E β 0) hχc
  rw [integral_spread_count hu _ hψb hψc, nPlus_cre_mode hu hχb hχc, nPlus_ann hb h0 hc]
  have h1 := re_inner_nPlus_nonneg (E := E) (β := β) hu hψb
  rw [nPlus_cre_mode hu hχb hχc, nPlus_ann hb h0 hc] at h1
  have h2 := norm_cre_mode_le hu hχb hχc
  have h13 := norm_le_one_add hu h
  have h14 := re_inner_nPlus_nonneg (E := E) (β := β) hu h
  have h3 : ‖ann volume κ N ξ‖ ^ 2 ≤ ‖κ‖ ^ 2 * ‖ξ + nPlus E β (N + 1) ξ‖ ^ 2 := by
    have h6 := annSq_le hu hQ h
    rw [annSq_succ] at h6
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    linarith [h13.2, sq_nonneg ‖ξ‖]
  have h4 := norm_cre_mode_le hu (isBosonic_ann volume κ N (nPlus E β (N + 1) ξ - ξ))
    (HasCount.ann hb hηc)
  have h15 : ‖nPlus E β (N + 1) ξ - ξ‖ ^ 2 ≤ ‖ξ + nPlus E β (N + 1) ξ‖ ^ 2 := by
    have h16 : ‖ξ - nPlus E β (N + 1) ξ‖ ^ 2 = ‖ξ‖ ^ 2 -
        2 * (⟪ξ, nPlus E β (N + 1) ξ⟫_ℂ).re + ‖nPlus E β (N + 1) ξ‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) ξ (nPlus E β (N + 1) ξ)
    rw [norm_sub_rev, h16, norm_one_add]
    linarith
  have h5 : ‖ann volume κ N (nPlus E β (N + 1) ξ - ξ)‖ ^ 2 ≤
      (n + 1) * (‖κ‖ ^ 2 * ‖ξ + nPlus E β (N + 1) ξ‖ ^ 2) := by
    have h6 := annSq_le hu hQ hηb
    rw [annSq_succ] at h6
    refine h6.trans ?_
    calc ‖κ‖ ^ 2 * (⟪nPlus E β (N + 1) ξ - ξ, nPlus E β (N + 1) (nPlus E β (N + 1) ξ - ξ)⟫_ℂ).re
        ≤ ‖κ‖ ^ 2 * ((n + 1 : ℕ) * ‖nPlus E β (N + 1) ξ - ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (re_inner_nPlus_le hηc) (sq_nonneg _)
      _ ≤ ‖κ‖ ^ 2 * ((n + 1 : ℕ) * ‖ξ + nPlus E β (N + 1) ξ‖ ^ 2) := by gcongr
      _ = _ := by push_cast; ring
  set w := ‖κ‖ ^ 2 * ‖ξ + nPlus E β (N + 1) ξ‖ ^ 2 with hw
  have hw0 : 0 ≤ w := by positivity
  set a := ‖cre volume (mode E β 0) N (ann volume κ N ξ)‖ ^ 2 with ha
  set c := ‖cre volume (mode E β 0) N (ann volume κ N (nPlus E β (N + 1) ξ - ξ))‖ ^ 2 with hcdef
  push_cast
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h8 : a ≤ (n + 1) * w := h2.trans (by gcongr)
  have h9 : c ≤ (n + 1) * ((n + 1) * w) := h4.trans (by gcongr)
  have h10 : ((n : ℝ) + 3) * a ≤ 3 * (n + 1) * ((n + 1) * w) :=
    mul_le_mul (by linarith) h8 (sq_nonneg _) (by positivity)
  have h11 : ((n : ℝ) + 1 + 1 - (n + 1)) ^ 2 + (n + 1 + 1) = n + 3 := by ring
  have h12 : (2 * ((n : ℝ) + 1 + 1 - (n + 1)) + 1) = 3 := by ring
  rw [h11, h12]
  linarith

end LinearAux

/-- The part `|z|² > 2 n` contributes little to the second moment of the field. -/
theorem coherent_tail :
    ∃ C' : ℝ, ∀ (E k n N : ℕ) (L : ℝ) (_ : Fact (0 < L)) (β : Fin 3 → ℕ) (ξ : H (L := L) N)
      (κ : Lp ℂ 2 (volume : Measure (Torus L))),
      0 < E → L = E * k → (∀ b, β b < k) → 0 < n → IsBosonic volume ξ →
      cutCount E β {n} N ξ = ξ → ⟪mode E β 0, κ⟫_ℂ = 0 → (∀ᵐ x, x ∉ cell L E β → κ x = 0) →
        ∫⁻ z in {z : ℂ | 2 * (n : ℝ) < ‖z‖ ^ 2}, ENNReal.ofReal Real.pi⁻¹ *
            normSqF (fieldF (z • κ) (coherent (mode E β 0) z ξ)) ≤
          ENNReal.ofReal (C' * ‖κ‖ ^ 2 * ‖ξ + nPlus E β N ξ‖ ^ 2) := by
  refine ⟨98, ?_⟩
  intro E k n N L hF β ξ κ hE hL hβ hn hξ hc h0 hb
  have hu : ‖mode (L := L) E β 0‖ = 1 := norm_mode hE hL hβ
  have hc' : HasCount E β n ξ := hc
  have hb' : InBox E β κ := hb
  cases N with
  | zero =>
    have h1 : ξ = 0 := eq_zero_of_count hn hc'
    have h2 : ∀ z : ℂ, normSqF (fieldF (z • κ) (coherent (mode E β 0) z ξ)) = 0 := fun z => by
      have h3 : annF (z • κ) (0 : Family L) = 0 := (annL (z • κ)).map_zero
      rw [h1, coherent_zero, fieldF, creF_zero, h3, add_zero]
      simp [normSqF]
    simp [h2]
  | succ m =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hs1 := spread_cre_le hu hb' h0 hn hξ hc'
    have hs2 := spread_ann_le hu hb' h0 hξ hc'
    set ψ₁ := cre volume (mode E β 0) (m + 1 + 1) (cre volume κ (m + 1) ξ) with hψ₁
    set ψ₂ := cre volume (mode E β 0) m (ann volume κ m ξ) with hψ₂
    have hψ₁b : IsBosonic volume ψ₁ := isBosonic_cre volume _ _ _
    have hψ₂b : IsBosonic volume ψ₂ := isBosonic_cre volume _ _ _
    set ν : ℝ := ((n.succ : ℕ) : ℝ) with hν
    have hν0 : 0 < ν := Nat.cast_pos.2 (Nat.succ_pos n)
    have hi1 := integrable_spread (u := mode (L := L) E β 0) hu ν hψ₁b
    have hi2 := integrable_spread (u := mode (L := L) E β 0) hu ν hψ₂b
    have hpt : ∀ z ∈ {z : ℂ | 2 * ν < ‖z‖ ^ 2}, ENNReal.ofReal Real.pi⁻¹ *
        normSqF (fieldF (z • κ) (coherent (mode E β 0) z ξ)) ≤ ENNReal.ofReal Real.pi⁻¹ *
        ENNReal.ofReal (2 / ν ^ 2 * ((‖z‖ ^ 2 - ν) ^ 2 * nrm (coherent (mode E β 0) z ψ₁) +
          (‖z‖ ^ 2 - ν) ^ 2 * nrm (coherent (mode E β 0) z ψ₂))) := by
      intro z hz
      have hz' : 2 * ν < ‖z‖ ^ 2 := hz
      gcongr
      have h1 : fieldF (z • κ) (coherent (mode E β 0) z ξ) =
          z • coherent (mode E β 0) z (cre volume κ (m + 1) ξ) +
            conj z • coherent (mode E β 0) z (ann volume κ m ξ) := by
        rw [fieldF, creF_smul_left, annF_smul_left, creF_coherent hu h0 z hξ,
          annF_coherent hu h0 z hξ]
      have h2 : normSqF (z • coherent (mode E β 0) z (cre volume κ (m + 1) ξ)) =
          ENNReal.ofReal (nrm (coherent (mode E β 0) z ψ₁)) := by
        rw [normSqF_eq ((fs_coherent _ z _).smul z), nrm_smul, hψ₁,
          nrm_coherent_cre hu z (isBosonic_cre volume κ (m + 1) ξ)]
      have h3 : normSqF (conj z • coherent (mode E β 0) z (ann volume κ m ξ)) =
          ENNReal.ofReal (nrm (coherent (mode E β 0) z ψ₂)) := by
        rw [normSqF_eq ((fs_coherent _ z _).smul (conj z)), nrm_smul, hψ₂,
          nrm_coherent_cre hu z (isBosonic_ann volume κ m ξ), RCLike.norm_conj]
      have h4 := nrm_nonneg (coherent (mode E β 0) z ψ₁)
      have h5 := nrm_nonneg (coherent (mode E β 0) z ψ₂)
      rw [h1]
      refine (normSqF_add_le _ _).trans ?_
      have h6 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
      rw [h2, h3, ← ENNReal.ofReal_add h4 h5, h6, ← ENNReal.ofReal_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      have h7 : ν ^ 2 ≤ (‖z‖ ^ 2 - ν) ^ 2 := pow_le_pow_left₀ hν0.le (by linarith) 2
      rw [← mul_add, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg h4 h5)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hms : MeasurableSet {z : ℂ | 2 * ν < ‖z‖ ^ 2} :=
      measurableSet_lt measurable_const (by fun_prop)
    refine (setLIntegral_mono' hms hpt).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    have hi : Integrable fun z : ℂ => 2 / ν ^ 2 *
        ((‖z‖ ^ 2 - ν) ^ 2 * nrm (coherent (mode E β 0) z ψ₁) +
          (‖z‖ ^ 2 - ν) ^ 2 * nrm (coherent (mode E β 0) z ψ₂)) := (hi1.add hi2).const_mul _
    rw [lintegral_pi hi fun z => mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (sq_nonneg _) (nrm_nonneg _))
        (mul_nonneg (sq_nonneg _) (nrm_nonneg _)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : ∫ z : ℂ, Real.pi⁻¹ * (2 / ν ^ 2 *
        ((‖z‖ ^ 2 - ν) ^ 2 * nrm (coherent (mode E β 0) z ψ₁) +
          (‖z‖ ^ 2 - ν) ^ 2 * nrm (coherent (mode E β 0) z ψ₂))) =
        2 / ν ^ 2 * ((∫ z : ℂ, Real.pi⁻¹ * ((‖z‖ ^ 2 - ν) ^ 2 * nrm (coherent (mode E β 0) z ψ₁))) +
          ∫ z : ℂ, Real.pi⁻¹ * ((‖z‖ ^ 2 - ν) ^ 2 * nrm (coherent (mode E β 0) z ψ₂))) := by
      rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_add hi1 hi2]
      ring
    rw [h8]
    calc _ ≤ 2 / ν ^ 2 * (45 * ν ^ 2 * (‖κ‖ ^ 2 * ‖ξ + nPlus E β (m + 1) ξ‖ ^ 2) +
          4 * ν ^ 2 * (‖κ‖ ^ 2 * ‖ξ + nPlus E β (m + 1) ξ‖ ^ 2)) := by
          gcongr
      _ = _ := by field_simp; ring

end LandauDrag
