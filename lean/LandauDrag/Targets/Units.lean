-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.StaticMain
public import LandauDrag.Targets.UnitsTools
public import LandauDrag.Targets.Gases
public import LandauDrag.Targets.GroundSpace
public import LandauDrag.Targets.GroundInputs
public import LandauDrag.Targets.FockCore
public import LandauDrag.Targets.DragFourier
public import LandauDrag.Targets.FreeFourier

@[expose] public section

/-!
# From auxiliary units to healing units

Section 1.4 of the paper. The box estimates hold on a torus of integer side `E k`. The length unit
is adjusted so that the torus becomes such a torus, the static law is proved there, and one dilation
by `√α` moves it to healing units.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace LandauDrag

/-- The test `α^{3/4} f(√α ·)`, the test `f` of healing units seen in auxiliary units. -/
def toAux (α : ℝ) (f : (Fin 3 → ℝ) → ℝ) : (Fin 3 → ℝ) → ℝ :=
  fun x => α ^ (3 / 4 : ℝ) * f (√α • x)

private theorem units_fourier_const_mul (c : ℝ) (f : (Fin 3 → ℝ) → ℝ) (k : Mom) :
    fourier (fun x => c * f x) k = (c : ℂ) * fourier f k := by
  rw [Drag.fourier_eq, Drag.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.ofReal_mul]
  ring

private theorem units_integral_dbar_comp_smul (G : Mom → ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ k : Mom, G (s • k) ∂dbar) = (s ^ 3)⁻¹ * ∫ k : Mom, G k ∂dbar := by
  have hvol :
      (∫ k : Mom, G (s • k)) = (s ^ 3)⁻¹ * ∫ k : Mom, G k := by
    simpa only [Module.finrank_fin_fun, Fintype.card_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hs 3)), smul_eq_mul] using
      (Measure.integral_comp_smul volume G s)
  unfold dbar
  change
    (∫ k : Mom, G (s • k)
      ∂((((((2 * Real.pi) ^ 3)⁻¹).toNNReal : ℝ≥0∞)) • volume)) =
      (s ^ 3)⁻¹ *
        ∫ k : Mom, G k
          ∂((((((2 * Real.pi) ^ 3)⁻¹).toNNReal : ℝ≥0∞)) • volume)
  rw [integral_smul_measure, integral_smul_measure, hvol]
  simp only [smul_eq_mul]
  ring

private theorem units_oneParticle_norm_sq {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ‖oneParticle f‖ ^ 2 =
      ∫ k : Mom, struct k * ‖fourier f k‖ ^ 2 ∂dbar := by
  have hnorm :
      ‖oneParticle f‖ ^ 2 =
        ∫ k : Mom, ‖(oneParticle f) k‖ ^ 2 ∂dbar := by
    first
    | exact L2.norm_sq_eq_integral_norm_sq _
    | calc
        ‖oneParticle f‖ ^ 2 = ⟪oneParticle f, oneParticle f⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
        _ = ∫ k : Mom, ⟪(oneParticle f) k, (oneParticle f) k⟫_ℝ ∂dbar := by
          rw [L2.inner_def]
        _ = ∫ k : Mom, ‖(oneParticle f) k‖ ^ 2 ∂dbar := by
          simp only [real_inner_self_eq_norm_sq]
  have hcoe :
      (oneParticle f : Mom → ℂ) =ᵐ[dbar]
        fun k => (√(struct k) : ℂ) * fourier f k := by
    first
    | exact oneParticle_coe hf
    | exact FreeFourier.oneParticle_coe hf
  rw [hnorm]
  refine integral_congr_ae ?_
  filter_upwards [hcoe] with k hk
  rw [hk, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Drag.struct_nonneg k)]

/-- The covariance in healing units is the covariance `C_α` of the dilated test. -/
theorem cov_toAux {α : ℝ} (hα : 0 < α) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    cov α (toAux α f) = ‖oneParticle f‖ ^ 2 := by
  let s : ℝ := √α
  have hs : 0 < s := Real.sqrt_pos.2 hα
  have hs2 : s ^ 2 = α := Real.sq_sqrt hα.le
  have hA : (α ^ (3 / 4 : ℝ)) ^ 2 = s ^ 3 := by
    dsimp [s]
    calc
      (α ^ (3 / 4 : ℝ)) ^ (2 : ℕ) =
          (α ^ (3 / 4 : ℝ)) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      _ = α ^ ((3 / 4 : ℝ) * 2) :=
        (Real.rpow_mul hα.le _ _).symm
      _ = α ^ ((1 / 2 : ℝ) * 3) := by norm_num
      _ = (α ^ (1 / 2 : ℝ)) ^ (3 : ℝ) :=
        Real.rpow_mul hα.le _ _
      _ = (α ^ (1 / 2 : ℝ)) ^ (3 : ℕ) :=
        Real.rpow_natCast _ 3
      _ = (√α) ^ (3 : ℕ) := by
        rw [Real.sqrt_eq_rpow]
  have hinv (k : Mom) : s⁻¹ • (s • k) = k := by
    ext b
    change s⁻¹ * (s * k b) = k b
    simp [← mul_assoc, hs.ne']
  have hfourier (k : Mom) :
      fourier (toAux α f) (s • k) =
        ((α ^ (3 / 4 : ℝ) * (s ^ 3)⁻¹ : ℝ) : ℂ) * fourier f k := by
    change fourier (fun x => α ^ (3 / 4 : ℝ) * f (s • x)) (s • k) = _
    rw [units_fourier_const_mul, StrongProof.fourier_scale f hs, hinv]
    push_cast
    ring
  have hfnorm (k : Mom) :
      ‖fourier (toAux α f) (s • k)‖ ^ 2 =
        (s ^ 3)⁻¹ * ‖fourier f k‖ ^ 2 := by
    rw [hfourier, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, mul_pow, hA]
    field_simp [hs.ne'] <;> ring
  have hspeed : soundSpeed ^ 2 = 16 * Real.pi := by
    unfold soundSpeed
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
    norm_num
  have heucl (k : Mom) : eucl (s • k) = s * eucl k := by
    exact Drag.eucl_smul hs.le k
  have hrad (k : Mom) :
      √(eucl (s • k) ^ 2 + 16 * Real.pi * α) =
        s * √(eucl k ^ 2 + 16 * Real.pi) := by
    rw [heucl]
    have hpoly :
        (s * eucl k) ^ 2 + 16 * Real.pi * α =
          s ^ 2 * (eucl k ^ 2 + 16 * Real.pi) := by
      rw [← hs2]
      ring
    rw [hpoly, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hratio (k : Mom) :
      eucl (s • k) / √(eucl (s • k) ^ 2 + 16 * Real.pi * α) = struct k := by
    rw [hrad, heucl, Drag.struct_eq]
    change (s * eucl k) / (s * √(eucl k ^ 2 + 16 * Real.pi)) =
      eucl k / √(eucl k ^ 2 + soundSpeed ^ 2)
    rw [hspeed]
    exact mul_div_mul_left _ _ hs.ne'
  let G : Mom → ℝ := fun p =>
    ‖fourier (toAux α f) p‖ ^ 2 *
      (eucl p / √(eucl p ^ 2 + 16 * Real.pi * α))
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 3 hs.ne'))
  calc
    (s ^ 3)⁻¹ * cov α (toAux α f) =
        ∫ k : Mom, G (s • k) ∂dbar :=
      (units_integral_dbar_comp_smul G hs).symm
    _ = ∫ k : Mom, (s ^ 3)⁻¹ * (struct k * ‖fourier f k‖ ^ 2) ∂dbar := by
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp [G]
      rw [hfnorm, hratio]
      ring
    _ = (s ^ 3)⁻¹ * ‖oneParticle f‖ ^ 2 := by
      rw [integral_const_mul, ← units_oneParticle_norm_sq hf]

theorem testBound_toAux {α₁ α₂ R B : ℝ} (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) :
    ∃ R' > 0, ∃ B' > 0, ∀ α ∈ Set.Icc α₁ α₂, ∀ f, TestBound R B f →
      TestBound R' B' (toAux α f) := by
  let M : ℝ := max α₁ α₂
  let A : ℝ := M ^ (3 / 4 : ℝ)
  have hM : 0 < M := lt_of_lt_of_le hα (le_max_left _ _)
  have hA : 0 < A := Real.rpow_pos_of_pos hM _
  have hs₁ : 0 < √α₁ := Real.sqrt_pos.2 hα
  have hB' : 0 < A * B * (1 + √M) := by positivity
  refine ⟨R / √α₁, div_pos hR hs₁, A * B * (1 + √M), hB', ?_⟩
  intro α hαi f hf
  have hαpos : 0 < α := lt_of_lt_of_le hα hαi.1
  have hαM : α ≤ M := hαi.2.trans (le_max_right _ _)
  have hs : 0 < √α := Real.sqrt_pos.2 hαpos
  have hs₁α : √α₁ ≤ √α := Real.sqrt_le_sqrt hαi.1
  have hsM : √α ≤ √M := Real.sqrt_le_sqrt hαM
  have hamp : 0 ≤ α ^ (3 / 4 : ℝ) :=
    (Real.rpow_pos_of_pos hαpos _).le
  have hamp_le : α ^ (3 / 4 : ℝ) ≤ A :=
    Real.rpow_le_rpow hαpos.le hαM (by norm_num)
  have hscaled : IsTest (fun x : Fin 3 → ℝ => f (√α • x)) :=
    StrongProof.isTest_scale hf.1 hs.ne'
  have hg : IsTest (toAux α f) := by
    constructor
    · change ContDiff ℝ ∞
        (fun x : Fin 3 → ℝ => α ^ (3 / 4 : ℝ) * f (√α • x))
      exact
        (contDiff_const :
          ContDiff ℝ ∞ (fun _ : Fin 3 → ℝ => α ^ (3 / 4 : ℝ))).mul hscaled.1
    · change HasCompactSupport
        (fun x : Fin 3 → ℝ => α ^ (3 / 4 : ℝ) * f (√α • x))
      exact hscaled.2.comp_left
        (g := fun t : ℝ => α ^ (3 / 4 : ℝ) * t) (mul_zero _)
  refine ⟨hg, ?_, ?_, ?_⟩
  · intro x hx
    have hxpos : 0 < eucl x := (div_pos hR hs₁).trans hx
    have hRx₁ : R < √α₁ * eucl x := by
      simpa only [mul_comm] using (div_lt_iff₀ hs₁).1 hx
    have hRx : R < √α * eucl x :=
      hRx₁.trans_le (mul_le_mul_of_nonneg_right hs₁α hxpos.le)
    have heucl : eucl (√α • x) = √α * eucl x := by
      change eucl (fun b => √α * x b) = √α * eucl x
      exact Drag.eucl_smul hs.le x
    have hzero : f (√α • x) = 0 :=
      hf.2.1 _ (by rw [heucl]; exact hRx)
    simp only [toAux, hzero, mul_zero]
  · intro x
    change |α ^ (3 / 4 : ℝ) * f (√α • x)| ≤ A * B * (1 + √M)
    rw [abs_mul, abs_of_nonneg hamp]
    calc
      α ^ (3 / 4 : ℝ) * |f (√α • x)| ≤ α ^ (3 / 4 : ℝ) * B :=
        mul_le_mul_of_nonneg_left (hf.2.2.1 _) hamp
      _ ≤ A * B := mul_le_mul_of_nonneg_right hamp_le hB.le
      _ ≤ A * B * (1 + √M) := by
        nlinarith only [
          mul_nonneg (mul_nonneg hA.le hB.le) (Real.sqrt_nonneg M)]
  · intro x b
    have hdf : Differentiable ℝ f := hf.1.1.differentiable (by simp)
    have hid :
        HasFDerivAt (fun z : Fin 3 → ℝ => √α • z)
          (√α • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) x :=
      ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).hasFDerivAt).const_smul (√α)
    have hd :=
      ((hdf (√α • x)).hasFDerivAt.comp x hid).const_smul
        (α ^ (3 / 4 : ℝ))
    have hder :
        fderiv ℝ (toAux α f) x =
          (α ^ (3 / 4 : ℝ)) •
            ((fderiv ℝ f (√α • x)).comp
              (√α • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) :=
      hd.fderiv
    have hdval :
        fderiv ℝ (toAux α f) x (Pi.single b 1) =
          α ^ (3 / 4 : ℝ) *
            (√α * fderiv ℝ f (√α • x) (Pi.single b 1)) := by
      rw [hder]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [hdval, abs_mul, abs_mul, abs_of_nonneg hamp, abs_of_nonneg hs.le]
    calc
      α ^ (3 / 4 : ℝ) *
          (√α * |fderiv ℝ f (√α • x) (Pi.single b 1)|) ≤
          α ^ (3 / 4 : ℝ) * (√α * B) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hf.2.2.2 _ _) hs.le) hamp
      _ ≤ A * (√M * B) :=
        mul_le_mul hamp_le (mul_le_mul_of_nonneg_right hsM hB.le)
          (mul_nonneg hs.le hB.le) hA.le
      _ ≤ A * B * (1 + √M) := by
        nlinarith only [mul_nonneg hA.le hB.le]

/-- The gas point `x` has a picture in auxiliary units with density at least `D₁`: a vector with
all the box estimates that gives the density field the same law. -/
def AuxPicture (u c C α₁ α₂ D₁ : ℝ) (x : GasPoint) : Prop :=
  ∃ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (L : ℝ) (_ : Fact (0 < L))
    (Φ : H (L := L) x.N), D₁ ≤ D ∧ BoxState u c C α₁ α₂ D E k r a X τ Φ ∧
      ∀ f, IsTest f →
        groundMean x (fun y => Complex.exp (field x.D f y * Complex.I)) =
          ⟪Φ, weyl D (toAux (D * a) f) Φ⟫_ℂ ∧
        groundMean x (fun y => (field x.D f y ^ 2 : ℝ)) =
          (‖fieldOp D (toAux (D * a) f) Φ‖ ^ 2 : ℝ)

/-- Every dense gas point has such a picture. -/
def HasAuxPictures (I : Interaction) (a : ℝ) : Prop :=
  ∃ u c C α₁ α₂ : ℝ, 0 < u ∧ u ≤ 1 / 1000 ∧ 0 < c ∧ 0 < C ∧ 0 < α₁ ∧
    ∀ D₁ : ℝ, ∀ᶠ x in gasLimit I a, AuxPicture u c C α₁ α₂ D₁ x

private theorem freq_sq_ge_nine {E : ℕ} (hE : 0 < E)
    {q : Fin 3 → ℕ} (hq : q ≠ 0) :
    9 * ((E : ℝ) ^ 2)⁻¹ ≤ freq E q ^ 2 := by
  classical
  have hEr : 0 < (E : ℝ) := by exact_mod_cast hE
  obtain ⟨b, hb⟩ : ∃ b : Fin 3, q b ≠ 0 := by
    by_contra! hzero
    apply hq
    funext b
    exact hzero b
  have hb1 : (1 : ℝ) ≤ (q b : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hb)
  have hnum : (3 : ℝ) ≤ Real.pi * (q b : ℝ) := by
    have hp : 0 ≤ Real.pi * ((q b : ℝ) - 1) :=
      mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hb1)
    nlinarith [Real.pi_gt_three]
  have hpoint : (3 : ℝ) / E ≤ Real.pi * (q b : ℝ) / E :=
    div_le_div_of_nonneg_right hnum hEr.le
  have hbase : 0 ≤ (3 : ℝ) / E := by positivity
  have hsq_freq :
      freq E q ^ 2 = ∑ a : Fin 3, (Real.pi * (q a : ℝ) / E) ^ 2 := by
    unfold freq eucl
    exact Real.sq_sqrt
      (Finset.sum_nonneg fun a _ =>
        sq_nonneg (Real.pi * (q a : ℝ) / (E : ℝ)))
  have hsum : (Real.pi * (q b : ℝ) / E) ^ 2 ≤ freq E q ^ 2 := by
    rw [hsq_freq]
    exact Finset.single_le_sum
      (fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
        sq_nonneg (Real.pi * (q a : ℝ) / (E : ℝ)))
      (Finset.mem_univ b)
  have hprod :
      0 ≤ (Real.pi * (q b : ℝ) / E - (3 : ℝ) / E) *
        (Real.pi * (q b : ℝ) / E + (3 : ℝ) / E) :=
    mul_nonneg (sub_nonneg.mpr hpoint)
      (add_nonneg (hbase.trans hpoint) hbase)
  have hsquare : ((3 : ℝ) / E) ^ 2 ≤ freq E q ^ 2 := by
    nlinarith only [hsum, hprod]
  simpa only [div_eq_mul_inv, mul_pow, inv_pow,
    show (3 : ℝ) ^ 2 = 9 by norm_num] using hsquare

/-- The bounds on the corrected kinetic energies of the two sources. -/
theorem tau_facts {J : ℝ} {E : ℕ} (hE : 0 < E) (hJ : 3 ≤ J) (q : Fin 3 → ℕ) :
    (q ≠ 0 → 1 / 4 * freq E q ^ 2 ≤ tauHard J E q ∧ 1 / 4 * freq E q ^ 2 ≤ tauSoft J E q) ∧
      tauHard J E q ≤ freq E q ^ 2 ∧ tauSoft J E q ≤ freq E q ^ 2 ∧
      (freq E q ≤ J / E → freq E q ^ 2 - 2 / E ^ 2 ≤ tauHard J E q ∧
        freq E q ^ 2 - 2 / E ^ 2 ≤ tauSoft J E q) := by
  have hEr : 0 < (E : ℝ) := by exact_mod_cast hE
  have hJnonneg : 0 ≤ J := by linarith
  let e : ℝ := ((E : ℝ) ^ 2)⁻¹
  have he : 0 < e := by
    dsimp [e]
    positivity
  have hπe : 0 ≤ Real.pi / 2 * e := by positivity
  have hπele : Real.pi / 2 * e ≤ 2 * e :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) he.le
  have hJe : 0 ≤ J * e := mul_nonneg hJnonneg he.le
  have htHard :
      tauHard J E q = freq E q ^ 2 - Real.pi / 2 * e -
        (if freq E q ≤ J / E then 0 else J * e) := by
    dsimp [tauHard, e]
    split_ifs <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring
  have htSoft :
      tauSoft J E q = freq E q ^ 2 -
        (1 + if freq E q ≤ J / E then 0 else J) * e := by
    dsimp [tauSoft, e]
    split_ifs <;> simp only [div_eq_mul_inv] <;> ring
  have htwo : (2 : ℝ) / E ^ 2 = 2 * e := by
    simp only [e, div_eq_mul_inv]
  rw [htHard, htSoft, htwo]
  by_cases hband : freq E q ≤ J / E
  · simp only [ite_eq_left hband, sub_zero, add_zero, one_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq
      have hfloor : 9 * e ≤ freq E q ^ 2 := freq_sq_ge_nine hE hq
      constructor
      · nlinarith only [hfloor, hπele, he]
      · nlinarith only [hfloor, he]
    · nlinarith only [hπe]
    · nlinarith only [he]
    · intro _
      constructor
      · nlinarith only [hπele]
      · nlinarith only [he]
  · simp only [ite_eq_right hband]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      have hfreq : 0 ≤ freq E q := by
        unfold freq eucl
        exact Real.sqrt_nonneg _
      have hJdiv : 0 ≤ J / (E : ℝ) := div_nonneg hJnonneg hEr.le
      have hthreshold : J / (E : ℝ) ≤ freq E q :=
        (lt_of_not_ge hband).le
      have hprodHigh :
          0 ≤ (freq E q - J / (E : ℝ)) * (freq E q + J / (E : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hthreshold) (add_nonneg hfreq hJdiv)
      have hfhigh : (J / (E : ℝ)) ^ 2 ≤ freq E q ^ 2 := by
        nlinarith only [hprodHigh]
      have hfhigh' : J ^ 2 * e ≤ freq E q ^ 2 := by
        simpa only [div_eq_mul_inv, mul_pow, inv_pow] using hfhigh
      have hquad : 4 * (J + 2) * e ≤ 3 * (J ^ 2 * e) := by
        have hprod : 0 ≤ (J - 3) * (3 * J + 5) * e :=
          mul_nonneg
            (mul_nonneg (sub_nonneg.mpr hJ) (by linarith))
            he.le
        nlinarith only [hprod, he]
      constructor
      · nlinarith only [hquad, hfhigh', hπele]
      · nlinarith only [hquad, hfhigh', he]
    · nlinarith only [hπe, hJe]
    · nlinarith only [hJe, he]
    · intro hl
      exact (hband hl).elim

theorem auxPicture_hard {a : ℝ} (ha : 0 < a) (h : HardInputs a) :
    HasAuxPictures (.hardCore a) a := by
  obtain ⟨αb, hαb, hbox⟩ := hard_box_inputs h.box
  obtain ⟨αc, hαc, hcounts⟩ := h.counts
  obtain ⟨α₀, hα₀b, hα₀c⟩ : ∃ α₀, αb ≤ α₀ ∧ αc ≤ α₀ := ⟨max αb αc, le_max_left _ _, le_max_right _ _⟩
  have hα₀ : 0 < α₀ := hαb.trans_le hα₀b
  obtain ⟨u, w, hw, hwu, hu, c₁, C₁, Db, hc₁, hC₁, hDb, hbox⟩ :=
    hbox α₀ hα₀b (1 / 1000) (by norm_num)
  obtain ⟨C₂, Dc, hC₂, hDc, hcounts⟩ := hcounts α₀ hα₀c
  have hu0 : 0 < u := by linarith
  have hwu' : w ≤ u := by linarith
  have hbu : 0 < α₀ ^ (-(1 + 3 * u) / 2) := Real.rpow_pos_of_pos hα₀ _
  have hbw : 0 < α₀ ^ (-(1 + 3 * w) / 2) := Real.rpow_pos_of_pos hα₀ _
  set bu := α₀ ^ (-(1 + 3 * u) / 2)
  set bw := α₀ ^ (-(1 + 3 * w) / 2)
  obtain ⟨c, hc0, hc1, hc2, hc3⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₁ ∧ c ≤ bu / 2 ∧ c ≤ 1 / 6 :=
    ⟨min c₁ (min (bu / 2) (1 / 6)), lt_min hc₁ (lt_min (by positivity) (by norm_num)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 7 * C₁ + 2 * (bu + bw + 1) + 2 * α₀ + 6 * C₂ + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨u, c, C, α₀ / 2, 2 * α₀, hu0, hu.le, hc0, hC0, by positivity, fun D₁ => ?_⟩
  obtain ⟨DJ, hDJ⟩ := eventually_atTop.1 (Cov.eventually_side hbu hu0 (⌈3 / c₁⌉₊ + 1))
  have hM : 0 < 2 + Db + 2 * Dc + 2 * |D₁| + |DJ| := by positivity
  set M := 2 + Db + 2 * Dc + 2 * |D₁| + |DJ| with hMdef
  refine ⟨α₀ / (a * (M * a / α₀) ^ 2), by positivity, fun ρ hρ hlt => ?_⟩
  -- the length unit and the density for the limiting density `ρ`
  obtain ⟨σ₀, hσ₀, hρσ, hMD⟩ := Aux.hard_unit hα₀ hρ ha hM hlt
  set D₀ := ρ * σ₀ ^ 3
  have hD₁' := abs_nonneg D₁
  have hDJ' := abs_nonneg DJ
  have hD₀2 : 2 ≤ D₀ := by linarith
  have hD₀1 : 1 ≤ D₀ := by linarith
  obtain ⟨δ₁, hδ₁, K₀, hbox⟩ := hbox D₀ (by linarith) α₀ ⟨by linarith, by linarith⟩
  have hE3 : ⌈3 / c₁⌉₊ + 1 ≤ nestedLength bu bw D₀ u w :=
    hDJ D₀ (by linarith [le_abs_self DJ]) _ (Aux.nested_bounds hbu hbw hD₀1 hw hwu').1
  generalize hE : nestedLength bu bw D₀ u w = E at hbox hE3
  have hE0 : 0 < E := by omega
  obtain ⟨δ, hδ, L₀, htorus⟩ := Aux.choose_torus (ρ := ρ) hσ₀ hE0
    (ε := min (min δ₁ (δ₁ / a)) (min (D₀ / 2) (min (α₀ / (2 * a)) (σ₀ / 2))))
    (by positivity) (K₀ + 100 + (⌈4 * a / σ₀⌉₊ + 1))
  refine ⟨δ, hδ, L₀, fun N L hL hN x hx => ?_⟩
  obtain ⟨K', hK', N', J, D', Ω⟩ := x
  have hNN : N' = N := hx.2.1
  subst hNN
  obtain ⟨k, σ, hk, hK, hσ, hLσ, -, hσ', hD, hDσ⟩ := htorus N' L hL hN
  have hfact : Fact (0 < ((E * k : ℕ) : ℝ)) := ⟨Nat.cast_pos.2 (Nat.mul_pos hE0 hk)⟩
  simp only [lt_min_iff] at hσ' hD hDσ
  obtain ⟨⟨hD1, -⟩, hD2, -, -⟩ := hD
  obtain ⟨⟨-, hDσ1⟩, -, hDσ2, -⟩ := hDσ
  have hσ2 := hσ'.2.2.2
  obtain ⟨hD3, hD4⟩ := abs_lt.1 hD2
  have hDr : ∀ e : ℝ, |(N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * σ⁻¹ - ρ * σ₀ ^ 2| < e / a →
      |(N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * (a / σ) - α₀| < e := by
    intro e he
    have h1 : (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * (a / σ) - α₀ =
        ((N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * σ⁻¹ - ρ * σ₀ ^ 2) * a := by
      rw [← hρσ]
      ring
    rwa [h1, abs_mul, abs_of_pos ha, ← lt_div_iff₀ ha]
  have hr1 := hDr δ₁ hDσ1
  have hr2 := hDr (α₀ / 2) (by rw [div_div]; exact hDσ2)
  obtain ⟨hr3, hr4⟩ := abs_lt.1 hr2
  have hrI : (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * (a / σ) ∈ Set.Icc (α₀ / 2) (2 * α₀) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨X, hadm, hdisp⟩ := hbox k N' (a / σ) hfact (by omega) hD1 hr1 hrI
  have hr0 : 0 < a / σ := div_pos ha hσ
  -- the ground space on the new torus
  have hside : 2 * (a / σ) < ((E * k : ℕ) : ℝ) := by
    have h1 : σ₀ / 2 < σ := by linarith [(abs_lt.1 hσ2).1]
    have h2 : 2 * (a / σ) ≤ 4 * a / σ₀ := by
      rw [← mul_div_assoc, div_le_div_iff₀ hσ hσ₀]
      nlinarith
    have h3 : ⌈4 * a / σ₀⌉₊ < E * k := by omega
    exact (h2.trans (Nat.le_ceil _)).trans_lt (Nat.cast_lt.2 h3)
  obtain ⟨Φ, hΦ, hlaw⟩ := Aux.exists_aux_vector ha hx hσ hLσ
    (GroundInputs.hardGroundSpace _ hfact N' (a / σ) hr0 hside).2
  have hadmJ : 3 ≤ X.J := Aux.three_le_band hc₁ hE3 hadm.J_lower
  have hscales : BoxScales u c C (α₀ / 2) (2 * α₀) ((N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3) E (a / σ)
      (a / σ) X (tauHard X.J E) :=
    Aux.scales_mk (A := 2 * α₀) hE.symm hbu hbw hw hwu' (by linarith) hD₀1 hD2 hadm hr0.le hrI.2 hrI.1
      hrI.2 hc1 hc2 (by linarith) (by rw [hC]; linarith) (by rw [hC]; linarith)
      (by rw [hC]; linarith) fun q =>
        ⟨fun hq => ((tau_facts hE0 hadmJ q).1 hq).1, (tau_facts hE0 hadmJ q).2.1,
          fun hq => ((tau_facts hE0 hadmJ q).2.2.2 hq).1⟩
  have hD0 := hscales.D_pos
  refine ⟨(N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3, a / σ, a / σ, E, k, X, tauHard X.J E,
    ((E * k : ℕ) : ℝ), hfact, Φ, ?_, ⟨hscales, hk, Nat.cast_mul E k, rfl,
      isBosonic_of_mem (ground_mem_physSpace hΦ.1), hΦ.1.1,
      translate_ground (regular_hardCore _) hΦ.1,
      Aux.displays_mono (hdisp Φ hΦ.1) (by rw [hC]; linarith) hD0, fun q b hb => ?_⟩, hlaw⟩
  · linarith [le_abs_self D₁]
  · have hb0 : 0 ≤ b := (by positivity : (0 : ℝ) ≤ C * _).trans hb
    refine (Aux.tail_of_moment (C₂ := C₂) (D := (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3) (fun v =>
      hcounts (E * k) N' (a / σ) hfact (by omega) (by linarith) hrI Φ hΦ v 1
        ⟨zero_le_one, le_rfl⟩) q ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ hD0.le) hb
      rw [hC]
      linarith
    · have h1 : Real.exp (-(1 / 6 * b)) ≤ Real.exp (-(c * b)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc3 hb0))
      have h2 : 1 ≤ C := by rw [hC]; linarith
      exact h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le h2)

theorem auxPicture_soft {u : (Fin 3 → ℝ) → ℝ} {a : ℝ} (hu : IsGas a (.potential u))
    (h : SoftInputs u a) : HasAuxPictures (.potential u) a := by
  rename' u => v, hu => hv
  have ha : 0 < a := GasFacts.gas_pos hv
  obtain ⟨hpair, φ, hφ⟩ := hv
  obtain ⟨Bb, hBb, hbox⟩ := soft_box_inputs h.box v φ a hpair hφ
  obtain ⟨Bc, hBc, hcounts⟩ := h.counts v φ a hpair hφ
  obtain ⟨B₀, hB₀b, hB₀c⟩ : ∃ B₀, Bb ≤ B₀ ∧ Bc ≤ B₀ := ⟨max Bb Bc, le_max_left _ _, le_max_right _ _⟩
  have hB₀ : 0 < B₀ := hBb.trans_le hB₀b
  obtain ⟨umax, humax, hcounts⟩ := hcounts B₀ hB₀c
  obtain ⟨u, w, hw, hwu, hu, c₁, C₁, ρ₁, rng, hc₁, hC₁, hρ₁, hbox⟩ :=
    hbox B₀ hB₀b (min umax (1 / 1000)) (lt_min humax (by norm_num))
  obtain ⟨c₂, C₂, ρ₂, hc₂, hC₂, hρ₂, hcounts⟩ :=
    hcounts u w hw hwu (hu.trans_le (min_le_left _ _))
  have hu' : u < 1 / 1000 := hu.trans_le (min_le_right _ _)
  have hu0 : 0 < u := by linarith
  have hwu' : w ≤ u := by linarith
  obtain ⟨c, hc0, hc1, hc2, hc3⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₁ ∧ c ≤ c₂ ∧ c ≤ 1 / 4 :=
    ⟨min c₁ (min c₂ (1 / 4)), lt_min hc₁ (lt_min hc₂ (by norm_num)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 7 * C₁ + 6 + 2 * B₀ ^ 2 * |rng| + C₂ := ⟨_, rfl⟩
  have hR0 : 0 ≤ 2 * B₀ ^ 2 * |rng| := by positivity
  have hC0 : 0 < C := by rw [hC]; positivity
  have hαpos : 0 < B₀ ^ 2 * a := by positivity
  refine ⟨u, c, C, B₀ ^ 2 * a / 2, 2 * (B₀ ^ 2 * a), hu0, hu'.le, hc0, hC0, by positivity,
    fun D₁ => ?_⟩
  obtain ⟨DJ, hDJ⟩ := eventually_atTop.1 (Cov.eventually_side one_pos hu0 (⌈3 / c₁⌉₊ + 1))
  have hM : 0 < 2 + 2 * |D₁| + |DJ| := by positivity
  set M := 2 + 2 * |D₁| + |DJ| with hMdef
  refine ⟨min (min ρ₁ ρ₂) ((B₀ ^ 3 / M) ^ 2), lt_min (lt_min hρ₁ hρ₂) (by positivity),
    fun ρ hρ hlt => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hρ1, hρ2⟩, hρM⟩ := hlt
  -- the length unit and the density for the limiting density `ρ`
  obtain ⟨hs0, hD₀eq, hρσ, hsM⟩ := Aux.soft_unit hB₀ hρ hM hρM
  obtain ⟨δ₁, hδ₁, K₁, hbox⟩ := hbox ρ hρ hρ1
  obtain ⟨δ₂, hδ₂, K₂, hcounts⟩ := hcounts ρ hρ hρ2
  set s := ρ ^ (-(1 / 2) : ℝ)
  have hσ₀ : 0 < B₀ * s := by positivity
  set D₀ := B₀ ^ 3 * s
  have hD₁' := abs_nonneg D₁
  have hDJ' := abs_nonneg DJ
  have hD₀2 : 2 ≤ D₀ := by linarith
  have hD₀1 : 1 ≤ D₀ := by linarith
  have hE3 : ⌈3 / c₁⌉₊ + 1 ≤ nestedLength 1 1 D₀ u w :=
    hDJ D₀ (by linarith [le_abs_self DJ]) _ (Aux.nested_bounds one_pos one_pos hD₀1 hw hwu').1
  generalize hE : nestedLength 1 1 D₀ u w = E at hbox hcounts hE3
  have hE0 : 0 < E := by omega
  obtain ⟨δ, hδ, L₀, htorus⟩ := Aux.choose_torus (ρ := ρ) hσ₀ hE0
    (ε := min (min δ₁ δ₂) (min (D₀ / 2) (B₀ ^ 2 / 2))) (by positivity) (K₁ + K₂)
  refine ⟨δ, hδ, L₀, fun N L hL hN x hx => ?_⟩
  obtain ⟨K', hK', N', J, D', Ω⟩ := x
  have hNN : N' = N := hx.2.1
  subst hNN
  obtain ⟨k, σ, hk, hK, hσ, hLσ, hkσ, -, hD, hDσ⟩ := htorus N' L hL hN
  have hfact : Fact (0 < ((E * k : ℕ) : ℝ)) := ⟨Nat.cast_pos.2 (Nat.mul_pos hE0 hk)⟩
  rw [hD₀eq] at hD
  rw [hρσ] at hDσ
  simp only [lt_min_iff] at hD hDσ
  obtain ⟨⟨hD1, hD1'⟩, hD2, -⟩ := hD
  obtain ⟨hD3, hD4⟩ := abs_lt.1 hD2
  obtain ⟨hr3, hr4⟩ := abs_lt.1 hDσ.2.2
  obtain ⟨X, hadm, -, hdisp⟩ := hbox k N' σ hfact (by omega) hσ hkσ hD1
  have htail := hcounts k N' σ hfact (by omega) hσ hkσ hD1'
  have hDpos : 0 < (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 := by linarith
  have hDa : (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * (a / σ) =
      (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * σ⁻¹ * a := by ring
  have hr0 : 0 < a / σ := div_pos ha hσ
  have hB2 : 0 < B₀ ^ 2 := by positivity
  have hP1 : B₀ ^ 2 / 2 ≤ (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * σ⁻¹ := by linarith
  have hP2 : (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * σ⁻¹ ≤ 2 * B₀ ^ 2 := by linarith
  have hα1 : B₀ ^ 2 * a / 2 ≤ (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * (a / σ) := by
    rw [hDa]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hP1 ha.le)
  have hα2 : (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * (a / σ) ≤ 2 * (B₀ ^ 2 * a) := by
    rw [hDa]
    exact (mul_le_mul_of_nonneg_right hP2 ha.le).trans (le_of_eq (by ring))
  -- the ground space on the new torus
  obtain ⟨-, Ψ₀, hΨ₀, hpos, huniq⟩ :=
    GroundInputs.softGroundSpace _ hfact N' (scaled v σ) (hpair.scaled hσ)
  obtain ⟨Φ, hΦ, hlaw⟩ := Aux.exists_aux_vector ha hx hσ hLσ fun Φ hΦ => by
    obtain ⟨θ, hθ, hΦθ⟩ := huniq Φ hΦ
    refine ⟨Ψ₀, ⟨hΨ₀, hpos.mono fun y hy => ⟨hy.1.le, hy.2⟩⟩, ?_⟩
    rw [hΦθ]
    filter_upwards [Lp.coeFn_smul θ Ψ₀] with y hy
    rw [hy, Pi.smul_apply, norm_smul, hθ, one_mul]
  have hadmJ : 3 ≤ X.J := Aux.three_le_band hc₁ hE3 hadm.J_lower
  have hrng : (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * (rng / σ) ≤ 2 * B₀ ^ 2 * |rng| := by
    have h1 : (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * (rng / σ) =
        (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * σ⁻¹ * rng := by ring
    have h2 : 0 ≤ (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * σ⁻¹ := by positivity
    rw [h1]
    calc _ ≤ (N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3 * σ⁻¹ * |rng| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) h2
      _ ≤ _ := mul_le_mul_of_nonneg_right hP2 (abs_nonneg _)
  have hscales : BoxScales u c C (B₀ ^ 2 * a / 2) (2 * (B₀ ^ 2 * a))
      ((N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3) E (rng / σ) (a / σ) X (tauSoft X.J E) :=
    Aux.scales_mk (A := 2 * B₀ ^ 2 * |rng|) hE.symm one_pos one_pos hw hwu' (by linarith) hD₀1 hD2 hadm
      hr0.le hrng hα1 hα2 hc1 (by linarith) hc3 (by rw [hC]; linarith) (by rw [hC]; linarith)
      (by rw [hC]; linarith) fun q =>
        ⟨fun hq => ((tau_facts hE0 hadmJ q).1 hq).2, (tau_facts hE0 hadmJ q).2.2.1,
          fun hq => ((tau_facts hE0 hadmJ q).2.2.2 hq).2⟩
  refine ⟨(N' : ℝ) / ((E * k : ℕ) : ℝ) ^ 3, rng / σ, a / σ, E, k, X, tauSoft X.J E,
    ((E * k : ℕ) : ℝ), hfact, Φ, ?_, ⟨hscales, hk, Nat.cast_mul E k, rfl,
      isBosonic_of_mem (ground_mem_physSpace hΦ.1), hΦ.1.1,
      translate_ground (regular_potential (hpair.scaled hσ)) hΦ.1,
      Aux.displays_mono (hdisp Φ hΦ.1) (by rw [hC]; linarith) hDpos, fun q b hb => ?_⟩, hlaw⟩
  · linarith [le_abs_self D₁]
  · have hb0 : 0 ≤ b := (by positivity : (0 : ℝ) ≤ C * _).trans hb
    have hCC : C₂ ≤ C := by rw [hC]; linarith
    refine (htail Φ hΦ q b ((mul_le_mul_of_nonneg_right hCC hDpos.le).trans hb)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul hCC (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc2 hb0)))
      (Real.exp_pos _).le hC0.le

/-- **Proposition 2.1** in healing units, for both gases. -/
theorem staticLaw_of_aux {I : Interaction} {a : ℝ} (h : HasAuxPictures I a) : StaticLaw I a := by
  rcases h with ⟨u, c, C, α₁, α₂, hu, hu', hc, hC, hα, hpictures⟩
  intro R hR B hB ε hε
  obtain ⟨R', hR', B', hB', hbound⟩ :=
    testBound_toAux (α₂ := α₂) hα hR hB
  obtain ⟨D₁, hstatic⟩ :=
    static_aux (α₂ := α₂) hc hC hu hu' hα hR' hB' (half_pos hε)
  have hhalf : ε / 2 < ε := by
    linarith
  filter_upwards [hpictures D₁] with x hx
  rcases hx with ⟨D, r, a, E, k, X, τ, L, hL, Φ, hD, hstate, hmeans⟩
  letI : Fact (0 < L) := hL
  intro f hf
  have hαDa : 0 < D * a :=
    lt_of_lt_of_le hα hstate.alpha_lower
  have htest : TestBound R' B' (toAux (D * a) f) :=
    hbound (D * a) ⟨hstate.alpha_lower, hstate.alpha_upper⟩ f hf
  obtain ⟨hchar_bound, hsecond_bound⟩ :=
    hstatic D r a E k X τ L hL x.N Φ (toAux (D * a) f) hD hstate htest
  rw [cov_toAux hαDa hf.1] at hchar_bound hsecond_bound
  obtain ⟨hchar, hsecond⟩ := hmeans f hf.1
  constructor
  · rw [hchar]
    simpa only [neg_div] using (lt_of_le_of_lt hchar_bound hhalf)
  · rw [hsecond]
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
      (lt_of_le_of_lt hsecond_bound hhalf)

end LandauDrag
