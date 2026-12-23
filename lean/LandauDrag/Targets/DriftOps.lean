-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CurrentSetup
public import LandauDrag.Targets.FieldEnergy
public import LandauDrag.Targets.LinearLift
public import LandauDrag.Targets.FormPhase

@[expose] public section

/-!
# Operators in the first particle

Multiplication by a function of the first particle, translation of the first particle, the
embedding of functions of the other particles, and the local norm
`(∫ |p(x)| ‖Ψ(x, Y)‖² dx dY)^{1/2}`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DriftProof

open LinearAux

/-! ### Products of square integrable functions -/

section L2

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem inner_absL (a b : Lp ℂ 2 ν) : ⟪absL a, absL b⟫_ℝ = ∫ x, ‖a x‖ * ‖b x‖ ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [absL_coe a, absL_coe b] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

theorem integrable_norm_mul (a b : Lp ℂ 2 ν) : Integrable (fun x => ‖a x‖ * ‖b x‖) ν :=
  (Lp.memLp a).norm.integrable_mul (Lp.memLp b).norm

theorem integral_norm_mul_le (a b : Lp ℂ 2 ν) : ∫ x, ‖a x‖ * ‖b x‖ ∂ν ≤ ‖a‖ * ‖b‖ := by
  rw [← inner_absL, ← norm_absL a, ← norm_absL b]
  exact real_inner_le_norm _ _

end L2

variable {K : ℝ} [Fact (0 < K)] {M : ℕ}

/-! ### Multiplication by a function of the first particle -/

/-- A function of the first particle. -/
def fstC (p : C(Torus K, ℝ)) : C(Config K (M + 1), ℂ) :=
  ⟨fun x => (p (x 0) : ℂ), by fun_prop⟩

/-- Multiplication by a function of the first particle. -/
def mulF (p : C(Torus K, ℝ)) : H (L := K) (M + 1) →L[ℂ] H (L := K) (M + 1) := Evo.mulL (fstC p)

theorem mulF_coe (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) :
    (mulF p Ψ : Config K (M + 1) → ℂ) =ᵐ[Measure.pi fun _ : Fin (M + 1) => volume]
      fun x => (p (x 0) : ℂ) * Ψ x :=
  Evo.mulVec_coe (fstC p).continuous Ψ

theorem inner_mulF (p : C(Torus K, ℝ)) (Φ Ψ : H (L := K) (M + 1)) :
    ⟪mulF p Φ, Ψ⟫_ℂ = ⟪Φ, mulF p Ψ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulF_coe p Φ, mulF_coe p Ψ] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem norm_mulF_le (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) : ‖mulF p Ψ‖ ≤ ‖p‖ * ‖Ψ‖ := by
  have h : ‖(fstC p : C(Config K (M + 1), ℂ))‖ ≤ ‖p‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    change ‖(p (x 0) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact p.norm_coe_le_norm _
  exact ((mulF p).le_opNorm Ψ).trans
    (mul_le_mul_of_nonneg_right ((Evo.norm_mulL_le _).trans h) (norm_nonneg _))

theorem mulF_add (p q : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) :
    mulF (p + q) Ψ = mulF p Ψ + mulF q Ψ := by
  ext1
  filter_upwards [mulF_coe (p + q) Ψ, mulF_coe p Ψ, mulF_coe q Ψ,
    Lp.coeFn_add (mulF p Ψ) (mulF q Ψ)] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3, ContinuousMap.add_apply]
  push_cast; ring

theorem mulF_smul (r : ℝ) (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) :
    mulF (r • p) Ψ = r • mulF p Ψ := by
  ext1
  filter_upwards [mulF_coe (r • p) Ψ, mulF_coe p Ψ, Lp.coeFn_smul r (mulF p Ψ)] with x h1 h2 h3
  rw [h3, Pi.smul_apply, h1, h2, ContinuousMap.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast; ring

/-- `p ↦ p(x₁) Ψ` as a bounded linear map. -/
def mulAt (Ψ : H (L := K) (M + 1)) : C(Torus K, ℝ) →L[ℝ] H (L := K) (M + 1) :=
  LinearMap.mkContinuous
    { toFun := fun p => mulF p Ψ
      map_add' := fun p q => mulF_add p q Ψ
      map_smul' := fun r p => mulF_smul r p Ψ } ‖Ψ‖ fun p => by
        rw [mul_comm]; exact norm_mulF_le p Ψ

theorem mulAt_apply (Ψ : H (L := K) (M + 1)) (p : C(Torus K, ℝ)) : mulAt Ψ p = mulF p Ψ := rfl

theorem mulF_mulOp (p : C(Torus K, ℝ)) {G : Config K (M + 1) → ℂ} (hG : BM G)
    (Ψ : H (L := K) (M + 1)) : mulF p (mulOp G hG Ψ) = mulOp G hG (mulF p Ψ) := by
  ext1
  filter_upwards [mulF_coe p (mulOp G hG Ψ), mulOp_coe hG Ψ, mulOp_coe hG (mulF p Ψ),
    mulF_coe p Ψ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]; ring

/-! ### Functions of the other particles -/

/-- The constant function `1` of one particle. -/
def one : Lp ℂ 2 (volume : Measure (Torus K)) := toL2 volume fun _ => 1

theorem one_coe : (one (K := K) : Torus K → ℂ) =ᵐ[volume] fun _ => 1 :=
  toL2_coe (memLp_const 1)

/-- A function of the other particles as a function of all particles. -/
def emb : H (L := K) M →L[ℂ] H (L := K) (M + 1) := tensorWith volume M one

theorem emb_coe (θ : H (L := K) M) :
    (emb θ : Config K (M + 1) → ℂ) =ᵐ[Measure.pi fun _ : Fin (M + 1) => volume]
      fun x => θ (Fin.tail x) := by
  filter_upwards [tensorWith_coe volume M one θ,
    (FreeTensor.head_quasi volume M).ae (one_coe (K := K))] with x h1 h2
  rw [emb, h1, h2, one_mul]

/-- Integration over the first particle. -/
def avg : H (L := K) (M + 1) →L[ℂ] H (L := K) M := emb.adjoint

theorem inner_avg (θ : H (L := K) M) (Ψ : H (L := K) (M + 1)) : ⟪θ, avg Ψ⟫_ℂ = ⟪emb θ, Ψ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

/-- The map that splits off the first particle. -/
theorem measurePreserving_split :
    MeasurePreserving (fun x : Config K (M + 1) => (x 0, Fin.tail x))
      (Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K)))
      ((volume : Measure (Torus K)).prod (Measure.pi fun _ : Fin M => volume)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => (volume : Measure (Torus K))) 0

theorem measurePreserving_cons :
    MeasurePreserving (fun z : Torus K × Config K M => (Fin.cons z.1 z.2 : Config K (M + 1)))
      ((volume : Measure (Torus K)).prod (Measure.pi fun _ : Fin M => volume))
      (Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) := by
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (M + 1) => (volume : Measure (Torus K))) 0).symm
  convert h using 2 with z
  exact (Fin.insertNth_zero' z.1 z.2).symm

theorem integral_split (f : Torus K → ℝ) (h : Config K M → ℝ) :
    ∫ x, f (x 0) * h (Fin.tail x) ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) =
      (∫ v, f v) * ∫ y, h y ∂(Measure.pi fun _ : Fin M => (volume : Measure (Torus K))) := by
  rw [← integral_prod_mul]
  exact (measurePreserving_split (K := K) (M := M)).integral_comp'
    (f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => Torus K) 0)
    (fun z : Torus K × Config K M => f z.1 * h z.2)

/-! ### Translation of the first particle -/

/-- The configuration with the first particle at `y` and the others at `0`. -/
def at0 (M : ℕ) (y : Torus K) : Config K (M + 1) := Pi.single 0 y

omit [Fact (0 < K)] in
theorem at0_zero (y : Torus K) : at0 M y 0 = y := Pi.single_eq_same _ _

omit [Fact (0 < K)] in
theorem tail_at0 (x : Config K (M + 1)) (y : Torus K) : Fin.tail (x + at0 M y) = Fin.tail x := by
  funext i
  change x i.succ + at0 M y i.succ = x i.succ
  rw [at0, Pi.single_eq_of_ne (Fin.succ_ne_zero i), add_zero]

omit [Fact (0 < K)] in
theorem at0_add (y z : Torus K) : at0 M y + at0 M z = at0 M (y + z) :=
  (Pi.single_add (f := fun _ : Fin (M + 1) => Torus K) 0 y z).symm

omit [Fact (0 < K)] in
theorem at0_null : at0 M (0 : Torus K) = 0 := Pi.single_zero _

theorem measurePreserving_at0 (y : Torus K) :
    MeasurePreserving (fun x : Config K (M + 1) => x + at0 M y)
      (Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K)))
      (Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) :=
  haveI : (Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))).IsAddRightInvariant :=
    Measure.pi.isAddRightInvariant _
  measurePreserving_add_right _ _

/-- Translation of the first particle. -/
def sh (y : Torus K) : H (L := K) (M + 1) →ₗᵢ[ℂ] H (L := K) (M + 1) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Config K (M + 1) => x + at0 M y) (measurePreserving_at0 y)

theorem sh_coe (y : Torus K) (Ψ : H (L := K) (M + 1)) :
    (sh y Ψ : Config K (M + 1) → ℂ) =ᵐ[Measure.pi fun _ : Fin (M + 1) => volume]
      fun x => Ψ (x + at0 M y) :=
  Lp.coeFn_compMeasurePreserving Ψ (measurePreserving_at0 y)

theorem sh_sh (y z : Torus K) (Ψ : H (L := K) (M + 1)) : sh y (sh z Ψ) = sh (y + z) Ψ := by
  ext1
  filter_upwards [sh_coe y (sh z Ψ), sh_coe (y + z) Ψ,
    (measurePreserving_at0 y).quasiMeasurePreserving.ae (sh_coe z Ψ)] with x h1 h2 h3
  rw [h1, h2, h3, add_assoc, at0_add]

theorem sh_zero (Ψ : H (L := K) (M + 1)) : sh 0 Ψ = Ψ := by
  ext1
  filter_upwards [sh_coe 0 Ψ] with x h1
  rw [h1, at0_null, add_zero]

theorem inner_sh (y : Torus K) (Φ Ψ : H (L := K) (M + 1)) : ⟪sh (-y) Φ, Ψ⟫_ℂ = ⟪Φ, sh y Ψ⟫_ℂ := by
  rw [← (sh y).inner_map_map, sh_sh, add_neg_cancel, sh_zero]

/-- The translated function `p(· + y)`. -/
def shC (p : C(Torus K, ℝ)) (y : Torus K) : C(Torus K, ℝ) := ⟨fun x => p (x + y), by fun_prop⟩

theorem sh_mulF (y : Torus K) (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) :
    sh y (mulF p Ψ) = mulF (shC p y) (sh y Ψ) := by
  ext1
  filter_upwards [sh_coe y (mulF p Ψ), mulF_coe (shC p y) (sh y Ψ), sh_coe y Ψ,
    (measurePreserving_at0 y).quasiMeasurePreserving.ae (mulF_coe p Ψ)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, Pi.add_apply, at0_zero]
  rfl

theorem sh_emb (y : Torus K) (θ : H (L := K) M) : sh y (emb θ) = emb θ := by
  ext1
  filter_upwards [sh_coe y (emb θ), emb_coe θ,
    (measurePreserving_at0 y).quasiMeasurePreserving.ae (emb_coe θ)] with x h1 h2 h3
  rw [h1, h2, h3, tail_at0]

theorem translate_sh (y z : Torus K) (Ψ : H (L := K) (M + 1)) :
    translate y (sh z Ψ) = sh z (translate y Ψ) := by
  ext1
  filter_upwards [Evo.translate_coe y (sh z Ψ), sh_coe z (translate y Ψ),
    (Evo.measurePreserving_diag y).quasiMeasurePreserving.ae (sh_coe z Ψ),
    (measurePreserving_at0 z).quasiMeasurePreserving.ae (Evo.translate_coe y Ψ)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, add_right_comm]

theorem translate_emb (y : Torus K) (θ : H (L := K) M) :
    translate y (emb θ) = emb (translate y θ) := by
  ext1
  filter_upwards [Evo.translate_coe y (emb θ), emb_coe (translate y θ),
    (Evo.measurePreserving_diag y).quasiMeasurePreserving.ae (emb_coe θ),
    (tail_quasi volume M).ae (Evo.translate_coe y θ)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  rfl

theorem translate_avg (y : Torus K) (Ψ : H (L := K) (M + 1)) :
    translate y (avg Ψ) = avg (translate y Ψ) := by
  refine ext_inner_left ℂ fun θ => ?_
  rw [inner_avg, ← Evo.inner_translate, inner_avg, ← translate_emb, Evo.inner_translate]

/-! ### The local norm -/

/-- The function `√|p|`. -/
def rt (p : C(Torus K, ℝ)) : C(Torus K, ℝ) := ⟨fun x => √|p x|, by fun_prop⟩

/-- The local norm with the weight `|p|`. -/
def loc (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) : ℝ := ‖mulF (rt p) Ψ‖

/-- The integral of `|p|`. -/
def mass (p : C(Torus K, ℝ)) : ℝ := ∫ x, |p x|

theorem mass_nonneg (p : C(Torus K, ℝ)) : 0 ≤ mass p := integral_nonneg fun _ => abs_nonneg _

theorem loc_nonneg (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) : 0 ≤ loc p Ψ := norm_nonneg _

theorem loc_add (p : C(Torus K, ℝ)) (Φ Ψ : H (L := K) (M + 1)) : loc p (Φ + Ψ) ≤ loc p Φ + loc p Ψ := by
  rw [loc, map_add]; exact norm_add_le _ _

theorem loc_sub (p : C(Torus K, ℝ)) (Φ Ψ : H (L := K) (M + 1)) : loc p (Φ - Ψ) ≤ loc p Φ + loc p Ψ := by
  rw [loc, map_sub]; exact norm_sub_le _ _

theorem loc_sub_comm (p : C(Torus K, ℝ)) (Φ Ψ : H (L := K) (M + 1)) : loc p (Φ - Ψ) = loc p (Ψ - Φ) := by
  rw [loc, loc, map_sub, map_sub, norm_sub_rev]

theorem loc_smul (p : C(Torus K, ℝ)) (c : ℂ) (Ψ : H (L := K) (M + 1)) :
    loc p (c • Ψ) = ‖c‖ * loc p Ψ := by
  rw [loc, map_smul, norm_smul]; rfl

theorem norm_mulF_rt (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))),
      ‖mulF (rt p) Ψ x‖ = √|p (x 0)| * ‖Ψ x‖ := by
  filter_upwards [mulF_coe (rt p) Ψ] with x hx
  have h : (rt p) (x 0) = √|p (x 0)| := rfl
  rw [hx, norm_mul, Complex.norm_real, h, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem loc_sq (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) :
    loc p Ψ ^ 2 = ∫ x, |p (x 0)| * ‖Ψ x‖ ^ 2
      ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) := by
  rw [loc, StaticProof.norm_sq_eq]
  refine integral_congr_ae ?_
  filter_upwards [norm_mulF_rt p Ψ] with x hx
  rw [hx, mul_pow, Real.sq_sqrt (abs_nonneg _)]

/-- Cauchy-Schwarz with the weight `|p|`. -/
theorem loc_int (p : C(Torus K, ℝ)) (Φ Ψ : H (L := K) (M + 1)) :
    Integrable (fun x => |p (x 0)| * (‖Φ x‖ * ‖Ψ x‖))
      (Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) ∧
    ∫ x, |p (x 0)| * (‖Φ x‖ * ‖Ψ x‖)
      ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) ≤ loc p Φ * loc p Ψ := by
  have h : (fun x => ‖mulF (rt p) Φ x‖ * ‖mulF (rt p) Ψ x‖)
      =ᵐ[Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))]
      fun x => |p (x 0)| * (‖Φ x‖ * ‖Ψ x‖) := by
    filter_upwards [norm_mulF_rt p Φ, norm_mulF_rt p Ψ] with x h1 h2
    rw [h1, h2]
    calc √|p (x 0)| * ‖Φ x‖ * (√|p (x 0)| * ‖Ψ x‖) = √|p (x 0)| * √|p (x 0)| * (‖Φ x‖ * ‖Ψ x‖) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (abs_nonneg _)]
  exact ⟨(integrable_norm_mul _ _).congr h,
    (integral_congr_ae h).symm.le.trans (integral_norm_mul_le _ _)⟩

theorem norm_inner_mulF (p : C(Torus K, ℝ)) (Φ Ψ : H (L := K) (M + 1)) :
    ‖⟪Φ, mulF p Ψ⟫_ℂ‖ ≤ ∫ x, |p (x 0)| * (‖Φ x‖ * ‖Ψ x‖)
      ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) := by
  rw [L2.inner_def]
  refine (norm_integral_le_integral_norm _).trans (integral_congr_ae ?_).le
  filter_upwards [mulF_coe p Ψ] with x hx
  rw [hx, RCLike.inner_apply, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_eq_abs]
  ring

theorem loc_inner (p : C(Torus K, ℝ)) (Φ Ψ : H (L := K) (M + 1)) :
    ‖⟪Φ, mulF p Ψ⟫_ℂ‖ ≤ loc p Φ * loc p Ψ :=
  (norm_inner_mulF p Φ Ψ).trans (loc_int p Φ Ψ).2

theorem loc_mulOp (p : C(Torus K, ℝ)) {G : Config K (M + 1) → ℂ} (hG : BM G) {C : ℝ}
    (hC : ∀ x, ‖G x‖ ≤ C) (Ψ : H (L := K) (M + 1)) : loc p (mulOp G hG Ψ) ≤ C * loc p Ψ := by
  rw [loc, mulF_mulOp]; exact norm_mulOp_le hG hC _

theorem loc_le_norm (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) : loc p Ψ ≤ √‖p‖ * ‖Ψ‖ := by
  refine (norm_mulF_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
  intro x
  change ‖√|p x|‖ ≤ _
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (p.norm_coe_le_norm x)

theorem loc_sh (p : C(Torus K, ℝ)) (y : Torus K) (Ψ : H (L := K) (M + 1)) :
    loc p (sh y Ψ) = loc (shC p (-y)) Ψ := by
  have h : rt p = shC (rt (shC p (-y))) y := by
    ext x
    change √|p x| = √|p (x + y + -y)|
    rw [add_neg_cancel_right]
  rw [loc, h, ← sh_mulF, LinearIsometry.norm_map]
  rfl

theorem mass_shC (p : C(Torus K, ℝ)) (y : Torus K) : mass (shC p y) = mass p :=
  integral_add_right_eq_self (fun x => |p x|) y

theorem norm_shC (p : C(Torus K, ℝ)) (y : Torus K) : ‖shC p y‖ ≤ ‖p‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun x => p.norm_coe_le_norm _

theorem loc_emb (p : C(Torus K, ℝ)) (θ : H (L := K) M) : loc p (emb θ) ^ 2 = mass p * ‖θ‖ ^ 2 := by
  rw [loc_sq, StaticProof.norm_sq_eq, mass, ← integral_split]
  refine integral_congr_ae ?_
  filter_upwards [emb_coe θ] with x hx
  rw [hx]

/-- The local norm of a vector that is invariant under simultaneous translations. -/
theorem loc_invariant (p : C(Torus K, ℝ)) {Ψ : H (L := K) (M + 1)}
    (h : ∀ y : Torus K, translate y Ψ = Ψ) : loc p Ψ ^ 2 = mass p * ((K ^ 3)⁻¹ * ‖Ψ‖ ^ 2) := by
  have hK : 0 < K := Fact.out
  have h1 := Part1Proof.density_const h (q := fun v => |p v|) (by fun_prop) 0
  rw [loc_sq, mass]
  field_simp
  rw [mul_comm]
  exact h1

/-- The norm of a local mean. -/
theorem norm_avg_le (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) :
    ‖avg (mulF p Ψ)‖ ≤ √(mass p) * loc p Ψ := by
  set v := avg (mulF p Ψ) with hv
  have h1 : ‖v‖ ^ 2 ≤ loc p (emb v) * loc p Ψ := by
    have h2 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪emb v, mulF p Ψ⟫_ℂ := by
      rw [← inner_avg, ← hv, inner_self_eq_norm_sq_to_K]; norm_cast
    have h3 := loc_inner p (emb v) Ψ
    rw [← h2, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h3
    exact h3
  have h4 : loc p (emb v) = √(mass p) * ‖v‖ := by
    rw [← Real.sqrt_sq (loc_nonneg p (emb v)), loc_emb, Real.sqrt_mul (mass_nonneg p),
      Real.sqrt_sq (norm_nonneg _)]
  rw [h4] at h1
  rcases (norm_nonneg v).eq_or_lt with h5 | h5
  · rw [← h5]; exact mul_nonneg (Real.sqrt_nonneg _) (loc_nonneg _ _)
  · refine le_of_mul_le_mul_right ?_ h5
    calc ‖v‖ * ‖v‖ = ‖v‖ ^ 2 := (sq _).symm
      _ ≤ _ := h1
      _ = _ := by ring

end LandauDrag.DriftProof
