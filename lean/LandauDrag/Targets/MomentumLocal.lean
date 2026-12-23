-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CurrentSetup
public import LandauDrag.Targets.FieldEnergy

@[expose] public section

/-!
# The first particle at fixed volume

Products with a continuous orbital, multiplication by a function of the first particle, and the
projection onto the constant mode of the first particle. For an invariant vector the density of the
first particle is constant, so local norms are global norms times the norm of the weight.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.MomentumProof

open StaticProof CurrentProof

variable {K : ℝ} [Fact (0 < K)] {M : ℕ}

local notation "μM" m => Measure.pi fun _ : Fin m => (volume : Measure (Torus K))

/-! ### Continuous orbitals -/

/-- A continuous function on the torus as an orbital. -/
def cvec (φ : C(Torus K, ℂ)) : Lp ℂ 2 (volume : Measure (Torus K)) := toL2 volume φ

theorem cvec_memLp (φ : C(Torus K, ℂ)) : MemLp φ 2 (volume : Measure (Torus K)) :=
  MemLp.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
    (Eventually.of_forall fun x => φ.norm_coe_le_norm x)

theorem cvec_coe (φ : C(Torus K, ℂ)) : (cvec φ : Torus K → ℂ) =ᵐ[volume] φ :=
  toL2_coe (cvec_memLp φ)

theorem cvec_inner (φ ψ : C(Torus K, ℂ)) : ⟪cvec φ, cvec ψ⟫_ℂ = ∫ v, conj (φ v) * ψ v := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cvec_coe φ, cvec_coe ψ] with v h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

theorem norm_cvec_sq (φ : C(Torus K, ℂ)) : ‖cvec φ‖ ^ 2 = ∫ v, ‖φ v‖ ^ 2 := by
  have h : ((‖cvec φ‖ ^ 2 : ℝ) : ℂ) = ((∫ v, ‖φ v‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_norm_sq, cvec_inner, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  exact_mod_cast h

theorem cvec_smul (r : ℂ) (φ : C(Torus K, ℂ)) : cvec (r • φ) = r • cvec φ := by
  ext1
  filter_upwards [cvec_coe (r • φ), cvec_coe φ, Lp.coeFn_smul r (cvec φ)] with v h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]; rfl

/-! ### Multiplication by a function of the first particle -/

/-- A function of the first particle. -/
def headC (φ : C(Torus K, ℂ)) : C(Config K (M + 1), ℂ) :=
  ⟨fun x => φ (x 0), φ.continuous.comp (continuous_apply 0)⟩

/-- A function of the other particles. -/
def tailC (g : C(Config K M, ℂ)) : C(Config K (M + 1), ℂ) :=
  ⟨fun x => g (Fin.tail x), g.continuous.comp (continuous_pi fun i => continuous_apply i.succ)⟩

/-- Multiplication by a function of the first particle. -/
def mh (φ : C(Torus K, ℂ)) : H (L := K) (M + 1) →L[ℂ] H (L := K) (M + 1) := Evo.mulL (headC φ)

/-- Multiplication by a function of the other particles. -/
def mt (g : C(Config K M, ℂ)) : H (L := K) (M + 1) →L[ℂ] H (L := K) (M + 1) := Evo.mulL (tailC g)

theorem mh_coe (φ : C(Torus K, ℂ)) (Ψ : H (L := K) (M + 1)) :
    (mh φ Ψ : Config K (M + 1) → ℂ) =ᵐ[μM (M + 1)] fun x => φ (x 0) * Ψ x :=
  Evo.mulVec_coe (headC φ).continuous Ψ

theorem mt_coe (g : C(Config K M, ℂ)) (Ψ : H (L := K) (M + 1)) :
    (mt g Ψ : Config K (M + 1) → ℂ) =ᵐ[μM (M + 1)] fun x => g (Fin.tail x) * Ψ x :=
  Evo.mulVec_coe (tailC g).continuous Ψ

theorem mh_mul (φ ψ : C(Torus K, ℂ)) (Ψ : H (L := K) (M + 1)) : mh (φ * ψ) Ψ = mh φ (mh ψ Ψ) := by
  ext1
  filter_upwards [mh_coe (φ * ψ) Ψ, mh_coe φ (mh ψ Ψ), mh_coe ψ Ψ] with x h1 h2 h3
  rw [h1, h2, h3, ContinuousMap.mul_apply, mul_assoc]

theorem mh_add (φ ψ : C(Torus K, ℂ)) (Ψ : H (L := K) (M + 1)) :
    mh (φ + ψ) Ψ = mh φ Ψ + mh ψ Ψ := by
  ext1
  filter_upwards [mh_coe (φ + ψ) Ψ, mh_coe φ Ψ, mh_coe ψ Ψ, Lp.coeFn_add (mh φ Ψ) (mh ψ Ψ)]
    with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, ContinuousMap.add_apply, add_mul]

theorem mh_smul (r : ℂ) (φ : C(Torus K, ℂ)) (Ψ : H (L := K) (M + 1)) :
    mh (r • φ) Ψ = r • mh φ Ψ := by
  ext1
  filter_upwards [mh_coe (r • φ) Ψ, mh_coe φ Ψ, Lp.coeFn_smul r (mh φ Ψ)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem mh_mt (φ : C(Torus K, ℂ)) (g : C(Config K M, ℂ)) (Ψ : H (L := K) (M + 1)) :
    mh φ (mt g Ψ) = mt g (mh φ Ψ) := by
  ext1
  filter_upwards [mh_coe φ (mt g Ψ), mt_coe g Ψ, mt_coe g (mh φ Ψ), mh_coe φ Ψ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]; ring

theorem mh_inner (φ : C(Torus K, ℂ)) (Φ Ψ : H (L := K) (M + 1)) :
    ⟪mh φ Φ, Ψ⟫_ℂ = ⟪Φ, mh (star φ) Ψ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mh_coe φ Φ, mh_coe (star φ) Ψ] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, ContinuousMap.star_apply,
    RCLike.star_def]
  ring

/-- Comparison of two local norms. -/
theorem norm_mh_le {φ ψ : C(Torus K, ℂ)} {Ψ Φ : H (L := K) (M + 1)} {C : ℝ}
    (h : ∀ᵐ x ∂μM (M + 1), ‖φ (x 0) * Ψ x‖ ≤ C * ‖ψ (x 0) * Φ x‖) : ‖mh φ Ψ‖ ≤ C * ‖mh ψ Φ‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h, mh_coe φ Ψ, mh_coe ψ Φ] with x h1 h2 h3
  rw [h2, h3]; exact h1

theorem norm_mh_mt (φ : C(Torus K, ℂ)) {g : C(Config K M, ℂ)} (hg : ∀ y, ‖g y‖ = 1)
    (Ψ : H (L := K) (M + 1)) : ‖mh φ (mt g Ψ)‖ = ‖mh φ Ψ‖ := by
  refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_) <;>
  · filter_upwards [mh_coe φ (mt g Ψ), mt_coe g Ψ, mh_coe φ Ψ] with x h1 h2 h3
    rw [h1, h2, h3, norm_mul, norm_mul, norm_mul, hg, one_mul]

/-! ### Products with an orbital -/

/-- The adjoint of the product with an orbital. -/
def adj (u : Lp ℂ 2 (volume : Measure (Torus K))) : H (L := K) (M + 1) →L[ℂ] H (L := K) M :=
  (tensorWith volume M u).adjoint

theorem adj_inner (u : Lp ℂ 2 (volume : Measure (Torus K))) (F : H (L := K) M)
    (Ψ : H (L := K) (M + 1)) : ⟪F, adj u Ψ⟫_ℂ = ⟪tensorWith volume M u F, Ψ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem adj_inner_left (u : Lp ℂ 2 (volume : Measure (Torus K))) (F : H (L := K) M)
    (Ψ : H (L := K) (M + 1)) : ⟪adj u Ψ, F⟫_ℂ = ⟪Ψ, tensorWith volume M u F⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem norm_adj_le (u : Lp ℂ 2 (volume : Measure (Torus K))) (Ψ : H (L := K) (M + 1)) :
    ‖adj u Ψ‖ ≤ ‖u‖ * ‖Ψ‖ := by
  have h1 : ‖(tensorWith (volume : Measure (Torus K)) M u).adjoint‖ ≤ ‖u‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F =>
      (norm_tensorWith volume u F).le
  exact ContinuousLinearMap.le_of_opNorm_le _ h1 Ψ

theorem annN_eq (u : Lp ℂ 2 (volume : Measure (Torus K))) {Ψ : H (L := K) (M + 1)}
    (h : IsBosonic volume Ψ) : annN u Ψ = ((√(M + 1) : ℝ) : ℂ) • adj u Ψ :=
  ann_of_isBosonic volume u M h

theorem tensor_mul (φ ψ : C(Torus K, ℂ)) (F : H (L := K) M) :
    tensorWith volume M (cvec (φ * ψ)) F = mh φ (tensorWith volume M (cvec ψ) F) := by
  ext1
  filter_upwards [tensorWith_coe volume M (cvec (φ * ψ)) F, tensorWith_coe volume M (cvec ψ) F,
    mh_coe φ (tensorWith volume M (cvec ψ) F), eval_ae volume (0 : Fin (M + 1)) (cvec_coe (φ * ψ)),
    eval_ae volume (0 : Fin (M + 1)) (cvec_coe ψ)] with x h1 h2 h3 h4 h5
  rw [h1, h3, h2, h4, h5, ContinuousMap.mul_apply, mul_assoc]

theorem adj_mul (φ ψ : C(Torus K, ℂ)) (Ψ : H (L := K) (M + 1)) :
    adj (cvec (φ * ψ)) Ψ = adj (cvec ψ) (mh (star φ) Ψ) := by
  refine ext_inner_left ℂ fun F => ?_
  rw [adj_inner, tensor_mul, mh_inner, adj_inner]

theorem mt_tensor (g : C(Config K M, ℂ)) (u : Lp ℂ 2 (volume : Measure (Torus K)))
    (F : H (L := K) M) : mt g (tensorWith volume M u F) = tensorWith volume M u (Evo.mulL g F) := by
  ext1
  filter_upwards [mt_coe g (tensorWith volume M u F), tensorWith_coe volume M u F,
    tensorWith_coe volume M u (Evo.mulL g F),
    (tail_quasi volume M).ae (Evo.mulVec_coe g.continuous F)] with x h1 h2 h3 h4
  have h4' : Evo.mulL g F (Fin.tail x) = g (Fin.tail x) * F (Fin.tail x) := h4
  rw [h1, h2, h3, h4']; ring

/-! ### The constant mode -/

/-- The number `K^{-3/2}`. -/
def kap (K : ℝ) : ℝ := (√(K ^ 3))⁻¹

theorem kap_pos : 0 < kap K := by
  have : 0 < K := Fact.out
  unfold kap; positivity

theorem kap_sq : kap K ^ 2 * K ^ 3 = 1 := by
  have : 0 < K := Fact.out
  rw [kap, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

/-- The constant function as a continuous function. -/
def oneC : C(Torus K, ℂ) := ContinuousMap.const _ ((kap K : ℝ) : ℂ)

theorem constMode_eq : constMode K = cvec (oneC (K := K)) := rfl

/-- A function of the other particles, as a function that does not depend on the first one. -/
def cst (g : H (L := K) M) : H (L := K) (M + 1) := tensorWith volume M (cvec oneC) g

theorem inner_one_right (φ : C(Torus K, ℂ)) :
    ⟪cvec φ, cvec oneC⟫_ℂ = (kap K : ℂ) * conj (∫ v, φ v) := by
  rw [cvec_inner, ← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  exact mul_comm _ _

theorem norm_oneC : ‖cvec (oneC (K := K))‖ = 1 := by
  have h : ‖cvec (oneC (K := K))‖ ^ 2 = 1 := by
    rw [norm_cvec_sq]
    have : ∀ v : Torus K, ‖(oneC : C(Torus K, ℂ)) v‖ ^ 2 = kap K ^ 2 := fun v => by
      change ‖((kap K : ℝ) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [this]
    rw [integral_const, Part1Proof.volume_torus, smul_eq_mul, mul_comm, kap_sq]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem adj_cst (φ : C(Torus K, ℂ)) (g : H (L := K) M) :
    adj (cvec φ) (cst g) = ((kap K : ℂ) * conj (∫ v, φ v)) • g := by
  rw [← inner_one_right]
  exact adjoint_tensor_tensor volume (cvec φ) (cvec oneC) g

theorem mh_cst (φ : C(Torus K, ℂ)) (g : H (L := K) M) :
    mh φ (cst g) = (kap K : ℂ) • tensorWith volume M (cvec φ) g := by
  have h : φ * oneC = (kap K : ℂ) • φ := ContinuousMap.ext fun v => mul_comm _ _
  rw [cst, ← tensor_mul, h, cvec_smul, tensorWith_smul]

theorem mt_cst (g : C(Config K M, ℂ)) (F : H (L := K) M) : mt g (cst F) = cst (Evo.mulL g F) :=
  mt_tensor g _ F

theorem inner_cst_mh (φ : C(Torus K, ℂ)) (hφ : ∫ v, φ v = 0) (F G : H (L := K) M) :
    ⟪cst F, mh φ (cst G)⟫_ℂ = 0 := by
  rw [mh_cst, inner_smul_right, cst, tensorWith_inner, ← inner_conj_symm, inner_one_right, hφ]
  simp

/-- The mean of the first particle is moved between the two ways to write it. -/
theorem adj_cst_inner (φ : C(Torus K, ℂ)) (F : H (L := K) M) (Ψ : H (L := K) (M + 1)) :
    (kap K : ℂ) * ⟪F, adj (cvec φ) Ψ⟫_ℂ = ⟪mh φ (cst F), Ψ⟫_ℂ := by
  rw [mh_cst, inner_smul_left, Complex.conj_ofReal, adj_inner]

/-! ### Translations -/

/-- A translated continuous function. -/
def shiftC (y : Torus K) (φ : C(Torus K, ℂ)) : C(Torus K, ℂ) :=
  ⟨fun v => φ (v + y), φ.continuous.comp (continuous_id.add continuous_const)⟩

theorem shift_coe (y : Torus K) (φ : C(Torus K, ℂ)) :
    ∀ᵐ v : Torus K, cvec φ (v + y) = φ (v + y) :=
  (measurePreserving_add_right (volume : Measure (Torus K)) y).quasiMeasurePreserving.ae
    (cvec_coe φ)

theorem translate_tensor (y : Torus K) (φ : C(Torus K, ℂ)) (F : H (L := K) M) :
    translate y (tensorWith volume M (cvec φ) F) =
      tensorWith volume M (cvec (shiftC y φ)) (translate y F) := by
  ext1
  filter_upwards [Evo.translate_coe y (tensorWith volume M (cvec φ) F),
    (Evo.measurePreserving_diag (N := M + 1) y).quasiMeasurePreserving.ae
      (tensorWith_coe volume M (cvec φ) F),
    tensorWith_coe volume M (cvec (shiftC y φ)) (translate y F),
    (tail_quasi volume M).ae (Evo.translate_coe y F),
    eval_ae volume (0 : Fin (M + 1)) (cvec_coe (shiftC y φ)),
    eval_ae volume (0 : Fin (M + 1)) (shift_coe y φ)] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5]
  exact congrArg₂ (· * ·) h6 rfl

theorem translate_adj (y : Torus K) (φ : C(Torus K, ℂ)) {Φ : H (L := K) (M + 1)}
    (h : translate y Φ = Φ) : translate y (adj (cvec φ) Φ) = adj (cvec (shiftC y φ)) Φ := by
  refine ext_inner_left ℂ fun F => ?_
  rw [← Evo.inner_translate, adj_inner, adj_inner, ← (translate y).inner_map_map, h,
    translate_tensor, Evo.translate_translate, add_neg_cancel, Evo.translate_zero]

theorem translate_cst (y : Torus K) (g : H (L := K) M) :
    translate y (cst g) = cst (translate y g) := translate_tensor y oneC g

/-- **The density of the first particle of an invariant vector is constant.** -/
theorem norm_mh_inv (φ : C(Torus K, ℂ)) {Φ : H (L := K) (M + 1)}
    (h : ∀ y : Torus K, translate y Φ = Φ) : ‖mh φ Φ‖ = kap K * ‖cvec φ‖ * ‖Φ‖ := by
  have h1 := Part1Proof.density_const h (q := fun v => ‖φ v‖ ^ 2) (by fun_prop) 0
  have h2 : ‖mh φ Φ‖ ^ 2 = ∫ x, ‖φ (x 0)‖ ^ 2 * ‖Φ x‖ ^ 2 ∂μM (M + 1) := by
    rw [norm_sq_eq]
    refine integral_congr_ae ?_
    filter_upwards [mh_coe φ Φ] with x hx
    rw [hx, norm_mul, mul_pow]
  rw [← h2, ← norm_cvec_sq] at h1
  have h3 := kap_sq (K := K)
  have h4 : ‖mh φ Φ‖ ^ 2 = (kap K * ‖cvec φ‖ * ‖Φ‖) ^ 2 := by
    calc ‖mh φ Φ‖ ^ 2 = kap K ^ 2 * (K ^ 3 * ‖mh φ Φ‖ ^ 2) := by rw [← mul_assoc, h3, one_mul]
      _ = _ := by rw [h1]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (mul_nonneg kap_pos.le (norm_nonneg _))
    (norm_nonneg _)) two_ne_zero).1 h4

/-! ### Real functions -/

theorem inner_star {m : ℕ} (F G : H (L := K) m) : ⟪star F, G⟫_ℂ = conj ⟪F, star G⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star F, Lp.coeFn_star G] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, Pi.star_apply, Pi.star_apply, map_mul,
    RCLike.star_def]
  simp

theorem star_sub_eq {m : ℕ} (F G : H (L := K) m) : star (F - G) = star F - star G := by
  ext1
  filter_upwards [Lp.coeFn_star (F - G), Lp.coeFn_sub F G, Lp.coeFn_sub (star F) (star G),
    Lp.coeFn_star F, Lp.coeFn_star G] with x h1 h2 h3 h4 h5
  rw [h1, Pi.star_apply, h2, h3, Pi.sub_apply, Pi.sub_apply, h4, h5, Pi.star_apply, Pi.star_apply,
    star_sub]

theorem star_cst (g : H (L := K) M) : star (cst g) = cst (star g) := by
  ext1
  filter_upwards [Lp.coeFn_star (cst g), tensorWith_coe volume M (cvec oneC) g,
    tensorWith_coe volume M (cvec oneC) (star g), (tail_quasi volume M).ae (Lp.coeFn_star g),
    eval_ae volume (0 : Fin (M + 1)) (cvec_coe (oneC (K := K)))] with x h1 h2 h3 h4 h5
  have h2' : cst g x = _ := h2
  have h3' : cst (star g) x = _ := h3
  rw [h1, Pi.star_apply, h2', h3', h4, h5, Pi.star_apply, star_mul']
  congr 1
  exact Complex.conj_ofReal _

theorem star_adj_one {Ψ : H (L := K) (M + 1)} (h : star Ψ = Ψ) :
    star (adj (cvec oneC) Ψ) = adj (cvec oneC) Ψ := by
  refine ext_inner_left ℂ fun F => ?_
  have h1 : ⟪F, star (adj (cvec oneC) Ψ)⟫_ℂ = conj ⟪star F, adj (cvec oneC) Ψ⟫_ℂ := by
    rw [inner_star, Complex.conj_conj]
  have h2 : tensorWith volume M (cvec (oneC (K := K))) (star F) = star (cst F) := (star_cst F).symm
  rw [h1, adj_inner, adj_inner, h2, inner_star, h, Complex.conj_conj]
  rfl

end LandauDrag.MomentumProof
