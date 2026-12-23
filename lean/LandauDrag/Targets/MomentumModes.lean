-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.MomentumLocal

@[expose] public section

/-!
# Plane waves

The plane waves are an orthonormal basis of the functions of one particle. For an invariant vector
the vectors `a(u_p) Φ` have different total momenta, so they are orthogonal, and the one-body density
matrix is diagonal.
-/

noncomputable section

open MeasureTheory Filter Topology UnitAddTorus
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.MomentumProof

open StaticProof CurrentProof

/-- The normalised measure on the circle. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {K : ℝ} [Fact (0 < K)] {M : ℕ}

/-! ### Characters -/

/-- The character `e^{i p · x}`, `p = 2 π n / K`. -/
def chr (n : Fin 3 → ℤ) : C(Torus K, ℂ) :=
  ⟨fun x => ∏ b, _root_.fourier (n b) (x b), by fun_prop⟩

/-- The normalised character. -/
def wave (n : Fin 3 → ℤ) : C(Torus K, ℂ) := ((kap K : ℝ) : ℂ) • chr n

theorem planeWave_eq (n : Fin 3 → ℤ) : planeWave K n = cvec (wave n) := rfl

theorem planeWave_smul (n : Fin 3 → ℤ) : planeWave K n = ((kap K : ℝ) : ℂ) • cvec (chr n) := by
  rw [planeWave_eq, wave, cvec_smul]

omit [Fact (0 < K)] in
theorem chr_zero : (chr 0 : C(Torus K, ℂ)) = 1 := by
  ext x; simp [chr]

theorem planeWave_zero : planeWave K 0 = cvec oneC := by
  have h : (wave 0 : C(Torus K, ℂ)) = oneC := by
    rw [wave, chr_zero]; ext x; simp [oneC]
  rw [planeWave_eq, h]

omit [Fact (0 < K)] in
theorem norm_chr (n : Fin 3 → ℤ) (x : Torus K) : ‖chr n x‖ = 1 := by
  change ‖∏ b, _root_.fourier (n b) (x b)‖ = 1
  rw [norm_prod]
  exact Finset.prod_eq_one fun b _ => by rw [fourier_apply, Circle.norm_coe]

omit [Fact (0 < K)] in
theorem chr_add (n : Fin 3 → ℤ) (x y : Torus K) : chr n (x + y) = chr n y * chr n x := by
  change ∏ b, _root_.fourier (n b) (x b + y b) = (∏ b, _root_.fourier (n b) (y b)) *
    ∏ b, _root_.fourier (n b) (x b)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul, mul_comm]

omit [Fact (0 < K)] in
theorem shift_wave (y : Torus K) (n : Fin 3 → ℤ) : shiftC y (wave n) = chr n y • wave n := by
  ext x
  change ((kap K : ℝ) : ℂ) * chr n (x + y) = chr n y * (((kap K : ℝ) : ℂ) * chr n x)
  rw [chr_add]; ring

theorem chr_dilate (n : Fin 3 → ℤ) (x : UnitAddTorus (Fin 3)) :
    chr n (Evo.dilate K x) = mFourier n x := by
  have hK : K ≠ 0 := (Fact.out : 0 < K).ne'
  change ∏ b, _root_.fourier (n b) (Evo.dilate K x b) = ∏ b, _root_.fourier (n b) (x b)
  refine Finset.prod_congr rfl fun b _ => ?_
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (x b)
  have h1 : x b = ((s : ℝ) : UnitAddCircle) := hs.symm
  have h2 : Evo.dilate K x b = ((s * ((1 : ℝ)⁻¹ * K) : ℝ) : AddCircle K) := by
    rw [Evo.dilate, h1, AddCircle.equivAddCircle_apply_mk]
  rw [h1, h2, fourier_coe_apply, fourier_coe_apply]
  congr 1
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  push_cast
  field_simp

/-! ### Orthogonality -/

theorem norm_planeWave (n : Fin 3 → ℤ) : ‖planeWave K n‖ = 1 := by
  have h : ‖planeWave K n‖ ^ 2 = 1 := by
    rw [planeWave_eq, norm_cvec_sq]
    have : ∀ v : Torus K, ‖(wave n : C(Torus K, ℂ)) v‖ ^ 2 = kap K ^ 2 := fun v => by
      change ‖((kap K : ℝ) : ℂ) * chr n v‖ ^ 2 = _
      rw [norm_mul, norm_chr, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [this]
    rw [integral_const, Part1Proof.volume_torus, smul_eq_mul, mul_comm, kap_sq]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem inner_planeWave {n m : Fin 3 → ℤ} (h : n ≠ m) : ⟪planeWave K n, planeWave K m⟫_ℂ = 0 := by
  set F : H (L := K) 0 := toL2 _ fun _ => 1 with hF
  have hc : MemLp (fun _ : Config K 0 => (1 : ℂ)) 2
      (Measure.pi fun _ : Fin 0 => (volume : Measure (Torus K))) := memLp_const 1
  have hFc := toL2_coe hc
  have h1 : ⟪F, F⟫_ℂ = 1 := by
    rw [L2.inner_def]
    have h2 : ∫ x, ⟪F x, F x⟫_ℂ ∂(Measure.pi fun _ : Fin 0 => (volume : Measure (Torus K))) =
        ∫ x, (1 : ℂ) ∂(Measure.pi fun _ : Fin 0 => (volume : Measure (Torus K))) := by
      refine integral_congr_ae ?_
      filter_upwards [hFc] with x hx
      rw [hF, hx]; simp
    rw [h2, integral_const]
    simp [Measure.real]
  have hT : ∀ y : Torus K, translate y F = F := fun y => by
    ext1
    filter_upwards [Evo.translate_coe y F] with x hx
    rw [hx]
    exact congrArg F (Subsingleton.elim _ _)
  have h3 : ∀ k : Fin 3 → ℤ, ∀ x, Evo.shiftRep K 1 x (tensorWith volume 0 (planeWave K k) F) =
      mFourier k x • tensorWith volume 0 (planeWave K k) F := fun k x => by
    rw [Evo.shiftRep_apply, planeWave_eq, translate_tensor, hT, shift_wave, cvec_smul,
      tensorWith_smul, chr_dilate]
  have h4 := Evo.isTorusRep_shift.ortho h (h3 n) (h3 m)
  rwa [tensorWith_inner, h1, mul_one] at h4

theorem orthonormal_planeWave : Orthonormal ℂ (planeWave K) :=
  ⟨norm_planeWave, fun _ _ h => inner_planeWave h⟩

/-- For an invariant vector the vectors `a(u_p) Φ` are orthogonal. -/
theorem inner_adj_planeWave {Φ : H (L := K) (M + 1)} (h : ∀ y : Torus K, translate y Φ = Φ)
    {n m : Fin 3 → ℤ} (hnm : n ≠ m) :
    ⟪adj (planeWave K n) Φ, adj (planeWave K m) Φ⟫_ℂ = 0 := by
  have h3 : ∀ k : Fin 3 → ℤ, ∀ x, Evo.shiftRep K M x (adj (planeWave K k) Φ) =
      mFourier (-k) x • adj (planeWave K k) Φ := fun k x => by
    rw [Evo.shiftRep_apply, planeWave_eq, translate_adj _ _ (h _), shift_wave, cvec_smul,
      mFourier_neg, chr_dilate]
    refine ext_inner_left ℂ fun F => ?_
    rw [adj_inner, tensorWith_smul, inner_smul_left, inner_smul_right, adj_inner]
  exact Evo.isTorusRep_shift.ortho (fun h => hnm (neg_injective h)) (h3 n) (h3 m)

/-! ### Completeness -/

theorem injective_dilate : Function.Injective (Evo.dilate K) := fun _ _ h => funext fun a =>
  (AddCircle.equivAddCircle 1 K one_ne_zero (Fact.out : 0 < K).ne').injective (congrFun h a)

theorem surjective_dilate : Function.Surjective (Evo.dilate K) := fun y =>
  ⟨fun a => (AddCircle.equivAddCircle 1 K one_ne_zero (Fact.out : 0 < K).ne').symm (y a),
    funext fun _ => (AddCircle.equivAddCircle 1 K one_ne_zero (Fact.out : 0 < K).ne').apply_symm_apply _⟩

/-- The rescaling as a homomorphism. -/
def dilateHom : UnitAddTorus (Fin 3) →+ Torus K where
  toFun := Evo.dilate K
  map_zero' := Evo.dilate_zero
  map_add' := Evo.dilate_add

theorem map_dilate : ∃ c : NNReal, c ≠ 0 ∧
    Measure.map (Evo.dilate K) (volume : Measure (UnitAddTorus (Fin 3))) =
      c • (volume : Measure (Torus K)) := by
  have h1 : (Measure.map (dilateHom (K := K)) (volume : Measure (UnitAddTorus (Fin 3)))).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure volume dilateHom Evo.continuous_dilate
      surjective_dilate
  refine ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne',
    Measure.isAddLeftInvariant_eq_smul
      (Measure.map (dilateHom (K := K)) (volume : Measure (UnitAddTorus (Fin 3)))) volume⟩

theorem planeWave_complete {f : Lp ℂ 2 (volume : Measure (Torus K))}
    (h : ∀ n, ⟪planeWave K n, f⟫_ℂ = 0) : f = 0 := by
  obtain ⟨c, hc, hmap⟩ := map_dilate (K := K)
  have hmp : MeasurePreserving (Evo.dilate K) (volume : Measure (UnitAddTorus (Fin 3)))
      (c • (volume : Measure (Torus K))) := ⟨Evo.continuous_dilate.measurable, hmap⟩
  have hemb : MeasurableEmbedding (Evo.dilate K) :=
    Evo.continuous_dilate.measurableEmbedding injective_dilate
  have hf : MemLp f 2 (c • (volume : Measure (Torus K))) :=
    (Lp.memLp f).smul_measure ENNReal.coe_ne_top
  have hg : MemLp (f ∘ Evo.dilate K) 2 (volume : Measure (UnitAddTorus (Fin 3))) :=
    hf.comp_measurePreserving hmp
  have h0 : hg.toLp _ = 0 := by
    have h1 : mFourierBasis.repr (hg.toLp _) = 0 := by
      ext n
      rw [mFourierBasis_repr, lp.coeFn_zero, Pi.zero_apply, mFourierCoeff]
      have h2 : ∫ t, mFourier (-n) t • (hg.toLp _ : UnitAddTorus (Fin 3) → ℂ) t =
          ∫ t, (fun v : Torus K => conj (chr n v) * f v) (Evo.dilate K t) := by
        refine integral_congr_ae ?_
        filter_upwards [hg.coeFn_toLp] with t ht
        rw [ht, mFourier_neg, ← chr_dilate (K := K)]; rfl
      rw [h2, hmp.integral_comp hemb (fun v : Torus K => conj (chr n v) * f v),
        integral_smul_nnreal_measure]
      have h3 : ⟪planeWave K n, f⟫_ℂ = ((kap K : ℝ) : ℂ) * ∫ v, conj (chr n v) * f v := by
        rw [planeWave_smul, inner_smul_left, Complex.conj_ofReal, L2.inner_def]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [cvec_coe (chr n : C(Torus K, ℂ))] with v hv
        rw [hv, RCLike.inner_apply, mul_comm]
      rw [h n] at h3
      have h4 : ((kap K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (kap_pos (K := K)).ne'
      rw [(mul_eq_zero.1 h3.symm).resolve_left h4, smul_zero]
    exact (LinearIsometryEquiv.map_eq_zero_iff _).1 h1
  have h5 : ∀ᵐ t : UnitAddTorus (Fin 3), f (Evo.dilate K t) = 0 := by
    have h6 := hg.coeFn_toLp
    rw [h0] at h6
    filter_upwards [h6, Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin 3)))] with t h7 h8
    rw [h8] at h7
    exact h7.symm
  have h9 : ∀ᵐ v ∂(c • (volume : Measure (Torus K))), f v = 0 := by
    rw [← hmap, hemb.ae_map_iff]; exact h5
  have h10 : ∀ᵐ v : Torus K, f v = 0 := by
    have hac : (volume : Measure (Torus K)) ≪ c • (volume : Measure (Torus K)) :=
      Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 hc)
    exact hac.ae_le h9
  ext1
  filter_upwards [h10, Lp.coeFn_zero ℂ 2 (volume : Measure (Torus K))] with v h1 h2
  rw [h1, h2]; rfl

/-- The plane waves as a basis. -/
def waveBasis (K : ℝ) [Fact (0 < K)] :
    HilbertBasis (Fin 3 → ℤ) ℂ (Lp ℂ 2 (volume : Measure (Torus K))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_planeWave (by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine planeWave_complete fun n => ?_
    exact (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨n, rfl⟩))

theorem waveBasis_apply (n : Fin 3 → ℤ) : waveBasis K n = planeWave K n :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) n

/-! ### The one-body density matrix -/

/-- `a(u) Φ` as a function of the orbital `u`. -/
def adjL (Φ : H (L := K) (M + 1)) :
    Lp ℂ 2 (volume : Measure (Torus K)) →L⋆[ℂ] H (L := K) M :=
  LinearMap.mkContinuous
    { toFun := fun u => adj u Φ
      map_add' := fun u v => ext_inner_left ℂ fun F => by
        rw [adj_inner, tensorWith_add, inner_add_left, inner_add_right, adj_inner, adj_inner]
      map_smul' := fun c u => ext_inner_left ℂ fun F => by
        rw [adj_inner, tensorWith_smul, inner_smul_left, inner_smul_right, adj_inner] }
    ‖Φ‖ fun u => by rw [mul_comm]; exact norm_adj_le u Φ

theorem adjL_apply (Φ : H (L := K) (M + 1)) (u : Lp ℂ 2 (volume : Measure (Torus K))) :
    adjL Φ u = adj u Φ := rfl

theorem hasSum_adj {Φ : H (L := K) (M + 1)} (h : ∀ y : Torus K, translate y Φ = Φ)
    (u : Lp ℂ 2 (volume : Measure (Torus K))) :
    HasSum (fun n : Fin 3 → ℤ => ‖⟪planeWave K n, u⟫_ℂ‖ ^ 2 * ‖adj (planeWave K n) Φ‖ ^ 2)
      (‖adj u Φ‖ ^ 2) := by
  have h1 := (waveBasis K).hasSum_repr u
  simp only [HilbertBasis.repr_apply_apply, waveBasis_apply] at h1
  have h2 := h1.mapL (adjL Φ)
  simp only [map_smulₛₗ, adjL_apply] at h2
  have h3 := Evo.ortho_hasSum_norm (fun n m hnm => by
    beta_reduce
    rw [inner_smul_left, inner_smul_right, inner_adj_planeWave h hnm, mul_zero, mul_zero]) h2
  refine h3.congr_fun fun n => ?_
  rw [norm_smul, mul_pow, RCLike.norm_conj]

theorem hasSum_annN {N : ℕ} {Φ : H (L := K) N} (hb : IsBosonic volume Φ)
    (h : ∀ y : Torus K, translate y Φ = Φ) (u : Lp ℂ 2 (volume : Measure (Torus K))) :
    HasSum (fun n : Fin 3 → ℤ => ‖⟪planeWave K n, u⟫_ℂ‖ ^ 2 * ‖annN (planeWave K n) Φ‖ ^ 2)
      (‖annN u Φ‖ ^ 2) := by
  cases N with
  | zero =>
    have h0 : ∀ v : Lp ℂ 2 (volume : Measure (Torus K)), ‖annN v Φ‖ ^ 2 = 0 := fun v => by
      change ‖(0 : H (L := K) (0 - 1))‖ ^ 2 = 0
      simp
    simp only [h0, mul_zero]
    exact hasSum_zero
  | succ M =>
    have h1 : ∀ v : Lp ℂ 2 (volume : Measure (Torus K)),
        ‖annN v Φ‖ ^ 2 = (M + 1) * ‖adj v Φ‖ ^ 2 := fun v => by
      rw [annN_eq v hb, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (by positivity)]
    simp only [h1]
    refine ((hasSum_adj h u).mul_left ((M : ℝ) + 1)).congr_fun fun n => ?_
    ring

end LandauDrag.MomentumProof
