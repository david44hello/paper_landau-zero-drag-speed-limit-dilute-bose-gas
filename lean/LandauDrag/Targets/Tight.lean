-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Part1Tools

@[expose] public section

/-!
# Tightness of the joint laws

The energy tail is controlled by the function `min(1, e/R)` of the Hamiltonian, the momentum tail by
the derivative of the translations on Weyl sums, which is a density field.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Part1Proof

open StaticProof CurrentProof StrongProof

section Fixed

variable {L : ℝ} [Fact (0 < L)] {N : ℕ} {I : Interaction}

theorem jointLaw_set (Ψ : H (L := L) N) {S : Set (ℝ × Mom)} (hS : MeasurableSet S) :
    jointLaw I Ψ S = ∑' p : NNReal × (Fin 3 → ℤ), ‖(Evo.jointSpace L I N p).starProjection Ψ‖ₑ ^ 2 *
      S.indicator 1 ((p.1 : ℝ), momentum L p.2) := by
  rw [Evo.jointLaw_eq, Measure.sum_apply _ hS]
  refine tsum_congr fun p => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]

theorem jointLaw_univ_le (Ψ : H (L := L) N) : jointLaw I Ψ Set.univ ≤ ‖Ψ‖ₑ ^ 2 := by
  have h1 : ∀ v : H (L := L) N, ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := fun v => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h2 := Evo.summable_norm_proj (Evo.joint_ortho I) Ψ
  rw [jointLaw_set Ψ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one, h1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => sq_nonneg _) h2]
  refine ENNReal.ofReal_le_ofReal (h2.tsum_le_of_sum_le fun s => ?_)
  rw [← Evo.ortho_norm_sum (Evo.proj_ortho (Evo.joint_ortho I) Ψ)]
  exact pow_le_pow_left₀ (norm_nonneg _) (Evo.norm_sum_proj_le (Evo.joint_ortho I) Ψ s) 2

theorem enorm_sq_add_le {G : Type*} [NormedAddCommGroup G] (u v : G) :
    ‖u + v‖ₑ ^ 2 ≤ 2 * ‖u‖ₑ ^ 2 + 2 * ‖v‖ₑ ^ 2 := by
  have h1 : ∀ v : G, ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := fun v => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h1, h1, h1, h2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [norm_add_le u v, sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v, norm_nonneg (u + v)]

theorem jointLaw_add_le (Φ Ψ : H (L := L) N) {S : Set (ℝ × Mom)} (hS : MeasurableSet S) :
    jointLaw I (Φ + Ψ) S ≤ 2 * jointLaw I Φ S + 2 * ‖Ψ‖ₑ ^ 2 := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right ((measure_mono (Set.subset_univ S)).trans
    (jointLaw_univ_le (I := I) Ψ)) 2))
  rw [jointLaw_set _ hS, jointLaw_set _ hS, jointLaw_set _ hS, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [map_add, ← mul_assoc, ← mul_assoc, ← add_mul]
  exact mul_le_mul_left (enorm_sq_add_le _ _) _

theorem joint_funcH {b : ℝ → ℂ} {C : ℝ} (hb : ∀ e ≥ 0, ‖b e‖ ≤ C) (Ψ : H (L := L) N)
    (p : NNReal × (Fin 3 → ℤ)) : (Evo.jointSpace L I N p).starProjection (funcH I b Ψ) =
      b p.1 • (Evo.jointSpace L I N p).starProjection Ψ := by
  have hcomp : (Evo.jointSpace L I N p).starProjection ∘L (energySpace L I N p.1).starProjection =
      (Evo.jointSpace L I N p).starProjection :=
    Submodule.starProjection_comp_starProjection_of_le inf_le_left
  have h1 : ∀ Φ : H (L := L) N, (Evo.jointSpace L I N p).starProjection Φ =
      (Evo.jointSpace L I N p).starProjection ((energySpace L I N p.1).starProjection Φ) := fun Φ => by
    conv_lhs => rw [← hcomp]
    rfl
  rw [h1, proj_funcH hb, map_smul, ← h1]

/-- The energy tail. -/
theorem energy_tail {R : ℝ} (hR : 0 < R) (Ψ : H (L := L) N) :
    jointLaw I Ψ {q | R < q.1} ≤ ‖funcH I (fun e => ((min 1 (e / R) : ℝ) : ℂ)) Ψ‖ₑ ^ 2 := by
  have hb : ∀ e ≥ (0 : ℝ), ‖((min 1 (e / R) : ℝ) : ℂ)‖ ≤ 1 := fun e he => by
    have he' : (0 : ℝ) ≤ e := he
    rw [Complex.norm_real, Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
    exact min_le_left _ _
  have hS : MeasurableSet {q : ℝ × Mom | R < q.1} := measurableSet_lt measurable_const measurable_fst
  refine le_trans ?_ (jointLaw_univ_le (I := I) _)
  refine le_trans ?_ (measure_mono (Set.subset_univ {q : ℝ × Mom | R < q.1}))
  rw [jointLaw_set _ hS, jointLaw_set _ hS]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : R < (p.1 : ℝ)
  · have h1 : min 1 ((p.1 : ℝ) / R) = 1 := min_eq_left ((one_le_div hR).2 hp.le)
    rw [joint_funcH hb, h1, Complex.ofReal_one, one_smul]
  · rw [Set.indicator_of_notMem (by exact hp)]
    simp

/-- The momentum tail of a vector whose translations are differentiable against the joint
eigenspaces. -/
theorem momentum_tail {Φ v : H (L := L) N} {b : Fin 3} {R : ℝ} (hR : 0 < R)
    (h : ∀ p : NNReal × (Fin 3 → ℤ), ∀ ψ ∈ Evo.jointSpace L I N p,
      (momentum L p.2 b : ℂ) * ⟪ψ, Φ⟫_ℂ = ⟪ψ, v⟫_ℂ) :
    jointLaw I Φ {q | R < |q.2 b|} ≤ ENNReal.ofReal ((R ^ 2)⁻¹) * ‖v‖ₑ ^ 2 := by
  have hS : MeasurableSet {q : ℝ × Mom | R < |q.2 b|} := measurableSet_lt measurable_const
    ((measurable_pi_apply b).comp measurable_snd).abs
  have key : ∀ p : NNReal × (Fin 3 → ℤ), (Evo.jointSpace L I N p).starProjection v =
      (momentum L p.2 b : ℂ) • (Evo.jointSpace L I N p).starProjection Φ := fun p => by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := Evo.jointSpace L I N p)
      (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)) fun ψ hψ => ?_
    have h1 : ⟪ψ, (Evo.jointSpace L I N p).starProjection Φ⟫_ℂ = ⟪ψ, Φ⟫_ℂ := by
      rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hψ]
    rw [← inner_conj_symm, inner_sub_right, inner_smul_right, h1, h p ψ hψ, sub_self, map_zero]
  refine le_trans ?_ (mul_le_mul_right ((measure_mono (Set.subset_univ {q : ℝ × Mom | R < |q.2 b|})).trans
    (jointLaw_univ_le (I := I) v)) _)
  rw [jointLaw_set _ hS, jointLaw_set _ hS, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : R < |momentum L p.2 b|
  · have h1 : ∀ v : H (L := L) N, ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := fun v => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [Set.indicator_of_mem (by exact hp), Pi.one_apply, mul_one, mul_one, key, h1, h1,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, le_inv_mul_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hp.le 2) (sq_nonneg _)
  · rw [Set.indicator_of_notMem (by exact hp)]
    simp

/-- The derivative of the translations on `W(w) Ω`. -/
theorem momentum_weyl {Ω : H (L := L) N} (hinv : ∀ y : Torus L, translate y Ω = Ω) (D : ℝ)
    {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (b : Fin 3) (p : NNReal × (Fin 3 → ℤ)) {ψ : H (L := L) N}
    (hψ : ψ ∈ Evo.jointSpace L I N p) :
    (momentum L p.2 b : ℂ) * ⟪ψ, weyl D w Ω⟫_ℂ = ⟪ψ, fieldOp D (partialD b w) (weyl D w Ω)⟫_ℂ := by
  set e : Fin 3 → ℝ := Pi.single b 1 with he
  set κ : ℝ := momentum L p.2 b with hκ
  have hk : ∀ t : ℝ, ∑ a, momentum L p.2 a * (t • e) a = κ * t := fun t => by
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [he, ha]) (by simp)]
    simp [he, hκ]
  -- translation in the joint eigenspace
  have h1 : ∀ t : ℝ, ⟪ψ, translate (toTorus (t • e)) (weyl D w Ω)⟫_ℂ =
      Complex.exp ((κ * t : ℝ) * Complex.I) * ⟪ψ, weyl D w Ω⟫_ℂ := fun t => by
    have h2 := Evo.mem_momentumSpace.1 hψ.2 (-(t • e))
    have h3 : (toTorus (-(t • e)) : Torus L) = -toTorus (t • e) := by
      funext a; simp [toTorus]
    have h4 : ∑ a, momentum L p.2 a * (-(t • e)) a = -(κ * t) := by
      rw [← hk t, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp
    rw [h3, h4] at h2
    rw [← Evo.inner_translate, h2, inner_smul_left, ← Complex.exp_conj]
    congr 2
    simp
  have hd1 : HasDerivAt (fun t : ℝ => ⟪ψ, translate (toTorus (t • e)) (weyl D w Ω)⟫_ℂ)
      ((κ * Complex.I) * ⟪ψ, weyl D w Ω⟫_ℂ) 0 := by
    simp_rw [h1]
    have h2 : HasDerivAt (fun t : ℝ => ((κ * t : ℝ) : ℂ) * Complex.I) (κ * Complex.I) 0 := by
      have h3 := (((hasDerivAt_id (0 : ℝ)).const_mul κ).ofReal_comp).mul_const Complex.I
      simpa using h3
    have h4 := h2.cexp.mul_const ⟪ψ, weyl D w Ω⟫_ℂ
    simpa using h4
  -- the same as an integral over the configurations
  set μN := Measure.pi fun _ : Fin N => (volume : Measure (Torus L)) with hμ
  set G : ℝ → Config L N → ℂ := fun t x =>
    Complex.exp (field D w (x + fun _ => toTorus (t • e)) * Complex.I) * (Ω x * conj (ψ x)) with hG
  set G' : ℝ → Config L N → ℂ := fun t x => (field D (partialD b w) (x + fun _ => toTorus (t • e)) *
    Complex.I) * G t x with hG'
  have h2 : ∀ t : ℝ, ⟪ψ, translate (toTorus (t • e)) (weyl D w Ω)⟫_ℂ = ∫ x, G t x ∂μN := fun t => by
    rw [translate_weyl D hw, hinv, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [weyl_coe D (isTest_shift hw (t • e)) Ω] with x hx
    rw [hx, RCLike.inner_apply]
    simp only [hG]
    rw [field_shift]
    ring
  have hderiv : ∀ (x : Config L N) (t : ℝ), HasDerivAt (fun t : ℝ =>
      field D w (x + fun _ => toTorus (t • e))) (field D (partialD b w) (x + fun _ => toTorus (t • e))) t := by
    intro x t
    have h5 : ∀ j : Fin N, HasDerivAt (fun t : ℝ => periodize w ((x + fun _ => toTorus (t • e) : Config L N) j))
        (periodize (partialD b w) ((x + fun _ => toTorus (t • e) : Config L N) j)) t := fun j => by
      obtain ⟨y, hy⟩ := Evo.isOpenQuotientMap_toTorus.surjective (x j)
      have h6 := hasDerivAt_periodize (L := L) hw (y + t • e) b
      have h7 : ∀ r : ℝ, (x + fun _ => toTorus (r • e) : Config L N) j = toTorus (y + r • e) := fun r => by
        rw [Pi.add_apply, ← hy]; funext a; simp [toTorus]
      rw [h7]
      rw [← sub_self t] at h6
      refine (HasDerivAt.comp_sub_const t t h6).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      change periodize w _ = periodize w _
      rw [h7]
      congr 2
      rw [add_assoc, ← he, ← add_smul, add_sub_cancel]
    have h8 : ∫ y, partialD b w y = 0 := by
      have h9 := Drag.fourier_zero (partialD b w)
      rw [fourier_partialD hw] at h9
      simpa using h9.symm
    have h10 := ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h5 j).sub_const
      (D * ∫ y, w y)).const_mul ((√D)⁻¹)
    refine h10.congr_deriv ?_
    rw [field, h8, mul_zero, sub_zero]
  have hcf : ∀ {u : (Fin 3 → ℝ) → ℝ}, IsTest u → ∀ t : ℝ, Continuous fun x : Config L N =>
      field D u (x + fun _ => toTorus (t • e)) := fun hu t =>
    (Evo.continuous_field D hu).comp (by fun_prop)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Evo.continuous_field (L := L) (N := N) D (isTest_partialD b hw)).continuousOn
  have hprod : Integrable (fun x => Ω x * conj (ψ x)) μN := by
    refine (L2.integrable_inner (𝕜 := ℂ) ψ Ω).congr (Eventually.of_forall fun x => ?_)
    exact RCLike.inner_apply _ _
  have hGm : ∀ t, AEStronglyMeasurable (G t) μN := fun t =>
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hcf hw t)).mul
      continuous_const)).aestronglyMeasurable).mul hprod.aestronglyMeasurable
  have hd2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μN) (F := G) (F' := G')
    (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun x => C * ‖Ω x * conj (ψ x)‖) Filter.univ_mem
    (Eventually.of_forall hGm)
    (hprod.norm.mono' (hGm 0) (Eventually.of_forall fun x => by
      simp only [hG]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]))
    (((Complex.continuous_ofReal.comp (hcf (isTest_partialD b hw) 0)).mul
      continuous_const).aestronglyMeasurable.mul (hGm 0))
    (Eventually.of_forall fun x t _ => by
      simp only [hG', hG]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_I,
        mul_one, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hC _ trivial) (norm_nonneg _))
    (hprod.norm.const_mul C)
    (Eventually.of_forall fun x t _ => by
      have h5 := (((hderiv x t).ofReal_comp.mul_const Complex.I).cexp).mul_const (Ω x * conj (ψ x))
      refine h5.congr_deriv ?_
      simp only [hG', hG]
      ring)).2
  simp_rw [h2] at hd1
  have h11 := hd1.unique hd2
  have h12 : ∫ x, G' 0 x ∂μN = Complex.I * ⟪ψ, fieldOp D (partialD b w) (weyl D w Ω)⟫_ℂ := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [fieldOp_coe D (isTest_partialD b hw) (weyl D w Ω), weyl_coe D hw Ω] with x a1 a2
    have h13 : (x + fun _ => toTorus ((0 : ℝ) • e) : Config L N) = x := by
      funext j a; simp [toTorus]
    rw [a1, a2, RCLike.inner_apply]
    simp only [hG', hG, h13]
    ring
  rw [h12] at h11
  have h14 : Complex.I * ((κ : ℂ) * ⟪ψ, weyl D w Ω⟫_ℂ) =
      Complex.I * ⟪ψ, fieldOp D (partialD b w) (weyl D w Ω)⟫_ℂ := by rw [← h11]; ring
  exact mul_left_cancel₀ Complex.I_ne_zero h14

end Fixed

/-! ### Along the limit -/

variable {I : Interaction} {a : ℝ}

theorem energy_small (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a) (hc : CurrentLaw I a)
    {F : ∀ x : GasPoint, H (L := x.K) x.N} {g : FockSpace} (hb : ∀ m, IsBosonic dbar (g m))
    (hF : SL I a F g) {δ : ℝ} (hδ : 0 < δ) : ∃ R > 0, ∀ᶠ x in posLimit I a,
      ‖funcH x.J (fun e => ((min 1 (e / R) : ℝ) : ℂ)) (F x)‖ < δ := by
  obtain ⟨n, c, w, hw, h1⟩ := weyl_approx hb (by positivity : 0 < δ / 4)
  set t : FockSpace := ∑ j, c j • tvec 1 (w j) with ht
  set R : ℝ := 4 * (‖t‖ + 1) / δ with hR
  have hR0 : 0 < R := by positivity
  have hbd : ∀ e ≥ (0 : ℝ), ‖((min 1 (e / R) : ℝ) : ℂ)‖ ≤ 1 := fun e he => by
    have he' : (0 : ℝ) ≤ e := he
    rw [Complex.norm_real, Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
    exact min_le_left _ _
  have hcont : ContinuousOn (fun e : ℝ => ((min 1 (e / R) : ℝ) : ℂ)) (Set.Ici 0) :=
    Continuous.continuousOn (by fun_prop)
  have hm := isMul_func hcont hbd
  have hprod : ∀ e ≥ (0 : ℝ), ‖((min 1 (e / R) : ℝ) : ℂ) * resFun 1 e‖ ≤ R⁻¹ := fun e he => by
    have he' : (0 : ℝ) ≤ e := he
    rw [norm_mul, resFun, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_min zero_le_one (by positivity)), Real.norm_of_nonneg (by positivity)]
    calc min 1 (e / R) * (1 + e)⁻¹ ≤ e / R * (1 + e)⁻¹ := by gcongr; exact min_le_right _ _
      _ = R⁻¹ * (e / (1 + e)) := by field_simp
      _ ≤ R⁻¹ * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = R⁻¹ := mul_one _
  have hm2 := isMul_func (hcont.mul (resFun_cont one_pos)) hprod
  have hk := (keeps_bounded hs (keeps_res hI hg hs hc) hcont hbd).lim F g hF
  have hsmall : ‖fop (fun e : ℝ => ((min 1 (e / R) : ℝ) : ℂ)) g‖ < δ := by
    have e1 : fop (fun e : ℝ => ((min 1 (e / R) : ℝ) : ℂ)) g =
        fop (fun e : ℝ => ((min 1 (e / R) : ℝ) : ℂ)) (g - sumVec c w) +
          fop (fun e : ℝ => ((min 1 (e / R) : ℝ) : ℂ) * resFun 1 e) t := by
      rw [← fop_fop hm (isMul_res one_pos) hm2, ht, fop_res_sum one_pos c hw, fop_sub hm,
        sub_add_cancel]
    rw [e1]
    refine (norm_add_le _ _).trans_lt ((add_le_add (norm_fop_le hm _) (norm_fop_le hm2 _)).trans_lt ?_)
    have b3 : R⁻¹ * ‖t‖ ≤ δ / 4 := by
      rw [hR, inv_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg t]
    linarith
  exact ⟨R, hR0, (hk.norm_lim hs).eventually (gt_mem_nhds hsmall)⟩

theorem tight_aux (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a) (hc : CurrentLaw I a)
    {F : ∀ x : GasPoint, H (L := x.K) x.N} {g : FockSpace} (hb : ∀ m, IsBosonic dbar (g m))
    (hF : SL I a F g) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ x in posLimit I a, jointLaw x.J (F x) {q | R < ‖q‖} ≤ ENNReal.ofReal ε := by
  set δ : ℝ := min 1 (ε / 16) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ2 : δ ^ 2 ≤ ε / 16 := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ ≤ ε / 16 := min_le_right _ _
    nlinarith
  obtain ⟨R₁, hR₁, he⟩ := energy_small hI hg hs hc hb hF hδ0
  obtain ⟨n, c, w, hw, -, hFw⟩ := hF δ hδ0
  -- the derivative of the translations on the Weyl sum
  set B : ℝ := ∑ b, ∑ j, ‖c j‖ * (‖oneParticle (partialD b (w j))‖ ^ 2 + 2) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  set R₂ : ℝ := (B + 1) / δ with hR₂
  have hR₂0 : 0 < R₂ := by positivity
  have hfield : ∀ᶠ x in posLimit I a, ∀ b j,
      ‖fieldOp x.D (partialD b (w j)) x.Ω‖ ≤ ‖oneParticle (partialD b (w j))‖ ^ 2 + 2 := by
    refine eventually_all.2 fun b => eventually_all.2 fun j => ?_
    filter_upwards [((square_limit hs (isTest_partialD b (hw j))).mono_left (posLimit_le I a)).eventually
      (gt_mem_nhds (lt_add_one _))] with x hx
    nlinarith [sq_nonneg (‖fieldOp x.D (partialD b (w j)) x.Ω‖ - 1)]
  refine ⟨max R₁ R₂, ?_⟩
  filter_upwards [he, hFw, hfield, (eventually_regular hI).filter_mono (posLimit_le I a),
    eventually_positive I a] with x x1 x2 x3 hreg hpos
  have hinv : ∀ y : Torus x.K, translate y x.Ω = x.Ω := translate_ground hreg hpos.1
  have hsub : {q : ℝ × Mom | max R₁ R₂ < ‖q‖} ⊆ {q | R₁ < q.1} ∪ ({q | R₁ < -q.1} ∪
      ⋃ b : Fin 3, {q | R₂ < |q.2 b|}) := fun q hq => by
    have hq' : max R₁ R₂ < ‖q‖ := hq
    rw [Prod.norm_def, lt_max_iff] at hq'
    rcases hq' with h1 | h1
    · rw [Real.norm_eq_abs, lt_abs] at h1
      rcases h1 with h1 | h1
      · exact Or.inl ((le_max_left _ _).trans_lt h1)
      · exact Or.inr (Or.inl ((le_max_left _ _).trans_lt h1))
    · refine Or.inr (Or.inr ?_)
      by_contra hcon
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
      exact absurd ((pi_norm_le_iff_of_nonneg hR₂0.le).2 hcon) (not_le.2 ((le_max_right _ _).trans_lt h1))
  have hneg : jointLaw x.J (F x) {q | R₁ < -q.1} = 0 := by
    have hS : MeasurableSet {q : ℝ × Mom | R₁ < -q.1} :=
      measurableSet_lt measurable_const measurable_fst.neg
    rw [jointLaw_set _ hS]
    refine ENNReal.tsum_eq_zero.2 fun p => ?_
    have h1 : ¬R₁ < -(p.1 : ℝ) := by
      have := p.1.2
      have h2 : (0 : ℝ) ≤ (p.1 : ℝ) := NNReal.coe_nonneg _
      linarith
    rw [Set.indicator_of_notMem (by exact h1), mul_zero]
  have hsq : ∀ {G : Type} [NormedAddCommGroup G] (u : G), ‖u‖ < δ → ‖u‖ₑ ^ 2 ≤ ENNReal.ofReal (ε / 16) :=
    fun u hu => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hu.le 2).trans hδ2)
  have h1 : jointLaw x.J (F x) {q | R₁ < q.1} ≤ ENNReal.ofReal (ε / 16) :=
    (energy_tail hR₁ (F x)).trans (hsq _ x1)
  have h2 : ∀ b, jointLaw x.J (F x) {q | R₂ < |q.2 b|} ≤ ENNReal.ofReal (4 * (ε / 16)) := fun b => by
    have hS : MeasurableSet {q : ℝ × Mom | R₂ < |q.2 b|} := measurableSet_lt measurable_const
      ((measurable_pi_apply b).comp measurable_snd).abs
    set v : H (L := x.K) x.N := ∑ j, c j • fieldOp x.D (partialD b (w j)) (weyl x.D (w j) x.Ω) with hv
    have h3 : ‖v‖ ≤ B := by
      refine (norm_sum_le _ _).trans ?_
      have h4 : ∀ j, ‖c j • fieldOp x.D (partialD b (w j)) (weyl x.D (w j) x.Ω)‖ ≤
          ‖c j‖ * (‖oneParticle (partialD b (w j))‖ ^ 2 + 2) := fun j => by
        have h5 : fieldOp x.D (partialD b (w j)) (weyl x.D (w j) x.Ω) =
            weyl x.D (w j) (fieldOp x.D (partialD b (w j)) x.Ω) := by
          ext1
          filter_upwards [fieldOp_coe x.D (isTest_partialD b (hw j)) (weyl x.D (w j) x.Ω),
            weyl_coe x.D (hw j) x.Ω, weyl_coe x.D (hw j) (fieldOp x.D (partialD b (w j)) x.Ω),
            fieldOp_coe x.D (isTest_partialD b (hw j)) x.Ω] with y a1 a2 a3 a4
          rw [a1, a2, a3, a4]; ring
        rw [norm_smul, h5, norm_weyl x.D (hw j)]
        exact mul_le_mul_of_nonneg_left (x3 b j) (norm_nonneg _)
      refine (Finset.sum_le_sum fun j _ => h4 j).trans ?_
      exact Finset.single_le_sum (f := fun b => ∑ j, ‖c j‖ * (‖oneParticle (partialD b (w j))‖ ^ 2 + 2))
        (fun b _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ b)
    have h6 : jointLaw x.J (weylSum x.D c w x.Ω) {q | R₂ < |q.2 b|} ≤ ENNReal.ofReal (ε / 16) := by
      refine (momentum_tail hR₂0 (v := v) fun p ψ hψ => ?_).trans ?_
      · rw [weylSum, hv, inner_sum, inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_right, inner_smul_right, ← momentum_weyl hinv x.D (hw j) b p hψ]
        ring
      · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hδ2)
        rw [hR₂, div_pow, inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (norm_nonneg _) (h3.trans (by linarith)) 2
    have h7 := jointLaw_add_le (I := x.J) (weylSum x.D c w x.Ω) (F x - weylSum x.D c w x.Ω) hS
    rw [add_sub_cancel] at h7
    refine h7.trans ((add_le_add (mul_le_mul_right h6 2) (mul_le_mul_right (hsq _ x2) 2)).trans ?_)
    have h8 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h8, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1
    ((measure_union_le _ _).trans (add_le_add hneg.le ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum h2))))).trans ?_))
  rw [zero_add, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h9 : ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  rw [h9, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end LandauDrag.Part1Proof
