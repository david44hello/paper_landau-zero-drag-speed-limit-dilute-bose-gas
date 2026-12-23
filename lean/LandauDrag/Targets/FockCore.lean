-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.FockMul
public import LandauDrag.Targets.StrongRules
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

/-!
# The generator on exponential vectors, and the core

The free Hamiltonian on the exponential vector of a test, the isometry of the field exponentials,
and the density of `(r + H_G)` applied to the span of the exponential vectors. The density uses
convolutions: the transform of a convolution of two tests is the product of the transforms, and the
second factor removes the growth of the energy.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.StrongProof

open StaticProof CurrentProof

/-! ### The energy vector -/

theorem energy_coe {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    (energyVector f : Mom → ℂ) =ᵐ[dbar] fun k => (disp k : ℂ) * oneParticle f k := by
  have h0 : (energyVector f : Mom → ℂ) =ᵐ[dbar] _ := FreeTensor.toL2_coe (memLp_energy hf)
  filter_upwards [h0, oneParticle_coe hf] with k h1 h2
  rw [h1, h2]
  push_cast
  ring

theorem inner_energy {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ⟪oneParticle f, energyVector f⟫_ℂ = (gradSq f : ℂ) := by
  have h := (energy_sum_rule hf).2
  rw [gradSq, ← h, ← integral_complex_ofReal, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [energy_coe hf, oneParticle_coe hf] with k h1 h2
  have h3 : (√(struct k) : ℂ) * (√(struct k) : ℂ) = (struct k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (FreeFourier.struct_nonneg k)]
  have h4 : fourier f k * conj (fourier f k) = ((‖fourier f k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  push_cast at h4 ⊢
  rw [← h3, ← h4]
  ring

theorem coe_I_smul {u v : Lp ℂ 2 dbar} (h : (v : Mom → ℂ) =ᵐ[dbar] fun k => (disp k : ℂ) * u k)
    (c : ℂ) : ((c • v : Lp ℂ 2 dbar) : Mom → ℂ) =ᵐ[dbar] fun k => (disp k : ℂ) * (c • u) k := by
  filter_upwards [h, Lp.coeFn_smul c v, Lp.coeFn_smul c u] with k h1 h2 h3
  rw [h2, h3, Pi.smul_apply, Pi.smul_apply, h1, smul_eq_mul, smul_eq_mul]
  ring

/-- The vector `(r + H_G) W_G(f) Ω_G`. -/
def tvec (r : ℝ) (f : (Fin 3 → ℝ) → ℝ) : FockSpace :=
  (r : ℂ) • fvec (Complex.I • oneParticle f) +
    dvec (Complex.I • oneParticle f) (Complex.I • energyVector f)

theorem tvec_coe {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (r : ℝ) (m : ℕ) :
    (tvec r f m : (Fin m → Mom) → ℂ) =ᵐ[Measure.pi fun _ : Fin m => dbar]
      fun k => ((r : ℂ) + (total k : ℂ)) * coherentState (Complex.I • oneParticle f) m k :=
  affine_coherent_coe (coe_I_smul (energy_coe hf) Complex.I) r m

theorem freeFunc_tvec {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (r : ℝ) :
    freeFunc (fun e => (r : ℂ) + e) (freeWeyl (oneParticle f) vacuum) = (tvec r f : FockFamily) := by
  rw [freeWeyl_vacuum]
  exact affine_coherent (coe_I_smul (energy_coe hf) Complex.I) r

theorem isBosonic_tvec (r : ℝ) (f : (Fin 3 → ℝ) → ℝ) (m : ℕ) : IsBosonic dbar (tvec r f m) := by
  have h1 := isBosonic_coherent (Complex.I • oneParticle f) m
  have h2 := isBosonic_dfam (Complex.I • oneParticle f) (Complex.I • energyVector f) m
  intro σ
  change relabel dbar m σ ((r : ℂ) • coherentState _ m + dfam _ _ m) =
    (r : ℂ) • coherentState _ m + dfam _ _ m
  rw [map_add, map_smul, h1 σ, h2 σ]

theorem dvec_smul (z y : Lp ℂ 2 dbar) (c : ℂ) : dvec z (c • y) = c • dvec z y := by
  refine lp.ext (funext fun m => ?_)
  rw [lp.coeFn_smul]
  change dfam z (c • y) m = c • dfam z y m
  cases m with
  | zero => rw [dfam_zero, dfam_zero, smul_zero]
  | succ m => rw [dfam_succ, dfam_succ, FreeCoherent.cre_smul_left]

/-! ### Display (4.1) -/

theorem generator_norm {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) :
    ‖tvec 0 f - (Complex.I • sumVec c (fun j => f + w j) +
      (gradSq f : ℂ) • fvec (Complex.I • oneParticle f))‖ = ‖xvec (energyVector f) - sumVec c w‖ := by
  set u := oneParticle f with hu
  set v := energyVector f with hv
  set b : ℂ := (gradSq f : ℂ) with hb
  have huv : ⟪u, v⟫_ℂ = b := inner_energy hf
  have hvu : ⟪v, u⟫_ℂ = b := by rw [← inner_conj_symm, huv, hb, Complex.conj_ofReal]
  set v0 : FockSpace := dvec (Complex.I • u) v + (Complex.I * b) • fvec (Complex.I • u) with hv0
  have e1 : tvec 0 f - (Complex.I • sumVec c (fun j => f + w j) + b • fvec (Complex.I • u)) =
      Complex.I • (v0 - sumVec c fun j => f + w j) := by
    rw [tvec, dvec_smul, hv0, smul_sub, smul_add, smul_smul, ← mul_assoc, Complex.I_mul_I,
      Complex.ofReal_zero, zero_smul, zero_add, neg_one_mul, neg_smul]
    abel
  rw [e1, norm_smul, Complex.norm_I, one_mul]
  have hself : ⟪fvec (Complex.I • u), fvec (Complex.I • u)⟫_ℂ = 1 := by
    rw [← ofReal_norm_sq, norm_fvec, Complex.ofReal_one]
  have g1 : ⟪v0, v0⟫_ℂ = ⟪xvec v, xvec v⟫_ℂ := by
    have h1 : ⟪fvec (Complex.I • u), dvec (Complex.I • u) v⟫_ℂ = -Complex.I * b := by
      rw [inner_fvec_dvec, hself, mul_one, inner_smul_left, huv, Complex.conj_I]
    have h2 : ⟪dvec (Complex.I • u) v, fvec (Complex.I • u)⟫_ℂ = Complex.I * b := by
      rw [← inner_conj_symm, h1, map_mul, map_neg, Complex.conj_I, hb, Complex.conj_ofReal, neg_neg]
    have h3 : conj b = b := Complex.conj_ofReal _
    rw [hv0, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, h1, h2, hself, inner_dvec_self, inner_smul_left,
      inner_smul_right, huv, hvu, inner_xvec, map_mul, Complex.conj_I, h3]
    ring
  have g2 : ∀ j, ⟪shiftVec u (Complex.I • oneParticle (w j)), v0⟫_ℂ =
      ⟪fvec (Complex.I • oneParticle (w j)), xvec v⟫_ℂ := fun j => by
    set p := Complex.I • oneParticle (w j) with hp
    have h1 : shiftVec u p = fvec (p + Complex.I • u) := by
      rw [shiftVec, hp, hu, re_inner_test hf (hw j)]; simp
    have h2 : ⟪fvec (p + Complex.I • u), fvec (Complex.I • u)⟫_ℂ =
        ((Real.exp (-(‖p‖ ^ 2 / 2)) : ℝ) : ℂ) := by
      have h3 : shiftVec u 0 = fvec (Complex.I • u) := by
        rw [shiftVec, inner_zero_right, zero_add]; simp
      rw [← h1, ← h3, inner_shiftVec, inner_fvec, inner_zero_right, norm_zero, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have h4 : ⟪Complex.I • u, v⟫_ℂ = -Complex.I * b := by
      rw [inner_smul_left, huv, Complex.conj_I]
    rw [h1, hv0, inner_add_right, inner_smul_right, inner_fvec_dvec, h2, inner_fvec_xvec,
      inner_add_left, h4]
    ring
  have key := norm_of_gram (ι := Unit ⊕ Fin n) (Sum.elim (fun _ => 1) fun j => -c j)
    (v := Sum.elim (fun _ => v0) fun j => shiftVec u (Complex.I • oneParticle (w j)))
    (v' := Sum.elim (fun _ => xvec v) fun j => fvec (Complex.I • oneParticle (w j)))
    (by
      rintro (i | i) (j | j)
      · exact g1
      · change ⟪v0, shiftVec u (Complex.I • oneParticle (w j))⟫_ℂ =
          ⟪xvec v, fvec (Complex.I • oneParticle (w j))⟫_ℂ
        rw [← inner_conj_symm, g2 j, inner_conj_symm]
      · exact g2 i
      · exact inner_shiftVec _ _ _)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib,
    Finset.univ_unique, Finset.sum_singleton, one_smul, ← sub_eq_add_neg] at key
  rw [sumVec_shift hf c hw, sumVec]
  exact key

/-! ### Convolution of tests -/

/-- The convolution of two tests. -/
def conv (f g : (Fin 3 → ℝ) → ℝ) : (Fin 3 → ℝ) → ℝ :=
  convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume

theorem isTest_conv {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) : IsTest (conv f g) :=
  ⟨hg.2.contDiff_convolution_right _ hf.1.continuous.locallyIntegrable hg.1,
    hf.2.convolution _ hg.2⟩

theorem phase_add (k : Mom) (x y : Fin 3 → ℝ) :
    Drag.phase k (x + y) = Drag.phase k x * Drag.phase k y := by
  rw [Drag.phase, Drag.phase, Drag.phase, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

theorem fourier_conv {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) (k : Mom) :
    fourier (conv f g) k = fourier f k * fourier g k := by
  have h := integral_convolution (L := ContinuousLinearMap.mul ℝ ℂ) (μ := volume) (ν := volume)
    (Drag.integrable_phase_mul hf.1.continuous hf.2 k)
    (Drag.integrable_phase_mul hg.1.continuous hg.2 k)
  rw [ContinuousLinearMap.mul_apply'] at h
  rw [Drag.fourier_eq, Drag.fourier_eq f, Drag.fourier_eq g, ← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [conv, convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h1 : Drag.phase k x = Drag.phase k y * Drag.phase k (x - y) := by
    rw [← phase_add, add_sub_cancel]
  simp only
  rw [h1]
  push_cast
  ring

theorem oneParticle_conv {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) :
    (oneParticle (conv f g) : Mom → ℂ) =ᵐ[dbar] fun k => fourier g k * oneParticle f k := by
  filter_upwards [oneParticle_coe (isTest_conv hf hg), oneParticle_coe hf] with k h1 h2
  rw [h1, h2, fourier_conv hf hg]
  ring

/-! ### The core -/

/-- The function `(r + E(k₁) + … + E(k_m)) ∏ u_f(k_j)`. -/
def pvec (r : ℝ) (f : (Fin 3 → ℝ) → ℝ) (m : ℕ) : HN dbar m :=
  (r : ℂ) • FreeTensor.pow dbar (oneParticle f) m +
    FreeTensor.dpow dbar (oneParticle f) (energyVector f) m

theorem pvec_coe {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (r : ℝ) (m : ℕ) :
    (pvec r f m : (Fin m → Mom) → ℂ) =ᵐ[Measure.pi fun _ : Fin m => dbar]
      fun k => ((r : ℂ) + (total k : ℂ)) * ∏ j, oneParticle f (k j) := by
  filter_upwards [Lp.coeFn_add ((r : ℂ) • FreeTensor.pow dbar (oneParticle f) m)
      (FreeTensor.dpow dbar (oneParticle f) (energyVector f) m),
    Lp.coeFn_smul (r : ℂ) (FreeTensor.pow dbar (oneParticle f) m),
    FreeTensor.pow_coe dbar (oneParticle f) m, dpow_coe (energy_coe hf) m] with k h1 h2 h3 h4
  rw [pvec, h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  ring

/-- The sectors of `(r + H_G) W_G(t f) Ω_G` are powers of `t`. -/
theorem tvec_scale {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (r t : ℝ) (m : ℕ) :
    tvec r (t • f) m = (((Real.exp (-‖Complex.I • oneParticle (t • f)‖ ^ 2 / 2) : ℝ) : ℂ) *
      ((Complex.I * t) ^ m * (((√(m.factorial))⁻¹ : ℝ) : ℂ))) • pvec r f m := by
  ext1
  have hu : ∀ᵐ k ∂(Measure.pi fun _ : Fin m => dbar), ∀ j : Fin m,
      (Complex.I • oneParticle (t • f)) (k j) = (Complex.I * t) * oneParticle f (k j) := by
    have h1 : ∀ᵐ k ∂dbar, (Complex.I • oneParticle (t • f)) k = (Complex.I * t) * oneParticle f k := by
      rw [oneParticle_smul hf, smul_smul]
      filter_upwards [Lp.coeFn_smul (Complex.I * (t : ℂ)) (oneParticle f)] with k hk
      rw [hk, Pi.smul_apply, smul_eq_mul]
    exact ae_all_iff.2 fun j =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => dbar) j).ae h1
  have hc : (coherentState (Complex.I • oneParticle (t • f)) m : (Fin m → Mom) → ℂ)
      =ᵐ[Measure.pi fun _ : Fin m => dbar] fun k =>
        ((Real.exp (-‖Complex.I • oneParticle (t • f)‖ ^ 2 / 2) : ℝ) : ℂ) *
          (((√(m.factorial))⁻¹ : ℝ) : ℂ) * ∏ j, (Complex.I • oneParticle (t • f)) (k j) := by
    rw [FreeCoherent.coherentState_apply, FreeTensor.expo, smul_smul]
    filter_upwards [Lp.coeFn_smul (((Real.exp (-‖Complex.I • oneParticle (t • f)‖ ^ 2 / 2) : ℝ) : ℂ) *
        (((√(m.factorial))⁻¹ : ℝ) : ℂ)) (FreeTensor.pow dbar (Complex.I • oneParticle (t • f)) m),
      FreeTensor.pow_coe dbar (Complex.I • oneParticle (t • f)) m] with k h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [tvec_coe (isTest_smul t hf) r m, hc, hu, pvec_coe hf r m,
    Lp.coeFn_smul (((Real.exp (-‖Complex.I • oneParticle (t • f)‖ ^ 2 / 2) : ℝ) : ℂ) *
      ((Complex.I * t) ^ m * (((√(m.factorial))⁻¹ : ℝ) : ℂ))) (pvec r f m)] with k h1 h2 h3 h4 h5
  rw [h1, h2, h5, Pi.smul_apply, h4, Finset.prod_congr rfl fun j _ => h3 j,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem inner_pvec_eq_zero {r : ℝ} {Y : FockSpace}
    (h : ∀ f, IsTest f → ⟪tvec r f, Y⟫_ℂ = 0) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (m : ℕ) :
    ⟪pvec r f m, Y m⟫_ℂ = 0 := by
  set a : ℕ → ℂ := fun m => (conj Complex.I) ^ m *
    ((((√(m.factorial))⁻¹ : ℝ) : ℂ) * ⟪pvec r f m, Y m⟫_ℂ) with ha
  have h1 : ∀ t : ℝ, HasSum (fun n => t ^ n • a n) 0 := fun t => by
    have h2 : HasSum (fun m => ⟪tvec r (t • f) m, Y m⟫_ℂ) 0 := by
      rw [← h _ (isTest_smul t hf)]
      exact lp.hasSum_inner (𝕜 := ℂ) (tvec r (t • f)) Y
    set A : ℝ := Real.exp (-‖Complex.I • oneParticle (t • f)‖ ^ 2 / 2) with hA
    have h3 := h2.mul_left ((A : ℂ)⁻¹)
    rw [mul_zero] at h3
    refine h3.congr_fun fun n => ?_
    have h4 : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    rw [tvec_scale hf, inner_smul_left, map_mul, map_mul, map_pow, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal, ha, Complex.real_smul, ← hA]
    push_cast
    rw [mul_pow]
    field_simp
  have h5 := coeff_eq_zero h1 m
  have h6 : (((√(m.factorial))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')
  have h7 : (conj Complex.I) ^ m ≠ 0 := pow_ne_zero _ (by simp)
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left h7)).resolve_left h6

/-- The multiplier `(r + E(k₁) + … + E(k_m)) ∏ conj ĝ(k_j)` in one sector. -/
def coreMul (r : ℝ) (g : (Fin 3 → ℝ) → ℝ) (m : ℕ) : Multiplier := fun m' k =>
  if m' = m then ((r : ℂ) + (total k : ℂ)) * ∏ j, conj (fourier g (k j)) else 0

theorem fourier_bound {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k, (1 + disp k) * ‖fourier g k‖ ≤ A := by
  obtain ⟨B, hB, h⟩ := Drag.test_decay hg 0
  obtain ⟨B', hB', h'⟩ := Drag.test_decay (isTest_negLaplace hg) 0
  refine ⟨(1 + soundSpeed ^ 2) * √B + √B', by positivity, fun k => ?_⟩
  have b1 : ‖fourier g k‖ ≤ √B := Real.le_sqrt_of_sq_le (by simpa using h k)
  have b2 : eucl k ^ 2 * ‖fourier g k‖ ≤ √B' := by
    have b3 : ‖fourier (negLaplace g) k‖ ≤ √B' := Real.le_sqrt_of_sq_le (by simpa using h' k)
    rwa [fourier_negLaplace hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at b3
  have b4 : disp k ≤ eucl k ^ 2 + soundSpeed ^ 2 := by
    have h2 : eucl k ≤ √(eucl k ^ 2 + soundSpeed ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg soundSpeed])
    calc disp k ≤ √(eucl k ^ 2 + soundSpeed ^ 2) * √(eucl k ^ 2 + soundSpeed ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (by positivity)
  calc (1 + disp k) * ‖fourier g k‖ ≤ (1 + (eucl k ^ 2 + soundSpeed ^ 2)) * ‖fourier g k‖ := by
        gcongr
    _ = (1 + soundSpeed ^ 2) * ‖fourier g k‖ + eucl k ^ 2 * ‖fourier g k‖ := by ring
    _ ≤ _ := by gcongr

theorem one_add_sum_le_prod {ι : Type*} [Fintype ι] {t : ι → ℝ} (h : ∀ j, 0 ≤ t j) :
    1 + ∑ j, t j ≤ ∏ j, (1 + t j) := by
  classical
  have key : ∀ s : Finset ι, 1 + ∑ j ∈ s, t j ≤ ∏ j ∈ s, (1 + t j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have h1 : 0 ≤ ∑ j ∈ s, t j := Finset.sum_nonneg fun j _ => h j
      nlinarith [h i, mul_nonneg (h i) h1, mul_le_mul_of_nonneg_left ih (h i)]
  exact key Finset.univ

theorem isMul_core {r : ℝ} (hr : 0 < r) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (m : ℕ) :
    ∃ C, IsMul (coreMul r g m) C := by
  obtain ⟨A, hA, hb⟩ := fourier_bound hg
  refine ⟨(r + 1) * A ^ m, ⟨fun m' => ?_, fun m' k => ?_⟩⟩
  · unfold coreMul
    split_ifs
    · refine Measurable.mul (measurable_const.add
        (Complex.measurable_ofReal.comp (measurable_total m'))) ?_
      refine Finset.measurable_fun_prod _ fun j _ => ?_
      exact Complex.continuous_conj.measurable.comp
        ((FreeFourier.continuous_fourier hg).measurable.comp (measurable_pi_apply j))
    · exact measurable_const
  · unfold coreMul
    split_ifs with h
    · subst h
      have h0 : ∀ j, 0 ≤ disp (k j) := fun j => FreeFourier.disp_nonneg _
      have h1 : 1 + total k ≤ ∏ j, (1 + disp (k j)) := by
        rw [total]
        exact one_add_sum_le_prod h0
      have h2 : ∏ j, ((1 + disp (k j)) * ‖fourier g (k j)‖) ≤ A ^ m' := by
        calc ∏ j, ((1 + disp (k j)) * ‖fourier g (k j)‖) ≤ ∏ _j : Fin m', A := by
              refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => hb (k j)
              exact mul_nonneg (by linarith [h0 j]) (norm_nonneg _)
          _ = A ^ m' := by simp
      rw [Finset.prod_mul_distrib] at h2
      have h3 : (0 : ℝ) ≤ ∏ j, ‖fourier g (k j)‖ := Finset.prod_nonneg fun j _ => norm_nonneg _
      have h4 := total_nonneg k
      rw [norm_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        norm_prod]
      simp only [Complex.norm_conj]
      calc (r + total k) * ∏ j, ‖fourier g (k j)‖
          ≤ ((r + 1) * (1 + total k)) * ∏ j, ‖fourier g (k j)‖ := by
            refine mul_le_mul_of_nonneg_right ?_ h3
            nlinarith
        _ = (r + 1) * ((1 + total k) * ∏ j, ‖fourier g (k j)‖) := by ring
        _ ≤ (r + 1) * ((∏ j, (1 + disp (k j))) * ∏ j, ‖fourier g (k j)‖) := by gcongr
        _ ≤ _ := by gcongr
    · rw [norm_zero]; positivity

theorem total_tests : (∃ f, IsTest f) ∧
    (∀ u ∈ {u | ∃ f, IsTest f ∧ oneParticle f = u}, ∀ v ∈ {u | ∃ f, IsTest f ∧ oneParticle f = u},
      ∀ t : ℝ, u + (t : ℂ) • v ∈ {u | ∃ f, IsTest f ∧ oneParticle f = u}) ∧
    ∀ Φ : Lp ℂ 2 dbar, (∀ v ∈ {u | ∃ f, IsTest f ∧ oneParticle f = u}, ⟪v, Φ⟫_ℂ = 0) → Φ = 0 := by
  refine ⟨⟨0, isTest_zero⟩, ?_, fun Φ hΦ => FreeFourier.oneParticle_total fun f hf => hΦ _ ⟨f, hf, rfl⟩⟩
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ t
  exact ⟨_, FreeFourier.oneParticle_combination hf hg t⟩

/-- A bosonic vector orthogonal to `(r + H_G) W_G(f) Ω_G` for all tests vanishes where the transform
of a test does not vanish. -/
theorem core_ae {r : ℝ} (hr : 0 < r) {Y : FockSpace} (hb : ∀ m, IsBosonic dbar (Y m))
    (h : ∀ f, IsTest f → ⟪tvec r f, Y⟫_ℂ = 0) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (m : ℕ) :
    ∀ᵐ k ∂(Measure.pi fun _ : Fin m => dbar), (∀ j, fourier g (k j) ≠ 0) → Y m k = 0 := by
  obtain ⟨C, hC⟩ := isMul_core hr hg m
  obtain ⟨⟨f0, hf0⟩, hV, htot⟩ := total_tests
  have hbos : IsBosonic dbar (mulFam (coreMul r g m) Y m) := by
    refine isBosonic_mulFam hC (fun σ k => ?_) (hb m)
    simp only [coreMul, ↓reduceIte]
    rw [total_perm, Equiv.prod_comp σ fun j => conj (fourier g (k j))]
  have hzero : mulFam (coreMul r g m) Y m = 0 := by
    refine FreeTotal.eq_zero_of_pow dbar (V := {u | ∃ f, IsTest f ∧ oneParticle f = u})
      ⟨_, f0, hf0, rfl⟩ hV htot m hbos ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [← inner_pvec_eq_zero h (isTest_conv hf hg) m, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    have hu : ∀ᵐ k ∂(Measure.pi fun _ : Fin m => dbar), ∀ j : Fin m,
        oneParticle (conv f g) (k j) = fourier g (k j) * oneParticle f (k j) :=
      ae_all_iff.2 fun j => (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => dbar) j).ae
        (oneParticle_conv hf hg)
    filter_upwards [hC.coe Y m, FreeTensor.pow_coe dbar (oneParticle f) m,
      pvec_coe (isTest_conv hf hg) r m, hu] with k h1 h2 h3 h4
    rw [h1, h2, h3, Finset.prod_congr rfl fun j _ => h4 j, Finset.prod_mul_distrib,
      RCLike.inner_apply, RCLike.inner_apply]
    simp only [coreMul, ↓reduceIte, map_mul, map_add, Complex.conj_ofReal, map_prod]
    ring
  have h1 := hC.coe Y m
  rw [hzero] at h1
  filter_upwards [h1, Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin m => dbar)] with k h2 h3 h4
  rw [h3, Pi.zero_apply] at h2
  simp only [coreMul, ↓reduceIte] at h2
  refine (mul_eq_zero.1 h2.symm).resolve_left (mul_ne_zero ?_ ?_)
  · rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.2 (by linarith [total_nonneg k])
  · exact Finset.prod_ne_zero_iff.2 fun j _ => (map_ne_zero _).2 (h4 j)

theorem isTest_scale {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) {s : ℝ} (hs : s ≠ 0) :
    IsTest fun x => g (s • x) :=
  ⟨hg.1.comp (contDiff_const_smul s), hg.2.comp_homeomorph (Homeomorph.smulOfNeZero s hs)⟩

theorem fourier_scale (g : (Fin 3 → ℝ) → ℝ) {s : ℝ} (hs : 0 < s) (k : Mom) :
    fourier (fun x => g (s • x)) k = ((s ^ 3)⁻¹ : ℝ) * fourier g (s⁻¹ • k) := by
  have h := Measure.integral_comp_smul volume
    (fun x : Fin 3 → ℝ => Drag.phase (s⁻¹ • k) x * (g x : ℂ)) s
  rw [Module.finrank_fin_fun, abs_of_pos (by positivity)] at h
  rw [Drag.fourier_eq, Drag.fourier_eq, ← Complex.real_smul, ← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : Drag.phase (s⁻¹ • k) (s • x) = Drag.phase k x := by
    rw [Drag.phase, Drag.phase]
    congr 3
    norm_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  simp only [h1]

/-- **The span of the exponential vectors is a core.** -/
theorem core_zero {r : ℝ} (hr : 0 < r) {Y : FockSpace} (hb : ∀ m, IsBosonic dbar (Y m))
    (h : ∀ f, IsTest f → ⟪tvec r f, Y⟫_ℂ = 0) : Y = 0 := by
  let b : ContDiffBump (0 : Fin 3 → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set χ : (Fin 3 → ℝ) → ℝ := b.normed volume with hχ
  have hχt : IsTest χ := ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩
  have h0 : fourier χ 0 = 1 := by
    rw [Drag.fourier_zero, hχ, b.integral_normed, Complex.ofReal_one]
  refine lp.ext (funext fun m => ?_)
  ext1
  have h1 : ∀ᵐ k ∂(Measure.pi fun _ : Fin m => dbar), ∀ n : ℕ,
      (∀ j, fourier (fun x => χ (((n : ℝ) + 1) • x)) (k j) ≠ 0) → Y m k = 0 :=
    ae_all_iff.2 fun n => core_ae hr hb h (isTest_scale hχt (by positivity)) m
  filter_upwards [h1, Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin m => dbar)] with k h2 h3
  change Y m k = (0 : HN dbar m) k
  rw [h3, Pi.zero_apply]
  have h4 : ∀ j, ∀ᶠ n : ℕ in atTop, fourier χ (((n : ℝ) + 1)⁻¹ • k j) ≠ 0 := fun j => by
    have h5 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • k j) atTop (𝓝 0) := by
      have h6 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using h6.smul_const (k j)
    have h7 := ((FreeFourier.continuous_fourier hχt).tendsto 0).comp h5
    rw [h0] at h7
    exact h7.eventually_ne one_ne_zero
  obtain ⟨n, hn⟩ := (eventually_all.2 h4).exists
  refine h2 n fun j => ?_
  rw [fourier_scale χ (by positivity)]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (hn j)

/-! ### Density -/

/-- If no bosonic vector is orthogonal to the bosonic vectors `e f`, then their finite combinations
are dense in the bosonic vectors. -/
theorem approx_of_total {e : ((Fin 3 → ℝ) → ℝ) → FockSpace}
    (he : ∀ f, IsTest f → ∀ m, IsBosonic dbar (e f m))
    (h : ∀ Y : FockSpace, (∀ m, IsBosonic dbar (Y m)) → (∀ f, IsTest f → ⟪e f, Y⟫_ℂ = 0) → Y = 0)
    {Y : FockSpace} (hY : ∀ m, IsBosonic dbar (Y m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ), (∀ j, IsTest (w j)) ∧
      ‖Y - ∑ j, c j • e (w j)‖ < ε := by
  let S : Set FockSpace := {x | ∃ f, IsTest f ∧ e f = x}
  have hmem : Y ∈ (Submodule.span ℂ S).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro Ψ hΨ
    have hsum : Summable fun m => ‖Ψ m‖ ^ 2 := (memℓp_iff _).1 (lp.memℓp Ψ)
    have hΦs : Summable fun m => ‖symmetrize dbar m (Ψ m)‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun m => by positivity) (fun m =>
        pow_le_pow_left₀ (norm_nonneg _) (FreeTensor.norm_symmetrize_le dbar m (Ψ m)) 2) hsum
    let Φ : FockSpace := ⟨fun m => symmetrize dbar m (Ψ m), (memℓp_iff _).2 hΦs⟩
    have hsym : ∀ X : FockSpace, (∀ m, IsBosonic dbar (X m)) → ⟪X, Φ⟫_ℂ = ⟪X, Ψ⟫_ℂ := fun X hX => by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun m => ?_
      change ⟪X m, symmetrize dbar m (Ψ m)⟫_ℂ = _
      rw [← FreeTensor.inner_symmetrize_left, FreeTensor.symmetrize_of_bosonic dbar (hX m)]
    have hzero : Φ = 0 := h Φ (fun m => FreeTensor.isBosonic_symmetrize dbar m (Ψ m)) fun f hf => by
      rw [hsym _ (he f hf)]
      exact (Submodule.mem_orthogonal _ _).1 hΨ _ (Submodule.subset_span ⟨f, hf, rfl⟩)
    rw [← inner_conj_symm, ← hsym Y hY, hzero, inner_zero_right, map_zero]
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.1 hmem ε hε
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 hy
  choose w hw hwg using fun j => (g j).2
  refine ⟨n, c, w, hw, ?_⟩
  rw [dist_eq_norm, ← hg] at hdist
  simpa only [hwg] using hdist

/-- Finite sums of exponential vectors are dense in the bosonic vectors. -/
theorem weyl_approx {Y : FockSpace} (hY : ∀ m, IsBosonic dbar (Y m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ), (∀ j, IsTest (w j)) ∧
      ‖Y - sumVec c w‖ < ε := by
  refine approx_of_total (e := fun f => fvec (Complex.I • oneParticle f))
    (fun f _ m => isBosonic_coherent _ m) (fun Y hY h => ?_) hY hε
  refine lp.ext (eq_zero_of_orthogonal hY ?_ fun f hf => ?_)
  · rw [fockNormSq_coe]; exact ENNReal.ofReal_ne_top
  · rw [freeWeyl_vacuum, ← fvec_coe, fockInner_coe]
    exact h f hf

/-- `(r + H_G)` applied to finite sums of exponential vectors is dense in the bosonic vectors. -/
theorem core_approx {r : ℝ} (hr : 0 < r) {Y : FockSpace} (hY : ∀ m, IsBosonic dbar (Y m)) {ε : ℝ}
    (hε : 0 < ε) : ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ), (∀ j, IsTest (w j)) ∧
      ‖Y - ∑ j, c j • tvec r (w j)‖ < ε :=
  approx_of_total (fun f _ m => isBosonic_tvec r f m) (fun _ hY h => core_zero hr hY h) hY hε

end LandauDrag.StrongProof
