-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.MomentumMass

@[expose] public section

/-!
# Tests with a prescribed Fourier transform

A continuous even function with compact support that vanishes at the origin is a uniform limit of
transforms of real tests of integral zero.
-/

noncomputable section

open MeasureTheory Filter Topology SchwartzMap FourierTransform
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.MomentumProof

open FreeFourier

/-- The Fourier transform of the real part. -/
theorem fourier_re {f : E3 → ℂ} (hf : Integrable f) (ξ : E3) :
    𝓕 (fun x => ((f x).re : ℂ)) ξ = (𝓕 f ξ + conj (𝓕 f (-ξ))) / 2 := by
  have hi : ∀ η : E3, Integrable fun v => Complex.exp ((-2 * Real.pi * inner ℝ v η : ℝ) * Complex.I) • f v :=
    fun η => by
      have hc : Continuous fun v : E3 =>
          Complex.exp ((-2 * Real.pi * inner ℝ v η : ℝ) * Complex.I) := by fun_prop
      refine (hf.norm).mono' (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable)
        (Eventually.of_forall fun v => ?_)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  have h2 : Integrable fun v => conj (Complex.exp ((-2 * Real.pi * inner ℝ v (-ξ) : ℝ) * Complex.I) • f v) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hi (-ξ))
  rw [← integral_add (hi ξ) h2, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    inner_neg_right]
  have h3 : ((f v).re : ℂ) = (f v + conj (f v)) / 2 := by rw [Complex.add_conj]; push_cast; ring
  have h4 : ((-2 * Real.pi * -inner ℝ v ξ : ℝ) : ℂ) * -Complex.I =
      ((-2 * Real.pi * inner ℝ v ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h3, h4]; ring

theorem norm_fourier_sub_le {f g : E3 → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : E3) :
    ‖𝓕 f ξ - 𝓕 g ξ‖ ≤ ∫ v, ‖f v - g v‖ := by
  have hi : ∀ {u : E3 → ℂ}, Integrable u →
      Integrable fun v => Complex.exp ((-2 * Real.pi * inner ℝ v ξ : ℝ) * Complex.I) • u v :=
    fun {u} hu => by
      have hc : Continuous fun v : E3 =>
          Complex.exp ((-2 * Real.pi * inner ℝ v ξ : ℝ) * Complex.I) := by fun_prop
      refine (hu.norm).mono' (hc.aestronglyMeasurable.smul hu.aestronglyMeasurable)
        (Eventually.of_forall fun v => ?_)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h1 : 𝓕 f ξ - 𝓕 g ξ = 𝓕 (fun v => f v - g v) ξ := by
    rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq', ← integral_sub (hi hf) (hi hg)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    exact (smul_sub _ _ _).symm
  rw [h1]
  exact Real.norm_fourier_le_integral_norm _ _

/-- A test from a smooth function with compact support on Euclidean space. -/
theorem isTest_of_euclidean {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    IsTest fun x : Fin 3 → ℝ => g (WithLp.toLp 2 x) :=
  ⟨hg.comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff,
    hc.comp_homeomorph (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph⟩

/-- **Uniform approximation by transforms of real tests**, without the condition on the integral. -/
theorem exists_test_aux {g : Mom → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (heven : ∀ k, g (-k) = g k) {ε : ℝ} (hε : 0 < ε) :
    ∃ h, IsTest h ∧ ∀ k, ‖fourier h k - g k‖ ≤ ε := by
  obtain ⟨G, hG, hGg, hsupp⟩ := hg.exists_contDiff_approx ⊤ (ε := fun _ => ε / 2) continuous_const
    fun _ => half_pos hε
  have hGc : HasCompactSupport G := hc.mono hsupp
  -- the target as a Schwartz function of `ξ = k / 2π`
  set e : E3 ≃L[ℝ] Mom := (EuclideanSpace.equiv (Fin 3) ℝ).trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity))) with he
  have he1 : ∀ k, e (scale k) = k := fun k => by
    change (2 * Real.pi) • (2 * Real.pi)⁻¹ • k = k
    rw [smul_inv_smul₀ (by positivity)]
  have hs1 : ContDiff ℝ ∞ fun ξ : E3 => ((G (e ξ) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hG.comp e.contDiff)
  have hs2 : HasCompactSupport fun ξ : E3 => ((G (e ξ) : ℝ) : ℂ) :=
    (hGc.comp_homeomorph e.toHomeomorph).comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  set S : 𝓢(E3, ℂ) := hs2.toSchwartzMap hs1 with hS
  have hSa : ∀ ξ, S ξ = ((G (e ξ) : ℝ) : ℂ) := fun ξ => rfl
  set f : 𝓢(E3, ℂ) := 𝓕⁻ S with hf
  have hfS : ∀ ξ, 𝓕 (f : E3 → ℂ) ξ = S ξ := fun ξ => by
    rw [← SchwartzMap.fourier_coe, hf, FourierInvPair.fourier_fourierInv_eq]
  have hfi : Integrable (f : E3 → ℂ) := f.integrable
  have hre : MemLp (fun x => (f x).re) 1 (volume : Measure E3) :=
    memLp_one_iff_integrable.2 hfi.re
  obtain ⟨u, hu1, hu2, hu3⟩ := hre.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl (half_pos hε)
  have hui : Integrable u := hu2.continuous.integrable_of_hasCompactSupport hu1
  have ht := isTest_of_euclidean hu2 hu1
  refine ⟨_, ht, fun k => ?_⟩
  have h1 : fourier (fun x : Fin 3 → ℝ => u (WithLp.toLp 2 x)) k =
      𝓕 (fun x : E3 => ((u x : ℝ) : ℂ)) (scale k) := by
    rw [fourier_eq ht, SchwartzMap.fourier_coe]; rfl
  have h2 : ‖𝓕 (fun x : E3 => ((u x : ℝ) : ℂ)) (scale k) -
      𝓕 (fun x : E3 => ((f x).re : ℂ)) (scale k)‖ ≤ ε / 2 := by
    refine (norm_fourier_sub_le hui.ofReal hfi.re.ofReal _).trans ?_
    have h3 : ∀ v, ‖((u v : ℝ) : ℂ) - ((f v).re : ℂ)‖ = ‖((fun x => (f x).re) - u) v‖ := fun v => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Pi.sub_apply, norm_sub_rev]
    refine (le_of_eq (integral_congr_ae (Eventually.of_forall h3))).trans ?_
    have h4 : Integrable ((fun x => (f x).re) - u) volume := hfi.re.sub hui
    rw [integral_norm_eq_lintegral_enorm h4.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (half_pos hε).le ?_
    rwa [eLpNorm_one_eq_lintegral_enorm h4.aestronglyMeasurable] at hu3
  have h5 : 𝓕 (fun x : E3 => ((f x).re : ℂ)) (scale k) = (((G k + G (-k)) / 2 : ℝ) : ℂ) := by
    have h6 : -scale k = scale (-k) := by
      rw [scale, scale, smul_neg]; rfl
    rw [fourier_re hfi, h6, hfS, hfS, hSa, hSa, he1, he1, Complex.conj_ofReal]
    push_cast; ring
  have h7 : ‖(((G k + G (-k)) / 2 : ℝ) : ℂ) - (g k : ℂ)‖ ≤ ε / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have a1 := (hGg k).le
    have a2 := (hGg (-k)).le
    rw [Real.dist_eq] at a1 a2
    rw [heven] at a2
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  rw [h1]
  rw [h5] at h2
  calc ‖𝓕 (fun x : E3 => ((u x : ℝ) : ℂ)) (scale k) - (g k : ℂ)‖
      ≤ ‖𝓕 (fun x : E3 => ((u x : ℝ) : ℂ)) (scale k) - (((G k + G (-k)) / 2 : ℝ) : ℂ)‖ +
        ‖(((G k + G (-k)) / 2 : ℝ) : ℂ) - (g k : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h2 h7
    _ = ε := add_halves ε

/-- **Uniform approximation by transforms of real tests of integral zero.** -/
theorem exists_test {g : Mom → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (heven : ∀ k, g (-k) = g k) (h0 : g 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ h, IsTest h ∧ ∫ x, h x = 0 ∧ ∀ k, ‖fourier h k - g k‖ ≤ ε := by
  obtain ⟨u, hu, hug⟩ := exists_test_aux hg hc heven (half_pos hε)
  let b : ContDiffBump (0 : Fin 3 → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set χ : (Fin 3 → ℝ) → ℝ := b.normed volume with hχ
  have hχt : IsTest χ := ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩
  have hχ1 : ∫ x, χ x = 1 := b.integral_normed
  have hχ0 : ∀ x, 0 ≤ χ x := b.nonneg_normed
  have hui := hu.1.continuous.integrable_of_hasCompactSupport (μ := volume) hu.2
  have hχi := hχt.1.continuous.integrable_of_hasCompactSupport (μ := volume) hχt.2
  set r : ℝ := ∫ x, u x with hr
  have hr1 : |r| ≤ ε / 2 := by
    have h1 := hug 0
    rw [h0, Complex.ofReal_zero, sub_zero, Drag.fourier_zero, Complex.norm_real] at h1
    exact h1
  have hχk : ∀ k, ‖fourier χ k‖ ≤ 1 := fun k => by
    rw [Drag.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← hχ1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [norm_mul, Drag.norm_phase, one_mul, Complex.norm_real, Real.norm_of_nonneg (hχ0 x)]
  refine ⟨fun x => u x - r * χ x, ⟨hu.1.sub (contDiff_const.mul hχt.1),
    hu.2.sub hχt.2.mul_left⟩, ?_, fun k => ?_⟩
  · rw [integral_sub hui (hχi.const_mul r), integral_const_mul, hχ1, mul_one, sub_self]
  · have h2 : fourier (fun x => u x - r * χ x) k = fourier u k - r * fourier χ k := by
      rw [Drag.fourier_eq, Drag.fourier_eq, Drag.fourier_eq, ← integral_const_mul,
        ← integral_sub (Drag.integrable_phase_mul hu.1.continuous hu.2 k)
          ((Drag.integrable_phase_mul hχt.1.continuous hχt.2 k).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      push_cast; ring
    rw [h2, sub_right_comm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖fourier u k - (g k : ℂ)‖ + |r| * ‖fourier χ k‖ ≤ ε / 2 + ε / 2 * 1 :=
          add_le_add (hug k) (mul_le_mul hr1 (hχk k) (norm_nonneg _) (half_pos hε).le)
      _ = ε := by ring

end LandauDrag.MomentumProof
