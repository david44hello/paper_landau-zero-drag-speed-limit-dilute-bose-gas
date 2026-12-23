-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.LinearNumber

@[expose] public section

/-!
# Integrals over the coherent coordinate

The coherent projection `T` preserves inner products. Multiplication by `conj z` is creation in the
orbital, so the moments of `|z|²` are norms of `a*(u)^j F`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.LinearAux

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-! ### Families with finitely many components -/

/-- The components from `K` on vanish. -/
def FS (K : ℕ) (Ψ : Family L) : Prop := ∀ m, K ≤ m → Ψ m = 0

/-- The squared norm of a family as a real number. -/
def nrm (Ψ : Family L) : ℝ := (innerF Ψ Ψ).re

theorem innerF_eq {K : ℕ} {Φ : Family L} (h : FS K Φ) (Ψ : Family L) :
    innerF Φ Ψ = ∑ m ∈ Finset.range K, ⟪Φ m, Ψ m⟫_ℂ :=
  tsum_eq_sum fun m hm => by rw [h m (by simpa using hm), inner_zero_left]

theorem nrm_eq {K : ℕ} {Ψ : Family L} (h : FS K Ψ) :
    nrm Ψ = ∑ m ∈ Finset.range K, ‖Ψ m‖ ^ 2 := by
  rw [nrm, innerF_eq h, Complex.re_sum]
  exact Finset.sum_congr rfl fun m _ => inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem nrm_nonneg (Ψ : Family L) : 0 ≤ nrm Ψ := by
  rw [nrm, innerF]
  by_cases h : Summable fun m => ⟪Ψ m, Ψ m⟫_ℂ
  · rw [Complex.re_tsum h]
    exact tsum_nonneg fun m => inner_self_nonneg (𝕜 := ℂ)
  · rw [tsum_eq_zero_of_not_summable h]; exact le_rfl

theorem normSqF_eq {K : ℕ} {Ψ : Family L} (h : FS K Ψ) : normSqF Ψ = ENNReal.ofReal (nrm Ψ) := by
  rw [nrm_eq h, ENNReal.ofReal_sum_of_nonneg fun m _ => sq_nonneg _, normSqF,
    tsum_eq_sum (s := Finset.range K) fun m hm => by rw [h m (by simpa using hm)]; simp]
  exact Finset.sum_congr rfl fun m _ => enorm_sq_eq_ofReal _

theorem FS.smul {K : ℕ} {Ψ : Family L} (h : FS K Ψ) (c : ℂ) : FS K (c • Ψ) := fun m hm => by
  rw [Pi.smul_apply, h m hm, smul_zero]

theorem FS.sub {K : ℕ} {Φ Ψ : Family L} (h : FS K Φ) (h' : FS K Ψ) : FS K (Φ - Ψ) := fun m hm => by
  rw [Pi.sub_apply, h m hm, h' m hm, sub_zero]

theorem FS.mono {K K' : ℕ} (hK : K ≤ K') {Ψ : Family L} (h : FS K Ψ) : FS K' Ψ := fun m hm =>
  h m (hK.trans hm)

theorem innerF_smul_left (c : ℂ) (Φ Ψ : Family L) : innerF (c • Φ) Ψ = conj c * innerF Φ Ψ := by
  rw [innerF, innerF, ← tsum_mul_left]
  exact tsum_congr fun m => by rw [Pi.smul_apply, inner_smul_left]

theorem innerF_smul_right (c : ℂ) (Φ Ψ : Family L) : innerF Φ (c • Ψ) = c * innerF Φ Ψ := by
  rw [innerF, innerF, ← tsum_mul_left]
  exact tsum_congr fun m => by rw [Pi.smul_apply, inner_smul_right]

theorem nrm_smul (c : ℂ) (Ψ : Family L) : nrm (c • Ψ) = ‖c‖ ^ 2 * nrm Ψ := by
  have h : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [nrm, innerF_smul_left, innerF_smul_right, ← mul_assoc, h, Complex.re_ofReal_mul, nrm]

theorem nrm_sub {K : ℕ} {Φ Ψ : Family L} (h : FS K Φ) (h' : FS K Ψ) :
    nrm (Φ - Ψ) = nrm Φ - 2 * (innerF Φ Ψ).re + nrm Ψ := by
  rw [nrm_eq (h.sub h'), nrm_eq h, nrm_eq h', innerF_eq h, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact norm_sub_sq (𝕜 := ℂ) (Φ m) (Ψ m)

theorem normSqF_smul (c : ℂ) (Ψ : Family L) : normSqF (c • Ψ) = ‖c‖ₑ ^ 2 * normSqF Ψ := by
  rw [normSqF, normSqF, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun m => by rw [Pi.smul_apply, enorm_smul, mul_pow]

theorem normSqF_add_le (Φ Ψ : Family L) :
    normSqF (Φ + Ψ) ≤ 2 * (normSqF Φ + normSqF Ψ) := by
  rw [normSqF, normSqF, normSqF, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  have h2 : ∀ t : ℝ, 2 * ENNReal.ofReal t = ENNReal.ofReal (2 * t) := fun t => by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [Pi.add_apply, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), h2]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := norm_add_le (Φ m) (Ψ m)
  nlinarith [sq_nonneg (‖Φ m‖ - ‖Ψ m‖), norm_nonneg (Φ m + Ψ m)]

theorem measurable_normSqF {Ψ : ℂ → Family L} (h : ∀ m, Continuous fun z => Ψ z m) :
    Measurable fun z => normSqF (Ψ z) :=
  Measurable.tsum fun m => (h m).enorm.measurable.pow_const 2

/-! ### Linearity and continuity of the coherent projection -/

variable (u : Lp ℂ 2 (volume : Measure (Torus L)))

theorem annF_iter_eq (j : ℕ) (Φ : Family L) : (annF u)^[j] Φ = (annL u ^ j) Φ :=
  (Module.End.pow_apply (annL u) j Φ).symm

/-- The coherent projection as a linear map. -/
def cohL (z : ℂ) (N : ℕ) : H (L := L) N →ₗ[ℂ] Family L :=
  LinearMap.pi fun m => (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) • ∑ j ∈ Finset.range (N + 1),
    (conj z ^ j / (j.factorial : ℂ)) • ((vacProj u m).toLinearMap ∘ₗ LinearMap.proj m ∘ₗ
      (annL u ^ j) ∘ₗ LinearMap.single ℂ (fun m => H (L := L) m) N)

theorem coherent_eq (z : ℂ) (F : H (L := L) N) : coherent u z F = cohL u z N F := by
  funext m
  rw [coherent, cohL, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, annF_iter_eq]
  rfl

theorem coherent_add (z : ℂ) (F G : H (L := L) N) :
    coherent u z (F + G) = coherent u z F + coherent u z G := by
  rw [coherent_eq, coherent_eq, coherent_eq, map_add]

theorem coherent_sub (z : ℂ) (F G : H (L := L) N) :
    coherent u z (F - G) = coherent u z F - coherent u z G := by
  rw [coherent_eq, coherent_eq, coherent_eq, map_sub]

theorem coherent_smul (z c : ℂ) (F : H (L := L) N) :
    coherent u z (c • F) = c • coherent u z F := by
  rw [coherent_eq, coherent_eq, map_smul]

theorem continuous_coherent (F : H (L := L) N) (m : ℕ) :
    Continuous fun z => coherent u z F m := by
  unfold coherent
  have h1 : Continuous fun z : ℂ => (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) := by fun_prop
  exact h1.smul (continuous_finsetSum _ fun j _ =>
    ((Complex.continuous_conj.pow j).div_const _).smul continuous_const)

theorem fs_coherent (z : ℂ) (F : H (L := L) N) : FS (N + 1) (coherent u z F) := fun _ hm =>
  coherent_apply_zero z F hm

/-! ### The coherent projection preserves inner products -/

/-- The part of `F` with `j` particles in `u`, up to the factor `√(j!)`. -/
def part (N j : ℕ) : H (L := L) N →ₗ[ℂ] H (L := L) (N - j) :=
  (vacProj u (N - j)).toLinearMap ∘ₗ LinearMap.proj (N - j) ∘ₗ
    (annL u ^ j) ∘ₗ LinearMap.single ℂ (fun m => H (L := L) m) N

theorem part_apply (j : ℕ) (F : H (L := L) N) :
    part u N j F = vacProj u (N - j) ((annF u)^[j] (Pi.single N F : Family L) (N - j)) := by
  rw [annF_iter_eq]
  rfl

theorem innerF_coherent (z : ℂ) (F G : H (L := L) N) :
    innerF (coherent u z F) (coherent u z G) = ∑ j ∈ Finset.range (N + 1),
      ((Real.exp (-‖z‖ ^ 2) * ‖z‖ ^ (2 * j) : ℝ) : ℂ) *
        (((j.factorial : ℂ) ^ 2)⁻¹ * ⟪part u N j F, part u N j G⟫_ℂ) := by
  rw [innerF_eq (fs_coherent u z F), ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [show N + 1 - 1 - j = N - j by omega, coherent_apply z F (Nat.sub_add_cancel hj'),
    coherent_apply z G (Nat.sub_add_cancel hj'), ← part_apply, ← part_apply, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have h1 : (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) =
      (Real.exp (-‖z‖ ^ 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have h2 : conj (conj z ^ j / (j.factorial : ℂ)) * (conj z ^ j / (j.factorial : ℂ)) =
      ((‖z‖ ^ (2 * j) : ℝ) : ℂ) * ((j.factorial : ℂ) ^ 2)⁻¹ := by
    rw [map_div₀, map_pow, Complex.conj_conj, Complex.conj_natCast, div_mul_div_comm, ← mul_pow,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul, ← sq,
      div_eq_mul_inv]
  rw [Complex.ofReal_mul, ← h1]
  calc _ = (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) *
        (conj (conj z ^ j / (j.factorial : ℂ)) * (conj z ^ j / (j.factorial : ℂ))) *
        ⟪part u N j F, part u N j G⟫_ℂ := by ring
    _ = _ := by rw [h2]; ring

theorem integrable_gauss (j : ℕ) :
    Integrable fun z : ℂ => Real.exp (-‖z‖ ^ 2) * ‖z‖ ^ (2 * j) := by
  refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => by positivity), lintegral_gauss]
  exact ENNReal.ofReal_lt_top

theorem integral_gauss (j : ℕ) :
    ∫ z : ℂ, Real.exp (-‖z‖ ^ 2) * ‖z‖ ^ (2 * j) = Real.pi * j.factorial := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => by positivity)
    (integrable_gauss j).aestronglyMeasurable, lintegral_gauss, ENNReal.toReal_ofReal (by positivity)]

variable {u}

/-- The parts with a definite number of particles in `u` are orthogonal and add up. -/
theorem sum_inner_part (hu : ‖u‖ = 1) {F G : H (L := L) N} (hF : IsBosonic volume F)
    (hG : IsBosonic volume G) :
    ∑ j ∈ Finset.range (N + 1), (j.factorial : ℂ)⁻¹ * ⟪part u N j F, part u N j G⟫_ℂ =
      ⟪F, G⟫_ℂ := by
  have h1 : ∀ {K : H (L := L) N}, IsBosonic volume K →
      ∑ j ∈ Finset.range (N + 1), (j.factorial : ℂ)⁻¹ * ((‖part u N j K‖ : ℝ) : ℂ) ^ 2 =
        ((‖K‖ : ℝ) : ℂ) ^ 2 := fun {K} hK => by
    have h2 := sum_norm_vacProj hu (isBosF_single hK) N
    rw [Pi.single_eq_same] at h2
    rw [← Complex.ofReal_pow, ← h2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [part_apply]
    push_cast
    rfl
  have hI := isBosonic_smul volume Complex.I hG
  have h3 : ∀ j, ⟪part u N j F, part u N j G⟫_ℂ =
      (((‖part u N j (F + G)‖ : ℝ) : ℂ) ^ 2 - ((‖part u N j (F - G)‖ : ℝ) : ℂ) ^ 2 +
        (((‖part u N j (F - Complex.I • G)‖ : ℝ) : ℂ) ^ 2 -
          ((‖part u N j (F + Complex.I • G)‖ : ℝ) : ℂ) ^ 2) * Complex.I) / 4 := fun j => by
    rw [map_add, map_sub, map_sub, map_add, map_smul]
    exact inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) _ _
  have h4 : ⟪F, G⟫_ℂ = (((‖F + G‖ : ℝ) : ℂ) ^ 2 - ((‖F - G‖ : ℝ) : ℂ) ^ 2 +
      (((‖F - Complex.I • G‖ : ℝ) : ℂ) ^ 2 - ((‖F + Complex.I • G‖ : ℝ) : ℂ) ^ 2) * Complex.I) / 4 :=
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) F G
  rw [h4, ← h1 (isBosonic_add _ hF hG), ← h1 (isBosonic_sub _ hF hG),
    ← h1 (isBosonic_sub _ hF hI), ← h1 (isBosonic_add _ hF hI), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h3]
  ring

theorem integrable_innerF (F G : H (L := L) N) :
    Integrable fun z : ℂ => innerF (coherent u z F) (coherent u z G) := by
  simp_rw [innerF_coherent]
  exact integrable_finsetSum _ fun j _ => (integrable_gauss j).ofReal.mul_const _

/-- The coherent projection preserves inner products. -/
theorem integral_innerF (hu : ‖u‖ = 1) {F G : H (L := L) N} (hF : IsBosonic volume F)
    (hG : IsBosonic volume G) :
    ∫ z : ℂ, (Real.pi⁻¹ : ℂ) * innerF (coherent u z F) (coherent u z G) = ⟪F, G⟫_ℂ := by
  simp_rw [innerF_coherent]
  rw [integral_const_mul]
  refine (congrArg _ (integral_finsetSum _ fun j _ =>
    ((integrable_gauss j).ofReal (𝕜 := ℂ)).mul_const _)).trans ?_
  rw [← sum_inner_part hu hF hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∫ z : ℂ, ((Real.exp (-‖z‖ ^ 2) * ‖z‖ ^ (2 * j) : ℝ) : ℂ) =
      ((Real.pi * j.factorial : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_gauss]
  have h2 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have h3 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 : ∀ c : ℂ, ∫ z : ℂ, ((Real.exp (-‖z‖ ^ 2) * ‖z‖ ^ (2 * j) : ℝ) : ℂ) * c =
      ((Real.pi * j.factorial : ℝ) : ℂ) * c := fun c => by rw [integral_mul_const, h1]
  refine (congrArg (fun t => (Real.pi : ℂ)⁻¹ * t) (h4 _)).trans ?_
  push_cast
  field_simp

theorem integrable_re (F G : H (L := L) N) :
    Integrable fun z : ℂ => (innerF (coherent u z F) (coherent u z G)).re :=
  (integrable_innerF F G).re

theorem integral_re (hu : ‖u‖ = 1) {F G : H (L := L) N} (hF : IsBosonic volume F)
    (hG : IsBosonic volume G) :
    ∫ z : ℂ, Real.pi⁻¹ * (innerF (coherent u z F) (coherent u z G)).re = (⟪F, G⟫_ℂ).re := by
  rw [← integral_innerF hu hF hG, integral_const_mul, integral_const_mul]
  have h1 := Complex.reCLM.integral_comp_comm (integrable_innerF (u := u) F G)
  have h2 : (Real.pi⁻¹ : ℂ) = ((Real.pi⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, Complex.re_ofReal_mul]
  exact congrArg (fun t : ℝ => Real.pi⁻¹ * t) h1

theorem integrable_nrm (F : H (L := L) N) : Integrable fun z : ℂ => nrm (coherent u z F) :=
  integrable_re F F

theorem integral_nrm (hu : ‖u‖ = 1) {F : H (L := L) N} (hF : IsBosonic volume F) :
    ∫ z : ℂ, Real.pi⁻¹ * nrm (coherent u z F) = ‖F‖ ^ 2 :=
  (integral_re hu hF hF).trans (inner_self_eq_norm_sq (𝕜 := ℂ) F)

theorem lintegral_pi {f : ℂ → ℝ} (hf : Integrable f) (h0 : ∀ z, 0 ≤ f z) :
    ∫⁻ z : ℂ, ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (f z) =
      ENNReal.ofReal (∫ z : ℂ, Real.pi⁻¹ * f z) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hf.const_mul _)
    (Eventually.of_forall fun z => mul_nonneg (by positivity) (h0 z))]
  exact lintegral_congr fun z => (ENNReal.ofReal_mul (by positivity)).symm

/-! ### Moments of `|z|²` -/

theorem nrm_coherent_cre (hu : ‖u‖ = 1) (z : ℂ) {F : H (L := L) N} (hF : IsBosonic volume F) :
    nrm (coherent u z (cre volume u N F)) = ‖z‖ ^ 2 * nrm (coherent u z F) := by
  rw [coherent_cre hu z hF, nrm_smul, RCLike.norm_conj]

theorem spread_expand (hu : ‖u‖ = 1) (s : ℝ) {F : H (L := L) N} (hF : IsBosonic volume F) (z : ℂ) :
    (‖z‖ ^ 2 - s) ^ 2 * nrm (coherent u z F) =
      nrm (coherent u z (cre volume u (N + 1) (cre volume u N F))) -
        2 * s * nrm (coherent u z (cre volume u N F)) + s ^ 2 * nrm (coherent u z F) := by
  rw [nrm_coherent_cre hu z (isBosonic_cre volume u N F), nrm_coherent_cre hu z hF]
  ring

theorem integrable_spread (hu : ‖u‖ = 1) (s : ℝ) {F : H (L := L) N} (hF : IsBosonic volume F) :
    Integrable fun z : ℂ => (‖z‖ ^ 2 - s) ^ 2 * nrm (coherent u z F) := by
  simp_rw [spread_expand hu s hF]
  exact ((integrable_nrm _).sub ((integrable_nrm _).const_mul _)).add ((integrable_nrm _).const_mul _)

theorem integral_lin {F G K : ℂ → ℝ} (hF : Integrable F) (hG : Integrable G) (hK : Integrable K)
    (c d : ℝ) :
    ∫ z, (F z - c * G z + d * K z) = (∫ z, F z) - c * (∫ z, G z) + d * ∫ z, K z := by
  have h1 : Integrable fun z => F z - c * G z := hF.sub (hG.const_mul c)
  rw [integral_add h1 (hK.const_mul d), integral_sub hF (hG.const_mul c), integral_const_mul,
    integral_const_mul]

/-- The second moment of `|z|² - s` in terms of creation operators. -/
theorem integral_spread (hu : ‖u‖ = 1) (s : ℝ) {F : H (L := L) N} (hF : IsBosonic volume F) :
    ∫ z : ℂ, Real.pi⁻¹ * ((‖z‖ ^ 2 - s) ^ 2 * nrm (coherent u z F)) =
      ‖cre volume u (N + 1) (cre volume u N F)‖ ^ 2 - 2 * s * ‖cre volume u N F‖ ^ 2 +
        s ^ 2 * ‖F‖ ^ 2 := by
  have h1 := isBosonic_cre volume u N F
  have h2 := isBosonic_cre volume u (N + 1) (cre volume u N F)
  rw [← integral_nrm hu hF, ← integral_nrm hu h1, ← integral_nrm hu h2]
  simp_rw [spread_expand hu s hF]
  simp only [integral_const_mul]
  rw [integral_lin (integrable_nrm _) (integrable_nrm _) (integrable_nrm _)]
  ring

/-- The second moment of `|z|² - s` for a function with `n` particles in the box. -/
theorem integral_spread_count {E : ℕ} {β : Fin 3 → ℕ} (hu : ‖mode (L := L) E β 0‖ = 1) (s : ℝ)
    {n : ℕ} {F : H (L := L) N} (hF : IsBosonic volume F) (hc : HasCount E β n F) :
    ∫ z : ℂ, Real.pi⁻¹ * ((‖z‖ ^ 2 - s) ^ 2 * nrm (coherent (mode E β 0) z F)) =
      ((n + 1 - s) ^ 2 + (n + 1)) * ‖F‖ ^ 2 -
        (2 * (n + 1 - s) + 1) * (⟪F, nPlus E β N F⟫_ℂ).re + ‖nPlus E β N F‖ ^ 2 := by
  have h1 := norm_cre_sq volume (mode E β 0) N hF
  have h2 := norm_cre_sq volume (mode E β 0) (N + 1) (isBosonic_cre volume (mode E β 0) N F)
  have h3 : ann volume (mode E β 0) N (cre volume (mode E β 0) N F) =
      ((n + 1 : ℝ) : ℂ) • F - nPlus E β N F := by
    rw [ann_cre_hop _ _ _ _ hF, nPlus_of_count hc, inner_self_eq_norm_sq_to_K, hu]
    push_cast
    module
  have h4 : ‖((n + 1 : ℝ) : ℂ) • F - nPlus E β N F‖ ^ 2 =
      (n + 1) ^ 2 * ‖F‖ ^ 2 - 2 * (n + 1) * (⟪F, nPlus E β N F⟫_ℂ).re + ‖nPlus E β N F‖ ^ 2 := by
    have h5 := norm_sub_sq (𝕜 := ℂ) (((n + 1 : ℝ) : ℂ) • F) (nPlus E β N F)
    rw [inner_smul_left, norm_smul, Complex.conj_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h5
    have h6 : RCLike.re (((n + 1 : ℝ) : ℂ) * ⟪F, nPlus E β N F⟫_ℂ) =
        (n + 1) * (⟪F, nPlus E β N F⟫_ℂ).re := Complex.re_ofReal_mul _ _
    rw [h6] at h5
    rw [h5]
    ring
  rw [annSq_succ, h3, h4] at h2
  rw [annSq_mode hc] at h1
  rw [integral_spread hu s hF, h2, h1, hu]
  ring

/-! ### The defect of annihilation in the orbital -/

/-- `T a(u) - z T` preserves norms. -/
theorem lintegral_shift (hu : ‖u‖ = 1) {F : H (L := L) (N + 1)} (hF : IsBosonic volume F) :
    ∫⁻ z : ℂ, ENNReal.ofReal Real.pi⁻¹ *
      normSqF (coherent u z (ann volume u N F) - z • coherent u z F) = ENNReal.ofReal (‖F‖ ^ 2) := by
  have hA := isBosonic_ann volume u N F
  have hB := isBosonic_cre volume u N (ann volume u N F)
  have h1 : ∀ z : ℂ, nrm (coherent u z (ann volume u N F) - z • coherent u z F) =
      nrm (coherent u z (ann volume u N F)) -
        2 * (innerF (coherent u z (cre volume u N (ann volume u N F))) (coherent u z F)).re +
        nrm (coherent u z (cre volume u (N + 1) F)) := fun z => by
    rw [nrm_sub ((fs_coherent u z (ann volume u N F)).mono (Nat.le_succ _))
      ((fs_coherent u z F).smul z), nrm_smul, nrm_coherent_cre hu z hF, coherent_cre hu z hA,
      innerF_smul_right, innerF_smul_left, Complex.conj_conj]
  have h2 : ∀ z : ℂ, normSqF (coherent u z (ann volume u N F) - z • coherent u z F) =
      ENNReal.ofReal (nrm (coherent u z (ann volume u N F) - z • coherent u z F)) := fun z =>
    normSqF_eq (((fs_coherent u z (ann volume u N F)).mono (Nat.le_succ _)).sub
      ((fs_coherent u z F).smul z))
  have hi := ((integrable_nrm (u := u) (ann volume u N F)).sub
    ((integrable_re (u := u) (cre volume u N (ann volume u N F)) F).const_mul 2)).add
    (integrable_nrm (u := u) (cre volume u (N + 1) F))
  simp_rw [h2]
  rw [lintegral_pi (by simp_rw [h1]; exact hi) fun z => nrm_nonneg _]
  congr 1
  simp_rw [h1]
  have h7 := integral_lin (integrable_nrm (u := u) (ann volume u N F))
    (integrable_re (u := u) (cre volume u N (ann volume u N F)) F)
    (integrable_nrm (u := u) (cre volume u (N + 1) F)) 2 1
  simp only [one_mul] at h7
  rw [integral_const_mul, h7]
  have h3 := integral_nrm hu hA
  have h4 := integral_re hu hB hF
  have h5 := integral_nrm hu (isBosonic_cre volume u (N + 1) F)
  rw [integral_const_mul] at h3 h4 h5
  have h6 : (⟪cre volume u N (ann volume u N F), F⟫_ℂ).re = ‖ann volume u N F‖ ^ 2 := by
    rw [cre, ContinuousLinearMap.adjoint_inner_left]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h6] at h4
  rw [norm_cre_sq volume u (N + 1) hF, annSq_succ, hu] at h5
  linear_combination h3 - 2 * h4 + h5

end LandauDrag.LinearAux
