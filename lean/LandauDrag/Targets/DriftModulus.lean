-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DriftSetup
public import LandauDrag.Targets.Momentum

@[expose] public section

/-!
# Translations of the first particle and the momentum distribution

For an invariant vector the squared norm of `Ω(x + y, Y) - Ω(x, Y)` is
`∑ |e^{i p y} - 1|² ⟨n_p⟩ / N`. So it is controlled by the total momentum mass and by the mass at
large momenta.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DriftProof

open LinearAux Ground StaticProof

variable {K : ℝ} [Fact (0 < K)] {M : ℕ}

/-- Translation of a function of one particle. -/
def tr (y : Torus K) : Lp ℂ 2 (volume : Measure (Torus K)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Torus K)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + y) (measurePreserving_add_right volume y)

theorem tr_coe (y : Torus K) (u : Lp ℂ 2 (volume : Measure (Torus K))) :
    (tr y u : Torus K → ℂ) =ᵐ[volume] fun x => u (x + y) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume y)

theorem tr_neg_inner (y : Torus K) (u v : Lp ℂ 2 (volume : Measure (Torus K))) :
    ⟪u, tr (-y) v⟫_ℂ = ⟪tr y u, v⟫_ℂ := by
  have h1 : tr y (tr (-y) v) = v := by
    ext1
    filter_upwards [tr_coe y (tr (-y) v),
      (measurePreserving_add_right (volume : Measure (Torus K)) y).quasiMeasurePreserving.ae
        (tr_coe (-y) v)] with x a1 a2
    rw [a1, a2, add_neg_cancel_right]
  rw [← (tr y).inner_map_map u, h1]

theorem sh_tensor (y : Torus K) (u : Lp ℂ 2 (volume : Measure (Torus K))) (θ : H (L := K) M) :
    sh y (tensorWith volume M u θ) = tensorWith volume M (tr y u) θ := by
  ext1
  filter_upwards [sh_coe y (tensorWith volume M u θ), tensorWith_coe volume M (tr y u) θ,
    (measurePreserving_at0 y).quasiMeasurePreserving.ae (tensorWith_coe volume M u θ),
    (FreeTensor.head_quasi volume M).ae (tr_coe y u)] with x a1 a2 a3 a4
  rw [a1, a2, a3, a4, tail_at0, Pi.add_apply, at0_zero]

theorem adjoint_shift (y : Torus K) (u : Lp ℂ 2 (volume : Measure (Torus K))) (Ω : H (L := K) (M + 1)) :
    (tensorWith volume M u).adjoint (sh y Ω - Ω) = (tensorWith volume M (tr (-y) u - u)).adjoint Ω := by
  refine ext_inner_left ℂ fun θ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← tensorLeft_apply, ← tensorLeft_apply, map_sub, inner_sub_left, inner_sub_right,
    tensorLeft_apply, tensorLeft_apply, ← sh_tensor, inner_sh]

/-- The phase of the plane wave `n` under a translation. -/
def wv (n : Fin 3 → ℤ) (y : Torus K) : ℂ := ∏ b, _root_.fourier (n b) (y b)

theorem wave_memLp (n : Fin 3 → ℤ) :
    MemLp (fun x : Torus K => (((√(K ^ 3))⁻¹ : ℝ) : ℂ) * ∏ b, _root_.fourier (n b) (x b)) 2 volume := by
  have h1 : Continuous fun x : Torus K =>
      (((√(K ^ 3))⁻¹ : ℝ) : ℂ) * ∏ b, _root_.fourier (n b) (x b) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  exact MemLp.of_bound h1.aestronglyMeasurable C (Eventually.of_forall fun x => hC x trivial)

theorem norm_wv (n : Fin 3 → ℤ) (y : Torus K) : ‖wv n y‖ = 1 := by
  rw [wv, norm_prod]
  refine Finset.prod_eq_one fun b _ => ?_
  rw [fourier_apply]
  exact Circle.norm_coe _

theorem tr_wave (n : Fin 3 → ℤ) (y : Torus K) : tr y (planeWave K n) = wv n y • planeWave K n := by
  ext1
  filter_upwards [tr_coe y (planeWave K n), toL2_coe (wave_memLp n),
    Lp.coeFn_smul (wv n y) (planeWave K n),
    (measurePreserving_add_right (volume : Measure (Torus K)) y).quasiMeasurePreserving.ae
      (toL2_coe (wave_memLp n))] with x a1 a2 a3 a4
  rw [a1, a3, Pi.smul_apply]
  change planeWave K n (x + y) = _ • planeWave K n x
  rw [planeWave, a4, a2, wv, smul_eq_mul]
  have h1 : ∏ b, (_root_.fourier (n b) ((x + y) b) : ℂ) =
      (∏ b, (_root_.fourier (n b) (y b) : ℂ)) * ∏ b, (_root_.fourier (n b) (x b) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Pi.add_apply, fourier_apply, fourier_apply, fourier_apply, smul_add,
      AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
  rw [h1]; ring

theorem norm_wave_le (n : Fin 3 → ℤ) : ‖planeWave K n‖ₑ ^ 2 ≤ 1 := by
  have hK : 0 < K := Fact.out
  rw [enorm_sq_eq_lintegral]
  have h1 : ∫⁻ x, ‖planeWave K n x‖ₑ ^ 2 = ∫⁻ _ : Torus K, ENNReal.ofReal ((K ^ 3)⁻¹) := by
    refine lintegral_congr_ae ?_
    filter_upwards [toL2_coe (wave_memLp n)] with x hx
    have h2 : planeWave K n x = (((√(K ^ 3))⁻¹ : ℝ) : ℂ) * wv n x := hx
    rw [h2, enorm_sq_eq_ofReal, norm_mul, norm_wv, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
  have h3 : (volume : Measure (Torus K)) Set.univ = ENNReal.ofReal (K ^ 3) := by
    rw [← Part1Proof.volume_torus (L := K), Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [h1, lintegral_const, h3, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

/-- The squared norm of the increment as a sum over plane waves. -/
theorem increment_le {Ω : H (L := K) (M + 1)} (hb : IsBosonic volume Ω)
    (hinv : ∀ y : Torus K, translate y Ω = Ω) (y : Torus K) :
    ENNReal.ofReal ((M + 1) * ‖sh y Ω - Ω‖ ^ 2) ≤
      ∑' n : Fin 3 → ℤ, ENNReal.ofReal (‖wv n y - 1‖ ^ 2) * occMean (planeWave K n) Ω := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure (Torus K)))
  have h1 := hasSum_adjoint_tensor volume e (sh y Ω - Ω) (sh y Ω - Ω)
  have h2 : HasSum (fun i => (M + 1 : ℝ) * ‖(tensorWith volume M (e i)).adjoint (sh y Ω - Ω)‖ ^ 2)
      ((M + 1) * ‖sh y Ω - Ω‖ ^ 2) := by
    refine HasSum.mul_left _ ?_
    rw [← Complex.hasSum_ofReal]
    simp only [inner_self_eq_norm_sq_to_K] at h1
    push_cast
    exact h1
  have h3 : ∀ i, (M + 1 : ℝ) * ‖(tensorWith volume M (e i)).adjoint (sh y Ω - Ω)‖ ^ 2 =
      ‖annN (tr (-y) (e i) - e i) Ω‖ ^ 2 := fun i => by
    rw [adjoint_shift]
    change _ = ‖ann volume (tr (-y) (e i) - e i) M Ω‖ ^ 2
    rw [ann_of_isBosonic _ _ _ hb, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have h4 : ∀ n i, ‖⟪planeWave K n, tr (-y) (e i) - e i⟫_ℂ‖ ^ 2 =
      ‖wv n y - 1‖ ^ 2 * ‖⟪e i, planeWave K n⟫_ℂ‖ ^ 2 := fun n i => by
    have h5 : ⟪planeWave K n, tr (-y) (e i) - e i⟫_ℂ = conj (wv n y - 1) * ⟪planeWave K n, e i⟫_ℂ := by
      rw [inner_sub_right, tr_neg_inner, tr_wave, inner_smul_left, map_sub, map_one]; ring
    rw [h5, norm_mul, RCLike.norm_conj, mul_pow, norm_inner_symm]
  have h6 : ∀ i, ENNReal.ofReal ((M + 1 : ℝ) * ‖(tensorWith volume M (e i)).adjoint (sh y Ω - Ω)‖ ^ 2) =
      ∑' n : Fin 3 → ℤ, ENNReal.ofReal (‖wv n y - 1‖ ^ 2) * occMean (planeWave K n) Ω *
        ENNReal.ofReal (‖⟪e i, planeWave K n⟫_ℂ‖ ^ 2) := fun i => by
    have h7 := norm_annN_sq hb hinv (tr (-y) (e i) - e i)
    rw [h3, ← h7.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h7.summable]
    refine tsum_congr fun n => ?_
    have h8 : occMean (planeWave K n) Ω = ENNReal.ofReal (‖annN (planeWave K n) Ω‖ ^ 2) :=
      enorm_sq_eq_ofReal _
    rw [h4, h8, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    ring
  rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h2.summable]
  simp_rw [h6]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_of_le_one_right zero_le ?_
  have h9 := e.orthonormal.inner_products_summable (planeWave K n)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h9]
  refine le_trans (ENNReal.ofReal_le_ofReal (e.orthonormal.tsum_inner_products_le (planeWave K n))) ?_
  rw [← enorm_sq_eq_ofReal]
  exact norm_wave_le n

theorem wv_axis (n : Fin 3 → ℤ) (b : Fin 3) (u : ℝ) :
    wv n (axis K b u) = Complex.exp (Complex.I * (momentum K n b * u : ℝ)) := by
  rw [wv, Finset.prod_eq_single b]
  · rw [axis_eq, Pi.single_eq_same, fourier_coe_apply, momentum]
    congr 1
    push_cast; ring
  · intro a _ ha
    rw [axis_eq, Pi.single_eq_of_ne ha, fourier_eval_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- **The modulus of continuity in the first particle.** -/
theorem increment_modulus {Ω : H (L := K) (M + 1)} (hb : IsBosonic volume Ω)
    (hinv : ∀ y : Torus K, translate y Ω = Ω) (b : Fin 3) {u Λ C₁ ε₁ : ℝ} (hΛ : 0 ≤ Λ) (hC₁ : 0 ≤ C₁)
    (hε₁ : 0 ≤ ε₁) (h1 : momMass Set.univ Ω ≤ ENNReal.ofReal C₁)
    (h2 : momMass {p | Λ < eucl p} Ω ≤ ENNReal.ofReal ε₁) :
    (K ^ 3)⁻¹ * ((M + 1) * ‖sh (axis K b u) Ω - Ω‖ ^ 2) ≤ (Λ * u) ^ 2 * C₁ + 4 * ε₁ := by
  have hK : 0 < K := Fact.out
  set a : (Fin 3 → ℤ) → ℝ≥0∞ := fun n => occMean (planeWave K n) Ω with ha
  set S : Set Mom → Set (Fin 3 → ℤ) := fun A => {n | n ≠ 0 ∧ momentum K n ∈ A} with hS
  have hmass : ∀ A : Set Mom, momMass A Ω = (ENNReal.ofReal (K ^ 3))⁻¹ * ∑' n, (S A).indicator a n :=
    fun A => by
      rw [momMass]
      congr 1
      exact tsum_subtype (S A) a
  have hterm : ∀ n, ENNReal.ofReal (‖wv n (axis K b u) - 1‖ ^ 2) * a n ≤
      ENNReal.ofReal ((Λ * u) ^ 2) * (S Set.univ).indicator a n +
        ENNReal.ofReal 4 * (S {p | Λ < eucl p}).indicator a n := fun n => by
    by_cases hn : n = 0
    · subst hn
      have h3 : wv (0 : Fin 3 → ℤ) (axis K b u) = 1 := by simp [wv]
      rw [h3]; simp
    have hn1 : n ∈ S Set.univ := ⟨hn, trivial⟩
    by_cases hΛn : Λ < eucl (momentum K n)
    · have hn2 : n ∈ S {p | Λ < eucl p} := ⟨hn, hΛn⟩
      rw [Set.indicator_of_mem hn2]
      refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) le_add_self
      have h4 : ‖wv n (axis K b u) - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_wv, norm_one]; norm_num
      nlinarith [norm_nonneg (wv n (axis K b u) - 1)]
    · rw [Set.indicator_of_mem hn1]
      refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) le_self_add
      have h5 : ‖wv n (axis K b u) - 1‖ ≤ Λ * |u| := by
        rw [wv_axis]
        refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((Evo.abs_le_eucl _ b).trans (not_lt.1 hΛn)) (abs_nonneg _)
      calc _ ≤ (Λ * |u|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        _ = _ := by rw [mul_pow, sq_abs, mul_pow]
  have h6 := (increment_le hb hinv (axis K b u)).trans (ENNReal.tsum_le_tsum hterm)
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left] at h6
  have h7 : ENNReal.ofReal ((K ^ 3)⁻¹ * ((M + 1) * ‖sh (axis K b u) Ω - Ω‖ ^ 2)) ≤
      ENNReal.ofReal ((Λ * u) ^ 2 * C₁ + 4 * ε₁) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    calc _ ≤ (ENNReal.ofReal (K ^ 3))⁻¹ * (ENNReal.ofReal ((Λ * u) ^ 2) *
          ∑' n, (S Set.univ).indicator a n + ENNReal.ofReal 4 *
            ∑' n, (S {p | Λ < eucl p}).indicator a n) := by gcongr
      _ = ENNReal.ofReal ((Λ * u) ^ 2) * momMass Set.univ Ω +
          ENNReal.ofReal 4 * momMass {p | Λ < eucl p} Ω := by rw [hmass, hmass]; ring
      _ ≤ ENNReal.ofReal ((Λ * u) ^ 2) * ENNReal.ofReal C₁ + ENNReal.ofReal 4 * ENNReal.ofReal ε₁ := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h7

end LandauDrag.DriftProof
