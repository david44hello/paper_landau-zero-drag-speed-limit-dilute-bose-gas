-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Part2

@[expose] public section

/-!
# The probability that the gas stays in its ground space

End of Section 5.1 of the paper. The mass of the joint law of the driven state at zero energy, the
probability to find the gas in its ground space after the drive, converges to `e^{-λ_T(ℝ³)}`. Weak
convergence of the laws alone does not give the mass of a single point.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace LandauDrag

/-- **The survival probability** of the ground space converges to `e^{-λ_T(ℝ³)}`. -/
def SurvivalLimit (I : Interaction) (a : ℝ) : Prop :=
  ∀ f, IsDrive f → ∀ T : ℝ, 0 ≤ T → ∀ ε > 0, GasEventually I a fun _ _ _ J D Ω =>
    ∀ F, IsDriven J D f T Ω F →
      |(jointLaw J (F T)).real {q | q.1 = 0} - Real.exp (-(intensity f T).real Set.univ)| < ε

namespace SurvivalProof

open StaticProof CurrentProof Part2Proof
open scoped BoundedContinuousFunction

/-- A ground vector has total momentum zero. -/
theorem ground_mem_momentumSpace {K : ℝ} [Fact (0 < K)] {N : ℕ} {J : Interaction}
    (hJ : J.Regular K N) {Ω : H (L := K) N} (hΩ : IsGround J Ω) : Ω ∈ momentumSpace K N 0 := by
  rw [Evo.mem_momentumSpace]
  intro y
  rw [translate_ground hJ hΩ]
  simp [momentum]

/-- The overlap of a vector with a unit vector of a closed subspace is at most the norm of its
projection. -/
theorem norm_inner_le_starProjection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (S : Submodule ℂ V) [S.HasOrthogonalProjection] {u v : V} (hu : u ∈ S) (h1 : ‖u‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ ≤ ‖S.starProjection v‖ := by
  have h2 : ⟪u, v⟫_ℂ = ⟪u, S.starProjection v⟫_ℂ := by
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hu]
  rw [h2]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [h1, one_mul]

/-! ### The weight that isolates the energy zero -/

/-- The continuous weight `max (1 - |e| / δ) 0` of the energy `e`. -/
def hat (δ : ℝ) (q : ℝ × Mom) : ℝ := max (1 - |q.1| / δ) 0

theorem continuous_hat (δ : ℝ) : Continuous (hat δ) := by
  unfold hat
  fun_prop

theorem hat_nonneg (δ : ℝ) (q : ℝ × Mom) : 0 ≤ hat δ q := le_max_right _ _

theorem hat_le_one {δ : ℝ} (hδ : 0 < δ) (q : ℝ × Mom) : hat δ q ≤ 1 :=
  max_le (by have := div_nonneg (abs_nonneg q.1) hδ.le; linarith) zero_le_one

/-- The weight as a bounded continuous function. -/
def hatB {δ : ℝ} (hδ : 0 < δ) : (ℝ × Mom) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (hat δ) (continuous_hat δ) 1 fun q => by
    rw [Real.norm_of_nonneg (hat_nonneg δ q)]
    exact hat_le_one hδ q

theorem hatB_apply {δ : ℝ} (hδ : 0 < δ) (q : ℝ × Mom) : hatB hδ q = hat δ q := rfl

theorem measurableSet_zero : MeasurableSet {q : ℝ × Mom | q.1 = 0} :=
  measurableSet_eq_fun measurable_fst measurable_const

theorem measurableSet_low (δ : ℝ) : MeasurableSet {q : ℝ × Mom | |q.1| ≤ δ} :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- The mass at energy zero is at most the integral of the weight. -/
theorem zero_mass_le_integral (μ : Measure (ℝ × Mom)) [IsFiniteMeasure μ] {δ : ℝ} (hδ : 0 < δ) :
    μ.real {q | q.1 = 0} ≤ ∫ q, hatB hδ q ∂μ := by
  rw [← integral_indicator_one measurableSet_zero]
  refine integral_mono ((integrable_const 1).indicator measurableSet_zero)
    ((hatB hδ).integrable μ) fun q => ?_
  rw [hatB_apply]
  by_cases hq : q ∈ {q : ℝ × Mom | q.1 = 0}
  · have hq' : q.1 = 0 := hq
    rw [Set.indicator_of_mem hq, hat, hq']
    simp
  · rw [Set.indicator_of_notMem hq]
    exact hat_nonneg δ q

/-- The integral of the weight is at most the mass of the energies up to `δ`. -/
theorem integral_le_low_mass (μ : Measure (ℝ × Mom)) [IsFiniteMeasure μ] {δ : ℝ} (hδ : 0 < δ) :
    ∫ q, hatB hδ q ∂μ ≤ μ.real {q | |q.1| ≤ δ} := by
  rw [← integral_indicator_one (measurableSet_low δ)]
  refine integral_mono ((hatB hδ).integrable μ)
    ((integrable_const 1).indicator (measurableSet_low δ)) fun q => ?_
  rw [hatB_apply]
  by_cases hq : q ∈ {q : ℝ × Mom | |q.1| ≤ δ}
  · rw [Set.indicator_of_mem hq]
    exact hat_le_one hδ q
  · have hq' : δ < |q.1| := not_le.1 hq
    rw [Set.indicator_of_notMem hq, hat, max_eq_right]
    have := (one_lt_div hδ).2 hq'
    linarith

/-- The mass of the energies up to `δ` is close to the mass at energy zero for small `δ`. -/
theorem exists_low_mass (μ : Measure (ℝ × Mom)) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, μ.real {q | |q.1| ≤ δ} < μ.real {q | q.1 = 0} + ε := by
  have hset : ⋂ n : ℕ, {q : ℝ × Mom | |q.1| ≤ 1 / ((n : ℝ) + 1)} = {q | q.1 = 0} := by
    ext q
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact abs_nonpos_iff.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h)
    · intro h n
      rw [h, abs_zero]
      positivity
  have h1 := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun n : ℕ => {q : ℝ × Mom | |q.1| ≤ 1 / ((n : ℝ) + 1)})
    (fun n => (measurableSet_low _).nullMeasurableSet)
    (fun m n hmn q (hq : |q.1| ≤ 1 / ((n : ℝ) + 1)) => hq.trans (Nat.one_div_le_one_div hmn))
    ⟨0, measure_ne_top _ _⟩
  rw [hset] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h1
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds
    (show (μ {q | q.1 = 0}).toReal < μ.real {q | q.1 = 0} + ε from lt_add_of_pos_right _ hε))).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

/-! ### The limiting overlap with the vacuum -/

/-- The total intensity is the squared norm of the amplitude. -/
theorem intensity_real_univ {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) :
    (intensity f T).real Set.univ = ‖amplitude f T‖ ^ 2 := by
  rw [intensity_eq hf hT, Measure.real, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← enorm_sq_eq_lintegral, ENNReal.toReal_pow, toReal_enorm]

/-- The squared modulus of the vacuum part of the limiting driven state. -/
theorem norm_sq_vacuum_driven (f : ℝ → (Fin 3 → ℝ) → ℝ) (T : ℝ) :
    ‖fockInner vacuum (drivenLimit f T)‖ ^ 2 = Real.exp (-‖amplitude f T‖ ^ 2) := by
  rw [Part1Proof.fockInner_vacuum, vacuumPart, drivenLimit, Pi.smul_apply, inner_smul_right,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← coherentState_zero, inner_coherentState,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp [-Complex.ofReal_pow]
  ring

end SurvivalProof

/-- The overlap with a ground vector is at most the mass at zero energy. -/
theorem zero_mass_ge {K : ℝ} [Fact (0 < K)] {N : ℕ} {J : Interaction} (hJ : J.Regular K N)
    {Ω Φ : H (L := K) N} (hΩ : IsGround J Ω) :
    ENNReal.ofReal (‖⟪Ω, Φ⟫_ℂ‖ ^ 2) ≤ jointLaw J Φ {q | q.1 = 0} := by
  have hmem : Ω ∈ energySpace K J N 0 ⊓ momentumSpace K N 0 :=
    ⟨ground_mem_energySpace hΩ, SurvivalProof.ground_mem_momentumSpace hJ hΩ⟩
  have h1 := SurvivalProof.norm_inner_le_starProjection _ (v := Φ) hmem hΩ.1
  rw [jointLaw]
  refine le_trans ?_ (Measure.le_sum_apply _ _)
  refine le_trans ?_ (ENNReal.le_tsum ((0 : NNReal), (0 : Fin 3 → ℤ)))
  rw [Measure.smul_apply, Measure.dirac_apply' _ SurvivalProof.measurableSet_zero,
    Set.indicator_of_mem (by simp), Pi.one_apply, smul_eq_mul, mul_one,
    ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal h1) 2

open StaticProof CurrentProof Part2Proof SurvivalProof in
theorem survival_of_laws {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) (hc : CurrentLaw I a) : SurvivalLimit I a := by
  intro f hf T hT ε hε
  have hfin := Drag.isFiniteMeasure_intensity hf hT
  have hprob := Drag.isProbabilityMeasure_poissonSum ((intensity f T).map energyMomentum)
  -- the weight that isolates the energy zero in the limiting law
  obtain ⟨δ, hδ, hlow⟩ :=
    exists_low_mass (poissonSum ((intensity f T).map energyMomentum)) (half_pos hε)
  rw [Drag.poissonSum_zero (Drag.intensity_absolutelyContinuous f T)] at hlow
  change _ < Real.exp (-(intensity f T).real Set.univ) + ε / 2 at hlow
  have hweak := ((gasEventually_iff I a _).1
    ((part2_of_laws hI hg hs hc f hf T hT).2.1 (hatB hδ) (ε / 2) (half_pos hε))).filter_mono
      (posLimit_le I a)
  -- the overlap with the ground vector
  have hover : Tendsto (fun x : GasPoint => ‖⟪x.Ω, drivenFam f T x⟫_ℂ‖ ^ 2) (posLimit I a)
      (𝓝 (Real.exp (-(intensity f T).real Set.univ))) := by
    rw [intensity_real_univ hf hT, ← norm_sq_vacuum_driven]
    refine Tendsto.pow (Tendsto.norm (Metric.tendsto_nhds.2 fun r hr => ?_)) 2
    filter_upwards [(strongLim_ground I a).inner hs (drivenFam_strong hI hg hs hc hf hT) hr]
      with x hx
    rwa [dist_eq_norm]
  refine driven_transfer hI hg hf hT (P := fun _ _ _ J _ _ Φ =>
    |(jointLaw J Φ).real {q | q.1 = 0} - Real.exp (-(intensity f T).real Set.univ)| < ε) ?_ ?_
  · filter_upwards [hweak, hover.eventually (lt_mem_nhds (sub_lt_self _ hε)),
      hg.filter_mono (posLimit_le I a), (eventually_regular hI).filter_mono (posLimit_le I a),
      eventually_positive I a] with x hw ho hmod hreg hpos F hF
    have hmem := driven_mem x.D hf (ground_mem_physSpace hpos.1) hF (Set.right_mem_Icc.2 hT)
    have hfinJ := Part1Proof.isFinite_jointLaw hmod.1 hmem
    rw [drivenFam_eq hf hT hF] at ho
    have hge : ‖⟪x.Ω, F T⟫_ℂ‖ ^ 2 ≤ (jointLaw x.J (F T)).real {q | q.1 = 0} := by
      have h1 := ENNReal.toReal_mono (measure_ne_top _ _) (zero_mass_ge hreg (Φ := F T) hpos.1)
      rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at h1
    have hle := zero_mass_le_integral (jointLaw x.J (F T)) hδ
    have hlim := integral_le_low_mass (poissonSum ((intensity f T).map energyMomentum)) hδ
    have hw' := (abs_lt.1 (hw F hF)).2
    rw [abs_lt]
    constructor <;> linarith
  · intro K _ N J D Ψ Φ θ _ _ hlaw hP
    rw [hlaw]
    exact hP

end LandauDrag
