-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Part2Tools
public import LandauDrag.Targets.Work
public import LandauDrag.Targets.Drag

@[expose] public section

/-!
# Part 2 of Theorem 1.1

The joint law of the driven state and its means.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

namespace LandauDrag

private def coherentLawPhase (s : ℝ) (y : Fin 3 → ℝ) (q : ℝ × Mom) : ℂ :=
  Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I)

private theorem coherentLawPhase_continuous (s : ℝ) (y : Fin 3 → ℝ) :
    Continuous (coherentLawPhase s y) := by
  unfold coherentLawPhase
  fun_prop

private theorem coherentLawPhase_norm (s : ℝ) (y : Fin 3 → ℝ) (q : ℝ × Mom) :
    ‖coherentLawPhase s y q‖ = 1 := by
  simp [coherentLawPhase, Complex.norm_exp]

private theorem coherentLawPhase_zero (s : ℝ) (y : Fin 3 → ℝ) :
    coherentLawPhase s y 0 = 1 := by
  simp [coherentLawPhase]

private theorem coherentLawPhase_add (s : ℝ) (y : Fin 3 → ℝ)
    (q r : ℝ × Mom) :
    coherentLawPhase s y (q + r) =
      coherentLawPhase s y q * coherentLawPhase s y r := by
  have hp :
      s * (q + r).1 + ∑ b, y b * (q + r).2 b =
        (s * q.1 + ∑ b, y b * q.2 b) +
          (s * r.1 + ∑ b, y b * r.2 b) := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  unfold coherentLawPhase
  rw [hp, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The convolution-power induction needs only the one-step convolution identity. -/
private theorem integral_convPow_of_integral_conv
    (ν : Measure (ℝ × Mom)) [IsFiniteMeasure ν]
    (e : (ℝ × Mom) → ℂ) (hzero : e 0 = 1)
    (hconv : ∀ μ : Measure (ℝ × Mom), IsFiniteMeasure μ →
      (∫ q, e q ∂μ.conv ν) = (∫ q, e q ∂μ) * (∫ q, e q ∂ν))
    (n : ℕ) :
    (∫ q, e q ∂convPow ν n) = (∫ q, e q ∂ν) ^ n := by
  induction n with
  | zero =>
      simpa [convPow] using hzero
  | succ n ih =>
      change (∫ q, e q ∂(convPow ν n).conv ν) =
        (∫ q, e q ∂ν) ^ (n + 1)
      rw [hconv _ (Drag.isFiniteMeasure_convPow ν n), ih, pow_succ]

/-- Integrate a unitary character against the compound-Poisson law. -/
private theorem poissonSum_integral_character
    (ν : Measure (ℝ × Mom)) [IsFiniteMeasure ν]
    (e : (ℝ × Mom) → ℂ) (he : Continuous e)
    (hunit : ∀ q, ‖e q‖ = 1) (hzero : e 0 = 1)
    (hadd : ∀ q r, e (q + r) = e q * e r) :
    (∫ q, e q ∂poissonSum ν) =
      Complex.exp ((∫ q, e q ∂ν) - (ν.real Set.univ : ℂ)) := by
  have heν : Integrable e ν := by
    refine (integrable_const (1 : ℝ)).mono' he.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun q => (hunit q).le
  letI : IsProbabilityMeasure (poissonSum ν) := ⟨Drag.poissonSum_univ ν⟩
  have heP : Integrable e (poissonSum ν) := by
    refine (integrable_const (1 : ℝ)).mono' he.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun q => (hunit q).le
  have hconv : ∀ μ : Measure (ℝ × Mom), IsFiniteMeasure μ →
      (∫ q, e q ∂μ.conv ν) = (∫ q, e q ∂μ) * (∫ q, e q ∂ν) := by
    intro μ hμ
    letI : IsFiniteMeasure μ := hμ
    have hei : Integrable e (μ.conv ν) := by
      refine (integrable_const (1 : ℝ)).mono' he.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun q => (hunit q).le
    rw [MeasureTheory.integral_conv hei]
    simp_rw [hadd, integral_const_mul, integral_mul_const] <;> ring
  have hpow := integral_convPow_of_integral_conv ν e hzero hconv
  have heS : Integrable e
      (Measure.sum fun n : ℕ => (n.factorial : ℝ≥0∞)⁻¹ • convPow ν n) := by
    apply (integrable_smul_measure
      (c := ENNReal.ofReal (Real.exp (-(ν Set.univ).toReal)))
      (by positivity) ENNReal.ofReal_ne_top).mp
    exact heP
  have hr : ∀ n : ℕ,
      ((n.factorial : ℝ≥0∞)⁻¹).toReal = (n.factorial : ℝ)⁻¹ := by
    intro n
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hterms : ∀ n : ℕ,
      (∫ q, e q ∂((n.factorial : ℝ≥0∞)⁻¹ • convPow ν n)) =
        (∫ q, e q ∂ν) ^ n / (n.factorial : ℂ) := by
    intro n
    rw [integral_smul_measure, hr, hpow n]
    simp [Algebra.smul_def, div_eq_mul_inv, mul_comm]
  have hexp := NormedSpace.expSeries_div_hasSum_exp (∫ q, e q ∂ν)
  rw [← Complex.exp_eq_exp_ℂ] at hexp
  have hsum :
      (∫ q, e q
        ∂(Measure.sum fun n : ℕ => (n.factorial : ℝ≥0∞)⁻¹ • convPow ν n)) =
          Complex.exp (∫ q, e q ∂ν) := by
    rw [integral_sum_measure heS, tsum_congr hterms, hexp.tsum_eq]
  rw [poissonSum, integral_smul_measure, hsum,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Algebra.smul_def]
  change
    ((Real.exp (-(ν Set.univ).toReal) : ℝ) : ℂ) *
        Complex.exp (∫ q, e q ∂ν) =
      Complex.exp ((∫ q, e q ∂ν) - (ν.real Set.univ : ℂ))
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [Measure.real, Complex.ofReal_neg]
  ring

private theorem coherentLaw_density_mass (z : Lp ℂ 2 dbar) :
    ((dbar.withDensity fun k => ‖z k‖ₑ ^ 2).map energyMomentum).real Set.univ =
      ‖z‖ ^ 2 := by
  letI : IsFiniteMeasure (dbar.withDensity fun k => ‖z k‖ₑ ^ 2) :=
    Part1Proof.isFinite_density z
  have hz :
      (z : Mom → ℂ) =ᵐ[dbar]
        fun k => Part1Proof.onePhase 0 (0 : Fin 3 → ℝ) k * z k := by
    exact Filter.Eventually.of_forall fun k => by
      simp [Part1Proof.onePhase]
  have h := Part1Proof.integral_onePhase z 0 (0 : Fin 3 → ℝ) hz
  rw [← StaticProof.ofReal_norm_sq z] at h
  calc
    _ = ((‖z‖ ^ 2 : ℝ) : ℂ).re := by
      simpa using congrArg Complex.re h
    _ = ‖z‖ ^ 2 := rfl

private theorem coherentLaw_overlap (z : Lp ℂ 2 dbar) (s : ℝ)
    (y : Fin 3 → ℝ) :
    fockInner (coherentState z) (freeEvolve (-s) (freeTranslate y (coherentState z))) =
      Complex.exp
        ((∫ q, coherentLawPhase s y q
          ∂((dbar.withDensity fun k => ‖z k‖ₑ ^ 2).map energyMomentum)) -
            (‖z‖ ^ 2 : ℝ)) := by
  obtain ⟨v, hv⟩ := Part1Proof.exists_phased s y z
  have hnorm : ∀ᵐ k ∂dbar, ‖v k‖ = ‖z k‖ := by
    filter_upwards [hv] with k hk
    rw [hk, norm_mul, Part1Proof.norm_onePhase, one_mul]
  have hn : ‖v‖ = ‖z‖ := by
    apply le_antisymm
    · apply MeasureTheory.Lp.norm_le_norm_of_ae_le
      exact hnorm.mono fun _ hk => hk.le
    · apply MeasureTheory.Lp.norm_le_norm_of_ae_le
      exact hnorm.mono fun _ hk => hk.ge
  have hflow :
      freeEvolve (-s) (freeTranslate y (coherentState z)) = coherentState v := by
    rw [Part1Proof.flow_eq]
    exact StrongProof.mulFam_coherent (Part1Proof.isMul_flow s y)
      (Part1Proof.norm_onePhase s y) (fun _ _ => rfl) hv
  have hinner :
      fockInner (coherentState z) (coherentState v) =
        Complex.exp
          (⟪z, v⟫_ℂ - (‖z‖ ^ 2 : ℝ) / 2 - (‖v‖ ^ 2 : ℝ) / 2) := by
    simpa only [StaticProof.fvec_coe] using
      ((StaticProof.fockInner_coe (StaticProof.fvec z) (StaticProof.fvec v)).trans
        (StaticProof.inner_fvec z v))
  have hphase :
      (∫ q, coherentLawPhase s y q
        ∂((dbar.withDensity fun k => ‖z k‖ₑ ^ 2).map energyMomentum)) =
          ⟪z, v⟫_ℂ :=
    Part1Proof.integral_onePhase z s y hv
  rw [hflow, hinner, hn, hphase]
  congr 1
  ring

/-- The joint energy and momentum law of a coherent state is the law of the Poisson sum. -/
theorem coherent_law (z : Lp ℂ 2 dbar) (s : ℝ) (y : Fin 3 → ℝ) :
    fockInner (coherentState z) (freeEvolve (-s) (freeTranslate y (coherentState z))) =
      ∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I)
        ∂poissonSum ((dbar.withDensity fun k => ‖z k‖ₑ ^ 2).map energyMomentum) := by
  let ν : Measure (ℝ × Mom) :=
    (dbar.withDensity fun k => ‖z k‖ₑ ^ 2).map energyMomentum
  letI : IsFiniteMeasure (dbar.withDensity fun k => ‖z k‖ₑ ^ 2) :=
    Part1Proof.isFinite_density z
  letI : IsFiniteMeasure ν := by
    dsimp only [ν]
    infer_instance
  have hmass : ν.real Set.univ = ‖z‖ ^ 2 :=
    coherentLaw_density_mass z
  change
    fockInner (coherentState z)
        (freeEvolve (-s) (freeTranslate y (coherentState z))) =
      ∫ q, coherentLawPhase s y q ∂poissonSum ν
  calc
    _ = Complex.exp
        ((∫ q, coherentLawPhase s y q ∂ν) - (‖z‖ ^ 2 : ℝ)) :=
      coherentLaw_overlap z s y
    _ = Complex.exp
        ((∫ q, coherentLawPhase s y q ∂ν) - (ν.real Set.univ : ℂ)) := by
      rw [hmass]
    _ = _ :=
      (poissonSum_integral_character ν (coherentLawPhase s y)
        (coherentLawPhase_continuous s y)
        (coherentLawPhase_norm s y)
        (coherentLawPhase_zero s y)
        (coherentLawPhase_add s y)).symm

namespace Part2Proof

open StaticProof CurrentProof StrongProof Part1Proof DrivenProof

/-- The scalar phase drops out of the characteristic function. -/
theorem driven_law {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (s : ℝ)
    (y : Fin 3 → ℝ) :
    fockInner (drivenLimit f T) (freeEvolve (-s) (freeTranslate y (drivenLimit f T))) =
      ∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I)
        ∂poissonSum ((intensity f T).map energyMomentum) := by
  rw [intensity_eq hf hT, ← coherent_law, flow_eq, flow_eq, drivenLimit, (isMul_flow s y).smul]
  set e := Complex.exp (drivenPhase f T * Complex.I) with he
  have h1 : conj e * e = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he, Complex.norm_exp_ofReal_mul_I]
    simp
  rw [fockInner, fockInner]
  refine tsum_congr fun m => ?_
  rw [Pi.smul_apply, Pi.smul_apply, inner_smul_left, inner_smul_right, ← mul_assoc, h1, one_mul]

/-- The driven states of all gas points, as one family. -/
def drivenFam (f : ℝ → (Fin 3 → ℝ) → ℝ) (T : ℝ) (x : GasPoint) : H (L := x.K) x.N :=
  open Classical in if h : ∃ F, IsDriven x.J x.D f T x.Ω F then h.choose T else 0

theorem drivenFam_eq {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {x : GasPoint}
    {F : ℝ → H (L := x.K) x.N} (hF : IsDriven x.J x.D f T x.Ω F) : drivenFam f T x = F T := by
  have h : ∃ F, IsDriven x.J x.D f T x.Ω F := ⟨F, hF⟩
  rw [drivenFam, dite_eq_left h]
  exact driven_unique x.D hf h.choose_spec hF (Set.right_mem_Icc.2 hT)

theorem drivenFam_strong {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) (hc : CurrentLaw I a) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ}
    (hT : 0 ≤ T) : StrongLim I a (drivenFam f T) (drivenLimit f T) := fun ε hε => by
  obtain ⟨n, c, w, hw, h1, h2⟩ := driven_strong hI hg hs hc hf (Set.right_mem_Icc.2 hT) hε
  refine ⟨n, c, w, hw, h1, ?_⟩
  filter_upwards [h2, Filter.Eventually.filter_mono (posLimit_le I a) hg, eventually_positive I a]
    with x a1 a2 a3
  obtain ⟨F, hF⟩ := exists_driven a2.1 x.D hf hT (ground_mem_physSpace a3.1)
  rw [drivenFam_eq hf hT hF]
  exact a1 F hF

end Part2Proof

open StaticProof CurrentProof Part2Proof in
/-- **Theorem 1.1, part 2**, from the laws in healing units. -/
theorem part2_of_laws {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) (hc : CurrentLaw I a) : Theorem11Part2 I a := by
  intro f hf T hT
  refine ⟨?_, fun g ε hε => ?_, ⟨(limit_energy hf hT).1, fun b => (limit_momentum hf hT b).1⟩,
    fun ε hε => ?_, drivenPhase f T, fun ε hε => ?_⟩
  · rw [gasEventually_iff]
    filter_upwards [hg, eventually_ground I a] with x h1 h2
    exact exists_driven h1.1 x.D hf hT (ground_mem_physSpace h2)
  · refine driven_transfer hI hg hf hT (P := fun _ _ _ J _ _ Φ =>
      |∫ p, g p ∂jointLaw J Φ - ∫ p, g p ∂poissonSum ((intensity f T).map energyMomentum)| < ε) ?_ ?_
    · have := Drag.isFiniteMeasure_intensity hf hT
      have := Drag.isProbabilityMeasure_poissonSum ((intensity f T).map energyMomentum)
      filter_upwards [(drivenFam_strong hI hg hs hc hf hT).jointLaw hI hg hs hc
        (by filter_upwards [Filter.Eventually.filter_mono (posLimit_le I a) hg,
              eventually_positive I a] with x h1 h2
            obtain ⟨F, hF⟩ := exists_driven h1.1 x.D hf hT (ground_mem_physSpace h2.1)
            rw [drivenFam_eq hf hT hF]
            exact driven_mem x.D hf (ground_mem_physSpace h2.1) hF (Set.right_mem_Icc.2 hT))
        (driven_law hf hT) g hε] with x hx F hF
      rwa [drivenFam_eq hf hT hF] at hx
    · intro K _ N J D Ψ Φ θ _ _ hlaw hP
      rw [hlaw]
      exact hP
  · refine driven_transfer hI hg hf hT (P := fun _ _ _ J _ _ Φ =>
      Integrable Prod.fst (jointLaw J Φ) ∧
      |∫ p, p.1 ∂jointLaw J Φ - ∫ k, disp k ∂intensity f T| < ε ∧
      ∀ b, Integrable (fun p : ℝ × Mom => p.2 b) (jointLaw J Φ) ∧
        |∫ p, p.2 b ∂jointLaw J Φ - ∫ k, k b ∂intensity f T| < ε) ?_ ?_
    · exact mean_limits hI hg hs hc hf hT hε
    · intro K _ N J D Ψ Φ θ _ _ hlaw hP
      rw [hlaw]
      exact hP
  · obtain ⟨n, c, w, hw, h1, h2⟩ := driven_strong hI hg hs hc hf (Set.right_mem_Icc.2 hT) hε
    refine ⟨n, c, w, hw, h1, ?_⟩
    refine driven_transfer hI hg hf hT (P := fun _ _ _ _ D Ω Φ => ‖Φ - weylSum D c w Ω‖ < ε) h2 ?_
    intro K _ N J D Ψ Φ θ hθ hθ1 _ hP
    have hB : LinearAux.BM θ := ⟨hθ, 1, fun x => (hθ1 x).le⟩
    have hsub : mulVec θ Φ - mulVec θ (weylSum D c w Ψ) = mulVec θ (Φ - weylSum D c w Ψ) :=
      ((LinearAux.mulOp θ hB).map_sub Φ (weylSum D c w Ψ)).symm
    rw [weylSum_phase hθ hθ1 D c hw, hsub, norm_mulVec_phase hθ hθ1]
    exact hP

end LandauDrag
