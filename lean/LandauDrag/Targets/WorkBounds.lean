-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.WorkAvg
public import LandauDrag.Targets.WorkLimit

@[expose] public section

/-!
# Uniform bounds for the driven state along the gas limit

The energy is bounded, and every field of a test with fixed bounds has a bounded absolute mean, a
Lipschitz mean and a small tail in the driven state, uniformly in time and in the test.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff FourierTransform SchwartzMap

namespace LandauDrag.WorkProof

open CurrentProof StaticProof

/-! ### Second moments of tests with common bounds -/

theorem lp_norm_sq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (F : Lp ℂ 2 ν) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂ν := by
  have h : ((‖F‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖F x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [ofReal_norm_sq, L2.inner_def, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun x => (ofReal_norm_sq (F x)).symm)
  exact_mod_cast h

/-- Plancherel's identity for a test. -/
theorem plancherel {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    Integrable (fun k => ‖fourier g k‖ ^ 2) dbar ∧
      ∫ k, ‖fourier g k‖ ^ 2 ∂dbar = ∫ x, g x ^ 2 := by
  have hemb : MeasurableEmbedding FreeFourier.scale :=
    FreeFourier.continuous_scale.measurableEmbedding FreeFourier.scale_injective
  have hof : MeasurableEmbedding (WithLp.ofLp : FreeFourier.E3 → Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (FreeFourier.continuous_fourier hg).aestronglyMeasurable).1 (FreeFourier.memLp_fourier hg), ?_⟩
  simp_rw [FreeFourier.fourier_eq hg]
  rw [FreeFourier.measurePreserving_scale.integral_comp hemb
      (fun x => ‖(𝓕 (FreeFourier.schw hg) : 𝓢(FreeFourier.E3, ℂ)) x‖ ^ 2),
    SchwartzMap.integral_norm_sq_fourier,
    ← (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp hof]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [FreeFourier.schw_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_oneParticle_sq {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    ‖oneParticle g‖ ^ 2 ≤ ∫ k, ‖fourier g k‖ ^ 2 ∂dbar := by
  rw [lp_norm_sq]
  refine integral_mono_ae ?_ (plancherel hg).1 ?_
  · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
  · filter_upwards [oneParticle_coe hg] with k hk
    rw [hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : √(struct k) * ‖fourier g k‖ ≤ ‖fourier g k‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (sqrt_struct_le k)
    exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) h1 2

/-- The variance is bounded on tests with common bounds. -/
theorem norm_oneParticle_le {R B : ℝ} {g : (Fin 3 → ℝ) → ℝ} (hg : TestBound R B g) :
    ‖oneParticle g‖ ^ 2 ≤ B ^ 2 * (volume (Metric.closedBall (0 : Fin 3 → ℝ) R)).toReal := by
  refine (norm_oneParticle_sq hg.1).trans ((plancherel hg.1).2.le.trans ?_)
  have hcs : HasCompactSupport fun x => g x ^ 2 :=
    hg.1.2.comp_left (g := fun s : ℝ => s ^ 2) (by simp)
  have hct : Continuous fun x => g x ^ 2 := hg.1.1.continuous.pow 2
  have hsq : Integrable fun x => g x ^ 2 := hct.integrable_of_hasCompactSupport hcs
  have hon : IntegrableOn (fun _ : Fin 3 → ℝ => B ^ 2) (Metric.closedBall 0 R) volume :=
    integrableOn_const measure_closedBall_lt_top.ne enorm_ne_top
  have hind : Integrable ((Metric.closedBall (0 : Fin 3 → ℝ) R).indicator fun _ => B ^ 2) :=
    (integrable_indicator_iff measurableSet_closedBall).2 hon
  refine (integral_mono hsq hind fun x => ?_).trans (le_of_eq ?_)
  · by_cases hx : x ∈ Metric.closedBall (0 : Fin 3 → ℝ) R
    · simp only [Set.indicator_of_mem hx]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg.2.2.1 x) 2
    · have h0 : g x = 0 := hg.2.1 x ((not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h)).trans_le
        (Drag.norm_le_eucl x))
      simp only [Set.indicator_of_notMem hx, h0]
      simp
  · rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm, measureReal_def]

/-- The second moments in the ground state are bounded, uniformly in the test. -/
theorem second_moment {I : Interaction} {a : ℝ} (hs : StaticLaw I a) {R B : ℝ} (hR : 0 < R)
    (hB : 0 < B) : ∃ V, 0 ≤ V ∧ ∀ᶠ x in gasLimit I a, ∀ g, TestBound R B g →
      ‖fieldOp x.D g x.Ω‖ ^ 2 ≤ V := by
  refine ⟨B ^ 2 * (volume (Metric.closedBall (0 : Fin 3 → ℝ) R)).toReal + 1, by positivity, ?_⟩
  filter_upwards [hs R hR B hB 1 one_pos] with x hx g hg
  have h := (hx g hg).2
  rw [groundMean, ← mean_sq x.D hg.1, ← Complex.ofReal_sub, Complex.norm_real] at h
  have h1 := (abs_lt.1 h).2
  linarith [norm_oneParticle_le hg]

/-! ### The weight -/

/-- One weight controls the gradients of all tests with given bounds, and its own gradient. -/
theorem exists_weight {R₁ B₁ : ℝ} (hR : 0 < R₁) :
    ∃ (w : (Fin 3 → ℝ) → ℝ) (R c : ℝ), 0 ≤ c ∧ (∀ v, 0 ≤ w v) ∧ InClass w R c w ∧
      ∀ g, TestBound R₁ B₁ g → InClass w R c g := by
  set β : ContDiffBump (0 : Fin 3 → ℝ) := ⟨R₁, R₁ + 1, hR, by linarith⟩ with hβ
  have hχ : IsTest β := ⟨β.contDiff, β.hasCompactSupport⟩
  obtain ⟨Rχ, -, Bχ, -, hb⟩ := test_bound hχ
  have hw : IsTest fun v => β v ^ 2 :=
    ⟨hχ.1.pow 2, hχ.2.comp_left (g := fun s : ℝ => s ^ 2) (by simp)⟩
  refine ⟨fun v => β v ^ 2, max R₁ Rχ, max (B₁ ^ 2) (4 * Bχ ^ 2), by positivity,
    fun v => sq_nonneg _, ⟨hw, fun v hv => ?_, fun b v => ?_⟩, fun g hg => ⟨hg.1, fun v hv => ?_,
      fun b v => ?_⟩⟩
  · rw [hb.2.1 v ((le_max_right _ _).trans_lt hv), zero_pow two_ne_zero]
  · have h1 : partialD b (fun v => β v ^ 2) v = 2 * β v * partialD b β v := by
      have h2 := ((hχ.1.differentiable (by simp)) v).hasFDerivAt.pow 2
      rw [partialD, h2.fderiv]
      simp [partialD]
    have h3 : partialD b β v ^ 2 ≤ Bχ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb.2.2.2 v b) 2
    rw [h1]
    calc (2 * β v * partialD b β v) ^ 2 = 4 * partialD b β v ^ 2 * β v ^ 2 := by ring
      _ ≤ max (B₁ ^ 2) (4 * Bχ ^ 2) * β v ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (by linarith : 4 * partialD b β v ^ 2 ≤ 4 * Bχ ^ 2).trans (le_max_right _ _)
  · exact hg.2.1 v ((le_max_left _ _).trans_lt hv)
  · by_cases hv : R₁ < eucl v
    · rw [partialD_support hg.2.1 b hv, zero_pow two_ne_zero]; positivity
    · have h1 : β v = 1 := β.one_of_mem_closedBall
        (mem_closedBall_zero_iff.2 ((Drag.norm_le_eucl v).trans (not_lt.1 hv)))
      simp only [h1, one_pow, mul_one]
      refine le_trans ?_ (le_max_left _ _)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg.2.2.2 v b) 2

/-! ### The gas limit -/

/-- What is used about a point of the gas limit. -/
structure Good (x : GasPoint) : Prop where
  regular : x.J.Regular x.K x.N
  compact : IsCompactOperator (LandauDrag.resolvent x.K x.J x.N)
  ground : IsGround x.J x.Ω
  one_le : 1 ≤ x.D
  density : x.D = x.N / x.K ^ 3

theorem eventually_good {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a) :
    ∀ᶠ x in posLimit I a, Good x := by
  have h : ∀ᶠ x in gasLimit I a, Good x := by
    filter_upwards [eventually_regular hI, hg, eventually_ground I a, tendsto_density hI 1]
      with x h1 h2 h3 h4
    exact ⟨h1, h2.1, h3, h4.1.le, h4.2.2.2⟩
  exact h.filter_mono inf_le_left

variable {I : Interaction} {a : ℝ} {f : ℝ → (Fin 3 → ℝ) → ℝ} {T : ℝ}

theorem avg_ground_sq {x : GasPoint} {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    avg (fun y => field x.D g y ^ 2) x.Ω = ‖fieldOp x.D g x.Ω‖ ^ 2 :=
  (norm_sq_avg (Evo.continuous_field x.D hg) x.Ω).symm

/-- The absolute mean of a field, from the smooth truncation at height one. -/
theorem abs_mean_le {x : GasPoint} (hx : Good x) (hf : IsDrive f) (hT : 0 ≤ T)
    {F : ℝ → H (L := x.K) x.N} (hF : IsDriven x.J x.D f T x.Ω F) {w g : (Fin 3 → ℝ) → ℝ}
    {R c M V : ℝ} (hc0 : 0 ≤ c) (hw : IsTest w) (hw0 : ∀ v, 0 ≤ w v) (hg : InClass w R c g)
    (hL : 2 * R < x.K) (hM : ∀ t ∈ Set.Icc 0 T, ∫ q, q.1 ∂jointLaw x.J (F t) ≤ M)
    (hA : ∀ t ∈ Set.Icc 0 T, avg (countA w x.D) (F t) ≤ M)
    (hV : ‖fieldOp x.D g x.Ω‖ ^ 2 ≤ V) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    avg (fun y => |field x.D g y|) (F t) ≤ 1 + V + 2 * (√M * √(3 * c * M)) * T := by
  have hD0 : 0 < x.D := zero_lt_one.trans_le hx.one_le
  have hX := Evo.continuous_field (L := x.K) (N := x.N) x.D hg.test
  have hAc := continuous_countA (L := x.K) (N := x.N) hw x.D
  have hd1 := (continuous_trunc' one_pos).comp hX
  have hG : ∀ t ∈ Set.Icc 0 T,
      avg (fun y => trunc' 1 (field x.D g y) ^ 2 * countA w x.D y) (F t) ≤ M := fun t ht =>
    (avg_mono ((hd1.pow 2).mul hAc) hAc (fun y => mul_le_of_le_one_left
      (countA_nonneg hw0 hD0 y) (trunc'_sq_le_one one_pos _)) _).trans (hA t ht)
  have h1 := flux_const hx.compact hD0 hf hx.ground hF hc0 hw hg hL (hasDerivAt_trunc one_pos)
    (continuous_trunc 1) (continuous_trunc' one_pos) hM hG le_rfl ht.1 ht.2
  rw [driven_zero hx.ground hF hT, sub_zero] at h1
  have hnorm : ‖F t‖ = 1 := by
    rw [driven_norm hx.compact x.D hf (ground_mem_physSpace hx.ground) hF ht, hx.ground.1]
  have htc : Continuous fun y : Config x.K x.N => trunc 1 (field x.D g y) :=
    (continuous_trunc 1).comp hX
  have h2 : avg (fun y => trunc 1 (field x.D g y)) x.Ω ≤ V := by
    have h3 : Continuous fun y : Config x.K x.N => (2 * 1 : ℝ)⁻¹ * field x.D g y ^ 2 :=
      continuous_const.mul (hX.pow 2)
    refine (avg_mono htc h3 (fun y => trunc_le one_pos _) _).trans ?_
    rw [avg_mul, avg_ground_sq hg.test]
    have := sq_nonneg ‖fieldOp x.D g x.Ω‖
    linarith
  have h4 : avg (fun y => |field x.D g y|) (F t) ≤
      avg (fun y => trunc 1 (field x.D g y)) (F t) + 1 := by
    have h5 : avg (fun y => trunc 1 (field x.D g y) + 1) (F t) =
        avg (fun y => trunc 1 (field x.D g y)) (F t) + 1 := by
      rw [avg_add htc continuous_const, avg_const, hnorm]; ring
    rw [← h5]
    refine avg_mono hX.abs (htc.add continuous_const) (fun y => ?_) _
    have h6 := (le_max_left _ _).trans (le_trunc one_pos (field x.D g y))
    change |field x.D g y| ≤ trunc 1 (field x.D g y) + 1
    linarith
  have h7 := (abs_le.1 h1).2
  have h8 : 2 * (√M * √(3 * c * M)) * t ≤ 2 * (√M * √(3 * c * M)) * T :=
    mul_le_mul_of_nonneg_left ht.2 (by positivity)
  linarith

/-- **Uniform bounds in the driven state.** -/
theorem apriori (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a) (hf : IsDrive f)
    (hT : 0 ≤ T) {R₁ B₁ : ℝ} (hR : 0 < R₁) (hB : 0 < B₁) :
    ∃ C, 0 < C ∧ ∀ᶠ x in posLimit I a, Good x ∧ ∀ F, IsDriven x.J x.D f T x.Ω F →
      (∀ t ∈ Set.Icc 0 T, ∫ q, q.1 ∂jointLaw x.J (F t) ≤ C) ∧ ∀ g, TestBound R₁ B₁ g →
        (∀ t ∈ Set.Icc 0 T, avg (fun y => |field x.D g y|) (F t) ≤ C) ∧
        (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
          |avg (field x.D g) (F t) - avg (field x.D g) (F s)| ≤ C * (t - s)) ∧
        ∀ ρ, 0 < ρ → ∀ t ∈ Set.Icc 0 T, avg (fun y => max (|field x.D g y| - ρ) 0) (F t) ≤
          C * ρ⁻¹ + C * √(C * ρ⁻¹ + C * (√x.D)⁻¹) := by
  obtain ⟨Rf, hRf, Bf, hBf, hfb⟩ := drive_testBound hf T
  have hmono : ∀ {R B R' B' : ℝ} {g : (Fin 3 → ℝ) → ℝ}, R ≤ R' → B ≤ B' → TestBound R B g →
      TestBound R' B' g := fun h1 h2 h => ⟨h.1, fun v hv => h.2.1 v (h1.trans_lt hv),
    fun v => (h.2.2.1 v).trans h2, fun v b => (h.2.2.2 v b).trans h2⟩
  obtain ⟨w, R, c, hc0, hw0, hww, hclass⟩ :=
    exists_weight (R₁ := max R₁ Rf) (B₁ := max B₁ Bf) (by positivity)
  have hw := hww.test
  obtain ⟨V₁, hV₁, h1⟩ := second_moment hs hR hB
  obtain ⟨Rw, hRw, Bw, hBw, hwb⟩ := test_bound hw
  obtain ⟨V₂, hV₂, h2⟩ := second_moment hs hRw hBw
  set V : ℝ := V₁ + V₂ with hV
  set m : ℝ := ∫ v, w v with hm
  have hm0 : 0 ≤ m := integral_nonneg hw0
  set M : ℝ := m * Real.exp (2 * √(3 * c) * T) with hMdef
  have hM0 : 0 ≤ M := by positivity
  set K₁ : ℝ := 2 * (√M * √(3 * c * M)) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set M₁ : ℝ := 1 + V + K₁ * T with hM₁
  have hV0 : 0 ≤ V := add_nonneg hV₁ hV₂
  have hKT : 0 ≤ K₁ * T := mul_nonneg hK₁0 hT
  have hM₁0 : 0 ≤ M₁ := by positivity
  set K₂ : ℝ := 2 * √M * √(3 * c) * T with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hmM : 0 ≤ m * M₁ := mul_nonneg hm0 hM₁0
  set C : ℝ := 1 + M + M₁ + K₁ + V + K₂ + m * M₁ with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, ?_⟩
  filter_upwards [eventually_good hI hg, h1.filter_mono inf_le_left, h2.filter_mono inf_le_left,
    (tendsto_density hI (2 * R)).filter_mono inf_le_left] with x hx hx1 hx2 hx3
  have hL : 2 * R < x.K := hx3.2.1
  have hD0 : 0 < x.D := zero_lt_one.trans_le hx.one_le
  refine ⟨hx, fun F hF => ?_⟩
  -- the energy and the count
  have hea : ∀ t ∈ Set.Icc 0 T, ∫ q, q.1 ∂jointLaw x.J (F t) + avg (countA w x.D) (F t) ≤ M :=
    fun t ht => growth_bound hx.regular hx.compact hx.one_le hx.density hf hx.ground hF hT hc0 hww
      hw0 (fun s hs' => hclass _ (hmono (le_max_right _ _) (le_max_right _ _) (hfb s hs'))) hL ht
  have he0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ ∫ q, q.1 ∂jointLaw x.J (F t) := fun t ht => by
    obtain ⟨e, G, -, -, he, -, -⟩ := energy_growth hx.compact hf hx.ground hF hT
    rw [← (he t ht).2]; exact (he t ht).1
  have hA0 : ∀ Φ : H (L := x.K) x.N, 0 ≤ avg (countA w x.D) Φ := fun Φ =>
    avg_nonneg (countA_nonneg hw0 hD0) Φ
  have hM : ∀ t ∈ Set.Icc 0 T, ∫ q, q.1 ∂jointLaw x.J (F t) ≤ M := fun t ht => by
    linarith [hea t ht, hA0 (F t)]
  have hA : ∀ t ∈ Set.Icc 0 T, avg (countA w x.D) (F t) ≤ M := fun t ht => by
    linarith [hea t ht, he0 t ht]
  have hAc := continuous_countA (L := x.K) (N := x.N) hw x.D
  refine ⟨fun t ht => (hM t ht).trans (by rw [hC]; linarith), fun g hgb => ?_⟩
  have hgc : InClass w R c g := hclass g (hmono (le_max_left _ _) (le_max_left _ _) hgb)
  have hX := Evo.continuous_field (L := x.K) (N := x.N) x.D hgc.test
  have hXw := Evo.continuous_field (L := x.K) (N := x.N) x.D hw
  have habs : ∀ t ∈ Set.Icc 0 T, avg (fun y => |field x.D g y|) (F t) ≤ M₁ := fun t ht =>
    abs_mean_le hx hf hT hF hc0 hw hw0 hgc hL hM hA ((hx1 g hgb).trans (by rw [hV]; linarith)) ht
  have habsw : ∀ t ∈ Set.Icc 0 T, avg (fun y => |field x.D w y|) (F t) ≤ M₁ := fun t ht =>
    abs_mean_le hx hf hT hF hc0 hw hw0 hww hL hM hA ((hx2 w hwb).trans (by rw [hV]; linarith)) ht
  refine ⟨fun t ht => (habs t ht).trans (by rw [hC]; linarith), fun s t hs' hst ht => ?_,
    fun ρ hρ t ht => ?_⟩
  · -- the Lipschitz bound
    have hid : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r) ((fun _ => 1) r) r := fun r => hasDerivAt_id r
    have h3 := flux_const hx.compact hD0 hf hx.ground hF hc0 hw hgc hL hid continuous_id
      continuous_const hM (fun t ht => by simpa only [one_pow, one_mul] using hA t ht) hs' hst ht
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hst))
    rw [hC]; linarith
  · -- the tail
    have hs0 : 0 ≤ (√x.D)⁻¹ := by positivity
    have hd := (continuous_trunc' hρ).comp hX
    set G : ℝ := m * M₁ * ρ⁻¹ + M₁ * (√x.D)⁻¹ with hGdef
    have hG : ∀ t ∈ Set.Icc 0 T,
        avg (fun y => trunc' ρ (field x.D g y) ^ 2 * countA w x.D y) (F t) ≤ G := fun t ht => by
      have c1 : Continuous fun y : Config x.K x.N => m * ρ⁻¹ * |field x.D g y| :=
        continuous_const.mul hX.abs
      have c2 : Continuous fun y : Config x.K x.N => (√x.D)⁻¹ * |field x.D w y| :=
        continuous_const.mul hXw.abs
      refine (avg_mono ((hd.pow 2).mul hAc) (c1.add c2) (fun y => ?_) _).trans ?_
      · change trunc' ρ (field x.D g y) ^ 2 * countA w x.D y ≤
          m * ρ⁻¹ * |field x.D g y| + (√x.D)⁻¹ * |field x.D w y|
        rw [countA_eq w hD0]
        have e1 := trunc'_sq_le hρ (field x.D g y)
        have e2 := trunc'_sq_le_one hρ (field x.D g y)
        have e3 := sq_nonneg (trunc' ρ (field x.D g y))
        have e4 : (2 * ρ)⁻¹ * |field x.D g y| ≤ ρ⁻¹ * |field x.D g y| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact inv_anti₀ hρ (by linarith)
        have e5 : trunc' ρ (field x.D g y) ^ 2 * ((√x.D)⁻¹ * field x.D w y) ≤
            (√x.D)⁻¹ * |field x.D w y| := by
          have e6 : (√x.D)⁻¹ * field x.D w y ≤ (√x.D)⁻¹ * |field x.D w y| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hs0
          have e7 : 0 ≤ (√x.D)⁻¹ * |field x.D w y| := by positivity
          calc _ ≤ trunc' ρ (field x.D g y) ^ 2 * ((√x.D)⁻¹ * |field x.D w y|) :=
                mul_le_mul_of_nonneg_left e6 e3
            _ ≤ 1 * ((√x.D)⁻¹ * |field x.D w y|) := mul_le_mul_of_nonneg_right e2 e7
            _ = _ := one_mul _
        have e8 : trunc' ρ (field x.D g y) ^ 2 * m ≤ m * ρ⁻¹ * |field x.D g y| := by
          calc _ ≤ ρ⁻¹ * |field x.D g y| * m := mul_le_mul_of_nonneg_right (e1.trans e4) hm0
            _ = _ := by ring
        rw [mul_add]
        linarith
      · have e1 : avg (fun y => m * ρ⁻¹ * |field x.D g y| + (√x.D)⁻¹ * |field x.D w y|) (F t) =
            m * ρ⁻¹ * avg (fun y => |field x.D g y|) (F t) +
              (√x.D)⁻¹ * avg (fun y => |field x.D w y|) (F t) := by
          rw [avg_add c1 c2, avg_mul, avg_mul]
        refine e1.le.trans ?_
        have e2 := mul_le_mul_of_nonneg_left (habs t ht) (by positivity : 0 ≤ m * ρ⁻¹)
        have e3 := mul_le_mul_of_nonneg_left (habsw t ht) hs0
        rw [hGdef]
        linarith
    have h3 := flux_const hx.compact hD0 hf hx.ground hF hc0 hw hgc hL (hasDerivAt_trunc hρ)
      (continuous_trunc ρ) (continuous_trunc' hρ) hM hG le_rfl ht.1 ht.2
    rw [driven_zero hx.ground hF hT, sub_zero] at h3
    have htc : Continuous fun y : Config x.K x.N => trunc ρ (field x.D g y) :=
      (continuous_trunc ρ).comp hX
    have h4 : avg (fun y => trunc ρ (field x.D g y)) x.Ω ≤ V * ρ⁻¹ := by
      have c3 : Continuous fun y : Config x.K x.N => (2 * ρ)⁻¹ * field x.D g y ^ 2 :=
        continuous_const.mul (hX.pow 2)
      refine (avg_mono htc c3 (fun y => trunc_le hρ _) _).trans ?_
      rw [avg_mul, avg_ground_sq hgc.test, mul_comm]
      have e1 : ‖fieldOp x.D g x.Ω‖ ^ 2 ≤ V := (hx1 g hgb).trans (by rw [hV]; linarith)
      exact mul_le_mul e1 (inv_anti₀ hρ (by linarith)) (by positivity) hV0
    have h5 : avg (fun y => max (|field x.D g y| - ρ) 0) (F t) ≤
        avg (fun y => trunc ρ (field x.D g y)) (F t) :=
      avg_mono ((hX.abs.sub continuous_const).max continuous_const) htc
        (fun y => le_trunc hρ _) _
    have hG0 : 0 ≤ G := by positivity
    have hGC : G ≤ C * ρ⁻¹ + C * (√x.D)⁻¹ := by
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (mul_le_mul_of_nonneg_right ?_ hs0)
      · rw [hC]; linarith
      · rw [hC]; linarith
    have h6 : 2 * (√M * √(3 * c * G)) * t ≤ C * √(C * ρ⁻¹ + C * (√x.D)⁻¹) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 3 * c)]
      calc 2 * (√M * (√(3 * c) * √G)) * t ≤ 2 * (√M * (√(3 * c) * √G)) * T :=
            mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = K₂ * √G := by rw [hK₂]; ring
        _ ≤ C * √(C * ρ⁻¹ + C * (√x.D)⁻¹) :=
            mul_le_mul (by rw [hC]; linarith) (Real.sqrt_le_sqrt hGC) (Real.sqrt_nonneg _) hC0.le
    have h7 : V * ρ⁻¹ ≤ C * ρ⁻¹ :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by positivity)
    have h8 := (abs_le.1 h3).2
    linarith

/-- The tails are small, uniformly in the test and in time. -/
theorem tail_small (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a) (hf : IsDrive f)
    (hT : 0 ≤ T) {R₁ B₁ : ℝ} (hR : 0 < R₁) (hB : 0 < B₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ, 0 < ρ ∧ ∀ᶠ x in posLimit I a, ∀ F, IsDriven x.J x.D f T x.Ω F → ∀ g, TestBound R₁ B₁ g →
      ∀ t ∈ Set.Icc 0 T, avg (fun y => max (|field x.D g y| - ρ) 0) (F t) ≤ ε := by
  obtain ⟨C, hC, h⟩ := apriori hI hg hs hf hT hR hB
  have hlim : Tendsto (fun ρ : ℝ => C * ρ⁻¹ + C * √(C * ρ⁻¹ + C * ρ⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ => C * ρ⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul C
    have h2 := h1.add (((h1.add h1).sqrt).const_mul C)
    simpa using h2
  obtain ⟨ρ, h1, h2⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
  have hρ : 0 < ρ := zero_lt_one.trans_le h2
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [h, (tendsto_density hI (ρ ^ 2)).filter_mono inf_le_left] with x hx hx' F hF g hgb t ht
  refine (((hx.2 F hF).2 g hgb).2.2 ρ hρ t ht).trans (le_trans ?_ h1.le)
  have h3 : (√x.D)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ (Real.le_sqrt_of_sq_le hx'.1.le)
  have h4 : C * ρ⁻¹ + C * (√x.D)⁻¹ ≤ C * ρ⁻¹ + C * ρ⁻¹ := by
    have := mul_le_mul_of_nonneg_left h3 hC.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) hC.le
  linarith

end LandauDrag.WorkProof
