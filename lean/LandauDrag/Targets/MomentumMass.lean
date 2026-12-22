-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CurrentSetup
public import LandauDrag.Targets.DragFourier
public import LandauDrag.Targets.FreeFourier

@[expose] public section

/-!
# The momentum density of the limiting field

The density `n = (S + S⁻¹ - 2) / 4 = ((S - 1) / (2 √S))²` with respect to `dk / (2π)³` has the total
mass `8 / (3 √π)`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.MomentumProof

/-- The factor `(S - 1) / (2 √S)`. -/
def coef (k : Mom) : ℝ := (struct k - 1) / (2 * √(struct k))

/-- The momentum density. -/
def dens (k : Mom) : ℝ := coef k ^ 2

theorem dens_nonneg (k : Mom) : 0 ≤ dens k := sq_nonneg _

theorem measurable_coef : Measurable coef :=
  (FreeFourier.measurable_struct.sub_const 1).div (FreeFourier.measurable_struct.sqrt.const_mul 2)

theorem measurable_dens : Measurable dens := measurable_coef.pow_const 2

/-- The density as a function of the length, times `r²`. -/
def radDens (r : ℝ) : ℝ := (r * (2 * r ^ 2 + soundSpeed ^ 2) / speedB r - 2 * r ^ 2) / 4

/-- The primitive of `radDens`. -/
def radPrim (r : ℝ) : ℝ :=
  (2 / 3 * speedB r ^ 3 - soundSpeed ^ 2 * speedB r - 2 / 3 * r ^ 3) / 4

theorem sq_mul_dens {k : Mom} (hk : 0 < eucl k) : eucl k ^ 2 * dens k = radDens (eucl k) := by
  have hB := Drag.speedB_pos (eucl k)
  have hs : 0 < struct k := by rw [Drag.struct_eq]; positivity
  have h1 : dens k = (struct k - 1) ^ 2 / (4 * struct k) := by
    rw [dens, coef, div_pow, mul_pow, Real.sq_sqrt hs.le]; norm_num
  have h2 := Drag.speedB_sq (eucl k)
  rw [h1, Drag.struct_eq, radDens]
  set r := eucl k
  set b := speedB r
  have h3 : soundSpeed ^ 2 = b ^ 2 - r ^ 2 := by linarith
  rw [h3]
  field_simp
  ring

theorem hasDerivAt_speedB (r : ℝ) : HasDerivAt speedB (r / speedB r) r := by
  have h0 : r ^ 2 + soundSpeed ^ 2 ≠ 0 := by
    have := Drag.soundSpeed_pos; positivity
  have h1 := (((hasDerivAt_id r).pow 2).add_const (soundSpeed ^ 2)).sqrt h0
  refine h1.congr_deriv ?_
  change _ = r / √(r ^ 2 + soundSpeed ^ 2)
  simp only [id, Nat.cast_ofNat, mul_one, Nat.add_one_sub_one, pow_one]
  rw [mul_div_mul_left _ _ two_ne_zero]
  rfl

theorem hasDerivAt_radPrim (r : ℝ) : HasDerivAt radPrim (radDens r) r := by
  have hB := Drag.speedB_pos r
  have h1 := hasDerivAt_speedB r
  have h2 := ((((h1.pow 3).const_mul (2 / 3)).sub (h1.const_mul (soundSpeed ^ 2))).sub
    (((hasDerivAt_id r).pow 3).const_mul (2 / 3))).div_const 4
  refine h2.congr_deriv ?_
  have h3 := Drag.speedB_sq r
  have h4 : soundSpeed ^ 2 = speedB r ^ 2 - r ^ 2 := by linarith
  simp only [id, radDens]
  rw [h4]
  push_cast
  field_simp
  ring

theorem radDens_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radDens r := by
  have hB := Drag.speedB_pos r
  have h3 := Drag.speedB_sq r
  have h4 : soundSpeed ^ 2 = speedB r ^ 2 - r ^ 2 := by linarith
  have h5 : radDens r = r * (speedB r - r) ^ 2 / speedB r / 4 := by
    rw [radDens, h4]; field_simp; ring
  rw [h5]; positivity

/-- The primitive tends to zero at infinity. -/
theorem tendsto_radPrim : Tendsto radPrim atTop (𝓝 0) := by
  have hc := Drag.soundSpeed_pos
  -- `b - r = c² / (b + r)` gives `radPrim r = -(b - r)² (b + 2 r) / 12`
  have h1 : ∀ r, 0 < r → |radPrim r| ≤ soundSpeed ^ 4 / r := fun r hr => by
    have hB := Drag.speedB_pos r
    have hle := Drag.le_speedB r
    have h3 := Drag.speedB_sq r
    have h4 : soundSpeed ^ 2 = speedB r ^ 2 - r ^ 2 := by linarith
    have h5 : radPrim r = -((speedB r - r) ^ 2 * (speedB r + 2 * r) / 12) := by
      rw [radPrim, h4]; ring
    have h6 : (speedB r - r) * (speedB r + r) = soundSpeed ^ 2 := by rw [h4]; ring
    rw [h5, abs_neg, abs_of_nonneg (by positivity), le_div_iff₀ hr]
    have h7 : soundSpeed ^ 4 = ((speedB r - r) * (speedB r + r)) ^ 2 := by rw [h6]; ring
    rw [h7]
    have h8 : (speedB r + 2 * r) / 12 * r ≤ (speedB r + r) ^ 2 := by nlinarith
    calc (speedB r - r) ^ 2 * (speedB r + 2 * r) / 12 * r
        = (speedB r - r) ^ 2 * ((speedB r + 2 * r) / 12 * r) := by ring
      _ ≤ (speedB r - r) ^ 2 * (speedB r + r) ^ 2 :=
          mul_le_mul_of_nonneg_left h8 (sq_nonneg _)
      _ = _ := by ring
  refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono h1) ?_
  exact tendsto_const_nhds.div_atTop tendsto_id

theorem radPrim_zero : radPrim 0 = -(soundSpeed ^ 3 / 12) := by
  have h : speedB 0 = soundSpeed := by
    rw [speedB, zero_pow two_ne_zero, zero_add, Real.sqrt_sq Drag.soundSpeed_pos.le]
  rw [radPrim, h]; ring

theorem integrableOn_radDens : IntegrableOn radDens (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hasDerivAt_radPrim r)
    (fun _ hr => radDens_nonneg (le_of_lt hr)) tendsto_radPrim

theorem integral_radDens : ∫ r in Set.Ioi 0, radDens r = soundSpeed ^ 3 / 12 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hasDerivAt_radPrim r)
    (fun _ hr => radDens_nonneg (le_of_lt hr)) tendsto_radPrim, radPrim_zero]
  ring

/-- The density as a function on Euclidean space. -/
def densE (r : ℝ) : ℝ := radDens r / r ^ 2

theorem dens_ae : ∀ᵐ k ∂(volume : Measure Mom), dens k = densE ‖(WithLp.toLp 2 k : FreeFourier.E3)‖ := by
  have h0 : ∀ᵐ k ∂(volume : Measure Mom), k ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with k hk
  have h1 := FreeFourier.eucl_pos hk
  have h2 : ‖(WithLp.toLp 2 k : FreeFourier.E3)‖ = eucl k := by
    rw [EuclideanSpace.norm_eq, eucl]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by simp
  rw [h2, densE, ← sq_mul_dens h1]
  field_simp

theorem integral_dens_volume : Integrable dens (volume : Measure Mom) ∧
    ∫ k : Mom, dens k = Real.pi * soundSpeed ^ 3 / 3 := by
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin 3 → ℝ) → FreeFourier.E3) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  have hrank : Module.finrank ℝ FreeFourier.E3 = 3 := finrank_euclideanSpace_fin
  have hcongr : Set.EqOn (fun r : ℝ => r ^ (Module.finrank ℝ FreeFourier.E3 - 1) • densE r) radDens
      (Set.Ioi 0) := fun r hr => by
    have hr' : (0 : ℝ) < r := hr
    simp only [hrank, densE, smul_eq_mul]
    norm_num
    field_simp
  have hint : Integrable (fun x : FreeFourier.E3 => densE ‖x‖) := by
    rw [integrable_fun_norm_addHaar volume]
    exact integrableOn_radDens.congr_fun hcongr.symm measurableSet_Ioi
  constructor
  · refine ((hmp.integrable_comp_emb hemb).2 hint).congr ?_
    filter_upwards [dens_ae] with k hk
    exact hk.symm
  · rw [integral_congr_ae dens_ae, hmp.integral_comp hemb (fun x : FreeFourier.E3 => densE ‖x‖),
      integral_fun_norm_addHaar volume densE, setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_radDens, hrank]
    have hball : (volume : Measure FreeFourier.E3).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
      rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
      simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    rw [hball]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

theorem integrable_dens : Integrable dens dbar :=
  integral_dens_volume.1.smul_measure_nnreal

/-- The total mass `8 / (3 √π)`. -/
theorem integral_dens : ∫ k, dens k ∂dbar = 8 / (3 * √Real.pi) := by
  have hpi := Real.pi_pos
  have hs : 0 < √Real.pi := Real.sqrt_pos.2 hpi
  have h1 : Real.pi = √Real.pi ^ 2 := (Real.sq_sqrt hpi.le).symm
  rw [dbar, integral_smul_nnreal_measure, integral_dens_volume.2, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (by positivity), soundSpeed]
  set s := √Real.pi
  rw [h1]
  field_simp
  ring

end LandauDrag.MomentumProof
