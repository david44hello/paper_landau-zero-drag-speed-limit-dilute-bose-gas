-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Strong
public import LandauDrag.Targets.WeakChar

@[expose] public section

/-!
# Tools for the first part of Theorem 1.1

Measures with the same characteristic function, multiplication by a measurable phase, functions of
the momenta on field vectors, and the law of one excitation.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

namespace LandauDrag.Part1Proof

open StaticProof CurrentProof StrongProof

/-- A finite measure on energy and momentum is determined by its characteristic function. -/
theorem measure_ext {μ ν : Measure (ℝ × Mom)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (s : ℝ) (y : Fin 3 → ℝ),
      ∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I) ∂μ =
        ∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I) ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have h1 := WeakChar.weak_of_char_aux (ι := Unit) (l := ⊤) (μ := fun _ => μ) (ν := ν)
    (Eventually.of_forall fun _ => inferInstance) (fun ε hε => ?_)
    (fun s y => by rw [h s y]; exact tendsto_const_nhds) g
  · exact tendsto_nhds_unique tendsto_const_nhds h1
  · have h2 := tendsto_measure_norm_gt_of_isTightMeasureSet (isTightMeasureSet_singleton (μ := μ))
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at h2
    obtain ⟨R, hR⟩ := (h2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
    exact ⟨R, Eventually.of_forall fun _ => hR.le⟩

/-- Multiplication by a measurable phase keeps inner products. -/
theorem inner_phase {K : ℝ} [Fact (0 < K)] {N : ℕ} {θ : Config K N → ℂ} (hθ : Measurable θ)
    (hθ1 : ∀ x, ‖θ x‖ = 1) (Φ Ψ : H (L := K) N) : ⟪mulVec θ Φ, mulVec θ Ψ⟫_ℂ = ⟪Φ, Ψ⟫_ℂ := by
  have hb : ∀ x, ‖θ x‖ ≤ 1 := fun x => (hθ1 x).le
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulVec_coe hθ hb Φ, mulVec_coe hθ hb Ψ] with x h1 h2
  have h3 : θ x * conj (θ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ1]; simp
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  linear_combination (Ψ x * conj (Φ x)) * h3

theorem isFinite_jointLaw {K : ℝ} [Fact (0 < K)] {N : ℕ} {J : Interaction}
    (hc : IsCompactOperator (LandauDrag.resolvent K J N)) {Φ : H (L := K) N}
    (hΦ : Φ ∈ physSpace K J N) : IsFiniteMeasure (LandauDrag.jointLaw J Φ) :=
  ⟨by rw [jointLaw_univ hc hΦ]; exact ENNReal.pow_lt_top enorm_lt_top⟩

/-- A product of phases acts on field vectors through the one-particle vector. -/
theorem mulOp_xvec {β : Multiplier} {C : ℝ} (h : IsMul β C) (hC : C ≤ 1) {θ : Mom → ℂ}
    (hθ : ∀ k, ‖θ k‖ = 1) (hβ : ∀ m k, β m k = ∏ j, θ (k j)) {u v : Lp ℂ 2 dbar}
    (hv : (v : Mom → ℂ) =ᵐ[dbar] fun k => θ k * u k) : mulOp h (xvec u) = xvec v := by
  have hn : ‖v‖ = ‖u‖ := by
    refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_) <;>
    · filter_upwards [hv] with k hk
      rw [hk, norm_mul, hθ, one_mul]
  have hz : ∀ r : ℂ, mulOp h (fvec (r • u)) = fvec (r • v) := fun r => by
    refine lp.ext (mulFam_coherent h hθ hβ ?_)
    filter_upwards [hv, Lp.coeFn_smul r u, Lp.coeFn_smul r v] with k h1 h2 h3
    rw [h3, h2, Pi.smul_apply, Pi.smul_apply, h1, smul_eq_mul, smul_eq_mul]
    ring
  have key : ∀ t : ℝ, 0 < t → ‖mulOp h (xvec u) - xvec v‖ ≤ t * (2 * ‖u‖ ^ 2) := fun t ht => by
    have b1 := norm_quot_sub_xvec ht.ne' u
    have b2 := norm_quot_sub_xvec ht.ne' v
    rw [hn] at b2
    set r : ℂ := (2 * Complex.I * t)⁻¹ with hr
    set A : FockSpace := r • (fvec (Complex.I • (t : ℂ) • u) - fvec (Complex.I • ((-t : ℝ) : ℂ) • u))
    set A' : FockSpace := r • (fvec (Complex.I • (t : ℂ) • v) - fvec (Complex.I • ((-t : ℝ) : ℂ) • v))
    have e1 : mulOp h A = A' := by
      change mulOp h (r • (_ - _)) = r • (_ - _)
      rw [map_smul, map_sub, smul_smul, smul_smul, hz, hz, ← smul_smul, ← smul_smul]
    have e2 : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ t ^ 2 * ‖u‖ ^ 4 → x ≤ t * ‖u‖ ^ 2 := fun x _ h => by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc x ^ 2 ≤ t ^ 2 * ‖u‖ ^ 4 := h
        _ = (t * ‖u‖ ^ 2) ^ 2 := by ring
    have c1 : ‖mulOp h (xvec u) - A'‖ ≤ t * ‖u‖ ^ 2 := by
      rw [← e1, ← map_sub, ← norm_neg, ← map_neg, neg_sub]
      refine (norm_mulOp_le h _).trans ((mul_le_of_le_one_left (norm_nonneg _) hC).trans ?_)
      exact e2 _ (norm_nonneg _) b1
    calc ‖mulOp h (xvec u) - xvec v‖ = ‖(mulOp h (xvec u) - A') + (A' - xvec v)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith [e2 _ (norm_nonneg _) b2]
  have h0 : ‖mulOp h (xvec u) - xvec v‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine (key (ε / (2 * ‖u‖ ^ 2 + 1)) (by positivity)).trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- The one-particle phase `e^{i(s E + y · k)}`. -/
def onePhase (s : ℝ) (y : Fin 3 → ℝ) (k : Mom) : ℂ :=
  Complex.exp ((s * disp k + ∑ b, y b * k b : ℝ) * Complex.I)

theorem norm_onePhase (s : ℝ) (y : Fin 3 → ℝ) (k : Mom) : ‖onePhase s y k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem measurable_onePhase (s : ℝ) (y : Fin 3 → ℝ) : Measurable (onePhase s y) := by
  have h := FreeFourier.continuous_disp
  unfold onePhase
  exact Continuous.measurable (by fun_prop)

/-- The multiplier of evolution and translation. -/
def flowMul (s : ℝ) (y : Fin 3 → ℝ) : Multiplier := fun _ k => ∏ j, onePhase s y (k j)

theorem isMul_flow (s : ℝ) (y : Fin 3 → ℝ) : IsMul (flowMul s y) 1 where
  meas m := by
    unfold flowMul
    exact Finset.measurable_fun_prod _ fun j _ =>
      (measurable_onePhase s y).comp (measurable_pi_apply j)
  bound m k := by
    rw [flowMul, norm_prod, Finset.prod_congr rfl fun j _ => norm_onePhase s y (k j)]
    simp

theorem flow_eq (s : ℝ) (y : Fin 3 → ℝ) (Ψ : FockFamily) :
    freeEvolve (-s) (freeTranslate y Ψ) = mulFam (flowMul s y) Ψ := by
  have hb : IsMul (funcMul fun e => Complex.exp (-((-s) * e : ℝ) * Complex.I)) 1 :=
    isMul_func (by fun_prop) fun e _ => by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have h1 : freeEvolve (-s) (freeTranslate y Ψ) =
      mulFam (funcMul fun e => Complex.exp (-((-s) * e : ℝ) * Complex.I)) (mulFam (shiftMul y) Ψ) := rfl
  rw [h1, mulFam_mulFam hb (isMul_shift y)]
  congr 1
  funext m k
  rw [funcMul, shiftMul, flowMul]
  simp only [onePhase]
  rw [← Complex.exp_add, ← Complex.exp_sum, ← Finset.sum_mul, ← add_mul]
  congr 2
  have h2 : ∑ j, ∑ b, y b * k j b = ∑ b, y b * ∑ j, k j b := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [← Complex.ofReal_sum, Finset.sum_add_distrib, ← Finset.mul_sum, h2, total]
  push_cast
  ring

/-- The one-particle vector after evolution and translation. -/
theorem exists_phased (s : ℝ) (y : Fin 3 → ℝ) (u : Lp ℂ 2 dbar) :
    ∃ v : Lp ℂ 2 dbar, (v : Mom → ℂ) =ᵐ[dbar] fun k => onePhase s y k * u k :=
  ⟨toL2 dbar _, FreeTensor.toL2_coe (memLp_mul_bounded (measurable_onePhase s y)
    (fun k => (norm_onePhase s y k).le) u)⟩

theorem intensity_one {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    (dbar.withDensity fun k => ENNReal.ofReal (struct k * ‖fourier f k‖ ^ 2)) =
      dbar.withDensity fun k => ‖oneParticle f k‖ₑ ^ 2 := by
  refine withDensity_congr_ae ?_
  filter_upwards [oneParticle_coe hf] with k hk
  rw [hk, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (FreeFourier.struct_nonneg k)]

theorem measurable_energyMomentum : Measurable energyMomentum :=
  FreeFourier.continuous_disp.measurable.prodMk measurable_id

theorem isFinite_density (u : Lp ℂ 2 dbar) :
    IsFiniteMeasure (dbar.withDensity fun k => ‖u k‖ₑ ^ 2) := by
  refine isFiniteMeasure_withDensity ?_
  rw [← enorm_sq_eq_lintegral]
  exact ENNReal.pow_ne_top enorm_ne_top

/-- Integrals of the one-particle phase against `|u|²`. -/
theorem integral_onePhase (u : Lp ℂ 2 dbar) (s : ℝ) (y : Fin 3 → ℝ) {v : Lp ℂ 2 dbar}
    (hv : (v : Mom → ℂ) =ᵐ[dbar] fun k => onePhase s y k * u k) :
    ∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I)
      ∂((dbar.withDensity fun k => ‖u k‖ₑ ^ 2).map energyMomentum) = ⟪u, v⟫_ℂ := by
  rw [integral_map measurable_energyMomentum.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_withDensity_eq_integral_toReal_smul₀ ((Lp.aestronglyMeasurable u).enorm.pow_const 2)
      (Eventually.of_forall fun k => ENNReal.pow_lt_top enorm_lt_top), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv] with k hk
  have h1 : ((‖u k‖ₑ ^ 2).toReal : ℂ) = u k * conj (u k) := by
    rw [ENNReal.toReal_pow, toReal_enorm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hk, RCLike.inner_apply, Complex.real_smul, h1]
  change _ * onePhase s y k = _
  ring

end LandauDrag.Part1Proof
