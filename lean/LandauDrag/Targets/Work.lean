-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Driven
public import LandauDrag.Targets.CurrentIdentity
public import LandauDrag.Targets.WorkIdentity
public import LandauDrag.Targets.WorkLimit
public import LandauDrag.Targets.WorkMean

@[expose] public section

/-!
# Control of the actual work

Section 5.2 of the paper: the identities for energy and momentum at fixed volume, uniform
integrability of the density field in the driven state, and the convergence of the means.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

/-! ### Fixed volume -/

section Fixed

variable {K : ℝ} [Fact (0 < K)] {N : ℕ}

/-- The mean of the density field in the state `Ψ`. -/
def fieldMean (D : ℝ) (g : (Fin 3 → ℝ) → ℝ) (Ψ : H (L := K) N) : ℝ := (⟪Ψ, fieldOp D g Ψ⟫_ℂ).re

/-- The energy of `Ψ` above the ground energy, as the first moment of the joint law. -/
def meanEnergy (I : Interaction) (Ψ : H (L := K) N) : ℝ := ∫ q, q.1 ∂jointLaw I Ψ

/-- **Display (5.4), the work identity**: the energy is finite, and the energy plus the mean of `X(f_t)` is
`∫₀ᵗ ⟨X(∂_s f_s)⟩ ds`. -/
theorem work_identity {I : Interaction} (hI : I.Regular K N)
    (hc : IsCompactOperator (LandauDrag.resolvent K I N)) {D : ℝ} (hD : 0 < D)
    (hN : D = N / K ^ 3) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} {Ω : H (L := K) N}
    (hΩ : IsGround I Ω) {F : ℝ → H (L := K) N} (hF : IsDriven I D f T Ω F) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    Integrable Prod.fst (jointLaw I (F t)) ∧
      meanEnergy I (F t) + fieldMean D (f t) (F t) =
        ∫ s in (0 : ℝ)..t, fieldMean D (fun x => deriv (fun r => f r x) s) (F s) :=
  WorkProof.work hI hc hN hf hΩ hF ht

/-- **Display (5.6), the momentum identity.** -/
theorem momentum_identity {I : Interaction} (hI : I.Regular K N)
    (hc : IsCompactOperator (LandauDrag.resolvent K I N)) {D : ℝ} (hD : 0 < D)
    {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} {Ω : H (L := K) N}
    (hΩ : IsGround I Ω) {F : ℝ → H (L := K) N} (hF : IsDriven I D f T Ω F) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (b : Fin 3) :
    Integrable (fun q : ℝ × Mom => q.2 b) (jointLaw I (F t)) ∧
      ∫ q, q.2 b ∂jointLaw I (F t) =
        -∫ s in (0 : ℝ)..t, fieldMean D (partialD b (f s)) (F s) :=
  WorkProof.momentum_mean hI hc hf hΩ hF ht b

/-- **Display (5.3), the flux bound**, for a smooth function `φ` of one density field with
derivative at most one. -/
theorem flux_bound {I : Interaction} (hI : I.Regular K N)
    (hc : IsCompactOperator (LandauDrag.resolvent K I N)) {D : ℝ} (hD : 0 < D)
    {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} {Ω : H (L := K) N}
    (hΩ : IsPositiveGround I Ω) {F : ℝ → H (L := K) N} (hF : IsDriven I D f T Ω F)
    {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ' : ∀ r, |deriv φ r| ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    |(⟪F t, mulVec (fun x => (φ (field D g x) : ℂ)) (F t)⟫_ℂ).re -
        (⟪F s, mulVec (fun x => (φ (field D g x) : ℂ)) (F s)⟫_ℂ).re| ≤
      2 * ∫ r in s..t, √(meanEnergy I (F r)) *
        √(∑ i, ∑ b, ‖mulVec (fun x => ((deriv φ (field D g x) * (√D)⁻¹ *
          periodize (partialD b g) (x i) : ℝ) : ℂ)) (F r)‖ ^ 2) := by
  have hd : ∀ r, HasDerivAt φ (deriv φ r) r := fun r =>
    ((hφ.differentiable (by simp)) r).hasDerivAt
  have h := WorkProof.flux_bound_fun hc hf hΩ.1 hF hg (D := D) hd hφ.continuous
    (hφ.continuous_deriv (by simp)) hs hst ht
  have hm : ∀ Φ : H (L := K) N, ∑ i, ∑ b, ‖mulVec (fun x => ((deriv φ (field D g x) * (√D)⁻¹ *
      periodize (partialD b g) (x i) : ℝ) : ℂ)) Φ‖ ^ 2 =
      WorkProof.gradMean (fun i b => WorkProof.funC D hg (hφ.continuous_deriv (by simp)) *
        WorkProof.dfield D hg i b) Φ := fun Φ => by
    rw [WorkProof.gradMean]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Evo.mulL_apply]
    congr 3
    funext x
    rw [ContinuousMap.mul_apply, WorkProof.funC_apply, WorkProof.dfield_apply, ← Complex.ofReal_mul,
      mul_assoc]
  simp only [hm]
  exact h

end Fixed

/-! ### Along the gas limit -/

theorem WorkProof.fieldMean_eq {K : ℝ} [Fact (0 < K)] {N : ℕ} (D : ℝ) {g : (Fin 3 → ℝ) → ℝ}
    (hg : IsTest g) (Ψ : H (L := K) N) : fieldMean D g Ψ = WorkProof.avg (field D g) Ψ :=
  congrArg Complex.re (WorkProof.inner_real_eq (Evo.continuous_field D hg) Ψ)

/-- The energy is bounded and the density fields of a drive `g` are uniformly integrable in the
driven state, uniformly in time. -/
theorem driven_bounds {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) :
    (∃ C, ∀ᶠ x in posLimit I a, ∀ F, IsDriven x.J x.D f T x.Ω F → ∀ t ∈ Set.Icc 0 T,
      meanEnergy x.J (F t) ≤ C) ∧
    ∀ g : ℝ → (Fin 3 → ℝ) → ℝ, IsDrive g → ∀ ε > 0, ∃ R : ℝ, ∀ᶠ x in posLimit I a,
      ∀ F, IsDriven x.J x.D f T x.Ω F → ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T,
        (⟪F t, mulVec (fun y => ((max (|field x.D (g r) y| - R) 0 : ℝ) : ℂ)) (F t)⟫_ℂ).re ≤ ε := by
  refine ⟨?_, fun g hg' ε hε => ?_⟩
  · obtain ⟨C, -, h⟩ := WorkProof.apriori hI hg hs hf hT one_pos one_pos
    exact ⟨C, h.mono fun x hx F hF t ht => (hx.2 F hF).1 t ht⟩
  · obtain ⟨R, hR, B, hB, hRB⟩ := WorkProof.drive_testBound hg' T
    obtain ⟨ρ, -, h⟩ := WorkProof.tail_small hI hg hs hf hT hR hB hε
    refine ⟨ρ, h.mono fun x hx F hF t ht r hr => ?_⟩
    have hc : Continuous fun y : Config x.K x.N => max (|field x.D (g r) y| - ρ) 0 :=
      ((Evo.continuous_field x.D (hRB r hr).1).abs.sub continuous_const).max continuous_const
    rw [WorkProof.inner_real_eq hc, Complex.ofReal_re]
    exact hx F hF (g r) (hRB r hr) t ht

/-- **Display (5.5).** The mean of the density field converges, uniformly in time. -/
theorem field_mean {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) (hc : CurrentLaw I a) {f g : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f)
    (hg' : IsDrive g) {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, ∀ F, IsDriven x.J x.D f T x.Ω F → ∀ t ∈ Set.Icc 0 T,
      |fieldMean x.D (g t) (F t) - 2 * (⟪oneParticle (g t), amplitude f t⟫_ℂ).re| < ε := by
  refine (WorkProof.mean_uniform hI hg hs hc hf hg' hT hε).mono fun x hx F hF t ht => ?_
  rw [WorkProof.fieldMean_eq x.D (hg'.isTest ht)]
  exact hx F hF t ht

/-- The work identity of the limiting coherent state. -/
theorem limit_energy {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) :
    Integrable disp (intensity f T) ∧
      ∫ k, disp k ∂intensity f T + 2 * (⟪oneParticle (f T), amplitude f T⟫_ℂ).re =
        ∫ s in (0 : ℝ)..T,
          2 * (⟪oneParticle (fun x => deriv (fun r => f r x) s), amplitude f s⟫_ℂ).re :=
  WorkProof.coherent_work hf hT

/-- The momentum identity of the limiting coherent state. -/
theorem limit_momentum {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T)
    (b : Fin 3) :
    Integrable (fun k : Mom => k b) (intensity f T) ∧
      ∫ k : Mom, k b ∂intensity f T =
        -∫ s in (0 : ℝ)..T, 2 * (⟪oneParticle (partialD b (f s)), amplitude f s⟫_ℂ).re :=
  WorkProof.coherent_momentum hf hT b

/-- **The means converge.** -/
theorem mean_limits {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) (hc : CurrentLaw I a) {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f)
    {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, ∀ F, IsDriven x.J x.D f T x.Ω F →
      Integrable Prod.fst (jointLaw x.J (F T)) ∧
      |∫ q, q.1 ∂jointLaw x.J (F T) - ∫ k, disp k ∂intensity f T| < ε ∧
      ∀ b, Integrable (fun q : ℝ × Mom => q.2 b) (jointLaw x.J (F T)) ∧
        |∫ q, q.2 b ∂jointLaw x.J (F T) - ∫ k : Mom, k b ∂intensity f T| < ε := by
  have hTT : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hε2 : 0 < ε / 2 := by positivity
  have hft := WorkProof.isDrive_timeD hf
  have hall : ∀ᶠ x in posLimit I a, ∀ b, ∀ F, IsDriven x.J x.D f T x.Ω F →
      |(∫ s in (0 : ℝ)..T, WorkProof.avg (field x.D (Drag.spaceDeriv b f s)) (F s)) -
        ∫ s in (0 : ℝ)..T, 2 * (⟪oneParticle (Drag.spaceDeriv b f s), amplitude f s⟫_ℂ).re| < ε :=
    eventually_all.2 fun b =>
      WorkProof.integral_mean hI hg hs hc hf (Drag.isDrive_spaceDeriv hf b) hT hε
  filter_upwards [WorkProof.eventually_good hI hg, field_mean hI hg hs hc hf hf hT hε2,
    WorkProof.integral_mean hI hg hs hc hf hft hT hε2, hall] with x hx h1 h2 h3 F hF
  have hD : 0 < x.D := zero_lt_one.trans_le hx.one_le
  obtain ⟨a1, a2⟩ := work_identity hx.regular hx.compact hD hx.density hf hx.ground hF hTT
  obtain ⟨-, a3⟩ := limit_energy hf hT
  refine ⟨a1, ?_, fun b => ?_⟩
  · have e1 : ∫ s in (0 : ℝ)..T, fieldMean x.D (fun y => deriv (fun r => f r y) s) (F s) =
        ∫ s in (0 : ℝ)..T, WorkProof.avg (field x.D (WorkProof.timeD f s)) (F s) := by
      refine intervalIntegral.integral_congr fun s hs' => ?_
      rw [Set.uIcc_of_le hT] at hs'
      exact WorkProof.fieldMean_eq x.D (hft.isTest hs') (F s)
    have e2 : ∫ s in (0 : ℝ)..T,
        2 * (⟪oneParticle (fun y => deriv (fun r => f r y) s), amplitude f s⟫_ℂ).re =
        ∫ s in (0 : ℝ)..T, 2 * (⟪oneParticle (WorkProof.timeD f s), amplitude f s⟫_ℂ).re := rfl
    have e3 := abs_lt.1 (h1 F hF T hTT)
    have e4 := abs_lt.1 (h2 F hF)
    rw [e1, meanEnergy] at a2
    rw [e2] at a3
    rw [abs_lt]
    constructor <;> linarith [e3.1, e3.2, e4.1, e4.2]
  · obtain ⟨b1, b2⟩ := momentum_identity hx.regular hx.compact hD hf hx.ground hF hTT b
    obtain ⟨-, b3⟩ := limit_momentum hf hT b
    refine ⟨b1, ?_⟩
    have e1 : ∫ s in (0 : ℝ)..T, fieldMean x.D (partialD b (f s)) (F s) =
        ∫ s in (0 : ℝ)..T, WorkProof.avg (field x.D (Drag.spaceDeriv b f s)) (F s) := by
      refine intervalIntegral.integral_congr fun s hs' => ?_
      rw [Set.uIcc_of_le hT] at hs'
      rw [← WorkProof.spaceDeriv_eq hf hs']
      exact WorkProof.fieldMean_eq x.D ((Drag.isDrive_spaceDeriv hf b).isTest hs') (F s)
    have e2 : ∫ s in (0 : ℝ)..T, 2 * (⟪oneParticle (partialD b (f s)), amplitude f s⟫_ℂ).re =
        ∫ s in (0 : ℝ)..T, 2 * (⟪oneParticle (Drag.spaceDeriv b f s), amplitude f s⟫_ℂ).re := by
      refine intervalIntegral.integral_congr fun s hs' => ?_
      rw [Set.uIcc_of_le hT] at hs'
      rw [WorkProof.spaceDeriv_eq hf hs']
    have e4 := abs_lt.1 (h3 b F hF)
    rw [b2, b3, e1, e2, abs_lt]
    constructor <;> linarith [e4.1, e4.2]

end LandauDrag
