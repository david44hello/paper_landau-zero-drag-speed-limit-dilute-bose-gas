-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.StrongFunc

@[expose] public section

/-!
# One time step of the driven state at fixed volume

On a time interval the driven state is compared with a segment between two vectors in the domain of
the Hamiltonian. The error grows at most by the length of the interval times the largest residual at
the two ends of the segment.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate

namespace LandauDrag.DrivenProof

open Evo StrongProof

section Abstract

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- A curve whose derivative has a real pairing at most `ε ‖E‖` with the curve grows at most with
speed `ε`. -/
theorem norm_growth {E E' : ℝ → G} {p q ε : ℝ} (hpq : p ≤ q) (hε : 0 ≤ ε)
    (hE : ∀ t ∈ Icc p q, HasDerivAt E (E' t) t)
    (h : ∀ t ∈ Icc p q, (⟪E t, E' t⟫_ℂ).re ≤ ε * ‖E t‖) : ‖E q‖ ≤ ‖E p‖ + ε * (q - p) := by
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  set g : ℝ → ℝ := fun t => √(‖E t‖ ^ 2 + κ ^ 2) with hg
  have hpos : ∀ t, 0 < ‖E t‖ ^ 2 + κ ^ 2 := fun t => by positivity
  have hle : ∀ t, ‖E t‖ ≤ g t := fun t => Real.le_sqrt_of_sq_le (by nlinarith)
  have hd : ∀ t ∈ Icc p q, HasDerivAt g ((⟪E t, E' t⟫_ℂ).re / g t) t := fun t ht => by
    have h1 := (hE t ht).inner ℂ (hE t ht)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t => ‖E t‖ ^ 2 + κ ^ 2) (2 * (⟪E t, E' t⟫_ℂ).re) t := by
      have e1 : (Complex.reCLM ∘ fun t => ⟪E t, E t⟫_ℂ) = fun t => ‖E t‖ ^ 2 := by
        funext s
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (E s)
      have e2 : Complex.reCLM (⟪E t, E' t⟫_ℂ + ⟪E' t, E t⟫_ℂ) = 2 * (⟪E t, E' t⟫_ℂ).re := by
        rw [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm (E' t), Complex.conj_re]
        ring
      rw [e1, e2] at h2
      exact h2.add_const _
    have h4 := h3.sqrt (hpos t).ne'
    convert h4 using 1
    rw [mul_div_mul_left _ _ two_ne_zero]
  have hB : ∀ t : ℝ, HasDerivAt (fun t => g p + ε * (t - p)) ε t := fun t => by
    simpa using (((hasDerivAt_id t).sub_const p).const_mul ε).const_add (g p)
  have key := image_le_of_deriv_right_le_deriv_boundary (f := g) (a := p) (b := q)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (B := fun t => g p + ε * (t - p)) (B' := fun _ => ε) (by simp)
    (fun t _ => (hB t).continuousAt.continuousWithinAt) (fun t _ => (hB t).hasDerivWithinAt)
    (fun t ht => by
      have hgt : 0 < g t := Real.sqrt_pos.2 (hpos t)
      rw [div_le_iff₀ hgt]
      exact (h t (Ico_subset_Icc_self ht)).trans (mul_le_mul_of_nonneg_left (hle t) hε))
    (right_mem_Icc.2 hpq)
  have h5 : g p ≤ ‖E p‖ + κ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (E p)]
  linarith [hle q]

variable [CompleteSpace G] {U A : ℝ → G →L[ℂ] G}

/-- The comparison on one interval. The vectors `R₀`, `R₁` lie in the domain, `M₀`, `M₁` are their
images under the generator. -/
theorem segment_step (hU : IsFlow U) (hA : Continuous A)
    (hUadj : ∀ t x y, ⟪U t x, y⟫_ℂ = ⟪x, U (-t) y⟫_ℂ) (Q : G →L[ℂ] G)
    (hQU : ∀ t x, Q (U t x) = 0) (hU0 : ∀ x, Q x = 0 → U 0 x = x) {T : ℝ}
    (hsymm : ∀ t ∈ Icc 0 T, ∀ x y, ⟪A t x, y⟫_ℂ = ⟪x, A t y⟫_ℂ)
    {Ψ : G} (hΨ : Q Ψ = 0) {F : ℝ → G} (hF : Solves U A T Ψ F) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p < q) (hq : q ≤ T) {R₀ R₁ M₀ M₁ : G} (hR₀ : Q R₀ = 0) (hR₁ : Q R₁ = 0)
    (hd₀ : ∀ t, HasDerivAt (fun t => U (-t) R₀) (Complex.I • U (-t) M₀) t)
    (hd₁ : ∀ t, HasDerivAt (fun t => U (-t) R₁) (Complex.I • U (-t) M₁) t) {ε : ℝ}
    (h₀ : ∀ s ∈ Icc p q, ‖M₀ + A s R₀ - (Complex.I * ((q - p)⁻¹ : ℝ)) • (R₁ - R₀)‖ ≤ ε)
    (h₁ : ∀ s ∈ Icc p q, ‖M₁ + A s R₁ - (Complex.I * ((q - p)⁻¹ : ℝ)) • (R₁ - R₀)‖ ≤ ε) :
    ‖F q - R₁‖ ≤ ‖F p - R₀‖ + ε * (q - p) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h₀ p ⟨le_rfl, hpq.le⟩)
  have hT : 0 ≤ T := hp.trans (hpq.le.trans hq)
  have hsub : ∀ t ∈ Icc p q, t ∈ Icc 0 T := fun t ht => ⟨hp.trans ht.1, ht.2.trans hq⟩
  have hg : Continuous fun s => A s (extend hT F s) :=
    continuous_apply_family hA (continuous_extend hT hF.1)
  have hk : Continuous fun s => U (-s) (A s (extend hT F s)) := hU.comp continuous_neg hg
  -- the solution in the interaction picture
  set K : ℝ → G := fun t => Ψ - Complex.I • ∫ s in (0 : ℝ)..t, U (-s) (A s (extend hT F s))
    with hK
  have hFK : ∀ t ∈ Icc 0 T, F t = U t (K t) := fun t ht => by
    rw [hF.extended hT ht, duhamel_factor hU hg, hK]
    simp only [map_sub, map_smul]
  have hKd : ∀ t, HasDerivAt K (-(Complex.I • U (-t) (A t (extend hT F t)))) t := fun t => by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
    exact (h1.const_smul Complex.I).const_sub Ψ
  have hQK : ∀ t, Q (K t) = 0 := fun t => by
    rw [hK]
    simp only [map_sub, map_smul, hΨ]
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hk.intervalIntegrable _ _)]
    simp [hQU]
  have hUU : ∀ t x, Q x = 0 → U t (U (-t) x) = x := fun t x hx => by
    rw [hU.add, add_neg_cancel, hU0 x hx]
  have hUU' : ∀ t x, Q x = 0 → U (-t) (U t x) = x := fun t x hx => by
    rw [hU.add, neg_add_cancel, hU0 x hx]
  -- the segment
  set r : ℝ := (q - p)⁻¹ with hr
  have hqp : 0 < q - p := sub_pos.2 hpq
  set S : ℝ → G := fun t => R₀ + (((t - p) * r : ℝ) : ℂ) • (R₁ - R₀) with hS
  have hQS : ∀ t, Q (S t) = 0 := fun t => by
    rw [hS]; simp only [map_add, map_smul, map_sub, hR₀, hR₁, sub_self, smul_zero, add_zero]
  set B' : ℝ → G := fun t => U (-t) (Complex.I • (M₀ + (((t - p) * r : ℝ) : ℂ) • (M₁ - M₀)) +
    (r : ℂ) • (R₁ - R₀)) with hB'
  have hBd : ∀ t, HasDerivAt (fun t => U (-t) (S t)) (B' t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (((t - p) * r : ℝ) : ℂ)) (r : ℂ) t := by
      have h2 : HasDerivAt (fun t : ℝ => (t - p) * r) r t := by
        simpa using ((hasDerivAt_id t).sub_const p).mul_const r
      exact h2.ofReal_comp
    have h3 := (hd₀ t).add (h1.smul ((hd₁ t).sub (hd₀ t)))
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp only [hB', map_add, map_smul, map_sub, Pi.sub_apply]
      module
    · simp only [hS, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply', Pi.sub_apply]
  set E : ℝ → G := fun t => K t - U (-t) (S t) with hE
  have hEd : ∀ t ∈ Icc p q, HasDerivAt E (-(Complex.I • U (-t) (A t (extend hT F t))) - B' t) t :=
    fun t _ => (hKd t).sub (hBd t)
  have hUE : ∀ t ∈ Icc p q, U t (E t) = F t - S t := fun t ht => by
    rw [hE]
    simp only [map_sub]
    rw [← hFK t (hsub t ht), hUU t _ (hQS t)]
  have hbound : ∀ t ∈ Icc p q,
      (⟪E t, -(Complex.I • U (-t) (A t (extend hT F t))) - B' t⟫_ℂ).re ≤ ε * ‖E t‖ := fun t ht => by
    have ht' := hsub t ht
    set l : ℝ := (t - p) * r with hl
    have hl0 : 0 ≤ l := mul_nonneg (sub_nonneg.2 ht.1) (inv_nonneg.2 hqp.le)
    have hl1 : l ≤ 1 := by
      rw [hl, hr, ← div_eq_mul_inv, div_le_one hqp]
      linarith [ht.2]
    set d : G := (Complex.I * (r : ℂ)) • (R₁ - R₀) with hd
    set y : G := ((1 - l : ℝ) : ℂ) • (M₀ + A t R₀ - d) + ((l : ℝ) : ℂ) • (M₁ + A t R₁ - d) with hy
    have hyn : ‖y‖ ≤ ε := by
      calc ‖y‖ ≤ (1 - l) * ‖M₀ + A t R₀ - d‖ + l * ‖M₁ + A t R₁ - d‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl0,
              Real.norm_of_nonneg (sub_nonneg.2 hl1)]
        _ ≤ (1 - l) * ε + l * ε := add_le_add
            (mul_le_mul_of_nonneg_left (h₀ t ht) (sub_nonneg.2 hl1))
            (mul_le_mul_of_nonneg_left (h₁ t ht) hl0)
        _ = ε := by ring
    have e1 : -(Complex.I • U (-t) (A t (extend hT F t))) - B' t =
        -(Complex.I • U (-t) (A t (F t - S t) + y)) := by
      have e2 : (Complex.I • (M₀ + (l : ℂ) • (M₁ - M₀)) + (r : ℂ) • (R₁ - R₀)) =
          Complex.I • (M₀ + (l : ℂ) • (M₁ - M₀) - d) := by
        have : Complex.I • d = -((r : ℂ) • (R₁ - R₀)) := by
          rw [hd, smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul]
        rw [smul_sub Complex.I (M₀ + (l : ℂ) • (M₁ - M₀)) d, this, sub_neg_eq_add]
      have e3 : A t (F t - S t) + y = A t (F t) + (M₀ + (l : ℂ) • (M₁ - M₀) - d) := by
        rw [hy, hS]
        simp only [map_sub, map_add, map_smul, ← hl]
        push_cast
        module
      rw [extend_mem hT F ht', hB']
      simp only [← hl]
      rw [e2, e3, map_smul, map_add, smul_add, neg_add, sub_eq_add_neg]
    rw [e1, inner_neg_right, inner_smul_right, map_add, inner_add_right]
    have e4 : ⟪E t, U (-t) (A t (F t - S t))⟫_ℂ = ⟪F t - S t, A t (F t - S t)⟫_ℂ := by
      rw [← hUadj, hUE t ht]
    have e5 : (⟪F t - S t, A t (F t - S t)⟫_ℂ).im = 0 := by
      refine Complex.conj_eq_iff_im.1 ?_
      rw [inner_conj_symm, hsymm t ht']
    have e6 : ‖⟪E t, U (-t) y⟫_ℂ‖ ≤ ‖E t‖ * ε :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((hU.le _ _).trans hyn)
        (norm_nonneg _))
    rw [e4]
    have e7 : (-(Complex.I * (⟪F t - S t, A t (F t - S t)⟫_ℂ + ⟪E t, U (-t) y⟫_ℂ))).re =
        (⟪E t, U (-t) y⟫_ℂ).im := by
      rw [Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.add_im, e5, zero_add]
    rw [e7, mul_comm]
    exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans e6
  have key := norm_growth hpq.le hε hEd hbound
  have hSp : S p = R₀ := by rw [hS]; simp
  have hSq : S q = R₁ := by
    rw [hS]
    simp only [hr, mul_inv_cancel₀ hqp.ne', Complex.ofReal_one, one_smul, add_sub_cancel]
  have k1 : ‖F q - R₁‖ ≤ ‖E q‖ := by
    rw [← hSq, ← hUE q ⟨hpq.le, le_rfl⟩]
    exact hU.le _ _
  have k2 : ‖E p‖ ≤ ‖F p - R₀‖ := by
    have hQE : Q (E p) = 0 := by rw [hE]; simp only [map_sub, hQK, hQU, sub_self]
    rw [← hSp, ← hUE p ⟨le_rfl, hpq.le⟩]
    calc ‖E p‖ = ‖U (-p) (U p (E p))‖ := by rw [hUU' p _ hQE]
      _ ≤ _ := hU.le _ _
  linarith

end Abstract

/-! ### The Hamiltonian on the range of the resolvent -/

variable {L : ℝ} [Fact (0 < L)] {N : ℕ} {I : Interaction}

theorem evolve_eq_funcH (t : ℝ) (Ψ : H (L := L) N) :
    evolve I t Ψ = funcH I (fun e => Complex.exp (-(t * e : ℝ) * Complex.I)) Ψ := rfl

theorem norm_phase_symbol (t : ℝ) : ∀ e ≥ (0 : ℝ), ‖Complex.exp (-(t * e : ℝ) * Complex.I)‖ ≤ 1 :=
  fun e _ => by rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- The vector `(1 + H)⁻¹ Ψ`. -/
def resH (I : Interaction) (Ψ : H (L := L) N) : H (L := L) N := funcH I (resFun 1) Ψ

theorem funcH_mem {b : ℝ → ℂ} {C : ℝ} (hb : ∀ e ≥ 0, ‖b e‖ ≤ C) (Ψ : H (L := L) N) :
    funcH I b Ψ ∈ physSpace L I N := by
  have hle : ∀ e : NNReal, energySpace L I N e ≤ physSpace L I N := fun e x hx => by
    have h := evolve_mem_phys I 0 x
    have h1 : evolve I 0 x = x := by
      rw [evolve_eq_funcH]
      refine (hasSum_funcH I (norm_phase_symbol 0) x).unique ?_
      have h2 : HasSum (fun e' : NNReal => (energySpace L I N e').starProjection x) x := by
        have h3 : (energySpace L I N e).starProjection x = x :=
          Submodule.starProjection_eq_self_iff.2 hx
        have h4 := hasSum_single (f := fun e' : NNReal => (energySpace L I N e').starProjection x) e
          fun e' he' => by
            rw [← h3, Evo.proj_proj (Evo.energy_ortho I) he']
        rwa [h3] at h4
      simpa using h2
    rwa [h1] at h
  have hcl : IsClosed (physSpace L I N : Set (H (L := L) N)) :=
    Submodule.isClosed_topologicalClosure _
  refine hcl.mem_of_tendsto (hasSum_funcH I hb Ψ) (Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _
    (hle e (Submodule.starProjection_apply_mem _ _))

theorem eq_zero_of_proj (hc : IsCompactOperator (LandauDrag.resolvent L I N)) {Ψ : H (L := L) N}
    (hΨ : Ψ ∈ physSpace L I N) (h : ∀ e, (energySpace L I N e).starProjection Ψ = 0) : Ψ = 0 := by
  have h1 := hasSum_energySpace hc hΨ
  simp only [h] at h1
  exact h1.unique hasSum_zero

theorem integral_phase (t e : ℝ) :
    Complex.I * e * ∫ s in (0 : ℝ)..t, Complex.exp (-(s * e : ℝ) * Complex.I) =
      1 - Complex.exp (-(t * e : ℝ) * Complex.I) := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -Complex.exp (-(s * e : ℝ) * Complex.I))
      (Complex.I * e * Complex.exp (-(s * e : ℝ) * Complex.I)) s := fun s => by
    have h2 : HasDerivAt (fun s : ℝ => -((s * e : ℝ) : ℂ) * Complex.I) (-(e : ℂ) * Complex.I) s := by
      have h3 : HasDerivAt (fun s : ℝ => s * e) e s := by simpa using (hasDerivAt_id s).mul_const e
      exact h3.ofReal_comp.neg.mul_const _
    convert h2.cexp.neg using 1
    ring
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => h1 s) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

theorem evolve_resH (hc : IsCompactOperator (LandauDrag.resolvent L I N)) {Ψ : H (L := L) N}
    (hΨ : Ψ ∈ physSpace L I N) (t : ℝ) :
    evolve I t (resH I Ψ) =
      resH I Ψ - Complex.I • ∫ s in (0 : ℝ)..t, evolve I s (Ψ - resH I Ψ) := by
  have hR : resH I Ψ ∈ physSpace L I N := funcH_mem (resFun_bound one_pos) Ψ
  have hcont := continuous_evolve I (Ψ - resH I Ψ)
  refine sub_eq_zero.1 (eq_zero_of_proj hc ?_ fun e => ?_)
  · refine Submodule.sub_mem _ (evolve_mem_phys I _ _) (Submodule.sub_mem _ hR
      (Submodule.smul_mem _ _ ?_))
    rw [← physCompl_eq_zero, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      (hcont.intervalIntegrable _ _)]
    have h : ∀ s, physCompl L I N (evolve I s (Ψ - resH I Ψ)) = 0 := fun s =>
      physCompl_eq_zero.2 (evolve_mem_phys I _ _)
    simp [h]
  · set P := (energySpace L I N e).starProjection with hP
    have h1 : ∀ s x, P (evolve I s x) = Complex.exp (-(s * e : ℝ) * Complex.I) • P x := fun s x => by
      rw [evolve_eq_funcH, hP, proj_funcH (norm_phase_symbol s)]
    have h2 : P (resH I Ψ) = resFun 1 e • P Ψ := proj_funcH (resFun_bound one_pos) Ψ e
    rw [map_sub, map_sub, map_smul, h1, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      (hcont.intervalIntegrable _ _)]
    simp only [h1, map_sub, h2]
    rw [intervalIntegral.integral_smul_const]
    have h3 := integral_phase t e
    have h4 : (1 : ℂ) - resFun 1 e = e * resFun 1 e := by
      have : (0 : ℝ) < 1 + e := by positivity
      rw [resFun, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 1
      field_simp
      ring
    set z : ℂ := ∫ s in (0 : ℝ)..t, Complex.exp (-(s * e : ℝ) * Complex.I) with hz
    have h5 : P Ψ - resFun 1 e • P Ψ = (e * resFun 1 e : ℂ) • P Ψ := by
      rw [← h4, sub_smul, one_smul]
    rw [h5]
    simp only [smul_smul]
    rw [← sub_smul, ← sub_smul]
    have h6 : Complex.exp (-(t * e : ℝ) * Complex.I) * resFun 1 e -
        (resFun 1 e - Complex.I * (z * (e * resFun 1 e))) = 0 := by
      linear_combination resFun 1 e * h3
    rw [h6, zero_smul]

theorem hasDerivAt_evolve_resH (hc : IsCompactOperator (LandauDrag.resolvent L I N))
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ physSpace L I N) (t : ℝ) :
    HasDerivAt (fun t => flow I (-t) (resH I Ψ)) (Complex.I • flow I (-t) (Ψ - resH I Ψ)) t := by
  have hcont := continuous_evolve I (Ψ - resH I Ψ)
  have h1 : HasDerivAt (fun t => evolve I t (resH I Ψ))
      (-(Complex.I • evolve I (-t) (Ψ - resH I Ψ))) (-t) := by
    have h2 := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (-t))
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    have h3 := (h2.const_smul Complex.I).const_sub (resH I Ψ)
    have e : (fun t => evolve I t (resH I Ψ)) = fun t =>
        resH I Ψ - Complex.I • ∫ s in (0 : ℝ)..t, evolve I s (Ψ - resH I Ψ) :=
      funext fun t => evolve_resH hc hΨ t
    rw [e]
    exact h3
  have h4 := h1.scomp t (hasDerivAt_neg t)
  have h5 : HasDerivAt (fun t => evolve I (-t) (resH I Ψ))
      (Complex.I • evolve I (-t) (Ψ - resH I Ψ)) t := by
    refine h4.congr_deriv ?_
    rw [neg_smul, one_smul, neg_neg]
  simpa only [flow_apply] using h5

/-- **One time step** of the driven state, compared with a segment between two vectors in the range
of the resolvent. -/
theorem driven_step (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (D : ℝ)
    {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) {T : ℝ} {Ψ : H (L := L) N}
    (hΨ : Ψ ∈ physSpace L I N) {F : ℝ → H (L := L) N} (hF : IsDriven I D f T Ψ F) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T) {Φ₀ Φ₁ : H (L := L) N} (hΦ₀ : Φ₀ ∈ physSpace L I N)
    (hΦ₁ : Φ₁ ∈ physSpace L I N) {ε : ℝ}
    (h₀ : ∀ s ∈ Icc p q, ‖(Φ₀ - resH I Φ₀) + fieldOp D (f s) (resH I Φ₀) -
      (Complex.I * ((q - p)⁻¹ : ℝ)) • (resH I Φ₁ - resH I Φ₀)‖ ≤ ε)
    (h₁ : ∀ s ∈ Icc p q, ‖(Φ₁ - resH I Φ₁) + fieldOp D (f s) (resH I Φ₁) -
      (Complex.I * ((q - p)⁻¹ : ℝ)) • (resH I Φ₁ - resH I Φ₀)‖ ≤ ε) :
    ‖F q - resH I Φ₁‖ ≤ ‖F p - resH I Φ₀‖ + ε * (q - p) := by
  have hT : 0 ≤ T := hp.trans (hpq.le.trans hq)
  have hsub : ∀ t ∈ Icc p q, t ∈ Icc 0 T := fun t ht => ⟨hp.trans ht.1, ht.2.trans hq⟩
  refine segment_step (isFlow_flow I) (continuous_driveOp D hf hT) (inner_evolve_left I)
    (physCompl L I N) (fun s x => physCompl_eq_zero.2 (evolve_mem_phys I s x))
    (fun x hx => evolve_zero hc (physCompl_eq_zero.1 hx)) (fun s _ => driveOp_symm D hf hT s)
    (physCompl_eq_zero.2 hΨ) ((isDriven_iff D hf hT).1 hF) hp hpq hq
    (physCompl_eq_zero.2 (funcH_mem (resFun_bound one_pos) Φ₀))
    (physCompl_eq_zero.2 (funcH_mem (resFun_bound one_pos) Φ₁))
    (hasDerivAt_evolve_resH hc hΦ₀) (hasDerivAt_evolve_resH hc hΦ₁) (fun s hs => ?_) fun s hs => ?_
  · rw [driveOp_apply D hf hT (hsub s hs)]; exact h₀ s hs
  · rw [driveOp_apply D hf hT (hsub s hs)]; exact h₁ s hs

end LandauDrag.DrivenProof
