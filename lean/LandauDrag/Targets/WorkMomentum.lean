-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.WorkFixed

@[expose] public section

/-!
# The total momentum of vectors of finite energy

For a vector `v` of the form domain the total derivative `T_b v = ∑_i ∂_{i,b} v` acts as
multiplication by `i k_b` in the momentum spaces. So the momentum has a finite second moment in
`v`, its mean is `Im ⟨v, T_b v⟩`, and the pairing `⟨v, T_b w⟩` is invariant under the evolution.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.WorkProof

open CurrentProof StaticProof Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ} {I : Interaction}

/-- The total derivative in the direction `b`. -/
def totalD (L : ℝ) [Fact (0 < L)] (N : ℕ) (b : Fin 3) : GraphSpace L N →L[ℂ] H (L := L) N :=
  ∑ i : Fin N, PiLp.proj 2 (fun _ : FormIndex N => H (L := L) N) (.grad i b)

theorem totalD_apply (b : Fin 3) (w : GraphSpace L N) : totalD L N b w = ∑ i, w (.grad i b) := by
  rw [totalD, _root_.sum_apply]; rfl

/-- The shift of all particles by `t` in the direction `b`. -/
def allShift (L : ℝ) (N : ℕ) (b : Fin 3) (t : ℝ) : Config L N :=
  diag N (toTorus (t • (Pi.single b 1 : Fin 3 → ℝ)))

omit [Fact (0 < L)] in
theorem hasDerivAt_allShift {Φ : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => Φ (wrap y)) (b : Fin 3)
    (x : Config L N) (s : ℝ) : HasDerivAt (fun t => Φ (x + allShift L N b t))
      (∑ i, pderiv Φ i b (x + allShift L N b s)) s := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_wrap.surjective x
  set e : Fin N → Fin 3 → ℝ := fun _ => Pi.single b 1 with he
  have hw : ∀ t : ℝ, (wrap y + allShift L N b t : Config L N) = wrap (y + t • e) := fun t => by
    funext i a
    simp only [Pi.add_apply, allShift, diag, toTorus, wrap, he, Pi.smul_apply, AddCircle.coe_add]
  have hsum : e = ∑ i, unitVec i b := by
    funext j a
    simp only [he, unitVec, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro i _ hij; rw [Pi.single_eq_of_ne hij.symm]; rfl
    · intro h; exact absurd (Finset.mem_univ j) h
  simp only [hw]
  have hd : HasFDerivAt (fun y => Φ (wrap y)) (fderiv ℝ (fun y => Φ (wrap y)) (y + s • e))
      (y + s • e) := (h.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => y + t • e) e s := by
    simpa using ((hasDerivAt_id s).smul_const e).const_add y
  have hA : ∀ A : (Fin N → Fin 3 → ℝ) →L[ℝ] ℂ, A e = ∑ i, A (unitVec i b) := fun A =>
    (congrArg A hsum).trans (map_sum A _ _)
  refine (hd.comp_hasDerivAt s hline).congr_deriv ((hA _).trans ?_)
  exact Finset.sum_congr rfl fun i _ => (pderiv_wrap h _ i b).symm

/-- **The total derivative is `i k_b` on the momentum space**, in weak form. -/
theorem inner_totalD {n : Fin 3 → ℤ} {u : H (L := L) N} (hu : u ∈ momentumSpace L N n)
    {w : GraphSpace L N} (hw : w ∈ formDomain L I N) (b : Fin 3) :
    ⟪u, totalD L N b w⟫_ℂ = Complex.I * momentum L n b * ⟪u, w .value⟫_ℂ := by
  obtain ⟨p, Φ, hp, hlim⟩ := exists_seq_of_mem hw
  have l1 : Tendsto (fun m => ⟪u, totalD L N b (p m)⟫_ℂ) atTop (𝓝 ⟪u, totalD L N b w⟫_ℂ) :=
    tendsto_const_nhds.inner (((totalD L N b).continuous.tendsto _).comp hlim)
  have l2 : Tendsto (fun m => Complex.I * momentum L n b * ⟪u, p m .value⟫_ℂ) atTop
      (𝓝 (Complex.I * momentum L n b * ⟪u, w .value⟫_ℂ)) :=
    (tendsto_const_nhds.inner (tendsto_component hlim .value)).const_mul _
  refine tendsto_nhds_unique l1 (l2.congr fun m => ?_)
  set μ : Measure (Config L N) := Measure.pi fun _ : Fin N => volume with hμ
  have hsm := (hp m).1.smooth
  -- the pairing with the translated function
  set q : ℝ → ℂ := fun t => ∫ x, conj (u x) * Φ m (x + allShift L N b t) ∂μ with hq
  have hq1 : ∀ t, q t = Complex.exp ((momentum L n b * t : ℝ) * Complex.I) * ⟪u, p m .value⟫_ℂ := by
    intro t
    have h1 : q t = ⟪u, translate (toTorus (t • (Pi.single b 1 : Fin 3 → ℝ))) (p m .value)⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [translate_coe (toTorus (t • (Pi.single b 1 : Fin 3 → ℝ))) (p m .value),
        (measurePreserving_diag (N := N) (toTorus (t • (Pi.single b 1 : Fin 3 → ℝ)))).quasiMeasurePreserving.ae
          (hp m).2.1] with x a1 a2
      rw [a1, a2, RCLike.inner_apply, mul_comm]
      rfl
    have h2 : -toTorus (L := L) (t • (Pi.single b 1 : Fin 3 → ℝ)) =
        toTorus (-(t • (Pi.single b 1 : Fin 3 → ℝ))) := by
      funext a; simp [toTorus]
    have h3 : ∑ a, momentum L n a * (-(t • (Pi.single b 1 : Fin 3 → ℝ))) a = -(momentum L n b * t) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab; simp [hab]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [h1, ← inner_translate, h2, mem_momentumSpace.1 hu, inner_smul_left, h3, ← Complex.exp_conj]
    congr 2
    simp
  have hd1 : HasDerivAt q (Complex.I * momentum L n b * ⟪u, p m .value⟫_ℂ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((momentum L n b * t : ℝ) * Complex.I))
        (Complex.I * momentum L n b) 0 := by
      have h2 := ((((hasDerivAt_id (0 : ℝ)).const_mul (momentum L n b)).ofReal_comp).mul_const
        Complex.I).cexp
      refine h2.congr_deriv ?_
      simp [mul_comm]
    exact (h1.mul_const _).congr_of_eventuallyEq (Eventually.of_forall hq1)
  have hcont : ∀ i, Continuous (pderiv (Φ m) i b) := fun i => continuous_pderiv hsm i b
  have hdc : Continuous fun x => ∑ i, pderiv (Φ m) i b x := continuous_finsetSum _ fun i _ => hcont i
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hdc.continuousOn
  have hui : Integrable (u : Config L N → ℂ) μ := (Lp.memLp u).integrable one_le_two
  have hΦc : Continuous (Φ m) := (hp m).1.continuous
  have hum : AEStronglyMeasurable (fun x => conj (u x)) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn hΦc.continuousOn
  have hs : ∀ t, Continuous fun x : Config L N => x + allShift L N b t := fun t =>
    continuous_id.add continuous_const
  have hd2 : HasDerivAt q (∫ x, conj (u x) * ∑ i, pderiv (Φ m) i b (x + allShift L N b 0) ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t x => conj (u x) * Φ m (x + allShift L N b t))
      (F' := fun t x => conj (u x) * ∑ i, pderiv (Φ m) i b (x + allShift L N b t))
      (bound := fun x => ‖u x‖ * B) univ_mem
      (Eventually.of_forall fun t => hum.mul (hΦc.comp (hs t)).aestronglyMeasurable) ?_
      (hum.mul (hdc.comp (hs 0)).aestronglyMeasurable) ?_ (hui.norm.mul_const B) ?_).2
    · refine (hui.norm.mul_const B').mono' (hum.mul (hΦc.comp (hs 0)).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hB' _ trivial) (norm_nonneg _)
    · refine Eventually.of_forall fun x t _ => ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hB _ trivial) (norm_nonneg _)
    · exact Eventually.of_forall fun x t _ => (hasDerivAt_allShift hsm b x t).const_mul _
  rw [hd1.unique hd2, totalD_apply, L2.inner_def]
  refine integral_congr_ae ?_
  have h0 : allShift L N b 0 = 0 := by funext i a; simp [allShift, diag, toTorus]
  have hall : ∀ᵐ x ∂μ, ∀ i, (p m (.grad i b) : Config L N → ℂ) x = pderiv (Φ m) i b x :=
    ae_all_iff.2 fun i => (hp m).2.2.1 i b
  filter_upwards [hall, Lp.coeFn_fun_finsetSum Finset.univ fun i => p m (.grad i b)] with x a1 a2
  rw [a2, RCLike.inner_apply, h0, add_zero, mul_comm, Finset.sum_congr rfl fun i _ => a1 i]

/-! ### Joint eigenspaces -/

/-- The projection onto a joint eigenspace. -/
abbrev jproj (L : ℝ) [Fact (0 < L)] (I : Interaction) (N : ℕ) (p : NNReal × (Fin 3 → ℤ)) :
    H (L := L) N →L[ℂ] H (L := L) N := (jointSpace L I N p).starProjection

theorem jproj_totalD (p : NNReal × (Fin 3 → ℤ)) {w : GraphSpace L N} (hw : w ∈ formDomain L I N)
    (b : Fin 3) : jproj L I N p (totalD L N b w) =
      (Complex.I * momentum L p.2 b) • jproj L I N p (w .value) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)) ?_
  rw [Submodule.mem_orthogonal]
  intro u hu
  have h2 := (Submodule.mem_orthogonal _ _).1
    (Submodule.sub_starProjection_mem_orthogonal (K := jointSpace L I N p) (w .value)) u hu
  rw [inner_sub_right, sub_eq_zero] at h2
  rw [inner_sub_right, inner_smul_right, inner_totalD hu.2 hw b, ← h2, sub_self]

/-- The pairing with the total derivative as a sum over the joint eigenspaces. -/
theorem hasSum_totalD (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (v w : formDomain L I N)
    (b : Fin 3) : HasSum (fun p : NNReal × (Fin 3 → ℤ) => Complex.I * momentum L p.2 b *
      ⟪jproj L I N p (embed L I N v), jproj L I N p (embed L I N w)⟫_ℂ)
      ⟪embed L I N v, totalD L N b w.1⟫_ℂ := by
  have h0 : HasSum (fun p => ⟪totalD L N b w.1, (jointSpace L I N p).starProjection (embed L I N v)⟫_ℂ)
      ⟪totalD L N b w.1, embed L I N v⟫_ℂ :=
    (hasSum_joint hc (mem_ranClosure (J := embed L I N) v)).mapL (innerSL ℂ (totalD L N b w.1))
  have h1 := h0.star
  simp only [← starRingEnd_apply, inner_conj_symm] at h1
  refine h1.congr_fun fun p => ?_
  set K := jointSpace L I N p with hK
  have h3 : ⟪K.starProjection (embed L I N v), totalD L N b w.1⟫_ℂ =
      ⟪K.starProjection (embed L I N v), K.starProjection (totalD L N b w.1)⟫_ℂ := by
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2
      (Submodule.starProjection_apply_mem _ _)]
  rw [h3]
  change _ = ⟪_, jproj L I N p _⟫_ℂ
  rw [jproj_totalD p w.2, inner_smul_right]
  rfl

/-- **The momentum has a finite second moment**, and its mean is `Im ⟨v, T_b v⟩`. -/
theorem mean_momentum (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (v : formDomain L I N)
    (b : Fin 3) :
    Integrable (fun q : ℝ × Mom => q.2 b) (jointLaw I (embed L I N v)) ∧
      ∫ q, q.2 b ∂jointLaw I (embed L I N v) = (⟪embed L I N v, totalD L N b v.1⟫_ℂ).im := by
  have h1 := hasSum_totalD hc v v b
  have h2 : HasSum (fun p : NNReal × (Fin 3 → ℤ) =>
      ‖jproj L I N p (embed L I N v)‖ ^ 2 * momentum L p.2 b)
      (⟪embed L I N v, totalD L N b v.1⟫_ℂ).im := by
    refine (h1.mapL Complex.imCLM).congr_fun fun p => ?_
    rw [← ofReal_norm_sq, Complex.imCLM_apply, mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_im,
      Complex.ofReal_re, mul_comm]
  have h3 : Summable fun p : NNReal × (Fin 3 → ℤ) =>
      ‖jproj L I N p (embed L I N v)‖ ^ 2 * |momentum L p.2 b| := by
    have h4 := summable_norm_proj (joint_ortho (L := L) (N := N) I) (embed L I N v)
    have h5 := summable_norm_proj (joint_ortho (L := L) (N := N) I) (totalD L N b v.1)
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) (h4.add h5)
    change _ ≤ ‖jproj L I N p _‖ ^ 2 + ‖jproj L I N p _‖ ^ 2
    rw [jproj_totalD p v.2, norm_smul, mul_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have h6 : |momentum L p.2 b| ≤ 1 + |momentum L p.2 b| ^ 2 := by
      nlinarith [sq_nonneg (|momentum L p.2 b| - 1), abs_nonneg (momentum L p.2 b)]
    calc _ ≤ ‖jproj L I N p (embed L I N v)‖ ^ 2 * (1 + |momentum L p.2 b| ^ 2) :=
          mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
      _ = _ := by rw [Evo.embed_apply]; ring
  have hg : StronglyMeasurable fun q : ℝ × Mom => q.2 b :=
    ((continuous_apply b).comp continuous_snd).stronglyMeasurable
  have hfin : ∀ p : NNReal × (Fin 3 → ℤ), ‖jproj L I N p (embed L I N v)‖ₑ ^ 2 ≠ ⊤ := fun p =>
    ENNReal.pow_ne_top enorm_ne_top
  have h4 : Summable fun p : NNReal × (Fin 3 → ℤ) =>
      (‖jproj L I N p (embed L I N v)‖ₑ ^ 2).toReal *
        ‖(fun q : ℝ × Mom => q.2 b) ((p.1 : ℝ), momentum L p.2)‖ := by
    simp_rw [enorm_sq_toReal]
    exact h3
  rw [jointLaw_eq]
  refine ⟨integrable_sum_point hg hfin h4, ?_⟩
  have h5 := hasSum_integral_point hg hfin h4
  simp_rw [enorm_sq_toReal, smul_eq_mul] at h5
  exact h5.unique h2

theorem jproj_flow (p : NNReal × (Fin 3 → ℤ)) (t : ℝ) (Φ : H (L := L) N) :
    jproj L I N p (flow I t Φ) = phase t (p.1 : ℝ) • jproj L I N p Φ := by
  have h2 := Submodule.starProjection_comp_starProjection_of_le
    (inf_le_left : jointSpace L I N p ≤ energySpace L I N p.1)
  have h3 : ∀ Ψ : H (L := L) N, jproj L I N p ((energySpace L I N p.1).starProjection Ψ) =
      jproj L I N p Ψ := fun Ψ =>
    congrArg (fun A : H (L := L) N →L[ℂ] H (L := L) N => A Ψ) h2
  have h4 : (energySpace L I N p.1).starProjection (flow I t Φ) =
      phase t (p.1 : ℝ) • (energySpace L I N p.1).starProjection Φ :=
    proj_evol (en := fun e : NNReal => (e : ℝ)) (energy_ortho I) t Φ p.1
  rw [← h3, h4, map_smul, h3]

/-- The pairing with the total derivative is invariant under the evolution. -/
theorem inner_totalD_flow (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (t : ℝ)
    (v w : formDomain L I N) (b : Fin 3) :
    ⟪embed L I N (vflow (formData hc) t v), totalD L N b (vflow (formData hc) t w).1⟫_ℂ =
      ⟪embed L I N v, totalD L N b w.1⟫_ℂ := by
  have h1 := hasSum_totalD hc (vflow (formData hc) t v) (vflow (formData hc) t w) b
  refine h1.unique ((hasSum_totalD hc v w b).congr_fun fun p => ?_)
  rw [embed_vflow hc, embed_vflow hc, jproj_flow, jproj_flow, inner_smul_left, inner_smul_right,
    conj_phase, ← mul_assoc (phase (-t) _), phase_mul, neg_add_cancel, phase_zero, one_mul]

/-- The mean momentum of a ground vector is zero. -/
theorem totalD_ground (hI : I.Regular L N) {Ω : H (L := L) N} (hΩ : IsGround I Ω)
    {w : GraphSpace L N} (hw : w ∈ formDomain L I N) (b : Fin 3) : ⟪Ω, totalD L N b w⟫_ℂ = 0 := by
  have h1 : Ω ∈ momentumSpace L N 0 := by
    rw [mem_momentumSpace]
    intro y
    rw [translate_ground hI hΩ]
    simp [momentum]
  rw [inner_totalD h1 hw b]
  simp [momentum]

/-! ### The derivative along the driven state -/

/-- The field of `∂_b f` is the total derivative of the field of `f`. -/
theorem sum_dfield (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (b : Fin 3) (Φ : H (L := L) N) :
    ∑ i, Evo.mulL (dfield D hg i b) Φ = fieldOp D (partialD b g) Φ := by
  have hd := isTest_partialD b hg
  have h0 : ∫ y, partialD b g y = 0 := by
    have h1 := fourier_partialD hg b 0
    rw [Drag.fourier_zero] at h1
    simpa using h1
  have h1 : ∑ i, Evo.mulL (dfield D hg i b) Φ = Evo.mulL (∑ i, dfield (L := L) (N := N) D hg i b) Φ := by
    have h2 : Evo.mulL (∑ i, dfield (L := L) (N := N) D hg i b) =
        ∑ i, Evo.mulL (dfield D hg i b) := map_sum mulLin _ _
    rw [h2, _root_.sum_apply]
  rw [h1, Evo.fieldOp_eq D hd]
  congr 1
  congr 1
  ext x
  rw [ContinuousMap.sum_apply]
  change _ = (field D (partialD b g) x : ℂ)
  simp only [dfield_apply, field, h0, mul_zero, sub_zero, Finset.mul_sum, Complex.ofReal_sum]

variable {f : ℝ → (Fin 3 → ℝ) → ℝ}

theorem totalD_driveForm (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (v : formDomain L I N) (b : Fin 3) :
    totalD L N b (driveForm I D hf hT t v).1 =
      Evo.mulL (driveC N D hf hT t) (totalD L N b v.1) +
        fieldOp D (partialD b (f t)) (embed L I N v) := by
  rw [driveForm, onForm_coe (keeps_drive I D hf hT t), totalD_apply, totalD_apply]
  simp only [multGraph_grad]
  rw [Finset.sum_add_distrib, map_sum]
  congr 1
  rw [← sum_dfield D (hf.isTest ht) b]
  exact Finset.sum_congr rfl fun i _ => by rw [driveG_eq D hf hT ht, Evo.embed_apply]

/-- **The force.** The derivative of the mean momentum. -/
theorem hasDerivAt_momentum (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (D : ℝ)
    (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (w : formDomain L I N) {g : ℝ → formDomain L I N}
    (hgc : Continuous g)
    (hg : ∀ t ∈ Set.Icc 0 T, g t = driveForm I D hf hT t (sol (formData hc) w g t)) (b : Fin 3)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun t => (⟪embed L I N (sol (formData hc) w g t),
        totalD L N b (sol (formData hc) w g t).1⟫_ℂ).im)
      (-(⟪embed L I N (sol (formData hc) w g t),
        fieldOp D (partialD b (f t)) (embed L I N (sol (formData hc) w g t))⟫_ℂ).re) t := by
  set h := formData hc with hh
  set S := sol h w g with hS
  set P := pic h w g with hP
  set Tb : formDomain L I N →L[ℂ] H (L := L) N := totalD L N b ∘L (formDomain L I N).subtypeL with hTb
  have hTb' : ∀ v : formDomain L I N, Tb v = totalD L N b v.1 := fun v => rfl
  have hinv : ∀ v v' : formDomain L I N,
      ⟪embed L I N (vflow h t v), Tb (vflow h t v')⟫_ℂ = ⟪embed L I N v, Tb v'⟫_ℂ := fun v v' =>
    inner_totalD_flow hc t v v' b
  have hSP : ∀ s, S s = vflow h s (P s) := fun s => rfl
  have h1 : (fun t => (⟪embed L I N (S t), totalD L N b (S t).1⟫_ℂ).im) =
      fun t => Complex.imCLM ⟪embed L I N (P t), Tb (P t)⟫_ℂ := by
    funext s
    rw [hSP, Complex.imCLM_apply]
    exact congrArg Complex.im (inner_totalD_flow hc s (P s) (P s) b)
  rw [h1]
  have h2 := hasDerivAt_pic h w hgc t
  have h3 := (hasDerivAt_clm (embed L I N) h2).inner ℂ (hasDerivAt_clm Tb h2)
  refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h3).congr_deriv ?_
  -- return to the solution
  have h4 : ∀ v v' : formDomain L I N, ⟪embed L I N (P t), Tb (vflow h (-t) v')⟫_ℂ =
      ⟪embed L I N (S t), Tb v'⟫_ℂ := fun _ v' => by
    rw [← hinv, ← hSP, (isFlow_vflow h).add, add_neg_cancel, vflow_zero]
  have h5 : ∀ v : formDomain L I N, ⟪embed L I N (vflow h (-t) v), Tb (P t)⟫_ℂ =
      ⟪embed L I N v, Tb (S t)⟫_ℂ := fun v => by
    rw [← hinv, ← hSP, (isFlow_vflow h).add, add_neg_cancel, vflow_zero]
  have hreal := Evo.inner_mulL (conj_driveC (L := L) (N := N) D hf hT t)
  simp only [map_neg, map_smul, inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left]
  rw [h4 (P t), h5, hg t ht, embed_driveForm, hTb', hTb', totalD_driveForm D hf hT ht, inner_add_right,
    hreal, Complex.imCLM_apply, Complex.conj_I]
  set a := ⟪embed L I N (S t), Evo.mulL (driveC N D hf hT t) (totalD L N b (S t).1)⟫_ℂ
  set c := ⟪embed L I N (S t), fieldOp D (partialD b (f t)) (embed L I N (S t))⟫_ℂ
  have h6 : -(Complex.I * (a + c)) + -(-Complex.I * a) = -(Complex.I * c) := by ring
  rw [h6, Complex.neg_im, Complex.I_mul_im]

end LandauDrag.WorkProof
