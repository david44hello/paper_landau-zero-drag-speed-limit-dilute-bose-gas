-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Trial

@[expose] public section

/-!
# The chain rule on the form domain

A smooth function `T` of two vectors of the form domain, with bounded derivative and `T 0 = 0`,
is again in the form domain, and its weak gradient is given by the chain rule.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace LandauDrag

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- The last component of a vector of the form domain is the first one times `√W`. -/
theorem pot_eq_of_mem {I : Interaction} {w : GraphSpace L N} (h : w ∈ formDomain L I N) :
    (w .pot : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => (√(I.energyAt x) : ℂ) * w .value x := by
  obtain ⟨u, Φ, hu, hlim⟩ := exists_seq_of_mem h
  obtain ⟨φ, hφ, h1⟩ := exists_subseq_ae (tendsto_component hlim .value)
  obtain ⟨ψ, hψ, h2⟩ := exists_subseq_ae ((tendsto_component hlim .pot).comp hφ.tendsto_atTop)
  have h3 : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))), ∀ n,
      u n .pot x = (√(I.energyAt x) : ℂ) * u n .value x := by
    rw [ae_all_iff]
    intro n
    filter_upwards [(hu n).2.1, (hu n).2.2.2] with x a1 a2
    rw [a2, a1]
  filter_upwards [h1, h2, h3] with x a1 a2 a3
  refine tendsto_nhds_unique a2 ?_
  have := (a1.comp hψ.tendsto_atTop).const_mul (√(I.energyAt x) : ℂ)
  refine this.congr fun n => ?_
  exact (a3 _).symm

theorem lip_of_fderiv {T : ℂ × ℂ → ℂ} (hT : ContDiff ℝ ∞ T) {M : ℝ}
    (hM : ∀ p, ‖fderiv ℝ T p‖ ≤ M) (p q : ℂ × ℂ) :
    ‖T p - T q‖ ≤ M * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := T) (s := Set.univ)
    (fun x _ => (hT.differentiable (by simp)).differentiableAt) (fun x _ => hM x) convex_univ
    (Set.mem_univ q) (Set.mem_univ p)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hM0)
  rw [Prod.norm_def]
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

theorem fderiv_apply_le {T : ℂ × ℂ → ℂ} {M : ℝ} (hM : ∀ p, ‖fderiv ℝ T p‖ ≤ M)
    (p : ℂ × ℂ) (a b : ℂ) : ‖fderiv ℝ T p (a, b)‖ ≤ M * (‖a‖ + ‖b‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ((fderiv ℝ T p).le_of_opNorm_le (hM p) _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
  rw [Prod.norm_def]
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

theorem tendsto_of_ae_two {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {M : ℝ} (hM : 0 ≤ M)
    {F A B : ℕ → Lp ℂ 2 ν} {f a b : Lp ℂ 2 ν} (hA : Tendsto A atTop (𝓝 a))
    (hB : Tendsto B atTop (𝓝 b))
    (h : ∀ n, ∀ᵐ x ∂ν, ‖F n x - f x‖ ≤ M * (‖A n x - a x‖ + ‖B n x - b x‖)) :
    Tendsto F atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hA hB ⊢
  have hlim : Tendsto (fun n => M * (‖A n - a‖ + ‖B n - b‖)) atTop (𝓝 0) := by
    simpa using (hA.add hB).const_mul M
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  refine norm_le_of_ae_two hM ?_
  filter_upwards [h n, Lp.coeFn_sub (F n) f, Lp.coeFn_sub (A n) a, Lp.coeFn_sub (B n) b]
    with x h1 h2 h3 h4
  rw [h2, h3, h4]
  exact h1

/-- **Chain rule.** -/
theorem formDomain_comp₂ {I : Interaction} (hI : I.Regular L N) {T : ℂ × ℂ → ℂ}
    (hT : ContDiff ℝ ∞ T) (h0 : T 0 = 0) {M : ℝ} (hM : ∀ p, ‖fderiv ℝ T p‖ ≤ M)
    {w₁ w₂ : GraphSpace L N} (h₁ : w₁ ∈ formDomain L I N) (h₂ : w₂ ∈ formDomain L I N) :
    ∃ w ∈ formDomain L I N,
      ((w .value : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
        fun x => T (w₁ .value x, w₂ .value x)) ∧
      ∀ i a, (w (.grad i a) : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
        fun x => fderiv ℝ T (w₁ .value x, w₂ .value x) (w₁ (.grad i a) x, w₂ (.grad i a) x) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfd : Continuous (fderiv ℝ T) := hT.continuous_fderiv (by simp)
  obtain ⟨u, Φ, hu, hulim⟩ := exists_seq_of_mem h₁
  obtain ⟨v, Ψ, hv, hvlim⟩ := exists_seq_of_mem h₂
  obtain ⟨φ, hφ, hae1⟩ := exists_subseq_ae (tendsto_component hulim .value)
  obtain ⟨ψ, hψ, hae2⟩ := exists_subseq_ae
    ((tendsto_component hvlim .value).comp hφ.tendsto_atTop)
  -- the subsequence along which both values converge almost everywhere
  set s : ℕ → ℕ := fun n => φ (ψ n) with hs
  have hsT : Tendsto s atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hU : ∀ j, Tendsto (fun n => u (s n) j) atTop (𝓝 (w₁ j)) :=
    fun j => (tendsto_component hulim j).comp hsT
  have hV : ∀ j, Tendsto (fun n => v (s n) j) atTop (𝓝 (w₂ j)) :=
    fun j => (tendsto_component hvlim j).comp hsT
  have htrial : ∀ n, IsTrial I fun x => T (Φ (s n) x, Ψ (s n) x) :=
    fun n => (hu (s n)).1.comp₂ (hv (s n)).1 hT h0
  choose z hz using fun n => exists_graph hI (htrial n)
  -- the limit vector
  have hzero : ∀ a b : ℂ, ‖T (a, b)‖ ≤ M * (‖a‖ + ‖b‖) := fun a b => by
    have := lip_of_fderiv hT hM (a, b) 0
    simpa [h0] using this
  have mval : MemLp (fun x => T (w₁ .value x, w₂ .value x)) 2
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) :=
    memLp_of_ae_two (M := M) (hT.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (w₁ .value)).prodMk (Lp.aestronglyMeasurable (w₂ .value))))
      (Eventually.of_forall fun x => hzero _ _)
  have mgrad : ∀ i a, MemLp (fun x => fderiv ℝ T (w₁ .value x, w₂ .value x)
      (w₁ (.grad i a) x, w₂ (.grad i a) x)) 2
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := fun i a => by
    have hc : Continuous fun p : (ℂ × ℂ) × (ℂ × ℂ) => fderiv ℝ T p.1 p.2 :=
      (hfd.comp continuous_fst).clm_apply continuous_snd
    exact memLp_of_ae_two (M := M) (hc.comp_aestronglyMeasurable
      (((Lp.aestronglyMeasurable (w₁ .value)).prodMk (Lp.aestronglyMeasurable (w₂ .value))).prodMk
        ((Lp.aestronglyMeasurable (w₁ (.grad i a))).prodMk
          (Lp.aestronglyMeasurable (w₂ (.grad i a))))))
      (Eventually.of_forall fun x => fderiv_apply_le hM _ _ _)
  have hp1 := pot_eq_of_mem h₁
  have hp2 := pot_eq_of_mem h₂
  have mpot : MemLp (fun x => (√(I.energyAt x) : ℂ) * T (w₁ .value x, w₂ .value x)) 2
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
    refine memLp_of_ae_two (M := M) (a := w₁ .pot) (b := w₂ .pot)
      (((Complex.measurable_ofReal.comp hI.1.sqrt).aestronglyMeasurable).mul
        mval.aestronglyMeasurable) ?_
    filter_upwards [hp1, hp2] with x a1 a2
    rw [a1, a2, norm_mul, norm_mul, norm_mul]
    nlinarith [hzero (w₁ .value x) (w₂ .value x), norm_nonneg (√(I.energyAt x) : ℂ),
      mul_le_mul_of_nonneg_left (hzero (w₁ .value x) (w₂ .value x))
        (norm_nonneg (√(I.energyAt x) : ℂ))]
  let w : GraphSpace L N := WithLp.toLp 2 fun j => match j with
    | .value => mval.toLp _
    | .grad i a => (mgrad i a).toLp _
    | .pot => mpot.toLp _
  have hwv : (w .value : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => T (w₁ .value x, w₂ .value x) := mval.coeFn_toLp
  have hwg : ∀ i a, (w (.grad i a) : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => fderiv ℝ T (w₁ .value x, w₂ .value x) (w₁ (.grad i a) x, w₂ (.grad i a) x) :=
    fun i a => (mgrad i a).coeFn_toLp
  have hwp : (w .pot : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => (√(I.energyAt x) : ℂ) * T (w₁ .value x, w₂ .value x) := mpot.coeFn_toLp
  -- convergence of the three kinds of components
  have cval : Tendsto (fun n => z n .value) atTop (𝓝 (w .value)) := by
    refine tendsto_of_ae_two hM0 (hU .value) (hV .value) fun n => ?_
    filter_upwards [(hz n).1, hwv, (hu (s n)).2.1, (hv (s n)).2.1] with x a1 a2 a3 a4
    rw [a1, a2, a3, a4]
    exact lip_of_fderiv hT hM _ _
  have cpot : Tendsto (fun n => z n .pot) atTop (𝓝 (w .pot)) := by
    refine tendsto_of_ae_two hM0 (hU .pot) (hV .pot) fun n => ?_
    filter_upwards [(hz n).2.2, hwp, (hu (s n)).2.2.2, (hv (s n)).2.2.2, hp1, hp2]
      with x a1 a2 a3 a4 a5 a6
    rw [a1, a2, a3, a4, a5, a6, ← mul_sub, ← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_mul]
    have := mul_le_mul_of_nonneg_left (lip_of_fderiv hT hM (Φ (s n) x, Ψ (s n) x)
      (w₁ .value x, w₂ .value x)) (norm_nonneg (√(I.energyAt x) : ℂ))
    simp only at this
    linarith
  have cgrad : ∀ i a, Tendsto (fun n => z n (.grad i a)) atTop (𝓝 (w (.grad i a))) := by
    intro i a
    -- the error from moving the point at which the derivative is taken
    have mR : ∀ n, MemLp (fun x => fderiv ℝ T (u (s n) .value x, v (s n) .value x)
        (w₁ (.grad i a) x, w₂ (.grad i a) x)) 2
        (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := fun n => by
      have hc : Continuous fun p : (ℂ × ℂ) × (ℂ × ℂ) => fderiv ℝ T p.1 p.2 :=
        (hfd.comp continuous_fst).clm_apply continuous_snd
      exact memLp_of_ae_two (M := M) (hc.comp_aestronglyMeasurable
        (((Lp.aestronglyMeasurable (u (s n) .value)).prodMk
          (Lp.aestronglyMeasurable (v (s n) .value))).prodMk
          ((Lp.aestronglyMeasurable (w₁ (.grad i a))).prodMk
            (Lp.aestronglyMeasurable (w₂ (.grad i a))))))
        (Eventually.of_forall fun x => fderiv_apply_le hM _ _ _)
    let R : ℕ → Lp ℂ 2 (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) :=
      fun n => (mR n).toLp _
    have hR : ∀ n, (R n : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
        fun x => fderiv ℝ T (u (s n) .value x, v (s n) .value x)
          (w₁ (.grad i a) x, w₂ (.grad i a) x) := fun n => (mR n).coeFn_toLp
    have hRlim : Tendsto (fun n => ‖R n - w (.grad i a)‖) atTop (𝓝 0) := by
      refine tendsto_zero_of_dominated
        (B := majorant (2 * M) (w₁ (.grad i a)) (w₂ (.grad i a))) (fun n => ?_) ?_
      · filter_upwards [Lp.coeFn_sub (R n) (w (.grad i a)), hR n, hwg i a,
          majorant_coe (2 * M) (w₁ (.grad i a)) (w₂ (.grad i a))] with x a1 a2 a3 a4
        rw [a1, Pi.sub_apply, a2, a3, a4]
        refine (norm_sub_le _ _).trans ?_
        have b1 := fderiv_apply_le hM (u (s n) .value x, v (s n) .value x)
          (w₁ (.grad i a) x) (w₂ (.grad i a) x)
        have b2 := fderiv_apply_le hM (w₁ .value x, w₂ .value x)
          (w₁ (.grad i a) x) (w₂ (.grad i a) x)
        linarith
      · have hall : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))), ∀ n,
            (R n - w (.grad i a) : Lp ℂ 2 _) x =
              fderiv ℝ T (u (s n) .value x, v (s n) .value x)
                (w₁ (.grad i a) x, w₂ (.grad i a) x) -
              fderiv ℝ T (w₁ .value x, w₂ .value x) (w₁ (.grad i a) x, w₂ (.grad i a) x) := by
          rw [ae_all_iff]
          intro n
          filter_upwards [Lp.coeFn_sub (R n) (w (.grad i a)), hR n, hwg i a] with x a1 a2 a3
          rw [a1, Pi.sub_apply, a2, a3]
        filter_upwards [hall, hae1, hae2] with x a1 a2 a3
        simp_rw [a1]
        have hpt : Tendsto (fun n => (u (s n) .value x, v (s n) .value x)) atTop
            (𝓝 (w₁ .value x, w₂ .value x)) :=
          (a2.comp hψ.tendsto_atTop).prodMk_nhds a3
        have hd := (hfd.tendsto (w₁ .value x, w₂ .value x)).comp hpt
        have hd2 := (((ContinuousLinearMap.apply ℝ ℂ
          (w₁ (.grad i a) x, w₂ (.grad i a) x)).continuous.tendsto _).comp hd).sub_const
            (fderiv ℝ T (w₁ .value x, w₂ .value x) (w₁ (.grad i a) x, w₂ (.grad i a) x))
        simpa [Function.comp_def] using hd2
    have hdiff : Tendsto (fun n => ‖z n (.grad i a) - R n‖) atTop (𝓝 0) := by
      have hA := (tendsto_iff_norm_sub_tendsto_zero.1 (hU (.grad i a)))
      have hB := (tendsto_iff_norm_sub_tendsto_zero.1 (hV (.grad i a)))
      have hlim : Tendsto (fun n => M * (‖u (s n) (.grad i a) - w₁ (.grad i a)‖ +
          ‖v (s n) (.grad i a) - w₂ (.grad i a)‖)) atTop (𝓝 0) := by
        simpa using (hA.add hB).const_mul M
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
      refine norm_le_of_ae_two hM0 ?_
      filter_upwards [Lp.coeFn_sub (z n (.grad i a)) (R n), hR n, (hz n).2.1 i a,
        (hu (s n)).2.1, (hv (s n)).2.1, (hu (s n)).2.2.1 i a, (hv (s n)).2.2.1 i a,
        Lp.coeFn_sub (u (s n) (.grad i a)) (w₁ (.grad i a)),
        Lp.coeFn_sub (v (s n) (.grad i a)) (w₂ (.grad i a))] with x a1 a2 a3 a4 a5 a6 a7 a8 a9
      rw [a1, Pi.sub_apply, a2, a3, a8, a9, Pi.sub_apply, Pi.sub_apply, a4, a5, a6, a7,
        pderiv_comp₂ (hu (s n)).1.smooth (hv (s n)).1.smooth hT, ← map_sub]
      exact fderiv_apply_le hM _ _ _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using hdiff.add hRlim)
    calc ‖z n (.grad i a) - w (.grad i a)‖
        = ‖(z n (.grad i a) - R n) + (R n - w (.grad i a))‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have hzlim : Tendsto z atTop (𝓝 w) := by
    have hpi : Tendsto (fun n => WithLp.ofLp (z n)) atTop (𝓝 (WithLp.ofLp w)) := by
      rw [tendsto_pi_nhds]
      intro j
      cases j with
      | value => exact cval
      | grad i a => exact cgrad i a
      | pot => exact cpot
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hpi
  refine ⟨w, ?_, hwv, hwg⟩
  have hclosed : IsClosed (formDomain L I N : Set (GraphSpace L N)) := by
    rw [formDomain_eq]; exact Submodule.isClosed_topologicalClosure _
  exact hclosed.mem_of_tendsto hzlim
    (Eventually.of_forall fun n => mem_formDomain_of_graph (htrial n) (hz n))

end LandauDrag
