-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.ConeMap

@[expose] public section

/-!
# The energy of a bounded multiple of the ground function

Let `Ω ≥ 0` be a ground vector with energy `E₀` and let `G = F Ω` be in the form domain with `F`
bounded. Then `∑ ∫ |∇G - F ∇Ω|² = q(G) - E₀ ‖G‖²`, for the hard core as well.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

theorem isClosed_formDomain (I : Interaction) :
    IsClosed (formDomain L I N : Set (GraphSpace L N)) := by
  rw [formDomain_eq]; exact Submodule.isClosed_topologicalClosure _

/-- Dominated convergence in `L²`, for a limit that is only given as a function. -/
theorem exists_limit_of_dominated {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {F : ℕ → Lp ℂ 2 ν} {f : Y → ℂ} {B : Lp ℝ 2 ν} (hb : ∀ n, ∀ᵐ x ∂ν, ‖F n x‖ ≤ B x)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ∃ G : Lp ℂ 2 ν, (G : Y → ℂ) =ᵐ[ν] f ∧ Tendsto F atTop (𝓝 G) := by
  have hfB : ∀ᵐ x ∂ν, ‖f x‖ ≤ B x := by
    filter_upwards [ae_all_iff.2 hb, hlim] with x h1 h2
    exact le_of_tendsto h2.norm (Eventually.of_forall h1)
  have hfm : AEStronglyMeasurable f ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => Lp.aestronglyMeasurable (F n)) hlim
  have hf : MemLp f 2 ν := (Lp.memLp B).mono hfm (by
    filter_upwards [hfB] with x hx using hx.trans (le_abs_self _))
  refine ⟨hf.toLp f, hf.coeFn_toLp, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_dominated (B := (2 : ℝ) • B) (fun n => ?_) ?_
  · filter_upwards [Lp.coeFn_sub (F n) (hf.toLp f), hf.coeFn_toLp, hb n, hfB,
      Lp.coeFn_smul (2 : ℝ) B] with x h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h5, Pi.smul_apply, smul_eq_mul]
    exact (norm_sub_le _ _).trans (by linarith)
  · have hall : ∀ᵐ x ∂ν, ∀ n, (F n - hf.toLp f : Lp ℂ 2 ν) x = F n x - f x := by
      rw [ae_all_iff]
      intro n
      filter_upwards [Lp.coeFn_sub (F n) (hf.toLp f), hf.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    filter_upwards [hall, hlim] with x h1 h2
    simp_rw [h1]
    simpa using h2.sub_const (f x)

/-- For `|v| ≤ C |u|` the function `|v|² / |u|² · u` is in the form domain. -/
theorem formDomain_coneLim {I : Interaction} (hI : I.Regular L N) {w₁ w₂ : GraphSpace L N}
    (h₁ : w₁ ∈ formDomain L I N) (h₂ : w₂ ∈ formDomain L I N) {C : ℝ} (hC : 0 ≤ C)
    (hcone : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ‖w₂ .value x‖ ≤ C * ‖w₁ .value x‖) :
    ∃ z ∈ formDomain L I N,
      ((z .value : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
        fun x => coneLim (w₁ .value x, w₂ .value x)) ∧
      ∀ i a, (z (.grad i a) : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
        fun x => coneLimD (w₁ .value x, w₂ .value x) (w₁ (.grad i a) x, w₂ (.grad i a) x) := by
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have hpos : ∀ n, 0 < e n := fun n => by positivity
  have hle : ∀ n, e n ≤ 1 := fun n => by
    rw [he]; simp only
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose M hM using fun n => fderiv_coneT_global (hpos n) (hle n)
  choose y hy hyv hyg using fun n =>
    formDomain_comp₂ hI (contDiff_coneT (hpos n)) (coneT_zero (e n)) (hM n) h₁ h₂
  obtain ⟨zv, hzv, hzvl⟩ := exists_limit_of_dominated (F := fun n => y n .value)
    (f := fun x => coneLim (w₁ .value x, w₂ .value x))
    (B := majorant (C ^ 2) (w₁ .value) (w₁ .value)) (fun n => by
      filter_upwards [hyv n, hcone, majorant_coe (C ^ 2) (w₁ .value) (w₁ .value)] with x a1 a2 a3
      rw [a1, a3]
      refine (coneT_cone (hpos n) (C := C) (p := (w₁ .value x, w₂ .value x)) a2).trans ?_
      gcongr
      exact le_add_of_nonneg_right (norm_nonneg _)) (by
      filter_upwards [ae_all_iff.2 hyv] with x a1
      simp_rw [a1]
      exact tendsto_coneT hlim _)
  have hg : ∀ i a, ∃ G : H (L := L) N, (G : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      (fun x => coneLimD (w₁ .value x, w₂ .value x) (w₁ (.grad i a) x, w₂ (.grad i a) x)) ∧
      Tendsto (fun n => y n (.grad i a)) atTop (𝓝 G) := fun i a =>
    exists_limit_of_dominated (F := fun n => y n (.grad i a))
      (B := majorant (2 * C + 3 * C ^ 2 + 2 * C ^ 3) (w₁ (.grad i a)) (w₂ (.grad i a)))
      (fun n => by
        filter_upwards [hyg n i a, hcone,
          majorant_coe (2 * C + 3 * C ^ 2 + 2 * C ^ 3) (w₁ (.grad i a)) (w₂ (.grad i a))]
          with x a1 a2 a3
        rw [a1, a3]
        exact fderiv_coneT_cone (hpos n) (hle n) hC (p := (w₁ .value x, w₂ .value x)) a2 _) (by
        filter_upwards [ae_all_iff.2 fun n => hyg n i a, hcone] with x a1 a2
        simp_rw [a1]
        exact tendsto_fderiv_coneT hpos hlim (p := (w₁ .value x, w₂ .value x)) a2 _)
  choose zg hzg hzgl using hg
  obtain ⟨zp, hzp, hzpl⟩ := exists_limit_of_dominated (F := fun n => y n .pot)
    (f := fun x => (√(I.energyAt x) : ℂ) * coneLim (w₁ .value x, w₂ .value x))
    (B := majorant (C ^ 2) (w₁ .pot) (w₁ .pot)) (fun n => by
      filter_upwards [pot_eq_of_mem (hy n), hyv n, hcone, pot_eq_of_mem h₁,
        majorant_coe (C ^ 2) (w₁ .pot) (w₁ .pot)] with x a1 a2 a3 a4 a5
      rw [a1, a5, a2, a4, norm_mul, norm_mul]
      have b1 := coneT_cone (hpos n) (C := C) (p := (w₁ .value x, w₂ .value x)) a3
      have b2 := mul_le_mul_of_nonneg_left b1 (norm_nonneg (√(I.energyAt x) : ℂ))
      have b3 : 0 ≤ C ^ 2 * (‖(√(I.energyAt x) : ℂ)‖ * ‖w₁ .value x‖) := by positivity
      simp only at b2
      linarith) (by
      filter_upwards [ae_all_iff.2 fun n => pot_eq_of_mem (hy n), ae_all_iff.2 hyv] with x a1 a2
      simp_rw [a1, a2]
      exact (tendsto_coneT hlim _).const_mul _)
  let z : GraphSpace L N := WithLp.toLp 2 fun j => match j with
    | .value => zv
    | .grad i a => zg i a
    | .pot => zp
  have hzlim : Tendsto y atTop (𝓝 z) := by
    have hpi : Tendsto (fun n => WithLp.ofLp (y n)) atTop (𝓝 (WithLp.ofLp z)) := by
      rw [tendsto_pi_nhds]
      intro j
      cases j with
      | value => exact hzvl
      | grad i a => exact hzgl i a
      | pot => exact hzpl
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hpi
  exact ⟨z, (isClosed_formDomain I).mem_of_tendsto hzlim (Eventually.of_forall hy), hzv, hzg⟩

/-- The weak gradient of a vector of the form domain vanishes where the vector vanishes. -/
theorem grad_eq_zero_on_zero {I : Interaction} (hI : I.Regular L N) {w : GraphSpace L N}
    (h : w ∈ formDomain L I N) (i : Fin N) (a : Fin 3) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      w .value x = 0 → w (.grad i a) x = 0 := by
  obtain ⟨z, hz, hzv, hzg⟩ := formDomain_coneLim hI h h zero_le_one
    (Eventually.of_forall fun x => by rw [one_mul])
  have hval : z .value = w .value := by
    ext1
    filter_upwards [hzv] with x hx
    rw [hx, coneLim]
    by_cases h0 : w .value x = 0
    · simp [h0]
    · have : ‖w .value x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
      simp [div_self this]
  have hgrad := grad_unique hz h hval i a
  filter_upwards [hzg i a] with x hx h0
  rw [← hgrad, hx, coneLimD]
  simp [h0]

/-- The weak gradient of a real function is real. -/
theorem grad_real {I : Interaction} (hI : I.Regular L N) {w : GraphSpace L N}
    (h : w ∈ formDomain L I N)
    (hreal : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ((w .value x).re : ℂ) = w .value x) (i : Fin N) (a : Fin 3) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ((w (.grad i a) x).re : ℂ) = w (.grad i a) x := by
  let T : ℂ × ℂ →L[ℝ] ℂ := (Complex.ofRealCLM.comp Complex.reCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hT : ∀ p, fderiv ℝ T p = T := fun p => T.fderiv
  obtain ⟨z, hz, hzv, hzg⟩ := formDomain_comp₂ hI (T := T) T.contDiff (map_zero T) (M := ‖T‖)
    (fun p => by rw [hT]) h h
  have hval : z .value = w .value := by
    ext1
    filter_upwards [hzv, hreal] with x h1 h2
    rw [h1]; exact h2
  have hgrad := grad_unique hz h hval i a
  filter_upwards [hzg i a] with x hx
  rw [hgrad, hT] at hx
  exact hx.symm

/-- The sesquilinear form of the energy. -/
def formInner (w v : GraphSpace L N) : ℂ :=
  (∑ i, ∑ a, ⟪w (.grad i a), v (.grad i a)⟫_ℂ) + ⟪w .pot, v .pot⟫_ℂ

theorem formEnergy_add_smul (w v : GraphSpace L N) (t : ℝ) :
    formEnergy (w + (t : ℂ) • v) =
      formEnergy w + 2 * t * (formInner w v).re + t ^ 2 * formEnergy v := by
  have h : ∀ a b : H (L := L) N, ‖a + (t : ℂ) • b‖ ^ 2 =
      ‖a‖ ^ 2 + 2 * t * (⟪a, b⟫_ℂ).re + t ^ 2 * ‖b‖ ^ 2 := fun a b => by
    rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    ring
  simp only [formEnergy, formInner, PiLp.add_apply, PiLp.smul_apply, h, Complex.add_re,
    Complex.re_sum, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  ring

theorem formEnergy_nonneg (w : GraphSpace L N) : 0 ≤ formEnergy w := by
  unfold formEnergy; positivity

/-- A normalised minimiser bounds the energy of every vector of the form domain. -/
theorem formEnergy_ge {I : Interaction} {w : GraphSpace L N}
    (hmin : ∀ w' ∈ formDomain L I N, ‖w' .value‖ = 1 → formEnergy w ≤ formEnergy w')
    {v : GraphSpace L N} (hv : v ∈ formDomain L I N) :
    formEnergy w * ‖v .value‖ ^ 2 ≤ formEnergy v := by
  by_cases h0 : ‖v .value‖ = 0
  · rw [h0]; simpa using formEnergy_nonneg v
  · have hscale : formEnergy (((‖v .value‖⁻¹ : ℝ) : ℂ) • v) = ‖v .value‖⁻¹ ^ 2 * formEnergy v := by
      have hn : ∀ b : H (L := L) N, ‖((‖v .value‖⁻¹ : ℝ) : ℂ) • b‖ ^ 2 =
          ‖v .value‖⁻¹ ^ 2 * ‖b‖ ^ 2 := fun b => by
        rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [formEnergy, PiLp.smul_apply, hn, Finset.mul_sum, mul_add]
    have h1 := hmin (((‖v .value‖⁻¹ : ℝ) : ℂ) • v) (Submodule.smul_mem _ _ hv) (by
      rw [PiLp.smul_apply, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0])
    rw [hscale] at h1
    have hpos : 0 < ‖v .value‖ ^ 2 := by positivity
    calc formEnergy w * ‖v .value‖ ^ 2
        ≤ ‖v .value‖⁻¹ ^ 2 * formEnergy v * ‖v .value‖ ^ 2 := by gcongr
      _ = formEnergy v := by field_simp

/-- **The ground state equation** in weak form. -/
theorem ground_equation {I : Interaction} {w : GraphSpace L N} (hw : w ∈ formDomain L I N)
    (hnorm : ‖w .value‖ = 1)
    (hmin : ∀ w' ∈ formDomain L I N, ‖w' .value‖ = 1 → formEnergy w ≤ formEnergy w')
    {v : GraphSpace L N} (hv : v ∈ formDomain L I N) :
    (formInner w v).re = formEnergy w * (⟪w .value, v .value⟫_ℂ).re := by
  set A : ℝ := (formInner w v).re - formEnergy w * (⟪w .value, v .value⟫_ℂ).re with hA
  set B : ℝ := formEnergy v - formEnergy w * ‖v .value‖ ^ 2 with hB
  have key : ∀ t : ℝ, 0 ≤ 2 * t * A + t ^ 2 * B := by
    intro t
    have h := formEnergy_ge hmin (Submodule.add_mem _ hw (Submodule.smul_mem _ (t : ℂ) hv))
    rw [formEnergy_add_smul] at h
    have hn : ‖(w + (t : ℂ) • v) .value‖ ^ 2 =
        1 + 2 * t * (⟪w .value, v .value⟫_ℂ).re + t ^ 2 * ‖v .value‖ ^ 2 := by
      rw [PiLp.add_apply, PiLp.smul_apply, @norm_add_sq ℂ, inner_smul_right, norm_smul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, hnorm]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
      ring
    rw [hn] at h
    rw [hA, hB]; nlinarith
  have hzero : A = 0 := by
    by_contra hne
    have hB1 : 0 < |B| + 1 := by positivity
    have h := key (-(A / (|B| + 1)))
    have h2 : (A / (|B| + 1)) ^ 2 * B ≤ A ^ 2 / (|B| + 1) := by
      rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hB1]
      have : B ≤ |B| + 1 := (le_abs_self B).trans (by linarith)
      nlinarith [sq_nonneg A, mul_nonneg (sq_nonneg A) hB1.le,
        mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg A) hB1.le)]
    have h3 : 0 < A ^ 2 / (|B| + 1) := by positivity
    have h4 : 2 * -(A / (|B| + 1)) * A = -(2 * (A ^ 2 / (|B| + 1))) := by ring
    rw [neg_sq, h4] at h
    linarith
  linarith

/-- The pointwise identity behind the energy identity. -/
theorem cone_pointwise {s : ℝ} (hs : 0 ≤ s) {h : ℝ} {F k : ℂ} (h0 : s = 0 → h = 0 ∧ k = 0) :
    ‖k - F * h‖ ^ 2 =
      ‖k‖ ^ 2 - (⟪(h : ℂ), coneLimD ((s : ℂ), F * s) ((h : ℂ), k)⟫_ℂ).re := by
  rcases hs.eq_or_lt with rfl | hpos
  · obtain ⟨rfl, rfl⟩ := h0 rfl
    simp
  · have hne : s ≠ 0 := hpos.ne'
    have hD : coneLimD ((s : ℂ), F * s) ((h : ℂ), k) =
        ((2 * (F.re * k.re + F.im * k.im) - (F.re ^ 2 + F.im ^ 2) * h : ℝ) : ℂ) := by
      have e1 : ‖F * (s : ℂ)‖ ^ 2 = (F.re ^ 2 + F.im ^ 2) * s ^ 2 := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
          Complex.normSq_apply]; ring
      have e2 : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have e3 : ⟪F * (s : ℂ), k⟫_ℝ = s * (F.re * k.re + F.im * k.im) := by
        rw [Complex.inner]; simp; ring
      have e4 : ⟪(s : ℂ), (h : ℂ)⟫_ℝ = s * h := by
        rw [Complex.inner]; simp; ring
      rw [coneLimD]
      simp only [e1, e2, e3, e4]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      field_simp
      ring
    rw [hD, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring

/-- **The energy identity for a bounded multiple of the ground function.** The ground function
`Ω = w.value` is nonnegative and `g` is a vector of the form domain with value `F Ω`, where `F`
is bounded. No regularity of `F` is assumed and the hard core is allowed. -/
theorem energy_identity {I : Interaction} (hI : I.Regular L N) {w : GraphSpace L N}
    (hw : w ∈ formDomain L I N) (hnorm : ‖w .value‖ = 1)
    (hmin : ∀ w' ∈ formDomain L I N, ‖w' .value‖ = 1 → formEnergy w ≤ formEnergy w')
    (hpos : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      0 ≤ (w .value x).re ∧ ((w .value x).re : ℂ) = w .value x)
    {g : GraphSpace L N} (hg : g ∈ formDomain L I N) {F : Config L N → ℂ} {C : ℝ}
    (hF : ∀ x, ‖F x‖ ≤ C)
    (hgF : (g .value : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => F x * w .value x) :
    (∀ i a, Integrable (fun x => ‖g (.grad i a) x - F x * w (.grad i a) x‖ ^ 2)
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L)))) ∧
    ∑ i, ∑ a, ∫ x, ‖g (.grad i a) x - F x * w (.grad i a) x‖ ^ 2
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) =
      formEnergy g - formEnergy w * ‖g .value‖ ^ 2 := by
  rcases isEmpty_or_nonempty (Config L N) with hE | ⟨⟨x₀⟩⟩
  · exact (IsEmpty.false (α := Config L N) (fun _ _ => 0)).elim
  have hC : 0 ≤ C := (norm_nonneg _).trans (hF x₀)
  have hcone : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ‖g .value x‖ ≤ C * ‖w .value x‖ := by
    filter_upwards [hgF] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hF x) (norm_nonneg _)
  obtain ⟨z, hz, hzv, hzg⟩ := formDomain_coneLim hI hw hg hC hcone
  have hreal := grad_real hI hw (by filter_upwards [hpos] with x hx using hx.2)
  -- the pointwise identity for each derivative
  have hpt : ∀ i a, (fun x => ‖g (.grad i a) x - F x * w (.grad i a) x‖ ^ 2)
      =ᵐ[Measure.pi fun _ : Fin N => (volume : Measure (Torus L))]
      fun x => ‖g (.grad i a) x‖ ^ 2 - (⟪w (.grad i a) x, z (.grad i a) x⟫_ℂ).re := by
    intro i a
    filter_upwards [hpos, hgF, hzg i a, hreal i a, grad_eq_zero_on_zero hI hw i a,
      grad_eq_zero_on_zero hI hg i a] with x a1 a2 a3 a4 a5 a6
    have h := cone_pointwise (s := (w .value x).re) a1.1 (h := (w (.grad i a) x).re) (F := F x)
      (k := g (.grad i a) x) (fun h0 => by
        have hv : w .value x = 0 := by rw [← a1.2, h0]; simp
        refine ⟨by rw [a5 hv]; simp, a6 ?_⟩
        rw [a2, hv, mul_zero])
    rw [a1.2, a4, ← a2, ← a3] at h
    exact h
  have hsq : ∀ v : H (L := L) N, Integrable (fun x => ‖v x‖ ^ 2)
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := fun v =>
    (Lp.memLp v).integrable_norm_pow two_ne_zero
  have hin : ∀ u v : H (L := L) N, Integrable (fun x => (⟪u x, v x⟫_ℂ).re)
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := fun u v =>
    (L2.integrable_inner (𝕜 := ℂ) u v).re
  have hinner : ∀ u v : H (L := L) N, ∫ x, (⟪u x, v x⟫_ℂ).re
      ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) = (⟪u, v⟫_ℂ).re := fun u v => by
    rw [L2.inner_def]
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) u v)
  have hnormsq : ∀ v : H (L := L) N, ∫ x, ‖v x‖ ^ 2
      ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) = ‖v‖ ^ 2 := fun v => by
    have h1 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [← h1, ← hinner]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (inner_self_eq_norm_sq (𝕜 := ℂ) (v x)).symm)
  refine ⟨fun i a => ((hsq _).sub (hin _ _)).congr (hpt i a).symm, ?_⟩
  have hterm : ∀ i a, ∫ x, ‖g (.grad i a) x - F x * w (.grad i a) x‖ ^ 2
      ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) =
      ‖g (.grad i a)‖ ^ 2 - (⟪w (.grad i a), z (.grad i a)⟫_ℂ).re := fun i a => by
    rw [integral_congr_ae (hpt i a), integral_sub (hsq _) (hin _ _), hnormsq, hinner]
  simp_rw [hterm, Finset.sum_sub_distrib]
  -- the two pairings that remain
  have hlim : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      (⟪w .value x, z .value x⟫_ℂ).re = ‖g .value x‖ ^ 2 := by
    filter_upwards [hzv, hcone] with x a1 a2
    rw [a1, coneLim]
    by_cases h0 : w .value x = 0
    · have hg0 : g .value x = 0 := by
        rw [h0, norm_zero, mul_zero] at a2; exact norm_le_zero_iff.1 a2
      simp [h0, hg0]
    · have hne : ‖w .value x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
      rw [← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
      change (((‖g .value x‖ ^ 2 / ‖w .value x‖ ^ 2 : ℝ) : ℂ) * ((‖w .value x‖ : ℝ) : ℂ) ^ 2).re = _
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, div_mul_cancel₀ _ hne]
  have hval : (⟪w .value, z .value⟫_ℂ).re = ‖g .value‖ ^ 2 := by
    rw [← hinner, ← hnormsq]; exact integral_congr_ae hlim
  have hpot : (⟪w .pot, z .pot⟫_ℂ).re = ‖g .pot‖ ^ 2 := by
    rw [← hinner, ← hnormsq]
    refine integral_congr_ae ?_
    filter_upwards [hlim, pot_eq_of_mem hw, pot_eq_of_mem hz, pot_eq_of_mem hg] with x a1 a2 a3 a4
    rw [a2, a3, a4, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right, norm_mul,
      mul_pow, ← a1, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  have heq := ground_equation hw hnorm hmin hz
  rw [formInner, Complex.add_re, hval, hpot, Complex.re_sum] at heq
  simp_rw [Complex.re_sum] at heq
  rw [formEnergy]
  linarith

end LandauDrag
