-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.GroundForm
public import LandauDrag.Targets.EvolutionEmbed

@[expose] public section

/-!
# The modulus of a vector of the form domain

If `w` is in the form domain, so is `|w|`, with `∇|w| = Re(conj w ∇w) / |w|`, and zero where
`w = 0`. The modulus does not have more energy, and if the energies agree then `conj w ∇w` is real.
The proof uses the smooth functions `√(ε² + |u|²) - ε` and dominated convergence.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.Ground

open Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- A limit of smooth functions with a common bound for the derivative acts on the form domain. -/
theorem formDomain_lim {I : Interaction} (hI : I.Regular L N) {T : ℕ → ℂ × ℂ → ℂ}
    (hT : ∀ n, ContDiff ℝ ∞ (T n)) (h0 : ∀ n, T n 0 = 0) {M : ℝ}
    (hM : ∀ n p, ‖fderiv ℝ (T n) p‖ ≤ M) {S : ℂ × ℂ → ℂ} {D : ℂ × ℂ → ℂ × ℂ → ℂ}
    (hS : ∀ p, Tendsto (fun n => T n p) atTop (𝓝 (S p)))
    (hD : ∀ p q, Tendsto (fun n => fderiv ℝ (T n) p q) atTop (𝓝 (D p q)))
    {w₁ w₂ : GraphSpace L N} (h₁ : w₁ ∈ formDomain L I N) (h₂ : w₂ ∈ formDomain L I N) :
    ∃ z ∈ formDomain L I N,
      ((z .value : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
        fun x => S (w₁ .value x, w₂ .value x)) ∧
      ∀ i a, (z (.grad i a) : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
        fun x => D (w₁ .value x, w₂ .value x) (w₁ (.grad i a) x, w₂ (.grad i a) x) := by
  have hzero : ∀ n (a b : ℂ), ‖T n (a, b)‖ ≤ M * (‖a‖ + ‖b‖) := fun n a b => by
    have := lip_of_fderiv (hT n) (hM n) (a, b) 0
    simpa [h0 n] using this
  choose y hy hyv hyg using fun n => formDomain_comp₂ hI (hT n) (h0 n) (hM n) h₁ h₂
  obtain ⟨zv, hzv, hzvl⟩ := exists_limit_of_dominated (F := fun n => y n .value)
    (f := fun x => S (w₁ .value x, w₂ .value x))
    (B := majorant M (w₁ .value) (w₂ .value)) (fun n => by
      filter_upwards [hyv n, majorant_coe M (w₁ .value) (w₂ .value)] with x a1 a2
      rw [a1, a2]
      exact hzero n _ _) (by
      filter_upwards [ae_all_iff.2 hyv] with x a1
      simp_rw [a1]
      exact hS _)
  have hg : ∀ i a, ∃ G : H (L := L) N, (G : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      (fun x => D (w₁ .value x, w₂ .value x) (w₁ (.grad i a) x, w₂ (.grad i a) x)) ∧
      Tendsto (fun n => y n (.grad i a)) atTop (𝓝 G) := fun i a =>
    exists_limit_of_dominated (F := fun n => y n (.grad i a))
      (B := majorant M (w₁ (.grad i a)) (w₂ (.grad i a)))
      (fun n => by
        filter_upwards [hyg n i a, majorant_coe M (w₁ (.grad i a)) (w₂ (.grad i a))] with x a1 a2
        rw [a1, a2]
        exact fderiv_apply_le (hM n) _ _ _) (by
        filter_upwards [ae_all_iff.2 fun n => hyg n i a] with x a1
        simp_rw [a1]
        exact hD _ _)
  choose zg hzg hzgl using hg
  obtain ⟨zp, hzp, hzpl⟩ := exists_limit_of_dominated (F := fun n => y n .pot)
    (f := fun x => (√(I.energyAt x) : ℂ) * S (w₁ .value x, w₂ .value x))
    (B := majorant M (w₁ .pot) (w₂ .pot)) (fun n => by
      filter_upwards [pot_eq_of_mem (hy n), hyv n, pot_eq_of_mem h₁, pot_eq_of_mem h₂,
        majorant_coe M (w₁ .pot) (w₂ .pot)] with x a1 a2 a3 a4 a5
      rw [a1, a5, a2, a3, a4, norm_mul, norm_mul, norm_mul]
      have b2 := mul_le_mul_of_nonneg_left (hzero n (w₁ .value x) (w₂ .value x))
        (norm_nonneg (√(I.energyAt x) : ℂ))
      linarith) (by
      filter_upwards [ae_all_iff.2 fun n => pot_eq_of_mem (hy n), ae_all_iff.2 hyv] with x a1 a2
      simp_rw [a1, a2]
      exact (hS _).const_mul _)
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

/-! ### The smooth approximation of the modulus -/

/-- The function `√(ε² + |u|²) - ε`. -/
def modT (ε : ℝ) (p : ℂ × ℂ) : ℂ := ((√(ε ^ 2 + ‖p.1‖ ^ 2) - ε : ℝ) : ℂ)

theorem modT_pos {ε : ℝ} (hε : 0 < ε) (p : ℂ × ℂ) : 0 < ε ^ 2 + ‖p.1‖ ^ 2 := by positivity

theorem modT_zero {ε : ℝ} (hε : 0 < ε) : modT ε 0 = 0 := by
  simp [modT, Real.sqrt_sq hε.le]

theorem contDiff_modT {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (modT ε) := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => ε ^ 2 + ‖p.1‖ ^ 2 :=
    contDiff_const.add (contDiff_fst.norm_sq ℝ)
  exact Complex.ofRealCLM.contDiff.comp
    ((h1.sqrt fun p => (modT_pos hε p).ne').sub contDiff_const)

theorem fderiv_modT {ε : ℝ} (hε : 0 < ε) (p q : ℂ × ℂ) :
    fderiv ℝ (modT ε) p q = ((⟪p.1, q.1⟫_ℝ / √(ε ^ 2 + ‖p.1‖ ^ 2) : ℝ) : ℂ) := by
  have hu : HasDerivAt (fun t : ℝ => p.1 + t • q.1) q.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q.1).const_add p.1
  have hU := hu.norm_sq
  simp only [zero_smul, add_zero] at hU
  have h0 : p + (0 : ℝ) • q = p := by simp
  have hs : HasDerivAt (fun t : ℝ => √(ε ^ 2 + ‖p.1 + t • q.1‖ ^ 2) - ε)
      (⟪p.1, q.1⟫_ℝ / √(ε ^ 2 + ‖p.1‖ ^ 2)) 0 := by
    have h := ((hU.const_add (ε ^ 2)).sqrt (by
      simp only [zero_smul, add_zero]; exact (modT_pos hε p).ne')).sub_const ε
    simp only [zero_smul, add_zero] at h
    rwa [mul_div_mul_left _ _ (two_ne_zero' ℝ)] at h
  have hT : HasDerivAt (fun t : ℝ => modT ε (p + t • q))
      ((⟪p.1, q.1⟫_ℝ / √(ε ^ 2 + ‖p.1‖ ^ 2) : ℝ) : ℂ) 0 := hs.ofReal_comp
  have hline : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
  have hF : HasFDerivAt (modT ε) (fderiv ℝ (modT ε) p) (p + (0 : ℝ) • q) := by
    rw [h0]
    exact ((contDiff_modT hε).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp : HasDerivAt (modT ε ∘ fun t : ℝ => p + t • q) (fderiv ℝ (modT ε) p q) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := modT ε) (f := fun t : ℝ => p + t • q) (0 : ℝ) hF hline
  exact hcomp.unique hT

theorem fderiv_modT_le {ε : ℝ} (hε : 0 < ε) (p : ℂ × ℂ) : ‖fderiv ℝ (modT ε) p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
  have hpos : 0 < √(ε ^ 2 + ‖p.1‖ ^ 2) := Real.sqrt_pos.2 (modT_pos hε p)
  rw [fderiv_modT hε, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hpos,
    div_le_iff₀ hpos, one_mul]
  have h1 : ‖p.1‖ ≤ √(ε ^ 2 + ‖p.1‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  calc |⟪p.1, q.1⟫_ℝ| ≤ ‖p.1‖ * ‖q.1‖ := abs_real_inner_le_norm _ _
    _ ≤ √(ε ^ 2 + ‖p.1‖ ^ 2) * ‖q‖ := by gcongr; exact norm_fst_le q
    _ = _ := mul_comm _ _

theorem tendsto_modT {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (p : ℂ × ℂ) :
    Tendsto (fun n => modT (e n) p) atTop (𝓝 ((‖p.1‖ : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun n => √(e n ^ 2 + ‖p.1‖ ^ 2) - e n) atTop (𝓝 (√(0 ^ 2 + ‖p.1‖ ^ 2) - 0)) :=
    (((he.pow 2).add_const _).sqrt).sub he
  rw [sub_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)] at h1
  exact (Complex.continuous_ofReal.tendsto _).comp h1

theorem tendsto_fderiv_modT {e : ℕ → ℝ} (hpos : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (p q : ℂ × ℂ) : Tendsto (fun n => fderiv ℝ (modT (e n)) p q) atTop
      (𝓝 ((⟪p.1, q.1⟫_ℝ / ‖p.1‖ : ℝ) : ℂ)) := by
  simp_rw [fderiv_modT (hpos _)]
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  by_cases hu : p.1 = 0
  · simp only [hu, inner_zero_left, zero_div]; exact tendsto_const_nhds
  · have h1 : Tendsto (fun n => √(e n ^ 2 + ‖p.1‖ ^ 2)) atTop (𝓝 (√(0 ^ 2 + ‖p.1‖ ^ 2))) :=
      ((he.pow 2).add_const _).sqrt
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)] at h1
    exact tendsto_const_nhds.div h1 (norm_ne_zero_iff.2 hu)

/-! ### The modulus -/

/-- `m` is the modulus of `w`, with its weak gradient. -/
structure IsModulus (I : Interaction) (w m : GraphSpace L N) : Prop where
  mem : m ∈ formDomain L I N
  value : (m .value : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
    fun x => ((‖w .value x‖ : ℝ) : ℂ)
  grad : ∀ i a, (m (.grad i a) : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
    fun x => ((⟪w .value x, w (.grad i a) x⟫_ℝ / ‖w .value x‖ : ℝ) : ℂ)

theorem exists_modulus {I : Interaction} (hI : I.Regular L N) {w : GraphSpace L N}
    (hw : w ∈ formDomain L I N) : ∃ m, IsModulus I w m := by
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have hpos : ∀ n, 0 < e n := fun n => by positivity
  have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, h1, h2, h3⟩ := formDomain_lim hI (T := fun n => modT (e n))
    (S := fun p => ((‖p.1‖ : ℝ) : ℂ)) (D := fun p q => ((⟪p.1, q.1⟫_ℝ / ‖p.1‖ : ℝ) : ℂ))
    (fun n => contDiff_modT (hpos n)) (fun n => modT_zero (hpos n))
    (fun n => fderiv_modT_le (hpos n)) (tendsto_modT hlim) (tendsto_fderiv_modT hpos hlim) hw hw
  exact ⟨m, h1, h2, h3⟩

theorem abs_inner_div_le (u k : ℂ) : |⟪u, k⟫_ℝ / ‖u‖| ≤ ‖k‖ := by
  by_cases hu : u = 0
  · simp [hu]
  · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, mul_comm]
    exact abs_real_inner_le_norm _ _

namespace IsModulus

variable {I : Interaction} {w m : GraphSpace L N}

theorem norm_value (h : IsModulus I w m) : ‖m .value‖ = ‖w .value‖ := by
  have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ‖m .value x‖ = ‖w .value x‖ := by
    filter_upwards [h.value] with x hx
    rw [hx, Complex.norm_real, norm_norm]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h1.mono fun x hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h1.mono fun x hx => hx.ge))

theorem norm_grad_ae (h : IsModulus I w m) (i : Fin N) (a : Fin 3) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ‖m (.grad i a) x‖ ≤ ‖w (.grad i a) x‖ := by
  filter_upwards [h.grad i a] with x hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs]
  exact abs_inner_div_le _ _

theorem norm_grad_le (h : IsModulus I w m) (i : Fin N) (a : Fin 3) :
    ‖m (.grad i a)‖ ≤ ‖w (.grad i a)‖ := Lp.norm_le_norm_of_ae_le (h.norm_grad_ae i a)

theorem norm_pot (h : IsModulus I w m) (hw : w ∈ formDomain L I N) : ‖m .pot‖ = ‖w .pot‖ := by
  have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ‖m .pot x‖ = ‖w .pot x‖ := by
    filter_upwards [h.value, pot_eq_of_mem h.mem, pot_eq_of_mem hw] with x h1 h2 h3
    rw [h2, h3, h1, norm_mul, norm_mul, Complex.norm_real ‖w .value x‖, norm_norm]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h1.mono fun x hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h1.mono fun x hx => hx.ge))

/-- **The modulus does not raise the energy.** -/
theorem energy_le (h : IsModulus I w m) (hw : w ∈ formDomain L I N) :
    formEnergy m ≤ formEnergy w := by
  rw [formEnergy, formEnergy, h.norm_pot hw]
  gcongr with i _ a _
  exact h.norm_grad_le i a

end IsModulus

/-- Two `L²` functions with ordered moduli and the same norm have the same modulus. -/
theorem norm_eq_of_ae_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {A B : Lp ℂ 2 ν}
    (h : ∀ᵐ x ∂ν, ‖A x‖ ≤ ‖B x‖) (hn : ‖A‖ = ‖B‖) : ∀ᵐ x ∂ν, ‖A x‖ = ‖B x‖ := by
  have hsq : ∀ v : Lp ℂ 2 ν, Integrable (fun x => ‖v x‖ ^ 2) ν := fun v =>
    (Lp.memLp v).integrable_norm_pow two_ne_zero
  have hnormsq : ∀ v : Lp ℂ 2 ν, ∫ x, ‖v x‖ ^ 2 ∂ν = ‖v‖ ^ 2 := fun v => by
    have h1 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [← h1, L2.inner_def]
    have h2 : ∫ x, (⟪v x, v x⟫_ℂ).re ∂ν = (∫ x, ⟪v x, v x⟫_ℂ ∂ν).re :=
      integral_re (L2.integrable_inner (𝕜 := ℂ) v v)
    rw [← h2]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (inner_self_eq_norm_sq (𝕜 := ℂ) (v x)).symm)
  have h0 : ∫ x, (‖B x‖ ^ 2 - ‖A x‖ ^ 2) ∂ν = 0 := by
    rw [integral_sub (hsq B) (hsq A), hnormsq, hnormsq, hn, sub_self]
  have h1 := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [h] with x hx
    have := pow_le_pow_left₀ (norm_nonneg _) hx 2
    simpa using this) ((hsq B).sub (hsq A))).1 h0
  filter_upwards [h1] with x hx
  have h2 : ‖B x‖ ^ 2 = ‖A x‖ ^ 2 := sub_eq_zero.1 hx
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2).symm

/-- Where the derivative of the modulus is as large as that of `u`, the product `conj u k` is
real. -/
theorem im_eq_zero_of_abs_inner {u k : ℂ} (h : |⟪u, k⟫_ℝ / ‖u‖| = ‖k‖) :
    (conj u * k).im = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    rw [abs_div, abs_of_pos hn, div_eq_iff hn.ne'] at h
    have h1 : ⟪u, k⟫_ℝ ^ 2 = ‖k‖ ^ 2 * ‖u‖ ^ 2 := by rw [← sq_abs, h, mul_pow]
    rw [Complex.inner, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply] at h1
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h1
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    have h2 : (u.re * k.im + -u.im * k.re) ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 h2

/-- If the modulus has the same energy then `conj w ∇w` is real. -/
theorem IsModulus.im_grad {I : Interaction} {w m : GraphSpace L N} (h : IsModulus I w m)
    (hw : w ∈ formDomain L I N) (he : formEnergy w ≤ formEnergy m) (i : Fin N) (a : Fin 3) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      (conj (w .value x) * w (.grad i a) x).im = 0 := by
  have hle : ∀ i a, ‖m (.grad i a)‖ ^ 2 ≤ ‖w (.grad i a)‖ ^ 2 := fun i a =>
    pow_le_pow_left₀ (norm_nonneg _) (h.norm_grad_le i a) 2
  have h1 : ∑ i, ∑ a, ‖m (.grad i a)‖ ^ 2 = ∑ i, ∑ a, ‖w (.grad i a)‖ ^ 2 := by
    refine le_antisymm (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => hle i a) ?_
    rw [formEnergy, formEnergy, h.norm_pot hw] at he
    linarith
  have h2 := (Finset.sum_eq_sum_iff_of_le fun i _ => Finset.sum_le_sum fun a _ => hle i a).1 h1 i
    (Finset.mem_univ i)
  have h3 := (Finset.sum_eq_sum_iff_of_le fun a _ => hle i a).1 h2 a (Finset.mem_univ a)
  have h4 : ‖m (.grad i a)‖ = ‖w (.grad i a)‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3
  filter_upwards [norm_eq_of_ae_le (h.norm_grad_ae i a) h4, h.grad i a] with x a1 a2
  rw [a2, Complex.norm_real, Real.norm_eq_abs] at a1
  exact im_eq_zero_of_abs_inner a1

end LandauDrag.Ground
