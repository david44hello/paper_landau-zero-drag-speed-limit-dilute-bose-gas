-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.CompactEmbed
public import LandauDrag.Targets.GroundPositive
public import LandauDrag.Targets.GasesGround
public import LandauDrag.GroundSpaces

@[expose] public section

/-!
# The ground space at fixed volume

The two statements on the ground space, for hard spheres and for bounded pair potentials. The
resolvent is compact and the modulus of a ground vector is a ground vector. For a bounded pair
potential a nonnegative ground vector `Ψ` is positive almost everywhere: the gradients of
`log (1 + Ψ² / ε²)` are bounded in `L²` uniformly in `ε`, and this excludes a zero set of positive
measure. Then every real ground vector has one sign, and the ground vector is unique up to a phase.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.GroundInputs

open Ground CompactEmbed GasFacts

variable {L : ℝ} [Fact (0 < L)] {N : ℕ} {I : Interaction} {E : ℝ} {w v : GraphSpace L N}

/-! ### The vectors with the least energy -/

/-- The number `E` bounds the form from below. -/
def Below (L : ℝ) [Fact (0 < L)] (I : Interaction) (N : ℕ) (E : ℝ) : Prop :=
  ∀ v ∈ formDomain L I N, E * ‖v .value‖ ^ 2 ≤ formEnergy v

/-- The vectors of the form domain with energy `E ‖v‖²`. -/
def Least (I : Interaction) (E : ℝ) (v : GraphSpace L N) : Prop :=
  v ∈ formDomain L I N ∧ formEnergy v = E * ‖v .value‖ ^ 2

theorem coef_zero {A B : ℝ} (h : ∀ s : ℝ, 0 ≤ 2 * s * A + s ^ 2 * B) : A = 0 := by
  by_contra hne
  have h1 := h (-(A / (|B| + 1)))
  have hc : 0 < |B| + 1 := by positivity
  have h2 : (A / (|B| + 1)) ^ 2 * B ≤ A ^ 2 / (|B| + 1) := by
    have h5 : B ≤ |B| + 1 := by linarith [le_abs_self B]
    calc _ ≤ (A / (|B| + 1)) ^ 2 * (|B| + 1) := by gcongr
      _ = _ := by field_simp
  have h3 : 0 < A ^ 2 / (|B| + 1) := by positivity
  have h4 : 2 * -(A / (|B| + 1)) * A = -(2 * (A ^ 2 / (|B| + 1))) := by ring
  rw [neg_sq, h4] at h1
  linarith

theorem norm_sq_add_smul (a b : H (L := L) N) (t : ℝ) :
    ‖a + (t : ℂ) • b‖ ^ 2 = ‖a‖ ^ 2 + 2 * t * (⟪a, b⟫_ℂ).re + t ^ 2 * ‖b‖ ^ 2 := by
  rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  ring

/-- The equation for a vector with the least energy. -/
theorem Least.pairing (hE : Below L I N E) (hw : Least I E w) (hv : v ∈ formDomain L I N) :
    (formInner w v).re = E * (⟪w .value, v .value⟫_ℂ).re := by
  have h : ∀ s : ℝ, 0 ≤ 2 * s * ((formInner w v).re - E * (⟪w .value, v .value⟫_ℂ).re) +
      s ^ 2 * (formEnergy v - E * ‖v .value‖ ^ 2) := fun s => by
    have h1 := hE _ (Submodule.add_mem _ hw.1 (Submodule.smul_mem _ (s : ℂ) hv))
    rw [formEnergy_add_smul, PiLp.add_apply, PiLp.smul_apply, norm_sq_add_smul, hw.2] at h1
    linarith
  linarith [coef_zero h]

theorem Least.add_smul (hE : Below L I N E) (hw : Least I E w) (hv : Least I E v) (t : ℝ) :
    Least I E (w + (t : ℂ) • v) := by
  refine ⟨Submodule.add_mem _ hw.1 (Submodule.smul_mem _ _ hv.1), ?_⟩
  rw [formEnergy_add_smul, PiLp.add_apply, PiLp.smul_apply, norm_sq_add_smul, hw.2, hv.2,
    hw.pairing hE hv.1]
  ring

theorem Least.smul (hw : Least I E w) (z : ℂ) : Least I E (z • w) := by
  refine ⟨Submodule.smul_mem _ _ hw.1, ?_⟩
  have h : formEnergy (z • w) = ‖z‖ ^ 2 * formEnergy w := by
    simp only [formEnergy, PiLp.smul_apply, norm_smul, mul_pow, Finset.mul_sum, mul_add]
  rw [h, hw.2, PiLp.smul_apply, norm_smul]
  ring

theorem Least.modulus (hE : Below L I N E) (hw : Least I E w) {m : GraphSpace L N}
    (hm : IsModulus I w m) : Least I E m :=
  ⟨hm.mem, le_antisymm (by rw [hm.norm_value, ← hw.2]; exact hm.energy_le hw.1) (hE m hm.mem)⟩

theorem norm_congr_ae {F G : H (L := L) N} (h : ∀ᵐ x ∂conf L N, ‖F x‖ = ‖G x‖) : ‖F‖ = ‖G‖ :=
  le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.ge))

/-- The complex conjugate has the same energy. -/
theorem Least.exists_conj (hI : I.Regular L N) (hw : Least I E w) :
    ∃ c, Least I E c ∧ (c .value : Config L N → ℂ) =ᵐ[conf L N] fun x => conj (w .value x) := by
  let T : ℂ × ℂ →L[ℝ] ℂ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hT : ∀ p, fderiv ℝ T p = T := fun p => T.fderiv
  obtain ⟨c, hc, hcv, hcg⟩ := formDomain_comp₂ hI (T := T) T.contDiff (map_zero T) (M := ‖T‖)
    (fun p => by rw [hT]) hw.1 hw.1
  have h1 : ∀ᵐ x ∂conf L N, ‖c .value x‖ = ‖w .value x‖ := by
    filter_upwards [hcv] with x hx
    rw [hx]; exact RCLike.norm_conj _
  have h2 : ∀ i a, ‖c (.grad i a)‖ = ‖w (.grad i a)‖ := fun i a => norm_congr_ae (by
    filter_upwards [hcg i a] with x hx
    rw [hx, hT]; exact RCLike.norm_conj _)
  have h3 : ‖c .pot‖ = ‖w .pot‖ := norm_congr_ae (by
    filter_upwards [h1, pot_eq_of_mem hc, pot_eq_of_mem hw.1] with x a1 a2 a3
    rw [a2, a3, norm_mul, norm_mul, a1])
  refine ⟨c, ⟨hc, ?_⟩, hcv⟩
  rw [norm_congr_ae h1, ← hw.2, formEnergy, formEnergy, h3]
  simp_rw [h2]

/-- A ground vector is a normalised vector with the least energy. -/
theorem exists_least {Φ : H (L := L) N} (h : IsGround I Φ) :
    ∃ E w, Below L I N E ∧ 0 ≤ E ∧ Least I E w ∧ w .value = Φ := by
  obtain ⟨hn, w, hw, rfl, hmin⟩ := h
  exact ⟨formEnergy w, w, fun v hv => formEnergy_ge hmin hv, formEnergy_nonneg w,
    ⟨hw, by rw [hn]; ring⟩, rfl⟩

theorem Least.isGround (hE : Below L I N E) (hw : Least I E w) (hn : ‖w .value‖ = 1) :
    IsGround I (w .value) := by
  refine ⟨hn, w, hw.1, rfl, fun w' hw' hn' => ?_⟩
  have h := hE w' hw'
  rw [hn'] at h
  rw [hw.2, hn]
  exact h

/-! ### The modulus of a ground vector -/

/-- **The modulus of a ground vector is a ground vector.** -/
theorem exists_positive (hI : I.Regular L N) {Φ : H (L := L) N} (h : IsGround I Φ) :
    ∃ Ψ : H (L := L) N, IsPositiveGround I Ψ ∧ ∀ᵐ x ∂conf L N, ‖Φ x‖ = ‖Ψ x‖ := by
  obtain ⟨E, w, hE, -, hw, rfl⟩ := exists_least h
  obtain ⟨m, hm⟩ := exists_modulus hI hw.1
  refine ⟨m .value, ⟨(hw.modulus hE hm).isGround hE (hm.norm_value.trans h.1), ?_⟩, ?_⟩
  · filter_upwards [hm.value] with x hx
    rw [hx, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨norm_nonneg _, rfl⟩
  · filter_upwards [hm.value] with x hx
    rw [hx, Complex.norm_real, norm_norm]

/-- **The ground space of hard spheres.** -/
theorem hardGroundSpace : HardGroundSpace := fun _ _ _ r _ _ =>
  ⟨isCompactOperator_resolvent _, fun _ hΦ => exists_positive (regular_hardCore r) hΦ⟩

/-! ### Functions of the modulus -/

/-- The function `φ(ε² + |u|²) - φ(ε²)` of `u`. -/
def radial (φ : ℝ → ℝ) (ε : ℝ) (p : ℂ × ℂ) : ℂ :=
  ((φ (ε ^ 2 + ‖p.1‖ ^ 2) - φ (ε ^ 2) : ℝ) : ℂ)

section Radial

variable {φ : ℝ → ℝ} {ε : ℝ}

theorem contDiff_radial (hφ : ∀ s, 0 < s → ContDiffAt ℝ ∞ φ s) (hε : 0 < ε) :
    ContDiff ℝ ∞ (radial φ ε) := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => ε ^ 2 + ‖p.1‖ ^ 2 :=
    contDiff_const.add (contDiff_fst.norm_sq ℝ)
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => φ (ε ^ 2 + ‖p.1‖ ^ 2) :=
    contDiff_iff_contDiffAt.2 fun p => (hφ _ (modT_pos hε p)).comp p h1.contDiffAt
  exact Complex.ofRealCLM.contDiff.comp (h2.sub contDiff_const)

theorem fderiv_radial (hφ : ∀ s, 0 < s → ContDiffAt ℝ ∞ φ s) (hε : 0 < ε) (p q : ℂ × ℂ) :
    fderiv ℝ (radial φ ε) p q =
      ((deriv φ (ε ^ 2 + ‖p.1‖ ^ 2) * (2 * ⟪p.1, q.1⟫_ℝ) : ℝ) : ℂ) := by
  have hu : HasDerivAt (fun t : ℝ => p.1 + t • q.1) q.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q.1).const_add p.1
  have hU := hu.norm_sq
  simp only [zero_smul, add_zero] at hU
  have h0 : p + (0 : ℝ) • q = p := by simp
  have hd : HasDerivAt φ (deriv φ (ε ^ 2 + ‖p.1‖ ^ 2)) (ε ^ 2 + ‖p.1 + (0 : ℝ) • q.1‖ ^ 2) := by
    rw [zero_smul, add_zero]
    exact ((hφ _ (modT_pos hε p)).differentiableAt (by simp)).hasDerivAt
  have hs : HasDerivAt (fun t : ℝ => φ (ε ^ 2 + ‖p.1 + t • q.1‖ ^ 2) - φ (ε ^ 2))
      (deriv φ (ε ^ 2 + ‖p.1‖ ^ 2) * (2 * ⟪p.1, q.1⟫_ℝ)) 0 :=
    (HasDerivAt.comp (h₂ := φ) (h := fun t : ℝ => ε ^ 2 + ‖p.1 + t • q.1‖ ^ 2) (0 : ℝ) hd
      (hU.const_add (ε ^ 2))).sub_const _
  have hT : HasDerivAt (fun t : ℝ => radial φ ε (p + t • q))
      ((deriv φ (ε ^ 2 + ‖p.1‖ ^ 2) * (2 * ⟪p.1, q.1⟫_ℝ) : ℝ) : ℂ) 0 := hs.ofReal_comp
  have hline : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
  have hF : HasFDerivAt (radial φ ε) (fderiv ℝ (radial φ ε) p) (p + (0 : ℝ) • q) := by
    rw [h0]
    exact ((contDiff_radial hφ hε).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp : HasDerivAt (radial φ ε ∘ fun t : ℝ => p + t • q) (fderiv ℝ (radial φ ε) p q) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := radial φ ε) (f := fun t : ℝ => p + t • q) (0 : ℝ) hF hline
  exact hcomp.unique hT

theorem radial_form (hI : I.Regular L N) (hφ : ∀ s, 0 < s → ContDiffAt ℝ ∞ φ s) (hε : 0 < ε)
    {M : ℝ} (hM : ∀ p : ℂ, |deriv φ (ε ^ 2 + ‖p‖ ^ 2)| * (2 * ‖p‖) ≤ M)
    (hw : w ∈ formDomain L I N) :
    ∃ z ∈ formDomain L I N, ((z .value : Config L N → ℂ) =ᵐ[conf L N]
      fun x => ((φ (ε ^ 2 + ‖w .value x‖ ^ 2) - φ (ε ^ 2) : ℝ) : ℂ)) ∧
      ∀ i a, (z (.grad i a) : Config L N → ℂ) =ᵐ[conf L N] fun x =>
        ((deriv φ (ε ^ 2 + ‖w .value x‖ ^ 2) * (2 * ⟪w .value x, w (.grad i a) x⟫_ℝ) : ℝ) : ℂ) := by
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  obtain ⟨z, hz, h1, h2⟩ := formDomain_comp₂ hI (contDiff_radial hφ hε) (by simp [radial])
    (M := M) (fun p => ContinuousLinearMap.opNorm_le_bound _ hM0 fun q => by
      rw [fderiv_radial hφ hε, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
      calc _ ≤ |deriv φ (ε ^ 2 + ‖p.1‖ ^ 2)| * (2 * (‖p.1‖ * ‖q.1‖)) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ = |deriv φ (ε ^ 2 + ‖p.1‖ ^ 2)| * (2 * ‖p.1‖) * ‖q.1‖ := by ring
        _ ≤ M * ‖q‖ := by gcongr; exacts [hM p.1, norm_fst_le q]) hw hw
  refine ⟨z, hz, h1, fun i a => ?_⟩
  filter_upwards [h2 i a] with x hx
  rw [hx, fderiv_radial hφ hε]

end Radial

/-! ### The logarithm estimate -/

/-- The function `1 / √s`. -/
def rootInv (s : ℝ) : ℝ := (√s)⁻¹

/-- The function `log s / 2`. -/
def halfLog (s : ℝ) : ℝ := Real.log s / 2

theorem contDiffAt_rootInv (s : ℝ) (hs : 0 < s) : ContDiffAt ℝ ∞ rootInv s :=
  (contDiffAt_id.sqrt hs.ne').inv (Real.sqrt_pos.2 hs).ne'

theorem contDiffAt_halfLog (s : ℝ) (hs : 0 < s) : ContDiffAt ℝ ∞ halfLog s :=
  (contDiffAt_id.log hs.ne').div_const 2

theorem deriv_rootInv {s : ℝ} (hs : 0 < s) : deriv rootInv s = -(1 / (2 * (s * √s))) := by
  have h1 := (Real.hasDerivAt_sqrt hs.ne').inv (Real.sqrt_pos.2 hs).ne'
  rw [show rootInv = (Real.sqrt)⁻¹ from rfl, h1.deriv, Real.sq_sqrt hs.le]
  have := (Real.sqrt_pos.2 hs).ne'
  field_simp

theorem deriv_halfLog {s : ℝ} (hs : 0 < s) : deriv halfLog s = 1 / (2 * s) := by
  have h1 := (Real.hasDerivAt_log hs.ne').div_const 2
  rw [show halfLog = fun s => Real.log s / 2 from rfl, h1.deriv]
  field_simp

theorem norm_le_root {ε : ℝ} (p : ℂ) : ‖p‖ ≤ √(ε ^ 2 + ‖p‖ ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])

theorem bound_rootInv {ε : ℝ} (hε : 0 < ε) (p : ℂ) :
    |deriv rootInv (ε ^ 2 + ‖p‖ ^ 2)| * (2 * ‖p‖) ≤ 1 / ε ^ 2 := by
  have hD : 0 < ε ^ 2 + ‖p‖ ^ 2 := by positivity
  have hr := Real.sqrt_pos.2 hD
  rw [deriv_rootInv hD, abs_neg, abs_of_pos (by positivity)]
  calc _ ≤ 1 / (2 * ((ε ^ 2 + ‖p‖ ^ 2) * √(ε ^ 2 + ‖p‖ ^ 2))) * (2 * √(ε ^ 2 + ‖p‖ ^ 2)) := by
        gcongr; exact norm_le_root p
    _ = 1 / (ε ^ 2 + ‖p‖ ^ 2) := by field_simp
    _ ≤ _ := by gcongr; nlinarith [sq_nonneg ‖p‖]

theorem bound_halfLog {ε : ℝ} (hε : 0 < ε) (p : ℂ) :
    |deriv halfLog (ε ^ 2 + ‖p‖ ^ 2)| * (2 * ‖p‖) ≤ 1 / ε := by
  have hD : 0 < ε ^ 2 + ‖p‖ ^ 2 := by positivity
  rw [deriv_halfLog hD, abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul,
    div_le_div_iff₀ (by positivity) hε]
  nlinarith [sq_nonneg (ε - ‖p‖), sq_nonneg ε, sq_nonneg ‖p‖]

/-- The constant function belongs to the form domain, with zero gradient. -/
def HasOne (L : ℝ) [Fact (0 < L)] (I : Interaction) (N : ℕ) : Prop :=
  ∃ o ∈ formDomain L I N, ((o .value : Config L N → ℂ) =ᵐ[conf L N] fun _ => 1) ∧
    ∀ i a, (o (.grad i a) : Config L N → ℂ) =ᵐ[conf L N] fun _ => 0

/-- The potential energy takes values in `[0, b]`. -/
def Bounded (L : ℝ) (I : Interaction) (N : ℕ) [Fact (0 < L)] (b : ℝ) : Prop :=
  ∀ x : Config L N, I.energyAt x ∈ Set.Icc 0 b

theorem re_inner_ofReal (g : ℂ) (r : ℝ) : (⟪g, (r : ℂ)⟫_ℂ).re = r * g.re := by
  rw [RCLike.inner_apply, Complex.re_ofReal_mul, Complex.conj_re]

theorem real_inner_of_im {u : ℂ} (hu : u.im = 0) (g : ℂ) : ⟪u, g⟫_ℝ = u.re * g.re := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, hu]; ring

theorem integral_norm_sq (F : H (L := L) N) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂conf L N :=
  norm_sq_eq_integral F

theorem integrable_norm_sq (F : H (L := L) N) : Integrable (fun x => ‖F x‖ ^ 2) (conf L N) :=
  (Lp.memLp F).integrable_norm_pow two_ne_zero

/-- **The logarithm estimate.** The gradient of `log (1 + Ψ² / ε²) / 2` is bounded in `L²`
uniformly in `ε`, for a nonnegative vector `Ψ` with the least energy. -/
theorem log_estimate (hI : I.Regular L N) {b : ℝ} (hb : Bounded L I N b) (h1 : HasOne L I N)
    (hE : Below L I N E) (hE0 : 0 ≤ E) (hw : Least I E w) (hpos : Nonneg (w .value)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ F ∈ formDomain L I N, ((F .value : Config L N → ℂ) =ᵐ[conf L N] fun x =>
        ((halfLog (ε ^ 2 + ‖w .value x‖ ^ 2) - halfLog (ε ^ 2) : ℝ) : ℂ)) ∧
      ∑ i, ∑ a, ‖F (.grad i a)‖ ^ 2 ≤ b * (conf L N).real Set.univ := by
  obtain ⟨F, hF, hFv, hFg⟩ := radial_form hI contDiffAt_halfLog hε (bound_halfLog hε) hw.1
  obtain ⟨z, hz, hzv, hzg⟩ := radial_form hI contDiffAt_rootInv hε (bound_rootInv hε) hw.1
  obtain ⟨o, ho, hov, hog⟩ := h1
  refine ⟨F, hF, hFv, ?_⟩
  set v : GraphSpace L N := z + ((rootInv (ε ^ 2) : ℝ) : ℂ) • o with hv
  have hvm : v ∈ formDomain L I N := Submodule.add_mem _ hz (Submodule.smul_mem _ _ ho)
  have hvv : ∀ᵐ x ∂conf L N, v .value x = ((rootInv (ε ^ 2 + ‖w .value x‖ ^ 2) : ℝ) : ℂ) := by
    filter_upwards [hzv, hov, Lp.coeFn_add (z .value) (((rootInv (ε ^ 2) : ℝ) : ℂ) • o .value),
      Lp.coeFn_smul ((rootInv (ε ^ 2) : ℝ) : ℂ) (o .value)] with x a1 a2 a3 a4
    rw [hv, PiLp.add_apply, PiLp.smul_apply, a3, Pi.add_apply, a4, Pi.smul_apply, a1, a2]
    push_cast
    simp
  have hvg : ∀ i a, ∀ᵐ x ∂conf L N, v (.grad i a) x =
      ((deriv rootInv (ε ^ 2 + ‖w .value x‖ ^ 2) *
        (2 * ⟪w .value x, w (.grad i a) x⟫_ℝ) : ℝ) : ℂ) := fun i a => by
    filter_upwards [hzg i a, hog i a,
      Lp.coeFn_add (z (.grad i a)) (((rootInv (ε ^ 2) : ℝ) : ℂ) • o (.grad i a)),
      Lp.coeFn_smul ((rootInv (ε ^ 2) : ℝ) : ℂ) (o (.grad i a))] with x a1 a2 a3 a4
    rw [hv, PiLp.add_apply, PiLp.smul_apply, a3, Pi.add_apply, a4, Pi.smul_apply, a1, a2,
      smul_zero, add_zero]
  have key := hw.pairing hE hvm
  -- the gradient terms
  have hgrad : ∀ i a, ‖F (.grad i a)‖ ^ 2 ≤ -(⟪w (.grad i a), v (.grad i a)⟫_ℂ).re := fun i a => by
    rw [integral_norm_sq, re_inner_eq, ← integral_neg]
    refine integral_mono_ae (integrable_norm_sq _) (integrable_re_inner _ _).neg ?_
    filter_upwards [hFg i a, hvg i a, hpos] with x a1 a2 a3
    have hD : 0 < ε ^ 2 + ‖w .value x‖ ^ 2 := by positivity
    have hr := Real.sqrt_pos.2 hD
    have hs := Real.sq_sqrt hD.le
    have hu : (w .value x).re ≤ √(ε ^ 2 + ‖w .value x‖ ^ 2) :=
      (Complex.re_le_norm _).trans (norm_le_root _)
    rw [a1, a2, re_inner_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, deriv_halfLog hD,
      deriv_rootInv hD, real_inner_of_im a3.2]
    set D := ε ^ 2 + ‖w .value x‖ ^ 2
    set s := (w .value x).re
    set g := (w (.grad i a) x).re
    have e1 : (1 / (2 * D) * (2 * (s * g))) ^ 2 = s * g ^ 2 / D ^ 2 * s := by field_simp
    have e2 : -(-(1 / (2 * (D * √D))) * (2 * (s * g)) * g) = s * g ^ 2 / D ^ 2 * √D := by
      have : D * √D * √D = D ^ 2 := by rw [mul_assoc, Real.mul_self_sqrt hD.le]; ring
      rw [← this]; field_simp
    rw [e1, e2]
    have : 0 ≤ s := a3.1
    gcongr
  -- the potential term
  have hpot : (⟪w .pot, v .pot⟫_ℂ).re ≤ b * (conf L N).real Set.univ := by
    rw [re_inner_eq]
    have e0 : ∫ _x : Config L N, b ∂conf L N = b * (conf L N).real Set.univ := by
      rw [integral_const, smul_eq_mul, mul_comm]
    rw [← e0]
    refine integral_mono_ae (integrable_re_inner _ _) (integrable_const b) ?_
    filter_upwards [pot_eq_of_mem hw.1, pot_eq_of_mem hvm, hvv, hpos] with x a1 a2 a3 a4
    have hD : 0 < ε ^ 2 + ‖w .value x‖ ^ 2 := by positivity
    have hr := Real.sqrt_pos.2 hD
    have hu : (w .value x).re ≤ √(ε ^ 2 + ‖w .value x‖ ^ 2) :=
      (Complex.re_le_norm _).trans (norm_le_root _)
    rw [a1, a2, a3, ← Complex.ofReal_mul, re_inner_ofReal, Complex.re_ofReal_mul, rootInv]
    have hW := hb x
    set W := I.energyAt x
    set s := (w .value x).re
    set q := √(ε ^ 2 + ‖w .value x‖ ^ 2)
    have e1 : √W * q⁻¹ * (√W * s) = √W * √W * (s / q) := by field_simp
    rw [e1, Real.mul_self_sqrt hW.1]
    have h2 : s / q ≤ 1 := (div_le_one hr).2 hu
    have h3 : 0 ≤ s / q := div_nonneg a4.1 hr.le
    calc W * (s / q) ≤ W * 1 := by gcongr; exact hW.1
      _ ≤ b := by rw [mul_one]; exact hW.2
  have hval : 0 ≤ (⟪w .value, v .value⟫_ℂ).re := by
    rw [re_inner_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hvv, hpos] with x a1 a2
    simp only [Pi.zero_apply]
    rw [a1, re_inner_ofReal, rootInv]
    exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) a2.1
  rw [formInner, Complex.add_re, Complex.re_sum] at key
  simp_rw [Complex.re_sum] at key
  have hsum : ∑ i, ∑ a, ‖F (.grad i a)‖ ^ 2 ≤
      -∑ i, ∑ a, (⟪w (.grad i a), v (.grad i a)⟫_ℂ).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun a _ => hgrad i a
  have hEv := mul_nonneg hE0 hval
  linarith

/-! ### All translations -/

/-- The translation by `c`. -/
def tau (c : Config L N) : H (L := L) N →ₗᵢ[ℂ] H (L := L) N :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + c) (measurePreserving_add_right (conf L N) c)

theorem tau_coe (c : Config L N) (F : H (L := L) N) :
    (tau c F : Config L N → ℂ) =ᵐ[conf L N] fun x => F (x + c) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_add_right (conf L N) c)

theorem norm_tau_sub_le (hw : w ∈ formDomain L I N) (c : Config L N) :
    ‖tau c (w .value) - w .value‖ ≤ ‖c‖ * gradSum w := by
  refine le_of_trial (I := I) (A := fun w => ‖tau c (w .value) - w .value‖)
    (B := fun w => ‖c‖ * gradSum w)
    (((tau c).continuous.comp continuous_value).sub continuous_value).norm
    (continuous_const.mul continuous_gradSum) (fun f u hf hu => ?_) hw
  obtain ⟨t, ht, htc⟩ := exists_lift c
  have h1 := shift_trial hf hu htc
  have h2 : ‖tau c (u .value) - u .value‖ₑ ^ 2 = ∫⁻ x, ‖f (x + wrap t) - f x‖ₑ ^ 2 ∂conf L N := by
    rw [enorm_sq_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (tau c (u .value)) (u .value), tau_coe c (u .value), hu.1,
      (measurePreserving_add_right (conf L N) c).quasiMeasurePreserving.ae_eq_comp hu.1]
      with x a1 a2 a3 a4
    simp only [Function.comp_apply] at a4
    rw [a1, Pi.sub_apply, a2, a3, a4, ht]
  rw [← h2] at h1
  have h3 := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (norm_nonneg _) (gradSum_nonneg _))] at h3

/-! ### Strict positivity -/

theorem gradSum_le_sq (F : GraphSpace L N) :
    gradSum F ≤ 3 * N + ∑ i, ∑ a, ‖F (.grad i a)‖ ^ 2 := by
  calc gradSum F ≤ ∑ i : Fin N, ∑ a : Fin 3, (1 + ‖F (.grad i a)‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => by
          nlinarith [sq_nonneg (‖F (.grad i a)‖ - 1), norm_nonneg (F (.grad i a))]
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        push_cast
        ring

/-- The zero set and the set `{h ≤ Ψ}` cannot both have positive measure. -/
theorem measure_mul_eq_zero (hI : I.Regular L N) {b : ℝ} (hb : Bounded L I N b)
    (h1 : HasOne L I N) (hE : Below L I N E) (hE0 : 0 ≤ E) (hw : Least I E w)
    (hpos : Nonneg (w .value)) {h : ℝ} (hh : 0 < h) :
    conf L N {x | w .value x = 0} * conf L N {x | h ≤ (w .value x).re} = 0 := by
  have hm : Measurable (w .value : Config L N → ℂ) := (Lp.stronglyMeasurable (w .value)).measurable
  set Z : Set (Config L N) := {x | w .value x = 0} with hZ
  set A : Set (Config L N) := {x | h ≤ (w .value x).re} with hA
  have mZ : MeasurableSet Z := hm (measurableSet_singleton 0)
  have mA : MeasurableSet A := measurableSet_le measurable_const (Complex.measurable_re.comp hm)
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_id (X := Config L N)).continuousOn
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 trivial)
  set M : ℝ := 3 * N + b * (conf L N).real Set.univ with hM
  set C : ℝ≥0∞ := ENNReal.ofReal (R * M) ^ 2 * conf L N Set.univ with hC
  have hCtop : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (measure_ne_top _ _)
  have claim : ∀ k : ℕ, (k : ℝ≥0∞) * (conf L N Z * conf L N A) ≤ C := fun k => by
    have hε : 0 < h * Real.exp (-k) := by positivity
    obtain ⟨F, hF, hFv, hFg⟩ := log_estimate hI hb h1 hE hE0 hw hpos hε
    have hG : gradSum F ≤ M := (gradSum_le_sq F).trans (by rw [hM]; linarith)
    -- for each translation
    have hc : ∀ c : Config L N,
        ∫⁻ x, (k : ℝ≥0∞) * (Z.indicator 1 x * A.indicator 1 (x + c)) ∂conf L N ≤
          ENNReal.ofReal (R * M) ^ 2 := fun c => by
      have e1 : ‖tau c (F .value) - F .value‖ₑ ≤ ENNReal.ofReal (R * M) := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((norm_tau_sub_le hF c).trans ?_)
        exact mul_le_mul (hR c trivial) hG (gradSum_nonneg F) hR0
      refine le_trans ?_ (pow_le_pow_left' e1 2)
      rw [enorm_sq_eq_lintegral]
      refine lintegral_mono_ae ?_
      filter_upwards [Lp.coeFn_sub (tau c (F .value)) (F .value), tau_coe c (F .value), hFv,
        (measurePreserving_add_right (conf L N) c).quasiMeasurePreserving.ae_eq_comp hFv]
        with x a1 a2 a3 a4
      simp only [Function.comp_apply] at a4
      by_cases hxZ : x ∈ Z
      · by_cases hxA : x + c ∈ A
        · rw [Set.indicator_of_mem hxZ, Set.indicator_of_mem hxA, a1, Pi.sub_apply, a2, a3, a4]
          have hx0 : w .value x = 0 := hxZ
          have hxh : h ≤ (w .value (x + c)).re := hxA
          rw [hx0, norm_zero]
          have e2 : (k : ℝ) ≤ halfLog ((h * Real.exp (-k)) ^ 2 + ‖w .value (x + c)‖ ^ 2) -
              halfLog ((h * Real.exp (-k)) ^ 2) := by
            have e3 : h ^ 2 ≤ (h * Real.exp (-k)) ^ 2 + ‖w .value (x + c)‖ ^ 2 := by
              have : h ≤ ‖w .value (x + c)‖ := hxh.trans (Complex.re_le_norm _)
              nlinarith [sq_nonneg (h * Real.exp (-k)), pow_le_pow_left₀ hh.le this 2]
            have e4 := Real.log_le_log (by positivity) e3
            rw [Real.log_pow] at e4
            rw [halfLog, halfLog, Real.log_pow,
              Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
            push_cast at e4 ⊢
            linarith
          have e5 : (k : ℝ≥0∞) ≤ (k : ℝ≥0∞) ^ 2 := by
            exact_mod_cast Nat.le_self_pow two_ne_zero k
          have e6 : ((0 : ℝ) ^ 2) = 0 := by norm_num
          rw [e6, add_zero, sub_self, Complex.ofReal_zero, sub_zero]
          simp only [Pi.one_apply, mul_one]
          refine e5.trans (pow_le_pow_left' ?_ 2)
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (e2.trans (le_abs_self _))
        · rw [Set.indicator_of_notMem hxA]; simp
      · rw [Set.indicator_of_notMem hxZ]; simp
    have mf : Measurable fun p : Config L N × Config L N =>
        (Z.indicator 1 p.1 * A.indicator 1 (p.1 + p.2) : ℝ≥0∞) :=
      ((measurable_one.indicator mZ).comp measurable_fst).mul
        ((measurable_one.indicator mA).comp (measurable_fst.add measurable_snd))
    have hswap : ∫⁻ c, ∫⁻ x, (Z.indicator 1 x * A.indicator 1 (x + c) : ℝ≥0∞) ∂conf L N ∂conf L N =
        conf L N Z * conf L N A := by
      rw [lintegral_lintegral_swap (f := fun c x => (Z.indicator 1 x * A.indicator 1 (x + c) : ℝ≥0∞))
        (mf.comp measurable_swap).aemeasurable]
      have e1 : ∀ x, ∫⁻ c, (Z.indicator 1 x * A.indicator 1 (x + c) : ℝ≥0∞) ∂conf L N =
          Z.indicator 1 x * conf L N A := fun x => by
        have mx : Measurable fun c : Config L N => (A.indicator 1 (x + c) : ℝ≥0∞) :=
          (measurable_one.indicator mA).comp (measurable_const.add measurable_id)
        rw [lintegral_const_mul _ mx]
        congr 1
        simp_rw [add_comm x]
        rw [lintegral_add_right_eq_self (μ := conf L N) (fun c => (A.indicator 1 c : ℝ≥0∞)) x,
          lintegral_indicator_one mA]
      simp_rw [e1]
      rw [lintegral_mul_const _ (measurable_one.indicator mZ), lintegral_indicator_one mZ]
    calc (k : ℝ≥0∞) * (conf L N Z * conf L N A)
        = ∫⁻ c, ∫⁻ x, (k : ℝ≥0∞) * (Z.indicator 1 x * A.indicator 1 (x + c)) ∂conf L N
            ∂conf L N := by
          rw [← hswap, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k)]
          refine lintegral_congr fun c => ?_
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k)]
      _ ≤ ∫⁻ _, ENNReal.ofReal (R * M) ^ 2 ∂conf L N := lintegral_mono hc
      _ = C := by rw [lintegral_const]
  by_contra hne
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hCtop hne)
  have hfin : conf L N Z * conf L N A ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [ENNReal.div_lt_iff (Or.inl hne) (Or.inl hfin)] at hk
  exact absurd (claim k) (not_le.2 hk)

/-- **Strict positivity.** A nonnegative vector with the least energy is zero or positive almost
everywhere. -/
theorem pos_of_least (hI : I.Regular L N) {b : ℝ} (hb : Bounded L I N b) (h1 : HasOne L I N)
    (hE : Below L I N E) (hE0 : 0 ≤ E) (hw : Least I E w) (hpos : Nonneg (w .value))
    (hne : w .value ≠ 0) : ∀ᵐ x ∂conf L N, 0 < (w .value x).re := by
  have hZ : conf L N {x | w .value x = 0} = 0 := by
    by_contra hZ
    have hA : ∀ n : ℕ, ∀ᵐ x ∂conf L N, (w .value x).re < 1 / ((n : ℝ) + 1) := fun n => by
      have h2 := (mul_eq_zero.1 (measure_mul_eq_zero hI hb h1 hE hE0 hw hpos
        (h := 1 / ((n : ℝ) + 1)) (by positivity))).resolve_left hZ
      rw [ae_iff]
      simpa only [not_lt] using h2
    refine hne ((Lp.eq_zero_iff_ae_eq_zero).2 ?_)
    filter_upwards [ae_all_iff.2 hA, hpos] with x a1 a2
    have h3 : (w .value x).re ≤ 0 :=
      ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => (a1 n).le
    exact Complex.ext (le_antisymm h3 a2.1) a2.2
  have h2 : ∀ᵐ x ∂conf L N, w .value x ≠ 0 := by
    rw [ae_iff]; simpa only [not_not] using hZ
  filter_upwards [h2, hpos] with x a1 a2
  exact lt_of_le_of_ne a2.1 fun h => a1 (Complex.ext h.symm a2.2)

/-! ### Uniqueness -/

/-- A real vector with the least energy has one sign. -/
theorem sign_of_least (hI : I.Regular L N) {b : ℝ} (hb : Bounded L I N b) (h1 : HasOne L I N)
    (hE : Below L I N E) (hE0 : 0 ≤ E) (hw : Least I E w)
    (hreal : ∀ᵐ x ∂conf L N, (w .value x).im = 0) :
    (∀ᵐ x ∂conf L N, 0 ≤ (w .value x).re) ∨ ∀ᵐ x ∂conf L N, (w .value x).re ≤ 0 := by
  obtain ⟨m, hm⟩ := exists_modulus hI hw.1
  have hp := (hw.modulus hE hm).add_smul hE hw 1
  set p : GraphSpace L N := m + ((1 : ℝ) : ℂ) • w with hpdef
  have hpv : ∀ᵐ x ∂conf L N, p .value x = ((|(w .value x).re| + (w .value x).re : ℝ) : ℂ) := by
    have h2 : p .value = m .value + w .value := by
      rw [hpdef, PiLp.add_apply, PiLp.smul_apply, Complex.ofReal_one, one_smul]
    rw [h2]
    filter_upwards [Lp.coeFn_add (m .value) (w .value), hm.value, hreal] with x a1 a2 a3
    have h3 : w .value x = ((w .value x).re : ℂ) := Complex.ext rfl a3
    rw [a1, Pi.add_apply, a2]
    conv_lhs => rw [h3]
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rfl
  have hpn : Nonneg (p .value) := by
    filter_upwards [hpv] with x hx
    rw [hx, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith [neg_abs_le (w .value x).re], rfl⟩
  by_cases h0 : p .value = 0
  · right
    rw [h0] at hpv
    filter_upwards [hpv, Lp.coeFn_zero ℂ 2 (conf L N)] with x a1 a2
    rw [a2, Pi.zero_apply] at a1
    have h3 : |(w .value x).re| + (w .value x).re = 0 := by exact_mod_cast a1.symm
    linarith [abs_nonneg (w .value x).re]
  · left
    filter_upwards [pos_of_least hI hb h1 hE hE0 hp hpn h0, hpv] with x a1 a2
    rw [a2, Complex.ofReal_re] at a1
    by_contra hneg
    rw [abs_of_neg (not_le.1 hneg)] at a1
    linarith

theorem integrable_value (F : H (L := L) N) : Integrable (F : Config L N → ℂ) (conf L N) :=
  (Lp.memLp F).integrable one_le_two

/-- The real part of a vector with the least energy and mean zero vanishes. -/
theorem re_eq_zero (hI : I.Regular L N) {b : ℝ} (hb : Bounded L I N b) (h1 : HasOne L I N)
    (hE : Below L I N E) (hE0 : 0 ≤ E) (hw : Least I E w)
    (hmean : ∫ x, w .value x ∂conf L N = 0) : ∀ᵐ x ∂conf L N, (w .value x).re = 0 := by
  obtain ⟨c, hc, hcv⟩ := hw.exists_conj hI
  have hr := hw.add_smul hE hc 1
  set r : GraphSpace L N := w + ((1 : ℝ) : ℂ) • c with hrdef
  have hrv : ∀ᵐ x ∂conf L N, r .value x = ((2 * (w .value x).re : ℝ) : ℂ) := by
    have h2 : r .value = w .value + c .value := by
      rw [hrdef, PiLp.add_apply, PiLp.smul_apply, Complex.ofReal_one, one_smul]
    rw [h2]
    filter_upwards [Lp.coeFn_add (w .value) (c .value), hcv] with x a1 a2
    rw [a1, Pi.add_apply, a2, Complex.add_conj]
  have hint : ∫ x, (w .value x).re ∂conf L N = 0 := by
    have h2 := integral_re (integrable_value (w .value))
    rw [hmean] at h2
    simpa using h2
  have hi : Integrable (fun x => (w .value x).re) (conf L N) := (integrable_value (w .value)).re
  rcases sign_of_least hI hb h1 hE hE0 hr
    (by filter_upwards [hrv] with x hx; rw [hx, Complex.ofReal_im]) with hs | hs
  · have h3 : 0 ≤ᵐ[conf L N] fun x => (w .value x).re := by
      filter_upwards [hs, hrv] with x a1 a2
      rw [a2, Complex.ofReal_re] at a1
      simp only [Pi.zero_apply]; linarith
    exact (integral_eq_zero_iff_of_nonneg_ae h3 hi).1 hint
  · have h3 : 0 ≤ᵐ[conf L N] fun x => -(w .value x).re := by
      filter_upwards [hs, hrv] with x a1 a2
      rw [a2, Complex.ofReal_re] at a1
      simp only [Pi.zero_apply]; linarith
    have h4 := (integral_eq_zero_iff_of_nonneg_ae h3 hi.neg).1 (by rw [integral_neg, hint, neg_zero])
    filter_upwards [h4] with x hx
    simpa using hx

/-- A vector with the least energy and mean zero vanishes. -/
theorem eq_zero_of_mean (hI : I.Regular L N) {b : ℝ} (hb : Bounded L I N b) (h1 : HasOne L I N)
    (hE : Below L I N E) (hE0 : 0 ≤ E) (hw : Least I E w)
    (hmean : ∫ x, w .value x ∂conf L N = 0) : w .value = 0 := by
  have h2 := re_eq_zero hI hb h1 hE hE0 hw hmean
  have hv : ∀ᵐ x ∂conf L N, (Complex.I • w) .value x = Complex.I * w .value x := by
    filter_upwards [Lp.coeFn_smul Complex.I (w .value)] with x hx
    rw [PiLp.smul_apply, hx, Pi.smul_apply, smul_eq_mul]
  have h3 := re_eq_zero hI hb h1 hE hE0 (hw.smul Complex.I) (by
    rw [integral_congr_ae hv, integral_const_mul, hmean, mul_zero])
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [h2, h3, hv] with x a1 a2 a3
  rw [a3, Complex.I_mul_re, neg_eq_zero] at a2
  exact Complex.ext a1 a2

/-! ### Bounded pair potentials -/

theorem conf_ne_zero : conf L N ≠ 0 := NeZero.ne _

theorem hasOne_potential {u : (Fin 3 → ℝ) → ℝ} (hu : IsPairPotential u) :
    HasOne L (.potential u) N := by
  obtain ⟨o, ho⟩ := exists_graph (regular_potential_aux (L := L) (N := N) hu) (isTrial_const u)
  refine ⟨o, mem_formDomain_of_graph (isTrial_const u) ho, ho.1, fun i a => ?_⟩
  filter_upwards [ho.2.1 i a] with x hx
  rw [hx]; simp [pderiv]

/-- **The ground space for a bounded pair potential.** -/
theorem softGroundSpace : SoftGroundSpace := by
  intro L hL N u hu
  have hI := regular_potential_aux (L := L) (N := N) hu
  have h1 := hasOne_potential (L := L) (N := N) hu
  obtain ⟨b, hb'⟩ := hI.2
  have hb : Bounded L (.potential u) N b := fun x => ⟨energyAt_nonneg hu x, hb' x⟩
  refine ⟨isCompactOperator_resolvent _, ?_⟩
  obtain ⟨o, ho, hov, -⟩ := id h1
  have ho0 : o .value ≠ 0 := fun h => by
    rw [h] at hov
    have h2 : ∀ᵐ x ∂conf L N, False := by
      filter_upwards [hov, Lp.coeFn_zero ℂ 2 (conf L N)] with x a1 a2
      rw [a2] at a1
      exact zero_ne_one a1
    exact conf_ne_zero (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h2))
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isGround (isCompactOperator_resolvent _) ho ho0
  obtain ⟨Ψ, ⟨hΨ, hΨn⟩, -⟩ := exists_positive hI hΦ₀
  obtain ⟨E, p, hE, hE0, hp, rfl⟩ := exists_least hΨ
  have hpne : p .value ≠ 0 := fun h => by
    have := hΨ.1; rw [h, norm_zero] at this; exact zero_ne_one this
  have hpp := pos_of_least hI hb h1 hE hE0 hp hΨn hpne
  refine ⟨p .value, hΨ, ?_, fun Φ hΦ => ?_⟩
  · filter_upwards [hpp, hΨn] with x a1 a2 using ⟨a1, a2.2⟩
  obtain ⟨hn, w, hw, rfl, hmin⟩ := hΦ
  have hwl : Least (.potential u) E w := by
    refine ⟨hw, le_antisymm ?_ (hE w hw)⟩
    have h2 := hmin p hp.1 hΨ.1
    rw [hp.2, hΨ.1] at h2
    rw [hn]; exact h2
  have hmean : ∫ x, p .value x ∂conf L N ≠ 0 := fun h => by
    have h2 := re_eq_zero hI hb h1 hE hE0 hp h
    have h3 : ∀ᵐ x ∂conf L N, False := by
      filter_upwards [h2, hpp] with x a1 a2
      exact a2.ne' a1
    exact conf_ne_zero (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h3))
  set t : ℂ := (∫ x, w .value x ∂conf L N) / ∫ x, p .value x ∂conf L N with ht
  have hd := hwl.add_smul hE (hp.smul (-t)) 1
  have hdv : (w + ((1 : ℝ) : ℂ) • (-t) • p) .value = w .value - t • p .value := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, Complex.ofReal_one, one_smul, neg_smul,
      sub_eq_add_neg]
  have h0 := eq_zero_of_mean hI hb h1 hE hE0 hd (by
    rw [hdv]
    have h2 : ∀ᵐ x ∂conf L N, (w .value - t • p .value : H (L := L) N) x =
        w .value x - t * p .value x := by
      filter_upwards [Lp.coeFn_sub (w .value) (t • p .value), Lp.coeFn_smul t (p .value)]
        with x a1 a2
      rw [a1, Pi.sub_apply, a2, Pi.smul_apply, smul_eq_mul]
    rw [integral_congr_ae h2, integral_sub (integrable_value _) ((integrable_value _).const_mul t),
      integral_const_mul, ht, div_mul_cancel₀ _ hmean, sub_self])
  rw [hdv, sub_eq_zero] at h0
  refine ⟨t, ?_, h0⟩
  have h3 := congrArg norm h0
  rw [norm_smul, hn, hΨ.1, mul_one] at h3
  exact h3.symm

end LandauDrag.GroundInputs
