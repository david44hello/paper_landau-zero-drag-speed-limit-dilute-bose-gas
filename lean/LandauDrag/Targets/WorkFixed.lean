-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.WorkFlow
public import LandauDrag.Targets.WorkDrive

@[expose] public section

/-!
# The driven state in the form domain

At fixed volume the driven state stays in the form domain and is continuous there. The energy and
the means of multipliers are differentiable in time. The flux of a real multiplier `m` is
`∑ Im ⟨(∇m) F, ∇F⟩`, and it is bounded by the energy above the ground energy and by the mean of
`|∇m|²`, because `e^{is m} F` has energy above the ground energy for every real `s`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.WorkProof

open CurrentProof StaticProof

variable {L : ℝ} [Fact (0 < L)] {N : ℕ} {I : Interaction}

/-! ### The group on the form domain -/

theorem formData (hc : IsCompactOperator (LandauDrag.resolvent L I N)) :
    FormData (embed L I N) (1 + groundEnergy L I N) where
  pos := Evo.one_add_pos I
  bound := Evo.embed_bound I
  inj := Evo.embed_injective I
  compact := hc

theorem embed_vflow (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (t : ℝ)
    (v : formDomain L I N) :
    embed L I N (vflow (formData hc) t v) = flow I t (embed L I N v) :=
  map_vflow (formData hc) t v

/-- The energy above the ground energy of a vector of the form domain. -/
def excess (v : formDomain L I N) : ℝ :=
  ‖v‖ ^ 2 - (1 + groundEnergy L I N) * ‖embed L I N v‖ ^ 2

theorem excess_nonneg (v : formDomain L I N) : 0 ≤ excess v := sub_nonneg.2 (Evo.embed_bound I v)

theorem excess_eq (v : formDomain L I N) : excess v =
    formEnergy (v : GraphSpace L N) - groundEnergy L I N * ‖(v : GraphSpace L N) .value‖ ^ 2 := by
  rw [excess, ← Submodule.norm_coe, Evo.norm_graph, Evo.embed_apply]; ring

theorem mean_excess (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (v : formDomain L I N) :
    Integrable Prod.fst (jointLaw I (embed L I N v)) ∧
      ∫ q, q.1 ∂jointLaw I (embed L I N v) = excess v := by
  rw [excess_eq]; exact integral_fst_jointLaw hc v.2

/-! ### The flux inequality -/

/-- The flux of the multiplier with gradient `dm`. -/
def flux (dm : Fin N → Fin 3 → C(Config L N, ℂ)) (v : GraphSpace L N) : ℝ :=
  ∑ i, ∑ b, (⟪Evo.mulL (dm i b) (v .value), v (.grad i b)⟫_ℂ).im

/-- The mean of the squared gradient. -/
def gradMean (dm : Fin N → Fin 3 → C(Config L N, ℂ)) (Φ : H (L := L) N) : ℝ :=
  ∑ i, ∑ b, ‖Evo.mulL (dm i b) Φ‖ ^ 2

theorem gradMean_nonneg (dm : Fin N → Fin 3 → C(Config L N, ℂ)) (Φ : H (L := L) N) :
    0 ≤ gradMean dm Φ := by unfold gradMean; positivity

theorem norm_mulL_unit {m : C(Config L N, ℂ)} (hm : ∀ x, ‖m x‖ = 1) (Φ : H (L := L) N) :
    ‖Evo.mulL m Φ‖ = ‖Φ‖ := by
  have h : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ‖Evo.mulL m Φ x‖ = ‖Φ x‖ := by
    filter_upwards [Evo.mulVec_coe m.continuous Φ] with x hx
    rw [Evo.mulL_apply, hx, norm_mul, hm, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun x hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun x hx => hx.ge))

/-- **The flux inequality.** `m = ψ(X(g))` with real `ψ ∈ C¹`. -/
theorem flux_le (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) {ψ ψ' : ℝ → ℝ}
    (hd : ∀ r, HasDerivAt ψ (ψ' r) r) (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (v : formDomain L I N) :
    |flux (fun i b => funC D hg hψ' * dfield D hg i b) (v : GraphSpace L N)| ≤
      √(excess v) * √(gradMean (fun i b => funC D hg hψ' * dfield D hg i b) (embed L I N v)) := by
  set dm : Fin N → Fin 3 → C(Config L N, ℂ) := fun i b => funC D hg hψ' * dfield D hg i b with hdm
  set w : GraphSpace L N := v.1 with hw
  have key : ∀ s : ℝ, 0 ≤ gradMean dm (w .value) * (s * s) + 2 * flux dm w * s + excess v := by
    intro s
    -- the multiplier `e^{is ψ(X)}`
    have hc1 : ∀ r, HasDerivAt (fun r => Real.cos (s * ψ r)) (-Real.sin (s * ψ r) * (s * ψ' r)) r :=
      fun r => ((hd r).const_mul s).cos
    have hs1 : ∀ r, HasDerivAt (fun r => Real.sin (s * ψ r)) (Real.cos (s * ψ r) * (s * ψ' r)) r :=
      fun r => ((hd r).const_mul s).sin
    have k1 := keeps_fun (L := L) (N := N) (I := I) D hg hc1 (by fun_prop) (by fun_prop)
    have k2 := keeps_fun (L := L) (N := N) (I := I) D hg hs1 (by fun_prop) (by fun_prop)
    set m : C(Config L N, ℂ) := ⟨fun x => Complex.exp ((s * ψ (field D g x) : ℝ) * Complex.I), by
      have := hψ.comp (Evo.continuous_field (L := L) (N := N) D hg)
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul this)).mul continuous_const)⟩ with hm
    have hmx : ∀ x, m x = Complex.exp ((s * ψ (field D g x) : ℝ) * Complex.I) := fun x => rfl
    have k : Keeps (L := L) I m fun i b => (Complex.I * s) • (m * dm i b) := by
      refine (k1.add (k2.smul Complex.I)).congr ?_ fun i b => ?_
      · ext x
        rw [hmx, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ContinuousMap.add_apply, ContinuousMap.smul_apply, funC_apply, funC_apply, smul_eq_mul]
        ring
      · ext x
        simp only [hdm, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
          funC_apply, smul_eq_mul, hmx]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast
        linear_combination (-(s : ℂ) * Complex.sin (s * ψ (field D g x)) * ψ' (field D g x) *
          dfield D hg i b x) * Complex.I_mul_I
    have hunit : ∀ x, ‖m x‖ = 1 := fun x => by rw [hmx]; exact Complex.norm_exp_ofReal_mul_I _
    have h1 := Evo.groundEnergy_le (k w v.2)
    have hgrad : ∀ i b, ‖multGraph m (fun i b => (Complex.I * s) • (m * dm i b)) w (.grad i b)‖ ^ 2 =
        ‖w (.grad i b)‖ ^ 2 + 2 * s * (⟪Evo.mulL (dm i b) (w .value), w (.grad i b)⟫_ℂ).im +
          s ^ 2 * ‖Evo.mulL (dm i b) (w .value)‖ ^ 2 := fun i b => by
      rw [multGraph_grad, mulL_smul_left, mulL_mul, ← map_smul, ← map_add, norm_mulL_unit hunit,
        @norm_add_sq ℂ, norm_smul, mul_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, ← inner_conj_symm, inner_smul_left]
      have h2 : (⟪w (.grad i b), Evo.mulL (dm i b) (w .value)⟫_ℂ).im =
          -(⟪Evo.mulL (dm i b) (w .value), w (.grad i b)⟫_ℂ).im := inner_im_symm (𝕜 := ℂ) _ _
      congr 2
      rw [mul_assoc]
      congr 1
      simp [h2]
    rw [multGraph_value, norm_mulL_unit hunit, formEnergy, multGraph_pot, norm_mulL_unit hunit] at h1
    simp_rw [hgrad, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    rw [excess_eq, ← hw, gradMean, flux, formEnergy]
    linarith
  have h2 := discrim_le_zero key
  rw [discrim] at h2
  have h3 : flux dm w ^ 2 ≤ excess v * gradMean dm (w .value) := by nlinarith
  rw [← Real.sqrt_mul (excess_nonneg v)]
  exact Real.abs_le_sqrt h3

/-! ### The driven state -/

variable {f : ℝ → (Fin 3 → ℝ) → ℝ}

/-- The field of the drive on the form domain. -/
def driveForm (I : Interaction) (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    formDomain L I N →L[ℂ] formDomain L I N :=
  onForm I (driveC N D hf hT t) (driveG N D hf hT t)

theorem continuous_driveForm (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (driveForm (L := L) (N := N) I D hf hT) :=
  continuous_onForm (continuous_driveC D hf hT) (continuous_driveG D hf hT)

theorem embed_driveForm (D : ℝ) (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) (t : ℝ)
    (v : formDomain L I N) :
    embed L I N (driveForm I D hf hT t v) = Evo.mulL (driveC N D hf hT t) (embed L I N v) :=
  embed_onForm (keeps_drive I D hf hT t) v

omit [Fact (0 < L)] in
theorem exists_bound_family {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A : ℝ → V →L[ℂ] V} (hA : Continuous A) (T : ℝ) : ∃ M, ∀ t ∈ Set.Icc 0 T, ‖A t‖ ≤ M :=
  isCompact_Icc.exists_bound_of_continuousOn hA.continuousOn

/-- **The driven state stays in the form domain.** It is the solution in the interaction picture,
for the source `g(t) = X(f_t) S(t)`. -/
theorem exists_form_solution (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (D : ℝ)
    (hf : IsDrive f) {T : ℝ} (hT : 0 ≤ T) {w : formDomain L I N} {F : ℝ → H (L := L) N}
    (hF : IsDriven I D f T (embed L I N w) F) :
    ∃ g : ℝ → formDomain L I N, Continuous g ∧ ∀ t ∈ Set.Icc 0 T,
      embed L I N (sol (formData hc) w g t) = F t ∧
      g t = driveForm I D hf hT t (sol (formData hc) w g t) := by
  have hA := continuous_driveForm (L := L) (N := N) (I := I) D hf hT
  -- the field operators are bounded on the form domain
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, ‖driveForm (L := L) (N := N) I D hf hT t‖ ≤ M := by
    obtain ⟨M, hM⟩ := exists_bound_family hA T
    refine ⟨M, fun t => ?_⟩
    have h : driveForm (L := L) (N := N) I D hf hT t =
        driveForm I D hf hT (Set.projIcc 0 T hT t) := by
      rw [driveForm, driveForm, driveC_proj]
      congr 1
      funext i b
      exact driveG_proj D hf hT t i b
    rw [h]
    exact hM _ (Set.projIcc 0 T hT t).2
  obtain ⟨S, hS⟩ := Evo.exists_solves (isFlow_vflow (formData hc)) hA hM hT w
  obtain ⟨M', hM'⟩ := Evo.exists_bound_driveOp (L := L) (N := N) D hf hT
  have h1 : Evo.Solves (flow I) (Evo.driveOp N D hf hT) T (embed L I N w)
      fun t => embed L I N (S t) :=
    solves_map (formData hc) (embed_vflow hc) hA (embed_driveForm D hf hT) hT hS
  have h2 := Evo.solves_unique (isFlow_flow I) (Evo.continuous_driveOp D hf hT) hM' h1
    ((isDriven_iff D hf hT).1 hF)
  refine ⟨fun s => driveForm I D hf hT s (Evo.extend hT S s),
    Evo.continuous_apply_family hA (Evo.continuous_extend hT hS.1), fun t ht => ?_⟩
  have h3 := solves_eq_sol (formData hc) hA hT hS ht
  refine ⟨?_, ?_⟩
  · rw [← h3]; exact h2 ht
  · rw [← h3]
    exact congrArg _ (Evo.extend_mem hT S ht)

/-- Two real multipliers commute, so the mean of their product is real. -/
theorem im_inner_mul {m m' : C(Config L N, ℂ)} (hm : ∀ x, conj (m x) = m x)
    (hm' : ∀ x, conj (m' x) = m' x) (Φ : H (L := L) N) :
    (⟪Evo.mulL m Φ, Evo.mulL m' Φ⟫_ℂ).im = 0 := by
  refine Complex.conj_eq_iff_im.1 ?_
  rw [inner_conj_symm, Evo.inner_mulL hm', ← mulL_mul, Evo.inner_mulL hm, ← mulL_mul, mul_comm]

section Solution

variable (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (D : ℝ) (hf : IsDrive f) {T : ℝ}
  (hT : 0 ≤ T) (w : formDomain L I N) {g : ℝ → formDomain L I N} (hgc : Continuous g)
  (hg : ∀ t ∈ Set.Icc 0 T, g t = driveForm I D hf hT t (sol (formData hc) w g t))

include hg hgc in
/-- The derivative of the mean of a real multiplier is twice its flux. -/
theorem hasDerivAt_mult {m : C(Config L N, ℂ)} {dm : Fin N → Fin 3 → C(Config L N, ℂ)}
    (hk : Keeps I m dm) (hm : ∀ x, conj (m x) = m x) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun t => (⟪embed L I N (sol (formData hc) w g t),
        Evo.mulL m (embed L I N (sol (formData hc) w g t))⟫_ℂ).re)
      (2 * flux dm (sol (formData hc) w g t).1) t := by
  have h1 := hasDerivAt_mean (formData hc) w hgc (B := Evo.mulL m) (B' := onForm I m dm)
    (embed_onForm hk) (Evo.inner_mulL hm) t
  refine h1.congr_deriv ?_
  rw [hg t ht, embed_driveForm, im_inner_mul hm (conj_driveC D hf hT t), add_zero,
    im_inner_onForm hk hm, flux]

include hg hgc in
/-- The derivative of the energy norm is minus twice the flux of the field of the drive. -/
theorem hasDerivAt_energy {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun t => ‖sol (formData hc) w g t‖ ^ 2)
      (-(2 * flux (driveG N D hf hT t) (sol (formData hc) w g t).1)) t := by
  refine (hasDerivAt_norm_sol (formData hc) w hgc t).congr_deriv ?_
  have h1 : ∀ x y : formDomain L I N, (⟪x, y⟫_ℂ).im = -(⟪y, x⟫_ℂ).im := fun x y =>
    inner_im_symm (𝕜 := ℂ) x y
  rw [hg t ht, h1, driveForm, im_inner_onForm (keeps_drive I D hf hT t) (conj_driveC D hf hT t),
    flux]
  ring

end Solution

end LandauDrag.WorkProof
