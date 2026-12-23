-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.EvolutionHilbert

@[expose] public section

/-!
# The linear equation with a bounded time dependent perturbation

`F(t) = U(t) Ψ - i ∫_0^t U(t - s) A(s) F(s) ds` on `[0, T]`, for a strongly continuous group of
contractions `U` and bounded operators `A(s)` that depend continuously on `s`. Existence and
uniqueness follow from the contraction principle in the norm `sup e^{-ct} ‖F(t)‖`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal

namespace LandauDrag.Evo

/-- A strongly continuous group of contractions. -/
structure IsFlow {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (U : ℝ → G →L[ℂ] G) :
    Prop where
  add : ∀ s t x, U s (U t x) = U (s + t) x
  le : ∀ t x, ‖U t x‖ ≤ ‖x‖
  cont : ∀ x, Continuous fun t => U t x

section Banach

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {U A : ℝ → G →L[ℂ] G}

/-- The integrated equation on `[0, T]`. -/
def Solves (U A : ℝ → G →L[ℂ] G) (T : ℝ) (Ψ : G) (F : ℝ → G) : Prop :=
  ContinuousOn F (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
    F t = U t Ψ - Complex.I • ∫ s in (0 : ℝ)..t, U (t - s) (A s (F s))

theorem IsFlow.continuous₂ (hU : IsFlow U) : Continuous fun p : G × ℝ => U p.2 p.1 := by
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1 dense_univ
    (fun x _ => hU.cont x) fun t => LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hU.le t _

theorem IsFlow.comp (hU : IsFlow U) {X : Type*} [TopologicalSpace X] {φ : X → ℝ} {g : X → G}
    (hφ : Continuous φ) (hg : Continuous g) : Continuous fun x => U (φ x) (g x) :=
  hU.continuous₂.comp (hg.prodMk hφ)

theorem continuous_apply_family (hA : Continuous A) {g : ℝ → G} (hg : Continuous g) :
    Continuous fun s => A s (g s) := hA.clm_apply hg

variable [CompleteSpace G]

theorem duhamel_factor (hU : IsFlow U) {g : ℝ → G} (hg : Continuous g) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, U (t - s) (g s) = U t (∫ s in (0 : ℝ)..t, U (-s) (g s)) := by
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hU.add, sub_eq_add_neg]
  · exact (hU.comp continuous_neg hg).intervalIntegrable _ _

theorem continuous_duhamel (hU : IsFlow U) {g : ℝ → G} (hg : Continuous g) :
    Continuous fun t => ∫ s in (0 : ℝ)..t, U (t - s) (g s) := by
  simp_rw [duhamel_factor hU hg]
  exact hU.comp continuous_id (intervalIntegral.continuous_primitive
    (fun a b => (hU.comp continuous_neg hg).intervalIntegrable a b) 0)

/-- The function `e^{cs} f(s)` on the line, for `f` on `[0, T]`. -/
def weighted {T : ℝ} (hT : 0 ≤ T) (c : ℝ) (f : C(Icc 0 T, G)) (s : ℝ) : G :=
  ((Real.exp (c * s) : ℝ) : ℂ) • f (projIcc 0 T hT s)

omit [CompleteSpace G] in
theorem continuous_weighted {T : ℝ} (hT : 0 ≤ T) (c : ℝ) (f : C(Icc 0 T, G)) :
    Continuous (weighted hT c f) :=
  (Complex.continuous_ofReal.comp (by fun_prop)).smul (f.continuous.comp continuous_projIcc)

omit [CompleteSpace G] in
theorem weighted_mem {T : ℝ} (hT : 0 ≤ T) (c : ℝ) (f : C(Icc 0 T, G)) {s : ℝ}
    (hs : s ∈ Icc 0 T) : weighted hT c f s = ((Real.exp (c * s) : ℝ) : ℂ) • f ⟨s, hs⟩ := by
  rw [weighted, projIcc_of_mem hT hs]

/-- The map whose fixed point is `e^{-ct} F(t)`. -/
def driveMap (hU : IsFlow U) (hA : Continuous A) {T : ℝ} (hT : 0 ≤ T) (c : ℝ) (Ψ : G)
    (f : C(Icc 0 T, G)) : C(Icc 0 T, G) where
  toFun t := ((Real.exp (-(c * t)) : ℝ) : ℂ) •
    (U t Ψ - Complex.I • ∫ s in (0 : ℝ)..t, U (t - s) (A s (weighted hT c f s)))
  continuous_toFun := by
    have h1 := continuous_duhamel hU (continuous_apply_family hA (continuous_weighted hT c f))
    have h2 := hU.cont Ψ
    have h3 : Continuous fun t : ℝ => ((Real.exp (-(c * t)) : ℝ) : ℂ) •
        (U t Ψ - Complex.I • ∫ s in (0 : ℝ)..t, U (t - s) (A s (weighted hT c f s))) :=
      (Complex.continuous_ofReal.comp (by fun_prop)).smul (h2.sub (h1.const_smul _))
    exact h3.comp continuous_subtype_val

theorem integral_exp_weight {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (c * s) = (Real.exp (c * t) - 1) / c := by
  have h : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => Real.exp (c * s) / c) (Real.exp (c * s)) s := by
    intro s _
    have h1 := (((hasDerivAt_id s).const_mul c).exp).div_const c
    simpa [mul_div_assoc, hc] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun s => Real.exp (c * s)).intervalIntegrable _ _)]
  simp [sub_div]

theorem driveMap_dist (hU : IsFlow U) (hA : Continuous A) {M : ℝ} (hM : ∀ s, ‖A s‖ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : 0 < c) (Ψ : G) (f g : C(Icc 0 T, G)) :
    dist (driveMap hU hA hT c Ψ f) (driveMap hU hA hT c Ψ g) ≤ M / c * dist f g := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have i1 : ∀ h : C(Icc 0 T, G), IntervalIntegrable
      (fun s => U ((t : ℝ) - s) (A s (weighted hT c h s))) volume 0 t := fun h =>
    (hU.comp (continuous_const.sub continuous_id)
      (continuous_apply_family hA (continuous_weighted hT c h))).intervalIntegrable _ _
  have h1 : driveMap hU hA hT c Ψ f t - driveMap hU hA hT c Ψ g t =
      -(((Real.exp (-(c * t)) : ℝ) : ℂ) • Complex.I • ∫ s in (0 : ℝ)..t,
        U (t - s) (A s (weighted hT c f s - weighted hT c g s))) := by
    simp only [map_sub]
    rw [intervalIntegral.integral_sub (i1 f) (i1 g)]
    simp only [driveMap, ContinuousMap.coe_mk, smul_sub]
    abel
  rw [dist_eq_norm, h1, norm_neg, norm_smul, norm_smul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2 : ‖∫ s in (0 : ℝ)..t, U (t - s) (A s (weighted hT c f s - weighted hT c g s))‖ ≤
      ∫ s in (0 : ℝ)..t, M * dist f g * Real.exp (c * s) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht0 (Eventually.of_forall fun s _ => ?_)
      ((by fun_prop : Continuous fun s => M * dist f g * Real.exp (c * s)).intervalIntegrable _ _)
    refine (hU.le _ _).trans (((A s).le_of_opNorm_le (hM s) _).trans ?_)
    rw [weighted, weighted, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← dist_eq_norm]
    have h3 := ContinuousMap.dist_apply_le_dist (f := f) (g := g) (projIcc 0 T hT s)
    calc _ ≤ M * (Real.exp (c * s) * dist f g) := by gcongr
      _ = _ := by ring
  rw [intervalIntegral.integral_const_mul, integral_exp_weight hc.ne'] at h2
  calc Real.exp (-(c * t)) * _
      ≤ Real.exp (-(c * t)) * (M * dist f g * ((Real.exp (c * t) - 1) / c)) := by gcongr
    _ = M / c * dist f g * (1 - Real.exp (-(c * t))) := by
        have h4 : Real.exp (-(c * t)) * Real.exp (c * t) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have h5 : Real.exp (-(c * t)) * (M * dist f g * ((Real.exp (c * t) - 1) / c)) =
            M / c * dist f g *
              (Real.exp (-(c * t)) * Real.exp (c * t) - Real.exp (-(c * t))) := by ring
        rw [h5, h4]
    _ ≤ M / c * dist f g * 1 := by
        gcongr
        linarith [Real.exp_pos (-(c * t))]
    _ = _ := mul_one _

theorem driveMap_contracting (hU : IsFlow U) (hA : Continuous A) {M : ℝ} (hM : ∀ s, ‖A s‖ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) (Ψ : G) :
    ContractingWith (1 / 2) (driveMap hU hA hT (2 * M + 1) Ψ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  refine (driveMap_dist hU hA hM hT (by positivity) Ψ f g).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith

/-- A solution gives a fixed point. -/
theorem Solves.fixed (hU : IsFlow U) (hA : Continuous A) {T : ℝ} (hT : 0 ≤ T) (c : ℝ) {Ψ : G}
    {F : ℝ → G} (hF : Solves U A T Ψ F) :
    ∃ f : C(Icc 0 T, G), driveMap hU hA hT c Ψ f = f ∧
      ∀ t : Icc 0 T, f t = ((Real.exp (-(c * t)) : ℝ) : ℂ) • F t := by
  have hc : Continuous fun t : Icc 0 T => ((Real.exp (-(c * t)) : ℝ) : ℂ) • F t :=
    (Complex.continuous_ofReal.comp (by fun_prop)).smul hF.1.domRestrict
  refine ⟨⟨_, hc⟩, ?_, fun t => rfl⟩
  ext1 t
  have h : ∀ s ∈ Icc 0 T, weighted hT c ⟨_, hc⟩ s = F s := fun s hs => by
    rw [weighted_mem hT c _ hs]
    simp only [ContinuousMap.coe_mk]
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_smul]
  have h2 : ∫ s in (0 : ℝ)..t, U (t - s) (A s (weighted hT c ⟨_, hc⟩ s)) =
      ∫ s in (0 : ℝ)..t, U (t - s) (A s (F s)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.2.1] at hs
    rw [h s ⟨hs.1, hs.2.trans t.2.2⟩]
  simp only [driveMap, ContinuousMap.coe_mk]
  rw [h2, ← hF.2 t t.2]

theorem exists_solves (hU : IsFlow U) (hA : Continuous A) {M : ℝ} (hM : ∀ s, ‖A s‖ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) (Ψ : G) : ∃ F, Solves U A T Ψ F := by
  have hcontr := driveMap_contracting hU hA hM hT Ψ
  have : Nonempty C(Icc 0 T, G) := ⟨0⟩
  set f := ContractingWith.fixedPoint _ hcontr with hf
  have hfix : driveMap hU hA hT (2 * M + 1) Ψ f = f := hcontr.fixedPoint_isFixedPt
  refine ⟨weighted hT (2 * M + 1) f, (continuous_weighted hT _ f).continuousOn, fun t ht => ?_⟩
  rw [weighted_mem hT _ f ht]
  have h := congrArg (fun g : C(Icc 0 T, G) => g ⟨t, ht⟩) hfix
  simp only [driveMap, ContinuousMap.coe_mk] at h
  rw [← h, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_smul]

theorem solves_unique (hU : IsFlow U) (hA : Continuous A) {M : ℝ} (hM : ∀ s, ‖A s‖ ≤ M)
    {T : ℝ} {Ψ : G} {F F' : ℝ → G} (hF : Solves U A T Ψ F) (hF' : Solves U A T Ψ F') :
    EqOn F F' (Icc 0 T) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hcontr := driveMap_contracting hU hA hM hT Ψ
  obtain ⟨f, hf, hf'⟩ := hF.fixed hU hA hT (2 * M + 1)
  obtain ⟨g, hg, hg'⟩ := hF'.fixed hU hA hT (2 * M + 1)
  have h := hf' ⟨t, ht⟩
  rw [hcontr.fixedPoint_unique' hf hg, hg' ⟨t, ht⟩] at h
  exact (smul_right_injective G (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h).symm

/-- The continuous extension of a solution to the line. -/
def extend {T : ℝ} (hT : 0 ≤ T) (F : ℝ → G) (t : ℝ) : G := F (projIcc 0 T hT t)

omit [NormedSpace ℂ G] [CompleteSpace G] in
theorem continuous_extend {T : ℝ} (hT : 0 ≤ T) {F : ℝ → G} (hF : ContinuousOn F (Icc 0 T)) :
    Continuous (extend hT F) := hF.domRestrict.comp continuous_projIcc

omit [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] in
theorem extend_mem {T : ℝ} (hT : 0 ≤ T) (F : ℝ → G){t : ℝ} (ht : t ∈ Icc 0 T) :
    extend hT F t = F t := by rw [extend, projIcc_of_mem hT ht]

omit [CompleteSpace G] in
theorem Solves.extended {T : ℝ} (hT : 0 ≤ T) {Ψ : G} {F : ℝ → G} (hF : Solves U A T Ψ F) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    F t = U t Ψ - Complex.I • ∫ s in (0 : ℝ)..t, U (t - s) (A s (extend hT F s)) := by
  rw [hF.2 t ht]
  congr 2
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  rw [extend_mem hT F ⟨hs.1, hs.2.trans ht.2⟩]

/-- An operator that commutes with `U` and `A` maps solutions to solutions. -/
theorem Solves.map (hU : IsFlow U) (hA : Continuous A) (Q : G →L[ℂ] G)
    (hQU : ∀ t x, Q (U t x) = U t (Q x)) {T : ℝ} (hQA : ∀ t ∈ Icc 0 T, ∀ x, Q (A t x) = A t (Q x))
    {Ψ : G} {F : ℝ → G} (hF : Solves U A T Ψ F) : Solves U A T (Q Ψ) fun t => Q (F t) := by
  refine ⟨Q.continuous.comp_continuousOn hF.1, fun t ht => ?_⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h1 : Continuous fun s => U (t - s) (A s (extend hT F s)) :=
    hU.comp (continuous_const.sub continuous_id)
      (continuous_apply_family hA (continuous_extend hT hF.1))
  simp only
  rw [hF.extended hT ht, map_sub, map_smul, hQU,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (h1.intervalIntegrable _ _)]
  congr 2
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  rw [hQU, hQA s ⟨hs.1, hs.2.trans ht.2⟩, extend_mem hT F ⟨hs.1, hs.2.trans ht.2⟩]

/-- A solution stays in the kernel of an operator that commutes with `U` and `A`. -/
theorem Solves.ker (hU : IsFlow U) (hA : Continuous A) {M : ℝ} (hM : ∀ s, ‖A s‖ ≤ M)
    (Q : G →L[ℂ] G) (hQU : ∀ t x, Q (U t x) = U t (Q x)) {T : ℝ}
    (hQA : ∀ t ∈ Icc 0 T, ∀ x, Q (A t x) = A t (Q x))
    {Ψ : G} (hΨ : Q Ψ = 0) {F : ℝ → G} (hF : Solves U A T Ψ F) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Q (F t) = 0 := by
  have h := hF.map hU hA Q hQU hQA
  rw [hΨ] at h
  exact solves_unique hU hA hM h (F' := fun _ => 0) ⟨continuousOn_const, fun t _ => by simp⟩ ht

end Banach

section Hilbert

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {U A : ℝ → G →L[ℂ] G}

/-- Conservation of the norm for symmetric `A`. The operator `Q` vanishes on the range of `U`,
and `U` is isometric on the kernel of `Q`. -/
theorem Solves.norm (hU : IsFlow U) (hA : Continuous A)
    (hUadj : ∀ t x y, ⟪U t x, y⟫_ℂ = ⟪x, U (-t) y⟫_ℂ) (Q : G →L[ℂ] G)
    (hQU : ∀ t x, Q (U t x) = 0) (hiso : ∀ t x, Q x = 0 → ‖U t x‖ = ‖x‖) {T : ℝ}
    (hsymm : ∀ t ∈ Icc 0 T, ∀ x y, ⟪A t x, y⟫_ℂ = ⟪x, A t y⟫_ℂ)
    {Ψ : G} (hΨ : Q Ψ = 0) {F : ℝ → G} (hF : Solves U A T Ψ F) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖F t‖ = ‖Ψ‖ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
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
  have hKc : Continuous K := continuous_iff_continuousAt.2 fun t => (hKd t).continuousAt
  have hconst : ∀ t ∈ Icc 0 T, ⟪K t, K t⟫_ℂ = ⟪K 0, K 0⟫_ℂ := by
    refine constant_of_has_deriv_right_zero (hKc.inner hKc).continuousOn fun s hs => ?_
    have hs' : s ∈ Icc 0 T := Ico_subset_Icc_self hs
    have h1 := (hKd s).inner ℂ (hKd s)
    have h2 : ⟪K s, U (-s) (A s (extend hT F s))⟫_ℂ = ⟪F s, A s (F s)⟫_ℂ := by
      rw [← hUadj, ← hFK s hs', extend_mem hT F hs']
    have h3 : ⟪U (-s) (A s (extend hT F s)), K s⟫_ℂ = ⟪F s, A s (F s)⟫_ℂ := by
      rw [← inner_conj_symm, h2, inner_conj_symm, hsymm s hs']
    have h4 : ⟪K s, -(Complex.I • U (-s) (A s (extend hT F s)))⟫_ℂ +
        ⟪-(Complex.I • U (-s) (A s (extend hT F s))), K s⟫_ℂ = 0 := by
      rw [inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, h2, h3,
        Complex.conj_I]
      ring
    rw [h4] at h1
    exact h1.hasDerivWithinAt
  have h0 : K 0 = Ψ := by rw [hK]; simp
  have h1 := hconst t ht
  rw [h0, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖K t‖ ^ 2 = ‖Ψ‖ ^ 2 := by exact_mod_cast h1
  rw [hFK t ht, hiso t _ (hQK t)]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

end Hilbert

end LandauDrag.Evo
