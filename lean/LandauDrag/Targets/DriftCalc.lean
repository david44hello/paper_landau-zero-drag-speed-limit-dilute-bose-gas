-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DriftOps
public import LandauDrag.Targets.GroundShift

@[expose] public section

/-!
# Derivatives in the first particle

A continuously differentiable function on a compact group is uniformly differentiable. So the
translations of the first particle are differentiable in `L²` on the form domain, and one can
integrate by parts against functions of the first particle.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff

namespace LandauDrag.DriftProof

open LinearAux Ground

/-! ### Uniform differentiability -/

section Uniform

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem uniform_deriv {e : ℝ → G} (he : Continuous e) (h0 : e 0 = 0)
    (hadd : ∀ s t, e (s + t) = e s + e t) {Φ Φ' : G → E} (hc : Continuous Φ')
    (hd : ∀ x, HasDerivAt (fun t => Φ (x + e t)) (Φ' x) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, |h| ≤ δ → ∀ x, ‖Φ (x + e h) - Φ x - h • Φ' x‖ ≤ ε * |h| := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (Set.univ : Set G), ‖Φ' (x + e t) - Φ' x‖ < ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have h2 : Continuous fun z : ℝ × G => ‖Φ' (z.2 + e z.1) - Φ' z.2‖ := by fun_prop
    refine h2.continuousAt.eventually (gt_mem_nhds ?_)
    simpa [h0] using hε
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hd' : ∀ x s, HasDerivAt (fun t => Φ (x + e t)) (Φ' (x + e s)) s := fun x s => by
    have h3 : HasDerivAt (fun t => Φ (x + e s + e t)) (Φ' (x + e s)) (s - s) := by
      rw [sub_self]; exact hd _
    refine (h3.comp_sub_const s s).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only
    rw [add_assoc, ← hadd, add_sub_cancel]
  refine ⟨δ / 2, by positivity, fun h hh x => ?_⟩
  have h4 := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => Φ (x + e t) - t • Φ' x) (f' := fun s => Φ' (x + e s) - (1 : ℝ) • Φ' x) (C := ε)
    (x := 0) (y := h)
    (fun s _ => ((hd' x s).sub ((hasDerivAt_id s).smul_const (Φ' x))).hasDerivWithinAt)
    (fun s hs => by
      rw [one_smul]
      exact (h2 (by simpa using hs) x trivial).le)
    (Metric.mem_ball_self hδ) (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  rw [sub_zero, Real.norm_eq_abs] at h4
  refine le_trans (le_of_eq ?_) h4
  congr 1
  rw [h0, add_zero, zero_smul, sub_zero]
  abel

theorem hasDerivAt_of_uniform {f : ℝ → E} {f' : E}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → ‖f t - f 0 - t • f'‖ ≤ ε * |t|) :
    HasDerivAt f f' 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, h1⟩ := h c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [zero_add]
  refine h1 t (le_of_lt ?_)
  simpa using ht

end Uniform

variable {K : ℝ} [Fact (0 < K)] {M : ℕ}

omit [Fact (0 < K)] in
theorem axis_eq (b : Fin 3) (t : ℝ) : axis K b t = Pi.single b (t : AddCircle K) := by
  funext a
  by_cases h : a = b
  · subst h; simp [axis, toTorus]
  · simp [axis, toTorus, h]

omit [Fact (0 < K)] in
theorem axis_add (b : Fin 3) (s t : ℝ) : axis K b (s + t) = axis K b s + axis K b t := by
  rw [axis_eq, axis_eq, axis_eq, AddCircle.coe_add, Pi.single_add]

omit [Fact (0 < K)] in
theorem axis_neg (b : Fin 3) (t : ℝ) : axis K b (-t) = -axis K b t := by
  rw [axis_eq, axis_eq, AddCircle.coe_neg, Pi.single_neg]

omit [Fact (0 < K)] in
theorem continuous_axis (b : Fin 3) : Continuous (axis K b) := by
  have h : axis K b = fun t : ℝ => (Pi.single b (t : AddCircle K) : Torus K) := by
    funext t; exact axis_eq b t
  rw [h]
  exact (continuous_single b).comp (AddCircle.continuous_mk' K)

/-! ### Functions of one particle -/

/-- `q` is the partial derivative of `p` in the direction `b`. -/
def IsDer (b : Fin 3) (p q : C(Torus K, ℝ)) : Prop :=
  ∀ x, HasDerivAt (fun t : ℝ => p (x + axis K b t)) (q x) 0

omit [Fact (0 < K)] in
theorem IsDer.shift {b : Fin 3} {p q : C(Torus K, ℝ)} (h : IsDer b p q) (y : Torus K) :
    IsDer b (shC p y) (shC q y) := fun x => by
  refine (h (x + y)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change p (x + axis K b t + y) = p (x + y + axis K b t)
  rw [add_right_comm]

theorem IsDer.hasDerivAt {b : Fin 3} {p q : C(Torus K, ℝ)} (h : IsDer b p q) :
    HasDerivAt (fun t : ℝ => shC p (axis K b t)) q 0 := by
  refine hasDerivAt_of_uniform fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := uniform_deriv (continuous_axis b) (axis_zero b) (axis_add b) q.continuous h hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  have h2 : (shC p (axis K b t) - shC p (axis K b 0) - t • q) x =
      p (x + axis K b t) - p x - t • q x := by
    change p (x + axis K b t) - p (x + axis K b 0) - t • q x = _
    rw [axis_zero, add_zero]
  rw [h2]
  exact h1 t ht x

/-- A periodised test as a continuous function on the torus. -/
def perC (K : ℝ) [Fact (0 < K)] {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : C(Torus K, ℝ) :=
  ⟨periodize f, Evo.continuous_periodize' hf⟩

theorem isDer_perC {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (b : Fin 3) :
    IsDer b (perC K hf) (perC K (StaticProof.isTest_partialD b hf)) := fun x => by
  obtain ⟨y, rfl⟩ := Evo.isOpenQuotientMap_toTorus.surjective x
  refine (CurrentProof.hasDerivAt_periodize hf y b).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  change periodize f (toTorus y + axis K b t) = periodize f _
  congr 1
  rw [axis_eq]
  funext a
  by_cases ha : a = b
  · subst ha; simp [toTorus]
  · simp [toTorus, ha]

/-! ### Vectors that are differentiable in the first particle -/

/-- `Ψ'` is the derivative of `Ψ` in the coordinate `b` of the first particle. -/
def VDer (b : Fin 3) (Ψ Ψ' : H (L := K) (M + 1)) : Prop :=
  HasDerivAt (fun t : ℝ => sh (axis K b t) Ψ) Ψ' 0

/-- Bounded complex linear maps respect derivatives in a real variable. -/
theorem hasDerivAt_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivAt (fun s => A (f s)) (A f') t :=
  (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem VDer.at {b : Fin 3} {Ψ Ψ' : H (L := K) (M + 1)} (h : VDer b Ψ Ψ') (s : ℝ) :
    HasDerivAt (fun t : ℝ => sh (axis K b t) Ψ) (sh (axis K b s) Ψ') s := by
  have h1 : HasDerivAt (fun t : ℝ => sh (axis K b t) Ψ) Ψ' (s - s) := by rw [sub_self]; exact h
  have h2 := hasDerivAt_clm (sh (axis K b s)).toContinuousLinearMap (h1.comp_sub_const s s)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change _ = sh (axis K b s) (sh (axis K b (t - s)) Ψ)
  rw [sh_sh, ← axis_add, add_sub_cancel]

theorem VDer.map {b : Fin 3} {Ψ Ψ' : H (L := K) (M + 1)} (h : VDer b Ψ Ψ')
    (A : H (L := K) (M + 1) →L[ℂ] H (L := K) (M + 1)) (hA : ∀ y Φ, sh y (A Φ) = A (sh y Φ)) :
    VDer b (A Ψ) (A Ψ') :=
  (hasDerivAt_clm A h).congr_of_eventuallyEq (Eventually.of_forall fun _ => hA _ _)

theorem VDer.sub {b : Fin 3} {Ψ Ψ' Φ Φ' : H (L := K) (M + 1)} (h : VDer b Ψ Ψ') (h' : VDer b Φ Φ') :
    VDer b (Ψ - Φ) (Ψ' - Φ') :=
  (HasDerivAt.fun_sub h h').congr_of_eventuallyEq (Eventually.of_forall fun _ => map_sub _ _ _)

theorem VDer.smul {b : Fin 3} {Ψ Ψ' : H (L := K) (M + 1)} (h : VDer b Ψ Ψ') (c : ℂ) :
    VDer b (c • Ψ) (c • Ψ') :=
  (HasDerivAt.fun_const_smul c h).congr_of_eventuallyEq (Eventually.of_forall fun _ => map_smul _ _ _)

theorem vder_emb (b : Fin 3) (θ : H (L := K) M) : VDer b (emb θ) 0 :=
  (hasDerivAt_const (0 : ℝ) (emb θ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => sh_emb _ _)

theorem VDer.shift {b : Fin 3} {Ψ Ψ' : H (L := K) (M + 1)} (h : VDer b Ψ Ψ') (y : Torus K) :
    VDer b (sh y Ψ) (sh y Ψ') :=
  h.map (sh y).toContinuousLinearMap fun z Φ => by
    change sh z (sh y Φ) = sh y (sh z Φ)
    rw [sh_sh, sh_sh, add_comm z y]

/-- The derivative of the translations on the graph of a trial function. -/
theorem vder_trial {I : Interaction} {Φ : Config K (M + 1) → ℂ} {u : GraphSpace K (M + 1)}
    (hΦ : IsTrial I Φ) (hu : IsGraphOf I Φ u) (b : Fin 3) : VDer b (u .value) (u (.grad 0 b)) := by
  refine hasDerivAt_of_uniform fun ε hε => ?_
  set μN := Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K)) with hμ
  set m : ℝ := (measureUnivNNReal μN : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ with hm
  have hm0 : 0 ≤ m := by positivity
  set e : ℝ → Config K (M + 1) := fun t => at0 M (axis K b t) with hedef
  have he : Continuous e := (continuous_single 0).comp (continuous_axis b)
  have he0 : e 0 = 0 := by rw [hedef]; simp only; rw [axis_zero, at0_null]
  have hadd : ∀ s t, e (s + t) = e s + e t := fun s t => by
    simp only [hedef]; rw [axis_add, at0_add]
  have hd : ∀ x, HasDerivAt (fun t => Φ (x + e t)) (pderiv Φ 0 b x) 0 := fun x => by
    refine (hasDerivAt_pderiv hΦ.smooth x 0 b).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [hedef, at0, axis_eq]
  obtain ⟨δ, hδ, h1⟩ := uniform_deriv he he0 hadd (continuous_pderiv hΦ.smooth 0 b) hd
    (ε := ε / (m + 1)) (by positivity)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have h2 : ‖sh (axis K b t) (u .value) - sh (axis K b 0) (u .value) - t • u (.grad 0 b)‖ ≤
      m * (ε / (m + 1) * |t|) := by
    refine Lp.norm_le_of_ae_bound (by positivity) ?_
    rw [axis_zero, sh_zero]
    filter_upwards [Lp.coeFn_sub (sh (axis K b t) (u .value) - u .value) (t • u (.grad 0 b)),
      Lp.coeFn_sub (sh (axis K b t) (u .value)) (u .value), Lp.coeFn_smul t (u (.grad 0 b)),
      sh_coe (axis K b t) (u .value), hu.1, hu.2.1 0 b,
      (measurePreserving_at0 (M := M) (axis K b t)).quasiMeasurePreserving.ae hu.1]
      with x a1 a2 a3 a4 a5 a6 a7
    rw [a1, Pi.sub_apply, a2, Pi.sub_apply, a3, Pi.smul_apply, a4, a7, a5, a6]
    exact h1 t ht x
  refine h2.trans ?_
  have h3 : m * (ε / (m + 1) * |t|) = m / (m + 1) * (ε * |t|) := by ring
  rw [h3]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [div_le_one (by positivity)]
  linarith

/-- **The translations of the first particle are differentiable on the form domain.** -/
theorem vder_form {I : Interaction} {w : GraphSpace K (M + 1)} (hw : w ∈ formDomain K I (M + 1))
    (b : Fin 3) : VDer b (w .value) (w (.grad 0 b)) := by
  obtain ⟨u, Φ, hu, hlim⟩ := exists_seq_of_mem hw
  have h1 : HasDerivAt (fun t : ℝ => sh (axis K b t) (w .value)) (sh (axis K b 0) (w (.grad 0 b))) 0 := by
    refine hasDerivAt_of_tendstoUniformly (l := atTop)
      (f := fun n t => sh (axis K b t) (u n .value))
      (f' := fun n t => sh (axis K b t) (u n (.grad 0 b)))
      (g' := fun t => sh (axis K b t) (w (.grad 0 b))) ?_
      (Eventually.of_forall fun n t => (vder_trial (hu n).1 (hu n).2 b).at t) (fun t => ?_) 0
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have h2 := Metric.tendsto_nhds.1 (tendsto_component hlim (.grad 0 b)) ε hε
      filter_upwards [h2] with n hn t
      rwa [LinearIsometry.dist_map, dist_comm]
    · exact ((sh (axis K b t)).continuous.tendsto _).comp (tendsto_component hlim .value)
  rwa [axis_zero, sh_zero] at h1

/-- **Integration by parts in the first particle.** -/
theorem parts {b : Fin 3} {p q : C(Torus K, ℝ)} (hp : IsDer b p q)
    {A A' B B' : H (L := K) (M + 1)} (hA : VDer b A A') (hB : VDer b B B') :
    ⟪A', mulF p B⟫_ℂ + ⟪A, mulF p B'⟫_ℂ + ⟪A, mulF q B⟫_ℂ = 0 := by
  have h1 := HasDerivAt.inner ℂ hA (hasDerivAt_clm (mulF p) hB)
  simp only [axis_zero, sh_zero] at h1
  have h2 : HasDerivAt (fun t : ℝ => shC p (axis K b (-t))) (-q) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => shC p (axis K b t)) q (-0) := by
      rw [neg_zero]; exact hp.hasDerivAt
    have h4 := h3.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [neg_one_smul] at h4
    exact h4
  have h5 : HasDerivAt (fun t : ℝ => ⟪A, mulF (shC p (axis K b (-t))) B⟫_ℂ) ⟪A, mulF (-q) B⟫_ℂ 0 :=
    hasDerivAt_clm (innerSL ℂ A) ((mulAt B).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2)
  have h6 : (fun t : ℝ => ⟪sh (axis K b t) A, mulF p (sh (axis K b t) B)⟫_ℂ) =
      fun t : ℝ => ⟪A, mulF (shC p (axis K b (-t))) B⟫_ℂ := by
    funext t
    have h7 : p = shC (shC p (axis K b (-t))) (axis K b t) := by
      ext x
      change p x = p (x + axis K b t + axis K b (-t))
      rw [axis_neg, add_neg_cancel_right]
    conv_lhs => rw [h7]
    rw [← sh_mulF, LinearIsometry.inner_map_map]
  rw [h6] at h1
  have h8 := h1.unique h5
  have h9 : mulF (-q) B = -mulF q B := by
    have := map_neg (mulAt B) q
    exact this
  rw [h9, inner_neg_right] at h8
  linear_combination h8

/-- The increment of a translation is bounded by the derivative along the path. -/
theorem path_le {b : Fin 3} {Ψ Ψ' : H (L := K) (M + 1)} (h : VDer b Ψ Ψ') {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (A : H (L := K) (M + 1) →L[ℂ] E) {S : ℝ}
    (hS : ∀ u, ‖A (sh (axis K b u) Ψ')‖ ≤ S) (t : ℝ) :
    ‖A (sh (axis K b t) Ψ) - A Ψ‖ ≤ S * |t| := by
  have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun u : ℝ => A (sh (axis K b u) Ψ)) (f' := fun u => A (sh (axis K b u) Ψ')) (C := S)
    (x := 0) (y := t) (fun u _ => (hasDerivAt_clm A (h.at u)).hasDerivWithinAt) (fun u _ => hS u)
    trivial trivial
  rwa [axis_zero, sh_zero, sub_zero, Real.norm_eq_abs] at h1

/-- The increment of a translation along a vector, one coordinate after the other. -/
theorem path3_le {Ψ : H (L := K) (M + 1)} {Ψ' : Fin 3 → H (L := K) (M + 1)}
    (h : ∀ b, VDer b Ψ (Ψ' b)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : H (L := K) (M + 1) →L[ℂ] E) {S : ℝ} (hS : ∀ b y, ‖A (sh y (Ψ' b))‖ ≤ S) {v : Fin 3 → ℝ}
    {δ : ℝ} (hv : ∀ b, |v b| ≤ δ) : ‖A (sh (toTorus v) Ψ) - A Ψ‖ ≤ 3 * (S * δ) := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 0)
  have hstep : ∀ (b : Fin 3) (y : Torus K),
      ‖A (sh (y + axis K b (v b)) Ψ) - A (sh y Ψ)‖ ≤ S * δ := fun b y => by
    have h1 := path_le ((h b).shift y) A (S := S) (fun u => by rw [sh_sh]; exact hS b _) (v b)
    rw [sh_sh, add_comm (axis K b (v b)) y] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hv b) hS0)
  have hsum : (toTorus v : Torus K) = 0 + axis K 0 (v 0) + axis K 1 (v 1) + axis K 2 (v 2) := by
    funext a
    simp only [axis_eq, Pi.add_apply, toTorus]
    fin_cases a <;> simp
  have h1 := hstep 0 0
  have h2 := hstep 1 (0 + axis K 0 (v 0))
  have h3 := hstep 2 (0 + axis K 0 (v 0) + axis K 1 (v 1))
  rw [← hsum] at h3
  rw [sh_zero] at h1
  have h4 : A (sh (toTorus v) Ψ) - A Ψ =
      (A (sh (toTorus v) Ψ) - A (sh (0 + axis K 0 (v 0) + axis K 1 (v 1)) Ψ)) +
      (A (sh (0 + axis K 0 (v 0) + axis K 1 (v 1)) Ψ) - A (sh (0 + axis K 0 (v 0)) Ψ)) +
      (A (sh (0 + axis K 0 (v 0)) Ψ) - A Ψ) := by abel
  rw [h4]
  refine (norm_add₃_le).trans ?_
  linarith

end LandauDrag.DriftProof
