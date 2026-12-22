-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CurrentSetup
public import LandauDrag.Targets.StaticLimits

@[expose] public section

/-!
# Multiplication by a phase on the form domain

Multiplication by `e^{iX(f)}` maps the form domain into itself, with the product rule for the
gradient. Integration by parts against a periodised test. The energy form of two vectors that are
both multiplied by the phase.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.CurrentProof

open StaticProof

theorem isTest_neg {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : IsTest (-f) := by
  rw [← neg_one_smul ℝ f]
  exact isTest_smul _ hf

theorem integral_negLaplace {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : ∫ x, negLaplace f x = 0 := by
  have h1 := fourier_negLaplace hf 0
  have h2 : eucl (0 : Mom) = 0 := by simp [eucl]
  rw [Drag.fourier_zero, h2] at h1
  simpa using h1

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-! ### Weyl operators -/

theorem weyl_sub (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Φ Ψ : H (L := L) N) :
    weyl D f (Φ - Ψ) = weyl D f Φ - weyl D f Ψ := (Evo.mulL (Evo.weylC D hf)).map_sub Φ Ψ

theorem weyl_add (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Φ Ψ : H (L := L) N) :
    weyl D f (Φ + Ψ) = weyl D f Φ + weyl D f Ψ := (Evo.mulL (Evo.weylC D hf)).map_add Φ Ψ

theorem weyl_smul (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (r : ℂ) (Φ : H (L := L) N) :
    weyl D f (r • Φ) = r • weyl D f Φ := (Evo.mulL (Evo.weylC D hf)).map_smul r Φ

theorem field_neg (D : ℝ) (f : (Fin 3 → ℝ) → ℝ) (y : Config L N) :
    field D (-f) y = -field D f y := by
  rw [← neg_one_smul ℝ f, field_smul, neg_one_mul]

/-- `W(-f)` is the adjoint of `W(f)`. -/
theorem inner_weyl_right (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Φ Ψ : H (L := L) N) :
    ⟪Φ, weyl D f Ψ⟫_ℂ = ⟪weyl D (-f) Φ, Ψ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [weyl_coe D hf Ψ, weyl_coe D (isTest_neg hf) Φ] with y a1 a2
  have he : conj (Complex.exp (field D (-f) y * Complex.I)) =
      Complex.exp (field D f y * Complex.I) := by
    rw [← Complex.exp_conj, field_neg]
    congr 1
    simp
  rw [a1, a2]
  simp only [RCLike.inner_apply, map_mul, he]
  ring

theorem weyl_neg_weyl (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Φ : H (L := L) N) :
    weyl D (-f) (weyl D f Φ) = Φ := by
  ext1
  filter_upwards [weyl_coe D (isTest_neg hf) (weyl D f Φ), weyl_coe D hf Φ] with y a1 a2
  rw [a1, a2, field_neg, ← mul_assoc, ← Complex.exp_add]
  simp

theorem weyl_weyl_neg (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Φ : H (L := L) N) :
    weyl D f (weyl D (-f) Φ) = Φ := by
  have h := weyl_neg_weyl D (isTest_neg hf) Φ
  rwa [neg_neg] at h

theorem inner_weyl_weyl (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Φ Ψ : H (L := L) N) :
    ⟪weyl D f Φ, weyl D f Ψ⟫_ℂ = ⟪Φ, Ψ⟫_ℂ := by
  rw [inner_weyl_right D hf, weyl_neg_weyl D hf]

/-! ### Multiplication is linear in the function -/

/-- Multiplication operators as a linear function of the multiplier. -/
def mulLin : C(Config L N, ℂ) →ₗ[ℂ] H (L := L) N →L[ℂ] H (L := L) N where
  toFun := Evo.mulL
  map_add' g h := by
    ext1 Ψ
    ext1
    rw [_root_.add_apply, Evo.mulL_apply, Evo.mulL_apply, Evo.mulL_apply]
    filter_upwards [Evo.mulVec_coe g.continuous Ψ, Evo.mulVec_coe h.continuous Ψ,
      Evo.mulVec_coe (g + h).continuous Ψ, Lp.coeFn_add (mulVec g Ψ) (mulVec h Ψ)] with x h1 h2 h3 h4
    rw [h4, Pi.add_apply, h1, h2, h3, ContinuousMap.add_apply, add_mul]
  map_smul' c g := by
    ext1 Ψ
    ext1
    rw [RingHom.id_apply, _root_.smul_apply, Evo.mulL_apply, Evo.mulL_apply]
    filter_upwards [Evo.mulVec_coe g.continuous Ψ, Evo.mulVec_coe (c • g).continuous Ψ,
      Lp.coeFn_smul c (mulVec g Ψ)] with x h1 h2 h3
    rw [h3, Pi.smul_apply, h1, h2, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem inner_mulL_sum (c : ℂ) (h : Fin N → Fin 3 → C(Config L N, ℂ)) (Φ Ψ : H (L := L) N) :
    ⟪Φ, Evo.mulL (c • ∑ i, ∑ b, h i b) Ψ⟫_ℂ = c * ∑ i, ∑ b, ⟪Φ, Evo.mulL (h i b) Ψ⟫_ℂ := by
  have h1 : Evo.mulL (c • ∑ i, ∑ b, h i b) = c • ∑ i, ∑ b, Evo.mulL (h i b) := by
    change mulLin (c • ∑ i, ∑ b, h i b) = _
    rw [map_smul, map_sum]
    simp_rw [map_sum]
    rfl
  rw [h1, _root_.smul_apply, inner_smul_right, _root_.sum_apply, inner_sum]
  simp_rw [_root_.sum_apply, inner_sum]

/-! ### Derivatives of periodised functions -/

theorem hasDerivAt_periodize {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (y : Fin 3 → ℝ) (b : Fin 3) :
    HasDerivAt (fun t : ℝ => periodize (L := L) f (toTorus (y + t • (Pi.single b 1 : Fin 3 → ℝ))))
      (periodize (L := L) (partialD b f) (toTorus y)) 0 := by
  obtain ⟨R, hR⟩ := hf.exists_radius
  obtain ⟨R', hR'⟩ := (isTest_partialD b hf).exists_radius
  obtain ⟨U, hU, hfin⟩ := Evo.locallyFinite_shift (L := L) (max R R') y
  have hz : ∀ z ∉ hfin.toFinset, ∀ y' ∈ U, max R R' < eucl fun a => y' a + L * z a := by
    intro z hz y' hy'
    by_contra hc
    exact hz (hfin.mem_toFinset.2 ⟨y', not_lt.1 hc, hy'⟩)
  have h1 : ∀ y' ∈ U, periodize (L := L) f (toTorus y') =
      ∑ z ∈ hfin.toFinset, f fun a => y' a + L * z a := fun y' hy' => by
    rw [Evo.periodize_toTorus]
    exact tsum_eq_sum fun z hz' => hR _ ((le_max_left _ _).trans_lt (hz z hz' y' hy'))
  have h2 : periodize (L := L) (partialD b f) (toTorus y) =
      ∑ z ∈ hfin.toFinset, partialD b f fun a => y a + L * z a := by
    rw [Evo.periodize_toTorus]
    exact tsum_eq_sum fun z hz' =>
      hR' _ ((le_max_right _ _).trans_lt (hz z hz' y (mem_of_mem_nhds hU)))
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • (Pi.single b 1 : Fin 3 → ℝ) ∈ U := by
    have hc : Continuous fun t : ℝ => y + t • (Pi.single b 1 : Fin 3 → ℝ) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  rw [h2]
  have h4 : ∀ z ∈ hfin.toFinset, HasDerivAt
      (fun t : ℝ => f fun a => (y + t • (Pi.single b 1 : Fin 3 → ℝ)) a + L * z a)
      (partialD b f fun a => y a + L * z a) 0 := fun z _ => by
    have h5 := (hf.1.differentiable (by simp) fun a => y a + L * z a).hasFDerivAt.hasLineDerivAt
      (Pi.single b 1)
    refine HasDerivAt.congr_of_eventuallyEq h5 (Eventually.of_forall fun t => ?_)
    change f _ = f _
    congr 1
    funext a
    simp only [Pi.add_apply]
    ring
  exact (HasDerivAt.fun_sum h4).congr_of_eventuallyEq (h3.mono fun t ht => h1 _ ht)

/-- The derivative of a periodised function of the particle `j` in a coordinate of particle `i`. -/
theorem hasDerivAt_point {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (x : Config L N) (i j : Fin N)
    (b : Fin 3) : HasDerivAt (fun t : ℝ => periodize f ((x + lineShift L i b t) j))
      (if j = i then periodize (partialD b f) (x i) else 0) 0 := by
  by_cases hj : j = i
  · subst hj
    obtain ⟨y, hy⟩ := Evo.isOpenQuotientMap_toTorus.surjective (x j)
    rw [ite_eq_left rfl, ← hy]
    refine (hasDerivAt_periodize hf y b).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change periodize f _ = periodize f _
    congr 1
    rw [Pi.add_apply, ← hy, lineShift, Pi.single_eq_same]
    funext a
    by_cases ha : a = b
    · subst ha; simp [toTorus]
    · simp [toTorus, ha]
  · rw [ite_eq_right hj]
    have h : (fun t : ℝ => periodize f ((x + lineShift L i b t) j)) = fun _ => periodize f (x j) := by
      funext t
      rw [Pi.add_apply, lineShift, Pi.single_eq_of_ne hj, add_zero]
    rw [h]
    exact hasDerivAt_const _ _

theorem hasDerivAt_field (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (x : Config L N) (i : Fin N)
    (b : Fin 3) : HasDerivAt (fun t : ℝ => field D f (x + lineShift L i b t))
      ((√D)⁻¹ * periodize (partialD b f) (x i)) 0 := by
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hasDerivAt_point hf x i j b
  rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)] at h1
  exact (h1.sub_const (D * ∫ y, f y)).const_mul _

/-- A periodised test at the position of one particle. -/
def pointC {u : (Fin 3 → ℝ) → ℝ} (hu : IsTest u) (i : Fin N) : C(Config L N, ℂ) :=
  ⟨fun x => (periodize u (x i) : ℂ), Complex.continuous_ofReal.comp
    ((Evo.continuous_periodize' hu).comp (continuous_apply i))⟩

theorem conj_pointC {u : (Fin 3 → ℝ) → ℝ} (hu : IsTest u) (i : Fin N) (x : Config L N) :
    conj (pointC hu i x) = pointC hu i x := Complex.conj_ofReal _

theorem smooth_pointC {u : (Fin 3 → ℝ) → ℝ} (hu : IsTest u) (i : Fin N) :
    ContDiff ℝ ∞ fun y => pointC (L := L) hu i (wrap y) := by
  have h2 : ContDiff ℝ ∞ fun y : Fin N → Fin 3 → ℝ => y i := by fun_prop
  exact Complex.ofRealCLM.contDiff.comp ((Evo.contDiff_periodize' hu).comp h2)

theorem hasDerivAt_pointC {u : (Fin 3 → ℝ) → ℝ} (hu : IsTest u) (i : Fin N) (b : Fin 3)
    (x : Config L N) : HasDerivAt (fun t : ℝ => pointC hu i (x + lineShift L i b t))
      (pointC (isTest_partialD b hu) i x) 0 := by
  have h := (hasDerivAt_point hu x i i b).ofReal_comp
  rw [ite_eq_left rfl] at h
  exact h

theorem hasDerivAt_weylC (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (i : Fin N) (b : Fin 3)
    (x : Config L N) : HasDerivAt (fun t : ℝ => Evo.weylC D hf (x + lineShift L i b t))
      (Evo.weylC D hf x * ((Complex.I * ((√D)⁻¹ : ℝ)) * pointC (isTest_partialD b hf) i x)) 0 := by
  have h := ((hasDerivAt_field D hf x i b).ofReal_comp.mul_const Complex.I).cexp
  simp only [lineShift_zero, add_zero] at h
  refine h.congr_deriv ?_
  change _ = Complex.exp (field D f x * Complex.I) * (_ * (periodize (partialD b f) (x i) : ℂ))
  push_cast
  ring

omit [Fact (0 < L)] in
theorem hasDerivAt_config {Φ : Config L N → ℂ} (h : ContDiff ℝ ∞ fun y => Φ (wrap y))
    (x : Config L N) (i : Fin N) (b : Fin 3) :
    HasDerivAt (fun t : ℝ => Φ (x + lineShift L i b t)) (pderiv Φ i b x) 0 :=
  hasDerivAt_pderiv h x i b

/-! ### The phase on the form domain -/

/-- The vector `(W Φ, W (∇Φ + i ∇X Φ), W √V Φ)`. -/
def phaseGraph (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (w : GraphSpace L N) : GraphSpace L N :=
  WithLp.toLp 2 fun j => match j with
    | .value => weyl D f (w .value)
    | .grad i b => weyl D f (w (.grad i b) + (Complex.I * ((√D)⁻¹ : ℝ)) •
        Evo.mulL (pointC (isTest_partialD b hf) i) (w .value))
    | .pot => weyl D f (w .pot)

theorem phaseGraph_mem {I : Interaction} (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    {w : GraphSpace L N} (hw : w ∈ formDomain L I N) : phaseGraph D hf w ∈ formDomain L I N := by
  obtain ⟨u, Φ, hu, hlim⟩ := exists_seq_of_mem hw
  have hW : Continuous fun Φ : H (L := L) N => weyl D f Φ := (Evo.mulL (Evo.weylC D hf)).continuous
  have hT : Tendsto (fun n => phaseGraph D hf (u n)) atTop (𝓝 (phaseGraph D hf w)) := by
    have hpi : Tendsto (fun n => WithLp.ofLp (phaseGraph D hf (u n))) atTop
        (𝓝 (WithLp.ofLp (phaseGraph D hf w))) := by
      rw [tendsto_pi_nhds]
      intro j
      cases j with
      | value => exact (hW.tendsto _).comp (tendsto_component hlim .value)
      | grad i b =>
        exact (hW.tendsto _).comp ((tendsto_component hlim (.grad i b)).add
          ((((Evo.mulL (pointC (isTest_partialD b hf) i)).continuous.tendsto _).comp
            (tendsto_component hlim .value)).const_smul _))
      | pot => exact (hW.tendsto _).comp (tendsto_component hlim .pot)
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hpi
  refine (isClosed_formDomain I).mem_of_tendsto hT (Eventually.of_forall fun n => ?_)
  have hs : ContDiff ℝ ∞ fun y => Evo.weylC (L := L) (N := N) D hf (wrap y) :=
    ((Complex.ofRealCLM.contDiff.comp (Evo.contDiff_field D hf)).mul contDiff_const).cexp
  have ht : IsTrial I fun x => Evo.weylC D hf x * Φ n x := (hu n).1.mul hs fun σ x =>
    congrArg (fun r : ℝ => Complex.exp (r * Complex.I)) (Evo.field_symm D f σ x)
  refine mem_formDomain_of_graph ht ⟨?_, fun i b => ?_, ?_⟩
  · filter_upwards [weyl_coe D hf (u n .value), (hu n).2.1] with x a1 a2
    change weyl D f (u n .value) x = _
    rw [a1, a2]; rfl
  · filter_upwards [weyl_coe D hf (u n (.grad i b) + (Complex.I * ((√D)⁻¹ : ℝ)) •
        Evo.mulL (pointC (isTest_partialD b hf) i) (u n .value)), (hu n).2.1, (hu n).2.2.1 i b,
      Lp.coeFn_add (u n (.grad i b)) ((Complex.I * ((√D)⁻¹ : ℝ)) •
        Evo.mulL (pointC (isTest_partialD b hf) i) (u n .value)),
      Lp.coeFn_smul (Complex.I * ((√D)⁻¹ : ℝ)) (Evo.mulL (pointC (isTest_partialD b hf) i) (u n .value)),
      Evo.mulVec_coe (pointC (isTest_partialD b hf) i).continuous (u n .value)]
      with x a1 a2 a3 a4 a5 a6
    change weyl D f _ x = _
    have hd := ((hasDerivAt_weylC D hf i b x).mul (hasDerivAt_config (hu n).1.smooth x i b)).deriv
    simp only [lineShift_zero, add_zero] at hd
    refine Eq.trans ?_ hd.symm
    rw [a1, a4, Pi.add_apply, a5, Pi.smul_apply, Evo.mulL_apply, a6, a2, a3, smul_eq_mul]
    change Complex.exp _ * _ = Complex.exp _ * _ * _ + Complex.exp _ * _
    ring
  · filter_upwards [weyl_coe D hf (u n .pot), (hu n).2.2.2] with x a1 a2
    change weyl D f (u n .pot) x = _
    rw [a1, a2]
    change Complex.exp _ * _ = _ * (Complex.exp _ * _)
    ring

/-- A vector of the form domain is determined by its value. -/
theorem form_ext {I : Interaction} {w v : GraphSpace L N} (hw : w ∈ formDomain L I N)
    (hv : v ∈ formDomain L I N) (h : w .value = v .value) : w = v := by
  have h1 := Evo.embed_injective I ⟨w - v, Submodule.sub_mem _ hw hv⟩ (by
    rw [Evo.embed_apply, PiLp.sub_apply, h, sub_self])
  exact sub_eq_zero.1 (congrArg Subtype.val h1)

theorem eq_phaseGraph {I : Interaction} (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    {w v : GraphSpace L N} (hw : w ∈ formDomain L I N) (hv : v ∈ formDomain L I N)
    (h : v .value = weyl D f (w .value)) : v = phaseGraph D hf w :=
  form_ext hv (phaseGraph_mem D hf hw) h

/-! ### Integration by parts against a periodised test -/

theorem parts_form {I : Interaction} {w₁ w₂ : GraphSpace L N} (h₁ : w₁ ∈ formDomain L I N)
    (h₂ : w₂ ∈ formDomain L I N) {u : (Fin 3 → ℝ) → ℝ} (hu : IsTest u) (i : Fin N) (b : Fin 3) :
    ⟪w₁ (.grad i b), Evo.mulL (pointC hu i) (w₂ .value)⟫_ℂ =
      -⟪w₁ .value, Evo.mulL (pointC (isTest_partialD b hu) i) (w₂ .value) +
        Evo.mulL (pointC hu i) (w₂ (.grad i b))⟫_ℂ := by
  obtain ⟨p, Φ, hp, hplim⟩ := exists_seq_of_mem h₁
  obtain ⟨q, Ψ, hq, hqlim⟩ := exists_seq_of_mem h₂
  have hP := (Evo.mulL (pointC (L := L) hu i)).continuous
  have hP' := (Evo.mulL (pointC (L := L) (isTest_partialD b hu) i)).continuous
  have l1 : Tendsto (fun n => ⟪p n (.grad i b), Evo.mulL (pointC hu i) (q n .value)⟫_ℂ) atTop
      (𝓝 ⟪w₁ (.grad i b), Evo.mulL (pointC hu i) (w₂ .value)⟫_ℂ) :=
    (tendsto_component hplim (.grad i b)).inner
      ((hP.tendsto _).comp (tendsto_component hqlim .value))
  have l2 : Tendsto (fun n => -⟪p n .value,
      Evo.mulL (pointC (isTest_partialD b hu) i) (q n .value) +
        Evo.mulL (pointC hu i) (q n (.grad i b))⟫_ℂ) atTop
      (𝓝 (-⟪w₁ .value, Evo.mulL (pointC (isTest_partialD b hu) i) (w₂ .value) +
        Evo.mulL (pointC hu i) (w₂ (.grad i b))⟫_ℂ)) :=
    ((tendsto_component hplim .value).inner
      (((hP'.tendsto _).comp (tendsto_component hqlim .value)).add
        ((hP.tendsto _).comp (tendsto_component hqlim (.grad i b))))).neg
  refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
  have hsm : ContDiff ℝ ∞ fun y => pointC (L := L) hu i (wrap y) * Ψ n (wrap y) :=
    (smooth_pointC hu i).mul (hq n).1.smooth
  have hd : ∀ x, pderiv (fun x => pointC hu i x * Ψ n x) i b x =
      pointC (isTest_partialD b hu) i x * Ψ n x + pointC hu i x * pderiv (Ψ n) i b x := fun x => by
    have h := ((hasDerivAt_pointC hu i b x).mul (hasDerivAt_config (hq n).1.smooth x i b)).deriv
    simp only [lineShift_zero, add_zero] at h
    exact h
  have key := integral_parts (Φ := Φ n) (Ψ := fun x => pointC hu i x * Ψ n x) (hp n).1.smooth hsm i b
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans (congrArg Neg.neg ?_) (key.symm.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(hp n).2.1, (hq n).2.1, (hq n).2.2.1 i b,
      Lp.coeFn_add (Evo.mulL (pointC (isTest_partialD b hu) i) (q n .value))
        (Evo.mulL (pointC hu i) (q n (.grad i b))),
      Evo.mulVec_coe (pointC (isTest_partialD b hu) i).continuous (q n .value),
      Evo.mulVec_coe (pointC hu i).continuous (q n (.grad i b))] with x a1 a2 a3 a4 a5 a6
    rw [a4, Pi.add_apply, Evo.mulL_apply, Evo.mulL_apply, a5, a6, a1, a2, a3, hd,
      RCLike.inner_apply]
    ring
  · refine integral_congr_ae ?_
    filter_upwards [(hp n).2.2.1 i b, (hq n).2.1,
      Evo.mulVec_coe (pointC hu i).continuous (q n .value)] with x a1 a2 a3
    rw [Evo.mulL_apply, a3, a1, a2, RCLike.inner_apply]
    ring

/-! ### The form of two vectors with the same phase -/

theorem formInner_conj (w v : GraphSpace L N) : conj (formInner w v) = formInner v w := by
  simp only [formInner, map_add, map_sum, inner_conj_symm]

/-- The field of `-Δ f` as a sum over the particles. -/
theorem fieldOp_negLaplace (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Ψ : H (L := L) N) :
    fieldOp D (negLaplace f) Ψ = Evo.mulL ((-((√D)⁻¹ : ℝ) : ℂ) • ∑ i, ∑ b,
      pointC (isTest_partialD b (isTest_partialD b hf)) i) Ψ := by
  rw [Evo.fieldOp_eq D (isTest_negLaplace hf)]
  congr 2
  ext x
  have h1 : ∀ v : Torus L, periodize (negLaplace f) v =
      -∑ b, periodize (partialD b (partialD b f)) v := fun v => by
    simp only [periodize]
    rw [← Summable.tsum_finsetSum fun b _ =>
      summable_periodize (isTest_partialD b (isTest_partialD b hf)) v, ← tsum_neg]
    rfl
  change (field D (negLaplace f) x : ℂ) = _
  rw [field, integral_negLaplace hf]
  simp only [h1, ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul]
  change _ = _ * ∑ i, ∑ b, (periodize (partialD b (partialD b f)) (x i) : ℂ)
  push_cast
  rw [Finset.sum_neg_distrib]
  ring

theorem count_eq (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Ψ : H (L := L) N) :
    mulVec (fun x => ((D⁻¹ * ∑ i, ∑ b, periodize (partialD b f) (x i) ^ 2 : ℝ) : ℂ)) Ψ =
      Evo.mulL (((D⁻¹ : ℝ) : ℂ) • ∑ i, ∑ b,
        pointC (isTest_partialD b hf) i * pointC (isTest_partialD b hf) i) Ψ := by
  rw [Evo.mulL_apply]
  congr 1
  funext x
  simp only [ContinuousMap.smul_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply, smul_eq_mul]
  change _ = _ * ∑ i, ∑ b, (periodize (partialD b f) (x i) : ℂ) * (periodize (partialD b f) (x i) : ℂ)
  push_cast
  simp only [sq]

theorem mulL_mul (g h : C(Config L N, ℂ)) (Ψ : H (L := L) N) :
    Evo.mulL (g * h) Ψ = Evo.mulL g (Evo.mulL h Ψ) := by
  ext1
  filter_upwards [Evo.mulVec_coe (g * h).continuous Ψ, Evo.mulVec_coe h.continuous Ψ,
    Evo.mulVec_coe g.continuous (mulVec h Ψ)] with x a1 a2 a3
  rw [Evo.mulL_apply, Evo.mulL_apply, Evo.mulL_apply, a1, a3, a2, ContinuousMap.mul_apply, mul_assoc]

/-- **The energy form of two vectors with the phase `e^{iX(f)}`.** -/
theorem formInner_phase {I : Interaction} {D : ℝ} (hD : 0 < D) {f : (Fin 3 → ℝ) → ℝ}
    (hf : IsTest f) {B q : GraphSpace L N} (hB : B ∈ formDomain L I N) (hq : q ∈ formDomain L I N) :
    formInner (phaseGraph D hf B) (phaseGraph D hf q) = formInner B q +
      Complex.I * (⟪B .value, fieldOp D (negLaplace f) (q .value)⟫_ℂ - 2 * drift D f (B .value) q) +
      ⟪B .value, mulVec (fun x => ((D⁻¹ * ∑ i, ∑ b, periodize (partialD b f) (x i) ^ 2 : ℝ) : ℂ))
        (q .value)⟫_ℂ := by
  set s : ℝ := (√D)⁻¹ with hs
  have hs2 : s ^ 2 = D⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt hD.le]
  have hterm : ∀ i b, ⟪phaseGraph D hf B (.grad i b), phaseGraph D hf q (.grad i b)⟫_ℂ =
      ⟪B (.grad i b), q (.grad i b)⟫_ℂ -
        Complex.I * s * ⟪B .value, Evo.mulL (pointC (isTest_partialD b (isTest_partialD b hf)) i)
          (q .value)⟫_ℂ -
        2 * (Complex.I * s) * ⟪B .value, Evo.mulL (pointC (isTest_partialD b hf) i)
          (q (.grad i b))⟫_ℂ +
        (D⁻¹ : ℝ) * ⟪B .value, Evo.mulL (pointC (isTest_partialD b hf) i *
          pointC (isTest_partialD b hf) i) (q .value)⟫_ℂ := fun i b => by
    change ⟪weyl D f _, weyl D f _⟫_ℂ = _
    rw [inner_weyl_weyl D hf, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right,
      parts_form hB hq (isTest_partialD b hf) i b, inner_add_right,
      Evo.inner_mulL (conj_pointC _ i), Evo.inner_mulL (conj_pointC _ i), mulL_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal, ← hs2]
    simp only [← hs]
    push_cast
    linear_combination (-(s : ℂ) ^ 2 * ⟪B .value, Evo.mulL (pointC (isTest_partialD b hf) i)
      (Evo.mulL (pointC (isTest_partialD b hf) i) (q .value))⟫_ℂ) * Complex.I_mul_I
  have hpot : ⟪phaseGraph D hf B .pot, phaseGraph D hf q .pot⟫_ℂ = ⟪B .pot, q .pot⟫_ℂ :=
    inner_weyl_weyl D hf _ _
  rw [fieldOp_negLaplace D hf, count_eq D hf, inner_mulL_sum, inner_mulL_sum, drift, formInner,
    formInner, hpot]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdr : ∀ i b, mulVec (fun x => (periodize (partialD b f) (x i) : ℂ)) (q (.grad i b)) =
      Evo.mulL (pointC (isTest_partialD b hf) i) (q (.grad i b)) := fun _ _ => rfl
  simp only [hdr, ← hs]
  push_cast
  ring

end LandauDrag.CurrentProof
