-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.CurrentIdentity

@[expose] public section

/-!
# Multipliers on the form domain

Multiplication by a function `m` acts on the graph `(Φ, ∇Φ, √W Φ)` by the product rule. The
multipliers that keep the form domain are closed under sums, products and limits in `C¹`. So
`ψ(X(g))` is such a multiplier for every density field `X(g)` and every `C¹` function `ψ`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace LandauDrag.WorkProof

open CurrentProof StaticProof

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- The component `j` of the product rule. -/
def multComp (m : C(Config L N, ℂ)) (dm : Fin N → Fin 3 → C(Config L N, ℂ)) :
    FormIndex N → GraphSpace L N →L[ℂ] H (L := L) N
  | .value => Evo.mulL m ∘L PiLp.proj 2 (fun _ : FormIndex N => H (L := L) N) .value
  | .grad i b => Evo.mulL m ∘L PiLp.proj 2 (fun _ : FormIndex N => H (L := L) N) (.grad i b) +
      Evo.mulL (dm i b) ∘L PiLp.proj 2 (fun _ : FormIndex N => H (L := L) N) .value
  | .pot => Evo.mulL m ∘L PiLp.proj 2 (fun _ : FormIndex N => H (L := L) N) .pot

/-- Multiplication by `m` with gradient `dm` on graphs. -/
def multGraph (m : C(Config L N, ℂ)) (dm : Fin N → Fin 3 → C(Config L N, ℂ)) :
    GraphSpace L N →L[ℂ] GraphSpace L N :=
  ∑ j, ((PiLp.continuousLinearEquiv 2 ℂ fun _ : FormIndex N => H (L := L) N).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : FormIndex N => H (L := L) N) j) ∘L multComp m dm j

theorem multGraph_apply (m : C(Config L N, ℂ)) (dm : Fin N → Fin 3 → C(Config L N, ℂ))
    (w : GraphSpace L N) (j : FormIndex N) : multGraph m dm w j = multComp m dm j w := by
  have h : ∀ i, (((PiLp.continuousLinearEquiv 2 ℂ fun _ : FormIndex N => H (L := L) N).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℂ (fun _ : FormIndex N => H (L := L) N) i) ∘L multComp m dm i) w j =
      (Pi.single i (multComp m dm i w) : FormIndex N → H (L := L) N) j := fun i => rfl
  have hsum : ∀ f : FormIndex N → GraphSpace L N, (∑ i, f i) j = ∑ i, f i j := fun f =>
    map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : FormIndex N => H (L := L) N) j) f Finset.univ
  rw [multGraph, _root_.sum_apply, hsum]
  simp_rw [h, Pi.single_apply]
  rw [Finset.sum_ite_eq Finset.univ j, ite_eq_left (Finset.mem_univ j)]

theorem multGraph_value (m : C(Config L N, ℂ)) (dm : Fin N → Fin 3 → C(Config L N, ℂ))
    (w : GraphSpace L N) : multGraph m dm w .value = Evo.mulL m (w .value) := multGraph_apply ..

theorem multGraph_grad (m : C(Config L N, ℂ)) (dm : Fin N → Fin 3 → C(Config L N, ℂ))
    (w : GraphSpace L N) (i : Fin N) (b : Fin 3) : multGraph m dm w (.grad i b) =
      Evo.mulL m (w (.grad i b)) + Evo.mulL (dm i b) (w .value) := multGraph_apply ..

theorem multGraph_pot (m : C(Config L N, ℂ)) (dm : Fin N → Fin 3 → C(Config L N, ℂ))
    (w : GraphSpace L N) : multGraph m dm w .pot = Evo.mulL m (w .pot) := multGraph_apply ..

/-- Multiplication depends continuously on the function and its gradient. -/
theorem continuous_multGraph {X : Type*} [TopologicalSpace X] {m : X → C(Config L N, ℂ)}
    {dm : X → Fin N → Fin 3 → C(Config L N, ℂ)} (hm : Continuous m)
    (hdm : ∀ i b, Continuous fun x => dm x i b) : Continuous fun x => multGraph (m x) (dm x) := by
  have h1 : Continuous fun x => Evo.mulL (m x) := Evo.continuous_mulL.comp hm
  have h2 : ∀ i b, Continuous fun x => Evo.mulL (dm x i b) := fun i b =>
    Evo.continuous_mulL.comp (hdm i b)
  refine continuous_finsetSum _ fun j _ => continuous_const.clm_comp ?_
  cases j with
  | value => exact h1.clm_comp continuous_const
  | grad i b => exact (h1.clm_comp continuous_const).add ((h2 i b).clm_comp continuous_const)
  | pot => exact h1.clm_comp continuous_const

/-- The multiplier keeps the form domain. -/
def Keeps (I : Interaction) (m : C(Config L N, ℂ)) (dm : Fin N → Fin 3 → C(Config L N, ℂ)) : Prop :=
  ∀ w ∈ formDomain L I N, multGraph m dm w ∈ formDomain L I N

variable {I : Interaction} {m m' : C(Config L N, ℂ)} {dm dm' : Fin N → Fin 3 → C(Config L N, ℂ)}

theorem mulL_add_left (g h : C(Config L N, ℂ)) (Φ : H (L := L) N) :
    Evo.mulL (g + h) Φ = Evo.mulL g Φ + Evo.mulL h Φ :=
  congrArg (fun A : H (L := L) N →L[ℂ] H (L := L) N => A Φ) (mulLin.map_add g h)

theorem mulL_smul_left (r : ℂ) (g : C(Config L N, ℂ)) (Φ : H (L := L) N) :
    Evo.mulL (r • g) Φ = r • Evo.mulL g Φ :=
  congrArg (fun A : H (L := L) N →L[ℂ] H (L := L) N => A Φ) (mulLin.map_smul r g)

theorem mulL_one (Φ : H (L := L) N) : Evo.mulL (1 : C(Config L N, ℂ)) Φ = Φ := by
  ext1
  filter_upwards [Evo.mulVec_coe (1 : C(Config L N, ℂ)).continuous Φ] with x hx
  rw [Evo.mulL_apply, hx, ContinuousMap.one_apply, one_mul]

theorem graph_ext {w v : GraphSpace L N} (h1 : w .value = v .value)
    (h2 : ∀ i b, w (.grad i b) = v (.grad i b)) (h3 : w .pot = v .pot) : w = v := by
  refine PiLp.ext fun j => ?_
  cases j with
  | value => exact h1
  | grad i b => exact h2 i b
  | pot => exact h3

theorem Keeps.add (h : Keeps I m dm) (h' : Keeps I m' dm') :
    Keeps I (m + m') fun i b => dm i b + dm' i b := fun w hw => by
  have he : multGraph (m + m') (fun i b => dm i b + dm' i b) w =
      multGraph m dm w + multGraph m' dm' w := by
    refine graph_ext ?_ (fun i b => ?_) ?_
    · rw [PiLp.add_apply]; simp only [multGraph_value, mulL_add_left]
    · rw [PiLp.add_apply]; simp only [multGraph_grad, mulL_add_left]; abel
    · rw [PiLp.add_apply]; simp only [multGraph_pot, mulL_add_left]
  rw [he]
  exact Submodule.add_mem _ (h w hw) (h' w hw)

theorem Keeps.smul (r : ℂ) (h : Keeps I m dm) : Keeps I (r • m) fun i b => r • dm i b := fun w hw => by
  have he : multGraph (r • m) (fun i b => r • dm i b) w = r • multGraph m dm w := by
    refine graph_ext ?_ (fun i b => ?_) ?_
    · rw [PiLp.smul_apply]; simp only [multGraph_value, mulL_smul_left]
    · rw [PiLp.smul_apply]; simp only [multGraph_grad, mulL_smul_left, smul_add]
    · rw [PiLp.smul_apply]; simp only [multGraph_pot, mulL_smul_left]
  rw [he]
  exact Submodule.smul_mem _ _ (h w hw)

theorem keeps_one : Keeps (L := L) (N := N) I 1 fun _ _ => 0 := fun w hw => by
  have he : multGraph (1 : C(Config L N, ℂ)) (fun _ _ => 0) w = w := by
    refine graph_ext ?_ (fun i b => ?_) ?_
    · rw [multGraph_value, mulL_one]
    · rw [multGraph_grad, mulL_one, ← zero_smul ℂ (0 : C(Config L N, ℂ)), mulL_smul_left, zero_smul,
        add_zero]
    · rw [multGraph_pot, mulL_one]
  rw [he]; exact hw

theorem Keeps.mul (h : Keeps I m dm) (h' : Keeps I m' dm') :
    Keeps I (m * m') fun i b => m * dm' i b + dm i b * m' := fun w hw => by
  have he : multGraph (m * m') (fun i b => m * dm' i b + dm i b * m') w =
      multGraph m dm (multGraph m' dm' w) := by
    refine graph_ext ?_ (fun i b => ?_) ?_
    · simp only [multGraph_value, mulL_mul]
    · simp only [multGraph_grad, multGraph_value, mulL_mul, mulL_add_left, map_add]; abel
    · simp only [multGraph_pot, mulL_mul]
  rw [he]
  exact h _ (h' w hw)

theorem Keeps.congr (h : Keeps I m dm) (h1 : m = m') (h2 : ∀ i b, dm i b = dm' i b) :
    Keeps I m' dm' := by
  obtain rfl : dm = dm' := funext fun i => funext fun b => h2 i b
  rwa [← h1]

/-- Limits in `C¹` keep the form domain. -/
theorem keeps_of_tendsto {u : ℕ → C(Config L N, ℂ)} {du : ℕ → Fin N → Fin 3 → C(Config L N, ℂ)}
    (hu : ∀ n, Keeps I (u n) (du n)) (h : Tendsto u atTop (𝓝 m))
    (h' : ∀ i b, Tendsto (fun n => du n i b) atTop (𝓝 (dm i b))) : Keeps I m dm := fun w hw => by
  have hc : Continuous fun p : C(Config L N, ℂ) × (Fin N → Fin 3 → C(Config L N, ℂ)) =>
      multGraph p.1 p.2 :=
    continuous_multGraph continuous_fst fun i b =>
      (continuous_apply b).comp ((continuous_apply i).comp continuous_snd)
  have h1 : Tendsto (fun n => (u n, du n)) atTop (𝓝 (m, dm)) :=
    h.prodMk_nhds (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun b => h' i b)
  have h3 : Continuous fun p : C(Config L N, ℂ) × (Fin N → Fin 3 → C(Config L N, ℂ)) =>
      multGraph p.1 p.2 w := hc.clm_apply continuous_const
  have h2 := (h3.tendsto (m, dm)).comp h1
  exact (isClosed_formDomain I).mem_of_tendsto h2 (Eventually.of_forall fun n => hu n w hw)

/-! ### Smooth symmetric functions -/

/-- Multiplication by a smooth symmetric function keeps the form domain. -/
theorem keeps_of_smooth (hs : ContDiff ℝ ∞ fun y => m (wrap y))
    (hσ : ∀ (σ : Equiv.Perm (Fin N)) (x : Config L N), m (fun i => x (σ i)) = m x)
    (hd : ∀ i b x, HasDerivAt (fun t : ℝ => m (x + lineShift L i b t)) (dm i b x) 0) :
    Keeps I m dm := fun w hw => by
  obtain ⟨u, Φ, hu, hlim⟩ := exists_seq_of_mem hw
  refine (isClosed_formDomain I).mem_of_tendsto (((multGraph m dm).continuous.tendsto _).comp hlim)
    (Eventually.of_forall fun n => ?_)
  have ht : IsTrial I fun x => m x * Φ n x := (hu n).1.mul hs hσ
  refine mem_formDomain_of_graph ht ⟨?_, fun i b => ?_, ?_⟩
  · filter_upwards [Evo.mulVec_coe m.continuous (u n .value), (hu n).2.1] with x a1 a2
    rw [Function.comp_apply, multGraph_value, Evo.mulL_apply, a1, a2]
  · filter_upwards [Evo.mulVec_coe m.continuous (u n (.grad i b)),
      Evo.mulVec_coe (dm i b).continuous (u n .value), (hu n).2.1, (hu n).2.2.1 i b,
      Lp.coeFn_add (Evo.mulL m (u n (.grad i b))) (Evo.mulL (dm i b) (u n .value))]
      with x a1 a2 a3 a4 a5
    have hdx := ((hd i b x).mul (hasDerivAt_config (hu n).1.smooth x i b)).deriv
    simp only [lineShift_zero, add_zero] at hdx
    refine Eq.trans ?_ hdx.symm
    rw [Function.comp_apply, multGraph_grad, a5, Pi.add_apply, Evo.mulL_apply, Evo.mulL_apply, a1, a2,
      a3, a4]
    ring
  · filter_upwards [Evo.mulVec_coe m.continuous (u n .pot), (hu n).2.2.2] with x a1 a2
    rw [Function.comp_apply, multGraph_pot, Evo.mulL_apply, a1, a2]
    ring

/-- The gradient of the density field. -/
def dfield (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (i : Fin N) (b : Fin 3) :
    C(Config L N, ℂ) := (((√D)⁻¹ : ℝ) : ℂ) • pointC (isTest_partialD b hg) i

theorem dfield_apply (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (i : Fin N) (b : Fin 3)
    (x : Config L N) :
    dfield D hg i b x = (((√D)⁻¹ * periodize (partialD b g) (x i) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul]; rfl

theorem keeps_field (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    Keeps (L := L) (N := N) I (Evo.fieldC D hg) (dfield D hg) := by
  refine keeps_of_smooth (Complex.ofRealCLM.contDiff.comp (Evo.contDiff_field D hg))
    (fun σ x => congrArg (fun r : ℝ => (r : ℂ)) (Evo.field_symm D g σ x)) fun i b x => ?_
  rw [dfield_apply]
  exact (hasDerivAt_field D hg x i b).ofReal_comp

/-! ### Functions of one density field -/

/-- The function `ψ(X(g))`. -/
def funC (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    C(Config L N, ℂ) :=
  ⟨fun x => (ψ (field D g x) : ℂ), Complex.continuous_ofReal.comp
    (hψ.comp (Evo.continuous_field D hg))⟩

theorem funC_apply (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (x : Config L N) : funC D hg hψ x = (ψ (field D g x) : ℂ) := rfl

/-- Polynomials of a density field. -/
theorem keeps_poly (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (p : Polynomial ℝ) :
    Keeps (L := L) (N := N) I (funC D hg p.continuous)
      fun i b => funC D hg p.derivative.continuous * dfield D hg i b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr ?_ fun i b => ?_
    · ext x; simp [funC_apply]
    · ext x; simp [funC_apply, add_mul]
  | monomial n r =>
    have hpow : ∀ n : ℕ, Keeps (L := L) (N := N) I (Evo.fieldC D hg ^ n) fun i b =>
        ((n : ℂ) • Evo.fieldC D hg ^ (n - 1)) * dfield D hg i b := by
      intro n
      induction n with
      | zero => exact keeps_one.congr (pow_zero _).symm fun i b => by simp
      | succ n ih =>
        refine (ih.mul (keeps_field D hg)).congr (pow_succ _ _).symm fun i b => ?_
        ext x
        simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
          ContinuousMap.smul_apply, smul_eq_mul, Nat.add_sub_cancel]
        rcases n with _ | n
        · simp
        · rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
    refine ((hpow n).smul (r : ℂ)).congr ?_ fun i b => ?_
    · ext x
      simp only [ContinuousMap.smul_apply, ContinuousMap.pow_apply, funC_apply,
        Polynomial.eval_monomial, smul_eq_mul]
      push_cast; rfl
    · ext x
      simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
        funC_apply, Polynomial.derivative_monomial, Polynomial.eval_monomial, smul_eq_mul]
      push_cast
      change (r : ℂ) * ((n : ℂ) * (field D g x : ℂ) ^ (n - 1) * _) = _
      ring

/-- A polynomial with a given derivative and a given value at the origin. -/
theorem exists_primitive (p : Polynomial ℝ) (r : ℝ) :
    ∃ q : Polynomial ℝ, q.derivative = p ∧ q.eval 0 = r := by
  have h : ∃ q : Polynomial ℝ, q.derivative = p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, Polynomial.derivative_add⟩
    | monomial n s =>
      refine ⟨Polynomial.monomial (n + 1) (s / (n + 1)), ?_⟩
      rw [Polynomial.derivative_monomial, Nat.add_sub_cancel]
      congr 1
      push_cast
      field_simp
  obtain ⟨q, hq⟩ := h
  refine ⟨q + Polynomial.C (r - q.eval 0), ?_, ?_⟩
  · rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, hq]
  · simp

/-- **The product rule for `C¹` functions of a density field.** -/
theorem keeps_fun (D : ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) {ψ ψ' : ℝ → ℝ}
    (hd : ∀ r, HasDerivAt ψ (ψ' r) r) (hψ : Continuous ψ) (hψ' : Continuous ψ') :
    Keeps (L := L) (N := N) I (funC D hg hψ) fun i b => funC D hg hψ' * dfield D hg i b := by
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Evo.continuous_field (L := L) (N := N) D hg).continuousOn
  set M : ℝ := max M₀ 0 + 1 with hM
  have hM0 : 0 < M := by positivity
  have hfield : ∀ x : Config L N, field D g x ∈ Set.Icc (-M) M := fun x => by
    have h1 := hM₀ x trivial
    rw [Real.norm_eq_abs] at h1
    exact abs_le.1 (h1.trans ((le_max_left _ _).trans (by linarith)))
  have happ : ∀ n : ℕ, ∃ q : Polynomial ℝ,
      (∀ r ∈ Set.Icc (-M) M, |q.derivative.eval r - ψ' r| ≤ 1 / (n + 1)) ∧
      ∀ r ∈ Set.Icc (-M) M, |q.eval r - ψ r| ≤ 1 / (n + 1) * M := by
    intro n
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M ψ' hψ'.continuousOn
      (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨q, rfl, hq0⟩ := exists_primitive p (ψ 0)
    refine ⟨q, fun r hr => (hp r hr).le, fun r hr => ?_⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (-M) M := ⟨by linarith, hM0.le⟩
    have h1 := (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => q.eval r - ψ r) (f' := fun r => q.derivative.eval r - ψ' r)
      (C := 1 / ((n : ℝ) + 1))
      (fun s _ => ((q.hasDerivAt s).sub (hd s)).hasDerivWithinAt)
      (fun s hs => (hp s hs).le) h0 hr
    simp only [hq0, sub_self, sub_zero, Real.norm_eq_abs] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (abs_le.2 hr) (by positivity))
  choose q hq hq' using happ
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n => funC (L := L) (N := N) D hg (q n).continuous) atTop
      (𝓝 (funC D hg hψ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim' : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * M) atTop (𝓝 0) := by
      have := hlim.mul_const M
      rwa [zero_mul] at this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim'
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    rw [ContinuousMap.sub_apply, funC_apply, funC_apply, ← Complex.ofReal_sub, Complex.norm_real]
    exact hq' n _ (hfield x)
  have h2 : Tendsto (fun n => funC (L := L) (N := N) D hg (q n).derivative.continuous) atTop
      (𝓝 (funC D hg hψ')) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    rw [ContinuousMap.sub_apply, funC_apply, funC_apply, ← Complex.ofReal_sub, Complex.norm_real]
    exact hq n _ (hfield x)
  exact keeps_of_tendsto (fun n => keeps_poly D hg (q n)) h1 fun i b => h2.mul_const _

/-! ### The operator on the form domain -/

/-- The multiplier as an operator on the form domain. -/
def onForm (I : Interaction) (m : C(Config L N, ℂ)) (dm : Fin N → Fin 3 → C(Config L N, ℂ)) :
    formDomain L I N →L[ℂ] formDomain L I N :=
  (formDomain L I N).orthogonalProjectionOnto ∘L multGraph m dm ∘L (formDomain L I N).subtypeL

theorem onForm_coe (h : Keeps I m dm) (v : formDomain L I N) :
    (onForm I m dm v : GraphSpace L N) = multGraph m dm v :=
  congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := formDomain L I N)
      ⟨multGraph m dm v, h v v.2⟩)

theorem embed_onForm (h : Keeps I m dm) (v : formDomain L I N) :
    embed L I N (onForm I m dm v) = Evo.mulL m (embed L I N v) := by
  rw [Evo.embed_apply, onForm_coe h, multGraph_value, Evo.embed_apply]

theorem continuous_onForm {X : Type*} [TopologicalSpace X] {m : X → C(Config L N, ℂ)}
    {dm : X → Fin N → Fin 3 → C(Config L N, ℂ)} (hm : Continuous m)
    (hdm : ∀ i b, Continuous fun x => dm x i b) : Continuous fun x => onForm I (m x) (dm x) :=
  continuous_const.clm_comp ((continuous_multGraph hm hdm).clm_comp continuous_const)

/-- The imaginary part of the energy form of `m v` against `v` for a real multiplier. -/
theorem im_inner_onForm (h : Keeps I m dm) (hm : ∀ x, conj (m x) = m x) (v : formDomain L I N) :
    (⟪onForm I m dm v, v⟫_ℂ).im =
      ∑ i, ∑ b, (⟪Evo.mulL (dm i b) ((v : GraphSpace L N) .value),
        (v : GraphSpace L N) (.grad i b)⟫_ℂ).im := by
  have hreal : ∀ Φ : H (L := L) N, (⟪Evo.mulL m Φ, Φ⟫_ℂ).im = 0 := fun Φ => by
    refine Complex.conj_eq_iff_im.1 ?_
    rw [inner_conj_symm, Evo.inner_mulL hm]
  rw [Submodule.coe_inner, onForm_coe h, Evo.inner_graph, formInner, multGraph_value, multGraph_pot]
  simp only [multGraph_grad, inner_add_left, Complex.add_im, Complex.im_sum, hreal, zero_add,
    add_zero]

end LandauDrag.WorkProof
