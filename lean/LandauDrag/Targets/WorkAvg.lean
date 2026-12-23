-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.WorkIdentity

@[expose] public section

/-!
# Bounds on the driven state at fixed volume

Means of real functions of the configuration. The gradient of a field is controlled by a local
count `A = D⁻¹ ∑_j w(x_j)`. Gronwall's inequality bounds the energy and the mean of `A`, and then
the absolute mean and the tail of every field with a controlled gradient.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.WorkProof

open CurrentProof StaticProof

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-! ### Means -/

/-- The mean of a real function of the configuration. -/
def avg (q : Config L N → ℝ) (Φ : H (L := L) N) : ℝ :=
  ∫ x, q x * ‖Φ x‖ ^ 2 ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus L))

variable {q q' : Config L N → ℝ}

theorem integrable_avg (hq : Continuous q) (Φ : H (L := L) N) :
    Integrable (fun x => q x * ‖Φ x‖ ^ 2)
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  exact (integrable_sq Φ).bdd_mul (c := M) hq.aestronglyMeasurable
    (Eventually.of_forall fun x => hM x trivial)

theorem avg_mono (hq : Continuous q) (hq' : Continuous q') (h : ∀ x, q x ≤ q' x)
    (Φ : H (L := L) N) : avg q Φ ≤ avg q' Φ :=
  integral_mono (integrable_avg hq Φ) (integrable_avg hq' Φ) fun x =>
    mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)

theorem avg_const (r : ℝ) (Φ : H (L := L) N) : avg (fun _ => r) Φ = r * ‖Φ‖ ^ 2 := by
  rw [avg, integral_const_mul, ← norm_sq_eq]

theorem avg_add (hq : Continuous q) (hq' : Continuous q') (Φ : H (L := L) N) :
    avg (fun x => q x + q' x) Φ = avg q Φ + avg q' Φ := by
  rw [avg, avg, avg, ← integral_add (integrable_avg hq Φ) (integrable_avg hq' Φ)]
  simp only [add_mul]

theorem avg_mul (r : ℝ) (q : Config L N → ℝ) (Φ : H (L := L) N) :
    avg (fun x => r * q x) Φ = r * avg q Φ := by
  rw [avg, avg, ← integral_const_mul]
  simp only [mul_assoc]

theorem avg_nonneg (h : ∀ x, 0 ≤ q x) (Φ : H (L := L) N) : 0 ≤ avg q Φ :=
  integral_nonneg fun x => mul_nonneg (h x) (sq_nonneg _)

theorem abs_avg_le (q : Config L N → ℝ) (Φ : H (L := L) N) : |avg q Φ| ≤ avg (fun x => |q x|) Φ := by
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [abs_mul, abs_of_nonneg (sq_nonneg ‖Φ x‖)]

theorem inner_real_eq (hq : Continuous q) (Φ : H (L := L) N) :
    ⟪Φ, mulVec (fun x => (q x : ℂ)) Φ⟫_ℂ = (avg q Φ : ℂ) := by
  rw [L2.inner_def, avg, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [Evo.mulVec_coe (Complex.continuous_ofReal.comp hq) Φ] with x hx
  have hx' : mulVec (fun x => (q x : ℂ)) Φ x = (q x : ℂ) * Φ x := hx
  rw [hx', ← smul_eq_mul (a := (q x : ℂ)), inner_smul_right, ← ofReal_norm_sq, ← Complex.ofReal_mul]

theorem norm_sq_avg (hq : Continuous q) (Φ : H (L := L) N) :
    ‖mulVec (fun x => (q x : ℂ)) Φ‖ ^ 2 = avg (fun x => q x ^ 2) Φ := mean_real_sq hq Φ

theorem continuousOn_avg (hq : Continuous q) {F : ℝ → H (L := L) N} {s : Set ℝ}
    (hF : ContinuousOn F s) : ContinuousOn (fun t => avg q (F t)) s := by
  have h1 : ∀ t, avg q (F t) = (⟪F t, Evo.mulL ⟨fun x => (q x : ℂ),
      Complex.continuous_ofReal.comp hq⟩ (F t)⟫_ℂ).re := fun t => by
    rw [Evo.mulL_apply]
    exact (congrArg Complex.re (inner_real_eq hq (F t))).symm
  simp_rw [h1]
  exact Complex.continuous_re.comp_continuousOn
    (hF.inner ((Evo.mulL _).continuous.comp_continuousOn hF))

/-! ### The local count -/

/-- The local count `D⁻¹ ∑_j w(x_j)`. -/
def countA (w : (Fin 3 → ℝ) → ℝ) (D : ℝ) (x : Config L N) : ℝ := D⁻¹ * ∑ i, periodize w (x i)

theorem continuous_countA {w : (Fin 3 → ℝ) → ℝ} (hw : IsTest w) (D : ℝ) :
    Continuous (countA w D : Config L N → ℝ) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (Evo.continuous_periodize' hw).comp (continuous_apply i))

theorem countA_nonneg {w : (Fin 3 → ℝ) → ℝ} (hw : ∀ v, 0 ≤ w v) {D : ℝ} (hD : 0 < D)
    (x : Config L N) : 0 ≤ countA w D x :=
  mul_nonneg (inv_nonneg.2 hD.le) (Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => hw _)

theorem countA_eq (w : (Fin 3 → ℝ) → ℝ) {D : ℝ} (hD : 0 < D) (x : Config L N) :
    countA w D x = (√D)⁻¹ * field D w x + ∫ v, w v := by
  have h1 : (√D)⁻¹ * (√D)⁻¹ = D⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hD.le]
  rw [countA, field, ← mul_assoc, h1]
  field_simp
  ring

/-- Tests with support in a fixed ball whose gradient is controlled by the weight `w`. -/
structure InClass (w : (Fin 3 → ℝ) → ℝ) (R c : ℝ) (g : (Fin 3 → ℝ) → ℝ) : Prop where
  test : IsTest g
  supp : ∀ v, R < eucl v → g v = 0
  grad : ∀ b v, partialD b g v ^ 2 ≤ c * w v

theorem partialD_support {g : (Fin 3 → ℝ) → ℝ} {R : ℝ} (h : ∀ v, R < eucl v → g v = 0) (b : Fin 3)
    {v : Fin 3 → ℝ} (hv : R < eucl v) : partialD b g v = 0 := by
  have h1 : g =ᶠ[𝓝 v] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const Drag.continuous_eucl).mem_nhds hv] with u hu
    exact h u hu
  rw [partialD, h1.fderiv_eq, fderiv_const_apply]
  rfl

/-- The gradient of a periodised test in the class. -/
theorem InClass.periodize_grad {w g : (Fin 3 → ℝ) → ℝ} {R c : ℝ} (h : InClass w R c g)
    (hw : IsTest w) (hL : 2 * R < L) (b : Fin 3) (y : Torus L) :
    periodize (partialD b g) y ^ 2 ≤ c * periodize w y := by
  have h1 := isTest_partialD b h.test
  have h2 : IsTest fun v => partialD b g v ^ 2 :=
    ⟨h1.1.pow 2, h1.2.comp_left (g := fun s : ℝ => s ^ 2) (by simp)⟩
  rw [periodize_sq (fun v hv => partialD_support h.supp b hv) hL y, periodize, periodize,
    ← tsum_mul_left]
  exact (summable_periodize h2 y).tsum_le_tsum (fun z => h.grad b _)
    ((summable_periodize hw y).mul_left c)

/-- The mean of the squared gradient of `ψ(X(g))`. -/
theorem InClass.gradMean_le {w g : (Fin 3 → ℝ) → ℝ} {R c D : ℝ} (h : InClass w R c g)
    (hw : IsTest w) (hL : 2 * R < L) (hD : 0 < D) {ψ' : ℝ → ℝ} (hψ' : Continuous ψ')
    (Φ : H (L := L) N) :
    gradMean (fun i b => funC D h.test hψ' * dfield D h.test i b) Φ ≤
      3 * c * avg (fun x => ψ' (field D g x) ^ 2 * countA w D x) Φ := by
  have hX := Evo.continuous_field (L := L) (N := N) D h.test
  have hs : (√D)⁻¹ ^ 2 = D⁻¹ := by rw [inv_pow, Real.sq_sqrt hD.le]
  have hc : ∀ (i : Fin N) (b : Fin 3), Continuous fun x : Config L N =>
      ψ' (field D g x) * ((√D)⁻¹ * periodize (partialD b g) (x i)) := fun i b =>
    (hψ'.comp hX).mul (continuous_const.mul
      ((Evo.continuous_periodize' (isTest_partialD b h.test)).comp (continuous_apply i)))
  have hw' : ∀ i : Fin N, Continuous fun x : Config L N => periodize w (x i) := fun i =>
    (Evo.continuous_periodize' hw).comp (continuous_apply i)
  have k1 : ∀ (i : Fin N) (b : Fin 3), Continuous fun x : Config L N =>
      (ψ' (field D g x) * ((√D)⁻¹ * periodize (partialD b g) (x i))) ^ 2 := fun i b => (hc i b).pow 2
  have k2 : ∀ i : Fin N, Continuous fun x : Config L N =>
      ψ' (field D g x) ^ 2 * (D⁻¹ * periodize w (x i)) := fun i =>
    ((hψ'.comp hX).pow 2).mul (continuous_const.mul (hw' i))
  have k3 : ∀ i : Fin N, Continuous fun x : Config L N =>
      c * (ψ' (field D g x) ^ 2 * (D⁻¹ * periodize w (x i))) := fun i => continuous_const.mul (k2 i)
  have h1 : ∀ i b, ‖Evo.mulL (funC D h.test hψ' * dfield D h.test i b) Φ‖ ^ 2 ≤
      avg (fun x => c * (ψ' (field D g x) ^ 2 * (D⁻¹ * periodize w (x i)))) Φ := fun i b => by
    have h2 : Evo.mulL (funC D h.test hψ' * dfield D h.test i b) Φ = mulVec (fun x =>
        ((ψ' (field D g x) * ((√D)⁻¹ * periodize (partialD b g) (x i)) : ℝ) : ℂ)) Φ := by
      rw [Evo.mulL_apply]
      congr 1
      funext x
      rw [ContinuousMap.mul_apply, funC_apply, dfield_apply, ← Complex.ofReal_mul]
    rw [h2, norm_sq_avg (hc i b)]
    refine avg_mono (k1 i b) (k3 i) (fun x => ?_) Φ
    rw [mul_pow, mul_pow, hs]
    have h3 := h.periodize_grad hw hL b (x i)
    have h4 : 0 ≤ ψ' (field D g x) ^ 2 * D⁻¹ := by positivity
    calc _ = ψ' (field D g x) ^ 2 * D⁻¹ * periodize (partialD b g) (x i) ^ 2 := by ring
      _ ≤ ψ' (field D g x) ^ 2 * D⁻¹ * (c * periodize w (x i)) := mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by ring
  have h5 : avg (fun x => ψ' (field D g x) ^ 2 * countA w D x) Φ =
      ∑ i, avg (fun x => ψ' (field D g x) ^ 2 * (D⁻¹ * periodize w (x i))) Φ := by
    simp only [avg]
    rw [← integral_finsetSum _ fun i _ => integrable_avg (k2 i) Φ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [countA, Finset.mul_sum, Finset.sum_mul]
  rw [gradMean, h5, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun b _ => h1 i b).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, avg_mul, nsmul_eq_mul]
  push_cast
  ring

/-! ### Gronwall's inequality -/

theorem gronwall_integral {u : ℝ → ℝ} {α β T : ℝ} (hu : ContinuousOn u (Set.Icc 0 T)) (hβ : 0 ≤ β)
    (h : ∀ t ∈ Set.Icc 0 T, u t ≤ α + β * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Set.Icc 0 T, u t ≤ α * Real.exp (β * t) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  set U : ℝ → ℝ := fun t => (α + β * ∫ s in (0 : ℝ)..t, u s) * Real.exp (-(β * t)) with hU
  have hprim : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, u s) (Set.Icc 0 T) := by
    have h2 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
      (μ := volume) (f := u) (by rw [Set.uIcc_of_le hT]; exact hu.integrableOn_compact isCompact_Icc)
    rwa [Set.uIcc_of_le hT] at h2
  have hcont : ContinuousOn U (Set.Icc 0 T) :=
    (continuousOn_const.add (continuousOn_const.mul hprim)).mul (Continuous.continuousOn (by fun_prop))
  have hd : ∀ s ∈ Set.Ioo 0 T, HasDerivAt U
      (β * (u s - (α + β * ∫ r in (0 : ℝ)..s, u r)) * Real.exp (-(β * s))) s := fun s hs => by
    have h1 : HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, u r) (u s) s := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hu.continuousAt (Icc_mem_nhds hs.1 hs.2))
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hs.1.le]
        exact hu.mono (Set.Icc_subset_Icc le_rfl hs.2.le)
      · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hu.mono Set.Ioo_subset_Icc_self) s hs
    have h2 : HasDerivAt (fun t => Real.exp (-(β * t))) (Real.exp (-(β * s)) * (-(β * 1))) s :=
      (((hasDerivAt_id s).const_mul β).neg).exp
    refine (((h1.const_mul β).const_add α).mul h2).congr_deriv ?_
    ring
  have hanti : AntitoneOn U (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Icc] at hs
      exact (hd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hd s hs).deriv]
      have h1 := h s (Set.Ioo_subset_Icc_self hs)
      have h2 : β * (u s - (α + β * ∫ r in (0 : ℝ)..s, u r)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg h2 (Real.exp_pos _).le
  have h3 := hanti ⟨le_rfl, hT⟩ ht ht.1
  have h4 : U 0 = α := by simp [hU]
  rw [h4] at h3
  have h5 : α + β * ∫ s in (0 : ℝ)..t, u s ≤ α * Real.exp (β * t) := by
    have h6 : U t * Real.exp (β * t) = α + β * ∫ s in (0 : ℝ)..t, u s := by
      rw [hU]
      simp only
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [← h6]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  exact (h t ht).trans h5

/-! ### The driven state -/

section Driven

variable {I : Interaction} {f : ℝ → (Fin 3 → ℝ) → ℝ} {D T : ℝ} {Ω : H (L := L) N}
  {F : ℝ → H (L := L) N}

theorem driven_zero (hΩ : IsGround I Ω) (hF : IsDriven I D f T Ω F) (hT : 0 ≤ T) : F 0 = Ω := by
  rw [hF.2 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same, smul_zero, sub_zero, evolve_ground hΩ]

theorem sqrt_mul_sqrt_le {a b κ G : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hG : G ≤ κ ^ 2 * b) :
    2 * (√a * √G) ≤ κ * (a + b) := by
  have h1 : √G ≤ κ * √b := by
    refine (Real.sqrt_le_sqrt hG).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ]
  have h2 : 2 * (√a * √b) ≤ a + b := by
    nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha, Real.sq_sqrt hb]
  calc 2 * (√a * √G) ≤ 2 * (√a * (κ * √b)) := by gcongr
    _ = κ * (2 * (√a * √b)) := by ring
    _ ≤ κ * (a + b) := mul_le_mul_of_nonneg_left h2 hκ

theorem continuousOn_gradMean (dm : Fin N → Fin 3 → C(Config L N, ℂ)) {s : Set ℝ}
    (hF : ContinuousOn F s) : ContinuousOn (fun t => gradMean dm (F t)) s :=
  continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun b _ =>
    (((Evo.mulL (dm i b)).continuous.comp_continuousOn hF).norm).pow 2

/-- **The Gronwall bound** for the energy and the local count. -/
theorem growth_bound (hI : I.Regular L N) (hc : IsCompactOperator (LandauDrag.resolvent L I N))
    (hD : 1 ≤ D) (hN : D = N / L ^ 3) (hf : IsDrive f) (hΩ : IsGround I Ω)
    (hF : IsDriven I D f T Ω F) (hT : 0 ≤ T) {w : (Fin 3 → ℝ) → ℝ} {R c : ℝ} (hc0 : 0 ≤ c)
    (hw : InClass w R c w) (hw0 : ∀ v, 0 ≤ w v) (hfc : ∀ t ∈ Set.Icc 0 T, InClass w R c (f t))
    (hL : 2 * R < L) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ q, q.1 ∂jointLaw I (F t) + avg (countA w D) (F t) ≤
      (∫ v, w v) * Real.exp (2 * √(3 * c) * T) := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  set κ : ℝ := √(3 * c) with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ2 : κ ^ 2 = 3 * c := Real.sq_sqrt (by positivity)
  obtain ⟨e, G, hec, hGc, he, hG, hgrow⟩ := energy_growth hc hf hΩ hF hT
  set a : ℝ → ℝ := fun t => avg (countA w D) (F t) with ha
  have hac : ContinuousOn a (Set.Icc 0 T) := continuousOn_avg (continuous_countA hw.test D) hF.1
  have ha0 : ∀ t, 0 ≤ a t := fun t => avg_nonneg (countA_nonneg hw0 hD0) _
  have huc : ContinuousOn (fun t => e t + a t) (Set.Icc 0 T) := hec.continuousOn.add hac
  have hone : ∀ (g : (Fin 3 → ℝ) → ℝ) (hg : InClass w R c g) (Φ : H (L := L) N),
      gradMean (fun i b => funC D hg.test (ψ := fun _ => 1) continuous_const *
        dfield D hg.test i b) Φ ≤ κ ^ 2 * avg (countA w D) Φ := fun g hg Φ => by
    have h1 := hg.gradMean_le hw.test hL hD0 (ψ' := fun _ => 1) continuous_const Φ
    simpa only [one_pow, one_mul, ← hκ2] using h1
  have hint : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable (fun s => κ * (e s + a s)) volume 0 t := by
    intro t ht
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.1]
    exact (continuousOn_const.mul huc).mono (Set.Icc_subset_Icc le_rfl ht.2)
  -- the energy
  have h1 : ∀ t ∈ Set.Icc 0 T, e t ≤ κ * ∫ s in (0 : ℝ)..t, (e s + a s) := by
    intro t ht
    refine (hgrow t ht).trans ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1
      ((continuous_const.mul (hec.sqrt.mul hGc.sqrt)).intervalIntegrable _ _) (hint t ht) fun s hs => ?_
    have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    refine sqrt_mul_sqrt_le (he s hs').1 (ha0 s) hκ0 ?_
    rw [hG s hs']
    have h2 := hone _ (hfc s hs') (F s)
    have h3 : (fun i b => funC (L := L) (N := N) D (hfc s hs').test (ψ := fun _ => 1)
        continuous_const * dfield D (hfc s hs').test i b) = dfield D (hf.isTest hs') := by
      funext i b; ext x; simp [funC_apply]
    rwa [h3] at h2
  -- the local count
  have h2 : ∀ t ∈ Set.Icc 0 T, a t ≤ (∫ v, w v) + κ * ∫ s in (0 : ℝ)..t, (e s + a s) := by
    intro t ht
    have hid : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r) ((fun _ => 1) r) r := fun r => hasDerivAt_id r
    have h3 := flux_bound_fun hc hf hΩ hF hw.test hid continuous_id continuous_const le_rfl ht.1 ht.2
    have hX := Evo.continuous_field (L := L) (N := N) D hw.test
    have h4 : ∀ Φ : H (L := L) N, (⟪Φ, Evo.mulL (funC D hw.test (ψ := fun r => r) continuous_id) Φ⟫_ℂ).re =
        avg (field D w) Φ := fun Φ => congrArg Complex.re (inner_real_eq hX Φ)
    rw [h4, h4, driven_zero hΩ hF hT] at h3
    have h5 : avg (field D w) Ω = 0 := by
      have h6 := mean_field_ground hI hΩ hN hw.test
      rwa [show ⟪Ω, fieldOp D w Ω⟫_ℂ = (avg (field D w) Ω : ℂ) from inner_real_eq hX Ω,
        Complex.ofReal_re] at h6
    rw [h5, sub_zero] at h3
    have hnorm : ‖F t‖ = 1 := by rw [driven_norm hc D hf (ground_mem_physSpace hΩ) hF ht, hΩ.1]
    have h6 : a t = (√D)⁻¹ * avg (field D w) (F t) + ∫ v, w v := by
      have h7 : countA (L := L) (N := N) w D = fun x => (√D)⁻¹ * field D w x + ∫ v, w v :=
        funext fun x => countA_eq w hD0 x
      rw [ha]
      simp only
      have k4 : Continuous fun x : Config L N => (√D)⁻¹ * field D w x := continuous_const.mul hX
      rw [h7, avg_add k4 continuous_const, avg_mul, avg_const, hnorm]
      ring
    have hs1 : (√D)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hD)
    have h8 : 2 * ∫ r in (0 : ℝ)..t, √(∫ q, q.1 ∂jointLaw I (F r)) * √(gradMean (fun i b =>
        funC D hw.test (ψ := fun _ => 1) continuous_const * dfield D hw.test i b) (F r)) ≤
        κ * ∫ s in (0 : ℝ)..t, (e s + a s) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have h9 : ContinuousOn (fun r => 2 * (√(∫ q, q.1 ∂jointLaw I (F r)) * √(gradMean (fun i b =>
          funC D hw.test (ψ := fun _ => 1) continuous_const * dfield D hw.test i b) (F r))))
          (Set.Icc 0 T) := by
        refine continuousOn_const.mul (ContinuousOn.mul (ContinuousOn.sqrt ?_)
          (continuousOn_gradMean _ hF.1).sqrt)
        exact hec.continuousOn.congr fun s hs => (he s hs).2.symm
      refine intervalIntegral.integral_mono_on ht.1 ?_ (hint t ht) fun s hs => ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ht.1]
        exact h9.mono (Set.Icc_subset_Icc le_rfl ht.2)
      · have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        rw [← (he s hs').2]
        exact sqrt_mul_sqrt_le (he s hs').1 (ha0 s) hκ0 (hone _ hw (F s))
    have h10 := (abs_le.1 (h3.trans h8)).2
    have h11 : 0 ≤ κ * ∫ s in (0 : ℝ)..t, (e s + a s) := by
      refine mul_nonneg hκ0 (intervalIntegral.integral_nonneg ht.1 fun s hs => ?_)
      exact add_nonneg (he s ⟨hs.1, hs.2.trans ht.2⟩).1 (ha0 s)
    have h12 : (√D)⁻¹ * avg (field D w) (F t) ≤ κ * ∫ s in (0 : ℝ)..t, (e s + a s) := by
      calc (√D)⁻¹ * avg (field D w) (F t)
          ≤ (√D)⁻¹ * (κ * ∫ s in (0 : ℝ)..t, (e s + a s)) :=
            mul_le_mul_of_nonneg_left h10 (by positivity)
        _ ≤ 1 * (κ * ∫ s in (0 : ℝ)..t, (e s + a s)) := mul_le_mul_of_nonneg_right hs1 h11
        _ = _ := one_mul _
    rw [h6]
    linarith
  have h3 := gronwall_integral huc (mul_nonneg zero_le_two hκ0) (fun t ht => by
    have := h1 t ht
    have := h2 t ht
    linarith : ∀ t ∈ Set.Icc 0 T, e t + a t ≤ (∫ v, w v) + 2 * κ * ∫ s in (0 : ℝ)..t, (e s + a s)) t ht
  rw [← (he t ht).2]
  refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (integral_nonneg hw0))
  exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

/-- The flux bound with constants. -/
theorem flux_const (hc : IsCompactOperator (LandauDrag.resolvent L I N)) (hD : 0 < D)
    (hf : IsDrive f) (hΩ : IsGround I Ω) (hF : IsDriven I D f T Ω F) {w g : (Fin 3 → ℝ) → ℝ}
    {R c M G : ℝ} (hc0 : 0 ≤ c) (hw : IsTest w) (hg : InClass w R c g) (hL : 2 * R < L)
    {ψ ψ' : ℝ → ℝ} (hd : ∀ r, HasDerivAt ψ (ψ' r) r) (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (hM : ∀ t ∈ Set.Icc 0 T, ∫ q, q.1 ∂jointLaw I (F t) ≤ M)
    (hG : ∀ t ∈ Set.Icc 0 T, avg (fun x => ψ' (field D g x) ^ 2 * countA w D x) (F t) ≤ G)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    |avg (fun x => ψ (field D g x)) (F t) - avg (fun x => ψ (field D g x)) (F s)| ≤
      2 * (√M * √(3 * c * G)) * (t - s) := by
  have h1 := flux_bound_fun hc hf hΩ hF hg.test hd hψ hψ' hs hst ht
  have hX : Continuous fun x : Config L N => ψ (field D g x) :=
    hψ.comp (Evo.continuous_field D hg.test)
  have h2 : ∀ Φ : H (L := L) N, (⟪Φ, Evo.mulL (funC D hg.test hψ) Φ⟫_ℂ).re =
      avg (fun x => ψ (field D g x)) Φ := fun Φ => congrArg Complex.re (inner_real_eq hX Φ)
  rw [h2, h2] at h1
  refine h1.trans ?_
  have h3 : ‖∫ r in s..t, √(∫ q, q.1 ∂jointLaw I (F r)) * √(gradMean (fun i b =>
      funC D hg.test hψ' * dfield D hg.test i b) (F r))‖ ≤ √M * √(3 * c * G) * |t - s| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    rw [Set.uIoc_of_le hst] at hr
    have hr' : r ∈ Set.Icc 0 T := ⟨hs.trans hr.1.le, hr.2.trans ht⟩
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul (Real.sqrt_le_sqrt (hM r hr')) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    exact (hg.gradMean_le hw hL hD hψ' (F r)).trans
      (mul_le_mul_of_nonneg_left (hG r hr') (by positivity))
  rw [abs_of_nonneg (sub_nonneg.2 hst)] at h3
  have h4 := (le_abs_self _).trans h3
  linarith

end Driven

/-! ### Smooth truncations -/

/-- The function `√(ρ² + r²) - ρ`. -/
def trunc (ρ r : ℝ) : ℝ := √(ρ ^ 2 + r ^ 2) - ρ

/-- Its derivative. -/
def trunc' (ρ r : ℝ) : ℝ := r / √(ρ ^ 2 + r ^ 2)

variable {ρ : ℝ}

theorem root_pos (hρ : 0 < ρ) (r : ℝ) : 0 < √(ρ ^ 2 + r ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem hasDerivAt_trunc (hρ : 0 < ρ) (r : ℝ) : HasDerivAt (trunc ρ) (trunc' ρ r) r := by
  have h1 : HasDerivAt (fun r : ℝ => ρ ^ 2 + r ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_id r).pow 2).const_add (ρ ^ 2)
  refine ((h1.sqrt (by positivity)).sub_const ρ).congr_deriv ?_
  rw [trunc', mul_div_mul_left _ _ two_ne_zero]

theorem continuous_trunc (ρ : ℝ) : Continuous (trunc ρ) := by unfold trunc; fun_prop

theorem continuous_trunc' (hρ : 0 < ρ) : Continuous (trunc' ρ) :=
  continuous_id.div (by fun_prop) fun r => (root_pos hρ r).ne'

theorem trunc'_sq (hρ : 0 < ρ) (r : ℝ) : trunc' ρ r ^ 2 = r ^ 2 / (ρ ^ 2 + r ^ 2) := by
  rw [trunc', div_pow, Real.sq_sqrt (by positivity)]

theorem trunc'_sq_le_one (hρ : 0 < ρ) (r : ℝ) : trunc' ρ r ^ 2 ≤ 1 := by
  rw [trunc'_sq hρ, div_le_one (by positivity)]
  nlinarith [sq_nonneg ρ]

theorem trunc'_sq_le (hρ : 0 < ρ) (r : ℝ) : trunc' ρ r ^ 2 ≤ (2 * ρ)⁻¹ * |r| := by
  rw [trunc'_sq hρ, div_le_iff₀ (by positivity), ← sq_abs r]
  have h1 : 2 * ρ * |r| ≤ ρ ^ 2 + |r| ^ 2 := by nlinarith [sq_nonneg (ρ - |r|)]
  have h2 : 0 ≤ (2 * ρ)⁻¹ * |r| := by positivity
  calc |r| ^ 2 = (2 * ρ)⁻¹ * |r| * (2 * ρ * |r|) := by field_simp
    _ ≤ (2 * ρ)⁻¹ * |r| * (ρ ^ 2 + |r| ^ 2) := mul_le_mul_of_nonneg_left h1 h2

theorem le_trunc (_hρ : 0 < ρ) (r : ℝ) : max (|r| - ρ) 0 ≤ trunc ρ r := by
  have h1 : |r| ≤ √(ρ ^ 2 + r ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg ρ])
  have h2 : ρ ≤ √(ρ ^ 2 + r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])
  exact max_le (by rw [trunc]; linarith) (by rw [trunc]; linarith)

theorem trunc_le (hρ : 0 < ρ) (r : ℝ) : trunc ρ r ≤ (2 * ρ)⁻¹ * r ^ 2 := by
  have h1 : √(ρ ^ 2 + r ^ 2) ≤ ρ + (2 * ρ)⁻¹ * r ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : (ρ + (2 * ρ)⁻¹ * r ^ 2) ^ 2 = ρ ^ 2 + r ^ 2 + ((2 * ρ)⁻¹ * r ^ 2) ^ 2 := by
      field_simp; ring
    rw [h2]
    nlinarith [sq_nonneg ((2 * ρ)⁻¹ * r ^ 2)]
  rw [trunc]; linarith

end LandauDrag.WorkProof
