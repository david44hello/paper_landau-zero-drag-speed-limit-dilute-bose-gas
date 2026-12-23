-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.FockTensor
public import LandauDrag.Fock

@[expose] public section

/-!
# The Neumann cosines of a box

The cosines `cos (π n s / E)` are orthogonal and complete on the interval `[0, E]`: the even
extension of a function to `[-E, E]` has as Fourier coefficients the cosine coefficients of the
function. The modes of a box are products of three cosines, one for each coordinate.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

/-! ### Cosines on an interval -/

theorem integral_cos_int {E : ℝ} (hE : 0 < E) (k : ℤ) :
    ∫ s in (0 : ℝ)..E, Real.cos (Real.pi * k / E * s) = if k = 0 then E else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hc : Real.pi * k / E ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos, mul_zero,
      Real.sin_zero, div_mul_cancel₀ _ hE.ne', mul_comm Real.pi, Real.sin_int_mul_pi]
    simp

/-- The normalised cosine on the interval `[0, E]`. -/
def cosR (E n : ℕ) (s : ℝ) : ℝ :=
  (√(E : ℝ))⁻¹ * ((if n = 0 then 1 else √2) * Real.cos (Real.pi * n / E * s))

theorem continuous_cosR (E n : ℕ) : Continuous (cosR E n) := by
  unfold cosR; fun_prop

theorem integral_cosR {E : ℕ} (hE : 0 < E) (n k : ℕ) :
    ∫ s in (0 : ℝ)..E, cosR E n s * cosR E k s = if n = k then 1 else 0 := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have h1 : ∀ s : ℝ, cosR E n s * cosR E k s =
      ((E : ℝ)⁻¹ * ((if n = 0 then 1 else √2) * (if k = 0 then 1 else √2)) / 2) *
        (Real.cos (Real.pi * ((n - k : ℤ) : ℝ) / E * s) +
          Real.cos (Real.pi * ((n + k : ℤ) : ℝ) / E * s)) := by
    intro s
    have e1 : Real.pi * ((n - k : ℤ) : ℝ) / E * s = Real.pi * n / E * s - Real.pi * k / E * s := by
      push_cast; ring
    have e2 : Real.pi * ((n + k : ℤ) : ℝ) / E * s = Real.pi * n / E * s + Real.pi * k / E * s := by
      push_cast; ring
    have e3 : (√(E : ℝ))⁻¹ * (√(E : ℝ))⁻¹ = (E : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hE'.le]
    rw [e1, e2, Real.cos_sub, Real.cos_add, ← e3, cosR, cosR]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_int hE', integral_cos_int hE']
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  by_cases hnk : n = k
  · subst hnk
    by_cases hn : n = 0
    · subst hn; simp; field_simp; norm_num
    · have h3 : ¬((n : ℤ) + n = 0) := by omega
      simp only [sub_self, ite_true, hn, ite_false, h3, h2]
      field_simp
      ring
  · have h3 : ¬((n : ℤ) + k = 0) := by omega
    have h4 : ¬((n : ℤ) - k = 0) := by omega
    simp [hnk, h3, h4]

/-- The even extension of a function on `[0, E]`. -/
def evenExt (g : ℝ → ℂ) : ℝ → ℂ := (Set.Ioi (0 : ℝ)).piecewise g fun s => g (-s)

theorem memLp_evenExt {E : ℝ} {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 E))) :
    MemLp (evenExt g) 2 (volume.restrict (Set.Ioc (-E) E)) := by
  classical
  refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Ioi]
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioc (-E) E ⊆ Set.Ioc 0 E := fun s hs => ⟨hs.1, hs.2.2⟩
    exact hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  · rw [Measure.restrict_restrict measurableSet_Ioi.compl]
    have h1 : MemLp g 2 (volume.restrict (Set.Ico 0 E)) := by
      rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (measurableSet_Ico (a := (0 : ℝ)) (b := E))
    refine (h1.comp_measurePreserving h2).mono_measure (Measure.restrict_mono ?_ le_rfl)
    rintro s ⟨hs1, hs2, _⟩
    have hs1' : s ≤ 0 := not_lt.1 hs1
    exact ⟨by linarith, by linarith⟩

/-- A square integrable function on `[0, E]` that is orthogonal to all cosines vanishes. -/
theorem ae_eq_zero_of_cos {E : ℝ} (hE : 0 < E) {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 E)))
    (h : ∀ n : ℕ, ∫ s in (0 : ℝ)..E, (Real.cos (Real.pi * n / E * s) : ℂ) * g s = 0) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 E)), g s = 0 := by
  have hEE : -E < E := by linarith
  have hG := memLp_evenExt hg
  have hgint : IntervalIntegrable g volume 0 E := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hE.le]
    exact hg.integrable one_le_two
  have hzn : ∀ n : ℤ, ∫ s in (0 : ℝ)..E, (Real.cos (Real.pi * n / E * s) : ℂ) * g s = 0 := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa only [Int.cast_natCast] using h k
    · rw [← h k]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have : Real.pi * ((-(k : ℤ) : ℤ) : ℝ) / E * s = -(Real.pi * k / E * s) := by
        push_cast; ring
      simp only [this, Real.cos_neg]
  have hcoef : ∀ n : ℤ, fourierCoeffOn hEE (evenExt g) n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    set e : ℝ → ℂ := fun x => Complex.exp (((-(Real.pi * n / E * x) : ℝ) : ℂ) * Complex.I) with he
    have hec : Continuous e := by fun_prop
    have hfour : ∀ x : ℝ, (_root_.fourier (-n) (x : AddCircle (E - -E)) : ℂ) = e x := by
      intro x
      rw [fourier_coe_apply, he]
      congr 1
      have hE0 : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
      push_cast
      field_simp
      ring
    have hint1 : IntervalIntegrable (fun x => e x * evenExt g x) volume (-E) 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      refine IntegrableOn.mono_set ?_ (Set.Ioc_subset_Ioc_right hE.le)
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hEE.le]
      refine IntervalIntegrable.continuousOn_mul ?_ hec.continuousOn
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hEE.le]
      exact hG.integrable one_le_two
    have hint2 : IntervalIntegrable (fun x => e x * evenExt g x) volume 0 E := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hE.le]
      refine IntegrableOn.mono_set ?_ (Set.Ioc_subset_Ioc_left (by linarith : -E ≤ 0))
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hEE.le]
      refine IntervalIntegrable.continuousOn_mul ?_ hec.continuousOn
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hEE.le]
      exact hG.integrable one_le_two
    have hI2 : ∫ x in (0 : ℝ)..E, e x * evenExt g x = ∫ x in (0 : ℝ)..E, e x * g x := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
      rw [Set.uIoc_of_le hE.le] at hx
      rw [evenExt, Set.piecewise_eq_of_mem _ _ _ (show x ∈ Set.Ioi (0 : ℝ) from hx.1)]
    have hI1 : ∫ x in (-E)..0, e x * evenExt g x = ∫ x in (0 : ℝ)..E, e (-x) * g x := by
      have h1 : ∫ x in (-E)..0, e x * evenExt g x = ∫ x in (-E)..0, e (- -x) * g (-x) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
        rw [Set.uIoc_of_le (by linarith)] at hx
        rw [evenExt, Set.piecewise_eq_of_notMem _ _ _ (show x ∉ Set.Ioi (0 : ℝ) from
          fun h => absurd hx.2 (not_le.2 h)), neg_neg]
      rw [h1, intervalIntegral.integral_comp_neg fun x => e (-x) * g x, neg_neg, neg_zero]
    have hsum : ∫ x in (-E)..E, (_root_.fourier (-n) (x : AddCircle (E - -E)) : ℂ) • evenExt g x = 0 := by
      simp_rw [hfour, smul_eq_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2,
        ← intervalIntegral.integral_add (f := fun x => e (-x) * g x) (g := fun x => e x * g x)
          (hgint.continuousOn_mul (hec.comp continuous_neg).continuousOn)
          (hgint.continuousOn_mul hec.continuousOn)]
      have h2 : ∀ x, e (-x) * g x + e x * g x =
          2 * ((Real.cos (Real.pi * n / E * x) : ℂ) * g x) := by
        intro x
        have h3 : e (-x) + e x = 2 * (Real.cos (Real.pi * n / E * x) : ℂ) := by
          rw [Complex.ofReal_cos, Complex.two_cos, he]
          simp only [mul_neg, neg_neg]
          congr 2
          push_cast; ring
        rw [← add_mul, h3, mul_assoc]
      simp_rw [h2]
      rw [intervalIntegral.integral_const_mul, hzn n, mul_zero]
    rw [hsum, smul_zero]
  have hpars := hasSum_sq_fourierCoeffOn hEE hG
  simp only [hcoef, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hpars
  have h0 : ∫ x in (-E)..E, ‖evenExt g x‖ ^ 2 = 0 := by
    have h1 := hpars.unique hasSum_zero
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (inv_ne_zero (by linarith))
    · exact h2
  rw [intervalIntegral.integral_of_le hEE.le, integral_eq_zero_iff_of_nonneg
    (fun x => sq_nonneg _) (hG.integrable_norm_pow two_ne_zero)] at h0
  have h3 := ae_restrict_of_ae_restrict_of_subset
    (Set.Ioc_subset_Ioc_left (by linarith : -E ≤ 0) : Set.Ioc 0 E ⊆ Set.Ioc (-E) E) h0
  filter_upwards [h3, ae_restrict_mem measurableSet_Ioc] with x hx hx'
  rw [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, evenExt,
    Set.piecewise_eq_of_mem _ _ _ (show x ∈ Set.Ioi (0 : ℝ) from hx'.1)] at hx
  exact hx

/-! ### Products of orbitals -/

section Product

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The product `h_1 ⊗ ⋯ ⊗ h_m` of orbitals. -/
def prodVec : ∀ {m : ℕ}, (Fin m → Lp ℂ 2 μ) → HN μ m
  | 0, _ => Lp.const 2 _ 1
  | m + 1, h => tensorWith μ m (h 0) (prodVec (Fin.tail h))

theorem prodVec_coe : ∀ {m : ℕ} (h : Fin m → Lp ℂ 2 μ),
    (prodVec μ h : (Fin m → X) → ℂ) =ᵐ[Measure.pi fun _ : Fin m => μ] fun x => ∏ a, h a (x a)
  | 0, h => by
    filter_upwards [Lp.coeFn_const (p := 2) (μ := Measure.pi fun _ : Fin 0 => μ) (1 : ℂ)] with x hx
    rw [prodVec, hx]
    simp
  | m + 1, h => by
    filter_upwards [tensorWith_coe μ m (h 0) (prodVec μ (Fin.tail h)),
      (tail_quasi μ m).ae (prodVec_coe (Fin.tail h))] with x h1 h2
    rw [prodVec, h1, h2, Fin.prod_univ_succ]
    rfl

theorem inner_prodVec_zero (G : HN μ 0) (h : Fin 0 → Lp ℂ 2 μ) (y : Fin 0 → X) :
    ⟪prodVec μ h, G⟫_ℂ = G y := by
  rw [L2.inner_def]
  have h1 : ∫ x, ⟪prodVec μ h x, G x⟫_ℂ ∂(Measure.pi fun _ : Fin 0 => μ) =
      ∫ _x, G y ∂(Measure.pi fun _ : Fin 0 => μ) := by
    refine integral_congr_ae ?_
    filter_upwards [prodVec_coe μ h] with x hx
    rw [hx, Subsingleton.elim x y]
    simp
  rw [h1, integral_const, measureReal_def, Measure.pi_univ]
  simp

theorem prodVec_inner : ∀ {m : ℕ} (h k : Fin m → Lp ℂ 2 μ),
    ⟪prodVec μ h, prodVec μ k⟫_ℂ = ∏ a, ⟪h a, k a⟫_ℂ
  | 0, h, k => by
    rw [L2.inner_def]
    have h1 : ∫ x, ⟪prodVec μ h x, prodVec μ k x⟫_ℂ ∂(Measure.pi fun _ : Fin 0 => μ) =
        ∫ _x, (1 : ℂ) ∂(Measure.pi fun _ : Fin 0 => μ) := by
      refine integral_congr_ae ?_
      filter_upwards [prodVec_coe μ h, prodVec_coe μ k] with x h2 h3
      rw [h2, h3]
      simp
    rw [h1, integral_const, measureReal_def, Measure.pi_univ]
    simp
  | m + 1, h, k => by
    rw [prodVec, prodVec, tensorWith_inner, prodVec_inner, Fin.prod_univ_succ]
    rfl

/-- Products of complete families are complete among the functions supported in the product of
the sets. -/
theorem prodVec_complete {ι : Type*} [Nonempty ι] : ∀ {m : ℕ} {I : Fin m → Set X}
    (_ : ∀ a, MeasurableSet (I a)) {c : Fin m → ι → Lp ℂ 2 μ}
    (_ : ∀ a, ∀ w : Lp ℂ 2 μ, (∀ᵐ x ∂μ, x ∉ I a → w x = 0) → (∀ i, ⟪c a i, w⟫_ℂ = 0) → w = 0)
    {G : HN μ m} (_ : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => μ), (¬ ∀ a, x a ∈ I a) → G x = 0)
    (_ : ∀ q : Fin m → ι, ⟪prodVec μ fun a => c a (q a), G⟫_ℂ = 0), G = 0
  | 0, I, _, c, _, G, _, h => by
    have h1 := h fun a => a.elim0
    ext1
    filter_upwards [Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin 0 => μ)] with x hx
    rw [hx, Pi.zero_apply, ← h1, inner_prodVec_zero]
  | m + 1, I, hI, c, hc, G, hG, h => by
    refine eq_zero_of_complete μ (hI 0) (hc 0) ?_ fun i => ?_
    · filter_upwards [hG] with x hx h0
      exact hx fun h1 => h0 (h1 0)
    · set s : Set (Fin m → X) := {y | ∀ a : Fin m, y a ∈ I a.succ} with hs
      have hsm : MeasurableSet s := by
        have h0 : s = ⋂ a : Fin m, (fun y : Fin m → X => y a) ⁻¹' I a.succ := by
          ext y; simp [hs]
        rw [h0]
        exact MeasurableSet.iInter fun a => measurable_pi_apply a (hI a.succ)
      set s' : Set (Fin (m + 1) → X) := Fin.tail ⁻¹' s with hs'
      have hsm' : MeasurableSet s' :=
        have h0 : Measurable (Fin.tail : (Fin (m + 1) → X) → Fin m → X) :=
          Measurable.of_eval fun a : Fin m => measurable_pi_apply (Fin.succ a)
        h0 hsm
      have h1 : cut s' hsm' G = G := by
        ext1
        filter_upwards [cut_coe s' hsm' G, hG] with x h1 h2
        rw [h1]
        by_cases hx : x ∈ s'
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, h2 fun h3 => hx fun a => h3 a.succ]
      have h2 : (tensorWith μ m (c 0 i)).adjoint G =
          cut s hsm ((tensorWith μ m (c 0 i)).adjoint G) := by
        have h3 := congrArg ContinuousLinearMap.adjoint (cut_tensorWith μ (c 0 i) s' hsm' s hsm
          Set.univ (Eventually.of_forall fun x _ => Set.mem_univ x) fun x _ => Iff.rfl)
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, cut_adjoint,
          cut_adjoint] at h3
        conv_lhs => rw [← h1]
        exact congrArg (fun A : HN μ (m + 1) →L[ℂ] HN μ m => A G) h3
      refine prodVec_complete (I := fun a => I a.succ) (fun a => hI a.succ)
        (c := fun a => c a.succ) (fun a => hc a.succ) ?_ fun q => ?_
      · filter_upwards [cut_coe s hsm ((tensorWith μ m (c 0 i)).adjoint G)] with y hy hn
        rw [h2, hy, Set.indicator_of_notMem (show y ∉ s from hn)]
      · rw [ContinuousLinearMap.adjoint_inner_right, ← h (Fin.cons i q), prodVec]
        rfl

end Product

/-! ### Cosines on an arc of the circle -/

variable {L : ℝ} [Fact (0 < L)]

/-- The arc with index `b` of the partition of the circle into arcs of length `l`. -/
def arc (L : ℝ) [Fact (0 < L)] (l : ℝ) (b : ℕ) : Set (AddCircle L) :=
  rep ⁻¹' Set.Ico (-(1 / 2) + l * b) (-(1 / 2) + l * (b + 1))

theorem mem_arc {l : ℝ} {b : ℕ} {x : AddCircle L} :
    x ∈ arc L l b ↔ rep x ∈ Set.Ico (-(1 / 2) + l * b) (-(1 / 2) + l * (b + 1)) := Iff.rfl

theorem measurableSet_arc (l : ℝ) (b : ℕ) : MeasurableSet (arc L l b) :=
  measurable_rep measurableSet_Ico

theorem rep_coe {t : ℝ} (ht : t ∈ Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L)) :
    rep (t : AddCircle L) = t := by
  rw [rep, AddCircle.equivIco_coe_eq ht]

omit [Fact (0 < L)] in
theorem arc_subset {E k b : ℕ} (hL : L = E * k) (hb : b < k) :
    Set.Ico (-(1 / 2) + (E : ℝ) * b) (-(1 / 2) + (E : ℝ) * (b + 1)) ⊆
      Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L) := by
  have h1 : (0 : ℝ) ≤ (E : ℝ) * b := by positivity
  have h2 : (E : ℝ) * (b + 1) ≤ L := by
    rw [hL]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (Nat.cast_nonneg _)
  exact Set.Ico_subset_Ico (by linarith) (by linarith)

/-- The parametrisation of an arc by the interval `[0, E)`. -/
def arcMap (L : ℝ) (E b : ℕ) (s : ℝ) : AddCircle L := ((-(1 / 2) + (E : ℝ) * b + s : ℝ) : AddCircle L)

theorem rep_arcMap {E k b : ℕ} (hL : L = E * k) (hb : b < k) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) E) :
    rep (arcMap L E b s) = -(1 / 2) + (E : ℝ) * b + s := by
  refine rep_coe (arc_subset hL hb ⟨?_, ?_⟩)
  · linarith [hs.1]
  · linarith [hs.2]

theorem measurePreserving_arcMap {E k b : ℕ} (hL : L = E * k) (hb : b < k) :
    MeasurePreserving (arcMap L E b) (volume.restrict (Set.Ico (0 : ℝ) E))
      (volume.restrict (arc L E b)) := by
  set a : ℝ := -(1 / 2) + (E : ℝ) * b with ha
  have h1 := (AddCircle.measurePreserving_mk L (-(1 / 2))).restrict_preimage
    (measurableSet_arc (L := L) E b)
  have h2 : (volume.restrict (Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + L))).restrict
      ((fun t : ℝ => (t : AddCircle L)) ⁻¹' arc L E b) = volume.restrict (Set.Ico a (a + E)) := by
    rw [← Measure.restrict_congr_set (μ := (volume : Measure ℝ)) (Ico_ae_eq_Ioc),
      Measure.restrict_restrict (AddCircle.measurable_mk' (measurableSet_arc (L := L) E b))]
    congr 1
    ext t
    constructor
    · rintro ⟨h3, h4⟩
      rw [Set.mem_preimage, mem_arc, rep_coe h4] at h3
      exact ⟨h3.1, by rw [ha]; linarith [h3.2]⟩
    · intro h3
      have h5 : t ∈ Set.Ico (-(1 / 2) + (E : ℝ) * b) (-(1 / 2) + (E : ℝ) * (b + 1)) :=
        ⟨h3.1, by have := h3.2; rw [ha] at this; linarith⟩
      have h4 := arc_subset hL hb h5
      refine ⟨?_, h4⟩
      rw [Set.mem_preimage, mem_arc, rep_coe h4]
      exact h5
  have h3 := (measurePreserving_add_left (volume : Measure ℝ) a).restrict_preimage
    (measurableSet_Ico (a := a) (b := a + E))
  rw [Set.preimage_const_add_Ico, sub_self, add_sub_cancel_left] at h3
  have h4 : MeasurePreserving (fun t : ℝ => (t : AddCircle L)) (volume.restrict (Set.Ico a (a + E)))
      (volume.restrict (arc L E b)) := by
    rw [← h2]; exact h1
  exact h4.comp h3

theorem integral_arc {E k b : ℕ} (hL : L = E * k) (hb : b < k) {f : AddCircle L → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫ x in arc L E b, f x = ∫ s in (0 : ℝ)..E, f (arcMap L E b s) := by
  have h := measurePreserving_arcMap hL hb
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _), ← integral_Ico_eq_integral_Ioc,
    ← h.map_eq, integral_map h.measurable.aemeasurable]
  rw [h.map_eq]
  exact hf.restrict

/-- The normalised cosine on an arc, extended by zero. -/
def arcCos (L : ℝ) [Fact (0 < L)] (E b n : ℕ) : AddCircle L → ℂ :=
  (arc L E b).indicator fun x => (cosR E n (rep x - (-(1 / 2) + E * b)) : ℂ)

theorem measurable_arcCos (E b n : ℕ) : Measurable (arcCos L E b n) :=
  (Complex.measurable_ofReal.comp ((continuous_cosR E n).measurable.comp
    (measurable_rep.sub measurable_const))).indicator (measurableSet_arc _ _)

theorem abs_cosR_le (E n : ℕ) (s : ℝ) : |cosR E n s| ≤ (√(E : ℝ))⁻¹ * √2 := by
  have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  rw [cosR, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(E : ℝ))⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : |if n = 0 then (1 : ℝ) else √2| ≤ √2 := by
    split_ifs
    · rwa [abs_one]
    · rw [abs_of_nonneg (Real.sqrt_nonneg 2)]
  calc _ ≤ √2 * 1 := mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (Real.sqrt_nonneg 2)
    _ = √2 := mul_one _

theorem memLp_arcCos (E b n : ℕ) : MemLp (arcCos L E b n) 2 volume := by
  refine MemLp.of_bound (measurable_arcCos E b n).aestronglyMeasurable ((√(E : ℝ))⁻¹ * √2)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ arc L E b
  · rw [arcCos, Set.indicator_of_mem hx, Complex.norm_real]
    exact abs_cosR_le _ _ _
  · rw [arcCos, Set.indicator_of_notMem hx, norm_zero]; positivity

/-- The normalised cosine on an arc as a vector of `L²`. -/
def arcMode (L : ℝ) [Fact (0 < L)] (E b n : ℕ) : Lp ℂ 2 (volume : Measure (AddCircle L)) :=
  (memLp_arcCos E b n).toLp _

theorem arcMode_coe (E b n : ℕ) : (arcMode L E b n : AddCircle L → ℂ) =ᵐ[volume] arcCos L E b n :=
  (memLp_arcCos E b n).coeFn_toLp

theorem inner_arcMode {E k b : ℕ} (hL : L = E * k) (hb : b < k) (n : ℕ)
    (w : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ⟪arcMode L E b n, w⟫_ℂ = ∫ s in (0 : ℝ)..E, (cosR E n s : ℂ) * w (arcMap L E b s) := by
  rw [L2.inner_def]
  have h1 : ∫ x, ⟪arcMode L E b n x, w x⟫_ℂ = ∫ x, (arc L E b).indicator
      (fun x => (cosR E n (rep x - (-(1 / 2) + E * b)) : ℂ) * w x) x := by
    refine integral_congr_ae ?_
    filter_upwards [arcMode_coe (L := L) E b n] with x hx
    rw [hx, arcCos]
    by_cases h : x ∈ arc L E b
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, RCLike.inner_apply, Complex.conj_ofReal,
        mul_comm]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, inner_zero_left]
  have hmeas : AEStronglyMeasurable
      (fun x : AddCircle L => (cosR E n (rep x - (-(1 / 2) + E * b)) : ℂ) * w x) volume :=
    (Complex.measurable_ofReal.comp ((continuous_cosR E n).measurable.comp
      (measurable_rep.sub measurable_const))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable w)
  rw [h1, integral_indicator (measurableSet_arc _ _), integral_arc hL hb hmeas,
    intervalIntegral.integral_of_le (Nat.cast_nonneg _),
    intervalIntegral.integral_of_le (Nat.cast_nonneg _), ← integral_Ico_eq_integral_Ioc,
    ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
  simp only [rep_arcMap hL hb hs, add_sub_cancel_left]

theorem inner_arcMode_arcMode {E k b : ℕ} (hE : 0 < E) (hL : L = E * k) (hb : b < k) (n j : ℕ) :
    ⟪arcMode L E b n, arcMode L E b j⟫_ℂ = if n = j then 1 else 0 := by
  have hae := (measurePreserving_arcMap hL hb).quasiMeasurePreserving.ae
    (ae_restrict_of_ae (arcMode_coe (L := L) E b j))
  rw [inner_arcMode hL hb, intervalIntegral.integral_of_le (Nat.cast_nonneg _),
    ← integral_Ico_eq_integral_Ioc]
  have h1 : ∫ s in Set.Ico (0 : ℝ) E, (cosR E n s : ℂ) * arcMode L E b j (arcMap L E b s) =
      ∫ s in Set.Ico (0 : ℝ) E, ((cosR E n s * cosR E j s : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Ico] with s h1 hs
    have hmem : arcMap L E b s ∈ arc L E b := by
      rw [mem_arc, rep_arcMap hL hb hs]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [h1, arcCos, Set.indicator_of_mem hmem, rep_arcMap hL hb hs, add_sub_cancel_left,
      Complex.ofReal_mul]
  rw [h1, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (Nat.cast_nonneg _),
    intervalIntegral.integral_ofReal, integral_cosR hE]
  split_ifs <;> simp

/-- The cosines are complete among the functions supported in the arc. -/
theorem arcMode_complete {E k b : ℕ} (hE : 0 < E) (hL : L = E * k) (hb : b < k)
    (w : Lp ℂ 2 (volume : Measure (AddCircle L))) (hw : ∀ᵐ x, x ∉ arc L E b → w x = 0)
    (h : ∀ n, ⟪arcMode L E b n, w⟫_ℂ = 0) : w = 0 := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hφ := measurePreserving_arcMap hL hb
  have hwr : MemLp w 2 (volume.restrict (arc L E b)) := (Lp.memLp w).restrict _
  have hg : MemLp (fun s => w (arcMap L E b s)) 2 (volume.restrict (Set.Ioc (0 : ℝ) E)) := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact hwr.comp_measurePreserving hφ
  have h0 := ae_eq_zero_of_cos hE' hg fun n => by
    have h1 := h n
    rw [inner_arcMode hL hb] at h1
    set c : ℝ := (√(E : ℝ))⁻¹ * (if n = 0 then 1 else √2) with hc
    have hc0 : (c : ℂ) ≠ 0 := by
      rw [hc]
      have : (0 : ℝ) < √(E : ℝ) := Real.sqrt_pos.2 hE'
      split_ifs <;> · norm_cast; positivity
    have h2 : ∀ s, (cosR E n s : ℂ) * w (arcMap L E b s) =
        c * ((Real.cos (Real.pi * n / E * s) : ℂ) * w (arcMap L E b s)) := by
      intro s
      rw [← mul_assoc, ← Complex.ofReal_mul, cosR, hc]
      ring_nf
    simp_rw [h2] at h1
    rw [intervalIntegral.integral_const_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hc0
  have h1 : eLpNorm w 2 (volume.restrict (arc L E b)) = 0 := by
    rw [← eLpNorm_comp_measurePreserving hwr.aestronglyMeasurable hφ,
      Measure.restrict_congr_set Ico_ae_eq_Ioc]
    refine (eLpNorm_congr_ae ?_).trans eLpNorm_zero
    exact h0
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h1
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_arc _ _)] at h1
  ext1
  filter_upwards [hw, h1, Lp.coeFn_zero ℂ 2 (volume : Measure (AddCircle L))] with x h2 h3 h4
  rw [h4]
  by_cases hx : x ∈ arc L E b
  · exact h3 hx
  · exact h2 hx

/-! ### The modes of a box -/

theorem mem_cell_iff {l : ℝ} {β : Fin 3 → ℕ} {x : Torus L} :
    x ∈ cell L l β ↔ ∀ a, x a ∈ arc L l (β a) := Iff.rfl

theorem cosine_eq_prod (E : ℕ) (β q : Fin 3 → ℕ) (x : Torus L) :
    cosine E β q x = ∏ a, arcCos L E (β a) (q a) (x a) := by
  by_cases hx : x ∈ cell L E β
  · have h1 : ∀ a, arcCos L E (β a) (q a) (x a) =
        ((cosR E (q a) (rep (x a) - (-(1 / 2) + E * β a)) : ℝ) : ℂ) := fun a => by
      rw [arcCos, Set.indicator_of_mem (mem_cell_iff.1 hx a)]
    have h2 : (√((E : ℝ) ^ 3))⁻¹ = ∏ _a : Fin 3, (√(E : ℝ))⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
    rw [cosine, Set.indicator_of_mem hx, Finset.prod_congr rfl fun a _ => h1 a,
      ← Complex.ofReal_prod, h2, ← Finset.prod_mul_distrib]
    rfl
  · rw [cosine, Set.indicator_of_notMem hx]
    rw [mem_cell_iff] at hx
    push Not at hx
    obtain ⟨a, ha⟩ := hx
    refine (Finset.prod_eq_zero (Finset.mem_univ a) ?_).symm
    rw [arcCos, Set.indicator_of_notMem ha]

theorem mode_coe (E : ℕ) (β q : Fin 3 → ℕ) :
    (mode (L := L) E β q : Torus L → ℂ) =ᵐ[volume] cosine E β q :=
  MemLp.coeFn_toLp _

theorem mode_eq_prodVec (E : ℕ) (β q : Fin 3 → ℕ) :
    mode (L := L) E β q =
      (prodVec (volume : Measure (AddCircle L)) fun a => arcMode L E (β a) (q a) : HN volume 3) := by
  ext1
  have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin 3 => (volume : Measure (AddCircle L))),
      ∀ a : Fin 3, arcMode L E (β a) (q a) (x a) = arcCos L E (β a) (q a) (x a) :=
    ae_all_iff.2 fun a => eval_ae _ a (arcMode_coe E (β a) (q a))
  filter_upwards [mode_coe (L := L) E β q, prodVec_coe (volume : Measure (AddCircle L))
    fun a => arcMode L E (β a) (q a), h1] with x h2 h3 h4
  rw [h2, h3, cosine_eq_prod]
  exact Finset.prod_congr rfl fun a _ => (h4 a).symm

theorem inner_mode_mode {E k : ℕ} (hE : 0 < E) (hL : L = E * k) {β : Fin 3 → ℕ}
    (hβ : ∀ b, β b < k) (p q : Fin 3 → ℕ) :
    ⟪mode (L := L) E β p, mode E β q⟫_ℂ = if p = q then 1 else 0 := by
  rw [mode_eq_prodVec, mode_eq_prodVec]
  refine (prodVec_inner _ _ _).trans ?_
  simp_rw [inner_arcMode_arcMode hE hL (hβ _)]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

theorem mode_complete_aux {E k : ℕ} (hE : 0 < E) (hL : L = E * k) {β : Fin 3 → ℕ}
    (hβ : ∀ b, β b < k) {f : Lp ℂ 2 (volume : Measure (Torus L))}
    (hf : ∀ᵐ x, x ∉ cell L E β → f x = 0) (h : ∀ q, ⟪mode E β q, f⟫_ℂ = 0) : f = 0 := by
  refine prodVec_complete (volume : Measure (AddCircle L)) (m := 3)
    (I := fun a => arc L E (β a)) (fun a => measurableSet_arc _ _)
    (c := fun a n => arcMode L E (β a) n)
    (fun a w hw h => arcMode_complete hE hL (hβ a) w hw h) hf fun q => ?_
  rw [← mode_eq_prodVec]
  exact h q

end LandauDrag
