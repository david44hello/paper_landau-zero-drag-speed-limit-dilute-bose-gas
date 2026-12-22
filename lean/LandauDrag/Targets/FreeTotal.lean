-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.FreeTensor

@[expose] public section

/-!
# Totality of tensor powers

A symmetric function of `m` particles that is orthogonal to `u^{⊗m}` for all `u` in a total real
subspace is zero.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.FreeTotal

open FreeTensor

section Product

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Y} {ν : Measure Z}
  [SigmaFinite μ] [SigmaFinite ν]

/-- A function on a product whose integrals over all rectangles of finite measure vanish is zero
almost everywhere. -/
theorem ae_eq_zero_of_rectangles {g : Y × Z → ℂ}
    (hg : ∀ s t, MeasurableSet s → MeasurableSet t → μ s ≠ ∞ → ν t ≠ ∞ →
      IntegrableOn g (s ×ˢ t) (μ.prod ν) ∧ ∫ p in s ×ˢ t, g p ∂μ.prod ν = 0) :
    ∀ᵐ p ∂μ.prod ν, g p = 0 := by
  set A : ℕ → Set Y := spanningSets μ
  set B : ℕ → Set Z := spanningSets ν
  have hA : ∀ n, MeasurableSet (A n) := measurableSet_spanningSets μ
  have hB : ∀ n, MeasurableSet (B n) := measurableSet_spanningSets ν
  have hA' : ∀ n, μ (A n) ≠ ∞ := fun n => (measure_spanningSets_lt_top μ n).ne
  have hB' : ∀ n, ν (B n) ≠ ∞ := fun n => (measure_spanningSets_lt_top ν n).ne
  have key : ∀ n, ∀ t : Set (Y × Z), MeasurableSet t →
      ∫ p in t ∩ (A n ×ˢ B n), g p ∂μ.prod ν = 0 := by
    intro n t ht
    obtain ⟨hint, hzero⟩ := hg _ _ (hA n) (hB n) (hA' n) (hB' n)
    have hS : MeasurableSet (A n ×ˢ B n) := (hA n).prod (hB n)
    induction t, ht using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
    | empty => simp
    | basic t ht =>
      obtain ⟨s, hs, u, hu, rfl⟩ := ht
      rw [Set.prod_inter_prod]
      exact (hg _ _ (hs.inter (hA n)) (hu.inter (hB n))
        (measure_ne_top_of_subset Set.inter_subset_right (hA' n))
        (measure_ne_top_of_subset Set.inter_subset_right (hB' n))).2
    | compl t ht ih =>
      have h1 := integral_inter_add_sdiff (s := A n ×ˢ B n) ht hint
      rw [hzero, Set.inter_comm, ih, zero_add] at h1
      rw [Set.inter_comm, ← Set.sdiff_eq]
      exact h1
    | iUnion f hd hm ih =>
      rw [Set.iUnion_inter]
      rw [integral_iUnion (fun i => (hm i).inter hS)
        (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left)
        (hint.mono_set (Set.iUnion_subset fun i => Set.inter_subset_right))]
      simp [ih]
  have h1 : ∀ n, ∀ᵐ p ∂(μ.prod ν).restrict (A n ×ˢ B n), g p = 0 := by
    intro n
    obtain ⟨hint, -⟩ := hg _ _ (hA n) (hB n) (hA' n) (hB' n)
    refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hint fun t ht _ => ?_
    rw [Measure.restrict_restrict ht]
    exact key n t ht
  have h2 : ∀ᵐ p ∂(μ.prod ν).restrict (⋃ n, A n ×ˢ B n), g p = 0 := by
    rw [ae_restrict_iUnion_eq]
    exact Filter.eventually_iSup.2 h1
  have h3 : (⋃ n, A n ×ˢ B n) = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    have ha : p.1 ∈ ⋃ n, A n := by rw [iUnion_spanningSets]; trivial
    have hb : p.2 ∈ ⋃ n, B n := by rw [iUnion_spanningSets]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hb
    exact Set.mem_iUnion.2 ⟨max i j, monotone_spanningSets μ (le_max_left i j) hi,
      monotone_spanningSets ν (le_max_right i j) hj⟩
  rwa [h3, Measure.restrict_univ] at h2

end Product

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Product functions are total. -/
theorem eq_zero_of_tensorWith {m : ℕ} {Ψ : HN μ (m + 1)}
    (h : ∀ v F, ⟪tensorWith μ m v F, Ψ⟫_ℂ = 0) : Ψ = 0 := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0 with he
  have hae : ∀ᵐ p ∂μ.prod (Measure.pi fun _ : Fin m => μ), (Ψ ∘ e.symm) p = 0 := by
    refine ae_eq_zero_of_rectangles fun s t hs ht hμs hμt => ?_
    have hst : MeasurableSet (s ×ˢ t) := hs.prod ht
    have hfin : (μ.prod (Measure.pi fun _ : Fin m => μ)) (s ×ˢ t) ≠ ∞ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hμs hμt
    have hmem : MemLp (Ψ ∘ e.symm) 2 (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
      (Lp.memLp Ψ).comp_measurePreserving (hmp.symm e)
    have hfm : IsFiniteMeasure ((μ.prod (Measure.pi fun _ : Fin m => μ)).restrict (s ×ˢ t)) :=
      ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
    refine ⟨(hmem.restrict _).integrable one_le_two, ?_⟩
    rw [← h (indicatorConstLp 2 hs hμs 1) (indicatorConstLp 2 ht hμt 1), L2.inner_def,
      ← integral_indicator hst, ← hmp.integral_comp']
    refine integral_congr_ae ?_
    filter_upwards [tensorWith_coe μ m (indicatorConstLp 2 hs hμs 1) (indicatorConstLp 2 ht hμt 1),
      (head_quasi μ m).ae (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := (1 : ℂ))),
      (tail_quasi μ m).ae
        (indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hμt) (c := (1 : ℂ)))]
      with x h1 h2 h3
    rw [h1, h2, h3]
    change (s ×ˢ t).indicator (Ψ ∘ e.symm) (e x) = _
    have h4 : e x = (x 0, Fin.tail x) := rfl
    have h5 : (Ψ ∘ e.symm) (e x) = Ψ x := by
      rw [Function.comp, MeasurableEquiv.symm_apply_apply]
    by_cases ha : x 0 ∈ s
    · by_cases hb : Fin.tail x ∈ t
      · have : e x ∈ s ×ˢ t := by rw [h4]; exact ⟨ha, hb⟩
        rw [Set.indicator_of_mem this, h5, Set.indicator_of_mem ha, Set.indicator_of_mem hb]
        simp
      · have : e x ∉ s ×ˢ t := fun hc => hb hc.2
        rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hb]
        simp
    · have : e x ∉ s ×ˢ t := fun hc => ha hc.1
      rw [Set.indicator_of_notMem this, Set.indicator_of_notMem ha]
      simp
  ext1
  filter_upwards [hmp.quasiMeasurePreserving.ae hae,
    Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin (m + 1) => μ)] with x h1 h2
  rw [h2, Pi.zero_apply]
  rwa [Function.comp, MeasurableEquiv.symm_apply_apply] at h1

theorem eq_zero_of_pow_zero (u : Lp ℂ 2 μ) {Ψ : HN μ 0} (h : ⟪pow μ u 0, Ψ⟫_ℂ = 0) : Ψ = 0 := by
  have hsub : ∀ x y : Fin 0 → X, x = y := fun x y => Subsingleton.elim x y
  let x₀ : Fin 0 → X := Fin.elim0
  have hc : ∀ x, Ψ x = Ψ x₀ := fun x => congrArg Ψ (hsub x x₀)
  rw [L2.inner_def] at h
  have h1 : ∫ x, ⟪pow μ u 0 x, Ψ x⟫_ℂ ∂(Measure.pi fun _ : Fin 0 => μ) =
      ∫ _, Ψ x₀ ∂(Measure.pi fun _ : Fin 0 => μ) := by
    refine integral_congr_ae ?_
    filter_upwards [pow_coe μ u 0] with x hx
    rw [hx, hc x]
    simp
  rw [h1, integral_const, probReal_univ, one_smul] at h
  ext1
  filter_upwards [Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin 0 => μ)] with x hx
  rw [hx, hc x, h]
  rfl

theorem isBosonic_adjoint {m : ℕ} {Ψ : HN μ (m + 1)} (h : IsBosonic μ Ψ) (v : Lp ℂ 2 μ) :
    IsBosonic μ ((tensorWith μ m v).adjoint Ψ) := by
  intro σ
  refine ext_inner_left ℂ fun F => ?_
  have h1 := inner_relabel_left μ m σ⁻¹ F ((tensorWith μ m v).adjoint Ψ)
  rw [inv_inv] at h1
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    tensorWith_relabel, inner_relabel_left, h]

/-- The derivative of `t ↦ ⟨Ψ, (u + t v)^{⊗(m+1)}⟩` at zero. -/
theorem inner_dpow {m : ℕ} {Ψ : HN μ (m + 1)} (h : IsBosonic μ Ψ) (u v : Lp ℂ 2 μ) :
    ⟪Ψ, dpow μ u v (m + 1)⟫_ℂ = ((m + 1 : ℕ) : ℂ) * ⟪Ψ, tensorWith μ m v (pow μ u m)⟫_ℂ := by
  have h1 : ∀ F, ⟪Ψ, symmetrize μ (m + 1) F⟫_ℂ = ⟪Ψ, F⟫_ℂ := fun F => by
    rw [← inner_symmetrize_left, symmetrize_of_bosonic μ h]
  rw [← h1, symmetrize_dpow, inner_smul_right, h1]

theorem inner_dpow_eq_zero {m : ℕ} {Ψ : HN μ m} (u v : Lp ℂ 2 μ)
    (h : ∀ t : ℝ, ⟪Ψ, pow μ (u + (t : ℂ) • v) m⟫_ℂ = 0) : ⟪Ψ, dpow μ u v m⟫_ℂ = 0 := by
  have h1 := hasDerivAt_pow μ (hasDerivAt_line μ u v 0) m
  have h2 := (innerSL ℂ Ψ).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h1
  have h3 : HasDerivAt (fun t : ℝ => ⟪Ψ, pow μ (u + (t : ℂ) • v) m⟫_ℂ)
      ⟪Ψ, dpow μ (u + (0 : ℂ) • v) v m⟫_ℂ 0 := by
    have h4 := HasDerivAt.comp_ofReal (z := (0 : ℝ)) (by rw [Complex.ofReal_zero]; exact h2)
    exact h4
  rw [funext h] at h3
  have h5 := h3.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  rwa [zero_smul, add_zero] at h5

/-- Tensor powers of a total real subspace are total in the symmetric functions. -/
theorem eq_zero_of_pow {V : Set (Lp ℂ 2 μ)} (hne : V.Nonempty)
    (hV : ∀ u ∈ V, ∀ v ∈ V, ∀ t : ℝ, u + (t : ℂ) • v ∈ V)
    (htot : ∀ Φ : Lp ℂ 2 μ, (∀ v ∈ V, ⟪v, Φ⟫_ℂ = 0) → Φ = 0) (m : ℕ) {Ψ : HN μ m}
    (hb : IsBosonic μ Ψ) (h : ∀ u ∈ V, ⟪pow μ u m, Ψ⟫_ℂ = 0) : Ψ = 0 := by
  induction m with
  | zero =>
    obtain ⟨u, hu⟩ := hne
    exact eq_zero_of_pow_zero μ u (h u hu)
  | succ m ih =>
    have h1 : ∀ v ∈ V, (tensorWith μ m v).adjoint Ψ = 0 := fun v hv => by
      refine ih (isBosonic_adjoint μ hb v) fun u hu => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      have h2 := inner_dpow_eq_zero μ (Ψ := Ψ) u v fun t => by
        rw [← inner_conj_symm, h _ (hV u hu v hv t), map_zero]
      rw [inner_dpow μ hb] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))
      rw [← inner_conj_symm, h3, map_zero]
    refine eq_zero_of_tensorWith μ fun v F => ?_
    have h4 : ((tens μ m).flip F).adjoint Ψ = 0 := by
      refine htot _ fun w hw => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.flip_apply, tens_apply,
        ← ContinuousLinearMap.adjoint_inner_right, h1 w hw, inner_zero_right]
    have h5 := ContinuousLinearMap.adjoint_inner_right ((tens μ m).flip F) v Ψ
    rw [h4, inner_zero_right] at h5
    exact h5.symm

end LandauDrag.FreeTotal
