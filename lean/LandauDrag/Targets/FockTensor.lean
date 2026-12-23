-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CountCommute

@[expose] public section

/-!
# Relabellings, symmetrisation and the product with one orbital

The relabellings of the particles form a unitary representation of the permutation group, and
`symmetrize` is the projection onto its invariant vectors. The operators `T_f = f ⊗ ·` satisfy
`T_f* T_g = ⟨f, g⟩` and `T_f* S T_g = T_g T_f*`, where `S` exchanges the first two particles. The
products `f ⊗ F` span a dense subspace, so an orthonormal basis `e_i` of the one-particle space
gives the resolution of the identity `∑ T_{e_i} T_{e_i}* = 1`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-! ### Relabelling and symmetrisation -/

theorem relabel_comp {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (F : HN μ m) :
    relabel μ m σ (relabel μ m τ F) = relabel μ m (σ * τ) F := by
  ext1
  filter_upwards [relabel_coe μ m σ (relabel μ m τ F), relabel_coe μ m (σ * τ) F,
    (measurePreserving_relabel μ m σ).quasiMeasurePreserving.ae (relabel_coe μ m τ F)]
    with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem relabel_one {m : ℕ} (F : HN μ m) : relabel μ m 1 F = F := by
  ext1
  filter_upwards [relabel_coe μ m 1 F] with x h1
  rw [h1]
  rfl

theorem relabel_inner {m : ℕ} (σ : Equiv.Perm (Fin m)) (F G : HN μ m) :
    ⟪relabel μ m σ F, relabel μ m σ G⟫_ℂ = ⟪F, G⟫_ℂ :=
  LinearIsometry.inner_map_map (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Fin m → X => fun i => x (σ i))
    (measurePreserving_relabel μ m σ)) F G

theorem norm_relabel {m : ℕ} (σ : Equiv.Perm (Fin m)) (F : HN μ m) :
    ‖relabel μ m σ F‖ = ‖F‖ :=
  LinearIsometry.norm_map (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Fin m → X => fun i => x (σ i))
    (measurePreserving_relabel μ m σ)) F

theorem relabel_adjoint {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (relabel μ m σ).adjoint = relabel μ m σ⁻¹ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro F G
  rw [← relabel_inner μ σ, relabel_comp, mul_inv_cancel, relabel_one]

theorem symmetrize_apply {m : ℕ} (F : HN μ m) :
    symmetrize μ m F = ((m.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin m), relabel μ m σ F := by
  rw [symmetrize, _root_.smul_apply, _root_.sum_apply]

theorem isBosonic_symmetrize {m : ℕ} (F : HN μ m) : IsBosonic μ (symmetrize μ m F) := by
  intro σ
  rw [symmetrize_apply, map_smul, map_sum]
  simp_rw [relabel_comp]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) fun τ => relabel μ m τ F

theorem symmetrize_of_isBosonic {m : ℕ} {F : HN μ m} (h : IsBosonic μ F) :
    symmetrize μ m F = F := by
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [symmetrize_apply, Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hfac, one_smul]

theorem symmetrize_symmetrize {m : ℕ} (F : HN μ m) :
    symmetrize μ m (symmetrize μ m F) = symmetrize μ m F :=
  symmetrize_of_isBosonic μ (isBosonic_symmetrize μ F)

theorem symmetrize_adjoint (m : ℕ) : (symmetrize μ m).adjoint = symmetrize μ m := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro F G
  rw [symmetrize_apply, symmetrize_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  congr 1
  · simp
  · rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Equiv.inv_apply, ← relabel_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem norm_symmetrize_le {m : ℕ} (F : HN μ m) : ‖symmetrize μ m F‖ ≤ ‖F‖ := by
  have hfac : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [symmetrize_apply, norm_smul]
  have h : ‖∑ σ : Equiv.Perm (Fin m), relabel μ m σ F‖ ≤ m.factorial * ‖F‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun σ _ => norm_relabel μ σ F, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ ‖(m.factorial : ℂ)⁻¹‖ * (m.factorial * ‖F‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = ‖F‖ := by
        rw [norm_inv, Complex.norm_natCast, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-! ### The product with an orbital -/

theorem tensorWith_inner {m : ℕ} (f g : Lp ℂ 2 μ) (F G : HN μ m) :
    ⟪tensorWith μ m f F, tensorWith μ m g G⟫_ℂ = ⟪f, g⟫_ℂ * ⟪F, G⟫_ℂ := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  have h1 : ∫ x, ⟪tensorWith μ m f F x, tensorWith μ m g G x⟫_ℂ
        ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
      ∫ x, (fun z : X × (Fin m → X) => ⟪f z.1, g z.1⟫_ℂ * ⟪F z.2, G z.2⟫_ℂ)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0 x)
        ∂(Measure.pi fun _ : Fin (m + 1) => μ) := by
    refine integral_congr_ae ?_
    filter_upwards [tensorWith_coe μ m f F, tensorWith_coe μ m g G] with x h1 h2
    rw [h1, h2]
    change ⟪f (x 0) * F (Fin.tail x), g (x 0) * G (Fin.tail x)⟫_ℂ =
      ⟪f (x 0), g (x 0)⟫_ℂ * ⟪F (Fin.tail x), G (Fin.tail x)⟫_ℂ
    simp only [RCLike.inner_apply, map_mul]
    ring
  rw [h1]
  refine (hmp.integral_comp' (g := fun z : X × (Fin m → X) =>
    ⟪f z.1, g z.1⟫_ℂ * ⟪F z.2, G z.2⟫_ℂ)).trans ?_
  exact integral_prod_mul (fun x => ⟪f x, g x⟫_ℂ) (fun x => ⟪F x, G x⟫_ℂ)

theorem norm_tensorWith {m : ℕ} (f : Lp ℂ 2 μ) (F : HN μ m) :
    ‖tensorWith μ m f F‖ = ‖f‖ * ‖F‖ := by
  change ‖(tensor_memLp μ m f F).1.toLp _‖ = _
  rw [Lp.norm_toLp, (tensor_memLp μ m f F).2, ENNReal.toReal_mul, Lp.norm_def, Lp.norm_def]

theorem eval_ae {m : ℕ} (i : Fin m) {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin m => μ), p (x i) :=
  (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => μ) i).ae h

theorem tensorWith_add {m : ℕ} (f g : Lp ℂ 2 μ) (F : HN μ m) :
    tensorWith μ m (f + g) F = tensorWith μ m f F + tensorWith μ m g F := by
  ext1
  filter_upwards [tensorWith_coe μ m (f + g) F, tensorWith_coe μ m f F, tensorWith_coe μ m g F,
    Lp.coeFn_add (tensorWith μ m f F) (tensorWith μ m g F), eval_ae μ 0 (Lp.coeFn_add f g)]
    with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, add_mul]

theorem tensorWith_smul {m : ℕ} (c : ℂ) (f : Lp ℂ 2 μ) (F : HN μ m) :
    tensorWith μ m (c • f) F = c • tensorWith μ m f F := by
  ext1
  filter_upwards [tensorWith_coe μ m (c • f) F, tensorWith_coe μ m f F,
    Lp.coeFn_smul c (tensorWith μ m f F), eval_ae μ 0 (Lp.coeFn_smul c f)]
    with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The product `f ⊗ F` as an operator in the orbital `f`. -/
def tensorLeft {m : ℕ} (F : HN μ m) : Lp ℂ 2 μ →L[ℂ] HN μ (m + 1) :=
  LinearMap.mkContinuous
    { toFun := fun f => tensorWith μ m f F
      map_add' := fun f g => tensorWith_add μ f g F
      map_smul' := fun c f => tensorWith_smul μ c f F }
    ‖F‖ (fun f => by
      change ‖tensorWith μ m f F‖ ≤ _
      rw [norm_tensorWith, mul_comm])

theorem tensorLeft_apply {m : ℕ} (F : HN μ m) (f : Lp ℂ 2 μ) :
    tensorLeft μ F f = tensorWith μ m f F := rfl

/-- The permutation of `m + 1` particles that fixes the first one and permutes the others. -/
def permTail {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ)

theorem permTail_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) : permTail σ 0 = 0 :=
  Equiv.Perm.decomposeFin_symm_apply_zero _ _

theorem permTail_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permTail σ i.succ = (σ i).succ := by
  rw [permTail, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]

theorem decomposeFin_eq {m : ℕ} (p : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm.decomposeFin.symm (p, σ) = Equiv.swap 0 p * permTail σ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.mul_apply, permTail_zero,
      Equiv.swap_apply_left]
  · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.mul_apply, permTail_succ]

theorem permTail_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) : (permTail σ)⁻¹ = permTail σ⁻¹ := by
  rw [inv_eq_iff_mul_eq_one]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Equiv.Perm.mul_apply, permTail_zero, permTail_zero]; rfl
  · rw [Equiv.Perm.mul_apply, permTail_succ, permTail_succ, ← Equiv.Perm.mul_apply,
      mul_inv_cancel]; rfl

theorem tensorWith_relabel {m : ℕ} (f : Lp ℂ 2 μ) (σ : Equiv.Perm (Fin m)) (F : HN μ m) :
    tensorWith μ m f (relabel μ m σ F) = relabel μ (m + 1) (permTail σ) (tensorWith μ m f F) := by
  ext1
  filter_upwards [tensorWith_coe μ m f (relabel μ m σ F), (tail_quasi μ m).ae (relabel_coe μ m σ F),
    relabel_coe μ (m + 1) (permTail σ) (tensorWith μ m f F),
    (measurePreserving_relabel μ (m + 1) (permTail σ)).quasiMeasurePreserving.ae
      (tensorWith_coe μ m f F)] with x h1 h2 h3 h4
  have ht : Fin.tail (fun i => x (permTail σ i)) = fun i => Fin.tail x (σ i) := by
    funext i
    change x (permTail σ i.succ) = x (σ i).succ
    rw [permTail_succ]
  rw [h1, h2, h3, h4, permTail_zero, ht]

/-- The relabelling that exchanges the first two particles exchanges two orbitals. -/
theorem relabel_swap_tensor {m : ℕ} (f g : Lp ℂ 2 μ) (F : HN μ m) :
    relabel μ (m + 2) (Equiv.swap 0 1) (tensorWith μ (m + 1) f (tensorWith μ m g F)) =
      tensorWith μ (m + 1) g (tensorWith μ m f F) := by
  have hq := (measurePreserving_relabel μ (m + 2) (Equiv.swap 0 1)).quasiMeasurePreserving
  ext1
  filter_upwards [relabel_coe μ (m + 2) (Equiv.swap 0 1)
      (tensorWith μ (m + 1) f (tensorWith μ m g F)),
    hq.ae (tensorWith_coe μ (m + 1) f (tensorWith μ m g F)),
    hq.ae ((tail_quasi μ (m + 1)).ae (tensorWith_coe μ m g F)),
    tensorWith_coe μ (m + 1) g (tensorWith μ m f F),
    (tail_quasi μ (m + 1)).ae (tensorWith_coe μ m f F)] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]
  have e0 : Equiv.swap (0 : Fin (m + 2)) 1 0 = 1 := Equiv.swap_apply_left _ _
  have e1 : Equiv.swap (0 : Fin (m + 2)) 1 1 = 0 := Equiv.swap_apply_right _ _
  have e2 : Fin.tail (Fin.tail fun i => x (Equiv.swap (0 : Fin (m + 2)) 1 i)) =
      Fin.tail (Fin.tail x) := by
    funext i
    change x (Equiv.swap (0 : Fin (m + 2)) 1 i.succ.succ) = x i.succ.succ
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
    rw [← Fin.succ_zero_eq_one]
    exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
  rw [e2, e0]
  have e3 : (Fin.tail fun i => x (Equiv.swap (0 : Fin (m + 2)) 1 i)) 0 = x 0 := by
    change x (Equiv.swap (0 : Fin (m + 2)) 1 1) = x 0
    rw [e1]
  have e4 : (Fin.tail x) 0 = x 1 := rfl
  rw [e3, e4]
  ring

/-! ### Density of the products -/

/-- A function on a product space whose integrals over all rectangles vanish is zero. -/
theorem ae_eq_zero_of_rect {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {κ : Measure Y}
    {ν : Measure Z} [SigmaFinite κ] [SigmaFinite ν] {G : Y × Z → ℂ} (hG : MemLp G 2 (κ.prod ν))
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → κ A < ∞ → ν B < ∞ →
      ∫ z in A ×ˢ B, G z ∂(κ.prod ν) = 0) : G =ᵐ[κ.prod ν] 0 := by
  have hcov : (⋃ n, spanningSets κ n ×ˢ spanningSets ν n) = (Set.univ : Set (Y × Z)) := by
    rw [Set.iUnion_prod_of_monotone (monotone_spanningSets κ) (monotone_spanningSets ν),
      iUnion_spanningSets, iUnion_spanningSets, Set.univ_prod_univ]
  rw [EventuallyEq, ← Measure.restrict_univ (μ := κ.prod ν), ← hcov, ae_restrict_iUnion_iff]
  intro n
  have hA := measurableSet_spanningSets κ n
  have hB := measurableSet_spanningSets ν n
  have hAf := measure_spanningSets_lt_top κ n
  have hBf := measure_spanningSets_lt_top ν n
  have hfin : IsFiniteMeasure ((κ.prod ν).restrict (spanningSets κ n ×ˢ spanningSets ν n)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Measure.prod_prod]
    exact ENNReal.mul_lt_top hAf hBf
  have hint : Integrable G ((κ.prod ν).restrict (spanningSets κ n ×ˢ spanningSets ν n)) :=
    (hG.restrict _).integrable one_le_two
  have key : ∀ C, MeasurableSet C →
      ∫ z in C, G z ∂((κ.prod ν).restrict (spanningSets κ n ×ˢ spanningSets ν n)) = 0 := by
    have huniv : ∫ z, G z ∂((κ.prod ν).restrict (spanningSets κ n ×ˢ spanningSets ν n)) = 0 :=
      h _ _ hA hB hAf hBf
    refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
    · simp
    · rintro _ ⟨A, hA', B, hB', rfl⟩
      rw [Measure.restrict_restrict (hA'.prod hB'), Set.prod_inter_prod]
      exact h _ _ (hA'.inter hA) (hB'.inter hB)
        ((measure_mono Set.inter_subset_right).trans_lt hAf)
        ((measure_mono Set.inter_subset_right).trans_lt hBf)
    · intro C hC hC0
      rw [setIntegral_compl hC hint, hC0, huniv, sub_zero]
    · intro f hd hf hf0
      rw [integral_iUnion hf hd hint.integrableOn]
      simp [hf0]
  exact hint.ae_eq_zero_of_forall_setIntegral_eq_zero fun C hC _ => key C hC

/-- A function orthogonal to all products `f ⊗ F` vanishes. -/
theorem eq_zero_of_tensor {m : ℕ} {G : HN μ (m + 1)}
    (h : ∀ (f : Lp ℂ 2 μ) (F : HN μ m), ⟪tensorWith μ m f F, G⟫_ℂ = 0) : G = 0 := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0 with he
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
  have hsymm := hmp.symm
  have hG : MemLp (fun z => G (e.symm z)) 2 (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
    (Lp.memLp G).comp_measurePreserving hsymm
  have hzero : (fun z => G (e.symm z)) =ᵐ[μ.prod (Measure.pi fun _ : Fin m => μ)] 0 := by
    refine ae_eq_zero_of_rect hG fun A B hA hB hAf hBf => ?_
    have h0 := h (indicatorConstLp 2 hA hAf.ne 1) (indicatorConstLp 2 hB hBf.ne 1)
    rw [L2.inner_def] at h0
    have h1 : ∫ x, ⟪tensorWith μ m (indicatorConstLp 2 hA hAf.ne 1)
          (indicatorConstLp 2 hB hBf.ne 1) x, G x⟫_ℂ ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
        ∫ x, (fun z => (A ×ˢ B).indicator (fun z => G (e.symm z)) z) (e x)
          ∂(Measure.pi fun _ : Fin (m + 1) => μ) := by
      refine integral_congr_ae ?_
      filter_upwards [tensorWith_coe μ m (indicatorConstLp 2 hA hAf.ne 1)
          (indicatorConstLp 2 hB hBf.ne 1),
        eval_ae μ 0 (indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hAf.ne) (c := (1 : ℂ))),
        (tail_quasi μ m).ae (indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := hBf.ne)
          (c := (1 : ℂ)))] with x h1 h2 h3
      rw [h1, h2, h3]
      have hx : e x = (x 0, Fin.tail x) := rfl
      by_cases hxA : x 0 ∈ A
      · by_cases hxB : Fin.tail x ∈ B
        · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxB,
            Set.indicator_of_mem (by rw [hx]; exact ⟨hxA, hxB⟩), e.symm_apply_apply]
          simp
        · have hn : e x ∉ A ×ˢ B := by rw [hx]; exact fun h => hxB h.2
          rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hn, mul_zero, inner_zero_left]
      · have hn : e x ∉ A ×ˢ B := by rw [hx]; exact fun h => hxA h.1
        rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hn, zero_mul, inner_zero_left]
    rw [h1, hmp.integral_comp', integral_indicator (hA.prod hB)] at h0
    exact h0
  have h2 := hmp.quasiMeasurePreserving.ae hzero
  ext1
  filter_upwards [h2, Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin (m + 1) => μ)] with x h3 h4
  rw [h4]
  simpa using h3

/-- Two operators that agree on all products `f ⊗ F` are equal. -/
theorem ext_tensor {m : ℕ} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] {A B : HN μ (m + 1) →L[ℂ] G}
    (h : ∀ (f : Lp ℂ 2 μ) (F : HN μ m), A (tensorWith μ m f F) = B (tensorWith μ m f F)) :
    A = B := by
  have h1 : ∀ y, A.adjoint y = B.adjoint y := fun y => by
    rw [← sub_eq_zero]
    refine eq_zero_of_tensor μ fun f F => ?_
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, h, sub_self]
  ext1 x
  refine ext_inner_right ℂ fun y => ?_
  rw [← ContinuousLinearMap.adjoint_inner_right, h1, ContinuousLinearMap.adjoint_inner_right]

/-! ### Relations between the operators `T_f` and their adjoints -/

theorem adjoint_tensor_tensor {m : ℕ} (f g : Lp ℂ 2 μ) (F : HN μ m) :
    (tensorWith μ m f).adjoint (tensorWith μ m g F) = ⟪f, g⟫_ℂ • F := by
  refine ext_inner_left ℂ fun G => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, tensorWith_inner, inner_smul_right]

theorem adjoint_tensor_swap {m : ℕ} (f g : Lp ℂ 2 μ) (F : HN μ (m + 1)) :
    (tensorWith μ (m + 1) f).adjoint
        (relabel μ (m + 2) (Equiv.swap 0 1) (tensorWith μ (m + 1) g F)) =
      tensorWith μ m g ((tensorWith μ m f).adjoint F) := by
  have h : (tensorWith μ (m + 1) f).adjoint ∘L relabel μ (m + 2) (Equiv.swap 0 1) ∘L
      tensorWith μ (m + 1) g = tensorWith μ m g ∘L (tensorWith μ m f).adjoint := by
    refine ext_tensor μ fun k K => ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [relabel_swap_tensor, adjoint_tensor_tensor, adjoint_tensor_tensor, map_smul]
  exact congrArg (fun A : HN μ (m + 1) →L[ℂ] HN μ (m + 1) => A F) h

theorem adjoint_tensor_relabel {m : ℕ} (f : Lp ℂ 2 μ) (σ : Equiv.Perm (Fin m))
    (F : HN μ (m + 1)) :
    (tensorWith μ m f).adjoint (relabel μ (m + 1) (permTail σ) F) =
      relabel μ m σ ((tensorWith μ m f).adjoint F) := by
  refine ext_inner_left ℂ fun G => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
    relabel_adjoint, permTail_inv, ← tensorWith_relabel, ← ContinuousLinearMap.adjoint_inner_right,
    ← relabel_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem isBosonic_adjoint_tensor {m : ℕ} (f : Lp ℂ 2 μ) {F : HN μ (m + 1)} (h : IsBosonic μ F) :
    IsBosonic μ ((tensorWith μ m f).adjoint F) := by
  intro σ
  rw [← adjoint_tensor_relabel, h]

/-- The symmetrised product with a symmetric function is the average over the position of the
new particle. -/
theorem symmetrize_tensor {m : ℕ} (f : Lp ℂ 2 μ) {F : HN μ m} (h : IsBosonic μ F) :
    ((m + 1 : ℕ) : ℂ) • symmetrize μ (m + 1) (tensorWith μ m f F) =
      ∑ p : Fin (m + 1), relabel μ (m + 1) (Equiv.swap 0 p) (tensorWith μ m f F) := by
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have h1 : ∑ σ : Equiv.Perm (Fin (m + 1)), relabel μ (m + 1) σ (tensorWith μ m f F) =
      (m.factorial : ℂ) •
        ∑ p : Fin (m + 1), relabel μ (m + 1) (Equiv.swap 0 p) (tensorWith μ m f F) := by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h2 : ∀ σ : Equiv.Perm (Fin m), relabel μ (m + 1) (Equiv.Perm.decomposeFin.symm (p, σ))
        (tensorWith μ m f F) = relabel μ (m + 1) (Equiv.swap 0 p) (tensorWith μ m f F) := by
      intro σ
      rw [decomposeFin_eq, ← relabel_comp, ← tensorWith_relabel, h σ]
    rw [Finset.sum_congr rfl fun σ _ => h2 σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [symmetrize_apply, h1, smul_smul, smul_smul, Nat.factorial_succ, Nat.cast_mul]
  rw [mul_inv, mul_inv_cancel_left₀ hm, inv_mul_cancel₀ hfac, one_smul]

theorem swap_succ_eq {m : ℕ} (j : Fin (m + 1)) :
    Equiv.swap (0 : Fin (m + 2)) j.succ =
      permTail (Equiv.swap 0 j) * Equiv.swap 0 1 * permTail (Equiv.swap 0 j) := by
  have h1 : permTail (Equiv.swap 0 j) * Equiv.swap 0 1 * (permTail (Equiv.swap 0 j))⁻¹ =
      Equiv.swap (0 : Fin (m + 2)) j.succ := by
    rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right, permTail_zero, ← Fin.succ_zero_eq_one,
      permTail_succ, Equiv.swap_apply_left]
  rw [← h1, permTail_inv, Equiv.swap_inv]

/-- The commutation relation before normalisation. -/
theorem adjoint_symmetrize_tensor {m : ℕ} (f g : Lp ℂ 2 μ) {F : HN μ (m + 1)}
    (h : IsBosonic μ F) :
    ((m + 2 : ℕ) : ℂ) • (tensorWith μ (m + 1) f).adjoint
        (symmetrize μ (m + 2) (tensorWith μ (m + 1) g F)) =
      ⟪f, g⟫_ℂ • F + ((m + 1 : ℕ) : ℂ) •
        symmetrize μ (m + 1) (tensorWith μ m g ((tensorWith μ m f).adjoint F)) := by
  rw [← map_smul, symmetrize_tensor μ g h, Fin.sum_univ_succ, map_add, map_sum,
    symmetrize_tensor μ g (isBosonic_adjoint_tensor μ f h)]
  congr 1
  · rw [Equiv.swap_self]
    change (tensorWith μ (m + 1) f).adjoint (relabel μ (m + 2) 1 _) = _
    rw [relabel_one, adjoint_tensor_tensor]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [swap_succ_eq, ← relabel_comp, ← relabel_comp, ← tensorWith_relabel, h,
      adjoint_tensor_relabel, adjoint_tensor_swap]

/-! ### Orthonormal families and bases of orbitals -/

/-- The product with a normalised orbital, as an isometry. -/
def tensorIso (m : ℕ) {f : Lp ℂ 2 μ} (hf : ‖f‖ = 1) : HN μ m →ₗᵢ[ℂ] HN μ (m + 1) where
  toLinearMap := (tensorWith μ m f).toLinearMap
  norm_map' := fun F => by
    change ‖tensorWith μ m f F‖ = ‖F‖
    rw [norm_tensorWith, hf, one_mul]

theorem orthogonalFamily_tensor {ι : Type*} {e : ι → Lp ℂ 2 μ} (he : Orthonormal ℂ e) (m : ℕ) :
    OrthogonalFamily ℂ (fun _ : ι => HN μ m) fun i => tensorIso μ m (he.1 i) := by
  intro i j hij F G
  change ⟪tensorWith μ m (e i) F, tensorWith μ m (e j) G⟫_ℂ = 0
  rw [tensorWith_inner, he.2 hij, zero_mul]

/-- Bessel's inequality in the first particle. -/
theorem sum_adjoint_tensor_le {ι : Type*} {e : ι → Lp ℂ 2 μ} (he : Orthonormal ℂ e) {m : ℕ}
    (G : HN μ (m + 1)) (s : Finset ι) :
    ∑ i ∈ s, ‖(tensorWith μ m (e i)).adjoint G‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  set S := ∑ i ∈ s, tensorWith μ m (e i) ((tensorWith μ m (e i)).adjoint G) with hS
  have h1 : ‖S‖ ^ 2 = ∑ i ∈ s, ‖(tensorWith μ m (e i)).adjoint G‖ ^ 2 :=
    (orthogonalFamily_tensor μ he m).norm_sum (fun i => (tensorWith μ m (e i)).adjoint G) s
  have h2 : ⟪S, G⟫_ℂ = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, hS, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp
  have h3 : ‖S‖ ^ 2 ≤ ‖S‖ * ‖G‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) S G
    rwa [h2, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at this
  have h4 : ‖S‖ ≤ ‖G‖ := by
    rcases (norm_nonneg S).eq_or_lt with h0 | h0
    · rw [← h0]; exact norm_nonneg _
    · rw [pow_two] at h3
      exact le_of_mul_le_mul_left h3 h0
  rw [← h1]
  gcongr

omit [SigmaFinite μ] in
theorem eq_zero_of_basis {ι : Type*} (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) {w : Lp ℂ 2 μ}
    (h : ∀ i, ⟪e i, w⟫_ℂ = 0) : w = 0 := by
  have h1 := e.hasSum_repr w
  have h2 : (fun i => e.repr w i • e i) = fun _ => 0 := by
    funext i
    rw [e.repr_apply_apply, h i, zero_smul]
  rw [h2] at h1
  exact h1.unique hasSum_zero

/-- The resolution of the identity in the first particle. -/
theorem hasSum_adjoint_tensor {ι : Type*} (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) {m : ℕ}
    (F G : HN μ (m + 1)) :
    HasSum (fun i => ⟪(tensorWith μ m (e i)).adjoint F, (tensorWith μ m (e i)).adjoint G⟫_ℂ)
      ⟪F, G⟫_ℂ := by
  have hV := orthogonalFamily_tensor μ e.orthonormal m
  have hsum : IsHilbertSum ℂ (fun _ : ι => HN μ m) fun i => tensorIso μ m (e.orthonormal.1 i) := by
    refine IsHilbertSum.mk hV ?_
    rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro K hK
    rw [Submodule.mem_orthogonal] at hK
    refine eq_zero_of_tensor μ fun f F => ?_
    have h0 : (tensorLeft μ F).adjoint K = 0 := by
      refine eq_zero_of_basis μ e fun i => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact hK _ (Submodule.mem_iSup_of_mem i ⟨F, rfl⟩)
    rw [← tensorLeft_apply, ← ContinuousLinearMap.adjoint_inner_right, h0, inner_zero_right]
  set U := hsum.linearIsometryEquiv with hU
  have hcoord : ∀ (K : HN μ (m + 1)) (i : ι), U K i = (tensorWith μ m (e i)).adjoint K := by
    intro K i
    refine ext_inner_left ℂ fun F => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 := hsum.hasSum_linearIsometryEquiv_symm (U K)
    rw [← hU, U.symm_apply_apply] at h1
    have h2 := h1.mapL (innerSL ℂ (tensorWith μ m (e i) F))
    rw [innerSL_apply_apply] at h2
    refine (h2.unique ?_).symm
    have h3 := hasSum_single (f := fun j => (innerSL ℂ (tensorWith μ m (e i) F))
      (tensorIso μ m (e.orthonormal.1 j) (U K j))) i (fun j hj => ?_)
    · convert h3 using 1
      change _ = ⟪tensorWith μ m (e i) F, tensorWith μ m (e i) (U K i)⟫_ℂ
      rw [tensorWith_inner, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
      simp
    · change ⟪tensorWith μ m (e i) F, tensorWith μ m (e j) (U K j)⟫_ℂ = 0
      rw [tensorWith_inner, e.orthonormal.2 hj.symm, zero_mul]
  have h := lp.hasSum_inner (𝕜 := ℂ) (U F) (U G)
  rw [U.inner_map_map] at h
  simpa only [hcoord] using h

/-- A family of orbitals that is complete among the functions supported in `I` is complete in
the first particle among the functions supported where the first particle lies in `I`. -/
theorem eq_zero_of_complete {ι : Type*} {c : ι → Lp ℂ 2 μ} {I : Set X} (hI : MeasurableSet I)
    (hc : ∀ w : Lp ℂ 2 μ, (∀ᵐ x ∂μ, x ∉ I → w x = 0) → (∀ i, ⟪c i, w⟫_ℂ = 0) → w = 0)
    {m : ℕ} {G : HN μ (m + 1)}
    (hG : ∀ᵐ x ∂(Measure.pi fun _ : Fin (m + 1) => μ), x 0 ∉ I → G x = 0)
    (h : ∀ i, (tensorWith μ m (c i)).adjoint G = 0) : G = 0 := by
  refine eq_zero_of_tensor μ fun f F => ?_
  set w := (tensorLeft μ F).adjoint G with hw
  suffices h0 : w = 0 by
    rw [← tensorLeft_apply, ← ContinuousLinearMap.adjoint_inner_right, ← hw, h0, inner_zero_right]
  refine hc w ?_ fun i => ?_
  · set k : Lp ℂ 2 μ := cut Iᶜ hI.compl w with hk
    have h1 : ⟪k, w⟫_ℂ = 0 := by
      rw [hw, ContinuousLinearMap.adjoint_inner_right, tensorLeft_apply, L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [tensorWith_coe μ m k F, hG, eval_ae μ 0 (cut_coe Iᶜ hI.compl w)]
        with x h1 h2 h3
      rw [h1, hk, h3, Pi.zero_apply]
      by_cases hx : x 0 ∈ I
      · have hn : x 0 ∉ Iᶜ := fun h => h hx
        rw [Set.indicator_of_notMem hn, zero_mul, inner_zero_left]
      · rw [h2 hx, inner_zero_right]
    have h2 : ⟪k, k⟫_ℂ = ⟪k, w⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [cut_coe Iᶜ hI.compl w] with x hx
      rw [hk, hx]
      by_cases hxI : x ∈ Iᶜ
      · rw [Set.indicator_of_mem hxI]
      · rw [Set.indicator_of_notMem hxI, inner_zero_left, inner_zero_left]
    have h3 : k = 0 := by rwa [h1, inner_self_eq_zero] at h2
    filter_upwards [cut_coe Iᶜ hI.compl w, Lp.coeFn_zero ℂ 2 μ] with x h4 h5 hx
    rw [← hk, h3, h5, Set.indicator_of_mem hx] at h4
    exact h4.symm
  · rw [hw, ContinuousLinearMap.adjoint_inner_right, tensorLeft_apply,
      ← ContinuousLinearMap.adjoint_inner_right, h i, inner_zero_right]

end LandauDrag
