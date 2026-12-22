-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock

@[expose] public section

/-!
# Tensor powers of an orbital

The powers `z^{⊗m}` in the space of `m`-particle functions, their inner products, their
derivatives in `z`, and the action of annihilation and creation operators on them.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.FreeTensor

/-- The class of a function that agrees almost everywhere with a given class. -/
theorem toL2_eq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {g : Y → ℂ} {F : Lp ℂ 2 ν}
    (h : (F : Y → ℂ) =ᵐ[ν] g) : toL2 ν g = F := by
  have hg : MemLp g 2 ν := (memLp_congr_ae h).1 (Lp.memLp F)
  rw [toL2, dite_eq_left hg]
  ext1
  exact hg.coeFn_toLp.trans h.symm

theorem toL2_coe {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {g : Y → ℂ} (h : MemLp g 2 ν) :
    (toL2 ν g : Y → ℂ) =ᵐ[ν] g := by
  rw [toL2, dite_eq_left h]
  exact h.coeFn_toLp

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Evaluation at the first particle respects null sets. -/
theorem head_quasi (m : ℕ) :
    QuasiMeasurePreserving (fun x : Fin (m + 1) → X => x 0)
      (Measure.pi fun _ : Fin (m + 1) => μ) μ :=
  Measure.quasiMeasurePreserving_eval (fun _ : Fin (m + 1) => μ) 0

theorem tensorWith_add_left (m : ℕ) (f g : Lp ℂ 2 μ) :
    tensorWith μ m (f + g) = tensorWith μ m f + tensorWith μ m g := by
  ext1 F
  rw [_root_.add_apply]
  ext1
  filter_upwards [tensorWith_coe μ m (f + g) F, tensorWith_coe μ m f F, tensorWith_coe μ m g F,
    Lp.coeFn_add (tensorWith μ m f F) (tensorWith μ m g F),
    (head_quasi μ m).ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, add_mul]

theorem tensorWith_smul_left (m : ℕ) (c : ℂ) (f : Lp ℂ 2 μ) :
    tensorWith μ m (c • f) = c • tensorWith μ m f := by
  ext1 F
  rw [_root_.smul_apply]
  ext1
  filter_upwards [tensorWith_coe μ m (c • f) F, tensorWith_coe μ m f F,
    Lp.coeFn_smul c (tensorWith μ m f F), (head_quasi μ m).ae (Lp.coeFn_smul c f)]
    with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem norm_tensorWith_le (m : ℕ) (f : Lp ℂ 2 μ) : ‖tensorWith μ m f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- The tensor product as a bounded bilinear map. -/
def tens (m : ℕ) : Lp ℂ 2 μ →L[ℂ] HN μ m →L[ℂ] HN μ (m + 1) :=
  LinearMap.mkContinuous
    { toFun := tensorWith μ m
      map_add' := tensorWith_add_left μ m
      map_smul' := tensorWith_smul_left μ m } 1 fun f => by
    rw [one_mul]; exact norm_tensorWith_le μ m f

theorem tens_apply (m : ℕ) (f : Lp ℂ 2 μ) : tens μ m f = tensorWith μ m f := rfl

instance isProbabilityMeasure_zero : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => μ) := by
  rw [Measure.pi_of_empty]
  infer_instance

/-- The tensor power `z^{⊗m}`. -/
def pow (z : Lp ℂ 2 μ) : (m : ℕ) → HN μ m
  | 0 => toL2 _ fun _ => 1
  | m + 1 => tensorWith μ m z (pow z m)

theorem pow_succ (z : Lp ℂ 2 μ) (m : ℕ) : pow μ z (m + 1) = tensorWith μ m z (pow μ z m) := rfl

theorem pow_coe (z : Lp ℂ 2 μ) (m : ℕ) :
    (pow μ z m : (Fin m → X) → ℂ) =ᵐ[Measure.pi fun _ : Fin m => μ] fun x => ∏ j, z (x j) := by
  induction m with
  | zero =>
    have h : MemLp (fun _ : Fin 0 → X => (1 : ℂ)) 2 (Measure.pi fun _ : Fin 0 => μ) :=
      memLp_const 1
    filter_upwards [toL2_coe h] with x hx
    rw [pow, hx, Fin.prod_univ_zero]
  | succ m ih =>
    filter_upwards [tensorWith_coe μ m z (pow μ z m), (tail_quasi μ m).ae ih] with x h1 h2
    rw [pow, h1, h2, Fin.prod_univ_succ]
    rfl

theorem toL2_prod (z : Lp ℂ 2 μ) (m : ℕ) :
    (toL2 (Measure.pi fun _ : Fin m => μ) fun x => ∏ j, z (x j)) = pow μ z m :=
  toL2_eq (pow_coe μ z m)

theorem inner_tensorWith (m : ℕ) (f g : Lp ℂ 2 μ) (F G : HN μ m) :
    ⟪tensorWith μ m f F, tensorWith μ m g G⟫_ℂ = ⟪f, g⟫_ℂ * ⟪F, G⟫_ℂ := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
  rw [← hmp.integral_comp']
  refine integral_congr_ae ?_
  filter_upwards [tensorWith_coe μ m f F, tensorWith_coe μ m g G] with x h1 h2
  rw [h1, h2]
  change _ = ⟪f (x 0), g (x 0)⟫_ℂ * ⟪F (Fin.tail x), G (Fin.tail x)⟫_ℂ
  simp only [RCLike.inner_apply, map_mul]
  ring

theorem inner_pow (z w : Lp ℂ 2 μ) (m : ℕ) : ⟪pow μ z m, pow μ w m⟫_ℂ = ⟪z, w⟫_ℂ ^ m := by
  induction m with
  | zero =>
    have h : MemLp (fun _ : Fin 0 → X => (1 : ℂ)) 2 (Measure.pi fun _ : Fin 0 => μ) :=
      memLp_const 1
    rw [pow_zero, pow, pow, L2.inner_def]
    calc _ = ∫ _ : Fin 0 → X, (1 : ℂ) ∂(Measure.pi fun _ : Fin 0 => μ) := by
          refine integral_congr_ae ?_
          filter_upwards [toL2_coe h] with x hx
          rw [hx]; simp
      _ = 1 := by simp
  | succ m ih => rw [pow_succ, pow_succ, inner_tensorWith, ih, _root_.pow_succ, mul_comm]

/-- The adjoint of the tensor product contracts the first particle. -/
theorem adjoint_tensorWith (m : ℕ) (f g : Lp ℂ 2 μ) (G : HN μ m) :
    (tensorWith μ m f).adjoint (tensorWith μ m g G) = ⟪f, g⟫_ℂ • G := by
  refine ext_inner_left ℂ fun F => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_tensorWith, inner_smul_right]

/-! ### Relabelling and symmetrisation -/

theorem isBosonic_pow (z : Lp ℂ 2 μ) (m : ℕ) : IsBosonic μ (pow μ z m) := by
  intro σ
  ext1
  filter_upwards [relabel_coe μ m σ (pow μ z m), pow_coe μ z m,
    (measurePreserving_relabel μ m σ).quasiMeasurePreserving.ae (pow_coe μ z m)] with x h1 h2 h3
  rw [h1, h3, h2]
  exact Equiv.prod_comp σ fun j => z (x j)

theorem relabel_relabel (m : ℕ) (σ τ : Equiv.Perm (Fin m)) (F : HN μ m) :
    relabel μ m σ (relabel μ m τ F) = relabel μ m (σ * τ) F := by
  ext1
  filter_upwards [relabel_coe μ m σ (relabel μ m τ F), relabel_coe μ m (σ * τ) F,
    (measurePreserving_relabel μ m σ).quasiMeasurePreserving.ae (relabel_coe μ m τ F)]
    with x h1 h2 h3
  rw [h1, h3, h2]
  rfl

theorem symmetrize_apply (m : ℕ) (F : HN μ m) :
    symmetrize μ m F = ((m.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin m), relabel μ m σ F := by
  rw [symmetrize, _root_.smul_apply, _root_.sum_apply]

theorem symmetrize_of_bosonic {m : ℕ} {F : HN μ m} (h : IsBosonic μ F) :
    symmetrize μ m F = F := by
  rw [symmetrize_apply, Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)), one_smul]

theorem symmetrize_relabel (m : ℕ) (τ : Equiv.Perm (Fin m)) (F : HN μ m) :
    symmetrize μ m (relabel μ m τ F) = symmetrize μ m F := by
  rw [symmetrize_apply, symmetrize_apply]
  congr 1
  simp_rw [relabel_relabel]
  exact Equiv.sum_comp (Equiv.mulRight τ) fun σ => relabel μ m σ F

theorem isBosonic_symmetrize (m : ℕ) (F : HN μ m) : IsBosonic μ (symmetrize μ m F) := by
  intro τ
  rw [symmetrize_apply, map_smul, map_sum]
  congr 1
  simp_rw [relabel_relabel]
  exact Equiv.sum_comp (Equiv.mulLeft τ) fun σ => relabel μ m σ F

theorem inner_relabel (m : ℕ) (σ : Equiv.Perm (Fin m)) (F G : HN μ m) :
    ⟪relabel μ m σ F, relabel μ m σ G⟫_ℂ = ⟪F, G⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Fin m → X => fun i => x (σ i))
    (measurePreserving_relabel μ m σ)).inner_map_map F G

theorem relabel_one (m : ℕ) (F : HN μ m) : relabel μ m 1 F = F := by
  ext1
  filter_upwards [relabel_coe μ m 1 F] with x h1
  rw [h1]
  rfl

theorem inner_relabel_left (m : ℕ) (σ : Equiv.Perm (Fin m)) (F G : HN μ m) :
    ⟪relabel μ m σ F, G⟫_ℂ = ⟪F, relabel μ m σ⁻¹ G⟫_ℂ := by
  rw [← inner_relabel μ m σ⁻¹ (relabel μ m σ F) G, relabel_relabel, inv_mul_cancel, relabel_one]

theorem inner_symmetrize_left (m : ℕ) (F G : HN μ m) :
    ⟪symmetrize μ m F, G⟫_ℂ = ⟪F, symmetrize μ m G⟫_ℂ := by
  rw [symmetrize_apply, symmetrize_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  congr 1
  · simp
  · simp_rw [inner_relabel_left]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) fun σ => ⟪F, relabel μ m σ G⟫_ℂ

theorem symmetrize_adjoint (m : ℕ) : (symmetrize μ m).adjoint = symmetrize μ m := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  exact inner_symmetrize_left μ m

theorem norm_relabel (m : ℕ) (σ : Equiv.Perm (Fin m)) (F : HN μ m) :
    ‖relabel μ m σ F‖ = ‖F‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Fin m → X => fun i => x (σ i))
    (measurePreserving_relabel μ m σ)).norm_map F

theorem norm_symmetrize_le (m : ℕ) (F : HN μ m) : ‖symmetrize μ m F‖ ≤ ‖F‖ := by
  rw [symmetrize_apply, norm_smul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos m))]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_relabel]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- A relabelling of `m` particles, extended to a relabelling of `m + 1` particles that fixes the
first one. -/
def lift {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ)

theorem lift_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) : lift σ 0 = 0 := by
  simp [lift]

theorem lift_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : Fin m) : lift σ j.succ = (σ j).succ := by
  simp [lift]

theorem tensorWith_relabel (m : ℕ) (σ : Equiv.Perm (Fin m)) (f : Lp ℂ 2 μ) (F : HN μ m) :
    tensorWith μ m f (relabel μ m σ F) = relabel μ (m + 1) (lift σ) (tensorWith μ m f F) := by
  ext1
  filter_upwards [tensorWith_coe μ m f (relabel μ m σ F),
    relabel_coe μ (m + 1) (lift σ) (tensorWith μ m f F),
    (measurePreserving_relabel μ (m + 1) (lift σ)).quasiMeasurePreserving.ae
      (tensorWith_coe μ m f F), (tail_quasi μ m).ae (relabel_coe μ m σ F)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, lift_zero]
  congr 2

theorem symmetrize_tensorWith_symmetrize (m : ℕ) (f : Lp ℂ 2 μ) (F : HN μ m) :
    symmetrize μ (m + 1) (tensorWith μ m f (symmetrize μ m F)) =
      symmetrize μ (m + 1) (tensorWith μ m f F) := by
  rw [symmetrize_apply μ m, map_smul, map_smul, map_sum, map_sum]
  simp_rw [tensorWith_relabel, symmetrize_relabel]
  rw [Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)), one_smul]

theorem tensorWith_swap (m : ℕ) (f g : Lp ℂ 2 μ) (F : HN μ m) :
    tensorWith μ (m + 1) f (tensorWith μ m g F) =
      relabel μ (m + 2) (Equiv.swap 0 1) (tensorWith μ (m + 1) g (tensorWith μ m f F)) := by
  ext1
  have hq := (measurePreserving_relabel μ (m + 2) (Equiv.swap 0 1)).quasiMeasurePreserving
  filter_upwards [tensorWith_coe μ (m + 1) f (tensorWith μ m g F),
    relabel_coe μ (m + 2) (Equiv.swap 0 1) (tensorWith μ (m + 1) g (tensorWith μ m f F)),
    hq.ae (tensorWith_coe μ (m + 1) g (tensorWith μ m f F)),
    (tail_quasi μ (m + 1)).ae (tensorWith_coe μ m g F),
    hq.ae ((tail_quasi μ (m + 1)).ae (tensorWith_coe μ m f F))] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]
  have e1 : (Fin.tail fun i => x (Equiv.swap (0 : Fin (m + 2)) 1 i)) 0 = x 0 := by
    change x (Equiv.swap (0 : Fin (m + 2)) 1 1) = x 0
    rw [Equiv.swap_apply_right]
  have e2 : Fin.tail (Fin.tail fun i => x (Equiv.swap (0 : Fin (m + 2)) 1 i)) =
      Fin.tail (Fin.tail x) := by
    ext j
    change x (Equiv.swap (0 : Fin (m + 2)) 1 j.succ.succ) = x j.succ.succ
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
    intro h
    exact Fin.succ_ne_zero j (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
  rw [e1, e2, Equiv.swap_apply_left]
  change f (x 0) * (g (x 1) * _) = g (x 1) * (f (x 0) * _)
  ring

theorem symmetrize_swap (m : ℕ) (f g : Lp ℂ 2 μ) (F : HN μ m) :
    symmetrize μ (m + 2) (tensorWith μ (m + 1) f (tensorWith μ m g F)) =
      symmetrize μ (m + 2) (tensorWith μ (m + 1) g (tensorWith μ m f F)) := by
  rw [tensorWith_swap, symmetrize_relabel]

/-! ### Annihilation and creation on powers -/

theorem ann_of_bosonic (f : Lp ℂ 2 μ) (m : ℕ) {F : HN μ (m + 1)} (h : IsBosonic μ F) :
    ann μ f m F = ((√(m + 1) : ℝ) : ℂ) • (tensorWith μ m f).adjoint F := by
  rw [ann, _root_.smul_apply, ContinuousLinearMap.comp_apply, symmetrize_of_bosonic μ h]

theorem ann_pow (u z : Lp ℂ 2 μ) (m : ℕ) :
    ann μ u m (pow μ z (m + 1)) = (((√(m + 1) : ℝ) : ℂ) * ⟪u, z⟫_ℂ) • pow μ z m := by
  rw [ann_of_bosonic μ u m (isBosonic_pow μ z (m + 1)), pow_succ, adjoint_tensorWith, smul_smul]

theorem cre_apply (u : Lp ℂ 2 μ) (m : ℕ) (F : HN μ m) :
    cre μ u m F = ((√(m + 1) : ℝ) : ℂ) • symmetrize μ (m + 1) (tensorWith μ m u F) := by
  refine ext_inner_left ℂ fun G => ?_
  rw [cre, ContinuousLinearMap.adjoint_inner_right, ann, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    inner_symmetrize_left, inner_smul_right, Complex.conj_ofReal]

/-- The derivative of `z ↦ z^{⊗m}` in the direction `u`. -/
def dpow (z u : Lp ℂ 2 μ) : (m : ℕ) → HN μ m
  | 0 => 0
  | m + 1 => tensorWith μ m z (dpow z u m) + tensorWith μ m u (pow μ z m)

theorem hasDerivAt_pow {γ : ℂ → Lp ℂ 2 μ} {u : Lp ℂ 2 μ} {s : ℂ} (h : HasDerivAt γ u s) (m : ℕ) :
    HasDerivAt (fun t => pow μ (γ t) m) (dpow μ (γ s) u m) s := by
  induction m with
  | zero => exact hasDerivAt_const s _
  | succ m ih =>
    exact (tens μ m).hasDerivAt_of_bilinear (u := γ) (v := fun t => pow μ (γ t) m)
      (fun _ => h) (fun _ => ih)

omit [SigmaFinite μ] in
theorem hasDerivAt_line (z u : Lp ℂ 2 μ) (s : ℂ) : HasDerivAt (fun t : ℂ => z + t • u) u s := by
  simpa using ((hasDerivAt_id s).smul_const u).const_add z

theorem isBosonic_dpow (z u : Lp ℂ 2 μ) (m : ℕ) : IsBosonic μ (dpow μ z u m) := by
  intro σ
  have h1 := hasDerivAt_pow μ (hasDerivAt_line μ z u 0) m
  have h2 := (relabel μ m σ).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h1
  have h3 : (relabel μ m σ : HN μ m → HN μ m) ∘ (fun t : ℂ => pow μ (z + t • u) m) =
      fun t : ℂ => pow μ (z + t • u) m := by
    funext t
    exact isBosonic_pow μ (z + t • u) m σ
  rw [h3] at h2
  have h4 := h2.unique h1
  rwa [zero_smul, add_zero] at h4

theorem symmetrize_dpow (z u : Lp ℂ 2 μ) (m : ℕ) :
    symmetrize μ (m + 1) (dpow μ z u (m + 1)) =
      ((m + 1 : ℕ) : ℂ) • symmetrize μ (m + 1) (tensorWith μ m u (pow μ z m)) := by
  induction m with
  | zero => simp [dpow]
  | succ m ih =>
    rw [dpow, map_add, ← symmetrize_tensorWith_symmetrize, ih, map_smul, map_smul,
      symmetrize_tensorWith_symmetrize, symmetrize_swap, ← pow_succ]
    push_cast
    module

theorem dpow_succ_eq (z u : Lp ℂ 2 μ) (m : ℕ) :
    dpow μ z u (m + 1) = ((√(m + 1) : ℝ) : ℂ) • cre μ u m (pow μ z m) := by
  rw [← symmetrize_of_bosonic μ (isBosonic_dpow μ z u (m + 1)), symmetrize_dpow, cre_apply,
    smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

/-! ### Exponential vectors -/

/-- The component `z^{⊗m} / √(m!)` of the exponential vector. -/
def expo (z : Lp ℂ 2 μ) (m : ℕ) : HN μ m := (((√(m.factorial))⁻¹ : ℝ) : ℂ) • pow μ z m

theorem sqrt_factorial_succ (m : ℕ) :
    √((m + 1).factorial : ℝ) = √(m + 1) * √(m.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), Nat.cast_succ]

theorem ann_expo (u z : Lp ℂ 2 μ) (m : ℕ) :
    ann μ u m (expo μ z (m + 1)) = ⟪u, z⟫_ℂ • expo μ z m := by
  rw [expo, map_smul, ann_pow, expo, smul_smul, smul_smul, sqrt_factorial_succ]
  congr 1
  have h1 : (√((m : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : (√(m.factorial : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h1' : ((√((m : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
  have h2' : ((√(m.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
  push_cast
  field_simp

/-- The derivative of the exponential vector at `z` in the direction `u`. -/
def dexpo (z u : Lp ℂ 2 μ) : (m : ℕ) → HN μ m
  | 0 => 0
  | m + 1 => cre μ u m (expo μ z m)

theorem dexpo_eq (z u : Lp ℂ 2 μ) (m : ℕ) :
    dexpo μ z u m = (((√(m.factorial))⁻¹ : ℝ) : ℂ) • dpow μ z u m := by
  cases m with
  | zero => rw [dexpo, dpow, smul_zero]
  | succ m =>
    rw [dexpo, dpow_succ_eq, expo, map_smul, smul_smul, sqrt_factorial_succ, ← Complex.ofReal_mul]
    congr 2
    have h1 : (√((m : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp

theorem hasDerivAt_expo {γ : ℂ → Lp ℂ 2 μ} {u : Lp ℂ 2 μ} {s : ℂ} (h : HasDerivAt γ u s)
    (m : ℕ) : HasDerivAt (fun t => expo μ (γ t) m) (dexpo μ (γ s) u m) s := by
  rw [dexpo_eq]
  exact (hasDerivAt_pow μ h m).const_smul ((((√(m.factorial))⁻¹ : ℝ) : ℂ))

theorem inner_expo (z w : Lp ℂ 2 μ) (m : ℕ) :
    ⟪expo μ z m, expo μ w m⟫_ℂ = ⟪z, w⟫_ℂ ^ m / (m.factorial : ℂ) := by
  rw [expo, expo, inner_smul_left, inner_smul_right, inner_pow, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity), div_eq_inv_mul]
  push_cast
  rfl

end LandauDrag.FreeTensor
