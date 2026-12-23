-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.BoxInputs
public import LandauDrag.Fock
public import LandauDrag.Targets.FockCosine

@[expose] public section

/-!
# Algebra of annihilation and creation operators

The commutation relations on symmetric functions, number bounds, and the coherent projection in
one orbital. These are the tools for the static Gaussian law (Section 2 of the paper).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

section General

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

theorem ann_apply (f : Lp ℂ 2 μ) (m : ℕ) (Ψ : HN μ (m + 1)) :
    ann μ f m Ψ = ((√(m + 1) : ℝ) : ℂ) • (tensorWith μ m f).adjoint (symmetrize μ (m + 1) Ψ) :=
  rfl

theorem ann_of_isBosonic (f : Lp ℂ 2 μ) (m : ℕ) {Ψ : HN μ (m + 1)} (h : IsBosonic μ Ψ) :
    ann μ f m Ψ = ((√(m + 1) : ℝ) : ℂ) • (tensorWith μ m f).adjoint Ψ := by
  rw [ann_apply, symmetrize_of_isBosonic μ h]

theorem cre_apply (f : Lp ℂ 2 μ) (m : ℕ) (Ψ : HN μ m) :
    cre μ f m Ψ = ((√(m + 1) : ℝ) : ℂ) • symmetrize μ (m + 1) (tensorWith μ m f Ψ) := by
  refine ext_inner_left ℂ fun G => ?_
  rw [cre, ContinuousLinearMap.adjoint_inner_right, ann_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ContinuousLinearMap.adjoint_inner_left]
  conv_rhs => rw [← symmetrize_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- The square of the normalisation factor. -/
theorem sqrt_mul_sqrt_cast (m : ℕ) :
    ((√(m + 1) : ℝ) : ℂ) * ((√(m + 1) : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

theorem isBosonic_smul {m : ℕ} (c : ℂ) {Ψ : HN μ m} (h : IsBosonic μ Ψ) :
    IsBosonic μ (c • Ψ) := fun σ => by rw [map_smul, h σ]

theorem isBosonic_zero (m : ℕ) : IsBosonic μ (0 : HN μ m) := fun σ => map_zero _

theorem isBosonic_ann (f : Lp ℂ 2 μ) (m : ℕ) (Ψ : HN μ (m + 1)) : IsBosonic μ (ann μ f m Ψ) := by
  rw [ann_apply]
  exact isBosonic_smul μ _ (isBosonic_adjoint_tensor μ f (isBosonic_symmetrize μ Ψ))

theorem isBosonic_cre (f : Lp ℂ 2 μ) (m : ℕ) (Ψ : HN μ m) : IsBosonic μ (cre μ f m Ψ) := by
  rw [cre_apply]
  exact isBosonic_smul μ _ (isBosonic_symmetrize μ _)

theorem symmetrize_eq_self {m : ℕ} {Ψ : HN μ m} (h : IsBosonic μ Ψ) : symmetrize μ m Ψ = Ψ :=
  symmetrize_of_isBosonic μ h

theorem ann_add (f g : Lp ℂ 2 μ) (m : ℕ) : ann μ (f + g) m = ann μ f m + ann μ g m := by
  ext1 Ψ
  refine ext_inner_left ℂ fun G => ?_
  rw [_root_.add_apply, ann_apply, ann_apply, ann_apply, ← smul_add, inner_smul_right,
    inner_smul_right, inner_add_right]
  simp only [ContinuousLinearMap.adjoint_inner_right]
  rw [tensorWith_add, inner_add_left]

theorem ann_smul (c : ℂ) (f : Lp ℂ 2 μ) (m : ℕ) : ann μ (c • f) m = conj c • ann μ f m := by
  ext1 Ψ
  refine ext_inner_left ℂ fun G => ?_
  rw [_root_.smul_apply, ann_apply, ann_apply, inner_smul_right, inner_smul_right,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, tensorWith_smul, inner_smul_left]
  ring

theorem norm_ann_le (f : Lp ℂ 2 μ) (m : ℕ) (Ψ : HN μ (m + 1)) :
    ‖ann μ f m Ψ‖ ≤ √(m + 1) * ‖f‖ * ‖Ψ‖ := by
  have h1 : ‖(tensorWith μ m f).adjoint‖ ≤ ‖f‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F =>
      (norm_tensorWith μ f F).le
  rw [ann_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact ((tensorWith μ m f).adjoint.le_of_opNorm_le h1 _).trans
    (mul_le_mul_of_nonneg_left (norm_symmetrize_le μ Ψ) (norm_nonneg _))

theorem norm_cre_le (f : Lp ℂ 2 μ) (m : ℕ) (Ψ : HN μ m) :
    ‖cre μ f m Ψ‖ ≤ √(m + 1) * ‖f‖ * ‖Ψ‖ := by
  rw [cre_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact (norm_symmetrize_le μ _).trans (norm_tensorWith μ f Ψ).le

theorem adjoint_tensor_comm (f g : Lp ℂ 2 μ) {m : ℕ} {Ψ : HN μ (m + 2)} (h : IsBosonic μ Ψ) :
    (tensorWith μ m f).adjoint ((tensorWith μ (m + 1) g).adjoint Ψ) =
      (tensorWith μ m g).adjoint ((tensorWith μ (m + 1) f).adjoint Ψ) := by
  refine ext_inner_left ℂ fun G => ?_
  simp only [ContinuousLinearMap.adjoint_inner_right]
  rw [← relabel_swap_tensor μ f g G]
  conv_lhs => rw [← h (Equiv.swap 0 1)]
  rw [relabel_inner]

/-- Annihilation operators commute. -/
theorem ann_ann (f g : Lp ℂ 2 μ) (m : ℕ) (Ψ : HN μ (m + 2)) :
    ann μ f m (ann μ g (m + 1) Ψ) = ann μ g m (ann μ f (m + 1) Ψ) := by
  rw [ann_of_isBosonic μ f m (isBosonic_ann μ g (m + 1) Ψ),
    ann_of_isBosonic μ g m (isBosonic_ann μ f (m + 1) Ψ), ann_apply, ann_apply, map_smul, map_smul,
    adjoint_tensor_comm μ f g (isBosonic_symmetrize μ Ψ)]

/-- The commutation relation `[a(f), a*(g)] = ⟨f, g⟩` on symmetric functions. -/
theorem ann_cre (f g : Lp ℂ 2 μ) (m : ℕ) {Ψ : HN μ (m + 1)} (h : IsBosonic μ Ψ) :
    ann μ f (m + 1) (cre μ g (m + 1) Ψ) = cre μ g m (ann μ f m Ψ) + ⟪f, g⟫_ℂ • Ψ := by
  rw [ann_of_isBosonic μ f (m + 1) (isBosonic_cre μ g (m + 1) Ψ), cre_apply, map_smul, smul_smul,
    sqrt_mul_sqrt_cast, adjoint_symmetrize_tensor μ f g h, cre_apply, ann_of_isBosonic μ f m h,
    map_smul, map_smul, smul_smul, sqrt_mul_sqrt_cast]
  exact add_comm _ _

theorem ann_cre_zero (f g : Lp ℂ 2 μ) (Ψ : HN μ 0) :
    ann μ f 0 (cre μ g 0 Ψ) = ⟪f, g⟫_ℂ • Ψ := by
  have h : IsBosonic μ (tensorWith μ 0 g Ψ) := fun σ => by
    have hσ : σ = 1 := Equiv.ext fun i => Subsingleton.elim (α := Fin 1) _ _
    rw [hσ, relabel_one]
  rw [ann_of_isBosonic μ f 0 (isBosonic_cre μ g 0 Ψ), cre_apply, map_smul, smul_smul,
    sqrt_mul_sqrt_cast, symmetrize_of_isBosonic μ h, adjoint_tensor_tensor]
  simp

theorem enorm_sq_eq_ofReal {G : Type*} [NormedAddCommGroup G] (x : G) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem norm_ann_sq (f : Lp ℂ 2 μ) (m : ℕ) (Ψ : HN μ (m + 1)) :
    ‖ann μ f m Ψ‖ ^ 2 =
      (m + 1) * ‖(tensorWith μ m f).adjoint (symmetrize μ (m + 1) Ψ)‖ ^ 2 := by
  rw [ann_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]

theorem ofReal_succ_mul (m : ℕ) (x : ℝ) :
    ENNReal.ofReal ((m + 1) * x) = (m + 1 : ℕ) * ENNReal.ofReal x := by
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
  push_cast
  rfl

/-- The occupations of an orthonormal family sum to at most the number of particles. -/
theorem tsum_ann_le {ι : Type*} {e : ι → Lp ℂ 2 μ} (he : Orthonormal ℂ e) (m : ℕ)
    (Ψ : HN μ (m + 1)) :
    ∑' i, ‖ann μ (e i) m Ψ‖ₑ ^ 2 ≤ (m + 1 : ℕ) * ‖Ψ‖ₑ ^ 2 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  simp_rw [enorm_sq_eq_ofReal, norm_ann_sq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← Finset.mul_sum, ofReal_succ_mul]
  gcongr
  exact (sum_adjoint_tensor_le μ he _ s).trans (by gcongr; exact norm_symmetrize_le μ Ψ)

/-- The occupations of an orthonormal basis sum to the number of particles. -/
theorem tsum_ann_eq {ι : Type*} (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (m : ℕ)
    {Ψ : HN μ (m + 1)} (h : IsBosonic μ Ψ) :
    ∑' i, ‖ann μ (e i) m Ψ‖ₑ ^ 2 = (m + 1 : ℕ) * ‖Ψ‖ₑ ^ 2 := by
  have h1 := hasSum_adjoint_tensor μ e Ψ Ψ
  simp only [inner_self_eq_norm_sq_to_K] at h1
  have h2 : HasSum (fun i => ‖(tensorWith μ m (e i)).adjoint Ψ‖ ^ 2) (‖Ψ‖ ^ 2) := by
    refine Complex.hasSum_ofReal.1 ?_
    simpa using h1
  simp_rw [enorm_sq_eq_ofReal, norm_ann_sq, symmetrize_of_isBosonic μ h, ofReal_succ_mul]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) h2.summable,
    h2.tsum_eq]

/-- Creation operators commute. -/
theorem cre_cre (f g : Lp ℂ 2 μ) (m : ℕ) (Ψ : HN μ m) :
    cre μ f (m + 1) (cre μ g m Ψ) = cre μ g (m + 1) (cre μ f m Ψ) := by
  refine ext_inner_left ℂ fun G => ?_
  rw [cre, cre, cre, cre, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, ann_ann]

end General

variable {L : ℝ} [Fact (0 < L)]

/-- The modes of a box are orthonormal. -/
theorem orthonormal_mode {E k : ℕ} (hE : 0 < E) (hL : L = E * k) {β : Fin 3 → ℕ}
    (hβ : ∀ b, β b < k) :
    Orthonormal ℂ fun q : Fin 3 → ℕ => mode (L := L) E β q := by
  classical
  rw [orthonormal_iff_ite]
  exact inner_mode_mode hE hL hβ

/-- The modes of a box span the functions that vanish outside the box. -/
theorem mode_complete {E k : ℕ} (hE : 0 < E) (hL : L = E * k) {β : Fin 3 → ℕ}
    (hβ : ∀ b, β b < k) {f : Lp ℂ 2 (volume : Measure (Torus L))}
    (hf : ∀ᵐ x, x ∉ cell L E β → f x = 0) (h : ∀ q, ⟪mode E β q, f⟫_ℂ = 0) : f = 0 :=
  mode_complete_aux hE hL hβ hf h

/-! ### Annihilation and creation on families -/

/-- Annihilation on families as a linear map. -/
def annL (u : Lp ℂ 2 (volume : Measure (Torus L))) : Family L →ₗ[ℂ] Family L where
  toFun := annF u
  map_add' Φ Ψ := funext fun m => (ann volume u m).map_add (Φ (m + 1)) (Ψ (m + 1))
  map_smul' c Φ := funext fun m => (ann volume u m).map_smul c (Φ (m + 1))

/-- Creation on families as a linear map. -/
def creL (u : Lp ℂ 2 (volume : Measure (Torus L))) : Family L →ₗ[ℂ] Family L where
  toFun := creF u
  map_add' Φ Ψ := funext fun m => by
    cases m with
    | zero => exact (add_zero (0 : H (L := L) 0)).symm
    | succ m => exact (cre volume u m).map_add (Φ m) (Ψ m)
  map_smul' c Φ := funext fun m => by
    cases m with
    | zero => exact (smul_zero (A := H (L := L) 0) c).symm
    | succ m => exact (cre volume u m).map_smul c (Φ m)

theorem annF_add (u : Lp ℂ 2 (volume : Measure (Torus L))) (Φ Ψ : Family L) :
    annF u (Φ + Ψ) = annF u Φ + annF u Ψ := (annL u).map_add Φ Ψ

theorem annF_smul (u : Lp ℂ 2 (volume : Measure (Torus L))) (c : ℂ) (Φ : Family L) :
    annF u (c • Φ) = c • annF u Φ := (annL u).map_smul c Φ

theorem creF_add (u : Lp ℂ 2 (volume : Measure (Torus L))) (Φ Ψ : Family L) :
    creF u (Φ + Ψ) = creF u Φ + creF u Ψ := (creL u).map_add Φ Ψ

theorem creF_smul (u : Lp ℂ 2 (volume : Measure (Torus L))) (c : ℂ) (Φ : Family L) :
    creF u (c • Φ) = c • creF u Φ := (creL u).map_smul c Φ

theorem creF_zero (u : Lp ℂ 2 (volume : Measure (Torus L))) :
    creF u (0 : Family L) = 0 := (creL u).map_zero

/-- Families of symmetric functions. -/
def IsBosF (Φ : Family L) : Prop := ∀ m, IsBosonic volume (Φ m)

variable {u g : Lp ℂ 2 (volume : Measure (Torus L))} {Φ Ψ : Family L}

theorem isBosF_annF (Φ : Family L) : IsBosF (annF u Φ) := fun m => isBosonic_ann _ u m (Φ (m + 1))

theorem isBosF_creF (Φ : Family L) : IsBosF (creF u Φ) := fun m => by
  cases m with
  | zero => exact isBosonic_zero _ 0
  | succ m => exact isBosonic_cre _ u m (Φ m)

theorem isBosF_annF_iter (h : IsBosF Φ) (j : ℕ) : IsBosF ((annF u)^[j] Φ) := by
  cases j with
  | zero => exact h
  | succ j => rw [Function.iterate_succ_apply']; exact isBosF_annF _

theorem isBosF_creF_iter (h : IsBosF Φ) (j : ℕ) : IsBosF ((creF u)^[j] Φ) := by
  cases j with
  | zero => exact h
  | succ j => rw [Function.iterate_succ_apply']; exact isBosF_creF _

theorem annF_annF (Φ : Family L) : annF g (annF u Φ) = annF u (annF g Φ) :=
  funext fun m => ann_ann volume g u m (Φ (m + 2))

theorem creF_apply_zero (Φ : Family L) : creF u Φ 0 = 0 := rfl

theorem creF_apply_succ (Φ : Family L) (m : ℕ) : creF u Φ (m + 1) = cre volume u m (Φ m) := rfl

theorem annF_apply (Φ : Family L) (m : ℕ) : annF u Φ m = ann volume u m (Φ (m + 1)) := rfl

theorem creF_creF (Φ : Family L) : creF g (creF u Φ) = creF u (creF g Φ) := by
  funext m
  rcases m with _ | _ | m
  · rw [creF_apply_zero, creF_apply_zero]
  · rw [creF_apply_succ, creF_apply_succ, creF_apply_zero, creF_apply_zero, map_zero, map_zero]
  · rw [creF_apply_succ, creF_apply_succ, creF_apply_succ, creF_apply_succ, cre_cre]

theorem annF_creF (h : IsBosF Φ) : annF g (creF u Φ) = creF u (annF g Φ) + ⟪g, u⟫_ℂ • Φ :=
  funext fun m => match m with
    | 0 => (ann_cre_zero volume g u (Φ 0)).trans (zero_add _).symm
    | m + 1 => ann_cre volume g u m (h (m + 1))

theorem annF_creF_iter (hu : ‖u‖ = 1) (h : IsBosF Φ) (k : ℕ) :
    annF u ((creF u)^[k + 1] Φ) =
      (creF u)^[k + 1] (annF u Φ) + ((k + 1 : ℕ) : ℂ) • (creF u)^[k] Φ := by
  have h1 : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  induction k with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_one]
    rw [annF_creF h, h1]
  | succ k ih =>
    rw [Function.iterate_succ_apply', annF_creF (isBosF_creF_iter h _), ih, creF_add, creF_smul, h1,
      ← Function.iterate_succ_apply' (creF u), ← Function.iterate_succ_apply' (creF u), add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

theorem annF_creF_iter_comm (hg : ⟪g, u⟫_ℂ = 0) (h : IsBosF Φ) (k : ℕ) :
    annF g ((creF u)^[k] Φ) = (creF u)^[k] (annF g Φ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', annF_creF (isBosF_creF_iter h _), ih, hg, zero_smul, add_zero,
      ← Function.iterate_succ_apply' (creF u)]

theorem creF_annF_iter_comm (hg : ⟪u, g⟫_ℂ = 0) (h : IsBosF Φ) (k : ℕ) :
    (annF u)^[k] (creF g Φ) = creF g ((annF u)^[k] Φ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, annF_creF (isBosF_annF_iter h _), hg, zero_smul, add_zero,
      ← Function.iterate_succ_apply' (annF u)]

theorem annF_annF_iter (Φ : Family L) (k : ℕ) :
    annF g ((annF u)^[k] Φ) = (annF u)^[k] (annF g Φ) :=
  Function.Commute.iterate_right (f := annF g) (g := annF u) (fun Φ => annF_annF Φ) k Φ

theorem creF_creF_iter (Φ : Family L) (k : ℕ) :
    creF g ((creF u)^[k] Φ) = (creF u)^[k] (creF g Φ) :=
  Function.Commute.iterate_right (f := creF g) (g := creF u) (fun Φ => creF_creF Φ) k Φ

theorem creF_iter_low (Φ : Family L) {k : ℕ} : ∀ {m : ℕ}, m < k → (creF u)^[k] Φ m = 0 := by
  induction k with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
  | succ k ih =>
    intro m hm
    rw [Function.iterate_succ_apply']
    cases m with
    | zero => rfl
    | succ m =>
      change cre volume u m ((creF u)^[k] Φ m) = 0
      rw [ih (Nat.lt_of_succ_lt_succ hm), map_zero]

theorem annF_iter_zero {j : ℕ} : ∀ {Φ : Family L} {m : ℕ}, Φ (m + j) = 0 → (annF u)^[j] Φ m = 0 := by
  induction j with
  | zero => intro Φ m h; exact h
  | succ j ih =>
    intro Φ m h
    rw [Function.iterate_succ_apply]
    refine ih ?_
    change ann volume u (m + j) (Φ (m + j + 1)) = 0
    rw [show Φ (m + j + 1) = 0 from h, map_zero]

theorem inner_creF_iter {k : ℕ} : ∀ (Θ Φ : Family L) (m : ℕ),
    ⟪Θ (m + k), (creF u)^[k] Φ (m + k)⟫_ℂ = ⟪(annF u)^[k] Θ m, Φ m⟫_ℂ := by
  induction k with
  | zero => intro Θ Φ m; rfl
  | succ k ih =>
    intro Θ Φ m
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ← ih]
    exact ContinuousLinearMap.adjoint_inner_right (ann volume u (m + k)) _ _

/-! ### The projection onto the functions without a particle in `u` -/

/-- The partial sum `∑_{k ≤ K} (-1)^k a*(u)^k a(u)^k / k!`. On functions of at most `K` particles
it is the projection onto the functions without a particle in `u`. -/
def vacS (u : Lp ℂ 2 (volume : Measure (Torus L))) (K : ℕ) (Φ : Family L) : Family L :=
  ∑ k ∈ Finset.range (K + 1),
    ((-1) ^ k / (k.factorial : ℂ)) • (creF u)^[k] ((annF u)^[k] Φ)

theorem vacS_succ (K : ℕ) (Φ : Family L) :
    vacS u (K + 1) Φ = vacS u K Φ + ((-1) ^ (K + 1) / ((K + 1).factorial : ℂ)) •
      (creF u)^[K + 1] ((annF u)^[K + 1] Φ) := Finset.sum_range_succ _ _

theorem vacS_zero (Φ : Family L) : vacS u 0 Φ = Φ := by
  simp [vacS]

theorem annF_vacS (hu : ‖u‖ = 1) (h : IsBosF Φ) (K : ℕ) :
    annF u (vacS u K Φ) =
      ((-1) ^ K / (K.factorial : ℂ)) • (creF u)^[K] ((annF u)^[K + 1] Φ) := by
  induction K with
  | zero => simp [vacS_zero]
  | succ K ih =>
    have hK : ((K + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast K.succ_ne_zero
    have hf : (K.factorial : ℂ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
    have hc : (-1 : ℂ) ^ K / (K.factorial : ℂ) +
        (-1) ^ (K + 1) / ((K + 1).factorial : ℂ) * ((K + 1 : ℕ) : ℂ) = 0 := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
      ring
    rw [vacS_succ, annF_add, annF_smul, ih, annF_creF_iter hu (isBosF_annF_iter h _), smul_add,
      smul_smul, ← Function.iterate_succ_apply' (annF u), add_left_comm, ← add_smul, hc, zero_smul,
      add_zero]

theorem exists_vacS (K : ℕ) (Φ : Family L) : ∃ Θ : Family L, vacS u K Φ = Φ + creF u Θ := by
  induction K with
  | zero => exact ⟨0, by rw [vacS_zero, creF_zero, add_zero]⟩
  | succ K ih =>
    obtain ⟨Θ, hΘ⟩ := ih
    refine ⟨Θ + ((-1) ^ (K + 1) / ((K + 1).factorial : ℂ)) •
      (creF u)^[K] ((annF u)^[K + 1] Φ), ?_⟩
    rw [vacS_succ, hΘ, creF_add, creF_smul, ← Function.iterate_succ_apply' (creF u), add_assoc]

theorem cre_mem_orthogonal (m : ℕ) (F : H (L := L) m) :
    cre volume u m F ∈ (LinearMap.ker (ann volume u m).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro G hG
  rw [cre, ContinuousLinearMap.adjoint_inner_right]
  have h1 : ann volume u m G = 0 := hG
  rw [h1, inner_zero_left]

/-- The projection `vacProj` in terms of creation and annihilation operators. -/
theorem vacProj_eq (hu : ‖u‖ = 1) (h : IsBosF Φ) {m K : ℕ} (hm : m ≤ K) :
    vacProj u m (Φ m) = vacS u K Φ m := by
  obtain ⟨Θ, hΘ⟩ := exists_vacS (u := u) K Φ
  cases m with
  | zero =>
    rw [hΘ]
    exact (add_zero _).symm
  | succ m =>
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · change ann volume u m (vacS u K Φ (m + 1)) = 0
      change annF u (vacS u K Φ) m = 0
      rw [annF_vacS hu h]
      rw [Pi.smul_apply, creF_iter_low _ hm, smul_zero]
    · have h1 : Φ (m + 1) - vacS u K Φ (m + 1) = -cre volume u m (Θ m) := by
        rw [hΘ]
        change Φ (m + 1) - (Φ (m + 1) + cre volume u m (Θ m)) = _
        abel
      rw [h1]
      exact Submodule.neg_mem _ (cre_mem_orthogonal m _)

theorem vacProj_creF (Φ : Family L) (m : ℕ) : vacProj u m (creF u Φ m) = 0 := by
  cases m with
  | zero => rfl
  | succ m => exact Submodule.starProjection_apply_eq_zero_iff _ |>.2 (cre_mem_orthogonal m _)

theorem annF_vacS_comm (hg : ⟪g, u⟫_ℂ = 0) (h : IsBosF Φ) (K : ℕ) :
    annF g (vacS u K Φ) = vacS u K (annF g Φ) := by
  induction K with
  | zero => rw [vacS_zero, vacS_zero]
  | succ K ih =>
    rw [vacS_succ, vacS_succ, annF_add, annF_smul, ih,
      annF_creF_iter_comm hg (isBosF_annF_iter h _), annF_annF_iter]

theorem creF_vacS_comm (hg : ⟪u, g⟫_ℂ = 0) (h : IsBosF Φ) (K : ℕ) :
    creF g (vacS u K Φ) = vacS u K (creF g Φ) := by
  induction K with
  | zero => rw [vacS_zero, vacS_zero]
  | succ K ih =>
    rw [vacS_succ, vacS_succ, creF_add, creF_smul, ih, creF_creF_iter, creF_annF_iter_comm hg h]

theorem ann_vacProj (hu : ‖u‖ = 1) (hg : ⟪g, u⟫_ℂ = 0) (h : IsBosF Φ) (m : ℕ) :
    ann volume g m (vacProj u (m + 1) (Φ (m + 1))) = vacProj u m (annF g Φ m) := by
  rw [vacProj_eq hu h le_rfl, vacProj_eq hu (isBosF_annF Φ) m.le_succ, ← annF_vacS_comm hg h]
  rfl

theorem cre_vacProj (hu : ‖u‖ = 1) (hg : ⟪u, g⟫_ℂ = 0) (h : IsBosF Φ) (m : ℕ) :
    cre volume g m (vacProj u m (Φ m)) = vacProj u (m + 1) (creF g Φ (m + 1)) := by
  rw [vacProj_eq hu h m.le_succ, vacProj_eq hu (isBosF_creF Φ) le_rfl, ← creF_vacS_comm hg h]
  rfl

/-! ### The coherent projection -/

theorem isBosF_single {N : ℕ} {F : H (L := L) N} (h : IsBosonic volume F) :
    IsBosF (Pi.single N F : Family L) := by
  intro m
  by_cases hm : m = N
  · subst hm; rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hm]; exact isBosonic_zero _ m

theorem annF_single {m : ℕ} (F : H (L := L) (m + 1)) :
    annF g (Pi.single (m + 1) F : Family L) = Pi.single m (ann volume g m F) := by
  funext j
  change ann volume g j ((Pi.single (m + 1) F : Family L) (j + 1)) = _
  by_cases hj : j = m
  · subst hj; rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (fun h => hj (Nat.succ_injective h)), map_zero]

theorem creF_single {m : ℕ} (F : H (L := L) m) :
    creF g (Pi.single m F : Family L) = Pi.single (m + 1) (cre volume g m F) := by
  funext j
  cases j with
  | zero => exact (Pi.single_eq_of_ne (Nat.succ_ne_zero m).symm _).symm
  | succ j =>
    change cre volume g j ((Pi.single m F : Family L) j) = _
    by_cases hj : j = m
    · subst hj; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (fun h => hj (Nat.succ_injective h)), map_zero]

theorem annF_iter_single_zero {N j m : ℕ} (F : H (L := L) N) (h : m + j ≠ N) :
    (annF u)^[j] (Pi.single N F : Family L) m = 0 :=
  annF_iter_zero (Pi.single_eq_of_ne h _)

/-- The alternating sum `∑_k (-1)^{n-k} / (k! (n-k)!)`. -/
theorem alternating_sum_factorial (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * ((-1) ^ (n - k) / ((n - k).factorial : ℝ))) =
      if n = 0 then 1 else 0 := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h1 := add_pow (1 : ℝ) (-1) n
  have h2 : ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ * ((-1) ^ (n - k) / ((n - k).factorial : ℝ))) =
      (n.factorial : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        (1 : ℝ) ^ k * (-1) ^ (n - k) * (n.choose k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h3 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h4 : ((n - k).factorial : ℝ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
    rw [Nat.cast_choose ℝ hk', one_pow]
    field_simp
  rw [h2, ← h1, add_neg_cancel]
  split_ifs with h
  · subst h; simp
  · rw [zero_pow h, mul_zero]

/-- The squared norm of the part without a particle in `u`. -/
theorem norm_vacProj_sq (hu : ‖u‖ = 1) (h : IsBosF Φ) (m : ℕ) :
    ‖vacProj u m (Φ m)‖ ^ 2 = ∑ k ∈ Finset.range (m + 1),
      ((-1) ^ k / (k.factorial : ℝ)) * ‖(annF u)^[k] Φ (m - k)‖ ^ 2 := by
  have h1 : ⟪vacProj u m (Φ m), vacProj u m (Φ m)⟫_ℂ = ⟪Φ m, vacProj u m (Φ m)⟫_ℂ := by
    cases m with
    | zero => rfl
    | succ m =>
      refine (Submodule.inner_starProjection_left_eq_right _ _ _).trans ?_
      congr 1
      exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
  have h2 : ⟪Φ m, vacProj u m (Φ m)⟫_ℂ = ∑ k ∈ Finset.range (m + 1),
      ((-1) ^ k / (k.factorial : ℂ)) * ((‖(annF u)^[k] Φ (m - k)‖ ^ 2 : ℝ) : ℂ) := by
    rw [vacProj_eq hu h le_rfl, vacS, Finset.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [Pi.smul_apply, inner_smul_right, inner_creF_iter, Nat.add_sub_cancel,
      inner_self_eq_norm_sq_to_K]
    simp
  rw [h2, inner_self_eq_norm_sq_to_K] at h1
  have h3 : ((‖vacProj u m (Φ m)‖ ^ 2 : ℝ) : ℂ) = ((∑ k ∈ Finset.range (m + 1),
      ((-1) ^ k / (k.factorial : ℝ)) * ‖(annF u)^[k] Φ (m - k)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simpa using h1
  exact_mod_cast h3

/-- The decomposition of a symmetric function by the number of particles in `u`. -/
theorem sum_norm_vacProj (hu : ‖u‖ = 1) (h : IsBosF Φ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
      (j.factorial : ℝ)⁻¹ * ‖vacProj u (N - j) ((annF u)^[j] Φ (N - j))‖ ^ 2 = ‖Φ N‖ ^ 2 := by
  set a : ℕ → ℝ := fun n => ‖(annF u)^[n] Φ (N - n)‖ ^ 2 with ha
  set F : ℕ → ℕ → ℝ := fun j k =>
    (j.factorial : ℝ)⁻¹ * ((-1) ^ k / (k.factorial : ℝ)) * a (j + k) with hF
  have h1 : ∀ j ∈ Finset.range (N + 1),
      (j.factorial : ℝ)⁻¹ * ‖vacProj u (N - j) ((annF u)^[j] Φ (N - j))‖ ^ 2 =
        ∑ k ∈ Finset.range (N + 1 - j), F j k := by
    intro j hj
    have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [norm_vacProj_sq hu (isBosF_annF_iter h j), Finset.mul_sum,
      show N + 1 - j = N - j + 1 by omega]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF, ha]
    simp only
    rw [← Function.iterate_add_apply (annF u), add_comm k j, Nat.sub_sub, mul_assoc]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_range_diag_flip]
  have h2 : ∀ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1), F k (n - k) =
      (if n = 0 then 1 else 0) * a n := by
    intro n _
    rw [← alternating_sum_factorial n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hF]
    simp only
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  rw [Finset.sum_congr rfl h2, Finset.sum_range_succ']
  simp [ha]

/-- The Gaussian moments `∫ |z|^{2j} e^{-|z|²} d²z / π = j!`. -/
theorem lintegral_gauss (j : ℕ) :
    ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) * ‖z‖ ^ (2 * j)) =
      ENNReal.ofReal (Real.pi * j.factorial) := by
  have h1 := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2 * j) one_le_two
    (by have : (0 : ℝ) ≤ 2 * j := by positivity
        linarith)
  have h2 : (2 * Real.pi / 2) * Real.Gamma ((2 * j + 2) / 2) = Real.pi * j.factorial := by
    rw [show ((2 * j + 2) / 2 : ℝ) = j + 1 by ring, Real.Gamma_nat_eq_factorial]
    ring
  have h3 : ∀ z : ℂ, ‖z‖ ^ (2 * j : ℝ) * Real.exp (-‖z‖ ^ (2 : ℝ)) =
      Real.exp (-‖z‖ ^ 2) * ‖z‖ ^ (2 * j) := by
    intro z
    rw [Real.rpow_two, mul_comm, ← Real.rpow_natCast ‖z‖ (2 * j)]
    push_cast
    rfl
  simp_rw [h3] at h1
  rw [h2] at h1
  rw [← h1, ofReal_integral_eq_lintegral_ofReal]
  · refine not_imp_comm.1 integral_undef ?_
    rw [h1]
    positivity
  · exact Eventually.of_forall fun z => by positivity

theorem coherent_apply (z : ℂ) {N : ℕ} (F : H (L := L) N) {m j : ℕ} (hmj : m + j = N) :
    coherent u z F m = (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) • (conj z ^ j / (j.factorial : ℂ)) •
      vacProj u m ((annF u)^[j] (Pi.single N F : Family L) m) := by
  rw [coherent, Finset.sum_eq_single j]
  · intro i _ hi
    rw [annF_iter_single_zero _ (by omega), map_zero, smul_zero]
  · intro hj
    exact absurd (Finset.mem_range.2 (by omega)) hj

theorem coherent_apply_zero (z : ℂ) {N : ℕ} (F : H (L := L) N) {m : ℕ} (hm : N < m) :
    coherent u z F m = 0 := by
  rw [coherent, Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [annF_iter_single_zero _ (by omega), map_zero, smul_zero]

theorem normSqF_coherent (z : ℂ) {N : ℕ} (F : H (L := L) N) :
    normSqF (coherent u z F) = ∑ j ∈ Finset.range (N + 1),
      ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) * ‖z‖ ^ (2 * j)) *
        ENNReal.ofReal (((j.factorial : ℝ) ^ 2)⁻¹ *
          ‖vacProj u (N - j) ((annF u)^[j] (Pi.single N F : Family L) (N - j))‖ ^ 2) := by
  rw [normSqF, tsum_eq_sum (s := Finset.range (N + 1)), ← Finset.sum_range_reflect]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show N + 1 - 1 - j = N - j by omega, coherent_apply z F (Nat.sub_add_cancel hj'),
      enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [norm_smul, norm_smul, norm_div, norm_pow, RCLike.norm_conj, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_pow, div_pow,
      ← Real.exp_nat_mul, pow_mul']
    have he : ((2 : ℕ) : ℝ) * (-‖z‖ ^ 2 / 2) = -‖z‖ ^ 2 := by push_cast; ring
    rw [he]
    ring
  · intro m hm
    rw [coherent_apply_zero z F (by simpa using hm)]
    simp

/-- The coherent projection in a normalised orbital is isometric for the measure `d²z / π`. -/
theorem lintegral_coherent {u : Lp ℂ 2 (volume : Measure (Torus L))} (hu : ‖u‖ = 1) {N : ℕ}
    {Ψ : H (L := L) N} (h : IsBosonic volume Ψ) :
    ∫⁻ z : ℂ, ENNReal.ofReal Real.pi⁻¹ * normSqF (coherent u z Ψ) = ‖Ψ‖ₑ ^ 2 := by
  have hs := sum_norm_vacProj hu (isBosF_single h) N
  rw [Pi.single_eq_same] at hs
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [normSqF_coherent]
  rw [lintegral_finsetSum _ fun j _ => by fun_prop]
  simp_rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_gauss]
  rw [Finset.mul_sum, enorm_sq_eq_ofReal, ← hs, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hpi := Real.pi_ne_zero
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Annihilation in an orbital orthogonal to `u` commutes with the coherent projection. -/
theorem annF_coherent {u g : Lp ℂ 2 (volume : Measure (Torus L))} (hu : ‖u‖ = 1)
    (hg : ⟪u, g⟫_ℂ = 0) (z : ℂ) {m : ℕ} {Ψ : H (L := L) (m + 1)} (h : IsBosonic volume Ψ) :
    annF g (coherent u z Ψ) = coherent u z (ann volume g m Ψ) := by
  have hg' : ⟪g, u⟫_ℂ = 0 := inner_eq_zero_symm.1 hg
  funext j
  change ann volume g j (coherent u z Ψ (j + 1)) = _
  rw [coherent, coherent, map_smul, map_sum, Finset.sum_range_succ,
    ← annF_single (g := g) Ψ]
  congr 1
  have h1 : ∀ i, ann volume g j ((conj z ^ i / (i.factorial : ℂ)) •
      vacProj u (j + 1) ((annF u)^[i] (Pi.single (m + 1) Ψ : Family L) (j + 1))) =
      (conj z ^ i / (i.factorial : ℂ)) •
        vacProj u j ((annF u)^[i] (annF g (Pi.single (m + 1) Ψ : Family L)) j) := fun i => by
    rw [map_smul, ann_vacProj hu hg' (isBosF_annF_iter (isBosF_single h) i), annF_annF_iter]
  rw [h1, annF_single, annF_iter_single_zero _ (by omega), map_zero, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, annF_single]

/-- Creation in an orbital orthogonal to `u` commutes with the coherent projection. -/
theorem creF_coherent {u g : Lp ℂ 2 (volume : Measure (Torus L))} (hu : ‖u‖ = 1)
    (hg : ⟪u, g⟫_ℂ = 0) (z : ℂ) {m : ℕ} {Ψ : H (L := L) m} (h : IsBosonic volume Ψ) :
    creF g (coherent u z Ψ) = coherent u z (cre volume g m Ψ) := by
  funext j
  rw [coherent, ← creF_single (g := g) Ψ]
  simp_rw [creF_annF_iter_comm hg (isBosF_single h)]
  cases j with
  | zero =>
    symm
    change _ • ∑ i ∈ Finset.range (m + 1 + 1), (conj z ^ i / (i.factorial : ℂ)) •
      vacProj u 0 (0 : H (L := L) 0) = (0 : H (L := L) 0)
    simp
  | succ j =>
    change cre volume g j (coherent u z Ψ j) = _
    rw [coherent, map_smul, map_sum, Finset.sum_range_succ _ (m + 1)]
    have h1 : ∀ i, vacProj u (j + 1)
        (creF g ((annF u)^[i] (Pi.single m Ψ : Family L)) (j + 1)) =
        cre volume g j (vacProj u j ((annF u)^[i] (Pi.single m Ψ : Family L) j)) := fun i =>
      (cre_vacProj hu hg (isBosF_annF_iter (isBosF_single h) i) j).symm
    rw [h1 (m + 1), annF_iter_single_zero _ (by omega), map_zero, map_zero, smul_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, map_smul]

/-- The coherent projection turns creation in `u` into multiplication by `conj z`. -/
theorem coherent_cre {u : Lp ℂ 2 (volume : Measure (Torus L))} (hu : ‖u‖ = 1) (z : ℂ) {m : ℕ}
    {Ψ : H (L := L) m} (h : IsBosonic volume Ψ) :
    coherent u z (cre volume u m Ψ) = conj z • coherent u z Ψ := by
  funext j
  change coherent u z (cre volume u m Ψ) j = conj z • coherent u z Ψ j
  have hs := isBosF_single h
  have h1 : ∀ i, (annF u)^[i + 1] (creF u (Pi.single m Ψ : Family L)) =
      creF u ((annF u)^[i + 1] (Pi.single m Ψ : Family L)) +
        ((i + 1 : ℕ) : ℂ) • (annF u)^[i] (Pi.single m Ψ : Family L) := by
    have h0 : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
    intro i
    induction i with
    | zero =>
      simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_one]
      rw [annF_creF hs, h0]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, annF_add, annF_smul,
        annF_creF (isBosF_annF_iter hs _), h0, ← Function.iterate_succ_apply' (annF u),
        ← Function.iterate_succ_apply' (annF u), add_assoc, ← add_smul]
      congr 2
      push_cast
      ring
  rw [coherent, coherent, ← creF_single, smul_comm (conj z), Finset.sum_range_succ',
    Function.iterate_zero_apply, vacProj_creF, smul_zero, add_zero]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : vacProj u j ((annF u)^[i + 1] (creF u (Pi.single m Ψ : Family L)) j) =
      ((i + 1 : ℕ) : ℂ) • vacProj u j ((annF u)^[i] (Pi.single m Ψ : Family L) j) := by
    rw [h1]
    change vacProj u j (creF u _ j + ((i + 1 : ℕ) : ℂ) • _) = _
    rw [map_add, map_smul, vacProj_creF, zero_add]
  have h3 : ((i + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast i.succ_ne_zero
  have h4 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  rw [h2, smul_smul, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
  field_simp

/-! ### Second quantisation of a multiplication operator -/

theorem toL2_coe {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {G : Y → ℂ} (h : MemLp G 2 ν) :
    (toL2 ν G : Y → ℂ) =ᵐ[ν] G := by
  rw [toL2, dite_eq_left h]
  exact h.coeFn_toLp

theorem memLp_mul_bounded {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {G : Y → ℂ}
    (hG : Measurable G) {C : ℝ} (hC : ∀ x, ‖G x‖ ≤ C) (F : Lp ℂ 2 ν) :
    MemLp (fun x => G x * F x) 2 ν := by
  refine (Lp.memLp F).of_le_mul (c := C)
    (hG.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem mulVec_coe {N : ℕ} {G : Config L N → ℂ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ x, ‖G x‖ ≤ C) (F : H (L := L) N) :
    (mulVec G F : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume] fun x => G x * F x :=
  toL2_coe (memLp_mul_bounded hG hC F)

theorem measurable_single {f : Torus L → ℝ} (hf : Measurable f) {N : ℕ} (j : Fin N) :
    Measurable fun x : Config L N => (f (x j) : ℂ) :=
  Complex.measurable_ofReal.comp (hf.comp (measurable_pi_apply j))

theorem norm_single_le {f : Torus L → ℝ} {C : ℝ} (hfC : ∀ x, |f x| ≤ C) {N : ℕ} (j : Fin N)
    (x : Config L N) : ‖(f (x j) : ℂ)‖ ≤ C := by
  rw [Complex.norm_real]; exact hfC _

/-- The matrix element of `f(x_j)` between symmetric functions does not depend on `j`. -/
theorem inner_mulVec_single {f : Torus L → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C)
    {m : ℕ} {Φ Ψ : H (L := L) (m + 1)} (hΦ : IsBosonic volume Φ) (hΨ : IsBosonic volume Ψ)
    (j : Fin (m + 1)) :
    ⟪Φ, mulVec (fun x => (f (x j) : ℂ)) Ψ⟫_ℂ = ⟪Φ, mulVec (fun x => (f (x 0) : ℂ)) Ψ⟫_ℂ := by
  have h1 : relabel volume (m + 1) (Equiv.swap 0 j) (mulVec (fun x => (f (x 0) : ℂ)) Ψ) =
      mulVec (fun x => (f (x j) : ℂ)) Ψ := by
    have hq := (measurePreserving_relabel (volume : Measure (Torus L)) (m + 1)
      (Equiv.swap 0 j)).quasiMeasurePreserving
    have h2 := relabel_coe volume (m + 1) (Equiv.swap 0 j) Ψ
    rw [hΨ] at h2
    ext1
    filter_upwards [relabel_coe volume (m + 1) (Equiv.swap 0 j)
        (mulVec (fun x => (f (x 0) : ℂ)) Ψ),
      hq.ae (mulVec_coe (measurable_single hf (0 : Fin (m + 1))) (norm_single_le hfC 0) Ψ),
      mulVec_coe (measurable_single hf j) (norm_single_le hfC j) Ψ, h2] with x h3 h4 h5 h6
    rw [h3, h4, h5, ← h6, Equiv.swap_apply_left]
  rw [← h1]
  conv_lhs => rw [← hΦ (Equiv.swap 0 j)]
  rw [relabel_inner]

/-- Multiplication by `∑_j f(x_j)` between symmetric functions. -/
theorem inner_mulVec_sum {f : Torus L → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C)
    {m : ℕ} {Φ Ψ : H (L := L) (m + 1)} (hΦ : IsBosonic volume Φ) (hΨ : IsBosonic volume Ψ) :
    ⟪Φ, mulVec (fun x => ((∑ j, f (x j) : ℝ) : ℂ)) Ψ⟫_ℂ =
      ((m + 1 : ℕ) : ℂ) * ⟪Φ, mulVec (fun x => (f (x 0) : ℂ)) Ψ⟫_ℂ := by
  have h1 : mulVec (fun x => ((∑ j, f (x j) : ℝ) : ℂ)) Ψ =
      ∑ j : Fin (m + 1), mulVec (fun x => (f (x j) : ℂ)) Ψ := by
    have hG : Measurable fun x : Config L (m + 1) => ((∑ j, f (x j) : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp
        (Finset.measurable_sum _ fun j _ => hf.comp (measurable_pi_apply j))
    have hC : ∀ x : Config L (m + 1), ‖((∑ j, f (x j) : ℝ) : ℂ)‖ ≤ ∑ _j : Fin (m + 1), C := by
      intro x
      rw [Complex.norm_real]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hfC _)
    have h2 : ∀ᵐ x ∂(Measure.pi fun _ : Fin (m + 1) => (volume : Measure (Torus L))),
        ∀ j : Fin (m + 1), mulVec (fun x => (f (x j) : ℂ)) Ψ x = (f (x j) : ℂ) * Ψ x :=
      ae_all_iff.2 fun j => mulVec_coe (measurable_single hf j) (norm_single_le hfC j) Ψ
    ext1
    filter_upwards [mulVec_coe hG hC Ψ, h2,
      Lp.coeFn_finsetSum Finset.univ fun j : Fin (m + 1) =>
        mulVec (fun x => (f (x j) : ℂ)) Ψ] with x h3 h4 h5
    rw [h3, h5, Finset.sum_apply, Finset.sum_congr rfl fun j _ => h4 j, ← Finset.sum_mul,
      Complex.ofReal_sum]
  rw [h1, inner_sum, Finset.sum_congr rfl fun j _ => inner_mulVec_single hf hfC hΦ hΨ j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The function `∑_j f(x_j)` in the modes of a box: for a bounded function `f` that vanishes
outside the box, `∑_j f(x_j)` is the second quantisation of multiplication by `f`. -/
theorem inner_sum_eq_tsum {E k : ℕ} (hE : 0 < E) (hL : L = E * k) {β : Fin 3 → ℕ}
    (hβ : ∀ b, β b < k) {f : Torus L → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C)
    (hf0 : ∀ x, x ∉ cell L E β → f x = 0) {m : ℕ} {Φ Ψ : H (L := L) (m + 1)}
    (hΦ : IsBosonic volume Φ) (hΨ : IsBosonic volume Ψ) :
    HasSum (fun q : Fin 3 → ℕ =>
        ⟪ann volume (mode E β q) m Φ,
          ann volume (toL2 volume fun x => (f x : ℂ) * mode E β q x) m Ψ⟫_ℂ)
      ⟪Φ, mulVec (fun x => ((∑ j, f (x j) : ℝ) : ℂ)) Ψ⟫_ℂ := by
  have hort := orthonormal_mode (L := L) hE hL hβ
  obtain ⟨w, b, hw, hb⟩ := hort.toSubtypeRange.exists_hilbertBasis_extension
  set G : H (L := L) (m + 1) := mulVec (fun x => (f (x 0) : ℂ)) Ψ with hG
  have hGc := mulVec_coe (measurable_single hf (0 : Fin (m + 1))) (norm_single_le hfC 0) Ψ
  have hfm : Measurable fun x => (f x : ℂ) := Complex.measurable_ofReal.comp hf
  have hfb : ∀ x, ‖(f x : ℂ)‖ ≤ C := fun x => by rw [Complex.norm_real]; exact hfC x
  -- multiplication by the real function `f` can be moved from the orbital to the wave function
  have h1 : ∀ q, (tensorWith volume m
      (toL2 volume fun x => (f x : ℂ) * mode E β q x)).adjoint Ψ =
      (tensorWith volume m (mode (L := L) E β q)).adjoint G := by
    intro q
    refine ext_inner_left ℂ fun F => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [tensorWith_coe volume m (toL2 volume fun x => (f x : ℂ) * mode E β q x) F,
      tensorWith_coe volume m (mode (L := L) E β q) F, hGc,
      eval_ae volume (0 : Fin (m + 1)) (toL2_coe (memLp_mul_bounded hfm hfb (mode E β q)))]
      with x h2 h3 h4 h5
    rw [h2, h3, h4, h5]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  -- the other vectors of the basis vanish in the box
  have h2 : ∀ i : w, i ∉ Set.range (fun q : Fin 3 → ℕ =>
      (⟨mode (L := L) E β q, hw ⟨q, rfl⟩⟩ : w)) → (tensorWith volume m (b i)).adjoint G = 0 := by
    intro i hi
    have hcell := measurableSet_cell (L := L) (E : ℝ) β
    have h3 : cut (cell L E β) hcell (b i) = 0 := by
      refine mode_complete hE hL hβ ?_ fun q => ?_
      · filter_upwards [cut_coe (cell L E β) hcell (b i)] with x hx hn
        rw [hx, Set.indicator_of_notMem hn]
      · have h4 : cut (cell L E β) hcell (mode (L := L) E β q) = mode E β q := by
          ext1
          filter_upwards [cut_coe (cell L E β) hcell (mode (L := L) E β q),
            mode_support (L := L) E β q] with x h5 h6
          rw [h5]
          by_cases hx : x ∈ cell L E β
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx]
            by_contra h7
            exact hx (h6 fun h8 => h7 h8.symm)
        rw [← ContinuousLinearMap.adjoint_inner_left, cut_adjoint, h4]
        have h5 : mode (L := L) E β q = b ⟨mode E β q, hw ⟨q, rfl⟩⟩ := by rw [hb]
        rw [h5]
        exact b.orthonormal.2 fun h6 => hi ⟨q, h6⟩
    refine ext_inner_left ℂ fun F => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    have h4 := cut_coe (cell L E β) hcell (b i)
    rw [h3] at h4
    filter_upwards [tensorWith_coe volume m (b i) F, hGc, eval_ae volume (0 : Fin (m + 1)) h4,
      eval_ae volume (0 : Fin (m + 1)) (Lp.coeFn_zero ℂ 2 (volume : Measure (Torus L)))]
      with x h5 h6 h7 h8
    rw [h5, h6, Pi.zero_apply]
    by_cases hx : x 0 ∈ cell L E β
    · rw [Set.indicator_of_mem hx, h8, Pi.zero_apply] at h7
      rw [← h7, zero_mul, inner_zero_left]
    · rw [hf0 _ hx, Complex.ofReal_zero, zero_mul, inner_zero_right]
  have hinj : Function.Injective (fun q : Fin 3 → ℕ =>
      (⟨mode (L := L) E β q, hw ⟨q, rfl⟩⟩ : w)) := fun p q hpq =>
    hort.linearIndependent.injective (Subtype.ext_iff.1 hpq)
  have h3 := hasSum_adjoint_tensor volume b Φ G
  rw [← hinj.hasSum_iff fun i hi => by rw [h2 i hi, inner_zero_right]] at h3
  rw [inner_mulVec_sum hf hfC hΦ hΨ, ← hG]
  convert h3.mul_left ((m + 1 : ℕ) : ℂ) using 1
  funext q
  rw [ann_of_isBosonic volume _ m hΦ, ann_of_isBosonic volume _ m hΨ, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, ← mul_assoc, sqrt_mul_sqrt_cast, h1, Function.comp_apply,
    hb]

end LandauDrag
