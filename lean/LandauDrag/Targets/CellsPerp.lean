-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.CellsShift
public import LandauDrag.Targets.LinearTest
public import LandauDrag.Targets.CovarianceModes

@[expose] public section

/-!
# The excitations of the unit cells in a box

For a unit cell `C` let `N_C` be the number of particles in `C` outside the constant mode of `C`.
The sum of `N_C` over the unit cells of a box is at most a constant times the second quantisation
of `min(-Δ, 1)` for the Neumann Laplacian of the box. For one particle this is the Poincaré
inequality for sums of cosines. It passes to all particles because finite sums of products
`u_p ⊗ F_p` are dense and the inequality is one between quadratic forms in one factor.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.CellAux

open LinearAux

variable {L : ℝ} [Fact (0 < L)] {E k m : ℕ} {β : Fin 3 → ℕ}

/-! ### The unit cells of a box -/

/-- The index of the unit cell `δ` of the box `β`. -/
def subCell (E : ℕ) (β : Fin 3 → ℕ) (δ : Fin 3 → Fin E) : Fin 3 → ℕ := fun a => E * β a + δ a

theorem subCell_lt (hβ : ∀ b, β b < k) (δ : Fin 3 → Fin E) (a : Fin 3) :
    subCell E β δ a < E * k := by
  have h1 := (δ a).2
  have h2 : E * (β a + 1) ≤ E * k := Nat.mul_le_mul_left _ (hβ a)
  rw [mul_add, mul_one] at h2
  unfold subCell
  omega

omit [Fact (0 < L)] in
theorem side_one (hL : L = E * k) : L = ((1 : ℕ) : ℝ) * ((E * k : ℕ) : ℝ) := by
  rw [hL]; push_cast; ring

theorem norm_const_mode (hL : L = E * k) {q : Fin 3 → ℕ} (hq : ∀ a, q a < E * k) :
    ‖mode (L := L) 1 q 0‖ = 1 :=
  (orthonormal_mode (L := L) one_pos (side_one hL) hq).1 0

theorem subCell_subset (δ : Fin 3 → Fin E) :
    cell L ((1 : ℕ) : ℝ) (subCell E β δ) ⊆ cell L E β := by
  intro x hx a
  have h1 := hx a
  have h2 : ((δ a : ℕ) : ℝ) + 1 ≤ E := by exact_mod_cast (δ a).2
  have h3 : (0 : ℝ) ≤ ((δ a : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [subCell, Nat.cast_add, Nat.cast_mul, Nat.cast_one, one_mul] at h1
  constructor <;> linarith [h1.1, h1.2]

/-! ### One particle -/

/-- The distance from the constants on a unit cell is at most the distance from any constant. -/
theorem enorm_boxQ_sq_le {q : Fin 3 → ℕ} (hu : ‖mode (L := L) 1 q 0‖ = 1)
    (κ : Lp ℂ 2 (volume : Measure (Torus L))) (c : ℂ) :
    ‖boxQ 1 q κ‖ₑ ^ 2 ≤ ∫⁻ x in cell L ((1 : ℕ) : ℝ) q, ‖κ x - c‖ₑ ^ 2 := by
  have h0 : boxQ 1 q (mode (L := L) 1 q 0) = 0 := by
    rw [boxQ_apply, boxOne_apply (inBox_mode 1 q 0), inner_self_eq_norm_sq_to_K, hu]; simp
  have h1 : boxQ 1 q (boxOne 1 q κ - c • mode 1 q 0) = boxQ 1 q κ := by
    have h2 : boxOne 1 q (boxOne 1 q κ) = boxOne 1 q κ :=
      congrArg (fun A : Lp ℂ 2 (volume : Measure (Torus L)) →L[ℂ] _ => A κ) (boxOne_boxOne 1 q)
    rw [map_sub, map_smul, h0, smul_zero, sub_zero, boxQ_apply, boxQ_apply, h2,
      ← inner_proj (boxOne_adjoint 1 q), boxOne_apply (inBox_mode 1 q 0)]
  rw [← h1]
  calc _ ≤ ‖boxOne 1 q κ - c • mode 1 q 0‖ₑ ^ 2 := by
        gcongr
        exact enorm_le_iff_norm_le.2 (norm_proj_le (boxQ_adjoint 1 q) (boxQ_boxQ hu) _)
    _ = _ := by
        rw [enorm_sq_eq_lintegral, ← lintegral_indicator (measurableSet_cell _ _)]
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (boxOne 1 q κ) (c • mode 1 q 0),
          Lp.coeFn_smul c (mode (L := L) 1 q 0), mulOp_coe (bm_boxInd 1 q) κ,
          mode_zero_coe (L := L) 1 q, inBox_mode (L := L) 1 q 0] with x h1 h2 h3 h4 h5
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, boxOne, h3]
        by_cases hx : x ∈ cell L ((1 : ℕ) : ℝ) q
        · rw [Set.indicator_of_mem hx, h4 hx, boxInd, Set.indicator_of_mem hx]
          simp [modeVal]
        · rw [Set.indicator_of_notMem hx, h5 hx, boxInd, Set.indicator_of_notMem hx]
          simp

theorem cosine_arcMap (hL : L = E * k) (hβ : ∀ b, β b < k) (δ : Fin 3 → Fin E) (p : Fin 3 → ℕ)
    {s : Fin 3 → ℝ} (hs : s ∈ unitCube) :
    cosine E β p (fun a => arcMap L 1 (subCell E β δ a) (s a)) = (cos3 E p (corn δ + s) : ℂ) := by
  rw [cosine_eq_prod, cos3, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  have h1 : arcMap L 1 (subCell E β δ a) (s a) = arcMap L E (β a) (corn δ a + s a) := by
    rw [arcMap, arcMap]
    congr 1
    simp only [subCell, corn]
    push_cast; ring
  have h2 : corn δ a + s a ∈ Set.Ico (0 : ℝ) E := by
    have h3 := hs a (Set.mem_univ a)
    have h4 : ((δ a : ℕ) : ℝ) + 1 ≤ E := by exact_mod_cast (δ a).2
    have h5 : (0 : ℝ) ≤ ((δ a : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [corn]
    constructor <;> linarith [h3.1, h3.2]
  have h3 : arcMap L E (β a) (corn δ a + s a) ∈ arc L E (β a) := by
    rw [mem_arc, rep_arcMap hL (hβ a) h2]
    constructor <;> linarith [h2.1, h2.2]
  rw [h1, arcCos, Set.indicator_of_mem h3, rep_arcMap hL (hβ a) h2, add_sub_cancel_left]
  rfl

/-- **The one-particle inequality** for a finite sum of modes. -/
theorem sum_boxQ_le (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) (S : Finset (Fin 3 → ℕ))
    (c : (Fin 3 → ℕ) → ℂ) :
    ∑ δ : Fin 3 → Fin E, ‖boxQ 1 (subCell E β δ) (∑ q ∈ S, c q • mode (L := L) E β q)‖ₑ ^ 2 ≤
      ENNReal.ofReal (256 * ∑ q ∈ S, min (freq E q ^ 2) 1 * ‖c q‖ ^ 2) := by
  refine le_trans (Finset.sum_le_sum fun δ _ => ?_) (osc_le hE S c)
  have hq := subCell_lt hβ δ
  have hu := norm_const_mode hL hq
  set κ := ∑ q ∈ S, c q • mode (L := L) E β q with hκ
  have h2 : (κ : Torus L → ℂ) =ᵐ[volume] fun x => ∑ q ∈ S, c q * cosine E β q x := by
    filter_upwards [Lp.coeFn_finsetSum S fun q => c q • mode (L := L) E β q,
      ae_all_iff.2 fun q => Lp.coeFn_smul (c q) (mode (L := L) E β q),
      ae_all_iff.2 fun q => mode_coe (L := L) E β q] with x h3 h4 h5
    rw [h3, Finset.sum_apply]
    exact Finset.sum_congr rfl fun q _ => by rw [h4, Pi.smul_apply, h5, smul_eq_mul]
  have hset : (Set.univ.pi fun _ : Fin 3 => Set.Ico (0 : ℝ) ((1 : ℕ) : ℝ)) = unitCube := by
    rw [unitCube, Nat.cast_one]
  have h1 : ∀ t ∈ unitCube, ‖boxQ 1 (subCell E β δ) κ‖ₑ ^ 2 ≤ ∫⁻ s in unitCube,
      ‖cosSum E S c (corn δ + s) - cosSum E S c (corn δ + t)‖ₑ ^ 2 := by
    intro t _
    refine (enorm_boxQ_sq_le hu κ (cosSum E S c (corn δ + t))).trans (le_of_eq ?_)
    have hφ := Cov.measurePreserving_cell (L := L) (side_one hL) hq
    rw [hset] at hφ
    have hm : Measurable fun x : Torus L =>
        ‖∑ q ∈ S, c q * cosine E β q x - cosSum E S c (corn δ + t)‖ₑ ^ 2 :=
      ((Finset.measurable_sum _ fun q _ => (measurable_cosine E β q).const_mul _).sub
        measurable_const).enorm.pow_const 2
    calc ∫⁻ x in cell L ((1 : ℕ) : ℝ) (subCell E β δ), ‖κ x - cosSum E S c (corn δ + t)‖ₑ ^ 2
        = ∫⁻ x in cell L ((1 : ℕ) : ℝ) (subCell E β δ),
            ‖∑ q ∈ S, c q * cosine E β q x - cosSum E S c (corn δ + t)‖ₑ ^ 2 :=
          lintegral_congr_ae (ae_restrict_of_ae (h2.mono fun x hx => by simp only [hx]))
      _ = ∫⁻ s in unitCube, ‖∑ q ∈ S, c q * cosine E β q
            (fun a => arcMap L 1 (subCell E β δ a) (s a)) - cosSum E S c (corn δ + t)‖ₑ ^ 2 :=
          (hφ.lintegral_comp hm).symm
      _ = _ := by
          refine setLIntegral_congr_fun measurableSet_unitCube fun s hs => ?_
          simp only [cosine_arcMap hL hβ δ _ hs]
          rfl
  calc ‖boxQ 1 (subCell E β δ) κ‖ₑ ^ 2
      = ∫⁻ _t in unitCube, ‖boxQ 1 (subCell E β δ) κ‖ₑ ^ 2 := by
        rw [setLIntegral_const, volume_unitCube, mul_one]
    _ ≤ _ := setLIntegral_mono' measurableSet_unitCube h1

/-! ### One factor of a product -/

theorem lift_tensor {T : Lp ℂ 2 (volume : Measure (Torus L)) →L[ℂ] _}
    {A : H (L := L) (m + 1) →L[ℂ] H (L := L) (m + 1)} (h : IsLift volume (0 : Fin (m + 1)) T A)
    (κ : Lp ℂ 2 (volume : Measure (Torus L))) (F : H (L := L) m) :
    A (tensorWith volume m κ F) = tensorWith volume m (T κ) F := by
  have h1 : A ∘L tensorWith volume m κ = tensorWith volume m (T κ) := by
    refine ext_prodVec_apply volume fun ψ => ?_
    have h2 := h.apply (Fin.cons κ ψ)
    rw [Fin.cons_zero, Fin.update_cons_zero] at h2
    exact h2
  exact congrArg (fun B : H (L := L) m →L[ℂ] H (L := L) (m + 1) => B F) h1

/-- The square norm of a finite sum of products, by integration over the other particles. -/
theorem enorm_sum_tensor_sq {ι : Type*} (S : Finset ι)
    (v : ι → Lp ℂ 2 (volume : Measure (Torus L))) (F : ι → H (L := L) m) :
    ‖∑ q ∈ S, tensorWith volume m (v q) (F q)‖ₑ ^ 2 =
      ∫⁻ x, ‖∑ q ∈ S, (F q x) • v q‖ₑ ^ 2 ∂Measure.pi fun _ : Fin m => volume := by
  have h1 : ∀ x, ((‖∑ q ∈ S, (F q x) • v q‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ q ∈ S, ⟪v p, v q⟫_ℂ * ⟪F p x, F q x⟫_ℂ := by
    intro x
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ q ∈ S, (F q x) • v q)
    rw [sum_inner] at h2
    simp_rw [inner_sum, inner_smul_left, inner_smul_right] at h2
    rw [Complex.ofReal_pow]
    refine h2.symm.trans (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
    rw [RCLike.inner_apply]
    ring
  have hi : ∀ p q, Integrable (fun x => ⟪v p, v q⟫_ℂ * ⟪F p x, F q x⟫_ℂ)
      (Measure.pi fun _ : Fin m => (volume : Measure (Torus L))) := fun p q =>
    (L2.integrable_inner (F p) (F q)).const_mul _
  have hic : Integrable (fun x => ((‖∑ q ∈ S, (F q x) • v q‖ ^ 2 : ℝ) : ℂ))
      (Measure.pi fun _ : Fin m => (volume : Measure (Torus L))) := by
    simp_rw [h1]
    exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q
  have hir : Integrable (fun x => ‖∑ q ∈ S, (F q x) • v q‖ ^ 2)
      (Measure.pi fun _ : Fin m => (volume : Measure (Torus L))) :=
    hic.re.congr (Eventually.of_forall fun x => Complex.ofReal_re _)
  have h3 : ((‖∑ q ∈ S, tensorWith volume m (v q) (F q)‖ ^ 2 : ℝ) : ℂ) =
      ((∫ x, ‖∑ q ∈ S, (F q x) • v q‖ ^ 2 ∂Measure.pi fun _ : Fin m => volume : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [h1]
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q]
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ q ∈ S, tensorWith volume m (v q) (F q))
    rw [sum_inner] at h2
    simp_rw [inner_sum, tensorWith_inner] at h2
    rw [Complex.ofReal_pow]
    refine h2.symm.trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [integral_finsetSum _ fun q _ => hi p q]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul, L2.inner_def (F p) (F q)]
  rw [enorm_sq_eq_ofReal, Complex.ofReal_injective h3,
    ofReal_integral_eq_lintegral_ofReal hir (Eventually.of_forall fun _ => sq_nonneg _)]
  exact lintegral_congr fun x => (enorm_sq_eq_ofReal _).symm

/-- The weight `256 min(|p|², 1)`. -/
def wt (E : ℕ) (q : Fin 3 → ℕ) : ℝ≥0∞ := ENNReal.ofReal (256 * min (freq E q ^ 2) 1)

theorem wt_zero (E : ℕ) : wt E 0 = 0 := by
  have h : freq E 0 = 0 := by simp [freq, eucl]
  rw [wt, h]
  simp

theorem ofReal_sum_wt {G : Type*} [NormedAddCommGroup G] (S : Finset (Fin 3 → ℕ))
    (c : (Fin 3 → ℕ) → G) :
    ENNReal.ofReal (256 * ∑ q ∈ S, min (freq E q ^ 2) 1 * ‖c q‖ ^ 2) =
      ∑ q ∈ S, wt E q * ‖c q‖ₑ ^ 2 := by
  have h0 : ∀ q, 0 ≤ 256 * min (freq E q ^ 2) 1 := fun q =>
    mul_nonneg (by norm_num) (le_min (sq_nonneg _) zero_le_one)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun q _ => by
    rw [← mul_assoc]; exact mul_nonneg (h0 q) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, ENNReal.ofReal_mul (h0 q), enorm_sq_eq_ofReal, wt]

theorem sum_QAt_finite_le (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (S : Finset (Fin 3 → ℕ)) (F : (Fin 3 → ℕ) → H (L := L) m) :
    ∑ δ : Fin 3 → Fin E, ‖QAt 1 (subCell E β δ) (0 : Fin (m + 1))
        (∑ q ∈ S, tensorWith volume m (mode E β q) (F q))‖ₑ ^ 2 ≤
      ∑ q ∈ S, wt E q * ‖F q‖ₑ ^ 2 := by
  have h1 : ∀ δ : Fin 3 → Fin E, ‖QAt 1 (subCell E β δ) (0 : Fin (m + 1))
      (∑ q ∈ S, tensorWith volume m (mode E β q) (F q))‖ₑ ^ 2 =
      ∫⁻ x, ‖∑ q ∈ S, (F q x) • boxQ 1 (subCell E β δ) (mode (L := L) E β q)‖ₑ ^ 2
        ∂Measure.pi fun _ : Fin m => volume := fun δ => by
    rw [map_sum, ← enorm_sum_tensor_sq]
    congr 2
    exact Finset.sum_congr rfl fun q _ => lift_tensor (isLift_QAt 1 (subCell E β δ) 0) _ _
  simp_rw [h1]
  rw [← lintegral_finsetSum' _ fun δ _ => ?_]
  · calc _ ≤ ∫⁻ x, ∑ q ∈ S, wt E q * ‖F q x‖ₑ ^ 2 ∂Measure.pi fun _ : Fin m => volume := by
          refine lintegral_mono fun x => ?_
          have h2 := sum_boxQ_le hE hL hβ S fun q => F q x
          rw [ofReal_sum_wt] at h2
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun δ _ => ?_)) h2
          rw [map_sum]
          simp_rw [map_smul]
      _ = _ := by
          rw [lintegral_finsetSum' _ fun q _ =>
            ((Lp.aestronglyMeasurable (F q)).enorm.pow_const 2).const_mul _]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [wt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, enorm_sq_eq_lintegral]
  · refine (AEStronglyMeasurable.enorm ?_).pow_const 2
    exact Finset.aestronglyMeasurable_fun_sum _ fun q _ =>
      (Lp.aestronglyMeasurable (F q)).smul_const _

/-! ### Expansion in the modes of the box -/

theorem gAt_tensor (q : Fin 3 → ℕ) (F : H (L := L) m) :
    gAt (bm_boxInd E β) (0 : Fin (m + 1)) (tensorWith volume m (mode (L := L) E β q) F) =
      tensorWith volume m (mode E β q) F := by
  rw [lift_tensor (isLift_gAt (bm_boxInd E β) 0)]
  congr 2
  exact boxOne_apply (inBox_mode E β q)

theorem gAt_boxInd_adjoint (i : Fin (m + 1)) :
    (gAt (L := L) (bm_boxInd E β) i).adjoint = gAt (bm_boxInd E β) i :=
  mulOp_adjoint _ fun x => boxInd_real E β (x i)

theorem gAt_boxInd_idem (i : Fin (m + 1)) :
    gAt (L := L) (bm_boxInd E β) i ∘L gAt (bm_boxInd E β) i = gAt (bm_boxInd E β) i :=
  mulOp_mulOp _ _ _ fun x => by by_cases hx : x i ∈ cell L E β <;> simp [boxInd, hx]

theorem adjoint_gAt (q : Fin 3 → ℕ) (ξ : H (L := L) (m + 1)) :
    (tensorWith volume m (mode (L := L) E β q)).adjoint
        (gAt (bm_boxInd E β) (0 : Fin (m + 1)) ξ) =
      (tensorWith volume m (mode (L := L) E β q)).adjoint ξ := by
  refine ext_inner_left ℂ fun F => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_proj (gAt_boxInd_adjoint 0), gAt_tensor]

/-- Parseval's identity in the first variable for the modes of the box. -/
theorem hasSum_modes (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) {ξ : H (L := L) (m + 1)}
    (h : IsBosonic volume ξ) :
    HasSum (fun q : Fin 3 → ℕ => ‖(tensorWith volume m (mode (L := L) E β q)).adjoint ξ‖ ^ 2)
      (‖gAt (bm_boxInd E β) (0 : Fin (m + 1)) ξ‖ ^ 2) := by
  set f : Torus L → ℝ := (cell L E β).indicator 1 with hf
  have hfm : Measurable f := measurable_one.indicator (measurableSet_cell _ _)
  have hfb : ∀ x, |f x| ≤ 1 := fun x => by
    by_cases hx : x ∈ cell L E β <;> simp [hf, hx]
  have hf0 : ∀ x, x ∉ cell L E β → f x = 0 := fun x hx => Set.indicator_of_notMem hx _
  have hfc : ∀ x, (f x : ℂ) = boxInd L E β x := fun x => by
    by_cases hx : x ∈ cell L E β <;> simp [hf, boxInd, hx]
  have h1 := inner_sum_eq_tsum hE hL hβ hfm hfb hf0 h h
  rw [inner_mulVec_sum hfm hfb h h] at h1
  have h2 : mulVec (fun x => (f (x 0) : ℂ)) ξ = gAt (bm_boxInd E β) (0 : Fin (m + 1)) ξ := by
    simp_rw [hfc]
    rfl
  have h3 : ⟪ξ, gAt (bm_boxInd E β) (0 : Fin (m + 1)) ξ⟫_ℂ =
      ((‖gAt (bm_boxInd E β) (0 : Fin (m + 1)) ξ‖ ^ 2 : ℝ) : ℂ) := by
    have h4 := congrArg (fun A : H (L := L) (m + 1) →L[ℂ] _ => A ξ)
      (gAt_boxInd_idem (L := L) (E := E) (β := β) (0 : Fin (m + 1)))
    change gAt (bm_boxInd E β) 0 (gAt (bm_boxInd E β) 0 ξ) = _ at h4
    rw [← h4, ← inner_proj (gAt_boxInd_adjoint 0), h4, inner_self_eq_norm_sq_to_K,
      Complex.ofReal_pow]
    rfl
  have h5 : ∀ q, (toL2 volume fun x => (f x : ℂ) * mode (L := L) E β q x) = mode E β q :=
    fun q => by
    simp_rw [hfc]
    exact boxOne_apply (inBox_mode E β q)
  rw [h2, h3] at h1
  have h6 : ∀ q, ⟪ann volume (mode (L := L) E β q) m ξ,
      ann volume (toL2 volume fun x => (f x : ℂ) * mode (L := L) E β q x) m ξ⟫_ℂ =
      ((m + 1 : ℕ) : ℂ) *
        ((‖(tensorWith volume m (mode (L := L) E β q)).adjoint ξ‖ ^ 2 : ℝ) : ℂ) := fun q => by
    rw [h5, inner_self_eq_norm_sq_to_K]
    have h7 := norm_ann_sq volume (mode (L := L) E β q) m ξ
    rw [symmetrize_of_isBosonic volume h] at h7
    change ((‖ann volume (mode E β q) m ξ‖ : ℝ) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, h7]
    push_cast
    ring
  simp_rw [h6] at h1
  exact Complex.hasSum_ofReal.1
    ((hasSum_mul_left_iff (by exact_mod_cast (Nat.succ_ne_zero m))).1 h1)

/-- The partial sum of the expansion in the modes of the box. -/
def partialSum (E : ℕ) (β : Fin 3 → ℕ) (S : Finset (Fin 3 → ℕ)) (ξ : H (L := L) (m + 1)) :
    H (L := L) (m + 1) :=
  ∑ q ∈ S, tensorWith volume m (mode E β q) ((tensorWith volume m (mode (L := L) E β q)).adjoint ξ)

theorem norm_sub_partialSum (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (S : Finset (Fin 3 → ℕ)) (ξ : H (L := L) (m + 1)) :
    ‖gAt (bm_boxInd E β) (0 : Fin (m + 1)) ξ - partialSum E β S ξ‖ ^ 2 =
      ‖gAt (bm_boxInd E β) (0 : Fin (m + 1)) ξ‖ ^ 2 -
        ∑ q ∈ S, ‖(tensorWith volume m (mode (L := L) E β q)).adjoint ξ‖ ^ 2 := by
  set ζ := gAt (bm_boxInd E β) (0 : Fin (m + 1)) ξ with hζ
  set A : (Fin 3 → ℕ) → H (L := L) m := fun q =>
    (tensorWith volume m (mode (L := L) E β q)).adjoint ξ with hA
  have hself : ∀ q, (⟪A q, A q⟫_ℂ).re = ‖A q‖ ^ 2 := fun q => inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h1 : (⟪ζ, partialSum E β S ξ⟫_ℂ).re = ∑ q ∈ S, ‖A q‖ ^ 2 := by
    rw [partialSum, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, hζ, adjoint_gAt]
    exact hself q
  have h2 : ‖partialSum E β S ξ‖ ^ 2 = ∑ q ∈ S, ‖A q‖ ^ 2 := by
    have h3 : (⟪partialSum E β S ξ, partialSum E β S ξ⟫_ℂ).re = ‖partialSum E β S ξ‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← h3, partialSum, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [inner_sum, Finset.sum_eq_single p]
    · rw [tensorWith_inner, inner_mode_mode hE hL hβ, ite_eq_left rfl, one_mul]
      exact hself p
    · intro q _ hq
      rw [tensorWith_inner, inner_mode_mode hE hL hβ, ite_eq_right (Ne.symm hq), zero_mul]
    · exact fun h => (h hp).elim
  have h4 := norm_sub_sq (𝕜 := ℂ) ζ (partialSum E β S ξ)
  rw [h4, h2]
  change ‖ζ‖ ^ 2 - 2 * (⟪ζ, partialSum E β S ξ⟫_ℂ).re + _ = _
  rw [h1]
  ring

theorem tendsto_partialSum (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    {ξ : H (L := L) (m + 1)} (h : IsBosonic volume ξ) :
    Tendsto (fun S : Finset (Fin 3 → ℕ) => partialSum E β S ξ) atTop
      (𝓝 (gAt (bm_boxInd E β) (0 : Fin (m + 1)) ξ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun S : Finset (Fin 3 → ℕ) =>
      ‖gAt (bm_boxInd E β) (0 : Fin (m + 1)) ξ - partialSum E β S ξ‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_sub_partialSum hE hL hβ]
    have h2 := (hasSum_modes hE hL hβ h).const_sub (‖gAt (bm_boxInd E β) (0 : Fin (m + 1)) ξ‖ ^ 2)
    rwa [sub_self] at h2
  have h3 := h1.sqrt
  rw [Real.sqrt_zero] at h3
  refine h3.congr fun S => ?_
  rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

theorem QAt_gAt (δ : Fin 3 → Fin E) (ξ : H (L := L) (m + 1)) :
    QAt 1 (subCell E β δ) (0 : Fin (m + 1)) (gAt (bm_boxInd E β) (0 : Fin (m + 1)) ξ) =
      QAt 1 (subCell E β δ) (0 : Fin (m + 1)) ξ := by
  have h1 : InBox E β (mode (L := L) 1 (subCell E β δ) 0) := by
    filter_upwards [inBox_mode (L := L) 1 (subCell E β δ) 0] with x hx hn
    exact hx fun h => hn (subCell_subset δ h)
  have h2 : boxOne (L := L) 1 (subCell E β δ) ∘L boxOne E β = boxOne 1 (subCell E β δ) :=
    mulOp_mulOp _ _ _ fun x => by
      by_cases hx : x ∈ cell L ((1 : ℕ) : ℝ) (subCell E β δ)
      · rw [boxInd, boxInd, Set.indicator_of_mem hx, Set.indicator_of_mem (subCell_subset δ hx)]
        simp
      · rw [boxInd, Set.indicator_of_notMem hx, zero_mul]
  have h3 : boxQ (L := L) 1 (subCell E β δ) ∘L boxOne E β = boxQ 1 (subCell E β δ) := by
    ext1 κ
    rw [ContinuousLinearMap.comp_apply, boxQ_apply, boxQ_apply, ← inner_proj (boxOne_adjoint E β),
      boxOne_apply h1]
    congr 1
    exact congrArg (fun B : Lp ℂ 2 (volume : Measure (Torus L)) →L[ℂ] _ => B κ) h2
  have h4 := (isLift_QAt (L := L) 1 (subCell E β δ) (0 : Fin (m + 1))).comp
    (isLift_gAt (bm_boxInd E β) 0)
  change IsLift volume 0 (boxQ (L := L) 1 (subCell E β δ) ∘L boxOne E β) _ at h4
  rw [h3] at h4
  exact congrArg (fun B : H (L := L) (m + 1) →L[ℂ] _ => B ξ) (h4.unique (isLift_QAt _ _ _))

theorem sum_QAt_le (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) {ξ : H (L := L) (m + 1)}
    (h : IsBosonic volume ξ) :
    ∑ δ : Fin 3 → Fin E, ‖QAt 1 (subCell E β δ) (0 : Fin (m + 1)) ξ‖ₑ ^ 2 ≤
      ∑' q : Fin 3 → ℕ, wt E q *
        ‖(tensorWith volume m (mode (L := L) E β q)).adjoint ξ‖ₑ ^ 2 := by
  have h1 : Tendsto (fun S : Finset (Fin 3 → ℕ) => ∑ δ : Fin 3 → Fin E,
      ‖QAt 1 (subCell E β δ) (0 : Fin (m + 1)) (partialSum E β S ξ)‖ₑ ^ 2) atTop
      (𝓝 (∑ δ : Fin 3 → Fin E, ‖QAt 1 (subCell E β δ) (0 : Fin (m + 1)) ξ‖ₑ ^ 2)) := by
    refine tendsto_finsetSum _ fun δ _ => ?_
    have h2 := (((QAt (L := L) 1 (subCell E β δ) (0 : Fin (m + 1))).continuous.tendsto _).comp
      (tendsto_partialSum hE hL hβ h)).enorm
    rw [QAt_gAt] at h2
    exact ((ENNReal.continuous_pow 2).tendsto _).comp h2
  exact le_of_tendsto' h1 fun S => (sum_QAt_finite_le hE hL hβ S _).trans
    (ENNReal.sum_le_tsum S)

/-! ### All particles -/

theorem norm_QAt_eq {q : Fin 3 → ℕ} {ξ : H (L := L) (m + 1)} (h : IsBosonic volume ξ)
    (i : Fin (m + 1)) : ‖QAt E q i ξ‖ = ‖QAt E q 0 ξ‖ := by
  have h7 := QAt_relabel (E := E) (β := q) (i := (0 : Fin (m + 1))) (Equiv.swap 0 i) ξ
  rw [Equiv.swap_apply_left, h] at h7
  rw [← h7, norm_relabel]

theorem ofReal_nPlus {q : Fin 3 → ℕ} (hu : ‖mode (L := L) E q 0‖ = 1) {ξ : H (L := L) (m + 1)}
    (h : IsBosonic volume ξ) :
    ENNReal.ofReal (⟪ξ, nPlus E q (m + 1) ξ⟫_ℂ).re = (m + 1 : ℕ) * ‖QAt E q 0 ξ‖ₑ ^ 2 := by
  rw [re_inner_nPlus hu h, Finset.sum_congr rfl fun i _ => by rw [norm_QAt_eq h i],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, enorm_sq_eq_ofReal]

/-- **The excitations of the unit cells** are bounded by the kinetic energy of the box, cut off at
frequency one. -/
theorem sum_nPlus_le (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) {N : ℕ}
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    ∑ δ : Fin 3 → Fin E, ENNReal.ofReal (⟪ξ, nPlus 1 (subCell E β δ) N ξ⟫_ℂ).re ≤
      256 * ∑' q : {q : Fin 3 → ℕ // q ≠ 0}, ENNReal.ofReal (min (freq E q ^ 2) 1) *
        occMean (mode E β q) ξ := by
  cases N with
  | zero =>
    have h1 : ∀ δ : Fin 3 → Fin E, nPlus 1 (subCell E β δ) 0 ξ = 0 := fun δ => by
      rw [nPlus_eq h]; simp
    simp [h1]
  | succ m =>
    have h1 : ∀ δ : Fin 3 → Fin E, ENNReal.ofReal (⟪ξ, nPlus 1 (subCell E β δ) (m + 1) ξ⟫_ℂ).re =
        (m + 1 : ℕ) * ‖QAt 1 (subCell E β δ) 0 ξ‖ₑ ^ 2 := fun δ =>
      ofReal_nPlus (norm_const_mode hL (subCell_lt hβ δ)) h
    simp_rw [h1]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_right (sum_QAt_le hE hL hβ h) _).trans (le_of_eq ?_)
    have h2 : Function.support (fun q : Fin 3 → ℕ => wt E q *
        ‖(tensorWith volume m (mode (L := L) E β q)).adjoint ξ‖ₑ ^ 2) ⊆ {q | q ≠ 0} := by
      rintro q hq rfl
      exact hq (by simp only [wt_zero, zero_mul])
    rw [← tsum_subtype_eq_of_support_subset h2, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun q => ?_
    change _ = 256 * (_ * ‖ann volume (mode E β q) m ξ‖ₑ ^ 2)
    rw [enorm_sq_eq_ofReal (ann volume (mode E β q) m ξ), norm_ann_sq,
      symmetrize_of_isBosonic volume h, ofReal_succ_mul, ← enorm_sq_eq_ofReal, wt,
      ENNReal.ofReal_mul (by norm_num)]
    rw [show ENNReal.ofReal 256 = 256 by norm_num]
    ring

end LandauDrag.CellAux
