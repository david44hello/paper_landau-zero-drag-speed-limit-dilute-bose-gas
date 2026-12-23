-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.StaticSetup
public import LandauDrag.Targets.LinearLift

@[expose] public section

/-!
# The number of excitations of a box

On symmetric functions the operator `N₊` is the sum over the particles of the projection `Q` onto
the functions in the box that are orthogonal to the constant mode. This gives the bounds of
annihilation and creation operators by `N₊`, the splitting of a multiplication operator into its
constant and excited blocks, and its commutator with `N₊`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.LinearAux

/-! ### Blocks of a one-particle operator -/

section Blocks

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {g e : G →L[ℂ] G}

theorem inner_self_real (hgs : g.adjoint = g) (u : G) : conj ⟪u, g u⟫_ℂ = ⟪u, g u⟫_ℂ := by
  rw [inner_conj_symm, inner_proj hgs]

theorem block_inner (hgs : g.adjoint = g) (heg : e ∘L g = g) (u w : G) :
    ⟪(e - InnerProductSpace.rankOne ℂ u u) (g u), w⟫_ℂ =
      ⟪u, g w⟫_ℂ - ⟪u, g u⟫_ℂ * ⟪u, w⟫_ℂ := by
  have h1 : e (g u) = g u := congrArg (fun A : G →L[ℂ] G => A u) heg
  rw [_root_.sub_apply, InnerProductSpace.rankOne_apply, h1, inner_sub_left, inner_smul_left,
    inner_self_real hgs, inner_proj hgs]

/-- The splitting of a self-adjoint operator `g = e g = g e` into blocks. -/
theorem block_decomp (hgs : g.adjoint = g) (heg : e ∘L g = g) (hge : g ∘L e = g) (u : G) :
    g = ⟪u, g u⟫_ℂ • InnerProductSpace.rankOne ℂ u u +
      InnerProductSpace.rankOne ℂ ((e - InnerProductSpace.rankOne ℂ u u) (g u)) u +
      InnerProductSpace.rankOne ℂ u ((e - InnerProductSpace.rankOne ℂ u u) (g u)) +
      (e - InnerProductSpace.rankOne ℂ u u) ∘L (g ∘L (e - InnerProductSpace.rankOne ℂ u u)) := by
  have h1 : ∀ x, e (g x) = g x := fun x => congrArg (fun A : G →L[ℂ] G => A x) heg
  have h2 : ∀ x, g (e x) = g x := fun x => congrArg (fun A : G →L[ℂ] G => A x) hge
  ext w
  rw [_root_.add_apply, _root_.add_apply, _root_.add_apply, _root_.smul_apply,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, block_inner hgs heg, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  simp only [_root_.sub_apply, InnerProductSpace.rankOne_apply, map_sub, map_smul, h1, h2,
    inner_sub_right, inner_smul_right]
  module

theorem block_comm (hgs : g.adjoint = g) (heg : e ∘L g = g) (hge : g ∘L e = g) (u : G) :
    (e - InnerProductSpace.rankOne ℂ u u) ∘L g - g ∘L (e - InnerProductSpace.rankOne ℂ u u) =
      InnerProductSpace.rankOne ℂ ((e - InnerProductSpace.rankOne ℂ u u) (g u)) u -
      InnerProductSpace.rankOne ℂ u ((e - InnerProductSpace.rankOne ℂ u u) (g u)) := by
  have h1 : ∀ x, e (g x) = g x := fun x => congrArg (fun A : G →L[ℂ] G => A x) heg
  have h2 : ∀ x, g (e x) = g x := fun x => congrArg (fun A : G →L[ℂ] G => A x) hge
  ext w
  rw [_root_.sub_apply, _root_.sub_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, block_inner hgs heg, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  simp only [_root_.sub_apply, InnerProductSpace.rankOne_apply, map_sub, map_smul, h1, h2]
  module

end Blocks

/-! ### The squared norm of `a(κ) ξ` -/

section Quad

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The squared norm of `a(κ) ξ`, zero without particles. -/
def annSq (κ : Lp ℂ 2 μ) : (m : ℕ) → HN μ m → ℝ
  | 0, _ => 0
  | m + 1, ξ => ‖ann μ κ m ξ‖ ^ 2

theorem annSq_zero (κ : Lp ℂ 2 μ) (ξ : HN μ 0) : annSq μ κ 0 ξ = 0 := rfl

theorem annSq_succ (κ : Lp ℂ 2 μ) (m : ℕ) (ξ : HN μ (m + 1)) :
    annSq μ κ (m + 1) ξ = ‖ann μ κ m ξ‖ ^ 2 := rfl

theorem hop_zero (f h : Lp ℂ 2 μ) (ξ : HN μ 0) : hop μ f h 0 ξ = 0 := rfl

theorem hop_succ (f h : Lp ℂ 2 μ) (m : ℕ) (ξ : HN μ (m + 1)) :
    hop μ f h (m + 1) ξ = cre μ f m (ann μ h m ξ) := rfl

theorem annSq_comm (f h : Lp ℂ 2 μ) (m : ℕ) (ξ : HN μ (m + 1)) :
    annSq μ f m (ann μ h m ξ) = annSq μ h m (ann μ f m ξ) := by
  cases m with
  | zero => rw [annSq_zero, annSq_zero]
  | succ m => rw [annSq_succ, annSq_succ, ann_ann]

theorem annSq_nonneg (κ : Lp ℂ 2 μ) (m : ℕ) (ξ : HN μ m) : 0 ≤ annSq μ κ m ξ := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact sq_nonneg _

theorem inner_hop_self (κ : Lp ℂ 2 μ) (m : ℕ) (ξ : HN μ m) :
    ⟪ξ, hop μ κ κ m ξ⟫_ℂ = (annSq μ κ m ξ : ℂ) := by
  cases m with
  | zero => simp [hop, annSq]
  | succ m =>
    change ⟪ξ, cre μ κ m (ann μ κ m ξ)⟫_ℂ = ((‖ann μ κ m ξ‖ ^ 2 : ℝ) : ℂ)
    rw [cre, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp

/-- The commutation relation for every number of particles. -/
theorem ann_cre_hop (f g : Lp ℂ 2 μ) (m : ℕ) {ξ : HN μ m} (h : IsBosonic μ ξ) :
    ann μ f m (cre μ g m ξ) = hop μ g f m ξ + ⟪f, g⟫_ℂ • ξ := by
  cases m with
  | zero => rw [ann_cre_zero]; simp [hop]
  | succ m => exact ann_cre μ f g m h

theorem norm_cre_sq (κ : Lp ℂ 2 μ) (m : ℕ) {ξ : HN μ m} (h : IsBosonic μ ξ) :
    ‖cre μ κ m ξ‖ ^ 2 = annSq μ κ m ξ + ‖κ‖ ^ 2 * ‖ξ‖ ^ 2 := by
  have h1 : ⟪cre μ κ m ξ, cre μ κ m ξ⟫_ℂ = ⟪ξ, ann μ κ m (cre μ κ m ξ)⟫_ℂ := by
    conv_lhs => rw [cre]
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [ann_cre_hop μ κ κ m h, inner_add_right, inner_hop_self, inner_smul_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((‖cre μ κ m ξ‖ ^ 2 : ℝ) : ℂ) =
      ((annSq μ κ m ξ + ‖κ‖ ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simpa using h1
  exact_mod_cast h2

/-- `a*(u) a(u)` commutes with creation in an orthogonal orbital. -/
theorem cre_hop {u κ : Lp ℂ 2 μ} (hu : ⟪u, κ⟫_ℂ = 0) (m : ℕ) {ξ : HN μ m} (h : IsBosonic μ ξ) :
    cre μ κ m (hop μ u u m ξ) = hop μ u u (m + 1) (cre μ κ m ξ) := by
  change _ = cre μ u m (ann μ u m (cre μ κ m ξ))
  rw [ann_cre_hop μ u κ m h, hu, zero_smul, add_zero]
  cases m with
  | zero => simp [hop]
  | succ m => exact cre_cre μ κ u m _

/-- `a*(u) a(u)` commutes with annihilation in an orthogonal orbital. -/
theorem ann_hop {u κ : Lp ℂ 2 μ} (hu : ⟪κ, u⟫_ℂ = 0) (m : ℕ) (ξ : HN μ (m + 1)) :
    ann μ κ m (hop μ u u (m + 1) ξ) = hop μ u u m (ann μ κ m ξ) := by
  change ann μ κ m (cre μ u m (ann μ u m ξ)) = _
  rw [ann_cre_hop μ κ u m (isBosonic_ann μ u m ξ), hu, zero_smul, add_zero]
  cases m with
  | zero => simp [hop]
  | succ m =>
    change cre μ u m (ann μ κ m (ann μ u (m + 1) ξ)) = cre μ u m (ann μ u m (ann μ κ (m + 1) ξ))
    rw [ann_ann]

theorem isBosonic_sub {m : ℕ} {ξ η : HN μ m} (h : IsBosonic μ ξ) (h' : IsBosonic μ η) :
    IsBosonic μ (ξ - η) := fun σ => by rw [map_sub, h σ, h' σ]

theorem isBosonic_add {m : ℕ} {ξ η : HN μ m} (h : IsBosonic μ ξ) (h' : IsBosonic μ η) :
    IsBosonic μ (ξ + η) := fun σ => by rw [map_add, h σ, h' σ]

theorem isBosonic_sum {ι : Type*} (s : Finset ι) {m : ℕ} {ξ : ι → HN μ m}
    (h : ∀ i, IsBosonic μ (ξ i)) : IsBosonic μ (∑ i ∈ s, ξ i) := fun σ => by
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => h i σ

end Quad

/-! ### The projections of the box -/

variable {L : ℝ} [Fact (0 < L)]

variable (L) in
/-- The indicator function of the box. -/
def boxInd (E : ℕ) (β : Fin 3 → ℕ) : Torus L → ℂ := (cell L E β).indicator 1

theorem bm_boxInd (E : ℕ) (β : Fin 3 → ℕ) : BM (boxInd L E β) :=
  ⟨measurable_one.indicator (measurableSet_cell _ _), 1, fun x => by
    by_cases hx : x ∈ cell L E β <;> simp [boxInd, hx]⟩

theorem boxInd_real (E : ℕ) (β : Fin 3 → ℕ) (x : Torus L) :
    conj (boxInd L E β x) = boxInd L E β x := by
  by_cases hx : x ∈ cell L E β <;> simp [boxInd, hx]

/-- The orbital vanishes outside the box. -/
def InBox (E : ℕ) (β : Fin 3 → ℕ) (κ : Lp ℂ 2 (volume : Measure (Torus L))) : Prop :=
  ∀ᵐ x, x ∉ cell L E β → κ x = 0

theorem inBox_mode (E : ℕ) (β q : Fin 3 → ℕ) : InBox E β (mode (L := L) E β q) := by
  filter_upwards [mode_support (L := L) E β q] with x hx hn
  by_contra h
  exact hn (hx h)

/-- Multiplication by the indicator function of the box. -/
def boxOne (E : ℕ) (β : Fin 3 → ℕ) :
    Lp ℂ 2 (volume : Measure (Torus L)) →L[ℂ] Lp ℂ 2 (volume : Measure (Torus L)) :=
  mulOp (boxInd L E β) (bm_boxInd E β)

theorem boxOne_apply {E : ℕ} {β : Fin 3 → ℕ} {κ : Lp ℂ 2 (volume : Measure (Torus L))}
    (h : InBox E β κ) : boxOne E β κ = κ := by
  ext1
  filter_upwards [mulOp_coe (bm_boxInd E β) κ, h] with x h1 h2
  rw [boxOne, h1]
  by_cases hx : x ∈ cell L E β
  · simp [boxInd, hx]
  · rw [h2 hx, mul_zero]

theorem boxOne_adjoint (E : ℕ) (β : Fin 3 → ℕ) :
    (boxOne (L := L) E β).adjoint = boxOne E β := mulOp_adjoint _ (boxInd_real E β)

theorem boxOne_boxOne (E : ℕ) (β : Fin 3 → ℕ) :
    boxOne (L := L) E β ∘L boxOne E β = boxOne E β :=
  mulOp_mulOp _ _ _ fun x => by by_cases hx : x ∈ cell L E β <;> simp [boxInd, hx]

/-- The projection `Q` onto the functions in the box orthogonal to the constant mode. -/
def boxQ (E : ℕ) (β : Fin 3 → ℕ) :
    Lp ℂ 2 (volume : Measure (Torus L)) →L[ℂ] Lp ℂ 2 (volume : Measure (Torus L)) :=
  boxOne E β - InnerProductSpace.rankOne ℂ (mode E β 0) (mode E β 0)

theorem boxQ_apply (E : ℕ) (β : Fin 3 → ℕ) (κ : Lp ℂ 2 (volume : Measure (Torus L))) :
    boxQ E β κ = boxOne E β κ - ⟪mode E β 0, κ⟫_ℂ • mode E β 0 := rfl

theorem boxQ_eq_self {E : ℕ} {β : Fin 3 → ℕ} {κ : Lp ℂ 2 (volume : Measure (Torus L))}
    (h : InBox E β κ) (h0 : ⟪mode E β 0, κ⟫_ℂ = 0) : boxQ E β κ = κ := by
  rw [boxQ_apply, boxOne_apply h, h0, zero_smul, sub_zero]

theorem boxQ_adjoint (E : ℕ) (β : Fin 3 → ℕ) : (boxQ (L := L) E β).adjoint = boxQ E β := by
  rw [boxQ, map_sub, boxOne_adjoint, InnerProductSpace.adjoint_rankOne]

theorem inner_boxQ {E : ℕ} {β : Fin 3 → ℕ} (hu : ‖mode (L := L) E β 0‖ = 1)
    (κ : Lp ℂ 2 (volume : Measure (Torus L))) : ⟪mode E β 0, boxQ E β κ⟫_ℂ = 0 := by
  rw [← inner_proj (boxQ_adjoint E β), boxQ_apply, boxOne_apply (inBox_mode E β 0),
    inner_self_eq_norm_sq_to_K, hu]
  simp

theorem boxQ_boxQ {E : ℕ} {β : Fin 3 → ℕ} (hu : ‖mode (L := L) E β 0‖ = 1) :
    boxQ (L := L) E β ∘L boxQ E β = boxQ E β := by
  ext1 κ
  rw [ContinuousLinearMap.comp_apply, boxQ_apply E β (boxQ E β κ), inner_boxQ hu, zero_smul,
    sub_zero, boxQ_apply, map_sub, map_smul, boxOne_apply (inBox_mode E β 0)]
  congr 1
  exact congrArg (fun A : Lp ℂ 2 (volume : Measure (Torus L)) →L[ℂ] _ => A κ) (boxOne_boxOne E β)

/-- The projection `Q` of the particle `i`. -/
def QAt (E : ℕ) (β : Fin 3 → ℕ) {N : ℕ} (i : Fin N) : H (L := L) N →L[ℂ] H (L := L) N :=
  mulOp (fun x : Config L N => boxInd L E β (x i)) ((bm_boxInd E β).eval i) -
    rankAt (mode E β 0) (mode E β 0) i

variable {E : ℕ} {β : Fin 3 → ℕ} {N : ℕ}

theorem isLift_QAt (E : ℕ) (β : Fin 3 → ℕ) (i : Fin N) :
    IsLift volume i (boxQ (L := L) E β) (QAt E β i) :=
  (isLift_mulOp (bm_boxInd E β) i).sub (isLift_rankAt _ _ i)

theorem QAt_adjoint (i : Fin N) : (QAt (L := L) E β i).adjoint = QAt E β i := by
  have h := (isLift_QAt (L := L) E β i).adjoint
  rw [boxQ_adjoint] at h
  exact h.unique (isLift_QAt E β i)

theorem QAt_QAt (hu : ‖mode (L := L) E β 0‖ = 1) (i : Fin N) :
    QAt (L := L) E β i ∘L QAt E β i = QAt E β i := by
  have h := (isLift_QAt (L := L) E β i).comp (isLift_QAt E β i)
  rw [boxQ_boxQ hu] at h
  exact h.unique (isLift_QAt E β i)

theorem QAt_comm {i j : Fin N} (hij : i ≠ j) : Commute (QAt (L := L) E β i) (QAt E β j) :=
  (isLift_QAt E β i).comm hij (isLift_QAt E β j)

/-- The projections of two particles are related by a relabelling. -/
theorem QAt_relabel {i : Fin N} (σ : Equiv.Perm (Fin N)) (ξ : H (L := L) N) :
    relabel volume N σ (QAt E β i ξ) = QAt E β (σ i) (relabel volume N σ ξ) := by
  have h : relabel volume N σ ∘L QAt (L := L) E β i = QAt E β (σ i) ∘L relabel volume N σ := by
    refine ext_prodVec_apply volume fun ψ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, (isLift_QAt E β i).apply,
      relabel_prodVec, relabel_prodVec, (isLift_QAt E β (σ i)).apply, Equiv.symm_apply_apply]
    congr 1
    funext a
    by_cases ha : a = σ i
    · subst ha; rw [Equiv.symm_apply_apply, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne ha, Function.update_of_ne]
      rintro rfl
      exact ha (Equiv.apply_symm_apply σ a).symm
  exact congrArg (fun A : H (L := L) N →L[ℂ] H (L := L) N => A ξ) h

omit [Fact (0 < L)] in
theorem countIn_le (A : Set (Torus L)) (x : Config L N) : countIn A x ≤ N := by
  calc countIn A x ≤ ∑ _i : Fin N, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : x i ∈ A <;> simp [h]
    _ = N := by simp

theorem countIn_cast (E : ℕ) (β : Fin 3 → ℕ) (x : Config L N) :
    ((countIn (cell L E β) x : ℕ) : ℂ) = ∑ i, boxInd L E β (x i) := by
  rw [countIn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x i ∈ cell L E β <;> simp [boxInd, h]

theorem cutCount_coe (n : ℕ) (ξ : H (L := L) N) :
    (cutCount E β {n} N ξ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => if countIn (cell L E β) x = n then ξ x else 0 := by
  filter_upwards [cut_coe {x : Config L N | countIn (cell L E β) x ∈ ({n} : Set ℕ)}
    (measurable_countIn (measurableSet_cell (E : ℝ) β) (MeasurableSet.of_discrete)) ξ] with x hx
  rw [cutCount, hx]
  by_cases h : countIn (cell L E β) x = n
  · rw [ite_eq_left h, Set.indicator_of_mem (show x ∈ _ from h)]
  · rw [ite_eq_right h, Set.indicator_of_notMem (show x ∉ _ from h)]

theorem countOp_eq (ξ : H (L := L) N) :
    countOp E β N ξ =
      ∑ i, mulOp (fun x : Config L N => boxInd L E β (x i)) ((bm_boxInd E β).eval i) ξ := by
  have h0 : countOp E β N ξ = ∑ n ∈ Finset.range (N + 1), (n : ℂ) • cutCount E β {n} N ξ := by
    rw [countOp, _root_.sum_apply]
    rfl
  rw [h0]
  ext1
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (N + 1))
      fun n => (n : ℂ) • cutCount E β {n} N ξ,
    Lp.coeFn_fun_finsetSum Finset.univ
      fun i => mulOp (fun x : Config L N => boxInd L E β (x i)) ((bm_boxInd E β).eval i) ξ,
    ae_all_iff.2 fun n : ℕ => Lp.coeFn_smul (n : ℂ) (cutCount E β {n} N ξ),
    ae_all_iff.2 fun n : ℕ => cutCount_coe (E := E) (β := β) n ξ,
    ae_all_iff.2 fun i : Fin N => mulOp_coe ((bm_boxInd (L := L) E β).eval i) ξ]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Finset.sum_congr rfl fun i _ => h5 i, ← Finset.sum_mul, ← countIn_cast,
    Finset.sum_eq_single (countIn (cell L E β) x)]
  · rw [h3, Pi.smul_apply, h4, ite_eq_left rfl, smul_eq_mul]
  · intro n _ hn
    rw [h3, Pi.smul_apply, h4, ite_eq_right (Ne.symm hn), smul_zero]
  · intro hn
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (countIn_le _ x))) hn

/-- The number of excitations of symmetric functions is a sum over the particles. -/
theorem nPlus_eq {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    nPlus E β N ξ = ∑ i, QAt E β i ξ := by
  rw [nPlus, _root_.sub_apply, countOp_eq, occ_eq_hop, ← sum_rankAt volume _ _ h,
    ← Finset.sum_sub_distrib]
  rfl

/-! ### Functions with a fixed number of particles in the box -/

variable (E β) in
/-- There are exactly `n` particles in the box. -/
def HasCount (n : ℕ) (ξ : H (L := L) N) : Prop := cutCount E β {n} N ξ = ξ

theorem hasCount_iff {n : ℕ} {ξ : H (L := L) N} :
    HasCount E β n ξ ↔ ∀ᵐ x ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus L)),
      countIn (cell L E β) x ≠ n → ξ x = 0 := by
  constructor
  · intro h
    have h1 := cutCount_coe (E := E) (β := β) n ξ
    rw [show cutCount E β {n} N ξ = ξ from h] at h1
    filter_upwards [h1] with x hx hn
    rw [hx, ite_eq_right hn]
  · intro h
    change cutCount E β {n} N ξ = ξ
    ext1
    filter_upwards [cutCount_coe (E := E) (β := β) n ξ, h] with x h1 h2
    rw [h1]
    by_cases hn : countIn (cell L E β) x = n
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn, h2 hn]

theorem countOp_of_count {n : ℕ} {ξ : H (L := L) N} (h : HasCount E β n ξ) :
    countOp E β N ξ = (n : ℂ) • ξ := by
  rw [countOp_eq]
  ext1
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun i => mulOp (fun x : Config L N => boxInd L E β (x i)) ((bm_boxInd E β).eval i) ξ,
    ae_all_iff.2 fun i : Fin N => mulOp_coe ((bm_boxInd (L := L) E β).eval i) ξ,
    Lp.coeFn_smul (n : ℂ) ξ, hasCount_iff.1 h] with x h1 h2 h3 h4
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul, ← countIn_cast, h3,
    Pi.smul_apply, smul_eq_mul]
  by_cases hn : countIn (cell L E β) x = n
  · rw [hn]
  · rw [h4 hn, mul_zero, mul_zero]

theorem nPlus_of_count {n : ℕ} {ξ : H (L := L) N} (h : HasCount E β n ξ) :
    nPlus E β N ξ = (n : ℂ) • ξ - hop volume (mode E β 0) (mode E β 0) N ξ := by
  rw [nPlus, _root_.sub_apply, countOp_of_count h, occ_eq_hop]

theorem isBosonic_nPlus' {n : ℕ} {ξ : H (L := L) N} (h : HasCount E β n ξ)
    (hξ : IsBosonic volume ξ) : IsBosonic volume (nPlus E β N ξ) := by
  rw [nPlus_of_count h]
  exact isBosonic_sub _ (isBosonic_smul _ _ hξ) (isBosonic_hop _ _ _ _ _)

theorem ann_cutCount {κ : Lp ℂ 2 (volume : Measure (Torus L))} (hκ : InBox E β κ) (n : ℕ) :
    ann volume κ N ∘L cutCount E β {n + 1} (N + 1) = cutCount E β {n} N ∘L ann volume κ N := by
  refine ann_cut volume κ _ _ _ _ (cell L E β) ?_ (fun σ x => ?_) fun x hx => ?_
  · filter_upwards [hκ] with x hx h
    by_contra hc
    exact h (hx hc)
  · change countIn (cell L E β) (fun i => x (σ i)) ∈ ({n + 1} : Set ℕ) ↔
      countIn (cell L E β) x ∈ ({n + 1} : Set ℕ)
    rw [countIn_relabel]
  · change countIn (cell L E β) x = n + 1 ↔ countIn (cell L E β) (Fin.tail x) = n
    rw [countIn_tail _ x hx]
    omega

theorem HasCount.ann {κ : Lp ℂ 2 (volume : Measure (Torus L))} (hκ : InBox E β κ) {n : ℕ}
    {ξ : H (L := L) (N + 1)} (h : HasCount E β (n + 1) ξ) :
    HasCount E β n (ann volume κ N ξ) := by
  have h1 := congrArg (fun A : H (L := L) (N + 1) →L[ℂ] H (L := L) N => A ξ) (ann_cutCount hκ n)
  change LandauDrag.ann volume κ N (cutCount E β {n + 1} (N + 1) ξ) = _ at h1
  rw [show cutCount E β {n + 1} (N + 1) ξ = ξ from h] at h1
  exact h1.symm

theorem HasCount.cre {κ : Lp ℂ 2 (volume : Measure (Torus L))} (hκ : InBox E β κ) {n : ℕ}
    {ξ : H (L := L) N} (h : HasCount E β n ξ) : HasCount E β (n + 1) (cre volume κ N ξ) := by
  have h1 := congrArg ContinuousLinearMap.adjoint (ann_cutCount (N := N) hκ n)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, cutCount, cutCount,
    cut_adjoint, cut_adjoint] at h1
  have h2 := congrArg (fun A : H (L := L) N →L[ℂ] H (L := L) (N + 1) => A ξ) h1
  change cutCount E β {n + 1} (N + 1) (LandauDrag.cre volume κ N ξ) =
    LandauDrag.cre volume κ N (cutCount E β {n} N ξ) at h2
  rw [show cutCount E β {n} N ξ = ξ from h] at h2
  exact h2

/-! ### Bounds by the number of excitations -/

theorem re_inner_nPlus {ξ : H (L := L) N} (hu : ‖mode (L := L) E β 0‖ = 1)
    (h : IsBosonic volume ξ) : (⟪ξ, nPlus E β N ξ⟫_ℂ).re = ∑ i, ‖QAt E β i ξ‖ ^ 2 := by
  rw [nPlus_eq h, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ⟪ξ, QAt E β i ξ⟫_ℂ = ⟪QAt E β i ξ, QAt E β i ξ⟫_ℂ := by
    rw [inner_proj (QAt_adjoint i), ← ContinuousLinearMap.comp_apply, QAt_QAt hu]
  rw [h1]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem re_inner_nPlus_nonneg {ξ : H (L := L) N} (hu : ‖mode (L := L) E β 0‖ = 1)
    (h : IsBosonic volume ξ) : 0 ≤ (⟪ξ, nPlus E β N ξ⟫_ℂ).re := by
  rw [re_inner_nPlus hu h]
  positivity

/-- `‖a(κ) ξ‖² ≤ ‖κ‖² ⟨ξ, N₊ ξ⟩` for an excited orbital `κ`. -/
theorem annSq_le {κ : Lp ℂ 2 (volume : Measure (Torus L))} (hu : ‖mode (L := L) E β 0‖ = 1)
    (hκ : boxQ E β κ = κ) {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    annSq volume κ N ξ ≤ ‖κ‖ ^ 2 * (⟪ξ, nPlus E β N ξ⟫_ℂ).re := by
  cases N with
  | zero => exact mul_nonneg (sq_nonneg _) (re_inner_nPlus_nonneg hu h)
  | succ m =>
    have h1 : QAt (L := L) E β (0 : Fin (m + 1)) ∘L tensorWith volume m κ =
        tensorWith volume m κ := by
      refine ext_prodVec_apply volume fun ψ => ?_
      have h2 := (isLift_QAt (L := L) E β (0 : Fin (m + 1))).apply (Fin.cons κ ψ)
      rw [Fin.cons_zero, hκ, Fin.update_cons_zero] at h2
      exact h2
    have h3 : (tensorWith volume m κ).adjoint ξ =
        (tensorWith volume m κ).adjoint (QAt E β 0 ξ) := by
      have h4 := congrArg ContinuousLinearMap.adjoint h1
      rw [ContinuousLinearMap.adjoint_comp, QAt_adjoint] at h4
      exact (congrArg (fun A : H (L := L) (m + 1) →L[ℂ] H (L := L) m => A ξ) h4).symm
    have h5 : ‖(tensorWith volume m κ).adjoint (QAt E β 0 ξ)‖ ≤ ‖κ‖ * ‖QAt E β 0 ξ‖ := by
      refine (tensorWith volume m κ).adjoint.le_of_opNorm_le ?_ _
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F =>
        (norm_tensorWith volume κ F).le
    have h6 : ∀ i : Fin (m + 1), ‖QAt E β i ξ‖ = ‖QAt E β 0 ξ‖ := fun i => by
      have h7 := QAt_relabel (E := E) (β := β) (i := (0 : Fin (m + 1))) (Equiv.swap 0 i) ξ
      rw [Equiv.swap_apply_left, h] at h7
      rw [← h7, norm_relabel]
    rw [re_inner_nPlus hu h, Finset.sum_congr rfl fun i _ => by rw [h6 i], Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change ‖ann volume κ m ξ‖ ^ 2 ≤ _
    rw [norm_ann_sq, symmetrize_of_isBosonic volume h, h3]
    calc ((m : ℝ) + 1) * ‖(tensorWith volume m κ).adjoint (QAt E β 0 ξ)‖ ^ 2
        ≤ ((m : ℝ) + 1) * (‖κ‖ * ‖QAt E β 0 ξ‖) ^ 2 := by gcongr
      _ = _ := by push_cast; ring

/-- The occupation of the constant mode. -/
theorem annSq_mode {n : ℕ} {ξ : H (L := L) N} (hc : HasCount E β n ξ) :
    annSq volume (mode E β 0) N ξ = n * ‖ξ‖ ^ 2 - (⟪ξ, nPlus E β N ξ⟫_ℂ).re := by
  rw [nPlus_of_count hc, inner_sub_right, inner_smul_right, inner_hop_self,
    inner_self_eq_norm_sq_to_K, Complex.sub_re, Complex.ofReal_re]
  have h1 : ((n : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2).re = n * ‖ξ‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2 : ((n : ℂ) * ((‖ξ‖ : ℂ)) ^ 2).re = n * ‖ξ‖ ^ 2 := h1
  simp only [RCLike.ofReal_eq_complex_ofReal] at *
  linarith

theorem re_inner_nPlus_le {n : ℕ} {ξ : H (L := L) N} (hc : HasCount E β n ξ) :
    (⟪ξ, nPlus E β N ξ⟫_ℂ).re ≤ n * ‖ξ‖ ^ 2 := by
  have h1 := annSq_nonneg volume (mode E β 0) N ξ
  rw [annSq_mode hc] at h1
  linarith

theorem norm_one_add {ξ : H (L := L) N} :
    ‖ξ + nPlus E β N ξ‖ ^ 2 =
      ‖ξ‖ ^ 2 + 2 * (⟪ξ, nPlus E β N ξ⟫_ℂ).re + ‖nPlus E β N ξ‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) ξ (nPlus E β N ξ)
  exact h

/-! ### The splitting of a multiplication operator -/

section Mult

variable {g : Torus L → ℂ}

/-- Multiplication by `g(x_i)`. -/
def gAt (hg : BM g) (i : Fin N) : H (L := L) N →L[ℂ] H (L := L) N :=
  mulOp (fun x : Config L N => g (x i)) (hg.eval i)

theorem isLift_gAt (hg : BM g) (i : Fin N) :
    IsLift volume i (mulOp g hg) (gAt (L := L) (N := N) hg i) := isLift_mulOp hg i

theorem boxOne_mulOp (hg : BM g) (h0 : ∀ x, x ∉ cell L E β → g x = 0) :
    boxOne E β ∘L mulOp g hg = mulOp g hg :=
  mulOp_mulOp _ _ _ fun x => by
    by_cases hx : x ∈ cell L E β
    · simp [boxInd, hx]
    · rw [h0 x hx, mul_zero]

theorem mulOp_boxOne (hg : BM g) (h0 : ∀ x, x ∉ cell L E β → g x = 0) :
    mulOp g hg ∘L boxOne E β = mulOp g hg :=
  mulOp_mulOp _ _ _ fun x => by
    by_cases hx : x ∈ cell L E β
    · simp [boxInd, hx]
    · rw [h0 x hx, zero_mul]

variable (E β) in
/-- The excited part `Q g u₀` of the product of `g` with the constant mode. -/
def mixed (hg : BM g) : Lp ℂ 2 (volume : Measure (Torus L)) :=
  boxQ E β (mulOp g hg (mode E β 0))

variable (E β) in
/-- The second quantisation of `Q g Q`. -/
def excited (hg : BM g) (ξ : H (L := L) N) : H (L := L) N :=
  ∑ i, QAt E β i (gAt hg i (QAt E β i ξ))

theorem norm_excited_le (hu : ‖mode (L := L) E β 0‖ = 1) (hg : BM g) {B : ℝ} (hB : 0 ≤ B)
    (hgB : ∀ x, ‖g x‖ ≤ B) {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    ‖excited E β hg ξ‖ ≤ B * ‖nPlus E β N ξ‖ := by
  have h1 : ∀ (i : Fin N) (F : H (L := L) N), ‖gAt hg i F‖ ≤ B * ‖F‖ := fun i F =>
    norm_mulOp_le (hg.eval i) (fun x => hgB (x i)) F
  have h2 : ∀ i j : Fin N, i ≠ j → Commute (QAt (L := L) E β i) (gAt hg j) := fun i j hij =>
    (isLift_QAt E β i).comm hij (isLift_gAt hg j)
  have h3 := norm_sum_compress_le (Q := fun i : Fin N => QAt (L := L) E β i)
    (g := fun i => gAt hg i) hB QAt_adjoint (QAt_QAt hu) h1 (fun i j hij => QAt_comm hij) h2 ξ
  rw [nPlus_eq h]
  exact h3

/-- The second quantisation of multiplication by `g`, split into the constant and the excited
blocks. -/
theorem sum_gAt (hg : BM g) (hr : ∀ x, conj (g x) = g x) (h0 : ∀ x, x ∉ cell L E β → g x = 0)
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    ∑ i, gAt hg i ξ =
      ⟪mode E β 0, mulOp g hg (mode E β 0)⟫_ℂ • hop volume (mode E β 0) (mode E β 0) N ξ +
      hop volume (mixed E β hg) (mode E β 0) N ξ + hop volume (mode E β 0) (mixed E β hg) N ξ +
      excited E β hg ξ := by
  have h1 : ∀ i : Fin N, gAt hg i =
      ⟪mode E β 0, mulOp g hg (mode E β 0)⟫_ℂ • rankAt (mode E β 0) (mode E β 0) i +
      rankAt (mixed E β hg) (mode E β 0) i + rankAt (mode E β 0) (mixed E β hg) i +
      QAt E β i ∘L (gAt hg i ∘L QAt E β i) := fun i => by
    have h2 := ((((isLift_rankAt (mode (L := L) E β 0) (mode E β 0) i).smul
      ⟪mode E β 0, mulOp g hg (mode E β 0)⟫_ℂ).add (isLift_rankAt (mixed E β hg) (mode E β 0) i)).add
      (isLift_rankAt (mode E β 0) (mixed E β hg) i)).add
      ((isLift_QAt E β i).comp ((isLift_gAt hg i).comp (isLift_QAt E β i)))
    have h3 : mulOp g hg = ⟪mode E β 0, mulOp g hg (mode E β 0)⟫_ℂ •
        InnerProductSpace.rankOne ℂ (mode E β 0) (mode E β 0) +
        InnerProductSpace.rankOne ℂ (mixed E β hg) (mode E β 0) +
        InnerProductSpace.rankOne ℂ (mode E β 0) (mixed E β hg) +
        boxQ E β ∘L (mulOp g hg ∘L boxQ E β) :=
      block_decomp (mulOp_adjoint hg hr) (boxOne_mulOp (E := E) (β := β) hg h0)
        (mulOp_boxOne hg h0) (mode E β 0)
    rw [← h3] at h2
    exact (isLift_gAt hg i).unique h2
  rw [← sum_rankAt volume _ _ h, ← sum_rankAt volume _ _ h, ← sum_rankAt volume _ _ h, excited,
    Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [h1 i]
  rfl

theorem isBosonic_sum_gAt (hg : BM g) {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    IsBosonic volume (∑ i, gAt hg i ξ) := by
  intro σ
  have h1 : ∀ i, relabel volume N σ (gAt hg i ξ) = gAt hg (σ i) ξ := fun i => by
    have h2 := (measurePreserving_relabel (volume : Measure (Torus L)) N σ).quasiMeasurePreserving
    have h5 := relabel_coe volume N σ ξ
    rw [h] at h5
    ext1
    filter_upwards [relabel_coe volume N σ (gAt hg i ξ), h2.ae (mulOp_coe (hg.eval i) ξ),
      mulOp_coe (hg.eval (σ i)) ξ, h5] with x h3 h4 h6 h7
    rw [h3, gAt, h4, gAt, h6, h7]
  rw [map_sum, Finset.sum_congr rfl fun i _ => h1 i]
  exact Equiv.sum_comp σ fun i => gAt hg i ξ

/-- The commutator of the number of excitations with a multiplication operator. -/
theorem nPlus_comm (hg : BM g) (hr : ∀ x, conj (g x) = g x) (h0 : ∀ x, x ∉ cell L E β → g x = 0)
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    nPlus E β N (∑ i, gAt hg i ξ) = ∑ i, gAt hg i (nPlus E β N ξ) +
      (hop volume (mixed E β hg) (mode E β 0) N ξ - hop volume (mode E β 0) (mixed E β hg) N ξ) := by
  have h1 : ∀ i : Fin N, QAt E β i ∘L gAt hg i - gAt hg i ∘L QAt E β i =
      rankAt (mixed E β hg) (mode E β 0) i - rankAt (mode E β 0) (mixed E β hg) i := fun i => by
    have h2 := (isLift_rankAt (mixed E β hg) (mode E β 0) i).sub
      (isLift_rankAt (mode E β 0) (mixed E β hg) i)
    have h3 := ((isLift_QAt E β i).comp (isLift_gAt hg i)).sub
      ((isLift_gAt hg i).comp (isLift_QAt E β i))
    have h4 : boxQ E β ∘L mulOp g hg - mulOp g hg ∘L boxQ E β =
        InnerProductSpace.rankOne ℂ (mixed E β hg) (mode E β 0) -
        InnerProductSpace.rankOne ℂ (mode E β 0) (mixed E β hg) :=
      block_comm (mulOp_adjoint hg hr) (boxOne_mulOp (E := E) (β := β) hg h0)
        (mulOp_boxOne hg h0) (mode E β 0)
    rw [h4] at h3
    exact h3.unique h2
  have h5 : ∀ i j : Fin N, QAt E β i (gAt hg j ξ) - gAt hg j (QAt E β i ξ) =
      if i = j then rankAt (mixed E β hg) (mode E β 0) i ξ -
        rankAt (mode E β 0) (mixed E β hg) i ξ else 0 := fun i j => by
    split_ifs with hij
    · subst hij
      exact congrArg (fun A : H (L := L) N →L[ℂ] H (L := L) N => A ξ) (h1 i)
    · rw [sub_eq_zero]
      exact congrArg (fun A : H (L := L) N →L[ℂ] H (L := L) N => A ξ)
        ((isLift_QAt E β i).comm hij (isLift_gAt hg j)).eq
  have h6 : ∑ i, gAt hg i (∑ j, QAt E β j ξ) = ∑ i, ∑ j, gAt hg j (QAt E β i ξ) := by
    simp_rw [map_sum]
    exact Finset.sum_comm
  rw [nPlus_eq (isBosonic_sum_gAt hg h), nPlus_eq h, ← sub_eq_iff_eq_add', h6,
    ← sum_rankAt volume _ _ h, ← sum_rankAt volume _ _ h]
  simp_rw [map_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => h5 i j, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ i)]

end Mult

/-! ### The mixed blocks -/

/-- The two mixed blocks are bounded by the square root of the box count. -/
theorem annSq_ann_le {κ : Lp ℂ 2 (volume : Measure (Torus L))} (hu : ‖mode (L := L) E β 0‖ = 1)
    (hb : InBox E β κ) (hκ : boxQ E β κ = κ) {n : ℕ} {ξ : H (L := L) (N + 1)}
    (h : IsBosonic volume ξ) (hc : HasCount E β n ξ) :
    annSq volume (mode E β 0) N (ann volume κ N ξ) + ‖ann volume κ N ξ‖ ^ 2 ≤
      n * (‖κ‖ ^ 2 * (⟪ξ, nPlus E β (N + 1) ξ⟫_ℂ).re) := by
  have h1 : ‖ann volume κ N ξ‖ ^ 2 ≤ ‖κ‖ ^ 2 * (⟪ξ, nPlus E β (N + 1) ξ⟫_ℂ).re := by
    rw [← annSq_succ]
    exact annSq_le hu hκ h
  cases n with
  | zero =>
    have h2 := re_inner_nPlus_le hc
    have h3 : ‖ann volume κ N ξ‖ ^ 2 ≤ 0 := h1.trans (by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖κ‖)
      simpa using this)
    have h4 : ann volume κ N ξ = 0 := by
      have := le_antisymm h3 (sq_nonneg _)
      simpa using this
    rw [h4]
    cases N <;> simp [annSq]
  | succ n =>
    have h2 := HasCount.ann hb hc
    have h3 := re_inner_nPlus_nonneg (E := E) (β := β) hu (isBosonic_ann volume κ N ξ)
    rw [annSq_mode h2]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

theorem norm_hop_right_le {κ : Lp ℂ 2 (volume : Measure (Torus L))}
    (hu : ‖mode (L := L) E β 0‖ = 1) (hb : InBox E β κ) (hκ : boxQ E β κ = κ) {n : ℕ}
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) (hc : HasCount E β n ξ) :
    ‖hop volume (mode E β 0) κ N ξ‖ ^ 2 ≤ n * (‖κ‖ ^ 2 * ‖ξ + nPlus E β N ξ‖ ^ 2) := by
  have h1 := re_inner_nPlus_nonneg (E := E) (β := β) hu h
  have h2 : (⟪ξ, nPlus E β N ξ⟫_ℂ).re ≤ ‖ξ + nPlus E β N ξ‖ ^ 2 := by
    rw [norm_one_add]; nlinarith [sq_nonneg ‖ξ‖, sq_nonneg ‖nPlus E β N ξ‖]
  cases N with
  | zero =>
    rw [hop_zero, norm_zero, zero_pow two_ne_zero]
    positivity
  | succ m =>
    rw [hop_succ, norm_cre_sq volume _ m (isBosonic_ann volume κ m ξ), hu, one_pow, one_mul]
    refine (annSq_ann_le hu hb hκ h hc).trans ?_
    gcongr

theorem norm_hop_left_le {κ : Lp ℂ 2 (volume : Measure (Torus L))}
    (hu : ‖mode (L := L) E β 0‖ = 1) (hb : InBox E β κ) (hκ : boxQ E β κ = κ) {n : ℕ}
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) (hc : HasCount E β n ξ) :
    ‖hop volume κ (mode E β 0) N ξ‖ ^ 2 ≤ n * (‖κ‖ ^ 2 * ‖ξ + nPlus E β N ξ‖ ^ 2) := by
  have h1 := re_inner_nPlus_nonneg (E := E) (β := β) hu h
  have h2 : (⟪ξ, nPlus E β N ξ⟫_ℂ).re + ‖ξ‖ ^ 2 ≤ ‖ξ + nPlus E β N ξ‖ ^ 2 := by
    rw [norm_one_add]; nlinarith [sq_nonneg ‖nPlus E β N ξ‖]
  cases N with
  | zero =>
    rw [hop_zero, norm_zero, zero_pow two_ne_zero]
    positivity
  | succ m =>
    rw [hop_succ, norm_cre_sq volume _ m (isBosonic_ann volume _ m ξ), annSq_comm]
    have h4 := annSq_ann_le hu hb hκ h hc
    have h5 : ‖ann volume (mode E β 0) m ξ‖ ^ 2 ≤ n * ‖ξ‖ ^ 2 := by
      rw [← annSq_succ, annSq_mode hc]
      linarith
    calc _ ≤ n * (‖κ‖ ^ 2 * (⟪ξ, nPlus E β (m + 1) ξ⟫_ℂ).re) + ‖κ‖ ^ 2 * (n * ‖ξ‖ ^ 2) := by
          gcongr
          linarith [sq_nonneg ‖ann volume κ m ξ‖]
      _ = n * (‖κ‖ ^ 2 * ((⟪ξ, nPlus E β (m + 1) ξ⟫_ℂ).re + ‖ξ‖ ^ 2)) := by ring
      _ ≤ _ := by gcongr

end LandauDrag.LinearAux
