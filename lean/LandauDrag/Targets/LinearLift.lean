-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.FockAlgebra

@[expose] public section

/-!
# Operators that act on one of the particles

A bounded operator `S` on functions of `m` particles is the lift of a one-particle operator `T` to
the particle `i` when it acts as `T` on the factor `i` of every product function. Lifts are unique,
they respect sums, products and adjoints, and lifts to different particles commute. Multiplication
operators and operators of rank one have lifts. The sum of the lifts of `|f⟩⟨h|` over all particles
is `a*(f) a(h)` on symmetric functions.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.LinearAux

/-! ### Bounded multiplication operators -/

section Mul

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- Bounded measurable functions. -/
def BM (g : Y → ℂ) : Prop := Measurable g ∧ ∃ C, ∀ x, ‖g x‖ ≤ C

theorem mul_coe {g : Y → ℂ} (h : BM g) (F : Lp ℂ 2 ν) :
    (toL2 ν (fun x => g x * F x) : Y → ℂ) =ᵐ[ν] fun x => g x * F x := by
  obtain ⟨hg, C, hC⟩ := h
  exact toL2_coe (memLp_mul_bounded hg hC F)

/-- Multiplication by a bounded measurable function. -/
def mulOp (g : Y → ℂ) (h : BM g) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun F => toL2 ν fun x => g x * F x
      map_add' := fun F G => by
        ext1
        filter_upwards [mul_coe h (F + G), Lp.coeFn_add F G, mul_coe h F, mul_coe h G,
          Lp.coeFn_add (toL2 ν fun x => g x * F x) (toL2 ν fun x => g x * G x)]
          with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h3, h4, h2, Pi.add_apply, mul_add]
      map_smul' := fun c F => by
        ext1
        filter_upwards [mul_coe h (c • F), Lp.coeFn_smul c F, mul_coe h F,
          Lp.coeFn_smul c (toL2 ν fun x => g x * F x)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h3, h2, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    (by
      obtain ⟨C, hC⟩ := h.2
      refine ⟨C, fun F => Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
      filter_upwards [mul_coe h F] with x h1
      change ‖toL2 ν (fun x => g x * F x) x‖ ≤ _
      rw [h1, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

theorem mulOp_apply {g : Y → ℂ} (h : BM g) (F : Lp ℂ 2 ν) :
    mulOp g h F = toL2 ν fun x => g x * F x := rfl

theorem mulOp_coe {g : Y → ℂ} (h : BM g) (F : Lp ℂ 2 ν) :
    (mulOp g h F : Y → ℂ) =ᵐ[ν] fun x => g x * F x := mul_coe h F

theorem norm_mulOp_le {g : Y → ℂ} (h : BM g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (F : Lp ℂ 2 ν) :
    ‖mulOp g h F‖ ≤ C * ‖F‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [mulOp_coe h F] with x h1
  rw [h1, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem mulOp_adjoint {g : Y → ℂ} (h : BM g) (hr : ∀ x, conj (g x) = g x) :
    (mulOp g h : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν).adjoint = mulOp g h := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro F G
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_coe h F, mulOp_coe h G] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, hr]
  ring

theorem mulOp_mulOp {g g' k : Y → ℂ} (h : BM g) (h' : BM g') (hk : BM k)
    (he : ∀ x, g x * g' x = k x) :
    (mulOp g h ∘L mulOp g' h' : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) = mulOp k hk := by
  ext1 F
  ext1
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [mulOp_coe h (mulOp g' h' F), mulOp_coe h' F, mulOp_coe hk F] with x h1 h2 h3
  rw [h1, h2, h3, ← he, mul_assoc]

end Mul

/-! ### Lifts -/

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem eq_zero_of_prodVec {m : ℕ} {G : HN μ m} (h : ∀ φ, ⟪prodVec μ φ, G⟫_ℂ = 0) : G = 0 :=
  prodVec_complete μ (I := fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    (c := fun _ (w : Lp ℂ 2 μ) => w) (fun _ w _ hw => inner_self_eq_zero.1 (hw w))
    (Eventually.of_forall fun _ hx => (hx fun _ => trivial).elim) h

theorem ext_prodVec {m : ℕ} {S S' : HN μ m →L[ℂ] HN μ m}
    (h : ∀ φ ψ, ⟪prodVec μ φ, S (prodVec μ ψ)⟫_ℂ = ⟪prodVec μ φ, S' (prodVec μ ψ)⟫_ℂ) :
    S = S' := by
  have h1 : ∀ ψ, S (prodVec μ ψ) = S' (prodVec μ ψ) := fun ψ => by
    rw [← sub_eq_zero]
    exact eq_zero_of_prodVec μ fun φ => by rw [inner_sub_right, h, sub_self]
  have h2 : ∀ y, S.adjoint y = S'.adjoint y := fun y => by
    rw [← sub_eq_zero]
    refine eq_zero_of_prodVec μ fun φ => ?_
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, h1, sub_self]
  have h3 : S.adjoint = S'.adjoint := ContinuousLinearMap.ext h2
  have h4 := congrArg ContinuousLinearMap.adjoint h3
  rwa [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at h4

theorem ext_prodVec_apply {m : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] {S S' : HN μ m →L[ℂ] W} (h : ∀ ψ, S (prodVec μ ψ) = S' (prodVec μ ψ)) :
    S = S' := by
  have h2 : ∀ y, S.adjoint y = S'.adjoint y := fun y => by
    rw [← sub_eq_zero]
    refine eq_zero_of_prodVec μ fun φ => ?_
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, h, sub_self]
  have h4 := congrArg ContinuousLinearMap.adjoint (ContinuousLinearMap.ext h2)
  rwa [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at h4

/-- `S` acts as `T` on the particle `i`. -/
def IsLift {m : ℕ} (i : Fin m) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (S : HN μ m →L[ℂ] HN μ m) : Prop :=
  ∀ φ ψ : Fin m → Lp ℂ 2 μ, ⟪prodVec μ φ, S (prodVec μ ψ)⟫_ℂ =
    ⟪φ i, T (ψ i)⟫_ℂ * ∏ a ∈ Finset.univ.erase i, ⟪φ a, ψ a⟫_ℂ

theorem inner_prodVec_update {m : ℕ} (i : Fin m) (φ ψ : Fin m → Lp ℂ 2 μ) (w : Lp ℂ 2 μ) :
    ⟪prodVec μ φ, prodVec μ (Function.update ψ i w)⟫_ℂ =
      ⟪φ i, w⟫_ℂ * ∏ a ∈ Finset.univ.erase i, ⟪φ a, ψ a⟫_ℂ := by
  rw [prodVec_inner, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]

variable {μ}

namespace IsLift

variable {m : ℕ} {i j : Fin m} {T T' : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {S S' : HN μ m →L[ℂ] HN μ m}

theorem apply (h : IsLift μ i T S) (ψ : Fin m → Lp ℂ 2 μ) :
    S (prodVec μ ψ) = prodVec μ (Function.update ψ i (T (ψ i))) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_prodVec μ fun φ => ?_
  rw [inner_sub_right, h, inner_prodVec_update, sub_self]

theorem of_apply (h : ∀ ψ, S (prodVec μ ψ) = prodVec μ (Function.update ψ i (T (ψ i)))) :
    IsLift μ i T S := fun φ ψ => by rw [h, inner_prodVec_update]

theorem unique (h : IsLift μ i T S) (h' : IsLift μ i T S') : S = S' :=
  ext_prodVec μ fun φ ψ => by rw [h, h']

theorem comp (h : IsLift μ i T S) (h' : IsLift μ i T' S') : IsLift μ i (T ∘L T') (S ∘L S') :=
  of_apply fun ψ => by
    rw [ContinuousLinearMap.comp_apply, h'.apply, h.apply, Function.update_self,
      Function.update_idem, ContinuousLinearMap.comp_apply]

theorem add (h : IsLift μ i T S) (h' : IsLift μ i T' S') : IsLift μ i (T + T') (S + S') :=
  fun φ ψ => by
    rw [_root_.add_apply, _root_.add_apply, inner_add_right, inner_add_right, h, h', add_mul]

theorem sub (h : IsLift μ i T S) (h' : IsLift μ i T' S') : IsLift μ i (T - T') (S - S') :=
  fun φ ψ => by
    rw [_root_.sub_apply, _root_.sub_apply, inner_sub_right, inner_sub_right, h, h', sub_mul]

theorem smul (c : ℂ) (h : IsLift μ i T S) : IsLift μ i (c • T) (c • S) :=
  fun φ ψ => by
    rw [_root_.smul_apply, _root_.smul_apply, inner_smul_right, inner_smul_right, h, mul_assoc]

theorem adjoint (h : IsLift μ i T S) : IsLift μ i T.adjoint S.adjoint := fun φ ψ => by
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, h, map_mul, inner_conj_symm, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun a _ => inner_conj_symm _ _

/-- Lifts to different particles commute. -/
theorem comm (hij : i ≠ j) (h : IsLift μ i T S) (h' : IsLift μ j T' S') : Commute S S' :=
  ext_prodVec μ fun φ ψ => by
    change ⟪_, S (S' _)⟫_ℂ = ⟪_, S' (S _)⟫_ℂ
    rw [h'.apply, h.apply, h.apply, h'.apply, Function.update_of_ne hij, Function.update_of_ne hij.symm,
      Function.update_comm hij]

end IsLift

/-! ### Existence of lifts -/

theorem BM.eval {g : X → ℂ} (h : BM g) {m : ℕ} (i : Fin m) :
    BM fun x : Fin m → X => g (x i) :=
  ⟨h.1.comp (measurable_pi_apply i), h.2.imp fun _ hC x => hC (x i)⟩

/-- Multiplication by `g(x_i)` is the lift of multiplication by `g`. -/
theorem isLift_mulOp {g : X → ℂ} (h : BM g) {m : ℕ} (i : Fin m) :
    IsLift μ i (mulOp g h) (mulOp (fun x : Fin m → X => g (x i)) (h.eval i)) := by
  refine IsLift.of_apply fun ψ => ?_
  ext1
  filter_upwards [mulOp_coe (h.eval i) (prodVec μ ψ), prodVec_coe μ ψ,
    prodVec_coe μ (Function.update ψ i (mulOp g h (ψ i))), eval_ae μ i (mulOp_coe h (ψ i))]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (a := i) Finset.univ _ (Finset.mem_univ i), Function.update_self, h4,
    mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]

theorem relabel_prodVec {m : ℕ} (σ : Equiv.Perm (Fin m)) (φ : Fin m → Lp ℂ 2 μ) :
    relabel μ m σ (prodVec μ φ) = prodVec μ fun a => φ (σ.symm a) := by
  ext1
  filter_upwards [relabel_coe μ m σ (prodVec μ φ),
    (measurePreserving_relabel μ m σ).quasiMeasurePreserving.ae (prodVec_coe μ φ),
    prodVec_coe μ fun a => φ (σ.symm a)] with x h1 h2 h3
  rw [h1, h2, h3]
  simpa using Equiv.prod_comp σ fun b => φ (σ.symm b) (x b)

/-- The operator `|f⟩⟨h|` of the particle `i`. -/
def rankAt (f h : Lp ℂ 2 μ) : ∀ {m : ℕ}, Fin m → HN μ m →L[ℂ] HN μ m
  | 0, i => i.elim0
  | m + 1, i => relabel μ (m + 1) (Equiv.swap 0 i) ∘L tensorWith μ m f ∘L
      (tensorWith μ m h).adjoint ∘L relabel μ (m + 1) (Equiv.swap 0 i)

theorem isLift_rankAt (f h : Lp ℂ 2 μ) {m : ℕ} (i : Fin m) :
    IsLift μ i (InnerProductSpace.rankOne ℂ f h) (rankAt f h i) := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    intro φ ψ
    change ⟪prodVec μ φ, relabel μ (m + 1) (Equiv.swap 0 i) (tensorWith μ m f
      ((tensorWith μ m h).adjoint (relabel μ (m + 1) (Equiv.swap 0 i) (prodVec μ ψ))))⟫_ℂ = _
    have hs : (relabel μ (m + 1) (Equiv.swap 0 i)).adjoint = relabel μ (m + 1) (Equiv.swap 0 i) := by
      rw [relabel_adjoint, Equiv.swap_inv]
    rw [← ContinuousLinearMap.adjoint_inner_left, hs, relabel_prodVec, relabel_prodVec, prodVec,
      prodVec, adjoint_tensor_tensor, tensorWith_inner, inner_smul_right, prodVec_inner,
      InnerProductSpace.rankOne_apply, inner_smul_right, Equiv.symm_swap, Equiv.swap_apply_left]
    have h1 : ∏ a : Fin m, ⟪Fin.tail (fun a => φ (Equiv.swap 0 i a)) a,
        Fin.tail (fun a => ψ (Equiv.swap 0 i a)) a⟫_ℂ =
        ∏ a ∈ Finset.univ.erase i, ⟪φ a, ψ a⟫_ℂ := by
      refine Finset.prod_bij (fun a _ => Equiv.swap 0 i a.succ) (fun a _ => ?_)
        (fun a _ b _ hab => Fin.succ_injective _ ((Equiv.swap 0 i).injective hab)) (fun b hb => ?_)
        (fun a _ => rfl)
      · refine Finset.mem_erase.2 ⟨fun h2 => ?_, Finset.mem_univ _⟩
        have h3 : Equiv.swap 0 i a.succ = Equiv.swap 0 i 0 := by rw [h2, Equiv.swap_apply_left]
        exact Fin.succ_ne_zero a ((Equiv.swap 0 i).injective h3)
      · have h2 : Equiv.swap 0 i b ≠ 0 := fun h3 => by
          have h4 : Equiv.swap 0 i b = Equiv.swap 0 i i := by rw [h3, Equiv.swap_apply_right]
          exact Finset.ne_of_mem_erase hb ((Equiv.swap 0 i).injective h4)
        obtain ⟨a, ha⟩ := Fin.exists_succ_eq.2 h2
        exact ⟨a, Finset.mem_univ _, by rw [ha, Equiv.swap_apply_self]⟩
    rw [h1]
    ring

variable (μ)

/-- The operator `a*(f) a(h)`. -/
def hop (f h : Lp ℂ 2 μ) : (m : ℕ) → HN μ m →L[ℂ] HN μ m
  | 0 => 0
  | m + 1 => cre μ f m ∘L ann μ h m

theorem occ_eq_hop (u : Lp ℂ 2 μ) (m : ℕ) : occ μ u m = hop μ u u m := by
  cases m <;> rfl

theorem sum_rankAt (f h : Lp ℂ 2 μ) {m : ℕ} {ξ : HN μ m} (hξ : IsBosonic μ ξ) :
    ∑ i, rankAt f h i ξ = hop μ f h m ξ := by
  cases m with
  | zero => simp [hop]
  | succ m =>
    have h1 : ∀ i : Fin (m + 1), rankAt f h i ξ = relabel μ (m + 1) (Equiv.swap 0 i)
        (tensorWith μ m f ((tensorWith μ m h).adjoint ξ)) := fun i => by
      change relabel μ (m + 1) (Equiv.swap 0 i) (tensorWith μ m f
        ((tensorWith μ m h).adjoint (relabel μ (m + 1) (Equiv.swap 0 i) ξ))) = _
      rw [hξ]
    rw [Finset.sum_congr rfl fun i _ => h1 i,
      ← symmetrize_tensor μ f (isBosonic_adjoint_tensor μ h hξ)]
    change _ = cre μ f m (ann μ h m ξ)
    rw [ann_of_isBosonic μ h m hξ, cre_apply, map_smul, map_smul, smul_smul, sqrt_mul_sqrt_cast]

theorem isBosonic_hop (f h : Lp ℂ 2 μ) (m : ℕ) (ξ : HN μ m) : IsBosonic μ (hop μ f h m ξ) := by
  cases m with
  | zero => exact isBosonic_zero μ 0
  | succ m => exact isBosonic_cre μ f m _

/-! ### A bound for sums of compressed operators -/

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem inner_proj {Q : G →L[ℂ] G} (hs : Q.adjoint = Q) (x y : G) : ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hs]

theorem norm_proj_le {Q : G →L[ℂ] G} (hs : Q.adjoint = Q) (hi : Q ∘L Q = Q) (x : G) :
    ‖Q x‖ ≤ ‖x‖ := by
  have h1 : ⟪Q x, Q x⟫_ℂ = ⟪x, Q x⟫_ℂ := by
    rw [inner_proj hs, ← ContinuousLinearMap.comp_apply, hi]
  have h2 : ‖Q x‖ ^ 2 ≤ ‖x‖ * ‖Q x‖ := by
    have h3 := norm_inner_le_norm (𝕜 := ℂ) x (Q x)
    rw [← h1, inner_self_eq_norm_sq_to_K] at h3
    simpa using h3
  by_cases h0 : ‖Q x‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have h4 : 0 < ‖Q x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- If the projections `Q_i` commute with each other and with `g_j`, `j ≠ i`, and `‖g_i‖ ≤ B`, then
`‖∑ Q_i g_i Q_i ξ‖ ≤ B ‖∑ Q_i ξ‖`. -/
theorem norm_sum_compress_le {ι : Type*} [Fintype ι] {Q g : ι → G →L[ℂ] G} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ i, (Q i).adjoint = Q i) (hi : ∀ i, Q i ∘L Q i = Q i)
    (hg : ∀ i x, ‖g i x‖ ≤ B * ‖x‖) (hQQ : ∀ i j, i ≠ j → Commute (Q i) (Q j))
    (hQg : ∀ i j, i ≠ j → Commute (Q i) (g j)) (ξ : G) :
    ‖∑ i, Q i (g i (Q i ξ))‖ ≤ B * ‖∑ i, Q i ξ‖ := by
  have hid : ∀ i x, Q i (Q i x) = Q i x := fun i x => congrArg (fun A : G →L[ℂ] G => A x) (hi i)
  have hc : ∀ i j, i ≠ j → ∀ x, Q i (Q j x) = Q j (Q i x) := fun i j hij x =>
    congrArg (fun A : G →L[ℂ] G => A x) (hQQ i j hij).eq
  have hcg : ∀ i j, i ≠ j → ∀ x, Q i (g j x) = g j (Q i x) := fun i j hij x =>
    congrArg (fun A : G →L[ℂ] G => A x) (hQg i j hij).eq
  have hexp : ∀ x : ι → G, ‖∑ i, x i‖ ^ 2 = ∑ i, ∑ j, (⟪x i, x j⟫_ℂ).re := fun x => by
    have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) (∑ i, x i)
    rw [← h1, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, map_sum]
    rfl
  have hterm : ∀ i j, (⟪Q i (g i (Q i ξ)), Q j (g j (Q j ξ))⟫_ℂ).re ≤
      B ^ 2 * (⟪Q i ξ, Q j ξ⟫_ℂ).re := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) (Q i (g i (Q i ξ)))
      have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (Q i ξ)
      change (⟪Q i (g i (Q i ξ)), Q i (g i (Q i ξ))⟫_ℂ).re = _ at h1
      change (⟪Q i ξ, Q i ξ⟫_ℂ).re = _ at h2
      rw [h1, h2, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_proj_le (hs i) (hi i) _).trans (hg i _)) 2
    · have h1 : ⟪Q i (g i (Q i ξ)), Q j (g j (Q j ξ))⟫_ℂ =
          ⟪g i (Q i (Q j ξ)), g j (Q i (Q j ξ))⟫_ℂ := by
        rw [← inner_proj (hs j), hc j i (Ne.symm hij), hcg j i (Ne.symm hij),
          hc j i (Ne.symm hij), inner_proj (hs i), hcg i j hij]
      have h2 : ⟪Q i ξ, Q j ξ⟫_ℂ = ⟪Q i (Q j ξ), Q i (Q j ξ)⟫_ℂ := by
        have h4 : ⟪Q i (Q j ξ), Q i (Q j ξ)⟫_ℂ = ⟪Q j (Q i ξ), Q i (Q j ξ)⟫_ℂ := by
          rw [hc i j hij ξ]
        rw [h4, inner_proj (hs j), hc j i (Ne.symm hij), hid, ← inner_proj (hs i), hid]
      rw [h1, h2]
      have h3 := inner_self_eq_norm_sq (𝕜 := ℂ) (Q i (Q j ξ))
      change (⟪Q i (Q j ξ), Q i (Q j ξ)⟫_ℂ).re = _ at h3
      rw [h3]
      calc (⟪g i (Q i (Q j ξ)), g j (Q i (Q j ξ))⟫_ℂ).re
          ≤ ‖g i (Q i (Q j ξ))‖ * ‖g j (Q i (Q j ξ))‖ := re_inner_le_norm (𝕜 := ℂ) _ _
        _ ≤ (B * ‖Q i (Q j ξ)‖) * (B * ‖Q i (Q j ξ)‖) := by
            gcongr
            · exact hg i _
            · exact hg j _
        _ = B ^ 2 * ‖Q i (Q j ξ)‖ ^ 2 := by ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, hexp, hexp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hterm i j

end LandauDrag.LinearAux
