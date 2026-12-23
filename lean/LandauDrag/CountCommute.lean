-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock
public import LandauDrag.L2

@[expose] public section

/-!
# The number of particles in a box commutes with the operators of that box
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LandauDrag

section General

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem cut_adjoint (s : Set Y) (hs : MeasurableSet s) :
    (cut s hs : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν).adjoint = cut s hs := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro F G
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cut_coe s hs F, cut_coe s hs G] with x h1 h2
  rw [h1, h2]
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, inner_zero_left, inner_zero_right]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

theorem cut_relabel {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Set (Fin m → X)) (hs : MeasurableSet s)
    (hinv : ∀ x : Fin m → X, (fun i => x (σ i)) ∈ s ↔ x ∈ s) :
    cut s hs ∘L relabel μ m σ = relabel μ m σ ∘L cut s hs := by
  ext1 F
  ext1
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [cut_coe s hs (relabel μ m σ F), relabel_coe μ m σ F,
    relabel_coe μ m σ (cut s hs F),
    (measurePreserving_relabel μ m σ).quasiMeasurePreserving.ae (cut_coe s hs F)]
    with x h1 h2 h3 h4
  rw [h1, h3, h4]
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hinv x).2 hx), h2]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx ((hinv x).1 h))]

theorem cut_symmetrize {m : ℕ} (s : Set (Fin m → X)) (hs : MeasurableSet s)
    (hinv : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → X), (fun i => x (σ i)) ∈ s ↔ x ∈ s) :
    cut s hs ∘L symmetrize μ m = symmetrize μ m ∘L cut s hs := by
  rw [symmetrize, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  congr 1
  ext1 F
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact congrArg (fun A : HN μ m →L[ℂ] HN μ m => A F) (cut_relabel μ σ s hs (hinv σ))

theorem cut_tensorWith {m : ℕ} (u : Lp ℂ 2 μ) (s' : Set (Fin (m + 1) → X))
    (hs' : MeasurableSet s') (s : Set (Fin m → X)) (hs : MeasurableSet s) (A : Set X)
    (hu : ∀ᵐ x ∂μ, u x ≠ 0 → x ∈ A)
    (hA : ∀ x : Fin (m + 1) → X, x 0 ∈ A → (x ∈ s' ↔ Fin.tail x ∈ s)) :
    cut s' hs' ∘L tensorWith μ m u = tensorWith μ m u ∘L cut s hs := by
  ext1 F
  ext1
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [cut_coe s' hs' (tensorWith μ m u F), tensorWith_coe μ m u F,
    tensorWith_coe μ m u (cut s hs F), (tail_quasi μ m).ae (cut_coe s hs F),
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin (m + 1) => μ) 0).ae hu]
    with x h1 h2 h3 h4 h5
  rw [h1, h3, h4]
  by_cases h0 : u (x 0) = 0
  · rw [h0, zero_mul]
    by_cases hx : x ∈ s'
    · rw [Set.indicator_of_mem hx, h2, h0, zero_mul]
    · rw [Set.indicator_of_notMem hx]
  · have hiff := hA x (h5 h0)
    by_cases hx : x ∈ s'
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.1 hx), h2]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hiff.2 h)), mul_zero]

/-- Annihilation in an orbital supported in `A` lowers the number of particles in `A` by one. -/
theorem ann_cut {m : ℕ} (u : Lp ℂ 2 μ) (s' : Set (Fin (m + 1) → X))
    (hs' : MeasurableSet s') (s : Set (Fin m → X)) (hs : MeasurableSet s) (A : Set X)
    (hu : ∀ᵐ x ∂μ, u x ≠ 0 → x ∈ A)
    (hinv : ∀ (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → X),
      (fun i => x (σ i)) ∈ s' ↔ x ∈ s')
    (hA : ∀ x : Fin (m + 1) → X, x 0 ∈ A → (x ∈ s' ↔ Fin.tail x ∈ s)) :
    ann μ u m ∘L cut s' hs' = cut s hs ∘L ann μ u m := by
  have h1 : (tensorWith μ m u).adjoint ∘L cut s' hs' = cut s hs ∘L (tensorWith μ m u).adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint (cut_tensorWith μ u s' hs' s hs A hu hA)
    rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, cut_adjoint,
      cut_adjoint] at h
  rw [ann, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_assoc, ← cut_symmetrize μ s' hs' hinv,
    ← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.comp_assoc]

theorem occ_cut {m : ℕ} (u : Lp ℂ 2 μ) (s' : Set (Fin (m + 1) → X))
    (hs' : MeasurableSet s') (s : Set (Fin m → X)) (hs : MeasurableSet s) (A : Set X)
    (hu : ∀ᵐ x ∂μ, u x ≠ 0 → x ∈ A)
    (hinv : ∀ (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → X),
      (fun i => x (σ i)) ∈ s' ↔ x ∈ s')
    (hA : ∀ x : Fin (m + 1) → X, x 0 ∈ A → (x ∈ s' ↔ Fin.tail x ∈ s)) :
    occ μ u (m + 1) ∘L cut s' hs' = cut s' hs' ∘L occ μ u (m + 1) := by
  have h1 := ann_cut μ u s' hs' s hs A hu hinv hA
  have h2 : cre μ u m ∘L cut s hs = cut s' hs' ∘L cre μ u m := by
    have h := congrArg ContinuousLinearMap.adjoint h1
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, cut_adjoint,
      cut_adjoint] at h
    exact h.symm
  rw [occ, ContinuousLinearMap.comp_assoc, h1, ← ContinuousLinearMap.comp_assoc, h2,
    ContinuousLinearMap.comp_assoc]

end General

variable {L : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
theorem countIn_relabel (A : Set (Torus L)) {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Config L N) :
    countIn A (fun i => x (σ i)) = countIn A x :=
  Equiv.sum_comp σ fun i => A.indicator (fun _ => 1) (x i)

omit [Fact (0 < L)] in
theorem countIn_tail (A : Set (Torus L)) {m : ℕ} (x : Config L (m + 1)) (h : x 0 ∈ A) :
    countIn A x = countIn A (Fin.tail x) + 1 := by
  rw [countIn, Fin.sum_univ_succ, Set.indicator_of_mem h, add_comm]
  rfl

theorem mode_support (E : ℕ) (β q : Fin 3 → ℕ) :
    ∀ᵐ x ∂(volume : Measure (Torus L)), mode E β q x ≠ 0 → x ∈ cell L E β := by
  filter_upwards [(MemLp.of_bound (measurable_cosine (L := L) E β q).aestronglyMeasurable _
    (Filter.Eventually.of_forall (cosine_bound E β q))).coeFn_toLp] with x hx h
  by_contra hc
  refine h ?_
  rw [mode, hx, cosine, Set.indicator_of_notMem hc]

theorem occ_cutCount (E : ℕ) (β q : Fin 3 → ℕ) (S : Set ℕ) (N : ℕ) :
    Commute (occ volume (mode (L := L) E β q) N) (cutCount E β S N) := by
  cases N with
  | zero => exact Commute.zero_left _
  | succ m =>
    refine occ_cut volume (mode (L := L) E β q) _ _
      (countIn (cell L E β) ⁻¹' {n | n + 1 ∈ S})
      (measurable_countIn (measurableSet_cell (E : ℝ) β) MeasurableSet.of_discrete)
      (cell L E β) (mode_support E β q) (fun σ x => ?_) (fun x hx => ?_)
    · change countIn (cell L E β) (fun i => x (σ i)) ∈ S ↔ countIn (cell L E β) x ∈ S
      rw [countIn_relabel]
    · change countIn (cell L E β) x ∈ S ↔ countIn (cell L E β) (Fin.tail x) + 1 ∈ S
      rw [countIn_tail _ x hx]

theorem nLow_cutCount (E : ℕ) (J : ℝ) (β : Fin 3 → ℕ) (S : Set ℕ) (N : ℕ) :
    Commute (nLow (L := L) E J β N) (cutCount E β S N) :=
  Commute.sum_left _ _ _ fun q _ => occ_cutCount E β q S N

end LandauDrag
