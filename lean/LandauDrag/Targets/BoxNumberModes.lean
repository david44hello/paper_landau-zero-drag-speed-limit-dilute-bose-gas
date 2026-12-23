-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.BoxNumberCalc
public import LandauDrag.Targets.LinearNumber

@[expose] public section

/-!
# The number operators of one box

The box count, the number `N₊` of excitations and its splitting `N₊ = n_L + n_H` into the low band
and the high band, as quadratic forms on symmetric functions.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.BoxNum

open LinearAux

/-! ### Relabelling -/

section Relabel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

theorem symmetrize_relabel {m : ℕ} (σ : Equiv.Perm (Fin m)) (F : HN μ m) :
    symmetrize μ m (relabel μ m σ F) = symmetrize μ m F := by
  refine ext_inner_left ℂ fun G => ?_
  rw [← symmetrize_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
    relabel_adjoint, isBosonic_symmetrize μ G]

theorem occ_relabel (u : Lp ℂ 2 μ) (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    Commute (occ μ u m) (relabel μ m σ) := by
  cases m with
  | zero => exact Commute.zero_left _
  | succ m =>
    ext1 F
    change cre μ u m (ann μ u m (relabel μ (m + 1) σ F)) =
      relabel μ (m + 1) σ (cre μ u m (ann μ u m F))
    rw [isBosonic_cre μ u m _ σ, ann_apply, ann_apply, symmetrize_relabel]

theorem occ_nonneg (u : Lp ℂ 2 μ) (m : ℕ) : 0 ≤ occ μ u m := by
  cases m with
  | zero => exact le_rfl
  | succ m =>
    exact (ContinuousLinearMap.nonneg_iff_isPositive).2
      (ContinuousLinearMap.isPositive_adjoint_comp_self (ann μ u m))

end Relabel

theorem toL2_eq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {g : Y → ℂ} {F : Lp ℂ 2 ν}
    (h : (F : Y → ℂ) =ᵐ[ν] g) : toL2 ν g = F := by
  have hg : MemLp g 2 ν := (memLp_congr_ae h).1 (Lp.memLp F)
  ext1
  exact (toL2_coe hg).trans h.symm

variable {L : ℝ} [Fact (0 < L)] {N : ℕ} {E : ℕ} {β : Fin 3 → ℕ}

/-! ### Restriction of the box count -/

theorem cutCount_ae (S : Set ℕ) (ξ : H (L := L) N) :
    (cutCount E β S N ξ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      {x | countIn (cell L E β) x ∈ S}.indicator ξ :=
  cut_coe _ _ ξ

theorem cutCount_cutCount (S S' : Set ℕ) (ξ : H (L := L) N) :
    cutCount E β S N (cutCount E β S' N ξ) = cutCount E β (S ∩ S') N ξ := by
  ext1
  filter_upwards [cutCount_ae S (cutCount E β S' N ξ), cutCount_ae (E := E) (β := β) S' ξ,
    cutCount_ae (S ∩ S') ξ] with x h1 h2 h3
  rw [h1, h3]
  by_cases hx : countIn (cell L E β) x ∈ S <;> by_cases hx' : countIn (cell L E β) x ∈ S' <;>
    simp [Set.indicator, hx, hx', h2]

theorem cutCount_add_compl (S : Set ℕ) (ξ : H (L := L) N) :
    cutCount E β S N ξ + cutCount E β Sᶜ N ξ = ξ := by
  ext1
  filter_upwards [cutCount_ae (E := E) (β := β) S ξ, cutCount_ae (E := E) (β := β) Sᶜ ξ,
    Lp.coeFn_add (cutCount E β S N ξ) (cutCount E β Sᶜ N ξ)] with x h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2]
  by_cases hx : countIn (cell L E β) x ∈ S <;> simp [Set.indicator, hx]

theorem cutCount_comm (S S' : Set ℕ) :
    Commute (cutCount (L := L) E β S N) (cutCount E β S' N) := by
  ext1 ξ
  change cutCount E β S N (cutCount E β S' N ξ) = cutCount E β S' N (cutCount E β S N ξ)
  rw [cutCount_cutCount, cutCount_cutCount, Set.inter_comm]

theorem cutCount_relabel (S : Set ℕ) (σ : Equiv.Perm (Fin N)) :
    Commute (cutCount (L := L) E β S N) (relabel volume N σ) :=
  cut_relabel volume σ _ _ fun x => by
    change countIn (cell L E β) (fun i => x (σ i)) ∈ S ↔ countIn (cell L E β) x ∈ S
    rw [countIn_relabel]

theorem cutCount_selfAdjoint (S : Set ℕ) : IsSelfAdjoint (cutCount (L := L) E β S N) :=
  cut_adjoint _ _

theorem norm_cutCount_apply_le (S : Set ℕ) (ξ : H (L := L) N) : ‖cutCount E β S N ξ‖ ≤ ‖ξ‖ := by
  have h := (cutCount (L := L) E β S N).le_of_opNorm_le (norm_cut_le _ _) ξ
  rwa [one_mul] at h

/-! ### The box count -/

/-- The operator `countOp` is multiplication by the number of particles in the box. -/
theorem countOp_coe (ξ : H (L := L) N) :
    (countOp E β N ξ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => (countIn (cell L E β) x : ℂ) * ξ x := by
  rw [countOp_eq]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun i => mulOp (fun x : Config L N => boxInd L E β (x i)) ((bm_boxInd E β).eval i) ξ,
    ae_all_iff.2 fun i : Fin N => mulOp_coe ((bm_boxInd (L := L) E β).eval i) ξ] with x h1 h2
  rw [h1, countIn_cast, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h2 i

theorem countOp_commute {A : H (L := L) N →L[ℂ] H (L := L) N}
    (h : ∀ n : ℕ, Commute (cutCount E β {n} N) A) : Commute (countOp E β N) A :=
  Commute.sum_left _ _ _ fun n _ => (h n).smul_left (n : ℂ)

theorem countOp_selfAdjoint : IsSelfAdjoint (countOp (L := L) E β N) := by
  have h : ∀ n : ℕ, IsSelfAdjoint ((n : ℂ) • cutCount (L := L) E β {n} N) := fun n =>
    IsSelfAdjoint.smul (by rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_natCast])
      (cutCount_selfAdjoint _)
  unfold countOp
  exact isSelfAdjoint_sum (R := H (L := L) N →L[ℂ] H (L := L) N) _ fun n _ => h n

/-- On functions with at most `b` particles in the box the box count is at most `b`. -/
theorem re_inner_countOp_le {S : Set ℕ} {b : ℝ} (hS : ∀ n ∈ S, (n : ℝ) ≤ b) {ξ : H (L := L) N}
    (h : cutCount E β S N ξ = ξ) : (⟪ξ, countOp E β N ξ⟫_ℂ).re ≤ b * ‖ξ‖ ^ 2 := by
  have h1 : ‖countOp E β N ξ‖ ≤ b * ‖ξ‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    have h2 := cutCount_ae (E := E) (β := β) S ξ
    rw [h] at h2
    filter_upwards [countOp_coe (E := E) (β := β) ξ, h2] with x h3 h4
    rw [h3, norm_mul, Complex.norm_natCast]
    by_cases hx : countIn (cell L E β) x ∈ S
    · exact mul_le_mul_of_nonneg_right (hS _ hx) (norm_nonneg _)
    · rw [Set.indicator_of_notMem (show x ∉ {x | countIn (cell L E β) x ∈ S} from hx)] at h4
      rw [h4, norm_zero, mul_zero, mul_zero]
  calc (⟪ξ, countOp E β N ξ⟫_ℂ).re ≤ ‖⟪ξ, countOp E β N ξ⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖ξ‖ * ‖countOp E β N ξ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (b * ‖ξ‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = b * ‖ξ‖ ^ 2 := by ring

/-! ### The sum over the modes -/

/-- The expected number of particles in the box is the sum of the occupations of its modes. -/
theorem hasSum_annSq {k : ℕ} (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    HasSum (fun q => annSq volume (mode (L := L) E β q) N ξ) (⟪ξ, countOp E β N ξ⟫_ℂ).re := by
  cases N with
  | zero =>
    have h0 : countOp E β 0 ξ = 0 := by simp [countOp]
    rw [h0, inner_zero_right]
    exact hasSum_zero
  | succ m =>
    set f : Torus L → ℝ := (cell L E β).indicator 1 with hf
    have hfm : Measurable f := measurable_one.indicator (measurableSet_cell _ _)
    have hfb : ∀ x, |f x| ≤ 1 := fun x => by
      by_cases hx : x ∈ cell L E β <;> simp [hf, hx]
    have hf0 : ∀ x, x ∉ cell L E β → f x = 0 := fun x hx => Set.indicator_of_notMem hx _
    have h1 := inner_sum_eq_tsum hE hL hβ hfm hfb hf0 h h
    have h2 : mulVec (fun x : Config L (m + 1) => ((∑ j, f (x j) : ℝ) : ℂ)) ξ =
        countOp E β (m + 1) ξ := by
      refine toL2_eq ?_
      filter_upwards [countOp_coe (E := E) (β := β) ξ] with x hx
      rw [hx, countIn_cast, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : x j ∈ cell L E β <;> simp [hf, boxInd, hj]
    have h3 : ∀ q, (toL2 volume fun x => (f x : ℂ) * mode (L := L) E β q x) = mode E β q := by
      intro q
      refine toL2_eq ?_
      filter_upwards [inBox_mode (L := L) E β q] with x hx
      by_cases hj : x ∈ cell L E β
      · simp [hf, hj]
      · rw [hx hj, mul_zero]
    simp_rw [h2, h3] at h1
    refine (Complex.hasSum_re h1).congr_fun ?_
    intro q
    exact (re_inner_self _).symm

theorem occMean_eq (u : Lp ℂ 2 (volume : Measure (Torus L))) (ξ : H (L := L) N) :
    occMean u ξ = ENNReal.ofReal (annSq volume u N ξ) := by
  cases N with
  | zero => exact ENNReal.ofReal_zero.symm
  | succ m => exact enorm_sq_eq_ofReal _

theorem re_inner_occ (u : Lp ℂ 2 (volume : Measure (Torus L))) (ξ : H (L := L) N) :
    (⟪ξ, occ volume u N ξ⟫_ℂ).re = annSq volume u N ξ := by
  rw [occ_eq_hop, inner_hop_self, Complex.ofReal_re]

/-- The sum of the occupations over all modes outside a finite set. -/
theorem tsum_occMean {k : ℕ} (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) (s : Finset (Fin 3 → ℕ))
    {P : (Fin 3 → ℕ) → Prop} (hP : ∀ q, P q ↔ q ∉ s) :
    0 ≤ (⟪ξ, countOp E β N ξ⟫_ℂ).re - ∑ q ∈ s, annSq volume (mode (L := L) E β q) N ξ ∧
    ∑' q : {q : Fin 3 → ℕ // P q}, occMean (mode E β q) ξ =
      ENNReal.ofReal ((⟪ξ, countOp E β N ξ⟫_ℂ).re -
        ∑ q ∈ s, annSq volume (mode (L := L) E β q) N ξ) := by
  obtain rfl : P = fun q => q ∉ s := funext fun q => propext (hP q)
  have h1 : HasSum (fun q : {q // q ∉ s} => annSq volume (mode (L := L) E β q) N ξ)
      ((⟪ξ, countOp E β N ξ⟫_ℂ).re - ∑ q ∈ s, annSq volume (mode (L := L) E β q) N ξ) := by
    refine (Finset.hasSum_compl_iff (f := fun q => annSq volume (mode (L := L) E β q) N ξ) s).2 ?_
    rw [sub_add_cancel]
    exact hasSum_annSq hE hL hβ h
  refine ⟨h1.nonneg fun q => annSq_nonneg _ _ _ _, ?_⟩
  simp_rw [occMean_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => annSq_nonneg _ _ _ _) h1.summable, h1.tsum_eq]

theorem re_inner_nPlus_eq (ξ : H (L := L) N) :
    (⟪ξ, nPlus E β N ξ⟫_ℂ).re =
      (⟪ξ, countOp E β N ξ⟫_ℂ).re - annSq volume (mode (L := L) E β 0) N ξ := by
  rw [nPlus, _root_.sub_apply, inner_sub_right, Complex.sub_re, re_inner_occ]

/-- The expectation of `N₊` is the sum of the occupations of the modes `p ≠ 0`. -/
theorem tsum_excited {k : ℕ} (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    0 ≤ (⟪ξ, nPlus E β N ξ⟫_ℂ).re ∧
    ∑' q : {q : Fin 3 → ℕ // q ≠ 0}, occMean (mode E β q) ξ =
      ENNReal.ofReal (⟪ξ, nPlus E β N ξ⟫_ℂ).re := by
  have h1 := tsum_occMean hE hL hβ h {0} (P := fun q => q ≠ 0) fun q => by simp
  rwa [Finset.sum_singleton, ← re_inner_nPlus_eq] at h1

/-! ### The two bands -/

theorem coord_le_eucl (x : Fin 3 → ℝ) (a : Fin 3) : |x a| ≤ eucl x := by
  rw [eucl, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun b _ => sq_nonneg (x b)) (Finset.mem_univ a))

theorem mem_lowBand (hE : 0 < E) (J : ℝ) (q : Fin 3 → ℕ) :
    q ∈ lowBand E J ↔ q ≠ 0 ∧ freq E q ≤ J / E := by
  rw [lowBand, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨-, h⟩
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  rw [Fintype.mem_piFinset]
  intro a
  rw [Finset.mem_range, Nat.lt_succ_iff]
  have h1 : Real.pi * q a / E ≤ J / E :=
    (le_abs_self _).trans ((coord_le_eucl (fun a => Real.pi * q a / E) a).trans h)
  have h2 : Real.pi * q a ≤ J := (div_le_div_iff_of_pos_right hE').1 h1
  have h3 : (q a : ℝ) ≤ Real.pi * q a :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [Real.pi_gt_three])
  exact_mod_cast (h3.trans h2).trans (Nat.le_ceil J)

/-- Every excited mode has frequency at least `1 / E`. -/
theorem freq_lower (hE : 0 < E) {q : Fin 3 → ℕ} (hq : q ≠ 0) : ((E : ℝ) ^ 2)⁻¹ ≤ freq E q ^ 2 := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hq
  have h1 : (1 : ℝ) ≤ q a := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 : (E : ℝ)⁻¹ ≤ freq E q := by
    refine le_trans ?_ ((le_abs_self _).trans (coord_le_eucl (fun a => Real.pi * q a / E) a))
    rw [inv_eq_one_div]
    gcongr
    nlinarith [Real.pi_gt_three]
  rw [← inv_pow]
  gcongr

/-- The number of particles in the high band `|p| > J / E`. -/
def nHigh (E : ℕ) (β : Fin 3 → ℕ) (N : ℕ) (J : ℝ) : H (L := L) N →L[ℂ] H (L := L) N := nPlus E β N - nLow E J β N

theorem nLow_nonneg (J : ℝ) : 0 ≤ nLow (L := L) E J β N :=
  Finset.sum_nonneg fun _ _ => occ_nonneg _ _ _

theorem nLow_selfAdjoint (J : ℝ) : IsSelfAdjoint (nLow (L := L) E J β N) :=
  IsSelfAdjoint.of_nonneg (nLow_nonneg J)

theorem nPlus_selfAdjoint : IsSelfAdjoint (nPlus (L := L) E β N) :=
  countOp_selfAdjoint.sub (IsSelfAdjoint.of_nonneg (occ_nonneg _ _ _))

theorem nLow_relabel (J : ℝ) (σ : Equiv.Perm (Fin N)) :
    Commute (nLow (L := L) E J β N) (relabel volume N σ) :=
  Commute.sum_left _ _ _ fun _ _ => occ_relabel _ _ _ _

theorem nPlus_relabel (σ : Equiv.Perm (Fin N)) :
    Commute (nPlus (L := L) E β N) (relabel volume N σ) :=
  (countOp_commute fun _ => cutCount_relabel _ σ).sub_left (occ_relabel _ _ _ _)

theorem nPlus_cutCount (S : Set ℕ) :
    Commute (nPlus (L := L) E β N) (cutCount E β S N) :=
  (countOp_commute fun _ => cutCount_comm _ S).sub_left (occ_cutCount E β 0 S N)

/-- An operator that commutes with the relabellings keeps the bosonic symmetry. -/
theorem isBosonic_of_commute {A : H (L := L) N →L[ℂ] H (L := L) N}
    (hA : ∀ σ, Commute A (relabel volume N σ)) {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    IsBosonic volume (A ξ) := fun σ => by
  have h1 : A (relabel volume N σ ξ) = relabel volume N σ (A ξ) :=
    congrArg (fun B : H (L := L) N →L[ℂ] H (L := L) N => B ξ) (hA σ).eq
  rw [← h1, h σ]

theorem re_inner_nLow (J : ℝ) (ξ : H (L := L) N) :
    (⟪ξ, nLow E J β N ξ⟫_ℂ).re = ∑ q ∈ lowBand E J, annSq volume (mode (L := L) E β q) N ξ := by
  rw [nLow, _root_.sum_apply, inner_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun q _ => re_inner_occ _ _

/-- The expectation of `n_H` is the sum of the occupations of the high band. -/
theorem tsum_high {k : ℕ} (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) (J : ℝ)
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    0 ≤ (⟪ξ, nHigh E β N J ξ⟫_ℂ).re ∧
    ∑' q : {q : Fin 3 → ℕ // q ≠ 0 ∧ J / E < freq E q}, occMean (mode E β q) ξ =
      ENNReal.ofReal (⟪ξ, nHigh E β N J ξ⟫_ℂ).re := by
  classical
  have h0 : (0 : Fin 3 → ℕ) ∉ lowBand E J := fun h => ((mem_lowBand hE J 0).1 h).1 rfl
  have h1 := tsum_occMean hE hL hβ h (insert 0 (lowBand E J))
    (P := fun q => q ≠ 0 ∧ J / E < freq E q) fun q => by
      rw [Finset.mem_insert, mem_lowBand hE, not_or, not_and, not_le]
      exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩
  have h2 : (⟪ξ, nHigh E β N J ξ⟫_ℂ).re = (⟪ξ, countOp E β N ξ⟫_ℂ).re -
      ∑ q ∈ insert 0 (lowBand E J), annSq volume (mode (L := L) E β q) N ξ := by
    rw [nHigh, _root_.sub_apply, inner_sub_right, Complex.sub_re, re_inner_nPlus_eq, re_inner_nLow,
      Finset.sum_insert h0]
    ring
  rwa [← h2] at h1

/-- The high band contains at most all the particles of the box. -/
theorem re_inner_nHigh_le (J : ℝ) (ξ : H (L := L) N) :
    (⟪ξ, nHigh E β N J ξ⟫_ℂ).re ≤ (⟪ξ, countOp E β N ξ⟫_ℂ).re := by
  have h1 := re_inner_nonneg (nLow_nonneg (L := L) (E := E) (β := β) (N := N) J) ξ
  have h2 := annSq_nonneg volume (mode (L := L) E β 0) N ξ
  rw [nHigh, _root_.sub_apply, inner_sub_right, Complex.sub_re, re_inner_nPlus_eq]
  linarith

variable (L E β N) in
/-- Symmetric functions whose number of particles in the box lies in `S`. -/
def sector (S : Set ℕ) : Submodule ℂ (H (L := L) N) where
  carrier := {ξ | IsBosonic volume ξ ∧ cutCount E β S N ξ = ξ}
  add_mem' := fun h h' => ⟨isBosonic_add volume h.1 h'.1, by rw [map_add, h.2, h'.2]⟩
  zero_mem' := ⟨isBosonic_zero volume N, map_zero _⟩
  smul_mem' := fun c _ h => ⟨isBosonic_smul volume c h.1, by rw [map_smul, h.2]⟩

theorem nHigh_sector (J : ℝ) (S : Set ℕ) {η : H (L := L) N} (hη : η ∈ sector L N E β S) :
    nHigh E β N J η ∈ sector L N E β S := by
  have h0 : IsBosonic volume η := hη.1
  have h3 : cutCount E β S N η = η := hη.2
  have h4 : IsBosonic volume (nHigh E β N J η) :=
    isBosonic_of_commute (fun σ => (nPlus_relabel σ).sub_left (nLow_relabel J σ)) h0
  have h1 : Commute (nHigh (L := L) E β N J) (cutCount E β S N) :=
    (nPlus_cutCount S).sub_left (nLow_cutCount E J β S N)
  have h2 : nHigh E β N J (cutCount E β S N η) = cutCount E β S N (nHigh E β N J η) :=
    congrArg (fun B : H (L := L) N →L[ℂ] H (L := L) N => B η) h1.eq
  rw [h3] at h2
  exact ⟨h4, h2.symm⟩

theorem nHigh_selfAdjoint (J : ℝ) : IsSelfAdjoint (nHigh (L := L) E β N J) := by
  have h1 : IsSelfAdjoint (nPlus (L := L) E β N) := nPlus_selfAdjoint
  have h2 : IsSelfAdjoint (nLow (L := L) E J β N) := nLow_selfAdjoint J
  unfold nHigh
  exact IsSelfAdjoint.sub (R := H (L := L) N →L[ℂ] H (L := L) N) h1 h2

/-- `n_H² ≤ b n_H` on symmetric functions with at most `b` particles in the box. -/
theorem norm_nHigh_sq_le {k : ℕ} (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) (J : ℝ)
    {S : Set ℕ} {b : ℝ} (hb : 0 < b) (hS : ∀ n ∈ S, (n : ℝ) ≤ b) {ξ : H (L := L) N}
    (h : ξ ∈ sector L N E β S) :
    ‖nHigh E β N J ξ‖ ^ 2 ≤ b * (⟪ξ, nHigh E β N J ξ⟫_ℂ).re := by
  have h0 : ∀ η ∈ sector L N E β S, 0 ≤ (⟪η, nHigh E β N J η⟫_ℂ).re := fun η hη =>
    (tsum_high hE hL hβ J hη.1).1
  have h1 : ∀ η ∈ sector L N E β S, (⟪η, nHigh E β N J η⟫_ℂ).re ≤ b * ‖η‖ ^ 2 := fun η hη =>
    (re_inner_nHigh_le J η).trans (re_inner_countOp_le hS hη.2)
  exact norm_sq_le_of_form (nHigh_selfAdjoint J) (fun η hη => nHigh_sector J S hη) hb h0 h1 h

end LandauDrag.BoxNum
