-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.LinearTest

@[expose] public section

/-!
# The mean-zero remainder on a cell

Let `g` be a real function with `|g| ≤ B` that vanishes outside a cell and has mean zero on it. On
functions with exactly `n` particles in the cell, `∑_j g(x_j)` is the sum of the two mixed blocks
and the excited block, so its square is at most `9 n B² (N₊ + 1)`. The count of the cell commutes
with all these operators, so a cut of the output at `n ≤ M` costs `9 M B² (N₊ + 1)`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.CellAux

open LinearAux

variable {L : ℝ} [Fact (0 < L)] {E N : ℕ} {β : Fin 3 → ℕ} {g : Torus L → ℂ}

/-! ### A fixed count -/

theorem inBox_boxQ (κ : Lp ℂ 2 (volume : Measure (Torus L))) : InBox E β (boxQ E β κ) := by
  filter_upwards [Lp.coeFn_sub (boxOne E β κ) (⟪mode (L := L) E β 0, κ⟫_ℂ • mode E β 0),
    Lp.coeFn_smul ⟪mode (L := L) E β 0, κ⟫_ℂ (mode (L := L) E β 0),
    mulOp_coe (bm_boxInd E β) κ, inBox_mode (L := L) E β 0] with x h1 h2 h3 h4 hx
  rw [boxQ_apply, h1, Pi.sub_apply, h2, Pi.smul_apply, h4 hx, boxOne, h3, boxInd,
    Set.indicator_of_notMem hx]
  simp

theorem norm_nPlus_sq_le (hu : ‖mode (L := L) E β 0‖ = 1) {n : ℕ} {ξ : H (L := L) N}
    (h : IsBosonic volume ξ) (hc : HasCount E β n ξ) :
    ‖nPlus E β N ξ‖ ^ 2 ≤ n * (⟪ξ, nPlus E β N ξ⟫_ℂ).re := by
  have h1 : ‖nPlus E β N ξ‖ ^ 2 = n ^ 2 * ‖ξ‖ ^ 2 -
      2 * n * annSq volume (mode E β 0) N ξ +
        ‖hop volume (mode E β 0) (mode E β 0) N ξ‖ ^ 2 := by
    have h2 := norm_sub_sq (𝕜 := ℂ) ((n : ℂ) • ξ) (hop volume (mode E β 0) (mode E β 0) N ξ)
    rw [nPlus_of_count hc, h2, inner_smul_left, inner_hop_self, norm_smul]
    have h3 : (starRingEnd ℂ) (n : ℂ) * (annSq volume (mode (L := L) E β 0) N ξ : ℂ) =
        ((n * annSq volume (mode (L := L) E β 0) N ξ : ℝ) : ℂ) := by
      rw [Complex.conj_natCast]; push_cast; ring
    rw [h3]
    simp only [RCLike.re_eq_complex_re, Complex.ofReal_re, Complex.norm_natCast]
    ring
  have h4 : ‖hop volume (mode E β 0) (mode E β 0) N ξ‖ ^ 2 ≤
      n * annSq volume (mode E β 0) N ξ := by
    cases N with
    | zero => rw [hop_zero, annSq_zero]; simp
    | succ m =>
      rw [hop_succ, norm_cre_sq volume _ m (isBosonic_ann volume _ m ξ), hu, annSq_succ]
      cases n with
      | zero =>
        have h5 := annSq_mode (E := E) (β := β) hc
        have h6 := re_inner_nPlus_nonneg (E := E) (β := β) hu h
        rw [annSq_succ] at h5
        have h7 : ‖ann volume (mode E β 0) m ξ‖ ^ 2 ≤ 0 := by
          rw [h5]; simp only [CharP.cast_eq_zero, zero_mul]; linarith
        have h8 : ann volume (mode E β 0) m ξ = 0 := by
          have := le_antisymm h7 (sq_nonneg _)
          simpa using this
        rw [h8]
        cases m <;> simp [annSq]
      | succ n =>
        have h5 := annSq_mode (HasCount.ann (inBox_mode E β 0) hc)
        have h6 := re_inner_nPlus_nonneg (E := E) (β := β) hu
          (isBosonic_ann volume (mode E β 0) m ξ)
        rw [h5]
        push_cast
        nlinarith
  have h5 := annSq_mode (E := E) (β := β) hc
  rw [h1]
  nlinarith

theorem remainder_sector (hu : ‖mode (L := L) E β 0‖ = 1) (hg : BM g)
    (hr : ∀ x, conj (g x) = g x) (h0 : ∀ x, x ∉ cell L E β → g x = 0) {B : ℝ} (hB : 0 ≤ B)
    (hgB : ∀ x, ‖g x‖ ≤ B) (hmean : ⟪mode E β 0, mulOp g hg (mode E β 0)⟫_ℂ = 0) {n : ℕ}
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) (hc : HasCount E β n ξ) :
    ‖∑ i, gAt hg i ξ‖ ^ 2 ≤
      9 * n * B ^ 2 * ((⟪ξ, nPlus E β N ξ⟫_ℂ).re + ‖ξ‖ ^ 2) := by
  set r := (⟪ξ, nPlus E β N ξ⟫_ℂ).re with hr'
  have hr0 : 0 ≤ r := re_inner_nPlus_nonneg hu h
  set κ := mixed E β hg with hκ
  have hb : InBox E β κ := inBox_boxQ _
  have hQ : boxQ E β κ = κ :=
    congrArg (fun A : Lp ℂ 2 (volume : Measure (Torus L)) →L[ℂ] _ =>
      A (mulOp g hg (mode E β 0))) (boxQ_boxQ hu)
  have hκB : ‖κ‖ ^ 2 ≤ B ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_proj_le (boxQ_adjoint E β) (boxQ_boxQ hu) _).trans ?_
    have h1 := norm_mulOp_le hg hgB (mode (L := L) E β 0)
    rwa [hu, mul_one] at h1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ha : ‖hop volume κ (mode E β 0) N ξ‖ ^ 2 ≤ n * (B ^ 2 * (r + ‖ξ‖ ^ 2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hκB (by positivity : 0 ≤ r + ‖ξ‖ ^ 2)) hn)
    cases N with
    | zero =>
      rw [hop_zero, norm_zero, zero_pow two_ne_zero]
      positivity
    | succ m =>
      rw [hop_succ, norm_cre_sq volume _ m (isBosonic_ann volume _ m ξ), annSq_comm]
      have h4 := annSq_ann_le hu hb hQ h hc
      have h5 : ‖ann volume (mode E β 0) m ξ‖ ^ 2 ≤ n * ‖ξ‖ ^ 2 := by
        rw [← annSq_succ, annSq_mode hc]
        linarith
      calc _ ≤ n * (‖κ‖ ^ 2 * r) + ‖κ‖ ^ 2 * (n * ‖ξ‖ ^ 2) := by
            gcongr
            linarith [sq_nonneg ‖ann volume κ m ξ‖]
        _ = n * (‖κ‖ ^ 2 * (r + ‖ξ‖ ^ 2)) := by ring
  have hb' : ‖hop volume (mode E β 0) κ N ξ‖ ^ 2 ≤ n * (B ^ 2 * r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκB hr0) hn)
    cases N with
    | zero =>
      rw [hop_zero, norm_zero, zero_pow two_ne_zero]
      positivity
    | succ m =>
      rw [hop_succ, norm_cre_sq volume _ m (isBosonic_ann volume κ m ξ), hu, one_pow, one_mul]
      exact annSq_ann_le hu hb hQ h hc
  have hc' : ‖excited E β hg ξ‖ ^ 2 ≤ n * (B ^ 2 * r) := by
    have h1 := norm_excited_le hu hg hB hgB h
    have h2 := norm_nPlus_sq_le hu h hc
    calc _ ≤ (B * ‖nPlus E β N ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = B ^ 2 * ‖nPlus E β N ξ‖ ^ 2 := by ring
      _ ≤ B ^ 2 * (n * r) := by gcongr
      _ = _ := by ring
  rw [sum_gAt hg hr h0 h, hmean, zero_smul, zero_add]
  set a := hop volume κ (mode E β 0) N ξ
  set b := hop volume (mode E β 0) κ N ξ
  set c := excited E β hg ξ
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
  have h2 : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
  have h3 : 0 ≤ (n : ℝ) * (B ^ 2 * ‖ξ‖ ^ 2) := by positivity
  nlinarith

/-! ### Summation over the counts -/

theorem isBosonic_cutCount (S : Set ℕ) {ξ : H (L := L) N} (h : IsBosonic volume ξ) :
    IsBosonic volume (cutCount E β S N ξ) := by
  intro σ
  have h1 := cut_relabel (volume : Measure (Torus L)) σ
    {x : Config L N | countIn (cell L E β) x ∈ S}
    (measurable_countIn (measurableSet_cell (E : ℝ) β) (MeasurableSet.of_discrete (s := S)))
    fun x => by
      change countIn (cell L E β) (fun i => x (σ i)) ∈ S ↔ countIn (cell L E β) x ∈ S
      rw [countIn_relabel]
  have h2 := congrArg (fun A : H (L := L) N →L[ℂ] H (L := L) N => A ξ) h1
  change cutCount E β S N (relabel volume N σ ξ) = relabel volume N σ (cutCount E β S N ξ) at h2
  rw [← h2, h]

theorem hasCount_cutCount (n : ℕ) (ξ : H (L := L) N) :
    HasCount E β n (cutCount E β {n} N ξ) := by
  rw [hasCount_iff]
  filter_upwards [cutCount_coe (E := E) (β := β) n ξ] with x hx hn
  rw [hx, ite_eq_right hn]

/-- The cut in the count commutes with multiplication operators. -/
theorem cutCount_mulOp {G : Config L N → ℂ} (hG : BM G) (n : ℕ) (ξ : H (L := L) N) :
    cutCount E β {n} N (mulOp G hG ξ) = mulOp G hG (cutCount E β {n} N ξ) := by
  ext1
  filter_upwards [cutCount_coe (E := E) (β := β) n (mulOp G hG ξ), mulOp_coe hG ξ,
    mulOp_coe hG (cutCount E β {n} N ξ), cutCount_coe (E := E) (β := β) n ξ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  split_ifs <;> simp

theorem rankAt_zero {m : ℕ} (f h : Lp ℂ 2 (volume : Measure (Torus L))) (ξ : H (L := L) (m + 1)) :
    rankAt f h (0 : Fin (m + 1)) ξ = tensorWith volume m f ((tensorWith volume m h).adjoint ξ) := by
  change relabel volume (m + 1) (Equiv.swap 0 0) (tensorWith volume m f
    ((tensorWith volume m h).adjoint (relabel volume (m + 1) (Equiv.swap 0 0) ξ))) = _
  have h1 : (Equiv.swap 0 0 : Equiv.Perm (Fin (m + 1))) = 1 := Equiv.swap_self 0
  rw [h1, relabel_one, relabel_one]

theorem cutCount_adjoint (S : Set ℕ) :
    (cutCount E β S N : H (L := L) N →L[ℂ] H (L := L) N).adjoint = cutCount E β S N :=
  cut_adjoint _ _

/-- The cut in the count commutes with the projection of a particle. -/
theorem cutCount_QAt {m : ℕ} (n : ℕ) (ξ : H (L := L) (m + 1)) :
    cutCount E β {n} (m + 1) (QAt E β 0 ξ) = QAt E β 0 (cutCount E β {n} (m + 1) ξ) := by
  have h1 : ∀ F, cutCount E β {n} (m + 1) (tensorWith volume m (mode (L := L) E β 0) F) =
      tensorWith volume m (mode E β 0) (cutCount E β {j | j + 1 ∈ ({n} : Set ℕ)} m F) := fun F => by
    have h2 := cut_tensorWith (volume : Measure (Torus L)) (mode (L := L) E β 0)
      {x : Config L (m + 1) | countIn (cell L E β) x ∈ ({n} : Set ℕ)}
      (measurable_countIn (measurableSet_cell (E : ℝ) β) MeasurableSet.of_discrete)
      {x : Config L m | countIn (cell L E β) x ∈ {j | j + 1 ∈ ({n} : Set ℕ)}}
      (measurable_countIn (measurableSet_cell (E : ℝ) β)
        (MeasurableSet.of_discrete (s := {j | j + 1 ∈ ({n} : Set ℕ)})))
      (cell L E β) (mode_support E β 0) fun x hx => by
        change countIn (cell L E β) x ∈ ({n} : Set ℕ) ↔
          countIn (cell L E β) (Fin.tail x) + 1 ∈ ({n} : Set ℕ)
        rw [countIn_tail _ x hx]
    exact congrArg (fun A : H (L := L) m →L[ℂ] H (L := L) (m + 1) => A F) h2
  have h3 : ∀ G, (tensorWith volume m (mode (L := L) E β 0)).adjoint
      (cutCount E β {n} (m + 1) G) =
      cutCount E β {j | j + 1 ∈ ({n} : Set ℕ)} m
        ((tensorWith volume m (mode (L := L) E β 0)).adjoint G) := fun G => by
    refine ext_inner_left ℂ fun F => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_proj (cutCount_adjoint _), h1,
      ← inner_proj (cutCount_adjoint _), ContinuousLinearMap.adjoint_inner_right]
  rw [QAt, _root_.sub_apply, _root_.sub_apply, map_sub, rankAt_zero, rankAt_zero, h1, h3,
    cutCount_mulOp]

theorem tsum_cutCount (ξ : H (L := L) N) : ∑' n : ℕ, ‖cutCount E β {n} N ξ‖ₑ ^ 2 = ‖ξ‖ₑ ^ 2 := by
  have h1 := countMean_eq_tsum E β (fun _ => 1) ξ
  simp only [ENNReal.ofReal_one, one_mul] at h1
  rw [← h1, countMean, enorm_sq_eq_lintegral]
  simp

/-- **The remainder on a cell.** The output is cut at the count `M`. -/
theorem remainder_le (hu : ‖mode (L := L) E β 0‖ = 1) (hg : BM g)
    (hr : ∀ x, conj (g x) = g x) (h0 : ∀ x, x ∉ cell L E β → g x = 0) {B : ℝ} (hB : 0 ≤ B)
    (hgB : ∀ x, ‖g x‖ ≤ B) (hmean : ⟪mode E β 0, mulOp g hg (mode E β 0)⟫_ℂ = 0)
    {ξ : H (L := L) N} (h : IsBosonic volume ξ) {M : ℝ} (hM : 0 ≤ M)
    (hs : MeasurableSet {x : Config L N | (countIn (cell L E β) x : ℝ) ≤ M}) :
    ‖cut {x : Config L N | (countIn (cell L E β) x : ℝ) ≤ M} hs (∑ i, gAt hg i ξ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (9 * M * B ^ 2) *
        (ENNReal.ofReal (⟪ξ, nPlus E β N ξ⟫_ℂ).re + ‖ξ‖ₑ ^ 2) := by
  set Z := ∑ i, gAt hg i ξ with hZ
  set ζ : ℕ → H (L := L) N := fun n => cutCount E β {n} N ξ with hζ
  have hb : ∀ n, IsBosonic volume (ζ n) := fun n => isBosonic_cutCount _ h
  have hc : ∀ n, HasCount E β n (ζ n) := fun n => hasCount_cutCount n ξ
  have h1 : ‖cut {x : Config L N | (countIn (cell L E β) x : ℝ) ≤ M} hs Z‖ₑ ^ 2 =
      ∑' n : ℕ, ENNReal.ofReal (if (n : ℝ) ≤ M then 1 else 0) * ‖cutCount E β {n} N Z‖ₑ ^ 2 := by
    rw [← countMean_eq_tsum E β (fun n => if (n : ℝ) ≤ M then 1 else 0) Z, countMean,
      enorm_sq_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [cut_coe _ hs Z] with x hx
    rw [hx]
    by_cases hn : (countIn (cell L E β) x : ℝ) ≤ M
    · rw [Set.indicator_of_mem
          (show x ∈ {x : Config L N | (countIn (cell L E β) x : ℝ) ≤ M} from hn),
        ite_eq_left hn, ENNReal.ofReal_one, one_mul]
    · rw [Set.indicator_of_notMem
          (show x ∉ {x : Config L N | (countIn (cell L E β) x : ℝ) ≤ M} from hn),
        ite_eq_right hn]
      simp
  have h2 : ∀ n, cutCount E β {n} N Z = ∑ i, gAt hg i (ζ n) := fun n => by
    rw [hZ, map_sum]
    exact Finset.sum_congr rfl fun i _ => cutCount_mulOp (hg.eval i) n ξ
  have h3 : ∀ n : ℕ, ENNReal.ofReal (if (n : ℝ) ≤ M then 1 else 0) * ‖cutCount E β {n} N Z‖ₑ ^ 2 ≤
      ENNReal.ofReal (9 * M * B ^ 2) *
        (ENNReal.ofReal (⟪ζ n, nPlus E β N (ζ n)⟫_ℂ).re + ‖ζ n‖ₑ ^ 2) := by
    intro n
    split_ifs with hn
    · have h4 := remainder_sector hu hg hr h0 hB hgB hmean (hb n) (hc n)
      have h5 := re_inner_nPlus_nonneg (E := E) (β := β) hu (hb n)
      rw [ENNReal.ofReal_one, one_mul, h2, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal (ζ n),
        ← ENNReal.ofReal_add h5 (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (h4.trans ?_)
      gcongr
    · simp
  have h4 : ∑' n, ENNReal.ofReal (⟪ζ n, nPlus E β N (ζ n)⟫_ℂ).re ≤
      ENNReal.ofReal (⟪ξ, nPlus E β N ξ⟫_ℂ).re := by
    cases N with
    | zero =>
      have h5 : ∀ n, nPlus E β 0 (ζ n) = 0 := fun n => by rw [nPlus_eq (hb n)]; simp
      simp [h5]
    | succ m =>
      have h5 : ∀ η : H (L := L) (m + 1), IsBosonic volume η →
          ENNReal.ofReal (⟪η, nPlus E β (m + 1) η⟫_ℂ).re = (m + 1 : ℕ) * ‖QAt E β 0 η‖ₑ ^ 2 := by
        intro η hη
        have h6 : ∀ i : Fin (m + 1), ‖QAt E β i η‖ = ‖QAt E β 0 η‖ := fun i => by
          have h7 := QAt_relabel (E := E) (β := β) (i := (0 : Fin (m + 1))) (Equiv.swap 0 i) η
          rw [Equiv.swap_apply_left, hη] at h7
          rw [← h7, norm_relabel]
        rw [re_inner_nPlus hu hη, Finset.sum_congr rfl fun i _ => by rw [h6 i],
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, enorm_sq_eq_ofReal]
      rw [h5 ξ h, tsum_congr fun n => h5 (ζ n) (hb n), ENNReal.tsum_mul_left]
      simp only [hζ, ← cutCount_QAt]
      rw [tsum_cutCount]
  rw [h1]
  refine (ENNReal.tsum_le_tsum h3).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, tsum_cutCount]
  gcongr

end LandauDrag.CellAux
