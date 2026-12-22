-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.StaticSetup
public import LandauDrag.Targets.FockAlgebra
public import LandauDrag.Targets.BoxNumberModes

@[expose] public section

/-!
# The pieces of the vector in a box and their excitation numbers

The high piece is small, and the number of excitations in the low piece has a second moment that is
small against `D` (display (2.4) of the paper). In this file one box `β` is fixed and then averaged.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

namespace BoxNum

/-- A cutoff in `n_L` keeps the bosonic symmetry. -/
theorem isBosonic_opFun (F : ℝ → ℝ) (E : ℕ) (J : ℝ) (β : Fin 3 → ℕ) {ξ : H (L := L) N}
    (h : IsBosonic volume ξ) : IsBosonic volume (opFun F (nLow E J β N) ξ) :=
  isBosonic_of_commute (fun σ => opFun_commute F (nLow_relabel J σ)) h

theorem isBosonic_cutCount (E : ℕ) (β : Fin 3 → ℕ) (S : Set ℕ) {ξ : H (L := L) N}
    (h : IsBosonic volume ξ) : IsBosonic volume (cutCount E β S N ξ) :=
  isBosonic_of_commute (fun σ => cutCount_relabel S σ) h

theorem abs_sq_le_one {F : ℝ → ℝ} (hF : ∀ t, |F t| ≤ 1) (t : ℝ) : |F t ^ 2| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hF t)

end BoxNum

/-- The operators of the box keep the bosonic symmetry. -/
theorem isBosonic_piece (F : ℝ → ℝ) (E : ℕ) (J : ℝ) (β : Fin 3 → ℕ) (S : Set ℕ)
    {Φ : H (L := L) N} (h : IsBosonic volume Φ) : IsBosonic volume (piece F E J β S Φ) := by
  exact BoxNum.isBosonic_opFun _ E J β (BoxNum.isBosonic_cutCount E β S h)

theorem isBosonic_nPlus (E : ℕ) (β : Fin 3 → ℕ) {Φ : H (L := L) N} (h : IsBosonic volume Φ) :
    IsBosonic volume (nPlus E β N Φ) := by
  exact BoxNum.isBosonic_of_commute (fun σ => BoxNum.nPlus_relabel σ) h

/-- The vector is the sum of its low piece, its high piece and the outer sectors. -/
theorem sum_pieces {X : BoxChoice} (hX : ∀ t, X.f t ^ 2 + X.h t ^ 2 = 1) (hf : Continuous X.f)
    (hh : Continuous X.h) (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ) (Φ : H (L := L) N) :
    piece X.f E X.J β (middle D E) Φ + piece X.h E X.J β (middle D E) Φ +
      cutCount E β (middle D E)ᶜ N Φ = Φ := by
  have h1 := BoxNum.opFun_add_eq_one (hf.pow 2) (hh.pow 2) hX
    (BoxNum.nLow_selfAdjoint (L := L) (E := E) (β := β) (N := N) X.J)
    (cutCount E β (middle D E) N Φ)
  have h2 : piece X.f E X.J β (middle D E) Φ + piece X.h E X.J β (middle D E) Φ =
      cutCount E β (middle D E) N Φ := h1
  rw [h2]
  exact BoxNum.cutCount_add_compl _ Φ

theorem norm_piece_le {F : ℝ → ℝ} (hF : ∀ t, |F t| ≤ 1) (E : ℕ) (J : ℝ) (β : Fin 3 → ℕ)
    (S : Set ℕ) (Φ : H (L := L) N) : ‖piece F E J β S Φ‖ ≤ ‖cutCount E β S N Φ‖ := by
  have h := (opFun (fun t => F t ^ 2) (nLow (L := L) E J β N)).le_of_opNorm_le
    (norm_opFun_le _ _ (BoxNum.abs_sq_le_one hF)) (cutCount E β S N Φ)
  rwa [one_mul] at h

/-- The sector with exactly `n` particles in the box, for a middle value of `n`. -/
theorem cutCount_piece (F : ℝ → ℝ) (E : ℕ) (J : ℝ) (β : Fin 3 → ℕ) {S : Set ℕ} {n : ℕ}
    (hn : n ∈ S) (Φ : H (L := L) N) :
    cutCount E β {n} N (piece F E J β S Φ) = piece F E J β {n} Φ := by
  rw [piece, piece, cutCount_opFun, BoxNum.cutCount_cutCount,
    Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hn)]

/-- The number of excitations is the sum of the occupations of the modes `p ≠ 0`. -/
theorem inner_nPlus {E k : ℕ} (hE : 0 < E) (hL : L = E * k) {β : Fin 3 → ℕ} (hβ : ∀ b, β b < k)
    {Φ : H (L := L) N} (h : IsBosonic volume Φ) :
    ENNReal.ofReal (⟪Φ, nPlus E β N Φ⟫_ℂ).re =
      ∑' q : {q : Fin 3 → ℕ // q ≠ 0}, occMean (mode E β q) Φ := by
  exact (BoxNum.tsum_excited hE hL hβ h).2.symm

namespace BoxNum

/-! ### Averages over the boxes -/

theorem boxAvg_mono {k : ℕ} {F F' : (Fin 3 → ℕ) → ℝ≥0∞}
    (h : ∀ β : Fin 3 → ℕ, (∀ b, β b < k) → F β ≤ F' β) : boxAvg k F ≤ boxAvg k F' :=
  mul_le_mul_right (Finset.sum_le_sum fun β _ => h _ fun b => (β b).2) _

theorem boxAvg_const_mul (k : ℕ) (c : ℝ≥0∞) (F : (Fin 3 → ℕ) → ℝ≥0∞) :
    boxAvg k (fun β => c * F β) = c * boxAvg k F := by
  rw [boxAvg, boxAvg, ← Finset.mul_sum, mul_left_comm]

theorem boxAvg_const_add {k : ℕ} (hk : 0 < k) (c : ℝ≥0∞) (F : (Fin 3 → ℕ) → ℝ≥0∞) :
    boxAvg k (fun β => c + F β) = c + boxAvg k F := by
  have h0 : ENNReal.ofReal ((k : ℝ) ^ 3) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h1 : ∑ _β : Fin 3 → Fin k, c = ENNReal.ofReal ((k : ℝ) ^ 3) * c := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← Nat.cast_pow, ENNReal.ofReal_natCast]
  rw [boxAvg, boxAvg, Finset.sum_add_distrib, mul_add, h1, ← mul_assoc,
    ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]

/-! ### The estimates in one box -/

theorem continuous_of_lip {F : ℝ → ℝ} {K : ℝ} (h : ∀ s t, |F s - F t| ≤ K * |s - t|) :
    Continuous F :=
  (LipschitzWith.of_dist_le' (K := K) fun s t => by
    rw [Real.dist_eq, Real.dist_eq]; exact h s t).continuous

theorem piece_sector (F : ℝ → ℝ) (E : ℕ) (J : ℝ) (β : Fin 3 → ℕ) (S : Set ℕ) {Φ : H (L := L) N}
    (h : IsBosonic volume Φ) : piece F E J β S Φ ∈ sector L N E β S := by
  refine ⟨isBosonic_piece F E J β S h, ?_⟩
  rw [piece, cutCount_opFun, cutCount_cutCount, Set.inter_self]

theorem norm_add_sq_le {G : Type*} [SeminormedAddCommGroup G] (x y : G) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]

/-- The low piece in one box: `n_L² ≤ m n_L` by the cutoff and `n_H² ≤ b n_H` by the box count. -/
theorem low_box {E k : ℕ} (hE : 0 < E) (hL : L = E * k) {β : Fin 3 → ℕ} (hβ : ∀ b, β b < k)
    {J b m B : ℝ} (hJ : 0 ≤ J) (hb : 0 < b) {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) (hf1 : ∀ t, |f t| ≤ 1) (hf0 : ∀ t ≥ m, f t = 0) {Φ : H (L := L) N}
    (h : IsBosonic volume Φ) (hn : ‖Φ‖ = 1) (hB0 : 0 ≤ B) (hB1 : 4 * m ≤ B)
    (hB2 : 4 * b ≤ B * J) :
    ‖piece f E J β S Φ + nPlus E β N (piece f E J β S Φ)‖ₑ ^ 2 ≤
      ENNReal.ofReal 2 + ENNReal.ofReal B * excitations J E β (piece f E J β S Φ) := by
  have hsec := piece_sector f E J β S h
  have hlow : ‖nLow E J β N (piece f E J β S Φ)‖ ^ 2 ≤
      m * (⟪piece f E J β S Φ, nLow E J β N (piece f E J β S Φ)⟫_ℂ).re :=
    opFun_upper (F := fun t => f t ^ 2) (hf.pow 2) (fun t ht => by rw [hf0 t ht]; norm_num) (nLow_nonneg J)
      (cutCount E β S N Φ)
  have hnorm : ‖piece f E J β S Φ‖ ≤ 1 :=
    ((norm_piece_le hf1 E J β S Φ).trans (norm_cutCount_apply_le S Φ)).trans hn.le
  set φ := piece f E J β S Φ
  have hhigh := norm_nHigh_sq_le hE hL hβ J hb hS hsec
  obtain ⟨hH0, hH⟩ := tsum_high hE hL hβ J hsec.1
  obtain ⟨hP0, hP⟩ := tsum_excited hE hL hβ hsec.1
  have hL0 := re_inner_nonneg (nLow_nonneg (L := L) (E := E) (β := β) (N := N) J) φ
  have hsplit : nPlus E β N φ = nLow E J β N φ + nHigh E β N J φ := by
    rw [nHigh, _root_.sub_apply, add_sub_cancel]
  have hsum : (⟪φ, nPlus E β N φ⟫_ℂ).re =
      (⟪φ, nLow E J β N φ⟫_ℂ).re + (⟪φ, nHigh E β N J φ⟫_ℂ).re := by
    rw [hsplit, inner_add_right, Complex.add_re]
  have h1 := norm_add_sq_le φ (nPlus E β N φ)
  have h2 := norm_add_sq_le (nLow E J β N φ) (nHigh E β N J φ)
  rw [← hsplit] at h2
  have h3 : ‖φ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hnorm
  rw [excitations, hP, hH, ← ENNReal.ofReal_mul hJ, ← ENNReal.ofReal_add hP0 (by positivity),
    ← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_add (by norm_num) (by positivity),
    enorm_sq_eq_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hsum]
  set aL := (⟪φ, nLow E J β N φ⟫_ℂ).re
  set aH := (⟪φ, nHigh E β N J φ⟫_ℂ).re
  have h4 : 4 * m * aL ≤ B * aL := mul_le_mul_of_nonneg_right hB1 hL0
  have h5 : 4 * b * aH ≤ B * J * aH := mul_le_mul_of_nonneg_right hB2 hH0
  have h6 : 0 ≤ B * aH := mul_nonneg hB0 hH0
  linarith

/-- The high piece in one box: `n_L ≥ m` on its support, and every excited mode has a kinetic
energy of at least `1 / E²`. -/
theorem high_box {E k : ℕ} (hE : 0 < E) (hL : L = E * k) {β : Fin 3 → ℕ} (hβ : ∀ b, β b < k)
    {J m : ℝ} (hm : 0 < m) {S : Set ℕ} {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t ≤ m, f t = 0)
    {Φ : H (L := L) N} (h : IsBosonic volume Φ) :
    ‖piece f E J β S Φ‖ₑ ^ 2 ≤ ENNReal.ofReal (m⁻¹ * (E : ℝ) ^ 2) *
      ∑' q : {q : Fin 3 → ℕ // q ≠ 0}, ENNReal.ofReal (min (freq E q ^ 2) 1) *
        occMean (mode E β q) (piece f E J β S Φ) := by
  have hE1 : (1 : ℝ) ≤ (E : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hE)
  have hlow : m * ‖piece f E J β S Φ‖ ^ 2 ≤
      (⟪piece f E J β S Φ, nLow E J β N (piece f E J β S Φ)⟫_ℂ).re :=
    opFun_lower (F := fun t => f t ^ 2) (hf.pow 2) (fun t ht => by rw [hf0 t ht]; norm_num)
      (nLow_selfAdjoint J) (cutCount E β S N Φ)
  have hsec := piece_sector f E J β S h
  set η := piece f E J β S Φ
  obtain ⟨hH0, -⟩ := tsum_high hE hL hβ J hsec.1
  obtain ⟨-, hP⟩ := tsum_excited hE hL hβ hsec.1
  rw [nHigh, _root_.sub_apply, inner_sub_right, Complex.sub_re] at hH0
  have h1 : ENNReal.ofReal (⟪η, nPlus E β N η⟫_ℂ).re ≤ ENNReal.ofReal ((E : ℝ) ^ 2) *
      ∑' q : {q : Fin 3 → ℕ // q ≠ 0}, ENNReal.ofReal (min (freq E q ^ 2) 1) *
        occMean (mode E β q) η := by
    rw [← hP, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun q => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.2 ?_)
    have h2 : ((E : ℝ) ^ 2)⁻¹ ≤ min (freq E q ^ 2) 1 :=
      le_min (freq_lower hE q.2) (inv_le_one_of_one_le₀ hE1)
    calc (1 : ℝ) = (E : ℝ) ^ 2 * ((E : ℝ) ^ 2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc ‖η‖ₑ ^ 2 = ENNReal.ofReal m⁻¹ * ENNReal.ofReal (m * ‖η‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hm.ne', enorm_sq_eq_ofReal]
    _ ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal (⟪η, nPlus E β N η⟫_ℂ).re := by
        gcongr
        linarith
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
        gcongr

end BoxNum

/-- **The high piece is small.** On its support `n_L ≥ M/8`, and `|p| ≥ π/E` for every excited mode,
so display (2.2) gives `𝒜 ‖η‖² ≲ D⁻¹ E^{402 - 1/5}`. -/
theorem high_small {c C α₁ α₂ u : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u) :
    ∃ C' D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N), D₁ ≤ D →
      BoxState u c C α₁ α₂ D E k r a X τ Φ →
        boxAvg k (fun β => ‖piece X.h E X.J β (middle D E) Φ‖ₑ ^ 2) ≤
          ENNReal.ofReal (C' * D⁻¹ * (E : ℝ) ^ (402 - 1 / 5 : ℝ)) := by
  refine ⟨8 * C / c, 0, fun D r a E k X τ L hLf N Φ _ hst => ?_⟩
  have hX := hst.choice
  have hD : 0 < D := hst.D_pos
  have hE : 0 < E := by
    rcases Nat.eq_zero_or_pos E with h | h
    · have h1 : L = 0 := by rw [hst.side, h, Nat.cast_zero, zero_mul]
      exact absurd h1 hLf.out.ne'
    · exact h
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hM : (0 : ℝ) < X.M := by exact_mod_cast hX.M_pos
  have hcont : Continuous X.h := BoxNum.continuous_of_lip hX.h_lip
  have hzero : ∀ t ≤ (X.M : ℝ) / 8, X.h t = 0 := fun t ht => by
    have h1 := hX.squares t
    rw [hX.f_one t ht] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have h2 := hst.displays.2.1
  calc _ ≤ boxAvg k (fun β => ENNReal.ofReal (((X.M : ℝ) / 8)⁻¹ * (E : ℝ) ^ 2) *
        ((∑' q : {q : Fin 3 → ℕ // q ≠ 0}, ENNReal.ofReal (min (freq E q ^ 2) 1) *
            occMean (mode E β q) (piece X.h E X.J β (middle D E) Φ)) +
          ∑ δ : Fin 3 → Fin E, countMean (cell L 1 fun a => E * β a + δ a)
            (fun n => D * hh (n / D - 1)) (piece X.h E X.J β (middle D E) Φ))) :=
        BoxNum.boxAvg_mono fun β hβ => (BoxNum.high_box hE hst.side hβ (by positivity) hcont hzero
          hst.bosonic).trans (mul_le_mul_right le_self_add _)
    _ ≤ ENNReal.ofReal (((X.M : ℝ) / 8)⁻¹ * (E : ℝ) ^ 2) *
        ENNReal.ofReal (C * E ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) := by
        rw [BoxNum.boxAvg_const_mul]
        exact mul_le_mul_right h2 _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow : (E : ℝ) ^ (402 - 1 / 5 : ℝ) = (E : ℝ) ^ 402 * (E : ℝ) ^ (-(1 / 5) : ℝ) := by
          rw [sub_eq_add_neg, Real.rpow_add hE']
          norm_cast
        have hinv : ((X.M : ℝ) / 8)⁻¹ ≤ 8 * (c * (D * E ^ 3 / (E : ℝ) ^ 400))⁻¹ := by
          rw [inv_div, div_eq_mul_inv]
          gcongr
          exact hX.M_lower
        calc ((X.M : ℝ) / 8)⁻¹ * (E : ℝ) ^ 2 * (C * E ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) ≤
            8 * (c * (D * E ^ 3 / (E : ℝ) ^ 400))⁻¹ * (E : ℝ) ^ 2 *
              (C * E ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) := by gcongr
          _ = 8 * C / c * D⁻¹ * (E : ℝ) ^ (402 - 1 / 5 : ℝ) := by
            rw [hpow]
            field_simp

/-- **Display (2.4).** `𝒜 ‖(N₊ + 1) φ‖² = o(D)`, with a rate. On the low piece `n_L ≤ M/4`, so
`N₊² ≤ C (M N₊ + n N_H)` in expectation, and display (2.3) bounds the right side. -/
theorem number_small {c C α₁ α₂ u : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u) :
    ∃ C' D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N), D₁ ≤ D →
      BoxState u c C α₁ α₂ D E k r a X τ Φ →
        boxAvg k (fun β => ‖piece X.f E X.J β (middle D E) Φ +
            nPlus E β N (piece X.f E X.J β (middle D E) Φ)‖ₑ ^ 2) ≤
          ENNReal.ofReal (C' * ((E : ℝ) ^ 5 + D * (E : ℝ) ^ (-(92 : ℝ)))) := by
  refine ⟨2 + C * (C + 24 / c), 0, fun D r a E k X τ L hLf N Φ _ hst => ?_⟩
  have hX := hst.choice
  have hD : 0 < D := hst.D_pos
  have hE : 0 < E := by
    rcases Nat.eq_zero_or_pos E with h | h
    · have h1 : L = 0 := by rw [hst.side, h, Nat.cast_zero, zero_mul]
      exact absurd h1 hLf.out.ne'
    · exact h
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hf : Continuous X.f := BoxNum.continuous_of_lip hX.f_lip
  have hf1 : ∀ t, |X.f t| ≤ 1 := fun t =>
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hX.squares t, sq_nonneg (X.h t)])
  have hJ : 0 ≤ X.J := le_trans (by positivity) hX.J_lower
  set B : ℝ := (C + 24 / c) * (D * E ^ 3 / (E : ℝ) ^ 100) with hB
  have hB0 : 0 ≤ B := by positivity
  have hB1 : 4 * ((X.M : ℝ) / 4) ≤ B := by
    have h1 : D * E ^ 3 / (E : ℝ) ^ 400 ≤ D * E ^ 3 / (E : ℝ) ^ 100 := by
      gcongr
      norm_num
    calc 4 * ((X.M : ℝ) / 4) = X.M := by ring
      _ ≤ C * (D * E ^ 3 / (E : ℝ) ^ 400) := hX.M_upper
      _ ≤ C * (D * E ^ 3 / (E : ℝ) ^ 100) := by gcongr
      _ ≤ B := by
        rw [hB]
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  have hB2 : 4 * (6 * D * (E : ℝ) ^ 3) ≤ B * X.J := by
    calc 4 * (6 * D * (E : ℝ) ^ 3) =
        24 / c * (D * E ^ 3 / (E : ℝ) ^ 100) * (c * (E : ℝ) ^ 100) := by
          field_simp
          norm_num
      _ ≤ B * X.J := by
        rw [hB]
        gcongr
        · exact le_add_of_nonneg_left hC.le
        · exact hX.J_lower
  calc _ ≤ boxAvg k (fun β => ENNReal.ofReal 2 + ENNReal.ofReal B *
        excitations X.J E β (piece X.f E X.J β (middle D E) Φ)) :=
        BoxNum.boxAvg_mono fun β hβ => BoxNum.low_box hE hst.side hβ hJ
          (b := 6 * D * (E : ℝ) ^ 3) (by positivity) (fun n hn => hn.2) hf hf1 hX.f_zero
          hst.bosonic hst.norm_one hB0 hB1 hB2
    _ ≤ ENNReal.ofReal 2 + ENNReal.ofReal B *
        ENNReal.ofReal (C * E ^ 3 * (E : ℝ) ^ (2 - 1 / 5 : ℝ)) := by
        rw [BoxNum.boxAvg_const_add hst.k_pos, BoxNum.boxAvg_const_mul]
        gcongr
        exact hst.displays.2.2.1
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow : (E : ℝ) ^ (2 - 1 / 5 : ℝ) ≤ (E : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)
        have hneg : (E : ℝ) ^ (-(92 : ℝ)) = ((E : ℝ) ^ 92)⁻¹ := by
          rw [Real.rpow_neg hE'.le]
          norm_cast
        have h5 : (1 : ℝ) ≤ (E : ℝ) ^ 5 := one_le_pow₀ hE1
        have hK : 0 ≤ C * (C + 24 / c) := by positivity
        have hDE : 0 ≤ D * ((E : ℝ) ^ 92)⁻¹ := by positivity
        calc 2 + B * (C * E ^ 3 * (E : ℝ) ^ (2 - 1 / 5 : ℝ)) ≤
            2 + B * (C * E ^ 3 * (E : ℝ) ^ 2) := by gcongr
          _ = 2 + C * (C + 24 / c) * (D * ((E : ℝ) ^ 92)⁻¹) := by
            rw [hB]
            field_simp
          _ ≤ (2 + C * (C + 24 / c)) * ((E : ℝ) ^ 5 + D * (E : ℝ) ^ (-(92 : ℝ))) := by
            rw [hneg]
            nlinarith [mul_nonneg hK (zero_le_one.trans h5)]

end LandauDrag
