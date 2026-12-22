-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.StaticSetup
public import LandauDrag.Targets.FockAlgebra
public import LandauDrag.Targets.BoxNumbers
public import LandauDrag.Targets.CellsHigh

@[expose] public section

/-!
# The second moment on the original vector

Section 2.4 of the paper. The counts of the unit cells that meet the translated support are clipped
at `C₁ D`. The clipped observable is small on the high piece and on the outer sectors, and the
unclipped part is small on the original vector by the count tail.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

/-- The configurations in which every unit cell that meets the ball of radius `R` around `y` has at
most `m` particles. -/
def clipSet (L : ℝ) [Fact (0 < L)] (N : ℕ) (R m : ℝ) (y : Fin 3 → ℝ) : Set (Config L N) :=
  {x | ∀ q : Fin 3 → ℕ, (∃ v : Fin 3 → ℝ, eucl (v - y) ≤ R ∧ (toTorus v : Torus L) ∈ cell L 1 q) →
    (countIn (cell L 1 q) x : ℝ) ≤ m}

theorem measurableSet_clipSet (L : ℝ) [Fact (0 < L)] (N : ℕ) (R m : ℝ) (y : Fin 3 → ℝ) :
    MeasurableSet (clipSet L N R m y) := by
  have h : clipSet L N R m y = ⋂ q : Fin 3 → ℕ, {x : Config L N |
      (∃ v : Fin 3 → ℝ, eucl (v - y) ≤ R ∧ (toTorus v : Torus L) ∈ cell L 1 q) →
        (countIn (cell L 1 q) x : ℝ) ≤ m} := by
    ext x
    simp only [clipSet, Set.mem_iInter, Set.mem_setOf_eq]
  rw [h]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : ∃ v : Fin 3 → ℝ, eucl (v - y) ≤ R ∧ (toTorus v : Torus L) ∈ cell L 1 q
  · have h1 : {x : Config L N | (∃ v : Fin 3 → ℝ, eucl (v - y) ≤ R ∧
        (toTorus v : Torus L) ∈ cell L 1 q) → (countIn (cell L 1 q) x : ℝ) ≤ m} =
        {x | (countIn (cell L 1 q) x : ℝ) ≤ m} := by
      ext x; exact ⟨fun h => h hq, fun h _ => h⟩
    rw [h1]
    exact CellAux.measurableSet_countLe (measurableSet_cell _ _) _
  · have h1 : {x : Config L N | (∃ v : Fin 3 → ℝ, eucl (v - y) ≤ R ∧
        (toTorus v : Torus L) ∈ cell L 1 q) → (countIn (cell L 1 q) x : ℝ) ≤ m} = Set.univ := by
      ext x; exact ⟨fun _ => trivial, fun _ h => (hq h).elim⟩
    rw [h1]
    exact MeasurableSet.univ

/-- The clipped observable `P_y A`. -/
def clipOp {L : ℝ} [Fact (0 < L)] {N : ℕ} (R m D : ℝ) (f : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ)
    (Φ : H (L := L) N) : H (L := L) N :=
  cut (clipSet L N R m y) (measurableSet_clipSet L N R m y) (fieldOp D (shift f y) Φ)

namespace CellAux

open LinearAux

section Clip

variable {L : ℝ} [Fact (0 < L)] {E k N : ℕ} {β : Fin 3 → ℕ} {R m : ℝ} {y : Fin 3 → ℝ}

theorem count_le_of_clip {x : Config L N} (hx : x ∈ clipSet L N R m y) :
    ∀ δ ∈ nearCells L E β R y, (countIn (cell L 1 (subCell E β δ)) x : ℝ) ≤ m :=
  fun _ hδ => hx _ (mem_nearCells.1 hδ)

theorem exists_count_of_not_clip (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) {x : Config L N} (hx : x ∉ clipSet L N R m y) :
    ∃ δ ∈ nearCells L E β R y, m < (countIn (cell L 1 (subCell E β δ)) x : ℝ) := by
  by_contra h
  refine hx fun q hq => ?_
  obtain ⟨δ, rfl⟩ := subCell_of_meets hR hL hβ hy hq
  by_contra h1
  exact h ⟨δ, mem_nearCells.2 hq, not_le.1 h1⟩

theorem fieldOp_coe {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (D : ℝ) (Φ : H (L := L) N) :
    (fieldOp D f Φ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => (field D f x : ℂ) * Φ x := mulOp_coe (bm_field D hf) Φ

theorem clipOp_add {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (D : ℝ) (Φ Ψ : H (L := L) N) :
    clipOp R m D f y (Φ + Ψ) = clipOp R m D f y Φ + clipOp R m D f y Ψ := by
  have h1 : fieldOp D (shift f y) (Φ + Ψ) =
      fieldOp D (shift f y) Φ + fieldOp D (shift f y) Ψ :=
    map_add (mulOp _ (bm_field D (isTest_shift hf y))) Φ Ψ
  rw [clipOp, h1, map_add]
  rfl

theorem norm_clipOp_le (D : ℝ) (f : (Fin 3 → ℝ) → ℝ) (Φ : H (L := L) N) :
    ‖clipOp R m D f y Φ‖ ≤ ‖fieldOp D (shift f y) Φ‖ := by
  have h1 := (cut (clipSet L N R m y) (measurableSet_clipSet L N R m y) :
    H (L := L) N →L[ℂ] _).le_of_opNorm_le (norm_cut_le _ _) (fieldOp D (shift f y) Φ)
  rwa [one_mul] at h1

end Clip

theorem norm_le_of_enorm_sq {G : Type*} [NormedAddCommGroup G] {x : G} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ‖x‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2)) : ‖x‖ ≤ ε := by
  rw [enorm_sq_eq_ofReal, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h
  exact (sq_le_sq₀ (norm_nonneg _) hε).1 h

/-- The side of the box is eventually larger than every constant that depends on the test. -/
theorem side_facts {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (R : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ E : ℕ, c * D ^ u ≤ E → R < √(E : ℝ) ∧ (16 : ℝ) ≤ E :=
  large_side hc hu ((Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop R)).and
    (eventually_ge_atTop 16))

theorem continuous_of_lip {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ s t, |F s - F t| ≤ K * |s - t|) : Continuous F :=
  (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩) fun s t => by
    rw [Real.dist_eq, Real.dist_eq]; exact h s t).continuous

/-- The square of a sum with a small second part. -/
theorem sq_split {x A e P Q W θ : ℝ} (hx : 0 ≤ x) (h : x ≤ A + (e + P + Q)) (hQ : Q ^ 2 ≤ W)
    (hθ : 0 < θ) :
    x ^ 2 ≤ (1 + θ) * A ^ 2 + 3 * (1 + θ⁻¹) * (e ^ 2 + (W + P ^ 2)) := by
  set s : ℝ := e + P + Q with hs
  have e1 : x ^ 2 ≤ (A + s) ^ 2 := pow_le_pow_left₀ hx h 2
  have e3 : 0 ≤ θ⁻¹ * (θ * A - s) ^ 2 := by positivity
  have e4 : θ⁻¹ * (θ * A - s) ^ 2 = θ * A ^ 2 - 2 * A * s + θ⁻¹ * s ^ 2 := by
    field_simp
    ring
  have e5 : s ^ 2 ≤ 3 * (e ^ 2 + (W + P ^ 2)) := by
    rw [hs]
    nlinarith [sq_nonneg (e - P), sq_nonneg (P - Q), sq_nonneg (e - Q)]
  have e6 : (1 + θ⁻¹) * s ^ 2 ≤ (1 + θ⁻¹) * (3 * (e ^ 2 + (W + P ^ 2))) :=
    mul_le_mul_of_nonneg_left e5 (by positivity)
  rw [e4] at e3
  linarith

theorem ofReal_split {G₁ G₂ G₃ : Type*} [NormedAddCommGroup G₁] [NormedAddCommGroup G₂]
    [NormedAddCommGroup G₃] (a : G₁) (p : G₂) (w : G₃) {x e K c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hK : 0 ≤ K) (h : x ^ 2 ≤ c * ‖a‖ ^ 2 + d * (e ^ 2 + (K * ‖w‖ ^ 2 + ‖p‖ ^ 2))) :
    ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal c * ‖a‖ₑ ^ 2 + ENNReal.ofReal d *
      (ENNReal.ofReal (e ^ 2) + (ENNReal.ofReal K * ‖w‖ₑ ^ 2 + ‖p‖ₑ ^ 2)) := by
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hK,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hd,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The choice of the parameter in `sq_split`. -/
theorem le_of_average {x m δ : ℝ} (hx : 0 ≤ x) (hm : 0 < m) (hδ : 0 < δ)
    (h : ENNReal.ofReal (x ^ 2) ≤
      ENNReal.ofReal (1 + δ / m) * ENNReal.ofReal (m ^ 2) + ENNReal.ofReal (3 * (1 + (δ / m)⁻¹)) *
        (ENNReal.ofReal ((δ / 3) ^ 2) + (ENNReal.ofReal (δ ^ 2 / 9) +
          ENNReal.ofReal (δ ^ 2 / 9)))) : x ≤ m + δ := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hfin : (1 + δ / m) * m ^ 2 +
      3 * (1 + (δ / m)⁻¹) * ((δ / 3) ^ 2 + (δ ^ 2 / 9 + δ ^ 2 / 9)) = (m + δ) ^ 2 := by
    field_simp
    ring
  rw [hfin] at h
  exact (sq_le_sq₀ hx (by positivity)).1 h

end CellAux

open CellAux LinearAux

/-- Outside the clip set the observable is small on the original vector, by the count tail. -/
theorem unclipped_small {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ)
      (β : Fin 3 → ℕ) (y : Fin 3 → ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f → (∀ b, β b < k) →
      y ∈ centres E β →
        ‖fieldOp D (shift f y) Φ - clipOp R (C * D) D f y Φ‖ ≤ ε := by
  set c₁ : ℝ := (B * (2 * R + 3) ^ 3 + B * (2 * R) ^ 3 / C) ^ 2 with hc₁
  set K : ℝ := c₁ * (2 * R + 3) ^ 3 * (C ^ 3 * tailSum) with hK
  have hb : 0 < c * C / 2 := by positivity
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 ((side_facts hc hu R).and
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop (2 / (c * C))).and
      (small_tail K hb (sq_pos_of_pos hε)))))
  refine ⟨D₁, fun D r a E k X τ L _ N Φ f β y hD hS hf hβ hy => ?_⟩
  obtain ⟨hside, hD1, hD2, hsmall⟩ := hD₁ D hD
  have hR' := (hside E hS.side_lower).1
  have hD0 : 0 < D := hS.D_pos
  have hcb : 2 ≤ c * (C * D) := by
    rw [div_le_iff₀ (by positivity)] at hD2
    linarith
  refine norm_le_of_enorm_sq hε.le ?_
  set n : (Fin 3 → Fin E) → Config L N → ℝ := fun δ x =>
    (countIn (cell L 1 (subCell E β δ)) x : ℝ) with hn
  have hpt : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
      ‖(fieldOp D (shift f y) Φ - clipOp R (C * D) D f y Φ) x‖ₑ ^ 2 ≤
        ENNReal.ofReal (D⁻¹ * c₁) * ∑ δ ∈ nearCells L E β R y,
          ENNReal.ofReal (if C * D ≤ n δ x then n δ x ^ 2 else 0) * ‖Φ x‖ₑ ^ 2 := by
    filter_upwards [Lp.coeFn_sub (fieldOp D (shift f y) Φ) (clipOp R (C * D) D f y Φ),
      cut_coe (clipSet L N R (C * D) y) (measurableSet_clipSet L N R (C * D) y)
        (fieldOp D (shift f y) Φ), fieldOp_coe (isTest_shift hf.1 y) D Φ] with x h1 h2 h3
    rw [h1, Pi.sub_apply, clipOp, h2]
    by_cases hx : x ∈ clipSet L N R (C * D) y
    · rw [Set.indicator_of_mem hx, sub_self]
      simp
    · rw [Set.indicator_of_notMem hx, sub_zero, h3, enorm_ofReal_mul_sq]
      have h4 := sq_field_unclip hC hB hR hf hR' hS.side hβ hy hD0
        (exists_count_of_not_clip hR' hS.side hβ hy hx)
      refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal h4) _).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun δ _ => by
        split_ifs <;> positivity, mul_assoc, Finset.sum_mul]
  have hmeas : ∀ δ, AEMeasurable (fun x => ENNReal.ofReal (if C * D ≤ n δ x then n δ x ^ 2 else 0) *
      ‖Φ x‖ₑ ^ 2) (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := fun δ => by
    refine AEMeasurable.mul ?_ ((Lp.aestronglyMeasurable Φ).enorm.pow_const 2)
    have h1 : Measurable fun j : ℕ =>
        ENNReal.ofReal (if C * D ≤ (j : ℝ) then (j : ℝ) ^ 2 else 0) := Measurable.of_discrete
    exact (h1.comp (measurable_countIn (measurableSet_cell 1 (subCell E β δ)))).aemeasurable
  set T : ℝ := (C * D) ^ 2 * C * Real.exp (-(c * (C * D) / 2)) * tailSum with hT
  have hT0 : 0 ≤ T := by
    have := tailSum_nonneg
    positivity
  rw [enorm_sq_eq_lintegral]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun δ _ => hmeas δ]
  have h5 : ∑ δ ∈ nearCells L E β R y, ∫⁻ x, ENNReal.ofReal
      (if C * D ≤ n δ x then n δ x ^ 2 else 0) * ‖Φ x‖ₑ ^ 2
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) ≤
      ENNReal.ofReal ((2 * R + 3) ^ 3 * T) := by
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal T) fun δ _ =>
      tail_moment (measurableSet_cell _ _) hc hC (by positivity) hcb
        fun b hb => hS.tail _ b hb).trans ?_
    rw [nsmul_eq_mul, ENNReal.ofReal_mul (p := (2 * R + 3) ^ 3) (by positivity),
      ← ENNReal.ofReal_natCast]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (card_nearCells_le hR hR' hS.side hβ hy)) _
  refine (mul_le_mul_right h5 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hsmall)
  rw [hT, hK, show c * (C * D) / 2 = c * C / 2 * D by ring]
  field_simp

/-- The clipped observable has size at most `C √D`. -/
theorem clipped_le {C R B : ℝ} (hC : 0 < C) (hR : 0 < R) (hB : 0 < B) :
    ∃ C' : ℝ, ∀ (D : ℝ) (E k : ℕ) (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N)
      (f : (Fin 3 → ℝ) → ℝ) (β : Fin 3 → ℕ) (y : Fin 3 → ℝ),
      1 ≤ D → 0 < E → R < √E → L = E * k → TestBound R B f → (∀ b, β b < k) → y ∈ centres E β →
        ‖clipOp R (C * D) D f y Φ‖ ≤ C' * √D * ‖Φ‖ := by
  refine ⟨B * ((2 * R + 3) ^ 3 * C) + B * (2 * R) ^ 3,
    fun D E k L _ N Φ f β y hD _ hR' hL hf hβ hy => ?_⟩
  have hD0 : 0 < D := by linarith
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [cut_coe (clipSet L N R (C * D) y) (measurableSet_clipSet L N R (C * D) y)
    (fieldOp D (shift f y) Φ), fieldOp_coe (isTest_shift hf.1 y) D Φ] with x h1 h2
  rw [clipOp, h1]
  by_cases hx : x ∈ clipSet L N R (C * D) y
  · rw [Set.indicator_of_mem hx, h2, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right
      (abs_field_clip hC hB hR hf hR' hL hβ hy hD0 (count_le_of_clip hx)) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    positivity

/-- The clipped observable is small on the high piece, by display (2.2): each cell is split into
its mean and a remainder of mean zero. -/
theorem clipped_high {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f →
        centreAvg E k (fun β y =>
          ‖clipOp R (C * D) D f y (piece X.h E X.J β (middle D E) Φ)‖ₑ ^ 2) ≤
            ENNReal.ofReal ε := by
  obtain ⟨C₂, D₂, hhigh⟩ := high_small (α₁ := α₁) (α₂ := α₂) hc hC hu
  set K : ℝ := 8 * (2 * (R + 1)) ^ 3 *
    (2 * (2 * R + 3) ^ 3 * (B ^ 2 * (2 + C) + 36 * C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 ((side_facts hc hu R).and
    ((eventually_ge_atTop D₂).and ((large_side hc hu (small_side (K * 256 * C) (half_pos hε))).and
      (small_density hC hu' (K * |C₂|) (by positivity) (half_pos hε)))))
  refine ⟨D₁, fun D r a E k X τ L _ N Φ f hD hS hf => ?_⟩
  obtain ⟨hside, hD2, hs1, hs2⟩ := hD₁ D hD
  obtain ⟨hR', hE⟩ := hside E hS.side_lower
  have hE0 : (0 : ℝ) < E := by linarith
  have hE0' : 0 < E := by exact_mod_cast hE0
  have hD0 : 0 < D := hS.D_pos
  have hs1 := hs1 E hS.side_lower
  have hs2 := hs2 E hS.side_upper
  set η : (Fin 3 → ℕ) → H (L := L) N := fun β => piece X.h E X.J β (middle D E) Φ with hη
  have hηb : ∀ β, IsBosonic volume (η β) := fun β => isBosonic_piece _ _ _ _ _ hS.bosonic
  set G : (Fin 3 → ℕ) → ℝ≥0∞ := fun β =>
    (∑' q : {q : Fin 3 → ℕ // q ≠ 0}, ENNReal.ofReal (min (freq E q ^ 2) 1) *
        occMean (mode E β q) (η β)) +
      ∑ δ : Fin 3 → Fin E, countMean (cell L 1 fun a => E * β a + δ a)
        (fun n => D * hh (n / D - 1)) (η β) with hG
  have h1 : boxAvg k G ≤ ENNReal.ofReal (C * E ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) :=
    hS.displays.2.1
  have h2 : boxAvg k (fun β => ‖η β‖ₑ ^ 2) ≤
      ENNReal.ofReal (|C₂| * (D⁻¹ * (E : ℝ) ^ (402 - 1 / 5 : ℝ))) := by
    refine (hhigh D r a E k X τ L _ N Φ hD2 hS).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  calc _ ≤ boxAvg k (fun β => ENNReal.ofReal K * (ENNReal.ofReal (((E : ℝ) ^ 3)⁻¹) *
          (256 * G β + ENNReal.ofReal ((E : ℝ) ^ 3) * ‖η β‖ₑ ^ 2))) := by
        refine boxAvg_mono fun β hβ => ?_
        refine (clipped_box hf hR' hS.side hβ hE hR hB hC hD0 (hηb β)
          (S := fun y => clipSet L N R (C * D) y) (fun y => measurableSet_clipSet L N R (C * D) y)
          fun y _ x hx => count_le_of_clip hx).trans ?_
        exact mul_le_mul_right (mul_le_mul_right (sum_cellCost_le hE0' hS.side hβ D (hηb β)) _) _
    _ = ENNReal.ofReal K * (ENNReal.ofReal (((E : ℝ) ^ 3)⁻¹) *
          (256 * boxAvg k G + ENNReal.ofReal ((E : ℝ) ^ 3) * boxAvg k (fun β => ‖η β‖ₑ ^ 2))) := by
        rw [boxAvg_const_mul, boxAvg_const_mul, boxAvg_add, boxAvg_const_mul, boxAvg_const_mul]
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (((E : ℝ) ^ 3)⁻¹) *
          (ENNReal.ofReal 256 * ENNReal.ofReal (C * E ^ 3 * (E : ℝ) ^ (-(1 / 5) : ℝ)) +
            ENNReal.ofReal ((E : ℝ) ^ 3) *
              ENNReal.ofReal (|C₂| * (D⁻¹ * (E : ℝ) ^ (402 - 1 / 5 : ℝ))))) := by
        rw [show ENNReal.ofReal 256 = 256 by norm_num]
        gcongr
    _ = ENNReal.ofReal (K * 256 * C * (E : ℝ) ^ (-(1 / 5) : ℝ) +
          K * |C₂| * (D⁻¹ * (E : ℝ) ^ (402 - 1 / 5 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The second moment on the original vector** is at most that of the low piece, up to a small
error. -/
theorem second_moment_le {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ) (m : ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f → 0 ≤ m →
      centreAvg E k (fun β y =>
          ‖fieldOp D (shift f y) (piece X.f E X.J β (middle D E) Φ)‖ₑ ^ 2) ≤
        ENNReal.ofReal (m ^ 2) →
        ‖fieldOp D f Φ‖ ≤ m + ε := by
  set δ : ℝ := ε / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε
  obtain ⟨C', hC'⟩ := clipped_le hC hR hB
  obtain ⟨D₂, hD₂⟩ := unclipped_small (α₁ := α₁) (α₂ := α₂) hc hC hu hu' hR hB
    (div_pos hδ0 three_pos)
  obtain ⟨D₃, hD₃⟩ := clipped_high (α₁ := α₁) (α₂ := α₂) hc hC hu hu' hR hB
    (div_pos (sq_pos_of_pos hδ0) (by norm_num : (0 : ℝ) < 9))
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 ((side_facts hc hu R).and
    ((eventually_ge_atTop D₂).and ((eventually_ge_atTop D₃).and ((eventually_ge_atTop 1).and
      (large_side hc hu (small_side (C' ^ 2 * C)
        (div_pos (sq_pos_of_pos hδ0) (by norm_num : (0 : ℝ) < 9))))))))
  refine ⟨D₁, fun D r a E k X τ L _ N Φ f m hD hS hf hm hlow => ?_⟩
  obtain ⟨hside, hD2, hD3, hD1, hs⟩ := hD₁ D hD
  obtain ⟨hR', hE⟩ := hside E hS.side_lower
  have hs := hs E hS.side_lower
  have hE0 : (0 : ℝ) < E := by linarith
  have hE0' : 0 < E := by exact_mod_cast hE0
  have hD0 : 0 < D := hS.D_pos
  have hM0 : (0 : ℝ) < X.M := by exact_mod_cast hS.choice.M_pos
  have hcf : Continuous X.f := continuous_of_lip (by positivity) hS.choice.f_lip
  have hch : Continuous X.h := continuous_of_lip (by positivity) hS.choice.h_lip
  -- the three pieces
  set φ : (Fin 3 → ℕ) → H (L := L) N := fun β => piece X.f E X.J β (middle D E) Φ with hφ
  set η : (Fin 3 → ℕ) → H (L := L) N := fun β => piece X.h E X.J β (middle D E) Φ with hη
  set ψ : (Fin 3 → ℕ) → H (L := L) N := fun β => cutCount E β (middle D E)ᶜ N Φ with hψ
  have hsum : ∀ β, φ β + η β + ψ β = Φ := fun β =>
    sum_pieces hS.choice.squares hcf hch D E β Φ
  set x₀ : ℝ := ‖fieldOp D f Φ‖ with hx₀
  set m' : ℝ := m + δ with hm'
  have hm0 : 0 < m' := by positivity
  set θ : ℝ := δ / m' with hθ
  have hθ0 : 0 < θ := by positivity
  -- one centre
  have hpt : ∀ β, (∀ b, β b < k) → ∀ y ∈ centres E β, ENNReal.ofReal (x₀ ^ 2) ≤
      ENNReal.ofReal (1 + θ) * ‖fieldOp D (shift f y) (φ β)‖ₑ ^ 2 +
        ENNReal.ofReal (3 * (1 + θ⁻¹)) * (ENNReal.ofReal ((δ / 3) ^ 2) +
          (ENNReal.ofReal (C' ^ 2 * D) * ‖ψ β‖ₑ ^ 2 +
            ‖clipOp R (C * D) D f y (η β)‖ₑ ^ 2)) := by
    intro β hβ y hy
    have h1 := hD₂ D r a E k X τ L _ N Φ f β y hD2 hS hf hβ hy
    have h2 := hC' D E k L _ N (ψ β) f β y hD1 hE0' hR' hS.side hf hβ hy
    have h3 : clipOp R (C * D) D f y Φ = clipOp R (C * D) D f y (φ β) +
        clipOp R (C * D) D f y (η β) + clipOp R (C * D) D f y (ψ β) := by
      rw [← clipOp_add hf.1, ← clipOp_add hf.1, hsum]
    have h4 := norm_clipOp_le (R := R) (m := C * D) (y := y) D f (φ β)
    set A := ‖fieldOp D (shift f y) (φ β)‖ with hA
    set P := ‖clipOp R (C * D) D f y (η β)‖ with hP
    set Q := ‖clipOp R (C * D) D f y (ψ β)‖ with hQ
    have h5 : x₀ ≤ A + (δ / 3 + P + Q) := by
      rw [hx₀, ← norm_fieldOp_shift hS.invariant D hf.1 y]
      have h6 : fieldOp D (shift f y) Φ = (fieldOp D (shift f y) Φ - clipOp R (C * D) D f y Φ) +
          clipOp R (C * D) D f y Φ := (sub_add_cancel _ _).symm
      calc ‖fieldOp D (shift f y) Φ‖
          ≤ ‖fieldOp D (shift f y) Φ - clipOp R (C * D) D f y Φ‖ +
              ‖clipOp R (C * D) D f y Φ‖ := by
            conv_lhs => rw [h6]
            exact norm_add_le _ _
        _ ≤ δ / 3 + (‖clipOp R (C * D) D f y (φ β)‖ + P + Q) := by
            refine add_le_add h1 ?_
            rw [h3]
            exact norm_add₃_le
        _ ≤ _ := by linarith
    have h7 : Q ^ 2 ≤ C' ^ 2 * D * ‖ψ β‖ ^ 2 := by
      calc Q ^ 2 ≤ (C' * √D * ‖ψ β‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = C' ^ 2 * √D ^ 2 * ‖ψ β‖ ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hD0.le]
    have h8 := sq_split (norm_nonneg _) h5 h7 hθ0
    exact ofReal_split _ _ _ (by positivity) (by positivity) (by positivity) h8
  -- the average
  have hψs : ENNReal.ofReal (C' ^ 2 * D) * boxAvg k (fun β => ‖ψ β‖ₑ ^ 2) ≤
      ENNReal.ofReal (δ ^ 2 / 9) := by
    have h1 : boxAvg k (fun β => ‖ψ β‖ₑ ^ 2) ≤
        ENNReal.ofReal (C * D⁻¹ * (E : ℝ) ^ (-(1 / 5) : ℝ)) :=
      (boxAvg_mono fun β _ => le_self_add).trans hS.displays.1
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hs)
    field_simp
  have hηs := hD₃ D r a E k X τ L _ N Φ f hD3 hS hf
  have hav : ENNReal.ofReal (x₀ ^ 2) ≤
      ENNReal.ofReal (1 + θ) * ENNReal.ofReal (m' ^ 2) + ENNReal.ofReal (3 * (1 + θ⁻¹)) *
        (ENNReal.ofReal ((δ / 3) ^ 2) + (ENNReal.ofReal (δ ^ 2 / 9) +
          ENNReal.ofReal (δ ^ 2 / 9))) := by
    calc ENNReal.ofReal (x₀ ^ 2)
        = centreAvg E k (fun _ _ => ENNReal.ofReal (x₀ ^ 2)) := by
          rw [centreAvg_fst hE fun _ => ENNReal.ofReal (x₀ ^ 2), boxAvg_const hS.k_pos]
      _ ≤ _ := centreAvg_mono hpt
      _ = ENNReal.ofReal (1 + θ) *
            centreAvg E k (fun β y => ‖fieldOp D (shift f y) (φ β)‖ₑ ^ 2) +
          ENNReal.ofReal (3 * (1 + θ⁻¹)) * (ENNReal.ofReal ((δ / 3) ^ 2) +
            (ENNReal.ofReal (C' ^ 2 * D) * boxAvg k (fun β => ‖ψ β‖ₑ ^ 2) +
              centreAvg E k (fun β y => ‖clipOp R (C * D) D f y (η β)‖ₑ ^ 2))) := by
          rw [centreAvg_add fun β hβ => (aemeasurable_centre hf hR' hS.side hβ D (φ β)).const_mul _,
            centreAvg_const_mul ENNReal.ofReal_ne_top, centreAvg_const_mul ENNReal.ofReal_ne_top,
            centreAvg_add fun β _ => aemeasurable_const,
            centreAvg_add fun β _ => aemeasurable_const,
            centreAvg_fst hE fun _ => ENNReal.ofReal ((δ / 3) ^ 2), boxAvg_const hS.k_pos,
            centreAvg_fst hE fun β => ENNReal.ofReal (C' ^ 2 * D) * ‖ψ β‖ₑ ^ 2, boxAvg_const_mul]
      _ ≤ _ := by
          have h1 : centreAvg E k (fun β y => ‖fieldOp D (shift f y) (φ β)‖ₑ ^ 2) ≤
              ENNReal.ofReal (m' ^ 2) :=
            hlow.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hm (by linarith) 2))
          gcongr
  have hlast := le_of_average (norm_nonneg _) hm0 hδ0 hav
  calc x₀ ≤ m' + δ := hlast
    _ = m + ε := by rw [hm', hδ]; ring

end LandauDrag
