-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.CellsPerp
public import LandauDrag.Targets.CellsRemainder

@[expose] public section

/-!
# The density field and the unit cells

A test with support in the ball of radius `R` around a centre of the box meets a bounded number of
unit cells, all inside the box. The density field is a sum over these cells of the cell mean times
the fluctuation of the count and a remainder of mean zero. It is bounded by the counts of these
cells. The count tail bounds the part in which one of these counts is large.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.CellAux

open LinearAux

variable {L : ℝ} [Fact (0 < L)] {E k N : ℕ} {β : Fin 3 → ℕ} {R B : ℝ} {f : (Fin 3 → ℝ) → ℝ}
  {y : Fin 3 → ℝ}

/-! ### The cells that meet the ball -/

theorem cell_one (q : Fin 3 → ℕ) : cell L ((1 : ℕ) : ℝ) q = cell L 1 q := by rw [Nat.cast_one]

theorem mem_box (hR : R < √E) (hy : y ∈ centres E β) {v : Fin 3 → ℝ} (hv : eucl (v - y) ≤ R)
    (a : Fin 3) :
    v a ∈ Set.Ico (-(1 / 2) + (E : ℝ) * β a) (-(1 / 2) + (E : ℝ) * (β a + 1)) := by
  have h1 := abs_le.1 ((LinearAux.abs_le_eucl (v - y) a).trans hv)
  rw [Pi.sub_apply] at h1
  have h2 := hy a
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem rep_toTorus (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k) (hy : y ∈ centres E β)
    {v : Fin 3 → ℝ} (hv : eucl (v - y) ≤ R) (a : Fin 3) :
    rep ((toTorus v : Torus L) a) = v a :=
  rep_coe (arc_subset hL (hβ a) (mem_box hR hy hv a))

theorem toTorus_rep (x : Torus L) : (toTorus fun a => rep (x a) : Torus L) = x := by
  funext a
  exact AddCircle.coe_equivIco

/-- The index of a unit cell that meets the ball around a centre of the box. -/
theorem subCell_of_meets (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) {q : Fin 3 → ℕ}
    (h : ∃ v : Fin 3 → ℝ, eucl (v - y) ≤ R ∧ (toTorus v : Torus L) ∈ cell L 1 q) :
    ∃ δ : Fin 3 → Fin E, subCell E β δ = q := by
  obtain ⟨v, hv, hq⟩ := h
  have h1 : ∀ a, E * β a ≤ q a ∧ q a < E * β a + E := fun a => by
    have h2 := hq a
    have h3 := mem_box hR hy hv a
    rw [rep_toTorus hR hL hβ hy hv] at h2
    have h4 : (E : ℝ) * β a < q a + 1 := by linarith [h2.2, h3.1]
    have h5 : (q a : ℝ) < E * β a + E := by linarith [h2.1, h3.2]
    have h6 : E * β a < q a + 1 := by exact_mod_cast h4
    have h7 : q a < E * β a + E := by exact_mod_cast h5
    omega
  refine ⟨fun a => ⟨q a - E * β a, by have := h1 a; omega⟩, funext fun a => ?_⟩
  have := h1 a
  simp only [subCell]
  omega

variable (L) in
open Classical in
/-- The unit cells of the box that meet the ball of radius `R` around `y`. -/
def nearCells (E : ℕ) (β : Fin 3 → ℕ) (R : ℝ) (y : Fin 3 → ℝ) : Finset (Fin 3 → Fin E) :=
  Finset.univ.filter fun δ =>
    ∃ v : Fin 3 → ℝ, eucl (v - y) ≤ R ∧ (toTorus v : Torus L) ∈ cell L 1 (subCell E β δ)

theorem mem_nearCells {δ : Fin 3 → Fin E} : δ ∈ nearCells L E β R y ↔
    ∃ v : Fin 3 → ℝ, eucl (v - y) ≤ R ∧ (toTorus v : Torus L) ∈ cell L 1 (subCell E β δ) := by
  classical
  rw [nearCells, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem near_of_mem (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k) (hy : y ∈ centres E β)
    {δ : Fin 3 → Fin E} (h : δ ∈ nearCells L E β R y) (a : Fin 3) :
    |((subCell E β δ a : ℕ) : ℝ) - y a| ≤ R + 1 := by
  obtain ⟨v, hv, hq⟩ := mem_nearCells.1 h
  have h1 := hq a
  rw [rep_toTorus hR hL hβ hy hv] at h1
  have h2 := abs_le.1 ((LinearAux.abs_le_eucl (v - y) a).trans hv)
  rw [Pi.sub_apply] at h2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The number of cells is bounded by a constant that depends on the radius alone. -/
theorem card_nearCells_le (hR0 : 0 < R) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) : ((nearCells L E β R y).card : ℝ) ≤ (2 * R + 3) ^ 3 := by
  set T : Finset (Fin 3 → ℤ) := Fintype.piFinset fun a =>
    Finset.Icc ⌈y a - (R + 1)⌉ ⌊y a + (R + 1)⌋ with hT
  have h1 : (nearCells L E β R y).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun δ a => ((subCell E β δ a : ℕ) : ℤ)) (fun δ hδ => ?_) ?_
    · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun a => Finset.mem_Icc.2 ?_)
      have h2 := abs_le.1 (near_of_mem hR hL hβ hy hδ a)
      refine ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩ <;> push_cast <;> linarith [h2.1, h2.2]
    · intro δ _ δ' _ h
      funext a
      have h2 := congrFun h a
      simp only [subCell] at h2
      exact Fin.ext (by omega)
  have h3 : (T.card : ℝ) ≤ (2 * R + 3) ^ 3 := by
    rw [hT, Fintype.card_piFinset, Nat.cast_prod]
    have h4 : ∀ a : Fin 3, ((Finset.Icc ⌈y a - (R + 1)⌉ ⌊y a + (R + 1)⌋).card : ℝ) ≤
        2 * R + 3 := fun a => by
      rw [Int.card_Icc]
      have h5 := Int.floor_le (y a + (R + 1))
      have h6 := Int.le_ceil (y a - (R + 1))
      have h7 : (((⌊y a + (R + 1)⌋ + 1 - ⌈y a - (R + 1)⌉).toNat : ℕ) : ℝ) =
          max ((⌊y a + (R + 1)⌋ + 1 - ⌈y a - (R + 1)⌉ : ℤ) : ℝ) 0 := by
        have h8 := Int.toNat_eq_max (⌊y a + (R + 1)⌋ + 1 - ⌈y a - (R + 1)⌉)
        have h9 : (((⌊y a + (R + 1)⌋ + 1 - ⌈y a - (R + 1)⌉).toNat : ℤ) : ℝ) =
            ((max (⌊y a + (R + 1)⌋ + 1 - ⌈y a - (R + 1)⌉) 0 : ℤ) : ℝ) := by rw [h8]
        rw [Int.cast_max, Int.cast_zero] at h9
        exact_mod_cast h9
      rw [h7]
      refine max_le ?_ (by linarith)
      push_cast
      linarith
    calc _ ≤ ∏ _a : Fin 3, (2 * R + 3) :=
          Finset.prod_le_prod₀ (fun a _ => Nat.cast_nonneg _) fun a _ => h4 a
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact le_trans (by exact_mod_cast h1) h3

theorem exists_subCell {x : Torus L} (hx : x ∈ cell L E β) :
    ∃ δ : Fin 3 → Fin E, x ∈ cell L 1 (subCell E β δ) := by
  have h1 : ∀ a, 0 ≤ rep (x a) + 1 / 2 - E * β a ∧ rep (x a) + 1 / 2 - E * β a < E := fun a => by
    have := hx a
    constructor <;> linarith [this.1, this.2]
  refine ⟨fun a => ⟨⌊rep (x a) + 1 / 2 - E * β a⌋₊, (Nat.floor_lt (h1 a).1).2 (h1 a).2⟩,
    fun a => ?_⟩
  have h2 := Nat.floor_le (h1 a).1
  have h3 := Nat.lt_floor_add_one (rep (x a) + 1 / 2 - E * β a)
  simp only [subCell]
  push_cast
  constructor <;> linarith

theorem cell_unique {q q' : Fin 3 → ℕ} {x : Torus L} (h : x ∈ cell L 1 q) (h' : x ∈ cell L 1 q') :
    q = q' := by
  funext a
  have h1 := h a
  have h2 := h' a
  have h3 : (q a : ℝ) < q' a + 1 := by linarith [h1.1, h2.2]
  have h4 : (q' a : ℝ) < q a + 1 := by linarith [h1.2, h2.1]
  have h5 : q a < q' a + 1 := by exact_mod_cast h3
  have h6 : q' a < q a + 1 := by exact_mod_cast h4
  omega

theorem subCell_injective : Function.Injective (subCell E β) := fun δ δ' h => by
  funext a
  have h2 := congrFun h a
  simp only [subCell] at h2
  exact Fin.ext (by omega)

/-- The periodised test is the sum of its restrictions to the cells that meet the ball. -/
theorem test_eq_sum (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    (hy : y ∈ centres E β) (t : Torus L) :
    periodize (shift f y) t = ∑ δ ∈ nearCells L E β R y,
      (cell L 1 (subCell E β δ)).indicator (periodize (shift f y)) t := by
  by_cases h0 : periodize (shift f y) t = 0
  · rw [h0]
    refine (Finset.sum_eq_zero fun δ _ => ?_).symm
    by_cases ht : t ∈ cell L 1 (subCell E β δ)
    · rw [Set.indicator_of_mem ht, h0]
    · rw [Set.indicator_of_notMem ht]
  · have h1 : t ∈ cell L E β := by
      by_contra h
      exact h0 (periodize_shift_zero hf hR hL hβ hy h)
    obtain ⟨δ, hδ⟩ := exists_subCell h1
    have h2 : δ ∈ nearCells L E β R y := by
      refine mem_nearCells.2 ⟨fun a => rep (t a), ?_, by rwa [toTorus_rep]⟩
      rw [periodize_shift hf hR hL hβ hy] at h0
      by_contra h3
      exact h0 (hf.2.1 _ (not_le.1 h3))
    rw [Finset.sum_eq_single δ, Set.indicator_of_mem hδ]
    · intro δ' _ hne
      exact Set.indicator_of_notMem (fun h => hne (subCell_injective (cell_unique h hδ))) _
    · exact fun h => (h h2).elim

/-! ### Bounds by the counts -/

omit [Fact (0 < L)] in
theorem abs_sum_indicator_le {A : Set (Torus L)} {g : Torus L → ℝ} (hg : ∀ t, |g t| ≤ B)
    (x : Config L N) : |∑ j, A.indicator g (x j)| ≤ B * countIn A x := by
  rw [countIn, Nat.cast_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases h : x j ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Nat.cast_one, mul_one]
    exact hg _
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    simp

theorem abs_field_le (hR0 : 0 < R) (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k)
    (hβ : ∀ b, β b < k) (hy : y ∈ centres E β) {D : ℝ} (hD : 0 < D) (x : Config L N) :
    |field D (shift f y) x| ≤ (√D)⁻¹ * (B * ∑ δ ∈ nearCells L E β R y,
      (countIn (cell L 1 (subCell E β δ)) x : ℝ) + D * (B * (2 * R) ^ 3)) := by
  rw [field, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√D)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (by positivity)
  · have h1 : ∑ j, periodize (shift f y) (x j) = ∑ δ ∈ nearCells L E β R y,
        ∑ j, (cell L 1 (subCell E β δ)).indicator (periodize (shift f y)) (x j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => test_eq_sum hf hR hL hβ hy (x j)
    rw [h1, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun δ _ =>
      abs_sum_indicator_le (periodize_shift_le hf hR hL hβ hy) x)
  · rw [abs_mul, abs_of_pos hD, shift_integral]
    exact mul_le_mul_of_nonneg_left (abs_integral_le hR0.le hf) hD.le

/-- On the clipped set the density field is at most a constant times `√D`. -/
theorem abs_field_clip {C : ℝ} (hC : 0 < C) (hB : 0 < B) (hR0 : 0 < R) (hf : TestBound R B f)
    (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k) (hy : y ∈ centres E β) {D : ℝ} (hD : 0 < D)
    {x : Config L N}
    (hx : ∀ δ ∈ nearCells L E β R y, (countIn (cell L 1 (subCell E β δ)) x : ℝ) ≤ C * D) :
    |field D (shift f y) x| ≤ (B * ((2 * R + 3) ^ 3 * C) + B * (2 * R) ^ 3) * √D := by
  refine (abs_field_le hR0 hf hR hL hβ hy hD x).trans ?_
  have h1 : ∑ δ ∈ nearCells L E β R y, (countIn (cell L 1 (subCell E β δ)) x : ℝ) ≤
      (2 * R + 3) ^ 3 * (C * D) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hx).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_nearCells_le hR0 hR hL hβ hy) (by positivity)
  have h2 : (√D)⁻¹ * D = √D := by
    rw [inv_mul_eq_div, Real.div_sqrt]
  calc _ ≤ (√D)⁻¹ * (B * ((2 * R + 3) ^ 3 * (C * D)) + D * (B * (2 * R) ^ 3)) := by gcongr
    _ = (B * ((2 * R + 3) ^ 3 * C) + B * (2 * R) ^ 3) * ((√D)⁻¹ * D) := by ring
    _ = _ := by rw [h2]

/-- Off the clipped set the square of the density field is bounded by the squares of the large
counts. -/
theorem sq_field_unclip {C : ℝ} (hC : 0 < C) (hB : 0 < B) (hR0 : 0 < R) (hf : TestBound R B f)
    (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k) (hy : y ∈ centres E β) {D : ℝ} (hD : 0 < D)
    {x : Config L N}
    (hx : ∃ δ ∈ nearCells L E β R y, C * D < (countIn (cell L 1 (subCell E β δ)) x : ℝ)) :
    field D (shift f y) x ^ 2 ≤ D⁻¹ * (B * (2 * R + 3) ^ 3 + B * (2 * R) ^ 3 / C) ^ 2 *
      ∑ δ ∈ nearCells L E β R y, (if C * D ≤ (countIn (cell L 1 (subCell E β δ)) x : ℝ) then
        (countIn (cell L 1 (subCell E β δ)) x : ℝ) ^ 2 else 0) := by
  obtain ⟨δ₀, hδ₀, h0⟩ := hx
  obtain ⟨δ₁, hδ₁, h1⟩ := Finset.exists_max_image (nearCells L E β R y)
    (fun δ => (countIn (cell L 1 (subCell E β δ)) x : ℝ)) ⟨δ₀, hδ₀⟩
  set M : ℝ := (countIn (cell L 1 (subCell E β δ₁)) x : ℝ) with hM
  have hM0 : C * D < M := h0.trans_le (h1 δ₀ hδ₀)
  have hM1 : 0 < M := (mul_pos hC hD).trans hM0
  have h2 : ∑ δ ∈ nearCells L E β R y, (countIn (cell L 1 (subCell E β δ)) x : ℝ) ≤
      (2 * R + 3) ^ 3 * M := by
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_nearCells_le hR0 hR hL hβ hy) hM1.le
  have h3 : D ≤ M / C := by rw [le_div_iff₀ hC]; linarith
  have h4 : |field D (shift f y) x| ≤
      (√D)⁻¹ * ((B * (2 * R + 3) ^ 3 + B * (2 * R) ^ 3 / C) * M) := by
    refine (abs_field_le hR0 hf hR hL hβ hy hD x).trans ?_
    calc _ ≤ (√D)⁻¹ * (B * ((2 * R + 3) ^ 3 * M) + M / C * (B * (2 * R) ^ 3)) := by gcongr
      _ = _ := by ring
  have h5 : M ^ 2 ≤ ∑ δ ∈ nearCells L E β R y,
      (if C * D ≤ (countIn (cell L 1 (subCell E β δ)) x : ℝ) then
        (countIn (cell L 1 (subCell E β δ)) x : ℝ) ^ 2 else 0) := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun δ _ => ?_) hδ₁)
    · rw [ite_eq_left hM0.le]
    · split_ifs <;> positivity
  have h6 : (√D)⁻¹ ^ 2 = D⁻¹ := by rw [inv_pow, Real.sq_sqrt hD.le]
  rw [← sq_abs]
  calc _ ≤ ((√D)⁻¹ * ((B * (2 * R + 3) ^ 3 + B * (2 * R) ^ 3 / C) * M)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h4 2
    _ = D⁻¹ * (B * (2 * R + 3) ^ 3 + B * (2 * R) ^ 3 / C) ^ 2 * M ^ 2 := by rw [← h6]; ring
    _ ≤ _ := by gcongr

/-! ### The count tail -/

/-- The constant in the tail estimate. -/
def tailSum : ℝ := ∑' j : ℕ, ((j : ℝ) + 2) ^ 2 * Real.exp (-((j : ℝ) + 1))

theorem summable_tail : Summable fun j : ℕ => ((j : ℝ) + 2) ^ 2 * Real.exp (-((j : ℝ) + 1)) := by
  have h1 := (summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul 2 one_pos)
  refine (h1.mul_right (Real.exp 1)).congr fun j => ?_
  rw [mul_assoc, ← Real.exp_add]
  push_cast
  congr 2
  ring

theorem tailSum_nonneg : 0 ≤ tailSum := tsum_nonneg fun j => by positivity

/-- The second moment of a count above a level `b₀`, from an exponential tail. -/
theorem tail_moment {A : Set (Torus L)} (hA : MeasurableSet A) {Φ : H (L := L) N} {c C b₀ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hb : 0 < b₀) (hcb : 2 ≤ c * b₀)
    (h : ∀ b, b₀ ≤ b → configMean ({x | b ≤ countIn A x}.indicator fun _ => 1) Φ ≤
      ENNReal.ofReal (C * Real.exp (-(c * b)))) :
    ∫⁻ x, ENNReal.ofReal (if b₀ ≤ (countIn A x : ℝ) then (countIn A x : ℝ) ^ 2 else 0) *
        ‖Φ x‖ₑ ^ 2 ∂Measure.pi (fun _ : Fin N => volume) ≤
      ENNReal.ofReal (b₀ ^ 2 * C * Real.exp (-(c * b₀ / 2)) * tailSum) := by
  set S : ℕ → Set (Config L N) := fun j => {x | b₀ * (j + 1) ≤ countIn A x} with hS
  have hSm : ∀ j, MeasurableSet (S j) := fun j =>
    (measurable_countIn hA) (MeasurableSet.of_discrete (s := {n : ℕ | b₀ * (j + 1) ≤ (n : ℝ)}))
  have h1 : ∀ x : Config L N,
      ENNReal.ofReal (if b₀ ≤ (countIn A x : ℝ) then (countIn A x : ℝ) ^ 2 else 0) ≤
      ∑' j : ℕ, ENNReal.ofReal (b₀ ^ 2 * (j + 2) ^ 2) *
        ENNReal.ofReal ((S j).indicator (fun _ => 1) x) := by
    intro x
    split_ifs with hx
    · set n : ℝ := (countIn A x : ℝ) with hn
      have h2 : 1 ≤ n / b₀ := by rwa [le_div_iff₀ hb, one_mul]
      set j : ℕ := ⌊n / b₀⌋₊ - 1 with hj
      have h3 : 1 ≤ ⌊n / b₀⌋₊ := Nat.le_floor (by exact_mod_cast h2)
      have h4 : ((j : ℕ) : ℝ) + 1 = ⌊n / b₀⌋₊ := by
        rw [hj, Nat.cast_sub h3]; simp
      have h5 : ((j : ℕ) : ℝ) + 1 ≤ n / b₀ := by rw [h4]; exact Nat.floor_le (by positivity)
      have h6 : n / b₀ < (j : ℝ) + 2 := by
        have := Nat.lt_floor_add_one (n / b₀)
        rw [← h4] at this
        linarith
      have h7 : x ∈ S j := by
        change b₀ * ((j : ℝ) + 1) ≤ n
        rw [le_div_iff₀ hb] at h5
        linarith
      refine le_trans ?_ (ENNReal.le_tsum j)
      rw [Set.indicator_of_mem h7, ENNReal.ofReal_one, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
      rw [div_lt_iff₀ hb] at h6
      linarith
    · simp
  have h2 : ∀ j : ℕ, configMean ((S j).indicator fun _ => 1) Φ ≤
      ENNReal.ofReal (C * Real.exp (-(c * (b₀ * (j + 1))))) := fun j =>
    h (b₀ * (j + 1)) (le_mul_of_one_le_right hb.le (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  calc _ ≤ ∫⁻ x, ∑' j : ℕ, ENNReal.ofReal (b₀ ^ 2 * (j + 2) ^ 2) *
        (ENNReal.ofReal ((S j).indicator (fun _ => 1) x) * ‖Φ x‖ₑ ^ 2)
          ∂Measure.pi (fun _ : Fin N => volume) := by
        refine lintegral_mono fun x => ?_
        refine (mul_le_mul_left (h1 x) _).trans (le_of_eq ?_)
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun j => mul_assoc _ _ _
    _ = ∑' j : ℕ, ENNReal.ofReal (b₀ ^ 2 * (j + 2) ^ 2) *
          configMean ((S j).indicator fun _ => 1) Φ := by
        rw [lintegral_tsum fun j => ?_]
        · refine tsum_congr fun j => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
        · refine (AEMeasurable.mul ?_ ((Lp.aestronglyMeasurable Φ).enorm.pow_const 2)).const_mul _
          exact (ENNReal.measurable_ofReal.comp
            (measurable_const.indicator (hSm j))).aemeasurable
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (b₀ ^ 2 * C * Real.exp (-(c * b₀ / 2))) *
          ENNReal.ofReal (((j : ℝ) + 2) ^ 2 * Real.exp (-((j : ℝ) + 1))) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        refine (mul_le_mul_right (h2 j) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : Real.exp (-(c * (b₀ * (j + 1)))) ≤
            Real.exp (-(c * b₀ / 2)) * Real.exp (-((j : ℝ) + 1)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
          nlinarith
        calc b₀ ^ 2 * (j + 2) ^ 2 * (C * Real.exp (-(c * (b₀ * (j + 1)))))
            ≤ b₀ ^ 2 * (j + 2) ^ 2 * (C * (Real.exp (-(c * b₀ / 2)) *
                Real.exp (-((j : ℝ) + 1)))) := by gcongr
          _ = _ := by ring
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
          summable_tail, ← ENNReal.ofReal_mul (by positivity)]
        rfl

/-! ### Means and remainders -/

theorem volume_cell_one (hL : L = E * k) {q : Fin 3 → ℕ} (hq : ∀ a, q a < E * k) :
    volume (cell L 1 q) = 1 := by
  have hφ := Cov.measurePreserving_cell (L := L) (side_one hL) hq
  have h1 := congrArg (fun μ : Measure (Torus L) => μ Set.univ) hφ.map_eq
  simp only [Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ] at h1
  rw [cell_one, Nat.cast_one] at h1
  rw [← h1]
  exact volume_unitCube

variable (L) in
/-- The mean of the periodised test over a unit cell. -/
def cellMean (E : ℕ) (β : Fin 3 → ℕ) (g : (Fin 3 → ℝ) → ℝ) (δ : Fin 3 → Fin E) : ℝ :=
  ∫ t in cell L 1 (subCell E β δ), periodize g t

variable (L) in
/-- The remainder of the periodised test on a unit cell. -/
def cellRest (E : ℕ) (β : Fin 3 → ℕ) (g : (Fin 3 → ℝ) → ℝ) (δ : Fin 3 → Fin E) : Torus L → ℝ :=
  (cell L 1 (subCell E β δ)).indicator fun t => periodize g t - cellMean L E β g δ

section Mean

variable (hf : TestBound R B f) (hR : R < √E) (hL : L = E * k) (hβ : ∀ b, β b < k)
  (hy : y ∈ centres E β)

include hf hR hL hβ hy

theorem integrable_test : Integrable (periodize (shift f y) : Torus L → ℝ) :=
  Integrable.of_bound (measurable_periodize (isTest_shift hf.1 y)).aestronglyMeasurable B
    (Eventually.of_forall fun t => periodize_shift_le hf hR hL hβ hy t)

theorem abs_cellMean_le (δ : Fin 3 → Fin E) : |cellMean L E β (shift f y) δ| ≤ B := by
  have hv := volume_cell_one (L := L) hL (subCell_lt hβ δ)
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cell L 1 (subCell E β δ))
    (f := (periodize (shift f y) : Torus L → ℝ)) (C := B) (by rw [hv]; exact ENNReal.one_lt_top)
    fun t _ => periodize_shift_le hf hR hL hβ hy t
  rwa [measureReal_def, hv, ENNReal.toReal_one, mul_one] at h1

theorem sum_cellMean :
    ∑ δ ∈ nearCells L E β R y, cellMean L E β (shift f y) δ = ∫ v, shift f y v := by
  rw [shift_integral, ← integral_periodize_shift hf hR hL hβ hy]
  have h1 := integrable_test (L := L) hf hR hL hβ hy
  calc _ = ∑ δ ∈ nearCells L E β R y,
        ∫ t, (cell L 1 (subCell E β δ)).indicator (periodize (shift f y)) t :=
        Finset.sum_congr rfl fun δ _ => (integral_indicator (measurableSet_cell _ _)).symm
    _ = ∫ t, ∑ δ ∈ nearCells L E β R y,
          (cell L 1 (subCell E β δ)).indicator (periodize (shift f y)) t :=
        (integral_finsetSum _ fun δ _ => h1.indicator (measurableSet_cell _ _)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun t =>
        (test_eq_sum hf hR hL hβ hy t).symm)

/-- The density field as a sum over the cells. -/
theorem field_eq_sum (D : ℝ) (x : Config L N) :
    field D (shift f y) x = (√D)⁻¹ * ∑ δ ∈ nearCells L E β R y,
      (cellMean L E β (shift f y) δ * (countIn (cell L 1 (subCell E β δ)) x - D) +
        ∑ j, cellRest L E β (shift f y) δ (x j)) := by
  rw [field, ← sum_cellMean (L := L) hf hR hL hβ hy]
  congr 1
  rw [Finset.mul_sum]
  have h1 : ∑ j, periodize (shift f y) (x j) = ∑ δ ∈ nearCells L E β R y,
      ∑ j, (cell L 1 (subCell E β δ)).indicator (periodize (shift f y)) (x j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => test_eq_sum hf hR hL hβ hy (x j)
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun δ _ => ?_
  have h2 : ∀ t : Torus L, (cell L 1 (subCell E β δ)).indicator (periodize (shift f y)) t =
      cellMean L E β (shift f y) δ * ((cell L 1 (subCell E β δ)).indicator (fun _ => 1) t : ℕ) +
        cellRest L E β (shift f y) δ t := fun t => by
    rw [cellRest]
    by_cases ht : t ∈ cell L 1 (subCell E β δ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      push_cast; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      simp
  simp_rw [h2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, countIn, Nat.cast_sum]
  ring

theorem measurable_cellRest (δ : Fin 3 → Fin E) : Measurable (cellRest L E β (shift f y) δ) :=
  ((measurable_periodize (isTest_shift hf.1 y)).sub measurable_const).indicator
    (measurableSet_cell _ _)

theorem abs_cellRest_le (δ : Fin 3 → Fin E) (t : Torus L) :
    |cellRest L E β (shift f y) δ t| ≤ 2 * B := by
  have h1 := periodize_shift_le (L := L) hf hR hL hβ hy t
  have h2 := abs_cellMean_le (L := L) hf hR hL hβ hy δ
  rw [cellRest]
  by_cases ht : t ∈ cell L 1 (subCell E β δ)
  · rw [Set.indicator_of_mem ht]
    exact (abs_sub _ _).trans (by linarith)
  · rw [Set.indicator_of_notMem ht, abs_zero]
    linarith [abs_nonneg (periodize (shift f y) t)]

theorem bm_cellRest (δ : Fin 3 → Fin E) :
    BM fun t : Torus L => (cellRest L E β (shift f y) δ t : ℂ) :=
  ⟨Complex.measurable_ofReal.comp (measurable_cellRest hf hR hL hβ hy δ), 2 * B, fun t => by
    rw [Complex.norm_real]; exact abs_cellRest_le hf hR hL hβ hy δ t⟩

/-- The remainder has mean zero in the constant mode of its cell. -/
theorem cellRest_mean (δ : Fin 3 → Fin E) :
    ⟪mode (L := L) 1 (subCell E β δ) 0,
      mulOp _ (bm_cellRest hf hR hL hβ hy δ) (mode 1 (subCell E β δ) 0)⟫_ℂ = 0 := by
  have hv := volume_cell_one (L := L) hL (subCell_lt hβ δ)
  rw [L2.inner_def]
  have h1 : ∫ t, ⟪mode (L := L) 1 (subCell E β δ) 0 t,
      mulOp _ (bm_cellRest hf hR hL hβ hy δ) (mode (L := L) 1 (subCell E β δ) 0) t⟫_ℂ =
      ∫ t : Torus L, (cellRest L E β (shift f y) δ t : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [mulOp_coe (bm_cellRest hf hR hL hβ hy δ) (mode (L := L) 1 (subCell E β δ) 0),
      mode_zero_coe (L := L) 1 (subCell E β δ)] with t h2 h3
    rw [h2, RCLike.inner_apply]
    by_cases ht : t ∈ cell L 1 (subCell E β δ)
    · rw [← cell_one] at ht
      rw [h3 ht]
      simp [modeVal]
    · rw [cellRest, Set.indicator_of_notMem ht]
      simp
  rw [h1, integral_complex_ofReal, cellRest, integral_indicator (measurableSet_cell _ _),
    integral_sub (integrable_test hf hR hL hβ hy).integrableOn
      (integrableOn_const (by rw [hv]; exact ENNReal.one_ne_top)), setIntegral_const,
    measureReal_def, hv, ENNReal.toReal_one, one_smul, cellMean, sub_self, Complex.ofReal_zero]

end Mean

end LandauDrag.CellAux
