-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.LimitTools

@[expose] public section

/-!
# Rules for strong limits, in the Hilbert space

Strong convergence along the gas limit to a vector of Fock space: sums, multiples, norms, inner
products, approximation, and Weyl operators.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.StrongProof

open StaticProof CurrentProof

variable {I : Interaction} {a : ℝ}

/-- Strong convergence to a vector of the Hilbert space. -/
def SL (I : Interaction) (a : ℝ) (F : ∀ x : GasPoint, H (L := x.K) x.N) (g : FockSpace) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ), (∀ j, IsTest (w j)) ∧
    ‖g - sumVec c w‖ < ε ∧ ∀ᶠ x in posLimit I a, ‖F x - weylSum x.D c w x.Ω‖ < ε

theorem fockNormSq_lt_iff (g h : FockSpace) {ε : ℝ} (hε : 0 < ε) :
    fockNormSq ((g : FockFamily) - (h : FockFamily)) < ENNReal.ofReal (ε ^ 2) ↔ ‖g - h‖ < ε := by
  rw [← lp.coeFn_sub, fockNormSq_coe, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero

theorem strongLim_iff {F : ∀ x : GasPoint, H (L := x.K) x.N} {g : FockSpace} :
    StrongLim I a F (g : FockFamily) ↔ SL I a F g := by
  refine forall₂_congr fun ε hε => exists_congr fun n => exists_congr fun c => exists_congr fun w =>
    and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [← sumVec_coe]
  exact fockNormSq_lt_iff g (sumVec c w) hε

theorem exists_vec {G : FockFamily} (h : fockNormSq G ≠ ⊤) : ∃ g : FockSpace, (g : FockFamily) = G :=
  ⟨⟨G, (memℓp_iff G).2 ((fockNormSq_ne_top_iff G).1 h)⟩, rfl⟩

theorem vec_of_strongLim {F : ∀ x : GasPoint, H (L := x.K) x.N} {G : FockFamily}
    (h : StrongLim I a F G) : ∃ g : FockSpace, (g : FockFamily) = G ∧ SL I a F g := by
  obtain ⟨n, c, w, -, h1, -⟩ := h 1 one_pos
  obtain ⟨g, hg⟩ := exists_vec (h1.trans ENNReal.ofReal_lt_top).ne
  refine ⟨g + sumVec c w, ?_, ?_⟩
  · rw [lp.coeFn_add, hg, sumVec_coe, sub_add_cancel]
  · rw [← strongLim_iff, lp.coeFn_add, hg, sumVec_coe, sub_add_cancel]
    exact h

section Rules

variable {F F' : ∀ x : GasPoint, H (L := x.K) x.N} {g g' : FockSpace}

theorem SL.congr (h : SL I a F g) (hF : ∀ᶠ x in posLimit I a, F x = F' x) : SL I a F' g :=
  fun ε hε => by
    obtain ⟨n, c, w, hw, h1, h2⟩ := h ε hε
    exact ⟨n, c, w, hw, h1, by filter_upwards [h2, hF] with x a1 a2; rwa [← a2]⟩

theorem SL.of_approx (h : ∀ ε > 0, ∃ (F' : ∀ x : GasPoint, H (L := x.K) x.N) (g' : FockSpace),
    SL I a F' g' ∧ ‖g - g'‖ < ε ∧ ∀ᶠ x in posLimit I a, ‖F x - F' x‖ < ε) : SL I a F g :=
  fun ε hε => by
    obtain ⟨F', g', hF', h1, h2⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨n, c, w, hw, h3, h4⟩ := hF' (ε / 2) (half_pos hε)
    refine ⟨n, c, w, hw, ?_, ?_⟩
    · calc ‖g - sumVec c w‖ = ‖(g - g') + (g' - sumVec c w)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ < ε := by linarith
    · filter_upwards [h2, h4] with x a1 a2
      calc ‖F x - weylSum x.D c w x.Ω‖ = ‖(F x - F' x) + (F' x - weylSum x.D c w x.Ω)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ < ε := by linarith

theorem sl_sum {n : ℕ} (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) :
    SL I a (fun x => weylSum x.D c w x.Ω) (sumVec c w) := fun ε hε =>
  ⟨n, c, w, hw, by simpa using hε, Eventually.of_forall fun x => by simpa using hε⟩

theorem SL.add (h : SL I a F g) (h' : SL I a F' g') : SL I a (fun x => F x + F' x) (g + g') :=
  fun ε hε => by
    obtain ⟨n, c, w, hw, h1, h2⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨m, c', w', hw', h3, h4⟩ := h' (ε / 2) (half_pos hε)
    refine ⟨n + m, Fin.append c c', Fin.append w w', isTest_append hw hw', ?_, ?_⟩
    · rw [sumVec_add, add_sub_add_comm]
      exact (norm_add_le _ _).trans_lt (by linarith)
    · filter_upwards [h2, h4] with x a1 a2
      rw [weylSum_add, add_sub_add_comm]
      exact (norm_add_le _ _).trans_lt (by linarith)

theorem SL.smul (r : ℂ) (h : SL I a F g) : SL I a (fun x => r • F x) (r • g) := fun ε hε => by
  obtain ⟨n, c, w, hw, h1, h2⟩ := h (ε / (‖r‖ + 1)) (by positivity)
  have key : ∀ t : ℝ, 0 ≤ t → t < ε / (‖r‖ + 1) → ‖r‖ * t < ε := fun t ht h => by
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith [norm_nonneg r]
  refine ⟨n, r • c, w, hw, ?_, ?_⟩
  · rw [sumVec_smul, ← smul_sub, norm_smul]
    exact key _ (norm_nonneg _) h1
  · filter_upwards [h2] with x a1
    rw [weylSum_smul, ← smul_sub, norm_smul]
    exact key _ (norm_nonneg _) a1

theorem SL.sub (h : SL I a F g) (h' : SL I a F' g') : SL I a (fun x => F x - F' x) (g - g') := by
  have h1 := h.add (h'.smul (-1))
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using h1

theorem SL.finsum {ι : Type*} (s : Finset ι) {F : ι → ∀ x : GasPoint, H (L := x.K) x.N}
    {g : ι → FockSpace} (h : ∀ i ∈ s, SL I a (F i) (g i)) :
    SL I a (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine fun ε hε => ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_, Eventually.of_forall fun x => ?_⟩
    · simpa [sumVec] using hε
    · simpa [weylSum] using hε
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem SL.norm_lim (hs : StaticLaw I a) (h : SL I a F g) :
    Tendsto (fun x => ‖F x‖) (posLimit I a) (𝓝 ‖g‖) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, c, w, hw, h1, h2⟩ := h (ε / 3) (by positivity)
  have h3 := (Metric.tendsto_nhds.1 ((sum_norm_limit hs c hw).mono_left (posLimit_le I a))) (ε / 3)
    (by positivity)
  filter_upwards [h2, h3] with x a1 a2
  rw [Real.dist_eq] at a2 ⊢
  have b1 := (abs_norm_sub_norm_le (F x) (weylSum x.D c w x.Ω)).trans_lt a1
  have b2 := (abs_norm_sub_norm_le g (sumVec c w)).trans_lt h1
  rw [abs_lt] at a2 b1 b2 ⊢
  constructor <;> linarith [a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]

theorem SL.inner_lim (hs : StaticLaw I a) (h : SL I a F g) (h' : SL I a F' g') :
    Tendsto (fun x => ⟪F x, F' x⟫_ℂ) (posLimit I a) (𝓝 ⟪g, g'⟫_ℂ) := by
  have e : ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (u v : G), ⟪u, v⟫_ℂ =
      (((‖u + v‖ : ℝ) : ℂ) ^ 2 - ((‖u - v‖ : ℝ) : ℂ) ^ 2 +
        (((‖u - Complex.I • v‖ : ℝ) : ℂ) ^ 2 - ((‖u + Complex.I • v‖ : ℝ) : ℂ) ^ 2) * Complex.I) / 4 :=
    fun u v => inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) u v
  rw [e g g']
  simp_rw [e]
  have t : ∀ {F : ∀ x : GasPoint, H (L := x.K) x.N} {g : FockSpace}, SL I a F g →
      Tendsto (fun x => ((‖F x‖ : ℝ) : ℂ) ^ 2) (posLimit I a) (𝓝 (((‖g‖ : ℝ) : ℂ) ^ 2)) := fun h =>
    ((Complex.continuous_ofReal.tendsto _).comp (h.norm_lim hs)).pow 2
  exact (((t (h.add h')).sub (t (h.sub h'))).add (((t (h.sub (h'.smul Complex.I))).sub
    (t (h.add (h'.smul Complex.I)))).mul_const Complex.I)).div_const 4

end Rules

/-! ### Weyl operators -/

theorem field_add {L : ℝ} [Fact (0 < L)] {N : ℕ} (D : ℝ) {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    (hg : IsTest g) (y : Config L N) : field D (f + g) y = field D f y + field D g y := by
  have h2 : ∀ v : Torus L, periodize (f + g) v = periodize f v + periodize g v := fun v =>
    (summable_periodize hf v).tsum_add (summable_periodize hg v)
  simp only [field, h2, Finset.sum_add_distrib, Pi.add_apply]
  rw [integral_add (hf.1.continuous.integrable_of_hasCompactSupport hf.2)
    (hg.1.continuous.integrable_of_hasCompactSupport hg.2)]
  ring

theorem isTest_add {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) : IsTest (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem weyl_weyl {L : ℝ} [Fact (0 < L)] {N : ℕ} (D : ℝ) {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    (hg : IsTest g) (Φ : H (L := L) N) : weyl D f (weyl D g Φ) = weyl D (f + g) Φ := by
  ext1
  filter_upwards [weyl_coe D hf (weyl D g Φ), weyl_coe D hg Φ, weyl_coe D (isTest_add hf hg) Φ]
    with y a1 a2 a3
  rw [a1, a2, a3, field_add D hf hg, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem weyl_weylSum {L : ℝ} [Fact (0 < L)] {N : ℕ} (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    {n : ℕ} (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j))
    (Φ : H (L := L) N) : weyl D f (weylSum D c w Φ) = weylSum D c (fun j => f + w j) Φ := by
  have h : weyl D f (weylSum D c w Φ) = Evo.mulL (Evo.weylC D hf) (weylSum D c w Φ) := rfl
  rw [h, weylSum, map_sum, weylSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  exact congrArg (c j • ·) (weyl_weyl D hf (hw j) Φ)

theorem oneParticle_add {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) :
    oneParticle (f + g) = oneParticle f + oneParticle g := by
  have h := (FreeFourier.oneParticle_combination hf hg 1).2
  rw [Complex.ofReal_one, one_smul] at h
  rw [← h]
  congr 1
  funext x
  simp

/-- Equal Gram matrices give equal norms. -/
theorem norm_of_gram {ι G G' : Type*} [Fintype ι] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] (c : ι → ℂ) {v : ι → G} {v' : ι → G'}
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪v' i, v' j⟫_ℂ) : ‖∑ i, c i • v i‖ = ‖∑ i, c i • v' i‖ := by
  have h1 : ((‖∑ i, c i • v i‖ ^ 2 : ℝ) : ℂ) = ((‖∑ i, c i • v' i‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_norm_sq, ofReal_norm_sq]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h1)

/-- The vector `W_G(u) |z⟩`. -/
def shiftVec (u z : Lp ℂ 2 dbar) : FockSpace :=
  Complex.exp ((⟪u, z⟫_ℂ).re * Complex.I) • fvec (z + Complex.I • u)

theorem inner_shiftVec (u z w : Lp ℂ 2 dbar) :
    ⟪shiftVec u z, shiftVec u w⟫_ℂ = ⟪fvec z, fvec w⟫_ℂ := by
  have h1 : ⟪z, u⟫_ℂ = conj ⟪u, z⟫_ℂ := (inner_conj_symm z u).symm
  rw [shiftVec, shiftVec, inner_smul_left, inner_smul_right, inner_fvec, inner_fvec, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [FreeCoherent.norm_shift, FreeCoherent.norm_shift, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, h1,
    ← ofReal_norm_sq u, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have e2 := Complex.re_add_im ⟪u, w⟫_ℂ
  have e3 : ∀ p : ℂ, conj p = p.re - p.im * Complex.I := fun p => Complex.ext (by simp) (by simp)
  rw [e3]
  push_cast
  linear_combination (-((⟪u, z⟫_ℂ).im : ℂ) - ((⟪u, w⟫_ℂ).im : ℂ) - (‖u‖ : ℂ) ^ 2) * Complex.I_mul_I +
    Complex.I * e2

theorem re_inner_test {f w : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hw : IsTest w) :
    (⟪oneParticle f, Complex.I • oneParticle w⟫_ℂ).re = 0 := by
  rw [inner_smul_right, Complex.I_mul_re, inner_oneParticle_real hf hw, neg_zero]

theorem shiftVec_test {f w : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hw : IsTest w) :
    shiftVec (oneParticle f) (Complex.I • oneParticle w) =
      fvec (Complex.I • oneParticle (f + w)) := by
  rw [shiftVec, re_inner_test hf hw, oneParticle_add hf hw, smul_add, add_comm]
  simp

theorem sumVec_shift {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) :
    sumVec c (fun j => f + w j) =
      ∑ j, c j • shiftVec (oneParticle f) (Complex.I • oneParticle (w j)) := by
  rw [sumVec]
  exact Finset.sum_congr rfl fun j _ => by rw [shiftVec_test hf (hw j)]

/-- Weyl operators keep strong limits towards multiples of coherent states. -/
theorem SL.weyl {F : ∀ x : GasPoint, H (L := x.K) x.N} {z : Lp ℂ 2 dbar} {r : ℂ}
    (h : SL I a F (r • fvec z)) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    SL I a (fun x => LandauDrag.weyl x.D f (F x)) (r • shiftVec (oneParticle f) z) := fun ε hε => by
  obtain ⟨n, c, w, hw, h1, h2⟩ := h ε hε
  refine ⟨n, c, fun j => f + w j, fun j => isTest_add hf (hw j), ?_, ?_⟩
  · refine lt_of_eq_of_lt ?_ h1
    have key := norm_of_gram (ι := Unit ⊕ Fin n) (Sum.elim (fun _ => r) fun j => -c j)
      (v := Sum.elim (fun _ => shiftVec (oneParticle f) z)
        fun j => shiftVec (oneParticle f) (Complex.I • oneParticle (w j)))
      (v' := Sum.elim (fun _ => fvec z) fun j => fvec (Complex.I • oneParticle (w j)))
      (by rintro (i | i) (j | j) <;> exact inner_shiftVec _ _ _)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib,
      Finset.univ_unique, Finset.sum_singleton, ← sub_eq_add_neg] at key
    rw [sumVec_shift hf c hw, sumVec]
    exact key
  · filter_upwards [h2] with x a1
    rwa [← weyl_weylSum x.D hf c hw, ← weyl_sub x.D hf, norm_weyl x.D hf]

end LandauDrag.StrongProof
