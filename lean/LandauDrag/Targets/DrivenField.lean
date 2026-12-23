-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Strong
public import LandauDrag.Targets.DrivenAmp

@[expose] public section

/-!
# The density field on resolvent vectors

Display (5.2) of the paper. The resolvent of a Weyl sum is a bounded multiple of the ground vector.
So the field on it is close to a difference quotient of Weyl operators, uniformly along the gas
limit. The limit is identified against exponential vectors.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DrivenProof

open StaticProof CurrentProof StrongProof

/-! ### Fixed volume -/

section Fixed

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-- On a bounded multiple of `Ω` the field and a Weyl sum differ at most by the bound times their
difference on `Ω`. -/
theorem field_multiple (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) {Φ R : H (L := L) N}
    {G : Config L N → ℂ} {C : ℝ} (hG : ∀ y, ‖G y‖ ≤ C)
    (hR : (R : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume] fun y => G y * Φ y) :
    ‖fieldOp D f R - weylSum D c w R‖ ≤ C * ‖fieldOp D f Φ - weylSum D c w Φ‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (fieldOp D f R) (weylSum D c w R),
    Lp.coeFn_sub (fieldOp D f Φ) (weylSum D c w Φ), fieldOp_coe D hf R, fieldOp_coe D hf Φ,
    (weylSum_multiple D c hw R).2, (weylSum_multiple D c hw Φ).2, hR] with y a1 a2 a3 a4 a5 a6 a7
  rw [a1, a2, Pi.sub_apply, Pi.sub_apply, a3, a4, a5, a6, a7]
  set W := ∑ j, c j * Complex.exp (field D (w j) y * Complex.I)
  have e : (field D f y : ℂ) * (G y * Φ y) - W * (G y * Φ y) =
      G y * ((field D f y : ℂ) * Φ y - W * Φ y) := by ring
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_right (hG y) (norm_nonneg _)

/-- The field against a multiple of `Ω` alone. -/
theorem field_multiple' (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {Φ R : H (L := L) N}
    {G : Config L N → ℂ} {C : ℝ} (hG : ∀ y, ‖G y‖ ≤ C)
    (hR : (R : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume] fun y => G y * Φ y) :
    ‖fieldOp D f R‖ ≤ C * ‖fieldOp D f Φ‖ := by
  have h := field_multiple D hf (n := 0) Fin.elim0 (w := Fin.elim0) (fun j => j.elim0) hG hR
  simpa [weylSum] using h

theorem inner_fieldOp (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Φ Ψ : H (L := L) N) :
    ⟪fieldOp D f Φ, Ψ⟫_ℂ = ⟪Φ, fieldOp D f Ψ⟫_ℂ := by
  rw [Evo.fieldOp_eq D hf, Evo.fieldOp_eq D hf]
  exact Evo.inner_mulL (Evo.conj_fieldC D hf) Φ Ψ

theorem field_weyl_comm (D : ℝ) {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g)
    (Φ : H (L := L) N) : fieldOp D f (weyl D g Φ) = weyl D g (fieldOp D f Φ) := by
  ext1
  filter_upwards [fieldOp_coe D hf (weyl D g Φ), weyl_coe D hg Φ, weyl_coe D hg (fieldOp D f Φ),
    fieldOp_coe D hf Φ] with y a1 a2 a3 a4
  rw [a1, a2, a3, a4]
  ring

theorem weylSum_vec_sub (D : ℝ) {n : ℕ} (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ}
    (hw : ∀ j, IsTest (w j)) (Φ Ψ : H (L := L) N) :
    weylSum D c w Φ - weylSum D c w Ψ = weylSum D c w (Φ - Ψ) := by
  rw [weylSum, weylSum, weylSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [weyl_sub D (hw j), smul_sub]

theorem norm_weylSum_le (D : ℝ) {n : ℕ} (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ}
    (hw : ∀ j, IsTest (w j)) (Φ : H (L := L) N) : ‖weylSum D c w Φ‖ ≤ (∑ j, ‖c j‖) * ‖Φ‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(weylSum_multiple D c hw Φ).2] with y hy
  rw [hy, norm_mul]
  exact mul_le_mul_of_nonneg_right ((weylSum_multiple D c hw Φ).1 y) (norm_nonneg _)

end Fixed

/-! ### Rules for strong limits -/

variable {I : Interaction} {a : ℝ}

theorem sl_weyl {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    SL I a (fun x => weyl x.D f x.Ω) (fvec (Complex.I • oneParticle f)) := by
  have h := sl_sum (I := I) (a := a) (fun _ : Fin 1 => (1 : ℂ)) (w := fun _ => f) fun _ => hf
  simpa [weylSum, sumVec] using h

theorem sl_isBosonic {F : ∀ x : GasPoint, H (L := x.K) x.N} {g : FockSpace} (h : SL I a F g)
    (m : ℕ) : IsBosonic dbar (g m) := (strongLim_iff.2 h).isFock.1 m

/-- A finite Weyl sum applied to a strongly convergent family is close to strongly convergent
families. -/
theorem sl_weylSum_near {F : ∀ x : GasPoint, H (L := x.K) x.N} {g : FockSpace} (h : SL I a F g)
    {n : ℕ} (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ (F' : ∀ x : GasPoint, H (L := x.K) x.N) (g' : FockSpace), SL I a F' g' ∧
      ∀ᶠ x in posLimit I a, ‖weylSum x.D c w (F x) - F' x‖ < ε := by
  set A : ℝ := ∑ j, ‖c j‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨m, d, p, hp, -, h2⟩ := h (ε / (A + 1)) (by positivity)
  refine ⟨fun x => weylSum x.D c w (weylSum x.D d p x.Ω),
    ∑ j, c j • sumVec d fun i => w j + p i, ?_, ?_⟩
  · refine (SL.finsum Finset.univ (F := fun j x => c j • weylSum x.D d (fun i => w j + p i) x.Ω)
      fun j _ => (sl_sum d fun i => isTest_add (hw j) (hp i)).smul (c j)).congr
        (Eventually.of_forall fun x => ?_)
    rw [weylSum]
    exact Finset.sum_congr rfl fun j _ => by rw [weyl_weylSum x.D (hw j) d hp]
  · filter_upwards [h2] with x hx
    rw [weylSum_vec_sub x.D c hw]
    refine (norm_weylSum_le x.D c hw _).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at hx
    nlinarith [norm_nonneg (F x - weylSum x.D d p x.Ω)]

/-- A family that is close to strongly convergent families converges strongly. -/
theorem exists_sl [NeBot (posLimit I a)] (hs : StaticLaw I a)
    {F : ∀ x : GasPoint, H (L := x.K) x.N}
    (h : ∀ ε > 0, ∃ (F' : ∀ x : GasPoint, H (L := x.K) x.N) (g' : FockSpace), SL I a F' g' ∧
      ∀ᶠ x in posLimit I a, ‖F x - F' x‖ < ε) : ∃ g, SL I a F g := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose F' g' hF' hn using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (hpos n)
  have hdist : ∀ n m : ℕ, n ≤ m → dist (g' n) (g' m) ≤ 2 * (1 / ((n : ℝ) + 1)) := fun n m hnm => by
    rw [dist_eq_norm]
    refine le_of_tendsto (((hF' n).sub (hF' m)).norm_lim hs) ?_
    filter_upwards [hn n, hn m] with x h1 h2
    have h3 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      gcongr
    calc ‖F' n x - F' m x‖ = ‖(F x - F' m x) - (F x - F' n x)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hlim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ hdist hlim)
  refine ⟨g, SL.of_approx fun ε hε => ?_⟩
  have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
  obtain ⟨n, hn1, hn2⟩ := (h1.and (Metric.tendsto_nhds.1 hg ε hε)).exists
  refine ⟨F' n, g' n, hF' n, ?_, ?_⟩
  · rwa [← dist_eq_norm, dist_comm]
  · filter_upwards [hn n] with x hx using hx.trans hn1

/-- The field on an exponential vector, seen from the vacuum. -/
theorem field_shift_norm {f w₀ : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hw₀ : IsTest w₀) {n : ℕ}
    (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) :
    ‖(dvec (Complex.I • oneParticle w₀) (oneParticle f) +
        ⟪oneParticle f, Complex.I • oneParticle w₀⟫_ℂ • fvec (Complex.I • oneParticle w₀)) -
      sumVec c (fun j => w₀ + w j)‖ = ‖xvec (oneParticle f) - sumVec c w‖ := by
  set u := oneParticle w₀ with hu
  set v := oneParticle f with hv
  set b : ℂ := ⟪u, v⟫_ℂ with hb
  have hbr : conj b = b := FreeFourier.conj_inner_oneParticle hw₀ hf
  have hvu : ⟪v, u⟫_ℂ = b := by rw [← inner_conj_symm, hbr]
  have hvIu : ⟪v, Complex.I • u⟫_ℂ = Complex.I * b := by rw [inner_smul_right, hvu]
  rw [hvIu]
  set v0 : FockSpace := dvec (Complex.I • u) v + (Complex.I * b) • fvec (Complex.I • u) with hv0
  have hself : ⟪fvec (Complex.I • u), fvec (Complex.I • u)⟫_ℂ = 1 := by
    rw [← ofReal_norm_sq, norm_fvec, Complex.ofReal_one]
  have g1 : ⟪v0, v0⟫_ℂ = ⟪xvec v, xvec v⟫_ℂ := by
    have h1 : ⟪fvec (Complex.I • u), dvec (Complex.I • u) v⟫_ℂ = -Complex.I * b := by
      rw [inner_fvec_dvec, hself, mul_one, inner_smul_left, Complex.conj_I]
    have h2 : ⟪dvec (Complex.I • u) v, fvec (Complex.I • u)⟫_ℂ = Complex.I * b := by
      rw [← inner_conj_symm, h1, map_mul, map_neg, Complex.conj_I, hbr, neg_neg]
    rw [hv0, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, h1, h2, hself, inner_dvec_self, inner_smul_left,
      inner_smul_right, hvu, inner_xvec, map_mul, Complex.conj_I, hbr, ← hb]
    ring
  have g2 : ∀ j, ⟪shiftVec u (Complex.I • oneParticle (w j)), v0⟫_ℂ =
      ⟪fvec (Complex.I • oneParticle (w j)), xvec v⟫_ℂ := fun j => by
    set p := Complex.I • oneParticle (w j) with hp
    have h1 : shiftVec u p = fvec (p + Complex.I • u) := by
      rw [shiftVec, hp, hu, re_inner_test hw₀ (hw j)]; simp
    have h2 : ⟪fvec (p + Complex.I • u), fvec (Complex.I • u)⟫_ℂ =
        ((Real.exp (-(‖p‖ ^ 2 / 2)) : ℝ) : ℂ) := by
      have h3 : shiftVec u 0 = fvec (Complex.I • u) := by
        rw [shiftVec, inner_zero_right, zero_add]; simp
      rw [← h1, ← h3, inner_shiftVec, inner_fvec, inner_zero_right, norm_zero, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have h4 : ⟪Complex.I • u, v⟫_ℂ = -Complex.I * b := by
      rw [inner_smul_left, Complex.conj_I]
    rw [h1, hv0, inner_add_right, inner_smul_right, inner_fvec_dvec, h2, inner_fvec_xvec,
      inner_add_left, h4]
    ring
  have key := norm_of_gram (ι := Unit ⊕ Fin n) (Sum.elim (fun _ => 1) fun j => -c j)
    (v := Sum.elim (fun _ => v0) fun j => shiftVec u (Complex.I • oneParticle (w j)))
    (v' := Sum.elim (fun _ => xvec v) fun j => fvec (Complex.I • oneParticle (w j)))
    (by
      rintro (i | i) (j | j)
      · exact g1
      · change ⟪v0, shiftVec u (Complex.I • oneParticle (w j))⟫_ℂ =
          ⟪xvec v, fvec (Complex.I • oneParticle (w j))⟫_ℂ
        rw [← inner_conj_symm, g2, inner_conj_symm]
      · exact g2 i
      · exact inner_shiftVec _ _ _)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib,
    Finset.univ_unique, Finset.sum_singleton, ← sub_eq_add_neg, one_smul] at key
  rw [sumVec_shift hw₀ c hw, sumVec]
  exact key

/-- The field on a Weyl vector converges strongly. -/
theorem sl_field_weyl (hs : StaticLaw I a) {f w₀ : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    (hw₀ : IsTest w₀) : SL I a (fun x => fieldOp x.D f (weyl x.D w₀ x.Ω))
      (dvec (Complex.I • oneParticle w₀) (oneParticle f) +
        ⟪oneParticle f, Complex.I • oneParticle w₀⟫_ℂ • fvec (Complex.I • oneParticle w₀)) :=
  fun ε hε => by
    obtain ⟨t, h1, h2⟩ := field_near_sum hs hf hε
    refine ⟨2, quotC t, fun j => w₀ + quotW f t j, fun j => isTest_add hw₀ (isTest_quotW hf t j),
      ?_, ?_⟩
    · rw [field_shift_norm hf hw₀ (quotC t) (isTest_quotW hf t), norm_sub_rev]
      exact h1
    · filter_upwards [h2.filter_mono (posLimit_le I a)] with x hx
      rwa [field_weyl_comm x.D hf hw₀, ← weyl_weylSum x.D hw₀ (quotC t) (isTest_quotW hf t),
        ← weyl_sub x.D hw₀, norm_weyl x.D hw₀]

/-! ### The resolvent vectors -/

/-- The resolvent of a Weyl sum is a bounded multiple of the ground vector. -/
theorem eventually_multiple (hI : IsGas a I) (hg : GroundLaw I a) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) :
    ∀ᶠ x in posLimit I a, ∃ G : Config x.K x.N → ℂ, (∀ y, ‖G y‖ ≤ ∑ j, ‖c j‖) ∧
      (funcH x.J (resFun 1) (weylSum x.D c w x.Ω) : Config x.K x.N → ℂ)
        =ᵐ[Measure.pi fun _ : Fin x.N => volume] fun y => G y * x.Ω y := by
  filter_upwards [(eventually_regular hI).filter_mono (posLimit_le I a),
    Filter.Eventually.filter_mono (posLimit_le I a) hg, eventually_positive I a] with x hreg hmod hpos
  obtain ⟨hQb, hQF⟩ := weylSum_multiple x.D c hw x.Ω
  obtain ⟨G, -, hGb, hGF⟩ := resolvent_sup hreg hmod.1 hpos one_pos hQb
    (weylSum_mem (I := x.J) x.D c hw (ground_mem_physSpace hpos.1)) hQF
  exact ⟨G, fun y => by simpa using hGb y, hGF⟩

theorem exists_root {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) : ∃ v, IsRoot (oneParticle f) v := by
  obtain ⟨-, u, -, v, -, hu, -, -, -, -, hv, -⟩ := exists_curves (Drag.isDrive_const hf) le_rfl
  refine ⟨v 0, ?_⟩
  rw [← hu 0 ⟨le_rfl, le_rfl⟩]
  exact hv 0

/-- **Display (5.2).** The field on the resolvent of a Weyl sum converges strongly to the free field
on the resolvent of the limiting sum. -/
theorem sl_field_resolvent (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a)
    (hc : CurrentLaw I a) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) {y : FockSpace}
    (hy : (y : FockFamily) = freeField (oneParticle f) (fop (resFun 1) (sumVec c w) : FockSpace)) :
    SL I a (fun x => fieldOp x.D f (funcH x.J (resFun 1) (weylSum x.D c w x.Ω))) y := by
  obtain ⟨v, hv⟩ := exists_root hf
  obtain ⟨y', hy', -, hyb, hyi⟩ := exists_field hv (isBosonic_sumVec c w)
  obtain rfl : y' = y := lp.ext (hy'.trans hy.symm)
  by_cases hbot : posLimit I a = ⊥
  · intro ε hε
    obtain ⟨m, d, p, hp, h1⟩ := weyl_approx hyb hε
    exact ⟨m, d, p, hp, h1, by rw [hbot]; exact eventually_bot⟩
  have : NeBot (posLimit I a) := ⟨hbot⟩
  have hR := resolvent_strong hI hg hs hc one_pos c hw
  set A : ℝ := ∑ j, ‖c j‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨g, hgl⟩ := exists_sl (F := fun x => fieldOp x.D f (funcH x.J (resFun 1)
    (weylSum x.D c w x.Ω))) hs fun ε hε => by
      obtain ⟨t, -, h2⟩ := field_near_sum hs hf (ε := ε / (2 * (A + 1))) (by positivity)
      obtain ⟨F', g', h3, h4⟩ := sl_weylSum_near hR (quotC t) (isTest_quotW hf t) (half_pos hε)
      refine ⟨F', g', h3, ?_⟩
      filter_upwards [h2.filter_mono (posLimit_le I a), h4, eventually_multiple hI hg c hw]
        with x a1 a2 ⟨G, hG, hGR⟩
      have a3 := field_multiple x.D hf (quotC t) (isTest_quotW hf t) hG hGR
      have a4 : A * ‖fieldOp x.D f x.Ω - weylSum x.D (quotC t) (quotW f t) x.Ω‖ < ε / 2 := by
        rw [lt_div_iff₀ (by positivity)] at a1
        nlinarith [norm_nonneg (fieldOp x.D f x.Ω - weylSum x.D (quotC t) (quotW f t) x.Ω)]
      rw [← sub_add_sub_cancel _ (weylSum x.D (quotC t) (quotW f t)
        (funcH x.J (resFun 1) (weylSum x.D c w x.Ω)))]
      exact (norm_add_le _ _).trans_lt (by linarith)
  have hgy : g = y' := by
    refine eq_of_inner (sl_isBosonic hgl) hyb fun w₀ hw₀ => ?_
    rw [hyi]
    refine tendsto_nhds_unique ((sl_weyl hw₀).inner_lim hs hgl) ?_
    refine ((sl_field_weyl hs hf hw₀).inner_lim hs hR).congr fun x => ?_
    exact inner_fieldOp x.D hf _ _
  rwa [← hgy]

end LandauDrag.DrivenProof
