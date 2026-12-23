-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Drift
public import LandauDrag.Targets.LimitTools

@[expose] public section

/-!
# Proposition 3.2

The current identity, the drift limit and the saturation lemma put together.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

namespace CurrentProof

open StaticProof

/-! ### Auxiliary facts -/

/-- A smooth weight exists. -/
theorem exists_weight : ∃ χ, IsWeight χ := by
  let b : ContDiffBump (0 : Fin 3 → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩, b.nonneg_normed,
    b.integral_normed⟩

theorem gradSq_nonneg (f : (Fin 3 → ℝ) → ℝ) : 0 ≤ gradSq f :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end CurrentProof

open CurrentProof StaticProof

/-- Multiplication by `W(-f)` keeps the bound `C` of the test, and its energy stays bounded. -/
theorem boundedTest_weyl {I : Interaction} {a : ℝ} (hI : IsGas a I) (hs : StaticLaw I a)
    {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {C : ℝ} (hC : 0 < C) :
    ∃ C' ≥ C, ∀ᶠ x in posLimit I a, ∀ g, IsBoundedTest x C g →
      ∃ g', IsBoundedTest x C' g' ∧ g' .value = weyl x.D (-f) (g .value) ∧
        IsBoundedMultiple x C (g' .value) := by
  have hf' := isTest_neg hf
  have hb := gradSq_nonneg (-f)
  have hle : C ≤ 2 * C + 2 * C ^ 2 * (gradSq (-f) + 1) := by nlinarith [sq_nonneg C]
  refine ⟨2 * C + 2 * C ^ 2 * (gradSq (-f) + 1), hle, ?_⟩
  filter_upwards [(eventually_regular hI).filter_mono (posLimit_le I a),
    (gradient_count hI hs hf' one_pos).filter_mono (posLimit_le I a),
    (density_limit I a 0).filter_mono (posLimit_le I a), eventually_positive I a]
    with x hreg hcount hD hpos
  rintro g ⟨hg, ⟨F, hF, hgF⟩, hE⟩
  obtain ⟨v, hv, hvf, -⟩ := weyl_formDomain hreg x.D hf' hg
  have hen := weyl_energy hreg hD.1 hf' hpos hg hv hvf hF hgF
  have hF' : ∀ y, ‖Complex.exp (field x.D (-f) y * Complex.I) * F y‖ ≤ C := fun y => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hF y
  have hvF : (v .value : Config x.K x.N → ℂ) =ᵐ[Measure.pi fun _ : Fin x.N => volume]
      fun y => Complex.exp (field x.D (-f) y * Complex.I) * F y * x.Ω y := by
    rw [hvf]
    filter_upwards [weyl_coe x.D hf' (g .value), hgF] with y a1 a2
    rw [a1, a2, mul_assoc]
  refine ⟨v, ⟨hv, ⟨_, fun y => (hF' y).trans hle, hvF⟩, ?_⟩, hvf,
    isBoundedMultiple_of_test hv hF' hvF⟩
  refine hen.trans ?_
  have h1 : 2 * C ^ 2 * x.D⁻¹ * ∑ i, ∑ b,
      ‖mulVec (fun y => (periodize (partialD b (-f)) (y i) : ℂ)) x.Ω‖ ^ 2 ≤
        2 * C ^ 2 * (gradSq (-f) + 1) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcount.2.le (by positivity)
  linarith

/-- The pairing of `X(h) - 2 a(h)` with bounded tests, `h = -Δf`, against a Weyl sum `P`. The bound
has the supremum bound `C` of the test in front, not its energy bound. -/
theorem pairing_bound {I : Interaction} {a : ℝ} (hI : IsGas a I) (hs : StaticLaw I a)
    (hd : DepletionLaw I a) (he : EnergyLaw I a) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {n : ℕ}
    (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) {C C' : ℝ}
    (hC : 0 < C) (hC' : C ≤ C') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, ∀ g, IsBoundedTest x C' g → IsBoundedMultiple x C (g .value) →
      ∀ ω ∈ formDomain x.K x.J x.N, ω .value = x.Ω →
        ‖⟪g .value, fieldOp x.D (negLaplace f) x.Ω⟫_ℂ - 2 * drift x.D f (g .value) ω -
          ⟪g .value, weylSum x.D c w x.Ω⟫_ℂ‖ ≤ C * currentDistance f c w + ε := by
  have hh := isTest_negLaplace hf
  obtain ⟨χ, hχ⟩ := exists_weight
  set η : ℝ := ε / (8 * (C + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηε : 7 * C * η + 4 * η ≤ ε := by
    have h1 : 8 * (C + 1) * η = ε := by rw [hη]; field_simp
    nlinarith
  obtain ⟨m, q, u, hu, hq⟩ := field_approx (currentVector (negLaplace f)) hη0
  have hdist : fockNorm (freeField (oneParticle (negLaplace f)) vacuum -
      freeWeylSum (Fin.append ((2 : ℂ) • q) c) (Fin.append u w)) ≤
        currentDistance f c w + 2 * η := by
    have h1 : currentDistance f c w = ‖xvec (energyVector f) - sumVec c w‖ := by
      rw [← fockNorm_coe, lp.coeFn_sub, xvec_coe, sumVec_coe]; rfl
    rw [← xvec_coe, ← sumVec_coe, ← lp.coeFn_sub, fockNorm_coe] at hq ⊢
    rw [h1, energyVector_eq hf, xvec_sub_smul, sumVec_add, sumVec_smul]
    have h2 : xvec (oneParticle (negLaplace f)) - ((2 : ℂ) • sumVec q u + sumVec c w) =
        (xvec (oneParticle (negLaplace f)) - (2 : ℂ) • xvec (currentVector (negLaplace f)) -
          sumVec c w) + (2 : ℂ) • (xvec (currentVector (negLaplace f)) - sumVec q u) := by
      rw [smul_sub]; abel
    rw [h2]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_ofNat]
    linarith
  filter_upwards [(static_dist hs hh (Fin.append ((2 : ℂ) • q) c) (isTest_append hu hw)
      hη0).filter_mono (posLimit_le I a),
    localMean_inner hI hs hd hχ q hu C hη0, norm_localMean_le hI hχ hC.le,
    saturation hI hs hd hχ hh (integral_negLaplace hf) q hu hη0,
    drift_limit hI hs hd he hχ hf (hC.trans_le hC') hη0, eventually_positive I a]
    with x b1 b2 b3 b4 b5 hpos g hg hgC ω hω hωΩ
  set G : H (L := x.K) x.N := g .value with hG
  set Q := weylSum x.D q u x.Ω with hQ
  set P := weylSum x.D c w x.Ω with hP
  set A := annN (orbital x.K (negLaplace f)) x.Ω with hA
  have n1 : ‖G‖ ≤ C := norm_multiple_le hC.le hpos.1.1 hgC
  have n2 : ‖localMean x.D χ G‖ ≤ C := b3 G hgC
  have c1 : ‖⟪G, fieldOp x.D (negLaplace f) x.Ω - ((2 : ℂ) • Q + P)⟫_ℂ‖ ≤
      C * (currentDistance f c w + 3 * η) := by
    rw [weylSum_add, weylSum_smul] at b1
    refine (norm_inner_le_norm _ _).trans (mul_le_mul n1 ?_ (norm_nonneg _) hC.le)
    linarith [(abs_lt.1 b1).2]
  have c2 := b2 G hgC
  have c3 : ‖⟪localMean x.D χ G, localMean x.D χ Q - A⟫_ℂ‖ ≤ C * (2 * η) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul n2 ?_ (norm_nonneg _) hC.le)
    rw [norm_sub_rev]
    linarith
  have c4 := b5 g hg ω hω hωΩ
  have hsplit : ⟪G, fieldOp x.D (negLaplace f) x.Ω⟫_ℂ - 2 * drift x.D f G ω - ⟪G, P⟫_ℂ =
      ⟪G, fieldOp x.D (negLaplace f) x.Ω - ((2 : ℂ) • Q + P)⟫_ℂ -
        2 * (⟪localMean x.D χ G, localMean x.D χ Q⟫_ℂ - ⟪G, Q⟫_ℂ) +
        2 * ⟪localMean x.D χ G, localMean x.D χ Q - A⟫_ℂ -
        2 * (drift x.D f G ω - ⟪localMean x.D χ G, A⟫_ℂ) := by
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_sub_right]
    ring
  rw [hsplit]
  have t2 : ∀ z : ℂ, ‖2 * z‖ = 2 * ‖z‖ := fun z => by rw [norm_mul, Complex.norm_ofNat]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_)
  rw [t2, t2, t2]
  nlinarith

/-- **Proposition 3.2** from the static law, the depletion and the energy bound. -/
theorem currentLaw_of_static {I : Interaction} {a : ℝ} (hI : IsGas a I) (hs : StaticLaw I a)
    (hd : DepletionLaw I a) (he : EnergyLaw I a) : CurrentLaw I a := by
  intro f hf n c w hw C hC ε hε
  obtain ⟨C', hC', hb⟩ := boundedTest_weyl hI hs hf hC
  have h : ∀ᶠ x in posLimit I a, ∀ g, IsBoundedTest x C g → ∀ v ∈ formDomain x.K x.J x.N,
      v .value = weyl x.D f x.Ω →
        ‖currentError x.J g v (currentTarget x.D f c w x.Ω)‖ ≤ C * currentDistance f c w + ε := by
    filter_upwards [hb, pairing_bound hI hs hd he hf c hw hC hC' (half_pos hε),
      (eventually_regular hI).filter_mono (posLimit_le I a),
      (gradient_count hI hs hf (by positivity : 0 < ε / (2 * C))).filter_mono (posLimit_le I a),
      (density_limit I a 0).filter_mono (posLimit_le I a), eventually_positive I a]
      with x hx1 hx2 hreg hcount hD hpos g hg v hv hvf
    obtain ⟨g', hg', hgv, hgm⟩ := hx1 g hg
    obtain ⟨ω, hω, hωΩ, -⟩ := hpos.1.2
    have hmain := hx2 g' hg' hgm ω hω hωΩ
    have hid := current_identity hreg hD.1 hf hpos.1 hω hωΩ hg.1 hv hvf
    obtain ⟨hgd, ⟨F, hF, hgF⟩, -⟩ := hg
    have hgn : ‖(g .value : H (L := x.K) x.N)‖ ≤ C :=
      norm_multiple_le hC.le hpos.1.1 (isBoundedMultiple_of_test hgd hF hgF)
    set M : H (L := x.K) x.N := mulVec (fun y => ((x.D⁻¹ * ∑ i, ∑ b,
      periodize (partialD b f) (y i) ^ 2 : ℝ) : ℂ)) x.Ω with hM
    set P := weylSum x.D c w x.Ω with hP
    have hsecond : ‖⟪(g .value : H (L := x.K) x.N), weyl x.D f (M - (gradSq f : ℂ) • x.Ω)⟫_ℂ‖ ≤
        ε / 2 := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_weyl x.D hf]
      calc _ ≤ C * (ε / (2 * C)) := mul_le_mul hgn hcount.1.le (norm_nonneg _) hC.le
        _ = ε / 2 := by field_simp
    have herr : currentError x.J g v (currentTarget x.D f c w x.Ω) =
        Complex.I * (⟪(g' .value : H (L := x.K) x.N), fieldOp x.D (negLaplace f) x.Ω⟫_ℂ -
          2 * drift x.D f (g' .value) ω - ⟪(g' .value : H (L := x.K) x.N), P⟫_ℂ) +
        ⟪(g .value : H (L := x.K) x.N), weyl x.D f (M - (gradSq f : ℂ) • x.Ω)⟫_ℂ := by
      rw [currentError, valueOf, valueOf, hid, currentTarget, weyl_add x.D hf, weyl_smul x.D hf,
        inner_add_right, inner_smul_right, inner_weyl_right x.D hf _ (weylSum x.D c w x.Ω),
        weyl_sub x.D hf, inner_sub_right, ← hgv]
      ring
    rw [herr]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith
  have h1 := Filter.eventually_inf_principal.1 h
  filter_upwards [h1] with x hx hpos
  exact hx hpos

end LandauDrag
