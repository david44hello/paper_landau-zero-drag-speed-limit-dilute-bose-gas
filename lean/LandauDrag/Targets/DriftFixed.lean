-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DriftFlat

@[expose] public section

/-!
# The drift at fixed volume

The drift of a bounded test is compared with the drift of its local mean. The error is split by a
translation of `s` over a small distance `t`: the difference `s(· + t) - s` is small in local norm,
and for fixed `t` the difference quotient is bounded while `g` is locally constant.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DriftProof

open LinearAux Ground StaticProof

variable {K : ℝ} [Fact (0 < K)] {M : ℕ}

/-! ### Uniform bounds for periodised tests -/

/-- For a large torus at most one copy of the test is seen at every point. -/
theorem periodize_single {R : ℝ} {g : (Fin 3 → ℝ) → ℝ} (hR : ∀ v, R < eucl v → g v = 0)
    (hK : 2 * R < K) (y : Torus K) :
    ∃ z : Fin 3 → ℤ, periodize g y = g fun a => rep (y a) + K * z a := by
  have hK0 : 0 < K := Fact.out
  set p : (Fin 3 → ℤ) → (Fin 3 → ℝ) := fun z a => rep (y a) + K * z a with hp
  by_cases h : ∃ z, g (p z) ≠ 0
  · obtain ⟨z, hz⟩ := h
    refine ⟨z, tsum_eq_single z fun z' hne => ?_⟩
    by_contra h'
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
    have h1 := (Evo.abs_le_eucl (p z) a).trans (not_lt.1 fun h => hz (hR _ h))
    have h2 := (Evo.abs_le_eucl (p z') a).trans (not_lt.1 fun h => h' (hR _ h))
    have h3 : (1 : ℝ) ≤ |(z' a : ℝ) - z a| := by
      have : (1 : ℤ) ≤ |z' a - z a| := Int.one_le_abs (sub_ne_zero.2 ha)
      exact_mod_cast this
    have h4 : K * |(z' a : ℝ) - z a| ≤ 2 * R := by
      calc K * |(z' a : ℝ) - z a| = |p z' a - p z a| := by
            rw [show p z' a - p z a = K * ((z' a : ℝ) - z a) by simp only [hp]; ring, abs_mul,
              abs_of_pos hK0]
        _ ≤ |p z' a| + |p z a| := abs_sub _ _
        _ ≤ 2 * R := by linarith
    nlinarith
  · push Not at h
    refine ⟨0, ?_⟩
    have h0 : ∀ z : Fin 3 → ℤ, g (fun a => rep (y a) + K * z a) = 0 := h
    rw [h0, periodize]
    simp only [h0, tsum_zero]

theorem toTorus_rep (y : Torus K) (z : Fin 3 → ℤ) : toTorus (fun a => rep (y a) + K * z a) = y := by
  funext a
  change ((rep (y a) + K * z a : ℝ) : AddCircle K) = y a
  have h1 : ((rep (y a) : ℝ) : AddCircle K) = y a := AddCircle.coe_equivIco
  have h2 : ((K * z a : ℝ) : AddCircle K) = 0 :=
    (AddCircle.coe_eq_zero_iff K).2 ⟨z a, by rw [zsmul_eq_mul, mul_comm]⟩
  rw [AddCircle.coe_add, h1, h2, add_zero]

/-- The support of a periodised test. -/
theorem near_of_perC {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {R : ℝ} (hR : ∀ v, R < eucl v → f v = 0)
    {x : Torus K} (hx : perC K hf x ≠ 0) : near K R x := by
  have h1 : ∃ z : Fin 3 → ℤ, f (fun a => rep (x a) + K * z a) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hx ?_
    change ∑' z : Fin 3 → ℤ, f (fun a => rep (x a) + K * z a) = 0
    simp only [hcon, tsum_zero]
  obtain ⟨z, hz⟩ := h1
  exact ⟨_, fun b => (Evo.abs_le_eucl _ b).trans (not_lt.1 fun h => hz (hR _ h)), toTorus_rep x z⟩

/-- A nonnegative test that dominates a given one. -/
theorem exists_dominating {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ∃ ψ, IsTest ψ ∧ ∀ v, |f v| ≤ ψ v := by
  obtain ⟨R, hR⟩ := hf.exists_radius
  obtain ⟨B, hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let β : ContDiffBump (0 : Fin 3 → ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨fun v => B * β v, ⟨contDiff_const.mul β.contDiff, β.hasCompactSupport.mul_left⟩, fun v => ?_⟩
  by_cases hv : v ∈ Metric.closedBall (0 : Fin 3 → ℝ) (|R| + 1)
  · change |f v| ≤ B * β v
    rw [β.one_of_mem_closedBall hv, mul_one]; exact hB v
  · have h1 : f v = 0 := by
      refine hR v ?_
      rw [mem_closedBall_zero_iff, not_le] at hv
      have h2 : ‖v‖ ≤ eucl v := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a =>
        Evo.abs_le_eucl v a
      have := le_abs_self R
      linarith
    rw [h1, abs_zero]
    exact mul_nonneg hB0 β.nonneg

/-- The integral and the supremum of a periodised test are bounded uniformly in the torus. -/
theorem perC_bound {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    ∃ B K₀ : ℝ, 0 ≤ B ∧ ∀ (K : ℝ) (_ : Fact (0 < K)), K₀ < K →
      mass (perC K hf) ≤ B ∧ ‖perC K hf‖ ≤ B := by
  obtain ⟨R, hR⟩ := hf.exists_radius
  obtain ⟨B, hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨ψ, hψ, hdom⟩ := exists_dominating hf
  obtain ⟨R', hR'⟩ := hψ.exists_radius
  have hψ0 : 0 ≤ ∫ v, ψ v := integral_nonneg fun v => (abs_nonneg _).trans (hdom v)
  refine ⟨B + ∫ v, ψ v, max (2 * R) (2 * R'), by positivity, fun K hK h => ⟨?_, ?_⟩⟩
  · have h1 := Part1Proof.integral_periodize (L := K) hψ hR' ((le_max_right _ _).trans_lt h)
    have h2 : mass (perC K hf) ≤ ∫ v : Torus K, periodize ψ v := by
      refine integral_mono (integrable_cont (perC K hf).continuous.abs)
        (integrable_cont (Evo.continuous_periodize' hψ)) fun x => ?_
      have s1 := summable_periodize hf x
      exact (norm_tsum_le_tsum_norm s1.norm).trans
        (s1.norm.tsum_le_tsum (fun z => hdom _) (summable_periodize hψ x))
    linarith
  · refine le_trans ?_ (le_add_of_nonneg_right hψ0)
    rw [ContinuousMap.norm_le _ hB0]
    intro x
    obtain ⟨z, hz⟩ := periodize_single hR ((le_max_left _ _).trans_lt h) x
    change ‖periodize f x‖ ≤ B
    rw [hz]
    exact hB _

/-! ### The error term -/

variable {D κ m C : ℝ} {s : H (L := K) (M + 1)} {s' : Fin 3 → H (L := K) (M + 1)}
  {c : H (L := K) M} {F : Config K (M + 1) → ℂ} {hF : BM F} {g : H (L := K) (M + 1)}
  {g' : Fin 3 → H (L := K) (M + 1)}

/-- One term of the drift for `ζ = g - d`, with a translation over the distance `t`. -/
theorem error_term {b : Fin 3} {ζ ζ' Ψ Ψ' : H (L := K) (M + 1)} (hζ : VDer b ζ ζ')
    (hΨ : VDer b Ψ Ψ') {p q : C(Torus K, ℝ)} (hp : IsDer b p q) {t ω : ℝ} (ht : 0 < t)
    (hω : ∀ u ∈ Set.Icc 0 t, ∀ r : C(Torus K, ℝ), loc r (sh (axis K b u) Ψ - Ψ) ^ 2 ≤ ω * mass r) :
    ‖⟪ζ, mulF p Ψ'⟫_ℂ‖ ≤ loc p ζ * √(ω * mass p) / t +
      (loc p ζ' * √(ω * mass p) + loc q ζ * √(ω * mass q)) := by
  set S := loc p ζ' * √(ω * mass p) + loc q ζ * √(ω * mass q) with hS
  have hω' : ∀ u ∈ Set.Icc 0 t, ∀ r : C(Torus K, ℝ),
      loc r (sh (axis K b u) Ψ - Ψ) ≤ √(ω * mass r) := fun u hu r => le_sqrt_of_sq (hω u hu r)
  have h1 := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun u : ℝ => ⟪ζ, mulF p (sh (axis K b u) Ψ)⟫_ℂ - u • ⟪ζ, mulF p Ψ'⟫_ℂ)
    (f' := fun u => ⟪ζ, mulF p (sh (axis K b u) Ψ')⟫_ℂ - (1 : ℝ) • ⟪ζ, mulF p Ψ'⟫_ℂ) (C := S)
    (x := 0) (y := t) (fun u _ => ((hasDerivAt_clm (innerSL ℂ ζ ∘L mulF p) (hΨ.at u)).sub
      ((hasDerivAt_id u).smul_const _)).hasDerivWithinAt) (fun u hu => ?_)
    ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩
  · rw [axis_zero, sh_zero, zero_smul, sub_zero, sub_zero, Real.norm_of_nonneg ht.le] at h1
    have h2 : t * ‖⟪ζ, mulF p Ψ'⟫_ℂ‖ ≤ loc p ζ * √(ω * mass p) + S * t := by
      have h3 : t • ⟪ζ, mulF p Ψ'⟫_ℂ = ⟪ζ, mulF p (sh (axis K b t) Ψ - Ψ)⟫_ℂ -
          (⟪ζ, mulF p (sh (axis K b t) Ψ)⟫_ℂ - t • ⟪ζ, mulF p Ψ'⟫_ℂ - ⟪ζ, mulF p Ψ⟫_ℂ) := by
        rw [map_sub, inner_sub_right]; abel
      have h4 : t * ‖⟪ζ, mulF p Ψ'⟫_ℂ‖ = ‖t • ⟪ζ, mulF p Ψ'⟫_ℂ‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
      rw [h4, h3]
      refine (norm_sub_le _ _).trans (add_le_add ((loc_inner p _ _).trans ?_) h1)
      exact mul_le_mul_of_nonneg_left (hω' t ⟨ht.le, le_rfl⟩ p) (loc_nonneg _ _)
    have h5 : ‖⟪ζ, mulF p Ψ'⟫_ℂ‖ ≤ (loc p ζ * √(ω * mass p) + S * t) / t := by
      rw [le_div_iff₀ ht, mul_comm]; exact h2
    refine h5.trans (le_of_eq ?_)
    field_simp
  · have hB : VDer b (sh (axis K b u) Ψ - Ψ) (sh (axis K b u) Ψ' - Ψ') := (hΨ.shift _).sub hΨ
    have h2 := parts hp hζ hB
    have h3 : ⟪ζ, mulF p (sh (axis K b u) Ψ')⟫_ℂ - (1 : ℝ) • ⟪ζ, mulF p Ψ'⟫_ℂ =
        -⟪ζ', mulF p (sh (axis K b u) Ψ - Ψ)⟫_ℂ - ⟪ζ, mulF q (sh (axis K b u) Ψ - Ψ)⟫_ℂ := by
      rw [map_sub (mulF p) (sh (axis K b u) Ψ') Ψ', inner_sub_right] at h2
      rw [one_smul]
      linear_combination h2
    rw [h3, hS]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add ((loc_inner p _ _).trans (mul_le_mul_of_nonneg_left (hω' u hu p) (loc_nonneg _ _)))
      ((loc_inner q _ _).trans (mul_le_mul_of_nonneg_left (hω' u hu q) (loc_nonneg _ _)))

/-- The local norm of the difference between `g` and its local mean, first bound. -/
theorem loc_zeta (hS : State D κ m s s' c) (hT : Test C s s' hF g g') {χ : C(Torus K, ℝ)}
    (hχ : mass χ = 1) (q : C(Torus K, ℝ)) :
    loc q (g - emb (avg (mulF χ g))) ≤ 2 * C * √(mass q) * √D := by
  have h1 : ‖avg (mulF χ g)‖ ≤ C * √D := by
    refine (norm_avg_le χ g).trans ?_
    have := hT.loc_g hS χ
    rw [hχ, Real.sqrt_one, mul_one] at this
    rw [hχ, Real.sqrt_one, one_mul]
    exact this
  have h2 : loc q (emb (avg (mulF χ g))) = √(mass q) * ‖avg (mulF χ g)‖ := by
    rw [← Real.sqrt_sq (loc_nonneg q (emb (avg (mulF χ g)))), loc_emb,
      Real.sqrt_mul (mass_nonneg q), Real.sqrt_sq (norm_nonneg _)]
  refine (loc_sub _ _ _).trans ?_
  rw [h2]
  have h3 := hT.loc_g hS q
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (mass q))
  linarith

/-- The drift of the local mean, by integration by parts. -/
theorem mean_drift (hder : ∀ b, VDer b s (s' b)) (d : H (L := K) M) {p q : Fin 3 → C(Torus K, ℝ)}
    (hp : ∀ b, IsDer b (p b) (q b)) {h : C(Torus K, ℝ)} (hh : h = -∑ b, q b) :
    ⟪d, avg (mulF h s)⟫_ℂ = ∑ b, ⟪emb d, mulF (p b) (s' b)⟫_ℂ := by
  have h1 : mulF h s = -∑ b, mulF (q b) s := by
    have := map_neg (mulAt s) (∑ b, q b)
    rw [map_sum, ← hh] at this
    exact this
  rw [inner_avg, h1, inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h2 := parts (hp b) (vder_emb b d) (hder b)
  rw [inner_zero_left, zero_add] at h2
  exact (eq_neg_of_add_eq_zero_left h2).symm

/-- **The drift at fixed volume.** -/
theorem drift_fixed (hS : State D κ m s s' c) (hT : Test C s s' hF g g') (hκ : 0 ≤ κ)
    {χ : C(Torus K, ℝ)} (hχ : mass χ = 1) {p q : Fin 3 → C(Torus K, ℝ)}
    (hp : ∀ b, IsDer b (p b) (q b)) {h : C(Torus K, ℝ)} (hh : h = -∑ b, q b) {P₀ G₀ t ω z : ℝ}
    (hP : ∀ b, mass (p b) ≤ P₀) (hQ : ∀ b, mass (q b) ≤ P₀)
    (hG : ∀ b, gradC C κ (mass (p b)) ‖p b‖ ≤ G₀) (ht : 0 < t) (hω0 : 0 ≤ ω)
    (hω : ∀ b, ∀ u ∈ Set.Icc 0 t, ∀ r : C(Torus K, ℝ),
      loc r (sh (axis K b u) s - s) ^ 2 ≤ ω * mass r)
    (hz : ∀ b, loc (p b) (g - emb (avg (mulF χ g))) ≤ z * √D) :
    ‖(((√D)⁻¹ : ℝ) : ℂ) * ∑ b, ⟪g, mulF (p b) (s' b)⟫_ℂ -
      (((√D)⁻¹ : ℝ) : ℂ) * ⟪avg (mulF χ g), avg (mulF h s)⟫_ℂ‖ ≤
      3 * (√(ω * P₀) * (z / t + G₀ + 2 * C * √P₀)) := by
  have hC := hT.nonneg
  have hD : 0 < √D := lt_of_lt_of_le one_pos hS.sqrt_one_le
  set d := avg (mulF χ g) with hd
  have e1 : (((√D)⁻¹ : ℝ) : ℂ) * ∑ b, ⟪g, mulF (p b) (s' b)⟫_ℂ -
      (((√D)⁻¹ : ℝ) : ℂ) * ⟪d, avg (mulF h s)⟫_ℂ =
      (((√D)⁻¹ : ℝ) : ℂ) * ∑ b, ⟪g - emb d, mulF (p b) (s' b)⟫_ℂ := by
    rw [mean_drift hS.der d hp hh, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [inner_sub_left]
  have e2 : ∀ b, ‖⟪g - emb d, mulF (p b) (s' b)⟫_ℂ‖ ≤
      √(ω * P₀) * (z / t + G₀ + 2 * C * √P₀) * √D := fun b => by
    have hζ : VDer b (g - emb d) (g' b) := by
      have := (hT.der b).sub (vder_emb b d)
      rwa [sub_zero] at this
    have h1 := error_term hζ (hS.der b) (hp b) ht (hω b)
    have w1 : √(ω * mass (p b)) ≤ √(ω * P₀) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hP b) hω0)
    have w2 : √(ω * mass (q b)) ≤ √(ω * P₀) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hQ b) hω0)
    have b1 : loc (p b) (g' b) ≤ G₀ * √D :=
      (hT.loc_g' hS hκ (p b) b).trans (mul_le_mul_of_nonneg_right (hG b) hD.le)
    have b2 : loc (q b) (g - emb d) ≤ 2 * C * √P₀ * √D := by
      refine (loc_zeta hS hT hχ (q b)).trans (mul_le_mul_of_nonneg_right ?_ hD.le)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hQ b)) (by positivity)
    have c1 := mul_le_mul (hz b) w1 (Real.sqrt_nonneg _) ((loc_nonneg _ _).trans (hz b))
    have c2 := mul_le_mul b1 w1 (Real.sqrt_nonneg _) ((loc_nonneg _ _).trans b1)
    have c3 := mul_le_mul b2 w2 (Real.sqrt_nonneg _) ((loc_nonneg _ _).trans b2)
    refine h1.trans ((add_le_add (div_le_div_of_nonneg_right c1 ht.le) (add_le_add c2 c3)).trans
      (le_of_eq ?_))
    field_simp
    ring
  rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hD.le)]
  have e3 := (norm_sum_le Finset.univ fun b => ⟪g - emb d, mulF (p b) (s' b)⟫_ℂ).trans
    (Finset.sum_le_sum fun b _ => e2 b)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e3
  refine (mul_le_mul_of_nonneg_left e3 (inv_nonneg.2 hD.le)).trans (le_of_eq ?_)
  field_simp
  norm_num
  ring

end LandauDrag.DriftProof
