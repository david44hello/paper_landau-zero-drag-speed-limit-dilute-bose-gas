-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DriftSlice

@[expose] public section

/-!
# Local constancy in the first particle

A bounded multiple `g` of `s` with bounded energy is locally constant in the first particle, up to
an error `o(√D)`: it is close to its mollification, the mollification varies slowly because the local
means of derivatives are small, and therefore `g` is close to its local mean.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DriftProof

open LinearAux Ground

variable {K : ℝ} [Fact (0 < K)] {M : ℕ}

theorem lintegral_abs (p : C(Torus K, ℝ)) : ∫⁻ x, ENNReal.ofReal |p x| = ENNReal.ofReal (mass p) := by
  rw [mass, ofReal_integral_eq_lintegral_ofReal _ (Eventually.of_forall fun _ => abs_nonneg _)]
  exact (by fun_prop : Continuous fun x => |p x|).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integrable_cont {E : Type*} [NormedAddCommGroup E] {f : Torus K → E} (hf : Continuous f) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem loc_lintegral' (p : C(Torus K, ℝ)) (Ψ : H (L := K) (M + 1)) {h : Torus K × Config K M → ℂ}
    (hh : ∀ᵐ z ∂((volume : Measure (Torus K)).prod (Measure.pi fun _ : Fin M => volume)),
      sl Ψ z = h z) :
    ENNReal.ofReal (loc p Ψ ^ 2) = ∫⁻ x, ∫⁻ y, ENNReal.ofReal |p x| * ‖h (x, y)‖ₑ ^ 2
      ∂(Measure.pi fun _ : Fin M => (volume : Measure (Torus K))) := by
  rw [loc_lintegral]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [hx] with y hy
  rw [hy]

theorem ae_integrable_sl (g : H (L := K) (M + 1)) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin M => (volume : Measure (Torus K))),
      Integrable fun x => sl g (x, y) := (integrable_sl g).prod_left_ae

theorem sl_sub_sh (g : H (L := K) (M + 1)) (v : Torus K) :
    ∀ᵐ z ∂((volume : Measure (Torus K)).prod (Measure.pi fun _ : Fin M => volume)),
      sl (g - sh v g) z = sl g z - sl g (z.1 + v, z.2) := by
  filter_upwards [ae_sl (Lp.coeFn_sub g (sh v g)), ae_sl (sh_coe v g)] with z a1 a2
  rw [sl, a1, Pi.sub_apply, a2]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [at0]
  · simp [at0]

/-- The mollified function. -/
def moll (ρ : C(Torus K, ℝ)) (g : H (L := K) (M + 1)) (z : Torus K × Config K M) : ℂ :=
  ∫ w, (shC ρ (-z.1) w : ℂ) * sl g (w, z.2)

theorem measurable_moll (ρ : C(Torus K, ℝ)) (g : H (L := K) (M + 1)) : Measurable (moll ρ g) := by
  have h1 : Measurable fun p : (Torus K × Config K M) × Torus K =>
      (ρ (p.2 + -p.1.1) : ℂ) * sl g (p.2, p.1.2) := by
    refine Measurable.mul ?_ ((measurable_sl g).comp (by fun_prop))
    exact (by fun_prop : Continuous fun p : (Torus K × Config K M) × Torus K =>
      (ρ (p.2 + -p.1.1) : ℂ)).measurable
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

theorem jensen_torus {w : C(Torus K, ℝ)} (h0 : ∀ z, 0 ≤ w z) (h1 : ∫ z, w z = 1) {v : Torus K → ℂ}
    (hv : Integrable v) (c : ℂ) :
    ‖c - ∫ z, (w z : ℂ) * v z‖ₑ ^ 2 ≤ ∫⁻ z, ENNReal.ofReal |w z| * ‖c - v z‖ₑ ^ 2 := by
  have h2 := jensen (μ := volume) w.continuous.measurable h0 (integrable_cont w.continuous) h1
    hv.aestronglyMeasurable (hv.bdd_mul (c := ‖w‖)
      (by fun_prop : Continuous fun z => (w z : ℂ)).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Complex.norm_real]; exact w.norm_coe_le_norm z)) c
  refine h2.trans (le_of_eq (lintegral_congr fun z => ?_))
  rw [abs_of_nonneg (h0 z)]

/-- The distance of `g` from its mollification. -/
theorem moll_near {φ ρ : C(Torus K, ℝ)} (h0 : ∀ z, 0 ≤ ρ z) (h1 : ∫ z, ρ z = 1)
    {g : H (L := K) (M + 1)} {B : ℝ} (hB : ∀ v, ρ v ≠ 0 → loc φ (g - sh v g) ≤ B) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal |φ x| * ‖sl g (x, y) - moll ρ g (x, y)‖ₑ ^ 2
      ∂(Measure.pi fun _ : Fin M => (volume : Measure (Torus K))) ≤ ENNReal.ofReal (B ^ 2) := by
  set ν := Measure.pi fun _ : Fin M => (volume : Measure (Torus K)) with hν
  have hsl := measurable_sl g
  have hP : Measurable fun v : Torus K => ENNReal.ofReal |ρ v| := by fun_prop
  have hφ : Measurable fun v : Torus K => ENNReal.ofReal |φ v| := by fun_prop
  have m0 : Measurable fun p : (Torus K × Torus K) × Config K M =>
      ENNReal.ofReal |ρ p.1.2| * (ENNReal.ofReal |φ p.1.1| *
        ‖sl g (p.1.1, p.2) - sl g (p.1.1 + p.1.2, p.2)‖ₑ ^ 2) := by
    have e1 : Measurable fun p : (Torus K × Torus K) × Config K M => p.1.1 + p.1.2 :=
      (by fun_prop : Continuous fun p : (Torus K × Torus K) × Config K M => p.1.1 + p.1.2).measurable
    have e2 : Measurable fun p : (Torus K × Torus K) × Config K M => sl g (p.1.1 + p.1.2, p.2) :=
      hsl.comp (e1.prodMk measurable_snd)
    fun_prop
  have s1 : ∀ x, ∫⁻ y, ENNReal.ofReal |φ x| * ‖sl g (x, y) - moll ρ g (x, y)‖ₑ ^ 2 ∂ν ≤
      ∫⁻ v, ∫⁻ y, ENNReal.ofReal |ρ v| * (ENNReal.ofReal |φ x| *
        ‖sl g (x, y) - sl g (x + v, y)‖ₑ ^ 2) ∂ν := fun x => by
    have m1 : Measurable fun p : Config K M × Torus K =>
        ENNReal.ofReal |ρ p.2| * (ENNReal.ofReal |φ x| *
          ‖sl g (x, p.1) - sl g (x + p.2, p.1)‖ₑ ^ 2) :=
      m0.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
    rw [← lintegral_lintegral_swap m1.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_integrable_sl g] with y hy
    have h2 := jensen_torus (w := shC ρ (-x)) (fun z => h0 _)
      ((integral_add_right_eq_self (fun z => ρ z) (-x)).trans h1) hy (sl g (x, y))
    calc _ ≤ ENNReal.ofReal |φ x| * ∫⁻ z, ENNReal.ofReal |shC ρ (-x) z| *
          ‖sl g (x, y) - sl g (z, y)‖ₑ ^ 2 := by gcongr; exact h2
      _ = ENNReal.ofReal |φ x| * ∫⁻ v, ENNReal.ofReal |ρ v| *
          ‖sl g (x, y) - sl g (x + v, y)‖ₑ ^ 2 := by
          congr 1
          rw [← lintegral_add_right_eq_self _ x]
          refine lintegral_congr fun v => ?_
          change ENNReal.ofReal |ρ (v + x + -x)| * _ = _
          rw [add_neg_cancel_right, add_comm v x]
      _ = _ := by
          have e1 : Measurable fun v : Torus K => sl g (x + v, y) :=
            hsl.comp (((by fun_prop : Continuous fun v : Torus K => x + v).measurable).prodMk
              measurable_const)
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine lintegral_congr fun v => ?_
          ring
  refine (lintegral_mono s1).trans ?_
  have m2 : Measurable fun p : Torus K × Torus K => ∫⁻ y, ENNReal.ofReal |ρ p.2| *
      (ENNReal.ofReal |φ p.1| * ‖sl g (p.1, y) - sl g (p.1 + p.2, y)‖ₑ ^ 2) ∂ν :=
    m0.lintegral_prod_right'
  rw [lintegral_lintegral_swap m2.aemeasurable]
  have s2 : ∀ v, ∫⁻ x, ∫⁻ y, ENNReal.ofReal |ρ v| * (ENNReal.ofReal |φ x| *
      ‖sl g (x, y) - sl g (x + v, y)‖ₑ ^ 2) ∂ν ≤ ENNReal.ofReal |ρ v| * ENNReal.ofReal (B ^ 2) := fun v => by
    have e1 : Measurable fun p : Torus K × Config K M => sl g (p.1 + v, p.2) :=
      hsl.comp (((by fun_prop : Continuous fun p : Torus K × Config K M => p.1 + v).measurable).prodMk
        measurable_snd)
    have m3 : Measurable fun p : Torus K × Config K M => ENNReal.ofReal |φ p.1| *
      ‖sl g (p.1, p.2) - sl g (p.1 + v, p.2)‖ₑ ^ 2 := by fun_prop
    have e2 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal |ρ v| * (ENNReal.ofReal |φ x| *
        ‖sl g (x, y) - sl g (x + v, y)‖ₑ ^ 2) ∂ν =
        ENNReal.ofReal |ρ v| * ENNReal.ofReal (loc φ (g - sh v g) ^ 2) := by
      rw [loc_lintegral' φ (g - sh v g) (sl_sub_sh g v),
        ← lintegral_const_mul _ m3.lintegral_prod_right']
      refine lintegral_congr fun x => ?_
      exact lintegral_const_mul _ (m3.comp (measurable_const.prodMk measurable_id))
    rw [e2]
    by_cases hv : ρ v = 0
    · simp [hv]
    · gcongr
      · exact loc_nonneg _ _
      · exact hB v hv
  refine (lintegral_mono s2).trans (le_of_eq ?_)
  have h2 : mass ρ = 1 := by
    rw [mass, ← h1]; exact integral_congr_ae (Eventually.of_forall fun z => abs_of_nonneg (h0 z))
  rw [lintegral_mul_const _ hP, lintegral_abs, h2, ENNReal.ofReal_one, one_mul]

theorem avg_sh (x : Torus K) (Ψ : H (L := K) (M + 1)) : avg (sh x Ψ) = avg Ψ := by
  refine ext_inner_left ℂ fun θ => ?_
  rw [inner_avg, inner_avg, ← inner_sh, sh_emb]

omit [Fact (0 < K)] in
theorem shC_neg_shC (p : C(Torus K, ℝ)) (y : Torus K) : shC (shC p (-y)) y = p := by
  ext z
  change p (z + y + -y) = p z
  rw [add_neg_cancel_right]

/-- The mollified function at `x` is a local mean of the translated function. -/
theorem moll_coe (ρ : C(Torus K, ℝ)) (g : H (L := K) (M + 1)) (x : Torus K) :
    (avg (mulF ρ (sh x g)) : Config K M → ℂ) =ᵐ[Measure.pi fun _ : Fin M => volume]
      fun y => moll ρ g (x, y) := by
  have h1 : avg (mulF ρ (sh x g)) = avg (mulF (shC ρ (-x)) g) := by
    rw [← avg_sh x (mulF (shC ρ (-x)) g), sh_mulF, shC_neg_shC]
  rw [h1]
  exact avg_coe _ _

/-- The oscillation of the mollified function. -/
theorem moll_osc {φ χ ρ : C(Torus K, ℝ)} (hχ : mass χ = 1) {g : H (L := K) (M + 1)} {S : ℝ}
    (hS : ∀ x z, φ x ≠ 0 → χ z ≠ 0 →
      ‖avg (mulF ρ (sh x g)) - avg (mulF ρ (sh z g))‖ ≤ S) :
    ∫⁻ x, ENNReal.ofReal |φ x| * ∫⁻ z, ENNReal.ofReal |χ z| *
      ∫⁻ y, ‖moll ρ g (x, y) - moll ρ g (z, y)‖ₑ ^ 2
        ∂(Measure.pi fun _ : Fin M => (volume : Measure (Torus K))) ≤
      ENNReal.ofReal (mass φ) * ENNReal.ofReal (S ^ 2) := by
  have h1 : ∀ x z, ∫⁻ y, ‖moll ρ g (x, y) - moll ρ g (z, y)‖ₑ ^ 2
        ∂(Measure.pi fun _ : Fin M => (volume : Measure (Torus K))) =
      ENNReal.ofReal (‖avg (mulF ρ (sh x g)) - avg (mulF ρ (sh z g))‖ ^ 2) := fun x z => by
    rw [← enorm_sq_eq_ofReal, enorm_sq_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [moll_coe ρ g x, moll_coe ρ g z,
      Lp.coeFn_sub (avg (mulF ρ (sh x g))) (avg (mulF ρ (sh z g)))] with y a1 a2 a3
    rw [a3, Pi.sub_apply, a1, a2]
  have h2 : ∀ x, ENNReal.ofReal |φ x| * ∫⁻ z, ENNReal.ofReal |χ z| *
      ∫⁻ y, ‖moll ρ g (x, y) - moll ρ g (z, y)‖ₑ ^ 2
        ∂(Measure.pi fun _ : Fin M => (volume : Measure (Torus K))) ≤
      ENNReal.ofReal |φ x| * ENNReal.ofReal (S ^ 2) := fun x => by
    by_cases hx : φ x = 0
    · simp [hx]
    gcongr
    calc _ ≤ ∫⁻ z, ENNReal.ofReal |χ z| * ENNReal.ofReal (S ^ 2) := by
          refine lintegral_mono fun z => ?_
          simp only
          rw [h1]
          by_cases hz : χ z = 0
          · simp [hz]
          · gcongr
            exact hS x z hx hz
      _ = _ := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_abs, hχ, ENNReal.ofReal_one, one_mul]
  refine (lintegral_mono h2).trans (le_of_eq ?_)
  rw [lintegral_mul_const _ (by fun_prop), lintegral_abs]

/-- The distance of `g` from its local mean, in terms of a mollifier. -/
theorem flat_aux {φ χ ρ : C(Torus K, ℝ)} (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∫ z, χ z = 1)
    (hρ0 : ∀ z, 0 ≤ ρ z) (hρ1 : ∫ z, ρ z = 1) {g : H (L := K) (M + 1)} {A B S : ℝ}
    (hA : ∀ v, ρ v ≠ 0 → loc φ (g - sh v g) ≤ A) (hB : ∀ v, ρ v ≠ 0 → loc χ (g - sh v g) ≤ B)
    (hS : ∀ x z, φ x ≠ 0 → χ z ≠ 0 →
      ‖avg (mulF ρ (sh x g)) - avg (mulF ρ (sh z g))‖ ≤ S) :
    loc φ (g - emb (avg (mulF χ g))) ^ 2 ≤ 3 * (A ^ 2 + (mass φ * S ^ 2 + mass φ * B ^ 2)) := by
  have hm : mass χ = 1 := by
    rw [mass, ← hχ1]; exact integral_congr_ae (Eventually.of_forall fun z => abs_of_nonneg (hχ0 z))
  have h1 : ∀ᵐ z ∂((volume : Measure (Torus K)).prod (Measure.pi fun _ : Fin M => volume)),
      sl (g - emb (avg (mulF χ g))) z = sl g z - ∫ w, (χ w : ℂ) * sl g (w, z.2) := by
    filter_upwards [ae_sl (Lp.coeFn_sub g (emb (avg (mulF χ g)))), ae_sl (emb_coe (avg (mulF χ g))),
      Measure.quasiMeasurePreserving_snd.ae (avg_coe χ g)] with z a1 a2 a3
    rw [sl, a1, Pi.sub_apply, a2, Fin.tail_cons, a3]
    rfl
  have h2 := loc_lintegral' φ _ h1
  have h3 := flat_abs (μ := (volume : Measure (Torus K)))
    (ν := Measure.pi fun _ : Fin M => (volume : Measure (Torus K)))
    (φ := fun x => ENNReal.ofReal |φ x|) (χ := fun x => ENNReal.ofReal |χ x|) (by fun_prop)
    (by fun_prop) (by rw [lintegral_abs, hm, ENNReal.ofReal_one]) (measurable_sl g)
    (measurable_moll ρ g) (d := fun y => ∫ w, (χ w : ℂ) * sl g (w, y)) (by
      filter_upwards [ae_integrable_sl g] with y hy x
      exact jensen_torus hχ0 hχ1 hy _)
  have h4 := moll_near (φ := φ) hρ0 hρ1 hA
  have h5 := moll_near (φ := χ) hρ0 hρ1 hB
  have h6 := moll_osc (φ := φ) hm hS
  simp only at h2 h3
  rw [← h2, lintegral_abs] at h3
  have hmφ := mass_nonneg φ
  have h7 := h3.trans (mul_le_mul_right (add_le_add h4 (add_le_add h6 (mul_le_mul_right h5 _))) 3)
  rw [← ENNReal.ofReal_mul hmφ, ← ENNReal.ofReal_mul hmφ,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
  exact h7

/-! ### The estimate for bounded tests -/

variable {D κ m C : ℝ} {s : H (L := K) (M + 1)} {s' : Fin 3 → H (L := K) (M + 1)}
  {c : H (L := K) M} {F : Config K (M + 1) → ℂ} {hF : BM F} {g : H (L := K) (M + 1)}
  {g' : Fin 3 → H (L := K) (M + 1)}

theorem avg_parts {b : Fin 3} {p q : C(Torus K, ℝ)} (hp : IsDer b p q) {Ψ Ψ' : H (L := K) (M + 1)}
    (h : VDer b Ψ Ψ') : avg (mulF p Ψ') = -avg (mulF q Ψ) := by
  refine ext_inner_left ℂ fun θ => ?_
  have h1 := parts hp (vder_emb b θ) h
  rw [inner_zero_left, zero_add] at h1
  rw [inner_neg_right, inner_avg, inner_avg]
  exact eq_neg_of_add_eq_zero_left h1

/-- The points of the torus with coordinates at most `R`. -/
def near (K R : ℝ) (x : Torus K) : Prop := ∃ v : Fin 3 → ℝ, (∀ b, |v b| ≤ R) ∧ toTorus v = x

theorem keyC_nonneg (hC : 0 ≤ C) (hm : 0 ≤ m) {P Q S : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    0 ≤ keyC C κ m P Q S := by
  unfold keyC pairC gradC; positivity

theorem keyC_mono (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hm : 0 ≤ m) {P P' Q Q' S S' : ℝ} (hP0 : 0 ≤ P)
    (hQ0 : 0 ≤ Q) (hP : P ≤ P') (hQ : Q ≤ Q') (hS : S ≤ S') :
    keyC C κ m P Q S ≤ keyC C κ m P' Q' S' := by
  have hP' := hP0.trans hP
  have hQ' := hQ0.trans hQ
  unfold keyC pairC gradC
  gcongr

theorem small_step (hS : State D κ m s s' c) (hT : Test C s s' hF g g') (hκ : 0 ≤ κ)
    (φ : C(Torus K, ℝ)) {δ : ℝ} {v : Torus K} (hv : near K δ v) :
    loc φ (g - sh v g) ≤ 3 * (gradC C κ (mass φ) ‖φ‖ * √D * δ) := by
  obtain ⟨v, hv, rfl⟩ := hv
  rw [loc_sub_comm]
  have h1 := path3_le hT.der (mulF (rt φ)) (S := gradC C κ (mass φ) ‖φ‖ * √D) (fun b y => ?_) hv
  · rw [← map_sub] at h1; exact h1
  · have h2 := hT.loc_g' hS hκ (shC φ (-y)) b
    rw [← loc_sh, mass_shC] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact gradC_mono hT.nonneg hκ le_rfl (norm_shC _ _)

theorem mean_step (hS : State D κ m s s' c) (hT : Test C s s' hF g g') (hκ : 0 ≤ κ) (hm : 0 ≤ m)
    {ρ : C(Torus K, ℝ)} {ρ' : Fin 3 → C(Torus K, ℝ)} (hd : ∀ b, IsDer b ρ (ρ' b)) {k₀ : ℝ}
    (hk : ∀ b, keyC C κ m (mass ρ) (mass (ρ' b)) ‖ρ‖ ≤ k₀) {R : ℝ} {x z : Torus K}
    (hx : near K R x) (hz : near K R z) :
    ‖avg (mulF ρ (sh x g)) - avg (mulF ρ (sh z g))‖ ≤ 3 * (√(k₀ * √D) * (2 * R)) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hz
  have h1 := path3_le (fun b => (hT.der b).shift (toTorus w)) (avg ∘L mulF ρ) (S := √(k₀ * √D))
    (fun b y => ?_) (v := u - w) (δ := 2 * R) (fun b => ?_)
  · have h2 : (toTorus (u - w) : Torus K) + toTorus w = toTorus u := by
      funext a
      simp only [Pi.add_apply, toTorus, Pi.sub_apply]
      rw [← AddCircle.coe_add, sub_add_cancel]
    rw [sh_sh, h2] at h1
    exact h1
  · have e1 : (avg ∘L mulF ρ) (sh y (sh (toTorus w) (g' b))) =
        -avg (mulF (shC (ρ' b) (-(y + toTorus w))) g) := by
      rw [← avg_parts ((hd b).shift _) (hT.der b), sh_sh, ContinuousLinearMap.comp_apply,
        ← avg_sh (y + toTorus w) (mulF (shC ρ (-(y + toTorus w))) (g' b)), sh_mulF, shC_neg_shC]
    rw [e1, norm_neg]
    refine le_sqrt_of_sq ((key hS hT hκ hm ((hd b).shift _)).trans ?_)
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (hk b)) (Real.sqrt_nonneg _)
    rw [mass_shC, mass_shC]
    exact keyC_mono hT.nonneg hκ hm (mass_nonneg _) (mass_nonneg _) le_rfl le_rfl (norm_shC _ _)
  · rw [Pi.sub_apply, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hu b) (hw b))

/-- **Local constancy.** -/
theorem flat (hS : State D κ m s s' c) (hT : Test C s s' hF g g') (hκ : 0 ≤ κ) (hm : 0 ≤ m)
    {φ χ ρ : C(Torus K, ℝ)} (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∫ z, χ z = 1)
    (hρ0 : ∀ z, 0 ≤ ρ z) (hρ1 : ∫ z, ρ z = 1) {ρ' : Fin 3 → C(Torus K, ℝ)}
    (hd : ∀ b, IsDer b ρ (ρ' b)) {k₀ G₀ P₀ R δ : ℝ}
    (hk : ∀ b, keyC C κ m (mass ρ) (mass (ρ' b)) ‖ρ‖ ≤ k₀) (hP : mass φ ≤ P₀)
    (hG1 : gradC C κ (mass φ) ‖φ‖ ≤ G₀) (hG2 : gradC C κ (mass χ) ‖χ‖ ≤ G₀) (hδ : 0 ≤ δ)
    (hρn : ∀ v, ρ v ≠ 0 → near K δ v) (hφn : ∀ v, φ v ≠ 0 → near K R v)
    (hχn : ∀ v, χ v ≠ 0 → near K R v) :
    loc φ (g - emb (avg (mulF χ g))) ^ 2 ≤
      27 * (1 + P₀) * G₀ ^ 2 * δ ^ 2 * D + 108 * P₀ * k₀ * R ^ 2 * √D := by
  have hC := hT.nonneg
  have hD0 : 0 ≤ D := zero_le_one.trans hS.one_le
  have hG0 : 0 ≤ G₀ := (gradC_nonneg hC _ _).trans hG1
  have hk0 : 0 ≤ k₀ := (keyC_nonneg hC hm (mass_nonneg _) (mass_nonneg _)).trans (hk 0)
  have hP0 := mass_nonneg φ
  have a1 : ∀ v, ρ v ≠ 0 → loc φ (g - sh v g) ≤ 3 * (G₀ * √D * δ) := fun v hv =>
    (small_step hS hT hκ φ (hρn v hv)).trans (by gcongr)
  have a2 : ∀ v, ρ v ≠ 0 → loc χ (g - sh v g) ≤ 3 * (G₀ * √D * δ) := fun v hv =>
    (small_step hS hT hκ χ (hρn v hv)).trans (by gcongr)
  have a3 := flat_aux hχ0 hχ1 hρ0 hρ1 a1 a2 fun x z hx hz =>
    mean_step hS hT hκ hm hd hk (hφn x hx) (hχn z hz)
  refine a3.trans ?_
  have e1 : (3 * (G₀ * √D * δ)) ^ 2 = 9 * G₀ ^ 2 * δ ^ 2 * D := by
    have := Real.sq_sqrt hD0
    calc _ = 9 * G₀ ^ 2 * δ ^ 2 * √D ^ 2 := by ring
      _ = _ := by rw [this]
  have e2 : (3 * (√(k₀ * √D) * (2 * R))) ^ 2 = 36 * k₀ * R ^ 2 * √D := by
    have := Real.sq_sqrt (mul_nonneg hk0 (Real.sqrt_nonneg D))
    calc _ = 36 * R ^ 2 * √(k₀ * √D) ^ 2 := by ring
      _ = _ := by rw [this]; ring
  rw [e1, e2]
  have e3 : mass φ * (36 * k₀ * R ^ 2 * √D) ≤ P₀ * (36 * k₀ * R ^ 2 * √D) := by gcongr
  have e4 : mass φ * (9 * G₀ ^ 2 * δ ^ 2 * D) ≤ P₀ * (9 * G₀ ^ 2 * δ ^ 2 * D) := by gcongr
  linarith

end LandauDrag.DriftProof
