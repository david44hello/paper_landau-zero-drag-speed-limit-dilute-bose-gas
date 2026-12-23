-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DriftFixed

@[expose] public section

/-!
# From the gas to the local estimates

The vectors `√N Ω` and `√N G` satisfy the local bounds: the density is constant by translation
invariance, the kinetic energy and the energy of the test are shared equally between the particles,
and the total depletion controls the distance of `√N Ω` from functions of the other particles.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DriftProof

open LinearAux Ground StaticProof

/-! ### Relabelling the particles -/

section Relabel

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

omit [Fact (0 < L)] in
theorem pderiv_relabel {Φ : Config L N → ℂ}
    (h : ∀ (σ : Equiv.Perm (Fin N)) (x : Config L N), Φ (fun i => x (σ i)) = Φ x)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) (b : Fin 3) (x : Config L N) :
    pderiv Φ i b (fun j => x (σ j)) = pderiv Φ (σ i) b x := by
  unfold pderiv
  congr 1
  funext t
  refine (congrArg Φ ?_).trans (h σ _)
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hj,
      Pi.single_eq_of_ne fun hc => hj (σ.injective hc)]

/-- Relabelling the particles permutes the derivatives. -/
theorem relabel_grad {I : Interaction} {w : GraphSpace L N} (hw : w ∈ formDomain L I N)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) (b : Fin 3) :
    relabel volume N σ (w (.grad i b)) = w (.grad (σ i) b) := by
  obtain ⟨u, Φ, hu, hlim⟩ := exists_seq_of_mem hw
  refine tendsto_nhds_unique (((relabel volume N σ).continuous.tendsto _).comp
    (tendsto_component hlim (.grad i b))) ((tendsto_component hlim (.grad (σ i) b)).congr fun n => ?_)
  ext1
  filter_upwards [relabel_coe volume N σ (u n (.grad i b)), (hu n).2.2.1 (σ i) b,
    (measurePreserving_relabel volume N σ).quasiMeasurePreserving.ae ((hu n).2.2.1 i b)]
    with x a1 a2 a3
  rw [Function.comp_apply, a1, a2, a3, pderiv_relabel (hu n).1.symmetric]

theorem isBosonic_form {I : Interaction} {w : GraphSpace L N} (hw : w ∈ formDomain L I N) :
    IsBosonic volume (w .value) :=
  isBosonic_of_mem (I := I) (Submodule.le_topologicalClosure _ ⟨⟨w, hw⟩, rfl⟩)

end Relabel

variable {K : ℝ} [Fact (0 < K)] {M : ℕ}

theorem sum_grad {I : Interaction} {w : GraphSpace K (M + 1)} (hw : w ∈ formDomain K I (M + 1))
    (b : Fin 3) : ∑ i, ‖w (.grad i b)‖ ^ 2 = (M + 1) * ‖w (.grad 0 b)‖ ^ 2 := by
  have h1 : ∀ i, ‖w (.grad i b)‖ ^ 2 = ‖w (.grad 0 b)‖ ^ 2 := fun i => by
    rw [← norm_relabel volume (Equiv.swap 0 i) (w (.grad 0 b)), relabel_grad hw, Equiv.swap_apply_left]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

theorem sqrt_mul_cast (M : ℕ) :
    ((√(M + 1 : ℝ) : ℝ) : ℂ) * ((√(M + 1 : ℝ) : ℝ) : ℂ) = ((M + 1 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]

theorem norm_root_smul (Ψ : H (L := K) (M + 1)) :
    ‖((√(M + 1 : ℝ) : ℝ) : ℂ) • Ψ‖ ^ 2 = (M + 1) * ‖Ψ‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

/-! ### The state -/

theorem norm_one_sq : ‖(one : Lp ℂ 2 (volume : Measure (Torus K)))‖ ^ 2 = K ^ 3 := by
  have h1 : ((‖(one : Lp ℂ 2 (volume : Measure (Torus K)))‖ ^ 2 : ℝ) : ℂ) = ((K ^ 3 : ℝ) : ℂ) := by
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (one : Lp ℂ 2 (volume : Measure (Torus K)))
    rw [L2.inner_def] at h2
    have h3 : ∫ x, ⟪one (K := K) x, one (K := K) x⟫_ℂ = ((K ^ 3 : ℝ) : ℂ) := by
      rw [← Part1Proof.volume_torus (L := K)]
      calc _ = ∫ _ : Torus K, (1 : ℂ) := by
            refine integral_congr_ae ?_
            filter_upwards [one_coe (K := K)] with x hx
            rw [hx]; simp
        _ = _ := by rw [integral_const]; simp
    rw [h3] at h2
    rw [h2]; push_cast; rfl
  exact_mod_cast h1

/-- The occupation of the constant orbital. -/
theorem occ_const {Ω : H (L := K) (M + 1)} (hb : IsBosonic volume Ω) :
    (occMean (constMode K) Ω).toReal = (M + 1) * ((K ^ 3)⁻¹ * ‖avg Ω‖ ^ 2) := by
  have hK : 0 < K := Fact.out
  have h1 : constMode K = (((√(K ^ 3))⁻¹ : ℝ) : ℂ) • one := by
    have hm : MemLp (fun _ : Torus K => (((√(K ^ 3))⁻¹ : ℝ) : ℂ)) 2 volume := memLp_const _
    ext1
    filter_upwards [toL2_coe hm, Lp.coeFn_smul (((√(K ^ 3))⁻¹ : ℝ) : ℂ) (one (K := K)),
      one_coe (K := K)] with x a1 a2 a3
    rw [constMode, a1, a2, Pi.smul_apply, a3, smul_eq_mul, mul_one]
  change (‖ann volume (constMode K) M Ω‖ₑ ^ 2).toReal = _
  rw [enorm_sq_eq_ofReal, ENNReal.toReal_ofReal (sq_nonneg _), h1, ann_smul,
    _root_.smul_apply, ann_of_isBosonic _ _ _ hb, norm_smul, norm_smul, RCLike.norm_conj,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow,
    Real.sq_sqrt (by positivity)]
  change _ * (_ * ‖avg Ω‖ ^ 2) = _
  ring

/-- The distance of a vector from the functions of the other particles. -/
theorem norm_sub_mean (Ψ : H (L := K) (M + 1)) :
    ‖Ψ - emb ((((K ^ 3)⁻¹ : ℝ) : ℂ) • avg Ψ)‖ ^ 2 = ‖Ψ‖ ^ 2 - (K ^ 3)⁻¹ * ‖avg Ψ‖ ^ 2 := by
  have hK : 0 < K := Fact.out
  have h1 : ‖emb (avg Ψ)‖ ^ 2 = K ^ 3 * ‖avg Ψ‖ ^ 2 := by
    rw [emb, norm_tensorWith, mul_pow, norm_one_sq]
  have h2 : ⟪Ψ, emb (avg Ψ)⟫_ℂ = ((‖avg Ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, ← inner_avg, inner_self_eq_norm_sq_to_K]
    push_cast
    simp
  rw [map_smul, @norm_sub_sq ℂ, inner_smul_right, h2, norm_smul, mul_pow, h1, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← Complex.ofReal_mul]
  change _ - 2 * (((K ^ 3)⁻¹ * ‖avg Ψ‖ ^ 2 : ℝ) : ℂ).re + _ = _
  rw [Complex.ofReal_re]
  field_simp
  ring

/-- **The local bounds for `√N Ω`.** -/
theorem state_of_ground {I : Interaction} (hI : I.Regular K (M + 1)) {Ω : H (L := K) (M + 1)}
    (hΩ : IsPositiveGround I Ω) {ω : GraphSpace K (M + 1)} (hω : ω ∈ formDomain K I (M + 1))
    (hωΩ : ω .value = Ω) {D κ m : ℝ} (hD : 1 ≤ D) (hDN : D = ((M + 1 : ℕ) : ℝ) / K ^ 3)
    (hE : groundEnergy K I (M + 1) ≤ κ * ((M + 1 : ℕ) : ℝ))
    (hm : D * (1 - (occMean (constMode K) Ω).toReal / ((M + 1 : ℕ) : ℝ)) ≤ m) :
    State D κ m (((√(M + 1 : ℝ) : ℝ) : ℂ) • Ω)
      (fun b => ((√(M + 1 : ℝ) : ℝ) : ℂ) • ω (.grad 0 b))
      ((((K ^ 3)⁻¹ : ℝ) : ℂ) • avg (((√(M + 1 : ℝ) : ℝ) : ℂ) • Ω)) := by
  have hK : 0 < K := Fact.out
  have hinv : ∀ y : Torus K, translate y Ω = Ω := translate_ground hI hΩ.1
  obtain ⟨⟨hnorm, ω', hω', hω'Ω, hmin⟩, hpos⟩ := hΩ
  obtain rfl : ω' = ω := CurrentProof.form_ext hω' hω (hω'Ω.trans hωΩ.symm)
  subst hωΩ
  push_cast at hDN hE hm
  set r : ℂ := ((√(M + 1 : ℝ) : ℝ) : ℂ) with hr
  have hgr : ∀ (y : Torus K) (b : Fin 3), translate y (ω' (.grad 0 b)) = ω' (.grad 0 b) := fun y b => by
    have h1 : Evo.graphShift y ω' = ω' :=
      CurrentProof.form_ext (Evo.graphShift_mem y hω) hω (hinv y)
    exact congrArg (fun w : GraphSpace K (M + 1) => w (.grad 0 b)) h1
  have hsinv : ∀ y : Torus K, translate y (r • ω' .value) = r • ω' .value := fun y => by
    rw [map_smul, hinv y]
  have hreal : ∀ᵐ x ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))),
      ((ω' .value x).re : ℂ) = ω' .value x := by
    filter_upwards [hpos] with x hx
    exact Complex.ext rfl (by simp [hx.2])
  have hrr : ∀ Ψ : H (L := K) (M + 1),
      (∀ᵐ x ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))),
        ((Ψ x).re : ℂ) = Ψ x) →
      ∀ᵐ x ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))),
        conj ((r • Ψ : H (L := K) (M + 1)) x) = (r • Ψ : H (L := K) (M + 1)) x := fun Ψ h => by
    filter_upwards [h, Lp.coeFn_smul r Ψ] with x a1 a2
    rw [a2, Pi.smul_apply, smul_eq_mul, map_mul, hr, Complex.conj_ofReal, ← a1, Complex.conj_ofReal]
  refine ⟨hD, fun p => ?_, fun p b => ?_, fun p => ?_, hrr _ hreal, fun b => hrr _ (grad_real hI hω hreal 0 b),
    fun b => (vder_form hω b).smul r⟩
  · rw [loc_invariant p hsinv, norm_root_smul, hnorm, hDN]
    refine le_of_eq ?_
    field_simp
  · rw [loc_invariant p fun y => by rw [map_smul, hgr y b], norm_root_smul, ← sum_grad hω b]
    have h1 : ∑ i, ‖ω' (.grad i b)‖ ^ 2 ≤ κ * (M + 1) := by
      refine le_trans ?_ hE
      rw [← Evo.formEnergy_ground hω hnorm hmin, formEnergy]
      refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
      exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
        (f := fun a => ‖ω' (.grad i a)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    calc mass p * ((K ^ 3)⁻¹ * ∑ i, ‖ω' (.grad i b)‖ ^ 2) ≤ mass p * ((K ^ 3)⁻¹ * (κ * (M + 1))) := by
          have := mass_nonneg p
          gcongr
      _ = κ * D * mass p := by rw [hDN]; ring
  · have h2 : ∀ y : Torus K, translate y (r • ω' .value - emb ((((K ^ 3)⁻¹ : ℝ) : ℂ) • avg (r • ω' .value))) =
        r • ω' .value - emb ((((K ^ 3)⁻¹ : ℝ) : ℂ) • avg (r • ω' .value)) := fun y => by
      rw [map_sub, hsinv y, translate_emb, map_smul, translate_avg, hsinv y]
    rw [loc_invariant p h2, norm_sub_mean, norm_root_smul, hnorm, mul_comm]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) hm) (mass_nonneg p)
    have h3 : ‖avg (r • ω' .value)‖ ^ 2 = (M + 1) * ‖avg (ω' .value)‖ ^ 2 := by
      rw [map_smul, norm_smul, mul_pow, hr, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    rw [h3, occ_const (isBosonic_form hω), hDN]
    field_simp

/-! ### The test -/

/-- The bounded factor of a bounded multiple can be chosen measurable. -/
def ratio (C : ℝ) (G Ω : H (L := K) (M + 1)) (x : Config K (M + 1)) : ℂ :=
  if ‖G x / Ω x‖ ≤ C then G x / Ω x else 0

theorem norm_ratio_le {C : ℝ} (hC : 0 ≤ C) (G Ω : H (L := K) (M + 1)) (x : Config K (M + 1)) :
    ‖ratio C G Ω x‖ ≤ C := by
  rw [ratio]
  split_ifs with h
  · exact h
  · rw [norm_zero]; exact hC

theorem bm_ratio {C : ℝ} (hC : 0 ≤ C) (G Ω : H (L := K) (M + 1)) : BM (ratio C G Ω) := by
  refine ⟨?_, C, norm_ratio_le hC G Ω⟩
  have h1 := (Lp.stronglyMeasurable G).measurable.div (Lp.stronglyMeasurable Ω).measurable
  exact Measurable.ite (measurableSet_le h1.norm measurable_const) h1 measurable_const

theorem ratio_mul {C : ℝ} {G Ω : H (L := K) (M + 1)} {F : Config K (M + 1) → ℂ}
    (hF : ∀ x, ‖F x‖ ≤ C) (hG : (G : Config K (M + 1) → ℂ) =ᵐ[Measure.pi fun _ : Fin (M + 1) => volume]
      fun x => F x * Ω x) :
    (G : Config K (M + 1) → ℂ) =ᵐ[Measure.pi fun _ : Fin (M + 1) => volume]
      fun x => ratio C G Ω x * Ω x := by
  filter_upwards [hG] with x hx
  by_cases h0 : Ω x = 0
  · rw [hx, h0, mul_zero, mul_zero]
  · have h1 : G x / Ω x = F x := by rw [hx, mul_div_cancel_right₀ _ h0]
    rw [ratio, h1, ite_eq_left (hF x), hx]

theorem ratio_relabel {C : ℝ} {G Ω : H (L := K) (M + 1)} (hG : IsBosonic volume G)
    (hΩ : IsBosonic volume Ω) (σ : Equiv.Perm (Fin (M + 1))) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))),
      ratio C G Ω (fun i => x (σ i)) = ratio C G Ω x := by
  have h1 := relabel_coe volume (M + 1) σ G
  have h2 := relabel_coe volume (M + 1) σ Ω
  rw [hG σ] at h1
  rw [hΩ σ] at h2
  filter_upwards [h1, h2] with x a1 a2
  rw [ratio, ratio, a1, a2]

/-- **The local bounds for `√N G`.** -/
theorem test_of_bounded {I : Interaction} (hI : I.Regular K (M + 1)) {Ω : H (L := K) (M + 1)}
    (hΩ : IsPositiveGround I Ω) {ω : GraphSpace K (M + 1)} (hω : ω ∈ formDomain K I (M + 1))
    (hωΩ : ω .value = Ω) {g : GraphSpace K (M + 1)} (hg : g ∈ formDomain K I (M + 1)) {C : ℝ}
    (hC : 0 ≤ C) {F : Config K (M + 1) → ℂ} (hF : ∀ x, ‖F x‖ ≤ C)
    (hgF : (g .value : Config K (M + 1) → ℂ) =ᵐ[Measure.pi fun _ : Fin (M + 1) => volume]
      fun x => F x * Ω x)
    (hE : formEnergy g - groundEnergy K I (M + 1) * ‖g .value‖ ^ 2 ≤ C) :
    Test C (((√(M + 1 : ℝ) : ℝ) : ℂ) • Ω) (fun b => ((√(M + 1 : ℝ) : ℝ) : ℂ) • ω (.grad 0 b))
      (bm_ratio hC (g .value) Ω) (((√(M + 1 : ℝ) : ℝ) : ℂ) • g .value)
      (fun b => ((√(M + 1 : ℝ) : ℝ) : ℂ) • g (.grad 0 b)) := by
  obtain ⟨⟨hnorm, ω', hω', hω'Ω, hmin⟩, hpos⟩ := hΩ
  obtain rfl : ω' = ω := CurrentProof.form_ext hω' hω (hω'Ω.trans hωΩ.symm)
  subst hωΩ
  have hbg := isBosonic_form hg
  have hbω := isBosonic_form hω
  set F₀ := ratio C (g .value) (ω' .value) with hF₀
  have hB : BM F₀ := bm_ratio hC (g .value) (ω' .value)
  have hval := ratio_mul hF hgF
  refine ⟨norm_ratio_le hC _ _, ?_, fun b => ?_, fun b => (vder_form hg b).smul _⟩
  · rw [map_smul]
    congr 1
    ext1
    filter_upwards [hval, mulOp_coe hB (ω' .value)] with x a1 a2
    rw [a1, a2]
  · have hpos' : ∀ᵐ x ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))),
        0 ≤ (ω' .value x).re ∧ ((ω' .value x).re : ℂ) = ω' .value x := by
      filter_upwards [hpos] with x hx
      exact ⟨hx.1, Complex.ext rfl (by simp [hx.2])⟩
    have e1 : ∑ i, ∑ a, ∫ x, ‖g (.grad i a) x - F₀ x * ω' (.grad i a) x‖ ^ 2
        ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) =
        formEnergy g - formEnergy ω' * ‖g .value‖ ^ 2 :=
      (energy_identity hI hω hnorm hmin hpos' hg (norm_ratio_le hC _ _) hval).2
    rw [Evo.formEnergy_ground hω hnorm hmin] at e1
    have e2 : ∀ i a, ∫ x, ‖g (.grad i a) x - F₀ x * ω' (.grad i a) x‖ ^ 2
        ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) =
        ‖g (.grad 0 a) - mulOp F₀ hB (ω' (.grad 0 a))‖ ^ 2 := fun i a => by
      have r1 : relabel volume (M + 1) (Equiv.swap 0 i)
          (g (.grad 0 a) - mulOp F₀ hB (ω' (.grad 0 a))) =
          g (.grad i a) - mulOp F₀ hB (ω' (.grad i a)) := by
        have r2 : relabel volume (M + 1) (Equiv.swap 0 i) (mulOp F₀ hB (ω' (.grad 0 a))) =
            mulOp F₀ hB (relabel volume (M + 1) (Equiv.swap 0 i) (ω' (.grad 0 a))) := by
          ext1
          filter_upwards [relabel_coe volume (M + 1) (Equiv.swap 0 i) (mulOp F₀ hB (ω' (.grad 0 a))),
            mulOp_coe hB (relabel volume (M + 1) (Equiv.swap 0 i) (ω' (.grad 0 a))),
            relabel_coe volume (M + 1) (Equiv.swap 0 i) (ω' (.grad 0 a)),
            (measurePreserving_relabel volume (M + 1) (Equiv.swap 0 i)).quasiMeasurePreserving.ae
              (mulOp_coe hB (ω' (.grad 0 a))),
            ratio_relabel (C := C) hbg hbω (Equiv.swap 0 i)] with x a1 a2 a3 a4 a5
          have a5' : F₀ (fun j => x (Equiv.swap 0 i j)) = F₀ x := a5
          rw [a1, a2, a3, a4, a5']
        rw [map_sub, r2, relabel_grad hg, relabel_grad hω, Equiv.swap_apply_left]
      rw [← norm_relabel volume (Equiv.swap 0 i) (g (.grad 0 a) - mulOp F₀ hB (ω' (.grad 0 a))), r1,
        norm_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (g (.grad i a)) (mulOp F₀ hB (ω' (.grad i a))),
        mulOp_coe hB (ω' (.grad i a))] with x a1 a2
      rw [a1, Pi.sub_apply, a2]
    simp only [e2] at e1
    rw [map_smul, ← smul_sub, norm_root_smul]
    refine le_trans ?_ (e1.le.trans hE)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun a => ‖g (.grad 0 a) - mulOp F₀ hB (ω' (.grad 0 a))‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b)) (by positivity)

/-! ### The drift and the local means -/

theorem drift_eq {I : Interaction} {ω : GraphSpace K (M + 1)} (hω : ω ∈ formDomain K I (M + 1))
    {G : H (L := K) (M + 1)} (hG : IsBosonic volume G) (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    drift D f G ω = (((√D)⁻¹ : ℝ) : ℂ) * ∑ b, ⟪((√(M + 1 : ℝ) : ℝ) : ℂ) • G,
      mulF (perC K (isTest_partialD b hf)) (((√(M + 1 : ℝ) : ℝ) : ℂ) • ω (.grad 0 b))⟫_ℂ := by
  rw [drift]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∀ i, ⟪G, mulVec (fun x => (periodize (partialD b f) (x i) : ℂ)) (ω (.grad i b))⟫_ℂ =
      ⟪G, mulF (perC K (isTest_partialD b hf)) (ω (.grad 0 b))⟫_ℂ := fun i => by
    rw [← relabel_inner volume (Equiv.swap 0 i) G (mulF (perC K (isTest_partialD b hf)) (ω (.grad 0 b))),
      hG]
    congr 1
    ext1
    have h2 := relabel_coe volume (M + 1) (Equiv.swap 0 i) (ω (.grad 0 b))
    rw [relabel_grad hω, Equiv.swap_apply_left] at h2
    filter_upwards [Evo.mulVec_coe (CurrentProof.pointC (isTest_partialD b hf) i).continuous (ω (.grad i b)),
      relabel_coe volume (M + 1) (Equiv.swap 0 i) (mulF (perC K (isTest_partialD b hf)) (ω (.grad 0 b))),
      h2, (measurePreserving_relabel volume (M + 1) (Equiv.swap 0 i)).quasiMeasurePreserving.ae
        (mulF_coe (perC K (isTest_partialD b hf)) (ω (.grad 0 b)))] with x a1 a2 a3 a4
    refine a1.trans ?_
    rw [a2, a4, Equiv.swap_apply_left, a3]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_ofReal,
    sqrt_mul_cast]
  push_cast; ring

theorem annN_eq {Φ : H (L := K) (M + 1)} (hΦ : IsBosonic volume Φ) {h : (Fin 3 → ℝ) → ℝ}
    (hh : IsTest h) :
    annN (orbital K h) Φ = avg (mulF (perC K hh) (((√(M + 1 : ℝ) : ℝ) : ℂ) • Φ)) := by
  change ann volume (orbital K h) M Φ = _
  rw [ann_of_isBosonic _ _ _ hΦ, map_smul, map_smul]
  congr 1
  refine ext_inner_left ℂ fun θ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_avg, ← inner_mulF]
  congr 1
  ext1
  have ho : (orbital K h : Torus K → ℂ) =ᵐ[volume] fun x => (periodize h x : ℂ) := testOrbital_coe hh
  filter_upwards [tensorWith_coe volume M (orbital K h) θ, mulF_coe (perC K hh) (emb θ), emb_coe θ,
    (FreeTensor.head_quasi volume M).ae ho] with x a1 a2 a3 a4
  rw [a1, a2, a3, a4]
  rfl

theorem negLaplace_perC {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    perC K (isTest_negLaplace hf) =
      -∑ b, perC K (isTest_partialD b (isTest_partialD b hf)) := by
  ext v
  rw [ContinuousMap.neg_apply, ContinuousMap.sum_apply]
  change periodize (negLaplace f) v = -∑ b, periodize (partialD b (partialD b f)) v
  simp only [periodize]
  rw [← Summable.tsum_finsetSum fun b _ =>
    summable_periodize (isTest_partialD b (isTest_partialD b hf)) v, ← tsum_neg]
  rfl

theorem inner_means {Ω G : H (L := K) (M + 1)} (hΩ : IsBosonic volume Ω) (hG : IsBosonic volume G)
    (D : ℝ) {χ f : (Fin 3 → ℝ) → ℝ} (hχ : IsTest χ) (hf : IsTest f) :
    ⟪localMean D χ G, annN (orbital K (negLaplace f)) Ω⟫_ℂ = (((√D)⁻¹ : ℝ) : ℂ) *
      ⟪avg (mulF (perC K hχ) (((√(M + 1 : ℝ) : ℝ) : ℂ) • G)),
        avg (mulF (perC K (isTest_negLaplace hf)) (((√(M + 1 : ℝ) : ℝ) : ℂ) • Ω))⟫_ℂ := by
  rw [localMean, annN_eq hG hχ, annN_eq hΩ (isTest_negLaplace hf), inner_smul_left,
    Complex.conj_ofReal]

end LandauDrag.DriftProof
