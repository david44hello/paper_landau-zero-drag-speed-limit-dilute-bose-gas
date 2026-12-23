-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.CurrentIdentity

@[expose] public section

/-!
# The mean of the density field in the ground state

The integral of a periodised test over the torus is the integral of the test. A ground vector is
invariant under simultaneous translations, so the centred density field has mean zero.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.WorkProof

open StaticProof

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-! ### Unfolding -/

theorem rep_mem_Ico (x : AddCircle L) : rep x ∈ Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L) :=
  (AddCircle.equivIco L (-(1 / 2)) x).2

theorem rep_of_mem {t : ℝ} (ht : t ∈ Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L)) :
    rep (t : AddCircle L) = t := by
  have hL : 0 < L := Fact.out
  obtain ⟨n, hn⟩ := Evo.exists_rep (L := L) t
  have h1 := rep_mem_Ico (t : AddCircle L)
  rw [hn] at h1
  have h2 : |(n : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, ht.1, ht.2]
  have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [hn, h3]; simp

theorem measurePreserving_rep :
    MeasurePreserving (rep : AddCircle L → ℝ) volume
      (volume.restrict (Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L))) := by
  have h1 := AddCircle.measurePreserving_mk L (-(1 / 2))
  refine ⟨measurable_rep, ?_⟩
  rw [← h1.map_eq, Measure.map_map measurable_rep h1.measurable,
    ← Measure.restrict_congr_set (μ := (volume : Measure ℝ)) Ico_ae_eq_Ioc]
  have h2 : (rep ∘ ((↑) : ℝ → AddCircle L)) =ᵐ[volume.restrict
      (Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L))] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact rep_of_mem ht
  rw [Measure.map_congr h2, Measure.map_id]

/-- The translate by `L z` of the cube of side `L` that contains the representatives. -/
def cubeAt (L : ℝ) (z : Fin 3 → ℤ) : Set (Fin 3 → ℝ) :=
  Set.univ.pi fun a => Set.Ico (-(1 / 2) + L * z a) (-(1 / 2) + L * z a + L)

omit [Fact (0 < L)] in
theorem mem_cubeAt {z : Fin 3 → ℤ} {v : Fin 3 → ℝ} : v ∈ cubeAt L z ↔
    ∀ a, -(1 / 2) + L * z a ≤ v a ∧ v a < -(1 / 2) + L * z a + L := by
  simp [cubeAt, Set.mem_pi]

omit [Fact (0 < L)] in
theorem measurableSet_cubeAt (z : Fin 3 → ℤ) : MeasurableSet (cubeAt L z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem measurePreserving_rep3 :
    MeasurePreserving (fun (x : Torus L) a => rep (x a)) volume
      (volume.restrict (cubeAt L 0)) := by
  have h := measurePreserving_pi (fun _ : Fin 3 => (volume : Measure (AddCircle L)))
    (fun _ : Fin 3 => volume.restrict (Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L)))
    (f := fun _ => rep) fun _ => measurePreserving_rep
  rw [← Measure.restrict_pi_pi] at h
  have h0 : cubeAt L 0 = Set.univ.pi fun _ => Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L) := by
    simp [cubeAt]
  rw [h0]
  exact h

theorem iUnion_cubeAt : ⋃ z, cubeAt L z = Set.univ := by
  refine Set.eq_univ_of_forall fun v => Set.mem_iUnion.2 ?_
  choose n hn using fun a => Evo.exists_rep (L := L) (v a)
  refine ⟨fun a => -n a, mem_cubeAt.2 fun a => ?_⟩
  have h1 := rep_mem_Ico (v a : AddCircle L)
  rw [hn] at h1
  push_cast
  constructor <;> linarith [h1.1, h1.2]

theorem disjoint_cubeAt : Pairwise (Function.onFun Disjoint (cubeAt L)) := by
  have hL : 0 < L := Fact.out
  intro z z' hz
  refine Set.disjoint_left.2 fun v hv hv' => hz (funext fun a => ?_)
  have h1 := mem_cubeAt.1 hv a
  have h2 := mem_cubeAt.1 hv' a
  have h3 : |((z a - z' a : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h4 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3 : |z a - z' a| < 1)
  linarith

omit [Fact (0 < L)] in
theorem integral_cube_shift (g : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℤ) :
    ∫ v in cubeAt L 0, g (fun a => v a + L * z a) = ∫ v in cubeAt L z, g v := by
  rw [← integral_indicator (measurableSet_cubeAt _), ← integral_indicator (measurableSet_cubeAt _),
    ← integral_sub_right_eq_self _ fun a => L * (z a : ℝ)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h1 : v - (fun a => L * (z a : ℝ)) ∈ cubeAt L 0 ↔ v ∈ cubeAt L z := by
    simp only [mem_cubeAt, Pi.sub_apply, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
    refine forall_congr' fun a => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only
  by_cases h : v ∈ cubeAt L z
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h1.2 h)]
    congr 1
    funext a
    simp
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt h1.1 h)]

/-- **Unfolding**: the integral of a periodised test. -/
theorem integral_periodize {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    ∫ x : Torus L, periodize g x = ∫ v, g v := by
  obtain ⟨R, hR⟩ := hg.exists_radius
  have hp := measurePreserving_rep3 (L := L)
  -- only finitely many translates meet the support
  have hK : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.Icc (-(1 / 2) : ℝ) (-(1 / 2) + L)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hfin := (Evo.locallyFinite_shift (L := L) R).finite_nonempty_inter_compact hK
  set S := hfin.toFinset with hS
  have hzero : ∀ z ∉ S, ∀ v ∈ cubeAt L 0, g (fun a => v a + L * z a) = 0 := fun z hz v hv => by
    by_contra h
    refine hz (hfin.mem_toFinset.2 ⟨v, not_lt.1 fun h' => h (hR _ h'), ?_⟩)
    refine Set.mem_univ_pi.2 fun a => ?_
    have := mem_cubeAt.1 hv a
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at this
    exact ⟨this.1, this.2.le⟩
  have hgi : Integrable g := hg.1.continuous.integrable_of_hasCompactSupport hg.2
  have hcont : Continuous fun v : Fin 3 → ℝ => ∑' z : Fin 3 → ℤ, g fun a => v a + L * z a := by
    have h1 : (fun v : Fin 3 → ℝ => ∑' z : Fin 3 → ℤ, g fun a => v a + L * z a) =
        fun v => periodize (L := L) g (toTorus v) := funext fun v => (Evo.periodize_toTorus g v).symm
    rw [h1]
    exact (Evo.contDiff_periodize' hg).continuous
  calc ∫ x : Torus L, periodize g x
      = ∫ v in cubeAt L 0, ∑' z : Fin 3 → ℤ, g fun a => v a + L * z a := by
        rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hcont.aestronglyMeasurable]
        rfl
    _ = ∫ v in cubeAt L 0, ∑ z ∈ S, g fun a => v a + L * z a :=
        setIntegral_congr_fun (measurableSet_cubeAt _) fun v hv =>
          tsum_eq_sum fun z hz => hzero z hz v hv
    _ = ∑ z ∈ S, ∫ v in cubeAt L 0, g fun a => v a + L * z a := by
        refine integral_finsetSum _ fun z _ => ?_
        have h1 : Continuous fun v : Fin 3 → ℝ => v + fun a => L * (z a : ℝ) := by fun_prop
        exact (hgi.comp_add_right fun a => L * (z a : ℝ)).integrableOn
    _ = ∑ z ∈ S, ∫ v in cubeAt L z, g v := Finset.sum_congr rfl fun z _ => integral_cube_shift g z
    _ = ∫ v, g v := by
        have h1 := hasSum_integral_iUnion (f := g) (μ := volume) (measurableSet_cubeAt (L := L))
          disjoint_cubeAt hgi.integrableOn
        rw [iUnion_cubeAt, setIntegral_univ] at h1
        refine (hasSum_sum_of_ne_finset_zero fun z hz => ?_).unique h1
        rw [← integral_cube_shift]
        exact setIntegral_eq_zero_of_forall_eq_zero fun v hv => hzero z hz v hv

/-! ### The mean -/

theorem volume_torus : (volume : Measure (Torus L)).real Set.univ = L ^ 3 := by
  have hL : 0 < L := Fact.out
  rw [measureReal_def, volume_pi, Measure.pi_univ]
  simp only [AddCircle.measure_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le]

/-- The average of the field over simultaneous translations vanishes. -/
theorem integral_field_shift {D : ℝ} (hN : D = N / L ^ 3) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g)
    (x : Config L N) : ∫ y : Torus L, field D g (x + Evo.diag N y) = 0 := by
  have hL : 0 < L := Fact.out
  have hc := Evo.continuous_periodize' (L := L) hg
  have h1 : ∀ j : Fin N, ∫ y : Torus L, periodize g (x j + y) = ∫ v, g v := fun j => by
    rw [integral_add_left_eq_self (fun y : Torus L => periodize g y) (x j), integral_periodize hg]
  have hint : ∀ j : Fin N, Integrable fun y : Torus L => periodize g (x j + y) := fun j =>
    (hc.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : (fun y : Torus L => field D g (x + Evo.diag N y)) = fun y =>
      (√D)⁻¹ * (∑ j, periodize g (x j + y) - D * ∫ v, g v) := rfl
  rw [h2, integral_const_mul, integral_sub (integrable_finsetSum _ fun j _ => hint j)
    (integrable_const _), integral_finsetSum _ fun j _ => hint j, integral_const, volume_torus]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  rw [hN]
  field_simp
  simp

/-- **The centred density field has mean zero in a ground state.** -/
theorem mean_field_ground {I : Interaction} (hI : I.Regular L N) {Ω : H (L := L) N}
    (hΩ : IsGround I Ω) {D : ℝ} (hN : D = N / L ^ 3) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) :
    (⟪Ω, fieldOp D g Ω⟫_ℂ).re = 0 := by
  have hL : 0 < L := Fact.out
  set μ : Measure (Config L N) := Measure.pi fun _ : Fin N => volume with hμ
  set G : Config L N → ℝ := field D g with hG
  have hGc : Continuous G := Evo.continuous_field D hg
  have hu : Integrable (fun x => ‖Ω x‖ ^ 2) μ := integrable_sq Ω
  have h1 : ⟪Ω, fieldOp D g Ω⟫_ℂ = ((∫ x, G x * ‖Ω x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [fieldOp_coe D hg Ω] with x hx
    rw [hx, ← smul_eq_mul (a := (field D g x : ℂ)), inner_smul_right, ← ofReal_norm_sq,
      ← Complex.ofReal_mul]
  rw [h1, Complex.ofReal_re]
  -- the mean does not change when the field is shifted
  have h2 : ∀ y : Torus L, ∫ x, G (x + Evo.diag N y) * ‖Ω x‖ ^ 2 ∂μ = ∫ x, G x * ‖Ω x‖ ^ 2 ∂μ := by
    intro y
    have h3 := Evo.translate_coe y Ω
    rw [translate_ground hI hΩ y] at h3
    have hinv : μ.IsAddRightInvariant := Measure.pi.isAddRightInvariant _
    rw [← integral_add_right_eq_self (μ := μ) (fun x => G x * ‖Ω x‖ ^ 2) (Evo.diag N y)]
    refine integral_congr_ae ?_
    filter_upwards [h3] with x hx
    rw [hx]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hGc.continuousOn
  have hint : Integrable (Function.uncurry fun (y : Torus L) (x : Config L N) =>
      G (x + Evo.diag N y) * ‖Ω x‖ ^ 2) (volume.prod μ) := by
    have hs : Continuous fun p : Torus L × Config L N => G (p.2 + Evo.diag N p.1) :=
      hGc.comp (continuous_snd.add (continuous_pi fun _ => continuous_fst))
    refine Integrable.bdd_mul (c := M) (hu.comp_snd volume) hs.aestronglyMeasurable
      (Eventually.of_forall fun p => hM _ trivial)
  have h4 := integral_integral_swap hint
  simp only [h2] at h4
  rw [integral_const, volume_torus] at h4
  have h5 : ∀ x : Config L N, ∫ y : Torus L, G (x + Evo.diag N y) * ‖Ω x‖ ^ 2 = 0 := fun x => by
    rw [integral_mul_const, integral_field_shift hN hg, zero_mul]
  simp only [h5, integral_zero, smul_eq_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_left (by positivity)

end LandauDrag.WorkProof
