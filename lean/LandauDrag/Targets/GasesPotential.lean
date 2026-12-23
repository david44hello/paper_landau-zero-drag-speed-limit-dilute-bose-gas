-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.EvolutionEmbed
public import LandauDrag.Targets.EvolutionField

@[expose] public section

/-!
# Pair potentials on the torus

The periodised pair potential is a finite sum, so the potential energy is measurable and bounded.
Its mean over the torus is at most the integral of the potential. The constant function is a trial
function and gives the bound `E₀ ≤ N² L⁻³ ∫ u`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace LandauDrag.GasFacts

variable {L : ℝ} [Fact (0 < L)] {N : ℕ} {u : (Fin 3 → ℝ) → ℝ}

/-! ### Pair potentials -/

theorem eucl_smul {c : ℝ} (hc : 0 < c) (v : Fin 3 → ℝ) : eucl (c • v) = c * eucl v := by
  simp only [eucl, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

theorem integrable_pair {u : (Fin 3 → ℝ) → ℝ} (hm : Measurable u) {b R : ℝ}
    (hb : ∀ x, |u x| ≤ b) (hR : ∀ x, R < eucl x → u x = 0) : Integrable u := by
  set s : Set (Fin 3 → ℝ) := Set.Icc (fun _ => -R) fun _ => R with hs
  have h1 : IntegrableOn u s := Measure.integrableOn_of_bounded (M := b)
    (isCompact_Icc.measure_lt_top.ne) hm.aestronglyMeasurable (Eventually.of_forall hb)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  have h2 : eucl x ≤ R := not_lt.1 fun h => hx (hR x h)
  have h3 : ∀ a, |x a| ≤ R := fun a => (Evo.abs_le_eucl x a).trans h2
  exact ⟨fun a => (abs_le.1 (h3 a)).1, fun a => (abs_le.1 (h3 a)).2⟩

theorem _root_.LandauDrag.IsPairPotential.exists_abs_le (hu : IsPairPotential u) :
    ∃ b, 0 ≤ b ∧ ∀ x, |u x| ≤ b := by
  obtain ⟨b, hb⟩ := hu.bounded
  exact ⟨b, (hu.nonneg 0).trans (hb 0), fun x => by rw [abs_of_nonneg (hu.nonneg x)]; exact hb x⟩

theorem _root_.LandauDrag.IsPairPotential.integrable (hu : IsPairPotential u) : Integrable u := by
  obtain ⟨b, -, hb⟩ := hu.exists_abs_le
  obtain ⟨R, hR⟩ := hu.range
  exact integrable_pair hu.measurable hb hR

/-- The rescaled potential is again a pair potential. -/
theorem _root_.LandauDrag.IsPairPotential.scaled (hu : IsPairPotential u) {c : ℝ} (hc : 0 < c) :
    IsPairPotential (scaled u c) where
  measurable := (hu.measurable.comp (measurable_const_smul c)).const_mul _
  bounded := by
    obtain ⟨b, hb⟩ := hu.bounded
    exact ⟨c ^ 2 * b, fun x => mul_le_mul_of_nonneg_left (hb _) (sq_nonneg c)⟩
  nonneg x := mul_nonneg (sq_nonneg c) (hu.nonneg _)
  radial x y h := by
    have h1 : eucl (c • x) = eucl (c • y) := by rw [eucl_smul hc, eucl_smul hc, h]
    change c ^ 2 * _ = c ^ 2 * _
    rw [hu.radial _ _ h1]
  range := by
    obtain ⟨R, hR⟩ := hu.range
    refine ⟨R / c, fun x hx => ?_⟩
    change c ^ 2 * u (c • x) = 0
    rw [hR _ (by rw [eucl_smul hc]; rwa [div_lt_iff₀ hc, mul_comm] at hx), mul_zero]
  nonzero h := by
    refine hu.nonzero ?_
    have hq : QuasiMeasurePreserving (fun x : Fin 3 → ℝ => c⁻¹ • x) volume volume := by
      refine ⟨measurable_const_smul _, ?_⟩
      rw [Measure.map_addHaar_smul volume (inv_ne_zero hc.ne')]
      exact Measure.smul_absolutelyContinuous
    filter_upwards [hq.ae h] with x hx
    have h1 : c ^ 2 * u (c • c⁻¹ • x) = 0 := hx
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)

/-! ### The periodised potential -/

theorem rep_mem (x : AddCircle L) : rep x ∈ Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L) :=
  (AddCircle.equivIco L (-(1 / 2)) x).2

theorem periodize_finite (hu : IsPairPotential u) :
    ∃ S : Finset (Fin 3 → ℤ), ∀ x : Torus L,
      periodize u x = ∑ z ∈ S, u fun a => rep (x a) + L * z a := by
  have hL : 0 < L := Fact.out
  obtain ⟨R, hR⟩ := hu.range
  set K : ℤ := ⌈(R + L + 1) / L⌉ with hK
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-K) K, fun x => ?_⟩
  refine tsum_eq_sum fun z hz => ?_
  by_contra hne
  refine hz (Fintype.mem_piFinset.2 fun a => ?_)
  have h1 : eucl (fun a => rep (x a) + L * z a) ≤ R := not_lt.1 fun h => hne (hR _ h)
  have h2 : |rep (x a) + L * z a| ≤ R :=
    (Evo.abs_le_eucl (fun a => rep (x a) + L * (z a : ℝ)) a).trans h1
  have h3 := rep_mem (x a)
  have h4 : |(z a : ℝ)| ≤ (R + L + 1) / L := by
    rw [le_div_iff₀ hL, ← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
    rw [abs_le] at h2 ⊢
    constructor <;> nlinarith [h3.1, h3.2, h2.1, h2.2]
  have h5 := h4.trans (Int.le_ceil _)
  rw [← hK] at h5
  rw [Finset.mem_Icc, ← abs_le]
  exact_mod_cast h5

theorem measurable_rep3 : Measurable fun (x : Torus L) (a : Fin 3) => rep (x a) :=
  Measurable.of_eval fun a => measurable_rep.comp (measurable_pi_apply a)

theorem measurable_periodize (hu : IsPairPotential u) :
    Measurable (periodize u : Torus L → ℝ) := by
  obtain ⟨S, hS⟩ := periodize_finite (L := L) hu
  rw [show (periodize u : Torus L → ℝ) = fun x => ∑ z ∈ S, u fun a => rep (x a) + L * z a from
    funext hS]
  refine Finset.measurable_sum _ fun z _ => hu.measurable.comp ?_
  exact Measurable.of_eval fun a =>
    (measurable_rep.comp (measurable_pi_apply a)).add measurable_const

theorem periodize_nonneg (hu : IsPairPotential u) (x : Torus L) : 0 ≤ periodize u x :=
  tsum_nonneg fun _ => hu.nonneg _

theorem bounded_periodize (hu : IsPairPotential u) :
    ∃ C, 0 ≤ C ∧ ∀ x : Torus L, periodize u x ≤ C := by
  obtain ⟨S, hS⟩ := periodize_finite (L := L) hu
  obtain ⟨b, hb0, hb⟩ := hu.exists_abs_le
  refine ⟨∑ _z ∈ S, b, Finset.sum_nonneg fun _ _ => hb0, fun x => ?_⟩
  rw [hS]
  exact Finset.sum_le_sum fun z _ => (le_abs_self _).trans (hb _)

theorem energyAt_nonneg (hu : IsPairPotential u) (x : Config L N) :
    0 ≤ (Interaction.potential u).energyAt x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => periodize_nonneg hu _

theorem measurable_pair_term (hu : IsPairPotential u) (i j : Fin N) :
    Measurable fun x : Config L N => periodize u (x i - x j) :=
  (measurable_periodize hu).comp ((measurable_pi_apply i).sub (measurable_pi_apply j))

theorem regular_potential_aux (hu : IsPairPotential u) :
    (Interaction.potential u).Regular L N := by
  refine ⟨?_, ?_⟩
  · change Measurable fun x : Config L N =>
      ∑ i, ∑ j ∈ Finset.Ioi i, periodize u (x i - x j)
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      measurable_pair_term hu i j
  · obtain ⟨C, -, hC⟩ := bounded_periodize (L := L) hu
    exact ⟨∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, C, fun x =>
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hC _⟩

/-! ### The mean of the periodised potential -/

variable (L) in
/-- The cube of representatives, shifted by `L z`. -/
def cubeAt (z : Fin 3 → ℤ) : Set (Fin 3 → ℝ) :=
  Set.univ.pi fun a => Set.Ico (-(1 / 2) + L * z a) (-(1 / 2) + L * z a + L)

omit [Fact (0 < L)] in
theorem measurableSet_cubeAt (z : Fin 3 → ℤ) : MeasurableSet (cubeAt L z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem disjoint_cubeAt {z w : Fin 3 → ℤ} (h : z ≠ w) : Disjoint (cubeAt L z) (cubeAt L w) := by
  have hL : 0 < L := Fact.out
  rw [Set.disjoint_left]
  intro v hv hw
  refine h (funext fun a => ?_)
  have h1 := hv a trivial
  have h2 := hw a trivial
  have h3 : (z a : ℝ) < w a + 1 := by
    have : L * z a < L * (w a + 1) := by linarith [h1.1, h2.2]
    exact lt_of_mul_lt_mul_left this hL.le
  have h4 : (w a : ℝ) < z a + 1 := by
    have : L * w a < L * (z a + 1) := by linarith [h2.1, h1.2]
    exact lt_of_mul_lt_mul_left this hL.le
  have h5 : z a < w a + 1 := by exact_mod_cast h3
  have h6 : w a < z a + 1 := by exact_mod_cast h4
  omega

theorem rep_coe {t : ℝ} (ht : t ∈ Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L)) :
    rep (t : AddCircle L) = t := by
  have h := AddCircle.equivIco_coe_eq (p := L) (a := -(1 / 2)) ht
  rw [rep, h]

theorem measurePreserving_rep3 :
    MeasurePreserving (fun (x : Torus L) a => rep (x a)) volume
      (volume.restrict (cubeAt L 0)) := by
  have h1 : MeasurePreserving (rep : AddCircle L → ℝ) volume
      (volume.restrict (Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L))) := by
    have h1 := AddCircle.measurePreserving_mk L (-(1 / 2))
    refine ⟨measurable_rep, ?_⟩
    rw [← h1.map_eq, Measure.map_map measurable_rep h1.measurable,
      ← Measure.restrict_congr_set (μ := (volume : Measure ℝ)) Ico_ae_eq_Ioc]
    have h2 : (rep ∘ ((↑) : ℝ → AddCircle L)) =ᵐ[volume.restrict
        (Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L))] id := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      exact rep_coe ht
    rw [Measure.map_congr h2, Measure.map_id]
  have h := measurePreserving_pi (fun _ : Fin 3 => (volume : Measure (AddCircle L)))
    (fun _ : Fin 3 => volume.restrict (Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L)))
    (f := fun _ => rep) fun _ => h1
  rw [← Measure.restrict_pi_pi] at h
  have h0 : cubeAt L 0 = Set.univ.pi fun _ : Fin 3 => Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + L) := by
    simp [cubeAt]
  rw [h0]
  exact h

omit [Fact (0 < L)] in
theorem integral_cube_shift (z : Fin 3 → ℤ) :
    ∫ v in cubeAt L 0, u (fun a => v a + L * z a) = ∫ v in cubeAt L z, u v := by
  rw [← integral_indicator (measurableSet_cubeAt _), ← integral_indicator (measurableSet_cubeAt _),
    ← integral_add_right_eq_self ((cubeAt L z).indicator u) fun a => L * (z a : ℝ)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h : (v + fun a => L * (z a : ℝ)) ∈ cubeAt L z ↔ v ∈ cubeAt L 0 := by
    simp only [cubeAt, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Ico, Pi.add_apply,
      Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
    refine forall_congr' fun a => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hv : v ∈ cubeAt L 0
  · simp only [Set.indicator_of_mem hv, Set.indicator_of_mem (h.2 hv)]
    rfl
  · simp only [Set.indicator_of_notMem hv, Set.indicator_of_notMem fun h' => hv (h.1 h')]

/-- The integral of the periodised potential over the torus. -/
theorem integral_periodize_le (hu : IsPairPotential u) :
    ∫ x : Torus L, periodize u x ≤ ∫ v, u v := by
  obtain ⟨S, hS⟩ := periodize_finite (L := L) hu
  obtain ⟨b, hb0, hb⟩ := hu.exists_abs_le
  have hrep := measurePreserving_rep3 (L := L)
  have hterm : ∀ z : Fin 3 → ℤ, Measurable fun v : Fin 3 → ℝ => u fun a => v a + L * z a :=
    fun z => hu.measurable.comp (by fun_prop)
  have hfin : volume (cubeAt L 0) ≠ ⊤ := by
    rw [cubeAt, volume_pi_pi]
    exact (ENNReal.prod_lt_top fun a _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top).ne
  calc ∫ x : Torus L, periodize u x
      = ∫ x : Torus L, ∑ z ∈ S, u fun a => rep (x a) + L * z a := by simp_rw [hS]
    _ = ∫ v in cubeAt L 0, ∑ z ∈ S, u fun a => v a + L * z a := by
        rw [← hrep.map_eq, integral_map hrep.measurable.aemeasurable]
        exact (Finset.measurable_sum _ fun z _ => hterm z).aestronglyMeasurable
    _ = ∑ z ∈ S, ∫ v in cubeAt L 0, u fun a => v a + L * z a :=
        integral_finsetSum _ fun z _ => Measure.integrableOn_of_bounded (M := b) hfin
          (hterm z).aestronglyMeasurable (Eventually.of_forall fun v => hb _)
    _ = ∑ z ∈ S, ∫ v in cubeAt L z, u v := by simp_rw [integral_cube_shift]
    _ = ∫ v in ⋃ z ∈ S, cubeAt L z, u v :=
        (integral_biUnion_finset S (fun z _ => measurableSet_cubeAt z)
          (fun z _ w _ h => disjoint_cubeAt h) fun z _ => hu.integrable.integrableOn).symm
    _ ≤ ∫ v, u v := setIntegral_le_integral hu.integrable (Eventually.of_forall hu.nonneg)

/-! ### The energy of the constant function -/

theorem volume_univ_torus : (volume : Measure (Torus L)).real Set.univ = L ^ 3 := by
  have h0 : 0 ≤ L := (Fact.out : 0 < L).le
  rw [measureReal_def, volume_pi, Measure.pi_univ]
  simp [ENNReal.toReal_ofReal h0]

local instance : (volume : Measure (Torus L)).IsAddHaarMeasure :=
  inferInstanceAs (Measure.pi fun _ : Fin 3 => (volume : Measure (AddCircle L))).IsAddHaarMeasure

/-- The integral of a function of one difference. -/
theorem integral_difference {i j : Fin N} (hij : i ≠ j) {g : Torus L → ℝ} (hg : Measurable g) :
    ∫ x : Config L N, g (x i - x j) ∂Measure.pi (fun _ : Fin N => volume) =
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))).real Set.univ / L ^ 3 *
        ∫ y, g y := by
  have hL : 0 < L := Fact.out
  set μ : Measure (Config L N) :=
    Measure.pi fun _ : Fin N => (volume : Measure (Torus L)) with hμ
  let φ : Config L N →+ Torus L :=
    Pi.evalAddMonoidHom (fun _ : Fin N => Torus L) i - Pi.evalAddMonoidHom (fun _ => Torus L) j
  have hφ : ∀ x, φ x = x i - x j := fun x => rfl
  have hc : Continuous φ := (continuous_apply i).sub (continuous_apply j)
  have hs : Function.Surjective φ := fun t => ⟨Pi.single i t, by
    rw [hφ, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, sub_zero]⟩
  have hH : μ.IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure fun _ : Fin N => (volume : Measure (Torus L))
  have : (μ.map φ).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure μ φ hc hs
  have h := Measure.isAddInvariant_eq_smul_of_compactSpace (μ.map φ) (volume : Measure (Torus L))
  set c := Measure.addHaarScalarFactor (μ.map φ) (volume : Measure (Torus L)) with hcdef
  have h1 : μ.real Set.univ = c * L ^ 3 := by
    have h2 := congrArg (fun m : Measure (Torus L) => m.real Set.univ) h
    rw [measureReal_nnreal_smul_apply, volume_univ_torus, map_measureReal_apply hc.measurable
      MeasurableSet.univ, Set.preimage_univ] at h2
    exact h2
  have h3 : ∫ x : Config L N, g (x i - x j) ∂μ = ∫ y, g y ∂(μ.map φ) :=
    (integral_map hc.measurable.aemeasurable hg.aestronglyMeasurable).symm
  rw [h3, h, integral_smul_nnreal_measure, h1, mul_div_cancel_right₀ _ (by positivity)]
  rfl

theorem norm_sq_eq_integral {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (F : Lp ℂ 2 ν) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂ν := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    ((Lp.aestronglyMeasurable F).norm.pow 2)]
  have h1 : ∀ x, ENNReal.ofReal (‖F x‖ ^ 2) = ‖F x‖ₑ ^ 2 := fun x => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [h1]
  rw [← enorm_sq_eq_lintegral, ENNReal.toReal_pow, toReal_enorm]

omit [Fact (0 < L)] in
theorem isTrial_const (u : (Fin 3 → ℝ) → ℝ) :
    IsTrial (.potential u) (fun _ : Config L N => (1 : ℂ)) :=
  ⟨contDiff_const, Set.subset_univ _, fun _ _ => rfl⟩

/-- The mean of the potential energy over the configurations. -/
theorem integral_energyAt_le (hu : IsPairPotential u) :
    ∫ x : Config L N, (Interaction.potential u).energyAt x ∂Measure.pi (fun _ : Fin N => volume) ≤
      N ^ 2 * ((Measure.pi fun _ : Fin N => (volume : Measure (Torus L))).real Set.univ / L ^ 3 *
        ∫ v, u v) := by
  have hL : 0 < L := Fact.out
  set μ : Measure (Config L N) := Measure.pi fun _ : Fin N => volume with hμ
  obtain ⟨C, hC0, hC⟩ := bounded_periodize (L := L) hu
  have hint : ∀ i j : Fin N, Integrable (fun x : Config L N => periodize u (x i - x j)) μ :=
    fun i j => Integrable.of_bound (measurable_pair_term hu i j).aestronglyMeasurable C
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (periodize_nonneg hu _)]; exact hC _)
  have h0 : 0 ≤ ∫ v, u v := integral_nonneg hu.nonneg
  set b := μ.real Set.univ / L ^ 3 * ∫ v, u v with hb
  have hb0 : 0 ≤ b := by positivity
  change ∫ x : Config L N, ∑ i, ∑ j ∈ Finset.Ioi i, periodize u (x i - x j) ∂μ ≤ _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  calc ∑ i, ∫ x : Config L N, ∑ j ∈ Finset.Ioi i, periodize u (x i - x j) ∂μ
      ≤ ∑ _i : Fin N, ∑ _j : Fin N, b := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hint i j]
        calc ∑ j ∈ Finset.Ioi i, ∫ x : Config L N, periodize u (x i - x j) ∂μ
            ≤ ∑ _j ∈ Finset.Ioi i, b := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [integral_difference (Finset.mem_Ioi.1 hj).ne (measurable_periodize hu)]
              exact mul_le_mul_of_nonneg_left (integral_periodize_le hu) (by positivity)
          _ ≤ ∑ _j : Fin N, b :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hb0
    _ = N ^ 2 * b := by simp; ring

/-- The constant function bounds the ground energy. -/
theorem groundEnergy_potential_le (hu : IsPairPotential u) :
    groundEnergy L (.potential u) N ≤ N ^ 2 / L ^ 3 * ∫ v, u v := by
  have hL : 0 < L := Fact.out
  set μ : Measure (Config L N) := Measure.pi fun _ : Fin N => volume with hμ
  have hV : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  have hreg := regular_potential_aux (L := L) (N := N) hu
  obtain ⟨w, hw⟩ := exists_graph hreg (isTrial_const u)
  have h1 := Evo.groundEnergy_le (mem_formDomain_of_graph (isTrial_const u) hw)
  have h2 : ‖w .value‖ ^ 2 = μ.real Set.univ := by
    rw [norm_sq_eq_integral]
    have : ∀ᵐ x ∂μ, ‖w .value x‖ ^ 2 = 1 := by
      filter_upwards [hw.1] with x hx
      rw [hx]; simp
    rw [integral_congr_ae this]
    simp
  have h3 : ∀ i a, ‖w (.grad i a)‖ ^ 2 = 0 := fun i a => by
    rw [norm_sq_eq_integral]
    have : ∀ᵐ x ∂μ, ‖w (.grad i a) x‖ ^ 2 = 0 := by
      filter_upwards [hw.2.1 i a] with x hx
      rw [hx]; simp [pderiv]
    rw [integral_congr_ae this]
    simp
  have h4 : ‖w .pot‖ ^ 2 = ∫ x : Config L N, (Interaction.potential u).energyAt x ∂μ := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hw.2.2] with x hx
    rw [hx, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (energyAt_nonneg hu x)]
  have h5 := integral_energyAt_le (L := L) (N := N) hu
  rw [h2, formEnergy, h4] at h1
  simp only [h3, Finset.sum_const_zero, zero_add] at h1
  have h6 : groundEnergy L (.potential u) N * μ.real Set.univ ≤
      (N ^ 2 / L ^ 3 * ∫ v, u v) * μ.real Set.univ := by
    refine (h1.trans h5).trans (le_of_eq ?_)
    ring
  exact le_of_mul_le_mul_right h6 hV

/-! ### The scattering length -/

theorem scattering_pos_aux {φ : (Fin 3 → ℝ) → ℝ} {a : ℝ} (hu : IsPairPotential u)
    (h : IsScattering u φ a) : 0 < a := by
  obtain ⟨hm, h01, heq, ha⟩ := h
  have hpi := Real.pi_pos
  have hnn : ∀ y, 0 ≤ u y * φ y := fun y => mul_nonneg (hu.nonneg y) (h01 y).1
  have hint : Integrable fun y => u y * φ y := by
    obtain ⟨b, hb0, hb⟩ := hu.exists_abs_le
    obtain ⟨R, hR⟩ := hu.range
    refine integrable_pair (hu.measurable.mul hm) (b := b) (R := R) (fun x => ?_) fun x hx => ?_
    · rw [abs_of_nonneg (hnn x)]
      calc u x * φ x ≤ u x * 1 := mul_le_mul_of_nonneg_left (h01 x).2 (hu.nonneg x)
        _ ≤ b := by rw [mul_one]; exact (le_abs_self _).trans (hb x)
    · rw [hR x hx, zero_mul]
  have h0 : 0 ≤ ∫ y, u y * φ y := integral_nonneg hnn
  have ha0 : 0 ≤ a := by
    by_contra hneg
    have : 8 * Real.pi * a < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.1 hneg)
    linarith
  refine lt_of_le_of_ne ha0 fun ha0 => hu.nonzero ?_
  rw [← ha0, mul_zero] at ha
  have hae : (fun y => u y * φ y) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hnn hint).1 ha.symm
  have hone : ∀ x, φ x = 1 := fun x => by
    have h1 : ∫ y, u y * φ y / eucl (x - y) = 0 := by
      have h2 : ∀ᵐ y, u y * φ y / eucl (x - y) = 0 := by
        filter_upwards [hae] with y hy
        have h3 : u y * φ y = 0 := hy
        rw [h3, zero_div]
      rw [integral_congr_ae h2, integral_zero]
    rw [heq x, h1, mul_zero, sub_zero]
  filter_upwards [hae] with y hy
  have h3 : u y * φ y = 0 := hy
  rwa [hone, mul_one] at h3

end LandauDrag.GasFacts
