-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.GasLimit
public import LandauDrag.Targets.EvolutionField
public import LandauDrag.Targets.FreeTensor

@[expose] public section

/-!
# The dilation of the torus and the unitary map it induces

The map `x ↦ ℓ x` from the torus of side `K` to the torus of side `L = ℓ K` is an isomorphism of
compact groups. It multiplies the volume by `ℓ³`. On wave functions it gives a unitary map that
commutes with relabelling and with tensor products.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LandauDrag

variable {L K ℓ : ℝ} [Fact (0 < L)] [Fact (0 < K)] {N : ℕ}

variable (L) in
/-- The point `ℓ x` of the torus of side `L = ℓ K` for `x` on the torus of side `K`. -/
def stretch (ℓ : ℝ) (x : Torus K) : Torus L :=
  fun b => ((ℓ * rep (x b) : ℝ) : AddCircle L)

namespace Dil

/-! ### The dilation as an isomorphism of groups -/

omit [Fact (0 < L)] in
theorem stretch_toTorus (hK : L = ℓ * K) (y : Fin 3 → ℝ) :
    stretch L ℓ (toTorus y : Torus K) = toTorus fun b => ℓ * y b := by
  funext b
  obtain ⟨n, hn⟩ := Evo.exists_rep (L := K) (y b)
  change ((ℓ * rep (y b : AddCircle K) : ℝ) : AddCircle L) = ((ℓ * y b : ℝ) : AddCircle L)
  rw [hn, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by rw [zsmul_eq_mul, hK]; ring⟩

omit [Fact (0 < L)] [Fact (0 < K)] in
theorem inv_side (hℓ : 0 < ℓ) (hK : L = ℓ * K) : K = ℓ⁻¹ * L := by
  rw [hK, inv_mul_cancel_left₀ hℓ.ne']

theorem stretch_inv (hℓ : 0 < ℓ) (hK : L = ℓ * K) (x : Torus K) :
    stretch K ℓ⁻¹ (stretch L ℓ x) = x := by
  obtain ⟨y, rfl⟩ := Evo.isOpenQuotientMap_toTorus.surjective x
  rw [stretch_toTorus hK, stretch_toTorus (inv_side hℓ hK)]
  congr 1
  funext b
  rw [inv_mul_cancel_left₀ hℓ.ne']

theorem stretch_inv' (hℓ : 0 < ℓ) (hK : L = ℓ * K) (x : Torus L) :
    stretch L ℓ (stretch K ℓ⁻¹ x) = x := by
  obtain ⟨y, rfl⟩ := Evo.isOpenQuotientMap_toTorus.surjective x
  rw [stretch_toTorus (inv_side hℓ hK), stretch_toTorus hK]
  congr 1
  funext b
  rw [mul_inv_cancel_left₀ hℓ.ne']

omit [Fact (0 < L)] in
theorem stretch_add (hK : L = ℓ * K) (x y : Torus K) :
    stretch L ℓ (x + y) = stretch L ℓ x + stretch L ℓ y := by
  obtain ⟨u, rfl⟩ := Evo.isOpenQuotientMap_toTorus.surjective x
  obtain ⟨v, rfl⟩ := Evo.isOpenQuotientMap_toTorus.surjective y
  have h : (toTorus u + toTorus v : Torus K) = toTorus (u + v) := by
    funext a; simp [toTorus]
  rw [h, stretch_toTorus hK, stretch_toTorus hK, stretch_toTorus hK]
  funext a
  simp [toTorus, mul_add]

omit [Fact (0 < L)] in
theorem stretch_sub (hK : L = ℓ * K) (x y : Torus K) :
    stretch L ℓ (x - y) = stretch L ℓ x - stretch L ℓ y := by
  rw [eq_sub_iff_add_eq, ← stretch_add hK, sub_add_cancel]

omit [Fact (0 < L)] in
theorem continuous_stretch (hK : L = ℓ * K) : Continuous (stretch L ℓ : Torus K → Torus L) := by
  refine Evo.isOpenQuotientMap_toTorus.isQuotientMap.continuous_iff.2 ?_
  have h : (stretch L ℓ : Torus K → Torus L) ∘ toTorus = fun y => toTorus fun b => ℓ * y b :=
    funext fun y => stretch_toTorus hK y
  rw [h]
  exact Evo.isOpenQuotientMap_toTorus.continuous.comp (by fun_prop)

/-- The dilation of one point. -/
def stretchE (hℓ : 0 < ℓ) (hK : L = ℓ * K) : Torus K ≃ₜ+ Torus L where
  toFun := stretch L ℓ
  invFun := stretch K ℓ⁻¹
  left_inv := stretch_inv hℓ hK
  right_inv := stretch_inv' hℓ hK
  map_add' := stretch_add hK
  continuous_toFun := continuous_stretch hK
  continuous_invFun := continuous_stretch (inv_side hℓ hK)

variable (L) in
/-- The dilation of a configuration. -/
def conf (ℓ : ℝ) (x : Config K N) : Config L N := fun i => stretch L ℓ (x i)

/-- The dilation of a configuration as an isomorphism. -/
def confE (hℓ : 0 < ℓ) (hK : L = ℓ * K) (N : ℕ) : Config K N ≃ₜ+ Config L N where
  toFun := conf L ℓ
  invFun := conf K ℓ⁻¹
  left_inv x := funext fun i => stretch_inv hℓ hK (x i)
  right_inv x := funext fun i => stretch_inv' hℓ hK (x i)
  map_add' x y := funext fun i => stretch_add hK (x i) (y i)
  continuous_toFun := continuous_pi fun i => (continuous_stretch hK).comp (continuous_apply i)
  continuous_invFun :=
    continuous_pi fun i => (continuous_stretch (inv_side hℓ hK)).comp (continuous_apply i)

/-! ### The volume -/

/-- The image of a Haar measure under an isomorphism of compact groups. -/
theorem map_haar {G G' : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup G'] [TopologicalSpace G'] [IsTopologicalAddGroup G']
    [CompactSpace G'] [MeasurableSpace G'] [BorelSpace G'] (e : G ≃ₜ+ G')
    (μ : Measure G) (ν : Measure G') [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] {c : ℝ≥0∞}
    (hc : μ Set.univ = c * ν Set.univ) : μ.map e = c • ν := by
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have h := Measure.isAddInvariant_eq_smul_of_compactSpace (μ.map e) ν
  have h1 := congrArg (fun m : Measure G' => m Set.univ) h
  simp only [Measure.smul_apply] at h1
  have h0 : (μ.map e) Set.univ = c * ν Set.univ := by
    rw [Measure.map_apply (show Measurable (e : G → G') from e.continuous_toFun.measurable)
      MeasurableSet.univ, Set.preimage_univ, hc]
  rw [h0] at h1
  have h2 : c = (Measure.addHaarScalarFactor (μ.map e) ν : ℝ≥0∞) :=
    (ENNReal.mul_left_inj (NeZero.ne _) (measure_ne_top _ _)).1 h1
  rw [h, h2]
  rfl

theorem volume_torus : (volume : Measure (Torus K)) Set.univ = ENNReal.ofReal (K ^ 3) := by
  have h0 : 0 ≤ K := (Fact.out : 0 < K).le
  rw [volume_pi, Measure.pi_univ]
  simp only [AddCircle.measure_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow h0]

theorem volume_config : (Measure.pi fun _ : Fin N => (volume : Measure (Torus K))) Set.univ =
    ENNReal.ofReal ((K ^ 3) ^ N) := by
  have h0 : 0 ≤ K := (Fact.out : 0 < K).le
  rw [Measure.pi_univ]
  simp only [volume_torus, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (p := K ^ 3) (by positivity), ENNReal.ofReal_pow h0]

local instance : (volume : Measure (Torus K)).IsAddHaarMeasure :=
  inferInstanceAs (Measure.pi fun _ : Fin 3 => (volume : Measure (AddCircle K))).IsAddHaarMeasure

theorem map_stretch (hℓ : 0 < ℓ) (hK : L = ℓ * K) :
    (volume : Measure (Torus K)).map (stretchE hℓ hK) =
      ENNReal.ofReal ((√(ℓ ^ 3) ^ 2)⁻¹) • (volume : Measure (Torus L)) := by
  refine map_haar _ _ _ ?_
  rw [volume_torus, volume_torus, ← ENNReal.ofReal_mul (by positivity),
    Real.sq_sqrt (by positivity), hK]
  congr 1
  field_simp

theorem map_conf (hℓ : 0 < ℓ) (hK : L = ℓ * K) (N : ℕ) :
    (Measure.pi fun _ : Fin N => (volume : Measure (Torus K))).map (confE hℓ hK N) =
      ENNReal.ofReal (((√(ℓ ^ 3) ^ N) ^ 2)⁻¹) •
        Measure.pi fun _ : Fin N => (volume : Measure (Torus L)) := by
  refine map_haar _ _ _ ?_
  have h1 : (√(ℓ ^ 3) ^ N) ^ 2 = (ℓ ^ 3) ^ N := by
    rw [← pow_mul, mul_comm N 2, pow_mul, Real.sq_sqrt (by positivity)]
  rw [volume_config, volume_config, ← ENNReal.ofReal_mul (by positivity), h1, hK, mul_pow, mul_pow]
  congr 1
  field_simp

/-! ### The unitary map of a change of variables -/

section Pull

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

theorem quasi_of_map {e : X → Y} (he : Measurable e) {c : ℝ≥0∞} (h : μ.map e = c • ν) :
    QuasiMeasurePreserving e μ ν :=
  ⟨he, h ▸ Measure.smul_absolutelyContinuous⟩

theorem enorm_real' (c : ℝ) : ‖(c : ℂ)‖ₑ = ‖c‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

theorem lintegral_pull (e : X ≃ᵐ Y) {c : ℝ} (hc : 0 < c)
    (h : μ.map e = ENNReal.ofReal ((c ^ 2)⁻¹) • ν) (F : Y → ℂ) :
    ∫⁻ x, ‖(c : ℂ) * F (e x)‖ₑ ^ 2 ∂μ = ∫⁻ y, ‖F y‖ₑ ^ 2 ∂ν := by
  have h1 : ∀ x, ‖(c : ℂ) * F (e x)‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) * ‖F (e x)‖ₑ ^ 2 := fun x => by
    rw [enorm_mul, mul_pow, enorm_real', Real.enorm_of_nonneg hc.le,
      ENNReal.ofReal_pow hc.le]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map_equiv (fun y => ‖F y‖ₑ ^ 2) e, h, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

theorem memLp_pull (e : X ≃ᵐ Y) {c : ℝ} (h : μ.map e = ENNReal.ofReal ((c ^ 2)⁻¹) • ν)
    (F : Lp ℂ 2 ν) : MemLp (fun x => (c : ℂ) * F (e x)) 2 μ := by
  have h1 : MemLp F 2 (μ.map e) := by
    rw [h]; exact (Lp.memLp F).smul_measure ENNReal.ofReal_ne_top
  exact (h1.comp_measurePreserving ⟨e.measurable, rfl⟩).const_mul _

/-- The unitary map `F ↦ c F ∘ e`. -/
def pull (e : X ≃ᵐ Y) {c : ℝ} (hc : 0 < c) (h : μ.map e = ENNReal.ofReal ((c ^ 2)⁻¹) • ν) :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun F := (memLp_pull e h F).toLp _
  map_add' F G := by
    ext1
    filter_upwards [(memLp_pull e h (F + G)).coeFn_toLp, (memLp_pull e h F).coeFn_toLp,
      (memLp_pull e h G).coeFn_toLp, Lp.coeFn_add ((memLp_pull e h F).toLp _)
        ((memLp_pull e h G).toLp _), (quasi_of_map e.measurable h).ae (Lp.coeFn_add F G)]
      with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
  map_smul' b F := by
    ext1
    filter_upwards [(memLp_pull e h (b • F)).coeFn_toLp, (memLp_pull e h F).coeFn_toLp,
      Lp.coeFn_smul b ((memLp_pull e h F).toLp _),
      (quasi_of_map e.measurable h).ae (Lp.coeFn_smul b F)] with x h1 h2 h4 h5
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h5, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' F := by
    have h1 : ‖(memLp_pull e h F).toLp _‖ₑ ^ 2 = ‖F‖ₑ ^ 2 := by
      rw [enorm_sq_eq_lintegral, enorm_sq_eq_lintegral, ← lintegral_pull e hc h F]
      refine lintegral_congr_ae ?_
      filter_upwards [(memLp_pull e h F).coeFn_toLp] with x hx
      rw [hx]
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_enorm, toReal_enorm] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem pull_coe (e : X ≃ᵐ Y) {c : ℝ} (hc : 0 < c)
    (h : μ.map e = ENNReal.ofReal ((c ^ 2)⁻¹) • ν) (F : Lp ℂ 2 ν) :
    (pull e hc h F : X → ℂ) =ᵐ[μ] fun x => (c : ℂ) * F (e x) := (memLp_pull e h F).coeFn_toLp

theorem pull_pull (e : X ≃ᵐ Y) {c : ℝ} (hc : 0 < c)
    (h : μ.map e = ENNReal.ofReal ((c ^ 2)⁻¹) • ν) (e' : Y ≃ᵐ X) {c' : ℝ} (hc' : 0 < c')
    (h' : ν.map e' = ENNReal.ofReal ((c' ^ 2)⁻¹) • μ) (he : ∀ y, e (e' y) = y) (h1 : c' * c = 1)
    (F : Lp ℂ 2 ν) : pull e' hc' h' (pull e hc h F) = F := by
  ext1
  filter_upwards [pull_coe e' hc' h' (pull e hc h F),
    (quasi_of_map e'.measurable h').ae (pull_coe e hc h F)] with y a1 a2
  rw [a1, a2, he, ← mul_assoc, ← Complex.ofReal_mul, h1, Complex.ofReal_one, one_mul]

end Pull

/-! ### The unitary dilation -/

omit [Fact (0 < L)] [Fact (0 < K)] in
theorem factor_pos (hℓ : 0 < ℓ) (N : ℕ) : 0 < √(ℓ ^ 3) ^ N :=
  pow_pos (Real.sqrt_pos.2 (pow_pos hℓ 3)) N

/-- The dilation of wave functions, `Φ ↦ ℓ^{3N/2} Φ(ℓ ·)`. -/
def dilL (hℓ : 0 < ℓ) (hK : L = ℓ * K) (N : ℕ) : H (L := L) N →ₗᵢ[ℂ] H (L := K) N :=
  pull (confE hℓ hK N).toHomeomorph.toMeasurableEquiv (factor_pos hℓ N) (map_conf hℓ hK N)

/-- The dilation of orbitals. -/
def dilOne (hℓ : 0 < ℓ) (hK : L = ℓ * K) :
    Lp ℂ 2 (volume : Measure (Torus L)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Torus K)) :=
  pull (stretchE hℓ hK).toHomeomorph.toMeasurableEquiv
    (Real.sqrt_pos.2 (pow_pos hℓ 3)) (map_stretch hℓ hK)

theorem dilL_coe (hℓ : 0 < ℓ) (hK : L = ℓ * K) (Φ : H (L := L) N) :
    (dilL hℓ hK N Φ : Config K N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => ((√(ℓ ^ 3) ^ N : ℝ) : ℂ) * Φ (conf L ℓ x) :=
  pull_coe _ (factor_pos hℓ N) (map_conf hℓ hK N) Φ

theorem dilOne_coe (hℓ : 0 < ℓ) (hK : L = ℓ * K) (f : Lp ℂ 2 (volume : Measure (Torus L))) :
    (dilOne hℓ hK f : Torus K → ℂ) =ᵐ[volume]
      fun x => ((√(ℓ ^ 3) : ℝ) : ℂ) * f (stretch L ℓ x) :=
  pull_coe _ (Real.sqrt_pos.2 (pow_pos hℓ 3)) (map_stretch hℓ hK) f

theorem quasi_conf (hℓ : 0 < ℓ) (hK : L = ℓ * K) (N : ℕ) :
    QuasiMeasurePreserving (conf L ℓ : Config K N → Config L N)
      (Measure.pi fun _ : Fin N => volume) (Measure.pi fun _ : Fin N => volume) :=
  quasi_of_map (confE hℓ hK N).continuous.measurable (map_conf hℓ hK N)

theorem quasi_stretch (hℓ : 0 < ℓ) (hK : L = ℓ * K) :
    QuasiMeasurePreserving (stretch L ℓ : Torus K → Torus L) volume volume :=
  quasi_of_map (stretchE hℓ hK).continuous.measurable (map_stretch hℓ hK)

omit [Fact (0 < L)] [Fact (0 < K)] in
theorem factor_inv (hℓ : 0 < ℓ) (N : ℕ) : √(ℓ⁻¹ ^ 3) ^ N * √(ℓ ^ 3) ^ N = 1 := by
  rw [← mul_pow, ← Real.sqrt_mul (by positivity), ← mul_pow, inv_mul_cancel₀ hℓ.ne']
  simp

theorem dilL_inv (hℓ : 0 < ℓ) (hK : L = ℓ * K) (Φ : H (L := L) N) :
    dilL (inv_pos.2 hℓ) (inv_side hℓ hK) N (dilL hℓ hK N Φ) = Φ :=
  pull_pull _ _ _ _ _ _ (fun y => funext fun i => stretch_inv' hℓ hK (y i)) (factor_inv hℓ N) Φ

theorem dilL_inv' (hℓ : 0 < ℓ) (hK : L = ℓ * K) (Φ : H (L := K) N) :
    dilL hℓ hK N (dilL (inv_pos.2 hℓ) (inv_side hℓ hK) N Φ) = Φ :=
  pull_pull _ _ _ _ _ _ (fun y => funext fun i => stretch_inv hℓ hK (y i))
    ((mul_comm _ _).trans (factor_inv hℓ N)) Φ

/-- The dilation of wave functions as a unitary operator. -/
def dil (hℓ : 0 < ℓ) (hK : L = ℓ * K) (N : ℕ) : H (L := L) N ≃ₗᵢ[ℂ] H (L := K) N :=
  LinearIsometryEquiv.ofSurjective (dilL hℓ hK N) fun Φ => ⟨_, dilL_inv' hℓ hK Φ⟩

theorem dil_apply (hℓ : 0 < ℓ) (hK : L = ℓ * K) (Φ : H (L := L) N) :
    dil hℓ hK N Φ = dilL hℓ hK N Φ := rfl

/-! ### Relabelling, tensor products and annihilation -/

theorem dilL_relabel (hℓ : 0 < ℓ) (hK : L = ℓ * K) (σ : Equiv.Perm (Fin N)) (Φ : H (L := L) N) :
    dilL hℓ hK N (relabel volume N σ Φ) = relabel volume N σ (dilL hℓ hK N Φ) := by
  ext1
  filter_upwards [dilL_coe hℓ hK (relabel volume N σ Φ), relabel_coe volume N σ (dilL hℓ hK N Φ),
    (measurePreserving_relabel volume N σ).quasiMeasurePreserving.ae (dilL_coe hℓ hK Φ),
    (quasi_conf hℓ hK N).ae (relabel_coe volume N σ Φ)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  rfl

theorem dilL_symmetrize (hℓ : 0 < ℓ) (hK : L = ℓ * K) (Φ : H (L := L) N) :
    dilL hℓ hK N (symmetrize volume N Φ) = symmetrize volume N (dilL hℓ hK N Φ) := by
  simp only [symmetrize, FunLike.coe_smul, Pi.smul_apply, _root_.sum_apply,
    map_smul, map_sum, dilL_relabel]

theorem dilL_tensor (hℓ : 0 < ℓ) (hK : L = ℓ * K) (f : Lp ℂ 2 (volume : Measure (Torus L)))
    (Φ : H (L := L) N) :
    dilL hℓ hK (N + 1) (tensorWith volume N f Φ) =
      tensorWith volume N (dilOne hℓ hK f) (dilL hℓ hK N Φ) := by
  ext1
  filter_upwards [dilL_coe hℓ hK (tensorWith volume N f Φ),
    tensorWith_coe volume N (dilOne hℓ hK f) (dilL hℓ hK N Φ),
    (quasi_conf hℓ hK (N + 1)).ae (tensorWith_coe volume N f Φ),
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin (N + 1) => (volume : Measure (Torus K))) 0).ae
      (dilOne_coe hℓ hK f),
    (tail_quasi volume N).ae (dilL_coe hℓ hK Φ)] with x h1 h2 h3 h4 h5
  have h4' : dilOne hℓ hK f (x 0) = ((√(ℓ ^ 3) : ℝ) : ℂ) * f (stretch L ℓ (x 0)) := h4
  rw [h1, h2, h3, h4', h5]
  have h6 : Fin.tail (conf L ℓ x) = conf L ℓ (Fin.tail x) := rfl
  have h7 : conf L ℓ x 0 = stretch L ℓ (x 0) := rfl
  rw [h6, h7, _root_.pow_succ]
  push_cast
  ring

theorem dil_adjoint_tensor (hℓ : 0 < ℓ) (hK : L = ℓ * K)
    (f : Lp ℂ 2 (volume : Measure (Torus L))) (G : H (L := L) (N + 1)) :
    dil hℓ hK N ((tensorWith volume N f).adjoint G) =
      (tensorWith volume N (dilOne hℓ hK f)).adjoint (dil hℓ hK (N + 1) G) := by
  refine ext_inner_left ℂ fun F' => ?_
  obtain ⟨F, rfl⟩ := (dil hℓ hK N).surjective F'
  rw [LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, dil_apply, ← dilL_tensor, ← dil_apply,
    LinearIsometryEquiv.inner_map_map]

theorem dil_ann (hℓ : 0 < ℓ) (hK : L = ℓ * K)
    (f : Lp ℂ 2 (volume : Measure (Torus L))) (G : H (L := L) (N + 1)) :
    dil hℓ hK N (ann volume f N G) = ann volume (dilOne hℓ hK f) N (dil hℓ hK (N + 1) G) := by
  simp only [ann, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, map_smul]
  rw [dil_adjoint_tensor, dil_apply, dilL_symmetrize, ← dil_apply]

theorem dilOne_const (hℓ : 0 < ℓ) (hK : L = ℓ * K) :
    dilOne hℓ hK (constMode L) = constMode K := by
  have h1 : ∀ (M : ℝ) [Fact (0 < M)], (constMode M : Torus M → ℂ) =ᵐ[volume]
      fun _ => (((√(M ^ 3))⁻¹ : ℝ) : ℂ) := fun M _ => FreeTensor.toL2_coe (memLp_const _)
  ext1
  filter_upwards [dilOne_coe hℓ hK (constMode L), h1 K, (quasi_stretch hℓ hK).ae (h1 L)]
    with x a1 a2 a3
  rw [a1, a2, a3, ← Complex.ofReal_mul]
  congr 1
  have hK0 : 0 < K := Fact.out
  rw [hK, mul_pow, Real.sqrt_mul (by positivity)]
  have := Real.sqrt_pos.2 (pow_pos hℓ 3)
  field_simp

theorem occMean_dil (hℓ : 0 < ℓ) (hK : L = ℓ * K) (Φ : H (L := L) N) :
    occMean (constMode L) Φ = occMean (constMode K) (dil hℓ hK N Φ) := by
  cases N with
  | zero => rfl
  | succ m =>
    change ‖ann volume (constMode L) m Φ‖ₑ ^ 2 = ‖ann volume (constMode K) m _‖ₑ ^ 2
    rw [← dilOne_const hℓ hK, ← dil_ann, LinearIsometryEquiv.enorm_map]

/-- The substitution in an integral over configurations. -/
theorem integral_conf (hℓ : 0 < ℓ) (hK : L = ℓ * K) (h : Config L N → ℂ) :
    ∫ x, h x ∂Measure.pi (fun _ : Fin N => volume) =
      ∫ y, (((√(ℓ ^ 3) ^ N) ^ 2 : ℝ) : ℂ) * h (conf L ℓ y)
        ∂Measure.pi (fun _ : Fin N => (volume : Measure (Torus K))) := by
  have h1 := integral_map_equiv (μ := Measure.pi fun _ : Fin N => (volume : Measure (Torus K)))
    (confE hℓ hK N).toHomeomorph.toMeasurableEquiv h
  have h2 : (Measure.pi fun _ : Fin N => (volume : Measure (Torus K))).map
      (confE hℓ hK N).toHomeomorph.toMeasurableEquiv = _ := map_conf hℓ hK N
  rw [h2, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h1
  have h3 := factor_pos hℓ N
  rw [integral_const_mul]
  change _ = _ * ∫ y, h ((confE hℓ hK N).toHomeomorph.toMeasurableEquiv y) ∂_
  rw [← h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

theorem integral_dil (hℓ : 0 < ℓ) (hK : L = ℓ * K) (Φ : H (L := L) N) (g : Config L N → ℂ) :
    ∫ x, g x * (‖Φ x‖ ^ 2 : ℝ) ∂Measure.pi (fun _ : Fin N => volume) =
      ∫ y, g (conf L ℓ y) * (‖dil hℓ hK N Φ y‖ ^ 2 : ℝ)
        ∂Measure.pi (fun _ : Fin N => volume) := by
  rw [integral_conf hℓ hK]
  refine integral_congr_ae ?_
  filter_upwards [dilL_coe hℓ hK Φ] with y hy
  rw [dil_apply, hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (factor_pos hℓ N).le]
  push_cast
  ring

end Dil

end LandauDrag
