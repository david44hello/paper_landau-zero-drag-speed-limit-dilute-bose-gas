-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.EvolutionTranslate
public import LandauDrag.Targets.EvolutionMomentum

@[expose] public section

/-!
# The joint eigenspaces of energy and total momentum

Every energy space is the closed sum of its intersections with the momentum spaces. So the joint
eigenspaces resolve the identity on the closure of the form domain, and integrals with respect to
the joint law are sums over the joint eigenspaces.
-/

noncomputable section

open MeasureTheory Filter Topology UnitAddTorus
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Evo

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

/-! ### The translations as a representation of the unit torus -/

/-- The rescaling of the unit torus to the torus of side `L`. -/
def dilate (L : ℝ) [hL : Fact (0 < L)] (x : UnitAddTorus (Fin 3)) : Torus L :=
  fun a => AddCircle.equivAddCircle 1 L one_ne_zero hL.out.ne' (x a)

theorem dilate_coe (s : Fin 3 → ℝ) :
    dilate L (fun a => ((s a : ℝ) : UnitAddCircle)) = toTorus fun a => s a * L := by
  funext a
  rw [dilate, AddCircle.equivAddCircle_apply_mk, inv_one, one_mul]
  rfl

theorem dilate_add (x y : UnitAddTorus (Fin 3)) : dilate L (x + y) = dilate L x + dilate L y :=
  funext fun _ => map_add _ _ _

theorem dilate_zero : dilate L 0 = 0 := funext fun _ => map_zero _

theorem continuous_dilate : Continuous (dilate L) :=
  continuous_pi fun a =>
    (AddCircle.homeomorphAddCircle 1 L one_ne_zero (Fact.out : 0 < L).ne').continuous.comp
      (continuous_apply a)

/-- The translations of all particles, indexed by the unit torus. -/
def shiftRep (L : ℝ) [Fact (0 < L)] (N : ℕ) (x : UnitAddTorus (Fin 3)) :
    H (L := L) N →L[ℂ] H (L := L) N :=
  (translate (dilate L x)).toContinuousLinearMap

theorem shiftRep_apply (x : UnitAddTorus (Fin 3)) (Ψ : H (L := L) N) :
    shiftRep L N x Ψ = translate (dilate L x) Ψ := rfl

theorem isTorusRep_shift : IsTorusRep (shiftRep L N) where
  add x y v := by
    rw [shiftRep_apply, shiftRep_apply, shiftRep_apply, translate_translate, dilate_add]
  zero v := by rw [shiftRep_apply, dilate_zero, translate_zero]
  inner x u v := (translate (dilate L x)).inner_map_map u v
  cont v := (continuous_translate v).comp continuous_dilate

theorem mFourier_coe (n : Fin 3 → ℤ) (s : Fin 3 → ℝ) :
    mFourier n (fun a => ((s a : ℝ) : UnitAddCircle)) =
      Complex.exp ((∑ a, momentum L n a * (s a * L) : ℝ) * Complex.I) := by
  have hL : L ≠ 0 := (Fact.out : 0 < L).ne'
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : momentum L n a * (s a * L) = 2 * Real.pi * n a * s a := by
    rw [momentum]; field_simp
  rw [h]; push_cast; ring

theorem mem_momentumSpace {n : Fin 3 → ℤ} {Ψ : H (L := L) N} :
    Ψ ∈ momentumSpace L N n ↔ ∀ y : Fin 3 → ℝ, translate (toTorus y) Ψ =
      Complex.exp ((∑ a, momentum L n a * y a : ℝ) * Complex.I) • Ψ := by
  rw [momentumSpace, Submodule.mem_iInf]
  refine forall_congr' fun y => ?_
  rw [LinearMap.mem_ker]
  exact sub_eq_zero

theorem mem_momentumSpace_iff {n : Fin 3 → ℤ} {Ψ : H (L := L) N} :
    Ψ ∈ momentumSpace L N n ↔ ∀ x, shiftRep L N x Ψ = mFourier n x • Ψ := by
  have hL : L ≠ 0 := (Fact.out : 0 < L).ne'
  rw [mem_momentumSpace]
  constructor
  · intro h x
    choose s hs using fun a => QuotientAddGroup.mk_surjective (x a)
    obtain rfl : (fun a => ((s a : ℝ) : UnitAddCircle)) = x := funext hs
    rw [shiftRep_apply, dilate_coe, h, mFourier_coe (L := L)]
  · intro h y
    have h1 := h fun a => ((y a / L : ℝ) : UnitAddCircle)
    have h2 : (fun a => y a / L * L) = y := funext fun a => div_mul_cancel₀ _ hL
    rw [shiftRep_apply, dilate_coe, mFourier_coe (L := L)] at h1
    simp only [div_mul_cancel₀ _ hL] at h1
    exact h1

/-! ### Energy spaces -/

theorem energy_ortho (I : Interaction) : Ortho fun e : NNReal => energySpace L I N e :=
  level_ortho (one_add_pos I)

theorem hasSum_energy {I : Interaction} (hc : IsCompactOperator (resolvent L I N))
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ ranClosure (embed L I N)) :
    HasSum (fun e : NNReal => (energySpace L I N e).starProjection Ψ) Ψ := by
  have : ∀ e, CompleteSpace (level (embed L I N) (1 + groundEnergy L I N) e) := fun e =>
    inferInstanceAs (CompleteSpace (energySpace L I N e))
  exact hasSum_level (one_add_pos I) (embed_bound I) hc hΨ

theorem translate_mem_energy {I : Interaction} (y : Torus L) {e : NNReal} {Ψ : H (L := L) N}
    (hΨ : Ψ ∈ energySpace L I N e) : translate y Ψ ∈ energySpace L I N e := by
  rw [← Submodule.starProjection_eq_self_iff, ← translate_proj,
    Submodule.starProjection_eq_self_iff.2 hΨ]

/-- The joint eigenspaces. -/
abbrev jointSpace (L : ℝ) [Fact (0 < L)] (I : Interaction) (N : ℕ) (p : NNReal × (Fin 3 → ℤ)) :
    Submodule ℂ (H (L := L) N) := energySpace L I N p.1 ⊓ momentumSpace L N p.2

theorem joint_ortho (I : Interaction) : Ortho (jointSpace L I N) := by
  rintro ⟨e, n⟩ ⟨f, m⟩ h x hx y hy
  by_cases hef : e = f
  · have hnm : n ≠ m := fun hnm => h (by rw [hef, hnm])
    exact isTorusRep_shift.ortho hnm (mem_momentumSpace_iff.1 hx.2) (mem_momentumSpace_iff.1 hy.2)
  · exact energy_ortho I e f hef x hx.1 y hy.1

/-- An energy space is spanned by its momentum components. -/
theorem hasSum_momentum (I : Interaction) (e : NNReal) (Ψ : H (L := L) N) :
    HasSum (fun n : Fin 3 → ℤ => (jointSpace L I N (e, n)).starProjection Ψ)
      ((energySpace L I N e).starProjection Ψ) := by
  have h1 : HasSum (fun n : Fin 3 → ℤ => (jointSpace L I N (e, n)).starProjection
      ((energySpace L I N e).starProjection Ψ)) ((energySpace L I N e).starProjection Ψ) := by
    refine hasSum_proj (U := fun n => jointSpace L I N (e, n)) (fun n m hnm => ?_)
      (isClosed_energySpace I e) (fun n => inf_le_left) (fun z hz h => ?_)
      (Submodule.starProjection_apply_mem _ _)
    · exact joint_ortho I _ _ fun h => hnm (Prod.ext_iff.1 h).2
    · refine isTorusRep_shift.eq_zero (isClosed_energySpace I e)
        (fun x v hv => translate_mem_energy _ hv) hz fun n v hv hv' => ?_
      exact h n v ⟨hv, mem_momentumSpace_iff.2 hv'⟩
  refine h1.congr_fun fun n => ?_
  have h2 := Submodule.starProjection_comp_starProjection_of_le
    (inf_le_left : jointSpace L I N (e, n) ≤ energySpace L I N e)
  exact (congrArg (fun A : H (L := L) N →L[ℂ] H (L := L) N => A Ψ) h2).symm

/-- The joint eigenspaces resolve the identity. -/
theorem hasSum_joint {I : Interaction} (hc : IsCompactOperator (resolvent L I N))
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ ranClosure (embed L I N)) :
    HasSum (fun p => (jointSpace L I N p).starProjection Ψ) Ψ := by
  refine hasSum_proj (joint_ortho I) isClosed_ranClosure
    (fun p => inf_le_left.trans (level_le (one_add_pos I) p.1)) (fun z hz h => ?_) hΨ
  have h1 : ∀ e : NNReal, (energySpace L I N e).starProjection z = 0 := fun e => by
    refine (hasSum_momentum I e z).unique ?_
    have h2 : ∀ n, (jointSpace L I N (e, n)).starProjection z = 0 := fun n => by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
      exact h (e, n)
    simp_rw [h2]
    exact hasSum_zero
  have h3 := hasSum_energy hc hz
  simp_rw [h1] at h3
  exact h3.unique hasSum_zero

theorem hasSum_norm_joint {I : Interaction} (hc : IsCompactOperator (resolvent L I N))
    {Ψ : H (L := L) N} (hΨ : Ψ ∈ ranClosure (embed L I N)) :
    HasSum (fun p => ‖(jointSpace L I N p).starProjection Ψ‖ ^ 2) (‖Ψ‖ ^ 2) :=
  ortho_hasSum_norm (proj_ortho (joint_ortho I) Ψ) (hasSum_joint hc hΨ)

theorem hasSum_norm_momentum (I : Interaction) (e : NNReal) (Ψ : H (L := L) N) :
    HasSum (fun n : Fin 3 → ℤ => ‖(jointSpace L I N (e, n)).starProjection Ψ‖ ^ 2)
      (‖(energySpace L I N e).starProjection Ψ‖ ^ 2) :=
  ortho_hasSum_norm (fun _ _ hnm => proj_ortho (joint_ortho I) Ψ
    fun h => hnm (Prod.ext_iff.1 h).2) (hasSum_momentum I e Ψ)

/-- The energy moment as a sum over the joint eigenspaces. -/
theorem hasSum_energy_joint (I : Interaction) (Ψ : H (L := L) N) {s : ℝ}
    (h : HasSum (fun e : NNReal => (e : ℝ) * ‖(energySpace L I N e).starProjection Ψ‖ ^ 2) s) :
    HasSum (fun p : NNReal × (Fin 3 → ℤ) =>
      ‖(jointSpace L I N p).starProjection Ψ‖ ^ 2 * (p.1 : ℝ)) s := by
  have h1 : ∀ e : NNReal, HasSum (fun n : Fin 3 → ℤ =>
      ‖(jointSpace L I N (e, n)).starProjection Ψ‖ ^ 2 * (e : ℝ))
      ((e : ℝ) * ‖(energySpace L I N e).starProjection Ψ‖ ^ 2) := fun e => by
    rw [mul_comm]; exact (hasSum_norm_momentum I e Ψ).mul_right _
  have h2 : Summable fun p : NNReal × (Fin 3 → ℤ) =>
      ‖(jointSpace L I N p).starProjection Ψ‖ ^ 2 * (p.1 : ℝ) := by
    rw [summable_prod_of_nonneg fun p => mul_nonneg (sq_nonneg _) p.1.2]
    refine ⟨fun e => (h1 e).summable, ?_⟩
    simp_rw [fun e => (h1 e).tsum_eq]
    exact h.summable
  obtain ⟨r, hr⟩ := h2
  rwa [(hr.prod_fiberwise h1).unique h] at hr

/-! ### Sums of point masses -/

section Dirac

variable {ι X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {x : ι → X} {c : ι → ℝ≥0∞} {g : X → E}

/-- Integrability for a sum of point masses with an arbitrary index set. -/
theorem integrable_sum_point (hg : StronglyMeasurable g) (hc : ∀ i, c i ≠ ∞)
    (h : Summable fun i => (c i).toReal * ‖g (x i)‖) :
    Integrable g (Measure.sum fun i => c i • Measure.dirac (x i)) := by
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_sum_measure]
  refine lt_of_eq_of_lt (tsum_congr fun i => ?_) h.tsum_ofReal_lt_top
  rw [lintegral_smul_measure, lintegral_dirac' _ hg.enorm, smul_eq_mul,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hc i), ofReal_norm]

theorem hasSum_integral_point [NormedSpace ℝ E] [CompleteSpace E] (hg : StronglyMeasurable g)
    (hc : ∀ i, c i ≠ ∞) (h : Summable fun i => (c i).toReal * ‖g (x i)‖) :
    HasSum (fun i => (c i).toReal • g (x i))
      (∫ y, g y ∂Measure.sum fun i => c i • Measure.dirac (x i)) := by
  have h1 := hasSum_integral_measure (integrable_sum_point hg hc h)
  simp_rw [integral_smul_measure, integral_dirac' _ _ hg] at h1
  exact h1

end Dirac

theorem enorm_sq_toReal {G : Type*} [NormedAddCommGroup G] (v : G) :
    (‖v‖ₑ ^ 2).toReal = ‖v‖ ^ 2 := by
  rw [ENNReal.toReal_pow, toReal_enorm]

theorem jointLaw_eq (I : Interaction) (Ψ : H (L := L) N) :
    jointLaw I Ψ = Measure.sum fun p : NNReal × (Fin 3 → ℤ) =>
      ‖(jointSpace L I N p).starProjection Ψ‖ₑ ^ 2 •
        Measure.dirac ((p.1 : ℝ), momentum L p.2) := rfl

end LandauDrag.Evo
