-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.Strong
public import LandauDrag.Targets.DragPoisson
public import LandauDrag.Targets.WeakChar
public import LandauDrag.Targets.Part1Tools
public import LandauDrag.Targets.FieldEnergy
public import LandauDrag.Targets.Tight

@[expose] public section

/-!
# Part 1 of Theorem 1.1

Products of time translates of Weyl operators, and the joint energy and momentum law of one density
insertion.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

namespace LandauDrag

open StaticProof CurrentProof StrongProof Part1Proof

/-- The energy of a density insertion is `∫ |∇f|²` exactly, on every torus that is larger than twice
the support radius of the test. -/
theorem energy_field {K : ℝ} [Fact (0 < K)] {N : ℕ} {I : Interaction} (hI : I.Regular K N)
    (hc : IsCompactOperator (LandauDrag.resolvent K I N)) {Ω : H (L := K) N}
    (hΩ : IsPositiveGround I Ω) {D : ℝ} (hD : 0 < D) (hN : D = N / K ^ 3)
    {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x, R < eucl x → f x = 0) (hK : 2 * R < K) :
    Integrable Prod.fst (jointLaw I (fieldOp D f Ω)) ∧
      ∫ q, q.1 ∂jointLaw I (fieldOp D f Ω) = gradSq f :=
  energy_field_aux hI hc hΩ hD hN hf hsupp hK

/-- Convergence of characteristic functions of a tight family gives convergence of the integrals of
bounded continuous functions, along any filter. -/
theorem weak_of_char {ι : Type*} {l : Filter ι} {μ : ι → Measure (ℝ × Mom)} {ν : Measure (ℝ × Mom)}
    [IsFiniteMeasure ν] (hfin : ∀ᶠ j in l, IsFiniteMeasure (μ j))
    (htight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ j in l, μ j {q | R < ‖q‖} ≤ ENNReal.ofReal ε)
    (h : ∀ (s : ℝ) (y : Fin 3 → ℝ), Tendsto (fun j =>
      ∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I) ∂μ j) l
        (𝓝 (∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I) ∂ν)))
    (g : (ℝ × Mom) →ᵇ ℝ) : Tendsto (fun j => ∫ q, g q ∂μ j) l (𝓝 (∫ q, g q ∂ν)) :=
  WeakChar.weak_of_char_aux hfin htight h g

/-- The joint laws of a strongly convergent family are tight. -/
theorem StrongLim.tight {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) (hc : CurrentLaw I a) {F : ∀ x : GasPoint, H (L := x.K) x.N}
    {G : FockFamily} (h : StrongLim I a F G) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ x in posLimit I a, jointLaw x.J (F x) {q | R < ‖q‖} ≤ ENNReal.ofReal ε := by
  have hb := h.isFock.1
  obtain ⟨g, rfl, hF⟩ := vec_of_strongLim h
  exact tight_aux hI hg hs hc hb hF hε

/-- The joint law of a strongly convergent family of states converges to any finite measure that has
the characteristic function of the limit. -/
theorem StrongLim.jointLaw {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) (hc : CurrentLaw I a) {F : ∀ x : GasPoint, H (L := x.K) x.N}
    {G : FockFamily} (h : StrongLim I a F G)
    (hmem : ∀ᶠ x in posLimit I a, F x ∈ physSpace x.K x.J x.N) {ν : Measure (ℝ × Mom)}
    [IsFiniteMeasure ν]
    (hν : ∀ (s : ℝ) (y : Fin 3 → ℝ), fockInner G (freeEvolve (-s) (freeTranslate y G)) =
      ∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I) ∂ν)
    (g : (ℝ × Mom) →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, |∫ q, g q ∂LandauDrag.jointLaw x.J (F x) - ∫ q, g q ∂ν| < ε := by
  have hcomp : ∀ᶠ x in posLimit I a, IsCompactOperator (LandauDrag.resolvent x.K x.J x.N) :=
    Filter.Eventually.filter_mono (posLimit_le I a) (hg.mono fun x hx => hx.1)
  have h1 := WeakChar.weak_of_char_aux (l := posLimit I a)
    (μ := fun x : GasPoint => LandauDrag.jointLaw x.J (F x)) (ν := ν)
    (by filter_upwards [hcomp, hmem] with x h1 h2 using isFinite_jointLaw h1 h2)
    (fun ε hε => h.tight hI hg hs hc hε) (fun s y => ?_) g
  · filter_upwards [Metric.tendsto_nhds.1 h1 ε hε] with x hx
    rwa [← Real.dist_eq]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcomp, hmem,
      h.inner hs ((h.translate hI y).evolve hI hg hs hc (-s)) hε] with x h1 h2 h3
    rw [dist_eq_norm, integral_exp_jointLaw h1 h2, ← hν]
    exact h3

/-- The law of one excitation: the characteristic function of `X_G(f)` on the vacuum. -/
theorem freeField_vacuum_law {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    IsFiniteMeasure ((dbar.withDensity fun k =>
      ENNReal.ofReal (struct k * ‖fourier f k‖ ^ 2)).map energyMomentum) ∧
    ∀ (s : ℝ) (y : Fin 3 → ℝ),
      fockInner (freeField (oneParticle f) vacuum)
          (freeEvolve (-s) (freeTranslate y (freeField (oneParticle f) vacuum))) =
        ∫ q, Complex.exp ((s * q.1 + ∑ b, y b * q.2 b : ℝ) * Complex.I) ∂((dbar.withDensity
          fun k => ENNReal.ofReal (struct k * ‖fourier f k‖ ^ 2)).map energyMomentum) := by
  rw [intensity_one hf]
  have := isFinite_density (oneParticle f)
  refine ⟨Measure.isFiniteMeasure_map _ _, fun s y => ?_⟩
  obtain ⟨v, hv⟩ := exists_phased s y (oneParticle f)
  have h1 : mulFam (flowMul s y) (freeField (oneParticle f) vacuum) = (xvec v : FockFamily) :=
    congrArg (fun x : FockSpace => (x : FockFamily)) (mulOp_xvec (isMul_flow s y) le_rfl
      (norm_onePhase s y) (fun _ _ => rfl) hv)
  rw [flow_eq, h1, ← xvec_coe, fockInner_coe, inner_xvec, integral_onePhase _ s y hv]

/-- The phase drops out of joint laws. -/
theorem PhasePair.jointLaw_eq {K : ℝ} [Fact (0 < K)] {N : ℕ} {J : Interaction}
    (hc : IsCompactOperator (LandauDrag.resolvent K J N)) {Ω Ψ : H (L := K) N}
    (h : PhasePair J Ω Ψ) {θ : Config K N → ℂ} (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (hcomm : ∀ Φ ∈ occupied J Ψ, mulVec θ Φ ∈ occupied J Ψ ∧
      (∀ t, evolve J t Φ ∈ occupied J Ψ ∧ evolve J t (mulVec θ Φ) = mulVec θ (evolve J t Φ)) ∧
      ∀ y, translate y Φ ∈ occupied J Ψ ∧ translate y (mulVec θ Φ) = mulVec θ (translate y Φ))
    {Φ : H (L := K) N} (hΦ : Φ ∈ occupied J Ψ) :
    LandauDrag.jointLaw J (mulVec θ Φ) = LandauDrag.jointLaw J Φ := by
  obtain ⟨h1, -, h2⟩ := hcomm Φ hΦ
  have := isFinite_jointLaw hc hΦ.1
  have := isFinite_jointLaw hc h1.1
  refine measure_ext fun s y => ?_
  rw [integral_exp_jointLaw hc h1.1, integral_exp_jointLaw hc hΦ.1, (h2 _).2,
    ((hcomm _ (h2 (toTorus y)).1).2.1 (-s)).2, inner_phase hθ hθ1]

/-- A property of the gas that only sees `Ω` up to a phase that commutes with the dynamics may be
checked for nonnegative ground vectors. -/
theorem gasEventually_of_pos {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    {P : ∀ (K : ℝ) [Fact (0 < K)] (N : ℕ), Interaction → ℝ → H (L := K) N → Prop}
    (hpos : ∀ᶠ x in posLimit I a, P x.K x.N x.J x.D x.Ω)
    (htransfer : ∀ (K : ℝ) (_ : Fact (0 < K)) (N : ℕ) (J : Interaction) (D : ℝ)
      (Ω Ψ : H (L := K) N), J.Regular K N → IsCompactOperator (LandauDrag.resolvent K J N) →
      IsGround J Ω → IsPositiveGround J Ψ → PhasePair J Ω Ψ → P K N J D Ψ → P K N J D Ω) :
    GasEventually I a P := by
  rw [gasEventually_iff]
  have h1 := Filter.eventually_inf_principal.1 hpos
  obtain ⟨ρ₀, hρ₀, h⟩ := (h1.and ((eventually_regular hI).and hg) :
    ∀ᶠ x in gasLimit I a, _)
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' => ?_⟩
  obtain ⟨δ, hδ, L₀, h⟩ := h ρ hρ hρ'
  refine ⟨δ, hδ, L₀, fun N L hL hN x hx => ?_⟩
  obtain ⟨-, hreg, hcomp, Ψ, hΨ, hmod⟩ := h N L hL hN x hx
  obtain ⟨K, hK, N', J, D, Ω⟩ := x
  obtain ⟨e1, e2, e3, e4, hΩ⟩ := hx
  have h2 := (h N L hL hN ⟨K, hK, N', J, D, Ψ⟩ ⟨e1, e2, e3, e4, hΨ.1⟩).1 hΨ
  exact htransfer K hK N' J D Ω Ψ hreg hcomp hΩ hΨ (exists_phase hreg hcomp hΩ hΨ hmod) h2

namespace Part1Proof

/-! ### Position multipliers and the phase -/

section Phase

variable {K : ℝ} [Fact (0 < K)] {N : ℕ} {J : Interaction} {θ : Config K N → ℂ}

theorem mulVec_phase (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {g : Config K N → ℂ}
    (hg : Continuous g) (Φ : H (L := K) N) : mulVec g (mulVec θ Φ) = mulVec θ (mulVec g Φ) := by
  have hb : ∀ x, ‖θ x‖ ≤ 1 := fun x => (hθ1 x).le
  ext1
  filter_upwards [Evo.mulVec_coe hg (mulVec θ Φ), Evo.mulVec_coe hg Φ, mulVec_coe hθ hb Φ,
    mulVec_coe hθ hb (mulVec g Φ)] with x h1 h2 h3 h4
  rw [h1, h3, h4, h2]
  ring

theorem weyl_phase (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ = 1) (D : ℝ) {f : (Fin 3 → ℝ) → ℝ}
    (hf : IsTest f) (Φ : H (L := K) N) : weyl D f (mulVec θ Φ) = mulVec θ (weyl D f Φ) :=
  mulVec_phase hθ hθ1 (Evo.weylC D hf).continuous Φ

theorem fieldOp_phase (hθ : Measurable θ) (hθ1 : ∀ x, ‖θ x‖ = 1) (D : ℝ) {f : (Fin 3 → ℝ) → ℝ}
    (hf : IsTest f) (Φ : H (L := K) N) : fieldOp D f (mulVec θ Φ) = mulVec θ (fieldOp D f Φ) :=
  mulVec_phase hθ hθ1 (Evo.fieldC D hf).continuous Φ

theorem weyl_occupied (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {Ψ Φ : H (L := K) N}
    (h : Φ ∈ occupied J Ψ) : weyl D f Φ ∈ occupied J Ψ := by
  refine ⟨weyl_mem D hf h.1, ?_⟩
  filter_upwards [weyl_coe D hf Φ, h.2] with x h1 h2 h3
  rw [h1, h2 h3, mul_zero]

theorem fieldOp_occupied (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {Ψ Φ : H (L := K) N}
    (h : Φ ∈ occupied J Ψ) : fieldOp D f Φ ∈ occupied J Ψ := by
  refine ⟨fieldOp_mem D hf h.1, ?_⟩
  filter_upwards [fieldOp_coe D hf Φ, h.2] with x h1 h2 h3
  rw [h1, h2 h3, mul_zero]

theorem self_occupied {Ψ : H (L := K) N} (h : IsGround J Ψ) : Ψ ∈ occupied J Ψ :=
  ⟨ground_mem_physSpace h, Eventually.of_forall fun _ hx => hx⟩

end Phase

/-- The laws of the field insertion agree for a ground vector and its nonnegative partner. -/
theorem field_law_phase {K : ℝ} [Fact (0 < K)] {N : ℕ} {J : Interaction}
    (hc : IsCompactOperator (LandauDrag.resolvent K J N)) {Ω Ψ : H (L := K) N}
    (hΨ : IsPositiveGround J Ψ) (h : PhasePair J Ω Ψ) (D : ℝ) {f : (Fin 3 → ℝ) → ℝ}
    (hf : IsTest f) :
    LandauDrag.jointLaw J (fieldOp D f Ω) = LandauDrag.jointLaw J (fieldOp D f Ψ) := by
  obtain ⟨θ, hθ, hθ1, rfl, hcomm⟩ := id h
  rw [fieldOp_phase hθ hθ1 D hf]
  exact h.jointLaw_eq hc hθ hθ1 hcomm (fieldOp_occupied D hf (self_occupied hΨ.1))

/-- Products of time translates of Weyl operators converge strongly to multiples of coherent
states. -/
theorem product_strong {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) (hc : CurrentLaw I a) (l : List (ℝ × ((Fin 3 → ℝ) → ℝ)))
    (hl : ∀ p ∈ l, IsTest p.2) : ∃ (r : ℂ) (z : Lp ℂ 2 dbar),
      freeWeylProduct l = r • coherentState z ∧
        StrongLim I a (fun x => weylProduct x.J x.D l x.Ω) (r • coherentState z) := by
  induction l with
  | nil =>
    refine ⟨1, 0, ?_, ?_⟩
    · rw [one_smul, coherentState_zero]; rfl
    · rw [one_smul, coherentState_zero]; exact strongLim_ground I a
  | cons p l ih =>
    obtain ⟨r, z, h1, h2⟩ := ih fun q hq => hl q (List.mem_cons_of_mem p hq)
    have hp : IsTest p.2 := hl p List.mem_cons_self
    have h3 := h2.evolve hI hg hs hc p.1
    rw [freeEvolve_smul, freeEvolve_coherentState] at h3
    have h4 := (h3.weyl hp).evolve hI hg hs hc (-p.1)
    have h5 : freeWeylProduct (p :: l) = freeEvolve (-p.1) (freeWeyl (oneParticle p.2)
        (r • coherentState (rotate p.1 z))) := by
      change freeEvolve (-p.1) (freeWeyl (oneParticle p.2) (freeEvolve p.1 (freeWeylProduct l))) = _
      rw [h1, freeEvolve_smul, freeEvolve_coherentState]
    rw [freeWeyl_smul, freeWeyl_coherentState, smul_smul, freeEvolve_smul,
      freeEvolve_coherentState] at h4 h5
    exact ⟨_, _, h5, h4⟩

theorem fockInner_vacuum (G : FockFamily) : fockInner vacuum G = vacuumPart G := by
  rw [fockInner, tsum_eq_single 0 fun m hm => ?_]
  · rfl
  · rw [vacuum, Pi.single_eq_of_ne hm, inner_zero_left]

/-- The first moment of the law of one excitation. -/
theorem first_moment {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    Integrable Prod.fst ((dbar.withDensity fun k =>
      ENNReal.ofReal (struct k * ‖fourier f k‖ ^ 2)).map energyMomentum) ∧
    ∫ p, p.1 ∂((dbar.withDensity fun k =>
      ENNReal.ofReal (struct k * ‖fourier f k‖ ^ 2)).map energyMomentum) = gradSq f := by
  obtain ⟨h1, h2⟩ := energy_sum_rule hf
  have hm : Measurable fun k => ENNReal.ofReal (struct k * ‖fourier f k‖ ^ 2) :=
    (FreeFourier.measurable_struct.mul
      ((FreeFourier.continuous_fourier hf).measurable.norm.pow_const 2)).ennreal_ofReal
  have hr : ∀ k, (ENNReal.ofReal (struct k * ‖fourier f k‖ ^ 2)).toReal =
      struct k * ‖fourier f k‖ ^ 2 := fun k =>
    ENNReal.toReal_ofReal (mul_nonneg (FreeFourier.struct_nonneg k) (sq_nonneg _))
  constructor
  · rw [integrable_map_measure continuous_fst.aestronglyMeasurable
      measurable_energyMomentum.aemeasurable,
      integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine h1.congr (Eventually.of_forall fun k => ?_)
    simp only [hr, smul_eq_mul, Function.comp, energyMomentum]
    ring
  · rw [integral_map measurable_energyMomentum.aemeasurable continuous_fst.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      gradSq, ← h2]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [hr, smul_eq_mul, energyMomentum]
    ring

end Part1Proof

/-- **Theorem 1.1, part 1**, from the laws in healing units. -/
theorem part1_of_laws {I : Interaction} {a : ℝ} (hI : IsGas a I) (hg : GroundLaw I a)
    (hs : StaticLaw I a) (hc : CurrentLaw I a) : Theorem11Part1 I a := by
  have hcomp : ∀ᶠ x in posLimit I a, IsCompactOperator (LandauDrag.resolvent x.K x.J x.N) :=
    Filter.Eventually.filter_mono (posLimit_le I a) (hg.mono fun x hx => hx.1)
  refine ⟨fun l hl ε hε => ?_, fun f hf => ?_⟩
  · obtain ⟨r, z, h1, h2⟩ := product_strong hI hg hs hc l hl
    refine gasEventually_of_pos hI hg (P := fun _ _ _ J D Ω =>
      ‖inner ℂ Ω (weylProduct J D l Ω) - vacuumPart (freeWeylProduct l)‖ < ε) ?_ ?_
    · filter_upwards [(strongLim_ground I a).inner hs h2 hε] with x hx
      rwa [h1, ← fockInner_vacuum]
    · intro K _ N J D Ω Ψ _ _ _ hΨ hpair hP
      obtain ⟨θ, hθ, hθ1, rfl, hcomm⟩ := hpair
      have key : ∀ l : List (ℝ × ((Fin 3 → ℝ) → ℝ)), (∀ p ∈ l, IsTest p.2) →
          weylProduct J D l Ψ ∈ occupied J Ψ ∧
            weylProduct J D l (mulVec θ Ψ) = mulVec θ (weylProduct J D l Ψ) := fun l hl => by
        induction l with
        | nil => exact ⟨self_occupied hΨ.1, rfl⟩
        | cons p l ih =>
          obtain ⟨m1, e1⟩ := ih fun q hq => hl q (List.mem_cons_of_mem p hq)
          have hp : IsTest p.2 := hl p List.mem_cons_self
          obtain ⟨m2, e2⟩ := (hcomm _ m1).2.1 p.1
          have m3 := weyl_occupied D hp m2
          obtain ⟨m4, e4⟩ := (hcomm _ m3).2.1 (-p.1)
          refine ⟨m4, ?_⟩
          change evolve J (-p.1) (weyl D p.2 (evolve J p.1 (weylProduct J D l (mulVec θ Ψ)))) =
            mulVec θ (evolve J (-p.1) (weyl D p.2 (evolve J p.1 (weylProduct J D l Ψ))))
          rw [e1, e2, weyl_phase hθ hθ1 D hp, e4]
      rw [(key l hl).2, inner_phase hθ hθ1]
      exact hP
  · obtain ⟨hfin, hchar⟩ := freeField_vacuum_law hf
    obtain ⟨hint, hmom⟩ := first_moment hf
    refine ⟨fun g ε hε => ?_, hint, fun ε hε => ?_⟩
    · refine gasEventually_of_pos hI hg (P := fun _ _ _ J D Ω =>
        |∫ p, g p ∂LandauDrag.jointLaw J (fieldOp D f Ω) - ∫ p, g p ∂((dbar.withDensity fun k =>
          ENNReal.ofReal (struct k * ‖fourier f k‖ ^ 2)).map energyMomentum)| < ε) ?_ ?_
      · exact (strongLim_field hs hf).jointLaw hI hg hs hc
          (by filter_upwards [eventually_positive I a] with x hx
              exact fieldOp_mem x.D hf (ground_mem_physSpace hx.1)) hchar g hε
      · intro K _ N J D Ω Ψ _ hcpt _ hΨ hpair hP
        rw [field_law_phase hcpt hΨ hpair D hf]
        exact hP
    · obtain ⟨R, hR⟩ := hf.exists_radius
      refine gasEventually_of_pos hI hg (P := fun _ _ _ J D Ω =>
        Integrable Prod.fst (LandauDrag.jointLaw J (fieldOp D f Ω)) ∧
          |∫ p, p.1 ∂LandauDrag.jointLaw J (fieldOp D f Ω) - ∫ p, p.1 ∂((dbar.withDensity fun k =>
            ENNReal.ofReal (struct k * ‖fourier f k‖ ^ 2)).map energyMomentum)| < ε) ?_ ?_
      · filter_upwards [hcomp, eventually_positive I a,
          (eventually_regular hI).filter_mono (posLimit_le I a),
          (density_limit I a (2 * (|R| + 1))).filter_mono (posLimit_le I a),
          (density_limit I a 0).filter_mono (posLimit_le I a)] with x h1 h2 h3 h4 h5
        obtain ⟨e1, e2⟩ := energy_field h3 h1 h2 h5.1 h4.2.2.2 hf (R := |R| + 1) (by positivity)
          (fun v hv => hR v (((le_abs_self R).trans (by linarith)).trans_lt hv)) h4.2.1
        refine ⟨e1, ?_⟩
        rw [e2, hmom, sub_self, abs_zero]
        exact hε
      · intro K _ N J D Ω Ψ _ hcpt _ hΨ hpair hP
        rw [field_law_phase hcpt hΨ hpair D hf]
        exact hP

end LandauDrag
