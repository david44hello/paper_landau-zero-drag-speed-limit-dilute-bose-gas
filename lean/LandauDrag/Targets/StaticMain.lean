-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.FieldBound
public import LandauDrag.Targets.Linear
public import LandauDrag.Targets.Covariance
public import LandauDrag.Targets.Cells
public import LandauDrag.Targets.StaticLow
public import LandauDrag.Targets.StrongKeep

@[expose] public section

/-!
# The static Gaussian law in auxiliary units

Section 2 of the paper for one vector on the torus of integer side `E k`, with the estimates of the
previous files put together.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

private theorem static_translate_mp {L : ℝ} [Fact (0 < L)] {N : ℕ}
    (y : Torus L) :
    MeasurePreserving (fun x : Config L N => x + fun _ => y)
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L)))
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))) := by
  haveI :
      (Measure.pi fun _ : Fin N => (volume : Measure (Torus L))).IsAddRightInvariant :=
    Measure.pi.isAddRightInvariant _
  exact measurePreserving_add_right _ _

private theorem static_translate_coe {L : ℝ} [Fact (0 < L)] {N : ℕ}
    (y : Torus L) (Ψ : H (L := L) N) :
    (translate y Ψ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => Ψ (x + fun _ => y) := by
  exact Lp.coeFn_compMeasurePreserving Ψ (static_translate_mp y)

private theorem static_fieldOp_coe {L : ℝ} [Fact (0 < L)] {N : ℕ}
    (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Ψ : H (L := L) N) :
    (fieldOp D f Ψ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => (field D f x : ℂ) * Ψ x := by
  obtain ⟨C, hC⟩ := LinearAux.bounded_field (L := L) (N := N) D hf
  have hbound : ∀ x : Config L N, ‖(field D f x : ℂ)‖ ≤ C := by
    intro x
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hC x
  simpa only [fieldOp] using
    (mulVec_coe (LinearAux.measurable_field D hf).complex_ofReal hbound Ψ)

private theorem static_boxExp_coe {L : ℝ} [Fact (0 < L)] {N : ℕ}
    (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (t : ℝ)
    (Ψ : H (L := L) N) :
    (boxExp D f t Ψ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => Complex.exp ((t * field D f x : ℝ) * Complex.I) * Ψ x := by
  have hm : Measurable (fun x : Config L N => t * field D f x) :=
    measurable_const.mul (LinearAux.measurable_field D hf)
  have hphase :
      Measurable (fun x : Config L N =>
        Complex.exp ((t * field D f x : ℝ) * Complex.I)) :=
    Complex.continuous_exp.measurable.comp (hm.complex_ofReal.mul_const Complex.I)
  have hbound :
      ∀ x : Config L N,
        ‖Complex.exp ((t * field D f x : ℝ) * Complex.I)‖ ≤ (1 : ℝ) := by
    intro x
    simp [Complex.norm_exp]
  simpa only [boxExp] using (mulVec_coe hphase hbound Ψ)

private theorem static_weyl_coe {L : ℝ} [Fact (0 < L)] {N : ℕ}
    (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (Ψ : H (L := L) N) :
    (weyl D f Ψ : Config L N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => Complex.exp ((field D f x : ℂ) * Complex.I) * Ψ x := by
  simpa only [boxExp, weyl, one_mul] using (static_boxExp_coe D hf 1 Ψ)

private theorem static_norm_boxExp {L : ℝ} [Fact (0 < L)] {N : ℕ}
    (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (t : ℝ)
    (Ψ : H (L := L) N) :
    ‖boxExp D f t Ψ‖ = ‖Ψ‖ := by
  have heq :
      ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus L))),
        ‖(boxExp D f t Ψ) x‖ = ‖Ψ x‖ := by
    filter_upwards [static_boxExp_coe D hf t Ψ] with x hx
    rw [hx, norm_mul]
    simp [Complex.norm_exp]
  apply le_antisymm
  · exact Lp.norm_le_norm_of_ae_le (heq.mono fun _ hx => hx.le)
  · exact Lp.norm_le_norm_of_ae_le (heq.mono fun _ hx => hx.ge)

private theorem static_field_smul {L : ℝ} [Fact (0 < L)] {N : ℕ}
    (D t : ℝ) (f : (Fin 3 → ℝ) → ℝ) (x : Config L N) :
    field D (t • f) x = t * field D f x := by
  have h1 : ∀ v : Torus L, periodize (t • f) v = t * periodize f v := fun v => by
    simp only [periodize, Pi.smul_apply, smul_eq_mul]
    exact tsum_mul_left
  simp only [field, h1, Pi.smul_apply, smul_eq_mul, integral_const_mul, ← Finset.mul_sum]
  ring

/-- The density field in an invariant vector has the same law for every translate of the test. -/
theorem norm_fieldOp_shift {L : ℝ} [Fact (0 < L)] {N : ℕ} {Φ : H (L := L) N}
    (h : ∀ y : Torus L, translate y Φ = Φ) (D : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f)
    (y : Fin 3 → ℝ) :
    ‖fieldOp D (shift f y) Φ‖ = ‖fieldOp D f Φ‖ ∧
      ⟪Φ, boxExp D (shift f y) 1 Φ⟫_ℂ = ⟪Φ, weyl D f Φ⟫_ℂ := by
  let z : Torus L := toTorus (-y)
  have hfshift : IsTest (shift f y) := LinearAux.isTest_shift hf y
  have hshift : LandauDrag.shift f y = (fun v => f (v + -y)) := by
    funext v
    change f (v - y) = f (v + -y)
    rw [sub_eq_add_neg]
  have hfield :
      ∀ x : Config L N,
        field D (shift f y) x = field D f (x + fun _ => z) := by
    intro x
    symm
    rw [hshift]
    exact StrongProof.field_shift D f (-y) x
  have hA :
      fieldOp D (shift f y) Φ = translate z (fieldOp D f Φ) := by
    apply Lp.ext
    filter_upwards [static_fieldOp_coe D hfshift Φ,
      static_translate_coe z (fieldOp D f Φ),
      (static_translate_mp z).quasiMeasurePreserving.ae (static_fieldOp_coe D hf Φ),
      static_translate_coe z Φ] with x hleft hright hvalue hphi
    have hphi' : Φ (x + fun _ => z) = Φ x := by
      simpa only [h z] using hphi.symm
    rw [hleft, hright, hvalue, hphi', hfield]
  have hW :
      weyl D (shift f y) Φ = translate z (weyl D f Φ) := by
    apply Lp.ext
    filter_upwards [static_weyl_coe D hfshift Φ,
      static_translate_coe z (weyl D f Φ),
      (static_translate_mp z).quasiMeasurePreserving.ae (static_weyl_coe D hf Φ),
      static_translate_coe z Φ] with x hleft hright hvalue hphi
    have hphi' : Φ (x + fun _ => z) = Φ x := by
      simpa only [h z] using hphi.symm
    rw [hleft, hright, hvalue, hphi', hfield]
  constructor
  · rw [hA, (translate z).norm_map]
  · have hbox : boxExp D (shift f y) 1 Φ = weyl D (shift f y) Φ := by
      simp only [boxExp, weyl, one_mul]
    calc
      ⟪Φ, boxExp D (shift f y) 1 Φ⟫_ℂ =
          ⟪Φ, translate z (weyl D f Φ)⟫_ℂ := by rw [hbox, hW]
      _ = ⟪translate z Φ, translate z (weyl D f Φ)⟫_ℂ := by rw [h z]
      _ = ⟪Φ, weyl D f Φ⟫_ℂ := (translate z).inner_map_map _ _

/-- The coherent coordinate is concentrated: `|z|²/(D v)` is close to one in mean square. -/
theorem concentration {c C α₁ α₂ u : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ →
        boxAvg k (fun β => ∑' n : middle D E, ∫⁻ z : ℂ,
          ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ 2 / (D * E ^ 3) - 1) ^ 2) *
            normSqF (coherent (mode E β 0) z (piece X.f E X.J β {(n : ℕ)} Φ))) ≤
          ENNReal.ofReal ε :=
  Sector.concentration_low hc hC hu hu' hε

/-- The characteristic function on the low pieces. -/
theorem char_low {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f →
        centreAvg E k (fun β y =>
          ‖⟪piece X.f E X.J β (middle D E) Φ,
              boxExp D (shift f y) 1 (piece X.f E X.J β (middle D E) Φ)⟫_ℂ -
            (Real.exp (-(cov (D * a) f / 2)) : ℂ)‖ₑ) ≤ ENNReal.ofReal ε :=
  Sector.char_low hc hC hu hu' hα hR hB hε

/-- The second moment on the low pieces. -/
theorem second_low {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f →
        centreAvg E k (fun β y =>
          ‖fieldOp D (shift f y) (piece X.f E X.J β (middle D E) Φ)‖ₑ ^ 2) ≤
            ENNReal.ofReal (cov (D * a) f + ε) :=
  Sector.second_low hc hC hu hu' hα hR hB hε

/-- The characteristic function on the whole vector. -/
theorem char_full {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f →
        ‖⟪Φ, weyl D f Φ⟫_ℂ - (Real.exp (-(cov (D * a) f / 2)) : ℂ)‖ ≤ ε := by
  obtain ⟨D₁, h⟩ := Sector.char_full (α₂ := α₂) hc hC hu hu' hα hR hB hε
  refine ⟨D₁, fun D r a E k X τ L _ N Φ f hD hX hf =>
    h D r a E k X τ L inferInstance N Φ f _ hD hX hf fun y => ?_⟩
  exact (norm_fieldOp_shift hX.invariant D hf.1 y).2

/-- The characteristic function bounds the second moment from below. -/
theorem second_moment_ge {L : ℝ} [Fact (0 < L)] {N : ℕ} {Φ : H (L := L) N} (h1 : ‖Φ‖ = 1) (D : ℝ)
    {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (t : ℝ) :
    2 * (1 - (⟪Φ, weyl D (t • f) Φ⟫_ℂ).re) ≤ t ^ 2 * ‖fieldOp D f Φ‖ ^ 2 := by
  have hW : weyl D (t • f) Φ = boxExp D f t Φ := by
    unfold weyl boxExp
    congr 1
    funext x
    rw [static_field_smul]
  rw [hW]
  have hdist :
      ‖Φ - boxExp D f t Φ‖ ≤ ‖(t : ℂ) • fieldOp D f Φ‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub Φ (boxExp D f t Φ),
      static_boxExp_coe D hf t Φ,
      Lp.coeFn_smul (t : ℂ) (fieldOp D f Φ),
      static_fieldOp_coe D hf Φ] with x hsub hbox hsmul hfield
    rw [hsub, hsmul]
    change ‖Φ x - boxExp D f t Φ x‖ ≤ ‖(t : ℂ) • (fieldOp D f Φ x)‖
    rw [hbox, hfield]
    have hphase :
        ‖1 - Complex.exp ((t * field D f x : ℝ) * Complex.I)‖ ≤
          ‖t * field D f x‖ := by
      rw [norm_sub_rev]
      simpa only [mul_comm] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * field D f x))
    calc
      ‖Φ x - Complex.exp ((t * field D f x : ℝ) * Complex.I) * Φ x‖ =
          ‖(1 - Complex.exp ((t * field D f x : ℝ) * Complex.I)) * Φ x‖ := by
            congr 1
            ring
      _ = ‖1 - Complex.exp ((t * field D f x : ℝ) * Complex.I)‖ * ‖Φ x‖ :=
        norm_mul _ _
      _ ≤ ‖t * field D f x‖ * ‖Φ x‖ :=
        mul_le_mul_of_nonneg_right hphase (norm_nonneg _)
      _ = ‖(t : ℂ) • ((field D f x : ℂ) * Φ x)‖ := by
        simp only [smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, mul_assoc]
  have hdist' :
      ‖Φ - boxExp D f t Φ‖ ≤ |t| * ‖fieldOp D f Φ‖ := by
    simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs] using hdist
  have hidentity :
      ‖Φ - boxExp D f t Φ‖ ^ 2 =
        2 * (1 - (⟪Φ, boxExp D f t Φ⟫_ℂ).re) := by
    change ‖Φ - boxExp D f t Φ‖ ^ 2 =
      2 * (1 - RCLike.re (⟪Φ, boxExp D f t Φ⟫_ℂ))
    rw [norm_sub_sq (𝕜 := ℂ), h1, static_norm_boxExp D hf t Φ, h1]
    ring
  calc
    2 * (1 - (⟪Φ, boxExp D f t Φ⟫_ℂ).re) =
        ‖Φ - boxExp D f t Φ‖ ^ 2 := hidentity.symm
    _ ≤ (|t| * ‖fieldOp D f Φ‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (abs_nonneg _) (norm_nonneg _))).2 hdist'
    _ = t ^ 2 * ‖fieldOp D f Φ‖ ^ 2 := by
      rw [mul_pow, sq_abs]

/-- The low-piece estimate gives the upper bound for the full second moment. -/
private theorem static_second_upper {c C α₁ α₂ u R B : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hu : 0 < u) (hu' : u ≤ 1 / 1000)
    (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f →
        ‖fieldOp D f Φ‖ ^ 2 - cov (D * a) f ≤ ε := by
  obtain ⟨C₀, hcov⟩ := cov_facts (α₂ := α₂) hR hB hα
  let K : ℝ := max C₀ 0 + 1
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [le_max_right C₀ 0]
  have hC₀K : C₀ ≤ K - 1 := by
    dsimp [K]
    linarith [le_max_left C₀ 0]
  have hden : 0 < 2 * K + 2 := by
    linarith
  let δ : ℝ := min 1 (ε / (2 * K + 2))
  have hδ : 0 < δ := by
    exact lt_min (by norm_num) (div_pos hε hden)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (2 * K + 2) ≤ ε := by
    exact (le_div_iff₀ hden).mp (min_le_right 1 (ε / (2 * K + 2)))
  obtain ⟨Dlow, hlow⟩ :=
    second_low (α₂ := α₂) hc hC hu hu' hα hR hB hδ
  obtain ⟨Dle, hle⟩ :=
    second_moment_le (α₁ := α₁) (α₂ := α₂) hc hC hu hu' hR hB hδ
  refine ⟨max Dlow Dle, ?_⟩
  intro D r a E k X τ L instL N Φ f hD hState hf
  have hwin : D * a ∈ Set.Icc α₁ α₂ :=
    ⟨hState.alpha_lower, hState.alpha_upper⟩
  obtain ⟨hV0, hVC, hLip⟩ :=
    hcov f hf (D * a) hwin (D * a) hwin
  have hVδ : 0 ≤ cov (D * a) f + δ := by
    linarith
  have havg :=
    hlow D r a E k X τ L instL N Φ f
      ((le_max_left Dlow Dle).trans hD) hState hf
  have hnorm :
      ‖fieldOp D f Φ‖ ≤ Real.sqrt (cov (D * a) f + δ) + δ := by
    apply hle D r a E k X τ L instL N Φ f
      (Real.sqrt (cov (D * a) f + δ))
      ((le_max_right Dlow Dle).trans hD) hState hf (Real.sqrt_nonneg _)
    simpa only [Real.sq_sqrt hVδ] using havg
  have hmsq :
      Real.sqrt (cov (D * a) f + δ) ^ 2 = cov (D * a) f + δ :=
    Real.sq_sqrt hVδ
  have hmK : Real.sqrt (cov (D * a) f + δ) ≤ K := by
    have hmass : cov (D * a) f + δ ≤ K := by
      linarith
    nlinarith [sq_nonneg (Real.sqrt (cov (D * a) f + δ) - 1)]
  have hprod :
      δ * Real.sqrt (cov (D * a) f + δ) ≤ δ * K :=
    mul_le_mul_of_nonneg_left hmK hδ.le
  have hδsq : δ ^ 2 ≤ δ := by
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  have hnormsq :
      ‖fieldOp D f Φ‖ ^ 2 ≤ (Real.sqrt (cov (D * a) f + δ) + δ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
  nlinarith

private theorem static_testBound_smul {R B t : ℝ}
    {f : (Fin 3 → ℝ) → ℝ} (hf : TestBound R B f) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    TestBound R B (t • f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨contDiff_const.smul hf.1.1, hf.1.2.smul_left (f := fun _ => t)⟩
  · intro x hx
    change t * f x = 0
    rw [hf.2.1 x hx, mul_zero]
  · intro x
    change |t * f x| ≤ B
    rw [abs_mul, abs_of_nonneg ht]
    calc
      t * |f x| ≤ 1 * |f x| :=
        mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
      _ ≤ B := by simpa only [one_mul] using hf.2.2.1 x
  · intro x b
    have hd : DifferentiableAt ℝ f x :=
      (hf.1.1.differentiable (by simp)).differentiableAt
    have hderiv : fderiv ℝ (t • f) x = t • fderiv ℝ f x :=
      (hd.hasFDerivAt.const_smul t).fderiv
    rw [hderiv]
    change |t * fderiv ℝ f x (Pi.single b 1)| ≤ B
    rw [abs_mul, abs_of_nonneg ht]
    calc
      t * |fderiv ℝ f x (Pi.single b 1)| ≤
          1 * |fderiv ℝ f x (Pi.single b 1)| :=
        mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
      _ ≤ B := by simpa only [one_mul] using hf.2.2.2 x b

private theorem static_fourier_smul (t : ℝ) (f : (Fin 3 → ℝ) → ℝ) (p : Mom) :
    fourier (t • f) p = (t : ℂ) * fourier f p := by
  rw [Drag.fourier_eq, Drag.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private theorem static_cov_smul (α t : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    cov α (t • f) = t ^ 2 * cov α f := by
  unfold cov
  simp_rw [static_fourier_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_assoc]
  rw [integral_const_mul]

/-- A quadratic upper bound sufficient for the small-parameter argument. -/
private theorem static_exp_neg_le (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  have hprod : (1 + x) * Real.exp (-x) ≤ 1 := by
    calc
      (1 + x) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
      _ = 1 := by
        rw [← Real.exp_add]
        simp
  by_contra hnot
  have hlt :
      (1 + x) * (1 - x + x ^ 2) < (1 + x) * Real.exp (-x) :=
    mul_lt_mul_of_pos_left (lt_of_not_ge hnot) (by linarith)
  nlinarith [mul_nonneg hx (sq_nonneg x)]

/-- Apply the characteristic estimate to a small scalar multiple of the test. -/
private theorem static_second_lower {c C α₁ α₂ u R B : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hu : 0 < u) (hu' : u ≤ 1 / 1000)
    (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f →
        cov (D * a) f - ‖fieldOp D f Φ‖ ^ 2 ≤ ε := by
  obtain ⟨C₀, hcov⟩ := cov_facts (α₂ := α₂) hR hB hα
  let K : ℝ := max C₀ 0 + 1
  have hK : 0 ≤ K := by
    dsimp [K]
    linarith [le_max_right C₀ 0]
  have hC₀K : C₀ ≤ K := by
    dsimp [K]
    linarith [le_max_left C₀ 0]
  have hden : 0 < K ^ 2 + 1 := by positivity
  let t : ℝ := min 1 (ε / (K ^ 2 + 1))
  have ht : 0 < t := by
    exact lt_min zero_lt_one (div_pos hε hden)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htε : t * (K ^ 2 + 1) ≤ ε := by
    exact (le_div_iff₀ hden).mp (min_le_right 1 (ε / (K ^ 2 + 1)))
  have htsq : t ^ 2 ≤ t := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have htK : t ^ 2 * K ^ 2 ≤ ε := by
    calc
      t ^ 2 * K ^ 2 ≤ t * K ^ 2 :=
        mul_le_mul_of_nonneg_right htsq (sq_nonneg _)
      _ ≤ ε := by nlinarith
  let η : ℝ := t ^ 2 * ε / 4
  have hη : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨Dchar, hchar⟩ :=
    char_full (α₂ := α₂) hc hC hu hu' hα hR hB hη
  refine ⟨Dchar, ?_⟩
  intro D r a E k X τ L instL N Φ f hD hState hf
  let V : ℝ := cov (D * a) f
  have hwin : D * a ∈ Set.Icc α₁ α₂ :=
    ⟨hState.alpha_lower, hState.alpha_upper⟩
  obtain ⟨hV0, hVC, hLip⟩ :=
    hcov f hf (D * a) hwin (D * a) hwin
  have hVnonneg : 0 ≤ V := hV0
  have hVK : V ≤ K := hVC.trans hC₀K
  have hVsq : V ^ 2 ≤ K ^ 2 := (sq_le_sq₀ hVnonneg hK).2 hVK
  have htV : t ^ 2 * V ^ 2 ≤ ε :=
    (mul_le_mul_of_nonneg_left hVsq (sq_nonneg t)).trans htK
  have htest : TestBound R B (t • f) := static_testBound_smul hf ht.le ht1
  have hchar_est :=
    hchar D r a E k X τ L instL N Φ (t • f) hD hState htest
  rw [static_cov_smul] at hchar_est
  have hre :
      (⟪Φ, weyl D (t • f) Φ⟫_ℂ).re -
        Real.exp (-(t ^ 2 * V / 2)) ≤ η := by
    have hh :=
      (Complex.re_le_norm
        (⟪Φ, weyl D (t • f) Φ⟫_ℂ -
          (Real.exp (-(t ^ 2 * V / 2)) : ℂ))).trans hchar_est
    simpa only [Complex.sub_re, Complex.ofReal_re] using hh
  have hge := second_moment_ge hState.norm_one D hf.1 t
  have hexp := static_exp_neg_le (t ^ 2 * V / 2) (by positivity)
  have hbasic :
      t ^ 2 * V - t ^ 2 * (t ^ 2 * V ^ 2) / 2 - 2 * η ≤
        t ^ 2 * ‖fieldOp D f Φ‖ ^ 2 := by
    nlinarith [hre, hexp, hge]
  have hsmall :
      t ^ 2 * (t ^ 2 * V ^ 2) ≤ t ^ 2 * ε :=
    mul_le_mul_of_nonneg_left htV (sq_nonneg t)
  have hfinal :
      t ^ 2 * (V - ‖fieldOp D f Φ‖ ^ 2) ≤ t ^ 2 * ε := by
    dsimp only [η] at hbasic
    nlinarith [hsmall]
  change V - ‖fieldOp D f Φ‖ ^ 2 ≤ ε
  by_contra hnot
  have hlt :=
    mul_lt_mul_of_pos_left (lt_of_not_ge hnot) (sq_pos_of_pos ht)
  exact (not_lt_of_ge hfinal) hlt

/-- **Proposition 2.1 in auxiliary units.** -/
theorem static_aux {c C α₁ α₂ u R B : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 0 < u)
    (hu' : u ≤ 1 / 1000) (hα : 0 < α₁) (hR : 0 < R) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : ℝ, ∀ (D r a : ℝ) (E k : ℕ) (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ)
      (L : ℝ) (_ : Fact (0 < L)) (N : ℕ) (Φ : H (L := L) N) (f : (Fin 3 → ℝ) → ℝ),
      D₁ ≤ D → BoxState u c C α₁ α₂ D E k r a X τ Φ → TestBound R B f →
        ‖⟪Φ, weyl D f Φ⟫_ℂ - (Real.exp (-(cov (D * a) f / 2)) : ℂ)‖ ≤ ε ∧
        |‖fieldOp D f Φ‖ ^ 2 - cov (D * a) f| ≤ ε := by
  obtain ⟨Dchar, hchar⟩ :=
    char_full (α₂ := α₂) hc hC hu hu' hα hR hB hε
  obtain ⟨Dupper, hupper⟩ :=
    static_second_upper (α₂ := α₂) hc hC hu hu' hα hR hB hε
  obtain ⟨Dlower, hlower⟩ :=
    static_second_lower (α₂ := α₂) hc hC hu hu' hα hR hB hε
  refine ⟨max Dchar (max Dupper Dlower), ?_⟩
  intro D r a E k X τ L instL N Φ f hD hState hf
  have hcharD : Dchar ≤ D :=
    (le_max_left Dchar (max Dupper Dlower)).trans hD
  have hupperD : Dupper ≤ D :=
    (le_max_left Dupper Dlower).trans
      ((le_max_right Dchar (max Dupper Dlower)).trans hD)
  have hlowerD : Dlower ≤ D :=
    (le_max_right Dupper Dlower).trans
      ((le_max_right Dchar (max Dupper Dlower)).trans hD)
  refine ⟨hchar D r a E k X τ L instL N Φ f hcharD hState hf, ?_⟩
  have hupp :=
    hupper D r a E k X τ L instL N Φ f hupperD hState hf
  have hlow :=
    hlower D r a E k X τ L instL N Φ f hlowerD hState hf
  apply abs_le.mpr
  constructor
  · linarith
  · exact hupp

end LandauDrag
