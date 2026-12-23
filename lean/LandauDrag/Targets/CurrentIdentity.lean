-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CurrentSetup
public import LandauDrag.Targets.GroundSpace
public import LandauDrag.Targets.FormPhase

@[expose] public section

/-!
# The current at fixed volume

The Hamiltonian on `W(f) Ω`, tested with a bounded multiple of the ground vector (the two product
rule computations in the proof of Proposition 3.2).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

open CurrentProof StaticProof

variable {K : ℝ} [Fact (0 < K)] {N : ℕ}

/-- Multiplication by a smooth symmetric function of the density acts on the form domain by the
product rule. -/
theorem weyl_formDomain {I : Interaction} (hI : I.Regular K N) (D : ℝ) {f : (Fin 3 → ℝ) → ℝ}
    (hf : IsTest f) {g : GraphSpace K N} (hg : g ∈ formDomain K I N) :
    ∃ v ∈ formDomain K I N, v .value = weyl D f (g .value) ∧
      ∀ i b, v (.grad i b) = weyl D f (g (.grad i b) + (Complex.I * ((√D)⁻¹ : ℝ)) •
        mulVec (fun x => (periodize (partialD b f) (x i) : ℂ)) (g .value)) :=
  ⟨phaseGraph D hf g, phaseGraph_mem D hf hg, rfl, fun _ _ => rfl⟩

/-- **The current identity.** For `h = -Δ f`,
`⟨g, (H_abs - E₀) W(f) Ω⟩ = i (⟨W(-f) g, X(h) Ω⟩ - 2 drift) + ⟨g, W(f) D⁻¹ ∑_j |∇f(x_j)|² Ω⟩`. -/
theorem current_identity {I : Interaction} (hI : I.Regular K N) {D : ℝ} (hD : 0 < D)
    {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {Ω : H (L := K) N} (hΩ : IsGround I Ω)
    {ω : GraphSpace K N} (hω : ω ∈ formDomain K I N) (hωΩ : ω .value = Ω)
    {g v : GraphSpace K N} (hg : g ∈ formDomain K I N) (hv : v ∈ formDomain K I N)
    (hvf : v .value = weyl D f Ω) :
    formInner g v - (groundEnergy K I N : ℂ) * ⟪g .value, v .value⟫_ℂ =
      Complex.I * (⟪weyl D (-f) (g .value), fieldOp D (negLaplace f) Ω⟫_ℂ -
        2 * drift D f (weyl D (-f) (g .value)) ω) +
      ⟪g .value, weyl D f (mulVec (fun x => ((D⁻¹ * ∑ i, ∑ b,
        periodize (partialD b f) (x i) ^ 2 : ℝ) : ℂ)) Ω)⟫_ℂ := by
  obtain ⟨hnorm, ω', hω', hω'Ω, hmin⟩ := hΩ
  obtain rfl : ω' = ω := form_ext hω' hω (hω'Ω.trans hωΩ.symm)
  subst hωΩ
  set B := phaseGraph D (isTest_neg hf) g with hBdef
  have hB : B ∈ formDomain K I N := phaseGraph_mem D (isTest_neg hf) hg
  have hBv : B .value = weyl D (-f) (g .value) := rfl
  have hgB : g = phaseGraph D hf B :=
    eq_phaseGraph D hf hB hg (by rw [hBv, weyl_weyl_neg D hf])
  have hvω : v = phaseGraph D hf ω' := eq_phaseGraph D hf hω hv hvf
  have hmain := formInner_phase (I := I) hD hf hB hω
  have hground : formInner B ω' = (groundEnergy K I N : ℂ) * ⟪B .value, ω' .value⟫_ℂ := by
    rw [← formInner_conj, Evo.ground_equation_complex hω hnorm hmin hB, map_mul, inner_conj_symm,
      Complex.conj_ofReal, Evo.formEnergy_ground hω hnorm hmin]
  rw [← hgB, ← hvω, hground] at hmain
  rw [hmain, hvf, inner_weyl_right D hf, inner_weyl_right D hf, ← hBv]
  ring

/-- Multiplication by `W(-f)` keeps bounded tests of bounded energy: the energy above the ground
energy is at most `2 𝓔(F) + 2 C² D⁻¹ ⟨∑_j |∇f(x_j)|²⟩`. -/
theorem weyl_energy {I : Interaction} (hI : I.Regular K N) {D : ℝ} (hD : 0 < D)
    {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {Ω : H (L := K) N} (hΩ : IsPositiveGround I Ω)
    {g v : GraphSpace K N} (hg : g ∈ formDomain K I N) (hv : v ∈ formDomain K I N)
    (hvf : v .value = weyl D f (g .value)) {F : Config K N → ℂ} {C : ℝ} (hF : ∀ x, ‖F x‖ ≤ C)
    (hgF : (g .value : Config K N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => F x * Ω x) :
    formEnergy v - groundEnergy K I N * ‖v .value‖ ^ 2 ≤
      2 * (formEnergy g - groundEnergy K I N * ‖g .value‖ ^ 2) +
        2 * C ^ 2 * D⁻¹ * ∑ i, ∑ b,
          ‖mulVec (fun x => (periodize (partialD b f) (x i) : ℂ)) Ω‖ ^ 2 := by
  obtain ⟨⟨hnorm, ω, hω, rfl, hmin⟩, hpos⟩ := hΩ
  have hpos' : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (Torus K))),
      0 ≤ (ω .value x).re ∧ ((ω .value x).re : ℂ) = ω .value x := by
    filter_upwards [hpos] with x hx
    exact ⟨hx.1, Complex.ext rfl (by simp [hx.2])⟩
  have hE := Evo.formEnergy_ground hω hnorm hmin
  obtain ⟨i1, e1⟩ := energy_identity hI hω hnorm hmin hpos' hg hF hgF
  have hF' : ∀ x, ‖Complex.exp (field D f x * Complex.I) * F x‖ ≤ C := fun x => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hF x
  have hvF : (v .value : Config K N → ℂ) =ᵐ[Measure.pi fun _ : Fin N => volume]
      fun x => Complex.exp (field D f x * Complex.I) * F x * ω .value x := by
    rw [hvf]
    filter_upwards [weyl_coe D hf (g .value), hgF] with x a1 a2
    rw [a1, a2, mul_assoc]
  obtain ⟨i2, e2⟩ := energy_identity hI hω hnorm hmin hpos' hv hF' hvF
  rw [hE] at e1 e2
  rw [← e1, ← e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  set p : Config K N → ℝ := fun x => periodize (partialD b f) (x i) with hp
  have hpc : Continuous p :=
    (Evo.continuous_periodize' (isTest_partialD b hf)).comp (continuous_apply i)
  have hM := mean_real_sq hpc (ω .value)
  have hMi := integrable_real_sq hpc (ω .value)
  have hMeq : mulVec (fun x => (periodize (partialD b f) (x i) : ℂ)) (ω .value) =
      mulVec (fun x => (p x : ℂ)) (ω .value) := rfl
  rw [hMeq, hM, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((i1 i b).const_mul 2) (hMi.const_mul _)]
  refine integral_mono_ae (i2 i b) (((i1 i b).const_mul 2).add (hMi.const_mul _)) ?_
  have hs2 : ((√D)⁻¹) ^ 2 = D⁻¹ := by rw [inv_pow, Real.sq_sqrt hD.le]
  have hvg : v (.grad i b) = weyl D f (g (.grad i b) + (Complex.I * ((√D)⁻¹ : ℝ)) •
      mulVec (fun x => (p x : ℂ)) (g .value)) := by
    rw [eq_phaseGraph D hf hg hv hvf]; rfl
  rw [hvg]
  filter_upwards [weyl_coe D hf (g (.grad i b) + (Complex.I * ((√D)⁻¹ : ℝ)) •
      mulVec (fun x => (p x : ℂ)) (g .value)),
    Lp.coeFn_add (g (.grad i b)) ((Complex.I * ((√D)⁻¹ : ℝ)) • mulVec (fun x => (p x : ℂ)) (g .value)),
    Lp.coeFn_smul (Complex.I * ((√D)⁻¹ : ℝ)) (mulVec (fun x => (p x : ℂ)) (g .value)),
    Evo.mulVec_coe (Complex.continuous_ofReal.comp hpc) (g .value), hgF] with x a1 a2 a3 a4 a5
  have a4' : mulVec (fun x => (p x : ℂ)) (g .value) x = (p x : ℂ) * g .value x := a4
  rw [a1, a2, Pi.add_apply, a3, Pi.smul_apply, a4', a5, smul_eq_mul]
  have hfac : Complex.exp (field D f x * Complex.I) * (g (.grad i b) x +
      Complex.I * ((√D)⁻¹ : ℝ) * ((p x : ℂ) * (F x * ω .value x))) -
      Complex.exp (field D f x * Complex.I) * F x * ω (.grad i b) x =
      Complex.exp (field D f x * Complex.I) * ((g (.grad i b) x - F x * ω (.grad i b) x) +
        Complex.I * ((√D)⁻¹ : ℝ) * ((p x : ℂ) * (F x * ω .value x))) := by ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hy : ‖Complex.I * ((√D)⁻¹ : ℝ) * ((p x : ℂ) * (F x * ω .value x))‖ ^ 2 ≤
      C ^ 2 * D⁻¹ * (p x ^ 2 * ‖ω .value x‖ ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, hs2]
    have h1 : ‖F x‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hF x) 2
    calc D⁻¹ * (p x ^ 2 * (‖F x‖ ^ 2 * ‖ω .value x‖ ^ 2))
        = ‖F x‖ ^ 2 * (D⁻¹ * (p x ^ 2 * ‖ω .value x‖ ^ 2)) := by ring
      _ ≤ C ^ 2 * (D⁻¹ * (p x ^ 2 * ‖ω .value x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hpar : ∀ z z' : ℂ, ‖z + z'‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖z'‖ ^ 2 := fun z z' => by
    have h1 := norm_add_le z z'
    nlinarith [sq_nonneg (‖z‖ - ‖z'‖), norm_nonneg z, norm_nonneg z', norm_nonneg (z + z')]
  simp only [Pi.add_apply]
  refine (hpar _ _).trans ?_
  linarith

end LandauDrag
