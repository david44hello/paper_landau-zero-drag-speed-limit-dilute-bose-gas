-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DrivenField

@[expose] public section

/-!
# The limiting driven state as a curve in Fock space

For a curve `z` with `z' = -i (E z + u)` and the phase `θ' = -Re ⟨u, z⟩` the vector
`F = e^{iθ} |z⟩` solves `i F' = (H_G + X_G(u)) F`. The equation is checked against exponential
vectors, and the right side is continuous in norm.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DrivenProof

open StaticProof CurrentProof StrongProof

/-! ### Continuity of exponential vectors and of their derivatives -/

theorem inner_dvec_dvec (w y' z y : Lp ℂ 2 dbar) : ⟪dvec w y', dvec z y⟫_ℂ =
    (⟪y', z⟫_ℂ * ⟪w, y⟫_ℂ + ⟪y', y⟫_ℂ) * ⟪fvec w, fvec z⟫_ℂ := by
  have hsec : ∀ m, ⟪dfam w y' (m + 1), dfam z y (m + 1)⟫_ℂ =
      ⟪y', z⟫_ℂ * ⟪coherentState w m, dfam z y m⟫_ℂ +
        ⟪y', y⟫_ℂ * ⟪coherentState w m, coherentState z m⟫_ℂ := fun m => by
    rw [dfam_succ w, inner_cre, dfam_succ z]
    cases m with
    | zero => rw [ann_cre_zero, inner_smul_right, dfam_zero, inner_zero_right, mul_zero, zero_add]
    | succ m =>
      rw [ann_cre dbar y' y m (isBosonic_coherent z (m + 1)), inner_add_right, inner_smul_right,
        ann_coherent, map_smul, inner_smul_right, dfam_succ]
  have hs := lp.summable_inner (𝕜 := ℂ) (dvec w y') (dvec z y)
  rw [lp.inner_eq_tsum, hs.tsum_eq_zero_add]
  change ⟪dfam w y' 0, dfam z y 0⟫_ℂ + ∑' m, ⟪dfam w y' (m + 1), dfam z y (m + 1)⟫_ℂ = _
  rw [dfam_zero, inner_zero_left, zero_add]
  simp_rw [hsec]
  have s1 : Summable fun m => ⟪coherentState w m, dfam z y m⟫_ℂ :=
    lp.summable_inner (𝕜 := ℂ) (fvec w) (dvec z y)
  have s2 : Summable fun m => ⟪coherentState w m, coherentState z m⟫_ℂ :=
    lp.summable_inner (𝕜 := ℂ) (fvec w) (fvec z)
  rw [Summable.tsum_add (s1.mul_left _) (s2.mul_left _), tsum_mul_left, tsum_mul_left]
  have e1 := lp.inner_eq_tsum (𝕜 := ℂ) (fvec w) (dvec z y)
  have e2 := lp.inner_eq_tsum (𝕜 := ℂ) (fvec w) (fvec z)
  rw [inner_fvec_dvec] at e1
  change _ * ∑' m, ⟪(fvec w : FockFamily) m, (dvec z y : FockFamily) m⟫_ℂ +
    _ * ∑' m, ⟪(fvec w : FockFamily) m, (fvec z : FockFamily) m⟫_ℂ = _
  rw [← e1, ← e2]
  ring

/-- A map into a Hilbert space is continuous when its Gram kernel is. -/
theorem continuous_of_gram {X G : Type*} [TopologicalSpace X] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] {φ : X → G} (h : Continuous fun p : X × X => ⟪φ p.1, φ p.2⟫_ℂ) :
    Continuous φ := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ x, ‖φ x - φ x₀‖ = √(⟪φ x, φ x⟫_ℂ - ⟪φ x, φ x₀⟫_ℂ - ⟪φ x₀, φ x⟫_ℂ + ⟪φ x₀, φ x₀⟫_ℂ).re :=
    fun x => by
      have h1 : ⟪φ x, φ x⟫_ℂ - ⟪φ x, φ x₀⟫_ℂ - ⟪φ x₀, φ x⟫_ℂ + ⟪φ x₀, φ x₀⟫_ℂ =
          ((‖φ x - φ x₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [ofReal_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]; ring
      rw [h1, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [e]
  have c1 : Continuous fun x => ⟪φ x, φ x⟫_ℂ := h.comp (continuous_id.prodMk continuous_id)
  have c2 : Continuous fun x => ⟪φ x, φ x₀⟫_ℂ := h.comp (continuous_id.prodMk continuous_const)
  have c3 : Continuous fun x => ⟪φ x₀, φ x⟫_ℂ := h.comp (continuous_const.prodMk continuous_id)
  have c : Continuous fun x =>
      √(⟪φ x, φ x⟫_ℂ - ⟪φ x, φ x₀⟫_ℂ - ⟪φ x₀, φ x⟫_ℂ + ⟪φ x₀, φ x₀⟫_ℂ).re :=
    (Complex.continuous_re.comp (((c1.sub c2).sub c3).add continuous_const)).sqrt
  have h0 := c.tendsto x₀
  simpa using h0

theorem continuous_fvec : Continuous fvec := by
  refine continuous_of_gram ?_
  simp_rw [inner_fvec]
  fun_prop

theorem continuous_dvec : Continuous fun p : Lp ℂ 2 dbar × Lp ℂ 2 dbar => dvec p.1 p.2 := by
  refine continuous_of_gram ?_
  simp_rw [inner_dvec_dvec, inner_fvec]
  fun_prop

theorem isBosonic_dvec (z y : Lp ℂ 2 dbar) (m : ℕ) : IsBosonic dbar (dvec z y m) :=
  isBosonic_dfam z y m

theorem isBosonic_fvec (z : Lp ℂ 2 dbar) (m : ℕ) : IsBosonic dbar (fvec z m) :=
  isBosonic_coherent z m

/-! ### Bosonic vectors -/

/-- All sectors are bosonic. -/
def Bos (g : FockSpace) : Prop := ∀ m, IsBosonic dbar (g m)

theorem Bos.add {g g' : FockSpace} (h : Bos g) (h' : Bos g') : Bos (g + g') := fun m σ => by
  rw [lp.coeFn_add, Pi.add_apply, map_add, h m σ, h' m σ]

theorem Bos.smul {g : FockSpace} (h : Bos g) (r : ℂ) : Bos (r • g) := fun m σ => by
  rw [lp.coeFn_smul, Pi.smul_apply, map_smul, h m σ]

theorem Bos.sub {g g' : FockSpace} (h : Bos g) (h' : Bos g') : Bos (g - g') := fun m σ => by
  rw [lp.coeFn_sub, Pi.sub_apply, map_sub, h m σ, h' m σ]

/-- One sector of a vector. -/
def sector (m : ℕ) : FockSpace →L[ℂ] HN dbar m :=
  LinearMap.mkContinuous
    { toFun := fun g => g m
      map_add' := fun g g' => by rw [lp.coeFn_add, Pi.add_apply]
      map_smul' := fun r g => by rw [lp.coeFn_smul, Pi.smul_apply]; rfl } 1 fun g => by
    rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero g m

theorem Bos.integral {V : ℝ → FockSpace} (hV : Continuous V) (h : ∀ r, Bos (V r)) (p q : ℝ) :
    Bos (∫ r in p..q, V r) := fun m σ => by
  have e : (∫ r in p..q, V r : FockSpace) m = ∫ r in p..q, V r m :=
    ((sector m).intervalIntegral_comp_comm (hV.intervalIntegrable p q)).symm
  have hc : Continuous fun r => V r m := (sector m).continuous.comp hV
  rw [e, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable p q)]
  exact intervalIntegral.integral_congr fun r _ => h r m σ

/-! ### The curve -/

/-- The data of the limiting state: the amplitude `z`, the source `u` and `y = E z`. -/
structure IsAmp (z u y : ℝ → Lp ℂ 2 dbar) : Prop where
  cu : Continuous u
  cy : Continuous y
  dz : ∀ s, HasDerivAt z (-(Complex.I • (y s + u s))) s
  energy : ∀ s, (y s : Mom → ℂ) =ᵐ[dbar] fun k => (disp k : ℂ) * z s k

section Curve

variable {z u y : ℝ → Lp ℂ 2 dbar}

/-- The phase. -/
def phaseC (z u : ℝ → Lp ℂ 2 dbar) (s : ℝ) : ℝ := -∫ r in (0 : ℝ)..s, (⟪u r, z r⟫_ℂ).re

/-- The limiting state. -/
def stateC (z u : ℝ → Lp ℂ 2 dbar) (s : ℝ) : FockSpace :=
  Complex.exp (phaseC z u s * Complex.I) • fvec (z s)

/-- The vector `X_G(u_σ) F_s`. -/
def fieldC (z u : ℝ → Lp ℂ 2 dbar) (σ s : ℝ) : FockSpace :=
  Complex.exp (phaseC z u s * Complex.I) • (dvec (z s) (u σ) + ⟪u σ, z s⟫_ℂ • fvec (z s))

/-- The vector `(H_G + X_G(u_σ)) F_s`. -/
def velC (z u y : ℝ → Lp ℂ 2 dbar) (σ s : ℝ) : FockSpace :=
  Complex.exp (phaseC z u s * Complex.I) • dvec (z s) (y s) + fieldC z u σ s

/-- The vector `(1 + H_G) F_s`. -/
def coreC (z u y : ℝ → Lp ℂ 2 dbar) (s : ℝ) : FockSpace :=
  stateC z u s + Complex.exp (phaseC z u s * Complex.I) • dvec (z s) (y s)

theorem IsAmp.cz (h : IsAmp z u y) : Continuous z :=
  continuous_iff_continuousAt.2 fun s => (h.dz s).continuousAt

theorem IsAmp.phase_deriv (h : IsAmp z u y) (s : ℝ) :
    HasDerivAt (phaseC z u) (-(⟪u s, z s⟫_ℂ).re) s := by
  have hc : Continuous fun r => (⟪u r, z r⟫_ℂ).re := Complex.continuous_re.comp (h.cu.inner h.cz)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg

theorem IsAmp.cphase (h : IsAmp z u y) :
    Continuous fun s => Complex.exp (phaseC z u s * Complex.I) := by
  have h1 : Continuous (phaseC z u) :=
    continuous_iff_continuousAt.2 fun s => (h.phase_deriv s).continuousAt
  exact ((Complex.continuous_ofReal.comp h1).mul continuous_const).cexp

theorem IsAmp.continuous_vel (h : IsAmp z u y) :
    Continuous fun p : ℝ × ℝ => velC z u y p.1 p.2 := by
  have cz := h.cz.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have cu := h.cu.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have cy := h.cy.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have cp := h.cphase.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have c1 := continuous_dvec.comp (cz.prodMk cy)
  have c2 := continuous_dvec.comp (cz.prodMk cu)
  have c3 := continuous_fvec.comp cz
  have c4 : Continuous fun p : ℝ × ℝ => ⟪u p.1, z p.2⟫_ℂ := cu.inner cz
  exact (cp.smul c1).add (cp.smul (c2.add (c4.smul c3)))

theorem bos_state (s : ℝ) : Bos (stateC z u s) := Bos.smul (isBosonic_fvec _) _

theorem bos_field (σ s : ℝ) : Bos (fieldC z u σ s) :=
  (Bos.add (isBosonic_dvec _ _) (Bos.smul (isBosonic_fvec _) _)).smul _

theorem bos_vel (σ s : ℝ) : Bos (velC z u y σ s) :=
  (Bos.smul (isBosonic_dvec _ _) _).add (bos_field σ s)

theorem bos_core (s : ℝ) : Bos (coreC z u y s) :=
  (bos_state s).add (Bos.smul (isBosonic_dvec _ _) _)

theorem inner_energy_comm (h : IsAmp z u y) (s : ℝ) : ⟪z s, y s⟫_ℂ = ⟪y s, z s⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.energy s] with k hk
  rw [RCLike.inner_apply, RCLike.inner_apply, hk, map_mul, Complex.conj_ofReal]
  ring

/-- The equation against one exponential vector. -/
theorem IsAmp.weak_deriv (h : IsAmp z u y) (p : Lp ℂ 2 dbar) (s : ℝ) :
    HasDerivAt (fun s => ⟪fvec p, stateC z u s⟫_ℂ) ⟪fvec p, -(Complex.I • velC z u y s s)⟫_ℂ s := by
  have h1 : HasDerivAt (fun s => (phaseC z u s : ℂ) * Complex.I)
      (((-(⟪u s, z s⟫_ℂ).re : ℝ) : ℂ) * Complex.I) s := (h.phase_deriv s).ofReal_comp.mul_const _
  have h2 : HasDerivAt (fun s => ⟪p, z s⟫_ℂ) ⟪p, -(Complex.I • (y s + u s))⟫_ℂ s := by
    simpa using (hasDerivAt_const s p).inner ℂ (h.dz s)
  have h3 := (h.dz s).inner ℂ (h.dz s)
  have h4 := (h1.add ((h2.sub_const ((‖p‖ ^ 2 : ℝ) / 2 : ℂ)).sub (h3.div_const 2))).cexp
  have e : ∀ s, ⟪fvec p, stateC z u s⟫_ℂ = Complex.exp ((phaseC z u s : ℂ) * Complex.I +
      (⟪p, z s⟫_ℂ - (‖p‖ ^ 2 : ℝ) / 2 - ⟪z s, z s⟫_ℂ / 2)) := fun s => by
    rw [stateC, inner_smul_right, inner_fvec, ← Complex.exp_add, ← ofReal_norm_sq (z s)]
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall e)
  have hre : ((-(⟪u s, z s⟫_ℂ).re : ℝ) : ℂ) = -((⟪u s, z s⟫_ℂ + ⟪z s, u s⟫_ℂ) / 2) := by
    rw [← inner_conj_symm (z s) (u s), Complex.add_conj]
    push_cast
    ring
  have e5 := e s
  rw [stateC, inner_smul_right] at e5
  have e6 : ⟪fvec p, -(Complex.I • velC z u y s s)⟫_ℂ =
      -Complex.I * (⟪p, y s⟫_ℂ + ⟪p, u s⟫_ℂ + ⟪u s, z s⟫_ℂ) *
        (Complex.exp (phaseC z u s * Complex.I) * ⟪fvec p, fvec (z s)⟫_ℂ) := by
    rw [velC, fieldC]
    simp only [inner_neg_right, inner_smul_right, inner_add_right, inner_fvec_dvec]
    ring
  have e7 : ⟪p, -(Complex.I • (y s + u s))⟫_ℂ = -Complex.I * (⟪p, y s⟫_ℂ + ⟪p, u s⟫_ℂ) := by
    rw [inner_neg_right, inner_smul_right, inner_add_right]; ring
  have e8 : ⟪z s, -(Complex.I • (y s + u s))⟫_ℂ = -Complex.I * (⟪y s, z s⟫_ℂ + ⟪z s, u s⟫_ℂ) := by
    rw [inner_neg_right, inner_smul_right, inner_add_right, inner_energy_comm h s]; ring
  have e9 : ⟪-(Complex.I • (y s + u s)), z s⟫_ℂ = Complex.I * (⟪y s, z s⟫_ℂ + ⟪u s, z s⟫_ℂ) := by
    rw [inner_neg_left, inner_smul_left, inner_add_left, Complex.conj_I]; ring
  rw [e6, e5, hre, e7, e8, e9]
  change Complex.exp ((phaseC z u s : ℂ) * Complex.I +
    (⟪p, z s⟫_ℂ - (‖p‖ ^ 2 : ℝ) / 2 - ⟪z s, z s⟫_ℂ / 2)) * _ = _
  ring

/-- **The equation of the limiting state** in integrated form. -/
theorem IsAmp.increment (h : IsAmp z u y) (p q : ℝ) :
    stateC z u q - stateC z u p = -(Complex.I • ∫ r in p..q, velC z u y r r) := by
  have hc : Continuous fun r => velC z u y r r := by
    have hd : Continuous fun r : ℝ => ((r, r) : ℝ × ℝ) := continuous_id.prodMk continuous_id
    have hv := h.continuous_vel.comp hd
    exact hv
  have hb : Bos (-(Complex.I • ∫ r in p..q, velC z u y r r)) := by
    rw [← neg_smul]
    exact (Bos.integral hc (fun r => bos_vel r r) p q).smul _
  refine eq_of_inner ((bos_state q).sub (bos_state p)) hb fun w _ => ?_
  set ω := Complex.I • oneParticle w with hω
  have h1 : ∀ r, ⟪fvec ω, -(Complex.I • velC z u y r r)⟫_ℂ =
      -(Complex.I * innerSL ℂ (fvec ω) (velC z u y r r)) := fun r => by
    rw [inner_neg_right, inner_smul_right, innerSL_apply_apply]
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := p) (b := q)
    (fun r _ => h.weak_deriv ω r) (by
      simp_rw [h1]
      exact (continuous_const.mul ((innerSL ℂ (fvec ω)).continuous.comp hc)).neg.intervalIntegrable _ _)
  rw [inner_sub_right, ← h2]
  simp_rw [h1]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable p q), inner_neg_right,
    inner_smul_right, innerSL_apply_apply]

/-- The state is the resolvent of `(1 + H_G) F_s`. -/
theorem IsAmp.res_core (h : IsAmp z u y) (s : ℝ) : fop (resFun 1) (coreC z u y s) = stateC z u s := by
  set e := Complex.exp (phaseC z u s * Complex.I) with he
  have e1 : coreC z u y s = e • ((1 : ℂ) • fvec (z s) + dvec (z s) (y s)) := by
    rw [coreC, stateC, smul_add, one_smul]
  have e2 : fop (resFun 1) ((1 : ℂ) • fvec (z s) + dvec (z s) (y s)) = fvec (z s) := by
    refine fop_ext (isMul_res one_pos) fun m => ?_
    filter_upwards [affine_coherent_coe (h.energy s) 1 m] with k hk
    rw [hk, fvec_coe, ← mul_assoc, resFun, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith [total_nonneg k]), Complex.ofReal_one,
      one_mul]
  rw [e1, fop_eq (isMul_res one_pos), map_smul, ← fop_eq (isMul_res one_pos), e2, stateC]

theorem freeField_smul (v : Lp ℂ 2 dbar) (r : ℂ) (Ψ : FockFamily) :
    freeField v (r • Ψ) = r • freeField v Ψ := FreeCoherent.freeField_smul v r Ψ

theorem freeField_sub (v : Lp ℂ 2 dbar) (Φ Ψ : FockFamily) :
    freeField v (Φ - Ψ) = freeField v Φ - freeField v Ψ := by
  funext m
  cases m with
  | zero => simp only [freeField, Pi.sub_apply, map_sub]
  | succ m => simp only [freeField, Pi.sub_apply, map_sub]; abel

theorem field_state (σ s : ℝ) :
    (fieldC z u σ s : FockFamily) = freeField (u σ) (stateC z u s : FockFamily) := by
  rw [stateC, lp.coeFn_smul, freeField_smul, field_coherent, fieldC, lp.coeFn_smul]

/-- Two vectors of the domain with close values under `1 + H_G` have close images under the field. -/
theorem field_close {w v : Lp ℂ 2 dbar} (hwv : IsRoot w v) {g g' : FockSpace} (hg : Bos g)
    (hg' : Bos g') {x x' : FockSpace} (hx : (x : FockFamily) = freeField w (fop (resFun 1) g : FockSpace))
    (hx' : (x' : FockFamily) = freeField w (fop (resFun 1) g' : FockSpace)) :
    ‖x - x'‖ ≤ (2 * ‖v‖ + ‖w‖) * ‖g - g'‖ := by
  obtain ⟨x'', h1, h2, -, -⟩ := exists_field hwv (hg.sub hg')
  have e : x'' = x - x' := by
    refine lp.ext ?_
    rw [h1, fop_sub (isMul_res one_pos), lp.coeFn_sub, lp.coeFn_sub, hx, hx', freeField_sub]
  rwa [← e]

end Curve

end LandauDrag.DrivenProof
