-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock
public import LandauDrag.Targets.FreeCoherent
public import LandauDrag.Targets.FreeFourier
public import LandauDrag.Targets.FreeTotal

@[expose] public section

/-!
# Facts about the limiting free field

Coherent states, the field exponential acting on them, and density of the exponential vectors
(Section 4.1 of the paper).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace LandauDrag

/-- The Fock inner product of two families. -/
def fockInner (Φ Ψ : FockFamily) : ℂ := ∑' m, ⟪Φ m, Ψ m⟫_ℂ

/-- The one-particle evolution, multiplication by `e^{-itE(k)}`. -/
def rotate (t : ℝ) (z : Lp ℂ 2 dbar) : Lp ℂ 2 dbar :=
  toL2 dbar fun k => Complex.exp (-(t * disp k : ℝ) * Complex.I) * z k

theorem oneParticle_coe {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    (oneParticle f : Mom → ℂ) =ᵐ[dbar] fun k => (√(struct k) : ℂ) * fourier f k := FreeFourier.oneParticle_coe hf

/-- Inner products of the vectors `u_f` are real. -/
theorem inner_oneParticle_real {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) :
    (⟪oneParticle f, oneParticle g⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.1 (FreeFourier.conj_inner_oneParticle hf hg)

/-- The energy sum rule `∫ E S |f̂|² = ∫ |∇f|²`. -/
theorem energy_sum_rule {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    Integrable (fun k => disp k * (struct k * ‖fourier f k‖ ^ 2)) dbar ∧
      ∫ k, disp k * (struct k * ‖fourier f k‖ ^ 2) ∂dbar =
        ∫ x, ∑ b, fderiv ℝ f x (Pi.single b 1) ^ 2 := FreeFourier.energy_sum hf

theorem coherentState_zero : coherentState 0 = vacuum := by
  funext m
  rw [FreeCoherent.coherentState_apply]
  cases m with
  | zero =>
    rw [vacuum, Pi.single_eq_same, FreeTensor.expo, FreeTensor.pow]
    simp
  | succ m =>
    rw [vacuum, Pi.single_eq_of_ne (Nat.succ_ne_zero m), FreeTensor.expo, FreeTensor.pow_succ,
      ← FreeTensor.tens_apply, map_zero, _root_.zero_apply, smul_zero, smul_zero]

theorem inner_coherentState (z w : Lp ℂ 2 dbar) (m : ℕ) :
    ⟪coherentState z m, coherentState w m⟫_ℂ =
      Complex.exp (-((‖z‖ ^ 2 : ℝ) / 2) - (‖w‖ ^ 2 : ℝ) / 2) *
        (⟪z, w⟫_ℂ ^ m / (m.factorial : ℂ)) := by
  rw [FreeCoherent.coherentState_apply, FreeCoherent.coherentState_apply, inner_smul_left,
    inner_smul_right, FreeTensor.inner_expo, Complex.conj_ofReal, ← mul_assoc, Complex.ofReal_exp,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem hasSum_inner_coherentState (z w : Lp ℂ 2 dbar) :
    HasSum (fun m => ⟪coherentState z m, coherentState w m⟫_ℂ)
      (Complex.exp (⟪z, w⟫_ℂ - (‖z‖ ^ 2 : ℝ) / 2 - (‖w‖ ^ 2 : ℝ) / 2)) := by
  have h1 := (NormedSpace.expSeries_div_hasSum_exp ⟪z, w⟫_ℂ).mul_left
    (Complex.exp (-((‖z‖ ^ 2 : ℝ) / 2) - (‖w‖ ^ 2 : ℝ) / 2))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at h1
  simp_rw [inner_coherentState]
  convert h1 using 2
  ring

theorem fockNormSq_eq (Ψ : FockFamily) : fockNormSq Ψ = ∑' m, ENNReal.ofReal (‖Ψ m‖ ^ 2) := by
  rw [fockNormSq]
  refine tsum_congr fun m => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem fockNormSq_coherentState (z : Lp ℂ 2 dbar) : fockNormSq (coherentState z) = 1 := by
  have h1 := hasSum_inner_coherentState z z
  have h2 : ⟪z, z⟫_ℂ - (‖z‖ ^ 2 : ℝ) / 2 - (‖z‖ ^ 2 : ℝ) / 2 = 0 := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    simp only [Complex.coe_algebraMap]
    ring
  have h3 : ∀ m, ⟪coherentState z m, coherentState z m⟫_ℂ = ((‖coherentState z m‖ ^ 2 : ℝ) : ℂ) :=
    fun m => by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h2, Complex.exp_zero, funext h3, ← Complex.ofReal_one, Complex.hasSum_ofReal] at h1
  rw [fockNormSq_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) h1.summable,
    h1.tsum_eq, ENNReal.ofReal_one]

theorem fockInner_coherentState (z w : Lp ℂ 2 dbar) :
    fockInner (coherentState z) (coherentState w) =
      Complex.exp (⟪z, w⟫_ℂ - (‖z‖ ^ 2 : ℝ) / 2 - (‖w‖ ^ 2 : ℝ) / 2) := (hasSum_inner_coherentState z w).tsum_eq

/-- The power series of the field exponential converges on coherent states. -/
theorem hasSum_freeWeyl_coherentState (u z : Lp ℂ 2 dbar) (m : ℕ) :
    HasSum (fun n : ℕ => (Complex.I ^ n / (n.factorial : ℂ)) •
      ((freeField u)^[n] (coherentState z)) m) (freeWeyl u (coherentState z) m) := by
  rw [FreeCoherent.freeWeyl_coherent]
  exact FreeCoherent.hasSum_curve u z m

/-- The field exponential shifts coherent states:
`W_G(u) |z⟩ = e^{i Re⟨u, z⟩} |z + i u⟩`. -/
theorem freeWeyl_coherentState (u z : Lp ℂ 2 dbar) :
    freeWeyl u (coherentState z) =
      Complex.exp ((⟪u, z⟫_ℂ).re * Complex.I) • coherentState (z + Complex.I • u) := by
  rw [FreeCoherent.freeWeyl_coherent, FreeCoherent.curve_one]

theorem freeWeyl_smul (u : Lp ℂ 2 dbar) (c : ℂ) (Ψ : FockFamily) :
    freeWeyl u (c • Ψ) = c • freeWeyl u Ψ := by
  funext m
  change ∑' n : ℕ, (Complex.I ^ n / (n.factorial : ℂ)) • ((freeField u)^[n] (c • Ψ)) m =
    c • ∑' n : ℕ, (Complex.I ^ n / (n.factorial : ℂ)) • ((freeField u)^[n] Ψ) m
  rw [← tsum_const_smul'']
  refine tsum_congr fun n => ?_
  rw [FreeCoherent.iterate_freeField_smul, Pi.smul_apply, smul_comm]

/-- Multiplication by a measurable phase preserves square integrability. -/
theorem memLp_phase {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {θ : Y → ℝ}
    (hθ : Measurable θ) (F : Lp ℂ 2 ν) :
    MemLp (fun k => Complex.exp (-(θ k : ℝ) * Complex.I) * F k) 2 ν := by
  refine (Lp.memLp F).mono (Measurable.aestronglyMeasurable (by fun_prop) |>.mul
    (Lp.aestronglyMeasurable F)) (Eventually.of_forall fun k => ?_)
  rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem rotate_coe (t : ℝ) (z : Lp ℂ 2 dbar) : (rotate t z : Mom → ℂ) =ᵐ[dbar]
    fun k => Complex.exp (-(t * disp k : ℝ) * Complex.I) * z k :=
  FreeTensor.toL2_coe (memLp_phase (FreeFourier.continuous_disp.measurable.const_mul t) z)

theorem norm_rotate (t : ℝ) (z : Lp ℂ 2 dbar) : ‖rotate t z‖ = ‖z‖ := by
  refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_) <;>
  · filter_upwards [rotate_coe t z] with k hk
    rw [hk, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem freeEvolve_coherentState (t : ℝ) (z : Lp ℂ 2 dbar) :
    freeEvolve t (coherentState z) = coherentState (rotate t z) := by
  funext m
  refine FreeTensor.toL2_eq ?_
  have h1 : ∀ w : Lp ℂ 2 dbar, (coherentState w m : (Fin m → Mom) → ℂ)
      =ᵐ[Measure.pi fun _ : Fin m => dbar] fun k =>
        ((Real.exp (-‖w‖ ^ 2 / 2) / √(m.factorial) : ℝ) : ℂ) * ∏ j, w (k j) := fun w => by
    rw [coherentState, FreeTensor.toL2_prod]
    filter_upwards [Lp.coeFn_smul ((Real.exp (-‖w‖ ^ 2 / 2) / √(m.factorial) : ℝ) : ℂ)
      (FreeTensor.pow dbar w m), FreeTensor.pow_coe dbar w m] with k h2 h3
    rw [h2, Pi.smul_apply, h3, smul_eq_mul]
  have h2 : ∀ᵐ k ∂(Measure.pi fun _ : Fin m => dbar), ∀ j : Fin m, rotate t z (k j) =
      Complex.exp (-(t * disp (k j) : ℝ) * Complex.I) * z (k j) :=
    ae_all_iff.2 fun j =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => dbar) j).ae (rotate_coe t z)
  filter_upwards [h1 (rotate t z), h1 z, h2] with k h3 h4 h5
  rw [h3, h4, norm_rotate, Finset.prod_congr rfl fun j _ => h5 j, Finset.prod_mul_distrib,
    ← Complex.exp_sum, ← Finset.sum_mul]
  have h6 : ∑ j, (-((t * disp (k j) : ℝ) : ℂ)) = -((t * ∑ j, disp (k j) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
  rw [h6]
  ring

theorem freeEvolve_smul (t : ℝ) (c : ℂ) (Ψ : FockFamily) :
    freeEvolve t (c • Ψ) = c • freeEvolve t Ψ := by
  funext m
  have hθ : Measurable fun k : Fin m → Mom => t * ∑ j, disp (k j) :=
    (Finset.measurable_sum _ fun j _ =>
      FreeFourier.continuous_disp.measurable.comp (measurable_pi_apply j)).const_mul t
  refine FreeTensor.toL2_eq ?_
  filter_upwards [Lp.coeFn_smul c (freeEvolve t Ψ m), Lp.coeFn_smul c (Ψ m),
    FreeTensor.toL2_coe (memLp_phase hθ (Ψ m))] with k h1 h2 h3
  rw [Pi.smul_apply, h1, Pi.smul_apply, Pi.smul_apply, h2, Pi.smul_apply, freeEvolve, h3,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The exponential vectors are coherent states. -/
theorem freeWeyl_vacuum (u : Lp ℂ 2 dbar) :
    freeWeyl u vacuum = coherentState (Complex.I • u) := by
  rw [← coherentState_zero, freeWeyl_coherentState, inner_zero_right, zero_add]
  simp

/-- The vacuum expectation of a field exponential. -/
theorem vacuumPart_freeWeyl (u : Lp ℂ 2 dbar) :
    vacuumPart (freeWeyl u vacuum) = Real.exp (-‖u‖ ^ 2 / 2) := by
  rw [freeWeyl_vacuum, vacuumPart, ← coherentState_zero, inner_coherentState, norm_smul,
    Complex.norm_I, one_mul, Complex.ofReal_exp]
  simp [neg_div]

theorem fockNormSq_ne_top_iff (Ψ : FockFamily) :
    fockNormSq Ψ ≠ ⊤ ↔ Summable fun m => ‖Ψ m‖ ^ 2 := by
  have h1 : fockNormSq Ψ = ∑' m, ((‖Ψ m‖₊ ^ 2 : NNReal) : ℝ≥0∞) := by
    rw [fockNormSq]
    refine tsum_congr fun m => ?_
    rw [ENNReal.coe_pow]
    rfl
  rw [h1, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simp

/-- Fock space as a Hilbert sum. -/
abbrev FockSpace : Type := lp (fun m : ℕ => HN dbar m) 2

theorem memℓp_iff (Ψ : FockFamily) : Memℓp Ψ 2 ↔ Summable fun m => ‖Ψ m‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

theorem summable_inner_family {Φ Ψ : FockFamily} (hΦ : Summable fun m => ‖Φ m‖ ^ 2)
    (hΨ : Summable fun m => ‖Ψ m‖ ^ 2) : Summable fun m => ⟪Φ m, Ψ m⟫_ℂ :=
  lp.summable_inner (𝕜 := ℂ) (⟨Φ, (memℓp_iff Φ).2 hΦ⟩ : FockSpace) ⟨Ψ, (memℓp_iff Ψ).2 hΨ⟩

theorem summable_coherentState (z : Lp ℂ 2 dbar) : Summable fun m => ‖coherentState z m‖ ^ 2 :=
  (fockNormSq_ne_top_iff _).1 (by rw [fockNormSq_coherentState]; exact ENNReal.one_ne_top)

/-- A power series on the real line that vanishes identically has zero coefficients. -/
theorem coeff_eq_zero {a : ℕ → ℂ} (h : ∀ t : ℝ, HasSum (fun n => t ^ n • a n) 0) (n : ℕ) :
    a n = 0 := by
  set p : FormalMultilinearSeries ℝ ℝ ℂ :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n) with hp
  have hc : ∀ n, p.coeff n = a n := fun n => by
    simp [hp, FormalMultilinearSeries.coeff]
  have h1 : HasFPowerSeriesAt (0 : ℝ → ℂ) p 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Eventually.of_forall fun t => ?_
    simp_rw [hc]
    exact h t
  rw [← hc n, h1.eq_zero]
  simp [FormalMultilinearSeries.coeff]

theorem pow_smul_vec (c : ℂ) (u : Lp ℂ 2 dbar) (m : ℕ) :
    FreeTensor.pow dbar (c • u) m = c ^ m • FreeTensor.pow dbar u m := by
  induction m with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ m ih =>
    rw [FreeTensor.pow_succ, FreeTensor.pow_succ, ih, map_smul, FreeTensor.tensorWith_smul_left,
      _root_.smul_apply, smul_smul, pow_succ]

/-- A family orthogonal to the exponential vectors `Exp(i t u)` for all real `t` is orthogonal to
all tensor powers of `u`. -/
theorem inner_pow_eq_zero {Ψ : FockFamily} (hs : Summable fun m => ‖Ψ m‖ ^ 2) {u : Lp ℂ 2 dbar}
    (h : ∀ t : ℝ, fockInner (coherentState (Complex.I • (t : ℂ) • u)) Ψ = 0) (m : ℕ) :
    ⟪FreeTensor.pow dbar u m, Ψ m⟫_ℂ = 0 := by
  set a : ℕ → ℂ := fun m => (starRingEnd ℂ Complex.I) ^ m *
    ((((√(m.factorial))⁻¹ : ℝ) : ℂ) * ⟪FreeTensor.pow dbar u m, Ψ m⟫_ℂ) with ha
  have h1 : ∀ t : ℝ, HasSum (fun n => t ^ n • a n) 0 := fun t => by
    set w := Complex.I • (t : ℂ) • u with hw
    have h2 : HasSum (fun m => ⟪coherentState w m, Ψ m⟫_ℂ) 0 := by
      rw [← h t]
      exact (summable_inner_family (summable_coherentState w) hs).hasSum
    have h3 := h2.mul_left (((Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ)⁻¹)
    rw [mul_zero] at h3
    refine h3.congr_fun fun n => ?_
    have h4 : ((Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    rw [FreeCoherent.coherentState_apply, inner_smul_left, Complex.conj_ofReal, ← mul_assoc,
      inv_mul_cancel₀ h4, one_mul, FreeTensor.expo, inner_smul_left, Complex.conj_ofReal, hw,
      smul_smul, pow_smul_vec, inner_smul_left, map_pow, map_mul, Complex.conj_ofReal, ha,
      Complex.real_smul]
    push_cast
    ring
  have h5 := coeff_eq_zero h1 m
  have h6 : (((√(m.factorial))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')
  have h7 : (starRingEnd ℂ Complex.I) ^ m ≠ 0 := pow_ne_zero _ (by simp)
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left h7)).resolve_left h6

/-- The exponential vectors of tests are dense: a symmetric family of finite norm that is
orthogonal to all of them is zero. -/
theorem eq_zero_of_orthogonal {Ψ : FockFamily} (hsym : ∀ m, IsBosonic dbar (Ψ m))
    (hfin : fockNormSq Ψ ≠ ⊤)
    (h : ∀ f, IsTest f → fockInner (freeWeyl (oneParticle f) vacuum) Ψ = 0) : Ψ = 0 := by
  have hs := (fockNormSq_ne_top_iff Ψ).1 hfin
  set V : Set (Lp ℂ 2 dbar) := {u | ∃ f, IsTest f ∧ oneParticle f = u} with hVdef
  have hV : ∀ u ∈ V, ∀ v ∈ V, ∀ t : ℝ, u + (t : ℂ) • v ∈ V := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ t
    exact ⟨_, FreeFourier.oneParticle_combination hf hg t⟩
  have hne : V.Nonempty := ⟨_, fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero⟩, rfl⟩
  have htot : ∀ Φ : Lp ℂ 2 dbar, (∀ v ∈ V, ⟪v, Φ⟫_ℂ = 0) → Φ = 0 := fun Φ hΦ =>
    FreeFourier.oneParticle_total fun f hf => hΦ _ ⟨f, hf, rfl⟩
  funext m
  refine FreeTotal.eq_zero_of_pow dbar hne hV htot m (hsym m) fun u hu => ?_
  have hray : ∀ t : ℝ, (t : ℂ) • u ∈ V := fun t => by
    have h1 := hV u hu u hu (t - 1)
    have h2 : u + ((t - 1 : ℝ) : ℂ) • u = (t : ℂ) • u := by push_cast; module
    rwa [h2] at h1
  refine inner_pow_eq_zero hs (fun t => ?_) m
  obtain ⟨f, hf, hfu⟩ := hray t
  rw [← hfu, ← freeWeyl_vacuum]
  exact h f hf

theorem fockNormSq_coe (x : FockSpace) : fockNormSq (x : FockFamily) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) x
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h1
  rw [fockNormSq_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) h1.summable,
    h1.tsum_eq]

/-- Every coherent state is a limit of finite sums of exponential vectors of tests. -/
theorem coherentState_approx (z : Lp ℂ 2 dbar) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ), (∀ j, IsTest (w j)) ∧
      fockNormSq (coherentState z - freeWeylSum c w) < ENNReal.ofReal (ε ^ 2) := by
  let vec : Lp ℂ 2 dbar → FockSpace := fun w =>
    ⟨coherentState w, (memℓp_iff _).2 (summable_coherentState w)⟩
  let S : Set FockSpace := {x | ∃ f, IsTest f ∧ vec (Complex.I • oneParticle f) = x}
  have hmem : vec z ∈ (Submodule.span ℂ S).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro Ψ hΨ
    have hsum : Summable fun m => ‖Ψ m‖ ^ 2 := (memℓp_iff _).1 (lp.memℓp Ψ)
    set Φ : FockFamily := fun m => symmetrize dbar m (Ψ m) with hΦ
    have hΦs : Summable fun m => ‖Φ m‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun m => by positivity) (fun m =>
        pow_le_pow_left₀ (norm_nonneg _) (FreeTensor.norm_symmetrize_le dbar m (Ψ m)) 2) hsum
    have hcoh : ∀ w m, symmetrize dbar m (coherentState w m) = coherentState w m := fun w m => by
      rw [coherentState, FreeTensor.toL2_prod, map_smul,
        FreeTensor.symmetrize_of_bosonic dbar (FreeTensor.isBosonic_pow dbar w m)]
    have hzero : Φ = 0 := by
      refine eq_zero_of_orthogonal (fun m => FreeTensor.isBosonic_symmetrize dbar m (Ψ m))
        ((fockNormSq_ne_top_iff _).2 hΦs) fun f hf => ?_
      have h1 := (Submodule.mem_orthogonal _ _).1 hΨ (vec (Complex.I • oneParticle f))
        (Submodule.subset_span ⟨f, hf, rfl⟩)
      rw [lp.inner_eq_tsum] at h1
      rw [freeWeyl_vacuum, fockInner, ← h1]
      refine tsum_congr fun m => ?_
      rw [hΦ, ← FreeTensor.inner_symmetrize_left, hcoh]
    rw [lp.inner_eq_tsum]
    have h2 : ∀ m, ⟪Ψ m, vec z m⟫_ℂ = 0 := fun m => by
      change ⟪Ψ m, coherentState z m⟫_ℂ = 0
      rw [← hcoh z m, ← FreeTensor.inner_symmetrize_left]
      change ⟪Φ m, coherentState z m⟫_ℂ = 0
      rw [hzero, Pi.zero_apply, inner_zero_left]
    rw [tsum_congr h2, tsum_zero]
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.1 hmem ε hε
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 hy
  choose w hw hwg using fun j => (g j).2
  refine ⟨n, c, w, hw, ?_⟩
  have h3 : coherentState z - freeWeylSum c w = ((vec z - y : FockSpace) : FockFamily) := by
    rw [lp.coeFn_sub, ← hg, lp.coeFn_sum, freeWeylSum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lp.coeFn_smul, ← hwg j, freeWeyl_vacuum]
  rw [h3, fockNormSq_coe]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  rw [dist_eq_norm] at hdist
  exact pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero

end LandauDrag
