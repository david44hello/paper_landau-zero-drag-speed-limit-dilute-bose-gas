-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.MomentumModes
public import LandauDrag.Targets.MomentumFixed

@[expose] public section

/-!
# Periodised tests on a large torus and the momentum mass

On a torus that is larger than the support of a test the periodised copies do not overlap. The
Fourier coefficients of the periodised test are the values of the transform. The momentum mass is
written as a sum over the plane waves.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.MomentumProof

open StaticProof CurrentProof

variable {K : ℝ} [Fact (0 < K)]

/-! ### Copies do not overlap -/

theorem exists_single {R : ℝ} (hK : 2 * R < K) (y : Torus K) : ∃ z : Fin 3 → ℤ,
    ∀ g : (Fin 3 → ℝ) → ℝ, (∀ v, R < eucl v → g v = 0) →
      periodize g y = g fun a => rep (y a) + K * z a := by
  have hK0 : 0 < K := Fact.out
  set p : (Fin 3 → ℤ) → (Fin 3 → ℝ) := fun z a => rep (y a) + K * z a with hp
  by_cases h : ∃ z, eucl (p z) ≤ R
  · obtain ⟨z, hz⟩ := h
    refine ⟨z, fun g hg => tsum_eq_single z fun z' hne => hg _ ?_⟩
    by_contra h'
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
    have h1 := (Evo.abs_le_eucl (p z) a).trans hz
    have h2 := (Evo.abs_le_eucl (p z') a).trans (not_lt.1 h')
    have h3 : (1 : ℝ) ≤ |(z' a : ℝ) - z a| := by
      have : (1 : ℤ) ≤ |z' a - z a| := Int.one_le_abs (sub_ne_zero.2 ha)
      exact_mod_cast this
    have h4 : K * |(z' a : ℝ) - z a| ≤ 2 * R := by
      calc K * |(z' a : ℝ) - z a| = |p z' a - p z a| := by
            rw [show p z' a - p z a = K * ((z' a : ℝ) - z a) by simp only [hp]; ring, abs_mul,
              abs_of_pos hK0]
        _ ≤ |p z' a| + |p z a| := abs_sub _ _
        _ ≤ 2 * R := by linarith
    nlinarith
  · push Not at h
    refine ⟨0, fun g hg => ?_⟩
    have h0 : ∀ z : Fin 3 → ℤ, g (p z) = 0 := fun z => hg _ (h z)
    have h1 : periodize g y = ∑' z, g (p z) := rfl
    rw [h1]
    simp only [h0, tsum_zero]
    exact (h0 0).symm

theorem abs_periodize_le {R : ℝ} (hK : 2 * R < K) {g : (Fin 3 → ℝ) → ℝ}
    (hg : ∀ v, R < eucl v → g v = 0) {B : ℝ} (hB : ∀ v, |g v| ≤ B) (y : Torus K) :
    |periodize g y| ≤ B := by
  obtain ⟨z, hz⟩ := exists_single hK y
  rw [hz g hg]; exact hB _

theorem periodize_mul {R : ℝ} (hK : 2 * R < K) {g u : (Fin 3 → ℝ) → ℝ}
    (hg : ∀ v, R < eucl v → g v = 0) (hu : ∀ v, R < eucl v → u v = 0) (y : Torus K) :
    periodize (fun v => g v * u v) y = periodize g y * periodize u y := by
  obtain ⟨z, hz⟩ := exists_single hK y
  rw [hz g hg, hz u hu, hz _ fun v hv => by rw [hg v hv, zero_mul]]

theorem isTest_mul {f g : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (hg : IsTest g) :
    IsTest fun v => f v * g v := ⟨hf.1.mul hg.1, hf.2.mul_right⟩

theorem perC_mul {R : ℝ} (hK : 2 * R < K) {g u : (Fin 3 → ℝ) → ℝ} (hg : IsTest g) (hu : IsTest u)
    (hgR : ∀ v, R < eucl v → g v = 0) (huR : ∀ v, R < eucl v → u v = 0) :
    (perC (isTest_mul hg hu) : C(Torus K, ℂ)) = perC hg * perC hu := by
  ext y
  rw [ContinuousMap.mul_apply, perC_apply, perC_apply, perC_apply, periodize_mul hK hgR huR,
    Complex.ofReal_mul]

theorem integral_perC {R : ℝ} (hK : 2 * R < K) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g)
    (hgR : ∀ v, R < eucl v → g v = 0) :
    ∫ v : Torus K, perC hg v = ((∫ v, g v : ℝ) : ℂ) := by
  rw [← Part1Proof.integral_periodize hg hgR hK, ← integral_complex_ofReal]
  rfl

theorem norm_perC {R : ℝ} (hK : 2 * R < K) {g : (Fin 3 → ℝ) → ℝ} (hg : IsTest g)
    (hgR : ∀ v, R < eucl v → g v = 0) :
    ‖cvec (perC hg : C(Torus K, ℂ))‖ = √(∫ v, g v * g v) := by
  have h : ((‖cvec (perC hg : C(Torus K, ℂ))‖ ^ 2 : ℝ) : ℂ) = ((∫ v, g v * g v : ℝ) : ℂ) := by
    rw [ofReal_norm_sq, cvec_inner,
      ← integral_perC hK (isTest_mul hg hg) (fun v hv => by rw [hgR v hv, zero_mul]),
      perC_mul hK hg hg hgR hgR]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [perC_apply, Complex.conj_ofReal, ContinuousMap.mul_apply]
  have h1 : ‖cvec (perC hg : C(Torus K, ℂ))‖ ^ 2 = ∫ v, g v * g v := by exact_mod_cast h
  rw [← h1, Real.sqrt_sq (norm_nonneg _)]

/-- The root of a weight. -/
def rootC {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsTest χ) : C(Torus K, ℂ) :=
  ⟨fun v => (√(periodize χ v) : ℂ), Complex.continuous_ofReal.comp
    (Evo.continuous_periodize' hχ).sqrt⟩

theorem rootC_mul {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) :
    (rootC hχ.1 * rootC hχ.1 : C(Torus K, ℂ)) = perC hχ.1 := by
  ext v
  change (√(periodize χ v) : ℂ) * (√(periodize χ v) : ℂ) = (periodize χ v : ℂ)
  have h : 0 ≤ periodize χ v := tsum_nonneg fun z => hχ.2.1 _
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt h]

theorem isRootW_rootC {R : ℝ} (hK : 2 * R < K) {χ : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ)
    (hχR : ∀ v, R < eucl v → χ v = 0) : IsRootW (rootC hχ.1 : C(Torus K, ℂ)) where
  real := ContinuousMap.ext fun _ => Complex.conj_ofReal _
  mean := by rw [rootC_mul hχ, integral_perC hK hχ.1 hχR, hχ.2.2, Complex.ofReal_one]

/-! ### Fourier coefficients -/

theorem chr_toTorus (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) : chr n (toTorus x : Torus K) =
    Complex.exp ((∑ a, momentum K n a * x a : ℝ) * Complex.I) := by
  have hK : (K : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < K).ne'
  change ∏ b, _root_.fourier (n b) ((x b : ℝ) : AddCircle K) = _
  simp only [fourier_coe_apply]
  rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [momentum]; push_cast; field_simp

theorem toTorus_rep (y : Torus K) (z : Fin 3 → ℤ) :
    (toTorus fun a => rep (y a) + K * z a) = y := by
  funext a
  have h1 : ((rep (y a) : ℝ) : AddCircle K) = y a := AddCircle.coe_equivIco
  have h2 : ((K * z a : ℝ) : AddCircle K) = 0 := by
    rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [toTorus, AddCircle.coe_add, h1, h2, add_zero]

/-- **The Fourier coefficients of a periodised test.** -/
theorem inner_planeWave_orbital {R : ℝ} (hK : 2 * R < K) {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h)
    (hR : ∀ v, R < eucl v → h v = 0) (n : Fin 3 → ℤ) :
    ⟪planeWave K n, orbital K h⟫_ℂ = (kap K : ℂ) * fourier h (momentum K n) := by
  set k := momentum K n with hk
  set θ : (Fin 3 → ℝ) → ℝ := fun x => ∑ a, k a * x a with hθ
  have hθs : ContDiff ℝ (⊤ : ℕ∞) θ := by fun_prop
  have hc : IsTest fun x => h x * Real.cos (θ x) := ⟨hh.1.mul hθs.cos, hh.2.mul_right⟩
  have hs : IsTest fun x => h x * Real.sin (θ x) := ⟨hh.1.mul hθs.sin, hh.2.mul_right⟩
  have hcR : ∀ v, R < eucl v → h v * Real.cos (θ v) = 0 := fun v hv => by rw [hR v hv, zero_mul]
  have hsR : ∀ v, R < eucl v → h v * Real.sin (θ v) = 0 := fun v hv => by rw [hR v hv, zero_mul]
  have hexp : ∀ t : ℝ, Complex.exp (-(t : ℂ) * Complex.I) =
      (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := fun t => by
    rw [← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h1 : ∀ v : Torus K, conj (chr n v) * perC hh v = perC hc v - Complex.I * perC hs v := by
    intro v
    obtain ⟨z, hz⟩ := exists_single hK v
    set x : Fin 3 → ℝ := fun a => rep (v a) + K * z a with hx
    have h2 : chr n v = Complex.exp ((θ x : ℝ) * Complex.I) := by
      rw [← toTorus_rep v z, chr_toTorus]
    rw [perC_apply, perC_apply, perC_apply, hz h hR, hz _ hcR, hz _ hsR, h2, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul, hexp]
    push_cast; ring
  have h3 : fourier h k = ((∫ x, h x * Real.cos (θ x) : ℝ) : ℂ) -
      Complex.I * ((∫ x, h x * Real.sin (θ x) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_sub (hc.1.continuous.integrable_of_hasCompactSupport hc.2).ofReal
        ((hs.1.continuous.integrable_of_hasCompactSupport hs.2).ofReal.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [hexp]
    change ((Real.cos (θ x) : ℂ) - Complex.I * (Real.sin (θ x) : ℂ)) * (h x : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_mul]; ring
  have hi : ∀ φ : C(Torus K, ℂ), Integrable φ := fun φ =>
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [planeWave_smul, orbital_eq hh, inner_smul_left, Complex.conj_ofReal, cvec_inner,
    integral_congr_ae (Eventually.of_forall h1), integral_sub (hi _) ((hi _).const_mul _),
    integral_const_mul, integral_perC hK hc hcR, integral_perC hK hs hsR, h3]

/-! ### The momentum mass as a sum -/

section Mass

variable {N : ℕ}

/-- The mass of the plane wave `n`. -/
def wt (Φ : H (L := K) N) (n : Fin 3 → ℤ) : ℝ := kap K ^ 2 * ‖annN (planeWave K n) Φ‖ ^ 2

/-- The integral of a function of the momentum with respect to the momentum mass. -/
def massInt (φ : Mom → ℝ) (Φ : H (L := K) N) : ℝ :=
  ∑' n : Fin 3 → ℤ, if n = 0 then 0 else φ (momentum K n) * wt Φ n

theorem wt_nonneg (Φ : H (L := K) N) (n : Fin 3 → ℤ) : 0 ≤ wt Φ n := by unfold wt; positivity

theorem enorm_annN (u : Lp ℂ 2 (volume : Measure (Torus K))) (Φ : H (L := K) N) :
    occMean u Φ = ENNReal.ofReal (‖annN u Φ‖ ^ 2) := by
  cases N with
  | zero =>
    have h : ‖annN u Φ‖ = 0 := by
      change ‖(0 : H (L := K) (0 - 1))‖ = 0
      simp
    rw [h]; simp [occMean]
  | succ M => exact enorm_sq_eq_ofReal _

theorem hasSum_wt {Φ : H (L := K) N} (hN : 0 < N) (hb : IsBosonic volume Φ) :
    HasSum (wt Φ) (kap K ^ 2 * (N * ‖Φ‖ ^ 2)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h1 := hasSum_adjoint_tensor volume (waveBasis K) Φ Φ
  simp only [waveBasis_apply, ← ofReal_norm_sq] at h1
  have h2 : HasSum (fun n => ‖(tensorWith volume M (planeWave K n)).adjoint Φ‖ ^ 2) (‖Φ‖ ^ 2) := by
    exact_mod_cast h1
  refine ((h2.mul_left ((M : ℝ) + 1)).mul_left (kap K ^ 2)).congr_fun (fun n => ?_) |>.trans_eq ?_
  · rw [wt, annN_eq _ hb, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity)]
    rfl
  · push_cast; rfl

theorem summable_mass {Φ : H (L := K) N} (hs : Summable (wt Φ)) {φ : Mom → ℝ} {B : ℝ}
    (hφ : ∀ k, |φ k| ≤ B) :
    Summable fun n : Fin 3 → ℤ => if n = 0 then 0 else φ (momentum K n) * wt Φ n := by
  refine Summable.of_norm_bounded (hs.mul_left B) fun n => ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hφ 0)
  split_ifs with h
  · rw [norm_zero]; exact mul_nonneg hB (wt_nonneg _ _)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (wt_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (hφ _) (wt_nonneg _ _)

theorem massInt_nonneg {φ : Mom → ℝ} (hφ : ∀ k, 0 ≤ φ k) (Φ : H (L := K) N) : 0 ≤ massInt φ Φ :=
  tsum_nonneg fun n => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hφ _) (wt_nonneg _ _)

theorem massInt_mono {Φ : H (L := K) N} (hs : Summable (wt Φ)) {φ ψ : Mom → ℝ} {B B' : ℝ}
    (hφ : ∀ k, |φ k| ≤ B) (hψ : ∀ k, |ψ k| ≤ B') (h : ∀ k, φ k ≤ ψ k) :
    massInt φ Φ ≤ massInt ψ Φ :=
  (summable_mass hs hφ).tsum_le_tsum (fun n => by
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right (h _) (wt_nonneg _ _)) (summable_mass hs hψ)

theorem massInt_add {Φ : H (L := K) N} (hs : Summable (wt Φ)) {φ ψ : Mom → ℝ} {B B' : ℝ}
    (hφ : ∀ k, |φ k| ≤ B) (hψ : ∀ k, |ψ k| ≤ B') :
    massInt (fun k => φ k + ψ k) Φ = massInt φ Φ + massInt ψ Φ := by
  rw [massInt, massInt, massInt, ← (summable_mass hs hφ).tsum_add (summable_mass hs hψ)]
  refine tsum_congr fun n => ?_
  split_ifs
  · rw [add_zero]
  · ring

theorem massInt_smul (r : ℝ) (φ : Mom → ℝ) (Φ : H (L := K) N) :
    massInt (fun k => r * φ k) Φ = r * massInt φ Φ := by
  rw [massInt, massInt, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  split_ifs
  · rw [mul_zero]
  · ring

theorem momMass_eq {Φ : H (L := K) N} (hs : Summable (wt Φ)) (A : Set Mom) :
    momMass A Φ = ENNReal.ofReal (massInt (A.indicator 1) Φ) := by
  have hK : 0 < K := Fact.out
  have hbd : ∀ k, |A.indicator (1 : Mom → ℝ) k| ≤ 1 := fun k => by
    by_cases hk : k ∈ A <;> simp [hk]
  have hκ : (ENNReal.ofReal (K ^ 3))⁻¹ = ENNReal.ofReal (kap K ^ 2) := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [kap, inv_pow, Real.sq_sqrt (by positivity)]
  rw [momMass, massInt, ENNReal.ofReal_tsum_of_nonneg (fun n => ?_) (summable_mass hs hbd)]
  · rw [hκ, ← ENNReal.tsum_mul_left]
    refine (tsum_subtype {n : Fin 3 → ℤ | n ≠ 0 ∧ momentum K n ∈ A}
      fun n => ENNReal.ofReal (kap K ^ 2) * occMean (planeWave K n) Φ).trans ?_
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · rw [Set.indicator_of_notMem (fun h => h.1 hn)]; simp [hn]
    · by_cases hA : momentum K n ∈ A
      · have h1 : n ∈ {n : Fin 3 → ℤ | n ≠ 0 ∧ momentum K n ∈ A} := ⟨hn, hA⟩
        rw [Set.indicator_of_mem h1]
        simp only [hn, if_false, Set.indicator_of_mem hA, Pi.one_apply, one_mul]
        rw [enorm_annN, wt, ENNReal.ofReal_mul (sq_nonneg _)]
      · rw [Set.indicator_of_notMem (fun h => hA h.2)]
        simp [hn, hA]
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (wt_nonneg _ _)

/-- **The norm of `a(h) Φ` as an integral over the momentum mass**, for `h` of integral zero. -/
theorem norm_annN_orbital {R : ℝ} (hK : 2 * R < K) {h : (Fin 3 → ℝ) → ℝ} (hh : IsTest h)
    (hR : ∀ v, R < eucl v → h v = 0) (h0 : ∫ x, h x = 0) {Φ : H (L := K) N}
    (hb : IsBosonic volume Φ) (hT : ∀ y : Torus K, translate y Φ = Φ) :
    ‖annN (orbital K h) Φ‖ ^ 2 = massInt (fun k => ‖fourier h k‖ ^ 2) Φ := by
  rw [← (hasSum_annN hb hT (orbital K h)).tsum_eq, massInt]
  refine tsum_congr fun n => ?_
  rw [inner_planeWave_orbital hK hh hR, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg kap_pos.le]
  split_ifs with hn
  · have h1 : momentum K n = 0 := by funext a; simp [momentum, hn]
    rw [h1, Drag.fourier_zero, h0]; simp
  · rw [wt]; ring

end Mass

end LandauDrag.MomentumProof
