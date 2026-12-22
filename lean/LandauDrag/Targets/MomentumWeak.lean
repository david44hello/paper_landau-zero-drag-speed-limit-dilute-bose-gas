-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.MomentumLimit
public import LandauDrag.Targets.MomentumTests

@[expose] public section

/-!
# Weak convergence of the momentum mass

The lower bound (3.6) holds for every test of integral zero, and squares of transforms of such tests
approximate every even function. The total mass converges to the total mass of the density `n`. So
the integrals of bounded continuous even functions converge, and no mass escapes to infinity.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.MomentumProof

open StaticProof CurrentProof

variable {I : Interaction} {a m : ℝ}

theorem Good.summable {x : GasPoint} (hx : Good m x) : Summable (wt x.Ω) :=
  (hasSum_wt hx.N_pos hx.bosonic).summable

/-- The total mass converges. -/
theorem tendsto_total (hg : ∀ᶠ x in posLimit I a, Good m x) (hd : DepletionLaw I a) :
    Tendsto (fun x : GasPoint => massInt (fun _ => 1) x.Ω) (posLimit I a) (𝓝 total) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hg, (hd ε hε).filter_mono (posLimit_le I a)] with x hx h1
  rw [massInt_one hx.N_pos hx.bosonic hx.norm_one hx.density, Real.dist_eq]
  exact h1

/-! ### Cutoffs in momentum space -/

/-- A cutoff that vanishes at the origin and outside the ball of radius `n`. -/
def cutoff (n : ℕ) (k : Mom) : ℝ := min 1 (n * eucl k) * max 0 (min 1 (n - eucl k))

theorem cutoff_nonneg (n : ℕ) (k : Mom) : 0 ≤ cutoff n k :=
  mul_nonneg (le_min zero_le_one (mul_nonneg n.cast_nonneg (Drag.eucl_nonneg k))) (le_max_left _ _)

theorem cutoff_le_one (n : ℕ) (k : Mom) : cutoff n k ≤ 1 :=
  mul_le_one₀ (min_le_left _ _) (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))

theorem continuous_cutoff (n : ℕ) : Continuous (cutoff n) := by
  have := Drag.continuous_eucl
  unfold cutoff; fun_prop

theorem cutoff_zero (n : ℕ) : cutoff n 0 = 0 := by
  have : eucl (0 : Mom) = 0 := Drag.eucl_eq_zero.2 rfl
  rw [cutoff, this, mul_zero, min_eq_right zero_le_one, zero_mul]

theorem cutoff_neg (n : ℕ) (k : Mom) : cutoff n (-k) = cutoff n k := by
  rw [cutoff, cutoff, FreeFourier.eucl_neg]

theorem cutoff_support (n : ℕ) : HasCompactSupport (cutoff n) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Mom) n) fun k hk => ?_
  rw [mem_closedBall_zero_iff, not_le] at hk
  have h1 : (n : ℝ) - eucl k ≤ 0 := by linarith [Drag.norm_le_eucl k]
  rw [cutoff, max_eq_left ((min_le_right _ _).trans h1), mul_zero]

theorem tendsto_cutoff {k : Mom} (hk : k ≠ 0) : Tendsto (fun n => cutoff n k) atTop (𝓝 1) := by
  have hpos := FreeFourier.eucl_pos hk
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / eucl k),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (eucl k + 1)] with n h1 h2
  have h3 : 1 ≤ (n : ℝ) * eucl k := (div_le_iff₀ hpos).1 h1
  rw [cutoff, min_eq_left h3, min_eq_left (by linarith), max_eq_right zero_le_one, one_mul]

/-- The function that is one outside the ball of radius `n + 1` and zero in the ball of radius `n`. -/
def outer (n : ℕ) (k : Mom) : ℝ := min 1 (max 0 (eucl k - n))

theorem continuous_outer (n : ℕ) : Continuous (outer n) := by
  have := Drag.continuous_eucl
  unfold outer; fun_prop

theorem outer_nonneg (n : ℕ) (k : Mom) : 0 ≤ outer n k := le_min zero_le_one (le_max_left _ _)

theorem outer_le_one (n : ℕ) (k : Mom) : outer n k ≤ 1 := min_le_left _ _

theorem outer_neg (n : ℕ) (k : Mom) : outer n (-k) = outer n k := by
  rw [outer, outer, FreeFourier.eucl_neg]

theorem outer_eq_one {n : ℕ} {k : Mom} (h : (n : ℝ) + 1 < eucl k) : outer n k = 1 := by
  rw [outer, max_eq_right (by linarith), min_eq_left (by linarith)]

theorem tendsto_outer (k : Mom) : Tendsto (fun n => outer n k) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (eucl k)] with n h1
  rw [outer, max_eq_left (by linarith), min_eq_right zero_le_one]

/-! ### Integrals against the density -/

theorem integrable_mul_dens {φ : Mom → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : ∀ k, |φ k| ≤ B) :
    Integrable (fun k => φ k * dens k) dbar :=
  integrable_dens.bdd_mul hφ.aestronglyMeasurable (Eventually.of_forall hB)

theorem tendsto_integral_dens {φ : ℕ → Mom → ℝ} {ψ : Mom → ℝ} (hφ : ∀ n, Continuous (φ n)) {B : ℝ}
    (hB : ∀ n k, |φ n k| ≤ B) (h : ∀ k, k ≠ 0 → Tendsto (fun n => φ n k) atTop (𝓝 (ψ k))) :
    Tendsto (fun n => ∫ k, φ n k * dens k ∂dbar) atTop (𝓝 (∫ k, ψ k * dens k ∂dbar)) := by
  refine tendsto_integral_of_dominated_convergence (fun k => B * dens k)
    (fun n => (integrable_mul_dens (hφ n) (hB n)).aestronglyMeasurable) (integrable_dens.const_mul B)
    (fun n => Eventually.of_forall fun k => ?_) ?_
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (dens_nonneg k)]
    exact mul_le_mul_of_nonneg_right (hB n k) (dens_nonneg k)
  · filter_upwards [FreeFourier.ae_ne_zero] with k hk
    exact (h k hk).mul_const _

/-! ### The lower bound for even functions -/

theorem weak_lower (hg : ∀ᶠ x in posLimit I a, Good m x) (hs : StaticLaw I a)
    (hd : DepletionLaw I a) {φ : Mom → ℝ} (hφ : Continuous φ) (hφ0 : ∀ k, 0 ≤ φ k) {B : ℝ}
    (hB : ∀ k, φ k ≤ B) (heven : ∀ k, φ (-k) = φ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, ∫ k, φ k * dens k ∂dbar - ε < massInt φ x.Ω := by
  have hB0 : 0 ≤ B := (hφ0 0).trans (hB 0)
  have ht0 := total_nonneg
  -- cut off near the origin and near infinity
  have hgn : ∀ n k, (√(φ k) * cutoff n k) ^ 2 = φ k * cutoff n k ^ 2 := fun n k => by
    rw [mul_pow, Real.sq_sqrt (hφ0 k)]
  have hle : ∀ n k, φ k * cutoff n k ^ 2 ≤ φ k := fun n k =>
    mul_le_of_le_one_right (hφ0 k) (pow_le_one₀ (cutoff_nonneg n k) (cutoff_le_one n k))
  have hnn : ∀ n k, 0 ≤ φ k * cutoff n k ^ 2 := fun n k => mul_nonneg (hφ0 k) (sq_nonneg _)
  have hlim := tendsto_integral_dens (φ := fun n k => φ k * cutoff n k ^ 2) (ψ := φ) (B := B)
    (fun n => hφ.mul ((continuous_cutoff n).pow 2))
    (fun n k => by rw [abs_of_nonneg (hnn n k)]; exact (hle n k).trans (hB k))
    (fun k hk => by simpa using ((tendsto_cutoff hk).pow 2).const_mul (φ k))
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds
    (by linarith : ∫ k, φ k * dens k ∂dbar - ε / 4 < ∫ k, φ k * dens k ∂dbar))).exists
  set g : Mom → ℝ := fun k => √(φ k) * cutoff n k with hgdef
  have hgc : Continuous g := hφ.sqrt.mul (continuous_cutoff n)
  have hgs : HasCompactSupport g := (cutoff_support n).mul_left
  have hgB : ∀ k, |g k| ≤ √B := fun k => by
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (cutoff_nonneg n k))]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (cutoff_le_one n k)).trans
      (Real.sqrt_le_sqrt (hB k))
  -- one test
  set δ : ℝ := min 1 (ε / (8 * (2 * √B + 1) * (total + 1))) with hδdef
  have hsB := Real.sqrt_nonneg B
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨h, hh, h0, hhg⟩ := exists_test hgc hgs
    (fun k => by simp only [hgdef, heven, cutoff_neg]) (by simp only [hgdef, cutoff_zero, mul_zero]) hδ
  set θ : ℝ := δ * (2 * √B + 1) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθε : θ * (total + 1) ≤ ε / 8 := by
    have h1 : δ ≤ ε / (8 * (2 * √B + 1) * (total + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    rw [hθ]; nlinarith
  have hclose : ∀ k, |‖fourier h k‖ ^ 2 - g k ^ 2| ≤ θ := fun k => by
    have h1 : |‖fourier h k‖ - abs (g k)| ≤ δ := by
      have h2 := abs_norm_sub_norm_le (fourier h k) (g k : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      exact h2.trans (hhg k)
    have h3 : ‖fourier h k‖ + |g k| ≤ 2 * √B + 1 := by
      have h4 := (abs_le.1 h1).2
      have h5 : δ ≤ 1 := min_le_left _ _
      linarith [hgB k]
    have h6 : ‖fourier h k‖ ^ 2 - g k ^ 2 = (‖fourier h k‖ - |g k|) * (‖fourier h k‖ + |g k|) := by
      rw [← sq_abs (g k)]; ring
    rw [h6, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖fourier h k‖ + |g k|)]
    exact mul_le_mul h1 h3 (by positivity) hδ.le
  obtain ⟨H, hH0, hH⟩ := fourier_bound hh
  have hHsq : ∀ k, |‖fourier h k‖ ^ 2| ≤ H ^ 2 := fun k => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hH k) 2
  have hhc : Continuous fun k => ‖fourier h k‖ ^ 2 := (Drag.continuous_fourier hh).norm.pow 2
  have hgsq : ∀ k, |g k ^ 2| ≤ B := fun k => by
    rw [abs_of_nonneg (sq_nonneg _), hgn]; exact (hle n k).trans (hB k)
  -- the Gaussian side
  have hG : ∫ k, φ k * dens k ∂dbar - ε / 4 - θ * total < ‖currentVector h‖ ^ 2 := by
    have h1 : ∫ k, g k ^ 2 * dens k ∂dbar - θ * total ≤ ‖currentVector h‖ ^ 2 := by
      have h2 : θ * total = ∫ k, θ * dens k ∂dbar := by rw [integral_const_mul, integral_dens]; rfl
      have hgi : Integrable (fun k => g k ^ 2 * dens k) dbar :=
        integrable_mul_dens (φ := fun k => g k ^ 2) (hgc.pow 2) hgsq
      rw [norm_current_sq hh, h2, ← integral_sub hgi (integrable_dens.const_mul θ)]
      refine integral_mono (hgi.sub (integrable_dens.const_mul θ))
        (integrable_mul_dens hhc hHsq) fun k => ?_
      have h3 := (abs_le.1 (hclose k)).1
      simp only
      nlinarith [mul_nonneg (by linarith : 0 ≤ ‖fourier h k‖ ^ 2 - g k ^ 2 + θ) (dens_nonneg k)]
    have h4 : ∫ k, g k ^ 2 * dens k ∂dbar = ∫ k, φ k * cutoff n k ^ 2 * dens k ∂dbar := by
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only [hgdef, hgn]
    rw [h4] at h1
    linarith
  obtain ⟨R, hR⟩ := hh.exists_radius
  filter_upwards [hg, lower_bound hg hs hh h0 (by positivity : 0 < ε / 4),
    eventually_large I a (2 * R),
    (tendsto_total hg hd).eventually (gt_mem_nhds (lt_add_one total))] with x hx a1 a2 a3
  have hsum := hx.summable
  rw [norm_annN_orbital a2.2.1 hh hR h0 hx.bosonic hx.invariant] at a1
  have b1 : massInt (fun k => ‖fourier h k‖ ^ 2) x.Ω ≤
      massInt φ x.Ω + θ * massInt (fun _ => 1) x.Ω := by
    rw [← massInt_smul, ← massInt_add hsum (φ := φ) (ψ := fun _ => θ * 1) (B := B) (B' := θ)
      (fun k => by rw [abs_of_nonneg (hφ0 k)]; exact hB k)
      (fun k => by rw [mul_one, abs_of_nonneg hθ0])]
    refine massInt_mono hsum (B := H ^ 2) (B' := B + θ) hHsq (fun k => ?_) fun k => ?_
    · rw [mul_one, abs_of_nonneg (add_nonneg (hφ0 k) hθ0)]
      linarith [hB k]
    · have h1 := (abs_le.1 (hclose k)).2
      have h2 : g k ^ 2 ≤ φ k := by rw [hgdef]; simp only; rw [hgn]; exact hle n k
      linarith
  have b2 : θ * massInt (fun _ => 1) x.Ω ≤ θ * (total + 1) := mul_le_mul_of_nonneg_left a3.le hθ0
  have b3 : θ * total ≤ θ * (total + 1) := mul_le_mul_of_nonneg_left (by linarith) hθ0
  linarith

/-- **Weak convergence** against bounded continuous even functions. -/
theorem weak_limit (hg : ∀ᶠ x in posLimit I a, Good m x) (hs : StaticLaw I a)
    (hd : DepletionLaw I a) {φ : Mom → ℝ} (hφ : Continuous φ) (hφ0 : ∀ k, 0 ≤ φ k) {B : ℝ}
    (hB : ∀ k, φ k ≤ B) (heven : ∀ k, φ (-k) = φ k) :
    Tendsto (fun x : GasPoint => massInt φ x.Ω) (posLimit I a) (𝓝 (∫ k, φ k * dens k ∂dbar)) := by
  have hB0 : 0 ≤ B := (hφ0 0).trans (hB 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∫ k, (B - φ k) * dens k ∂dbar = B * total - ∫ k, φ k * dens k ∂dbar := by
    have h2 : B * total = ∫ k, B * dens k ∂dbar := by rw [integral_const_mul, integral_dens]; rfl
    rw [h2, ← integral_sub (integrable_dens.const_mul B)
      (integrable_mul_dens hφ fun k => by rw [abs_of_nonneg (hφ0 k)]; exact hB k)]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only
    ring
  have h3 := ((tendsto_total hg hd).const_mul B).eventually
    (gt_mem_nhds (by linarith : B * total < B * total + ε / 2))
  filter_upwards [hg, weak_lower hg hs hd hφ hφ0 hB heven hε,
    weak_lower hg hs hd (φ := fun k => B - φ k) (continuous_const.sub hφ)
      (fun k => sub_nonneg.2 (hB k)) (B := B) (fun k => sub_le_self _ (hφ0 k))
      (fun k => by rw [heven]) (half_pos hε), h3] with x hx a1 a2 a3
  have h4 : massInt (fun k => B - φ k) x.Ω + massInt φ x.Ω = B * massInt (fun _ => 1) x.Ω := by
    rw [← massInt_add hx.summable (φ := fun k => B - φ k) (ψ := φ) (B := B) (B' := B)
      (fun k => by rw [abs_of_nonneg (sub_nonneg.2 (hB k))]; exact sub_le_self _ (hφ0 k))
      (fun k => by rw [abs_of_nonneg (hφ0 k)]; exact hB k), ← massInt_smul]
    congr 1
    funext k; ring
  rw [h1] at a2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **The norm of `a(f) Ω` converges to the norm of `X_G(k_f)`.** -/
theorem tendsto_current_norm (hg : ∀ᶠ x in posLimit I a, Good m x) (hs : StaticLaw I a)
    (hd : DepletionLaw I a) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) (h0 : ∫ v, f v = 0) :
    Tendsto (fun x : GasPoint => ‖annN (orbital x.K f) x.Ω‖ ^ 2) (posLimit I a)
      (𝓝 (‖currentVector f‖ ^ 2)) := by
  obtain ⟨B, hB0, hB⟩ := fourier_bound hf
  obtain ⟨R, hR⟩ := hf.exists_radius
  have h1 := weak_limit hg hs hd (φ := fun k => ‖fourier f k‖ ^ 2) (B := B ^ 2)
    ((Drag.continuous_fourier hf).norm.pow 2) (fun k => sq_nonneg _)
    (fun k => pow_le_pow_left₀ (norm_nonneg _) (hB k) 2)
    (fun k => by rw [← FreeFourier.conj_fourier, RCLike.norm_conj])
  rw [← norm_current_sq hf] at h1
  refine h1.congr' ?_
  filter_upwards [hg, eventually_large I a (2 * R)] with x hx a1
  exact (norm_annN_orbital a1.2.1 hf hR h0 hx.bosonic hx.invariant).symm

/-! ### The statements of the lemma, from a state along the limit -/

theorem saturation_of (hg : ∀ᶠ x in posLimit I a, Good m x) (hs : StaticLaw I a)
    (hd : DepletionLaw I a) {χ f : (Fin 3 → ℝ) → ℝ} (hχ : IsWeight χ) (hf : IsTest f)
    (h0 : ∫ x, f x = 0) {n : ℕ} (c : Fin n → ℂ) {w : Fin n → (Fin 3 → ℝ) → ℝ}
    (hw : ∀ j, IsTest (w j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a,
      ‖annN (orbital x.K f) x.Ω - localMean x.D χ (weylSum x.D c w x.Ω)‖ ≤
        fockNorm (freeField (currentVector f) vacuum - freeWeylSum c w) + ε := by
  rw [← xvec_coe, ← sumVec_coe, ← lp.coeFn_sub, fockNorm_coe]
  have h1 := ((tendsto_current_norm hg hs hd hf h0).sub
    (((Complex.continuous_re.tendsto _).comp (tendsto_current_sum hg hs hχ c hw hf h0)).const_mul
      2)).add (tendsto_localMean_sq hg hs hχ c hw)
  rw [← norm_xvec_sq, ← norm_sub_sq_re] at h1
  have h2 := h1.eventually (gt_mem_nhds (lt_add_of_pos_right _ (pow_pos hε 2)))
  filter_upwards [h2] with x hx
  simp only [Function.comp_apply] at hx
  rw [← norm_sub_sq_re] at hx
  refine le_of_sq_le_sq (hx.le.trans ?_) (by positivity)
  nlinarith [mul_nonneg (norm_nonneg (xvec (currentVector f) - sumVec c w)) hε.le]

theorem mass_tight_of (hg : ∀ᶠ x in posLimit I a, Good m x) (hs : StaticLaw I a)
    (hd : DepletionLaw I a) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, ∀ᶠ x in posLimit I a, momMass {p | Λ < eucl p} x.Ω ≤ ENNReal.ofReal ε := by
  have h1 := tendsto_integral_dens (φ := outer) (ψ := fun _ => 0) (B := 1) continuous_outer
    (fun n k => by rw [abs_of_nonneg (outer_nonneg n k)]; exact outer_le_one n k)
    (fun k _ => tendsto_outer k)
  simp only [zero_mul, integral_zero] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  refine ⟨n + 1, ?_⟩
  filter_upwards [hg, (weak_limit hg hs hd (continuous_outer n) (outer_nonneg n) (outer_le_one n)
    (outer_neg n)).eventually (gt_mem_nhds hn)] with x hx a1
  rw [momMass_eq hx.summable]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ a1.le)
  refine massInt_mono hx.summable (B := 1) (B' := 1) (fun k => ?_)
    (fun k => by rw [abs_of_nonneg (outer_nonneg n k)]; exact outer_le_one n k) fun k => ?_
  · by_cases hk : k ∈ {p : Mom | (n : ℝ) + 1 < eucl p} <;> simp [Set.indicator, hk]
  · by_cases hk : k ∈ {p : Mom | (n : ℝ) + 1 < eucl p}
    · rw [Set.indicator_of_mem hk, outer_eq_one hk]; rfl
    · rw [Set.indicator_of_notMem hk]; exact outer_nonneg n k

theorem mass_le_of (hg : ∀ᶠ x in posLimit I a, Good m x) (hd : DepletionLaw I a) :
    ∃ C : ℝ, ∀ᶠ x in posLimit I a, momMass Set.univ x.Ω ≤ ENNReal.ofReal C := by
  refine ⟨total + 1, ?_⟩
  filter_upwards [hg, (tendsto_total hg hd).eventually (gt_mem_nhds (lt_add_one total))] with x hx a1
  rw [momMass_eq hx.summable, Set.indicator_univ]
  exact ENNReal.ofReal_le_ofReal a1.le

theorem norm_localMean_of (hg : ∀ᶠ x in posLimit I a, ∃ m, Good m x) {χ : (Fin 3 → ℝ) → ℝ}
    (hχ : IsWeight χ) {C : ℝ} :
    ∀ᶠ x in posLimit I a, ∀ G, IsBoundedMultiple x C G → ‖localMean x.D χ G‖ ≤ C := by
  obtain ⟨R, hR⟩ := hχ.1.exists_radius
  filter_upwards [hg, eventually_large I a (2 * R)] with x ⟨m, hx⟩ a1 G hG
  exact hx.state.norm_localMean a1.2.1 hχ hR hG

end LandauDrag.MomentumProof
