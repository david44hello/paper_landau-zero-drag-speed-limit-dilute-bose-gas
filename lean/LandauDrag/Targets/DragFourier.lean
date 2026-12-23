-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock

@[expose] public section

/-!
# Euclidean length, dispersion and decay of the Fourier transform of a drive
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace LandauDrag.Drag

/-! ### Euclidean length -/

theorem eucl_nonneg (x : Fin 3 → ℝ) : 0 ≤ eucl x := Real.sqrt_nonneg _

theorem eucl_sq (x : Fin 3 → ℝ) : eucl x ^ 2 = ∑ a, x a ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem continuous_eucl : Continuous eucl := by unfold eucl; fun_prop

theorem abs_coord_le_eucl (x : Fin 3 → ℝ) (b : Fin 3) : |x b| ≤ eucl x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun a => x a ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b))

theorem norm_le_eucl (x : Fin 3 → ℝ) : ‖x‖ ≤ eucl x :=
  (pi_norm_le_iff_of_nonneg (eucl_nonneg x)).2 fun b => abs_coord_le_eucl x b

theorem eucl_le_norm (x : Fin 3 → ℝ) : eucl x ≤ 2 * ‖x‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ a, x a ^ 2 ≤ ‖x‖ ^ 2 := fun a => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x a) 2
  rw [Fin.sum_univ_three]
  nlinarith [h 0, h 1, h 2, sq_nonneg ‖x‖]

theorem eucl_eq_zero {x : Fin 3 → ℝ} : eucl x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have := norm_le_eucl x
    rw [h] at this
    exact norm_le_zero_iff.1 this
  · rintro rfl
    simp [eucl]

theorem eucl_smul {r : ℝ} (hr : 0 ≤ r) (x : Fin 3 → ℝ) : eucl (fun b => r * x b) = r * eucl x := by
  rw [eucl, eucl, ← Real.sqrt_sq hr, ← Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr,
    Finset.mul_sum]
  simp_rw [mul_pow]

theorem abs_dot_le (x y : Fin 3 → ℝ) : |∑ b, x b * y b| ≤ eucl x * eucl y := by
  refine abs_le.2 ⟨?_, Real.sum_mul_le_sqrt_mul_sqrt _ _ _⟩
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun b => -x b) y
  simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at h
  rw [neg_le]
  exact h

/-! ### Dispersion and structure factor -/

theorem soundSpeed_pos : 0 < soundSpeed := by
  unfold soundSpeed; positivity

theorem speedB_sq (r : ℝ) : speedB r ^ 2 = r ^ 2 + soundSpeed ^ 2 := Real.sq_sqrt (by positivity)

theorem speedB_pos (r : ℝ) : 0 < speedB r := by
  have := soundSpeed_pos
  exact Real.sqrt_pos.2 (by positivity)

theorem soundSpeed_le_speedB (r : ℝ) : soundSpeed ≤ speedB r :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])

theorem le_speedB (r : ℝ) : r ≤ speedB r :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg soundSpeed])

theorem continuous_speedB : Continuous speedB := by unfold speedB; fun_prop

theorem disp_eq (k : Mom) : disp k = eucl k * speedB (eucl k) := rfl

theorem struct_eq (k : Mom) : struct k = eucl k / speedB (eucl k) := by
  rw [struct, disp_eq]
  rcases eq_or_ne (eucl k) 0 with h | h
  · simp [h]
  · rw [pow_two, mul_div_mul_left _ _ h]

theorem disp_nonneg (k : Mom) : 0 ≤ disp k := mul_nonneg (eucl_nonneg k) (speedB_pos _).le

theorem struct_nonneg (k : Mom) : 0 ≤ struct k := by
  rw [struct_eq]; exact div_nonneg (eucl_nonneg k) (speedB_pos _).le

theorem struct_le_one (k : Mom) : struct k ≤ 1 := by
  rw [struct_eq, div_le_one (speedB_pos _)]; exact le_speedB _

theorem disp_mul_struct (k : Mom) : disp k * struct k = eucl k ^ 2 := by
  rw [struct_eq, disp_eq]
  have := (speedB_pos (eucl k)).ne'
  field_simp

theorem disp_eq_zero {k : Mom} : disp k = 0 ↔ k = 0 := by
  rw [disp_eq, mul_eq_zero, eucl_eq_zero]
  simp [(speedB_pos (eucl k)).ne']

theorem continuous_disp : Continuous disp :=
  continuous_eucl.mul (continuous_speedB.comp continuous_eucl)

theorem continuous_struct : Continuous struct := by
  have : struct = fun k => eucl k / speedB (eucl k) := funext struct_eq
  rw [this]
  exact continuous_eucl.div (continuous_speedB.comp continuous_eucl) fun k => (speedB_pos _).ne'

/-! ### The phase -/

/-- The phase `e^{-ik·x}`. -/
def phase (k : Mom) (x : Fin 3 → ℝ) : ℂ := Complex.exp (-(∑ a, k a * x a : ℝ) * Complex.I)

theorem fourier_eq (f : (Fin 3 → ℝ) → ℝ) (k : Mom) : fourier f k = ∫ x, phase k x * f x := rfl

theorem norm_phase (k : Mom) (x : Fin 3 → ℝ) : ‖phase k x‖ = 1 := by
  rw [phase, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem continuous_phase : Continuous fun p : Mom × (Fin 3 → ℝ) => phase p.1 p.2 := by
  unfold phase; fun_prop

theorem hasLineDerivAt_phase (k : Mom) (b : Fin 3) (x : Fin 3 → ℝ) :
    HasLineDerivAt ℝ (phase k) (-(k b : ℂ) * Complex.I * phase k x) x (Pi.single b 1) := by
  have h1 : ∀ t : ℝ, ∑ a, k a * (x + t • (Pi.single b (1 : ℝ) : Fin 3 → ℝ)) a = ∑ a, k a * x a + t * k b := by
    intro t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single b]
    · simp; ring
    · intro a _ ha; simp [ha]
    · simp
  have h2 : HasDerivAt (fun t : ℝ => (∑ a, k a * x a + t * k b : ℝ)) (k b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k b)).const_add (∑ a, k a * x a)
  have h3 : HasDerivAt (fun t : ℝ =>
      Complex.exp (-((∑ a, k a * x a + t * k b : ℝ) : ℂ) * Complex.I))
      (Complex.exp (-((∑ a, k a * x a + 0 * k b : ℝ) : ℂ) * Complex.I) *
        (-(k b : ℂ) * Complex.I)) 0 := ((h2.ofReal_comp.neg).mul_const Complex.I).cexp
  change HasDerivAt (fun t : ℝ => phase k (x + t • Pi.single b 1)) _ 0
  convert h3 using 1
  · funext t
    rw [phase, h1]
  · rw [phase, zero_mul, add_zero]
    ring

/-! ### Drives and their spatial derivatives -/

/-- The derivative of a drive in the space direction `b`. -/
def spaceDeriv (b : Fin 3) (f : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ (fun p : ℝ × (Fin 3 → ℝ) => f p.1 p.2) (t, x) (0, Pi.single b 1)

theorem hasLineDerivAt_drive {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) (b : Fin 3) (t : ℝ)
    (x : Fin 3 → ℝ) : HasLineDerivAt ℝ (f t) (spaceDeriv b f t x) x (Pi.single b 1) := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × (Fin 3 → ℝ) => f p.1 p.2) (t, x) :=
    (hf.1.differentiable (by simp)).differentiableAt
  have h2 := h1.hasFDerivAt.hasLineDerivAt ((0 : ℝ), (Pi.single b 1 : Fin 3 → ℝ))
  have h3 : HasDerivAt (fun s : ℝ => f (t + s • (0 : ℝ)) (x + s • Pi.single b 1))
    (spaceDeriv b f t x) 0 := h2
  simp only [smul_zero, add_zero] at h3
  exact h3

theorem isDrive_spaceDeriv {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) (b : Fin 3) :
    IsDrive (spaceDeriv b f) := by
  refine ⟨?_, fun T => ?_⟩
  · exact (hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · obtain ⟨R, hR⟩ := hf.2 T
    refine ⟨R, fun t ht x hx => ?_⟩
    have h1 : HasDerivAt (fun s : ℝ => f t (x + s • Pi.single b 1)) (spaceDeriv b f t x) 0 :=
      hasLineDerivAt_drive hf b t x
    have h2 : Continuous fun s : ℝ => eucl (x + s • Pi.single b 1) :=
      continuous_eucl.comp (by fun_prop)
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), R < eucl (x + s • Pi.single b 1) :=
      h2.continuousAt.eventually_const_lt (by simpa using hx)
    have h4 : HasDerivAt (fun s : ℝ => f t (x + s • Pi.single b 1)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (h3.mono fun s hs => hR t ht _ hs)
    exact h1.unique h4

theorem continuous_drive {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) (t : ℝ) : Continuous (f t) :=
  hf.1.continuous.comp (by fun_prop : Continuous fun x : Fin 3 → ℝ => (t, x))

theorem hasCompactSupport_drive {f : ℝ → (Fin 3 → ℝ) → ℝ} {R : ℝ} {t : ℝ}
    (h : ∀ x, R < eucl x → f t x = 0) : HasCompactSupport (f t) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) R) fun x hx =>
    h x ((not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h)).trans_le (norm_le_eucl x))

theorem integrable_phase_mul {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) (hs : HasCompactSupport g)
    (k : Mom) : Integrable fun x => phase k x * (g x : ℂ) := by
  have h1 : Continuous (phase k) :=
    continuous_phase.comp (by fun_prop : Continuous fun x : Fin 3 → ℝ => (k, x))
  refine Continuous.integrable_of_hasCompactSupport (h1.mul (by fun_prop)) ?_
  exact (hs.comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)).mul_left

theorem fourier_spaceDeriv {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) (b : Fin 3) {T t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (k : Mom) :
    fourier (spaceDeriv b f t) k = (k b : ℂ) * Complex.I * fourier (f t) k := by
  have hf' := isDrive_spaceDeriv hf b
  obtain ⟨R, hR⟩ := hf.2 T
  obtain ⟨R', hR'⟩ := hf'.2 T
  have hi := integrable_phase_mul (continuous_drive hf t) (hasCompactSupport_drive (hR t ht)) k
  have hi' := integrable_phase_mul (continuous_drive hf' t) (hasCompactSupport_drive (hR' t ht)) k
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := phase k) (f' := fun x => -(k b : ℂ) * Complex.I * phase k x)
    (g := fun x => (f t x : ℂ)) (g' := fun x => (spaceDeriv b f t x : ℂ)) (v := Pi.single b 1)
    (B := ContinuousLinearMap.mul ℝ ℂ) ?_ hi' hi (fun x _ => hasLineDerivAt_phase k b x)
    (fun x _ => (hasLineDerivAt_drive hf b t x).ofReal_comp)
  · simp only [ContinuousLinearMap.mul_apply'] at h
    rw [fourier_eq, h, fourier_eq, ← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  · refine (hi.const_mul (-(k b : ℂ) * Complex.I)).congr (Eventually.of_forall fun x => ?_)
    simp only [ContinuousLinearMap.mul_apply']
    ring

theorem fourier_drive_bounded {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) (T : ℝ) :
    ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ k, ‖fourier (f t) k‖ ≤ C := by
  obtain ⟨R, hR⟩ := hf.2 T
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Fin 3 → ℝ) R) :
    IsCompact (Set.Icc 0 T ×ˢ Metric.closedBall (0 : Fin 3 → ℝ) R)).exists_bound_of_continuousOn
      hf.1.continuous.continuousOn
  refine ⟨∫ x, (Metric.closedBall (0 : Fin 3 → ℝ) R).indicator (fun _ => M) x, fun t ht k => ?_⟩
  rw [fourier_eq]
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun x => ?_)
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  · rw [norm_mul, norm_phase, one_mul]
    by_cases hx : x ∈ Metric.closedBall (0 : Fin 3 → ℝ) R
    · rw [Set.indicator_of_mem hx]
      simpa using hM (t, x) ⟨ht, hx⟩
    · rw [Set.indicator_of_notMem hx, hR t ht x, Complex.ofReal_zero, norm_zero]
      exact (not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h)).trans_le (norm_le_eucl x)

theorem coord_decay (b : Fin 3) (T : ℝ) (n : ℕ) : ∀ f : ℝ → (Fin 3 → ℝ) → ℝ, IsDrive f →
    ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ k : Mom, |k b| ^ n * ‖fourier (f t) k‖ ≤ C := by
  induction n with
  | zero =>
    intro f hf
    obtain ⟨C, hC⟩ := fourier_drive_bounded hf T
    exact ⟨C, fun t ht k => by simpa using hC t ht k⟩
  | succ n ih =>
    intro f hf
    obtain ⟨C, hC⟩ := ih _ (isDrive_spaceDeriv hf b)
    refine ⟨C, fun t ht k => ?_⟩
    have h := hC t ht k
    rw [fourier_spaceDeriv hf b ht, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← pow_succ] at h
    exact h

/-- The Fourier transform of a drive decays faster than any power, uniformly on bounded time
intervals. -/
theorem drive_decay {f : ℝ → (Fin 3 → ℝ) → ℝ} (hf : IsDrive f) (T : ℝ) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ k, (1 + eucl k) ^ n * ‖fourier (f t) k‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := fourier_drive_bounded hf T
  choose C hC using fun b => coord_decay b T n f hf
  refine ⟨2 ^ n * (2 ^ (n - 1) * (|C₀| + ∑ b, |C b|)), by positivity, fun t ht k => ?_⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => ‖k b‖
  have h1 : ‖k‖ ≤ |k b| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hb
  have h2 : (1 + eucl k) ^ n ≤ 2 ^ n * (2 ^ (n - 1) * (1 + |k b| ^ n)) := by
    have h3 : 1 + eucl k ≤ 2 * (1 + |k b|) := by linarith [eucl_le_norm k]
    calc (1 + eucl k) ^ n ≤ (2 * (1 + |k b|)) ^ n :=
          pow_le_pow_left₀ (by linarith [eucl_nonneg k]) h3 n
      _ = 2 ^ n * (1 + |k b|) ^ n := mul_pow _ _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa using add_pow_le zero_le_one (abs_nonneg (k b)) n
  refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  rw [add_mul, one_mul]
  refine add_le_add ((hC₀ t ht k).trans (le_abs_self _)) (((hC b t ht k).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun b => |C b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)))

/-! ### A fixed test function -/

theorem isDrive_const {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) : IsDrive fun _ => U := by
  refine ⟨hU.1.comp contDiff_snd, fun T => ?_⟩
  obtain ⟨R, hR⟩ := hU.2.isCompact.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
  refine ⟨2 * R, fun t _ x hx => ?_⟩
  by_contra h
  have h1 := mem_closedBall_zero_iff.1 (hR (subset_tsupport _ h))
  linarith [eucl_le_norm x]

theorem test_decay {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ k, ‖fourier U k‖ ^ 2 ≤ C / (1 + eucl k) ^ n := by
  obtain ⟨C, hC, h⟩ := drive_decay (isDrive_const hU) 0 n
  refine ⟨C ^ 2, sq_nonneg _, fun k => ?_⟩
  have h1 := h 0 (Set.left_mem_Icc.2 le_rfl) k
  have h2 : (1 : ℝ) ≤ (1 + eucl k) ^ n := one_le_pow₀ (by linarith [eucl_nonneg k])
  rw [le_div_iff₀ (by linarith)]
  calc ‖fourier U k‖ ^ 2 * (1 + eucl k) ^ n
      ≤ ‖fourier U k‖ ^ 2 * ((1 + eucl k) ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    _ = ((1 + eucl k) ^ n * ‖fourier U k‖) ^ 2 := by ring
    _ ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) h1 2

theorem continuous_fourier {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) : Continuous (fourier U) := by
  have hi : Integrable U := hU.1.continuous.integrable_of_hasCompactSupport hU.2
  refine continuous_of_dominated (F := fun k x => phase k x * (U x : ℂ)) (bound := fun x => ‖U x‖)
    (fun k => (integrable_phase_mul hU.1.continuous hU.2 k).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun x => ?_) hi.norm (Eventually.of_forall fun x => ?_)
  · rw [norm_mul, norm_phase, one_mul, Complex.norm_real]
  · exact (continuous_phase.comp (by fun_prop : Continuous fun k : Mom => (k, x))).mul
      continuous_const

theorem fourier_zero (U : (Fin 3 → ℝ) → ℝ) : fourier U 0 = ((∫ x, U x : ℝ) : ℂ) := by
  rw [fourier_eq, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [phase]

theorem fourier_lipschitz {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) :
    ∃ C, 0 ≤ C ∧ ∀ k, ‖fourier U k - fourier U 0‖ ≤ C * eucl k := by
  have hi : Integrable fun x => eucl x * ‖U x‖ :=
    (continuous_eucl.mul hU.1.continuous.norm).integrable_of_hasCompactSupport hU.2.norm.mul_left
  refine ⟨∫ x, eucl x * ‖U x‖, integral_nonneg fun x => mul_nonneg (eucl_nonneg x) (norm_nonneg _),
    fun k => ?_⟩
  rw [fourier_eq, fourier_eq, ← integral_sub (integrable_phase_mul hU.1.continuous hU.2 k)
    (integrable_phase_mul hU.1.continuous hU.2 0), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const _) (Eventually.of_forall fun x => ?_)
  have h1 : phase 0 x = 1 := by simp [phase]
  have h2 : ‖phase k x - 1‖ ≤ eucl k * eucl x := by
    refine le_trans ?_ (abs_dot_le k x)
    rw [phase, ← Complex.ofReal_neg, mul_comm]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -∑ a, k a * x a)).trans ?_
    rw [Real.norm_eq_abs, abs_neg]
  rw [h1, ← sub_mul, norm_mul, Complex.norm_real]
  nlinarith [norm_nonneg (U x), mul_le_mul_of_nonneg_right h2 (norm_nonneg (U x))]

theorem fourier_moving (U : (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ) (t : ℝ) (k : Mom) :
    fourier (moving U v t) k = Complex.exp (-(t * dot v k : ℝ) * Complex.I) * fourier U k := by
  have h := integral_sub_right_eq_self (μ := (volume : Measure (Fin 3 → ℝ)))
    (fun x => phase k (x + t • v) * (U x : ℂ)) (t • v)
  have h1 : ∀ x : Fin 3 → ℝ, phase k (x - t • v + t • v) * (U (x - t • v) : ℂ) =
      phase k x * (moving U v t x : ℂ) := by
    intro x
    rw [sub_add_cancel, moving]
    congr 3
    funext b
    simp [mul_comm]
  simp_rw [h1] at h
  rw [fourier_eq, h, fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← mul_assoc, phase, phase, ← Complex.exp_add]
  congr 2
  rw [← add_mul]
  congr 1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_add]
  congr 1
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

theorem isDrive_moving_aux {U : (Fin 3 → ℝ) → ℝ} (hU : IsTest U) (v : Fin 3 → ℝ) :
    IsDrive (moving U v) := by
  refine ⟨?_, fun T => ?_⟩
  · unfold moving
    exact hU.1.comp (by fun_prop)
  · obtain ⟨R, hR⟩ := hU.2.isCompact.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
    refine ⟨2 * (R + ‖v‖ * T), fun t ht x hx => ?_⟩
    by_contra h
    have h1 := mem_closedBall_zero_iff.1 (hR (subset_tsupport _ h))
    have h2 : ‖x‖ ≤ ‖fun b => x b - v b * t‖ + ‖v‖ * T := by
      have h3 : x = (fun b => x b - v b * t) + t • v := by
        funext b; simp [mul_comm]
      calc ‖x‖ = ‖(fun b => x b - v b * t) + t • v‖ := by rw [← h3]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (by
          rw [norm_smul, Real.norm_of_nonneg ht.1, mul_comm]
          exact mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)))
    linarith [eucl_le_norm x]

end LandauDrag.Drag
