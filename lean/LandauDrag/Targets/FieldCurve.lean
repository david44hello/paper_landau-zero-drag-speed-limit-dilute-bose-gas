-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock

@[expose] public section

/-!
# The Gaussian estimate for a symmetric operator in a Hilbert space

`x n` stands for `L^n ξ`. The operator itself does not occur, only the inner products of these
vectors. The power series `V(s) = ∑ (i s)^n / n! x_n` replaces the unitary group of `L`.
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexConjugate Nat

namespace LandauDrag.FieldCurve

/-- The coefficient `(i s)^n / n!`. -/
def coef (n : ℕ) (s : ℝ) : ℂ := (Complex.I * s) ^ n / (n ! : ℂ)

theorem coef_zero_left (s : ℝ) : coef 0 s = 1 := by simp [coef]

theorem coef_zero_right (n : ℕ) : coef (n + 1) 0 = 0 := by simp [coef]

theorem conj_coef (n : ℕ) (s : ℝ) : conj (coef n (-s)) = coef n s := by
  simp only [coef, map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
  push_cast
  ring

theorem norm_coef (n : ℕ) (s : ℝ) : ‖coef n s‖ = |s| ^ n / n ! := by
  simp [coef]

theorem coef_succ (n : ℕ) (s : ℝ) : coef (n + 1) s * ((n + 1 : ℕ) : ℂ) = Complex.I * s * coef n s := by
  have h1 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [coef, Nat.factorial_succ, Nat.cast_mul]
  field_simp
  ring

theorem hasDerivAt_coef (n : ℕ) (s : ℝ) :
    HasDerivAt (coef (n + 1)) (Complex.I * coef n s) s := by
  have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
  have h2 := (h1.pow (n + 1)).div_const ((n + 1) ! : ℂ)
  refine h2.congr_deriv ?_
  have h3 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h4 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [coef, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {x : ℕ → G}

/-- The vectors grow so slowly that the exponential series converges. -/
def Entire (x : ℕ → G) : Prop := ∀ r : ℝ, 0 ≤ r → Summable fun n => r ^ n / n ! * ‖x n‖

omit [InnerProductSpace ℂ G] [CompleteSpace G] in
theorem Entire.succ (h : Entire x) : Entire fun n => x (n + 1) := by
  intro r hr
  have h1 := (summable_nat_add_iff 1).2 (h (2 * (r + 1)) (by positivity))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Nat.factorial_succ, Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : r ^ n ≤ (r + 1) ^ (n + 1) :=
    (pow_le_pow_left₀ hr (by linarith) n).trans (pow_le_pow_right₀ (by linarith) n.le_succ)
  calc r ^ n * (((n + 1 : ℕ) : ℝ) * (n ! : ℝ)) = ((n + 1 : ℕ) : ℝ) * r ^ n * (n ! : ℝ) := by ring
    _ ≤ 2 ^ (n + 1) * (r + 1) ^ (n + 1) * (n ! : ℝ) := by gcongr
    _ = _ := by rw [mul_pow]

/-- The sum of the exponential series. -/
def expo (x : ℕ → G) (s : ℝ) : G := ∑' n, coef n s • x n

theorem hasSum_expo (h : Entire x) (s : ℝ) : HasSum (fun n => coef n s • x n) (expo x s) := by
  refine (Summable.of_norm ?_).hasSum
  refine (h |s| (abs_nonneg s)).congr fun n => ?_
  rw [norm_smul, norm_coef]

theorem hasSum_inner (h : Entire x) (s : ℝ) (b : G) :
    HasSum (fun n => coef n s * ⟪b, x n⟫_ℂ) ⟪b, expo x s⟫_ℂ := by
  have h1 := (innerSL ℂ b).hasSum (hasSum_expo h s)
  simpa [inner_smul_right] using h1

theorem hasSum_inner_left (h : Entire x) (s : ℝ) (b : G) :
    HasSum (fun n => conj (coef n s) * ⟪x n, b⟫_ℂ) ⟪expo x s, b⟫_ℂ := by
  have h1 := (Complex.hasSum_conj'.2 (hasSum_inner h s b))
  simpa [inner_conj_symm] using h1

omit [CompleteSpace G] in
theorem expo_zero : expo x 0 = x 0 := by
  rw [expo, tsum_eq_single 0 fun n hn => ?_]
  · rw [coef_zero_left, one_smul]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [coef_zero_right, zero_smul]

theorem hasDerivAt_expo (h : Entire x) (s : ℝ) :
    HasDerivAt (expo x) (Complex.I • expo (fun n => x (n + 1)) s) s := by
  set R : ℝ := |s| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  let d : ℕ → ℝ → G := fun n r => match n with
    | 0 => 0
    | n + 1 => (Complex.I * coef n r) • x (n + 1)
  let b : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | n + 1 => R ^ n / n ! * ‖x (n + 1)‖
  have hb : Summable b := (summable_nat_add_iff 1).1 (h.succ R hR0)
  have hd : ∀ n, ∀ r ∈ Metric.ball (0 : ℝ) R, HasDerivAt (fun r => coef n r • x n) (d n r) r := by
    intro n r _
    cases n with
    | zero =>
      simp only [coef_zero_left, one_smul]
      exact hasDerivAt_const r (x 0)
    | succ n => exact (hasDerivAt_coef n r).smul_const _
  have hdb : ∀ n, ∀ r ∈ Metric.ball (0 : ℝ) R, ‖d n r‖ ≤ b n := by
    intro n r hr
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hr
    cases n with
    | zero => exact norm_zero.le
    | succ n =>
      change ‖(Complex.I * coef n r) • x (n + 1)‖ ≤ R ^ n / n ! * ‖x (n + 1)‖
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, norm_coef]
      gcongr
  have hs : s ∈ Metric.ball (0 : ℝ) R := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith
  have h1 := hasDerivAt_tsum_of_isPreconnected hb Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hd hdb hs (hasSum_expo h s).summable hs
  refine h1.congr_deriv ?_
  have h2 : Summable fun n => d n s := Summable.of_norm_bounded hb fun n => hdb n s hs
  rw [h2.tsum_eq_zero_add, expo, ← tsum_const_smul'']
  change 0 + _ = _
  rw [zero_add]
  exact tsum_congr fun n => by rw [smul_smul]

theorem continuous_expo (h : Entire x) : Continuous (expo x) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_expo h s).continuousAt

/-- The vectors are the powers of a symmetric operator. -/
def Sym (x : ℕ → G) : Prop := ∀ n m, ⟪x n, x (m + 1)⟫_ℂ = ⟪x (n + 1), x m⟫_ℂ

theorem inner_shift (h : Entire x) (hx : Sym x) (s : ℝ) (n : ℕ) :
    ⟪x n, expo (fun n => x (n + 1)) s⟫_ℂ = ⟪x (n + 1), expo x s⟫_ℂ := by
  refine (hasSum_inner h.succ s (x n)).unique ?_
  exact (hasSum_inner h s (x (n + 1))).congr_fun fun m => by rw [hx n m]

theorem inner_expo_shift (h : Entire x) (hx : Sym x) (s : ℝ) :
    ⟪expo x s, expo (fun n => x (n + 1)) s⟫_ℂ = ⟪expo (fun n => x (n + 1)) s, expo x s⟫_ℂ := by
  refine (hasSum_inner_left h s _).unique ?_
  simpa only [inner_shift h hx] using hasSum_inner_left h.succ s (expo x s)

theorem norm_expo (h : Entire x) (hx : Sym x) (s : ℝ) : ‖expo x s‖ = ‖x 0‖ := by
  have hd : ∀ r, HasDerivAt (fun r => ⟪expo x r, expo x r⟫_ℂ) 0 r := by
    intro r
    refine ((hasDerivAt_expo h r).inner ℂ (hasDerivAt_expo h r)).congr_deriv ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_I, inner_expo_shift h hx]
    ring
  have h1 := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) s 0
  rw [expo_zero, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖expo x s‖ ^ 2 = ‖x 0‖ ^ 2 := by exact_mod_cast h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

variable {p q : G} {σ : ℝ}

/-- The derivative of the characteristic function `⟪ξ, V(s) ξ⟫`. -/
theorem char_deriv (h : Entire x) (hx : Sym x) (h1 : x 1 = p + q)
    (hq : ∀ n, ⟪q, x n⟫_ℂ = ⟪x n, p⟫_ℂ + (n * σ ^ 2 : ℝ) * ⟪x 0, x (n - 1)⟫_ℂ) (s : ℝ) :
    HasDerivAt (fun r => ⟪x 0, expo x r⟫_ℂ)
      (Complex.I * (⟪p, expo x s⟫_ℂ + ⟪expo x (-s), p⟫_ℂ) -
        (s * σ ^ 2 : ℝ) * ⟪x 0, expo x s⟫_ℂ) s := by
  have hd := (hasDerivAt_const s (x 0)).inner ℂ (hasDerivAt_expo h s)
  refine hd.congr_deriv ?_
  rw [inner_zero_left, add_zero, inner_smul_right, inner_shift h hx s 0, h1, inner_add_left]
  have h2 : ⟪q, expo x s⟫_ℂ = ⟪expo x (-s), p⟫_ℂ +
      Complex.I * (s * σ ^ 2 : ℝ) * ⟪x 0, expo x s⟫_ℂ := by
    refine (hasSum_inner h s q).unique ?_
    have a1 := hasSum_inner_left h (-s) p
    simp only [conj_coef] at a1
    have a2 := (hasSum_inner h s (x 0)).mul_left (Complex.I * (s * σ ^ 2 : ℝ))
    have a3 : HasSum (fun n : ℕ => coef n s * ((n * σ ^ 2 : ℝ) * ⟪x 0, x (n - 1)⟫_ℂ))
        (Complex.I * (s * σ ^ 2 : ℝ) * ⟪x 0, expo x s⟫_ℂ) := by
      refine (hasSum_nat_add_iff' 1).1 ?_
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero,
        sub_zero]
      refine a2.congr_fun fun n => ?_
      have := coef_succ n s
      rw [Nat.add_sub_cancel]
      push_cast at this ⊢
      linear_combination ((σ : ℂ) ^ 2 * ⟪x 0, x n⟫_ℂ) * this
    refine (a1.add a3).congr_fun fun n => ?_
    rw [hq]; ring
  rw [h2]
  linear_combination ((s * σ ^ 2 : ℝ) * ⟪x 0, expo x s⟫_ℂ) * Complex.I_mul_I

/-- The characteristic function is close to the Gaussian. -/
theorem char_bound (h : Entire x) (hx : Sym x) (h1 : x 1 = p + q)
    (hq : ∀ n, ⟪q, x n⟫_ℂ = ⟪x n, p⟫_ℂ + (n * σ ^ 2 : ℝ) * ⟪x 0, x (n - 1)⟫_ℂ) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖⟪x 0, expo x t⟫_ℂ - (Real.exp (-(t ^ 2 * σ ^ 2 / 2)) * ‖x 0‖ ^ 2 : ℝ)‖ ≤
      2 * t * ‖x 0‖ * ‖p‖ := by
  set e : ℝ → ℝ := fun r => Real.exp (r ^ 2 * σ ^ 2 / 2) with he
  have hed : ∀ r, HasDerivAt e (r * σ ^ 2 * e r) r := by
    intro r
    have := (((hasDerivAt_pow 2 r).mul_const (σ ^ 2)).div_const 2).exp
    refine this.congr_deriv ?_
    simp only [he]; ring
  have hd : ∀ r, HasDerivAt (fun r => (e r : ℂ) * ⟪x 0, expo x r⟫_ℂ)
      ((e r : ℂ) * (Complex.I * (⟪p, expo x r⟫_ℂ + ⟪expo x (-r), p⟫_ℂ))) r := by
    intro r
    refine ((hed r).ofReal_comp.mul (char_deriv h hx h1 hq r)).congr_deriv ?_
    push_cast; ring
  have hb : ∀ r ∈ Set.Ico 0 t,
      ‖(e r : ℂ) * (Complex.I * (⟪p, expo x r⟫_ℂ + ⟪expo x (-r), p⟫_ℂ))‖ ≤
        e t * (2 * ‖x 0‖ * ‖p‖) := by
    intro r hr
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have a1 : e r ≤ e t := Real.exp_le_exp.2 (by have := hr.1; have := hr.2; gcongr)
    refine mul_le_mul a1 ?_ (norm_nonneg _) (Real.exp_pos _).le
    refine (norm_add_le _ _).trans ?_
    have a2 := norm_inner_le_norm (𝕜 := ℂ) p (expo x r)
    have a3 := norm_inner_le_norm (𝕜 := ℂ) (expo x (-r)) p
    rw [norm_expo h hx] at a2 a3
    linarith
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r _ => (hd r).hasDerivWithinAt) hb t ⟨ht, le_rfl⟩
  have he0 : e 0 = 1 := by simp [he]
  rw [expo_zero, he0, sub_zero, inner_self_eq_norm_sq_to_K] at h2
  have hinv : (Real.exp (-(t ^ 2 * σ ^ 2 / 2))) * e t = 1 := by
    rw [he, ← Real.exp_add]; simp
  have h3 : ⟪x 0, expo x t⟫_ℂ - (Real.exp (-(t ^ 2 * σ ^ 2 / 2)) * ‖x 0‖ ^ 2 : ℝ) =
      (Real.exp (-(t ^ 2 * σ ^ 2 / 2)) : ℝ) *
        ((e t : ℂ) * ⟪x 0, expo x t⟫_ℂ - ((1 : ℝ) : ℂ) * ((‖x 0‖ : ℂ)) ^ 2) := by
    have h4 : ((Real.exp (-(t ^ 2 * σ ^ 2 / 2)) : ℝ) : ℂ) * (e t : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hinv, Complex.ofReal_one]
    push_cast at h4 ⊢
    linear_combination (-⟪x 0, expo x t⟫_ℂ) * h4
  rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ Real.exp (-(t ^ 2 * σ ^ 2 / 2)) * (e t * (2 * ‖x 0‖ * ‖p‖) * t) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = (Real.exp (-(t ^ 2 * σ ^ 2 / 2)) * e t) * (2 * t * ‖x 0‖ * ‖p‖) := by ring
    _ = _ := by rw [hinv, one_mul]

/-- **The estimate along a curve** `v` with `v' = i (y + ρ)`, where `y` stands for `L v`. -/
theorem curve_bound (h : Entire x) (hx : Sym x) (h1 : x 1 = p + q)
    (hq : ∀ n, ⟪q, x n⟫_ℂ = ⟪x n, p⟫_ℂ + (n * σ ^ 2 : ℝ) * ⟪x 0, x (n - 1)⟫_ℂ)
    {v y ρ : ℝ → G} (hv0 : v 0 = x 0) (hvy : ∀ n s, ⟪x n, y s⟫_ℂ = ⟪x (n + 1), v s⟫_ℂ)
    (hd : ∀ s, HasDerivAt v (Complex.I • (y s + ρ s)) s) (hρ : Continuous ρ) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖⟪v 0, v t⟫_ℂ - (Real.exp (-(t ^ 2 * σ ^ 2 / 2)) * ‖v 0‖ ^ 2 : ℝ)‖ ≤
      2 * t * ‖v 0‖ * ‖p‖ + ‖v 0‖ * ∫ s in (0 : ℝ)..t, ‖ρ s‖ := by
  have hswap : ∀ r s, ⟪expo x r, y s⟫_ℂ = ⟪expo (fun n => x (n + 1)) r, v s⟫_ℂ := by
    intro r s
    refine (hasSum_inner_left h r (y s)).unique ?_
    simpa only [hvy] using hasSum_inner_left h.succ r (v s)
  have hD : ∀ s, HasDerivAt (fun s => ⟪expo x (s - t), v s⟫_ℂ)
      (Complex.I * ⟪expo x (s - t), ρ s⟫_ℂ) s := by
    intro s
    have a1 : HasDerivAt (fun s => expo x (s - t))
        (Complex.I • expo (fun n => x (n + 1)) (s - t)) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_expo h (s - t)).scomp s ((hasDerivAt_id s).sub_const t)
    refine (a1.inner ℂ (hd s)).congr_deriv ?_
    rw [inner_smul_right, inner_smul_left, inner_add_right, hswap, Complex.conj_I]
    ring
  have hcont : Continuous fun s => Complex.I * ⟪expo x (s - t), ρ s⟫_ℂ :=
    continuous_const.mul (((continuous_expo h).comp (continuous_id.sub continuous_const)).inner hρ)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
    (hcont.intervalIntegrable 0 t)
  have hflip : ⟪expo x (0 - t), v 0⟫_ℂ = ⟪x 0, expo x t⟫_ℂ := by
    rw [hv0, zero_sub]
    refine (hasSum_inner_left h (-t) (x 0)).unique ?_
    have hsym0 : ∀ n, ⟪x n, x 0⟫_ℂ = ⟪x 0, x n⟫_ℂ := by
      have : ∀ n m, ⟪x n, x m⟫_ℂ = ⟪x 0, x (n + m)⟫_ℂ := by
        intro n
        induction n with
        | zero => intro m; rw [zero_add]
        | succ n ih => intro m; rw [← hx, ih, add_assoc, add_comm 1 m]
      intro n; rw [this n 0, add_zero]
    simpa only [conj_coef, hsym0] using hasSum_inner h t (x 0)
  simp only [sub_self, expo_zero] at hint
  rw [hflip] at hint
  have hbound : ‖⟪x 0, v t⟫_ℂ - ⟪x 0, expo x t⟫_ℂ‖ ≤ ‖x 0‖ * ∫ s in (0 : ℝ)..t, ‖ρ s‖ := by
    rw [← hint, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le ht
      (Eventually.of_forall fun s _ => ?_)
      ((continuous_const.mul hρ.norm).intervalIntegrable 0 t)
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_expo h hx]
  have hG := char_bound (σ := σ) h hx h1 hq ht
  rw [hv0]
  calc _ = ‖(⟪x 0, expo x t⟫_ℂ - (Real.exp (-(t ^ 2 * σ ^ 2 / 2)) * ‖x 0‖ ^ 2 : ℝ)) +
          (⟪x 0, v t⟫_ℂ - ⟪x 0, expo x t⟫_ℂ)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hG hbound)

end LandauDrag.FieldCurve
