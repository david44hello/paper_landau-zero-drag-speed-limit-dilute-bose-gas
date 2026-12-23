-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.StaticSetup
public import LandauDrag.Targets.FockAlgebra
public import LandauDrag.Targets.FieldCurve

@[expose] public section

/-!
# A field that is almost annihilated is almost Gaussian

Let `c = a(κ₁) + a*(κ₂)` and `L = a*(κ₁ + κ₂) + a(κ₁ + κ₂) = c + c*`, with
`[c, c*] = ‖κ₁‖² - ‖κ₂‖² = σ²`. If `c ξ` is small, then the characteristic function of `L` in the
vector `ξ` is close to that of the centred Gaussian law with variance `σ²`. The exponential of the
field is not needed in the statement: any curve that almost solves `u' = i L u` will do.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Nat

namespace LandauDrag

variable {L : ℝ} [Fact (0 < L)]

namespace FieldProof

open FieldCurve

/-- Fock space over the torus as a Hilbert sum. -/
abbrev FS (L : ℝ) [Fact (0 < L)] : Type := lp (fun m : ℕ => H (L := L) m) 2

/-- At most `M` particles. -/
def Below (M : ℕ) (Φ : Family L) : Prop := ∀ m, M < m → Φ m = 0

variable {M : ℕ} {Φ Ψ : Family L}

theorem Below.mono {M' : ℕ} (h : Below M Φ) (hM : M ≤ M') : Below M' Φ :=
  fun m hm => h m (hM.trans_lt hm)

theorem Below.add (h : Below M Φ) (h' : Below M Ψ) : Below M (Φ + Ψ) := fun m hm => by
  rw [Pi.add_apply, h m hm, h' m hm, add_zero]

theorem Below.smul (c : ℂ) (h : Below M Φ) : Below M (c • Φ) := fun m hm => by
  rw [Pi.smul_apply, h m hm, smul_zero]

theorem Below.annF (u : Lp ℂ 2 (volume : Measure (Torus L))) (h : Below M Φ) :
    Below M (annF u Φ) := fun m hm => by
  rw [annF_apply, h (m + 1) (by omega), map_zero]

theorem Below.creF (u : Lp ℂ 2 (volume : Measure (Torus L))) (h : Below M Φ) :
    Below (M + 1) (creF u Φ) := fun m hm => by
  cases m with
  | zero => rfl
  | succ m => rw [creF_apply_succ, h m (by omega), map_zero]

theorem Below.fieldF (u : Lp ℂ 2 (volume : Measure (Torus L))) (h : Below M Φ) :
    Below (M + 1) (fieldF u Φ) := (h.creF u).add ((h.annF u).mono M.le_succ)

theorem Below.finite {β : Type*} [AddCommMonoid β] [TopologicalSpace β] (h : Below M Φ)
    {g : ℕ → β} (hg : ∀ m, Φ m = 0 → g m = 0) : Summable g :=
  summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun m hm => hg m
    (h m (by rw [Finset.mem_range] at hm; omega))

/-- A family as a vector of the Hilbert sum, zero if it has infinite norm. -/
def vec (Φ : Family L) : FS L := open Classical in if h : Memℓp Φ 2 then ⟨Φ, h⟩ else 0

theorem Below.mem (h : Below M Φ) : Memℓp Φ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  exact h.finite fun m hm => by rw [hm]; simp

theorem vec_coe (h : Below M Φ) : (vec Φ : ∀ m, H (L := L) m) = Φ := by
  rw [vec, dite_eq_left h.mem]

theorem vec_add (h : Below M Φ) (h' : Below M Ψ) : vec (Φ + Ψ) = vec Φ + vec Ψ := by
  ext1
  rw [lp.coeFn_add, vec_coe h, vec_coe h', vec_coe (h.add h')]

theorem vec_smul (c : ℂ) (h : Below M Φ) : vec (c • Φ) = c • vec Φ := by
  ext1
  rw [lp.coeFn_smul, vec_coe h, vec_coe (h.smul c)]

theorem inner_vec (h : Below M Φ) (h' : Below M Ψ) : ⟪vec Φ, vec Ψ⟫_ℂ = innerF Φ Ψ := by
  rw [lp.inner_eq_tsum, vec_coe h, vec_coe h', innerF]

theorem norm_vec_sq (h : Below M Φ) : HasSum (fun m => ‖Φ m‖ ^ 2) (‖vec Φ‖ ^ 2) := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (vec Φ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, vec_coe h] at h1
  exact h1

theorem normF_eq (h : Below M Φ) : normF Φ = ‖vec Φ‖ := by
  have h1 : (normSqF Φ).toReal = ‖vec Φ‖ ^ 2 := by
    rw [normSqF, ENNReal.tsum_toReal_eq fun m => by finiteness, ← (norm_vec_sq h).tsum_eq]
    exact tsum_congr fun m => by simp
  rw [normF, h1, Real.sqrt_sq (norm_nonneg _)]

/-! ### Symmetry of the field -/

variable (u : Lp ℂ 2 (volume : Measure (Torus L)))

theorem innerF_conj (Φ Ψ : Family L) : conj (innerF Φ Ψ) = innerF Ψ Φ := by
  rw [innerF, Complex.conj_tsum, innerF]
  exact tsum_congr fun m => inner_conj_symm _ _

theorem innerF_creF (h : Below M Φ) (Ψ : Family L) :
    innerF (creF u Φ) Ψ = innerF Φ (annF u Ψ) := by
  have hs : Summable fun m => ⟪creF u Φ m, Ψ m⟫_ℂ :=
    (h.creF u).finite fun m hm => by rw [hm, inner_zero_left]
  rw [innerF, hs.tsum_eq_zero_add, creF_apply_zero, inner_zero_left, zero_add, innerF]
  refine tsum_congr fun m => ?_
  rw [creF_apply_succ, cre, ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem innerF_annF (Φ : Family L) (h : Below M Ψ) :
    innerF (annF u Φ) Ψ = innerF Φ (creF u Ψ) := by
  rw [← innerF_conj, ← innerF_creF u h, innerF_conj]

theorem innerF_add_left {Φ' : Family L} (h : Below M Φ) (h' : Below M Φ') (hΨ : Below M Ψ) :
    innerF (Φ + Φ') Ψ = innerF Φ Ψ + innerF Φ' Ψ := by
  rw [← inner_vec (h.add h') hΨ, vec_add h h', inner_add_left, inner_vec h hΨ, inner_vec h' hΨ]

theorem innerF_add_right {Ψ' : Family L} (h : Below M Φ) (hΨ : Below M Ψ) (hΨ' : Below M Ψ') :
    innerF Φ (Ψ + Ψ') = innerF Φ Ψ + innerF Φ Ψ' := by
  rw [← inner_vec h (hΨ.add hΨ'), vec_add hΨ hΨ', inner_add_right, inner_vec h hΨ, inner_vec h hΨ']

theorem innerF_smul_right (c : ℂ) (h : Below M Φ) (hΨ : Below M Ψ) :
    innerF Φ (c • Ψ) = c * innerF Φ Ψ := by
  rw [← inner_vec h (hΨ.smul c), vec_smul c hΨ, inner_smul_right, inner_vec h hΨ]

theorem innerF_fieldF (h : Below M Φ) (hΨ : Below M Ψ) :
    innerF (fieldF u Φ) Ψ = innerF Φ (fieldF u Ψ) := by
  have hM : M ≤ M + 1 := M.le_succ
  rw [fieldF, fieldF, innerF_add_left (h.creF u) ((h.annF u).mono hM) (hΨ.mono hM),
    innerF_add_right (h.mono hM) (hΨ.creF u) ((hΨ.annF u).mono hM), innerF_creF u h,
    innerF_annF u Φ hΨ, add_comm]

/-! ### The commutator -/

theorem isBosF_add (h : IsBosF Φ) (h' : IsBosF Ψ) : IsBosF (Φ + Ψ) := fun m σ => by
  rw [Pi.add_apply, map_add, h m σ, h' m σ]

theorem isBosF_fieldF (Φ : Family L) : IsBosF (fieldF u Φ) :=
  isBosF_add (isBosF_creF Φ) (isBosF_annF Φ)

theorem creF_add_orbital (u u' : Lp ℂ 2 (volume : Measure (Torus L))) (Φ : Family L) :
    creF (u + u') Φ = creF u Φ + creF u' Φ := by
  funext m
  cases m with
  | zero => exact (add_zero _).symm
  | succ m =>
    rw [Pi.add_apply, creF_apply_succ, creF_apply_succ, creF_apply_succ, cre, ann_add, map_add]
    rfl

theorem annF_add_orbital (u u' : Lp ℂ 2 (volume : Measure (Torus L))) (Φ : Family L) :
    annF (u + u') Φ = annF u Φ + annF u' Φ := by
  funext m
  rw [Pi.add_apply, annF_apply, annF_apply, annF_apply, ann_add]
  rfl

variable {κ₁ κ₂ : Lp ℂ 2 (volume : Measure (Torus L))} {σ : ℝ}

/-- The operator `c = a(κ₁) + a*(κ₂)`. -/
def low (κ₁ κ₂ : Lp ℂ 2 (volume : Measure (Torus L))) (Φ : Family L) : Family L :=
  annF κ₁ Φ + creF κ₂ Φ

/-- The operator `c* = a*(κ₁) + a(κ₂)`. -/
def high (κ₁ κ₂ : Lp ℂ 2 (volume : Measure (Torus L))) (Φ : Family L) : Family L :=
  creF κ₁ Φ + annF κ₂ Φ

theorem Below.low (h : Below M Φ) : Below (M + 1) (low κ₁ κ₂ Φ) :=
  ((h.annF κ₁).mono M.le_succ).add (h.creF κ₂)

theorem Below.high (h : Below M Φ) : Below (M + 1) (high κ₁ κ₂ Φ) :=
  (h.creF κ₁).add ((h.annF κ₂).mono M.le_succ)

theorem fieldF_split (Φ : Family L) :
    fieldF (κ₁ + κ₂) Φ = low κ₁ κ₂ Φ + high κ₁ κ₂ Φ := by
  rw [fieldF, creF_add_orbital, annF_add_orbital, low, high]
  abel

theorem innerF_high (h : Below M Φ) (hΨ : Below M Ψ) :
    innerF (high κ₁ κ₂ Φ) Ψ = innerF Φ (low κ₁ κ₂ Ψ) := by
  have hM : M ≤ M + 1 := M.le_succ
  rw [high, low, innerF_add_left (h.creF κ₁) ((h.annF κ₂).mono hM) (hΨ.mono hM),
    innerF_add_right (h.mono hM) ((hΨ.annF κ₁).mono hM) (hΨ.creF κ₂), innerF_creF κ₁ h,
    innerF_annF κ₂ Φ hΨ]

theorem fieldF_add (Φ Ψ : Family L) : fieldF u (Φ + Ψ) = fieldF u Φ + fieldF u Ψ := by
  rw [fieldF, creF_add, annF_add, fieldF, fieldF]; abel

theorem fieldF_smul (c : ℂ) (Φ : Family L) : fieldF u (c • Φ) = c • fieldF u Φ := by
  rw [fieldF, creF_smul, annF_smul, fieldF, smul_add]

/-- `c L = L c + σ²`. -/
theorem low_fieldF (hs : ‖κ₁‖ ^ 2 - ‖κ₂‖ ^ 2 = σ ^ 2) (h : IsBosF Φ) :
    low κ₁ κ₂ (fieldF (κ₁ + κ₂) Φ) =
      fieldF (κ₁ + κ₂) (low κ₁ κ₂ Φ) + ((σ ^ 2 : ℝ) : ℂ) • Φ := by
  have h1 : (((σ ^ 2 : ℝ) : ℂ)) = ⟪κ₁, κ₁ + κ₂⟫_ℂ - ⟪κ₁ + κ₂, κ₂⟫_ℂ := by
    rw [inner_add_right, inner_add_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      ← hs]
    push_cast
    ring_nf
    rfl
  rw [low, low, fieldF, fieldF, annF_add, annF_add, creF_add, creF_add, annF_creF h, annF_creF h,
    annF_annF (u := κ₁ + κ₂) (g := κ₁), creF_creF (u := κ₁ + κ₂) (g := κ₂), h1, sub_smul]
  abel

theorem low_iter (hs : ‖κ₁‖ ^ 2 - ‖κ₂‖ ^ 2 = σ ^ 2) (h : IsBosF Φ) (n : ℕ) :
    low κ₁ κ₂ ((fieldF (κ₁ + κ₂))^[n] Φ) =
      (fieldF (κ₁ + κ₂))^[n] (low κ₁ κ₂ Φ) +
        ((n * σ ^ 2 : ℝ) : ℂ) • (fieldF (κ₁ + κ₂))^[n - 1] Φ := by
  have hb : ∀ n, IsBosF ((fieldF (κ₁ + κ₂))^[n] Φ) := fun n => by
    cases n with
    | zero => exact h
    | succ n => rw [Function.iterate_succ_apply']; exact isBosF_fieldF _ _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', low_fieldF hs (hb n), ih, fieldF_add, fieldF_smul,
      ← Function.iterate_succ_apply' (fieldF (κ₁ + κ₂)) n (low κ₁ κ₂ Φ), Nat.add_sub_cancel,
      add_assoc]
    congr 1
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, ← Function.iterate_succ_apply' (fieldF (κ₁ + κ₂)) n Φ, ← add_smul]
      congr 1
      push_cast
      ring

/-! ### Powers of the field -/

theorem below_iter (h : Below M Φ) (n : ℕ) : Below (M + n) ((fieldF u)^[n] Φ) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.fieldF u

theorem innerF_iter (h : Below M Φ) (hΨ : Below M Ψ) (n : ℕ) :
    innerF ((fieldF u)^[n] Φ) Ψ = innerF Φ ((fieldF u)^[n] Ψ) := by
  induction n generalizing M Ψ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', innerF_fieldF u (below_iter u h n)
      (hΨ.mono (Nat.le_add_right M n)), ih (h.mono M.le_succ) (hΨ.fieldF u),
      ← Function.iterate_succ_apply]

theorem norm_creF_le (h : Below M Φ) : ‖vec (creF u Φ)‖ ≤ √(M + 1) * ‖u‖ * ‖vec Φ‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 := norm_vec_sq (h.creF u)
  have h2 := (norm_vec_sq h).mul_left ((M + 1) * ‖u‖ ^ 2)
  rw [← h1.tsum_eq, h1.summable.tsum_eq_zero_add, creF_apply_zero, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), ← h2.tsum_eq]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  refine Summable.tsum_le_tsum (fun m => ?_) ((summable_nat_add_iff 1).2 h1.summable) h2.summable
  rcases le_or_gt m M with hm | hm
  · have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_cre_le volume u m (Φ m)) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h3
    refine h3.trans ?_
    have : (m : ℝ) ≤ M := by exact_mod_cast hm
    gcongr
  · rw [creF_apply_succ, h m hm, map_zero]; simp

theorem norm_annF_le (h : Below M Φ) : ‖vec (annF u Φ)‖ ≤ √(M + 1) * ‖u‖ * ‖vec Φ‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 := norm_vec_sq (h.annF u)
  have h0 := norm_vec_sq h
  have h2 := h0.mul_left ((M + 1) * ‖u‖ ^ 2)
  rw [← h1.tsum_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← h2.tsum_eq,
    h2.summable.tsum_eq_zero_add]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  refine Summable.tsum_le_tsum (fun m => ?_) h1.summable ((summable_nat_add_iff 1).2 h2.summable)
  rcases le_or_gt m M with hm | hm
  · have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_ann_le volume u m (Φ (m + 1))) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h3
    refine h3.trans ?_
    have : (m : ℝ) ≤ M := by exact_mod_cast hm
    gcongr
  · rw [annF_apply, h (m + 1) (by omega), map_zero]; simp

theorem norm_fieldF_le (h : Below M Φ) :
    ‖vec (fieldF u Φ)‖ ≤ 2 * ‖u‖ * √(M + 1) * ‖vec Φ‖ := by
  rw [fieldF, vec_add (h.creF u) ((h.annF u).mono M.le_succ)]
  have := (norm_add_le (vec (creF u Φ)) (vec (annF u Φ))).trans
    (add_le_add (norm_creF_le u h) (norm_annF_le u h))
  linarith

/-- The exponential series of the field converges on finitely many particles. -/
theorem entire_iter (h : Below M Φ) : Entire fun n => vec ((fieldF u)^[n] Φ) := by
  intro r hr
  have hlim : Tendsto (fun n : ℕ => r * (2 * ‖u‖) * ((√(M + n + 1)) / (n + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => √((M + 1 : ℝ) * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M + 1 : ℝ)
      rw [mul_zero] at this
      simpa using this.sqrt
    have h2 : Tendsto (fun n : ℕ => (√(M + n + 1)) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt (by positivity), mul_one_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg hM hn, mul_nonneg (mul_nonneg hM hn) hn, mul_nonneg hn hn]
    simpa using h2.const_mul (r * (2 * ‖u‖))
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have h1 := norm_fieldF_le u (below_iter u h n)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Function.iterate_succ_apply']
  have h3 : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast n.factorial_pos
  push_cast at h1
  calc r ^ (n + 1) / ((n + 1) ! : ℝ) * ‖vec (fieldF u ((fieldF u)^[n] Φ))‖
      ≤ r ^ (n + 1) / ((n + 1) ! : ℝ) *
          (2 * ‖u‖ * √(M + n + 1) * ‖vec ((fieldF u)^[n] Φ)‖) := by gcongr
    _ = r * (2 * ‖u‖) * ((√(M + n + 1)) / (n + 1)) *
          (r ^ n / (n ! : ℝ) * ‖vec ((fieldF u)^[n] Φ)‖) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        push_cast
        field_simp
    _ ≤ _ := by gcongr

/-- The inner products that the abstract estimate needs. -/
theorem iter_facts (hs : ‖κ₁‖ ^ 2 - ‖κ₂‖ ^ 2 = σ ^ 2) (h : Below M Φ) (hb : IsBosF Φ) :
    Sym (fun n => vec ((fieldF (κ₁ + κ₂))^[n] Φ)) ∧
    vec ((fieldF (κ₁ + κ₂))^[1] Φ) = vec (low κ₁ κ₂ Φ) + vec (high κ₁ κ₂ Φ) ∧
    ∀ n : ℕ, ⟪vec (high κ₁ κ₂ Φ), vec ((fieldF (κ₁ + κ₂))^[n] Φ)⟫_ℂ =
      ⟪vec ((fieldF (κ₁ + κ₂))^[n] Φ), vec (low κ₁ κ₂ Φ)⟫_ℂ +
        (n * σ ^ 2 : ℝ) * ⟪vec ((fieldF (κ₁ + κ₂))^[0] Φ),
          vec ((fieldF (κ₁ + κ₂))^[n - 1] Φ)⟫_ℂ := by
  refine ⟨fun n m => ?_, ?_, fun n => ?_⟩
  · have a1 : Below (M + n + m + 1) ((fieldF (κ₁ + κ₂))^[n] Φ) :=
      (below_iter _ h n).mono (by omega)
    have a2 : Below (M + n + m + 1) ((fieldF (κ₁ + κ₂))^[m] Φ) :=
      (below_iter _ h m).mono (by omega)
    beta_reduce
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      inner_vec (a1.mono (Nat.le_succ _)) (a2.fieldF _),
      inner_vec (a1.fieldF _) (a2.mono (Nat.le_succ _)), innerF_fieldF _ a1 a2]
  · rw [Function.iterate_one, fieldF_split, vec_add h.low h.high]
  · have a1 : Below (M + n + 1) ((fieldF (κ₁ + κ₂))^[n] Φ) := (below_iter _ h n).mono (by omega)
    have a2 : Below (M + n + 1) Φ := h.mono (by omega)
    have a3 : Below (M + n + 1) (low κ₁ κ₂ Φ) := h.low.mono (by omega)
    have a4 : Below (M + n + 1) ((fieldF (κ₁ + κ₂))^[n - 1] Φ) :=
      (below_iter _ h (n - 1)).mono (by omega)
    have a5 : Below (M + n + 1 + n) ((fieldF (κ₁ + κ₂))^[n] (low κ₁ κ₂ Φ)) := below_iter _ a3 n
    rw [Function.iterate_zero, id_eq, inner_vec (h.high.mono (by omega)) a1, inner_vec a1 a3,
      inner_vec a2 a4, innerF_high a2 a1, low_iter hs hb,
      innerF_add_right (a2.mono (by omega)) a5 ((a4.smul _).mono (by omega)),
      innerF_smul_right _ a2 a4, innerF_iter _ a2 a3]

/-! ### Curves of families -/

theorem vec_eq_sum (h : Below M Φ) :
    vec Φ = ∑ m ∈ Finset.range (M + 1),
      lp.singleContinuousLinearMap ℂ (fun m : ℕ => H (L := L) m) 2 m (Φ m) := by
  ext1
  funext j
  rw [vec_coe h, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.singleContinuousLinearMap_apply, lp.coeFn_single]
  by_cases hj : j ∈ Finset.range (M + 1)
  · rw [Finset.sum_eq_single_of_mem j hj fun m _ hm => Pi.single_eq_of_ne (Ne.symm hm) _,
      Pi.single_eq_same]
  · rw [h j (by rw [Finset.mem_range] at hj; omega)]
    refine (Finset.sum_eq_zero fun m hm => Pi.single_eq_of_ne ?_ _).symm
    rintro rfl
    exact hj hm

theorem hasDerivAt_vec {v : ℝ → Family L} {w : Family L} {t : ℝ} (hv : ∀ s, Below M (v s))
    (hw : Below M w) (hd : ∀ m, HasDerivAt (fun s => v s m) (w m) t) :
    HasDerivAt (fun s => vec (v s)) (vec w) t := by
  simp_rw [vec_eq_sum (hv _), vec_eq_sum hw]
  exact HasDerivAt.fun_sum fun m _ =>
    ((lp.singleContinuousLinearMap ℂ (fun m : ℕ => H (L := L) m) 2 m).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t (hd m)

theorem continuous_vec {v : ℝ → Family L} (hv : ∀ s, Below M (v s))
    (hc : ∀ m, Continuous fun s => v s m) : Continuous fun s => vec (v s) := by
  simp_rw [vec_eq_sum (hv _)]
  exact continuous_finsetSum _ fun m _ => (ContinuousLinearMap.continuous _).comp (hc m)

end FieldProof

open FieldProof

/-- The norm of the field in a vector that is almost annihilated. -/
theorem field_norm_bound {κ₁ κ₂ : Lp ℂ 2 (volume : Measure (Torus L))} {σ : ℝ} (hσ : 0 ≤ σ)
    (hs : ‖κ₁‖ ^ 2 - ‖κ₂‖ ^ 2 = σ ^ 2) {M : ℕ} {ξ : Family L}
    (hb : ∀ m, IsBosonic volume (ξ m)) (h0 : ∀ m, M < m → ξ m = 0) :
    |normF (fieldF (κ₁ + κ₂) ξ) - σ * normF ξ| ≤ 2 * normF (annF κ₁ ξ + creF κ₂ ξ) := by
  have h : Below M ξ := h0
  obtain ⟨-, h1, h2⟩ := iter_facts hs h hb
  have h3 := h2 1
  rw [h1] at h3
  simp only [Function.iterate_zero, id_eq, inner_add_right, inner_add_left, Nat.sub_self,
    Nat.cast_one, one_mul, inner_self_eq_norm_sq_to_K] at h3
  have h4 : ‖vec (high κ₁ κ₂ ξ)‖ ^ 2 = ‖vec (low κ₁ κ₂ ξ)‖ ^ 2 + σ ^ 2 * ‖vec ξ‖ ^ 2 := by
    have : ((‖vec (high κ₁ κ₂ ξ)‖ ^ 2 : ℝ) : ℂ) =
        ((‖vec (low κ₁ κ₂ ξ)‖ ^ 2 + σ ^ 2 * ‖vec ξ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      simp only [Complex.coe_algebraMap] at h3
      push_cast at h3
      linear_combination h3
    exact_mod_cast this
  rw [Function.iterate_one] at h1
  change |_ - _| ≤ 2 * normF (low κ₁ κ₂ ξ)
  rw [normF_eq (h.fieldF _), normF_eq h, normF_eq h.low, h1]
  have n1 := norm_nonneg (vec (low κ₁ κ₂ ξ))
  have n2 := norm_nonneg (vec (high κ₁ κ₂ ξ))
  have n3 := mul_nonneg hσ (norm_nonneg (vec ξ))
  have h5 : σ * ‖vec ξ‖ ≤ ‖vec (high κ₁ κ₂ ξ)‖ := by nlinarith
  have h6 : ‖vec (high κ₁ κ₂ ξ)‖ ≤ σ * ‖vec ξ‖ + ‖vec (low κ₁ κ₂ ξ)‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  have h7 := norm_add_le (vec (low κ₁ κ₂ ξ)) (vec (high κ₁ κ₂ ξ))
  have h8 := norm_sub_le (vec (low κ₁ κ₂ ξ) + vec (high κ₁ κ₂ ξ)) (vec (low κ₁ κ₂ ξ))
  rw [add_sub_cancel_left] at h8
  rw [abs_le]
  constructor <;> linarith

/-- The characteristic function of the field in a vector that is almost annihilated, computed
along a curve `v` with `v' = i (L v + ρ)`. -/
theorem field_curve_bound {κ₁ κ₂ : Lp ℂ 2 (volume : Measure (Torus L))} {σ : ℝ}
    (hs : ‖κ₁‖ ^ 2 - ‖κ₂‖ ^ 2 = σ ^ 2) {M : ℕ} {v ρ : ℝ → Family L}
    (hb : ∀ t m, IsBosonic volume (v t m)) (h0 : ∀ t m, M < m → v t m = 0)
    (hd : ∀ t m, HasDerivAt (fun s => v s m)
      (Complex.I • (fieldF (κ₁ + κ₂) (v t) m + ρ t m)) t)
    (hρ : ∀ m, Continuous fun t => ρ t m) {t : ℝ} (ht : 0 ≤ t) :
    ‖innerF (v 0) (v t) - (Real.exp (-(t ^ 2 * σ ^ 2 / 2)) * normF (v 0) ^ 2 : ℝ)‖ ≤
      2 * t * normF (v 0) * normF (annF κ₁ (v 0) + creF κ₂ (v 0)) +
        normF (v 0) * ∫ s in (0 : ℝ)..t, normF (ρ s) := by
  have h : ∀ s, Below M (v s) := h0
  obtain ⟨hsym, h1, hq⟩ := iter_facts hs (h 0) (hb 0)
  have hzero : ∀ s m, M < m → fieldF (κ₁ + κ₂) (v s) m + ρ s m = 0 := by
    intro s m hm
    have a1 : (fun r => v r m) = fun _ => 0 := funext fun r => h0 r m hm
    have a2 := hd s m
    rw [a1] at a2
    have a3 := a2.unique (hasDerivAt_const s 0)
    exact (smul_eq_zero.1 a3).resolve_left Complex.I_ne_zero
  have hρb : ∀ s, Below (M + 1) (ρ s) := by
    intro s m hm
    have := hzero s m (by omega)
    rwa [(h s).fieldF (κ₁ + κ₂) m hm, zero_add] at this
  have hderiv : ∀ s, HasDerivAt (fun r => vec (v r))
      (Complex.I • (vec (fieldF (κ₁ + κ₂) (v s)) + vec (ρ s))) s := by
    intro s
    have b1 : Below M (fieldF (κ₁ + κ₂) (v s) + ρ s) := hzero s
    rw [← vec_add ((h s).fieldF _) (hρb s), ← vec_smul Complex.I b1]
    exact hasDerivAt_vec h (b1.smul _) (hd s)
  have hvy : ∀ n s, ⟪vec ((fieldF (κ₁ + κ₂))^[n] (v 0)), vec (fieldF (κ₁ + κ₂) (v s))⟫_ℂ =
      ⟪vec ((fieldF (κ₁ + κ₂))^[n + 1] (v 0)), vec (v s)⟫_ℂ := by
    intro n s
    have a1 : Below (M + n) ((fieldF (κ₁ + κ₂))^[n] (v 0)) := below_iter _ (h 0) n
    have a2 : Below (M + n) (v s) := (h s).mono (by omega)
    rw [Function.iterate_succ_apply', inner_vec (a1.mono (Nat.le_succ _)) (a2.fieldF _),
      inner_vec (a1.fieldF _) (a2.mono (Nat.le_succ _)), innerF_fieldF _ a1 a2]
  have hmain := FieldCurve.curve_bound (σ := σ) (entire_iter (κ₁ + κ₂) (h 0)) hsym h1 hq
    (v := fun s => vec (v s)) rfl hvy hderiv (continuous_vec hρb hρ) ht
  change _ ≤ 2 * t * normF (v 0) * normF (low κ₁ κ₂ (v 0)) + _
  simp_rw [normF_eq (h 0), normF_eq (h 0).low, normF_eq (hρb _), ← inner_vec (h 0) (h t)]
  exact hmain

end LandauDrag
