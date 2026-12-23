-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.AnnihilWeight
public import LandauDrag.Targets.AnnihilYoung

@[expose] public section

/-!
# The mode expansion of the operator `c_z`

The orbitals of `c_z` are orthogonal sums over the modes of the box. The operator `c_z` is the sum
of the quasiparticle annihilators with the coefficients `k_q √(s τ_q / D_q)`, up to a phase.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.Annih

open LandauDrag.Cov

/-! ### Orthogonal sums -/

section Orthogonal

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem summable_orth {e : ι → F} (he : Orthonormal ℂ e) {a : ι → ℂ}
    (ha : Summable fun i => ‖a i‖ ^ 2) : Summable fun i => a i • e i :=
  (he.orthogonalFamily.summable_iff_norm_sq_summable a).2 ha

theorem norm_sq_tsum_orth {e : ι → F} (he : Orthonormal ℂ e) {a : ι → ℂ}
    (ha : Summable fun i => ‖a i‖ ^ 2) : ‖∑' i, a i • e i‖ ^ 2 = ∑' i, ‖a i‖ ^ 2 := by
  have h1 : Tendsto (fun s : Finset ι => ‖∑ i ∈ s, a i • e i‖ ^ 2) atTop
      (𝓝 (‖∑' i, a i • e i‖ ^ 2)) := ((summable_orth he ha).hasSum.norm).pow 2
  refine tendsto_nhds_unique h1 ?_
  have h2 : (fun s : Finset ι => ‖∑ i ∈ s, a i • e i‖ ^ 2) = fun s => ∑ i ∈ s, ‖a i‖ ^ 2 :=
    funext fun s => he.orthogonalFamily.norm_sum a s
  rw [h2]
  exact ha.hasSum

end Orthogonal

variable {L : ℝ} [Fact (0 < L)]

/-! ### Annihilation and creation as functions of the orbital -/

theorem cre_add (κ κ' : Lp ℂ 2 (volume : Measure (Torus L))) (m : ℕ) :
    cre volume (κ + κ') m = cre volume κ m + cre volume κ' m := by
  rw [cre, ann_add, map_add]
  rfl

theorem cre_smul (c : ℂ) (κ : Lp ℂ 2 (volume : Measure (Torus L))) (m : ℕ) :
    cre volume (c • κ) m = c • cre volume κ m := by
  rw [cre, ann_smul, map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rfl

/-- Annihilation as a function of the orbital. -/
def annK (m : ℕ) (Ψ : H (L := L) (m + 1)) :
    Lp ℂ 2 (volume : Measure (Torus L)) →L⋆[ℂ] H (L := L) m :=
  LinearMap.mkContinuous
    { toFun := fun κ => ann volume κ m Ψ
      map_add' := fun κ κ' => by rw [ann_add]; rfl
      map_smul' := fun c κ => by rw [ann_smul]; rfl }
    (√(m + 1) * ‖Ψ‖) fun κ => (norm_ann_le volume κ m Ψ).trans (le_of_eq (mul_right_comm _ _ _))

/-- Creation as a function of the orbital. -/
def creK (m : ℕ) (Ψ : H (L := L) m) :
    Lp ℂ 2 (volume : Measure (Torus L)) →L[ℂ] H (L := L) (m + 1) :=
  LinearMap.mkContinuous
    { toFun := fun κ => cre volume κ m Ψ
      map_add' := fun κ κ' => by rw [cre_add]; rfl
      map_smul' := fun c κ => by rw [cre_smul]; rfl }
    (√(m + 1) * ‖Ψ‖) fun κ => (norm_cre_le volume κ m Ψ).trans (le_of_eq (mul_right_comm _ _ _))

theorem annF_smul_orb (c : ℂ) (κ : Lp ℂ 2 (volume : Measure (Torus L))) (Ψ : Family L) (m : ℕ) :
    annF (c • κ) Ψ m = conj c • annF κ Ψ m := (annK m (Ψ (m + 1))).map_smulₛₗ c κ

theorem creF_smul_orb (c : ℂ) (κ : Lp ℂ 2 (volume : Measure (Torus L))) (Ψ : Family L) (m : ℕ) :
    creF (c • κ) Ψ m = c • creF κ Ψ m := by
  cases m with
  | zero => exact (smul_zero (A := H (L := L) 0) c).symm
  | succ m => exact (creK m (Ψ m)).map_smul c κ

theorem hasSum_annF {ι : Type*} {a : ι → Lp ℂ 2 (volume : Measure (Torus L))}
    {κ : Lp ℂ 2 (volume : Measure (Torus L))} (h : HasSum a κ) (Ψ : Family L) (m : ℕ) :
    HasSum (fun i => annF (a i) Ψ m) (annF κ Ψ m) := (annK m (Ψ (m + 1))).hasSum h

theorem hasSum_creF {ι : Type*} {a : ι → Lp ℂ 2 (volume : Measure (Torus L))}
    {κ : Lp ℂ 2 (volume : Measure (Torus L))} (h : HasSum a κ) (Ψ : Family L) (m : ℕ) :
    HasSum (fun i => creF (a i) Ψ m) (creF κ Ψ m) := by
  cases m with
  | zero => exact hasSum_zero (α := H (L := L) 0)
  | succ m => exact (creK m (Ψ m)).hasSum h

/-! ### The phase -/

theorem norm_phase (z : ℂ) : ‖phase z‖ = 1 := by
  rw [phase]
  split_ifs with h
  · exact norm_one
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

theorem conj_phase_mul (z : ℂ) : conj (phase z) * phase z = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase]
  norm_num

theorem measurable_phase : Measurable phase := by
  refine Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const ?_
  exact measurable_id.div (Complex.measurable_ofReal.comp measurable_norm)

theorem sqrt_mul_phase {D : ℝ} (hD : 0 < D) {E : ℕ} (z : ℂ) :
    ((√(‖z‖ ^ 2 / (D * E ^ 3)) : ℝ) : ℂ) * phase z = z / (√(D * E ^ 3) : ℝ) := by
  have h0 : 0 ≤ D * (E : ℝ) ^ 3 := by positivity
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), phase]
  split_ifs with h
  · simp [h]
  · have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    rw [Complex.ofReal_div]
    field_simp

/-! ### The mode expansion of the orbitals -/

variable {E k : ℕ} {β : Fin 3 → ℕ}

/-- A function that vanishes outside the box is the sum of its modes. -/
theorem hasSum_mode_smul (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    {g : Lp ℂ 2 (volume : Measure (Torus L))} (hg : ∀ᵐ x, x ∉ cell L E β → g x = 0) :
    HasSum (fun q : Fin 3 → ℕ => ⟪mode (L := L) E β q, g⟫_ℂ • mode (L := L) E β q) g := by
  have hort := orthonormal_mode (L := L) hE hL hβ
  have hcell := measurableSet_cell (L := L) (E : ℝ) β
  obtain ⟨P, hP⟩ := summable_orth hort (hort.inner_products_summable g)
  have h1 : ∀ p, ⟪mode (L := L) E β p, P⟫_ℂ = ⟪mode (L := L) E β p, g⟫_ℂ := by
    intro p
    refine (hP.mapL (innerSL ℂ (mode (L := L) E β p))).unique ?_
    convert hasSum_ite_eq p ⟪mode (L := L) E β p, g⟫_ℂ using 1
    funext q
    rw [innerSL_apply_apply, inner_smul_right, inner_mode_mode hE hL hβ]
    by_cases h : q = p
    · subst h; simp
    · simp only [h, Ne.symm h, ite_false, mul_zero]
  have h3 : cut (cell L E β) hcell P = P := by
    refine (hP.mapL (cut (cell L E β) hcell)).unique ?_
    simp only [map_smul, cut_mode]
    exact hP
  have h4 : g - P = 0 := by
    refine mode_complete hE hL hβ ?_ fun q => ?_
    · have h5 := cut_coe (cell L E β) hcell P
      rw [h3] at h5
      filter_upwards [hg, h5, Lp.coeFn_sub g P] with x h6 h7 h8 hx
      rw [h8, Pi.sub_apply, h6 hx, h7, Set.indicator_of_notMem hx, sub_zero]
    · rw [inner_sub_right, h1, sub_self]
  rwa [← sub_eq_zero.1 h4] at hP

/-- The same sum without the constant mode. -/
theorem hasSum_mode_ne_zero (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k)
    {g : Lp ℂ 2 (volume : Measure (Torus L))} (hg : ∀ᵐ x, x ∉ cell L E β → g x = 0) :
    HasSum (fun q : {q : Fin 3 → ℕ // q ≠ 0} =>
        ⟪mode (L := L) E β q, g⟫_ℂ • mode (L := L) E β q)
      (g - ⟪mode (L := L) E β 0, g⟫_ℂ • mode E β 0) := by
  have h1 := (hasSum_mode_smul hE hL hβ hg).sub
    (hasSum_ite_eq (0 : Fin 3 → ℕ) (⟪mode (L := L) E β 0, g⟫_ℂ • mode (L := L) E β 0))
  refine (hasSum_subtype_iff_indicator (s := {q : Fin 3 → ℕ | q ≠ 0})
    (f := fun q => ⟪mode (L := L) E β q, g⟫_ℂ • mode (L := L) E β q)).2 ?_
  convert h1 using 1
  funext q
  by_cases h : q = 0
  · subst h
    rw [Set.indicator_of_notMem (by simp), ite_eq_left rfl, sub_self]
  · rw [Set.indicator_of_mem h, ite_eq_right h, sub_zero]

/-- What is used about the weights at one value of `z`. -/
def Good (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (E : ℕ) (z : ℂ) (K : ℝ) : Prop :=
  ∀ q ≠ 0, 0 < τ q ∧ 0 < τ q + 2 * potTerm X E z q ∧
    τ q / quasiEnergy (τ q) (potTerm X E z q) ≤ K

variable {X : BoxChoice} {τ : (Fin 3 → ℕ) → ℝ} {D K : ℝ} {z : ℂ}

theorem scale_nonneg (hD : 0 < D) (E : ℕ) (z : ℂ) : 0 ≤ ‖z‖ ^ 2 / (D * E ^ 3) := by positivity

theorem splitWeight_eq (hD : 0 < D) (hz : Good X τ E z K) {q : Fin 3 → ℕ} (hq : q ≠ 0) :
    splitWeight X τ D E z q = √(‖z‖ ^ 2 / (D * E ^ 3)) *
      (1 + τ q / quasiEnergy (τ q) (potTerm X E z q)) / 2 :=
  weight_eq (hz q hq).1 (hz q hq).2.1 (scale_nonneg hD E z)

theorem splitWeight_bog (hD : 0 < D) (hz : Good X τ E z K) {q : Fin 3 → ℕ} (hq : q ≠ 0) :
    splitWeight X τ D E z q * bogCoeff (τ q) (potTerm X E z q) = √(‖z‖ ^ 2 / (D * E ^ 3)) *
      (1 - τ q / quasiEnergy (τ q) (potTerm X E z q)) / 2 :=
  weight_mul_bog (hz q hq).1 (hz q hq).2.1 (scale_nonneg hD E z)

/-- Square summable coefficients stay so after multiplication by bounded factors. -/
theorem summable_mul_sq {ι : Type*} {a b : ι → ℂ} (hb : Summable fun i => ‖b i‖ ^ 2) {A : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ A) : Summable fun i => ‖a i * b i‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hb.mul_left (A ^ 2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2) (sq_nonneg _)

theorem abs_half_le {s ρ K : ℝ} (hρ : 0 < ρ) (hK : ρ ≤ K) :
    |√s * (1 + ρ) / 2| ≤ √s * (1 + K) / 2 ∧ |√s * (1 - ρ) / 2| ≤ √s * (1 + K) / 2 := by
  have h0 := Real.sqrt_nonneg s
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    gcongr
  · rw [abs_div, abs_mul, abs_of_nonneg h0, abs_of_pos (zero_lt_two' ℝ)]
    gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem coefs_bound (hD : 0 < D) (hz : Good X τ E z K) (q : {q : Fin 3 → ℕ // q ≠ 0}) :
    ‖(splitWeight X τ D E z q : ℂ) * phase z‖ ≤ √(‖z‖ ^ 2 / (D * E ^ 3)) * (1 + K) / 2 ∧
    ‖((splitWeight X τ D E z q * bogCoeff (τ q) (potTerm X E z q) : ℝ) : ℂ) * phase z‖ ≤
      √(‖z‖ ^ 2 / (D * E ^ 3)) * (1 + K) / 2 := by
  have h1 := hz q q.2
  have h2 := abs_half_le (s := ‖z‖ ^ 2 / (D * E ^ 3)) (ratio_pos h1.1 h1.2.1) h1.2.2
  rw [norm_mul, norm_mul, norm_phase, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, splitWeight_bog hD hz q.2, splitWeight_eq hD hz q.2]
  exact h2

variable {g : (Fin 3 → ℝ) → ℝ}

/-- Square summability of the coefficients of the two orbitals. -/
theorem split_summable (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) (hD : 0 < D)
    (hz : Good X τ E z K) :
    (Summable fun q : {q : Fin 3 → ℕ // q ≠ 0} => ‖(splitWeight X τ D E z q : ℂ) * phase z *
      ⟪mode (L := L) E β q, testOrbital g⟫_ℂ‖ ^ 2) ∧
    Summable fun q : {q : Fin 3 → ℕ // q ≠ 0} =>
      ‖((splitWeight X τ D E z q * bogCoeff (τ q) (potTerm X E z q) : ℝ) : ℂ) * phase z *
        ⟪mode (L := L) E β q, testOrbital g⟫_ℂ‖ ^ 2 := by
  have h1 : Summable fun q : {q : Fin 3 → ℕ // q ≠ 0} =>
      ‖⟪mode (L := L) E β q, testOrbital g⟫_ℂ‖ ^ 2 :=
    ((orthonormal_mode (L := L) hE hL hβ).inner_products_summable _).subtype _
  exact ⟨summable_mul_sq h1 fun q => (coefs_bound hD hz q).1,
    summable_mul_sq h1 fun q => (coefs_bound hD hz q).2⟩

theorem orthonormal_ne_zero (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) :
    Orthonormal ℂ fun q : {q : Fin 3 → ℕ // q ≠ 0} => mode (L := L) E β q :=
  (orthonormal_mode (L := L) hE hL hβ).comp _ Subtype.val_injective

theorem splitAnn_hasSum (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) (hD : 0 < D)
    (hz : Good X τ E z K) :
    HasSum (fun q : {q : Fin 3 → ℕ // q ≠ 0} => ((splitWeight X τ D E z q : ℂ) * phase z *
      ⟪mode (L := L) E β q, testOrbital g⟫_ℂ) • mode (L := L) E β q) (splitAnn X τ D E β g z) :=
  (summable_orth (orthonormal_ne_zero hE hL hβ) (split_summable hE hL hβ hD hz).1).hasSum

theorem splitCre_hasSum (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) (hD : 0 < D)
    (hz : Good X τ E z K) :
    HasSum (fun q : {q : Fin 3 → ℕ // q ≠ 0} =>
      (((splitWeight X τ D E z q * bogCoeff (τ q) (potTerm X E z q) : ℝ) : ℂ) * phase z *
        ⟪mode (L := L) E β q, testOrbital g⟫_ℂ) • mode (L := L) E β q)
      (splitCre X τ D E β g z) :=
  (summable_orth (orthonormal_ne_zero hE hL hβ) (split_summable hE hL hβ hD hz).2).hasSum

/-- The two parts add up to the orbital of the field. -/
theorem split_add (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) (hD : 0 < D)
    (hz : Good X τ E z K) (hg : ∀ᵐ x, x ∉ cell L E β → testOrbital (L := L) g x = 0) :
    splitAnn X τ D E β g z + splitCre X τ D E β g z =
      (z / (√(D * E ^ 3) : ℝ)) • boxOrbital (L := L) E β g := by
  refine ((splitAnn_hasSum hE hL hβ hD hz).add (splitCre_hasSum hE hL hβ hD hz)).unique ?_
  have h1 := (hasSum_mode_ne_zero hE hL hβ hg).const_smul (z / (√(D * E ^ 3) : ℝ) : ℂ)
  convert h1 using 1
  · funext q
    rw [← add_smul, smul_smul, ← sqrt_mul_phase hD, ← add_mul, ← add_mul, ← Complex.ofReal_add,
      splitWeight_bog hD hz q.2, splitWeight_eq hD hz q.2]
    congr 4
    ring
  · rfl

/-- The norms of the two parts give the variance. -/
theorem split_var (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) (hD : 0 < D)
    (hz : Good X τ E z K) :
    ‖splitAnn (L := L) X τ D E β g z‖ ^ 2 - ‖splitCre (L := L) X τ D E β g z‖ ^ 2 =
      boxVar L X τ D E β g z := by
  have hs := split_summable (L := L) (g := g) hE hL hβ hD hz
  have hort := orthonormal_ne_zero (L := L) hE hL hβ
  rw [splitAnn, splitCre, norm_sq_tsum_orth hort hs.1, norm_sq_tsum_orth hort hs.2,
    ← hs.1.tsum_sub hs.2, boxVar, ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  have h0 : √(‖z‖ ^ 2 / (D * E ^ 3)) ^ 2 = ‖z‖ ^ 2 / (D * E ^ 3) :=
    Real.sq_sqrt (scale_nonneg hD E z)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_phase, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, mul_pow, mul_pow, sq_abs, sq_abs,
    splitWeight_bog hD hz q.2, splitWeight_eq hD hz q.2]
  set ρ := τ q / quasiEnergy (τ q) (potTerm X E z q)
  linear_combination (‖⟪mode (L := L) E β q, testOrbital g⟫_ℂ‖ ^ 2 * ρ) * h0

/-- The variance is nonnegative and bounded by the square norm of the test. -/
theorem boxVar_bounds (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) (hD : 0 < D)
    (hz : Good X τ E z K) {M : ℝ}
    (hM : ∀ q ≠ 0, ‖z‖ ^ 2 / (D * E ^ 3) * (τ q / quasiEnergy (τ q) (potTerm X E z q)) ≤ M) :
    0 ≤ boxVar L X τ D E β g z ∧
      boxVar L X τ D E β g z ≤ M * ‖testOrbital (L := L) g‖ ^ 2 := by
  have h0 := scale_nonneg hD E z
  have hρ : ∀ q : {q : Fin 3 → ℕ // q ≠ 0}, 0 < τ q / quasiEnergy (τ q) (potTerm X E z q) :=
    fun q => ratio_pos (hz q q.2).1 (hz q q.2).2.1
  have hM0 : 0 ≤ M := by
    have h1 : (fun _ => 1 : Fin 3 → ℕ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    exact (mul_nonneg h0 (hρ ⟨_, h1⟩).le).trans (hM _ h1)
  have hort := orthonormal_ne_zero (L := L) hE hL hβ
  have hs := hort.inner_products_summable (testOrbital (L := L) g)
  refine ⟨mul_nonneg h0 (tsum_nonneg fun q => mul_nonneg (sq_nonneg _) (hρ q).le), ?_⟩
  rw [boxVar, ← tsum_mul_left]
  have h2 : ∀ q : {q : Fin 3 → ℕ // q ≠ 0}, ‖z‖ ^ 2 / (D * E ^ 3) *
      (‖⟪mode (L := L) E β q, testOrbital g⟫_ℂ‖ ^ 2 *
        (τ q / quasiEnergy (τ q) (potTerm X E z q))) ≤
      M * ‖⟪mode (L := L) E β q, testOrbital g⟫_ℂ‖ ^ 2 := fun q => by
    rw [mul_left_comm, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM q q.2) (sq_nonneg _)
  have h3 := hs.mul_left M
  refine (Summable.tsum_le_tsum h2 (Summable.of_nonneg_of_le (fun q => mul_nonneg h0
    (mul_nonneg (sq_nonneg _) (hρ q).le)) h2 h3) h3).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hort.tsum_inner_products_le _) hM0

/-! ### The mode expansion of `c_z` -/

/-- The contribution of one mode to `c_z Ψ`, without the coefficient of the test. -/
def term (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ)
    (Ψ : ℂ → Family L) (q : Fin 3 → ℕ) (m : ℕ) (z : ℂ) : H (L := L) m :=
  ((√(‖z‖ ^ 2 / (D * E ^ 3) * (τ q / quasiEnergy (τ q) (potTerm X E z q))) : ℂ) *
    conj (phase z)) • quasiAnn (mode E β q) (τ q) (potTerm X E z q) z (Ψ z) m

theorem quasiAnn_apply (u : Lp ℂ 2 (volume : Measure (Torus L))) (σ t : ℝ) (z : ℂ)
    (Ψ : Family L) (m : ℕ) :
    quasiAnn u σ t z Ψ m = ((√(1 - bogCoeff σ t ^ 2))⁻¹ : ℂ) •
      (annF u Ψ m + (phase z ^ 2 * (bogCoeff σ t : ℂ)) • creF u Ψ m) := rfl

theorem one_term (Ψ : ℂ → Family L) (q : Fin 3 → ℕ) (m : ℕ) (z : ℂ) (κ : ℝ) :
    annF (((splitWeight X τ D E z q : ℂ) * phase z * (κ : ℂ)) • mode E β q) (Ψ z) m +
      creF ((((splitWeight X τ D E z q * bogCoeff (τ q) (potTerm X E z q) : ℝ) : ℂ) * phase z *
        (κ : ℂ)) • mode E β q) (Ψ z) m = (κ : ℂ) • term X τ D E β Ψ q m z := by
  have h1 := conj_phase_mul z
  rw [annF_smul_orb, creF_smul_orb, term, quasiAnn_apply, smul_smul, smul_smul, smul_add,
    smul_smul, splitWeight]
  congr 2
  · simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · push_cast
    linear_combination (-(κ : ℂ) *
      (√(‖z‖ ^ 2 / (D * E ^ 3) * (τ q / quasiEnergy (τ q) (potTerm X E z q))) : ℂ) *
      (√(1 - bogCoeff (τ q) (potTerm X E z q) ^ 2) : ℂ)⁻¹ *
      (bogCoeff (τ q) (potTerm X E z q) : ℂ) * phase z) * h1

/-- **The operator `c_z` as a sum over the modes.** -/
theorem boxAnn_hasSum (hE : 0 < E) (hL : L = E * k) (hβ : ∀ b, β b < k) (hD : 0 < D)
    (hz : Good X τ E z K) (Ψ : ℂ → Family L) {κ : (Fin 3 → ℕ) → ℝ}
    (hκ : ∀ q, ⟪mode (L := L) E β q, testOrbital g⟫_ℂ = (κ q : ℂ)) (m : ℕ) :
    HasSum (fun q : {q : Fin 3 → ℕ // q ≠ 0} => (κ q : ℂ) • term X τ D E β Ψ q m z)
      (boxAnn X τ D E β g z (Ψ z) m) := by
  have h1 := (hasSum_annF (splitAnn_hasSum (g := g) hE hL hβ hD hz) (Ψ z) m).add
    (hasSum_creF (splitCre_hasSum (g := g) hE hL hβ hD hz) (Ψ z) m)
  convert h1 using 1
  · funext q
    rw [hκ, one_term]
  · rfl

/-- The square norm of the contribution of one mode. -/
theorem tsum_term (hD : 0 < D) (hz : Good X τ E z K) (Ψ : ℂ → Family L) {q : Fin 3 → ℕ}
    (hq : q ≠ 0) :
    ∑' m, ‖term X τ D E β Ψ q m z‖ₑ ^ 2 =
      ENNReal.ofReal (‖z‖ ^ 2 / (D * E ^ 3) * (τ q / quasiEnergy (τ q) (potTerm X E z q))) *
        normSqF (quasiAnn (mode E β q) (τ q) (potTerm X E z q) z (Ψ z)) := by
  have h0 : 0 ≤ ‖z‖ ^ 2 / (D * E ^ 3) * (τ q / quasiEnergy (τ q) (potTerm X E z q)) :=
    mul_nonneg (scale_nonneg hD E z) (ratio_pos (hz q hq).1 (hz q hq).2.1).le
  rw [normSqF, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [term, enorm_smul, mul_pow, enorm_sq_eq_ofReal]
  congr 2
  rw [norm_mul, RCLike.norm_conj, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt h0]

/-! ### Measurability in the coherent coordinate -/

theorem continuous_coherent (u : Lp ℂ 2 (volume : Measure (Torus L))) {N : ℕ} (P : H (L := L) N)
    (m : ℕ) : Continuous fun z => coherent u z P m := by
  refine Continuous.smul (Complex.continuous_ofReal.comp (by fun_prop)) ?_
  refine continuous_finsetSum _ fun j _ => ?_
  have h : Continuous fun z : ℂ => conj z ^ j / (j.factorial : ℂ) :=
    (Complex.continuous_conj.pow j).div_const _
  exact h.smul continuous_const

theorem continuous_creF (u : Lp ℂ 2 (volume : Measure (Torus L))) {Ψ : ℂ → Family L}
    (hΨ : ∀ m, Continuous fun z => Ψ z m) (m : ℕ) : Continuous fun z => creF u (Ψ z) m := by
  cases m with
  | zero => exact continuous_const (y := (0 : H (L := L) 0))
  | succ m => exact (cre volume u m).continuous.comp (hΨ m)

theorem stronglyMeasurable_term (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (D : ℝ) (E : ℕ)
    (β : Fin 3 → ℕ) {Ψ : ℂ → Family L} (hΨ : ∀ m, Continuous fun z => Ψ z m) (q : Fin 3 → ℕ)
    (m : ℕ) : StronglyMeasurable (term X τ D E β Ψ q m) := by
  have ht : Measurable fun z => potTerm X E z q := by
    unfold potTerm
    fun_prop
  have hd : Measurable fun z => quasiEnergy (τ q) (potTerm X E z q) := by
    unfold quasiEnergy
    fun_prop
  have hb : Measurable fun z => bogCoeff (τ q) (potTerm X E z q) := by
    unfold bogCoeff
    exact ((measurable_const.add ht).sub hd).div ht
  have h1 : Measurable fun z : ℂ =>
      ((√(‖z‖ ^ 2 / (D * E ^ 3) * (τ q / quasiEnergy (τ q) (potTerm X E z q))) : ℝ) : ℂ) *
        conj (phase z) := by
    refine Measurable.mul (Complex.measurable_ofReal.comp (Measurable.sqrt ?_))
      (Complex.continuous_conj.measurable.comp measurable_phase)
    exact ((measurable_norm.pow_const 2).div_const _).mul (measurable_const.div hd)
  have h2 : Measurable fun z : ℂ =>
      (((√(1 - bogCoeff (τ q) (potTerm X E z q) ^ 2) : ℝ) : ℂ))⁻¹ :=
    (Complex.measurable_ofReal.comp (measurable_const.sub (hb.pow_const 2)).sqrt).inv
  have h3 : Measurable fun z : ℂ =>
      phase z ^ 2 * ((bogCoeff (τ q) (potTerm X E z q) : ℝ) : ℂ) :=
    (measurable_phase.pow_const 2).mul (Complex.measurable_ofReal.comp hb)
  have h4 : Continuous fun z => annF (mode (L := L) E β q) (Ψ z) m :=
    (ann volume (mode (L := L) E β q) m).continuous.comp (hΨ (m + 1))
  have h5 := continuous_creF (mode (L := L) E β q) hΨ m
  exact h1.stronglyMeasurable.smul (h2.stronglyMeasurable.smul
    (h4.stronglyMeasurable.add (h3.stronglyMeasurable.smul h5.stronglyMeasurable)))

end LandauDrag.Annih
