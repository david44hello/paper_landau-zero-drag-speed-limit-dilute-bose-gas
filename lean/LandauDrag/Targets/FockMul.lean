-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.StaticFock

@[expose] public section

/-!
# Multiplication operators on Fock space

Functions of the momenta act sector by sector. Functions of the free Hamiltonian, the free
evolution and translations are of this kind. The derivative of an exponential vector in the
direction of a one-particle vector.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.StrongProof

open StaticProof

/-- A family of multipliers. -/
abbrev Multiplier : Type := ∀ m : ℕ, (Fin m → Mom) → ℂ

/-- Multiplication sector by sector. -/
def mulFam (β : Multiplier) (Ψ : FockFamily) : FockFamily := fun m => toL2 _ fun k => β m k * Ψ m k

/-- Measurable multipliers with the bound `C`. -/
structure IsMul (β : Multiplier) (C : ℝ) : Prop where
  meas : ∀ m, Measurable (β m)
  bound : ∀ m k, ‖β m k‖ ≤ C

variable {β β' : Multiplier} {C C' : ℝ}

theorem IsMul.nonneg (h : IsMul β C) : 0 ≤ C := (norm_nonneg _).trans (h.bound 0 Fin.elim0)

theorem IsMul.memLp (h : IsMul β C) {m : ℕ} (F : HN dbar m) :
    MemLp (fun k => β m k * F k) 2 (Measure.pi fun _ : Fin m => dbar) :=
  memLp_mul_bounded (h.meas m) (h.bound m) F

theorem IsMul.coe (h : IsMul β C) (Ψ : FockFamily) (m : ℕ) :
    (mulFam β Ψ m : (Fin m → Mom) → ℂ) =ᵐ[Measure.pi fun _ : Fin m => dbar]
      fun k => β m k * Ψ m k := FreeTensor.toL2_coe (h.memLp (Ψ m))

theorem IsMul.norm_le (h : IsMul β C) (Ψ : FockFamily) (m : ℕ) : ‖mulFam β Ψ m‖ ≤ C * ‖Ψ m‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h.coe Ψ m] with k hk
  rw [hk, norm_mul]
  exact mul_le_mul_of_nonneg_right (h.bound m k) (norm_nonneg _)

theorem IsMul.add (h : IsMul β C) (Φ Ψ : FockFamily) :
    mulFam β (Φ + Ψ) = mulFam β Φ + mulFam β Ψ := by
  funext m
  ext1
  filter_upwards [h.coe (Φ + Ψ) m, h.coe Φ m, h.coe Ψ m, Lp.coeFn_add (Φ m) (Ψ m),
    Lp.coeFn_add (mulFam β Φ m) (mulFam β Ψ m)] with k h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, Pi.add_apply, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]

theorem IsMul.smul (h : IsMul β C) (r : ℂ) (Ψ : FockFamily) :
    mulFam β (r • Ψ) = r • mulFam β Ψ := by
  funext m
  ext1
  filter_upwards [h.coe (r • Ψ) m, h.coe Ψ m, Lp.coeFn_smul r (Ψ m),
    Lp.coeFn_smul r (mulFam β Ψ m)] with k h1 h2 h3 h4
  rw [h1, Pi.smul_apply, Pi.smul_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

theorem IsMul.memℓp (h : IsMul β C) (g : FockSpace) : Memℓp (mulFam β (g : FockFamily)) 2 := by
  refine (memℓp_iff _).2 (Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    (((memℓp_iff _).1 (lp.memℓp g)).mul_left (C ^ 2)))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_le _ m) 2

/-- The bounded operator of a multiplier. -/
def mulOp (h : IsMul β C) : FockSpace →L[ℂ] FockSpace :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨mulFam β g, h.memℓp g⟩
      map_add' := fun g g' => lp.ext (h.add g g')
      map_smul' := fun r g => lp.ext (h.smul r g) } C fun g => by
    refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (mul_nonneg h.nonneg (norm_nonneg _))
      fun s => ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    have h1 := lp.hasSum_norm (p := 2) (by norm_num) g
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h1
    calc ∑ m ∈ s, ‖mulFam β g m‖ ^ 2 ≤ ∑ m ∈ s, C ^ 2 * ‖g m‖ ^ 2 := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_le _ m) 2
      _ = C ^ 2 * ∑ m ∈ s, ‖g m‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ C ^ 2 * ‖g‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
          rw [← h1.tsum_eq]
          exact h1.summable.sum_le_tsum s fun m _ => by positivity
      _ = (C * ‖g‖) ^ 2 := by ring

theorem mulOp_coe (h : IsMul β C) (g : FockSpace) : (mulOp h g : FockFamily) = mulFam β g := rfl

theorem norm_mulOp_le (h : IsMul β C) (g : FockSpace) : ‖mulOp h g‖ ≤ C * ‖g‖ :=
  (mulOp h).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ h.nonneg _) g

/-- Multiplication by a conjugate multiplier is the adjoint. -/
theorem inner_mulOp (h : IsMul β C) (h' : IsMul β' C') (hc : ∀ m k, β' m k = conj (β m k))
    (x y : FockSpace) : ⟪mulOp h x, y⟫_ℂ = ⟪x, mulOp h' y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun m => ?_
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coe x m, h'.coe y m] with k h1 h2
  rw [mulOp_coe, mulOp_coe, h1, h2, hc, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  ring

theorem mulFam_mulFam (h : IsMul β C) (h' : IsMul β' C') (Ψ : FockFamily) :
    mulFam β (mulFam β' Ψ) = mulFam (fun m k => β m k * β' m k) Ψ := by
  funext m
  refine (FreeTensor.toL2_eq (F := mulFam β (mulFam β' Ψ) m) ?_).symm
  filter_upwards [h.coe (mulFam β' Ψ) m, h'.coe Ψ m] with k h1 h2
  rw [h1, h2, mul_assoc]

theorem isBosonic_mulFam (h : IsMul β C) {Ψ : FockFamily} {m : ℕ}
    (hs : ∀ (σ : Equiv.Perm (Fin m)) k, β m (fun i => k (σ i)) = β m k)
    (hΨ : IsBosonic dbar (Ψ m)) : IsBosonic dbar (mulFam β Ψ m) := fun σ => by
  ext1
  have h0 := hΨ σ
  have h1 := relabel_coe dbar m σ (Ψ m)
  rw [h0] at h1
  filter_upwards [relabel_coe dbar m σ (mulFam β Ψ m), h.coe Ψ m, h1,
    (measurePreserving_relabel dbar m σ).quasiMeasurePreserving.ae (h.coe Ψ m)] with k a1 a2 a3 a4
  rw [a1, a4, a2, a3, hs]

/-! ### Total energy and total momentum -/

/-- The total energy of `m` momenta. -/
def total {m : ℕ} (k : Fin m → Mom) : ℝ := ∑ j, disp (k j)

theorem total_nonneg {m : ℕ} (k : Fin m → Mom) : 0 ≤ total k :=
  Finset.sum_nonneg fun _ _ => FreeFourier.disp_nonneg _

theorem measurable_total (m : ℕ) : Measurable (total : (Fin m → Mom) → ℝ) :=
  Finset.measurable_fun_sum _ fun j _ =>
    FreeFourier.continuous_disp.measurable.comp (measurable_pi_apply j)

theorem total_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : Fin m → Mom) :
    total (fun i => k (σ i)) = total k := Equiv.sum_comp σ fun i => disp (k i)

/-- The multiplier of the function `b(H_G)`. -/
def funcMul (b : ℝ → ℂ) : Multiplier := fun _ k => b (total k)

theorem freeFunc_eq (b : ℝ → ℂ) (Ψ : FockFamily) : freeFunc b Ψ = mulFam (funcMul b) Ψ := rfl

theorem isMul_func {b : ℝ → ℂ} (hb : ContinuousOn b (Set.Ici 0)) (hC : ∀ e ≥ 0, ‖b e‖ ≤ C) :
    IsMul (funcMul b) C where
  meas m := by
    have h1 : Continuous fun e : ℝ => b (max e 0) :=
      hb.comp_continuous (by fun_prop) fun e => Set.mem_Ici.2 (le_max_right _ _)
    have h2 : funcMul b m = (fun e : ℝ => b (max e 0)) ∘ total := by
      funext k
      change b (total k) = b (max (total k) 0)
      rw [max_eq_left (total_nonneg k)]
    rw [h2]
    exact h1.measurable.comp (measurable_total m)
  bound m k := hC _ (total_nonneg k)

/-- The multiplier of a translation. -/
def shiftMul (y : Fin 3 → ℝ) : Multiplier :=
  fun _ k => Complex.exp ((∑ b, y b * ∑ j, k j b : ℝ) * Complex.I)

theorem freeTranslate_eq (y : Fin 3 → ℝ) (Ψ : FockFamily) :
    freeTranslate y Ψ = mulFam (shiftMul y) Ψ := rfl

theorem isMul_shift (y : Fin 3 → ℝ) : IsMul (shiftMul y) 1 where
  meas m := by unfold shiftMul; fun_prop
  bound m k := (Complex.norm_exp_ofReal_mul_I _).le

/-- A multiplier that is a product of phases acts on coherent states through the amplitude. -/
theorem mulFam_coherent (h : IsMul β C) {θ : Mom → ℂ} (hθ : ∀ k, ‖θ k‖ = 1)
    (hβ : ∀ m k, β m k = ∏ j, θ (k j)) {z w : Lp ℂ 2 dbar}
    (hw : (w : Mom → ℂ) =ᵐ[dbar] fun k => θ k * z k) :
    mulFam β (coherentState z) = coherentState w := by
  have hn : ‖w‖ = ‖z‖ := by
    refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_) <;>
    · filter_upwards [hw] with k hk
      rw [hk, norm_mul, hθ, one_mul]
  funext m
  refine FreeTensor.toL2_eq ?_
  have h1 : ∀ w : Lp ℂ 2 dbar, (coherentState w m : (Fin m → Mom) → ℂ)
      =ᵐ[Measure.pi fun _ : Fin m => dbar] fun k =>
        ((Real.exp (-‖w‖ ^ 2 / 2) / √(m.factorial) : ℝ) : ℂ) * ∏ j, w (k j) := fun w => by
    rw [coherentState, FreeTensor.toL2_prod]
    filter_upwards [Lp.coeFn_smul ((Real.exp (-‖w‖ ^ 2 / 2) / √(m.factorial) : ℝ) : ℂ)
      (FreeTensor.pow dbar w m), FreeTensor.pow_coe dbar w m] with k h2 h3
    rw [h2, Pi.smul_apply, h3, smul_eq_mul]
  have h2 : ∀ᵐ k ∂(Measure.pi fun _ : Fin m => dbar), ∀ j : Fin m, w (k j) = θ (k j) * z (k j) :=
    ae_all_iff.2 fun j => (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => dbar) j).ae hw
  filter_upwards [h1 w, h1 z, h2] with k h3 h4 h5
  rw [h3, h4, hn, Finset.prod_congr rfl fun j _ => h5 j, Finset.prod_mul_distrib, hβ]
  ring

/-! ### Derivatives of exponential vectors -/

/-- The vector `a*(y) |z⟩`. -/
def dfam (z y : Lp ℂ 2 dbar) : FockFamily :=
  fun m => ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) • FreeTensor.dexpo dbar z y m

theorem dfam_succ (z y : Lp ℂ 2 dbar) (m : ℕ) :
    dfam z y (m + 1) = cre dbar y m (coherentState z m) := by
  rw [FreeCoherent.coherentState_apply, map_smul]
  rfl

theorem dfam_zero (z y : Lp ℂ 2 dbar) : dfam z y 0 = 0 := smul_zero _

theorem isBosonic_coherent (z : Lp ℂ 2 dbar) (m : ℕ) : IsBosonic dbar (coherentState z m) := by
  rw [coherentState, FreeTensor.toL2_prod]
  exact isBosonic_smul dbar _ (FreeTensor.isBosonic_pow dbar z m)

theorem isBosonic_dfam (z y : Lp ℂ 2 dbar) (m : ℕ) : IsBosonic dbar (dfam z y m) := by
  cases m with
  | zero => rw [dfam_zero]; exact fun σ => map_zero _
  | succ m => rw [dfam_succ]; exact isBosonic_cre dbar y m _

theorem ann_coherent (y z : Lp ℂ 2 dbar) (m : ℕ) :
    ann dbar y m (coherentState z (m + 1)) = ⟪y, z⟫_ℂ • coherentState z m := by
  rw [FreeCoherent.coherentState_apply, map_smul, FreeTensor.ann_expo, smul_comm,
    ← FreeCoherent.coherentState_apply]

theorem inner_dfam_succ (z y : Lp ℂ 2 dbar) (m : ℕ) :
    ⟪dfam z y (m + 1), dfam z y (m + 1)⟫_ℂ =
      ⟪y, z⟫_ℂ * ⟪coherentState z m, dfam z y m⟫_ℂ + ⟪y, y⟫_ℂ * ⟪coherentState z m, coherentState z m⟫_ℂ := by
  rw [dfam_succ]
  conv_lhs => rw [cre]
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪coherentState z m, ann dbar y m (cre dbar y m (coherentState z m))⟫_ℂ = _
  cases m with
  | zero => rw [ann_cre_zero, inner_smul_right, dfam_zero, inner_zero_right, mul_zero, zero_add]
  | succ m =>
    rw [ann_cre dbar y y m (isBosonic_coherent z (m + 1)), inner_add_right, inner_smul_right,
      ann_coherent, map_smul, inner_smul_right, dfam_succ]

theorem inner_coherent_dfam (z w y : Lp ℂ 2 dbar) (m : ℕ) :
    ⟪coherentState w (m + 1), dfam z y (m + 1)⟫_ℂ =
      ⟪w, y⟫_ℂ * ⟪coherentState w m, coherentState z m⟫_ℂ := by
  rw [dfam_succ, cre, ContinuousLinearMap.adjoint_inner_right, ann_coherent, inner_smul_left,
    inner_conj_symm]

theorem summable_dfam (z y : Lp ℂ 2 dbar) : Summable fun m => ‖dfam z y m‖ ^ 2 := by
  rw [← summable_nat_add_iff 1]
  have h1 := summable_coherentState z
  have h2 : ∀ m, ‖dfam z y (m + 1)‖ ^ 2 ≤
      ‖y‖ ^ 2 * ‖z‖ ^ 2 * (if m = 0 then 0 else ‖coherentState z (m - 1)‖ ^ 2) +
        ‖y‖ ^ 2 * ‖coherentState z m‖ ^ 2 := fun m => by
    have h3 := congrArg Complex.re (inner_dfam_succ z y m)
    rw [← ofReal_norm_sq, Complex.ofReal_re, ← ofReal_norm_sq y, ← ofReal_norm_sq (coherentState z m),
      Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h3
    rw [h3]
    refine add_le_add ?_ le_rfl
    cases m with
    | zero => rw [dfam_zero, inner_zero_right, mul_zero]; simp
    | succ m =>
      rw [inner_coherent_dfam, ← ofReal_norm_sq (coherentState z m), ← mul_assoc,
        Complex.re_mul_ofReal, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      calc ‖⟪y, z⟫_ℂ‖ * ‖⟪z, y⟫_ℂ‖ ≤ (‖y‖ * ‖z‖) * (‖z‖ * ‖y‖) :=
            mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  refine Summable.of_nonneg_of_le (fun m => by positivity) h2 ((Summable.mul_left _ ?_).add
    (h1.mul_left _))
  rw [← summable_nat_add_iff 1]
  simpa using h1

/-- The vector `a*(y) |z⟩` of the Hilbert space. -/
def dvec (z y : Lp ℂ 2 dbar) : FockSpace := ⟨dfam z y, (memℓp_iff _).2 (summable_dfam z y)⟩

theorem inner_fvec_dvec (w z y : Lp ℂ 2 dbar) :
    ⟪fvec w, dvec z y⟫_ℂ = ⟪w, y⟫_ℂ * ⟪fvec w, fvec z⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
  have hs := lp.summable_inner (𝕜 := ℂ) (fvec w) (dvec z y)
  rw [hs.tsum_eq_zero_add]
  change ⟪coherentState w 0, dfam z y 0⟫_ℂ + ∑' m, ⟪coherentState w (m + 1), dfam z y (m + 1)⟫_ℂ = _
  rw [dfam_zero, inner_zero_right, zero_add]
  exact tsum_congr fun m => inner_coherent_dfam z w y m

theorem inner_dvec_self (z y : Lp ℂ 2 dbar) :
    ⟪dvec z y, dvec z y⟫_ℂ = ⟪y, z⟫_ℂ * ⟪z, y⟫_ℂ + ⟪y, y⟫_ℂ := by
  have h1 : ⟪fvec z, dvec z y⟫_ℂ = ⟪z, y⟫_ℂ := by
    rw [inner_fvec_dvec, ← ofReal_norm_sq, norm_fvec, Complex.ofReal_one, mul_one]
  have h2 : ⟪fvec z, fvec z⟫_ℂ = 1 := by rw [← ofReal_norm_sq, norm_fvec, Complex.ofReal_one]
  have hs := lp.summable_inner (𝕜 := ℂ) (dvec z y) (dvec z y)
  rw [lp.inner_eq_tsum, hs.tsum_eq_zero_add]
  change ⟪dfam z y 0, dfam z y 0⟫_ℂ + ∑' m, ⟪dfam z y (m + 1), dfam z y (m + 1)⟫_ℂ = _
  rw [dfam_zero, inner_zero_right, zero_add]
  simp_rw [inner_dfam_succ]
  have s1 : Summable fun m => ⟪coherentState z m, dfam z y m⟫_ℂ :=
    lp.summable_inner (𝕜 := ℂ) (fvec z) (dvec z y)
  have s2 : Summable fun m => ⟪coherentState z m, coherentState z m⟫_ℂ :=
    lp.summable_inner (𝕜 := ℂ) (fvec z) (fvec z)
  rw [Summable.tsum_add (s1.mul_left _) (s2.mul_left _), tsum_mul_left, tsum_mul_left]
  have e1 := lp.inner_eq_tsum (𝕜 := ℂ) (fvec z) (dvec z y)
  have e2 := lp.inner_eq_tsum (𝕜 := ℂ) (fvec z) (fvec z)
  rw [h1] at e1
  rw [h2] at e2
  change _ * ∑' m, ⟪(fvec z : FockFamily) m, (dvec z y : FockFamily) m⟫_ℂ +
    _ * ∑' m, ⟪(fvec z : FockFamily) m, (fvec z : FockFamily) m⟫_ℂ = _
  rw [← e1, ← e2, mul_one]

/-! ### The free Hamiltonian on exponential vectors -/

theorem dpow_coe {z y : Lp ℂ 2 dbar} (hy : (y : Mom → ℂ) =ᵐ[dbar] fun k => (disp k : ℂ) * z k)
    (m : ℕ) : (FreeTensor.dpow dbar z y m : (Fin m → Mom) → ℂ)
      =ᵐ[Measure.pi fun _ : Fin m => dbar] fun k => (total k : ℂ) * ∏ j, z (k j) := by
  induction m with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (Measure.pi fun _ : Fin 0 => dbar)] with k hk
    rw [FreeTensor.dpow, hk]
    simp [total]
  | succ m ih =>
    have hq := tail_quasi dbar m
    filter_upwards [Lp.coeFn_add (tensorWith dbar m z (FreeTensor.dpow dbar z y m))
        (tensorWith dbar m y (FreeTensor.pow dbar z m)),
      tensorWith_coe dbar m z (FreeTensor.dpow dbar z y m),
      tensorWith_coe dbar m y (FreeTensor.pow dbar z m), hq.ae ih,
      hq.ae (FreeTensor.pow_coe dbar z m), (FreeTensor.head_quasi dbar m).ae hy]
      with k h1 h2 h3 h4 h5 h6
    rw [FreeTensor.dpow, h1, Pi.add_apply, h2, h3, h4, h5, h6, Fin.prod_univ_succ, total, total,
      Fin.sum_univ_succ]
    simp only [Fin.tail]
    push_cast
    ring

theorem affine_coherent_coe {z y : Lp ℂ 2 dbar}
    (hy : (y : Mom → ℂ) =ᵐ[dbar] fun k => (disp k : ℂ) * z k) (r : ℂ) (m : ℕ) :
    ((r • fvec z + dvec z y : FockSpace) m : (Fin m → Mom) → ℂ) =ᵐ[Measure.pi fun _ : Fin m => dbar]
      fun k => (r + (total k : ℂ)) * coherentState z m k := by
  rw [lp.coeFn_add, lp.coeFn_smul]
  change ((r • coherentState z m + dfam z y m : HN dbar m) : (Fin m → Mom) → ℂ) =ᵐ[_] _
  set A : ℂ := ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * (((√(m.factorial))⁻¹ : ℝ) : ℂ) with hA
  have e1 : coherentState z m = A • FreeTensor.pow dbar z m := by
    rw [FreeCoherent.coherentState_apply, FreeTensor.expo, smul_smul]
  have e2 : dfam z y m = A • FreeTensor.dpow dbar z y m := by
    rw [dfam, FreeTensor.dexpo_eq, smul_smul]
  rw [e1, e2]
  filter_upwards [Lp.coeFn_add (r • A • FreeTensor.pow dbar z m) (A • FreeTensor.dpow dbar z y m),
    Lp.coeFn_smul r (A • FreeTensor.pow dbar z m), Lp.coeFn_smul A (FreeTensor.dpow dbar z y m),
    Lp.coeFn_smul A (FreeTensor.pow dbar z m), dpow_coe hy m, FreeTensor.pow_coe dbar z m]
    with k h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, Pi.smul_apply, Pi.smul_apply, h5, h6]
  simp only [smul_eq_mul]
  ring

/-- `(r + H_G) |z⟩ = r |z⟩ + a*(E z) |z⟩`. -/
theorem affine_coherent {z y : Lp ℂ 2 dbar}
    (hy : (y : Mom → ℂ) =ᵐ[dbar] fun k => (disp k : ℂ) * z k) (r : ℂ) :
    freeFunc (fun e => r + e) (coherentState z) = ((r • fvec z + dvec z y : FockSpace) : FockFamily) :=
  funext fun m => FreeTensor.toL2_eq (affine_coherent_coe hy r m)

end LandauDrag.StrongProof
