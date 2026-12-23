-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.StrongFunc

@[expose] public section

/-!
# The free field on the domain of the free Hamiltonian

For a bosonic vector `g` the field `X_G(u)` maps `(1 + H_G)⁻¹ g` into Fock space, with a norm at
most a constant times the norm of `g`, when `u` divided by the root of the energy is square
integrable. On exponential vectors the field is explicit, and it is symmetric against them.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DrivenProof

open StaticProof CurrentProof StrongProof

/-! ### One sector -/

/-- The multiplier `√E(k_j) / (1 + ∑ E(k_i))`. -/
def rootMul {m : ℕ} (j : Fin m) (k : Fin m → Mom) : ℂ :=
  ((√(disp (k j)) * (1 + total k)⁻¹ : ℝ) : ℂ)

theorem measurable_disp : Measurable disp := FreeFourier.continuous_disp.measurable

theorem measurable_rootMul {m : ℕ} (j : Fin m) : Measurable (rootMul j) := by
  refine Complex.measurable_ofReal.comp ?_
  exact ((measurable_disp.comp (measurable_pi_apply j)).sqrt).mul
    ((measurable_const.add (measurable_total m)).inv)

theorem disp_le_total {m : ℕ} (k : Fin m → Mom) (j : Fin m) : disp (k j) ≤ total k :=
  Finset.single_le_sum (f := fun j => disp (k j)) (fun _ _ => FreeFourier.disp_nonneg _)
    (Finset.mem_univ j)

theorem sum_sq_rootMul {m : ℕ} (k : Fin m → Mom) : ∑ j, ‖rootMul j k‖ ^ 2 ≤ 1 := by
  have h0 := total_nonneg k
  have h1 : ∀ j, ‖rootMul j k‖ ^ 2 = disp (k j) * ((1 + total k)⁻¹) ^ 2 := fun j => by
    rw [rootMul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (FreeFourier.disp_nonneg _)]
  simp_rw [h1]
  rw [← Finset.sum_mul]
  change total k * _ ≤ 1
  rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
  nlinarith

theorem norm_rootMul_le {m : ℕ} (j : Fin m) (k : Fin m → Mom) : ‖rootMul j k‖ ≤ 1 := by
  have h1 : ‖rootMul j k‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => ‖rootMul j k‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (sum_sq_rootMul k)
  nlinarith [norm_nonneg (rootMul j k)]

/-- The vector `√E(k_j) (1 + H_G)⁻¹ G`. -/
def rootVec {m : ℕ} (j : Fin m) (G : HN dbar m) : HN dbar m := toL2 _ fun k => rootMul j k * G k

theorem rootVec_coe {m : ℕ} (j : Fin m) (G : HN dbar m) :
    (rootVec j G : (Fin m → Mom) → ℂ) =ᵐ[Measure.pi fun _ : Fin m => dbar]
      fun k => rootMul j k * G k :=
  toL2_coe (memLp_mul_bounded (measurable_rootMul j) (norm_rootMul_le j) G)

theorem norm_sq_integral {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (F : Lp ℂ 2 ν) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂ν := by
  have h := congrArg Complex.re (ofReal_norm_sq F)
  rw [Complex.ofReal_re, L2.inner_def] at h
  rw [h, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change RCLike.re ⟪F x, F x⟫_ℂ = ‖F x‖ ^ 2
  rw [RCLike.re_eq_complex_re, ← ofReal_norm_sq, Complex.ofReal_re]

theorem integrable_norm_sq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (F : Lp ℂ 2 ν) :
    Integrable (fun x => ‖F x‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)

theorem sum_rootVec {m : ℕ} (G : HN dbar m) : ∑ j, ‖rootVec j G‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  simp_rw [norm_sq_integral]
  rw [← integral_finsetSum _ fun j _ => integrable_norm_sq (rootVec j G)]
  refine integral_mono_ae (integrable_finsetSum _ fun j _ => integrable_norm_sq (rootVec j G))
    (integrable_norm_sq G) ?_
  have h : ∀ᵐ k ∂(Measure.pi fun _ : Fin m => dbar), ∀ j, rootVec j G k = rootMul j k * G k :=
    ae_all_iff.2 fun j => rootVec_coe j G
  filter_upwards [h] with k hk
  calc ∑ j, ‖rootVec j G k‖ ^ 2 = (∑ j, ‖rootMul j k‖ ^ 2) * ‖G k‖ ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [hk j, norm_mul, mul_pow]
    _ ≤ 1 * ‖G k‖ ^ 2 := mul_le_mul_of_nonneg_right (sum_sq_rootMul k) (sq_nonneg _)
    _ = _ := one_mul _

theorem rootVec_perm {m : ℕ} {G : HN dbar m} (hG : IsBosonic dbar G) (σ : Equiv.Perm (Fin m))
    (j : Fin m) : relabel dbar m σ (rootVec j G) = rootVec (σ j) G := by
  ext1
  have h1 := relabel_coe dbar m σ (rootVec j G)
  have h2 := (measurePreserving_relabel dbar m σ).quasiMeasurePreserving.ae (rootVec_coe j G)
  have h3 := relabel_coe dbar m σ G
  rw [hG σ] at h3
  filter_upwards [h1, h2, h3, rootVec_coe (σ j) G] with k a1 a2 a3 a4
  rw [a1, a2, a4, a3, rootMul, rootMul, total_perm]

/-- One coordinate carries at most its share. -/
theorem rootVec_zero_le {m : ℕ} {G : HN dbar (m + 1)} (hG : IsBosonic dbar G) :
    (m + 1) * ‖rootVec 0 G‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  have h1 : ∀ j : Fin (m + 1), ‖rootVec j G‖ = ‖rootVec 0 G‖ := fun j => by
    have h := rootVec_perm hG (Equiv.swap 0 j) 0
    rw [Equiv.swap_apply_left] at h
    rw [← h, norm_relabel]
  have h2 := sum_rootVec G
  simp_rw [h1] at h2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  exact h2

/-- `u = √E v`: the orbital `u` divided by the root of the energy. -/
def IsRoot (u v : Lp ℂ 2 dbar) : Prop := (u : Mom → ℂ) =ᵐ[dbar] fun k => (√(disp k) : ℂ) * v k

/-- The resolvent in one sector. -/
def resVec {m : ℕ} (G : HN dbar m) : HN dbar m := toL2 _ fun k => funcMul (resFun 1) m k * G k

theorem resVec_coe {m : ℕ} (G : HN dbar m) :
    (resVec G : (Fin m → Mom) → ℂ) =ᵐ[Measure.pi fun _ : Fin m => dbar]
      fun k => funcMul (resFun 1) m k * G k :=
  toL2_coe ((isMul_res one_pos).memLp G)

theorem fop_res_apply (g : FockSpace) (m : ℕ) : fop (resFun 1) g m = resVec (g m) := by
  rw [fop_eq (isMul_res one_pos), mulOp_coe]
  rfl

theorem isBosonic_resVec {m : ℕ} {G : HN dbar m} (hG : IsBosonic dbar G) :
    IsBosonic dbar (resVec G) := by
  have h := isBosonic_mulFam (isMul_res one_pos) (m := m) (Ψ := Function.update 0 m G)
    (fun σ k => by rw [funcMul, funcMul, total_perm]) (by rwa [Function.update_self])
  rw [mulFam, Function.update_self] at h
  exact h

theorem norm_resVec_le {m : ℕ} (G : HN dbar m) : ‖resVec G‖ ≤ ‖G‖ := by
  have h := (isMul_res one_pos).norm_le (Function.update 0 m G) m
  rw [mulFam, Function.update_self, inv_one, one_mul] at h
  exact h

/-- **The annihilation bound**: `‖a(u) (1 + H_G)⁻¹ G‖ ≤ ‖v‖ ‖G‖` for `u = √E v`. -/
theorem norm_ann_res {u v : Lp ℂ 2 dbar} (huv : IsRoot u v) {m : ℕ} {G : HN dbar (m + 1)}
    (hG : IsBosonic dbar G) : ‖ann dbar u m (resVec G)‖ ≤ ‖v‖ * ‖G‖ := by
  have hkey : (tensorWith dbar m u).adjoint (resVec G) =
      (tensorWith dbar m v).adjoint (rootVec 0 G) := by
    refine ext_inner_left ℂ fun F => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [tensorWith_coe dbar m u F, tensorWith_coe dbar m v F, resVec_coe G,
      rootVec_coe 0 G, (FreeTensor.head_quasi dbar m).ae huv] with k a1 a2 a3 a4 a5
    rw [RCLike.inner_apply, RCLike.inner_apply, a1, a2, a3, a4, a5, rootMul, funcMul, resFun]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [ann_of_isBosonic dbar u m (isBosonic_resVec hG), hkey, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : ‖(tensorWith dbar m v).adjoint (rootVec 0 G)‖ ≤ ‖v‖ * ‖rootVec 0 G‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [LinearIsometryEquiv.norm_map]
    exact FreeTensor.norm_tensorWith_le dbar m v
  have h2 : √(m + 1) * ‖rootVec 0 G‖ ≤ ‖G‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact rootVec_zero_le hG
  calc √(m + 1) * ‖(tensorWith dbar m v).adjoint (rootVec 0 G)‖ ≤ √(m + 1) * (‖v‖ * ‖rootVec 0 G‖) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = ‖v‖ * (√(m + 1) * ‖rootVec 0 G‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

theorem inner_cre (u : Lp ℂ 2 dbar) (m : ℕ) (F : HN dbar m) (G : HN dbar (m + 1)) :
    ⟪cre dbar u m F, G⟫_ℂ = ⟪F, ann dbar u m G⟫_ℂ := by
  rw [cre, ContinuousLinearMap.adjoint_inner_left]

theorem inner_cre_right (u : Lp ℂ 2 dbar) (m : ℕ) (F : HN dbar m) (G : HN dbar (m + 1)) :
    ⟪G, cre dbar u m F⟫_ℂ = ⟪ann dbar u m G, F⟫_ℂ := by
  rw [cre, ContinuousLinearMap.adjoint_inner_right]

theorem norm_cre_sq_succ (u : Lp ℂ 2 dbar) (m : ℕ) {F : HN dbar (m + 1)} (hF : IsBosonic dbar F) :
    ‖cre dbar u (m + 1) F‖ ^ 2 = ‖ann dbar u m F‖ ^ 2 + ‖u‖ ^ 2 * ‖F‖ ^ 2 := by
  have h : ((‖cre dbar u (m + 1) F‖ ^ 2 : ℝ) : ℂ) =
      ((‖ann dbar u m F‖ ^ 2 + ‖u‖ ^ 2 * ‖F‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_norm_sq, inner_cre, ann_cre dbar u u m hF, inner_add_right, inner_cre_right,
      inner_smul_right, Complex.ofReal_add, Complex.ofReal_mul, ofReal_norm_sq, ofReal_norm_sq,
      ofReal_norm_sq]
  exact Complex.ofReal_injective h

/-- **The creation bound**: `‖a*(u) (1 + H_G)⁻¹ G‖ ≤ (‖v‖ + ‖u‖) ‖G‖`. -/
theorem norm_cre_res {u v : Lp ℂ 2 dbar} (huv : IsRoot u v) {m : ℕ} {G : HN dbar m}
    (hG : IsBosonic dbar G) : ‖cre dbar u m (resVec G)‖ ≤ (‖v‖ + ‖u‖) * ‖G‖ := by
  have hr := norm_resVec_le G
  refine le_of_sq_le_sq ?_ (by positivity)
  cases m with
  | zero =>
    have h : ((‖cre dbar u 0 (resVec G)‖ ^ 2 : ℝ) : ℂ) = ((‖u‖ ^ 2 * ‖resVec G‖ ^ 2 : ℝ) : ℂ) := by
      rw [ofReal_norm_sq, inner_cre, ann_cre_zero, inner_smul_right, Complex.ofReal_mul,
        ofReal_norm_sq, ofReal_norm_sq]
    rw [Complex.ofReal_injective h, mul_pow]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hr 2) (sq_nonneg _) (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)) 2
  | succ m =>
    rw [norm_cre_sq_succ u m (isBosonic_resVec hG)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_ann_res huv hG) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖u‖)
    have h4 : 0 ≤ ‖v‖ * ‖u‖ * ‖G‖ ^ 2 := by positivity
    nlinarith

/-! ### The field on Fock space -/

theorem memℓp_of_le {Y : FockFamily} {g : FockSpace} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, ‖Y m‖ ≤ C * ‖g m‖) : Memℓp Y 2 ∧ ∀ hY : Memℓp Y 2, ‖(⟨Y, hY⟩ : FockSpace)‖ ≤ C * ‖g‖ := by
  have hg := (memℓp_iff _).1 (lp.memℓp g)
  have h1 : ∀ m, ‖Y m‖ ^ 2 ≤ C ^ 2 * ‖g m‖ ^ 2 := fun m => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h m) 2
  refine ⟨(memℓp_iff _).2 (Summable.of_nonneg_of_le (fun m => sq_nonneg _) h1 (hg.mul_left _)),
    fun hY => ?_⟩
  refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (mul_nonneg hC (norm_nonneg _)) fun s => ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  have h2 := lp.hasSum_norm (p := 2) (by norm_num) g
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h2
  calc ∑ m ∈ s, ‖Y m‖ ^ 2 ≤ ∑ m ∈ s, C ^ 2 * ‖g m‖ ^ 2 := Finset.sum_le_sum fun m _ => h1 m
    _ = C ^ 2 * ∑ m ∈ s, ‖g m‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ C ^ 2 * ‖g‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
        rw [← h2.tsum_eq]
        exact h2.summable.sum_le_tsum s fun m _ => sq_nonneg _
    _ = (C * ‖g‖) ^ 2 := by ring

/-- The shift of a vector down by one sector. -/
theorem shift_down (g : FockSpace) (Y : FockFamily) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, ‖Y m‖ ≤ C * ‖g (m + 1)‖) : ∃ y : FockSpace, (y : FockFamily) = Y ∧ ‖y‖ ≤ C * ‖g‖ := by
  have hg := (memℓp_iff _).1 (lp.memℓp g)
  have h1 : ∀ m, ‖Y m‖ ^ 2 ≤ C ^ 2 * ‖g (m + 1)‖ ^ 2 := fun m => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h m) 2
  have hg' := (summable_nat_add_iff 1).2 hg
  refine ⟨⟨Y, (memℓp_iff _).2 (Summable.of_nonneg_of_le (fun m => sq_nonneg _) h1 (hg'.mul_left _))⟩,
    rfl, ?_⟩
  refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (mul_nonneg hC (norm_nonneg _)) fun s => ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  have h2 := lp.hasSum_norm (p := 2) (by norm_num) g
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h2
  calc ∑ m ∈ s, ‖Y m‖ ^ 2 ≤ ∑ m ∈ s, C ^ 2 * ‖g (m + 1)‖ ^ 2 := Finset.sum_le_sum fun m _ => h1 m
    _ = C ^ 2 * ∑ m ∈ s, ‖g (m + 1)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ C ^ 2 * ‖g‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
        rw [← h2.tsum_eq, h2.summable.tsum_eq_zero_add]
        refine (hg'.sum_le_tsum s fun m _ => sq_nonneg _).trans ?_
        exact le_add_of_nonneg_left (sq_nonneg _)
    _ = (C * ‖g‖) ^ 2 := by ring

/-- The shift of a vector up by one sector. -/
theorem shift_up (g : FockSpace) (Y : FockFamily) {C : ℝ} (hC : 0 ≤ C) (h0 : Y 0 = 0)
    (h : ∀ m, ‖Y (m + 1)‖ ≤ C * ‖g m‖) : ∃ y : FockSpace, (y : FockFamily) = Y ∧ ‖y‖ ≤ C * ‖g‖ := by
  have hg := (memℓp_iff _).1 (lp.memℓp g)
  have h1 : ∀ m, ‖Y (m + 1)‖ ^ 2 ≤ C ^ 2 * ‖g m‖ ^ 2 := fun m => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h m) 2
  have hs : Summable fun m => ‖Y (m + 1)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun m => sq_nonneg _) h1 (hg.mul_left _)
  have hY : Summable fun m => ‖Y m‖ ^ 2 := (summable_nat_add_iff 1).1 hs
  refine ⟨⟨Y, (memℓp_iff _).2 hY⟩, rfl, ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  have h2 := lp.hasSum_norm (p := 2) (by norm_num) g
  have h3 := lp.hasSum_norm (p := 2) (by norm_num) (⟨Y, (memℓp_iff _).2 hY⟩ : FockSpace)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h2 h3
  rw [← h3.tsum_eq, h3.summable.tsum_eq_zero_add, mul_pow, ← h2.tsum_eq, ← tsum_mul_left]
  change ‖Y 0‖ ^ 2 + ∑' m, ‖Y (m + 1)‖ ^ 2 ≤ _
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_add]
  exact hs.tsum_le_tsum h1 (h2.summable.mul_left _)

theorem isBosonic_fop_res {g : FockSpace} (hg : ∀ m, IsBosonic dbar (g m)) (m : ℕ) :
    IsBosonic dbar (fop (resFun 1) g m) := by
  rw [fop_res_apply]; exact isBosonic_resVec (hg m)

/-- The part of the field with one particle less. -/
def annFam (u : Lp ℂ 2 dbar) (Ψ : FockFamily) : FockFamily := fun m => ann dbar u m (Ψ (m + 1))

/-- The part of the field with one particle more. -/
def creFam (u : Lp ℂ 2 dbar) (Ψ : FockFamily) : FockFamily
  | 0 => 0
  | m + 1 => cre dbar u m (Ψ m)

theorem freeField_split (u : Lp ℂ 2 dbar) (Ψ : FockFamily) :
    freeField u Ψ = creFam u Ψ + annFam u Ψ := by
  funext m
  cases m with
  | zero => rw [Pi.add_apply, creFam, zero_add]; rfl
  | succ m => rfl

/-- **The field on the domain**: it exists in Fock space, is bounded by the norm of `g`, is
bosonic, and is symmetric against exponential vectors. -/
theorem exists_field {u v : Lp ℂ 2 dbar} (huv : IsRoot u v) {g : FockSpace}
    (hg : ∀ m, IsBosonic dbar (g m)) : ∃ y : FockSpace,
      (y : FockFamily) = freeField u (fop (resFun 1) g : FockSpace) ∧
      ‖y‖ ≤ (2 * ‖v‖ + ‖u‖) * ‖g‖ ∧ (∀ m, IsBosonic dbar (y m)) ∧
      ∀ z, ⟪fvec z, y⟫_ℂ = ⟪dvec z u + ⟪u, z⟫_ℂ • fvec z, fop (resFun 1) g⟫_ℂ := by
  set R : FockSpace := fop (resFun 1) g with hR
  obtain ⟨p, hp, hpn⟩ := shift_down g (annFam u R) (norm_nonneg v) fun m => by
    rw [annFam, hR, fop_res_apply]; exact norm_ann_res huv (hg (m + 1))
  obtain ⟨q, hq, hqn⟩ := shift_up g (creFam u R) (C := ‖v‖ + ‖u‖) (by positivity) rfl fun m => by
    rw [creFam, hR, fop_res_apply]; exact norm_cre_res huv (hg m)
  refine ⟨q + p, ?_, ?_, fun m => ?_, fun z => ?_⟩
  · rw [lp.coeFn_add, hp, hq, freeField_split]
  · refine (norm_add_le _ _).trans ((add_le_add hqn hpn).trans (le_of_eq ?_))
    ring
  · rw [lp.coeFn_add, Pi.add_apply, hp, hq]
    have h1 : IsBosonic dbar (annFam u R m) := isBosonic_ann dbar u m _
    have h2 : IsBosonic dbar (creFam u R m) := by
      cases m with
      | zero => exact isBosonic_zero dbar 0
      | succ m => exact isBosonic_cre dbar u m _
    intro σ
    rw [map_add, h1 σ, h2 σ]
  · rw [inner_add_right, inner_add_left]
    have h1 : ⟪fvec z, q⟫_ℂ = ⟪⟪u, z⟫_ℂ • fvec z, R⟫_ℂ := by
      have hs := lp.summable_inner (𝕜 := ℂ) (fvec z) q
      rw [lp.inner_eq_tsum, hs.tsum_eq_zero_add, inner_smul_left, lp.inner_eq_tsum, ← tsum_mul_left]
      have e0 : ⟪fvec z 0, q 0⟫_ℂ = 0 := by rw [hq, creFam, inner_zero_right]
      rw [e0, zero_add]
      refine tsum_congr fun m => ?_
      rw [hq, creFam, inner_cre_right, fvec_coe, ann_coherent, inner_smul_left]
    have h2 : ⟪fvec z, p⟫_ℂ = ⟪dvec z u, R⟫_ℂ := by
      have hs := lp.summable_inner (𝕜 := ℂ) (dvec z u) R
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum, hs.tsum_eq_zero_add]
      have e0 : ⟪dvec z u 0, R 0⟫_ℂ = 0 := by
        change ⟪dfam z u 0, R 0⟫_ℂ = 0
        rw [dfam_zero, inner_zero_left]
      rw [e0, zero_add]
      refine tsum_congr fun m => ?_
      change _ = ⟪dfam z u (m + 1), R (m + 1)⟫_ℂ
      rw [hp, annFam, dfam_succ, inner_cre, fvec_coe]
    rw [h1, h2, add_comm]

/-- Two bosonic vectors agree when they agree against the exponential vectors of tests. -/
theorem eq_of_inner {y y' : FockSpace} (hy : ∀ m, IsBosonic dbar (y m))
    (hy' : ∀ m, IsBosonic dbar (y' m))
    (h : ∀ w, IsTest w → ⟪fvec (Complex.I • oneParticle w), y⟫_ℂ =
      ⟪fvec (Complex.I • oneParticle w), y'⟫_ℂ) : y = y' := by
  have h1 : ((y - y' : FockSpace) : FockFamily) = 0 := by
    refine eq_zero_of_orthogonal (fun m σ => ?_) ?_ fun w hw => ?_
    · rw [lp.coeFn_sub, Pi.sub_apply, map_sub, hy m σ, hy' m σ]
    · rw [fockNormSq_coe]; exact ENNReal.ofReal_ne_top
    · rw [freeWeyl_vacuum, ← fvec_coe, fockInner_coe, inner_sub_right, h w hw, sub_self]
  exact sub_eq_zero.1 (lp.ext h1)

/-- The field on an exponential vector `|z⟩`, when `E z` is square integrable. -/
theorem field_coherent (u z : Lp ℂ 2 dbar) :
    freeField u (fvec z : FockFamily) = ((dvec z u + ⟪u, z⟫_ℂ • fvec z : FockSpace) : FockFamily) := by
  rw [freeField_split, lp.coeFn_add, lp.coeFn_smul]
  congr 1
  · funext m
    cases m with
    | zero => exact (dfam_zero z u).symm
    | succ m => exact (dfam_succ z u m).symm
  · funext m
    exact ann_coherent u z m

end LandauDrag.DrivenProof
