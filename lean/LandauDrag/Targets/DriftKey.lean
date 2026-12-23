-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Targets.DriftCalc

@[expose] public section

/-!
# The derivative of a local mean

Let `s ≥ 0` have density `D`, let it be close to a function `c` of the other particles, and let
`g = F s` with `F` bounded and `∇g - F ∇s` bounded. Then for `q = ∂_b p` the local mean
`∫ q(x) g(x, Y) dx` has squared norm at most `C √D`, although `‖g‖²` is of order `D` locally.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag.DriftProof

open LinearAux Ground

variable {K : ℝ} [Fact (0 < K)] {M : ℕ}

/-- The bounds on `s = √N Ω`, its derivatives in the first particle, and the function `c` of the
other particles that is close to `s`. -/
structure State (D κ m : ℝ) (s : H (L := K) (M + 1)) (s' : Fin 3 → H (L := K) (M + 1))
    (c : H (L := K) M) : Prop where
  one_le : 1 ≤ D
  dens : ∀ p, loc p s ^ 2 ≤ D * mass p
  kin : ∀ p b, loc p (s' b) ^ 2 ≤ κ * D * mass p
  exc : ∀ p, loc p (s - emb c) ^ 2 ≤ m * mass p
  real : ∀ᵐ x ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))), conj (s x) = s x
  real' : ∀ b, ∀ᵐ x ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))),
    conj (s' b x) = s' b x
  der : ∀ b, VDer b s (s' b)

/-- The bounds on `g = F s` and its derivatives in the first particle. -/
structure Test (C : ℝ) (s : H (L := K) (M + 1)) (s' : Fin 3 → H (L := K) (M + 1))
    {F : Config K (M + 1) → ℂ} (hF : BM F) (g : H (L := K) (M + 1))
    (g' : Fin 3 → H (L := K) (M + 1)) : Prop where
  bound : ∀ x, ‖F x‖ ≤ C
  val : g = mulOp F hF s
  rem : ∀ b, ‖g' b - mulOp F hF (s' b)‖ ^ 2 ≤ C
  der : ∀ b, VDer b g (g' b)

variable {D κ m C : ℝ} {s : H (L := K) (M + 1)} {s' : Fin 3 → H (L := K) (M + 1)}
  {c : H (L := K) M} {F : Config K (M + 1) → ℂ} {hF : BM F} {g : H (L := K) (M + 1)}
  {g' : Fin 3 → H (L := K) (M + 1)}

theorem le_sqrt_of_sq {a b : ℝ} (h : a ^ 2 ≤ b) : a ≤ √b := Real.le_sqrt_of_sq_le h

theorem State.loc_s (hS : State D κ m s s' c) (p : C(Torus K, ℝ)) :
    loc p s ≤ √(mass p) * √D := by
  rw [← Real.sqrt_mul (mass_nonneg p), mul_comm]
  exact le_sqrt_of_sq (hS.dens p)

theorem State.loc_s' (hS : State D κ m s s' c) (hκ : 0 ≤ κ) (p : C(Torus K, ℝ)) (b : Fin 3) :
    loc p (s' b) ≤ √(κ * mass p) * √D := by
  rw [← Real.sqrt_mul (mul_nonneg hκ (mass_nonneg p))]
  exact le_sqrt_of_sq ((hS.kin p b).trans (le_of_eq (by ring)))

theorem State.loc_exc (hS : State D κ m s s' c) (p : C(Torus K, ℝ)) :
    loc p (s - emb c) ≤ √(m * mass p) := le_sqrt_of_sq (hS.exc p)

theorem State.sqrt_one_le (hS : State D κ m s s' c) : 1 ≤ √D := Real.one_le_sqrt.2 hS.one_le

theorem Test.nonneg (hT : Test C s s' hF g g') : 0 ≤ C := (norm_nonneg _).trans (hT.bound 0)

theorem Test.loc_g (hS : State D κ m s s' c) (hT : Test C s s' hF g g') (p : C(Torus K, ℝ)) :
    loc p g ≤ C * √(mass p) * √D := by
  rw [hT.val, mul_assoc]
  exact (loc_mulOp p hF hT.bound s).trans (mul_le_mul_of_nonneg_left (hS.loc_s p) hT.nonneg)

theorem Test.loc_rem (hT : Test C s s' hF g g') (p : C(Torus K, ℝ)) (b : Fin 3) :
    loc p (g' b - mulOp F hF (s' b)) ≤ √(‖p‖ * C) := by
  rw [Real.sqrt_mul (norm_nonneg _)]
  exact (loc_le_norm p _).trans (mul_le_mul_of_nonneg_left (le_sqrt_of_sq (hT.rem b))
    (Real.sqrt_nonneg _))

/-- The bound for the local norm of the derivative of `g`, in units of `√D`. -/
def gradC (C κ P S : ℝ) : ℝ := C * √(κ * P) + √(S * C)

theorem gradC_nonneg (hC : 0 ≤ C) (P S : ℝ) : 0 ≤ gradC C κ P S := by unfold gradC; positivity

theorem gradC_mono (hC : 0 ≤ C) (hκ : 0 ≤ κ) {P P' S S' : ℝ} (hP : P ≤ P') (hS : S ≤ S') :
    gradC C κ P S ≤ gradC C κ P' S' :=
  add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hP hκ)) hC)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hS hC))

theorem Test.loc_g' (hS : State D κ m s s' c) (hT : Test C s s' hF g g') (hκ : 0 ≤ κ)
    (p : C(Torus K, ℝ)) (b : Fin 3) : loc p (g' b) ≤ gradC C κ (mass p) ‖p‖ * √D := by
  have h1 : g' b = mulOp F hF (s' b) + (g' b - mulOp F hF (s' b)) := by abel
  have h2 := (loc_mulOp p hF hT.bound (s' b)).trans
    (mul_le_mul_of_nonneg_left (hS.loc_s' hκ p b) hT.nonneg)
  have h3 : √(‖p‖ * C) ≤ √(‖p‖ * C) * √D := le_mul_of_one_le_right (Real.sqrt_nonneg _) hS.sqrt_one_le
  rw [h1, gradC, add_mul]
  refine (loc_add _ _ _).trans (add_le_add (h2.trans (le_of_eq (by ring))) ((hT.loc_rem p b).trans h3))

/-! ### The phase of the local mean -/

/-- The phase `z / |z|`, zero at `z = 0`. -/
def ph (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem norm_ph_le (z : ℂ) : ‖ph z‖ ≤ 1 := by
  rw [ph, norm_div, Complex.norm_real, norm_norm]
  exact div_self_le_one _

theorem conj_ph_mul (z : ℂ) : conj (ph z) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz, ph]
  have h1 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  rw [ph, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, div_eq_iff h1, mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

/-- The multiplier `ph β · conj (ph c)`. -/
def sig (β c : H (L := K) M) (y : Config K M) : ℂ := ph (β y) * conj (ph (c y))

theorem norm_sig_le (β c : H (L := K) M) (y : Config K M) : ‖sig β c y‖ ≤ 1 := by
  rw [sig, norm_mul, RCLike.norm_conj]
  exact (mul_le_mul (norm_ph_le _) (norm_ph_le _) (norm_nonneg _) zero_le_one).trans (one_mul _).le

theorem measurable_ph : Measurable ph := by unfold ph; fun_prop

theorem bm_sig (β c : H (L := K) M) : BM (sig β c) :=
  ⟨(measurable_ph.comp (Lp.stronglyMeasurable β).measurable).mul
    (Complex.continuous_conj.measurable.comp (measurable_ph.comp (Lp.stronglyMeasurable c).measurable)),
    1, norm_sig_le β c⟩

omit [Fact (0 < K)] in
theorem bm_tail {G : Config K M → ℂ} (h : BM G) :
    BM fun x : Config K (M + 1) => G (Fin.tail x) := by
  obtain ⟨h1, C, hC⟩ := h
  have h2 : Measurable (Fin.tail : Config K (M + 1) → Config K M) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.succ
  exact ⟨h1.comp h2, C, fun x => hC _⟩

theorem emb_mulOp {G : Config K M → ℂ} (h : BM G) (θ : H (L := K) M) :
    emb (mulOp G h θ) = mulOp _ (bm_tail h) (emb θ) := by
  ext1
  filter_upwards [emb_coe (mulOp G h θ), mulOp_coe (bm_tail h) (emb θ), emb_coe θ,
    (tail_quasi volume M).ae (mulOp_coe h θ)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

theorem sh_mulOp_tail {G : Config K M → ℂ} (h : BM G) (y : Torus K) (Φ : H (L := K) (M + 1)) :
    sh y (mulOp _ (bm_tail h) Φ) = mulOp _ (bm_tail h) (sh y Φ) := by
  ext1
  filter_upwards [sh_coe y (mulOp _ (bm_tail h) Φ), mulOp_coe (bm_tail h) (sh y Φ), sh_coe y Φ,
    (measurePreserving_at0 y).quasiMeasurePreserving.ae (mulOp_coe (bm_tail h) Φ)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, tail_at0]

theorem inner_sig (β c : H (L := K) M) :
    ⟪mulOp _ (bm_sig β c) c, β⟫_ℂ =
      ((∫ y, ‖β y‖ * ‖c y‖ ∂(Measure.pi fun _ : Fin M => (volume : Measure (Torus K))) : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_coe (bm_sig β c) c] with y hy
  have h1 := conj_ph_mul (β y)
  have h2 := conj_ph_mul (c y)
  have h3 : ph (c y) * conj (c y) = (‖c y‖ : ℂ) := by
    have := congrArg conj h2
    rwa [map_mul, Complex.conj_conj, Complex.conj_ofReal] at this
  rw [hy, RCLike.inner_apply, sig, map_mul, map_mul, Complex.conj_conj]
  push_cast
  linear_combination (ph (c y) * conj (c y)) * h1 + (‖β y‖ : ℂ) * h3

/-! ### The main estimate -/

/-- The constant for the pairing of the two local means. -/
def pairC (C κ m P Q S : ℝ) : ℝ :=
  2 * (√(m * P) * gradC C κ P S) + √P * √(S * C) + √(m * Q) * (C * √Q)

/-- The constant of the main estimate. -/
def keyC (C κ m P Q S : ℝ) : ℝ := 2 * (C * Q * pairC C κ m P Q S) + C ^ 2 * m * Q ^ 2

/-- The identity for `∫ |c| |∫ q g dx| dY`. -/
theorem pair_identity (hS : State D κ m s s' c) (hT : Test C s s' hF g g') {b : Fin 3}
    {p q : C(Torus K, ℝ)} (hp : IsDer b p q) {G : Config K M → ℂ} (hG : BM G) :
    ⟪emb (mulOp G hG c), mulF q g⟫_ℂ =
      2 * ⟪mulOp _ (bm_tail hG) (s - emb c), mulF p (g' b)⟫_ℂ -
        ⟪mulOp _ (bm_tail hG) s, mulF p (g' b - mulOp F hF (s' b))⟫_ℂ +
        ⟪mulOp _ (bm_tail hG) (s - emb c), mulF q g⟫_ℂ := by
  set T := mulOp (ν := Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) _
    (bm_tail hG) with hTdef
  have e1 : emb (mulOp G hG c) = T s - T (s - emb c) := by
    rw [emb_mulOp, map_sub]; abel
  have i1 := parts hp (vder_emb b (mulOp G hG c)) (hT.der b)
  have i2 := parts hp ((hS.der b).map T fun y Φ => sh_mulOp_tail hG y Φ) (hT.der b)
  have i3 : ⟪T (s' b), mulF p g⟫_ℂ = ⟪T s, mulF p (mulOp F hF (s' b))⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulOp_coe (bm_tail hG) (s' b), mulOp_coe (bm_tail hG) s, mulF_coe p g,
      mulF_coe p (mulOp F hF (s' b)), mulOp_coe hF (s' b), mulOp_coe hF s, hS.real, hS.real' b]
      with x a1 a2 a3 a4 a5 a6 a7 a8
    rw [hTdef, a1, a2, a3, a4, a5, hT.val, a6, RCLike.inner_apply, RCLike.inner_apply, map_mul,
      map_mul, a7, a8]
    ring
  rw [inner_zero_left, zero_add, e1, inner_sub_left, inner_sub_left] at i1
  rw [i3] at i2
  rw [e1, inner_sub_left, map_sub (mulF p) (g' b), inner_sub_right (T s) (mulF p (g' b))]
  linear_combination 2 * i1 - i2

theorem pair_le (hS : State D κ m s s' c) (hT : Test C s s' hF g g') (hκ : 0 ≤ κ) {b : Fin 3}
    {p q : C(Torus K, ℝ)} (hp : IsDer b p q) (β : H (L := K) M) (hβ : β = avg (mulF q g)) :
    ∫ y, ‖β y‖ * ‖c y‖ ∂(Measure.pi fun _ : Fin M => (volume : Measure (Torus K))) ≤
      pairC C κ m (mass p) (mass q) ‖p‖ * √D := by
  have h1 := pair_identity hS hT hp (bm_sig β c)
  rw [← inner_avg, ← hβ, inner_sig] at h1
  have hnn : 0 ≤ ∫ y, ‖β y‖ * ‖c y‖ ∂(Measure.pi fun _ : Fin M => (volume : Measure (Torus K))) :=
    integral_nonneg fun _ => by positivity
  rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, h1]
  have hσ : ∀ x : Config K (M + 1), ‖sig β c (Fin.tail x)‖ ≤ 1 := fun x => norm_sig_le _ _ _
  have hT1 : ∀ r Ψ, loc r (mulOp _ (bm_tail (bm_sig β c)) Ψ) ≤ loc r Ψ := fun r Ψ =>
    (loc_mulOp r (bm_tail (bm_sig β c)) hσ Ψ).trans (one_mul _).le
  have b1 := (loc_inner p (mulOp _ (bm_tail (bm_sig β c)) (s - emb c)) (g' b)).trans
    (mul_le_mul ((hT1 p _).trans (hS.loc_exc p)) (hT.loc_g' hS hκ p b) (loc_nonneg _ _)
      (Real.sqrt_nonneg _))
  have b2 := (loc_inner p (mulOp _ (bm_tail (bm_sig β c)) s) (g' b - mulOp F hF (s' b))).trans
    (mul_le_mul ((hT1 p _).trans (hS.loc_s p)) (hT.loc_rem p b) (loc_nonneg _ _) (by positivity))
  have b3 := (loc_inner q (mulOp _ (bm_tail (bm_sig β c)) (s - emb c)) g).trans
    (mul_le_mul ((hT1 q _).trans (hS.loc_exc q)) (hT.loc_g hS q) (loc_nonneg _ _)
      (Real.sqrt_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul, RCLike.norm_ofNat]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b1 zero_le_two) b2) b3).trans
    (le_of_eq ?_)
  rw [pairC]; ring

/-- **The local mean of a derivative is small.** -/
theorem key (hS : State D κ m s s' c) (hT : Test C s s' hF g g') (hκ : 0 ≤ κ) (hm : 0 ≤ m)
    {b : Fin 3} {p q : C(Torus K, ℝ)} (hp : IsDer b p q) :
    ‖avg (mulF q g)‖ ^ 2 ≤ keyC C κ m (mass p) (mass q) ‖p‖ * √D := by
  set β := avg (mulF q g) with hβ
  have hC := hT.nonneg
  have hQ := mass_nonneg q
  set I := ∫ y, ‖β y‖ * ‖c y‖ ∂(Measure.pi fun _ : Fin M => (volume : Measure (Torus K))) with hI
  have h1 := pair_le hS hT hκ hp β hβ
  -- the pointwise bound `|g| ≤ C (|c| + |s - c|)`
  have h2 : ‖β‖ ^ 2 ≤ C * (mass q * I) + C * (√(mass q) * ‖β‖ * √(m * mass q)) := by
    have e1 : ((‖β‖ ^ 2 : ℝ) : ℂ) = ⟪emb β, mulF q g⟫_ℂ := by
      rw [← inner_avg, ← hβ, inner_self_eq_norm_sq_to_K]; norm_cast
    have e2 := norm_inner_mulF q (emb β) g
    rw [← e1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at e2
    refine e2.trans ?_
    have i1 := loc_int q (emb β) (emb c)
    have i2 := loc_int q (emb β) (s - emb c)
    have e3 : ∫ x, |q (x 0)| * (‖emb β x‖ * ‖emb c x‖)
        ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) = mass q * I := by
      rw [mass, hI, ← integral_split]
      refine integral_congr_ae ?_
      filter_upwards [emb_coe β, emb_coe c] with x a1 a2
      rw [a1, a2]
    have e4 : loc q (emb β) = √(mass q) * ‖β‖ := by
      rw [← Real.sqrt_sq (loc_nonneg q (emb β)), loc_emb, Real.sqrt_mul hQ,
        Real.sqrt_sq (norm_nonneg _)]
    calc _ ≤ ∫ x, C * (|q (x 0)| * (‖emb β x‖ * ‖emb c x‖)) +
          C * (|q (x 0)| * (‖emb β x‖ * ‖(s - emb c : H (L := K) (M + 1)) x‖))
          ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) := by
          refine integral_mono_ae (loc_int q (emb β) g).1 ((i1.1.const_mul C).add (i2.1.const_mul C)) ?_
          filter_upwards [mulOp_coe hF s, Lp.coeFn_sub s (emb c)] with x a1 a2
          have a3 : ‖g x‖ ≤ C * (‖emb c x‖ + ‖(s - emb c : H (L := K) (M + 1)) x‖) := by
            rw [hT.val, a1, norm_mul]
            refine mul_le_mul (hT.bound x) ?_ (norm_nonneg _) hC
            rw [a2, Pi.sub_apply]
            exact norm_le_norm_add_norm_sub' _ _
          calc |q (x 0)| * (‖emb β x‖ * ‖g x‖)
              ≤ |q (x 0)| * (‖emb β x‖ * (C * (‖emb c x‖ + ‖(s - emb c : H (L := K) (M + 1)) x‖))) := by
                gcongr
            _ = _ := by ring
      _ = C * (mass q * I) + C * ∫ x, |q (x 0)| * (‖emb β x‖ * ‖(s - emb c : H (L := K) (M + 1)) x‖)
          ∂(Measure.pi fun _ : Fin (M + 1) => (volume : Measure (Torus K))) := by
          rw [integral_add (i1.1.const_mul C) (i2.1.const_mul C), integral_const_mul,
            integral_const_mul, e3]
      _ ≤ _ := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (i2.2.trans ?_) hC)
          rw [e4]
          exact mul_le_mul_of_nonneg_left (hS.loc_exc q) (by positivity)
  set d := C * √(mass q) * √(m * mass q) with hd
  have h3 : d ^ 2 = C ^ 2 * m * mass q ^ 2 := by
    rw [hd, mul_pow, mul_pow, Real.sq_sqrt hQ, Real.sq_sqrt (mul_nonneg hm hQ)]; ring
  have h4 : ‖β‖ ^ 2 ≤ 2 * (C * (mass q * I)) + d ^ 2 := by
    have h5 : C * (√(mass q) * ‖β‖ * √(m * mass q)) = d * ‖β‖ := by rw [hd]; ring
    rw [h5] at h2
    nlinarith [sq_nonneg (‖β‖ - d)]
  refine h4.trans ?_
  rw [h3, keyC, add_mul]
  refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) hS.sqrt_one_le)
  calc 2 * (C * (mass q * I)) = 2 * (C * mass q) * I := by ring
    _ ≤ 2 * (C * mass q) * (pairC C κ m (mass p) (mass q) ‖p‖ * √D) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

end LandauDrag.DriftProof
