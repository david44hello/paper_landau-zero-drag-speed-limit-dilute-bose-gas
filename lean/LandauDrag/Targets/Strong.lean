-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.CurrentSetup
public import LandauDrag.Targets.StaticLimits
public import LandauDrag.Targets.GroundSpace
public import LandauDrag.Targets.Gases
public import LandauDrag.Targets.CurrentIdentity
public import LandauDrag.Targets.StrongKeep

@[expose] public section

/-!
# Strong convergence and functions of the Hamiltonian

Sections 4.1 and 4.2 of the paper. Convergence is along the gas limit with nonnegative ground
vectors.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

namespace LandauDrag

open StaticProof CurrentProof StrongProof

/-- Fock space vectors: bosonic families of finite norm. -/
def IsFock (G : FockFamily) : Prop := (∀ m, IsBosonic dbar (G m)) ∧ fockNormSq G ≠ ⊤

theorem isFock_coherentState (z : Lp ℂ 2 dbar) : IsFock (coherentState z) :=
  ⟨isBosonic_coherent z, by rw [fockNormSq_coherentState]; exact ENNReal.one_ne_top⟩

/-- The linear span of the exponential vectors is a core: a Fock vector `G` that satisfies the
resolvent equation against all exponential vectors is the resolvent of `Q`. On the exponential
vector `H_G W_G(f) = W_G(f) (i X_G(E f) + b_f)`. -/
theorem resolvent_of_weak {z : ℝ} (hz : 0 < z) {G Q : FockFamily} (hG : IsFock G) (hQ : IsFock Q)
    (h : ∀ f, IsTest f →
      fockInner G (freeFunc (fun e => ((z + e : ℝ) : ℂ)) (freeWeyl (oneParticle f) vacuum)) =
        fockInner Q (freeWeyl (oneParticle f) vacuum)) :
    G = freeFunc (fun e => ((z + e)⁻¹ : ℝ)) Q := by
  obtain ⟨g, rfl⟩ := exists_vec hG.2
  obtain ⟨q, rfl⟩ := exists_vec hQ.2
  have hm := isMul_res hz
  have hconj : ∀ m k, funcMul (resFun z) m k = conj (funcMul (resFun z) m k) := fun m k =>
    (Complex.conj_ofReal _).symm
  have hbos : ∀ m, IsBosonic dbar (mulOp hm q m) := fun m =>
    isBosonic_mulFam hm (fun σ k => by rw [funcMul, funcMul, total_perm]) (hQ.1 m)
  have hzero : g - mulOp hm q = 0 := by
    refine core_zero hz (fun m σ => ?_) fun f hf => ?_
    · rw [lp.coeFn_sub, Pi.sub_apply, map_sub, hG.1 m σ, hbos m σ]
    · have h1 := h f hf
      have h2 : (fun e : ℝ => ((z + e : ℝ) : ℂ)) = fun e : ℝ => (z : ℂ) + e := by
        funext e; push_cast; rfl
      rw [h2, freeFunc_tvec hf, freeWeyl_vacuum, ← fvec_coe, fockInner_coe, fockInner_coe] at h1
      have h3 : ⟪mulOp hm q, tvec z f⟫_ℂ = ⟪q, fvec (Complex.I • oneParticle f)⟫_ℂ := by
        rw [inner_mulOp hm hm hconj, ← fop_eq hm, fop_res_tvec hz hf]
      rw [← inner_conj_symm, inner_sub_left, h1, h3, sub_self, map_zero]
  exact congrArg (fun x : FockSpace => (x : FockFamily)) (sub_eq_zero.1 hzero)

/-- **Display (4.1).** The generator on an exponential vector, tested with a Weyl sum: if `P_G` is
close to `X_G(E f)` then `W_G(f)(i P_G + b_f)` is close to `H_G W_G(f)`. -/
theorem generator_weyl {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) {n : ℕ} (c : Fin n → ℂ)
    {w : Fin n → (Fin 3 → ℝ) → ℝ} (hw : ∀ j, IsTest (w j)) :
    fockNorm (freeFunc (fun e => (e : ℂ)) (freeWeyl (oneParticle f) vacuum) -
      (Complex.I • freeWeylSum c (fun j => f + w j) +
        (gradSq f : ℂ) • freeWeyl (oneParticle f) vacuum)) =
      fockNorm (freeField (energyVector f) vacuum - freeWeylSum c w) := by
  have h1 : (fun e : ℝ => (e : ℂ)) = fun e : ℝ => ((0 : ℝ) : ℂ) + e := by
    funext e; simp
  rw [h1, freeFunc_tvec hf, ← sumVec_coe, ← sumVec_coe, freeWeyl_vacuum, ← fvec_coe, ← xvec_coe,
    ← lp.coeFn_smul, ← lp.coeFn_smul, ← lp.coeFn_add, ← lp.coeFn_sub, ← lp.coeFn_sub, fockNorm_coe,
    fockNorm_coe]
  exact generator_norm hf c hw

/-! ### Rules for strong limits -/

variable {I : Interaction} {a : ℝ}

theorem StrongLim.isFock {F : ∀ x : GasPoint, H (L := x.K) x.N} {G : FockFamily}
    (h : StrongLim I a F G) : IsFock G := by
  obtain ⟨g, rfl, hg⟩ := vec_of_strongLim h
  refine ⟨fun m σ => ?_, by rw [fockNormSq_coe]; exact ENNReal.ofReal_ne_top⟩
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  obtain ⟨n, c, w, -, h1, -⟩ := hg (ε / 2) (half_pos hε)
  have h2 : ‖g m - sumVec c w m‖ ≤ ε / 2 := by
    rw [← Pi.sub_apply, ← lp.coeFn_sub]
    exact (lp.norm_apply_le_norm two_ne_zero _ m).trans h1.le
  have h3 : relabel dbar m σ (g m) - g m =
      relabel dbar m σ (g m - sumVec c w m) - (g m - sumVec c w m) := by
    rw [map_sub, isBosonic_sumVec c w m σ]
    abel
  rw [h3, zero_add]
  refine (norm_sub_le _ _).trans ?_
  rw [FreeTensor.norm_relabel]
  linarith

theorem strongLim_ground (I : Interaction) (a : ℝ) : StrongLim I a (fun x => x.Ω) vacuum := by
  have h := sl_sum (I := I) (a := a) (fun _ : Fin 1 => (1 : ℂ)) (w := fun _ => 0) fun _ => isTest_zero
  have h1 : (sumVec (fun _ : Fin 1 => (1 : ℂ)) fun _ => 0 : FockFamily) = vacuum := by
    have h2 : oneParticle (0 : (Fin 3 → ℝ) → ℝ) = 0 := by
      have h3 := oneParticle_smul isTest_zero 0
      rwa [zero_smul, Complex.ofReal_zero, zero_smul] at h3
    simp only [sumVec, Finset.univ_unique, Finset.sum_singleton, one_smul]
    rw [h2, smul_zero, fvec_coe, coherentState_zero]
  rw [← h1, strongLim_iff]
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [LandauDrag.weylSum, Finset.univ_unique, Finset.sum_singleton, one_smul]
  exact weyl_zero x.D x.Ω

theorem StrongLim.add {F F' : ∀ x : GasPoint, H (L := x.K) x.N} {G G' : FockFamily}
    (h : StrongLim I a F G) (h' : StrongLim I a F' G') :
    StrongLim I a (fun x => F x + F' x) (G + G') := by
  obtain ⟨g, rfl, hg⟩ := vec_of_strongLim h
  obtain ⟨g', rfl, hg'⟩ := vec_of_strongLim h'
  rw [← lp.coeFn_add, strongLim_iff]
  exact hg.add hg'

theorem StrongLim.smul (c : ℂ) {F : ∀ x : GasPoint, H (L := x.K) x.N} {G : FockFamily}
    (h : StrongLim I a F G) : StrongLim I a (fun x => c • F x) (c • G) := by
  obtain ⟨g, rfl, hg⟩ := vec_of_strongLim h
  rw [← lp.coeFn_smul, strongLim_iff]
  exact hg.smul c

/-- Pairings of strong limits converge. -/
theorem StrongLim.inner (hs : StaticLaw I a) {F F' : ∀ x : GasPoint, H (L := x.K) x.N}
    {G G' : FockFamily} (h : StrongLim I a F G) (h' : StrongLim I a F' G') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in posLimit I a, ‖⟪F x, F' x⟫_ℂ - fockInner G G'‖ < ε := by
  obtain ⟨g, rfl, hg⟩ := vec_of_strongLim h
  obtain ⟨g', rfl, hg'⟩ := vec_of_strongLim h'
  rw [fockInner_coe]
  filter_upwards [Metric.tendsto_nhds.1 (hg.inner_lim hs hg') ε hε] with x hx
  rwa [← dist_eq_norm]

theorem strongLim_field (hs : StaticLaw I a) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    StrongLim I a (fun x => fieldOp x.D f x.Ω) (freeField (oneParticle f) vacuum) := by
  rw [← xvec_coe, strongLim_iff]
  intro ε hε
  obtain ⟨t, h1, h2⟩ := field_near_sum hs hf hε
  exact ⟨2, quotC t, quotW f t, isTest_quotW hf t, by rwa [norm_sub_rev],
    h2.filter_mono (posLimit_le I a)⟩

/-- Weyl operators keep strong limits, here for limits that are coherent states. -/
theorem StrongLim.weyl {F : ∀ x : GasPoint, H (L := x.K) x.N} {z : Lp ℂ 2 dbar} {c : ℂ}
    (h : StrongLim I a F (c • coherentState z)) {f : (Fin 3 → ℝ) → ℝ} (hf : IsTest f) :
    StrongLim I a (fun x => LandauDrag.weyl x.D f (F x))
      (freeWeyl (oneParticle f) (c • coherentState z)) := by
  obtain ⟨g, h1, hg⟩ := vec_of_strongLim h
  obtain rfl : g = c • fvec z := lp.ext (by rw [h1, lp.coeFn_smul, fvec_coe])
  have h2 : freeWeyl (oneParticle f) (c • coherentState z) =
      ((c • shiftVec (oneParticle f) z : FockSpace) : FockFamily) := by
    rw [freeWeyl_smul, freeWeyl_coherentState, lp.coeFn_smul, shiftVec, lp.coeFn_smul, fvec_coe]
  rw [h2, strongLim_iff]
  exact hg.weyl hf

theorem StrongLim.translate (hI : IsGas a I) {F : ∀ x : GasPoint, H (L := x.K) x.N}
    {G : FockFamily} (h : StrongLim I a F G) (y : Fin 3 → ℝ) :
    StrongLim I a (fun x => LandauDrag.translate (toTorus y) (F x)) (freeTranslate y G) := by
  obtain ⟨g, rfl, hg⟩ := vec_of_strongLim h
  have h1 : freeTranslate y (g : FockFamily) = (mulOp (isMul_shift y) g : FockFamily) := by
    rw [mulOp_coe, freeTranslate_eq]
  rw [h1, strongLim_iff]
  exact hg.shift hI y

/-- **Proposition 4.1.** Bounded continuous functions of the Hamiltonian keep strong limits. -/
theorem StrongLim.funcH (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a)
    (hc : CurrentLaw I a) {F : ∀ x : GasPoint, H (L := x.K) x.N} {G : FockFamily}
    (h : StrongLim I a F G) {b : ℝ → ℂ} (hb : ContinuousOn b (Set.Ici 0)) {C : ℝ}
    (hC : ∀ e ≥ 0, ‖b e‖ ≤ C) :
    StrongLim I a (fun x => LandauDrag.funcH x.J b (F x)) (freeFunc b G) := by
  obtain ⟨g, rfl, hF⟩ := vec_of_strongLim h
  rw [← fop_coe (isMul_func hb hC), strongLim_iff]
  exact (keeps_bounded hs (keeps_res hI hg hs hc) hb hC).lim F g hF

theorem StrongLim.evolve (hI : IsGas a I) (hg : GroundLaw I a) (hs : StaticLaw I a)
    (hc : CurrentLaw I a) {F : ∀ x : GasPoint, H (L := x.K) x.N} {G : FockFamily}
    (h : StrongLim I a F G) (t : ℝ) :
    StrongLim I a (fun x => LandauDrag.evolve x.J t (F x)) (freeEvolve t G) :=
  h.funcH hI hg hs hc (b := fun e => Complex.exp (-(t * e : ℝ) * Complex.I)) (C := 1)
    (by fun_prop) fun e _ => by rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

end LandauDrag
