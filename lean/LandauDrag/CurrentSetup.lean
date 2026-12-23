-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.GasLimit

@[expose] public section

/-!
# Notation for the current and for the dynamics in healing units

Sections 3 to 5 of the paper. The function `a(h)(Y) = ∫ h(x) √N Ω(x, Y) dx` of Section 3 is the
annihilation operator in the orbital `h` applied to `Ω`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

section Torus

variable {K : ℝ} [Fact (0 < K)]

/-- A test as an orbital on the torus. -/
def orbital (K : ℝ) [Fact (0 < K)] (h : (Fin 3 → ℝ) → ℝ) : Lp ℂ 2 (volume : Measure (Torus K)) :=
  toL2 volume fun x => (periodize h x : ℂ)

/-- Annihilation for every particle number, zero without particles. -/
def annN (u : Lp ℂ 2 (volume : Measure (Torus K))) :
    {N : ℕ} → H (L := K) N → H (L := K) (N - 1)
  | 0, _ => 0
  | m + 1, Φ => ann volume u m Φ

/-- The plane wave `K^{-3/2} e^{i p · x}`, `p = 2 π n / K`. -/
def planeWave (K : ℝ) [Fact (0 < K)] (n : Fin 3 → ℤ) : Lp ℂ 2 (volume : Measure (Torus K)) :=
  toL2 volume fun x => (((√(K ^ 3))⁻¹ : ℝ) : ℂ) * ∏ b, _root_.fourier (n b) (x b)

/-- The momentum mass `m_N(A) = K⁻³ ∑_{0 ≠ p ∈ A} ‖a(u_p) Φ‖²`. -/
def momMass (A : Set Mom) {N : ℕ} (Φ : H (L := K) N) : ℝ≥0∞ :=
  (ENNReal.ofReal (K ^ 3))⁻¹ *
    ∑' n : {n : Fin 3 → ℤ // n ≠ 0 ∧ momentum K n ∈ A}, occMean (planeWave K n) Φ

/-- The local mean `J_χ G = D^{-1/2} ∫ χ(x) √N G(x, Y) dx`. -/
def localMean (D : ℝ) (χ : (Fin 3 → ℝ) → ℝ) {N : ℕ} (G : H (L := K) N) : H (L := K) (N - 1) :=
  (((√D)⁻¹ : ℝ) : ℂ) • annN (orbital K χ) G

end Torus

/-- A smooth nonnegative weight with compact support and integral one. -/
def IsWeight (χ : (Fin 3 → ℝ) → ℝ) : Prop := IsTest χ ∧ (∀ x, 0 ≤ χ x) ∧ ∫ x, χ x = 1

/-- The points of the gas limit with a nonnegative ground vector. -/
def posLimit (I : Interaction) (a : ℝ) : Filter GasPoint :=
  gasLimit I a ⊓ 𝓟 {x | IsPositiveGround x.J x.Ω}

/-- `G = F Ω` with `|F| ≤ C`, and `G` is bosonic. -/
def IsBoundedMultiple (x : GasPoint) (C : ℝ) (G : H (L := x.K) x.N) : Prop :=
  IsBosonic volume G ∧ ∃ F : Config x.K x.N → ℂ, (∀ y, ‖F y‖ ≤ C) ∧
    (G : Config x.K x.N → ℂ) =ᵐ[Measure.pi fun _ : Fin x.N => volume] fun y => F y * x.Ω y

/-- The real norm on Fock space. -/
def fockNorm (Ψ : FockFamily) : ℝ := √(fockNormSq Ψ).toReal

/-- The one-particle vector of `X_G(k_h)`, `k̂_h = (1 - S⁻¹) ĥ / 2`. -/
def currentVector (h : (Fin 3 → ℝ) → ℝ) : Lp ℂ 2 dbar :=
  toL2 dbar fun k => (((struct k - 1) / (2 * √(struct k)) : ℝ) : ℂ) * fourier h k

/-- The function `-Δ f`. -/
def negLaplace (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -∑ b, fderiv ℝ (fun y => fderiv ℝ f y (Pi.single b 1)) x (Pi.single b 1)

/-- The drift `D^{-1/2} ∑_j ⟨G, ∇f(x_j) · ∇_j Ω⟩`, for the form vector `ω` of `Ω`. -/
def drift {K : ℝ} [Fact (0 < K)] {N : ℕ} (D : ℝ) (f : (Fin 3 → ℝ) → ℝ) (G : H (L := K) N)
    (ω : GraphSpace K N) : ℂ :=
  (((√D)⁻¹ : ℝ) : ℂ) * ∑ i, ∑ b, ⟪G, mulVec (fun x => (periodize (partialD b f) (x i) : ℂ))
    (ω (.grad i b))⟫_ℂ

/-- The function `b(H_G)` on Fock space. -/
def freeFunc (b : ℝ → ℂ) (Ψ : FockFamily) : FockFamily :=
  fun m => toL2 _ fun k => b (∑ j, disp (k j)) * Ψ m k

/-- Simultaneous translation on Fock space, multiplication by `e^{i y · ∑ k_j}`. -/
def freeTranslate (y : Fin 3 → ℝ) (Ψ : FockFamily) : FockFamily :=
  fun m => toL2 _ fun k => Complex.exp ((∑ b, y b * ∑ j, k j b : ℝ) * Complex.I) * Ψ m k

/-- **Strong convergence** across the gas limit (Section 4.2): for every `ε` one Weyl sum is close
to the vectors `F x` and, on Fock space, to `G`. -/
def StrongLim (I : Interaction) (a : ℝ) (F : ∀ x : GasPoint, H (L := x.K) x.N)
    (G : FockFamily) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ), (∀ j, IsTest (w j)) ∧
    fockNormSq (G - freeWeylSum c w) < ENNReal.ofReal (ε ^ 2) ∧
    ∀ᶠ x in posLimit I a, ‖F x - weylSum x.D c w x.Ω‖ < ε

end LandauDrag
