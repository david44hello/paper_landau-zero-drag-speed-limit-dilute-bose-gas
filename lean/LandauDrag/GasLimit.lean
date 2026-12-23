-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.Fock
public import LandauDrag.GroundForm

@[expose] public section

/-!
# The gas limit as a filter, and the intermediate laws

A point of the gas is a torus, a particle number, the rescaled interaction, the density and a
ground vector. The iterated limit of the paper is a filter on these points. Working with a filter
replaces the choice of diagonal sequences: every bounded quantity converges along an ultrafilter.

The laws below are the intermediate results of the paper, all in healing units:
the static Gaussian law (Proposition 2.1) and the current estimate (Proposition 3.2).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace LandauDrag

/-- The data of a gas: side of the torus, number of particles, interaction, density parameter and a vector. That they
belong together and that the vector is a ground vector is asked in `IsGasPoint`. -/
structure GasPoint where
  K : ℝ
  pos : Fact (0 < K)
  N : ℕ
  J : Interaction
  D : ℝ
  Ω : H (L := K) N

instance (x : GasPoint) : Fact (0 < x.K) := x.pos

/-- The gas points for the physical data `N`, `L`: the gas in units of the healing length, with a ground vector. -/
def IsGasPoint (I : Interaction) (a : ℝ) (N : ℕ) (L : ℝ) (x : GasPoint) : Prop :=
  x.K = L / healing (N / L ^ 3) a ∧ x.N = N ∧ x.J = I.rescale (healing (N / L ^ 3) a) ∧
    x.D = N / L ^ 3 * healing (N / L ^ 3) a ^ 3 ∧ IsGround x.J x.Ω

/-- The gas limit: first `N, L → ∞` at fixed density, then the density to zero. -/
def gasLimit (I : Interaction) (a : ℝ) : Filter GasPoint where
  sets := {s | ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∃ δ > 0, ∃ L₀ : ℝ, ∀ (N : ℕ) (L : ℝ), L₀ ≤ L →
    |N / L ^ 3 - ρ| < δ → ∀ x, IsGasPoint I a N L x → x ∈ s}
  univ_sets := ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos, 0, fun _ _ _ _ _ _ => trivial⟩⟩
  sets_of_superset := by
    rintro s t ⟨ρ₀, hρ₀, h⟩ hst
    refine ⟨ρ₀, hρ₀, fun ρ h1 h2 => ?_⟩
    obtain ⟨δ, hδ, L₀, h⟩ := h ρ h1 h2
    exact ⟨δ, hδ, L₀, fun N L hL hN x hx => hst (h N L hL hN x hx)⟩
  inter_sets := by
    rintro s t ⟨ρ₁, hρ₁, h₁⟩ ⟨ρ₂, hρ₂, h₂⟩
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ hlt => ?_⟩
    obtain ⟨δ₁, hδ₁, L₁, h₁⟩ := h₁ ρ hρ (hlt.trans_le (min_le_left _ _))
    obtain ⟨δ₂, hδ₂, L₂, h₂⟩ := h₂ ρ hρ (hlt.trans_le (min_le_right _ _))
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max L₁ L₂, fun N L hL hN x hx =>
      ⟨h₁ N L ((le_max_left _ _).trans hL) (hN.trans_le (min_le_left _ _)) x hx,
        h₂ N L ((le_max_right _ _).trans hL) (hN.trans_le (min_le_right _ _)) x hx⟩⟩

/-- The gas limit of a property is the property along the filter. -/
theorem gasEventually_iff (I : Interaction) (a : ℝ)
    (P : ∀ (K : ℝ) [Fact (0 < K)] (N : ℕ), Interaction → ℝ → H (L := K) N → Prop) :
    GasEventually I a P ↔ ∀ᶠ x in gasLimit I a, P x.K x.N x.J x.D x.Ω := by
  constructor
  · rintro ⟨ρ₀, hρ₀, h⟩
    refine ⟨ρ₀, hρ₀, fun ρ h1 h2 => ?_⟩
    obtain ⟨δ, hδ, L₀, h⟩ := h ρ h1 h2
    refine ⟨δ, hδ, L₀, fun N L hL hN x hx => ?_⟩
    obtain ⟨K, hK, N', J, D, Ω⟩ := x
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx
    simp only at h1 h2 h3 h4 h5
    subst h1 h2 h3 h4
    exact h N' L hL hN hK Ω h5
  · rintro ⟨ρ₀, hρ₀, h⟩
    refine ⟨ρ₀, hρ₀, fun ρ h1 h2 => ?_⟩
    obtain ⟨δ, hδ, L₀, h⟩ := h ρ h1 h2
    exact ⟨δ, hδ, L₀, fun N L hL hN hK Ω hΩ =>
      h N L hL hN ⟨_, hK, N, _, _, Ω⟩ ⟨rfl, rfl, rfl, rfl, hΩ⟩⟩

/-- Smooth tests supported in the ball of radius `R`, with values and partial derivatives at
most `B`. -/
def TestBound (R B : ℝ) (f : (Fin 3 → ℝ) → ℝ) : Prop :=
  IsTest f ∧ (∀ x, R < eucl x → f x = 0) ∧ (∀ x, |f x| ≤ B) ∧
    ∀ x b, |fderiv ℝ f x (Pi.single b 1)| ≤ B

/-- The integral of `g` with the weight `‖Ω‖²`. If `Ω` is a ground vector and the integral converges, this is the
expectation of `g` in the ground state. -/
def groundMean (x : GasPoint) (g : Config x.K x.N → ℂ) : ℂ :=
  ∫ y, g y * (‖x.Ω y‖ ^ 2 : ℝ) ∂Measure.pi fun _ : Fin x.N => volume

/-- **Proposition 2.1** in healing units: the characteristic function and the second moment of the
density field converge to those of the Gaussian field with covariance `⟨u_f, u_g⟩`, uniformly for
tests with a common support and a common bound on values and partial derivatives. -/
def StaticLaw (I : Interaction) (a : ℝ) : Prop :=
  ∀ R > 0, ∀ B > 0, ∀ ε > 0, ∀ᶠ x in gasLimit I a, ∀ f, TestBound R B f →
    ‖groundMean x (fun y => Complex.exp (field x.D f y * Complex.I)) -
      Real.exp (-‖oneParticle f‖ ^ 2 / 2)‖ < ε ∧
    ‖groundMean x (fun y => (field x.D f y ^ 2 : ℝ)) - (‖oneParticle f‖ ^ 2 : ℝ)‖ < ε

/-- The one-particle vector `√S E f̂` of the field `X_G(E f)`. -/
def energyVector (f : (Fin 3 → ℝ) → ℝ) : Lp ℂ 2 dbar :=
  toL2 dbar fun k => ((√(struct k) * disp k : ℝ) : ℂ) * fourier f k

/-- The integral `b_f = ∫ |∇f|²`. -/
def gradSq (f : (Fin 3 → ℝ) → ℝ) : ℝ := ∫ y, ∑ b, fderiv ℝ f y (Pi.single b 1) ^ 2

/-- A bounded test vector `F Ω` of finite energy: `|F| ≤ C` and energy above the ground energy at
most `C`. It is given by its vector `g` in the form domain. -/
def IsBoundedTest (x : GasPoint) (C : ℝ) (g : GraphSpace x.K x.N) : Prop :=
  g ∈ formDomain x.K x.J x.N ∧
    (∃ F : Config x.K x.N → ℂ, (∀ y, ‖F y‖ ≤ C) ∧
      (g .value : Config x.K x.N → ℂ) =ᵐ[Measure.pi fun _ : Fin x.N => volume]
        fun y => F y * x.Ω y) ∧
    formEnergy g - groundEnergy x.K x.J x.N * ‖g .value‖ ^ 2 ≤ C

section Current

variable {K : ℝ} [Fact (0 < K)] {N : ℕ}

/-- The vector `W(f) (i P + b_f) Ω` for the Weyl sum `P = ∑ c_j W(w_j)`. -/
def currentTarget (D : ℝ) (f : (Fin 3 → ℝ) → ℝ) {n : ℕ} (c : Fin n → ℂ)
    (w : Fin n → (Fin 3 → ℝ) → ℝ) (Ω : H (L := K) N) : H (L := K) N :=
  weyl D f (Complex.I • weylSum D c w Ω + (gradSq f : ℂ) • Ω)

/-- The function of a vector of the form domain. -/
def valueOf (g : GraphSpace K N) : H (L := K) N := g .value

/-- The pairing `⟨G, (H_abs - E₀) V⟩ - ⟨G, Z⟩` in the sense of forms. -/
def currentError (J : Interaction) (g v : GraphSpace K N) (Z : H (L := K) N) : ℂ :=
  formInner g v - (groundEnergy K J N : ℂ) * inner ℂ (valueOf g) (valueOf v) - inner ℂ (valueOf g) Z

end Current

/-- The Gaussian distance `‖X_G(E f) - P_G‖`. -/
def currentDistance (f : (Fin 3 → ℝ) → ℝ) {n : ℕ} (c : Fin n → ℂ)
    (w : Fin n → (Fin 3 → ℝ) → ℝ) : ℝ :=
  √(fockNormSq (freeField (energyVector f) vacuum - freeWeylSum c w)).toReal

/-- **Proposition 3.2** in healing units: for bounded tests of bounded energy the pairing with
`H W(f) Ω` is the pairing with `W(f) (i P + b_f) Ω`, up to `C ‖X_G(E f) - P_G‖`, for every finite
sum `P` of Weyl operators. The ground vector is nonnegative. -/
def CurrentLaw (I : Interaction) (a : ℝ) : Prop :=
  ∀ f, IsTest f → ∀ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → (Fin 3 → ℝ) → ℝ), (∀ j, IsTest (w j)) →
    ∀ C > 0, ∀ ε > 0, ∀ᶠ x in gasLimit I a, IsPositiveGround x.J x.Ω →
      ∀ g, IsBoundedTest x C g → ∀ v ∈ formDomain x.K x.J x.N, v .value = weyl x.D f x.Ω →
        ‖currentError x.J g v (currentTarget x.D f c w x.Ω)‖ ≤ C * currentDistance f c w + ε

/-- The ground energy per particle is bounded, from the energy bound of the sources. -/
def EnergyLaw (I : Interaction) (a : ℝ) : Prop :=
  ∃ C, ∀ᶠ x in gasLimit I a, groundEnergy x.K x.J x.N ≤ C * x.N

/-- The resolvent is compact, and some nonnegative ground vector has the same modulus as `Ω`. -/
def HasModulus {K : ℝ} [Fact (0 < K)] {N : ℕ} (J : Interaction) (Ω : H (L := K) N) : Prop :=
  IsCompactOperator (resolvent K J N) ∧ ∃ Ψ : H (L := K) N, IsPositiveGround J Ψ ∧
    ∀ᵐ y ∂Measure.pi fun _ : Fin N => (volume : Measure (Torus K)), ‖Ω y‖ = ‖Ψ y‖

/-- What the sources say about the ground space, along the gas limit. -/
def GroundLaw (I : Interaction) (a : ℝ) : Prop :=
  ∀ᶠ x in gasLimit I a, HasModulus x.J x.Ω

/-- The total depletion per volume in healing units, `D (1 - B) → 8 / (3 √π)`. This is (3.2) of the
paper with `α = 1`. -/
def DepletionLaw (I : Interaction) (a : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x in gasLimit I a,
    |x.D * (1 - (occMean (constMode x.K) x.Ω).toReal / x.N) - 8 / (3 * √Real.pi)| < ε

end LandauDrag
