-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.GasLimit
public import LandauDrag.BoxInputs

@[expose] public section

/-!
# The static Gaussian law in auxiliary units: notation

One vector `Φ` on the torus of integer side `E k`, at density `D`, with everything that the box
estimates and the count bounds say about it. The hard core and the bounded potential enter only
through this list, so Section 2 of the paper is carried out once for both.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace LandauDrag

/-- The covariance `C_α(f, f) = ∫ |f̂(p)|² S_α(p) dp/(2π)³` with `S_α(p) = |p| / √(|p|² + 16πα)`. -/
def cov (α : ℝ) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ p : Mom, ‖fourier f p‖ ^ 2 * (eucl p / √(eucl p ^ 2 + 16 * Real.pi * α)) ∂dbar

/-- The translated test `f_y(x) = f(x - y)`. -/
def shift (f : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : (Fin 3 → ℝ) → ℝ := fun x => f (x - y)

/-- The centres in the box `β` at distance more than `√E` from its faces. -/
def centres (E : ℕ) (β : Fin 3 → ℕ) : Set (Fin 3 → ℝ) :=
  {y | ∀ b, -(1 / 2) + E * β b + √E < y b ∧ y b < -(1 / 2) + E * (β b + 1) - √E}

/-- The average over the boxes and over the centres in each box. -/
def centreAvg (E k : ℕ) (F : (Fin 3 → ℕ) → (Fin 3 → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  boxAvg k fun β => (volume (centres E β))⁻¹ * ∫⁻ y in centres E β, F β y

variable {L : ℝ} [Fact (0 < L)]

/-- The number of particles in the box `β`, as a multiplication operator. -/
def countOp (E : ℕ) (β : Fin 3 → ℕ) (N : ℕ) : H (L := L) N →L[ℂ] H (L := L) N :=
  ∑ n ∈ Finset.range (N + 1), (n : ℂ) • cutCount E β {n} N

/-- The number `N₊` of particles in the box `β` outside its constant mode. -/
def nPlus (E : ℕ) (β : Fin 3 → ℕ) (N : ℕ) : H (L := L) N →L[ℂ] H (L := L) N :=
  countOp E β N - occ volume (mode E β 0) N

/-- The field `a*(κ) + a(κ)` on families. -/
def fieldF (κ : Lp ℂ 2 (volume : Measure (Torus L))) (Ψ : Family L) : Family L :=
  creF κ Ψ + annF κ Ψ

/-- The norm of a family. -/
def normF (Ψ : Family L) : ℝ := √(normSqF Ψ).toReal

/-- The inner product of two families. -/
def innerF (Φ Ψ : Family L) : ℂ := ∑' m, ⟪Φ m, Ψ m⟫_ℂ

/-- A test as an orbital. -/
def testOrbital (g : (Fin 3 → ℝ) → ℝ) : Lp ℂ 2 (volume : Measure (Torus L)) :=
  toL2 volume fun x => (periodize g x : ℂ)

/-- The orbital `Q g`: the test without its component in the constant mode of the box. -/
def boxOrbital (E : ℕ) (β : Fin 3 → ℕ) (g : (Fin 3 → ℝ) → ℝ) :
    Lp ℂ 2 (volume : Measure (Torus L)) :=
  testOrbital g - ⟪mode (L := L) E β 0, testOrbital g⟫_ℂ • mode E β 0

/-- The potential term `t_p = |z|²/v ĝ(p)`. -/
def potTerm (X : BoxChoice) (E : ℕ) (z : ℂ) (q : Fin 3 → ℕ) : ℝ :=
  ‖z‖ ^ 2 / E ^ 3 * cosTransform X.g E q

/-- The phase `z / |z|`, one at `z = 0`. -/
def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- The weight `√(s τ_p / D_p) / √(1 - β_p²)`, `s = |z|²/(D v)`. -/
def splitWeight (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (D : ℝ) (E : ℕ) (z : ℂ)
    (q : Fin 3 → ℕ) : ℝ :=
  √(‖z‖ ^ 2 / (D * E ^ 3) * (τ q / quasiEnergy (τ q) (potTerm X E z q))) *
    (√(1 - bogCoeff (τ q) (potTerm X E z q) ^ 2))⁻¹

/-- The part of the orbital `z Q g / √(D v)` that is annihilated in `c_z`. -/
def splitAnn (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ)
    (g : (Fin 3 → ℝ) → ℝ) (z : ℂ) : Lp ℂ 2 (volume : Measure (Torus L)) :=
  ∑' q : {q : Fin 3 → ℕ // q ≠ 0},
    ((splitWeight X τ D E z q : ℂ) * phase z * ⟪mode (L := L) E β q, testOrbital g⟫_ℂ) • mode E β q

/-- The part of the orbital `z Q g / √(D v)` that is created in `c_z`. -/
def splitCre (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ)
    (g : (Fin 3 → ℝ) → ℝ) (z : ℂ) : Lp ℂ 2 (volume : Measure (Torus L)) :=
  ∑' q : {q : Fin 3 → ℕ // q ≠ 0},
    ((splitWeight X τ D E z q * bogCoeff (τ q) (potTerm X E z q) : ℝ) * phase z *
      ⟪mode (L := L) E β q, testOrbital g⟫_ℂ) • mode E β q

/-- The operator `c_z = √s ∑_{p≠0} k_p √(τ_p/D_p) b_p` on families. -/
def boxAnn (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ)
    (g : (Fin 3 → ℝ) → ℝ) (z : ℂ) (Ψ : Family L) : Family L :=
  annF (splitAnn X τ D E β g z) Ψ + creF (splitCre X τ D E β g z) Ψ

variable (L) in
/-- The variance `σ_z² = s ∑_{p≠0} |k_p|² τ_p / D_p`. -/
def boxVar (X : BoxChoice) (τ : (Fin 3 → ℕ) → ℝ) (D : ℝ) (E : ℕ) (β : Fin 3 → ℕ)
    (g : (Fin 3 → ℝ) → ℝ) (z : ℂ) : ℝ :=
  ‖z‖ ^ 2 / (D * E ^ 3) * ∑' q : {q : Fin 3 → ℕ // q ≠ 0},
    ‖⟪mode (L := L) E β q, testOrbital g⟫_ℂ‖ ^ 2 *
      (τ q / quasiEnergy (τ q) (potTerm X E z q))

/-- The scales and the choices of the box estimate, without a vector. `α = D a` lies in the window
`[α₁, α₂]`, the box side is comparable with `D^u`, and `τ_p` is the corrected kinetic energy. -/
structure BoxScales (u c C α₁ α₂ D : ℝ) (E : ℕ) (r a : ℝ) (X : BoxChoice)
    (τ : (Fin 3 → ℕ) → ℝ) : Prop where
  D_pos : 0 < D
  side_lower : c * D ^ u ≤ E
  side_upper : E ≤ C * D ^ u
  range_le : r ≤ C / D
  alpha_lower : α₁ ≤ D * a
  alpha_upper : D * a ≤ α₂
  choice : X.Admissible c C D E r a
  tau_lower : ∀ q ≠ 0, c * freq E q ^ 2 ≤ τ q
  tau_upper : ∀ q, τ q ≤ freq E q ^ 2
  tau_low : ∀ q ≠ 0, freq E q ≤ X.J / E → freq E q ^ 2 - C / E ^ 2 ≤ τ q

/-- Everything that Section 2 of the paper uses about the vector `Φ`. -/
structure BoxState (u c C α₁ α₂ D : ℝ) (E k : ℕ) (r a : ℝ) (X : BoxChoice)
    (τ : (Fin 3 → ℕ) → ℝ) {N : ℕ} (Φ : H (L := L) N) : Prop
    extends BoxScales u c C α₁ α₂ D E r a X τ where
  k_pos : 0 < k
  side : L = E * k
  density : D = N / L ^ 3
  bosonic : IsBosonic volume Φ
  norm_one : ‖Φ‖ = 1
  invariant : ∀ y : Torus L, translate y Φ = Φ
  displays : PaperBoxDisplays X τ C D E k Φ
  tail : ∀ (q : Fin 3 → ℕ) (b : ℝ), C * D ≤ b →
    configMean ({x | b ≤ countIn (cell L 1 q) x}.indicator fun _ => 1) Φ ≤
      ENNReal.ofReal (C * Real.exp (-(c * b)))

end LandauDrag
