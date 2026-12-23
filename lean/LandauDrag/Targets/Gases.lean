-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LandauDrag.GasLimit
public import LandauDrag.GroundSpaces
public import LandauDrag.Targets.Dilation
public import LandauDrag.Targets.GasesTrial
public import LandauDrag.Targets.GasesPotential

@[expose] public section

/-!
# Facts about the two gases along the gas limit

The simple laws in healing units: existence of ground vectors and the ground space, from the facts at
fixed volume, and the energy per particle and the depletion, from the cited inputs.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LandauDrag

namespace GasFacts

/-! ### Healing units -/

theorem healing_pos {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) : 0 < healing ρ a :=
  inv_pos.2 (Real.sqrt_pos.2 (mul_pos hρ ha))

theorem healing_sq {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) : healing ρ a ^ 2 * (ρ * a) = 1 := by
  rw [healing, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

/-- On a torus of positive rescaled side the density and the side are positive. -/
theorem density_pos {ρ a L : ℝ} (ha : 0 < a) (hK : 0 < L / healing ρ a) : 0 < ρ ∧ 0 < L := by
  have h0 : 0 ≤ healing ρ a := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h1 : healing ρ a ≠ 0 := fun h => by rw [h, div_zero] at hK; exact lt_irrefl _ hK
  have h2 : 0 < healing ρ a := lt_of_le_of_ne h0 (Ne.symm h1)
  have h3 : 0 < ρ * a := Real.sqrt_pos.1 (inv_pos.1 h2)
  refine ⟨pos_of_mul_pos_left h3 ha.le, ?_⟩
  have h4 := mul_pos hK h2
  rwa [div_mul_cancel₀ _ h1] at h4

/-- The density in healing units is `(ρ a³)^{-1/2}`. -/
theorem density_healing {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) :
    ρ * healing ρ a ^ 3 = (√(ρ * a ^ 3))⁻¹ := by
  have h1 := healing_pos hρ ha
  have h2 := healing_sq hρ ha
  have h3 : ρ * a ^ 3 = ((ρ * healing ρ a ^ 3)⁻¹) ^ 2 := by
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    calc ρ * a ^ 3 * (ρ * healing ρ a ^ 3) ^ 2 = (healing ρ a ^ 2 * (ρ * a)) ^ 3 := by ring
      _ = 1 := by rw [h2, one_pow]
  rw [h3, Real.sqrt_sq (by positivity), inv_inv]

theorem gas_pos {I : Interaction} {a : ℝ} (hI : IsGas a I) : 0 < a := by
  cases I with
  | hardCore r => exact hI.1
  | potential u =>
    obtain ⟨hu, φ, hφ⟩ := hI
    exact scattering_pos_aux hu hφ

/-- A property of all rescaled gases on large tori holds along the gas limit. -/
theorem gas_of_large {I : Interaction} {a : ℝ} (L₁ : ℝ)
    {P : ∀ (K : ℝ) [Fact (0 < K)] (N : ℕ), Interaction → ℝ → H (L := K) N → Prop}
    (h : ∀ (N : ℕ) (L : ℝ), L₁ ≤ L → ∀ _ : Fact (0 < L / healing (N / L ^ 3) a),
      ∀ Ω : H (L := L / healing (N / L ^ 3) a) N, IsGround (I.rescale (healing (N / L ^ 3) a)) Ω →
        P (L / healing (N / L ^ 3) a) N (I.rescale (healing (N / L ^ 3) a))
          (N / L ^ 3 * healing (N / L ^ 3) a ^ 3) Ω) :
    ∀ᶠ x in gasLimit I a, P x.K x.N x.J x.D x.Ω :=
  (gasEventually_iff I a P).1 ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos, L₁, fun N L hL _ => h N L hL⟩⟩

/-- A ground vector on the physical torus gives one in healing units. -/
theorem exists_ground_healing {I : Interaction} {a L : ℝ} {N : ℕ} [Fact (0 < L)]
    (hℓ : 0 < healing (N / L ^ 3) a) (h : ∃ Ω : H (L := L) N, IsGround I Ω) :
    ∃ _ : Fact (0 < L / healing (N / L ^ 3) a),
      ∃ Ω : H (L := L / healing (N / L ^ 3) a) N,
        IsGround (I.rescale (healing (N / L ^ 3) a)) Ω := by
  have hL : 0 < L := Fact.out
  have hK : Fact (0 < L / healing (N / L ^ 3) a) := ⟨div_pos hL hℓ⟩
  obtain ⟨U, hU, -⟩ := exists_dilation (L := L) hℓ (mul_div_cancel₀ L hℓ.ne').symm I N
  obtain ⟨Ω, hΩ⟩ := h
  exact ⟨hK, U Ω, (hU Ω).1 hΩ⟩

/-- A density close to `ρ` is positive and less than `2 ρ`. -/
theorem density_near {ρ : ℝ} {N : ℕ} {L : ℝ} (hρ : |N / L ^ 3 - ρ| < ρ) :
    0 < (N : ℝ) / L ^ 3 ∧ (N : ℝ) / L ^ 3 < 2 * ρ := by
  have h := abs_lt.1 hρ
  constructor <;> linarith [h.1, h.2]

end GasFacts

open GasFacts

/-- The gas limit is a proper filter if ground vectors exist. -/
theorem GroundExists.neBot {I : Interaction} {a : ℝ} (h : GroundExists I a) :
    (gasLimit I a).NeBot := by
  refine ⟨fun h0 => ?_⟩
  have hmem : (∅ : Set GasPoint) ∈ gasLimit I a := by rw [h0]; exact mem_bot
  obtain ⟨ρ₁, hρ₁, h1⟩ := hmem
  obtain ⟨ρ₂, hρ₂, h2⟩ := h
  set ρ : ℝ := min ρ₁ ρ₂ / 2 with hρdef
  have hmin : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  have hρ : 0 < ρ := half_pos hmin
  have hlt : ρ < min ρ₁ ρ₂ := half_lt_self hmin
  obtain ⟨δ₁, hδ₁, L₁, h1⟩ := h1 ρ hρ (hlt.trans_le (min_le_left _ _))
  obtain ⟨δ₂, hδ₂, L₂, h2⟩ := h2 ρ hρ (hlt.trans_le (min_le_right _ _))
  -- a side `s` with `s³ ρ = 1`
  obtain ⟨s, hs, hs3⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 3 = ρ⁻¹ :=
    ⟨ρ⁻¹ ^ (((3 : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos (inv_pos.2 hρ) _,
      Real.rpow_inv_natCast_pow (inv_pos.2 hρ).le three_ne_zero⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (max L₁ L₂ / s))
  have hm1 : (1 : ℝ) ≤ m := (le_max_left _ _).trans hm
  have hm0 : (0 : ℝ) < m := one_pos.trans_le hm1
  have hL : max L₁ L₂ ≤ m * s := (div_le_iff₀ hs).1 ((le_max_right _ _).trans hm)
  have hdens : ((m ^ 3 : ℕ) : ℝ) / (m * s) ^ 3 = ρ := by
    rw [mul_pow, hs3]
    push_cast
    field_simp
  have hz : |((m ^ 3 : ℕ) : ℝ) / (m * s) ^ 3 - ρ| = 0 := by rw [hdens, sub_self, abs_zero]
  obtain ⟨hK, Ω, hΩ⟩ := h2 (m ^ 3) (m * s) ((le_max_right _ _).trans hL) (hz ▸ hδ₂)
  exact h1 (m ^ 3) (m * s) ((le_max_left _ _).trans hL) (hz ▸ hδ₁)
    ⟨_, hK, m ^ 3, _, _, Ω⟩ ⟨rfl, rfl, rfl, rfl, hΩ⟩

/-- The scattering length of a pair potential is positive. -/
theorem scattering_pos {u φ : (Fin 3 → ℝ) → ℝ} {a : ℝ} (hu : IsPairPotential u)
    (h : IsScattering u φ a) : 0 < a := scattering_pos_aux hu h

/-- The potential energy of a pair potential is measurable and bounded. -/
theorem regular_potential {L : ℝ} [Fact (0 < L)] {N : ℕ} {u : (Fin 3 → ℝ) → ℝ}
    (hu : IsPairPotential u) : (Interaction.potential u).Regular L N := regular_potential_aux hu

/-- The rescaled interactions along the gas limit are regular. -/
theorem eventually_regular {I : Interaction} {a : ℝ} (hI : IsGas a I) :
    ∀ᶠ x in gasLimit I a, x.J.Regular x.K x.N := by
  have ha := gas_pos hI
  refine gas_of_large (P := fun K _ N J _ _ => J.Regular K N) 0 fun N L _ hK Ω _ => ?_
  cases I with
  | hardCore r => exact regular_hardCore _
  | potential u => exact regular_potential (hI.1.scaled (healing_pos (density_pos ha hK.out).1 ha))

theorem groundExists_hard {a : ℝ} (ha : 0 < a) (h : HardGroundSpace) :
    GroundExists (.hardCore a) a := by
  refine ⟨1 / (128 * a ^ 3), by positivity, fun ρ hρ hlt => ⟨ρ, hρ, 4 * a, fun N L hL hN => ?_⟩⟩
  obtain ⟨h1, h2⟩ := density_near hN
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hLF : Fact (0 < L) := ⟨hL0⟩
  refine exists_ground_healing (healing_pos h1 ha) ?_
  -- a grid with `m` points in each direction
  set m : ℕ := ⌊L / (2 * a)⌋₊ with hm
  have hm1 : (m : ℝ) ≤ L / (2 * a) := Nat.floor_le (by positivity)
  have hm2 : L / (2 * a) < m + 1 := Nat.lt_floor_add_one _
  have hm3 : 1 ≤ L / (4 * a) := by rwa [le_div_iff₀ (by positivity), one_mul]
  have hm4 : L / (4 * a) ≤ m := by
    have : L / (2 * a) = 2 * (L / (4 * a)) := by field_simp; ring
    linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hNm : N ≤ m ^ 3 := by
    have h3 : (N : ℝ) < 2 * ρ * L ^ 3 := (div_lt_iff₀ (by positivity)).1 h2
    have h4 : 2 * ρ * L ^ 3 ≤ (L / (4 * a)) ^ 3 := by
      have h5 : (L / (4 * a)) ^ 3 = 2 * (1 / (128 * a ^ 3)) * L ^ 3 := by field_simp; ring
      rw [h5]
      gcongr
    have h6 : (L / (4 * a)) ^ 3 ≤ (m : ℝ) ^ 3 := by gcongr
    have h7 : (N : ℝ) ≤ ((m ^ 3 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h7
  obtain ⟨x, hx⟩ := exists_grid (L := L) (Nat.cast_pos.1 hm0) hNm
  refine exists_isGround_hard ha (h L hLF N a ha (by linarith)).1 (x := x) fun i j hij => ?_
  refine le_trans ?_ (hx i j hij)
  rw [le_div_iff₀ hm0]
  rw [le_div_iff₀ (by positivity)] at hm1
  linarith

theorem groundExists_soft {u : (Fin 3 → ℝ) → ℝ} {a : ℝ} (hu : IsGas a (.potential u))
    (h : SoftGroundSpace) : GroundExists (.potential u) a := by
  refine ⟨1, one_pos, fun ρ hρ _ => ⟨ρ, hρ, 1, fun N L hL hN => ?_⟩⟩
  have hLF : Fact (0 < L) := ⟨one_pos.trans_le hL⟩
  refine exists_ground_healing (healing_pos (density_near hN).1 (gas_pos hu)) ?_
  obtain ⟨-, Ψ, hΨ, -⟩ := h L hLF N u hu.1
  exact ⟨Ψ, hΨ⟩

/-! ### From the inputs to the laws in healing units -/

theorem depletionLaw_of_depletion {I : Interaction} {a : ℝ} (hI : IsGas a I)
    (h : Depletion I a) : DepletionLaw I a := by
  have ha := gas_pos hI
  intro ε hε
  set c : ℝ := 8 / (3 * √Real.pi) with hc
  have hc0 : 0 < c := by have := Real.sqrt_pos.2 Real.pi_pos; positivity
  obtain ⟨ρ₀, hρ₀, h⟩ := h (ε / 4) (by positivity)
  refine (gasEventually_iff I a fun K _ N _ D Ω =>
    |D * (1 - (occMean (constMode K) Ω).toReal / N) - c| < ε).1 ⟨ρ₀, hρ₀, fun ρ hρ hlt => ?_⟩
  obtain ⟨δ, hδ, L₀, h⟩ := h ρ hρ hlt
  -- the ratio of the two roots is close to one
  set η : ℝ := min 1 (ε / (4 * c)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hcont : ContinuousAt (fun t : ℝ => √(ρ * a ^ 3) / √(t * a ^ 3)) ρ := by
    refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  obtain ⟨δ', hδ', hclose⟩ := Metric.continuousAt_iff.1 hcont η hη0
  refine ⟨min δ δ', lt_min hδ hδ', L₀, fun N L hL hN hK Ω hΩ => ?_⟩
  obtain ⟨hN0, hL0⟩ := density_pos ha hK.out
  have hLF : Fact (0 < L) := ⟨hL0⟩
  have hℓ := healing_pos hN0 ha
  obtain ⟨U, hU, -, hocc, -⟩ := exists_dilation (L := L) hℓ (mul_div_cancel₀ L hℓ.ne').symm I N
  have hΦ : IsGround I (U.symm Ω) := (hU _).2 (by rwa [LinearIsometryEquiv.apply_symm_apply])
  have h1 := h N L hL (hN.trans_le (min_le_left _ _)) hLF _ hΦ
  rw [hocc, LinearIsometryEquiv.apply_symm_apply] at h1
  have h2 := hclose (x := N / L ^ 3) (by
    rw [Real.dist_eq]; exact hN.trans_le (min_le_right _ _))
  have hs1 : 0 < √(ρ * a ^ 3) := Real.sqrt_pos.2 (by positivity)
  have hs2 : 0 < √(N / L ^ 3 * a ^ 3) := Real.sqrt_pos.2 (by positivity)
  rw [Real.dist_eq, div_self hs1.ne'] at h2
  set t : ℝ := √(ρ * a ^ 3) / √(N / L ^ 3 * a ^ 3) with ht
  set q : ℝ := 1 - (occMean (constMode (L / healing (N / L ^ 3) a)) Ω).toReal / N with hq
  set X : ℝ := q / √(ρ * a ^ 3) with hX
  have h3 : N / L ^ 3 * healing (N / L ^ 3) a ^ 3 * q = X * t := by
    rw [density_healing hN0 ha, hX, ht]
    field_simp
  change |N / L ^ 3 * healing (N / L ^ 3) a ^ 3 * q - c| < ε
  rw [h3]
  have h4 : |t| ≤ 2 := by
    have h5 := abs_lt.1 (h2.trans_le (min_le_left _ _))
    rw [abs_le]
    constructor <;> linarith [h5.1, h5.2]
  have h5 : c * |t - 1| ≤ ε / 4 := by
    calc c * |t - 1| ≤ c * (ε / (4 * c)) := by
          gcongr
          exact h2.le.trans (min_le_right _ _)
      _ = ε / 4 := by field_simp
  calc |X * t - c| = |(X - c) * t + c * (t - 1)| := by ring_nf
    _ ≤ |(X - c) * t| + |c * (t - 1)| := abs_add_le _ _
    _ = |X - c| * |t| + c * |t - 1| := by rw [abs_mul, abs_mul, abs_of_pos hc0]
    _ ≤ ε / 4 * 2 + ε / 4 := by gcongr
    _ < ε := by linarith

theorem energyLaw_hard {a : ℝ} (ha : 0 < a) (h : HardEnergyBound) :
    EnergyLaw (.hardCore a) a := by
  obtain ⟨α, hα, h⟩ := h
  obtain ⟨C, Dmin, hC, hDmin, h⟩ := h α le_rfl
  refine ⟨C, (gasEventually_iff _ a fun K _ N J _ _ => groundEnergy K J N ≤ C * N).1
    ⟨α ^ 3 / (16 * a ^ 3 * Dmin ^ 2), by positivity, fun ρ hρ hlt => ?_⟩⟩
  -- the length unit `s` with `ρ a s² = α`
  set s : ℝ := √(α / (ρ * a)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : ρ * a * s ^ 2 = α := by
    rw [hs, Real.sq_sqrt (by positivity)]
    field_simp
  have hsD : 4 * a * Dmin ≤ α * s := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    have h1 : ρ * (16 * a ^ 3 * Dmin ^ 2) ≤ α ^ 3 := ((lt_div_iff₀ (by positivity)).1 hlt).le
    have h2 : (α * s) ^ 2 * (ρ * a) = α ^ 3 := by
      calc (α * s) ^ 2 * (ρ * a) = α ^ 2 * (ρ * a * s ^ 2) := by ring
        _ = α ^ 3 := by rw [hs2]; ring
    refine le_of_mul_le_mul_right (a := ρ * a) ?_ (by positivity)
    rw [h2]
    linarith
  refine ⟨ρ / 4, by positivity, 100 * s, fun N L hL hN hK Ω _ => ?_⟩
  obtain ⟨hN0, hL0⟩ := density_pos ha hK.out
  have hLF : Fact (0 < L) := ⟨hL0⟩
  have hℓ := healing_pos hN0 ha
  have hℓ2 := healing_sq hN0 ha
  set d : ℝ := N / L ^ 3 with hd
  have hd1 := abs_lt.1 hN
  -- the integer side
  set M : ℕ := ⌈L / s⌉₊ with hM
  have hM1 : L / s ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < L / s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hy : 100 ≤ L / s := by rwa [le_div_iff₀ hs0]
  have hM100 : 100 ≤ M := by
    have : (100 : ℝ) ≤ M := hy.trans hM1
    exact_mod_cast this
  have hM0 : (0 : ℝ) < M := by linarith
  have hMF : Fact (0 < (M : ℝ)) := ⟨hM0⟩
  -- the length unit
  set σ : ℝ := L / M with hσ
  have hσ0 : 0 < σ := by positivity
  have hLσ : L = σ * M := by rw [hσ]; field_simp
  have hσ1 : σ ≤ s := by
    rw [hσ, div_le_iff₀ hM0]
    rw [div_le_iff₀ hs0] at hM1
    linarith
  have hσ2 : 100 / 101 * s ≤ σ := by
    rw [hσ, le_div_iff₀ hM0]
    have h1 : (M : ℝ) ≤ 101 / 100 * (L / s) := by linarith
    calc 100 / 101 * s * M ≤ 100 / 101 * s * (101 / 100 * (L / s)) := by gcongr
      _ = L := by field_simp
  have hD : (N : ℝ) / (M : ℝ) ^ 3 = d * σ ^ 3 := by
    rw [hd, hσ]; field_simp
  have hDr : (N : ℝ) / (M : ℝ) ^ 3 * (a / σ) = d * a * σ ^ 2 := by
    rw [hD]; field_simp
  have hsq1 : σ ^ 2 ≤ s ^ 2 := by gcongr
  have hsq2 : 9 / 10 * s ^ 2 ≤ σ ^ 2 := by
    calc 9 / 10 * s ^ 2 ≤ (100 / 101 * s) ^ 2 := by nlinarith [sq_nonneg s]
      _ ≤ σ ^ 2 := by gcongr
  have hlow : α / 2 ≤ d * a * σ ^ 2 := by
    calc α / 2 = 1 / 2 * (ρ * a * s ^ 2) := by rw [hs2]; ring
      _ ≤ (3 / 4 * ρ) * a * (9 / 10 * s ^ 2) := by
          have : 0 < ρ * a * s ^ 2 := by positivity
          nlinarith
      _ ≤ d * a * σ ^ 2 := by
          gcongr
          linarith [hd1.1]
  have hup : d * a * σ ^ 2 ≤ 2 * α := by
    calc d * a * σ ^ 2 ≤ (2 * ρ) * a * s ^ 2 := by
          gcongr
          linarith [hd1.2]
      _ = 2 * α := by rw [← hs2]; ring
  have hDge : Dmin ≤ (N : ℝ) / (M : ℝ) ^ 3 := by
    have h1 : (N : ℝ) / (M : ℝ) ^ 3 = d * a * σ ^ 2 * (σ / a) := by rw [hD]; field_simp
    rw [h1]
    calc Dmin ≤ α / 2 * ((1 / 2 * s) / a) := by
          have h2 : α / 2 * ((1 / 2 * s) / a) = α * s / (4 * a) := by field_simp; ring
          rw [h2, le_div_iff₀ (by positivity)]
          linarith
      _ ≤ d * a * σ ^ 2 * (σ / a) := by
          gcongr
          linarith
  have hE := h M N (a / σ) hMF hM100 hDge (by rw [hDr]; exact ⟨hlow, hup⟩)
  rw [hDr] at hE
  have e1 := groundEnergy_rescale (L := L) (K := M) hσ0 hLσ (.hardCore a) N
  have e2 := groundEnergy_rescale (L := L) (K := L / healing d a) hℓ
    (mul_div_cancel₀ L hℓ.ne').symm (.hardCore a) N
  have e1' : groundEnergy (M : ℝ) (.hardCore (a / σ)) N =
      σ ^ 2 * groundEnergy L (.hardCore a) N := e1
  rw [e1'] at hE
  rw [e2]
  have h5 : groundEnergy L (.hardCore a) N ≤ C * (d * a) * N := by
    refine le_of_mul_le_mul_left (a := σ ^ 2) ?_ (by positivity)
    calc σ ^ 2 * groundEnergy L (.hardCore a) N ≤ C * (d * a * σ ^ 2) * N := hE
      _ = σ ^ 2 * (C * (d * a) * N) := by ring
  calc healing d a ^ 2 * groundEnergy L (.hardCore a) N
      ≤ healing d a ^ 2 * (C * (d * a) * N) := by gcongr
    _ = healing d a ^ 2 * (d * a) * (C * N) := by ring
    _ = C * N := by rw [hℓ2, one_mul]

/-- For a bounded potential the constant function gives the energy bound. -/
theorem energyLaw_soft {u : (Fin 3 → ℝ) → ℝ} {a : ℝ} (hu : IsGas a (.potential u)) :
    EnergyLaw (.potential u) a := by
  have ha := gas_pos hu
  refine ⟨(∫ v, u v) / a, gas_of_large
    (P := fun K _ N J _ _ => groundEnergy K J N ≤ (∫ v, u v) / a * N) 0 fun N L _ hK Ω _ => ?_⟩
  obtain ⟨hN0, hL0⟩ := density_pos ha hK.out
  have hℓ := healing_pos hN0 ha
  have hℓ2 := healing_sq hN0 ha
  have h1 := groundEnergy_potential_le (L := L / healing (N / L ^ 3) a) (N := N) (hu.1.scaled hℓ)
  set ℓ : ℝ := healing (N / L ^ 3) a with hℓdef
  have h2 : ∫ v, scaled u ℓ v = ℓ⁻¹ * ∫ v, u v := by
    simp only [scaled]
    rw [integral_const_mul, Measure.integral_comp_smul, Module.finrank_fin_fun,
      abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc]
    congr 1
    field_simp
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  have h3 : ℓ ^ 2 * N = L ^ 3 / a := by
    field_simp at hℓ2 ⊢
    linarith
  calc (N : ℝ) ^ 2 / (L / ℓ) ^ 3 * (ℓ⁻¹ * ∫ v, u v)
      = ℓ ^ 2 * N * (N / L ^ 3) * ∫ v, u v := by field_simp
    _ = (∫ v, u v) / a * N := by rw [h3]; field_simp

theorem groundLaw_hard {a : ℝ} (ha : 0 < a) (h : HardGroundSpace) :
    GroundLaw (.hardCore a) a := by
  refine gas_of_large (P := fun K _ N J _ Ω => HasModulus J Ω) (3 * a) fun N L hL hK Ω hΩ => ?_
  have hℓ := healing_pos (density_pos ha hK.out).1 ha
  have h1 : 2 * (a / healing (N / L ^ 3) a) < L / healing (N / L ^ 3) a := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by linarith) hℓ
  obtain ⟨hc, hm⟩ := h _ hK N _ (div_pos ha hℓ) h1
  exact ⟨hc, hm Ω hΩ⟩

theorem groundLaw_soft {u : (Fin 3 → ℝ) → ℝ} {a : ℝ} (hu : IsGas a (.potential u))
    (h : SoftGroundSpace) : GroundLaw (.potential u) a := by
  have ha := gas_pos hu
  refine gas_of_large (P := fun K _ N J _ Ω => HasModulus J Ω) 0 fun N L _ hK Ω hΩ => ?_
  have hℓ := healing_pos (density_pos ha hK.out).1 ha
  obtain ⟨hc, Ψ, hΨ, hpos, huniq⟩ := h _ hK N _ (hu.1.scaled hℓ)
  obtain ⟨θ, hθ, rfl⟩ := huniq Ω hΩ
  refine ⟨hc, Ψ, ⟨hΨ, ?_⟩, ?_⟩
  · filter_upwards [hpos] with y hy
    exact ⟨hy.1.le, hy.2⟩
  · filter_upwards [Lp.coeFn_smul θ Ψ] with y hy
    rw [hy, Pi.smul_apply, norm_smul, hθ, one_mul]

end LandauDrag
