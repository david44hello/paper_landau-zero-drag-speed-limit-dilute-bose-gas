# What to read

The proofs are checked by Lean. What a reader has to judge is whether the definitions, the cited inputs and the statements say what the paper and its sources say. The definitions are in `LandauDrag/Defs.lean`, and `LandauDrag/Statements.lean` states the theorems. `RegistryChallenge.lean` holds both in one file that imports Mathlib only, with open proofs. `lake comparator` checks that the library proves exactly these statements.

## The definitions

They are in `LandauDrag/Defs.lean`, in this order.

1. **Wave functions.** `HN μ m` is `L²` of `m` points. `ann` and `cre` remove and add a particle in an orbital. On symmetric functions they are the usual bosonic operators.
2. **The gas.** `Torus L` is the flat torus. An `Interaction` is a hard core or a pair potential. The Hamiltonian is given by its closed quadratic form: `formDomain` is the closure of the smooth symmetric functions with compact support in the allowed set, together with their gradients. A ground vector (`IsGround`) is a normalized minimizer of the form.
3. **Boxes.** The torus is cut into boxes. `BoxBounds` says that the sums of [Hard, Lemma 4.2] and [Soft, Lemma 3.4] are small. All operators act on functions of all `N` particles, and orbitals of a box vanish outside it, so no sum over sectors is needed.
4. **The cited box estimates**, `HardBoxEstimate` and `SoftBoxEstimate`.
5. **The dynamics at fixed volume.** `evolve` is `e^{-itH}`, through the eigenspaces of the Hamiltonian. Its resolvent is compact for every interaction (`CompactEmbed.isCompactOperator_resolvent` in `Targets/CompactEmbed.lean`), so the eigenspaces span the closure of the form domain in `L²`, and all vectors of the theorems lie in it. `jointLaw` is the joint law of energy and total momentum. `fieldOp` is the density field `X(f)`, `weyl` is `W(f)`, and `IsDriven` is the evolution with the moving potential, in integrated form.
6. **The limiting free field** on Fock space, with the dispersion `disp`, the structure factor `struct`, coherent states and the law `poissonSum` of the sum over a Poisson process.
7. **The statements.** `GasEventually` is the iterated limit of the paper: for every small density, for all large tori with density close to it, and for every ground vector. `Theorem11` and `Theorem12` are the two theorems. `ForceLaw`, `SurvivalLaw` and `GroundExists` are the further compared statements.
8. **The other cited inputs**: counts in unit cells, total depletion and energy per particle. `HardInputs` and `SoftInputs` collect the inputs of the two gases.

## The cited inputs

| Lean | Source |
|---|---|
| `HardBoxEstimate` | [Hard, Lemma 4.2], at the larger of the two box scales and with cells of side one, with the choices of (3.4), (3.6), Section 3.3 and (3.25) to (3.27). `g ≥ 0` holds because the scattering solution lies between 0 and 1 |
| `HardCounts` | [Hard, Proposition 2.4], for one site |
| `Depletion`, hard core | [Hard, Corollary 1.2] |
| `HardEnergyBound` | [Hard, (2.11)] with `m = N` |
| `SoftBoxEstimate` | [Soft, Lemma 3.4], at the larger of the two box scales and with cells of side one, with the choices of (3.4), (3.8), (3.10) and (3.11) |
| `SoftCounts` | [Soft, Lemma 2.2], for one unit cell |
| `Depletion`, potential | [Soft, Theorem 1.1] |

The facts about the ground space at fixed volume in [Hard, Lemma 2.1] and [Soft, Section 2.1] are not assumed. `GroundSpaces.lean` states what is needed of them (`HardGroundSpace`, `SoftGroundSpace`), and `Targets/GroundInputs.lean` proves both.

## The proofs

- **The ground space at fixed volume** (`Targets/CompactEmbed.lean`, `Targets/GroundInputs.lean`). A small translation moves a vector of the form domain by at most the size of the translation times the norm of the gradient. So the embedding of the form domain into `L²` is a norm limit of compact averages, and the resolvent is compact.
- **Section 2** (`Targets/Annihil*.lean`, `Targets/BoxNumbers*.lean`, `Targets/Cells*.lean`, `Targets/Linear*.lean`, `Targets/Covariance*.lean`, `Targets/Static*.lean`). The box estimate bounds a quasiparticle operator. After an average over the centre of a test this gives the characteristic function of the density field. The estimates live in units in which the box length is an integer. `Targets/Dilation*.lean` and `Targets/Units.lean` carry the result to healing units.
- **Section 3** (`Targets/Momentum*.lean`, `Targets/Drift*.lean`, `Targets/Current*.lean`). The total depletion gives equality in a Hilbert space inequality. This determines the current on bounded tests of bounded energy.
- **Section 4** (`Targets/Strong*.lean`, `Targets/Part1.lean`). Strong convergence passes through the resolvent and then through all bounded continuous functions of the Hamiltonian.
- **Section 5** (`Targets/Driven*.lean`, `Targets/Work*.lean`, `Targets/Part2*.lean`, `Targets/Survival.lean`). On each step of a finite time mesh the driven state is compared with a segment between two resolvents of Weyl sums. The work identity gives the convergence of the means.
- **Section 6** (`Targets/Drag*.lean`, `Targets/Force*.lean`). The drag law is a computation with the limiting law. For the instantaneous force `Targets/Force.lean` first proves that the mean force on the gas converges, and then computes its limit for long times.
- **The gas limit** is a filter (`GasLimit.lean`). It has no countable base, so limits are not moved through integrals by sequences. Finite meshes and equicontinuity replace dominated convergence.

## Differences from the paper

- The theorems are stated for one ground vector, uniformly. For mixtures the paper uses linearity. This step is not formalized.
- The paper removes the phase of the ground vector on each component of the allowed set. In Lean the theorems are proved for a nonnegative ground vector and then carried to every ground vector by a phase that depends on the configuration (`PhasePair` in `Targets/GroundSpace.lean`).
- For bounded potentials the paper gets the unique positive ground function from positivity improvement. In Lean a bound for the gradient of `log (1 + Ψ²/ε²)` that is uniform in `ε` shows that a nonnegative ground vector `Ψ` is positive almost everywhere, and uniqueness up to a phase follows.
- The integral of the drag law is the angular integral (6.1), as the paper says. The two unit vectors `e₁`, `e₂` complete the direction of the velocity to an orthonormal frame if the velocity is not zero, and the statements hold for every choice of them.
- The scattering length of a bounded potential is defined by the integral equation of the scattering solution. Outside the range of the potential this is the convention of the paper, `1 - a/|x|`. That this solution exists is part of the hypothesis `IsGas`. It is a standard fact and is not proved.
