<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000091](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000091&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_landau-zero-drag-speed-limit-dilute-bose-gas/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Quantum Mechanics Proves Landau's Zero-Drag Speed Limit in a Dilute Bose Gas

This folder proves Theorems 1.1 and 1.2 of the paper from cited results of two other papers. The theorems are proved for hard spheres and for fixed bounded nonnegative radial pair potentials of finite range that are not almost everywhere zero. The paper's link is on the front page of this repository.

- **What is assumed.** The proofs use estimates for the ground state from two preprints of October 5, 2026: [Hard], *Quantum depletion and momentum distribution in the dilute hard-sphere Bose gas*, and [Soft], *Quantum depletion for fixed bounded repulsive potentials*. They are four statements for hard spheres (`HardInputs`) and three for bounded potentials (`SoftInputs`). Each compared theorem about the gas, except the two on the existence of ground vectors, has those for its interaction as a visible hypothesis. They are not proved here, and they are not declared as axioms.
- **What is proved.** First, the facts about the ground space at fixed volume: the resolvent of the Hamiltonian is compact, for hard spheres the modulus of a ground vector is a ground vector, and for bounded potentials the ground vector is positive almost everywhere and unique, up to a phase. Second, the arguments that lead from the cited estimates to the two theorems for one ground vector: the Gaussian law of the density field in the ground state (Proposition 2.1, characteristic function and second moment of `X(f)`), the current (Proposition 3.2), the convergence of the dynamics (Proposition 4.1), the driven state, the control of the work, and the drag law. All proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **The objects are the real ones:** `N` particles on a flat torus, the closed quadratic form of the Hamiltonian, its ground vectors, the evolution, the joint law of energy and total momentum, and the iterated limit of the paper (first a large torus at fixed density, then small density).
- **Two more sentences of the abstract are proved:** the limit of the instantaneous force (`force_hard`, `force_soft`) and the survival probability of the ground space with its exponent at the speed of sound (`survival_hard`, `survival_soft`), which is a power law for a profile with nonzero integral.
- **The theorems are not empty.** `ground_exists_hard` and `ground_exists_soft` prove that ground vectors exist in the gas limit. They use none of the cited inputs.
- **Not formalized:** the step from one ground vector to mixtures of ground vectors, the behaviour of the power just above the speed of sound, the force for radial profiles, the energy bound and the exact vanishing of momentum and force at rest, and the formula for the power supplied during the motion (Section 6.1), the constant term in the logarithmic growth of the number of excitations at the speed of sound (Section 6.2), and the fluctuations of the transferred energy and momentum (Section 6.3).

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` lists the results with their Lean theorems. The one file with open proofs is `RegistryChallenge.lean`. It states the main theorems for an independent check with `lake comparator`.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports with `AUDIT.md`. It ends with `PASS Build, source scan and mapped declaration audit.` The comparator checks that the library proves exactly the statements of `RegistryChallenge.lean`. It ends with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
