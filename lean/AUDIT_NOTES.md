# Notes on the audit

- `AUDIT.md` is written by `python3 scripts/audit.py --markdown` from Lean's own axiom reports. Every theorem of `CLAIM_MAP.tsv` depends on `propext`, `Classical.choice` and `Quot.sound` only.
- **The cited inputs are hypotheses.** An axiom report does not show them. Eight of the eleven main theorems have `HardInputs a` or `SoftInputs u a` in their statements, and `WHAT_TO_READ.md` lists the sources. The other three, `threshold_physical`, `ground_exists_hard` and `ground_exists_soft`, have no cited input. The comparator also compares nine short lemmas that definitions need. They have none either. The other theorems of `CLAIM_MAP.tsv` have the hypotheses that their rows name. Each input is a proposition about the objects defined in `LandauDrag/Defs.lean`. If an input for one gas were false, the theorems for this gas that have it as a hypothesis would say nothing. Whether they agree with the sources is a question for the reader.
- **Values that Lean fills in.** In Lean an integral or a sum that does not converge is 0, and so is the class in `L²` (`toL2`) of a function that is not square integrable. The table says for the main places why this does not happen here.

| Value | Where | Why it is a real value |
|---|---|---|
| Series of `evolve` | evolution of the gas | It converges for every vector: `hasSum_evolve`. The resolvent is compact: `CompactEmbed.isCompactOperator_resolvent`. So for vectors in the closure of the form domain the eigenspaces give back the vector: `hasSum_energySpace`. |
| `jointLaw` | joint law of energy and momentum | It is a sum of point masses. The resolvent is compact, so the joint projections of a vector in the closure of the form domain add up to the vector: `Evo.hasSum_joint`. |
| `periodize` | periodised tests | For a test the sum has finitely many terms at each point: `StaticProof.summable_periodize`. |
| `mulVec`, `fieldOp`, `weyl` | multiplication operators | The multipliers of tests are continuous on a compact space, so the product is square integrable: `Evo.mulVec_memLp`. |
| `oneParticle` | one-particle vectors | `√S` is at most one and the transform of a test is square integrable: `FreeFourier.memLp_sqrt_struct_mul`. |
| `amplitude` | coherent state of the driven gas | `DrivenProof.memLp_ampT`. |
| Series of `freeWeyl` | field exponential | It converges on coherent states, and the vacuum is one: `hasSum_freeWeyl_coherentState`. |
| Integrals of `IsDriven` | driven state | The vectors are continuous in time by definition. The state exists: `exists_driven`, and this is the first part of `Theorem11Part2`. |
| Means of energy and momentum | Theorems 1.1 and 1.2 | The statements contain the integrability of each energy and each momentum whose mean they use. |
| Total mass of `intensity` | `SurvivalLaw`, `poissonSum` | It is finite: `Drag.isFiniteMeasure_intensity`. |
| Derivative in `ForceLaw` | instantaneous force | The statement is `HasDerivAt`, so the derivative exists. |
| Integrals of `dragPower`, `dragForce` | Theorem 1.2 | The integrands are continuous on bounded intervals. |
| `groundEnergy` | Hamiltonian | The form is nonnegative, and the infimum is attained in a ground vector. |

- **Small tori and small densities.** The theorems speak about all large tori with a density close to a given positive density. So the divisions by the volume, the density and the healing length are by positive numbers.
- **`v = 0`.** Theorem 1.2 allows it: `IsFrame` then only asks for two orthogonal unit vectors, and power and force vanish.
- **Not formalized:** the step to mixtures of ground states (Section 1.4), the behaviour of the power just above the speed of sound, the force for radial profiles, the energy bound and the exact vanishing of momentum and force at rest, and the formula for the power supplied during the motion (Section 6.1), the constant term in the logarithmic growth of the number of excitations at the speed of sound (Section 6.2), and the fluctuations of the transferred energy and momentum (Section 6.3).
