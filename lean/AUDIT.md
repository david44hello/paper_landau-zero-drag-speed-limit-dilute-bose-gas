# Kernel axiom audit

Lean reported dependencies for 32 distinct declarations in 32 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `LandauDrag.CompactEmbed.isCompactOperator_resolvent` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.GroundInputs.hardGroundSpace` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.GroundInputs.softGroundSpace` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.StrongLim.funcH` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.cosine_memLp` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.cutFun_spec` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.drift_limit` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.force_hard` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.force_soft` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.gasLaws_hard` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.gasLaws_soft` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.ground_exists_hard` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.ground_exists_soft` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.isClosed_energySpace` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.isClosed_momentumSpace` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.measurableSet_cell` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.measurable_countIn` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.measurePreserving_relabel` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.momMass_le` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.momMass_tight` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.momentum_identity` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.saturation` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.survival_hard` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.survival_soft` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.tensorFun_spec` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.tensor_memLp` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.theorem_1_1_hard` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.theorem_1_1_soft` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.theorem_1_2_hard` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.theorem_1_2_soft` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.threshold_physical` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `LandauDrag.work_identity` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
