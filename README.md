# Quantum Mechanics Proves Landau's Zero-Drag Speed Limit in a Dilute Bose Gas

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/YPXQW.WFLXA  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25610967  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25440939

## Abstract

We derive Landau's threshold for drag on a moving obstacle from the many-body Schrodinger evolution of a three-dimensional Bose gas at zero temperature. We treat hard spheres and fixed bounded nonnegative radial interactions of finite range and positive scattering length. Taking the thermodynamic limit before the dilute limit, we prove convergence of real-time density fluctuations on the healing scale to the free field with Bogoliubov dispersion. A smooth localized potential of fixed strength in fluctuation units produces a coherent state. We obtain the joint distribution of transferred energy and momentum and prove convergence of their means. Taking long times last gives the drag law and the instantaneous limiting force. For a uniformly moving profile of nonzero integral, the power vanishes at and below the sound speed 4*sqrt(pi*rho*a) and is positive above it. For such a profile at the sound speed the mean energy remains bounded while the ground-state survival probability decays by a power law.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas/tree/main/lean (Theorems 1.1 and 1.2, the limit of the instantaneous force in Section 6, and the survival probability of the ground space in Section 5, each for hard spheres and for bounded potentials, stated as eleven theorems and checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000091&version=1). They are proved using only Lean's three standard axioms and estimates for the ground state from two preprints, which are taken as hypotheses: Lemma 4.2, Proposition 2.4, Corollary 1.2, and the energy bound (2.11) of [12] for hard spheres, and Lemmas 2.2 and 3.4 and Theorem 1.1 of [13] for bounded potentials. What the proofs need of Lemma 2.1 of [12] and Section 2.1 of [13], on the ground space at fixed volume, is proved in Lean. No step of this paper is assumed. The existence of ground states along the gas limit is among the eleven theorems, and it uses none of the estimates. The theorems are stated for every ground vector, uniformly. For mixtures of ground vectors they follow by linearity, and this step is not in Lean. For bounded potentials the existence of the zero-energy scattering solution is standard and is not proved in Lean. Further statements of Section 6.1, among them the behavior of the power just above the speed of sound, the constant term in Section 6.2, and Section 6.3 are not formalized.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_landau-zero-drag-speed-limit-dilute-bose-gas/

## Contents

- `paper/landau_zero_drag_speed_limit_dilute_bose_gas_v3.pdf`: the paper (v3, 16 pages).
- `paper/landau_zero_drag_speed_limit_dilute_bose_gas_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 06:24:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980892** (`2026-12-20 06:34:22 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas/blob/main/timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 12:35:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 19:30:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981470** (`2026-12-24 20:16:43 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
