# Cryptographic Timestamp Proof — paper_landau-zero-drag-speed-limit-dilute-bose-gas (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_landau-zero-drag-speed-limit-dilute-bose-gas (v1)`
- **Proof Package Generated:** `2026-12-20 06:24:52 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `489a0a5206540c900905b5442bc5e1cbb24b59fd403f5caf60c1a00a061df493`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 06:24:46 UTC** (signed by DigiCert, serial `0x1B213ADAD702F80B204C51D192F0B128`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 06:24 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `landau_zero_drag_speed_limit_dilute_bose_gas_v1.pdf` | 476,137 | `877ec908e5f9c2a4429aaeb28020c01ae99444307432cda814dbcf9bba30f7d7` |
| `landau_zero_drag_speed_limit_dilute_bose_gas_v1_source.zip` | 24,122 | `6032d3f164eba239e5ce1c6115b1c1b5bdc6b28a48b1b4061f9cc38ea91ff93f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `489a0a5206540c900905b5442bc5e1cbb24b59fd403f5caf60c1a00a061df493`) at **`2026-12-20 06:24:46 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `landau_zero_drag_speed_limit_dilute_bose_gas_v1.pdf.tsr` certifies `landau_zero_drag_speed_limit_dilute_bose_gas_v1.pdf` (SHA-256 `877ec908e5f9c2a4429aaeb28020c01ae99444307432cda814dbcf9bba30f7d7`) at **`2026-12-20 06:24:46 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `489a0a5206540c900905b5442bc5e1cbb24b59fd403f5caf60c1a00a061df493`) — **Pending Bitcoin confirmation — submitted 2026-12-20 06:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `landau_zero_drag_speed_limit_dilute_bose_gas_v1.pdf.ots` certifies `landau_zero_drag_speed_limit_dilute_bose_gas_v1.pdf` (SHA-256 `877ec908e5f9c2a4429aaeb28020c01ae99444307432cda814dbcf9bba30f7d7`) — **Pending Bitcoin confirmation — submitted 2026-12-20 06:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25440940
- **GitHub:** https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25440940`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_landau-zero-drag-speed-limit-dilute-bose-gas (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `landau_zero_drag_speed_limit_dilute_bose_gas_v1.pdf` and `landau_zero_drag_speed_limit_dilute_bose_gas_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
