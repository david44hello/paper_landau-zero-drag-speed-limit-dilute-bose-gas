# Cryptographic Timestamp Proof — paper_landau-zero-drag-speed-limit-dilute-bose-gas (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_landau-zero-drag-speed-limit-dilute-bose-gas (v2)`
- **Proof Package Generated:** `2026-12-23 12:35:34 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1d7c3ed979b8a6fcd41b5445aff18bffb161e72ed112667f4cc365f0be3cc321`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 12:35:31 UTC** (signed by DigiCert, serial `0x69198DEA3CB058FC568118FF9E90A174`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 12:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `landau_zero_drag_speed_limit_dilute_bose_gas_v2.pdf` | 482,626 | `1c035ef27a89023e09eac3824fa3010811e7da794785b4b040cbdd3e0fa0e2ea` |
| `landau_zero_drag_speed_limit_dilute_bose_gas_v2_source.zip` | 24,751 | `6984b59bda73414a09bb06528ddfb26cf158edf322d004d671967c552653d467` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1d7c3ed979b8a6fcd41b5445aff18bffb161e72ed112667f4cc365f0be3cc321`) at **`2026-12-23 12:35:31 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `landau_zero_drag_speed_limit_dilute_bose_gas_v2.pdf.tsr` certifies `landau_zero_drag_speed_limit_dilute_bose_gas_v2.pdf` (SHA-256 `1c035ef27a89023e09eac3824fa3010811e7da794785b4b040cbdd3e0fa0e2ea`) at **`2026-12-23 12:35:31 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1d7c3ed979b8a6fcd41b5445aff18bffb161e72ed112667f4cc365f0be3cc321`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `landau_zero_drag_speed_limit_dilute_bose_gas_v2.pdf.ots` certifies `landau_zero_drag_speed_limit_dilute_bose_gas_v2.pdf` (SHA-256 `1c035ef27a89023e09eac3824fa3010811e7da794785b4b040cbdd3e0fa0e2ea`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25563870
- **GitHub:** https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25563870`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_landau-zero-drag-speed-limit-dilute-bose-gas (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `landau_zero_drag_speed_limit_dilute_bose_gas_v2.pdf` and `landau_zero_drag_speed_limit_dilute_bose_gas_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
