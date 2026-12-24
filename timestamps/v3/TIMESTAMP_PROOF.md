# Cryptographic Timestamp Proof — paper_landau-zero-drag-speed-limit-dilute-bose-gas (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_landau-zero-drag-speed-limit-dilute-bose-gas (v3)`
- **Proof Package Generated:** `2026-12-24 19:30:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3a202aafb3484ffaf05b2bda721aa12ecbc6c2f1bfe49d2896a0009f005cb28d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 19:30:21 UTC** (signed by DigiCert, serial `0x4F60909A4A4C6704928F0E261B9E9A06`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 19:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `landau_zero_drag_speed_limit_dilute_bose_gas_v3.pdf` | 478,731 | `cea032323ca708ad019c44847fe2a2111865a7308729f98c7e076b402ca48f15` |
| `landau_zero_drag_speed_limit_dilute_bose_gas_v3.tex` | 65,994 | `bb48fcbc2a697c7bfc1829aaf08ac29bf444892badb8a0142ab7f19d3c8a3f43` |
| `landau_zero_drag_speed_limit_dilute_bose_gas_v3_source.zip` | 24,337 | `4c4a220e97c17474f93e19fc50e1dc6ca50c711932c3eb9ecd07376e2870f4bc` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3a202aafb3484ffaf05b2bda721aa12ecbc6c2f1bfe49d2896a0009f005cb28d`) at **`2026-12-24 19:30:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `landau_zero_drag_speed_limit_dilute_bose_gas_v3.pdf.tsr` certifies `landau_zero_drag_speed_limit_dilute_bose_gas_v3.pdf` (SHA-256 `cea032323ca708ad019c44847fe2a2111865a7308729f98c7e076b402ca48f15`) at **`2026-12-24 19:30:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3a202aafb3484ffaf05b2bda721aa12ecbc6c2f1bfe49d2896a0009f005cb28d`) — **Pending Bitcoin confirmation — submitted 2026-12-24 19:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `landau_zero_drag_speed_limit_dilute_bose_gas_v3.pdf.ots` certifies `landau_zero_drag_speed_limit_dilute_bose_gas_v3.pdf` (SHA-256 `cea032323ca708ad019c44847fe2a2111865a7308729f98c7e076b402ca48f15`) — **Pending Bitcoin confirmation — submitted 2026-12-24 19:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25610967
- **GitHub:** https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25610967`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_landau-zero-drag-speed-limit-dilute-bose-gas`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error _ssl.c:984: The handshake operation timed out>))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `landau_zero_drag_speed_limit_dilute_bose_gas_v3.pdf` and `landau_zero_drag_speed_limit_dilute_bose_gas_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
