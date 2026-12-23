# Cryptographic Timestamp Proof — paper_depolarizing-capacity-quadratic-criterion (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_depolarizing-capacity-quadratic-criterion (v4)`
- **Proof Package Generated:** `2026-12-23 03:19:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `74082b88dc7144eac5f5758b4c3d02722675fa993af260e2efd3b3875d25afce`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:19:24 UTC** (signed by DigiCert, serial `0x381C6118EB385F55452771973FA334AA`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:19 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `depolarizing_capacity_quadratic_criterion_v4_frozen.pdf` | 701,567 | `7db10c7e3d424f69c31821b9aa566e381cdb19abb3b4a1dabcc9b4b7de7541fe` |
| `depolarizing_capacity_quadratic_criterion_v4.tex` | 132,911 | `baf675128b2f2d133aa4442780b58057a2affc3bec76c6fde725e2792c24ee3f` |
| `depolarizing_capacity_quadratic_criterion_v4_source.zip` | 48,186 | `bcd9c13e36ef8c1b4fee18d7173ba3b4a7eb5b2fb67f0bac21ab6a1adac150ff` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `74082b88dc7144eac5f5758b4c3d02722675fa993af260e2efd3b3875d25afce`) at **`2026-12-23 03:19:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `depolarizing_capacity_quadratic_criterion_v4_frozen.pdf.tsr` certifies `depolarizing_capacity_quadratic_criterion_v4_frozen.pdf` (SHA-256 `7db10c7e3d424f69c31821b9aa566e381cdb19abb3b4a1dabcc9b4b7de7541fe`) at **`2026-12-23 03:19:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `74082b88dc7144eac5f5758b4c3d02722675fa993af260e2efd3b3875d25afce`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:19 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `depolarizing_capacity_quadratic_criterion_v4_frozen.pdf.ots` certifies `depolarizing_capacity_quadratic_criterion_v4_frozen.pdf` (SHA-256 `7db10c7e3d424f69c31821b9aa566e381cdb19abb3b4a1dabcc9b4b7de7541fe`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:19 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550554
- **GitHub:** https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550554`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `depolarizing_capacity_quadratic_criterion_v4_frozen.pdf` and `depolarizing_capacity_quadratic_criterion_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
