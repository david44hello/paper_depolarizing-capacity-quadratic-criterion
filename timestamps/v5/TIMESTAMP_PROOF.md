# Cryptographic Timestamp Proof — paper_depolarizing-capacity-quadratic-criterion (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_depolarizing-capacity-quadratic-criterion (v5)`
- **Proof Package Generated:** `2026-12-24 05:06:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cae2b5862818e5bb6f7db0551d3fac64f6e0efc05d10b44a2c4ce85c0e1add42`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 05:06:12 UTC** (signed by DigiCert, serial `0x625E0DC5DD95CF3D196CB47F549647B6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 05:06 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `depolarizing_capacity_quadratic_criterion_v5.pdf` | 723,495 | `d51a8a9797965cbc9d371b6aac50fdc6726138c223d958e4569066979f903134` |
| `depolarizing_capacity_quadratic_criterion_v5.tex` | 132,437 | `520c01d47ee084eaf77b4872983b4fd774a3ebf464830af06b11f5ce852f3cdf` |
| `depolarizing_capacity_quadratic_criterion_v5_source.zip` | 47,915 | `d87f0c588868c147d07cb06308a53bc888ac3bfa7619ac7d47babfb9858877e5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cae2b5862818e5bb6f7db0551d3fac64f6e0efc05d10b44a2c4ce85c0e1add42`) at **`2026-12-24 05:06:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `depolarizing_capacity_quadratic_criterion_v5.pdf.tsr` certifies `depolarizing_capacity_quadratic_criterion_v5.pdf` (SHA-256 `d51a8a9797965cbc9d371b6aac50fdc6726138c223d958e4569066979f903134`) at **`2026-12-24 05:06:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cae2b5862818e5bb6f7db0551d3fac64f6e0efc05d10b44a2c4ce85c0e1add42`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `depolarizing_capacity_quadratic_criterion_v5.pdf.ots` certifies `depolarizing_capacity_quadratic_criterion_v5.pdf` (SHA-256 `d51a8a9797965cbc9d371b6aac50fdc6726138c223d958e4569066979f903134`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25567425
- **GitHub:** https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/tree/v5
- **Wayback Machine** (`https://zenodo.org/records/25567425`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_depolarizing-capacity-quadratic-criterion (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `depolarizing_capacity_quadratic_criterion_v5.pdf` and `depolarizing_capacity_quadratic_criterion_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
