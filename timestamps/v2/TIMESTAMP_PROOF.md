# Cryptographic Timestamp Proof — paper_relative-elliptic-lehmer-torsion-field (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_relative-elliptic-lehmer-torsion-field (v2)`
- **Proof Package Generated:** `2026-12-23 14:36:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5220c2aaf0c60a4aaebcf0478440e2b9e7c31de1270741ad71518d1d702c8bad`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:36:18 UTC** (signed by DigiCert, serial `0x49B1C39322AF7ECDC6BFA44762BB9DF3`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `relative_elliptic_lehmer_torsion_field_v2_frozen.pdf` | 563,956 | `817cf597a9d7caed292b7375fb5a1aceafb52951a67a6a89f14302faf056c595` |
| `relative_elliptic_lehmer_torsion_field_v2_source.zip` | 22,858 | `e42c343016b7263ded7fe13db1b9572d76e16187f2d89cb64d1cfe3a97225ef3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5220c2aaf0c60a4aaebcf0478440e2b9e7c31de1270741ad71518d1d702c8bad`) at **`2026-12-23 14:36:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `relative_elliptic_lehmer_torsion_field_v2_frozen.pdf.tsr` certifies `relative_elliptic_lehmer_torsion_field_v2_frozen.pdf` (SHA-256 `817cf597a9d7caed292b7375fb5a1aceafb52951a67a6a89f14302faf056c595`) at **`2026-12-23 14:36:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5220c2aaf0c60a4aaebcf0478440e2b9e7c31de1270741ad71518d1d702c8bad`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `relative_elliptic_lehmer_torsion_field_v2_frozen.pdf.ots` certifies `relative_elliptic_lehmer_torsion_field_v2_frozen.pdf` (SHA-256 `817cf597a9d7caed292b7375fb5a1aceafb52951a67a6a89f14302faf056c595`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25568651
- **GitHub:** https://github.com/david44hello/paper_relative-elliptic-lehmer-torsion-field/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25568651`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_relative-elliptic-lehmer-torsion-field/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_relative-elliptic-lehmer-torsion-field`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `relative_elliptic_lehmer_torsion_field_v2_frozen.pdf` and `relative_elliptic_lehmer_torsion_field_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
