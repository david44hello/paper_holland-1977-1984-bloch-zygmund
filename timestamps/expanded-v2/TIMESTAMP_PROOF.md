# Cryptographic Timestamp Proof — paper_holland-1977-1984-bloch-zygmund (expanded-v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_holland-1977-1984-bloch-zygmund (expanded-v2)`
- **Proof Package Generated:** `2026-12-23 22:30:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3c20b8c3dd98cdfc1fe8128c5d55642a24dbe43f46d280e52fed17b088efe2a9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 22:30:20 UTC** (signed by DigiCert, serial `0x6075298D7F98F6935D6A4A0672A0D552`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 22:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Holland_1977_1984_Bloch_Zygmund_expanded_v2.pdf` | 1,337,463 | `7908a2dc8ecc650cc14c3fd0d3e25bd33f3ce85ac36dbca9aa275ddfa89d98af` |
| `Goel_Holland_1977_1984_Bloch_Zygmund_expanded_v2.tex` | 508,644 | `fc829cf2892787a31cdf395311d9bc4b627560ddbd8d55f377f2123424d1c451` |
| `Goel_Holland_1977_1984_Bloch_Zygmund_expanded_v2_source.zip` | 153,770 | `342ca99f6f3fcd1b75fabfd7fe24cb6de67c90e29c3e7b45ea27a2ecce0c2997` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3c20b8c3dd98cdfc1fe8128c5d55642a24dbe43f46d280e52fed17b088efe2a9`) at **`2026-12-23 22:30:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Holland_1977_1984_Bloch_Zygmund_expanded_v2.pdf.tsr` certifies `Goel_Holland_1977_1984_Bloch_Zygmund_expanded_v2.pdf` (SHA-256 `7908a2dc8ecc650cc14c3fd0d3e25bd33f3ce85ac36dbca9aa275ddfa89d98af`) at **`2026-12-23 22:30:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3c20b8c3dd98cdfc1fe8128c5d55642a24dbe43f46d280e52fed17b088efe2a9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Holland_1977_1984_Bloch_Zygmund_expanded_v2.pdf.ots` certifies `Goel_Holland_1977_1984_Bloch_Zygmund_expanded_v2.pdf` (SHA-256 `7908a2dc8ecc650cc14c3fd0d3e25bd33f3ce85ac36dbca9aa275ddfa89d98af`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25582408
- **GitHub:** https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/tree/expanded-v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25582408`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/tree/expanded-v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Holland_1977_1984_Bloch_Zygmund_expanded_v2.pdf` and `Goel_Holland_1977_1984_Bloch_Zygmund_expanded_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
