# Cryptographic Timestamp Proof — paper_holland-1977-1984-bloch-zygmund (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_holland-1977-1984-bloch-zygmund (v3)`
- **Proof Package Generated:** `2026-12-22 14:52:58 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6a71dd8cb08fd579ff18c8a5ae7e262846a315861a5790c0bf63ef94b472ef17`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 14:52:52 UTC** (signed by DigiCert, serial `0x253B7E27094461CED4246EDA7D5D3D73`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 14:52 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Holland_1977_1984_Bloch_Zygmund_v3.pdf` | 680,542 | `c471f0c744ca23bdca5cac09d7bc2d5d922bf78a3224906df0f45b4e49b64e3d` |
| `Goel_Holland_1977_1984_Bloch_Zygmund_v3.tex` | 128,301 | `5d597bce7fd724ccd1f2b97f428377ba2b643dd09ef4b1183818d8ff267ae09a` |
| `Goel_Holland_1977_1984_Bloch_Zygmund_v3_source.zip` | 39,096 | `b66b9e391506e229fa3d14e41adab2cf9320eeeb6a830c1d812df6e640314e5a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6a71dd8cb08fd579ff18c8a5ae7e262846a315861a5790c0bf63ef94b472ef17`) at **`2026-12-22 14:52:52 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Holland_1977_1984_Bloch_Zygmund_v3.pdf.tsr` certifies `Goel_Holland_1977_1984_Bloch_Zygmund_v3.pdf` (SHA-256 `c471f0c744ca23bdca5cac09d7bc2d5d922bf78a3224906df0f45b4e49b64e3d`) at **`2026-12-22 14:52:52 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6a71dd8cb08fd579ff18c8a5ae7e262846a315861a5790c0bf63ef94b472ef17`) — **Pending Bitcoin confirmation — submitted 2026-12-22 14:52 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Holland_1977_1984_Bloch_Zygmund_v3.pdf.ots` certifies `Goel_Holland_1977_1984_Bloch_Zygmund_v3.pdf` (SHA-256 `c471f0c744ca23bdca5cac09d7bc2d5d922bf78a3224906df0f45b4e49b64e3d`) — **Pending Bitcoin confirmation — submitted 2026-12-22 14:52 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25530994
- **GitHub:** https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25530994`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_holland-1977-1984-bloch-zygmund (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Holland_1977_1984_Bloch_Zygmund_v3.pdf` and `Goel_Holland_1977_1984_Bloch_Zygmund_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
