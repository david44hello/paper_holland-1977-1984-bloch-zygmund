# Resolution of Holland’s problems on Bloch functions and singular Zygmund measures

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Paper & Registry (v3)

- **Focused paper (v3, 20 pages):** [paper/Goel_Holland_1977_1984_Bloch_Zygmund_v3.pdf](paper/Goel_Holland_1977_1984_Bloch_Zygmund_v3.pdf)
- **Public LaTeX source (v3):** [paper/Goel_Holland_1977_1984_Bloch_Zygmund_v3.tex](paper/Goel_Holland_1977_1984_Bloch_Zygmund_v3.tex)
- **Permanent record:** https://mathpreprints.org/KMIYI.QGPOM
- **Hexagon:** https://hexagonmath.org/2611.01351
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24642949
- **Zenodo (v3):** https://doi.org/10.5281/zenodo.25530994
- **Expanded companion (v2, 79 pages, tag `expanded-v2`):** [paper/expanded/Goel_Holland_1977_1984_Bloch_Zygmund_expanded_v2.pdf](paper/expanded/Goel_Holland_1977_1984_Bloch_Zygmund_expanded_v2.pdf) · [Hexagon](https://hexagonmath.org/2611.01352) · [Zenodo (all versions)](https://doi.org/10.5281/zenodo.24642945) · [permanent record](https://mathpreprints.org/FGCCZ.WNDZQ)
- **Cryptographic timestamp proofs:** [timestamps](https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/tree/main/timestamps)

The focused paper and its expanded companion share Theorems 1.1–1.3 and Sections 2–5. Sections 6–10 of the expanded companion are not formalized in Lean; page references in the proof maps use the November 29, 2026 v1.00 editions.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/tree/v1.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-11-29-000094` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000094&version=1 registers 3 selected statements, namely Theorems 1.1, 1.2, and 1.3, on tag https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/tree/v1.01/lean ). All 36 checked statements (Theorems 1.1–1.3, Proposition 5.5, and supporting statements) are proved unconditionally using only Lean's three standard axioms.

## What is in this repository

- `paper/` — frozen PDF and standalone LaTeX source for version v3 (`Goel_Holland_1977_1984_Bloch_Zygmund_v3.pdf`, `Goel_Holland_1977_1984_Bloch_Zygmund_v3.tex`).
- [lean/](lean/) — Lean 4 proofs (pinned at tag [`v1.00`](https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/tree/v1.00/lean)), reading guide, and verification command.
- [comparator/](comparator/) — independently written statements and configurations for comparing them with the proofs.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## Licensing

- `paper/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/blob/main/timestamps/v2/SHA256SUMS.txt) (148 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:28:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 14:52:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`expanded-v2`** — [`timestamps/expanded-v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/blob/main/timestamps/expanded-v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/blob/main/timestamps/expanded-v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 22:30:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981359** (`2026-12-23 23:27:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
