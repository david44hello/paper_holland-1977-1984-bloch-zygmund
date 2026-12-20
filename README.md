# Resolution of Holland’s problems on Bloch functions and singular Zygmund measures

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Paper & Registry (v2, December 20, 2026)

- **Focused paper (v2, 20 pages):** [paper/Goel_Holland_1977_1984_Bloch_Zygmund_v2.pdf](paper/Goel_Holland_1977_1984_Bloch_Zygmund_v2.pdf)
- **Public LaTeX source (v2):** [paper/Goel_Holland_1977_1984_Bloch_Zygmund_v2.tex](paper/Goel_Holland_1977_1984_Bloch_Zygmund_v2.tex)
- **Hexagon:** https://hexagonmath.org/2611.01351
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24642949
- **Zenodo (v2):** https://doi.org/10.5281/zenodo.25457786
- **Expanded companion:** https://doi.org/10.5281/zenodo.24642945
- **Palomar Registry (`PALOMAR-2026-11-29-000094` v1):** https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000094&version=1 (anchored at tag [`v1.01`](https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/tree/v1.01/lean))
- **Cryptographic timestamp proofs:** [timestamps](https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/tree/main/timestamps)

Version v2 standardizes the front-page Lean verification wording and public chronology; the mathematics and Lean 4 formalization are unchanged. The focused paper and its expanded companion share Theorems 1.1–1.3; page references in the proof maps use the November 29, 2026 v1.00 editions.

## What is in this repository

- `paper/` — frozen PDF and standalone LaTeX source for version v2 (`Goel_Holland_1977_1984_Bloch_Zygmund_v2.pdf`, `Goel_Holland_1977_1984_Bloch_Zygmund_v2.tex`).
- [lean/](lean/) — Lean 4 proofs (pinned at tag [`v1.00`](https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund/tree/v1.00/lean)), reading guide, and verification command.
- [comparator/](comparator/) — independently written statements and configurations for comparing them with the proofs.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## Licensing

- `paper/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (148 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:28:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
