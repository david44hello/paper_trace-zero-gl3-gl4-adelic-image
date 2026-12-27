# Trace Zero Decides Strong Irreducibility and Full Adelic Image for Non-Self-Dual GL(3) and GL(4)

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/XVVEI.LJSNV  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25679724  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25327848

## Abstract

Let π be a regular algebraic cuspidal automorphic representation of GL_n, with n = 3 or 4, over a totally real or CM field F, and suppose that π is not essentially self-dual. I prove a zero-trace dichotomy: either the good places at which the Frobenius trace vanishes have positive density and every attached Galois representation is induced from a proper open subgroup, or this density is zero and every attached Galois representation is strongly irreducible with connected derived group SL_n. In the second case I determine the simultaneous projective image of the closed commutator subgroup of G_F over the adjoint trace field: outside a finite set of rational primes it is the full product, over the places u of that field, of the integral points of the corresponding forms of PGL_n whose reductions lie in the image of the simply connected cover. At retained primes split completely in a sufficiently large coefficient field, the image on each standard lattice is SL_n(ℤ_ℓ).

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_trace-zero-gl3-gl4-adelic-image/tree/main/lean

## Contents

- `paper/trace_zero_gl3_gl4_adelic_image_v2.pdf`: the paper (v2, 6 pages).
- `paper/trace_zero_gl3_gl4_adelic_image_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 08:50:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981817** (`2026-12-27 08:51:47 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
