# Cryptographic Timestamp Proof — paper_trace-zero-gl3-gl4-adelic-image (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_trace-zero-gl3-gl4-adelic-image (v2)`
- **Proof Package Generated:** `2026-12-27 08:50:31 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `de4e7047e1b6d4303a430e7eba9ef8317872d623c18cfd13be5652615830f5fe`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 08:50:25 UTC** (signed by DigiCert, serial `0x2DAF491A656A34E37ED3AB38B82B2C36`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 08:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `trace_zero_gl3_gl4_adelic_image_v2.pdf` | 444,371 | `29aa70360e0ca0ad6d29d7516571159ae81fc18fe604bfa3ea03453bba408b8d` |
| `trace_zero_gl3_gl4_adelic_image_v2.tex` | 28,972 | `cfea0aee476bd8513ce40126cdfd62f21576423a661c5108aaa25d0f024ed18b` |
| `trace_zero_gl3_gl4_adelic_image_v2_source.zip` | 10,526 | `5e6e4fc59707a8716bb961e6ee6c95ea3d90ef4554437a63d28dd2754ed5583e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `de4e7047e1b6d4303a430e7eba9ef8317872d623c18cfd13be5652615830f5fe`) at **`2026-12-27 08:50:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `trace_zero_gl3_gl4_adelic_image_v2.pdf.tsr` certifies `trace_zero_gl3_gl4_adelic_image_v2.pdf` (SHA-256 `29aa70360e0ca0ad6d29d7516571159ae81fc18fe604bfa3ea03453bba408b8d`) at **`2026-12-27 08:50:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `de4e7047e1b6d4303a430e7eba9ef8317872d623c18cfd13be5652615830f5fe`) — **Pending Bitcoin confirmation — submitted 2026-12-27 08:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `trace_zero_gl3_gl4_adelic_image_v2.pdf.ots` certifies `trace_zero_gl3_gl4_adelic_image_v2.pdf` (SHA-256 `29aa70360e0ca0ad6d29d7516571159ae81fc18fe604bfa3ea03453bba408b8d`) — **Pending Bitcoin confirmation — submitted 2026-12-27 08:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25679724
- **GitHub:** https://github.com/david44hello/paper_trace-zero-gl3-gl4-adelic-image/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25679724`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_trace-zero-gl3-gl4-adelic-image/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_trace-zero-gl3-gl4-adelic-image`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_trace-zero-gl3-gl4-adelic-image (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `trace_zero_gl3_gl4_adelic_image_v2.pdf` and `trace_zero_gl3_gl4_adelic_image_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
