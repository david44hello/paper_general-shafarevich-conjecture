# Cryptographic Timestamp Proof — paper_general-shafarevich-conjecture (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_general-shafarevich-conjecture (v2)`
- **Proof Package Generated:** `2026-12-23 09:56:57 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e9c7abd47a95e4b4723cd080d18ef372a0e59c2b0ef4f27993c1ba6488188bab`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 09:56:55 UTC** (signed by DigiCert, serial `0x05A5EC947012BC18776B01F55DDBD6A1`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 09:56 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `general_shafarevich_conjecture_v2_frozen.pdf` | 876,690 | `33a9ae8fd1f1737cf3ae2456318c8b5ba122e8902c769bcb4003e2d145b6d1fe` |
| `general_shafarevich_conjecture_v2.tex` | 199,983 | `235d8b21e45067875632677e8aa513380f46dff7c377e98ee47133039db041dd` |
| `general_shafarevich_conjecture_v2_source.zip` | 56,712 | `cf3a87a68e1def50488a29bc8d16cf45121a1674a03bbd39a4e675b857cb74b7` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e9c7abd47a95e4b4723cd080d18ef372a0e59c2b0ef4f27993c1ba6488188bab`) at **`2026-12-23 09:56:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `general_shafarevich_conjecture_v2_frozen.pdf.tsr` certifies `general_shafarevich_conjecture_v2_frozen.pdf` (SHA-256 `33a9ae8fd1f1737cf3ae2456318c8b5ba122e8902c769bcb4003e2d145b6d1fe`) at **`2026-12-23 09:56:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e9c7abd47a95e4b4723cd080d18ef372a0e59c2b0ef4f27993c1ba6488188bab`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:56 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `general_shafarevich_conjecture_v2_frozen.pdf.ots` certifies `general_shafarevich_conjecture_v2_frozen.pdf` (SHA-256 `33a9ae8fd1f1737cf3ae2456318c8b5ba122e8902c769bcb4003e2d145b6d1fe`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:56 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25560391
- **GitHub:** https://github.com/david44hello/paper_general-shafarevich-conjecture/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25560391`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_general-shafarevich-conjecture/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_general-shafarevich-conjecture`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `general_shafarevich_conjecture_v2_frozen.pdf` and `general_shafarevich_conjecture_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
