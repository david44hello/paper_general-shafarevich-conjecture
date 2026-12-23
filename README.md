# Shafarevich's Conjecture Holds for Canonically Polarized Varieties, Calabi-Yau Manifolds, and Non-Quadric Complete Intersections

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/PAWIO.SDFIN  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25560391  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25236987  
**Hexagon:** https://hexagonmath.org/2612.02366  

## Abstract

We prove the arithmetic General Shafarevich Conjecture over every finitely generated characteristic-zero integral domain across four general classes: smooth canonically polarized models of fixed Hilbert polynomial (or bounded canonical volume), smooth polarized good minimal models of fixed Hilbert polynomial with discrete Picard scheme and no infinitesimal automorphisms (including all strict Calabi–Yau and hyperkähler manifolds), every smooth non-quadric complete intersection, and arbitrary separated finite-type algebraic stacks with Deligne–Mumford generic fiber and quasi-projective coarse moduli space carrying a polarized integral variation of Hodge structures with quasi-finite period map. Over bounded-degree number fields we establish linear-in-discriminant moduli height bounds, while an explicit plane-cubic family shows that normality and unramified automorphisms cannot both be omitted. Four main ingredients bypass the open Uniformizability Conjecture: stacky truncated Vojta, generic-inertia-free Viehweg hyperbolicity, single-curve persistence, and mixed-characteristic uniform embeddings.

## Preprint Files

- `paper/general_shafarevich_conjecture_v2.pdf` — Preprint manuscript (`v2`, 37 pages).
- `paper/general_shafarevich_conjecture_v2.tex` — Complete standalone LaTeX source.
- `lean/`, `comparator/` — Lean 4 formalization companion and `lake comparator` challenge (pinned at tag [`v1.08`](https://github.com/david44hello/paper_general-shafarevich-conjecture/tree/v1.08/lean), Apache License 2.0).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_general-shafarevich-conjecture/tree/v1.08/lean (checked with `lake comparator` using `nanoda` 0.4.32). 6 of 10 checked statements are proved unconditionally (the non-normal plane-cubic counterexample algebra of Theorem 1.5, the Newton power-sum and maximal-root engine of Section 5.1, polynomial cross-product interpolation and abstract persistence induction of Section 5.2, the Macaulay–Griffiths degree window, Artinian Gorenstein injectivity, and complete-intersection classification of Lemma 6.1 and Section 6.2, the truncated counting and wild-ramification inequalities of Sections 3 and 4.2, and the Picard-twist, countability, and blowup-termination lemmas of Section 1, Lemma 4.2, and Proposition 5.3), and 4 (Theorems 1.1–1.4 and Proposition 5.3) are proved from four typed moduli-stack and mechanism interfaces encoding cited results of Hacon–McKernan–Xu, Matsusaka–Mumford, Javanpeykar–Loughran, Benoist, Bakker–Brunebarbe–Tsimerman, OpenAI's Vojta theorem, Campana–Paun and Chen–Zuo hyperbolicity, and BCHM/ALT stratification together with unformalized own geometric steps of Sections 3–6, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The unconditional geometric statements of Theorems 1.1–1.5, Lemma 6.1, and Proposition 5.3 and the construction of the moduli-stack, hyperbolicity, and stratification interfaces are not formalized as stated.

## Rights and Licensing

- **Preprint manuscript (`paper/general_shafarevich_conjecture_v2.pdf`, `paper/general_shafarevich_conjecture_v2.tex`):** All rights reserved. Copyright (c) 2026 Dave Goel.
- **Lean 4 formalization (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0. See [lean/LICENSE](lean/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 09:56:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981302** (`2026-12-23 10:39:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
