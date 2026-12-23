# Planar Voronoi Percolation Cracked at Criticality, From Arm Exponents to the 31/36 Dimension

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/NVZIF.HIELR  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25571623  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25324054  
**Hexagon:** https://hexagonmath.org/2612.04539  

## Summary

We prove the full critical universality suite for planar Poisson–Voronoi percolation at p_c = 1/2, without assuming any off-critical annealed van den Berg–Kesten (BK) inequality. First, we determine all annealed and quenched critical bulk and half-plane polychromatic arm exponents (α₁ = 5/48, α_σ = (k² − 1)/12, and α⁺_σ⁺ = k(k + 1)/6). Second, we obtain the sharp correlation-length scaling L^an(p) ≍ |p − 1/2|^(−4/3) with no o(1) exponent correction, together with subcritical exponential decay and Kesten scaling relations giving β = 5/36, γ = 43/18, η = 5/24, δ = 91/5, and d_f = 91/48. Third, we establish the sharp noise-sensitivity threshold t_n ≍ n^(−3/4) and the almost-sure dynamical exceptional-times dimension dim_H(E_froz) = 31/36. Finally, we construct Kesten's incipient infinite cluster ν_IIC, showing that both standard local weak limits exist and coincide, with expected mass exponent 91/48.

## Repository Contents

- `paper/voronoi_percolation_exponents_v2.pdf` — Frozen `v2` manuscript PDF (53 pages).
- `paper/voronoi_percolation_exponents_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_voronoi-percolation-exponents/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_voronoi-percolation-exponents/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_voronoi-percolation-exponents/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 11 of 18 checked statements are proved unconditionally (the two deterministic collar-locality steps of Lemma 2.1(b), the six deterministic annulus-locality steps of Lemma 6.1, the cross-ratio inequality of Lemma 6.3 from a general uniform factorization hypothesis, the Birkhoff–Hopf ratio contraction of Lemma 6.4, and the iterated kernel bound (6.28) from step-wise weight bounds), and 7 (the union bound of Lemma 2.1(a), the five critical-exponent deductions in the proofs of Theorem 1.3(b)–(e) and Theorem 1.5(b), and the first-moment decay step (5.23) in the proof of Theorem 1.4(b)) are proved from the Poisson grid-square void probability for Lemma 2.1(a) and, for the remaining six deductions, the unformalized scaling estimates of Theorems 1.1(a) and 1.2, displays (4.13)–(4.16) and (5.23) of this paper, and the scaling relation of Vanneuville, 2019, Theorem 1.11 (1.3), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Full Theorems 1.1–1.5, Corollaries 2.2 and 2.3, Propositions 3.2, 3.4, 4.1, 5.2, and 5.3, Lemmas 3.1, 3.3, 3.5, 4.2, 5.1, 6.2, and 6.3(1)–(2), the measurability and probability bounds of Lemmas 2.1(a) and 6.1, the spatial Poisson–Voronoi percolation model, Harris–FKG, and SLE are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 16:01:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981326** (`2026-12-23 16:18:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
