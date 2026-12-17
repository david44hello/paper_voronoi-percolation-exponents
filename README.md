# Planar Voronoi Percolation Cracked at Criticality, From Arm Exponents to the 31/36 Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Planar Voronoi Percolation Cracked at Criticality, From Arm Exponents to the 31/36 Dimension*.

## Summary

We prove the full critical universality suite for planar Poisson–Voronoi percolation at `p_c = 1/2`, without assuming any off-critical annealed van den Berg–Kesten (BK) inequality. First, we determine all annealed and quenched critical bulk and half-plane polychromatic arm exponents (`α_1 = 5/48`, `α_σ = (k² − 1)/12`, and `α_{σ⁺}^+ = k(k + 1)/6`). Second, we obtain the sharp correlation-length scaling `L^an(p) ≍ |p − 1/2|^(−4/3)` with no `o(1)` exponent correction, together with subcritical exponential decay and Kesten scaling relations giving `β = 5/36`, `γ = 43/18`, `η = 5/24`, `δ = 91/5`, and `d_f = 91/48`. Third, we establish the sharp noise-sensitivity threshold `t_n ≍ n^(−3/4)` and the almost-sure dynamical exceptional-times dimension `dim_H(E_froz) = 31/36`. Finally, we construct Kesten's incipient infinite cluster `ν_IIC`, showing that both standard local weak limits exist and coincide, with expected mass exponent `91/48`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/voronoi_percolation_exponents_v1.pdf` | Frozen `v1` manuscript PDF (53 pages) |
| `paper/voronoi_percolation_exponents.tex` | Public LaTeX source for `v1` |
| `paper/figs/` | Three vector figure PDFs |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`VoronoiPercolation`, `16` unconditional `PROVED` + `2` conditional `PROVED GIVEN` = `18` mapped declarations across `12` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`16` unconditional `PROVED` + `2` conditional `PROVED GIVEN` = `18` mapped declarations, `0` custom axioms; Poisson–Voronoi percolation model, arm events, SLE, and Theorems 1.1–1.5 as printed kept in paper):** We verify selected deterministic and analytic steps of the proofs in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`. We prove the exact collar locality of Lemma 2.1 and its union bound given the Poisson void probability, the three locality statements of Lemma 6.1, the cross-multiplied bound of Lemma 6.3, the Birkhoff–Hopf ratio contraction of Lemma 6.4, the iterated bound (6.28), the exponent calculations giving `5/36`, `43/18`, `5/24`, `5/91`, and `91/48` from the paper's scaling estimates and Vanneuville's relation, and the first-moment decay above `31/36` given (5.23). The Poisson–Voronoi percolation model, arm events, SLE, and the cited percolation results remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
