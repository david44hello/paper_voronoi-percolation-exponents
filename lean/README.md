# Exact Critical Universality and 31/36 Dynamical Dimension Proved for Planar Poisson–Voronoi Percolation — Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_voronoi-percolation-exponents).

This folder proves in Lean 4 selected steps of the paper's proofs, under the hypotheses stated with each result.
They are the deterministic and analytic steps of the argument. In Section 2 they are the union bound of
Lemma 2.1(a), given the void probability of a Poisson point process, and the exact locality of Lemma 2.1(b) with
its consequence for the Voronoi colouring. In Section 6 they are items 1–3 of Lemma 6.1, the cross-multiplied
bound of Lemma 6.3, the Birkhoff–Hopf ratio contraction of Lemma 6.4 in full, and the iterated bound (6.28). The
others are the exponent deductions `β = 5/36`, `γ = 43/18`, `η = 5/24`, the substitution giving `5/91`, the mass
exponent `91/48`, and the first-moment decay above `31/36`, each from the paper's earlier results taken as
hypotheses. The list, with what each result takes as given, is in [WHAT_TO_READ.md](WHAT_TO_READ.md).

The axiom report for each theorem lists Lean's three standard axioms. Several statements take mathematical
inputs as explicit hypotheses: they prove implications and do not establish those inputs. Theorems 1.1–1.5
themselves concern percolation on the Voronoi tessellation of a homogeneous Poisson point process in the plane.
Their proofs use the spatial Poisson point process, the Voronoi percolation model, the Harris–FKG inequality,
SLE and cited results on arm events and noise sensitivity. They rest on these and are not formalized here.

## How to verify

Install Lean with `elan`, then run in this folder:

```bash
lake build && lake env lean PrintAxioms.lean
```

The last command prints one axiom report for each of the 18 results. Each report says that the result
depends on axioms `[propext, Classical.choice, Quot.sound]`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
