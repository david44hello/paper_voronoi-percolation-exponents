# What to read

This folder proves in Lean 4 selected steps of the paper *Exact Critical Universality and 31/36 Dynamical
Dimension Proved for Planar Poisson–Voronoi Percolation*, under the hypotheses stated with each result. Each
result is listed with its place in the paper in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The statements are in
`VoronoiPercolation/Paper/Statements.lean`. The definitions they use are in `VoronoiPercolation/Defs/`:
`Geometry.lean` has the Euclidean plane, the closed squares of the grid `s ℤ²`, the event `Dense(D; s)`, the
closed neighbourhoods `{v : dist₂(v, U) ≤ t}`, the collar of Lemma 2.1, closed Voronoi cells, closed disks and
annuli, and the event `Dense⁺(W(r))` of Lemma 6.1; `TransferKernel.lean` has bounded nonnegative measurable
weights, the cross-multiplied kernel condition of Lemma 6.4, and the iterated operator and integral `I_M`.

## What is proved

Every declaration in `Paper/Statements.lean` is proved. The axiom report for each theorem lists Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Several statements take mathematical inputs as
explicit hypotheses: they prove implications and do not establish those inputs.

- **Lemma 2.1(a), the union bound.** For any measure `P`, random set `η` of the plane and `s > 0`, suppose every closed
  square of the grid `s ℤ²` is empty of `η` with probability at most `e^{-s²}`. This is the void probability of
  a square of area `s²` for a homogeneous Poisson point process of intensity one, and it is a hypothesis. Then
  `P[Dense(W; s)ᶜ] ≤ N_s(W) e^{-s²}`, where `W` is the `3s`-collar of a bounded set `U` and `N_s(W)` is the
  number of grid squares meeting `W`.
- **Lemma 2.1(b), exact locality.** Let `η` be any set of nuclei, `U` a bounded set and `s > 0`. If every closed
  square of `s ℤ²` meeting the collar `W` contains a nucleus, then every `u ∈ U` has a nucleus
  `x ∈ η ∩ W^{(s)}` with `‖u − x‖₂ < inf {‖u − y‖₂ : y ∉ U⁺⁺}`, where `U⁺⁺ = {v : dist₂(v, U) ≤ 4.5 s}`.
- **Lemma 2.1(b), the consequence for the colouring.** Under the same hypothesis, for every `u ∈ U` the nuclei
  whose closed Voronoi cells contain `u` are the same for `η` and for `η ∩ U⁺⁺`. So the colour of `u` is
  determined by the nuclei in `U⁺⁺` and their colours.
- **Lemma 6.1, items 1–3.** Let `ηb ⊆ η` be the black nuclei and `r > 0`, and suppose every square of the grid
  `((r/16) ℤ)²` contained in `W(r) = A°(4r, 8r)` contains a black nucleus. Then: for `u ∈ D_{6.5 r}`, every point
  outside `D_{8r}` is strictly farther from `u` than some black nucleus, and the nuclei owning `u` are the same
  for `η` and `η ∩ D_{8r}`; for `‖u‖ ≥ 5.5 r`, every point of `D_{4r}` is strictly farther from `u` than some
  black nucleus, and the nuclei owning `u` are the same for `η` and `η \ D_{4r}`; on `A°(5.5 r, 6.5 r)` the
  nuclei owning each point are the same for `η` and `η ∩ W(r)`; and every Voronoi cell meeting
  `A°(5.8 r, 6.2 r)` lies in `{v : 5.6 r < ‖v‖ < 6.4 r}`.
- **Lemma 6.3, the cross-multiplied bound.** If `κ > 1`, `a, b ≥ 0` and
  `κ⁻¹ a(z) b(z') ≤ k(z, z') ≤ a(z) b(z')` for all `z, z'`, then
  `k(z₁, z₁') k(z₂, z₂') ≤ κ² k(z₁, z₂') k(z₂, z₁')`. The factorization is Lemma 6.3(2) and is a hypothesis.
- **Lemma 6.4, the Birkhoff–Hopf ratio contraction.** In full, as printed: finite measure spaces
  `X₀, …, X_M` with `M ≥ 1`, bounded nonnegative measurable kernels satisfying
  `k(x₁, y₁) k(x₂, y₂) ≤ κ² k(x₁, y₂) k(x₂, y₁)` with `κ > 1`, bounded measurable `0 ≤ u' ≤ u''`, and bounded
  nonnegative measurable `g₁, g₂` with `I_M(u'', g_ℓ) > 0`. The two ratios `I_M(u', g_ℓ)/I_M(u'', g_ℓ)` differ
  by at most `((κ − 1)/(κ + 1))^M`. Kernel values zero are allowed.
- **Display (6.28).** For a finite chain of such kernels and bounded nonnegative measurable weights `γ_i`, if every step
  keeps `c_i γ_i ≤ K γ_{i+1} ≤ γ_i` with `c_i ≥ 0`, then `(∏ c_i) γ_0 ≤ K_1 ⋯ K_M γ_M ≤ γ_0` at every point.
  The one-step bounds are Lemma 6.3(1) and are hypotheses.
- **The exponent deductions.** In these results `α₁`, `L`, `θ`, `χ` and `E[Z_n]` are real functions, and the
  relations that the paper takes from its earlier results are hypotheses. "`f(x) = x^{a + o(1)}`" is read as
  `log f(x) / log x → a`.
  - *Theorem 1.3(b), `β = 5/36`.* From `θ(p) ≍ α₁(L(p))` [Van19, Theorem 1.11, (1.3)],
    `log α₁(R)/log R → −5/48` (Theorem 1.1(a)) and `L(p) ≍ (p − 1/2)^{−4/3}` (Theorem 1.2), with `α₁ > 0`:
    `log θ(p)/log(p − 1/2) → 5/36` as `p ↓ 1/2`.
  - *Theorem 1.3(c), `γ = 43/18`.* From `χ(p) ≍ L(p)² α₁(L(p))²` ((4.13)–(4.16)), Theorem 1.1(a) and
    `L(p) ≍ (1/2 − p)^{−4/3}` (Theorem 1.2), with `α₁ > 0`: `log χ(p)/log(1/2 − p) → −43/18` as `p ↑ 1/2`.
  - *Theorem 1.3(d), `η = 5/24`.* From Theorem 1.1(a): `log(α₁(t)²)/log t → −5/24`.
  - *Theorem 1.3(e), the choice `R = n^{48/91}`.* From Theorem 1.1(a): `log(R² α₁(R))/log n → 1` and
    `log α₁(R)/log n → −5/91`.
  - *Theorem 1.5(b), `91/48`.* From Theorem 1.1(a): `log(r² α₁(r))/log r → 91/48`.
  - *Theorem 1.4(b), upper bound, `31/36`.* If `0 ≤ E[Z_n] ≤ n^{(3/4)(1 − γ) − 5/48 + ε}` eventually for every
    `ε > 0`, then `E[Z_n] → 0` for every `γ > 31/36`.

## What is taken as given

- The void probability `e^{-s²}` of a closed square of side `s` for a homogeneous Poisson point process of
  intensity one (Lemma 2.1(a)). The spatial Poisson point process is not formalized here.
- [Van19, Theorem 1.11, (1.3)]: `θ(p) ≍ α₁(L(p))` (Theorem 1.3(b)).
- The paper's own Theorem 1.1(a), Theorem 1.2, the bounds (4.13)–(4.16), the first-moment bound of §5.3, and
  Lemma 6.3(1)–(2), each where named above. These are not formalized here.

## Where the Lean proofs take a different route

- **Lemma 2.1(b).** The printed proof compares `u` with each point `y` outside `U⁺⁺`. To get the strict
  inequality against the infimum, the Lean proof takes one point `y` outside `U⁺⁺` whose distance to `u` exceeds
  the infimum by less than `(3 − √2) s`; the margin is available because `√2 < 3`. The comparison along the
  segment from `u` to `y` is the printed one.
- **Lemma 6.1, item 3, second part.** Instead of using the convexity of Voronoi cells, the Lean proof argues
  directly: a point of the cell at distance at least `r/5` from a point of the cell in the core annulus would
  give, at distance `r/5` along the segment, a black nucleus within `0.09 r` that beats the owner.
- **Lemma 6.4.** Instead of splitting by the sign of a density difference, the Lean proof integrates the
  cross-multiplied kernel bound against the two nonnegative residuals at the endpoints of the current ratio
  interval. This gives the scalar odds inequality without restricting to positive kernel entries; Fubini's
  theorem and iteration give the bound for the chain.
- **Conventions.** The distance to the empty set is `+∞` in the paper; the Lean definitions of the collar and of
  the neighbourhoods `{v : dist₂(v, U) ≤ t}` are empty when `U` is empty, which matches it.

## What is not formalized

Theorems 1.1–1.5 concern planar Poisson–Voronoi percolation: arm exponents, the correlation length, the critical
exponents and scaling relations, noise sensitivity and the dimension of exceptional times, and the incipient
infinite cluster. Their proofs use the spatial Poisson point process, the Voronoi percolation model,
quasi-multiplicativity, the Harris–FKG inequality, SLE, and the cited results of [BR06], [Van19], [Van21],
[Van25], [GPS10], [SW01], [LSW02], [Ope26a–c] and others. These are not formalized here, and Theorems 1.1–1.5
are not formalized as stated. Also not formalized: the measurability clause of Lemma 2.1(a); Corollaries 2.2
and 2.3; the results of §3, §4 and §5; the probability bound of Lemma 6.1 and its monotonicity and
measurability; Lemma 6.2; and parts (1) and (2) of Lemma 6.3.

## How the release was checked

We verified by hash that all Lean sources, Lake files and comparator inputs used for the checks below match this
release.

- We built the library from an empty project build directory with Lean and Mathlib 4.35.0, with the command in
  [README.md](README.md). The axiom reports listed exactly `propext`, `Classical.choice` and `Quot.sound` for all
  18 results.
- Lean's kernel replayed the 9 modules containing declarations; the remaining 2 modules only import other
  modules.
- The full library export contained all 153 project declarations and 33,811 declaration records including
  dependencies. All seven checker runs on this export passed: Lean's default and paranoid kernels, Lean4Lean,
  the NanoDa bundled with `lake comparator`, NanoDa 0.4.32, con-leche and con-ron. The two NanoDa runs use
  versions of the same checker. The replay and the export leave out one compiler helper that Lean generates,
  `transferProduct._unsafe_rec`; safe declarations cannot depend on it.
- `lake comparator` accepted all 18 targets in standard and paranoid mode, and in a further run with standalone
  NanoDa 0.4.32 selected as described in `../comparator/README.md`. The comparison checks agreement with the
  stated Lean types; the hypotheses of each implication remain inputs.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
