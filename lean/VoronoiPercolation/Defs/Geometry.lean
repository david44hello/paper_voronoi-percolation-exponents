-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Deterministic planar geometry for Poisson–Voronoi collar screening

The named objects that the statements of §2 and §6.1 use. Everything here is deterministic: a
configuration of nuclei is an arbitrary set `η` of points of the Euclidean plane.

* `Plane`: the Euclidean plane `ℝ²` with the Euclidean norm `‖·‖₂`.
* `gridSquare s i j`: the closed square `[s i, s (i+1)] × [s j, s (j+1)]` of the grid `s ℤ²`.
* `Dense η D s`: every closed square of the grid `s ℤ²` that meets `D` contains a point of `η`
  (the event `Dense(D; s)` of §2.1).
* `thicken U t`: the closed `t`-neighbourhood `{v : dist₂(v, U) ≤ t}`.
* `collar U s`: the `3s`-collar `W = {v ∉ U : dist₂(v, U) ≤ 3s}` of Lemma 2.1.
* `voronoiCell η x`: the closed Voronoi cell `C(x) = {u : ‖u - x‖₂ ≤ ‖u - x'‖₂ for all x' ∈ η}`.
* `closedDisk r`, `closedAnnulus r R`: `D_r` and `A°(r, R) = D_R \ int(D_r)` (centred at `0`).
* `DensePlus ηb r`: every square of the grid `((r/16) ℤ)²` contained in `W(r) = A°(4r, 8r)`
  contains a point of `ηb` (the event `Dense⁺(W(r))` of Lemma 6.1, with `ηb` the black nuclei).
-/

@[expose] public section

namespace VoronoiPercolation

/-- The Euclidean plane `ℝ²` with the Euclidean norm. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed square `[s i, s (i+1)] × [s j, s (j+1)]` of the grid `s ℤ²`. -/
def gridSquare (s : ℝ) (i j : ℤ) : Set Plane :=
  {v | s * i ≤ v 0 ∧ v 0 ≤ s * (i + 1) ∧ s * j ≤ v 1 ∧ v 1 ≤ s * (j + 1)}

/-- `Dense(D; s)`: every closed square of the grid `s ℤ²` that meets `D` contains a point of `η`. -/
def Dense (η D : Set Plane) (s : ℝ) : Prop :=
  ∀ i j : ℤ, (gridSquare s i j ∩ D).Nonempty → (gridSquare s i j ∩ η).Nonempty

/-- The closed `t`-neighbourhood `{v : dist₂(v, U) ≤ t}` of `U`. The guard `U.Nonempty` keeps the
convention `dist₂(v, ∅) = +∞` (Mathlib's `Metric.infDist v ∅` is `0`), so `thicken ∅ t = ∅`. -/
def thicken (U : Set Plane) (t : ℝ) : Set Plane :=
  {v | U.Nonempty ∧ Metric.infDist v U ≤ t}

/-- The `3s`-collar `W = {v ∈ ℝ² \ U : dist₂(v, U) ≤ 3s}` of Lemma 2.1, with the same guard
`U.Nonempty` as `thicken` (so `collar ∅ s = ∅`). -/
def collar (U : Set Plane) (s : ℝ) : Set Plane :=
  {v | v ∉ U ∧ U.Nonempty ∧ Metric.infDist v U ≤ 3 * s}

/-- The closed Voronoi cell `C(x) = {u : ‖u - x‖₂ ≤ ‖u - x'‖₂ for all x' ∈ η}`. -/
def voronoiCell (η : Set Plane) (x : Plane) : Set Plane :=
  {u | ∀ x' ∈ η, dist u x ≤ dist u x'}

/-- The closed disk `D_r = {u : ‖u‖₂ ≤ r}`. -/
def closedDisk (r : ℝ) : Set Plane :=
  {u | ‖u‖ ≤ r}

/-- The closed annulus `A°(r, R) = D_R \ int(D_r) = {u : r ≤ ‖u‖₂ ≤ R}`. -/
def closedAnnulus (r R : ℝ) : Set Plane :=
  {u | r ≤ ‖u‖ ∧ ‖u‖ ≤ R}

/-- `Dense⁺(W(r))`: every square of the grid `((r/16) ℤ)²` contained in `W(r) = A°(4r, 8r)`
contains a point of `ηb`. -/
def DensePlus (ηb : Set Plane) (r : ℝ) : Prop :=
  ∀ i j : ℤ, gridSquare (r / 16) i j ⊆ closedAnnulus (4 * r) (8 * r) →
    (gridSquare (r / 16) i j ∩ ηb).Nonempty

end VoronoiPercolation
