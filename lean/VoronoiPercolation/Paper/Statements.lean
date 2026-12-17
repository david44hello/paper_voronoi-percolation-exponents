-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VoronoiPercolation.Defs
public import VoronoiPercolation.Proofs.BirkhoffHopf
public import VoronoiPercolation.Proofs.TransferBounds
public import VoronoiPercolation.Proofs.CrossRatio
public import VoronoiPercolation.Proofs.Collar21
public import VoronoiPercolation.Proofs.Collar61
public import VoronoiPercolation.Proofs.Exponents
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Paper statements for "Exact Critical Universality and 31/36 Dynamical Dimension Proved for Planar
Poisson–Voronoi Percolation"

One declaration per formalized claim, named by the section, lemma or display of the paper.

Theorems 1.1–1.5 concern critical and near-critical percolation on the Voronoi tessellation of a
homogeneous Poisson point process in the plane, and their proofs use the cited results of
Bollobás–Riordan, Vanneuville, Tassion, Garban–Pete–Schramm, Smirnov–Werner, Lawler–Schramm–Werner
and others on arm events, quasi-multiplicativity, noise sensitivity and SLE. Lean's library has no
spatial Poisson point process, no Voronoi percolation model and no SLE; these objects and results are
not formalized here, and Theorems 1.1–1.5 are not formalized as stated.

The declarations below are deterministic and analytic steps of the proofs:
* §2.1 (Lemma 2.1): the union bound of part (a), given the void probability of a square for a
  homogeneous Poisson point process of intensity one; the exact locality of part (b) and its
  consequence that the Voronoi cells containing a point of `U` are determined by the nuclei in `U⁺⁺`;
* §6.1 (Lemma 6.1): items 1–3, the deterministic consequences of `Dense⁺(W(r))`;
* §6.2 (Lemma 6.3): the cross-multiplied bound deduced from the uniform factorization;
* §6.2 (Lemma 6.4): the measurable Birkhoff–Hopf ratio contraction;
* §6.2 (display (6.28)): the iterated two-sided bound through a chain of kernels;
* §4 and §5: the exponent deductions `β = 5/36`, `γ = 43/18`, `η = 5/24`, the substitution
  `R = n^{48/91}` giving `5/91`, the mass exponent `91/48`, and the first-moment step giving `31/36`.
  In these rows `α₁`, `L`, `θ`, `χ` and `E[Z_n]` are real functions, and the relations that the
  paper takes from Theorem 1.1(a), Theorem 1.2 and [Van19, Theorem 1.11, (1.3)] are hypotheses.
-/

@[expose] public section

namespace VoronoiPercolation

open MeasureTheory

/-! ## §2.1, Lemma 2.1 -/

/-- Lemma 2.1(a), the union bound: if every closed `s × s` grid square is empty of the random
configuration `η` with probability at most `e^{-s²}` (the void probability of a homogeneous Poisson
point process of intensity one), then `P[Dense(W; s)ᶜ] ≤ N_s(W) e^{-s²}`, where `N_s(W)` is the number
of grid squares of `s ℤ²` meeting the collar `W` of a bounded set `U`. -/
theorem lemma_2_1_a {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (η : Ω → Set Plane)
    (U : Set Plane) (s : ℝ) (hs : 0 < s) (hU : Bornology.IsBounded U)
    (hvoid : ∀ i j : ℤ, P {ω | gridSquare s i j ∩ η ω = ∅} ≤ ENNReal.ofReal (Real.exp (-s ^ 2))) :
    P {ω | ¬ Dense (η ω) (collar U s) s} ≤
      ({ij : ℤ × ℤ | (gridSquare s ij.1 ij.2 ∩ collar U s).Nonempty}.ncard : ENNReal) *
        ENNReal.ofReal (Real.exp (-s ^ 2)) :=
  lemma_2_1_a_proved P η U s hs hU hvoid

/-- Lemma 2.1(b), exact locality: on `Dense(W; s)`, every `u ∈ U` has a nucleus `x ∈ η ∩ W^{(s)}`
strictly closer to `u` than every point outside `U⁺⁺ = {v : dist₂(v, U) ≤ 4.5 s}`. -/
theorem lemma_2_1_b (η U : Set Plane) (s : ℝ) (hs : 0 < s) (hU : Bornology.IsBounded U)
    (hdense : Dense η (collar U s) s) (u : Plane) (hu : u ∈ U) :
    ∃ x ∈ η ∩ thicken (collar U s) (Real.sqrt 2 * s),
      dist u x < Metric.infDist u (thicken U (9 / 2 * s))ᶜ :=
  lemma_2_1_b_proved η U s hs hU hdense u hu

/-- Lemma 2.1(b), "in particular": on `Dense(W; s)`, for every `u ∈ U` the nuclei whose closed
Voronoi cells contain `u` are the same for `η` and for `η ∩ U⁺⁺`; so the Voronoi colouring of `u` is
determined by the configuration in `U⁺⁺`. -/
theorem lemma_2_1_b_cells (η U : Set Plane) (s : ℝ) (hs : 0 < s) (hU : Bornology.IsBounded U)
    (hdense : Dense η (collar U s) s) (u : Plane) (hu : u ∈ U) (y : Plane) :
    (y ∈ η ∧ u ∈ voronoiCell η y) ↔
      (y ∈ η ∩ thicken U (9 / 2 * s) ∧ u ∈ voronoiCell (η ∩ thicken U (9 / 2 * s)) y) :=
  lemma_2_1_b_cells_proved η U s hs hU hdense u hu y

/-! ## §6.1, Lemma 6.1 (the deterministic items; `ηb ⊆ η` are the black nuclei) -/

/-- Lemma 6.1, item 1: on `Dense⁺(W(r))`, for every `u ∈ D_{6.5 r}` and every point `y` outside
`D_{8r}`, some black nucleus is strictly closer to `u` than `y`. -/
theorem lemma_6_1_item1 (ηb : Set Plane) (r : ℝ) (hr : 0 < r) (hdense : DensePlus ηb r)
    (u : Plane) (hu : u ∈ closedDisk (13 / 2 * r)) (y : Plane) (hy : y ∉ closedDisk (8 * r)) :
    ∃ x ∈ ηb, dist u x < dist u y :=
  lemma_6_1_item1_proved ηb r hr hdense u hu y hy

/-- Lemma 6.1, item 1, "hence": on `Dense⁺(W(r))`, the tessellation of `η` agrees with that of
`η ∩ D_{8r}` on `D_{6.5 r}` (same nuclei own each point). -/
theorem lemma_6_1_item1_cells (η ηb : Set Plane) (hb : ηb ⊆ η) (r : ℝ) (hr : 0 < r)
    (hdense : DensePlus ηb r) (u : Plane) (hu : u ∈ closedDisk (13 / 2 * r)) (y : Plane) :
    (y ∈ η ∧ u ∈ voronoiCell η y) ↔
      (y ∈ η ∩ closedDisk (8 * r) ∧ u ∈ voronoiCell (η ∩ closedDisk (8 * r)) y) :=
  lemma_6_1_item1_cells_proved η ηb hb r hr hdense u hu y

/-- Lemma 6.1, item 2: on `Dense⁺(W(r))`, for every `u ∉ int(D_{5.5 r})` and every point
`y ∈ D_{4r}`, some black nucleus is strictly closer to `u` than `y`. -/
theorem lemma_6_1_item2 (ηb : Set Plane) (r : ℝ) (hr : 0 < r) (hdense : DensePlus ηb r)
    (u : Plane) (hu : 11 / 2 * r ≤ ‖u‖) (y : Plane) (hy : y ∈ closedDisk (4 * r)) :
    ∃ x ∈ ηb, dist u x < dist u y :=
  lemma_6_1_item2_proved ηb r hr hdense u hu y hy

/-- Lemma 6.1, item 2, "hence": on `Dense⁺(W(r))`, the tessellation of `η` agrees with that of
`η \ D_{4r}` on `ℝ² \ int(D_{5.5 r})`. -/
theorem lemma_6_1_item2_cells (η ηb : Set Plane) (hb : ηb ⊆ η) (r : ℝ) (hr : 0 < r)
    (hdense : DensePlus ηb r) (u : Plane) (hu : 11 / 2 * r ≤ ‖u‖) (y : Plane) :
    (y ∈ η ∧ u ∈ voronoiCell η y) ↔
      (y ∈ η \ closedDisk (4 * r) ∧ u ∈ voronoiCell (η \ closedDisk (4 * r)) y) :=
  lemma_6_1_item2_cells_proved η ηb hb r hr hdense u hu y

/-- Lemma 6.1, item 3, first part: on `Dense⁺(W(r))`, the tessellation of `η` agrees with that of
`η ∩ W(r)` on the core annulus `A°(5.5 r, 6.5 r)`. -/
theorem lemma_6_1_item3_cells (η ηb : Set Plane) (hb : ηb ⊆ η) (r : ℝ) (hr : 0 < r)
    (hdense : DensePlus ηb r) (u : Plane) (hu : u ∈ closedAnnulus (11 / 2 * r) (13 / 2 * r))
    (y : Plane) :
    (y ∈ η ∧ u ∈ voronoiCell η y) ↔
      (y ∈ η ∩ closedAnnulus (4 * r) (8 * r) ∧
        u ∈ voronoiCell (η ∩ closedAnnulus (4 * r) (8 * r)) y) :=
  lemma_6_1_item3_cells_proved η ηb hb r hr hdense u hu y

/-- Lemma 6.1, item 3, second part: on `Dense⁺(W(r))`, every Voronoi cell meeting
`A°(5.8 r, 6.2 r)` lies in `int(A°(5.6 r, 6.4 r))`. -/
theorem lemma_6_1_item3_inside (η ηb : Set Plane) (hb : ηb ⊆ η) (r : ℝ) (hr : 0 < r)
    (hdense : DensePlus ηb r) (x : Plane)
    (hx : (voronoiCell η x ∩ closedAnnulus (29 / 5 * r) (31 / 5 * r)).Nonempty) :
    voronoiCell η x ⊆ {v | 28 / 5 * r < ‖v‖ ∧ ‖v‖ < 32 / 5 * r} :=
  lemma_6_1_item3_inside_proved η ηb hb r hr hdense x hx

/-! ## §6.2, Lemma 6.3 -/

/-- Lemma 6.3, "in particular": the uniform factorization `κ⁻¹ a(z) b(z') ≤ k(z, z') ≤ a(z) b(z')`
with `a, b ≥ 0` gives the cross-multiplied bound
`k(z₁, z₁') k(z₂, z₂') ≤ κ² k(z₁, z₂') k(z₂, z₁')`. -/
theorem lemma_6_3_cross {X Y : Type*} (k : X → Y → ℝ) (a : X → ℝ) (b : Y → ℝ) (κ : ℝ)
    (hκ : 1 < κ) (ha : ∀ z, 0 ≤ a z) (hb : ∀ z', 0 ≤ b z')
    (hfac : ∀ z z', κ⁻¹ * a z * b z' ≤ k z z' ∧ k z z' ≤ a z * b z')
    (z₁ z₂ : X) (z₁' z₂' : Y) :
    k z₁ z₁' * k z₂ z₂' ≤ κ ^ 2 * k z₁ z₂' * k z₂ z₁' :=
  lemma_6_3_cross_proved k a b κ hκ ha hb hfac z₁ z₂ z₁' z₂'

/-! ## §6.2, Lemma 6.4 -/

/-- Lemma 6.4. Birkhoff–Hopf ratio contraction for bounded nonnegative measurable kernels. -/
theorem lemma_6_4 {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (M : ℕ) (hM : 1 ≤ M) (μ : ∀ i, Measure (X i))
    (hμ : ∀ i ≤ M, IsFiniteMeasure (μ i))
    (k : ∀ i, X i → X (i + 1) → ℝ) (κ : ℝ) (hκ : 1 < κ)
    (hk : ∀ i < M, BoundedWeight (Function.uncurry (k i)))
    (hr : ∀ i < M, KernelRatio κ (k i))
    (u v : X 0 → ℝ) (hu : BoundedWeight u) (hv : BoundedWeight v) (huv : ∀ x, u x ≤ v x)
    (g₁ g₂ : X M → ℝ) (hg₁ : BoundedWeight g₁) (hg₂ : BoundedWeight g₂)
    (h₁ : 0 < transferIntegral μ k M v g₁) (h₂ : 0 < transferIntegral μ k M v g₂) :
    |transferIntegral μ k M u g₁ / transferIntegral μ k M v g₁ -
      transferIntegral μ k M u g₂ / transferIntegral μ k M v g₂| ≤
      ((κ - 1) / (κ + 1)) ^ M :=
  lemma_6_4_proved M hM μ hμ k κ hκ hk hr u v hu hv huv g₁ g₂ hg₁ hg₂ h₁ h₂

/-! ## §6.2, display (6.28) -/

/-- Display (6.28): if each kernel step keeps `γ` between `c_i γ_i` and `γ_i` (Lemma 6.3(1) with
`c_i = 1 - ε_i - ε_j ≥ 0`), then the iterated operator keeps `γ` between `(∏ c_i) γ_0` and `γ_0`. -/
theorem display_6_28 {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (M : ℕ) (μ : ∀ i, Measure (X i)) (hμ : ∀ i ≤ M, IsFiniteMeasure (μ i))
    (k : ∀ i, X i → X (i + 1) → ℝ)
    (hk : ∀ i < M, BoundedWeight (Function.uncurry (k i)))
    (γ : ∀ i, X i → ℝ) (hγ : ∀ i ≤ M, BoundedWeight (γ i))
    (c : ℕ → ℝ) (hc : ∀ i < M, 0 ≤ c i)
    (hstep : ∀ i < M, ∀ x,
      c i * γ i x ≤ (∫ y, k i x y * γ (i + 1) y ∂μ (i + 1)) ∧
      (∫ y, k i x y * γ (i + 1) y ∂μ (i + 1)) ≤ γ i x) (x : X 0) :
    (∏ i ∈ Finset.range M, c i) * γ 0 x ≤ transferProduct μ k M (γ M) x ∧
    transferProduct μ k M (γ M) x ≤ γ 0 x :=
  transfer_product_bounds_proved M μ hμ k hk γ hγ c hc hstep x

/-! ## §4 and §5, the exponent deductions -/

open Filter Topology

/-- Proof of Theorem 1.3(b): from `θ(p) ≍ α₁(L(p))` ([Van19, Theorem 1.11, (1.3)]),
`α₁(R) = R^{-5/48 + o(1)}` (Theorem 1.1(a)) and `L(p) ≍ (p - 1/2)^{-4/3}` (Theorem 1.2),
`θ(p) = (p - 1/2)^{5/36 + o(1)}` as `p ↓ 1/2`. -/
theorem thm_1_3_b_exponent (θ α L : ℝ → ℝ) (hαpos : ∀ᶠ R in atTop, 0 < α R)
    (hα : Tendsto (fun R => Real.log (α R) / Real.log R) atTop (𝓝 (-(5 / 48))))
    (hL : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ p in 𝓝[>] (1 / 2 : ℝ),
      c * (p - 1 / 2) ^ (-(4 / 3) : ℝ) ≤ L p ∧ L p ≤ C * (p - 1 / 2) ^ (-(4 / 3) : ℝ))
    (hθ : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ p in 𝓝[>] (1 / 2 : ℝ),
      c * α (L p) ≤ θ p ∧ θ p ≤ C * α (L p)) :
    Tendsto (fun p => Real.log (θ p) / Real.log (p - 1 / 2)) (𝓝[>] (1 / 2)) (𝓝 (5 / 36)) :=
  thm_1_3_b_exponent_proved θ α L hαpos hα hL hθ

/-- Proof of Theorem 1.3(c): from `χ(p) ≍ L(p)² α₁(L(p))²` ((4.13)–(4.16)),
`α₁(R) = R^{-5/48 + o(1)}` (Theorem 1.1(a)) and `L(p) ≍ (1/2 - p)^{-4/3}` (Theorem 1.2),
`χ(p) = (1/2 - p)^{-43/18 + o(1)}` as `p ↑ 1/2`. -/
theorem thm_1_3_c_exponent (χ α L : ℝ → ℝ) (hαpos : ∀ᶠ R in atTop, 0 < α R)
    (hα : Tendsto (fun R => Real.log (α R) / Real.log R) atTop (𝓝 (-(5 / 48))))
    (hL : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ p in 𝓝[<] (1 / 2 : ℝ),
      c * (1 / 2 - p) ^ (-(4 / 3) : ℝ) ≤ L p ∧ L p ≤ C * (1 / 2 - p) ^ (-(4 / 3) : ℝ))
    (hχ : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ p in 𝓝[<] (1 / 2 : ℝ),
      c * (L p ^ 2 * α (L p) ^ 2) ≤ χ p ∧ χ p ≤ C * (L p ^ 2 * α (L p) ^ 2)) :
    Tendsto (fun p => Real.log (χ p) / Real.log (1 / 2 - p)) (𝓝[<] (1 / 2)) (𝓝 (-(43 / 18))) :=
  thm_1_3_c_exponent_proved χ α L hαpos hα hL hχ

/-- Theorem 1.3(d), last equality: from `α₁(R) = R^{-5/48 + o(1)}` (Theorem 1.1(a)),
`α₁(t)² = t^{-5/24 + o(1)}` as `t → ∞`. -/
theorem thm_1_3_d_exponent (α : ℝ → ℝ)
    (hα : Tendsto (fun R => Real.log (α R) / Real.log R) atTop (𝓝 (-(5 / 48)))) :
    Tendsto (fun t => Real.log (α t ^ 2) / Real.log t) atTop (𝓝 (-(5 / 24))) :=
  thm_1_3_d_exponent_proved α hα

/-- Proof of Theorem 1.3(e): with `R = n^{48/91}` and `α₁(R) = R^{-5/48 + o(1)}` (Theorem 1.1(a)),
`R² α₁(R) = n^{1 + o(1)}` and `α₁(R) = n^{-5/91 + o(1)}` as `n → ∞`. -/
theorem thm_1_3_e_substitution (α : ℝ → ℝ)
    (hα : Tendsto (fun R => Real.log (α R) / Real.log R) atTop (𝓝 (-(5 / 48)))) :
    Tendsto (fun n => Real.log ((n ^ (48 / 91 : ℝ)) ^ 2 * α (n ^ (48 / 91 : ℝ))) / Real.log n)
        atTop (𝓝 1) ∧
      Tendsto (fun n => Real.log (α (n ^ (48 / 91 : ℝ))) / Real.log n) atTop (𝓝 (-(5 / 91))) :=
  thm_1_3_e_substitution_proved α hα

/-- Theorem 1.5(b), last equality: from `α₁(r) = r^{-5/48 + o(1)}` (Theorem 1.1(a)),
`r² α₁(r) = r^{91/48 + o(1)}` as `r → ∞`. -/
theorem thm_1_5_b_exponent (α : ℝ → ℝ)
    (hα : Tendsto (fun R => Real.log (α R) / Real.log R) atTop (𝓝 (-(5 / 48)))) :
    Tendsto (fun r => Real.log (r ^ 2 * α r) / Real.log r) atTop (𝓝 (91 / 48)) :=
  thm_1_5_b_exponent_proved α hα

/-- Proof of Theorem 1.4(b), upper bound, the first-moment step: if
`E[Z_n^{(γ)}] ≤ n^{(3/4)(1-γ) - 5/48 + o(1)} = n^{(3/4)(31/36 - γ) + o(1)}`, then `E[Z_n^{(γ)}] → 0`
for every `γ > 31/36`. -/
theorem thm_1_4_b_first_moment (γ : ℝ) (hγ : 31 / 36 < γ) (Z : ℝ → ℝ)
    (hZ : ∀ᶠ n in atTop, 0 ≤ Z n)
    (hZexp : ∀ ε > 0, ∀ᶠ n in atTop, Z n ≤ n ^ (3 / 4 * (1 - γ) - 5 / 48 + ε)) :
    Tendsto Z atTop (𝓝 0) :=
  thm_1_4_b_first_moment_proved γ hγ Z hZ hZexp

end VoronoiPercolation
