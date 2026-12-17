-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VoronoiPercolation.Defs.Geometry
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Lemma 2.1 of §2.1: collar screening

Proofs of the three statements of Lemma 2.1 (`lemma_2_1_a`, `lemma_2_1_b`, `lemma_2_1_b_cells` of
`VoronoiPercolation.Paper.Statements`), under the names `lemma_2_1_a_proved`, `lemma_2_1_b_proved`
and `lemma_2_1_b_cells_proved`.

* Part (a): the collar `W` of a bounded set lies in a bounded region, so only finitely many grid
  squares meet it; the failure of `Dense(W; s)` is the union over those squares of the void events,
  and the union bound gives the claim.
* Part (b): with `V = U⁺⁺ = thicken U (9/2 s)`, pick `y ∉ V` almost realising `dist(u, Vᶜ)`. On the
  segment `[u, y]` the function `dist(·, U)` goes from `0` to more than `9/2 s`, so it equals `3/2 s`
  at some point `v'`, which lies in the collar. A nucleus `x` in the grid square of `v'` is within
  `√2 s` of `v'`, while `v'` is at least `3 s` from `y`; hence `dist(u, x) < dist(u, Vᶜ)`.
-/

public section

namespace VoronoiPercolation

open MeasureTheory Metric

/-! ### Membership unfolding -/

private lemma mem_thicken_iff {U : Set Plane} {t : ℝ} {v : Plane} :
    v ∈ thicken U t ↔ U.Nonempty ∧ infDist v U ≤ t := Iff.rfl

private lemma mem_collar_iff {U : Set Plane} {s : ℝ} {v : Plane} :
    v ∈ collar U s ↔ v ∉ U ∧ U.Nonempty ∧ infDist v U ≤ 3 * s := Iff.rfl

private lemma mem_gridSquare_iff {s : ℝ} {i j : ℤ} {v : Plane} :
    v ∈ gridSquare s i j ↔
      s * i ≤ v 0 ∧ v 0 ≤ s * (i + 1) ∧ s * j ≤ v 1 ∧ v 1 ≤ s * (j + 1) := Iff.rfl

private lemma sqrt_two_lt_three : Real.sqrt 2 < 3 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-! ### Grid squares -/

/-- `a` lies between `s ⌊a / s⌋` and `s (⌊a / s⌋ + 1)`. -/
private lemma floor_bracket {s : ℝ} (hs : 0 < s) (a : ℝ) :
    s * (⌊a / s⌋ : ℝ) ≤ a ∧ a ≤ s * ((⌊a / s⌋ : ℝ) + 1) := by
  have h1 := Int.floor_le (a / s)
  have h2 := Int.lt_floor_add_one (a / s)
  have ha : s * (a / s) = a := by field_simp
  constructor
  · calc s * (⌊a / s⌋ : ℝ) ≤ s * (a / s) := mul_le_mul_of_nonneg_left h1 hs.le
      _ = a := ha
  · calc a = s * (a / s) := ha.symm
      _ ≤ s * ((⌊a / s⌋ : ℝ) + 1) := mul_le_mul_of_nonneg_left h2.le hs.le

/-- Every point lies in the grid square indexed by the floors of its scaled coordinates. -/
private lemma mem_gridSquare_floor {s : ℝ} (hs : 0 < s) (v : Plane) :
    v ∈ gridSquare s ⌊v 0 / s⌋ ⌊v 1 / s⌋ := by
  obtain ⟨h1, h2⟩ := floor_bracket hs (v 0)
  obtain ⟨h3, h4⟩ := floor_bracket hs (v 1)
  exact mem_gridSquare_iff.2 ⟨h1, h2, h3, h4⟩

/-- Two points of the same closed grid square are within the diagonal `√2 s`. -/
private lemma dist_le_of_mem_gridSquare {s : ℝ} (hs : 0 < s) {i j : ℤ} {x v : Plane}
    (hx : x ∈ gridSquare s i j) (hv : v ∈ gridSquare s i j) :
    dist x v ≤ Real.sqrt 2 * s := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := mem_gridSquare_iff.1 hx
  obtain ⟨hv1, hv2, hv3, hv4⟩ := mem_gridSquare_iff.1 hv
  have h0 : (x 0 - v 0) ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h1 : (x 1 - v 1) ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hsq : dist x v ^ 2 ≤ 2 * s ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    linarith
  calc dist x v = Real.sqrt (dist x v ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt (2 * s ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * s := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le]

/-! ### Part (b) -/

/-- The complement of `U⁺⁺` is nonempty when `U` is bounded. -/
private lemma thicken_compl_nonempty {U : Set Plane} (hU : Bornology.IsBounded U) {s : ℝ}
    (hs : 0 < s) : (thicken U (9 / 2 * s))ᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  obtain ⟨p, hp⟩ := exists_norm_eq Plane (show (0 : ℝ) ≤ |R| + 5 * s by positivity)
  refine ⟨p, fun hpV => ?_⟩
  obtain ⟨hUne, hle⟩ := mem_thicken_iff.1 hpV
  have h5 : 5 * s ≤ infDist p U := by
    rw [le_infDist hUne]
    intro w hw
    have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 (hR hw)
    have htri := norm_sub_norm_le p w
    rw [dist_eq_norm]
    linarith [le_abs_self R]
  linarith

/-- On the segment from a point of `U` to `y`, `dist(·, U)` takes every value in `[0, dist(y, U)]`. -/
private lemma exists_lineMap_infDist_eq (U : Set Plane) {u y : Plane} (hu : u ∈ U) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ infDist y U) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, infDist (AffineMap.lineMap u y t : Plane) U = c := by
  have hcont : ContinuousOn (fun t : ℝ => infDist (AffineMap.lineMap u y t : Plane) U)
      (Set.Icc 0 1) :=
    ((continuous_infDist_pt (s := U)).comp AffineMap.lineMap_continuous).continuousOn
  have hmem : c ∈ Set.Icc (infDist (AffineMap.lineMap u y (0 : ℝ) : Plane) U)
      (infDist (AffineMap.lineMap u y (1 : ℝ) : Plane) U) := by
    rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, infDist_zero_of_mem hu]
    exact ⟨hc0, hc⟩
  exact intermediate_value_Icc zero_le_one hcont hmem

/-- A point of the segment `[u, y]` splits `dist u y` exactly. -/
private lemma dist_lineMap_add {u y : Plane} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist u (AffineMap.lineMap u y t : Plane) + dist (AffineMap.lineMap u y t : Plane) y =
      dist u y := by
  rw [dist_comm u, dist_lineMap_left, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2)]
  ring

/-- The core of Lemma 2.1(b): on `Dense(W; s)`, every `u ∈ U` has a nucleus `x` within `√2 s` of
the collar, strictly closer to `u` than every point outside `U⁺⁺`, and with
`dist(x, U) ≤ 3/2 s + √2 s`. -/
private lemma exists_near_nucleus (η U : Set Plane) (s : ℝ) (hs : 0 < s)
    (hU : Bornology.IsBounded U) (hdense : Dense η (collar U s) s) (u : Plane) (hu : u ∈ U) :
    ∃ x ∈ η, x ∈ thicken (collar U s) (Real.sqrt 2 * s) ∧
      dist u x < infDist u (thicken U (9 / 2 * s))ᶜ ∧
      infDist x U ≤ 3 / 2 * s + Real.sqrt 2 * s := by
  have hUne : U.Nonempty := ⟨u, hu⟩
  have hsqrt := sqrt_two_lt_three
  have hε : 0 < (3 - Real.sqrt 2) * s := mul_pos (by linarith) hs
  -- a point `y ∉ U⁺⁺` almost realising `dist(u, (U⁺⁺)ᶜ)`
  obtain ⟨y, hyV, hyd⟩ := (infDist_lt_iff (thicken_compl_nonempty hU hs)).1
    (lt_add_of_pos_right (infDist u (thicken U (9 / 2 * s))ᶜ) hε)
  have hyU : 9 / 2 * s < infDist y U := by
    by_contra hcon
    exact hyV (mem_thicken_iff.2 ⟨hUne, not_lt.1 hcon⟩)
  -- the point `v'` of `[u, y]` at distance `3/2 s` from `U`
  obtain ⟨t, ht, hft⟩ := exists_lineMap_infDist_eq U hu (y := y) (c := 3 / 2 * s) (by positivity)
    (by linarith)
  set v' : Plane := AffineMap.lineMap u y t with hv'
  have hsum := dist_lineMap_add (u := u) (y := y) ht
  rw [← hv'] at hsum
  have hv'U : v' ∉ U := fun h => by
    rw [infDist_zero_of_mem h] at hft
    linarith
  have hv'W : v' ∈ collar U s := mem_collar_iff.2 ⟨hv'U, hUne, by rw [hft]; linarith⟩
  -- `v'` is at least `3 s` from `y`
  have hv'y : 3 * s < dist v' y := by
    have := infDist_le_infDist_add_dist (x := y) (y := v') (s := U)
    rw [dist_comm] at this
    linarith
  -- a nucleus in the grid square of `v'`
  obtain ⟨x, hxsq, hxη⟩ := hdense ⌊v' 0 / s⌋ ⌊v' 1 / s⌋ ⟨v', mem_gridSquare_floor hs v', hv'W⟩
  have hxv' : dist x v' ≤ Real.sqrt 2 * s :=
    dist_le_of_mem_gridSquare hs hxsq (mem_gridSquare_floor hs v')
  refine ⟨x, hxη, mem_thicken_iff.2 ⟨⟨v', hv'W⟩, (infDist_le_dist_of_mem hv'W).trans hxv'⟩, ?_, ?_⟩
  · have htri := dist_triangle u v' x
    rw [dist_comm v' x] at htri
    linarith
  · have := infDist_le_infDist_add_dist (x := x) (y := v') (s := U)
    linarith

/-- Lemma 2.1(b), exact locality: on `Dense(W; s)`, every `u ∈ U` has a nucleus `x ∈ η ∩ W^{(s)}`
strictly closer to `u` than every point outside `U⁺⁺ = {v : dist₂(v, U) ≤ 4.5 s}`. -/
theorem lemma_2_1_b_proved (η U : Set Plane) (s : ℝ) (hs : 0 < s) (hU : Bornology.IsBounded U)
    (hdense : Dense η (collar U s) s) (u : Plane) (hu : u ∈ U) :
    ∃ x ∈ η ∩ thicken (collar U s) (Real.sqrt 2 * s),
      dist u x < Metric.infDist u (thicken U (9 / 2 * s))ᶜ := by
  obtain ⟨x, hxη, hxW, hxd, -⟩ := exists_near_nucleus η U s hs hU hdense u hu
  exact ⟨x, ⟨hxη, hxW⟩, hxd⟩

/-- Lemma 2.1(b), "in particular": on `Dense(W; s)`, for every `u ∈ U` the nuclei whose closed
Voronoi cells contain `u` are the same for `η` and for `η ∩ U⁺⁺`. -/
theorem lemma_2_1_b_cells_proved (η U : Set Plane) (s : ℝ) (hs : 0 < s)
    (hU : Bornology.IsBounded U) (hdense : Dense η (collar U s) s) (u : Plane) (hu : u ∈ U)
    (y : Plane) :
    (y ∈ η ∧ u ∈ voronoiCell η y) ↔
      (y ∈ η ∩ thicken U (9 / 2 * s) ∧ u ∈ voronoiCell (η ∩ thicken U (9 / 2 * s)) y) := by
  obtain ⟨x, hxη, -, hxd, hxU⟩ := exists_near_nucleus η U s hs hU hdense u hu
  have hsqrt : Real.sqrt 2 * s < 3 * s := mul_lt_mul_of_pos_right sqrt_two_lt_three hs
  have hxV : x ∈ thicken U (9 / 2 * s) := mem_thicken_iff.2 ⟨⟨u, hu⟩, by linarith⟩
  constructor
  · rintro ⟨hyη, hcell⟩
    have hyV : y ∈ thicken U (9 / 2 * s) := by
      by_contra hyV
      have h1 : infDist u (thicken U (9 / 2 * s))ᶜ ≤ dist u y := infDist_le_dist_of_mem hyV
      have h2 : dist u y ≤ dist u x := hcell x hxη
      linarith
    exact ⟨⟨hyη, hyV⟩, fun x' hx' => hcell x' hx'.1⟩
  · rintro ⟨⟨hyη, -⟩, hcell⟩
    refine ⟨hyη, fun x' hx' => ?_⟩
    by_cases hx'V : x' ∈ thicken U (9 / 2 * s)
    · exact hcell x' ⟨hx', hx'V⟩
    · have h1 : infDist u (thicken U (9 / 2 * s))ᶜ ≤ dist u x' := infDist_le_dist_of_mem hx'V
      have h2 : dist u y ≤ dist u x := hcell x ⟨hxη, hxV⟩
      linarith

/-! ### Part (a) -/

/-- Every point of the collar of `U ⊆ closedBall 0 R` has coordinates bounded by `R + 3 s + 1`. -/
private lemma collar_coord_bound {U : Set Plane} {s R : ℝ} (hR : U ⊆ closedBall 0 R) {v : Plane}
    (hv : v ∈ collar U s) (k : Fin 2) : |v k| ≤ R + 3 * s + 1 := by
  obtain ⟨-, hUne, hvd⟩ := mem_collar_iff.1 hv
  obtain ⟨w, hwU, hvw⟩ := (infDist_lt_iff hUne).1 (show infDist v U < 3 * s + 1 by linarith)
  have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 (hR hwU)
  have htri := norm_sub_norm_le v w
  have hcoord : ‖v k‖ ≤ ‖v‖ := PiLp.norm_apply_le v k
  rw [dist_eq_norm] at hvw
  rw [Real.norm_eq_abs] at hcoord
  linarith

/-- A grid index whose square contains a point with `|a| ≤ B` lies in `[-(⌈B/s⌉+1), ⌈B/s⌉+1]`. -/
private lemma index_mem_Icc {s B a : ℝ} (hs : 0 < s) {i : ℤ} (ha : |a| ≤ B)
    (h1 : s * i ≤ a) (h2 : a ≤ s * (i + 1)) :
    i ∈ Set.Icc (-(⌈B / s⌉ + 1)) (⌈B / s⌉ + 1) := by
  have hc := Int.le_ceil (B / s)
  have hB : s * (B / s) = B := by field_simp
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have hi1 : (i : ℝ) ≤ B / s :=
    le_of_mul_le_mul_left (show s * i ≤ s * (B / s) by linarith) hs
  have hi2 : -(B / s) - 1 ≤ (i : ℝ) :=
    le_of_mul_le_mul_left (show s * (-(B / s) - 1) ≤ s * i by linarith) hs
  constructor
  · have : ((-(⌈B / s⌉ + 1) : ℤ) : ℝ) ≤ i := by push_cast; linarith
    exact_mod_cast this
  · have : (i : ℝ) ≤ ((⌈B / s⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- Only finitely many grid squares meet the collar of a bounded set. -/
private lemma collar_squares_finite {U : Set Plane} (hU : Bornology.IsBounded U) {s : ℝ}
    (hs : 0 < s) :
    {ij : ℤ × ℤ | (gridSquare s ij.1 ij.2 ∩ collar U s).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  refine ((Set.finite_Icc (-(⌈(R + 3 * s + 1) / s⌉ + 1)) (⌈(R + 3 * s + 1) / s⌉ + 1)).prod
    (Set.finite_Icc (-(⌈(R + 3 * s + 1) / s⌉ + 1)) (⌈(R + 3 * s + 1) / s⌉ + 1))).subset ?_
  rintro ⟨i, j⟩ ⟨v, hvsq, hvW⟩
  obtain ⟨h1, h2, h3, h4⟩ := mem_gridSquare_iff.1 hvsq
  exact ⟨index_mem_Icc hs (collar_coord_bound hR hvW 0) h1 h2,
    index_mem_Icc hs (collar_coord_bound hR hvW 1) h3 h4⟩

/-- Lemma 2.1(a), the union bound: `P[Dense(W; s)ᶜ] ≤ N_s(W) e^{-s²}`. -/
theorem lemma_2_1_a_proved {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (η : Ω → Set Plane)
    (U : Set Plane) (s : ℝ) (hs : 0 < s) (hU : Bornology.IsBounded U)
    (hvoid : ∀ i j : ℤ, P {ω | gridSquare s i j ∩ η ω = ∅} ≤ ENNReal.ofReal (Real.exp (-s ^ 2))) :
    P {ω | ¬ Dense (η ω) (collar U s) s} ≤
      ({ij : ℤ × ℤ | (gridSquare s ij.1 ij.2 ∩ collar U s).Nonempty}.ncard : ENNReal) *
        ENNReal.ofReal (Real.exp (-s ^ 2)) := by
  have hS := collar_squares_finite hU hs
  have hsub : {ω | ¬ Dense (η ω) (collar U s) s} ⊆
      ⋃ ij ∈ hS.toFinset, {ω | gridSquare s ij.1 ij.2 ∩ η ω = ∅} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Dense, not_forall] at hω
    obtain ⟨i, j, hne, hempty⟩ := hω
    exact Set.mem_iUnion₂.2 ⟨(i, j), hS.mem_toFinset.2 hne,
      Set.not_nonempty_iff_eq_empty.1 hempty⟩
  calc P {ω | ¬ Dense (η ω) (collar U s) s}
      ≤ P (⋃ ij ∈ hS.toFinset, {ω | gridSquare s ij.1 ij.2 ∩ η ω = ∅}) := measure_mono hsub
    _ ≤ ∑ ij ∈ hS.toFinset, P {ω | gridSquare s ij.1 ij.2 ∩ η ω = ∅} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _ij ∈ hS.toFinset, ENNReal.ofReal (Real.exp (-s ^ 2)) :=
      Finset.sum_le_sum fun ij _ => hvoid ij.1 ij.2
    _ = ({ij : ℤ × ℤ | (gridSquare s ij.1 ij.2 ∩ collar U s).Nonempty}.ncard : ENNReal) *
        ENNReal.ofReal (Real.exp (-s ^ 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hS]

end VoronoiPercolation
