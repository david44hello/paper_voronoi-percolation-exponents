-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VoronoiPercolation.Defs.Geometry
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Deterministic locality and confinement across a black-screened annulus. -/

namespace VoronoiPercolation

private lemma grid_interval (s : ℝ) (hs : 0 < s) (a : ℝ) :
    ∃ i : ℤ, s * i ≤ a ∧ a ≤ s * (i + 1) := by
  refine ⟨⌊a / s⌋, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hs).mp (Int.floor_le _)
  · rw [mul_comm]
    exact ((div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)).le

private lemma coordinate_sq {s a b : ℝ} {i : ℤ}
    (ha : s * i ≤ a) (ha' : a ≤ s * (i + 1)) (hb : s * i ≤ b) (hb' : b ≤ s * (i + 1)) :
    dist a b ^ 2 ≤ s ^ 2 := by
  have h : dist a b ≤ s := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  exact pow_le_pow_left₀ dist_nonneg h 2

private lemma square_dist {r : ℝ} (hr : 0 < r) {i j : ℤ} {u v : Plane}
    (hu : u ∈ gridSquare (r / 16) i j) (hv : v ∈ gridSquare (r / 16) i j) :
    dist u v < 9 / 100 * r := by
  have h₀ := coordinate_sq hu.1 hu.2.1 hv.1 hv.2.1
  have h₁ := coordinate_sq hu.2.2.1 hu.2.2.2 hv.2.2.1 hv.2.2.2
  rw [← sq_lt_sq₀ dist_nonneg (show 0 ≤ 9 / 100 * r by linarith),
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  linarith only [h₀, h₁, sq_pos_of_pos hr]

private lemma radial_distance (u v : Plane) :
    -dist u v ≤ ‖u‖ - ‖v‖ ∧ ‖u‖ - ‖v‖ ≤ dist u v := by
  rw [← abs_le, dist_eq_norm]
  exact abs_norm_sub_norm_le u v

/-- Every point in the middle of the screen has a nearby black nucleus strictly
between the two boundary circles. -/
private lemma nearby {ηb : Set Plane} {r : ℝ} (hr : 0 < r) (hdense : DensePlus ηb r)
    {u : Plane} (hlo : 9 / 2 * r ≤ ‖u‖) (hhi : ‖u‖ ≤ 15 / 2 * r) :
    ∃ x ∈ ηb, 4 * r < ‖x‖ ∧ ‖x‖ < 8 * r ∧ dist u x < 9 / 100 * r := by
  have hs : 0 < r / 16 := by linarith
  obtain ⟨i, hi⟩ := grid_interval _ hs (u 0)
  obtain ⟨j, hj⟩ := grid_interval _ hs (u 1)
  have hu : u ∈ gridSquare (r / 16) i j := ⟨hi.1, hi.2, hj⟩
  have h (v : Plane) (hv : v ∈ gridSquare (r / 16) i j) :
      4 * r < ‖v‖ ∧ ‖v‖ < 8 * r := by
    obtain ⟨h₁,h₂⟩ := radial_distance u v
    have hd := square_dist hr hu hv
    constructor <;> linarith
  obtain ⟨x, hx, hxb⟩ := hdense i j (fun v hv => ⟨(h v hv).1.le, (h v hv).2.le⟩)
  exact ⟨x, hxb, (h x hx).1, (h x hx).2, square_dist hr hu hx⟩

/-- Interpolate a radius on a segment, retaining the distance identity. -/
private lemma between_radii {u y : Plane} {t : ℝ} (h₁ : ‖u‖ ≤ t) (h₂ : t ≤ ‖y‖) :
    ∃ v : Plane, ‖v‖ = t ∧ dist u v + dist v y = dist u y := by
  obtain ⟨v, hv, ht⟩ := (convex_segment (𝕜 := ℝ) u y).isPreconnected.intermediate_value
    (left_mem_segment _ _ _) (right_mem_segment _ _ _) continuous_norm.continuousOn
    (show t ∈ Set.Icc ‖u‖ ‖y‖ from ⟨h₁, h₂⟩)
  exact ⟨v, ht, dist_add_dist_of_mem_segment hv⟩

private lemma outer_screen {ηb : Set Plane} {r : ℝ} (hr : 0 < r) (hdense : DensePlus ηb r)
    {u y : Plane} (hu : u ∈ closedDisk (13 / 2 * r)) (hy : y ∉ closedDisk (8 * r)) :
    ∃ x ∈ ηb, 4 * r < ‖x‖ ∧ ‖x‖ < 8 * r ∧ dist u x < dist u y := by
  change ‖u‖ ≤ 13 / 2 * r at hu
  change ¬ ‖y‖ ≤ 8 * r at hy
  obtain ⟨v, hv, he⟩ := between_radii (u := u) (y := y) (t := 15 / 2 * r)
    (by linarith) (by linarith)
  obtain ⟨x, hx, hl, hh, hd⟩ := nearby (u := v) hr hdense (by linarith) hv.le
  refine ⟨x, hx, hl, hh, ?_⟩
  linarith only [hr, hy, hv, he, hd, (radial_distance v y).1, dist_triangle u v x]

private lemma inner_screen {ηb : Set Plane} {r : ℝ} (hr : 0 < r) (hdense : DensePlus ηb r)
    {u y : Plane} (hu : 11 / 2 * r ≤ ‖u‖) (hy : y ∈ closedDisk (4 * r)) :
    ∃ x ∈ ηb, 4 * r < ‖x‖ ∧ ‖x‖ < 8 * r ∧ dist u x < dist u y := by
  change ‖y‖ ≤ 4 * r at hy
  obtain ⟨v, hv, he⟩ := between_radii (u := y) (y := u) (t := 9 / 2 * r)
    (by linarith) (by linarith)
  obtain ⟨x, hx, hl, hh, hd⟩ := nearby (u := v) hr hdense hv.ge (by linarith)
  refine ⟨x, hx, hl, hh, ?_⟩
  rw [dist_comm y v, dist_comm v u, dist_comm y u] at he
  linarith only [hr, hy, hv, he, hd, (radial_distance v y).2, dist_triangle u v x]

private lemma cells_agree {η η' : Set Plane} {u : Plane} (hsub : η' ⊆ η)
    (h : ∀ z ∈ η, z ∉ η' → ∃ x ∈ η', dist u x < dist u z) (y : Plane) :
    (y ∈ η ∧ u ∈ voronoiCell η y) ↔ (y ∈ η' ∧ u ∈ voronoiCell η' y) := by
  constructor
  · rintro ⟨hy, hcell⟩
    refine ⟨?_, fun z hz => hcell z (hsub hz)⟩
    by_contra hn
    obtain ⟨x,hx,hd⟩ := h y hy hn
    exact hd.not_ge (hcell x (hsub hx))
  · rintro ⟨hy,hcell⟩
    refine ⟨hsub hy, fun z hz => ?_⟩
    by_cases hz' : z ∈ η'
    · exact hcell z hz'
    obtain ⟨x,hx,hd⟩ := h z hz hz'
    exact (hcell x hx).trans hd.le

public theorem lemma_6_1_item1_proved (ηb : Set Plane) (r : ℝ) (hr : 0 < r) (hdense : DensePlus ηb r)
    (u : Plane) (hu : u ∈ closedDisk (13 / 2 * r)) (y : Plane) (hy : y ∉ closedDisk (8 * r)) :
    ∃ x ∈ ηb, dist u x < dist u y := by
  obtain ⟨x, hx, _, _, hd⟩ := outer_screen hr hdense hu hy
  exact ⟨x, hx, hd⟩

public theorem lemma_6_1_item1_cells_proved (η ηb : Set Plane) (hb : ηb ⊆ η) (r : ℝ) (hr : 0 < r)
    (hdense : DensePlus ηb r) (u : Plane) (hu : u ∈ closedDisk (13 / 2 * r)) (y : Plane) :
    (y ∈ η ∧ u ∈ voronoiCell η y) ↔
      (y ∈ η ∩ closedDisk (8 * r) ∧ u ∈ voronoiCell (η ∩ closedDisk (8 * r)) y) := by
  refine cells_agree Set.inter_subset_left (fun z hz hn => ?_) y
  obtain ⟨x, hx, _, hh, hd⟩ := outer_screen (y := z) hr hdense hu (fun h => hn ⟨hz, h⟩)
  exact ⟨x, ⟨hb hx, hh.le⟩, hd⟩

public theorem lemma_6_1_item2_proved (ηb : Set Plane) (r : ℝ) (hr : 0 < r) (hdense : DensePlus ηb r)
    (u : Plane) (hu : 11 / 2 * r ≤ ‖u‖) (y : Plane) (hy : y ∈ closedDisk (4 * r)) :
    ∃ x ∈ ηb, dist u x < dist u y := by
  obtain ⟨x, hx, _, _, hd⟩ := inner_screen hr hdense hu hy
  exact ⟨x, hx, hd⟩

public theorem lemma_6_1_item2_cells_proved (η ηb : Set Plane) (hb : ηb ⊆ η) (r : ℝ) (hr : 0 < r)
    (hdense : DensePlus ηb r) (u : Plane) (hu : 11 / 2 * r ≤ ‖u‖) (y : Plane) :
    (y ∈ η ∧ u ∈ voronoiCell η y) ↔
      (y ∈ η \ closedDisk (4 * r) ∧ u ∈ voronoiCell (η \ closedDisk (4 * r)) y) := by
  refine cells_agree Set.sdiff_subset (fun z hz hn => ?_) y
  have hz' : z ∈ closedDisk (4 * r) := by
    by_contra h
    exact hn ⟨hz, h⟩
  obtain ⟨x, hx, hl, _, hd⟩ := inner_screen hr hdense hu hz'
  exact ⟨x, ⟨hb hx, not_le.mpr hl⟩, hd⟩

public theorem lemma_6_1_item3_cells_proved (η ηb : Set Plane) (hb : ηb ⊆ η) (r : ℝ) (hr : 0 < r)
    (hdense : DensePlus ηb r) (u : Plane) (hu : u ∈ closedAnnulus (11 / 2 * r) (13 / 2 * r))
    (y : Plane) :
    (y ∈ η ∧ u ∈ voronoiCell η y) ↔
      (y ∈ η ∩ closedAnnulus (4 * r) (8 * r) ∧
        u ∈ voronoiCell (η ∩ closedAnnulus (4 * r) (8 * r)) y) := by
  refine cells_agree Set.inter_subset_left (fun z hz hn => ?_) y
  rcases le_or_gt ‖z‖ (4 * r) with hz' | hz'
  · obtain ⟨x, hx, hl, hh, hd⟩ := inner_screen (y := z) hr hdense hu.1 hz'
    exact ⟨x, ⟨hb hx, hl.le, hh.le⟩, hd⟩
  · have hout : z ∉ closedDisk (8 * r) := fun h => hn ⟨hz, hz'.le, h⟩
    obtain ⟨x, hx, hl, hh, hd⟩ := outer_screen (u := u) hr hdense hu.2 hout
    exact ⟨x, ⟨hb hx, hl.le, hh.le⟩, hd⟩

public theorem lemma_6_1_item3_inside_proved (η ηb : Set Plane) (hb : ηb ⊆ η) (r : ℝ) (hr : 0 < r)
    (hdense : DensePlus ηb r) (x : Plane)
    (hx : (voronoiCell η x ∩ closedAnnulus (29 / 5 * r) (31 / 5 * r)).Nonempty) :
    voronoiCell η x ⊆ {v | 28 / 5 * r < ‖v‖ ∧ ‖v‖ < 32 / 5 * r} := by
  obtain ⟨u, hcell, hlo, hhi⟩ := hx
  obtain ⟨a, ha, _, _, hnear⟩ := nearby (u := u) hr hdense (by linarith) (by linarith)
  have hux := (hcell a (hb ha)).trans_lt hnear
  intro v hv
  -- A cell reaching distance r/5 would have to beat a screened competitor
  -- near the point at distance r/5 on the segment. Compare at v directly.
  have huv : dist u v < r / 5 := by
    by_contra! hfar
    have ht : r / 5 ∈ Set.Icc (dist u u) (dist u v) := by
      rw [dist_self]
      exact ⟨by linarith, hfar⟩
    obtain ⟨w, hw, hw'⟩ := (convex_segment (𝕜 := ℝ) u v).isPreconnected.intermediate_value
      (left_mem_segment _ _ _) (right_mem_segment _ _ _)
      (continuous_const.dist continuous_id).continuousOn ht
    change dist u w = r / 5 at hw'
    obtain ⟨h₁,h₂⟩ := radial_distance u w
    obtain ⟨b, hbb, _, _, hd⟩ := nearby (u := w) hr hdense (by linarith) (by linarith)
    have htri := dist_triangle v w b
    rw [dist_comm v w] at htri
    linarith only [hr, hd, hux, htri, hv b (hb hbb), hw', dist_add_dist_of_mem_segment hw,
      dist_triangle_right u v x]
  obtain ⟨h₁,h₂⟩ := radial_distance u v
  exact ⟨by linarith, by linarith⟩

end VoronoiPercolation
