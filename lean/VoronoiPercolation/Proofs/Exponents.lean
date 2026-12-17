-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Logarithmic exponents under changes of scale and two-sided comparison. -/

open Filter Topology
namespace VoronoiPercolation

section Comparison

variable {ι : Type*} {l : Filter ι} {t f g : ι → ℝ} {a : ℝ}

/-- Multiplication by a positive constant does not change the exponent. -/
private lemma log_scale (ht : Tendsto t l (𝓝[>] 0)) (hf : ∀ᶠ i in l, 0 < f i)
    (h : Tendsto (fun i => Real.log (f i) / Real.log (t i)) l (𝓝 a))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun i => Real.log (c * f i) / Real.log (t i)) l (𝓝 a) := by
  have hzero : Tendsto (fun i => Real.log c / Real.log (t i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atBot (Real.tendsto_log_nhdsGT_zero.comp ht)
  have hsum := hzero.add h
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [hf] with i hi
  rw [Real.log_mul hc.ne' hi.ne', add_div]

/-- A two-sided comparison preserves the logarithmic exponent. Both inequalities
reverse on division by the eventually negative logarithm of the distance. -/
private lemma log_compare (ht : Tendsto t l (𝓝[>] 0)) (hf : ∀ᶠ i in l, 0 < f i)
    (h : Tendsto (fun i => Real.log (f i) / Real.log (t i)) l (𝓝 a))
    (hb : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in l, c * f i ≤ g i ∧ g i ≤ C * f i) :
    Tendsto (fun i => Real.log (g i) / Real.log (t i)) l (𝓝 a) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := hb
  have hneg : ∀ᶠ i in l, Real.log (t i) ≤ 0 :=
    (Real.tendsto_log_nhdsGT_zero.comp ht).eventually (eventually_le_atBot _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (log_scale ht hf h hC) (log_scale ht hf h hc)
  · filter_upwards [hneg, hf, hbound] with i hi hfi hbi
    exact div_le_div_of_nonpos_of_le hi (Real.log_le_log ((mul_pos hc hfi).trans_le hbi.1) hbi.2)
  · filter_upwards [hneg, hf, hbound] with i hi hfi hbi
    exact div_le_div_of_nonpos_of_le hi (Real.log_le_log (mul_pos hc hfi) hbi.1)

/-- Substitute a length scale comparable to the distance raised to power −4/3. -/
private lemma critical_scale {F : ℝ → ℝ} {L : ι → ℝ}
    (ht : Tendsto t l (𝓝[>] 0)) (hFpos : ∀ᶠ R in atTop, 0 < F R)
    (hF : Tendsto (fun R => Real.log (F R) / Real.log R) atTop (𝓝 a))
    (hL : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in l,
      c * t i ^ (-(4 / 3) : ℝ) ≤ L i ∧ L i ≤ C * t i ^ (-(4 / 3) : ℝ))
    (hg : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in l,
      c * F (L i) ≤ g i ∧ g i ≤ C * F (L i)) :
    Tendsto (fun i => Real.log (g i) / Real.log (t i)) l (𝓝 (a * (-(4 / 3)))) := by
  have hpos : ∀ᶠ i in l, 0 < t i := (tendsto_nhdsWithin_iff.mp ht).2
  have htop : Tendsto L l atTop := by
    obtain ⟨c, _, hc, _, hbound⟩ := hL
    exact tendsto_atTop_mono' l (hbound.mono fun _ h => h.1)
      (((tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(4 / 3 : ℝ) < 0)).comp ht).const_mul_atTop hc)
  have hscale : Tendsto (fun i => Real.log (L i) / Real.log (t i)) l (𝓝 (-(4 / 3))) := by
    refine log_compare (f := fun i => t i ^ (-(4 / 3) : ℝ)) ht
      (hpos.mono fun _ h => Real.rpow_pos_of_pos h _) ?_ hL
    apply tendsto_const_nhds.congr'
    filter_upwards [hpos, (Real.tendsto_log_nhdsGT_zero.comp ht).eventually
      (eventually_lt_atBot 0)] with i hi hneg
    change Real.log (t i) < 0 at hneg
    rw [Real.log_rpow hi, mul_div_cancel_right₀ _ hneg.ne]
  refine log_compare (f := fun i => F (L i)) ht (htop.eventually hFpos) ?_ hg
  apply ((hF.comp htop).mul hscale).congr'
  filter_upwards [htop.eventually (eventually_gt_atTop 1)] with i hi
  simp only [Function.comp_apply]
  exact div_mul_div_cancel₀ (Real.log_pos hi).ne'

end Comparison

private lemma from_right :
    Tendsto (fun p : ℝ => p - 1 / 2) (𝓝[>] (1 / 2)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hi : Tendsto (fun p : ℝ => p) (𝓝[>] (1 / 2)) (𝓝 (1 / 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [sub_self] using hi.sub_const (1 / 2)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact sub_pos.mpr hp

private lemma from_left :
    Tendsto (fun p : ℝ => 1 / 2 - p) (𝓝[<] (1 / 2)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hi : Tendsto (fun p : ℝ => p) (𝓝[<] (1 / 2)) (𝓝 (1 / 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hc : Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) (𝓝[<] (1 / 2)) (𝓝 (1 / 2)) :=
      tendsto_const_nhds
    simpa only [sub_self] using hc.sub hi
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact sub_pos.mpr hp

/-- A nonzero limit of logarithmic ratios forces eventual nonvanishing,
since the real logarithm in Lean takes value zero at zero. -/
private lemma log_mass {α : ℝ → ℝ}
    (hα : Tendsto (fun r => Real.log (α r) / Real.log r) atTop (𝓝 (-(5 / 48))))
    (n : ℕ) :
    Tendsto (fun r => Real.log (r ^ 2 * α r ^ n) / Real.log r)
      atTop (𝓝 (2 + (n : ℝ) * (-(5 / 48)))) := by
  apply ((hα.const_mul (n : ℝ)).const_add 2).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hα.eventually
    (eventually_ne_nhds (by norm_num : -(5 / 48 : ℝ) ≠ 0))] with r hr hne
  have hzero : α r ≠ 0 := fun he => hne (by simp [he])
  have hr₀ : 0 < r := by linarith
  have hl := (Real.log_pos hr).ne'
  rw [Real.log_mul (pow_ne_zero _ hr₀.ne') (pow_ne_zero _ hzero),
    Real.log_pow, Real.log_pow]
  push_cast
  field_simp

private lemma substitute_power {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun r => Real.log (f r) / Real.log r) atTop (𝓝 a)) :
    Tendsto (fun n => Real.log (f (n ^ (48 / 91 : ℝ))) / Real.log n)
      atTop (𝓝 (a * (48 / 91))) := by
  have ht := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 48 / 91)
  apply ((h.comp ht).mul_const (48 / 91 : ℝ)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
  have hl := (Real.log_pos hn).ne'
  simp only [Function.comp_apply, Real.log_rpow (show 0 < n by linarith)]
  field_simp

public theorem thm_1_3_b_exponent_proved (θ α L : ℝ → ℝ) (hαpos : ∀ᶠ R in atTop, 0 < α R)
    (hα : Tendsto (fun R => Real.log (α R) / Real.log R) atTop (𝓝 (-(5 / 48))))
    (hL : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ p in 𝓝[>] (1 / 2 : ℝ),
      c * (p - 1 / 2) ^ (-(4 / 3) : ℝ) ≤ L p ∧ L p ≤ C * (p - 1 / 2) ^ (-(4 / 3) : ℝ))
    (hθ : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ p in 𝓝[>] (1 / 2 : ℝ),
      c * α (L p) ≤ θ p ∧ θ p ≤ C * α (L p)) :
    Tendsto (fun p => Real.log (θ p) / Real.log (p - 1 / 2)) (𝓝[>] (1 / 2)) (𝓝 (5 / 36)) := by
  have ht := critical_scale (g := θ) (L := L) from_right hαpos hα hL hθ
  norm_num at ht ⊢
  exact ht

public theorem thm_1_3_c_exponent_proved (χ α L : ℝ → ℝ) (hαpos : ∀ᶠ R in atTop, 0 < α R)
    (hα : Tendsto (fun R => Real.log (α R) / Real.log R) atTop (𝓝 (-(5 / 48))))
    (hL : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ p in 𝓝[<] (1 / 2 : ℝ),
      c * (1 / 2 - p) ^ (-(4 / 3) : ℝ) ≤ L p ∧ L p ≤ C * (1 / 2 - p) ^ (-(4 / 3) : ℝ))
    (hχ : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ p in 𝓝[<] (1 / 2 : ℝ),
      c * (L p ^ 2 * α (L p) ^ 2) ≤ χ p ∧ χ p ≤ C * (L p ^ 2 * α (L p) ^ 2)) :
    Tendsto (fun p => Real.log (χ p) / Real.log (1 / 2 - p)) (𝓝[<] (1 / 2)) (𝓝 (-(43 / 18))) := by
  have hpos : ∀ᶠ R in atTop, 0 < R ^ 2 * α R ^ 2 := by
    filter_upwards [hαpos, eventually_gt_atTop (0 : ℝ)] with R ha hr
    exact mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos ha)
  have ht := critical_scale (F := fun R => R ^ 2 * α R ^ 2) (g := χ) (L := L)
    from_left hpos (log_mass hα 2) hL hχ
  norm_num at ht ⊢
  exact ht

public theorem thm_1_3_d_exponent_proved (α : ℝ → ℝ)
    (hα : Tendsto (fun R => Real.log (α R) / Real.log R) atTop (𝓝 (-(5 / 48)))) :
    Tendsto (fun t => Real.log (α t ^ 2) / Real.log t) atTop (𝓝 (-(5 / 24))) := by
  have ht := hα.const_mul (2 : ℝ)
  rw [show (2 : ℝ) * (-(5 / 48)) = -(5 / 24) by norm_num] at ht
  apply ht.congr'
  filter_upwards with t
  simp only [Real.log_pow, Nat.cast_ofNat, mul_div_assoc]

public theorem thm_1_3_e_substitution_proved (α : ℝ → ℝ)
    (hα : Tendsto (fun R => Real.log (α R) / Real.log R) atTop (𝓝 (-(5 / 48)))) :
    Tendsto (fun n => Real.log ((n ^ (48 / 91 : ℝ)) ^ 2 * α (n ^ (48 / 91 : ℝ))) / Real.log n)
        atTop (𝓝 1) ∧
      Tendsto (fun n => Real.log (α (n ^ (48 / 91 : ℝ))) / Real.log n) atTop (𝓝 (-(5 / 91))) := by
  have hm := log_mass hα 1
  simp only [pow_one] at hm
  have hm' := substitute_power (f := fun r => r ^ 2 * α r) hm
  have ha' := substitute_power (f := α) hα
  norm_num at hm' ha' ⊢
  exact ⟨hm', ha'⟩

public theorem thm_1_5_b_exponent_proved (α : ℝ → ℝ)
    (hα : Tendsto (fun R => Real.log (α R) / Real.log R) atTop (𝓝 (-(5 / 48)))) :
    Tendsto (fun r => Real.log (r ^ 2 * α r) / Real.log r) atTop (𝓝 (91 / 48)) := by
  have hm := log_mass hα 1
  norm_num at hm ⊢
  exact hm

public theorem thm_1_4_b_first_moment_proved (γ : ℝ) (hγ : 31 / 36 < γ) (Z : ℝ → ℝ)
    (hZ : ∀ᶠ n in atTop, 0 ≤ Z n)
    (hZexp : ∀ ε > 0, ∀ᶠ n in atTop, Z n ≤ n ^ (3 / 4 * (1 - γ) - 5 / 48 + ε)) :
    Tendsto Z atTop (𝓝 0) := by
  let ε : ℝ := 3 / 8 * (γ - 31 / 36)
  have he : 0 < ε := by unfold ε; linarith
  have hp : 3 / 4 * (1 - γ) - 5 / 48 + ε = -ε := by unfold ε; ring
  have hbound := hZexp ε he
  rw [hp] at hbound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_neg_atTop he) hZ hbound

end VoronoiPercolation
