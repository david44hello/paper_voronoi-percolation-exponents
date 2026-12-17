-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VoronoiPercolation.Defs.TransferKernel

/-! Error propagation in the iterated integrals of the proof of Theorem 1.5(a). -/

open MeasureTheory
namespace VoronoiPercolation

private lemma weighted_integrable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {w f : α → ℝ}
    (hw : BoundedWeight w) (hf : BoundedWeight f) :
    Integrable (fun x => w x * f x) μ := by
  obtain ⟨C, hC⟩ := hw.2.2
  obtain ⟨D, hD⟩ := hf.2.2
  refine Integrable.of_bound (hw.1.mul hf.1).aestronglyMeasurable (C * D)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw.2.1 x) (hf.2.1 x))]
  exact mul_le_mul (hC x) (hD x) (hf.2.1 x) ((hw.2.1 x).trans (hC x))

/-- Apply a nonnegative integral to two pointwise comparisons. -/
private lemma weighted_bounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {w f g : α → ℝ} {d : ℝ}
    (hw : BoundedWeight w) (hf : BoundedWeight f) (hg : BoundedWeight g)
    (h : ∀ x, d * f x ≤ g x ∧ g x ≤ f x) :
    d * (∫ x, w x * f x ∂μ) ≤ (∫ x, w x * g x ∂μ) ∧
    (∫ x, w x * g x ∂μ) ≤ (∫ x, w x * f x ∂μ) := by
  have iF := weighted_integrable μ hw hf
  have iG := weighted_integrable μ hw hg
  rw [← integral_const_mul]
  refine ⟨integral_mono (iF.const_mul _) iG ?_, integral_mono iG iF ?_⟩
  · intro x
    change d * (w x * f x) ≤ w x * g x
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h x).1 (hw.2.1 x)
  · exact fun x => mul_le_mul_of_nonneg_left (h x).2 (hw.2.1 x)

private lemma transfer_bounds_aux {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (M : ℕ) (μ : ∀ i, Measure (X i)) (hμ : ∀ i ≤ M, IsFiniteMeasure (μ i))
    (k : ∀ i, X i → X (i + 1) → ℝ)
    (hk : ∀ i < M, BoundedWeight (Function.uncurry (k i)))
    (γ : ∀ i, X i → ℝ) (hγ : ∀ i ≤ M, BoundedWeight (γ i))
    (c : ℕ → ℝ) (hc : ∀ i < M, 0 ≤ c i)
    (hstep : ∀ i < M, ∀ x,
      c i * γ i x ≤ (∫ y, k i x y * γ (i + 1) y ∂μ (i + 1)) ∧
      (∫ y, k i x y * γ (i + 1) y ∂μ (i + 1)) ≤ γ i x)
    (d : ℝ) (hd : 0 ≤ d) (g : X M → ℝ) (hg : BoundedWeight g)
    (h : ∀ y, d * γ M y ≤ g y ∧ g y ≤ γ M y) (x : X 0) :
    d * (∏ i ∈ Finset.range M, c i) * γ 0 x ≤ transferProduct μ k M g x ∧
    transferProduct μ k M g x ≤ γ 0 x := by
  induction M generalizing d with
  | zero => simpa only [Finset.range_zero, Finset.prod_empty, mul_one, transferProduct] using h x
  | succ n ih =>
    have : IsFiniteMeasure (μ (n + 1)) := hμ _ le_rfl
    have hkn := hk n (Nat.lt_succ_self n)
    let G (z : X n) := ∫ y, k n z y * g y ∂μ (n + 1)
    have hG (z : X n) : (d * c n) * γ n z ≤ G z ∧ G z ≤ γ n z := by
      obtain ⟨C, hC⟩ := hkn.2.2
      have hz : BoundedWeight (k n z) :=
        ⟨hkn.1.comp measurable_prodMk_left, fun y => hkn.2.1 (z, y), C, fun y => hC (z, y)⟩
      have hb := weighted_bounds (μ (n + 1)) hz (hγ _ le_rfl) hg h
      have hs := hstep n (Nat.lt_succ_self n) z
      rw [mul_assoc]
      exact ⟨(mul_le_mul_of_nonneg_left hs.1 hd).trans hb.1, hb.2.trans hs.2⟩
    have hdc := mul_nonneg hd (hc n (Nat.lt_succ_self n))
    have hB : BoundedWeight G := by
      obtain ⟨C, hC⟩ := (hγ n (Nat.le_succ n)).2.2
      have hm : Measurable (Function.uncurry fun z y => k n z y * g y) :=
        hkn.1.mul (hg.1.comp measurable_snd)
      exact ⟨(hm.stronglyMeasurable.integral_prod_right (ν := μ (n+1))).measurable,
        fun z => (mul_nonneg hdc ((hγ n (Nat.le_succ n)).2.1 z)).trans (hG z).1,
        C, fun z => (hG z).2.trans (hC z)⟩
    rw [Finset.prod_range_succ, mul_comm _ (c n), ← mul_assoc, transferProduct]
    exact ih (fun i hi => hμ i (Nat.le_succ_of_le hi)) (fun i hi => hk i (Nat.lt_succ_of_lt hi))
      (fun i hi => hγ i (Nat.le_succ_of_le hi)) (fun i hi => hc i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi)) _ hdc G hB hG

/-- Equation (6.28). Multiplicative errors for the successive transfers accumulate
as a product. Here `c i` is the retained fraction at step `i` in (6.16). -/
public theorem transfer_product_bounds_proved {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (M : ℕ) (μ : ∀ i, Measure (X i)) (hμ : ∀ i ≤ M, IsFiniteMeasure (μ i))
    (k : ∀ i, X i → X (i + 1) → ℝ)
    (hk : ∀ i < M, BoundedWeight (Function.uncurry (k i)))
    (γ : ∀ i, X i → ℝ) (hγ : ∀ i ≤ M, BoundedWeight (γ i))
    (c : ℕ → ℝ) (hc : ∀ i < M, 0 ≤ c i)
    (hstep : ∀ i < M, ∀ x,
      c i * γ i x ≤ (∫ y, k i x y * γ (i + 1) y ∂μ (i + 1)) ∧
      (∫ y, k i x y * γ (i + 1) y ∂μ (i + 1)) ≤ γ i x) (x : X 0) :
    (∏ i ∈ Finset.range M, c i) * γ 0 x ≤ transferProduct μ k M (γ M) x ∧
    transferProduct μ k M (γ M) x ≤ γ 0 x := by
  simpa only [one_mul] using transfer_bounds_aux M μ hμ k hk γ hγ c hc hstep 1
    zero_le_one (γ M) (hγ M le_rfl) (fun _ => ⟨by rw [one_mul], le_rfl⟩) x

end VoronoiPercolation
