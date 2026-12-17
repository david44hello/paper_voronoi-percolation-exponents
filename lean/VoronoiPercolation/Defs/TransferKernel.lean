-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod

/-! Finite chains of integral operators for Lemma 6.4. -/

@[expose] public section

open MeasureTheory
namespace VoronoiPercolation

noncomputable section

/-- A measurable nonnegative real function with a finite pointwise upper bound. -/
def BoundedWeight {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∃ C : ℝ, ∀ x, f x ≤ C

/-- The cross-multiplied bound of (6.22), including pairs with zero entries. -/
def KernelRatio {α β : Type*} (κ : ℝ) (k : α → β → ℝ) : Prop :=
  ∀ x₁ x₂ y₁ y₂, k x₁ y₁ * k x₂ y₂ ≤ κ ^ 2 * k x₁ y₂ * k x₂ y₁

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) (k : ∀ i, X i → X (i + 1) → ℝ)

/-- Apply the last operator to the terminal weight, then work toward the initial space.
Here `k i` is the kernel from space `i` to space `i + 1`, numbered `i + 1` in the paper. -/
def transferProduct : ∀ n : ℕ, (X n → ℝ) → X 0 → ℝ
  | 0, g => g
  | n + 1, g => transferProduct n (fun x => ∫ y, k n x y * g y ∂μ (n + 1))

/-- The iterated integral in (6.23). Only spaces 0 through M are used. -/
def transferIntegral (M : ℕ) (u : X 0 → ℝ) (g : X M → ℝ) : ℝ :=
  ∫ x, u x * transferProduct μ k M g x ∂μ 0

end

end VoronoiPercolation
