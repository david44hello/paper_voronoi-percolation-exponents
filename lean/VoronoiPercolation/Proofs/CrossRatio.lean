-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cross-multiplied bound of Lemma 6.3

From the uniform factorization `κ⁻¹ a(z) b(z') ≤ k(z, z') ≤ a(z) b(z')` with `a, b ≥ 0`, the kernel satisfies
`k(z₁, z₁') k(z₂, z₂') ≤ κ² k(z₁, z₂') k(z₂, z₁')`: bound the left side above by `a(z₁) b(z₁') a(z₂) b(z₂')`,
rewrite it as `κ² (κ⁻¹ a(z₁) b(z₂')) (κ⁻¹ a(z₂) b(z₁'))`, and bound the two factors by the kernel from below.
-/

public section

namespace VoronoiPercolation

theorem lemma_6_3_cross_proved {X Y : Type*} (k : X → Y → ℝ) (a : X → ℝ) (b : Y → ℝ) (κ : ℝ)
    (hκ : 1 < κ) (ha : ∀ z, 0 ≤ a z) (hb : ∀ z', 0 ≤ b z')
    (hfac : ∀ z z', κ⁻¹ * a z * b z' ≤ k z z' ∧ k z z' ≤ a z * b z')
    (z₁ z₂ : X) (z₁' z₂' : Y) :
    k z₁ z₁' * k z₂ z₂' ≤ κ ^ 2 * k z₁ z₂' * k z₂ z₁' := by
  have hκ0 : 0 < κ := by linarith
  have hlow : ∀ z z', 0 ≤ κ⁻¹ * a z * b z' := fun z z' => by
    have := ha z; have := hb z'; positivity
  have hk0 : ∀ z z', 0 ≤ k z z' := fun z z' => (hlow z z').trans (hfac z z').1
  have hupper : k z₁ z₁' * k z₂ z₂' ≤ (a z₁ * b z₁') * (a z₂ * b z₂') :=
    mul_le_mul (hfac z₁ z₁').2 (hfac z₂ z₂').2 (hk0 _ _) (mul_nonneg (ha z₁) (hb z₁'))
  have hrewrite : (a z₁ * b z₁') * (a z₂ * b z₂') =
      κ ^ 2 * ((κ⁻¹ * a z₁ * b z₂') * (κ⁻¹ * a z₂ * b z₁')) := by
    field_simp
  have hlower : (κ⁻¹ * a z₁ * b z₂') * (κ⁻¹ * a z₂ * b z₁') ≤ k z₁ z₂' * k z₂ z₁' :=
    mul_le_mul (hfac z₁ z₂').1 (hfac z₂ z₁').1 (hlow _ _) (hk0 _ _)
  calc k z₁ z₁' * k z₂ z₂' ≤ (a z₁ * b z₁') * (a z₂ * b z₂') := hupper
    _ = κ ^ 2 * ((κ⁻¹ * a z₁ * b z₂') * (κ⁻¹ * a z₂ * b z₁')) := hrewrite
    _ ≤ κ ^ 2 * (k z₁ z₂' * k z₂ z₁') := by gcongr
    _ = κ ^ 2 * k z₁ z₂' * k z₂ z₁' := by ring

end VoronoiPercolation
