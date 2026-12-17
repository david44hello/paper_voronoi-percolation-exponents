-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VoronoiPercolation.Defs.TransferKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ratio contraction for a chain of measurable kernels

Push the two initial weights forward together. If their ratio lies in an interval,
the two residuals obtained by subtracting the lower endpoint and subtracting from
the upper endpoint are nonnegative. Integrating (6.22) against their product
gives the sharp contraction without choosing densities or dividing at zeros.
-/

open MeasureTheory
namespace VoronoiPercolation

noncomputable section

section Integration

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {u v : α → ℝ} {k : α → β → ℝ}

private lemma BoundedWeight.bound (hu : BoundedWeight u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, u x ≤ C := by
  obtain ⟨C, hC⟩ := hu.2.2
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

private lemma BoundedWeight.integrable (hu : BoundedWeight u) (μ : Measure α)
    [IsFiniteMeasure μ] : Integrable u μ := by
  obtain ⟨C, hC⟩ := hu.2.2
  exact Integrable.of_bound hu.1.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu.2.1 x)]
      exact hC x)

private lemma BoundedWeight.mul (hu : BoundedWeight u) (hv : BoundedWeight v) :
    BoundedWeight (fun x => u x * v x) := by
  obtain ⟨C, hC, h⟩ := hu.bound
  obtain ⟨D, _, hd⟩ := hv.bound
  exact ⟨hu.1.mul hv.1, fun x => mul_nonneg (hu.2.1 x) (hv.2.1 x),
    C * D, fun x => mul_le_mul (h x) (hd x) (hv.2.1 x) hC⟩

private lemma BoundedWeight.comp {f : β → α} (hu : BoundedWeight u) (hf : Measurable f) :
    BoundedWeight (fun x => u (f x)) := by
  obtain ⟨C, hC⟩ := hu.2.2
  exact ⟨hu.1.comp hf, fun x => hu.2.1 _, C, fun x => hC _⟩

private def push (μ : Measure α) (k : α → β → ℝ) (u : α → ℝ) (y : β) : ℝ :=
  ∫ x, u x * k x y ∂μ

private lemma push_weight (μ : Measure α) [IsFiniteMeasure μ]
    (hk : BoundedWeight (Function.uncurry k)) (hu : BoundedWeight u) :
    BoundedWeight (push μ k u) := by
  have h : BoundedWeight (Function.uncurry fun x y => u x * k x y) :=
    (hu.comp measurable_fst).mul hk
  obtain ⟨C, hC⟩ := h.2.2
  refine ⟨(h.1.stronglyMeasurable.integral_prod_left (μ := μ)).measurable,
    fun y => integral_nonneg (fun x => h.2.1 (x, y)), ∫ _ : α, C ∂μ, fun y => ?_⟩
  exact integral_mono ((h.comp measurable_prodMk_right).integrable μ)
    (integrable_const C) (fun x => hC (x, y))

private lemma push_duality (hk : BoundedWeight (Function.uncurry k))
    (hu : BoundedWeight u) {g : β → ℝ} (hg : BoundedWeight g) :
    (∫ x, u x * (∫ y, k x y * g y ∂ν) ∂μ) =
      ∫ y, push μ k u y * g y ∂ν := by
  have h : BoundedWeight (Function.uncurry fun x y => u x * k x y * g y) :=
    ((hu.comp measurable_fst).mul hk).mul (hg.comp measurable_snd)
  have hswap := integral_integral_swap (h.integrable (μ.prod ν))
  simp_rw [integral_mul_const, mul_assoc, integral_const_mul] at hswap
  exact hswap

omit [IsFiniteMeasure μ] in
private lemma cross_integral {f g p q : α → ℝ} {c : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hp : Integrable p μ) (hq : Integrable q μ)
    (h : ∀ x z, f x * g z ≤ c * p x * q z) :
    (∫ x, f x ∂μ) * (∫ z, g z ∂μ) ≤ c * (∫ x, p x ∂μ) * (∫ z, q z ∂μ) := by
  have hi (x : α) : f x * (∫ z, g z ∂μ) ≤ c * p x * (∫ z, q z ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono (hg.const_mul _) (hq.const_mul _) (h x)
  have h' := integral_mono (hf.mul_const _) ((hp.const_mul c).mul_const _) hi
  rwa [integral_mul_const, integral_mul_const, integral_const_mul] at h'

end Integration

/-- The scalar odds bound, with no endpoint exclusions. -/
private lemma odds_bound {κ w a b : ℝ} (hκ : 1 < κ) (hw : 0 < w)
    (ha : a ≤ w) (hb : 0 ≤ b) (h : a * (w - b) ≤ κ ^ 2 * b * (w - a)) :
    a - b ≤ (κ - 1) / (κ + 1) * w := by
  have hpos : 0 < (κ + 1) * w - (κ - 1) * (a - b) := by
    nlinarith only [hw, mul_nonneg (sub_nonneg.mpr hκ.le)
      (show 0 ≤ w - (a - b) by linarith only [ha, hb])]
  have hprod : 0 ≤ ((κ - 1) * w - (κ + 1) * (a - b)) *
      ((κ + 1) * w - (κ - 1) * (a - b)) := by
    have hsq := mul_nonneg (show 0 ≤ κ ^ 2 - 1 by nlinarith) (sq_nonneg (w - a - b))
    linarith only [h, hsq]
  have hd := nonneg_of_mul_nonneg_left hprod hpos
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < κ + 1 by linarith)]
  linarith only [hd]

/-- Multiplicative form of an interval bound on the ratio, valid also at zeros. -/
private def InBand {α : Type*} (u v : α → ℝ) (w : ℝ) : Prop :=
  ∃ m : ℝ, ∀ x, m * v x ≤ u x ∧ u x ≤ (m + w) * v x

section Contraction

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {u v : α → ℝ} {k : α → β → ℝ} {κ w m : ℝ}

/-- The integrated odds inequality for the lower and upper residuals. -/
private lemma residual_cross (μ : Measure α) [IsFiniteMeasure μ]
    (hk : BoundedWeight (Function.uncurry k)) (hr : KernelRatio κ k)
    (hu : BoundedWeight u) (hv : BoundedWeight v)
    (h : ∀ x, m * v x ≤ u x ∧ u x ≤ (m + w) * v x) (y z : β) :
    (push μ k u y - m * push μ k v y) * ((m + w) * push μ k v z - push μ k u z) ≤
    κ ^ 2 * (push μ k u z - m * push μ k v z) * ((m + w) * push μ k v y - push μ k u y) := by
  let A (t : β) (x : α) := u x * k x t - m * (v x * k x t)
  let B (t : β) (x : α) := (m + w) * (v x * k x t) - u x * k x t
  have iu (t : β) : Integrable (fun x => u x * k x t) μ :=
    (hu.mul (hk.comp measurable_prodMk_right)).integrable μ
  have iv (t : β) : Integrable (fun x => v x * k x t) μ :=
    (hv.mul (hk.comp measurable_prodMk_right)).integrable μ
  have ia (t : β) : Integrable (A t) μ := (iu t).sub ((iv t).const_mul m)
  have ib (t : β) : Integrable (B t) μ := ((iv t).const_mul _).sub (iu t)
  have point (x x' : α) : A y x * B z x' ≤ κ ^ 2 * A z x * B y x' := by
    have hs := mul_le_mul_of_nonneg_left (hr x x' y z)
      (mul_nonneg (sub_nonneg.mpr (h x).1) (sub_nonneg.mpr (h x').2))
    unfold A B
    linarith only [hs]
  have hs := cross_integral (ia y) (ib z) (ia z) (ib y) point
  simp only [A, B, integral_sub (iu _) ((iv _).const_mul _),
    integral_sub ((iv _).const_mul _) (iu _), integral_const_mul] at hs
  exact hs

private lemma ratio_step {u₁ u₂ v₁ v₂ : ℝ}
    (hκ : 1 < κ) (hw : 0 < w) (h₁ : 0 < v₁) (h₂ : 0 < v₂)
    (hu : u₁ ≤ (m + w) * v₁) (hl : m * v₂ ≤ u₂)
    (h : (u₁ - m * v₁) * ((m + w) * v₂ - u₂) ≤
      κ ^ 2 * (u₂ - m * v₂) * ((m + w) * v₁ - u₁)) :
    u₁ / v₁ - u₂ / v₂ ≤ (κ - 1) / (κ + 1) * w := by
  let a := u₁ / v₁ - m
  let b := u₂ / v₂ - m
  have ha : a ≤ w := sub_le_iff_le_add'.mpr ((div_le_iff₀ h₁).mpr hu)
  have hb : 0 ≤ b := sub_nonneg.mpr ((le_div_iff₀ h₂).mpr hl)
  have he₁ : u₁ - m * v₁ = a * v₁ := by unfold a; rw [sub_mul, div_mul_cancel₀ _ h₁.ne']
  have he₂ : u₂ - m * v₂ = b * v₂ := by unfold b; rw [sub_mul, div_mul_cancel₀ _ h₂.ne']
  have ho : a * (w - b) ≤ κ ^ 2 * b * (w - a) := by
    apply le_of_mul_le_mul_right _ (mul_pos h₁ h₂)
    rw [he₁, he₂, show (m + w) * v₂ - u₂ = (w - b) * v₂ by linarith only [he₂],
      show (m + w) * v₁ - u₁ = (w - a) * v₁ by linarith only [he₁]] at h
    linarith only [h]
  simpa only [a, b, sub_sub_sub_cancel_right] using odds_bound hκ hw ha hb ho

omit [MeasurableSpace β] in
private lemma band_of_ratios {U V : β → ℝ} {d : ℝ} (hV : ∀ y, 0 ≤ V y)
    (h : ∀ y, m * V y ≤ U y ∧ U y ≤ (m + w) * V y)
    (hpair : ∀ y z, 0 < V y → 0 < V z → U y / V y - U z / V z ≤ d) :
    InBand U V d := by
  let S := {q : ℝ | ∃ y, 0 < V y ∧ q = U y / V y}
  have hb : BddBelow S := by
    refine ⟨m, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (le_div_iff₀ hy).mpr (h y).1
  refine ⟨sInf S, fun y => ?_⟩
  rcases (hV y).eq_or_lt with hy | hy
  · simpa only [← hy, mul_zero] using h y
  · have hyS : U y / V y ∈ S := ⟨y, hy, rfl⟩
    refine ⟨(le_div_iff₀ hy).mp (csInf_le hb hyS), (div_le_iff₀ hy).mp ?_⟩
    apply sub_le_iff_le_add.mp
    refine le_csInf ⟨_, hyS⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact sub_le_comm.mp (hpair y z hy hz)

private lemma integrate_band (μ : Measure α) [IsFiniteMeasure μ]
    (hu : BoundedWeight u) (hv : BoundedWeight v) {g : α → ℝ} (hg : BoundedWeight g)
    (h : ∀ x, m * v x ≤ u x ∧ u x ≤ (m + w) * v x) :
    m * (∫ x, v x * g x ∂μ) ≤ (∫ x, u x * g x ∂μ) ∧
      (∫ x, u x * g x ∂μ) ≤ (m + w) * (∫ x, v x * g x ∂μ) := by
  have iu := (hu.mul hg).integrable μ
  have iv := (hv.mul hg).integrable μ
  rw [← integral_const_mul, ← integral_const_mul]
  constructor
  · exact integral_mono (iv.const_mul _) iu (fun x => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h x).1 (hg.2.1 x))
  · exact integral_mono iu (iv.const_mul _) (fun x => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h x).2 (hg.2.1 x))

private lemma contract_band (μ : Measure α) [IsFiniteMeasure μ]
    (hk : BoundedWeight (Function.uncurry k)) (hr : KernelRatio κ k) (hκ : 1 < κ)
    (hu : BoundedWeight u) (hv : BoundedWeight v) (hw : 0 < w) (h : InBand u v w) :
    InBand (push μ k u) (push μ k v) ((κ - 1) / (κ + 1) * w) := by
  obtain ⟨a, ha⟩ := h
  have hb (y : β) : a * push μ k v y ≤ push μ k u y ∧
      push μ k u y ≤ (a + w) * push μ k v y :=
    integrate_band μ hu hv (hk.comp measurable_prodMk_right) ha
  apply band_of_ratios (push_weight μ hk hv).2.1 hb
  intro y z hy hz
  exact ratio_step hκ hw hy hz (hb y).2 (hb z).1 (residual_cross μ hk hr hu hv ha y z)

end Contraction

section Iteration

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) (k : ∀ i, X i → X (i + 1) → ℝ)
  {κ : ℝ} {u v : X 0 → ℝ}

/-- At every scale the forward weights represent the two original functionals
on all terminal tests. The band shrinks before any terminal test is chosen. -/
private lemma iterated_band (hκ : 1 < κ)
    (hu : BoundedWeight u) (hv : BoundedWeight v) (huv : ∀ x, u x ≤ v x)
    (n : ℕ) (hμ : ∀ i ≤ n, IsFiniteMeasure (μ i))
    (hk : ∀ i < n, BoundedWeight (Function.uncurry (k i)))
    (hr : ∀ i < n, KernelRatio κ (k i)) :
    ∃ U V : X n → ℝ, BoundedWeight U ∧ BoundedWeight V ∧
      InBand U V (((κ - 1) / (κ + 1)) ^ n) ∧
      ∀ g : X n → ℝ, BoundedWeight g →
        transferIntegral μ k n u g = (∫ x, U x * g x ∂μ n) ∧
        transferIntegral μ k n v g = (∫ x, V x * g x ∂μ n) := by
  induction n with
  | zero =>
    refine ⟨u, v, hu, hv, ⟨0, fun x => ?_⟩, fun g _ => ?_⟩
    · simpa only [zero_mul, pow_zero, zero_add, one_mul] using And.intro (hu.2.1 x) (huv x)
    · simp only [transferIntegral, transferProduct, and_self]
  | succ n ih =>
    have : IsFiniteMeasure (μ n) := hμ n (Nat.le_succ n)
    have : IsFiniteMeasure (μ (n + 1)) := hμ _ le_rfl
    obtain ⟨U, V, hU, hV, hb, hrep⟩ :=
      ih (fun i hi => hμ i (Nat.le_succ_of_le hi)) (fun i hi => hk i (Nat.lt_succ_of_lt hi))
        (fun i hi => hr i (Nat.lt_succ_of_lt hi))
    have hkn := hk n (Nat.lt_succ_self n)
    have hpow : 0 < ((κ - 1) / (κ + 1)) ^ n :=
      pow_pos (div_pos (sub_pos.mpr hκ) (by linarith)) _
    refine ⟨push (μ n) (k n) U, push (μ n) (k n) V, push_weight _ hkn hU,
      push_weight _ hkn hV, ?_, ?_⟩
    · rw [pow_succ']
      exact contract_band _ hkn (hr n (Nat.lt_succ_self n)) hκ hU hV hpow hb
    · intro g hg
      have hflip : BoundedWeight (Function.uncurry (fun y x => k n x y)) :=
        hkn.comp measurable_swap
      have hp : BoundedWeight (fun x => ∫ y, k n x y * g y ∂μ (n + 1)) := by
        simp_rw [mul_comm (k n _ _)]
        exact push_weight (μ (n + 1)) hflip hg
      obtain ⟨hleft, hright⟩ := hrep _ hp
      simp only [transferIntegral, transferProduct] at hleft hright ⊢
      exact ⟨hleft.trans (push_duality hkn hU hg), hright.trans (push_duality hkn hV hg)⟩

end Iteration

/-- Lemma 6.4. Measurable Birkhoff–Hopf contraction by the sharp factor at each step. -/
public theorem lemma_6_4_proved {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (M : ℕ) (_hM : 1 ≤ M) (μ : ∀ i, Measure (X i))
    (hμ : ∀ i ≤ M, IsFiniteMeasure (μ i))
    (k : ∀ i, X i → X (i + 1) → ℝ) (κ : ℝ) (hκ : 1 < κ)
    (hk : ∀ i < M, BoundedWeight (Function.uncurry (k i)))
    (hr : ∀ i < M, KernelRatio κ (k i))
    (u v : X 0 → ℝ) (hu : BoundedWeight u) (hv : BoundedWeight v) (huv : ∀ x, u x ≤ v x)
    (g₁ g₂ : X M → ℝ) (hg₁ : BoundedWeight g₁) (hg₂ : BoundedWeight g₂)
    (h₁ : 0 < transferIntegral μ k M v g₁) (h₂ : 0 < transferIntegral μ k M v g₂) :
    |transferIntegral μ k M u g₁ / transferIntegral μ k M v g₁ -
      transferIntegral μ k M u g₂ / transferIntegral μ k M v g₂| ≤
      ((κ - 1) / (κ + 1)) ^ M := by
  have : IsFiniteMeasure (μ M) := hμ _ le_rfl
  obtain ⟨U, V, hU, hV, ⟨m, hm⟩, hrep⟩ := iterated_band μ k hκ hu hv huv M hμ hk hr
  have bound (g : X M → ℝ) (hg : BoundedWeight g) (hpos : 0 < transferIntegral μ k M v g) :
      m ≤ transferIntegral μ k M u g / transferIntegral μ k M v g ∧
      transferIntegral μ k M u g / transferIntegral μ k M v g ≤
        m + ((κ - 1) / (κ + 1)) ^ M := by
    rw [le_div_iff₀ hpos, div_le_iff₀ hpos, (hrep g hg).1, (hrep g hg).2]
    exact integrate_band _ hU hV hg hm
  have hb₁ := bound g₁ hg₁ h₁
  have hb₂ := bound g₂ hg₂ h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith only [hb₁.1, hb₁.2, hb₂.1, hb₂.2]

end

end VoronoiPercolation
