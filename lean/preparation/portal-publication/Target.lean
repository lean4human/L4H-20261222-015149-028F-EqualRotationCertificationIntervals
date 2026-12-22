import Mathlib

noncomputable def tt_rotationRawExcess (θ : ℝ) : ℝ := 2 * Real.cos θ * (1 - Real.cos θ)
noncomputable def tt_rotationViolation (θ : ℝ) : ℝ := (Real.sin θ)^2 / 4
noncomputable def tt_rotationAlpha (θ : ℝ) : ℝ := max 0 (tt_rotationRawExcess θ)

def wishpool_target_prop : Prop :=
  (∀ θ : ℝ, 0 ≤ tt_rotationAlpha θ ∧ tt_rotationAlpha θ ≤ 1/2 ∧
    0 ≤ tt_rotationViolation θ ∧ tt_rotationViolation θ ≤ 1/4) ∧
  (∀ θ : ℝ, 0 ≤ θ → θ ≤ 2*Real.pi →
    ((0 < tt_rotationAlpha θ) ↔
      ((0 < θ ∧ θ < Real.pi/2) ∨ (3*Real.pi/2 < θ ∧ θ < 2*Real.pi))) ∧
    ((0 < tt_rotationViolation θ) ↔ (θ ≠ 0 ∧ θ ≠ Real.pi ∧ θ ≠ 2*Real.pi)) ∧
    (tt_rotationAlpha θ = 1/2 ↔ θ = Real.pi/3 ∨ θ = 5*Real.pi/3) ∧
    (tt_rotationViolation θ = 1/4 ↔ θ = Real.pi/2 ∨ θ = 3*Real.pi/2))
