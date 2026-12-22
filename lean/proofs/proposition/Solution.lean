import Target

-- Interval facts for the equal-rotation model. The two helper lemmas locate where cos takes
-- a given value and where it is positive on one period; the main proof combines them with
-- the quadratic bound 2c(1-c) <= 1/2 and sin^2 + cos^2 = 1.
open Real in
theorem EqualRotation.cos_eq_cos_period {θ a : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2*π) (ha0 : 0 ≤ a) (ha1 : a ≤ π) :
    Real.cos θ = Real.cos a ↔ θ = a ∨ θ = 2*π - a := by
  constructor
  · intro h
    rcases le_total θ π with hθ | hθ
    · left; exact Real.injOn_cos ⟨h0, hθ⟩ ⟨ha0, ha1⟩ h
    · right
      have h2 : Real.cos (2*π - θ) = Real.cos a := by rw [Real.cos_two_pi_sub]; exact h
      have := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨ha0, ha1⟩ h2
      linarith
  · rintro (h | h)
    · rw [h]
    · rw [h, Real.cos_two_pi_sub]

open Real in
theorem EqualRotation.cos_pos_period {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2*π) :
    0 < Real.cos θ ↔ θ < π/2 ∨ 3*π/2 < θ := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hn.1 (by linarith [hn.2])
    linarith
  · rintro (h | h)
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
    · rw [← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩

theorem wishpool_solution : wishpool_target_prop := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · intro θ
    have hc1 := Real.cos_le_one θ
    have hc2 := Real.neg_one_le_cos θ
    have hs := Real.sin_sq_add_cos_sq θ
    unfold tt_rotationAlpha tt_rotationRawExcess tt_rotationViolation
    refine ⟨le_max_left _ _, max_le (by norm_num) (by nlinarith [sq_nonneg (2*Real.cos θ - 1)]),
      by positivity, by nlinarith [sq_nonneg (Real.cos θ)]⟩
  · intro θ h0 h1
    have hc1 := Real.cos_le_one θ
    have hc2 := Real.neg_one_le_cos θ
    have hs := Real.sin_sq_add_cos_sq θ
    have e1 : Real.cos θ = 1 ↔ θ = 0 ∨ θ = 2*Real.pi := by
      have := EqualRotation.cos_eq_cos_period h0 h1 (le_refl 0) hpi.le
      rw [Real.cos_zero] at this; rw [this]; constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
    have em1 : Real.cos θ = -1 ↔ θ = Real.pi := by
      have := EqualRotation.cos_eq_cos_period h0 h1 hpi.le (le_refl _)
      rw [Real.cos_pi] at this; rw [this]; constructor
      · rintro (h | h) <;> linarith
      · intro h; left; exact h
    have ez : Real.cos θ = 0 ↔ θ = Real.pi/2 ∨ θ = 3*Real.pi/2 := by
      have := EqualRotation.cos_eq_cos_period h0 h1 (by linarith : (0:ℝ) ≤ Real.pi/2) (by linarith)
      rw [Real.cos_pi_div_two] at this; rw [this]; constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
    have eh : Real.cos θ = 1/2 ↔ θ = Real.pi/3 ∨ θ = 5*Real.pi/3 := by
      have := EqualRotation.cos_eq_cos_period h0 h1 (by linarith : (0:ℝ) ≤ Real.pi/3) (by linarith)
      rw [Real.cos_pi_div_three] at this; rw [this]; constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
    have ep := EqualRotation.cos_pos_period h0 h1
    unfold tt_rotationAlpha tt_rotationRawExcess tt_rotationViolation
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lt_max_iff]
      constructor
      · rintro (h | h)
        · exact absurd h (lt_irrefl 0)
        · have hcpos : 0 < Real.cos θ := by
            by_contra hn; push Not at hn; nlinarith
          have hclt : Real.cos θ < 1 := by
            by_contra hn; push Not at hn; nlinarith
          have hne : ¬ (θ = 0 ∨ θ = 2*Real.pi) := fun h' => by
            have := e1.mpr h'; linarith
          push Not at hne
          rcases ep.mp hcpos with h' | h'
          · left; exact ⟨lt_of_le_of_ne h0 (Ne.symm hne.1), h'⟩
          · right; exact ⟨h', lt_of_le_of_ne h1 hne.2⟩
      · intro h
        right
        have hcpos : 0 < Real.cos θ := ep.mpr (by rcases h with h | h; exact Or.inl h.2; exact Or.inr h.1)
        have hclt : Real.cos θ ≠ 1 := fun h' => by
          rcases e1.mp h' with h'' | h'' <;> rcases h with h | h <;> linarith
        have : Real.cos θ < 1 := lt_of_le_of_ne hc1 hclt
        nlinarith
    · constructor
      · intro h
        have hsq : Real.sin θ ^ 2 ≠ 0 := by intro h'; rw [h'] at h; norm_num at h
        refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> apply hsq
        · have := e1.mpr (Or.inl h'); nlinarith
        · have := em1.mpr h'; nlinarith
        · have := e1.mpr (Or.inr h'); nlinarith
      · rintro ⟨n0, npi, n2pi⟩
        have hne1 : Real.cos θ ≠ 1 := fun h => by rcases e1.mp h with h | h <;> contradiction
        have hnem1 : Real.cos θ ≠ -1 := fun h => npi (em1.mp h)
        have hlt : Real.cos θ < 1 := lt_of_le_of_ne hc1 hne1
        have hgt : -1 < Real.cos θ := lt_of_le_of_ne hc2 (Ne.symm hnem1)
        have : 0 < Real.sin θ ^ 2 := by nlinarith
        positivity
    · rw [← eh]
      constructor
      · intro h
        have hle : 2 * Real.cos θ * (1 - Real.cos θ) ≤ 1/2 := by nlinarith [sq_nonneg (2*Real.cos θ - 1)]
        have h2 : 2 * Real.cos θ * (1 - Real.cos θ) = 1/2 := by
          rcases max_choice 0 (2 * Real.cos θ * (1 - Real.cos θ)) with h' | h'
          · rw [h'] at h; norm_num at h
          · rw [h'] at h; exact h
        nlinarith [sq_nonneg (2*Real.cos θ - 1)]
      · intro h; rw [h]; norm_num
    · rw [← ez]
      constructor
      · intro h
        have : Real.sin θ ^ 2 = 1 := by linarith
        nlinarith [sq_nonneg (Real.cos θ)]
      · intro h
        have : Real.sin θ ^ 2 = 1 := by rw [h] at hs; linarith
        rw [this]

