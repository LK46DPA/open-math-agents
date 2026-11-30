import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R2.H2.R2
-- Credit: @LK46DPA
-- H1 := ∀ C : ℝ, ∀ᶠ N : ℕ in atTop,     32 * (C * (N : ℝ) / Real.log (N : ℝ) ^ 5) * Real.log (N : ℝ) ^ 4 ≤ (N : ℝ)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R2.H1 := by
  intro C
  have hlog : ∀ᶠ N : ℕ in Filter.atTop, max (32 * C) 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hN2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ N := Filter.eventually_ge_atTop 2
  filter_upwards [hlog, hN2] with N h1 h2
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) h1)
  have hC : 32 * C ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) h1
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (pow_pos hlog_pos 5)]
  have hmul : 32 * (C * (N : ℝ)) * Real.log (N : ℝ) ^ 4 ≤ (N : ℝ) * Real.log (N : ℝ) ^ 5 := by
    calc 32 * (C * (N : ℝ)) * Real.log (N : ℝ) ^ 4
        = (32 * C) * ((N : ℝ) * Real.log (N : ℝ) ^ 4) := by ring
      _ ≤ Real.log (N : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
      _ = (N : ℝ) * Real.log (N : ℝ) ^ 5 := by ring
  exact hmul

