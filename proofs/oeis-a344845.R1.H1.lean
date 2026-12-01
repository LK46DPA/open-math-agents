import OMAReductions.R_oeis_a344845_R1

-- Step oeis-a344845.R1.H1: hypothesis H1 of reduction oeis-a344845.R1
-- Credit: @LK46DPA
-- H1 := (∀ n : ℕ, 1 ≤ n → 3 * m n ^ 2 < 4 * a n ^ 2) →   ∀ n : ℕ, 1 ≤ n → Real.sqrt (3 / 4) * (m n : ℝ) < (a n : ℝ)

open OMA.S_oeis_a344845

theorem OMA.solution : OMA.R_oeis_a344845_R1.H1 := by
  intro h n hn
  have hnat : (3 : ℝ) * (m n : ℝ) ^ 2 < 4 * (a n : ℝ) ^ 2 := by exact_mod_cast h n hn
  have hsq : (Real.sqrt (3 / 4) * (m n : ℝ)) ^ 2 < (a n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hsq

