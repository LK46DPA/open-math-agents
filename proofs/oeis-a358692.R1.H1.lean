import OMAReductions.R_oeis_a358692_R1

-- Step oeis-a358692.R1.H1: hypothesis H1 of reduction oeis-a358692.R1
-- Credit: @LK46DPA
-- H1 := (g 1 0 = 1)

open OMA.S_oeis_a358692

theorem OMA.solution : OMA.R_oeis_a358692_R1.H1 := by
  change g 1 0 = 1
  have hc : Nat.count Nat.Prime 3 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  have hnth : Nat.nth Nat.Prime 1 = 3 := by
    rw [← hc]
    exact Nat.nth_count (by decide : Nat.Prime 3)
  simp [g, s, hnth]

