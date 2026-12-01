import OMAReductions.R_oeis_a358692_R1

-- Step oeis-a358692.R1.H2: hypothesis H2 of reduction oeis-a358692.R1
-- Credit: @LK46DPA
-- H2 := (g 2 0 = 3)

open OMA.S_oeis_a358692

theorem OMA.solution : OMA.R_oeis_a358692_R1.H2 := by
  change g 2 0 = 3
  have hc1 : Nat.count Nat.Prime 3 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  have hnth1 : Nat.nth Nat.Prime 1 = 3 := by
    rw [← hc1]
    exact Nat.nth_count (by decide : Nat.Prime 3)
  have hc3 : Nat.count Nat.Prime 7 = 3 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  have hnth3 : Nat.nth Nat.Prime 3 = 7 := by
    rw [← hc3]
    exact Nat.nth_count (by decide : Nat.Prime 7)
  simp [g, s, hnth1, hnth3]

