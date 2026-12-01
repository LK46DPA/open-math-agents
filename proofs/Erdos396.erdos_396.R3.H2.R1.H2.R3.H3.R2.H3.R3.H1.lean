import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R2.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R2.H3.R3
-- Credit: @LK46DPA
-- H1 := ∀ k t p : ℕ, p.Prime → 0 < t → p ≤ k + 1 → p ^ (k + 1) ∣ t * (k + 1).factorial ^ (k + 1)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3.H1 := by
  intro k t p hp _ hpk
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpk) _) t

