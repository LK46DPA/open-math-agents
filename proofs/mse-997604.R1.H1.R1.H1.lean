import OMAReductions.R_mse_997604_R1_H1_R1

-- Step mse-997604.R1.H1.R1.H1: hypothesis H1 of reduction mse-997604.R1.H1.R1
-- Credit: @LK46DPA
-- H1 := ∀ a b : ℝ, 2 ≤ a → a ≤ b →   a / 4 - a / (160 * Real.log a) ≤ b / 4 - b / (160 * Real.log b)

theorem OMA.solution : OMA.R_mse_997604_R1_H1_R1.H1 := by
  let f : ℝ → ℝ := fun x => x / 4 - x / (160 * Real.log x)
  have hf_mono : MonotoneOn f (Set.Ici (2 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
    · refine (continuousOn_id.div_const 4).sub ?_
      refine continuousOn_id.div (continuousOn_const.mul (Real.continuousOn_log.mono ?_)) ?_
      · intro x hx
        simp only [Set.mem_Ici] at hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith
      · intro x hx
        simp only [Set.mem_Ici] at hx
        have hlog : 0 < Real.log x := Real.log_pos (by linarith)
        positivity
    · intro x hx
      rw [interior_Ici] at hx
      simp only [Set.mem_Ioi] at hx
      have hx0 : x ≠ 0 := by linarith
      have hlog : 0 < Real.log x := Real.log_pos (by linarith)
      have hden : 160 * Real.log x ≠ 0 := by positivity
      have h1 : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x :=
        (hasDerivAt_id x).div_const 4
      have h2 : HasDerivAt (fun t : ℝ => t / (160 * Real.log t))
          ((1 * (160 * Real.log x) - x * (160 * x⁻¹)) / (160 * Real.log x) ^ 2) x :=
        (hasDerivAt_id x).div ((Real.hasDerivAt_log hx0).const_mul 160) hden
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      simp only [Set.mem_Ioi] at hx
      have hx0 : x ≠ 0 := by linarith
      have hlog : 0 < Real.log x := Real.log_pos (by linarith)
      have hden : 160 * Real.log x ≠ 0 := by positivity
      have h1 : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x :=
        (hasDerivAt_id x).div_const 4
      have h2 : HasDerivAt (fun t : ℝ => t / (160 * Real.log t))
          ((1 * (160 * Real.log x) - x * (160 * x⁻¹)) / (160 * Real.log x) ^ 2) x :=
        (hasDerivAt_id x).div ((Real.hasDerivAt_log hx0).const_mul 160) hden
      have hd : deriv f x = 1 / 4 - (1 * (160 * Real.log x) - x * (160 * x⁻¹)) / (160 * Real.log x) ^ 2 :=
        (h1.sub h2).deriv
      rw [hd]
      have hsimpl : 1 / 4 - (1 * (160 * Real.log x) - x * (160 * x⁻¹)) / (160 * Real.log x) ^ 2 =
          (40 * (Real.log x) ^ 2 - Real.log x + 1) / (160 * (Real.log x) ^ 2) := by
        field_simp [hx0, hlog.ne']
        ring
      rw [hsimpl]
      refine div_nonneg ?_ (by positivity)
      nlinarith [sq_nonneg (Real.log x - 1 / 80)]
  intro a b ha hab
  exact hf_mono ha (le_trans ha hab) hab
