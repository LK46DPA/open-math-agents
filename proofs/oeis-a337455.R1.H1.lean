import OMAReductions.R_oeis_a337455_R1

-- Step oeis-a337455.R1.H1: hypothesis H1 of reduction oeis-a337455.R1
-- Credit: @LK46DPA
-- H1 := (∃ C N : ℕ, ∀ n ≥ N, OMA.S_oeis_a337455.a n ≤ C * n) →     ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (OMA.S_oeis_a337455.a n : ℝ) ≤ C * (n : ℝ)

theorem OMA.solution : OMA.R_oeis_a337455_R1.H1 := by
  rintro ⟨C, N, hC⟩
  let D : ℕ := max C (∑ i ∈ Finset.range N, OMA.S_oeis_a337455.a i)
  refine ⟨(D : ℝ), fun n hn => ?_⟩
  have hnat : OMA.S_oeis_a337455.a n ≤ D * n := by
    by_cases hN : N ≤ n
    · exact (hC n hN).trans (Nat.mul_le_mul_right n (le_max_left _ _))
    · have hnN : n ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hsum : OMA.S_oeis_a337455.a n ≤ ∑ i ∈ Finset.range N, OMA.S_oeis_a337455.a i :=
        Finset.single_le_sum (f := OMA.S_oeis_a337455.a) (fun _ _ => Nat.zero_le _) hnN
      calc OMA.S_oeis_a337455.a n ≤ D := hsum.trans (le_max_right _ _)
        _ = D * 1 := (mul_one D).symm
        _ ≤ D * n := Nat.mul_le_mul_left D hn
  exact_mod_cast hnat
