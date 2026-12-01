import OMAReductions.R_oeis_a108393_R1

-- Step oeis-a108393.R1.H1: hypothesis H1 of reduction oeis-a108393.R1
-- Credit: @LK46DPA
-- H1 := ∀ p : ℕ, p ≤ 500 → p.Prime → p ∉ ({23, 83, 113, 811} : Finset ℕ) → ∃ k : ℕ, 1 ≤ k ∧ (p ^ 2 + k ^ 2).Prime ∧ p ^ 2 + k ^ 2 < (p + 1) ^ 2

private def hasDivFrom (n d : ℕ) : Bool :=
  if _h : d * d ≤ n then
    if n % d == 0 then true else hasDivFrom n (d + 1)
  else false
termination_by n + 1 - d
decreasing_by
  have : d ≤ d * d := Nat.le_mul_self d
  omega

private lemma hasDivFrom_false (n d : ℕ) (hd : 2 ≤ d) (h : hasDivFrom n d = false) :
    ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  intro k hk hkk
  rw [hasDivFrom] at h
  by_cases h1 : d * d ≤ n
  · simp only [h1, ↓reduceDIte] at h
    by_cases h2 : (n % d == 0) = true
    · simp only [h2, ↓reduceIte] at h
      exact absurd h (by decide)
    · simp only [h2, ↓reduceIte] at h
      intro hdvd
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [Nat.dvd_iff_mod_eq_zero] at hdvd
        exact h2 (by simpa using hdvd)
      · exact hasDivFrom_false n (d + 1) (by omega) h k hlt hkk hdvd
  · have : d * d ≤ k * k := Nat.mul_le_mul hk hk
    omega
termination_by n + 1 - d
decreasing_by
  have : d ≤ d * d := Nat.le_mul_self d
  omega

private lemma hasDivFrom_true (n d : ℕ) (hd : 2 ≤ d) (h : hasDivFrom n d = true) :
    ∃ k, d ≤ k ∧ k < n ∧ k ∣ n := by
  rw [hasDivFrom] at h
  by_cases h1 : d * d ≤ n
  · simp only [h1, ↓reduceDIte] at h
    by_cases h2 : (n % d == 0) = true
    · refine ⟨d, le_rfl, ?_, Nat.dvd_of_mod_eq_zero (by simpa using h2)⟩
      have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
      omega
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨k, hk, hkn, hdvd⟩ := hasDivFrom_true n (d + 1) (by omega) h
      exact ⟨k, by omega, hkn, hdvd⟩
  · simp only [h1, ↓reduceDIte] at h
    exact absurd h (by decide)
termination_by n + 1 - d
decreasing_by
  have : d ≤ d * d := Nat.le_mul_self d
  omega

private def fastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && !hasDivFrom n 2

private lemma fastPrime_iff (n : ℕ) : fastPrime n = true ↔ n.Prime := by
  simp only [fastPrime, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hn2, hdiv⟩
    by_contra hnp
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_sq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    exact hasDivFrom_false n 2 le_rfl hdiv n.minFac hm_prime.two_le hm_sq hm_dvd
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    by_contra hdiv
    have hdiv' : hasDivFrom n 2 = true := by
      cases hh : hasDivFrom n 2 <;> simp_all
    obtain ⟨k, hk2, hkn, hdvd⟩ := hasDivFrom_true n 2 le_rfl hdiv'
    rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl <;> omega

private def witnesses : List ℕ := [1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 4, 1, 2, 1, 1, 1, 2, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 4, 1, 1, 1, 1, 1, 2, 1, 1, 1, 4, 1, 8, 1, 1, 1, 2, 1, 1, 1, 1, 1, 10, 1, 1, 1, 1, 1, 6, 1, 10, 1, 1, 1, 1, 1, 2, 1, 1, 1, 6, 1, 2, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 10, 1, 2, 1, 1, 1, 10, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 1, 1, 1, 16, 1, 1, 1, 1, 1, 2, 1, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 14, 1, 4, 1, 1, 1, 1, 1, 10, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 10, 1, 1, 1, 1, 1, 4, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 8, 1, 16, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 18, 1, 1, 1, 8, 1, 4, 1, 1, 1, 2, 1, 1, 1, 1, 1, 10, 1, 16, 1, 1, 1, 1, 1, 1, 1, 1, 1, 14, 1, 1, 1, 1, 1, 18, 1, 1, 1, 1, 1, 8, 1, 1, 1, 1, 1, 10, 1, 6, 1, 1, 1, 1, 1, 2, 1, 1, 1, 4, 1, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 4, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6, 1, 1, 1, 1, 1, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 14, 1, 1, 1, 8, 1, 1, 1, 1, 1, 10, 1, 1, 1, 1, 1, 1, 1, 8, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 6, 1, 1, 1, 12, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 18, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 14, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6, 1, 12, 1, 1, 1, 1, 1, 4, 1, 1, 1, 28, 1, 1, 1, 1, 1, 10, 1, 1, 1, 1, 1, 1, 1, 12, 1, 1, 1, 6, 1, 2, 1, 1, 1, 12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 14, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1, 4, 1]

private lemma check_all : (List.range 501).all (fun p =>
    if fastPrime p && decide (p ≠ 23 ∧ p ≠ 83 ∧ p ≠ 113 ∧ p ≠ 811) then
      let k := witnesses.getD p 0
      decide (1 ≤ k ∧ p ^ 2 + k ^ 2 < (p + 1) ^ 2) && fastPrime (p ^ 2 + k ^ 2)
    else true) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a108393_R1.H1 := by
  intro p hp500 hp hpex
  have hmem : p ∈ List.range 501 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp check_all p hmem
  have hfp : fastPrime p = true := (fastPrime_iff p).mpr hp
  have hne : p ≠ 23 ∧ p ≠ 83 ∧ p ≠ 113 ∧ p ≠ 811 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpex
    exact hpex
  simp only [hfp, decide_eq_true hne, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hall
  exact ⟨witnesses.getD p 0, hall.1.1, (fastPrime_iff _).mp hall.2, hall.1.2⟩
