import OMAReductions.R_oeis_a242425_R1

-- Step oeis-a242425.R1.H1: hypothesis H1 of reduction oeis-a242425.R1
-- Credit: @LK46DPA
-- H1 := ∀ p : ℕ, p ≤ 400 → Nat.Prime p → 5 < p → ∃ k q : ℕ, 0 < k ∧ k ^ 2 < p ∧ Nat.Prime q ∧ q < p ∧ k ^ 2 * q ≡ 1 [MOD p]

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

private def witnesses : List (ℕ × ℕ) := [(1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 2), (1, 2), (1, 2), (1, 2), (2, 3), (1, 2), (3, 3), (1, 2), (1, 2), (1, 2), (2, 13), (1, 2), (2, 5), (1, 2), (1, 2), (1, 2), (4, 13), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (3, 13), (1, 2), (3, 7), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (4, 7), (1, 2), (1, 2), (1, 2), (2, 31), (1, 2), (2, 11), (1, 2), (1, 2), (1, 2), (4, 3), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (5, 17), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (6, 41), (1, 2), (7, 5), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 17), (1, 2), (1, 2), (1, 2), (6, 2), (1, 2), (6, 71), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (4, 5), (1, 2), (1, 2), (1, 2), (3, 37), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 67), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 73), (1, 2), (1, 2), (1, 2), (4, 19), (1, 2), (3, 23), (1, 2), (1, 2), (1, 2), (6, 3), (1, 2), (3, 97), (1, 2), (1, 2), (1, 2), (8, 83), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (3, 113), (1, 2), (1, 2), (1, 2), (4, 41), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 103), (1, 2), (3, 31), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (6, 29), (1, 2), (7, 37), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (10, 11), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 41), (1, 2), (1, 2), (1, 2), (8, 107), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (6, 149), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (5, 43), (1, 2), (5, 29), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (5, 107), (1, 2), (3, 43), (1, 2), (1, 2), (1, 2), (4, 37), (1, 2), (10, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 53), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (6, 31), (1, 2), (1, 2), (1, 2), (3, 101), (1, 2), (4, 43), (1, 2), (1, 2), (1, 2), (10, 7), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (15, 17), (1, 2), (2, 181), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (5, 241), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 193), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (8, 37), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (7, 11), (1, 2), (3, 241), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (8, 13), (1, 2), (1, 2), (1, 2), (2, 211), (1, 2), (2, 71), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (5, 211), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (12, 113), (1, 2), (1, 2), (1, 2), (8, 277), (1, 2), (4, 137), (1, 2), (1, 2), (1, 2), (9, 227), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 83), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (6, 103), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (6, 241), (1, 2), (6, 223), (1, 2), (1, 2), (1, 2), (3, 157), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (13, 17), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (4, 23), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (3, 83), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (3, 337), (1, 2), (1, 2), (1, 2), (9, 331), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (3, 173), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (3, 353), (1, 2), (1, 2), (1, 2)]

private lemma check_all : (List.range 401).all (fun p =>
    if fastPrime p && decide (5 < p) then
      let (k, q) := witnesses.getD p (0, 0)
      fastPrime q && decide (0 < k ∧ k ^ 2 < p ∧ q < p ∧ (k ^ 2 * q) % p = 1 % p)
    else true) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a242425_R1.H1 := by
  intro p hp400 hp h5
  have hmem : p ∈ List.range 401 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp check_all p hmem
  have hfp : fastPrime p = true := (fastPrime_iff p).mpr hp
  simp only [hfp, decide_eq_true h5, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hall
  rcases h : witnesses.getD p (0, 0) with ⟨k, q⟩
  rw [h] at hall
  dsimp only at hall
  exact ⟨k, q, hall.2.1, hall.2.2.1, (fastPrime_iff q).mp hall.1, hall.2.2.2.1, hall.2.2.2.2⟩
