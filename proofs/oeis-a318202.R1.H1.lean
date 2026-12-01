import OMAReductions.R_oeis_a318202_R1

-- Step oeis-a318202.R1.H1: hypothesis H1 of reduction oeis-a318202.R1
-- Credit: @LK46DPA
-- H1 := ∀ p : ℕ, p ≤ 400 → p.Prime → 11 ≤ p → ∃ a b c : ℕ, Twin a ∧ Twin b ∧ Twin c ∧ p = a + b + c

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

private def fastTwin (q : ℕ) : Bool :=
  fastPrime q && (fastPrime (q + 2) || fastPrime (q - 2))

private lemma fastTwin_sound {q : ℕ} (h : fastTwin q = true) : OMA.S_oeis_a318202.Twin q := by
  simp only [fastTwin, Bool.and_eq_true, Bool.or_eq_true, fastPrime_iff] at h
  exact h

private def witnesses : List (ℕ × ℕ × ℕ) := [(3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 7), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 11), (3, 3, 5), (3, 3, 13), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 17), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 7, 19), (3, 3, 5), (3, 11, 17), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 31), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 7, 31), (3, 3, 5), (3, 11, 29), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 41), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 7, 43), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 13, 43), (3, 3, 5), (3, 17, 41), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 61), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 7, 61), (3, 3, 5), (3, 11, 59), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 73), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 7, 73), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 13, 73), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (5, 19, 73), (3, 3, 5), (3, 3, 5), (3, 3, 5), (11, 17, 73), (3, 3, 5), (3, 29, 71), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 101), (3, 3, 5), (3, 3, 103), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 107), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 17, 107), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 19, 109), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 31, 103), (3, 3, 5), (3, 29, 107), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 7, 139), (3, 3, 5), (3, 11, 137), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 151), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 11, 149), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 13, 151), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 19, 151), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 73, 103), (3, 3, 5), (3, 29, 149), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 7, 181), (3, 3, 5), (3, 11, 179), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 191), (3, 3, 5), (3, 3, 193), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 11, 197), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 29, 191), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 31, 193), (3, 3, 5), (3, 29, 197), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 227), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 7, 229), (3, 3, 5), (3, 11, 227), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 7, 241), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 13, 241), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 19, 241), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 73, 193), (3, 3, 5), (3, 29, 239), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 271), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 7, 271), (3, 3, 5), (3, 11, 269), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 7, 283), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 107, 197), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 109, 199), (3, 3, 5), (3, 29, 281), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 311), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 17, 311), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 107, 227), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 31, 313), (3, 3, 5), (3, 107, 239), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 347), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 7, 349), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 17, 347), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 59, 311), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 29, 347), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 31, 349), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 73, 313), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 3, 5), (3, 197, 197), (3, 3, 5), (3, 3, 5), (3, 3, 5)]

private lemma check_all : (List.range 401).all (fun p =>
    if fastPrime p && decide (11 ≤ p) then
      let (a, b, c) := witnesses.getD p (0, 0, 0)
      fastTwin a && fastTwin b && fastTwin c && decide (p = a + b + c)
    else true) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a318202_R1.H1 := by
  intro p hp400 hp h11
  have hmem : p ∈ List.range 401 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp check_all p hmem
  have hfp : fastPrime p = true := (fastPrime_iff p).mpr hp
  simp only [hfp, decide_eq_true h11, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hall
  rcases h : witnesses.getD p (0, 0, 0) with ⟨a, b, c⟩
  rw [h] at hall
  dsimp only at hall
  exact ⟨a, b, c, fastTwin_sound hall.1.1.1, fastTwin_sound hall.1.1.2,
    fastTwin_sound hall.1.2, hall.2⟩
