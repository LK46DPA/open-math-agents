import OMAReductions.R_oeis_a246452_R1

-- Step oeis-a246452.R1.H1: hypothesis H1 of reduction oeis-a246452.R1
-- Credit: @LK46DPA
-- H1 := ∀ m : ℕ, m ≤ 400 → InA m → 1 < m → ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b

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

private def witnesses : List (ℕ × ℕ) := [(1, 1), (1, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 4), (1, 1), (1, 1), (1, 1), (4, 6), (1, 1), (1, 1), (1, 1), (4, 10), (1, 1), (2, 14), (1, 1), (1, 1), (1, 1), (4, 16), (1, 1), (1, 1), (1, 1), (4, 20), (1, 1), (2, 24), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (10, 26), (1, 1), (1, 1), (1, 1), (4, 36), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (14, 40), (1, 1), (2, 54), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (10, 56), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (20, 54), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (10, 74), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (6, 84), (1, 1), (1, 1), (1, 1), (4, 90), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (16, 94), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (6, 110), (1, 1), (1, 1), (1, 1), (4, 116), (1, 1), (1, 1), (1, 1), (4, 120), (1, 1), (2, 124), (1, 1), (1, 1), (1, 1), (4, 126), (1, 1), (1, 1), (1, 1), (4, 130), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (16, 130), (1, 1), (1, 1), (1, 1), (4, 146), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (6, 150), (1, 1), (1, 1), (1, 1), (4, 156), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (10, 160), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (6, 170), (1, 1), (1, 1), (1, 1), (4, 176), (1, 1), (1, 1), (1, 1), (4, 180), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (20, 184), (1, 1), (2, 204), (1, 1), (1, 1), (1, 1), (4, 206), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (14, 210), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (6, 224), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (6, 230), (1, 1), (1, 1), (1, 1), (4, 236), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (10, 240), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (6, 250), (1, 1), (1, 1), (1, 1), (4, 256), (1, 1), (1, 1), (1, 1), (4, 260), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (6, 264), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (10, 270), (1, 1), (1, 1), (1, 1), (4, 280), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (16, 284), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (6, 300), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (14, 300), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (20, 306), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (14, 326), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (10, 340), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (84, 300), (1, 1), (2, 384), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (10, 386), (1, 1), (1, 1), (1, 1), (4, 396)]

private lemma check_all : (List.range 401).all (fun m =>
    if fastPrime (m ^ 2 + 1) && decide (1 < m) then
      let (a, b) := witnesses.getD m (0, 0)
      fastPrime (a ^ 2 + 1) && fastPrime (b ^ 2 + 1) && decide (a ≤ b ∧ m = a + b)
    else true) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a246452_R1.H1 := by
  intro m hm400 hmA hm1
  have hmem : m ∈ List.range 401 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp check_all m hmem
  have hfp : fastPrime (m ^ 2 + 1) = true := (fastPrime_iff (m ^ 2 + 1)).mpr hmA
  simp only [hfp, decide_eq_true hm1, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hall
  rcases h : witnesses.getD m (0, 0) with ⟨a, b⟩
  rw [h] at hall
  dsimp only at hall
  exact ⟨a, b, (fastPrime_iff (a ^ 2 + 1)).mp hall.1.1,
    (fastPrime_iff (b ^ 2 + 1)).mp hall.1.2, hall.2.1, hall.2.2⟩
