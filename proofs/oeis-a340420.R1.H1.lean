import OMAReductions.R_oeis_a340420_R1

-- Step oeis-a340420.R1.H1: hypothesis H1 of reduction oeis-a340420.R1
-- Credit: @LK46DPA
-- H1 := ∀ n : ℕ, n ≤ 100 → 1 ≤ n → ∃ k : ℕ, step^[k] n = 1

open OMA.S_oeis_a340420

private def fastPrime (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range 18).all (fun d => decide (d < 2) || decide (m ≤ d) || decide (m % d ≠ 0))

private lemma fastPrime_eq (m : ℕ) (hm : m ≤ 323) :
    fastPrime m = decide (Nat.Prime m) := by
  by_cases h : fastPrime m = true
  · rw [h, eq_comm, decide_eq_true_iff]
    simp only [fastPrime, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨hm2, hd⟩
    by_contra hnp
    have hmf_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hmf_pos : 0 < m.minFac := Nat.minFac_pos m
    have hmf_ne1 : m.minFac ≠ 1 := (Nat.minFac_prime (by omega)).ne_one
    have hmf_lt : m.minFac < m := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
      exact hnp (heq ▸ Nat.minFac_prime (by omega)))
    have hmf_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_le17 : m.minFac < 18 := by nlinarith
    have hspec := hd m.minFac hmf_le17
    rcases hspec with (h1 | h2) | h3
    · omega
    · omega
    · exact h3 (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · have hf : fastPrime m = false := Bool.eq_false_iff.mpr h
    rw [hf, eq_comm, decide_eq_false_iff_not]
    simp only [fastPrime, Bool.and_eq_false_iff, List.all_eq_false, List.mem_range,
      Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le, not_not,
      decide_eq_false_iff_not] at hf
    rcases hf with hm2 | ⟨d, _, ⟨hd2, hdm⟩, hdvd⟩
    · intro hp; have := hp.two_le; omega
    · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hdvd) hd2 hdm

private def fastStep (m : ℕ) : ℕ :=
  if m % 2 = 0 then m / 2
  else if fastPrime m then 3 * m + 1
  else m - 1

private lemma fastStep_eq (m : ℕ) (hm : m ≤ 323) : fastStep m = step m := by
  unfold fastStep step
  rw [fastPrime_eq m hm]
  simp

private def reaches : ℕ → ℕ → Bool
  | 0, n => decide (n = 1)
  | fuel + 1, n => if n = 1 then true else decide (n ≤ 323) && reaches fuel (fastStep n)

private lemma reaches_sound (fuel n : ℕ) (h : reaches fuel n = true) :
    ∃ k : ℕ, step^[k] n = 1 := by
  induction fuel generalizing n with
  | zero => exact ⟨0, by simpa [reaches] using h⟩
  | succ fuel ih =>
    dsimp [reaches] at h
    split_ifs at h with h1
    · exact ⟨0, by simpa using h1⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hle, hrec⟩ := h
      obtain ⟨k, hk⟩ := ih (fastStep n) hrec
      rw [fastStep_eq n hle] at hk
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma all_ok :
    (List.range 101).all (fun n => decide (n < 1) || reaches 36 n) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a340420_R1.H1 := by
  intro n h100 h1
  have hmem : n ∈ List.range 101 := List.mem_range.mpr (by omega)
  have hok := (List.all_eq_true.mp all_ok) n hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with hlt | hreach
  · omega
  · exact reaches_sound 36 n hreach
