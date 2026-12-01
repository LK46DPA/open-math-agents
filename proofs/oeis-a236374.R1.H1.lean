import OMAReductions.R_oeis_a236374_R1

-- Step oeis-a236374.R1.H1: hypothesis H1 of reduction oeis-a236374.R1
-- Credit: @LK46DPA
-- H1 := ∀ n : ℕ, n ≤ 100 → 31 < n → ∃ k, 0 < k ∧ k < n ∧ Good n k

open OMA.S_oeis_a236374

private def phiTable : List ℕ := [0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8, 20, 12, 18, 12, 28, 8, 30, 16, 20, 16, 24, 12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46, 16, 42, 20, 32, 24, 52, 18, 40, 24, 36, 28, 58, 16, 60, 30, 36, 32, 48, 20, 66, 32, 44, 24, 70, 24, 72, 36, 40, 36, 60, 24, 78, 32, 54, 40, 82, 24, 64, 42, 56, 40, 88, 24, 72, 44, 60, 46, 72, 32, 96, 42, 60, 40]

private def wit : List ℕ := [8, 13, 1, 2, 4, 3, 4, 22, 6, 21, 12, 3, 4, 1, 2, 23, 28, 8, 15, 1, 2, 12, 6, 2, 22, 42, 7, 11, 5, 16, 22, 3, 4, 10, 6, 1, 2, 4, 22, 6, 16, 9, 23, 7, 20, 9, 14, 27, 5, 17, 14, 8, 44, 10, 16, 5, 16, 9, 8, 18, 10, 5, 12, 6, 8, 17, 10, 15, 12]

private lemma phiTable_eq :
    (List.range 101).all (fun i => decide (phiTable[i]! = Nat.totient i)) = true := by
  decide +kernel

private lemma phi_lookup (i : ℕ) (hi : i ≤ 100) : phiTable[i]! = Nat.totient i := by
  have hmem : i ∈ List.range 101 := List.mem_range.mpr (by omega)
  have h := (List.all_eq_true.mp phiTable_eq) i hmem
  exact decide_eq_true_eq.mp h

private lemma prime_m (m : ℕ) (hm : m ∈ ([3, 7, 12, 15] : List ℕ)) :
    (2 ^ (m - 1) * Nat.totient m - 1).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · rw [show Nat.totient 3 = 2 by decide +kernel]; norm_num
  · rw [show Nat.totient 7 = 6 by decide +kernel]; norm_num
  · rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num
  · rw [show Nat.totient 15 = 8 by decide +kernel]; norm_num

private lemma wit_ok :
    (List.range 69).all (fun idx =>
      let n := idx + 32
      let k := wit[idx]!
      let s := 4 * phiTable[k]! + phiTable[n - k]!
      decide (0 < k ∧ k < n ∧ s % 8 = 0 ∧ s / 8 ∈ ([3, 7, 12, 15] : List ℕ))) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a236374_R1.H1 := by
  intro n h100 h31
  set idx := n - 32
  have hmem : idx ∈ List.range 69 := List.mem_range.mpr (by omega)
  have h := (List.all_eq_true.mp wit_ok) idx hmem
  dsimp only at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hk0, hkn, h8, hm⟩ := h
  have hn_eq : idx + 32 = n := by omega
  rw [hn_eq] at hkn h8 hm
  set k := wit[idx]!
  have hpk : phiTable[k]! = Nat.totient k := phi_lookup k (by omega)
  have hpnk : phiTable[n - k]! = Nat.totient (n - k) := phi_lookup (n - k) (by omega)
  rw [hpk, hpnk] at h8 hm
  refine ⟨k, hk0, hkn, Nat.dvd_of_mod_eq_zero h8, prime_m _ hm⟩
