import OMAReductions.R_oeis_a294730_R1

-- Step oeis-a294730.R1.H1: hypothesis H1 of reduction oeis-a294730.R1
-- Credit: @LK46DPA
-- H1 := ∀ m n : ℕ, 0 < m → 6 ∣ m → n.Prime →     m.divisors.card = 2*n → m = 3*2^(n-1) ∨ m = 2*3^(n-1)

private lemma mul_three_eq_two_prime {x y z n : ℕ} (hn : n.Prime)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 1 ≤ z) (h : x * y * z = 2 * n) : z = 1 := by
  by_contra hz1
  have hz2 : 2 ≤ z := by omega
  have hnd : n ∣ x * (y * z) := ⟨2, by linarith⟩
  have h2n : 2 ≤ n := hn.two_le
  rcases hn.dvd_mul.mp hnd with hnx | hnyz
  · have hle := Nat.le_of_dvd (by omega) hnx
    have hyz : 4 ≤ y * z := by nlinarith
    have h4 : 4 * n ≤ x * y * z := by nlinarith
    linarith
  · rcases hn.dvd_mul.mp hnyz with hny | hnz
    · have hle := Nat.le_of_dvd (by omega) hny
      have hxz : 4 ≤ x * z := by nlinarith
      have h4 : 4 * n ≤ x * y * z := by nlinarith
      linarith
    · have hle := Nat.le_of_dvd (by omega) hnz
      have hxy : 4 ≤ x * y := by nlinarith
      have h4 : 4 * n ≤ x * y * z := by nlinarith
      linarith

theorem OMA.solution : OMA.R_oeis_a294730_R1.H1 := by
  intro m n hm h6m hn hcard
  have h2m : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, dvd_trans (by decide) h6m, hm.ne'⟩
  have h3m : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, dvd_trans (by decide) h6m, hm.ne'⟩
  have h3mem : 3 ∈ m.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide, h3m⟩
  have hprod : m.divisors.card =
      (m.factorization 2 + 1) * (m.factorization 3 + 1) *
        ∏ p ∈ (m.primeFactors.erase 2).erase 3, (m.factorization p + 1) := by
    rw [Nat.card_divisors hm.ne', ← Finset.mul_prod_erase _ _ h2m,
      ← Finset.mul_prod_erase _ _ h3mem, mul_assoc]
  rw [hcard] at hprod
  set a := m.factorization 2
  set b := m.factorization 3
  set R := ∏ p ∈ (m.primeFactors.erase 2).erase 3, (m.factorization p + 1)
  have ha1 : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd (by decide) hm.ne' (dvd_trans (by decide) h6m)
  have hb1 : 1 ≤ b := Nat.Prime.factorization_pos_of_dvd (by decide) hm.ne' (dvd_trans (by decide) h6m)
  have hR1 : 1 ≤ R := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have hR_eq : R = 1 := mul_three_eq_two_prime hn (by omega) (by omega) hR1 hprod.symm
  have hsub : m.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hp_er : p ∈ (m.primeFactors.erase 2).erase 3 :=
      Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hp⟩⟩
    have hge2 : 2 ≤ m.factorization p + 1 := by
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hp_dvd : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
      have := hp_prime.factorization_pos_of_dvd hm.ne' hp_dvd
      omega
    have hdvd_R : m.factorization p + 1 ∣ R :=
      Finset.dvd_prod_of_mem _ hp_er
    rw [hR_eq] at hdvd_R
    have := Nat.le_of_dvd (by decide) hdvd_R
    omega
  have hm_eq : m = 2 ^ a * 3 ^ b := by
    have hfac := Nat.factorization_prod_pow_eq_self hm.ne'
    rw [← hfac]
    have hsupp : m.factorization.support = ({2, 3} : Finset ℕ) := by
      ext p
      rw [Nat.support_factorization]
      constructor
      · exact fun h => hsub h
      · intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> assumption
    rw [Finsupp.prod, hsupp, Finset.prod_pair (by decide)]
  rw [hR_eq, mul_one] at hprod
  have hnd : n ∣ (a + 1) * (b + 1) := ⟨2, by linarith⟩
  rcases hn.dvd_mul.mp hnd with hna | hnb
  · obtain ⟨k, hk⟩ := hna
    have hk1 : k * (b + 1) = 2 := by
      have : n * (k * (b + 1)) = n * 2 := by
        calc n * (k * (b + 1)) = (n * k) * (b + 1) := by ring
        _ = (a + 1) * (b + 1) := by rw [hk]
        _ = n * 2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hn.pos this
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by simp [h] at hk1)
    have hb_eq : b = 1 := by nlinarith
    have hk_eq : k = 1 := by nlinarith
    have ha_eq : a = n - 1 := by
      have hn1 : 1 ≤ n := hn.one_le
      rw [hk_eq, mul_one] at hk
      omega
    left
    rw [hm_eq, ha_eq, hb_eq, pow_one]
    ring
  · obtain ⟨k, hk⟩ := hnb
    have hk1 : (a + 1) * k = 2 := by
      have : n * ((a + 1) * k) = n * 2 := by
        calc n * ((a + 1) * k) = (a + 1) * (n * k) := by ring
        _ = (a + 1) * (b + 1) := by rw [hk]
        _ = n * 2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hn.pos this
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by simp [h] at hk1)
    have ha_eq : a = 1 := by nlinarith
    have hk_eq : k = 1 := by nlinarith
    have hb_eq : b = n - 1 := by
      have hn1 : 1 ≤ n := hn.one_le
      rw [hk_eq, mul_one] at hk
      omega
    right
    rw [hm_eq, ha_eq, hb_eq, pow_one]

