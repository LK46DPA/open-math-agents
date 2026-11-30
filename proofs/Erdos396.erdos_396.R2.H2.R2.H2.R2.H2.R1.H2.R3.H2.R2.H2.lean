import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2
-- Credit: @LK46DPA
-- H2 := ∀ p n i : ℕ, p.Prime → 2 * i < p → i ≤ n → p ∣ n - i →     p ∣ ((n - i) / p).centralBinom → p ∣ n.centralBinom

private lemma padicValNat_centralBinom_mul {p m : ℕ} [Fact p.Prime] :
    padicValNat p m.centralBinom + 2 * padicValNat p (Nat.factorial m) =
      padicValNat p (Nat.factorial (2 * m)) := by
  have hmul : m.centralBinom * (Nat.factorial m * Nat.factorial m) = Nat.factorial (2 * m) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hle : m ≤ 2 * m := by omega
    have := Nat.choose_mul_factorial_mul_factorial hle
    rw [show 2 * m - m = m by omega, mul_assoc] at this
    exact this
  have h1 : m.centralBinom ≠ 0 := (Nat.centralBinom_pos m).ne'
  have h2 : Nat.factorial m * Nat.factorial m ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero m)
  have hp := padicValNat.mul (p := p) (a := m.centralBinom)
    (b := Nat.factorial m * Nat.factorial m) h1 h2
  rw [hmul] at hp
  rw [hp, padicValNat.mul (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero m), two_mul]

private lemma padicValNat_factorial_div {p m b : ℕ} [Fact p.Prime]
    (hb : 2 ≤ b) (hm : Nat.log p m + 1 < b) :
    padicValNat p (Nat.factorial m) = m / p + padicValNat p (Nat.factorial (m / p)) := by
  have hp : p.Prime := Fact.out
  have hmlt : m < p ^ b :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt m) (Nat.pow_le_pow_right hp.pos (by omega))
  have hmp_lt : m / p < p ^ (b - 1) := by
    rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ, Nat.sub_add_cancel (by omega)]
    exact hmlt
  have hlog_mp : Nat.log p (m / p) < b - 1 := by
    by_cases h0 : m / p = 0
    · simp [h0]; omega
    · exact (Nat.log_lt_iff_lt_pow hp.one_lt h0).mpr hmp_lt
  rw [padicValNat_factorial (b := b) (by omega), padicValNat_factorial (b := b - 1) hlog_mp]
  have hsplit : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_one]
  congr 1
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
    show b - 2 = (b - 1) - 1 by omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show 2 + k = (1 + k) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2.H2 := by
  intro p n i hp hi2 hin hpdvd hq
  have : Fact p.Prime := ⟨hp⟩
  set q := (n - i) / p
  have hn : n = p * q + i := by
    have hmul : p * q = n - i := Nat.mul_div_cancel' hpdvd
    omega
  have hnp : n / p = q := by
    rw [hn, mul_comm p q, add_comm, Nat.add_mul_div_right _ _ hp.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have h2np : (2 * n) / p = 2 * q := by
    rw [hn, mul_add, ← mul_assoc, mul_comm 2 p, mul_assoc, mul_comm p (2 * q), add_comm,
      Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hi2, zero_add]
  set b := Nat.log p (2 * n) + 2
  have hb2 : 2 ≤ b := by omega
  have hlog_n : Nat.log p n + 1 < b := by
    have : Nat.log p n ≤ Nat.log p (2 * n) := Nat.log_mono_right (by omega)
    omega
  have hfn : padicValNat p (Nat.factorial n) = q + padicValNat p (Nat.factorial q) := by
    have := padicValNat_factorial_div hb2 hlog_n
    rwa [hnp] at this
  have hf2n : padicValNat p (Nat.factorial (2 * n)) =
      2 * q + padicValNat p (Nat.factorial (2 * q)) := by
    have := padicValNat_factorial_div hb2 (show Nat.log p (2 * n) + 1 < b by omega)
    rwa [h2np] at this
  have hval : padicValNat p n.centralBinom = padicValNat p q.centralBinom := by
    have h1 := @padicValNat_centralBinom_mul p n _
    have h2 := @padicValNat_centralBinom_mul p q _
    omega
  have hqpos : 0 < padicValNat p q.centralBinom :=
    one_le_padicValNat_of_dvd (Nat.centralBinom_pos q).ne' hq
  rw [← hval] at hqpos
  exact dvd_of_one_le_padicValNat hqpos
