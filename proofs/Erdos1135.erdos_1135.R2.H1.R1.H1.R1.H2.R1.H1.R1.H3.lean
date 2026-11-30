import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H1.R1
-- Credit: @LK46DPA
-- H3 := let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2   ∀ n : ℕ, 2048 < n → n % 16384 ∈ ([1191, 9383, 231, 4327, 6375, 7399, 8423, 12519, 14567, 15591, 7495, 15687, 4455, 12647, 3559, 5607, 6631, 7655, 11751, 13799, 14823, 15847, 615, 2663, 3687, 4711, 8807, 10855, 11879, 12903, 679, 1703, 5799, 7847, 8871, 9895, 13991, 16039, 7911, 16103, 3911, 5959, 6983, 8007, 12103, 14151, 15175, 16199, 935, 5031, 7079, 8103, 9127, 13223, 15271, 16295] : List ℕ) → ∃ k : ℕ, T^[k] n < n

private def T_step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private def sim (k a b : ℕ) : ℕ × ℕ :=
  match k with
  | 0 => (a, b)
  | k + 1 =>
    let p := sim k a b
    if p.1 % 2 = 0 then
      if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * (p.1 / 2), (3 * p.2 + 1) / 2)
    else (0, 0)

private lemma sim_sound (k a b q : ℕ) (hne : (sim k a b).1 ≠ 0) :
    (T_step^[k]) (a * q + b) = (sim k a b).1 * q + (sim k a b).2 := by
  induction k with
  | zero => simp [sim]
  | succ k ih =>
    simp only [sim] at hne ⊢
    split_ifs at hne with heven hbeven
    · have ih' := ih (by intro h; simp [h] at hne)
      rw [Function.iterate_succ_apply', ih']
      simp only [T_step]
      have h2a : (sim k a b).1 = 2 * ((sim k a b).1 / 2) := by omega
      have h2b : (sim k a b).2 = 2 * ((sim k a b).2 / 2) := by omega
      have heq : (sim k a b).1 * q + (sim k a b).2 =
          2 * ((sim k a b).1 / 2 * q + (sim k a b).2 / 2) := by
        calc (sim k a b).1 * q + (sim k a b).2
            = 2 * ((sim k a b).1 / 2) * q + 2 * ((sim k a b).2 / 2) := by
              conv_lhs => rw [h2a, h2b]
          _ = 2 * ((sim k a b).1 / 2 * q + (sim k a b).2 / 2) := by ring
      rw [heq, Nat.mul_mod_right, if_pos rfl, Nat.mul_div_right _ (by norm_num),
        if_pos heven, if_pos hbeven]
    · have ih' := ih (by intro h; simp [h] at hne)
      rw [Function.iterate_succ_apply', ih']
      simp only [T_step]
      have h2a : (sim k a b).1 = 2 * ((sim k a b).1 / 2) := by omega
      have hmod : ((sim k a b).1 * q + (sim k a b).2) % 2 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod, heven]
        simp [show (sim k a b).2 % 2 = 1 by omega]
      rw [if_neg (by omega), if_pos heven, if_neg hbeven]
      dsimp only
      have hnum : 3 * ((sim k a b).1 * q + (sim k a b).2) + 1 =
          2 * (3 * ((sim k a b).1 / 2) * q + (3 * (sim k a b).2 + 1) / 2) := by
        have h3b : 3 * (sim k a b).2 + 1 = 2 * ((3 * (sim k a b).2 + 1) / 2) := by omega
        calc 3 * ((sim k a b).1 * q + (sim k a b).2) + 1
            = 3 * (2 * ((sim k a b).1 / 2) * q) + (3 * (sim k a b).2 + 1) := by
              conv_lhs => rw [h2a]
              ring
          _ = 3 * (2 * ((sim k a b).1 / 2) * q) + 2 * ((3 * (sim k a b).2 + 1) / 2) := by
              nth_rw 1 [h3b]
          _ = 2 * (3 * ((sim k a b).1 / 2) * q + (3 * (sim k a b).2 + 1) / 2) := by ring
      rw [hnum, Nat.mul_div_right _ (by norm_num)]
    · exact absurd rfl hne

private def okRes (r : ℕ) : Bool :=
  (List.range 15).any fun k =>
    let p := sim k 16384 r
    decide (p.1 ≠ 0 ∧ p.1 < 16384 ∧ (p.2 < r ∨ (r ≤ 2048 ∧ p.1 + p.2 < 16384 + r)))

private lemma all_ok :
    ([1191, 9383, 231, 4327, 6375, 7399, 8423, 12519, 14567, 15591, 7495, 15687, 4455, 12647, 3559,
      5607, 6631, 7655, 11751, 13799, 14823, 15847, 615, 2663, 3687, 4711, 8807, 10855, 11879,
      12903, 679, 1703, 5799, 7847, 8871, 9895, 13991, 16039, 7911, 16103, 3911, 5959, 6983, 8007,
      12103, 14151, 15175, 16199, 935, 5031, 7079, 8103, 9127, 13223, 15271, 16295] :
      List ℕ).all okRes = true := by
  decide

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro n hn hmem
  change ∃ k : ℕ, T_step^[k] n < n
  have hok : okRes (n % 16384) = true := (List.all_eq_true.mp all_ok) (n % 16384) hmem
  simp only [okRes, List.any_eq_true, decide_eq_true_eq] at hok
  obtain ⟨k, _, hne, hlt, hdrop⟩ := hok
  refine ⟨k, ?_⟩
  have hdiv : 16384 * (n / 16384) + n % 16384 = n := Nat.div_add_mod n 16384
  have hsim := sim_sound k 16384 (n % 16384) (n / 16384) hne
  rw [hdiv] at hsim
  rw [hsim]
  rcases hdrop with h1 | ⟨hr, h2⟩
  · have : (sim k 16384 (n % 16384)).1 * (n / 16384) ≤ 16384 * (n / 16384) :=
      Nat.mul_le_mul_right _ hlt.le
    omega
  · have hq : 1 ≤ n / 16384 := by omega
    have : (sim k 16384 (n % 16384)).1 * (n / 16384 - 1) ≤ 16384 * (n / 16384 - 1) :=
      Nat.mul_le_mul_right _ hlt.le
    have hmul : (sim k 16384 (n % 16384)).1 * (n / 16384) =
        (sim k 16384 (n % 16384)).1 * (n / 16384 - 1) + (sim k 16384 (n % 16384)).1 := by
      conv_lhs => rw [show n / 16384 = (n / 16384 - 1) + 1 by omega, mul_add, mul_one]
    have hmul2 : 16384 * (n / 16384) = 16384 * (n / 16384 - 1) + 16384 := by
      conv_lhs => rw [show n / 16384 = (n / 16384 - 1) + 1 by omega, mul_add, mul_one]
    omega
