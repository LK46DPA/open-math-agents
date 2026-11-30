import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R3.H4.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R3.H4.R2
-- Credit: @LK46DPA

open Finset

private lemma descFactorial_factorization_bound {p m L t : ℕ} (hp : p.Prime) (hL : 1 ≤ L)
    (hdiv : ∀ i ∈ Icc 1 L, ¬ p ^ t ∣ m + i) :
    ((m + L).descFactorial L).factorization p ≤ L * L + t := by
  have hprod : (m + L).descFactorial L = ∏ i ∈ Icc 1 L, (m + i) := by
    rw [Nat.descFactorial_eq_prod_range]
    have hbij : ∏ i ∈ range L, (m + L - i) = ∏ i ∈ Icc 1 L, (m + i) := by
      refine Finset.prod_bij (fun i _ => L - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [mem_range] at hi
        rw [mem_Icc]
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        rw [mem_range] at hi₁ hi₂
        omega
      · intro j hj
        rw [mem_Icc] at hj
        exact ⟨L - j, mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [mem_range] at hi
        omega
    exact hbij
  rw [hprod, Nat.factorization_prod_apply (fun i hi => by rw [mem_Icc] at hi; omega)]
  have hlt : ∀ i ∈ Icc 1 L, (m + i).factorization p < t := by
    intro i hi
    by_contra! hge
    have hdvd : p ^ t ∣ m + i :=
      (hp.pow_dvd_iff_le_factorization (by rw [mem_Icc] at hi; omega)).mpr hge
    exact hdiv i hi hdvd
  by_cases hex : ∃ i ∈ Icc 1 L, L < (m + i).factorization p
  · obtain ⟨i₀, hi₀, hi₀_gt⟩ := hex
    have hother : ∀ j ∈ Icc 1 L, j ≠ i₀ → (m + j).factorization p ≤ L := by
      intro j hj hne
      by_contra! hj_gt
      have hd₁ : p ^ (L + 1) ∣ m + i₀ :=
        (hp.pow_dvd_iff_le_factorization (by rw [mem_Icc] at hi₀; omega)).mpr hi₀_gt
      have hd₂ : p ^ (L + 1) ∣ m + j :=
        (hp.pow_dvd_iff_le_factorization (by rw [mem_Icc] at hj; omega)).mpr hj_gt
      rw [mem_Icc] at hi₀ hj
      have hdiff : p ^ (L + 1) ≤ L := by
        rcases lt_or_gt_of_ne hne with hji | hij
        · have hd : p ^ (L + 1) ∣ i₀ - j := by
            have : m + i₀ - (m + j) = i₀ - j := by omega
            rw [← this]
            exact Nat.dvd_sub hd₁ hd₂
          exact le_trans (Nat.le_of_dvd (by omega) hd) (by omega)
        · have hd : p ^ (L + 1) ∣ j - i₀ := by
            have : m + j - (m + i₀) = j - i₀ := by omega
            rw [← this]
            exact Nat.dvd_sub hd₂ hd₁
          exact le_trans (Nat.le_of_dvd (by omega) hd) (by omega)
      have h2 : L + 1 < 2 ^ (L + 1) := Nat.lt_pow_self (by norm_num)
      have hp2 : 2 ^ (L + 1) ≤ p ^ (L + 1) := Nat.pow_le_pow_left hp.two_le _
      omega
    calc ∑ i ∈ Icc 1 L, (m + i).factorization p
        = (m + i₀).factorization p + ∑ j ∈ (Icc 1 L).erase i₀, (m + j).factorization p := by
          rw [← Finset.add_sum_erase _ _ hi₀]
      _ ≤ t + ∑ _j ∈ (Icc 1 L).erase i₀, L := by
          gcongr with j hj
          · exact (hlt i₀ hi₀).le
          · exact hother j (mem_of_mem_erase hj) (ne_of_mem_erase hj)
      _ ≤ t + L * L := by
          rw [sum_const, smul_eq_mul]
          have hc : ((Icc 1 L).erase i₀).card ≤ L := by
            calc ((Icc 1 L).erase i₀).card ≤ (Icc 1 L).card := card_erase_le
              _ = L := by simp
          nlinarith
      _ = L * L + t := Nat.add_comm _ _
  · push_neg at hex
    calc ∑ i ∈ Icc 1 L, (m + i).factorization p
        ≤ ∑ _i ∈ Icc 1 L, L := by gcongr with i hi; exact hex i hi
      _ = L * L := by simp
      _ ≤ L * L + t := Nat.le_add_right _ _

private lemma count_dvd_shift_le {L M X : ℕ} (hM : 0 < M) :
    ((range X).filter (fun m => ∃ i ∈ Icc 1 L, M ∣ m + i)).card ≤ L * (X / M + 2) := by
  have hsub : (range X).filter (fun m => ∃ i ∈ Icc 1 L, M ∣ m + i) ⊆
      (Icc 1 L).biUnion (fun i => (range X).filter (fun m => M ∣ m + i)) := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨i, hi, hd⟩ := hm.2
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hm.1, hd⟩⟩
  calc ((range X).filter (fun m => ∃ i ∈ Icc 1 L, M ∣ m + i)).card
      ≤ ((Icc 1 L).biUnion (fun i => (range X).filter (fun m => M ∣ m + i))).card :=
        card_le_card hsub
    _ ≤ ∑ i ∈ Icc 1 L, ((range X).filter (fun m => M ∣ m + i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ Icc 1 L, (X / M + 2) := by
        gcongr with i hi
        rw [mem_Icc] at hi
        have hinj : Set.InjOn (fun m => (m + i) / M)
            ↑((range X).filter (fun m => M ∣ m + i)) := by
          intro a ha b hb hab
          rw [mem_coe, mem_filter] at ha hb
          have ha' := Nat.mul_div_cancel' ha.2
          have hb' := Nat.mul_div_cancel' hb.2
          dsimp only at hab
          rw [hab] at ha'
          omega
        have hmap : ∀ m ∈ (range X).filter (fun m => M ∣ m + i),
            (m + i) / M ∈ Icc (i / M) ((X + i) / M) := by
          intro m hm
          rw [mem_filter, mem_range] at hm
          rw [mem_Icc]
          exact ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩
        calc ((range X).filter (fun m => M ∣ m + i)).card
            ≤ (Icc (i / M) ((X + i) / M)).card := card_le_card_of_injOn _ hmap hinj
          _ = (X + i) / M + 1 - i / M := by simp
          _ ≤ X / M + 2 := by
              have h1 : (X + i) / M ≤ X / M + i / M + 1 := by
                have hX' := Nat.div_add_mod X M
                have hi' := Nat.div_add_mod i M
                have hmod : X % M + i % M < 2 * M := by
                  have := Nat.mod_lt X hM
                  have := Nat.mod_lt i hM
                  omega
                have hle : X + i < M * (X / M + i / M + 2) := by
                  calc X + i = M * (X / M) + X % M + (M * (i / M) + i % M) := by omega
                    _ < M * (X / M) + M * (i / M) + 2 * M := by omega
                    _ = M * (X / M + i / M + 2) := by ring
                have hlt := (Nat.div_lt_iff_lt_mul hM).mpr (by rw [mul_comm]; exact hle)
                omega
              have hle2 : i / M ≤ (X + i) / M := Nat.div_le_div_right (by omega)
              omega
    _ = L * (X / M + 2) := by simp

private lemma centralBinom_factorization_ge_large_digits {p m K : ℕ} (hp : p.Prime) :
    ((range K).filter (fun j => p ≤ 2 * ((m / p ^ j) % p))).card ≤ m.centralBinom.factorization p := by
  have hbin : m.factorial ^ 2 * m.centralBinom = (2 * m).factorial := by
    rw [Nat.centralBinom, two_mul, ← Nat.add_choose_mul_factorial_mul_factorial m m]
    ring
  have hfact_pos : m.factorial ^ 2 ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
  have hcb_pos : m.centralBinom ≠ 0 := (Nat.centralBinom_pos m).ne'
  have hfac : m.centralBinom.factorization p =
      (2 * m).factorial.factorization p - 2 * m.factorial.factorization p := by
    have h := congrArg (fun x => x.factorization p) hbin
    rw [Nat.factorization_mul hfact_pos hcb_pos, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h
    omega
  rw [hfac]
  set b := max (Nat.log p (2 * m) + 2) (K + 2)
  have hlog2m : Nat.log p (2 * m) + 1 ≤ b := by omega
  have hlogm : Nat.log p m + 1 ≤ b := by
    have : Nat.log p m ≤ Nat.log p (2 * m) := Nat.log_mono_right (by omega)
    omega
  have hp_gt : 1 < p := hp.one_lt
  have h2m_sum : (2 * m).factorial.factorization p = ∑ j ∈ Ico 1 b, (2 * m) / p ^ j :=
    Nat.factorization_factorial hp (b := b) (by omega)
  have hm_sum : m.factorial.factorization p = ∑ j ∈ Ico 1 b, m / p ^ j :=
    Nat.factorization_factorial hp (b := b) (by omega)
  rw [h2m_sum, hm_sum, Finset.mul_sum]
  have hle_sum : ∀ j ∈ Ico 1 b, 2 * (m / p ^ j) ≤ (2 * m) / p ^ j := by
    intro j _
    exact Nat.le_div_iff_mul_le (pow_pos hp.pos j) |>.mpr
      (by calc 2 * (m / p ^ j) * p ^ j = 2 * (p ^ j * (m / p ^ j)) := by ring
        _ ≤ 2 * m := Nat.mul_le_mul_left 2 (Nat.mul_div_le m (p ^ j)))
  have hsub_sum : ∑ j ∈ Ico 1 b, (2 * m) / p ^ j - ∑ j ∈ Ico 1 b, 2 * (m / p ^ j) =
      ∑ j ∈ Ico 1 b, ((2 * m) / p ^ j - 2 * (m / p ^ j)) := by
    apply Nat.sub_eq_of_eq_add
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => (Nat.sub_add_cancel (hle_sum j hj)).symm
  rw [hsub_sum]
  have hterm : ∀ j ∈ (range K).filter (fun j => p ≤ 2 * ((m / p ^ j) % p)),
      1 ≤ (2 * m) / p ^ (j + 1) - 2 * (m / p ^ (j + 1)) := by
    intro j hj
    rw [mem_filter, mem_range] at hj
    have hpk : 0 < p ^ j := pow_pos hp.pos j
    have hpk1 : 0 < p ^ (j + 1) := pow_pos hp.pos (j + 1)
    have h1 : p ^ (j + 1) * (2 * (m / p ^ (j + 1)) + 1) ≤ 2 * m := by
      have hd1 := Nat.div_add_mod m (p ^ (j + 1))
      have hm_div : m / p ^ j = p * (m / p ^ (j + 1)) + (m % p ^ (j + 1)) / p ^ j := by
        have hq : m = p ^ (j + 1) * (m / p ^ (j + 1)) + m % p ^ (j + 1) := hd1.symm
        have hmod : m / p ^ j = (p ^ (j + 1) * (m / p ^ (j + 1)) + m % p ^ (j + 1)) / p ^ j := by
          congr 1
        rw [hmod, show p ^ (j + 1) = p ^ j * p by rw [pow_succ], mul_assoc,
          Nat.mul_add_div hpk]
      have hrem_lt : (m % p ^ (j + 1)) / p ^ j < p := by
        rw [Nat.div_lt_iff_lt_mul hpk, mul_comm, ← pow_succ]
        exact Nat.mod_lt m hpk1
      have hdigit : (m / p ^ j) % p = (m % p ^ (j + 1)) / p ^ j := by
        rw [hm_div, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have hge : p ^ (j + 1) ≤ 2 * (m % p ^ (j + 1)) := by
        have hmul : (m % p ^ (j + 1)) / p ^ j * p ^ j ≤ m % p ^ (j + 1) := Nat.div_mul_le_self _ _
        calc p ^ (j + 1) = p * p ^ j := by rw [pow_succ, mul_comm]
          _ ≤ 2 * ((m / p ^ j) % p) * p ^ j := Nat.mul_le_mul_right _ hj.2
          _ = 2 * (((m % p ^ (j + 1)) / p ^ j) * p ^ j) := by rw [hdigit]; ring
          _ ≤ 2 * (m % p ^ (j + 1)) := Nat.mul_le_mul_left 2 hmul
      calc p ^ (j + 1) * (2 * (m / p ^ (j + 1)) + 1)
          = 2 * (p ^ (j + 1) * (m / p ^ (j + 1))) + p ^ (j + 1) := by ring
        _ ≤ 2 * (p ^ (j + 1) * (m / p ^ (j + 1))) + 2 * (m % p ^ (j + 1)) := Nat.add_le_add_left hge _
        _ = 2 * m := by omega
    have h2 : 2 * (m / p ^ (j + 1)) + 1 ≤ (2 * m) / p ^ (j + 1) :=
      (Nat.le_div_iff_mul_le hpk1).mpr (by rw [mul_comm]; exact h1)
    omega
  calc ((range K).filter (fun j => p ≤ 2 * ((m / p ^ j) % p))).card
      = ∑ _j ∈ (range K).filter (fun j => p ≤ 2 * ((m / p ^ j) % p)), 1 := by simp
    _ ≤ ∑ j ∈ (range K).filter (fun j => p ≤ 2 * ((m / p ^ j) % p)),
          ((2 * m) / p ^ (j + 1) - 2 * (m / p ^ (j + 1))) := Finset.sum_le_sum hterm
    _ = ∑ j ∈ ((range K).filter (fun j => p ≤ 2 * ((m / p ^ j) % p))).image (· + 1),
          ((2 * m) / p ^ j - 2 * (m / p ^ j)) := by
        rw [Finset.sum_image]
        intro x _ y _ h; exact Nat.add_right_cancel h
    _ ≤ ∑ j ∈ Ico 1 b, ((2 * m) / p ^ j - 2 * (m / p ^ j)) := by
        refine Finset.sum_le_sum_of_subset ?_
        intro x hx
        rw [mem_image] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [mem_filter, mem_range] at hj
        rw [mem_Ico]
        omega

private lemma count_few_large_digits {p K B : ℕ} (hp : p.Prime) :
    ((range (p ^ K)).filter (fun m =>
      ((range K).filter (fun j => p ≤ 2 * ((m / p ^ j) % p))).card < B)).card ≤
      ((p + 1) / 2) ^ K * ∑ r ∈ range B, Nat.choose K r := by
  induction K generalizing B with
  | zero =>
    rcases B with _ | B
    · simp
    · simp [Finset.sum_range_succ']
  | succ K ih =>
    rcases B with _ | B
    · simp
    · have hpk : 0 < p ^ K := pow_pos hp.pos K
      have hsplit : (range (p ^ (K + 1))).filter (fun m =>
          ((range (K + 1)).filter (fun j => p ≤ 2 * ((m / p ^ j) % p))).card < B + 1) ⊆
          (((range p).filter (fun d => 2 * d < p)) ×ˢ
            ((range (p ^ K)).filter (fun q =>
              ((range K).filter (fun j => p ≤ 2 * ((q / p ^ j) % p))).card < B + 1))).image
            (fun dq => dq.1 * p ^ K + dq.2) ∪
          (((range p).filter (fun d => p ≤ 2 * d)) ×ˢ
            ((range (p ^ K)).filter (fun q =>
              ((range K).filter (fun j => p ≤ 2 * ((q / p ^ j) % p))).card < B))).image
            (fun dq => dq.1 * p ^ K + dq.2) := by
        intro m hm
        rw [mem_filter, mem_range] at hm
        set d := m / p ^ K
        set q := m % p ^ K
        have hdm : d * p ^ K + q = m := by rw [mul_comm]; exact Nat.div_add_mod m (p ^ K)
        have hd_lt : d < p := by
          rw [Nat.div_lt_iff_lt_mul hpk, mul_comm, ← pow_succ]
          exact hm.1
        have hq_lt : q < p ^ K := Nat.mod_lt m hpk
        have hdigit_eq : ∀ j < K, (m / p ^ j) % p = (q / p ^ j) % p := by
          intro j hj
          have hpow : p ^ K = p ^ j * p ^ (K - j) := by
            rw [← pow_add]; congr 1; omega
          have hpow2 : p ^ (K - j) = p * p ^ (K - j - 1) := by
            rw [← pow_succ']; congr 1; omega
          have hdiv : m / p ^ j = d * p * p ^ (K - j - 1) + q / p ^ j := by
            have h1 : m = p ^ j * (d * p * p ^ (K - j - 1)) + q := by
              rw [← hdm, hpow, hpow2]; ring
            conv_lhs => rw [h1]
            rw [Nat.mul_add_div (pow_pos hp.pos j)]
          rw [hdiv, show d * p * p ^ (K - j - 1) = p * (d * p ^ (K - j - 1)) by ring,
            Nat.mul_add_mod]
        have htop_eq : (m / p ^ K) % p = d := Nat.mod_eq_of_lt hd_lt
        have hcard_eq : ((range (K + 1)).filter (fun j => p ≤ 2 * ((m / p ^ j) % p))).card =
            ((range K).filter (fun j => p ≤ 2 * ((q / p ^ j) % p))).card +
              if p ≤ 2 * d then 1 else 0 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          have hsub : (range K).filter (fun j => p ≤ 2 * ((m / p ^ j) % p)) =
              (range K).filter (fun j => p ≤ 2 * ((q / p ^ j) % p)) := by
            refine Finset.filter_congr fun j hj => ?_
            rw [hdigit_eq j (mem_range.mp hj)]
          by_cases hd2 : p ≤ 2 * d
          · rw [htop_eq, if_pos hd2, if_pos hd2, card_insert_of_notMem (by simp), hsub]
          · rw [htop_eq, if_neg hd2, if_neg hd2, hsub]; ring
        rw [mem_union, mem_image, mem_image]
        by_cases hd2 : p ≤ 2 * d
        · right
          refine ⟨(d, q), mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hd_lt, hd2⟩,
            mem_filter.mpr ⟨mem_range.mpr hq_lt, ?_⟩⟩, hdm⟩
          have hlt := hm.2
          rw [hcard_eq, if_pos hd2] at hlt
          exact Nat.lt_of_add_lt_add_right (by omega : _ < B + 1)
        · left
          refine ⟨(d, q), mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hd_lt, by omega⟩,
            mem_filter.mpr ⟨mem_range.mpr hq_lt, ?_⟩⟩, hdm⟩
          have hlt := hm.2
          rw [hcard_eq, if_neg hd2] at hlt
          simpa using hlt
      have hc1 : ((range p).filter (fun d => 2 * d < p)).card ≤ (p + 1) / 2 := by
        have hsub : (range p).filter (fun d => 2 * d < p) ⊆ range ((p + 1) / 2) := by
          intro d hd
          rw [mem_filter, mem_range] at hd
          rw [mem_range]
          omega
        exact le_trans (card_le_card hsub) (by simp)
      have hc2 : ((range p).filter (fun d => p ≤ 2 * d)).card ≤ (p + 1) / 2 := by
        have hsub : (range p).filter (fun d => p ≤ 2 * d) ⊆ Ico ((p + 1) / 2) p := by
          intro d hd
          rw [mem_filter, mem_range] at hd
          rw [mem_Ico]
          omega
        calc ((range p).filter (fun d => p ≤ 2 * d)).card
            ≤ (Ico ((p + 1) / 2) p).card := card_le_card hsub
          _ = p - (p + 1) / 2 := by simp
          _ ≤ (p + 1) / 2 := by omega
      have hpascal : ∑ r ∈ range (B + 1), Nat.choose K r + ∑ r ∈ range B, Nat.choose K r =
          ∑ r ∈ range (B + 1), Nat.choose (K + 1) r := by
        rw [sum_range_succ' (fun r => Nat.choose (K + 1) r) B]
        simp only [Nat.choose_zero_right, Nat.choose_succ_succ]
        rw [Finset.sum_add_distrib]
        have h0 : 1 + ∑ x ∈ range B, Nat.choose K (x + 1) = ∑ r ∈ range (B + 1), Nat.choose K r := by
          rw [sum_range_succ' (fun r => Nat.choose K r) B, Nat.choose_zero_right]; ring
        linarith
      calc ((range (p ^ (K + 1))).filter (fun m =>
              ((range (K + 1)).filter (fun j => p ≤ 2 * ((m / p ^ j) % p))).card < B + 1)).card
          ≤ ((((range p).filter (fun d => 2 * d < p)) ×ˢ
                ((range (p ^ K)).filter (fun q =>
                  ((range K).filter (fun j => p ≤ 2 * ((q / p ^ j) % p))).card < B + 1))).image
                (fun dq => dq.1 * p ^ K + dq.2)).card +
            ((((range p).filter (fun d => p ≤ 2 * d)) ×ˢ
                ((range (p ^ K)).filter (fun q =>
                  ((range K).filter (fun j => p ≤ 2 * ((q / p ^ j) % p))).card < B))).image
                (fun dq => dq.1 * p ^ K + dq.2)).card :=
            le_trans (card_le_card hsplit) (card_union_le _ _)
        _ ≤ ((range p).filter (fun d => 2 * d < p)).card *
              ((range (p ^ K)).filter (fun q =>
                ((range K).filter (fun j => p ≤ 2 * ((q / p ^ j) % p))).card < B + 1)).card +
            ((range p).filter (fun d => p ≤ 2 * d)).card *
              ((range (p ^ K)).filter (fun q =>
                ((range K).filter (fun j => p ≤ 2 * ((q / p ^ j) % p))).card < B)).card := by
            gcongr <;> exact le_trans card_image_le (by rw [Finset.card_product])
        _ ≤ ((p + 1) / 2) * (((p + 1) / 2) ^ K * ∑ r ∈ range (B + 1), Nat.choose K r) +
            ((p + 1) / 2) * (((p + 1) / 2) ^ K * ∑ r ∈ range B, Nat.choose K r) := by
            gcongr
            · exact ih
            · exact ih
        _ = ((p + 1) / 2) ^ (K + 1) *
              (∑ r ∈ range (B + 1), Nat.choose K r + ∑ r ∈ range B, Nat.choose K r) := by
            rw [pow_succ]; ring
        _ = ((p + 1) / 2) ^ (K + 1) * ∑ r ∈ range (B + 1), Nat.choose (K + 1) r :=
            by rw [hpascal]

private lemma single_prime_saving {p L : ℕ} (hp : p.Prime) (hL : 1 ≤ L) :
    ∃ d N : ℕ, 1 ≤ d ∧ ∀ X ≥ N,
      ((range X).filter (fun m =>
        m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)).card ^ (d + 1)
        ≤ X ^ d := by
  set kp := Nat.log 2 p + 1
  have hkp : 1 ≤ kp := by omega
  have hp_le_2kp : p ≤ 2 ^ kp := (Nat.lt_pow_succ_log_self (by norm_num) p).le
  set d1 := max 800 (200 * kp)
  have hd1 : 1 ≤ d1 := by omega
  set N := max (p ^ (400 * (L * L) + 400))
    (max ((3 * L * p) ^ 800) (max (p ^ (200 * kp)) (2 ^ (d1 * (d1 + 1)))))
  refine ⟨d1, N, hd1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (Nat.one_le_pow _ _ hp.pos) (le_trans (le_max_left _ _) hX)
  set K := Nat.log p X + 1
  have hXK : X < p ^ K := Nat.lt_pow_succ_log_self hp.one_lt X
  have hpKX : p ^ (K - 1) ≤ X := Nat.pow_log_le_self p (by omega)
  have hK_ge : 400 * (L * L) + 400 ≤ K := by
    have hp_le_X : p ^ (400 * (L * L) + 400) ≤ X := le_trans (le_max_left _ _) hX
    have := Nat.log_mono_right (b := p) hp_le_X
    rw [Nat.log_pow hp.one_lt] at this
    omega
  set t := K / 400
  set B := K / 100
  have h2Lt : 2 * (L * L + t) ≤ B := by omega
  have hB_le_K : B ≤ K := Nat.div_le_self K 100
  set S := (range X).filter (fun m =>
    m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)
  set S1 := (range X).filter (fun m => ∃ i ∈ Icc 1 L, p ^ t ∣ m + i)
  set S2 := (range (p ^ K)).filter (fun m =>
    ((range K).filter (fun j => p ≤ 2 * ((m / p ^ j) % p))).card < B)
  have hS_sub : S ⊆ S1 ∪ S2 := by
    intro m hm
    rw [mem_filter, mem_range] at hm
    rw [mem_union]
    by_cases h1 : ∃ i ∈ Icc 1 L, p ^ t ∣ m + i
    · left; exact mem_filter.mpr ⟨mem_range.mpr hm.1, h1⟩
    · right
      refine mem_filter.mpr ⟨mem_range.mpr (lt_trans hm.1 hXK), ?_⟩
      have hdesc := descFactorial_factorization_bound hp hL (by push_neg at h1; exact h1)
      have hcb := centralBinom_factorization_ge_large_digits (m := m) (K := K) hp
      omega
  have hS1_pow : S1.card ^ 800 ≤ X ^ 799 := by
    have hpt : 0 < p ^ t := pow_pos hp.pos t
    have hc1 : S1.card ≤ L * (X / p ^ t + 2) := count_dvd_shift_le hpt
    have hdiv_pow : (X / p ^ t) ^ 400 ≤ X ^ 399 * p ^ 400 := by
      have hmul : (X / p ^ t) * p ^ t ≤ X := Nat.div_mul_le_self X (p ^ t)
      have hpow_le : (X / p ^ t) ^ 400 * (p ^ t) ^ 400 ≤ X ^ 400 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hmul 400
      have hX_lt : X < (p ^ t) ^ 400 * p ^ 400 := by
        calc X < p ^ K := hXK
          _ ≤ p ^ (400 * t + 400) := Nat.pow_le_pow_right hp.pos (by omega)
          _ = (p ^ t) ^ 400 * p ^ 400 := by rw [pow_add, mul_comm 400 t, pow_mul]
      have h1 : (X / p ^ t) ^ 400 * X ≤ (X / p ^ t) ^ 400 * ((p ^ t) ^ 400 * p ^ 400) :=
        Nat.mul_le_mul_left _ hX_lt.le
      have h2 : (X / p ^ t) ^ 400 * X ≤ X ^ 400 * p ^ 400 := by
        calc (X / p ^ t) ^ 400 * X ≤ (X / p ^ t) ^ 400 * (p ^ t) ^ 400 * p ^ 400 := by
              simpa [mul_assoc] using h1
          _ ≤ X ^ 400 * p ^ 400 := Nat.mul_le_mul_right _ hpow_le
      have h3 : (X / p ^ t) ^ 400 * X ≤ (X ^ 399 * p ^ 400) * X := by
        have : X ^ 400 * p ^ 400 = (X ^ 399 * p ^ 400) * X := by ring
        omega
      exact Nat.le_of_mul_le_mul_right h3 hX1
    have hXpt_ge : 1 ≤ X / p ^ t := by
      rw [Nat.le_div_iff_mul_le hpt, one_mul]
      calc p ^ t ≤ p ^ (K - 1) := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ X := hpKX
    have hle : S1.card ≤ 3 * L * (X / p ^ t) := by
      calc S1.card ≤ L * (X / p ^ t + 2) := hc1
        _ ≤ L * (3 * (X / p ^ t)) := Nat.mul_le_mul_left L (by omega)
        _ = 3 * L * (X / p ^ t) := by ring
    have hS1_400 : S1.card ^ 400 ≤ (3 * L * p) ^ 400 * X ^ 399 := by
      calc S1.card ^ 400 ≤ (3 * L * (X / p ^ t)) ^ 400 := Nat.pow_le_pow_left hle 400
        _ = (3 * L) ^ 400 * (X / p ^ t) ^ 400 := by rw [mul_pow]
        _ ≤ (3 * L) ^ 400 * (X ^ 399 * p ^ 400) := Nat.mul_le_mul_left _ hdiv_pow
        _ = (3 * L * p) ^ 400 * X ^ 399 := by ring
    have h3Lp : (3 * L * p) ^ 800 ≤ X :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
    calc S1.card ^ 800 = (S1.card ^ 400) ^ 2 := by ring
      _ ≤ ((3 * L * p) ^ 400 * X ^ 399) ^ 2 := Nat.pow_le_pow_left hS1_400 2
      _ = (3 * L * p) ^ 800 * X ^ 798 := by ring
      _ ≤ X * X ^ 798 := Nat.mul_le_mul_right _ h3Lp
      _ = X ^ 799 := by ring
  have hS2_pow : S2.card ^ (200 * kp) ≤ X ^ (200 * kp - 1) := by
    have hcnt := count_few_large_digits (K := K) (B := B) hp
    have hbinom : (∑ r ∈ range B, Nat.choose K r) * 10 ^ (K - B) ≤ 11 ^ K := by
      have hsum : ∑ r ∈ range B, Nat.choose K r * 10 ^ (K - B) ≤
          ∑ r ∈ range B, Nat.choose K r * 10 ^ (K - r) :=
        Finset.sum_le_sum fun r hr =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by rw [mem_range] at hr; omega))
      have hsub : ∑ r ∈ range B, Nat.choose K r * 10 ^ (K - r) ≤
          ∑ r ∈ range (K + 1), Nat.choose K r * 10 ^ (K - r) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hbin11 : ∑ r ∈ range (K + 1), Nat.choose K r * 10 ^ (K - r) = 11 ^ K := by
        have h := add_pow 1 10 K
        simp only [one_pow, one_mul, Nat.cast_id] at h
        rw [show (1 + 10 : ℕ) = 11 by norm_num] at h
        rw [h]
        refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [← Finset.sum_mul] at hsum
      omega
    have h3p : 3 * ((p + 1) / 2) ≤ 2 * p := by
      have hp2 : 2 ≤ p := hp.two_le
      rcases Nat.eq_or_lt_of_le hp2 with rfl | hp3
      · norm_num
      · omega
    have hS2_100 : S2.card ^ 100 * 2 ^ K ≤ p ^ (100 * K) := by
      have h1 : S2.card * 3 ^ K * 10 ^ (K - B) ≤ (2 * p) ^ K * 11 ^ K := by
        calc S2.card * 3 ^ K * 10 ^ (K - B)
            ≤ (((p + 1) / 2) ^ K * ∑ r ∈ range B, Nat.choose K r) * 3 ^ K * 10 ^ (K - B) := by
              gcongr
          _ = (3 * ((p + 1) / 2)) ^ K * ((∑ r ∈ range B, Nat.choose K r) * 10 ^ (K - B)) := by
              rw [mul_pow]; ring
          _ ≤ (2 * p) ^ K * 11 ^ K := Nat.mul_le_mul (Nat.pow_le_pow_left h3p K) hbinom
      have h100 : (S2.card * 3 ^ K * 10 ^ (K - B)) ^ 100 ≤ ((2 * p) ^ K * 11 ^ K) ^ 100 :=
        Nat.pow_le_pow_left h1 100
      have h99 : 99 * K ≤ 100 * (K - B) := by omega
      have hconst : 2 * 22 ^ 100 ≤ 3 ^ 100 * 10 ^ 99 := by norm_num
      have h2 : S2.card ^ 100 * 2 ^ K * (3 ^ 100 * 10 ^ 99) ^ K ≤
          (2 * 22 ^ 100) ^ K * p ^ (100 * K) := by
        calc S2.card ^ 100 * 2 ^ K * (3 ^ 100 * 10 ^ 99) ^ K
            = S2.card ^ 100 * 3 ^ (100 * K) * 10 ^ (99 * K) * 2 ^ K := by
              rw [mul_pow, ← pow_mul, ← pow_mul]; ring
          _ ≤ S2.card ^ 100 * 3 ^ (100 * K) * 10 ^ (100 * (K - B)) * 2 ^ K :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h99))
          _ = (S2.card * 3 ^ K * 10 ^ (K - B)) ^ 100 * 2 ^ K := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm K 100, mul_comm (K - B) 100]
          _ ≤ ((2 * p) ^ K * 11 ^ K) ^ 100 * 2 ^ K := Nat.mul_le_mul_right _ h100
          _ = (2 * 22 ^ 100) ^ K * p ^ (100 * K) := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
              rw [show (2 * 22 ^ 100) ^ K = 2 ^ K * (22 ^ 100) ^ K by rw [mul_pow]]
              rw [show (22 : ℕ) = 2 * 11 by norm_num, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
              simp only [mul_comm K 100]; ring
      have h3 : S2.card ^ 100 * 2 ^ K * (3 ^ 100 * 10 ^ 99) ^ K ≤
          p ^ (100 * K) * (3 ^ 100 * 10 ^ 99) ^ K := by
        calc S2.card ^ 100 * 2 ^ K * (3 ^ 100 * 10 ^ 99) ^ K
            ≤ (2 * 22 ^ 100) ^ K * p ^ (100 * K) := h2
          _ ≤ (3 ^ 100 * 10 ^ 99) ^ K * p ^ (100 * K) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hconst K)
          _ = p ^ (100 * K) * (3 ^ 100 * 10 ^ 99) ^ K := mul_comm _ _
      exact Nat.le_of_mul_le_mul_right h3 (pow_pos (by norm_num) K)
    have hS2_kp : S2.card ^ (100 * kp) * p ^ K ≤ p ^ (100 * kp * K) := by
      have hpow_kp := Nat.pow_le_pow_left hS2_100 kp
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow_kp
      have hpK_le : p ^ K ≤ 2 ^ (K * kp) := by
        calc p ^ K ≤ (2 ^ kp) ^ K := Nat.pow_le_pow_left hp_le_2kp K
          _ = 2 ^ (K * kp) := by rw [← pow_mul, mul_comm]
      calc S2.card ^ (100 * kp) * p ^ K
          ≤ S2.card ^ (100 * kp) * 2 ^ (K * kp) := Nat.mul_le_mul_left _ hpK_le
        _ ≤ p ^ (100 * K * kp) := hpow_kp
        _ = p ^ (100 * kp * K) := by ring_nf
    have hS2_sub : S2.card ^ (100 * kp) ≤ p ^ ((100 * kp - 1) * K) := by
      have hpK_pos : 0 < p ^ K := pow_pos hp.pos K
      have heq : 100 * kp * K = (100 * kp - 1) * K + K := by
        have : 1 ≤ 100 * kp := by omega
        calc 100 * kp * K = (100 * kp - 1 + 1) * K := by rw [Nat.sub_add_cancel this]
          _ = (100 * kp - 1) * K + K := by ring
      conv_rhs at hS2_kp => rw [heq, pow_add]
      exact Nat.le_of_mul_le_mul_right hS2_kp hpK_pos
    have hpK_le_pX : p ^ K ≤ p * X := by
      have hK1 : K = (K - 1) + 1 := by omega
      calc p ^ K = p ^ (K - 1) * p := by conv_lhs => rw [hK1, pow_succ]
        _ ≤ X * p := Nat.mul_le_mul_right p hpKX
        _ = p * X := mul_comm _ _
    have hp_X : p ^ (200 * kp) ≤ X :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
    have hexp_eq : (100 * kp - 1) * K * 2 = K * (200 * kp - 2) := by
      have h100 : 1 ≤ 100 * kp := by omega
      have h200 : 2 ≤ 200 * kp := by omega
      zify [h100, h200]; ring
    calc S2.card ^ (200 * kp)
        = (S2.card ^ (100 * kp)) ^ 2 := by ring
      _ ≤ (p ^ ((100 * kp - 1) * K)) ^ 2 := Nat.pow_le_pow_left hS2_sub 2
      _ = (p ^ K) ^ (200 * kp - 2) := by rw [← pow_mul, ← pow_mul, hexp_eq]
      _ ≤ (p * X) ^ (200 * kp - 2) := Nat.pow_le_pow_left hpK_le_pX _
      _ = p ^ (200 * kp - 2) * X ^ (200 * kp - 2) := by rw [mul_pow]
      _ ≤ p ^ (200 * kp) * X ^ (200 * kp - 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))
      _ ≤ X * X ^ (200 * kp - 2) := Nat.mul_le_mul_right _ hp_X
      _ = X ^ (200 * kp - 1) := by
          have : 200 * kp - 1 = (200 * kp - 2) + 1 := by omega
          rw [this, pow_succ]; ring
  have hS1_d1 : S1.card ^ d1 ≤ X ^ (d1 - 1) := by
    have hpow : (S1.card ^ d1) ^ 800 ≤ (X ^ (d1 - 1)) ^ 800 := by
      calc (S1.card ^ d1) ^ 800 = (S1.card ^ 800) ^ d1 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (X ^ 799) ^ d1 := Nat.pow_le_pow_left hS1_pow d1
        _ = X ^ (799 * d1) := by rw [← pow_mul]
        _ ≤ X ^ (800 * (d1 - 1)) := Nat.pow_le_pow_right hX1 (by omega)
        _ = (X ^ (d1 - 1)) ^ 800 := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by omega : 800 ≠ 0)).mp hpow
  have hS2_d1 : S2.card ^ d1 ≤ X ^ (d1 - 1) := by
    have hpow : (S2.card ^ d1) ^ (200 * kp) ≤ (X ^ (d1 - 1)) ^ (200 * kp) := by
      calc (S2.card ^ d1) ^ (200 * kp) = (S2.card ^ (200 * kp)) ^ d1 := by
            rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (X ^ (200 * kp - 1)) ^ d1 := Nat.pow_le_pow_left hS2_pow d1
        _ = X ^ ((200 * kp - 1) * d1) := by rw [← pow_mul]
        _ ≤ X ^ ((200 * kp) * (d1 - 1)) := by
            refine Nat.pow_le_pow_right hX1 ?_
            have h1 : 200 * kp ≤ d1 := le_max_right _ _
            have h200 : 1 ≤ 200 * kp := by omega
            zify [h1, hd1, h200]
            nlinarith
        _ = (X ^ (d1 - 1)) ^ (200 * kp) := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by omega : 200 * kp ≠ 0)).mp hpow
  have hM_d1 : (max S1.card S2.card) ^ d1 ≤ X ^ (d1 - 1) := by
    rcases le_total S1.card S2.card with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hS_le : S.card ≤ 2 * max S1.card S2.card := by
    calc S.card ≤ (S1 ∪ S2).card := card_le_card hS_sub
      _ ≤ S1.card + S2.card := card_union_le S1 S2
      _ ≤ max S1.card S2.card + max S1.card S2.card := Nat.add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max S1.card S2.card := by ring
  have h2pow : 2 ^ (d1 * (d1 + 1)) ≤ X :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  have hfinal_pow : (S.card ^ (d1 + 1)) ^ d1 ≤ (X ^ d1) ^ d1 := by
    calc (S.card ^ (d1 + 1)) ^ d1
        ≤ ((2 * max S1.card S2.card) ^ (d1 + 1)) ^ d1 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hS_le _) _
      _ = 2 ^ (d1 * (d1 + 1)) * ((max S1.card S2.card) ^ d1) ^ (d1 + 1) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (d1 + 1) d1]
      _ ≤ X * (X ^ (d1 - 1)) ^ (d1 + 1) :=
          Nat.mul_le_mul h2pow (Nat.pow_le_pow_left hM_d1 _)
      _ = X ^ ((d1 - 1) * (d1 + 1) + 1) := by rw [← pow_mul, pow_succ']
      _ = X ^ (d1 * d1) := by
          congr 1
          zify [hd1]
          ring
      _ = (X ^ d1) ^ d1 := by rw [← pow_mul]
  exact (Nat.pow_le_pow_iff_left (by omega : d1 ≠ 0)).mp hfinal_pow

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2.H1 := by
  intro L C hC
  rcases eq_or_ne L 0 with rfl | hL0
  · refine ⟨1, 0, le_refl 1, fun X _ => ?_⟩
    have hempty : (range X).filter (fun m => ∃ p ∈ C.primeFactors,
        m.centralBinom.factorization p < 2 * ((m + 0).descFactorial 0).factorization p) = ∅ := by
      rw [filter_eq_empty_iff]
      intro m _ ⟨p, _, hp⟩
      simp at hp
    rw [hempty]
    simp
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
  rcases C.primeFactors.eq_empty_or_nonempty with hP_empty | hP_ne
  · refine ⟨1, 0, le_refl 1, fun X _ => ?_⟩
    have hempty : (range X).filter (fun m => ∃ p ∈ C.primeFactors,
        m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p) = ∅ := by
      rw [filter_eq_empty_iff]
      intro m _ ⟨p, hp, _⟩
      rw [hP_empty] at hp
      exact notMem_empty p hp
    rw [hempty]
    simp
  have hex : ∀ p ∈ C.primeFactors, ∃ d N : ℕ, 1 ≤ d ∧ ∀ X ≥ N,
      ((range X).filter (fun m =>
        m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)).card ^ (d + 1)
        ≤ X ^ d := fun p hp => single_prime_saving (Nat.prime_of_mem_primeFactors hp) hL
  choose dp Np hdp hbound using hex
  set d_max := C.primeFactors.sup' hP_ne (fun p => if hp : p ∈ C.primeFactors then dp p hp else 1)
  have hd_max : 1 ≤ d_max := by
    obtain ⟨p, hp⟩ := hP_ne
    calc 1 ≤ dp p hp := hdp p hp
      _ = (if hp : p ∈ C.primeFactors then dp p hp else 1) := (dif_pos hp).symm
      _ ≤ d_max := Finset.le_sup' (fun p => if hp : p ∈ C.primeFactors then dp p hp else 1) hp
  set D := d_max + 1
  set N_max := C.primeFactors.sup' hP_ne (fun p => if hp : p ∈ C.primeFactors then Np p hp else 0)
  set N := max N_max (C.primeFactors.card ^ ((D + 1) * (d_max + 1)))
  refine ⟨D, N, by omega, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by
    have hP1 : 1 ≤ C.primeFactors.card := hP_ne.card_pos
    exact le_trans (Nat.one_le_pow _ _ hP1) (le_trans (le_max_right _ _) hX)
  set S := (range X).filter (fun m => ∃ p ∈ C.primeFactors,
    m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)
  set f : ℕ → ℕ := fun p =>
    ((range X).filter (fun m =>
      m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)).card
  have hS_sub : S ⊆ C.primeFactors.biUnion (fun p =>
      (range X).filter (fun m =>
        m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)) := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨p, hp, hlt⟩ := hm.2
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hm.1, hlt⟩⟩
  have hS_le : S.card ≤ ∑ p ∈ C.primeFactors, f p :=
    le_trans (card_le_card hS_sub) card_biUnion_le
  have hf_bound : ∀ p ∈ C.primeFactors, f p ^ (d_max + 1) ≤ X ^ d_max := by
    intro p hp
    have hNp : Np p hp ≤ X := by
      have h1 : Np p hp ≤ N_max := by
        calc Np p hp = (if hp : p ∈ C.primeFactors then Np p hp else 0) := (dif_pos hp).symm
          _ ≤ N_max := Finset.le_sup' (fun q => if hq : q ∈ C.primeFactors then Np q hq else 0) hp
      exact le_trans h1 (le_trans (le_max_left _ _) hX)
    have hdp_le : dp p hp ≤ d_max := by
      calc dp p hp = (if hp : p ∈ C.primeFactors then dp p hp else 1) := (dif_pos hp).symm
        _ ≤ d_max := Finset.le_sup' (fun q => if hq : q ∈ C.primeFactors then dp q hq else 1) hp
    have hpow : (f p ^ (d_max + 1)) ^ (dp p hp + 1) ≤ (X ^ d_max) ^ (dp p hp + 1) := by
      calc (f p ^ (d_max + 1)) ^ (dp p hp + 1)
          = (f p ^ (dp p hp + 1)) ^ (d_max + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (X ^ dp p hp) ^ (d_max + 1) := Nat.pow_le_pow_left (hbound p hp X hNp) _
        _ = X ^ (dp p hp * (d_max + 1)) := by rw [← pow_mul]
        _ ≤ X ^ (d_max * (dp p hp + 1)) := Nat.pow_le_pow_right hX1 (by nlinarith)
        _ = (X ^ d_max) ^ (dp p hp + 1) := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by omega : dp p hp + 1 ≠ 0)).mp hpow
  set M := C.primeFactors.sup' hP_ne f
  have hM_bound : M ^ (d_max + 1) ≤ X ^ d_max := by
    obtain ⟨p, hp, hMp⟩ := Finset.exists_mem_eq_sup' hP_ne f
    change (C.primeFactors.sup' hP_ne f) ^ (d_max + 1) ≤ X ^ d_max
    rw [hMp]
    exact hf_bound p hp
  have hS_M : S.card ≤ C.primeFactors.card * M := by
    calc S.card ≤ ∑ p ∈ C.primeFactors, f p := hS_le
      _ ≤ ∑ _p ∈ C.primeFactors, M := Finset.sum_le_sum (fun p hp => Finset.le_sup' f hp)
      _ = C.primeFactors.card * M := by simp
  have hP_X : C.primeFactors.card ^ ((D + 1) * (d_max + 1)) ≤ X :=
    le_trans (le_max_right _ _) hX
  have hfinal : (S.card ^ (D + 1)) ^ (d_max + 1) ≤ (X ^ D) ^ (d_max + 1) := by
    calc (S.card ^ (D + 1)) ^ (d_max + 1)
        ≤ ((C.primeFactors.card * M) ^ (D + 1)) ^ (d_max + 1) :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hS_M _) _
      _ = C.primeFactors.card ^ ((D + 1) * (d_max + 1)) * (M ^ (d_max + 1)) ^ (D + 1) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ X * (X ^ d_max) ^ (D + 1) :=
          Nat.mul_le_mul hP_X (Nat.pow_le_pow_left hM_bound _)
      _ = X ^ (d_max * (D + 1) + 1) := by rw [← pow_mul, pow_succ']
      _ = X ^ (D * (d_max + 1)) := by congr 1; simp only [D]; ring
      _ = (X ^ D) ^ (d_max + 1) := by rw [← pow_mul]
  exact (Nat.pow_le_pow_iff_left (by omega : d_max + 1 ≠ 0)).mp hfinal