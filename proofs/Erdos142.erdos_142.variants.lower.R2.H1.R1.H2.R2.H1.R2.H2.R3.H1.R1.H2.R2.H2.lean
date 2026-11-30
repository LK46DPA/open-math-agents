import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H2.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H2.R2
-- Credit: @LK46DPA

open Finset

private def U3 {p : ℕ} [NeZero p] (u : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
    u x * u (x + h₁) * u (x + h₂) * u (x + h₁ + h₂) *
    u (x + h₃) * u (x + h₁ + h₃) * u (x + h₂ + h₃) * u (x + h₁ + h₂ + h₃)

private lemma sum_sq_le_card {α : Type*} [Fintype α] (g : α → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∑ x : α, g x ^ 2 ≤ (Fintype.card α : ℝ) := by
  calc ∑ x : α, g x ^ 2 ≤ ∑ _x : α, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h := hg x
        nlinarith [abs_le.mp h]
    _ = (Fintype.card α : ℝ) := by simp

private lemma cauchy_bound {α : Type*} [Fintype α] (g h : α → ℝ)
    (hg : ∀ x, |g x| ≤ 1) :
    (∑ x : α, g x * h x) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ x : α, h x ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) g h
  have hgs := sum_sq_le_card g hg
  have hh : 0 ≤ ∑ x : α, h x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hcs.trans (mul_le_mul_of_nonneg_right hgs hh)

private lemma gvn_core {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (u₀ u₁ u₂ u₃ : ZMod p → ℝ)
    (hu₁ : ∀ x, |u₁ x| ≤ 1) (hu₂ : ∀ x, |u₂ x| ≤ 1) (hu₃ : ∀ x, |u₃ x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p,
      u₀ x * u₁ (x + a * d) * u₂ (x + b * d) * u₃ (x + c * d)) ^ 8 ≤
    (p : ℝ) ^ 12 * U3 u₀ := by
  set T := ∑ x : ZMod p, ∑ d : ZMod p,
    u₀ x * u₁ (x + a * d) * u₂ (x + b * d) * u₃ (x + c * d)
  let B₁ : ZMod p → ℝ := fun z =>
    ∑ d : ZMod p, u₀ (z - c * d) * u₁ (z + (a - c) * d) * u₂ (z + (b - c) * d)
  have hT_eq : T = ∑ z : ZMod p, u₃ z * B₁ z := by
    dsimp [T, B₁]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_equiv (Equiv.addRight (c * d)) (fun _ => by simp) fun x _ => ?_
    simp only [Equiv.coe_addRight]
    rw [show x + c * d - c * d = x by ring,
      show x + c * d + (a - c) * d = x + a * d by ring,
      show x + c * d + (b - c) * d = x + b * d by ring]
    ring
  have hstep1 : T ^ 2 ≤ (p : ℝ) * ∑ z : ZMod p, B₁ z ^ 2 := by
    rw [hT_eq]
    have := cauchy_bound u₃ B₁ hu₃
    simpa [ZMod.card] using this
  -- Rewrite ∑ z, B₁ z ^ 2 using x = z - c * d₁ and h₁ = -c * (d₂ - d₁)
  set α' : ZMod p := 1 - a * c⁻¹
  set β' : ZMod p := 1 - b * c⁻¹
  let S₁_inner : ZMod p × ZMod p → ℝ := fun ⟨y, h₁⟩ =>
    ∑ x : ZMod p,
      u₀ x * u₀ (x + h₁) *
      u₁ (x + a * b⁻¹ * (y - x)) * u₁ (x + a * b⁻¹ * (y - x) + α' * h₁)
  let g₂ : ZMod p × ZMod p → ℝ := fun ⟨y, h₁⟩ => u₂ y * u₂ (y + β' * h₁)
  have hg₂ : ∀ p' : ZMod p × ZMod p, |g₂ p'| ≤ 1 := by
    rintro ⟨y, h₁⟩
    dsimp [g₂]
    rw [abs_mul]
    exact mul_le_one₀ (hu₂ y) (abs_nonneg _) (hu₂ _)
  have hB1_eq : ∑ z : ZMod p, B₁ z ^ 2 = ∑ p' : ZMod p × ZMod p, g₂ p' * S₁_inner p' := by
    dsimp [B₁]
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let e : (ZMod p × ZMod p) × ZMod p ≃ (ZMod p × ZMod p) × ZMod p :=
      { toFun := fun ⟨⟨z, d₁⟩, d₂⟩ => ⟨⟨z - c * d₁ + b * d₁, c * (d₁ - d₂)⟩, z - c * d₁⟩
        invFun := fun ⟨⟨y, h₁⟩, x⟩ => ⟨⟨x + c * (b⁻¹ * (y - x)), b⁻¹ * (y - x)⟩, b⁻¹ * (y - x) - c⁻¹ * h₁⟩
        left_inv := fun ⟨⟨z, d₁⟩, d₂⟩ => by
          ext <;> simp [hb0, hc0] <;> ring_nf <;> simp [hb0, hc0]
        right_inv := fun ⟨⟨y, h₁⟩, x⟩ => by
          ext <;> simp [hb0, hc0] <;> ring_nf <;> simp [hb0, hc0] }
    have hrhs : ∑ p' : ZMod p × ZMod p, g₂ p' * S₁_inner p' =
        ∑ q : (ZMod p × ZMod p) × ZMod p,
          g₂ q.1 * (u₀ q.2 * u₀ (q.2 + q.1.2) * u₁ (q.2 + a * b⁻¹ * (q.1.1 - q.2)) *
            u₁ (q.2 + a * b⁻¹ * (q.1.1 - q.2) + α' * q.1.2)) := by
      dsimp [S₁_inner]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
    rw [hrhs]
    refine Fintype.sum_equiv e _ _ fun ⟨⟨z, d₁⟩, d₂⟩ => ?_
    dsimp only [e, Equiv.coe_fn_mk, g₂]
    have h1 : z - c * d₁ = z - c * d₁ := rfl
    have h2 : z - c * d₁ + c * (d₁ - d₂) = z - c * d₂ := by ring
    have h3 : z - c * d₁ + a * b⁻¹ * (z - c * d₁ + b * d₁ - (z - c * d₁)) = z + (a - c) * d₁ := by
      calc z - c * d₁ + a * b⁻¹ * (z - c * d₁ + b * d₁ - (z - c * d₁))
          = z - c * d₁ + a * (b⁻¹ * b) * d₁ := by ring
        _ = z - c * d₁ + a * 1 * d₁ := by rw [inv_mul_cancel₀ hb0]
        _ = z + (a - c) * d₁ := by ring
    have h4 : z - c * d₁ + a * b⁻¹ * (z - c * d₁ + b * d₁ - (z - c * d₁)) + α' * (c * (d₁ - d₂)) =
        z + (a - c) * d₂ := by
      rw [h3]
      dsimp [α']
      calc z + (a - c) * d₁ + (1 - a * c⁻¹) * (c * (d₁ - d₂))
          = z + (a - c) * d₁ + (c - a * (c⁻¹ * c)) * (d₁ - d₂) := by ring
        _ = z + (a - c) * d₁ + (c - a * 1) * (d₁ - d₂) := by rw [inv_mul_cancel₀ hc0]
        _ = z + (a - c) * d₂ := by ring
    have h5 : z - c * d₁ + b * d₁ + β' * (c * (d₁ - d₂)) = z + (b - c) * d₂ := by
      dsimp [β']
      calc z - c * d₁ + b * d₁ + (1 - b * c⁻¹) * (c * (d₁ - d₂))
          = z + (b - c) * d₁ + (c - b * (c⁻¹ * c)) * (d₁ - d₂) := by ring
        _ = z + (b - c) * d₁ + (c - b * 1) * (d₁ - d₂) := by rw [inv_mul_cancel₀ hc0]
        _ = z + (b - c) * d₂ := by ring
    rw [h2, h4, h3, h5, show z - c * d₁ + b * d₁ = z + (b - c) * d₁ by ring]
    ring
  have hstep2 : (∑ z : ZMod p, B₁ z ^ 2) ^ 2 ≤ (p : ℝ) ^ 2 * ∑ p' : ZMod p × ZMod p, S₁_inner p' ^ 2 := by
    rw [hB1_eq]
    have := cauchy_bound g₂ S₁_inner hg₂
    simpa [Fintype.card_prod, ZMod.card, sq] using this
  -- Step 3: expand ∑ p', S₁_inner p' ^ 2 and bound by (p : ℝ)^4 * U3 u₀
  set k : ZMod p := 1 - a * b⁻¹
  set m : ZMod p := a * b⁻¹
  have hm0 : m ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hb0)
  let S₂_inner : ZMod p × ZMod p × ZMod p → ℝ := fun ⟨w, h₁, h₂⟩ =>
    ∑ x : ZMod p, u₀ x * u₀ (x + h₁) * u₀ (x + h₂) * u₀ (x + h₁ + h₂)
  let g₁ : ZMod p × ZMod p × ZMod p → ℝ := fun ⟨w, h₁, h₂⟩ =>
    u₁ w * u₁ (w + α' * h₁) * u₁ (w + k * h₂) * u₁ (w + α' * h₁ + k * h₂)
  have hg₁ : ∀ p' : ZMod p × ZMod p × ZMod p, |g₁ p'| ≤ 1 := by
    rintro ⟨w, h₁, h₂⟩
    dsimp [g₁]
    simp only [abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hu₁ _) (abs_nonneg _) (hu₁ _)) (abs_nonneg _) (hu₁ _))
      (abs_nonneg _) (hu₁ _)
  have hS1_eq : ∑ p' : ZMod p × ZMod p, S₁_inner p' ^ 2 =
      ∑ p'' : ZMod p × ZMod p × ZMod p, g₁ p'' * S₂_inner p'' := by
    dsimp [S₁_inner]
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let e2 : ((ZMod p × ZMod p) × ZMod p) × ZMod p ≃ (ZMod p × ZMod p × ZMod p) × ZMod p :=
      { toFun := fun ⟨⟨⟨y, h₁⟩, x₁⟩, x₂⟩ => ⟨⟨k * x₁ + m * y, h₁, x₂ - x₁⟩, x₁⟩
        invFun := fun ⟨⟨w, h₁, h₂⟩, x₁⟩ => ⟨⟨⟨m⁻¹ * (w - k * x₁), h₁⟩, x₁⟩, x₁ + h₂⟩
        left_inv := fun ⟨⟨⟨y, h₁⟩, x₁⟩, x₂⟩ => by
          ext <;> simp [hm0] <;> ring_nf <;> simp [hm0]
        right_inv := fun ⟨⟨w, h₁, h₂⟩, x₁⟩ => by
          ext <;> simp [hm0] <;> ring_nf <;> simp [hm0] }
    have hrhs : ∑ p'' : ZMod p × ZMod p × ZMod p, g₁ p'' * S₂_inner p'' =
        ∑ q : (ZMod p × ZMod p × ZMod p) × ZMod p,
          g₁ q.1 * (u₀ q.2 * u₀ (q.2 + q.1.2.1) * u₀ (q.2 + q.1.2.2) *
            u₀ (q.2 + q.1.2.1 + q.1.2.2)) := by
      dsimp [S₂_inner]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
    rw [hrhs]
    refine Fintype.sum_equiv e2 _ _ fun ⟨⟨⟨y, h₁⟩, x₁⟩, x₂⟩ => ?_
    simp only [e2, Equiv.coe_fn_mk, g₁]
    have hw1 : k * x₁ + m * y = x₁ + a * b⁻¹ * (y - x₁) := by
      dsimp [k, m]; ring
    have hw2 : k * x₁ + m * y + k * (x₂ - x₁) = x₂ + a * b⁻¹ * (y - x₂) := by
      dsimp [k, m]; ring
    have hw3 : k * x₁ + m * y + α' * h₁ + k * (x₂ - x₁) = x₂ + a * b⁻¹ * (y - x₂) + α' * h₁ := by
      dsimp [k, m]; ring
    rw [hw2, hw3, hw1, show x₁ + (x₂ - x₁) = x₂ by ring,
      show x₁ + h₁ + (x₂ - x₁) = x₂ + h₁ by ring]
    ring
  have hstep3 : (∑ p' : ZMod p × ZMod p, S₁_inner p' ^ 2) ^ 2 ≤ (p : ℝ) ^ 4 * U3 u₀ := by
    rw [hS1_eq]
    have hcs := cauchy_bound g₁ S₂_inner hg₁
    have hcard : (Fintype.card (ZMod p × ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 3 := by
      simp [Fintype.card_prod, ZMod.card]; ring
    rw [hcard] at hcs
    have hS2 : ∑ p'' : ZMod p × ZMod p × ZMod p, S₂_inner p'' ^ 2 = (p : ℝ) * U3 u₀ := by
      dsimp [S₂_inner, U3]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      congr 1
      -- ∑ h₁, ∑ h₂, (∑ x, ...) ^ 2 = ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, ...
      have hswap : (∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          (∑ x : ZMod p, u₀ x * u₀ (x + h₁) * u₀ (x + h₂) * u₀ (x + h₁ + h₂)) ^ 2) =
          ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            u₀ x * u₀ (x + h₁) * u₀ (x + h₂) * u₀ (x + h₁ + h₂) *
            u₀ (x + h₃) * u₀ (x + h₁ + h₃) * u₀ (x + h₂ + h₃) * u₀ (x + h₁ + h₂ + h₃) := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        conv_rhs => rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        let e3 : ((ZMod p × ZMod p) × ZMod p) × ZMod p ≃
            ((ZMod p × ZMod p) × ZMod p) × ZMod p :=
          { toFun := fun ⟨⟨⟨h₁, h₂⟩, x⟩, y⟩ => ⟨⟨⟨x, h₁⟩, h₂⟩, y - x⟩
            invFun := fun ⟨⟨⟨x, h₁⟩, h₂⟩, h₃⟩ => ⟨⟨⟨h₁, h₂⟩, x⟩, x + h₃⟩
            left_inv := fun ⟨⟨⟨h₁, h₂⟩, x⟩, y⟩ => by ext <;> ring
            right_inv := fun ⟨⟨⟨x, h₁⟩, h₂⟩, h₃⟩ => by ext <;> ring }
        refine Fintype.sum_equiv e3 _ _ fun ⟨⟨⟨h₁, h₂⟩, x⟩, y⟩ => ?_
        simp only [e3, Equiv.coe_fn_mk]
        have h1 : x + (y - x) = y := by ring
        have h2 : x + h₁ + (y - x) = y + h₁ := by ring
        have h3 : x + h₂ + (y - x) = y + h₂ := by ring
        have h4 : x + h₁ + h₂ + (y - x) = y + h₁ + h₂ := by ring
        rw [h1, h2, h3, h4]
        ring
      exact hswap
    rw [hS2, ← mul_assoc, show (p : ℝ) ^ 3 * (p : ℝ) = (p : ℝ) ^ 4 by ring] at hcs
    exact hcs
  have hS1_nonneg : 0 ≤ ∑ z : ZMod p, B₁ z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h1_4 : T ^ 8 ≤ (p : ℝ) ^ 4 * (∑ z : ZMod p, B₁ z ^ 2) ^ 4 := by
    have hsq : (T ^ 2) ^ 4 ≤ ((p : ℝ) * ∑ z : ZMod p, B₁ z ^ 2) ^ 4 :=
      pow_le_pow_left₀ (sq_nonneg T) hstep1 4
    linarith [show (T ^ 2) ^ 4 = T ^ 8 by ring,
      show ((p : ℝ) * ∑ z : ZMod p, B₁ z ^ 2) ^ 4 = (p : ℝ) ^ 4 * (∑ z : ZMod p, B₁ z ^ 2) ^ 4 by ring]
  have h2_2 : (∑ z : ZMod p, B₁ z ^ 2) ^ 4 ≤ (p : ℝ) ^ 4 * (∑ p' : ZMod p × ZMod p, S₁_inner p' ^ 2) ^ 2 := by
    have hsq : ((∑ z : ZMod p, B₁ z ^ 2) ^ 2) ^ 2 ≤ ((p : ℝ) ^ 2 * ∑ p' : ZMod p × ZMod p, S₁_inner p' ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hstep2 2
    linarith [show ((∑ z : ZMod p, B₁ z ^ 2) ^ 2) ^ 2 = (∑ z : ZMod p, B₁ z ^ 2) ^ 4 by ring,
      show ((p : ℝ) ^ 2 * ∑ p' : ZMod p × ZMod p, S₁_inner p' ^ 2) ^ 2 =
        (p : ℝ) ^ 4 * (∑ p' : ZMod p × ZMod p, S₁_inner p' ^ 2) ^ 2 by ring]
  calc T ^ 8 ≤ (p : ℝ) ^ 4 * (∑ z : ZMod p, B₁ z ^ 2) ^ 4 := h1_4
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * (∑ p' : ZMod p × ZMod p, S₁_inner p' ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2_2 (by positivity)
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * U3 u₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 (by positivity)) (by positivity)
    _ = (p : ℝ) ^ 12 * U3 u₀ := by ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R2.H2 := by
  intro p hp h5 E hfree
  dsimp only
  set α : ℝ := (E.card : ℝ) / (p : ℝ)
  let g : ZMod p → ℝ := fun x => if x ∈ E then 1 else 0
  let f : ZMod p → ℝ := fun x => g x - α
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    change ZMod.val ((2 : ℕ) : ZMod p) = ZMod.val 0 at hv
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have h30 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    change ZMod.val ((3 : ℕ) : ZMod p) = ZMod.val 0 at hv
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have h12 : (1 : ZMod p) ≠ 2 := by
    intro h; apply h10; linear_combination -h
  have h13 : (1 : ZMod p) ≠ 3 := by
    intro h; apply h20; linear_combination -h
  have h23 : (2 : ZMod p) ≠ 3 := by
    intro h; apply h10; linear_combination -h
  have hsum_g : ∑ x : ZMod p, g x = (E.card : ℝ) := by
    simp [g, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum_f : ∑ x : ZMod p, f x = 0 := by
    simp only [f, Finset.sum_sub_distrib, hsum_g, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, α]
    field_simp
    ring
  have hE_le : (E.card : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card p)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := (div_le_one hp_pos).mpr hE_le
  have hg_abs : ∀ x, |g x| ≤ 1 := fun x => by
    dsimp [g]; split_ifs <;> norm_num
  have hf_abs : ∀ x, |f x| ≤ 1 := fun x => by
    dsimp [f, g]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hsum_g4 :
      (∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d)) =
        (E.card : ℝ) := by
    have h0 : ∀ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) =
        g x := by
      intro x
      rw [Finset.sum_eq_single 0]
      · simp only [add_zero, mul_zero]; dsimp [g]; split_ifs <;> norm_num
      · intro d _ hd0
        dsimp [g]
        split_ifs with h0 h1 h2 h3
        · exfalso; apply hfree
          refine ⟨x, d, hd0, fun i hi => ?_⟩
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
          · simpa using h0
          · simpa using h1
          · simpa using h2
          · simpa using h3
        all_goals ring
      · simp
    simp_rw [h0]
    exact hsum_g
  have hterm4 : (∑ x : ZMod p, ∑ d : ZMod p, f (x + 3 * d)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    let e : ZMod p ≃ ZMod p := (Equiv.mulLeft₀ (3 : ZMod p) h30).trans (Equiv.addLeft x)
    rw [Fintype.sum_equiv e (fun d => f (x + 3 * d)) f (fun d => by
      dsimp [e]; rfl)]
    exact hsum_f
  have hterm3 : (∑ x : ZMod p, ∑ d : ZMod p, f (x + 2 * d) * g (x + 3 * d)) = 0 := by
    rw [← Fintype.sum_prod_type']
    let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
      { toFun := fun ⟨x, d⟩ => ⟨x + 2 * d, x + 3 * d⟩
        invFun := fun ⟨u, v⟩ => ⟨3 * u - 2 * v, v - u⟩
        left_inv := fun ⟨x, d⟩ => by ext <;> ring
        right_inv := fun ⟨u, v⟩ => by ext <;> ring }
    rw [Fintype.sum_equiv e (fun q => f (q.1 + 2 * q.2) * g (q.1 + 3 * q.2))
      (fun q => f q.1 * g q.2) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hsum_f, zero_mul]
  set T₁ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p, f x * g (x + d) * g (x + 2 * d) * g (x + 3 * d)
  set T₂ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p, f (x + d) * g (x + 2 * d) * g (x + 3 * d)
  have hdiff : (E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2 = T₁ + α * T₂ := by
    have hα4 : α ^ 4 * (p : ℝ) ^ 2 = ∑ _x : ZMod p, ∑ _d : ZMod p, α ^ 4 := by
      simp [Finset.sum_const, Finset.card_univ, ZMod.card]; ring
    rw [← hsum_g4, hα4, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have hident : ∀ x d : ZMod p,
        g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) - α ^ 4 =
        f x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) +
        α * (f (x + d) * g (x + 2 * d) * g (x + 3 * d)) +
        α ^ 2 * (f (x + 2 * d) * g (x + 3 * d)) +
        α ^ 3 * f (x + 3 * d) := by
      intro x d; dsimp [f]; ring
    simp_rw [hident, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hterm3, hterm4]
    ring
  have hT1 : T₁ ^ 8 ≤ (p : ℝ) ^ 12 * U3 f := by
    have := gvn_core (1 : ZMod p) 2 3 h10 h20 h30 h12 h13 h23 f g g g hg_abs hg_abs hg_abs
    simpa [T₁] using this
  have hT2 : T₂ ^ 8 ≤ (p : ℝ) ^ 12 * U3 f := by
    have hT2_eq : T₂ = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * g (x + 1 * d) * g (x + 2 * d) * (1 : ℝ) := by
      dsimp [T₂]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_equiv (Equiv.addRight d) (fun _ => by simp) fun x _ => ?_
      simp only [Equiv.coe_addRight, one_mul, mul_one]
      rw [show x + d + d = x + 2 * d by ring, show x + d + 2 * d = x + 3 * d by ring]
    rw [hT2_eq]
    have := gvn_core (1 : ZMod p) 2 3 h10 h20 h30 h12 h13 h23 f g g (fun _ => 1)
      hg_abs hg_abs (fun _ => by norm_num)
    simpa using this
  rw [hdiff]
  set M := max |T₁| |T₂|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg T₁) (le_max_left _ _)
  have h_abs : |T₁ + α * T₂| ≤ 2 * M := by
    calc |T₁ + α * T₂| ≤ |T₁| + |α * T₂| := abs_add_le _ _
      _ = |T₁| + α * |T₂| := by rw [abs_mul, abs_of_nonneg hα0]
      _ ≤ |T₁| + 1 * |T₂| := by gcongr
      _ ≤ M + M := by linarith [le_max_left |T₁| |T₂|, le_max_right |T₁| |T₂|]
      _ = 2 * M := by ring
  have hM8 : M ^ 8 ≤ (p : ℝ) ^ 12 * U3 f := by
    dsimp only [M]
    rcases le_total |T₁| |T₂| with h | h
    · rw [max_eq_right h, show |T₂| ^ 8 = (|T₂| ^ 2) ^ 4 by ring, sq_abs]
      simpa [show (T₂ ^ 2) ^ 4 = T₂ ^ 8 by ring] using hT2
    · rw [max_eq_left h, show |T₁| ^ 8 = (|T₁| ^ 2) ^ 4 by ring, sq_abs]
      simpa [show (T₁ ^ 2) ^ 4 = T₁ ^ 8 by ring] using hT1
  calc (T₁ + α * T₂) ^ 8 = |T₁ + α * T₂| ^ 8 := by
        rw [show (T₁ + α * T₂) ^ 8 = ((T₁ + α * T₂) ^ 2) ^ 4 by ring, ← sq_abs,
          show (|T₁ + α * T₂| ^ 2) ^ 4 = |T₁ + α * T₂| ^ 8 by ring]
    _ ≤ (2 * M) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) h_abs 8
    _ = 2 ^ 8 * M ^ 8 := by ring
    _ ≤ 3 ^ 8 * ((p : ℝ) ^ 12 * U3 f) := by
        have : (2 : ℝ) ^ 8 ≤ (3 : ℝ) ^ 8 := by norm_num
        nlinarith [pow_nonneg hM0 8]
    _ = (3 : ℝ) ^ 8 * (p : ℝ) ^ 12 * U3 f := by ring
