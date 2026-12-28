module

public import FixedProof.Last.TailsC

@[expose] public section

/-! The clipped cutoff `T_L` and its moments (8.3). -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- counting a set of integers that is closed downwards -/
theorem down_card {a b : ℤ} (P : ℤ → Prop) [DecidablePred P] (hP : ∀ i j, a < i → i ≤ j → j ≤ b → P j → P i) {j : ℤ}
    (h1 : a < j) (h2 : j ≤ b) : j ≤ a + ((Ioc a b).filter P).card ↔ P j := by
  constructor
  · intro h; by_contra hj
    have h3 : (Ioc a b).filter P ⊆ Ioc a (j - 1) := fun i hi => by
      rw [mem_filter, mem_Ioc] at hi
      rw [mem_Ioc]; refine ⟨hi.1.1, ?_⟩
      by_contra h4; exact hj (hP j i h1 (by omega) hi.1.2 hi.2)
    have := card_le_card h3
    rw [Int.card_Ioc] at this; omega
  · intro h
    have h3 : Ioc a j ⊆ (Ioc a b).filter P := fun i hi => by
      rw [mem_Ioc] at hi
      rw [mem_filter, mem_Ioc]; exact ⟨⟨hi.1, by omega⟩, hP i j hi.1 hi.2 h2 h⟩
    have := card_le_card h3
    rw [Int.card_Ioc] at this; omega

theorem rank_mono (K : ℕ) {i j : ℤ} (h : i ≤ j) : rank K i ≤ rank K j := by unfold rank; omega
theorem rank_nat (K j : ℕ) : rank K (j : ℤ) = K + j := by unfold rank; omega
theorem rank_neg (K j : ℕ) : rank K (-(j : ℤ)) = K - j := by unfold rank; omega

theorem cutoff_ge (L : ℕ) (σ : Equiv.Perm (Fin n)) : -((r - 1 : ℕ) * L : ℤ) ≤ cutoff r m d K L F σ := by unfold cutoff; omega

theorem cutoff_le (L : ℕ) (σ : Equiv.Perm (Fin n)) : cutoff r m d K L F σ ≤ L := by
  unfold cutoff
  have := card_filter_le (Ioc (-((r - 1 : ℕ) * L : ℤ)) L) fun j => chain m d σ (rank K j) ∈ F
  rw [Int.card_Ioc] at this
  have h : (0 : ℤ) ≤ ((r - 1 : ℕ) * L : ℤ) := by positivity
  omega

/-- the cutoff is the largest accepted offset -/
theorem le_cutoff (hF : Sized d F) (hs : Shifted F) (hd : d + m ≤ n) (h0 : 0 < d) {L : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sides n m) {j : ℤ} (h1 : -((r - 1 : ℕ) * L : ℤ) < j) (h2 : j ≤ L) :
    j ≤ cutoff r m d K L F σ ↔ chain m d σ (rank K j) ∈ F := by
  unfold cutoff
  exact down_card _ (fun i j _ hij _ h => chain_anti hF hs hd h0 (rank_mono K hij) hσ h) h1 h2

/-- `T²` and higher powers by layers -/
theorem pow_layers {k : ℕ} (hk : 0 < k) (x M : ℕ) (hx : x ≤ M) :
    (x : ℝ) ^ k = ∑ y ∈ range M, (((y : ℝ) + 1) ^ k - (y : ℝ) ^ k) * (if y < x then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have : (range M).filter (· < x) = range x := by ext y; simp only [mem_filter, mem_range]; omega
  rw [this]
  have := sum_range_sub (fun y : ℕ => (y : ℝ) ^ k) x
  push_cast at this
  rw [this]; simp [hk.ne']

theorem pow_diff (k y : ℕ) : ((y : ℝ) + 1) ^ (k + 1) - (y : ℝ) ^ (k + 1) ≤ (k + 1) * ((y : ℝ) + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : (0 : ℝ) ≤ y := by positivity
    calc ((y : ℝ) + 1) ^ (k + 1 + 1) - (y : ℝ) ^ (k + 1 + 1) =
        y * (((y : ℝ) + 1) ^ (k + 1) - (y : ℝ) ^ (k + 1)) + ((y : ℝ) + 1) ^ (k + 1) := by ring
      _ ≤ y * ((k + 1) * ((y : ℝ) + 1) ^ k) + ((y : ℝ) + 1) ^ (k + 1) := by gcongr
      _ ≤ (y + 1) * ((k + 1) * ((y : ℝ) + 1) ^ k) + ((y : ℝ) + 1) ^ (k + 1) := by gcongr; linarith
      _ = _ := by push_cast; ring

/-- `Σ 1 / (S + y)² ≤ 2 / S` -/
theorem sum_inv_sq {S : ℝ} (hS : 1 ≤ S) (M : ℕ) : ∑ y ∈ range M, 1 / (S + y) ^ 2 ≤ 2 / S := by
  have key : ∑ y ∈ range M, 1 / (S + y) ^ 2 ≤ 2 / S - 2 / (S + M) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ]
      have h0 : 1 ≤ S + M := by have : (0 : ℝ) ≤ M := by positivity
                                linarith
      have : 1 / (S + M) ^ 2 ≤ 2 / (S + M) - 2 / (S + (M + 1 : ℕ)) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        obtain ⟨x, hx⟩ : ∃ x, x = S + M := ⟨_, rfl⟩
        rw [← hx] at h0 ⊢; rw [show S + (M + 1) = x + 1 by rw [hx]; ring]
        nlinarith [mul_pos (by linarith : 0 < x) (by linarith : 0 < x)]
      linarith
  have : 0 ≤ 2 / (S + M) := by positivity
  linarith

/-- the probability that `|T| > y` -/
theorem cutoff_tail (hF : Sized d F) (hs : Shifted F) (hd : d + m ≤ n) (h0 : 0 < d) (L y : ℕ) :
    avg n m (fun σ => if y < (cutoff r m d K L F σ).natAbs then (1 : ℝ) else 0) ≤
      acc m d F (K + (y + 1)) + (1 - acc m d F (K - y)) := by
  have e : 1 - acc m d F (K - y) = avg n m fun σ => 1 - ind F (chain m d σ (K - y)) := by rw [avg_sub, avg_const, acc_avg]
  rw [e, acc_avg, ← avg_add]
  refine avg_mono fun σ hσ => ?_
  have i1 := ind_nonneg F (chain m d σ (K + (y + 1)))
  have i2 := ind_le_one F (chain m d σ (K - y))
  split
  · next h =>
    have g1 := cutoff_ge (r := r) (m := m) (d := d) (K := K) (F := F) L σ
    have g2 := cutoff_le (r := r) (m := m) (d := d) (K := K) (F := F) L σ
    rcases le_or_gt 0 (cutoff r m d K L F σ) with h1 | h1
    · have h3 := (le_cutoff (r := r) (K := K) (L := L) hF hs hd h0 hσ (j := ((y + 1 : ℕ) : ℤ)) (by
        have : (0 : ℤ) ≤ ((r - 1 : ℕ) * L : ℤ) := by positivity
        omega) (by omega)).mp (by omega)
      rw [rank_nat] at h3
      have : ind F (chain m d σ (K + (y + 1))) = 1 := ite_eq_left h3
      linarith
    · have h3 := (le_cutoff (r := r) (K := K) (L := L) hF hs hd h0 hσ (j := -(y : ℤ)) (by omega) (by omega)).not.mp (by omega)
      rw [rank_neg] at h3
      have : ind F (chain m d σ (K - y)) = 0 := ite_eq_right h3
      linarith
  · linarith

namespace Cut

/-- sums of tail weights -/
theorem sum_tail {S C : ℝ} (hS : 1 ≤ S) (hC : 0 ≤ C) (k M : ℕ) (f : ℕ → ℝ) (hf : ∀ y < M, f y * (1 + y / S) ^ (k + 2) ≤ C) :
    ∑ y ∈ range M, (((y : ℝ) + 1) ^ (k + 1) - (y : ℝ) ^ (k + 1)) * f y ≤ 2 * (k + 1) * C * S ^ (k + 1) := by
  have S0 : 0 < S := by linarith
  calc _ ≤ ∑ y ∈ range M, (k + 1) * C * S ^ (k + 2) * (1 / (S + y) ^ 2) := by
        refine sum_le_sum fun y hy => ?_
        rw [mem_range] at hy
        have y0 : (0 : ℝ) ≤ y := by positivity
        have h1 := hf y hy
        have e1 : (1 + y / S) = (S + y) / S := by field_simp
        rw [e1, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h1
        have d0 : 0 ≤ ((y : ℝ) + 1) ^ (k + 1) - (y : ℝ) ^ (k + 1) := by
          have : (y : ℝ) ^ (k + 1) ≤ ((y : ℝ) + 1) ^ (k + 1) := by gcongr; linarith
          linarith
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        have hp : 0 < (S + y) ^ k := by positivity
        have h2 : ((y : ℝ) + 1) ^ (k + 1) - (y : ℝ) ^ (k + 1) ≤ (k + 1) * (S + y) ^ k := (pow_diff k y).trans (by gcongr 1; gcongr 1; linarith)
        have h3 : f y * (S + y) ^ 2 * (S + y) ^ k ≤ C * S ^ (k + 2) := by
          calc _ = f y * (S + y) ^ (k + 2) := by ring
            _ ≤ _ := h1
        have h4 : f y * (S + y) ^ 2 ≤ C * S ^ (k + 2) / (S + y) ^ k := by rwa [le_div_iff₀ hp]
        calc _ = (((y : ℝ) + 1) ^ (k + 1) - (y : ℝ) ^ (k + 1)) * (f y * (S + y) ^ 2) := by ring
          _ ≤ (((y : ℝ) + 1) ^ (k + 1) - (y : ℝ) ^ (k + 1)) * (C * S ^ (k + 2) / (S + y) ^ k) := by gcongr
          _ ≤ ((k + 1) * (S + y) ^ k) * (C * S ^ (k + 2) / (S + y) ^ k) := by gcongr
          _ = _ := by field_simp
    _ = (k + 1) * C * S ^ (k + 2) * ∑ y ∈ range M, 1 / (S + y) ^ 2 := by rw [mul_sum]
    _ ≤ (k + 1) * C * S ^ (k + 2) * (2 / S) := by gcongr; exact sum_inv_sq hS M
    _ = _ := by field_simp; ring

/-- polynomial form of Lemma 29: `p_{y+1} + d_y ≤ C (1 + y/S)^{-N}` for `y ≤ A / H` -/
theorem tails_poly (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ A : ℝ, 1 ≤ A → ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ δ₀ κ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
    0 < κ → κ ≤ 1 → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ →
      1000000 * r * η ≤ 1 ∧
      1 ≤ transition r m d K F δ₀ ∧ acc m d F (K + ((r - 1) * transition r m d K F δ₀ + 1)) ≤ δ₀ ∧
      transition r m d K F δ₀ * HH h m ≤ κ ∧
      (∀ s, 1 ≤ s → s < transition r m d K F δ₀ → δ₀ < acc m d F (K + ((r - 1) * s + 1))) ∧
      ∀ y : ℕ, y * HH h m ≤ A →
        (acc m d F (K + (y + 1)) + (1 - acc m d F (K - y))) * (1 + y / transition r m d K F δ₀) ^ N ≤ C ∧
        upper m d K F y * (1 + y / transition r m d K F δ₀) ^ N ≤ C * (y + transition r m d K F δ₀) * weight n d m K := by
  obtain ⟨δ₁, h1, H⟩ := tails hr
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have E := E₀_pos (r := r)
  have C0 : 0 < C₂ r := by
    have := tl_pos (r := r) (c₂ r) (4 * r ^ 2)
    unfold C₂; positivity
  refine ⟨δ₁, h1, fun A hA N => ?_⟩
  have cp : 0 < c₂ r * (1 / (2 * A)) ^ η₁ r := by have := c₂_pos hr; positivity
  obtain ⟨B, B0, hB⟩ := tl_poly hr cp N
  refine ⟨2 ^ N * (2 + E₀ r) + 2 * C₂ r * B, by positivity, fun δ₀ κ δ0 hδ κ0 κ1 => ?_⟩
  obtain ⟨η₀, h0, G⟩ := H δ₀ A κ δ0 hδ hA κ0 κ1
  refine ⟨η₀, h0, fun {n t u d m K h η F} c hle => ?_⟩
  obtain ⟨a1, t1, t2, t3, t4, base⟩ := G c hle
  refine ⟨a1, t1, t2, t3, t4, fun y hyH => ?_⟩
  set S := transition r m d K F δ₀
  have w0 := c.W0; have H0 := c.HH0
  have S0 : (0 : ℝ) < S := by exact_mod_cast t1
  have n1 : 0 ≤ (2 : ℝ) ^ N * (2 + E₀ r) := by positivity
  have n2 : 0 ≤ 2 * C₂ r * B := by positivity
  by_cases hy : S ≤ y
  · obtain ⟨b1, b2, b3⟩ := base y hy hyH
    have hb := hB (y / S) (by positivity)
    set T := tl r (c₂ r * (1 / (2 * A)) ^ η₁ r) (y / S)
    have q0 : (0 : ℝ) ≤ (1 + y / S) ^ N := by positivity
    constructor
    · have b4 := c.acc_anti (by omega : K + y ≤ K + (y + 1))
      calc _ ≤ (C₂ r * T + C₂ r * T) * (1 + y / S) ^ N := by gcongr; exact b4.trans b2
        _ = 2 * C₂ r * (T * (1 + y / S) ^ N) := by ring
        _ ≤ 2 * C₂ r * B := by gcongr
        _ ≤ _ := by linarith
    · calc _ ≤ (C₂ r * y * weight n d m K * T) * (1 + y / S) ^ N := by gcongr
        _ = C₂ r * (T * (1 + y / S) ^ N) * (y * weight n d m K) := by ring
        _ ≤ (2 ^ N * (2 + E₀ r) + 2 * C₂ r * B) * ((y + S) * weight n d m K) := by
          gcongr
          · have : 0 ≤ C₂ r * B := by positivity
            calc _ ≤ C₂ r * B := by gcongr
              _ ≤ _ := by linarith
          · linarith
        _ = _ := by ring
  · push Not at hy
    have hy' : (y : ℝ) / S ≤ 1 := by rw [div_le_one S0]; exact_mod_cast hy.le
    have q1 : (1 + (y : ℝ) / S) ^ N ≤ 2 ^ N := by gcongr; linarith
    have q0 : (0 : ℝ) ≤ (1 + y / S) ^ N := by positivity
    constructor
    · have e1 := acc_le_one (m := m) (d := d) F (K + (y + 1))
      have e2 := acc_nonneg (m := m) (d := d) F (K - y)
      calc _ ≤ 2 * (1 + (y : ℝ) / S) ^ N := by gcongr; linarith
        _ ≤ 2 * 2 ^ N := by gcongr
        _ ≤ _ := by have : 0 ≤ 2 ^ N * E₀ r := by positivity
                    linarith
    · obtain ⟨b1, b2, b3⟩ := base S le_rfl (t3.trans (κ1.trans hA))
      have SH : (S : ℝ) * HH h m ≤ 1 := t3.trans κ1
      have Sd := (c.log_near le_rfl (c.near_hη a1) SH).2.1
      have mid : ∑ j ∈ Ioc y S, up m d K F j ≤ S * (E₀ r * weight n d m K) := by
        calc _ ≤ (Ioc y S).card • (E₀ r * weight n d m K) := sum_le_card_nsmul _ _ _ fun j hj => by
              rw [mem_Ioc] at hj
              have h1 := (c.near_one a1 (j := j) (le_trans (by gcongr; exact hj.2) SH) (.inl rfl)).2
              exact (mul_le_of_le_one_right (weight_nonneg _ _ _ _) (acc_le_one _ _)).trans h1
          _ ≤ _ := by rw [nsmul_eq_mul, Nat.card_Ioc]; gcongr; omega
      have split : upper m d K F y = ∑ j ∈ Ioc y S, up m d K F j + upper m d K F S := by
        rw [upper_sum c.hKd, upper_sum c.hKd, sum_Ioc_consecutive _ (by omega) (by omega)]
      have hb := hB (S / S) (by positivity)
      rw [div_self S0.ne'] at b1 hb
      have b1' : upper m d K F S * 2 ^ N ≤ C₂ r * B * (S * weight n d m K) := by
        calc _ ≤ (C₂ r * S * weight n d m K * tl r (c₂ r * (1 / (2 * A)) ^ η₁ r) 1) * 2 ^ N := by gcongr
          _ = C₂ r * (tl r (c₂ r * (1 / (2 * A)) ^ η₁ r) 1 * (1 + 1) ^ N) * (S * weight n d m K) := by norm_num; ring
          _ ≤ _ := by gcongr
      have y0 : (0 : ℝ) ≤ y := by positivity
      have U0 := upper_nonneg (F := F) (m := m) c.hKd y
      have k1 : 0 ≤ 2 ^ N * (S * weight n d m K) := by positivity
      have k2 : 0 ≤ C₂ r * B * (S * weight n d m K) := by positivity
      calc _ ≤ upper m d K F y * 2 ^ N := by gcongr
        _ ≤ (S * (E₀ r * weight n d m K)) * 2 ^ N + upper m d K F S * 2 ^ N := by rw [split, add_mul]; gcongr
        _ ≤ (2 ^ N * (2 + E₀ r) + 2 * C₂ r * B) * ((0 + S) * weight n d m K) := by linarith
        _ ≤ (2 ^ N * (2 + E₀ r) + 2 * C₂ r * B) * ((y + S) * weight n d m K) := by gcongr
        _ = _ := by ring

end Cut
end Last
