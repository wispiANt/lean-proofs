module

public import FixedProof.Last.ChargeD

@[expose] public section

/-! Lemma 28 (c), the case `h √m ≥ 100`, and the statements of Lemma 28 (c), (d). -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- constant of the case `h √m ≥ 100` -/
noncomputable def C₅ (r : ℕ) : ℝ := 28 * C₄ r * Real.exp (2000 * r ^ 2)

theorem C₄_pos : 0 ≤ C₄ r := by unfold C₄; positivity
theorem C₅_pos : 0 ≤ C₅ r := by unfold C₅; have := C₄_pos (r := r); positivity

theorem v_le_one (hr : (3 : ℝ) ≤ r) : v r ≤ 1 := by
  have h1 : 1 / (r : ℝ) ≤ 1 / 3 := by gcongr
  have h2 : 0 < 1 / (r : ℝ) := by positivity
  unfold v; nlinarith

/-- bound for `η` -/
theorem exists_small (r : ℕ) (E : ℝ) (hE : 0 < E) : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
    1000000 * r * η ≤ 1 ∧ 24000 * r ^ 2 * η ≤ 1 ∧ 16000 * r ^ 2 * η ≤ 1 ∧ E * η ≤ 1 := by
  refine ⟨1 / (1000000 * (r + 1) ^ 2 + E), by positivity, fun η h0 h => ?_⟩
  rw [le_div_iff₀ (by positivity)] at h
  have h1 : 0 ≤ (r : ℝ) * η := by positivity
  have h2 : 0 ≤ (r : ℝ) ^ 2 * η := by positivity
  have h3 : 0 ≤ E * η := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

namespace Cut
variable (c : Cut r n t u d m K h η F)
include c

/-- the numbers of the far range: `l = ⌈1/h⌉` -/
theorem far_l (hη : 24000 * r ^ 2 * η ≤ 1) (hP : 100 ≤ h * √(m : ℝ)) :
    ∃ l : ℕ, 1 / h ≤ l ∧ (l : ℝ) ≤ 2 / h ∧ (l : ℝ) * HH h m ≤ 4 ∧ (((r - 1) * l + 1 : ℕ) : ℝ) ≤ m / (8000 * r) := by
  have r3 := c.r3; have hr := c.hr; have m0 := c.m0'; have η0 := c.η0; have P0 := c.P0; have H0 := c.HH0; have h0 := c.hh
  have h1 : h ≤ 1 := c.hhη.trans (by have := c.η1; linarith)
  have hh1 : 1 ≤ 1 / h := by rw [le_div_iff₀ h0]; linarith
  refine ⟨⌈1 / h⌉₊, Nat.le_ceil _, ?_, ?_, ?_⟩
  · have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / h)).le
    calc _ ≤ _ := this
      _ ≤ 1 / h + 1 / h := by gcongr
      _ = _ := by ring
  · have h2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / h)).le
    have h3 : HH h m ≤ 2 * h := by
      have : 1 / √(m : ℝ) ≤ h := by rw [div_le_iff₀ P0]; linarith
      unfold HH; linarith
    calc _ ≤ (1 / h + 1 / h) * (2 * h) := by gcongr; linarith
      _ = 4 := by field_simp; norm_num
  · have h2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / h)).le
    push_cast
    have b2 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
    calc ((r - 1 : ℕ) : ℝ) * (⌈1 / h⌉₊ : ℝ) + 1 ≤ r * (1 / h + 1 / h) + r * (1 / h) := by
          have : (1 : ℝ) ≤ r * (1 / h) := by nlinarith
          have : ((r - 1 : ℕ) : ℝ) * (⌈1 / h⌉₊ : ℝ) ≤ r * (1 / h + 1 / h) := by gcongr; linarith
          linarith
      _ = 3 * r / h := by ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ h0 (by positivity)]
        have h3 := c.large
        calc 3 * (r : ℝ) * (8000 * r) = 24000 * r ^ 2 * 1 := by ring
          _ ≤ 24000 * r ^ 2 * (η * (h * m)) := by gcongr
          _ = 24000 * r ^ 2 * η * (h * m) := by ring
          _ ≤ 1 * (h * m) := by have : 0 < h * m := by positivity
                                gcongr
          _ = _ := by ring

/-- the case `h √m ≥ 100` -/
theorem charge_large (hs : 1000000 * r * η ≤ 1) (hη : 24000 * r ^ 2 * η ≤ 1)
    (hηE : 24 * E₁ r * η ≤ 1) (hP : 100 ≤ h * √(m : ℝ)) {s : ℕ} (hsH : s * HH h m ≤ 1 / 2) :
    upper m d K F ((r - 1) * s) ≤
      4 * r ^ 3 * (E₁ r * E₁ r) * √(acc m d F (K + ((r - 1) * s + 1))) * lower m d K F s +
      C₅ r * (lower m d K F s / below n d m K) ^ (0.06 : ℝ) * lower m d K F s := by
  have r3 := c.r3; have hr := c.hr; have m0 := c.m0'; have η0 := c.η0; have P0 := c.P0; have H0 := c.HH0; have h0 := c.hh
  have w0 := c.W0; have hv := v_pos r3; have hv1 := v_le_one r3; have E0 := E₁_pos (r := r)
  have B0 := c.below_pos hs
  have Λ0 := lower_nonneg (F := F) (m := m) c.hKd s
  obtain ⟨l, l1, l2, l3, l4⟩ := c.far_l hη hP
  have hh1 := c.h_le_HH
  have b2 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
  have hA : (1 : ℝ) ≤ 4 * r := by linarith
  have hηA : 32 * r * (4 * r) * η ≤ 1 := by linarith
  have hl4 : (l : ℝ) * HH h m ≤ 4 * r := by linarith
  have hlK := (c.log_near hA hηA hl4).2.2.1
  have ll : l ≤ (r - 1) * l := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨q1, q2, q3, q4⟩ := c.sizes l4
  have hdl : d - K + l ≤ n - m := by omega
  have eE : Real.exp (-(2000 * r ^ 2 * (4 * r) ^ 2)) = 1 / E₁ r := by unfold E₁; rw [Real.exp_neg, one_div]
  obtain ⟨e, he⟩ : ∃ e, e = 1 - acc m d F (K - l) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := he ▸ by linarith [acc_le_one (m := m) (d := d) F (K - l)]
  -- the set of offset `-l` is mostly accepted
  have half : 1 / 2 ≤ acc m d F (K - l) := by
    have g1 := (c.lower_dl hA hηA (Nat.zero_le l) hl4).trans (c.close_lower.trans (mul_le_mul_of_nonneg_left (c.below_le hs) η0.le))
    rw [eE, ← he] at g1
    have g2 : 1 / HH h m ≤ (l : ℝ) + 1 - (0 : ℕ) := by
      have : 1 / HH h m ≤ 1 / h := by gcongr
      push_cast; linarith
    have g3 : 1 / HH h m * (1 / E₁ r * weight n d m K * e) ≤ η * (12 * (weight n d m K / HH h m)) :=
      le_trans (mul_le_mul_of_nonneg_right g2 (by positivity)) g1
    have g4 : e ≤ 12 * E₁ r * η := by
      have e1 : 1 / HH h m * (1 / E₁ r * weight n d m K * e) = weight n d m K / (HH h m * E₁ r) * e := by field_simp
      have e2 : η * (12 * (weight n d m K / HH h m)) = weight n d m K / (HH h m * E₁ r) * (12 * E₁ r * η) := by field_simp
      rw [e1, e2] at g3
      exact le_of_mul_le_mul_left g3 (by positivity)
    linarith
  have hsl : (s : ℝ) ≤ 1 / (2 * h) := by
    have : (s : ℝ) * h ≤ 1 / 2 := le_trans (by gcongr) hsH
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsl' : s ≤ l := by
    have : (s : ℝ) ≤ l := hsl.trans (le_trans (by gcongr; linarith) l1)
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x, x = lower m d K F s / below n d m K := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have Λx : lower m d K F s = below n d m K * x := by rw [hx]; field_simp
  -- `d_l ≤ 24 E x`
  have hdx : e ≤ 24 * E₁ r * x := by
    have g1 := c.lower_dl hA hηA hsl' hl4
    rw [eE, ← he, Λx] at g1
    have g2 : 1 / (2 * h) ≤ (l : ℝ) + 1 - s := by
      have : 1 / h = 1 / (2 * h) + 1 / (2 * h) := by field_simp; norm_num
      linarith
    have g3 : below n d m K ≤ 12 * (weight n d m K / h) := (c.below_le hs).trans (by gcongr)
    have g4 : 1 / (2 * h) * (1 / E₁ r * weight n d m K * e) ≤ 12 * (weight n d m K / h) * x :=
      (mul_le_mul_of_nonneg_right g2 (by positivity)).trans (g1.trans (mul_le_mul_of_nonneg_right g3 x0))
    have e1 : 1 / (2 * h) * (1 / E₁ r * weight n d m K * e) = weight n d m K / (2 * h * E₁ r) * e := by field_simp
    have e2 : 12 * (weight n d m K / h) * x = weight n d m K / (2 * h * E₁ r) * (24 * E₁ r * x) := by field_simp; ring
    rw [e1, e2] at g4
    exact le_of_mul_le_mul_left g4 (by positivity)
  -- near part
  have near := c.near_sum hsl' (B := E₁ r * E₁ r) (by positivity)
    (le_trans (by push_cast; linarith) l4) fun l' _ hl' i hi hi' => by
    have h1 : (r - 1) * l' + i ≤ (r - 1) * l := by
      calc (r - 1) * l' + i ≤ (r - 1) * l' + (r - 1) := by omega
        _ = (r - 1) * (l' + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hl'
    have h2 : (((r - 1) * l' + i : ℕ) : ℝ) * HH h m ≤ 4 * r := by
      calc (((r - 1) * l' + i : ℕ) : ℝ) * HH h m ≤ (((r - 1) * l : ℕ) : ℝ) * HH h m := by gcongr
        _ = (r - 1 : ℕ) * (l * HH h m) := by push_cast; ring
        _ ≤ r * 4 := by gcongr
        _ = _ := by ring
    have h3 := (c.weight_near hA hηA h2 (.inl rfl)).2.1
    have h4 := (c.weight_near hA hηA (j := l') (le_trans (by gcongr) hl4) (.inr rfl)).1
    rw [eE, one_div_mul_eq_div, div_le_iff₀ E0] at h4
    calc _ ≤ E₁ r * weight n d m K := h3
      _ ≤ E₁ r * (weight n d m (K - l') * E₁ r) := by gcongr
      _ = _ := by ring
  -- far part
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 2 * h / v r := ⟨_, rfl⟩
  have ℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have ptw : ∀ j ∈ Ioc ((r - 1) * l) (d - K), up m d K F j ≤
      weight n d m K * C₄ r * x ^ (1.06 : ℝ) * Real.exp (-(0.075 * ℓ * j)) := fun j hj => by
    rw [mem_Ioc] at hj
    by_cases hjm : m < K + j
    · unfold up; rw [acc_zero c.sized c.hdm c.hd0 (.inl hjm), mul_zero]
      have := C₄_pos (r := r); positivity
    have a1 : acc m d F (K + j) ≤ 9216 * r ^ 4 * E₁ r ^ 2 * x ^ 2 := by
      have g1 := c.square (l := l) (i := 1) le_rfl (by omega) l4
      have g2 : acc m d F (K + j) ≤ acc m d F (K + ((r - 1) * l + 1)) := c.acc_anti (by omega)
      rw [← he] at g1
      calc _ ≤ 16 * (r : ℝ) ^ 4 * e ^ 2 := g2.trans g1
        _ ≤ 16 * (r : ℝ) ^ 4 * (24 * E₁ r * x) ^ 2 := by gcongr
        _ = _ := by ring
    have a2 : acc m d F (K + j) ≤ 2 * Real.exp (260 * r / v r) * Real.exp (-(2.5 * ℓ * j)) := by
      have g := c.exp_bound (by have := c.r3; nlinarith) hP l2 hlK half hdl (j := j) (by omega) (by omega)
      rw [← hℓ] at g
      refine g.trans (le_of_eq ?_)
      rw [mul_assoc 2, ← Real.exp_add]; congr 2
      rw [hℓ]; field_simp; ring
    have a3 := interp (acc_nonneg _ _) a1 a2
    have a4 := c.weight_up hs j
    rw [← hℓ] at a4
    have a5 : (9216 * r ^ 4 * E₁ r ^ 2 * x ^ 2) ^ (0.53 : ℝ) * (2 * Real.exp (260 * r / v r) * Real.exp (-(2.5 * ℓ * j))) ^ (0.47 : ℝ) =
        C₄ r * x ^ (1.06 : ℝ) * Real.exp (-(1.175 * ℓ * j)) := by
      rw [Real.mul_rpow (x := 9216 * r ^ 4 * E₁ r ^ 2) (by positivity) (by positivity),
        Real.mul_rpow (x := 2 * Real.exp (260 * r / v r)) (by positivity) (by positivity), ← Real.exp_mul (-(2.5 * ℓ * j)),
        ← Real.rpow_natCast x 2, ← Real.rpow_mul x0]
      unfold C₄
      rw [show ((2 : ℕ) : ℝ) * 0.53 = 1.06 by norm_num, show -(2.5 * ℓ * j) * 0.47 = -(1.175 * ℓ * j) by ring]; ring
    rw [a5] at a3
    unfold up
    calc _ ≤ (Real.exp (1.1 * ℓ * j) * weight n d m K) * (C₄ r * x ^ (1.06 : ℝ) * Real.exp (-(1.175 * ℓ * j))) :=
          mul_le_mul a4 a3 (acc_nonneg _ _) (by positivity)
      _ = weight n d m K * C₄ r * x ^ (1.06 : ℝ) * (Real.exp (1.1 * ℓ * j) * Real.exp (-(1.175 * ℓ * j))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have far : ∑ j ∈ Ioc ((r - 1) * l) (d - K), up m d K F j ≤ C₅ r * x ^ (0.06 : ℝ) * lower m d K F s := by
    have C0 := C₄_pos (r := r)
    have ℓ1 : 0.075 * ℓ ≤ 1 := by
      have : ℓ ≤ 4 * (r * h) := by
        rw [hℓ]; calc 2 * h / v r = 2 * h * (1 / v r) := by ring
          _ ≤ 2 * h * (2 * r) := by gcongr; exact v_inv_le r3
          _ = _ := by ring
      have : r * h ≤ 1 / 100 := le_trans (by have := c.hhη; gcongr) c.hη
      linarith
    have g1 : ∑ j ∈ Ioc ((r - 1) * l) (d - K), Real.exp (-(0.075 * ℓ * j)) ≤ 14 / h := by
      calc _ ≤ ∑ j ∈ range (d + 1), Real.exp (-(0.075 * ℓ * j)) :=
            sum_le_sum_of_subset_of_nonneg (fun j hj => by rw [mem_Ioc] at hj; rw [mem_range]; omega) fun _ _ _ => (Real.exp_pos _).le
        _ ≤ 2 / (0.075 * ℓ) := sum_exp_le (by positivity) ℓ1 _
        _ = 40 / 3 * v r / h := by rw [hℓ]; field_simp; norm_num
        _ ≤ _ := by gcongr; linarith
    have g2 : weight n d m K / h ≤ 2 * Real.exp (2000 * r ^ 2) * below n d m K := by
      have k1 := c.below_ge hs
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at k1
      have k2 : HH h m ≤ 2 * h := by
        have : 1 / √(m : ℝ) ≤ h := by rw [div_le_iff₀ P0]; linarith
        unfold HH; linarith
      calc weight n d m K / h = 2 * (weight n d m K / (2 * h)) := by field_simp
        _ ≤ 2 * (weight n d m K / HH h m) := by gcongr
        _ ≤ 2 * (Real.exp (2000 * r ^ 2) * below n d m K) := by gcongr
        _ = _ := by ring
    have g3 : x ^ (1.06 : ℝ) = x ^ (0.06 : ℝ) * x := by
      nth_rw 3 [← Real.rpow_one x]
      rw [← Real.rpow_add' x0 (by norm_num)]; norm_num
    calc _ ≤ ∑ j ∈ Ioc ((r - 1) * l) (d - K), weight n d m K * C₄ r * x ^ (1.06 : ℝ) * Real.exp (-(0.075 * ℓ * j)) := sum_le_sum ptw
      _ = weight n d m K * C₄ r * x ^ (1.06 : ℝ) * ∑ j ∈ Ioc ((r - 1) * l) (d - K), Real.exp (-(0.075 * ℓ * j)) := by rw [mul_sum]
      _ ≤ weight n d m K * C₄ r * x ^ (1.06 : ℝ) * (14 / h) := by gcongr
      _ = 14 * C₄ r * x ^ (1.06 : ℝ) * (weight n d m K / h) := by ring
      _ ≤ 14 * C₄ r * x ^ (1.06 : ℝ) * (2 * Real.exp (2000 * r ^ 2) * below n d m K) := by gcongr
      _ = _ := by rw [Λx, g3]; unfold C₅; ring
  rw [upper_sum c.hKd, ← sum_Ioc_consecutive _ (Nat.mul_le_mul_left _ hsl') (by omega : (r - 1) * l ≤ d - K), ← hx]
  exact add_le_add near far

omit c in
/-- Lemma 28 (c), with `c₀ = 1/2` -/
theorem charge_c (hr : 3 ≤ r) : ∃ C η₀ : ℝ, 0 < C ∧ 0 < η₀ ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
    Cut r n t u d m K h η F → η ≤ η₀ → ∀ s : ℕ, s * HH h m ≤ 1 / 2 → upper m d K F ((r - 1) * s) ≤
      C * (√(acc m d F (K + ((r - 1) * s + 1))) + (lower m d K F s / below n d m K) ^ (0.06 : ℝ)) * lower m d K F s := by
  have E0 := E₁_pos (r := r)
  obtain ⟨η₀, h0, hη⟩ := exists_small r (24 * E₁ r) (by positivity)
  have C0 := C₅_pos (r := r)
  refine ⟨40001 * (4 * r ^ 3 * Real.exp (490000 * r)) + 4 * r ^ 3 * (E₁ r * E₁ r) + C₅ r, η₀, by positivity, h0, ?_⟩
  intro n t u d m K h η F c hle s hs
  obtain ⟨a1, a2, a3, a5⟩ := hη η c.η0 hle
  have Λ0 := lower_nonneg (F := F) (m := m) c.hKd s
  have B0 := c.below_pos a1
  have p0 : 0 ≤ √(acc m d F (K + ((r - 1) * s + 1))) := Real.sqrt_nonneg _
  have x0 : 0 ≤ (lower m d K F s / below n d m K) ^ (0.06 : ℝ) := by positivity
  set p := √(acc m d F (K + ((r - 1) * s + 1)))
  set x := (lower m d K F s / below n d m K) ^ (0.06 : ℝ)
  set Λ := lower m d K F s
  have n1 : 0 ≤ (40001 * (4 * r ^ 3 * Real.exp (490000 * r))) * (p * Λ) := by positivity
  have n2 : 0 ≤ (40001 * (4 * r ^ 3 * Real.exp (490000 * r))) * (x * Λ) := by positivity
  have n3 : 0 ≤ (4 * r ^ 3 * (E₁ r * E₁ r)) * (p * Λ) := by positivity
  have n4 : 0 ≤ (4 * r ^ 3 * (E₁ r * E₁ r)) * (x * Λ) := by positivity
  have n5 : 0 ≤ C₅ r * (p * Λ) := by positivity
  have n6 : 0 ≤ C₅ r * (x * Λ) := by positivity
  rcases le_total (h * √(m : ℝ)) 100 with hP | hP
  · refine (c.charge_small a1 a3 hP hs).trans ?_
    linarith only [n1, n2, n3, n4, n5, n6]
  · refine (c.charge_large a1 a2 a5 hP hs).trans ?_
    change 4 * r ^ 3 * (E₁ r * E₁ r) * p * Λ + C₅ r * x * Λ ≤ _
    linarith only [n1, n2, n3, n4, n5, n6]

/-- if nothing is missing at offset `0` and nothing is accepted above, `F` is the block -/
theorem eq_block (hU : upper m d K F 0 = 0) (hL : lower m d K F 0 = 0) : F = block n d m K := by
  classical
  have hC : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos (by have := c.hdm; omega)
  rw [upper_eq c.sized c.hdm c.hd0, div_eq_zero_iff, or_iff_left hC.ne', Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff] at hU
  rw [lower_eq c.sized c.hdm c.hd0, div_eq_zero_iff, or_iff_left hC.ne', Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff] at hL
  ext X
  simp only [block, ball, mem_filter, mem_univ, true_and]
  constructor
  · intro hX; have := hU hX; exact ⟨c.sized X hX, by omega⟩
  · rintro ⟨h1, h2⟩; by_contra hX; exact hL (mem_univ X) ⟨h1, by omega, hX⟩

omit c in
/-- Lemma 28 (d): `d₀` is bounded below unless `F` is the block -/
theorem charge_d (hr : 3 ≤ r) : ∃ δ η₀ : ℝ, 0 < δ ∧ 0 < η₀ ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
    Cut r n t u d m K h η F → η ≤ η₀ → F ≠ block n d m K → δ ≤ 1 - acc m d F K := by
  obtain ⟨C, η₁, C0, h1, H⟩ := charge_c hr
  have E0 := E₁_pos (r := r)
  obtain ⟨η₀, h0, hη⟩ := exists_small r (24 * E₁ r) (by positivity)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / (4 * C) := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; positivity
  -- smallness for the power
  obtain ⟨η₂, h2, h2'⟩ : ∃ η₂ : ℝ, 0 < η₂ ∧ η₂ ^ (0.06 : ℝ) ≤ y := by
    refine ⟨y ^ (1 / 0.06 : ℝ), by positivity, ?_⟩
    rw [← Real.rpow_mul y0.le]; norm_num
  refine ⟨y / (4 * r ^ 2 + 1), min η₁ (min η₀ η₂), by positivity, by positivity, ?_⟩
  intro n t u d m K h η F c hle hne
  obtain ⟨a1, a2, a3, a5⟩ := hη η c.η0 (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  by_contra hd; push Not at hd
  have B0 := c.below_pos a1
  have Λ0 := lower_nonneg (F := F) (m := m) c.hKd 0
  have e0 : 0 ≤ 1 - acc m d F K := by linarith [acc_le_one (m := m) (d := d) F K]
  have g := H c (hle.trans (min_le_left _ _)) 0 (by simp)
  have g1 := c.square (l := 0) (i := 1) le_rfl (by omega) (by
    have := c.m_big; have r3 := c.r3
    push_cast; rw [mul_zero, zero_add, le_div_iff₀ (by positivity)]; nlinarith)
  simp only [mul_zero, zero_add, Nat.sub_zero] at g g1
  have g2 : √(acc m d F (K + 1)) ≤ y := by
    have r0 : (0 : ℝ) < 4 * r ^ 2 + 1 := by positivity
    rw [lt_div_iff₀ r0] at hd
    rw [← Real.sqrt_sq y0.le]
    refine Real.sqrt_le_sqrt (g1.trans ?_)
    calc 16 * (r : ℝ) ^ 4 * (1 - acc m d F K) ^ 2 = (4 * r ^ 2 * (1 - acc m d F K)) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  have g3 : (lower m d K F 0 / below n d m K) ^ (0.06 : ℝ) ≤ y := by
    refine le_trans ?_ h2'
    gcongr
    rw [div_le_iff₀ B0]
    exact c.close_lower.trans (by gcongr; exact hle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have g4 := c.charge 0
  rw [mul_zero] at g4
  have g5 : upper m d K F 0 ≤ 1 / 2 * lower m d K F 0 := by
    refine g.trans (mul_le_mul_of_nonneg_right ?_ Λ0)
    calc _ ≤ C * (y + y) := by gcongr
      _ = _ := by rw [hy]; field_simp; norm_num
  exact hne (c.eq_block (by linarith) (by linarith))

end Cut
end Last
