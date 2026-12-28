module

public import FixedProof.Last.TailsB

@[expose] public section

/-! Lemma 29, statement, and its polynomial form. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

theorem tl_mono_c {c c' x : ℝ} (h : c ≤ c') (hx : 0 ≤ x) : tl r c' x ≤ tl r c x := by
  unfold tl; gcongr

/-- the constants of Lemma 29 on `y ≤ 1 / H` -/
noncomputable def c₂ (r : ℕ) : ℝ := Cut.c₁ * (1 / (4 * r)) ^ η₁ r
noncomputable def C₂ (r : ℕ) : ℝ := 4 * r ^ 2 * (E₀ r + 1) / tl r (c₂ r) (4 * r ^ 2)

theorem c₂_pos (hr : 3 ≤ r) : 0 < c₂ r := by
  have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have := Cut.c₁_pos
  unfold c₂; positivity

theorem c₂_le (hr : 3 ≤ r) : c₂ r ≤ Cut.c₁ := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  unfold c₂
  refine mul_le_of_le_one_right Cut.c₁_pos.le (Real.rpow_le_one (by positivity) ?_ (η₁_pos hr).le)
  rw [div_le_one (by positivity)]; linarith

namespace Cut

/-- Lemma 29 for `y ≤ 1 / H` -/
theorem tail_one (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ κ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → 0 < κ → κ ≤ 1 → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ →
      1000000 * r * η ≤ 1 ∧
      1 ≤ transition r m d K F δ₀ ∧ acc m d F (K + ((r - 1) * transition r m d K F δ₀ + 1)) ≤ δ₀ ∧
      transition r m d K F δ₀ * HH h m ≤ κ ∧
      (∀ s, 1 ≤ s → s < transition r m d K F δ₀ → δ₀ < acc m d F (K + ((r - 1) * s + 1))) ∧
      ∀ y : ℕ, transition r m d K F δ₀ ≤ y → y * HH h m ≤ 1 →
        upper m d K F y ≤ C₂ r * y * weight n d m K * tl r (c₂ r) (y / transition r m d K F δ₀) ∧
        acc m d F (K + y) ≤ C₂ r * tl r (c₂ r) (y / transition r m d K F δ₀) ∧
        1 - acc m d F (K - y) ≤ C₂ r * tl r (c₂ r) (y / transition r m d K F δ₀) := by
  obtain ⟨δ₁, h1, H⟩ := tail_core hr
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have E := E₀_pos (r := r); have E1 := E₀_one (r := r)
  refine ⟨δ₁, h1, fun δ₀ κ δ0 hδ κ0 κ1 => ?_⟩
  obtain ⟨η₀, h0, G⟩ := H δ₀ (min κ (1 / (4 * r ^ 2))) δ0 hδ (by positivity) ((min_le_left _ _).trans κ1)
  refine ⟨η₀, h0, fun {n t u d m K h η F} c hle => ?_⟩
  obtain ⟨a1, t1, t2, t3, t4, core⟩ := G c hle
  refine ⟨a1, t1, t2, t3.trans (min_le_left _ _), t4, fun y hSy hyH => ?_⟩
  set S := transition r m d K F δ₀
  have w0 := c.W0; have H0 := c.HH0
  have S0 : (0 : ℝ) < S := by exact_mod_cast t1
  have y0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  obtain ⟨b, hb⟩ : ∃ b, b = r - 1 := ⟨_, rfl⟩
  have b2 : 2 ≤ b := by omega
  have br : b ≤ r := by omega
  have br' : (b : ℝ) ≤ r := by exact_mod_cast br
  have cp := c₂_pos hr
  have T0 := tl_pos (r := r) (c₂ r) (4 * r ^ 2)
  have C1 : 4 * r ^ 2 * (E₀ r + 1) ≤ C₂ r := by
    unfold C₂; rw [le_div_iff₀ T0]
    refine mul_le_of_le_one_right (by positivity) ?_
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have C9 : 1 ≤ C₂ r := le_trans (by nlinarith) C1
  have C0 : 0 < C₂ r := by linarith
  rw [← hb] at core
  by_cases hbig : 4 * r ^ 2 * S ≤ y
  · -- far from `S`
    have big' : ∀ s : ℕ, s ≤ y → b * S ≤ s → (y : ℝ) / (4 * r) ≤ s →
        upper m d K F s ≤ s * weight n d m K * tl r (c₂ r) (y / S) := fun s h1 h2 h3 => by
      refine (core s h2 (le_trans (by gcongr) hyH)).trans ?_
      gcongr
      unfold c₂; rw [← tl_scale (by positivity) (by positivity)]
      refine tl_anti hr c₁_pos.le (by positivity) ?_
      rw [← mul_div_assoc]; gcongr
      calc 1 / (4 * r) * (y : ℝ) = y / (4 * r) := by ring
        _ ≤ s := h3
    have T := tl_pos (r := r) (c₂ r) (y / S)
    have e1 : b * S ≤ y := by
      refine le_trans ?_ hbig; gcongr; nlinarith
    -- the point `s = y / (2 b)`
    obtain ⟨s, hs⟩ : ∃ s, s = y / (2 * b) := ⟨_, rfl⟩
    have s1 : s * (2 * b) ≤ y := hs ▸ Nat.div_mul_le_self _ _
    have s2 : b * S ≤ s := by
      rw [hs, Nat.le_div_iff_mul_le (by omega)]
      refine le_trans ?_ hbig
      calc b * S * (2 * b) = 2 * b ^ 2 * S := by ring
        _ ≤ 4 * r ^ 2 * S := by gcongr; norm_num
    have s3 : (y : ℝ) / (4 * r) ≤ s := by
      have h4 : y < (s + 1) * (2 * b) := by rw [hs]; have := Nat.lt_div_mul_add (a := y) (b := 2 * b) (by omega); rw [add_mul, one_mul]; exact this
      have h5 : y ≤ s * (4 * b) := by
        have : 1 ≤ s := le_trans (Nat.mul_pos (by omega) t1) s2
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      calc (y : ℝ) ≤ s * (4 * b) := by exact_mod_cast h5
        _ ≤ _ := by gcongr
    have s4 : 2 * (b * s) ≤ y := by linarith [mul_comm s (2 * b), mul_assoc 2 b s]
    have sb : s ≤ b * s := Nat.le_mul_of_pos_left _ (by omega)
    have s5 : (s : ℝ) ≤ y - (b * s : ℕ) := by
      have : (2 : ℝ) * (b * s : ℕ) ≤ y := by exact_mod_cast s4
      have : (s : ℝ) ≤ (b * s : ℕ) := by exact_mod_cast sb
      linarith
    have s6 : (s : ℝ) ≤ y - s := by
      have : (s : ℝ) ≤ (b * s : ℕ) := by exact_mod_cast sb
      linarith
    have s0 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) s3
    have Us := big' s (by omega) s2 s3
    have fin : ∀ x : ℝ, 0 ≤ x → s * (weight n d m K * x) ≤ E₀ r * upper m d K F s → x ≤ C₂ r * tl r (c₂ r) (y / S) := fun x hx h => by
      have h' : s * weight n d m K * x ≤ s * weight n d m K * (E₀ r * tl r (c₂ r) (y / S)) := by
        calc _ = s * (weight n d m K * x) := by ring
          _ ≤ E₀ r * (s * weight n d m K * tl r (c₂ r) (y / S)) := h.trans (by gcongr)
          _ = _ := by ring
      refine (le_of_mul_le_mul_left h' (by positivity)).trans ?_
      gcongr; refine le_trans ?_ C1
      calc E₀ r ≤ 1 * (E₀ r + 1) := by linarith
        _ ≤ 4 * r ^ 2 * (E₀ r + 1) := by gcongr; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · refine (big' y le_rfl e1 (div_le_self y0.le (by linarith))).trans ?_
      gcongr; exact le_mul_of_one_le_left y0.le C9
    · refine fin _ (acc_nonneg _ _) (le_trans ?_ (c.upper_pj a1 (by omega : s ≤ y) hyH))
      exact mul_le_mul_of_nonneg_right s6 (mul_nonneg w0.le (acc_nonneg _ _))
    · have e0 : 0 ≤ 1 - acc m d F (K - y) := by linarith [acc_le_one (m := m) (d := d) F (K - y)]
      have g := c.lower_dl' (F := F) a1 (by omega : b * s ≤ y) hyH
      have g2 := c.charge s
      rw [← hb] at g2
      refine fin _ e0 (le_trans (mul_le_mul_of_nonneg_right s5 (mul_nonneg w0.le e0)) (g.trans (by gcongr)))
  · push Not at hbig
    have hy' : (y : ℝ) ≤ 4 * r ^ 2 * S := by exact_mod_cast hbig.le
    have T1 : 1 ≤ C₂ r * tl r (c₂ r) (y / S) / (4 * r ^ 2 * (E₀ r + 1)) := by
      have h1 : tl r (c₂ r) (4 * r ^ 2) ≤ tl r (c₂ r) (y / S) := tl_anti hr cp.le (by positivity) (by rw [div_le_iff₀ S0]; exact hy')
      unfold C₂; rw [le_div_iff₀ (by positivity), one_mul, div_mul_eq_mul_div, le_div_iff₀ T0]
      gcongr
    rw [le_div_iff₀ (by positivity), one_mul] at T1
    have T2 : 1 ≤ C₂ r * tl r (c₂ r) (y / S) := le_trans (by nlinarith) T1
    refine ⟨?_, (acc_le_one _ _).trans T2, by linarith [acc_nonneg (m := m) (d := d) F (K - y)]⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4 * r ^ 2 * S := ⟨_, rfl⟩
    have QH : (Q : ℝ) * HH h m ≤ 1 := by
      calc (Q : ℝ) * HH h m = 4 * r ^ 2 * (S * HH h m) := by rw [hQ]; push_cast; ring
        _ ≤ 4 * r ^ 2 * (1 / (4 * r ^ 2)) := by gcongr; exact t3.trans (min_le_right _ _)
        _ = 1 := by field_simp
    have UQ := core Q (by rw [hQ]; gcongr; nlinarith) QH
    have UQ' : upper m d K F Q ≤ Q * weight n d m K :=
      UQ.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := c₁_pos; positivity))))
    have Qd := (c.log_near le_rfl (c.near_hη a1) QH).2.1
    have mid : ∑ j ∈ Ioc y Q, up m d K F j ≤ Q * (E₀ r * weight n d m K) := by
      calc _ ≤ (Ioc y Q).card • (E₀ r * weight n d m K) := sum_le_card_nsmul _ _ _ fun j hj => by
            rw [mem_Ioc] at hj
            have h1 := (c.near_one a1 (j := j) (le_trans (by gcongr; exact hj.2) QH) (.inl rfl)).2
            exact (mul_le_of_le_one_right (weight_nonneg _ _ _ _) (acc_le_one _ _)).trans h1
        _ ≤ _ := by rw [nsmul_eq_mul, Nat.card_Ioc]; gcongr; omega
    have split : upper m d K F y = ∑ j ∈ Ioc y Q, up m d K F j + upper m d K F Q := by
      rw [upper_sum c.hKd, upper_sum c.hKd, sum_Ioc_consecutive _ (by omega) (by omega)]
    have Qy : (Q : ℝ) ≤ 4 * r ^ 2 * y := by rw [hQ]; push_cast; gcongr
    calc _ ≤ Q * (weight n d m K * (E₀ r + 1)) := by linarith
      _ ≤ 4 * r ^ 2 * y * (weight n d m K * (E₀ r + 1)) := by gcongr
      _ = y * weight n d m K * (4 * r ^ 2 * (E₀ r + 1)) := by ring
      _ ≤ y * weight n d m K * (C₂ r * tl r (c₂ r) (y / S)) := by gcongr
      _ = _ := by ring

/-- Lemma 29 (tails), for `y ≤ A / H` with any constant `A` -/
theorem tails (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ A κ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → 1 ≤ A → 0 < κ → κ ≤ 1 → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ →
      1000000 * r * η ≤ 1 ∧
      1 ≤ transition r m d K F δ₀ ∧ acc m d F (K + ((r - 1) * transition r m d K F δ₀ + 1)) ≤ δ₀ ∧
      transition r m d K F δ₀ * HH h m ≤ κ ∧
      (∀ s, 1 ≤ s → s < transition r m d K F δ₀ → δ₀ < acc m d F (K + ((r - 1) * s + 1))) ∧
      ∀ y : ℕ, transition r m d K F δ₀ ≤ y → y * HH h m ≤ A →
        upper m d K F y ≤ C₂ r * y * weight n d m K * tl r (c₂ r * (1 / (2 * A)) ^ η₁ r) (y / transition r m d K F δ₀) ∧
        acc m d F (K + y) ≤ C₂ r * tl r (c₂ r * (1 / (2 * A)) ^ η₁ r) (y / transition r m d K F δ₀) ∧
        1 - acc m d F (K - y) ≤ C₂ r * tl r (c₂ r * (1 / (2 * A)) ^ η₁ r) (y / transition r m d K F δ₀) := by
  obtain ⟨δ₁, h1, H⟩ := tail_one hr
  refine ⟨δ₁, h1, fun δ₀ A κ δ0 hδ hA κ0 κ1 => ?_⟩
  obtain ⟨η₀, h0, G⟩ := H δ₀ κ δ0 hδ κ0 κ1
  refine ⟨min η₀ (1 / 2), by positivity, fun {n t u d m K h η F} c hle => ?_⟩
  obtain ⟨a1, t1, t2, t3, t4, base⟩ := G c (hle.trans (min_le_left _ _))
  refine ⟨a1, t1, t2, t3, t4, fun y hSy hyH => ?_⟩
  set S := transition r m d K F δ₀
  have w0 := c.W0; have H0 := c.HH0; have cp := c₂_pos hr
  have S0 : (0 : ℝ) < S := by exact_mod_cast t1
  have E := E₀_pos (r := r)
  have C0 : 0 < C₂ r := by
    have := tl_pos (r := r) (c₂ r) (4 * r ^ 2); have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    unfold C₂; positivity
  have key : ∃ y₀ : ℕ, S ≤ y₀ ∧ y₀ ≤ y ∧ (y₀ : ℝ) * HH h m ≤ 1 ∧ (y : ℝ) ≤ 2 * A * y₀ := by
    by_cases hy1 : (y : ℝ) * HH h m ≤ 1
    · exact ⟨y, hSy, le_rfl, hy1, le_mul_of_one_le_left (by positivity) (by linarith)⟩
    push Not at hy1
    have e1 : 1 ≤ 1 / HH h m := by
      rw [le_div_iff₀ H0]; have := c.HH_le; have := c.η1; linarith
    have f1 : ((⌊1 / HH h m⌋₊ : ℕ) : ℝ) ≤ 1 / HH h m := Nat.floor_le (by positivity)
    have f2 : 1 / HH h m < ⌊1 / HH h m⌋₊ + 1 := Nat.lt_floor_add_one _
    have f3 : (1 : ℝ) ≤ ⌊1 / HH h m⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).mpr e1
    refine ⟨⌊1 / HH h m⌋₊, ?_, ?_, ?_, ?_⟩
    · refine Nat.le_floor ?_
      rw [le_div_iff₀ H0]; linarith
    · have : ((⌊1 / HH h m⌋₊ : ℕ) : ℝ) ≤ y := f1.trans (by rw [div_le_iff₀ H0]; exact hy1.le)
      exact_mod_cast this
    · rwa [le_div_iff₀ H0] at f1
    · calc (y : ℝ) ≤ A * (1 / HH h m) := by rw [mul_one_div, le_div_iff₀ H0]; exact hyH
        _ ≤ A * (2 * ⌊1 / HH h m⌋₊) := by gcongr; linarith
        _ = _ := by ring
  obtain ⟨y₀, k1, k2, k3, k4⟩ := key
  obtain ⟨b1, b2, b3⟩ := base y₀ k1 k3
  have T : tl r (c₂ r) (y₀ / S) ≤ tl r (c₂ r * (1 / (2 * A)) ^ η₁ r) (y / S) := by
    rw [← tl_scale (by positivity) (by positivity)]
    refine tl_anti hr cp.le (by positivity) ?_
    rw [← mul_div_assoc]; gcongr
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  have T0 := tl_pos (r := r) (c₂ r) (y₀ / S)
  refine ⟨?_, ?_, ?_⟩
  · refine (upper_anti c.hKd k2).trans (b1.trans ?_); gcongr
  · refine (c.acc_anti (by omega)).trans (b2.trans ?_); gcongr
  · have := c.acc_anti (by omega : K - y ≤ K - y₀)
    refine le_trans (by linarith) (b3.trans ?_); gcongr

end Cut

/-- the tail function decays faster than every power -/
theorem tl_poly (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c) (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → tl r c x * (1 + x) ^ N ≤ C := by
  have hη := η₁_pos hr
  obtain ⟨M, hM⟩ : ∃ M : ℕ, N ≤ M * η₁ r := by
    obtain ⟨M, hM⟩ := exists_nat_ge (N / η₁ r)
    exact ⟨M, by rwa [div_le_iff₀ hη] at hM⟩
  refine ⟨2 ^ N * (1 + M.factorial / c ^ M), by positivity, fun x hx => ?_⟩
  have hM0 : 0 ≤ (M.factorial : ℝ) / c ^ M := by positivity
  rcases le_total x 1 with h1 | h1
  · have e1 : tl r c x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have e2 : (1 + x) ^ N ≤ 2 ^ N := by gcongr; linarith
    calc tl r c x * (1 + x) ^ N ≤ 1 * 2 ^ N := mul_le_mul e1 e2 (by positivity) zero_le_one
      _ = 2 ^ N * (1 + 0) := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨z, hz⟩ : ∃ z, z = c * x ^ η₁ r := ⟨_, rfl⟩
    have z0 : 0 ≤ z := by rw [hz]; positivity
    have e1 := Real.pow_div_factorial_le_exp z z0 M
    rw [div_le_iff₀ (by positivity)] at e1
    have e2 : x ^ N ≤ z ^ M / c ^ M := by
      rw [← div_pow, hz, mul_div_cancel_left₀ _ hc.ne', ← Real.rpow_natCast x N, ← Real.rpow_mul_natCast hx]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    unfold tl; rw [← hz, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    calc (1 + x) ^ N ≤ (2 * x) ^ N := by gcongr; linarith
      _ = 2 ^ N * x ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (Real.exp z * M.factorial / c ^ M) := by gcongr; exact e2.trans (by gcongr)
      _ = Real.exp z * (2 ^ N * (0 + M.factorial / c ^ M)) := by ring
      _ ≤ _ := by gcongr; norm_num

end Last
