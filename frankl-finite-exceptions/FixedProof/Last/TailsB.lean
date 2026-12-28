module

public import FixedProof.Last.Tails

@[expose] public section

/-! Lemma 29 (tails). -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- `η₁ = log 1.06 / log b²`, `b = r - 1` -/
noncomputable def η₁ (r : ℕ) : ℝ := Real.log 1.06 / Real.log (((r - 1 : ℕ) : ℝ) ^ 2)

theorem log_b (hr : 3 ≤ r) : 0 < Real.log ((r - 1 : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < r - 1))

theorem η₁_pos (hr : 3 ≤ r) : 0 < η₁ r := by
  unfold η₁; rw [Real.log_pow]
  have := log_b hr
  have : 0 < Real.log 1.06 := Real.log_pos (by norm_num)
  positivity

/-- `(b^(2 i + 3))^η₁ = 1.06^i 1.06^(3/2)` -/
theorem pow_η₁ (hr : 3 ≤ r) (i : ℕ) :
    (((r - 1 : ℕ) : ℝ) ^ (2 * i + 3)) ^ η₁ r = (1.06 : ℝ) ^ i * (1.06 : ℝ) ^ (3 / 2 : ℝ) := by
  have hb : (0 : ℝ) < (r - 1 : ℕ) := by exact_mod_cast (by omega : 0 < r - 1)
  have h1 := log_b hr
  rw [← Real.rpow_natCast (1.06 : ℝ) i, ← Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos (by norm_num)]
  unfold η₁
  rw [Real.log_pow, Real.log_pow]
  congr 1; push_cast; field_simp

/-- the shape of the tail bounds -/
noncomputable def tl (r : ℕ) (c x : ℝ) : ℝ := Real.exp (-(c * x ^ η₁ r))
theorem tl_pos (c x : ℝ) : 0 < tl r c x := Real.exp_pos _
theorem tl_anti (hr : 3 ≤ r) {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) : tl r c y ≤ tl r c x := by
  unfold tl; have := η₁_pos hr; gcongr
theorem tl_scale {c a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : tl r c (a * x) = tl r (c * a ^ η₁ r) x := by
  unfold tl; rw [Real.mul_rpow ha hx]; ring_nf

namespace Cut

/-- the start of the recursion -/
theorem start_A (c : Cut r n t u d m K h η F) {C δ₀ : ℝ} (hC : 0 < C) (hs : 1000000 * r * η ≤ 1)
    (H : ∀ s : ℕ, s * HH h m ≤ 1 / 2 → upper m d K F ((r - 1) * s) ≤
      C * (√(acc m d F (K + ((r - 1) * s + 1))) + (lower m d K F s / below n d m K) ^ (0.06 : ℝ)) * lower m d K F s)
    {S : ℕ} (hS1 : 1 ≤ S) (hS : acc m d F (K + ((r - 1) * S + 1)) ≤ δ₀) (hSH : S * HH h m ≤ 1 / r ^ 3)
    (hδ : √δ₀ ≤ 1 / (4 * C)) (hη : η ^ (0.06 : ℝ) ≤ 1 / (4 * C)) :
    upper m d K F ((r - 1) * S) / (((r - 1) * S : ℕ) * weight n d m K) ≤ 2 * r ^ 2 * E₀ r * δ₀ := by
  have hr := c.hr; have r3 := c.r3; have H0 := c.HH0; have w0 := c.W0; have E := E₀_pos (r := r); have η0 := c.η0
  have B0 := c.below_pos hs
  obtain ⟨b, hb⟩ : ∃ b, b = r - 1 := ⟨_, rfl⟩
  have b2 : 2 ≤ b := by omega
  have br : (b : ℝ) ≤ r := by exact_mod_cast (by omega : b ≤ r)
  rw [← hb] at hS H ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = b * (b * (b * S)) := ⟨_, rfl⟩
  have qH : (q : ℝ) * HH h m ≤ 1 := by
    calc (q : ℝ) * HH h m = (b : ℝ) ^ 3 * (S * HH h m) := by rw [hq]; push_cast; ring
      _ ≤ (r : ℝ) ^ 3 * (1 / r ^ 3) := by gcongr
      _ = 1 := by field_simp
  have q1 : 2 * (b * (b * S)) ≤ q := hq ▸ Nat.mul_le_mul_right _ b2
  have q2 : 2 * (b * S) ≤ b * (b * S) := Nat.mul_le_mul_right _ b2
  have g := H (b * (b * S)) (by
    have : (2 : ℝ) * ((b * (b * S) : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast q1
    nlinarith)
  rw [← hq] at g
  have g1 := c.charge (b * S)
  rw [← hb] at g1
  have δ0 : 0 ≤ δ₀ := (acc_nonneg _ _).trans hS
  have L0 := lower_nonneg (F := F) (m := m) c.hKd (b * (b * S))
  have e1 : √(acc m d F (K + (q + 1))) ≤ 1 / (4 * C) :=
    (Real.sqrt_le_sqrt ((c.acc_anti (by omega)).trans hS)).trans hδ
  have e2 : (lower m d K F (b * (b * S)) / below n d m K) ^ (0.06 : ℝ) ≤ 1 / (4 * C) := by
    refine le_trans (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) hη
    rw [div_le_iff₀ B0]
    exact g1.trans ((upper_anti c.hKd (Nat.zero_le _)).trans c.close_upper)
  have half : upper m d K F q ≤ 1 / 2 * upper m d K F (b * S) := by
    calc _ ≤ _ := g
      _ ≤ C * (1 / (4 * C) + 1 / (4 * C)) * upper m d K F (b * S) := by gcongr
      _ = _ := by field_simp; ring
  have qd := (c.log_near le_rfl (c.near_hη hs) qH).2.1
  have split : upper m d K F (b * S) = ∑ j ∈ Ioc (b * S) q, up m d K F j + upper m d K F q := by
    rw [upper_sum c.hKd, upper_sum c.hKd, sum_Ioc_consecutive _ (by omega) (by omega)]
  have mid : ∑ j ∈ Ioc (b * S) q, up m d K F j ≤ q * (E₀ r * weight n d m K * δ₀) := by
    calc _ ≤ (Ioc (b * S) q).card • (E₀ r * weight n d m K * δ₀) := sum_le_card_nsmul _ _ _ fun j hj => by
          rw [mem_Ioc] at hj
          have h1 := (c.near_one hs (j := j) (le_trans (by gcongr; exact hj.2) qH) (.inl rfl)).2
          have h2 : acc m d F (K + j) ≤ δ₀ := (c.acc_anti (by omega)).trans hS
          exact mul_le_mul h1 h2 (acc_nonneg _ _) (by positivity)
      _ ≤ _ := by
          rw [nsmul_eq_mul, Nat.card_Ioc]; gcongr; omega
  have bS : (0 : ℝ) < ((b * S : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) hS1
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 2 * (q * (E₀ r * weight n d m K * δ₀)) := by linarith
    _ = 2 * (b : ℝ) ^ 2 * E₀ r * δ₀ * ((b * S : ℕ) * weight n d m K) := by rw [hq]; push_cast; ring
    _ ≤ _ := by gcongr

/-- constant in the exponent -/
noncomputable def c₁ : ℝ := (1.06 : ℝ) ^ (-(3 / 2) : ℝ)
theorem c₁_pos : 0 < c₁ := by unfold c₁; positivity

/-- the bound for `U(y)`, `b S ≤ y ≤ 1 / H` -/
theorem tail_core (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ κ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → 0 < κ → κ ≤ 1 → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ →
      1000000 * r * η ≤ 1 ∧
      1 ≤ transition r m d K F δ₀ ∧ acc m d F (K + ((r - 1) * transition r m d K F δ₀ + 1)) ≤ δ₀ ∧
      transition r m d K F δ₀ * HH h m ≤ κ ∧
      (∀ s, 1 ≤ s → s < transition r m d K F δ₀ → δ₀ < acc m d F (K + ((r - 1) * s + 1))) ∧
      ∀ y : ℕ, (r - 1) * transition r m d K F δ₀ ≤ y → y * HH h m ≤ 1 →
        upper m d K F y ≤ y * weight n d m K * tl r c₁ (y / transition r m d K F δ₀) := by
  obtain ⟨C, η₁', C0, h1, H⟩ := charge_c hr
  have E := E₀_pos (r := r)
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨D, hD⟩ : ∃ D, D = (2 * C * E₀ r + 1) ^ (1 / 0.06 : ℝ) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  refine ⟨min ((1 / (4 * C)) ^ 2) (Real.exp (-1) / (D * (2 * r ^ 2 * E₀ r))), by positivity, fun δ₀ κ δ0 hδ κ0 κ1 => ?_⟩
  obtain ⟨η₂, h2, T⟩ := trans_spec hr δ0 (κ := min κ (1 / r ^ 3)) (by positivity) ((min_le_left _ _).trans κ1)
  obtain ⟨η₃, h3, G⟩ := exists_small r 1 one_pos
  have hy : (0 : ℝ) < 1 / (4 * C) := by positivity
  refine ⟨min (min η₁' η₂) (min η₃ ((1 / (4 * C)) ^ (1 / 0.06 : ℝ))), by positivity, ?_⟩
  intro n t u d m K h η F c hle
  have e1 : η ≤ η₁' := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : η ≤ η₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : η ≤ η₃ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : η ≤ (1 / (4 * C)) ^ (1 / 0.06 : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨a1, -, -, -⟩ := G η c.η0 e3
  obtain ⟨t1, t2, t3, t4⟩ := T c e2
  refine ⟨a1, t1, t2, t3.trans (min_le_left _ _), t4, fun y hy1 hy2 => ?_⟩
  set S := transition r m d K F δ₀
  have w0 := c.W0; have H0 := c.HH0
  have g0 := c.start_A C0 a1 (H c e1) t1 t2 (t3.trans (min_le_right _ _))
    (by rw [← Real.sqrt_sq hy.le]; exact Real.sqrt_le_sqrt (hδ.trans (min_le_left _ _)))
    (by refine (Real.rpow_le_rpow c.η0.le e4 (by norm_num)).trans (le_of_eq ?_)
        rw [← Real.rpow_mul hy.le]; norm_num)
  obtain ⟨b, hb⟩ : ∃ b, b = r - 1 := ⟨_, rfl⟩
  have b2 : 2 ≤ b := by omega
  rw [← hb] at g0 hy1
  let s : ℕ → ℕ := fun i => (b ^ 2) ^ i * (b * S)
  have s0 : s 0 = b * S := by simp [s]
  have ss : ∀ i, s (i + 1) = b * (b * s i) := fun i => by simp only [s, pow_succ]; ring
  have sp : ∀ i, 1 ≤ s i := fun i => Nat.mul_pos (by positivity) (Nat.mul_pos (by omega) t1)
  have smono : Monotone s := monotone_nat_of_le_succ fun i => by
    rw [ss]; exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  -- the largest `i` with `s i ≤ y`
  have bS : 0 < b * S := Nat.mul_pos (by omega) t1
  have hq : y / (b * S) ≠ 0 := (Nat.div_pos hy1 bS).ne'
  obtain ⟨I, hI⟩ : ∃ I, I = Nat.log (b ^ 2) (y / (b * S)) := ⟨_, rfl⟩
  have bb : 1 < b ^ 2 := by nlinarith
  have sI : s I ≤ y := by
    have := Nat.pow_log_le_self (b ^ 2) hq
    rw [← hI] at this
    calc s I ≤ y / (b * S) * (b * S) := Nat.mul_le_mul_right _ this
      _ ≤ y := Nat.div_mul_le_self _ _
  have yI : y < s (I + 1) := by
    have := Nat.lt_pow_succ_log_self bb (y / (b * S))
    rw [← hI] at this
    exact (Nat.div_lt_iff_lt_mul bS).mp this
  let a : ℕ → ℝ := fun i => upper m d K F (s i) / (s i * weight n d m K)
  have a0 : ∀ i, 0 ≤ a i := fun i => div_nonneg (upper_nonneg c.hKd _) (by positivity)
  have it := iterate_decay (C := 2 * C * E₀ r + 1) (le_add_of_nonneg_left (by positivity)) (a := a) (I := I) a0 (by
      rw [← hD]
      have : a 0 ≤ 2 * r ^ 2 * E₀ r * δ₀ := by simp only [a, s0]; exact g0
      calc D * a 0 ≤ D * (2 * r ^ 2 * E₀ r * (Real.exp (-1) / (D * (2 * r ^ 2 * E₀ r)))) := by
            refine mul_le_mul_of_nonneg_left (this.trans ?_) D0.le
            exact mul_le_mul_of_nonneg_left (hδ.trans (min_le_right _ _)) (by positivity)
        _ = _ := by field_simp) (fun i hi ha => by
      have := c.step C0 a1 (H c e1) (sp i) (by
        rw [← hb, ← ss]
        exact le_trans (by gcongr; exact (smono (by omega : i + 1 ≤ I)).trans sI) hy2) ha
      rw [← hb, ← ss] at this
      refine this.trans ?_
      have : 0 ≤ a i ^ (1.06 : ℝ) := by have := a0 i; positivity
      change _ ≤ (2 * C * E₀ r + 1) * a i ^ (1.06 : ℝ)
      linarith) I le_rfl
  have sI0 : (0 : ℝ) < s I := by exact_mod_cast sp I
  have S0 : (0 : ℝ) < S := by exact_mod_cast t1
  calc upper m d K F y ≤ upper m d K F (s I) := upper_anti c.hKd sI
    _ = s I * weight n d m K * a I := by simp only [a]; field_simp
    _ ≤ y * weight n d m K * Real.exp (-(1.06 : ℝ) ^ I) := by gcongr; exact a0 I
    _ ≤ _ := by
      unfold tl
      gcongr
      have k1 : (y : ℝ) / S ≤ ((r - 1 : ℕ) : ℝ) ^ (2 * I + 3) := by
        rw [div_le_iff₀ S0, ← hb]
        have : y ≤ b ^ (2 * I + 3) * S := yI.le.trans (le_of_eq (by simp only [s]; ring))
        exact_mod_cast this
      have k2 := Real.rpow_le_rpow (by positivity) k1 (η₁_pos hr).le
      rw [pow_η₁ hr] at k2
      calc c₁ * ((y : ℝ) / S) ^ η₁ r ≤ c₁ * ((1.06 : ℝ) ^ I * (1.06 : ℝ) ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left k2 c₁_pos.le
        _ = (1.06 : ℝ) ^ I * ((1.06 : ℝ) ^ (-(3 / 2) : ℝ) * (1.06 : ℝ) ^ (3 / 2 : ℝ)) := by unfold c₁; ring
        _ = _ := by rw [← Real.rpow_add (by norm_num)]; norm_num

end Cut
end Last
