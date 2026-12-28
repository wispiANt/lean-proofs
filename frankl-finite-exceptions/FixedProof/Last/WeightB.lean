module

public import FixedProof.Last.Weight

@[expose] public section

/-! Consequences of (8.1): the weights near the central rank, their decay, the sum below it. -/
open Finset

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- `H = h + 1 / √m` -/
noncomputable def HH (h : ℝ) (m : ℕ) : ℝ := h + 1 / √m

/-- the ratios of consecutive weights decrease -/
theorem weight_logconcave (hd : d + m ≤ n) {a a' : ℕ} (ha : a ≤ a') :
    weight n d m (a' + 1) * weight n d m a ≤ weight n d m a' * weight n d m (a + 1) := by
  by_cases h1 : a' < m ∧ a' < d
  · obtain ⟨h1, h2⟩ := h1
    have e1 := weight_succ hd h1 h2
    have e2 := weight_succ hd (lt_of_le_of_lt ha h1) (lt_of_le_of_lt ha h2)
    have ha' : (a : ℝ) ≤ a' := by exact_mod_cast ha
    have m1 : (a' : ℝ) < m := by exact_mod_cast h1
    have m2 : (a' : ℝ) < d := by exact_mod_cast h2
    have m3 : (d : ℝ) + m ≤ n := by exact_mod_cast hd
    have a0 : (0 : ℝ) ≤ a := by positivity
    have w1 := weight_nonneg n d m a
    have w2 := weight_nonneg n d m a'
    have p1 : (0 : ℝ) < (a + 1) * ((n : ℝ) - m - d + a + 1) := mul_pos (by linarith) (by linarith)
    have p2 : (0 : ℝ) < (a' + 1) * ((n : ℝ) - m - d + a' + 1) := mul_pos (by linarith) (by linarith)
    have e1' : weight n d m (a' + 1) = weight n d m a' * ((m - a') * (d - a')) / ((a' + 1) * ((n : ℝ) - m - d + a' + 1)) := by
      rw [eq_div_iff p2.ne']; exact e1
    have e2' : weight n d m (a + 1) = weight n d m a * ((m - a) * (d - a)) / ((a + 1) * ((n : ℝ) - m - d + a + 1)) := by
      rw [eq_div_iff p1.ne']; exact e2
    rw [e1', e2']
    have : ((m : ℝ) - a') * (d - a') / ((a' + 1) * ((n : ℝ) - m - d + a' + 1)) ≤
        (m - a) * (d - a) / ((a + 1) * ((n : ℝ) - m - d + a + 1)) := by
      have : (0 : ℝ) ≤ (m - a') := by linarith
      have : (0 : ℝ) ≤ (n : ℝ) - m - d + a + 1 := by linarith
      have : (0 : ℝ) ≤ (m - a) * (d - a) := mul_nonneg (by linarith) (by linarith)
      gcongr
      linarith
    calc _ = weight n d m a' * weight n d m a * (((m : ℝ) - a') * (d - a') / ((a' + 1) * ((n : ℝ) - m - d + a' + 1))) := by ring
      _ ≤ weight n d m a' * weight n d m a * ((m - a) * (d - a) / ((a + 1) * ((n : ℝ) - m - d + a + 1))) := by gcongr
      _ = _ := by ring
  · rw [weight_zero (a := a' + 1) (by omega), zero_mul]
    exact mul_nonneg (weight_nonneg _ _ _ _) (weight_nonneg _ _ _ _)

/-- geometric decay upwards -/
theorem weight_geom_up (hd : d + m ≤ n) {a : ℕ} {ϱ : ℝ} (hw : 0 < weight n d m a)
    (h1 : weight n d m (a + 1) ≤ ϱ * weight n d m a) (i : ℕ) : weight n d m (a + i) ≤ ϱ ^ i * weight n d m a := by
  have hϱ : 0 ≤ ϱ := by
    by_contra h; push Not at h
    have := weight_nonneg n d m (a + 1); nlinarith
  induction i with
  | zero => simp
  | succ i ih =>
    have h2 := weight_logconcave (n := n) (d := d) hd (by omega : a ≤ a + i)
    have h3 : weight n d m (a + i + 1) * weight n d m a ≤ (ϱ * weight n d m (a + i)) * weight n d m a := by
      calc _ ≤ _ := h2
        _ ≤ weight n d m (a + i) * (ϱ * weight n d m a) := by gcongr; exact weight_nonneg _ _ _ _
        _ = _ := by ring
    have h4 := le_of_mul_le_mul_right h3 hw
    calc _ ≤ ϱ * weight n d m (a + i) := h4
      _ ≤ ϱ * (ϱ ^ i * weight n d m a) := by gcongr
      _ = _ := by ring

/-- geometric decay downwards -/
theorem weight_geom_down (hd : d + m ≤ n) {a : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (hw : 0 < weight n d m (a + 1))
    (h1 : weight n d m a ≤ ϱ * weight n d m (a + 1)) (i : ℕ) (hi : i ≤ a + 1) :
    weight n d m (a + 1 - i) ≤ ϱ ^ i * weight n d m (a + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h2 := weight_logconcave (n := n) (d := d) hd (by omega : a - i ≤ a)
    rw [show a - i + 1 = a + 1 - i by omega] at h2
    rw [show a + 1 - (i + 1) = a - i by omega]
    have h3 : weight n d m (a - i) * weight n d m (a + 1) ≤ (ϱ * weight n d m (a + 1 - i)) * weight n d m (a + 1) := by
      calc _ = weight n d m (a + 1) * weight n d m (a - i) := mul_comm _ _
        _ ≤ _ := h2
        _ ≤ (ϱ * weight n d m (a + 1)) * weight n d m (a + 1 - i) := by gcongr; exact weight_nonneg _ _ _ _
        _ = _ := by ring
    have h4 := le_of_mul_le_mul_right h3 hw
    calc _ ≤ ϱ * weight n d m (a + 1 - i) := h4
      _ ≤ ϱ * (ϱ ^ i * weight n d m (a + 1)) := by gcongr; exact ih (by omega)
      _ = _ := by ring

/-- the sum of the weights up to the central rank -/
noncomputable def below (n d m K : ℕ) : ℝ := ∑ a ∈ range (K + 1), weight n d m a

theorem below_eq (n d m K : ℕ) : below n d m K = ∑ l ∈ range (K + 1), weight n d m (K - l) := by
  unfold below; rw [← sum_range_reflect]; simp

/-- a geometric sum -/
theorem sum_exp_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (N : ℕ) : ∑ i ∈ range N, Real.exp (-(x * i)) ≤ 2 / x := by
  have h1 : Real.exp (-x) ≤ 1 - x / 2 := by
    have h2 : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, ← one_div]; gcongr; linarith [Real.add_one_le_exp x]
    refine h2.trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h0 := Real.exp_pos (-x)
  have h2 : ∀ i : ℕ, Real.exp (-(x * i)) = Real.exp (-x) ^ i := fun i => by rw [← Real.exp_nat_mul]; congr 1; ring
  simp only [h2]
  have h3 : ∑ i ∈ range N, Real.exp (-x) ^ i ≤ (1 - Real.exp (-x))⁻¹ := by
    have hs := summable_geometric_of_lt_one h0.le (by linarith)
    rw [← tsum_geometric_of_lt_one h0.le (by linarith)]
    exact hs.sum_le_tsum _ fun i _ => by positivity
  refine h3.trans ?_
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hx]; linarith

/-- from logarithms back to weights -/
theorem of_log {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Real.log a ≤ x + Real.log b) : a ≤ Real.exp x * b := by
  calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
    _ ≤ Real.exp (x + Real.log b) := Real.exp_le_exp.mpr h
    _ = _ := by rw [Real.exp_add, Real.exp_log hb]

namespace Cut
variable (c : Cut r n t u d m K h η F)
include c

theorem P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr c.m0'
theorem P_sq : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt c.m0'.le
theorem HH0 : 0 < HH h m := by have := c.P0; have := c.hh; unfold HH; positivity
theorem h_le_HH : h ≤ HH h m := by have := c.P0; unfold HH; linarith [show 0 < 1 / √(m : ℝ) by positivity]
theorem P_le_HH : 1 / √(m : ℝ) ≤ HH h m := by unfold HH; linarith [c.hh]
/-- `1 / √m ≤ η` -/
theorem P_inv_le : 1 / √(m : ℝ) ≤ η := by
  have h1 := c.large
  have h2 := c.P0
  have h3 := c.η0
  rw [div_le_iff₀ h2]
  have h4 : 1 ≤ (η * √(m : ℝ)) ^ 2 := by
    calc (1 : ℝ) ≤ η * (h * m) := h1
      _ ≤ η * (η * m) := by have := c.hhη; gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt c.m0'.le]; ring
  by_contra h5; push Not at h5
  have : (η * √(m : ℝ)) ^ 2 < 1 := by rw [sq]; nlinarith [mul_pos h3 h2]
  linarith
theorem HH_le : HH h m ≤ 2 * η := by have := c.P_inv_le; have := c.hhη; unfold HH; linarith
theorem W0 : 0 < weight n d m K := weight_pos c.hdm (by have := c.hm; have := c.hr; nlinarith) c.hKd
theorem two_v : 2 * r ≤ 2 / v r := by
  have h3 := v_pos c.r3
  have h4 : (r : ℝ) ≤ 1 / v r := by
    rw [v_inv c.r3]
    have : 1 / (r : ℝ) ≤ 1 / 3 := by gcongr; exact c.r3
    have : 0 < 1 - 1 / (r : ℝ) := by linarith
    have : 0 < 1 / (1 - 1 / (r : ℝ)) := by positivity
    linarith
  rw [show 2 / v r = 2 * (1 / v r) by ring]; linarith

/-- `W_j / W_0 = exp(O(H |j|))` for `|j| ≤ A / H` -/
theorem log_near {A : ℝ} (hA : 1 ≤ A) (hηA : 32 * r * A * η ≤ 1) {j : ℕ} (hj : j * HH h m ≤ A) :
    K + j ≤ m ∧ K + j ≤ d ∧ j ≤ K ∧
    |Real.log (weight n d m (K + j)) - Real.log (weight n d m K)| ≤ 2000 * r ^ 2 * A * (HH h m * j) ∧
    |Real.log (weight n d m (K - j)) - Real.log (weight n d m K)| ≤ 2000 * r ^ 2 * A * (HH h m * j) := by
  have m0 := c.m0'
  have P0 := c.P0
  have h0 := c.hh
  have r3 := c.r3
  have η0 := c.η0
  have H0 := c.HH0
  obtain ⟨P, hP⟩ : ∃ P, P = √(m : ℝ) := ⟨_, rfl⟩
  have hPs : (m : ℝ) = P ^ 2 := by rw [hP, sq, c.P_sq]
  have hPi := c.P_inv_le
  have hPH := c.P_le_HH
  have hhH := c.h_le_HH
  rw [← hP] at P0 hPi hPH
  have j0 : (0 : ℝ) ≤ j := by positivity
  have hjP : (j : ℝ) ≤ A * P := by
    have : j * (1 / P) ≤ A := le_trans (by gcongr) hj
    rw [mul_one_div, div_le_iff₀ P0] at this; exact this
  have hPbig : 32 * r * A ≤ P := by
    rw [div_le_iff₀ P0] at hPi
    have : 32 * r * A * (η * P) ≤ 1 * P := by
      calc _ = 32 * r * A * η * P := by ring
        _ ≤ _ := by gcongr
    have h5 : 32 * r * A * 1 ≤ 32 * r * A * (η * P) := by gcongr
    linarith
  have hjm : (j : ℝ) ≤ m / (32 * r) := by
    rw [le_div_iff₀ (by positivity), hPs]
    calc (j : ℝ) * (32 * r) ≤ A * P * (32 * r) := by gcongr
      _ = 32 * r * A * P := by ring
      _ ≤ P * P := by gcongr
      _ = _ := by ring
  have hjm' : (j : ℝ) ≤ m / (16 * r) := hjm.trans (by gcongr; norm_num)
  have hKm : (m : ℝ) / (32 * r) ≤ K := by
    rw [c.Kr]
    have h1 := c.t_le
    have h2 := c.hη
    have h3 : (t : ℝ) / r ≤ (1 + η) * h * m := by rw [div_le_iff₀ (by positivity)]; linarith
    have h4 : (1 + η) * h * m ≤ m / (2 * r) := by
      rw [le_div_iff₀ (by positivity)]
      have h5 : r * h ≤ 1 / 100 := (mul_le_mul_of_nonneg_left c.hhη (by linarith)).trans h2
      have h6 : 1 + η ≤ 2 := by linarith [c.η1]
      calc (1 + η) * h * m * (2 * r) = (1 + η) * (r * h) * (2 * m) := by ring
        _ ≤ 2 * (1 / 100) * (2 * m) := by gcongr
        _ ≤ _ := by linarith
    have h7 : (m : ℝ) / r = m / (2 * r) + m / (2 * r) := by field_simp; norm_num
    have h8 : (m : ℝ) / (32 * r) ≤ m / (2 * r) := by gcongr; norm_num
    linarith
  have hjK : j ≤ K := by exact_mod_cast hjm.trans hKm
  obtain ⟨a1, a2, a3⟩ := c.log_up hjm'
  have a4 := c.log_down hjm' hjK
  refine ⟨a1, a2, hjK, ?_⟩
  -- the size of the four terms
  have hv := v_inv_le r3
  have hv0 := v_pos r3
  have hl := c.lam_le
  have hl0 := c.lam_pos
  have T0 : 0 ≤ HH h m * j := by positivity
  have t1 : 2 * h * j / v r ≤ 4 * r * (HH h m * j) := by
    calc 2 * h * j / v r = 2 * (h * j) * (1 / v r) := by ring
      _ ≤ 2 * (HH h m * j) * (2 * r) := by gcongr
      _ = _ := by ring
  have hj2 : (j : ℝ) ^ 2 / m ≤ A * (HH h m * j) := by
    rw [hPs]
    calc (j : ℝ) ^ 2 / P ^ 2 = (j / P) * (1 / P * j) := by field_simp
      _ ≤ A * (HH h m * j) := by gcongr; rwa [div_le_iff₀ P0]
  have t2 : lam r n m * j ^ 2 / (2 * m) ≤ 3 * r * A * (HH h m * j) := by
    calc lam r n m * j ^ 2 / (2 * m) = lam r n m * ((j : ℝ) ^ 2 / m) / 2 := by field_simp
      _ ≤ 6 * r * (A * (HH h m * j)) / 2 := by gcongr
      _ = _ := by ring
  have t3 : η * h * j + (j : ℝ) ^ 3 / m ^ 2 ≤ 2 * A * (HH h m * j) := by
    have e1 : (j : ℝ) ^ 3 / m ^ 2 = (j : ℝ) ^ 2 / m * ((j : ℝ) / m) := by field_simp
    have e2 : (j : ℝ) / m ≤ 1 := by
      rw [div_le_one m0]; exact hjm'.trans (div_le_self m0.le (by linarith))
    have e3 : (j : ℝ) ^ 3 / m ^ 2 ≤ A * (HH h m * j) := by
      rw [e1]; calc _ ≤ (j : ℝ) ^ 2 / m * 1 := by gcongr
        _ ≤ _ := by linarith
    have e4 : η * h * j ≤ A * (HH h m * j) := by
      calc η * h * j ≤ 1 * HH h m * j := by gcongr; linarith [c.η1]
        _ = 1 * (HH h m * j) := by ring
        _ ≤ _ := by gcongr
    linarith
  have s1 : 0 ≤ 2 * h * j / v r := by positivity
  have s2 : 0 ≤ lam r n m * j ^ 2 / (2 * m) := by positivity
  have hsum : 2 * h * j / v r + lam r n m * j ^ 2 / (2 * m) + 500 * r ^ 2 * (η * h * j + (j : ℝ) ^ 3 / m ^ 2) ≤
      1007 * r ^ 2 * A * (HH h m * j) := by
    have e1 : 500 * r ^ 2 * (η * h * j + (j : ℝ) ^ 3 / m ^ 2) ≤ 500 * r ^ 2 * (2 * A * (HH h m * j)) := by gcongr
    have e2 : 4 * r * (HH h m * j) ≤ 2 * r ^ 2 * A * (HH h m * j) := by
      refine mul_le_mul_of_nonneg_right ?_ T0
      nlinarith only [r3, hA, mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by linarith : 0 ≤ A - 1),
        mul_nonneg (by positivity : (0 : ℝ) ≤ r * A) (by linarith : (0 : ℝ) ≤ r - 3)]
    have e3 : 3 * r * A * (HH h m * j) ≤ 5 * r ^ 2 * A * (HH h m * j) := by
      refine mul_le_mul_of_nonneg_right ?_ T0
      nlinarith only [r3, hA, mul_nonneg (by positivity : (0 : ℝ) ≤ r * A) (by linarith : (0 : ℝ) ≤ r - 3)]
    linarith only [t1, t2, e1, e2, e3]
  have hfin : 1007 * r ^ 2 * A * (HH h m * j) ≤ 2000 * r ^ 2 * A * (HH h m * j) := by gcongr; norm_num
  rw [abs_le] at a3 a4
  constructor
  · rw [abs_le]; constructor
    · linarith only [a3.1, hsum, hfin, s1, s2]
    · linarith only [a3.2, hsum, hfin, s1, s2]
  · rw [abs_le]; constructor
    · linarith only [a4.1, hsum, hfin, s1, s2]
    · linarith only [a4.2, hsum, hfin, s1, s2]

/-- `|W_j / W_0 - 1| ≤ C H |j|` and `W_j ≥ W_0 / C` in the form with an exponential constant -/
theorem weight_near {A : ℝ} (hA : 1 ≤ A) (hηA : 32 * r * A * η ≤ 1) {j : ℕ} (hj : j * HH h m ≤ A) {a : ℕ}
    (ha : a = K + j ∨ a = K - j) :
    Real.exp (-(2000 * r ^ 2 * A ^ 2)) * weight n d m K ≤ weight n d m a ∧
    weight n d m a ≤ Real.exp (2000 * r ^ 2 * A ^ 2) * weight n d m K ∧
    |weight n d m a - weight n d m K| ≤
      2000 * r ^ 2 * A * Real.exp (2000 * r ^ 2 * A ^ 2) * (HH h m * j) * weight n d m K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := c.log_near hA hηA hj
  have w0 := c.W0
  have wa : 0 < weight n d m a := by
    rcases ha with rfl | rfl
    · exact weight_pos c.hdm h1 h2
    · exact weight_pos c.hdm (by omega) (by omega)
  have key : |Real.log (weight n d m a) - Real.log (weight n d m K)| ≤ 2000 * r ^ 2 * A * (HH h m * j) := by
    rcases ha with rfl | rfl
    · exact h4
    · exact h5
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log (weight n d m a) - Real.log (weight n d m K) := ⟨_, rfl⟩
  have e : weight n d m a = Real.exp y * weight n d m K := by
    rw [hy, Real.exp_sub, Real.exp_log wa, Real.exp_log w0]; field_simp
  rw [← hy] at key
  have r3 := c.r3
  have k2 : 2000 * r ^ 2 * A * (HH h m * j) ≤ 2000 * r ^ 2 * A ^ 2 := by
    calc _ = 2000 * r ^ 2 * A * (j * HH h m) := by ring
      _ ≤ 2000 * r ^ 2 * A * A := by gcongr
      _ = _ := by ring
  have k3 := key.trans k2
  rw [e]
  refine ⟨by gcongr; exact (abs_le.mp k3).1, by gcongr; exact (abs_le.mp k3).2, ?_⟩
  rw [show Real.exp y * weight n d m K - weight n d m K = (Real.exp y - 1) * weight n d m K by ring, abs_mul, abs_of_pos w0]
  gcongr
  have k4 : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
    rcases le_or_gt 0 y with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith [Real.add_one_le_exp y])]
      have := Real.add_one_le_exp (-y)
      have e2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos y]
    · rw [abs_of_neg h0, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h0.le])]
      have := Real.add_one_le_exp y
      have := Real.one_le_exp (by linarith : 0 ≤ -y)
      nlinarith
  calc _ ≤ _ := k4
    _ ≤ (2000 * r ^ 2 * A * (HH h m * j)) * Real.exp (2000 * r ^ 2 * A ^ 2) := by
      have := (abs_nonneg y).trans key
      gcongr
    _ = _ := by ring


end Cut
end Last
