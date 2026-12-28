module

public import FixedProof.Last.WeightB
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Consequences of (8.1), second part: growth, decay, the sum below the cut, comparison of the two sides. -/
open Finset

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}
namespace Cut
variable (c : Cut r n t u d m K h η F)
include c

theorem K_ge : (m : ℝ) / (32 * r) ≤ K := by
  have r3 := c.r3
  have m0 := c.m0'
  rw [c.Kr]
  have h1 := c.t_le
  have h2 := c.hη
  have h0 := c.hh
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

/-- growth upwards -/
theorem weight_up (hs : 1000000 * r * η ≤ 1) (j : ℕ) :
    weight n d m (K + j) ≤ Real.exp (1.1 * (2 * h / v r) * j) * weight n d m K := by
  have m0 := c.m0'
  have r3 := c.r3
  have h0 := c.hh
  obtain ⟨h1, h2, h3⟩ := c.log_ratio (a := K) (by simp; positivity)
  have w0 := c.W0
  have w1 := weight_pos c.hdm (a := K + 1) h1 h2
  rw [sub_self] at h3
  have h4 := (abs_le.mp h3).2
  have h5 : 400 * r ^ 2 * (η * h) ≤ 0.1 * (2 * h / v r) := by
    have := c.two_v
    calc 400 * r ^ 2 * (η * h) = (1000000 * r * η) * (400 / 1000000 * r * h) := by ring
      _ ≤ 1 * (400 / 1000000 * r * h) := by gcongr
      _ ≤ 0.1 * ((2 * r) * h) := by nlinarith [show 0 < r * h by positivity]
      _ ≤ 0.1 * ((2 / v r) * h) := by gcongr
      _ = _ := by ring
  have h6 : Real.log (weight n d m (K + 1)) ≤ 1.1 * (2 * h / v r) + Real.log (weight n d m K) := by
    simp only [mul_zero, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h4
    linarith
  have h7 : weight n d m (K + 1) ≤ Real.exp (1.1 * (2 * h / v r)) * weight n d m K := of_log w1 w0 h6
  have := weight_geom_up c.hdm w0 h7 j
  rwa [← Real.exp_nat_mul, mul_comm (j : ℝ)] at this

set_option maxHeartbeats 1000000 in
/-- decay downwards -/
theorem weight_down (hs : 1000000 * r * η ≤ 1) {l : ℕ} (hl : l ≤ K) :
    weight n d m (K - l) ≤ Real.exp (1 - HH h m * l / 2) * weight n d m K := by
  have m0 := c.m0'
  have r3 := c.r3
  have h0 := c.hh
  have η0 := c.η0
  have w0 := c.W0
  have hv0 := v_pos r3
  have hv2 := c.two_v
  have hl1 := c.lam_ge
  have P0 := c.P0
  have hbig := c.m_big
  have hηr : r * η ≤ 1 / 1000000 := by linarith
  have near : ∀ l : ℕ, l ≤ K → (l : ℝ) ≤ m / (2000 * r) →
      weight n d m (K - l) ≤ Real.exp (1 - HH h m * l / 2) * weight n d m K := fun l hlK hl => by
    have l0 : (0 : ℝ) ≤ l := by positivity
    have h1 := (abs_le.mp (c.log_down (hl.trans (by gcongr; norm_num)) hlK)).2
    have w1 := weight_pos c.hdm (a := K - l) (by have := c.hm; have := c.hr; have : K ≤ r * K := by nlinarith
                                                 omega) (by have := c.hKd; omega)
    have e1 : 500 * r ^ 2 * (η * h * l) ≤ 1 / 4 * (r * (h * l)) := by
      calc 500 * r ^ 2 * (η * h * l) = 500 * (r * η) * (r * (h * l)) := by ring
        _ ≤ 1 / 4 * (r * (h * l)) := by gcongr; linarith
    have e2 : 500 * r ^ 2 * ((l : ℝ) ^ 3 / m ^ 2) ≤ 1 / 4 * (r * ((l : ℝ) ^ 2 / m)) := by
      have : (l : ℝ) / m ≤ 1 / (2000 * r) := by
        rw [div_le_iff₀ m0]; calc (l : ℝ) ≤ _ := hl
          _ = _ := by ring
      calc 500 * r ^ 2 * ((l : ℝ) ^ 3 / m ^ 2) = 500 * r ^ 2 * ((l : ℝ) ^ 2 / m) * ((l : ℝ) / m) := by field_simp
        _ ≤ 500 * r ^ 2 * ((l : ℝ) ^ 2 / m) * (1 / (2000 * r)) := by gcongr
        _ = _ := by field_simp; ring
    have e3 : 2 * (r * (h * l)) ≤ 2 * h * l / v r := by
      calc 2 * (r * (h * l)) = 2 * r * (h * l) := by ring
        _ ≤ 2 / v r * (h * l) := by gcongr
        _ = _ := by ring
    have e4 : 1 / 2 * (r * ((l : ℝ) ^ 2 / m)) ≤ lam r n m * l ^ 2 / (2 * m) := by
      calc 1 / 2 * (r * ((l : ℝ) ^ 2 / m)) = r * l ^ 2 / (2 * m) := by field_simp
        _ ≤ _ := by gcongr
    have e5 : 1 / √(m : ℝ) * l - 1 / 4 ≤ (l : ℝ) ^ 2 / m := by
      have : (l : ℝ) ^ 2 / m = (1 / √(m : ℝ) * l) ^ 2 := by rw [mul_pow, div_pow, Real.sq_sqrt m0.le]; ring
      rw [this]; nlinarith [sq_nonneg (1 / √(m : ℝ) * l - 1 / 2)]
    have e6 : 0 ≤ h * l := by positivity
    have e7 : 0 ≤ (l : ℝ) ^ 2 / m := by positivity
    have e8 : 3 * (h * l) ≤ r * (h * l) := by gcongr
    have e9 : 3 * ((l : ℝ) ^ 2 / m) ≤ r * ((l : ℝ) ^ 2 / m) := by gcongr
    have e10 : HH h m * l = h * l + 1 / √(m : ℝ) * l := by unfold HH; ring
    have e11 : 0 ≤ 1 / √(m : ℝ) * l := by positivity
    have h2 : Real.log (weight n d m (K - l)) ≤ (1 - HH h m * l / 2) + Real.log (weight n d m K) := by
      rw [e10]; rw [mul_add] at h1; linarith only [h1, e1, e2, e3, e4, e5, e6, e7, e8, e9, e11]
    exact of_log w1 w0 h2
  by_cases hlm : (l : ℝ) ≤ m / (2000 * r)
  · exact near l hl hlm
  push Not at hlm
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ = ⌊(m : ℝ) / (2000 * r)⌋₊ := ⟨_, rfl⟩
  have b0 : (l₀ : ℝ) ≤ m / (2000 * r) := hl₀ ▸ Nat.floor_le (by positivity)
  have b1 : (m : ℝ) / (4000 * r) ≤ l₀ := by
    have h1 : (m : ℝ) / (2000 * r) < l₀ + 1 := hl₀ ▸ Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ m / (4000 * r) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : (m : ℝ) / (2000 * r) = m / (4000 * r) + m / (4000 * r) := by field_simp; norm_num
    linarith
  have b2 : l₀ < l := by exact_mod_cast b0.trans_lt hlm
  have h3 := near l₀ (by omega) b0
  have ha : ((K - l₀ : ℕ) : ℝ) - K = -(l₀ : ℝ) := by rw [Nat.cast_sub (by omega)]; ring
  have l1 : 1 ≤ l₀ := by
    have h2 : (1 : ℝ) ≤ m / (4000 * r) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    exact_mod_cast h2.trans b1
  -- the ratio just below
  obtain ⟨a, haK⟩ : ∃ a, K - l₀ = a + 1 := ⟨K - l₀ - 1, by omega⟩
  have ha' : (a : ℝ) - K = -((l₀ : ℝ) + 1) := by
    have : ((K - l₀ : ℕ) : ℝ) = a + 1 := by rw [haK]; push_cast; ring
    linarith
  have b3 : (l₀ : ℝ) + 1 ≤ m / (1000 * r) := by
    have h2 : (1 : ℝ) ≤ m / (2000 * r) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : (m : ℝ) / (1000 * r) = m / (2000 * r) + m / (2000 * r) := by field_simp; norm_num
    linarith
  obtain ⟨g1, g2, g3⟩ := c.log_ratio (a := a) (by
    rw [ha', abs_neg, abs_of_nonneg (by positivity)]; exact b3.trans (by gcongr; norm_num))
  rw [ha'] at g3
  have wa := weight_pos c.hdm g1.le g2.le
  have wa1 := weight_pos c.hdm (a := a + 1) g1 g2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((l₀ : ℝ) + 1) / m := ⟨_, rfl⟩
  have x1 : r * x ≤ 1 / 1000 := by
    rw [hx, ← mul_div_assoc, div_le_iff₀ m0]; rw [le_div_iff₀ (by positivity)] at b3; linarith
  have x2 : 1 / 4000 ≤ r * x := by
    rw [hx, ← mul_div_assoc, le_div_iff₀ m0]; rw [div_le_iff₀ (by positivity)] at b1; nlinarith
  have hratio : 1 / 10000 ≤ Real.log (weight n d m (a + 1)) - Real.log (weight n d m a) := by
    have g4 := (abs_le.mp g3).1
    have e1 : lam r n m * -((l₀ : ℝ) + 1) / m = -(lam r n m * x) := by rw [hx]; ring
    have e2 : (-((l₀ : ℝ) + 1)) ^ 2 / m ^ 2 = x ^ 2 := by rw [hx, div_pow, neg_sq]
    rw [e1, e2] at g4
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have e3 : r * x ≤ lam r n m * x := by gcongr
    have e4 : 400 * r ^ 2 * (η * h + x ^ 2) ≤ 400 * (r * η) * (r * h) + 400 * (1 / 1000) * (r * x) := by
      have : (r * x) * (r * x) ≤ 1 / 1000 * (r * x) := by gcongr
      linarith only [this]
    have e5 : 400 * (r * η) * (r * h) ≤ 2 * (r * h) := by gcongr; linarith
    have e6 : 2 * (r * h) ≤ 2 * h / v r := by
      calc 2 * (r * h) = 2 * r * h := by ring
        _ ≤ 2 / v r * h := by gcongr
        _ = _ := by ring
    linarith only [g4, e3, e4, e5, e6, x2]
  have hr2 : weight n d m a ≤ Real.exp (-(1 / 10000)) * weight n d m (a + 1) := of_log wa wa1 (by linarith)
  have h4 := weight_geom_down c.hdm (Real.exp_pos _).le wa1 hr2 (l - l₀) (by omega)
  rw [← haK, show K - l₀ - (l - l₀) = K - l by omega, ← Real.exp_nat_mul] at h4
  calc _ ≤ _ := h4
    _ ≤ Real.exp (((l - l₀ : ℕ) : ℝ) * -(1 / 10000)) * (Real.exp (1 - HH h m * l₀ / 2) * weight n d m K) := by gcongr
    _ = Real.exp (((l - l₀ : ℕ) : ℝ) * -(1 / 10000) + (1 - HH h m * l₀ / 2)) * weight n d m K := by
      rw [Real.exp_add]; ring
    _ ≤ _ := by
      have hH : HH h m ≤ 1 / 10000 := c.HH_le.trans (by nlinarith)
      have : (l₀ : ℝ) ≤ l := by exact_mod_cast b2.le
      rw [Nat.cast_sub b2.le]
      gcongr
      nlinarith

/-- `Σ_{j ≤ 0} W_j ≤ C W_0 / H` -/
theorem below_le (hs : 1000000 * r * η ≤ 1) : below n d m K ≤ 12 * (weight n d m K / HH h m) := by
  have H0 := c.HH0
  have w0 := c.W0
  have r3 := c.r3
  have hH : HH h m / 2 ≤ 1 := by have := c.HH_le; have := c.η1; linarith
  rw [below_eq]
  calc _ ≤ ∑ l ∈ range (K + 1), Real.exp 1 * weight n d m K * Real.exp (-(HH h m / 2 * l)) := by
        refine sum_le_sum fun l hl => (c.weight_down hs (by rw [mem_range] at hl; omega)).trans (le_of_eq ?_)
        rw [show 1 - HH h m * l / 2 = 1 + -(HH h m / 2 * l) by ring, Real.exp_add]; ring
    _ = Real.exp 1 * weight n d m K * ∑ l ∈ range (K + 1), Real.exp (-(HH h m / 2 * l)) := by rw [mul_sum]
    _ ≤ Real.exp 1 * weight n d m K * (2 / (HH h m / 2)) := by gcongr; exact sum_exp_le (by positivity) hH _
    _ ≤ 3 * weight n d m K * (2 / (HH h m / 2)) := by gcongr; linarith [Real.exp_one_lt_d9]
    _ = _ := by field_simp; norm_num

/-- `Σ_{j ≤ 0} W_j ≥ c W_0 / H` -/
theorem below_ge (hs : 1000000 * r * η ≤ 1) : Real.exp (-(2000 * r ^ 2)) * (weight n d m K / HH h m) ≤ below n d m K := by
  have H0 := c.HH0
  have w0 := c.W0
  have hη0 := c.η0
  obtain ⟨J, hJ⟩ : ∃ J, J = ⌊1 / HH h m⌋₊ := ⟨_, rfl⟩
  have b0 : (J : ℝ) ≤ 1 / HH h m := hJ ▸ Nat.floor_le (by positivity)
  have b1 : 1 / HH h m < J + 1 := hJ ▸ Nat.lt_floor_add_one _
  have hA : 32 * r * 1 * η ≤ 1 := by have := c.r3; nlinarith
  have b2 : ∀ l ≤ J, l * HH h m ≤ 1 := fun l hl => by
    have : (l : ℝ) ≤ 1 / HH h m := le_trans (by exact_mod_cast hl) b0
    rwa [le_div_iff₀ H0] at this
  have hJK := (c.log_near le_rfl hA (b2 J le_rfl)).2.2.1
  rw [below_eq]
  calc _ = 1 / HH h m * (Real.exp (-(2000 * r ^ 2)) * weight n d m K) := by ring
    _ ≤ (J + 1) * (Real.exp (-(2000 * r ^ 2)) * weight n d m K) := by gcongr
    _ = ∑ l ∈ range (J + 1), Real.exp (-(2000 * r ^ 2)) * weight n d m K := by
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ l ∈ range (J + 1), weight n d m (K - l) := by
      refine sum_le_sum fun l hl => ?_
      have := (c.weight_near le_rfl hA (b2 l (by rw [mem_range] at hl; omega)) (.inr rfl)).1
      simpa using this
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => weight_nonneg _ _ _ _

set_option maxHeartbeats 1000000 in
/-- comparison of the two sides of the cut when `h √m ≤ A` -/
theorem weight_compare {A : ℝ} (hA : h * √(m : ℝ) ≤ A) (hs : 1000000 * r * η ≤ 1) {j l : ℕ}
    (hj : (j : ℝ) ≤ m / (8000 * r)) (hlj : 2 * l ≤ j) :
    weight n d m (K + j) ≤ Real.exp (49 * r * A ^ 2) * weight n d m (K - l) := by
  have m0 := c.m0'
  have r3 := c.r3
  have h0 := c.hh
  have η0 := c.η0
  have w0 := c.W0
  have hv0 := v_pos r3
  have hv2 := v_inv_le r3
  have hl1 := c.lam_ge
  have P0 := c.P0
  have hηr : r * η ≤ 1 / 1000000 := by linarith
  have hlj' : 2 * (l : ℝ) ≤ j := by exact_mod_cast hlj
  have j0 : (0 : ℝ) ≤ j := by positivity
  have l0 : (0 : ℝ) ≤ l := by positivity
  have hj' : (j : ℝ) ≤ m / (16 * r) := hj.trans (by gcongr; norm_num)
  have hlK : l ≤ K := by
    have : (l : ℝ) ≤ K := by
      refine le_trans ?_ c.K_ge
      have : (m : ℝ) / (8000 * r) ≤ m / (32 * r) := by gcongr; norm_num
      linarith
    exact_mod_cast this
  obtain ⟨a1, a2, a3⟩ := c.log_up hj'
  have a4 := (abs_le.mp (c.log_down (l := l) (by linarith) hlK)).1
  replace a3 := (abs_le.mp a3).2
  have w1 := weight_pos c.hdm a1 a2
  have w2 := weight_pos c.hdm (a := K - l) (by omega) (by omega)
  have e1 : 2 * h * j / v r + 2 * h * l / v r ≤ 6 * r * (h * j) := by
    calc 2 * h * j / v r + 2 * h * l / v r = (2 * (h * j) + 2 * (h * l)) * (1 / v r) := by ring
      _ ≤ (2 * (h * j) + h * j) * (2 * r) := by
        have : 2 * (h * l) ≤ h * j := by calc 2 * (h * l) = h * (2 * l) := by ring
                                          _ ≤ _ := by gcongr
        gcongr
      _ = _ := by ring
  have jj : (l : ℝ) ^ 2 ≤ j ^ 2 / 4 := by nlinarith
  have e2 : lam r n m * l ^ 2 / (2 * m) ≤ lam r n m * j ^ 2 / (2 * m) / 4 := by
    have := c.lam_pos
    calc lam r n m * l ^ 2 / (2 * m) ≤ lam r n m * (j ^ 2 / 4) / (2 * m) := by gcongr
      _ = _ := by ring
  have e3 : r * ((j : ℝ) ^ 2 / m) / 2 ≤ lam r n m * j ^ 2 / (2 * m) := by
    calc r * ((j : ℝ) ^ 2 / m) / 2 = r * j ^ 2 / (2 * m) := by field_simp
      _ ≤ _ := by gcongr
  have hjx : (j : ℝ) / m ≤ 1 / (8000 * r) := by
    rw [div_le_iff₀ m0]; calc (j : ℝ) ≤ _ := hj
      _ = _ := by ring
  have e4 : 500 * r ^ 2 * (η * h * j + (j : ℝ) ^ 3 / m ^ 2) ≤ 1 / 4 * (r * (h * j)) + 1 / 16 * (r * ((j : ℝ) ^ 2 / m)) := by
    calc 500 * r ^ 2 * (η * h * j + (j : ℝ) ^ 3 / m ^ 2) =
        500 * (r * η) * (r * (h * j)) + 500 * r ^ 2 * ((j : ℝ) ^ 2 / m) * ((j : ℝ) / m) := by field_simp
      _ ≤ 1 / 4 * (r * (h * j)) + 500 * r ^ 2 * ((j : ℝ) ^ 2 / m) * (1 / (8000 * r)) := by gcongr; linarith
      _ = _ := by field_simp; ring
  have e5 : 500 * r ^ 2 * (η * h * l + (l : ℝ) ^ 3 / m ^ 2) ≤ 500 * r ^ 2 * (η * h * j + (j : ℝ) ^ 3 / m ^ 2) := by
    gcongr <;> linarith
  have e6 : 7 * r * (h * j) ≤ 49 * r * A ^ 2 + r * ((j : ℝ) ^ 2 / m) / 4 := by
    have hj2 : (j : ℝ) ^ 2 / m = (j / √(m : ℝ)) ^ 2 := by rw [div_pow, Real.sq_sqrt m0.le]
    have hhj : h * j ≤ A * (j / √(m : ℝ)) := by
      calc h * j = h * √(m : ℝ) * (j / √(m : ℝ)) := by field_simp
        _ ≤ _ := by gcongr
    rw [hj2]
    obtain ⟨y, hy⟩ : ∃ y, y = (j : ℝ) / √(m : ℝ) := ⟨_, rfl⟩
    rw [← hy] at hhj ⊢
    have : 7 * (h * j) ≤ 49 * A ^ 2 + y ^ 2 / 4 := by nlinarith [sq_nonneg (7 * A - y / 2)]
    calc 7 * r * (h * j) = r * (7 * (h * j)) := by ring
      _ ≤ r * (49 * A ^ 2 + y ^ 2 / 4) := by gcongr
      _ = _ := by ring
  have hrhj : 0 ≤ r * (h * j) := by positivity
  have hr2 : 0 ≤ r * ((j : ℝ) ^ 2 / m) := by positivity
  have hfin : Real.log (weight n d m (K + j)) ≤ 49 * r * A ^ 2 + Real.log (weight n d m (K - l)) := by
    linarith only [a3, a4, e1, e2, e3, e4, e5, e6, hrhj, hr2]
  exact of_log w1 w2 hfin

/-- far above the cut the weights decrease geometrically -/
theorem weight_far (hs : 1000000 * r * η ≤ 1) {j : ℕ} (hj : (j : ℝ) ≤ m / (8000 * r)) (hj' : m / (16000 * r) ≤ (j : ℝ))
    (i : ℕ) : weight n d m (K + j + i) ≤ Real.exp (-(1 / 20000 * i)) * weight n d m (K + j) := by
  have m0 := c.m0'
  have r3 := c.r3
  have h0 := c.hh
  have hv0 := v_pos r3
  have hv2 := v_inv_le r3
  have hl1 := c.lam_ge
  have hηr : r * η ≤ 1 / 1000000 := by linarith
  have e : ((K + j : ℕ) : ℝ) - K = j := by push_cast; ring
  obtain ⟨g1, g2, g3⟩ := c.log_ratio (a := K + j) (by
    rw [e, abs_of_nonneg (by positivity)]; exact hj.trans (by gcongr; norm_num))
  rw [e] at g3
  have w1 := weight_pos c.hdm g1.le g2.le
  have w2 := weight_pos c.hdm (a := K + j + 1) g1 g2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (j : ℝ) / m := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have x1 : r * x ≤ 1 / 8000 := by
    rw [hx, ← mul_div_assoc, div_le_iff₀ m0]; rw [le_div_iff₀ (by positivity)] at hj; linarith
  have x2 : 1 / 16000 ≤ r * x := by
    rw [hx, ← mul_div_assoc, le_div_iff₀ m0]; rw [div_le_iff₀ (by positivity)] at hj'; linarith
  have g4 := (abs_le.mp g3).2
  have e1 : lam r n m * j / m = lam r n m * x := by rw [hx]; ring
  have e2 : (j : ℝ) ^ 2 / m ^ 2 = x ^ 2 := by rw [hx, div_pow]
  rw [e1, e2] at g4
  have e3 : r * x ≤ lam r n m * x := by gcongr
  have e4 : 400 * r ^ 2 * (η * h + x ^ 2) ≤ 400 * (r * η) * (r * h) + 400 * (1 / 8000) * (r * x) := by
    have : (r * x) * (r * x) ≤ 1 / 8000 * (r * x) := by gcongr
    linarith only [this]
  have hrh : r * h ≤ 1 / 1000000 := le_trans (by have := c.hhη; gcongr) hηr
  have e5 : 400 * (r * η) * (r * h) ≤ 1 * (r * h) := by gcongr; linarith
  have e6 : 2 * h / v r ≤ 4 * (r * h) := by
    calc 2 * h / v r = 2 * h * (1 / v r) := by ring
      _ ≤ 2 * h * (2 * r) := by gcongr
      _ = _ := by ring
  have h7 : weight n d m (K + j + 1) ≤ Real.exp (-(1 / 20000)) * weight n d m (K + j) := of_log w2 w1 (by linarith only [g4, e3, e4, e5, e6, x2, hrh])
  have := weight_geom_up c.hdm w1 h7 i
  rwa [← Real.exp_nat_mul, show (i : ℝ) * -(1 / 20000) = -(1 / 20000 * i) by ring] at this

end Cut
end Last
