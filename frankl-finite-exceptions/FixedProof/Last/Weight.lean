module

public import FixedProof.Last.Cut
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! The weights `W_j` at a pure width: (8.1) and its consequences. -/
open Finset

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

theorem weight_pos (hd : d + m ≤ n) {a : ℕ} (h1 : a ≤ m) (h2 : a ≤ d) : 0 < weight n d m a := by
  unfold weight; rw [ite_eq_left h2]
  have h3 : 0 < m.choose a * (n - m).choose (d - a) := Nat.mul_pos (Nat.choose_pos h1) (Nat.choose_pos (by omega))
  have h4 : 0 < n.choose d := Nat.choose_pos (by omega)
  exact div_pos (by exact_mod_cast h3) (by exact_mod_cast h4)

theorem weight_zero {a : ℕ} (h : m < a ∨ d < a) : weight n d m a = 0 := by
  unfold weight; split
  · next h2 => rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rfl

/-- the ratio of consecutive weights -/
theorem weight_succ (hd : d + m ≤ n) {a : ℕ} (h1 : a < m) (h2 : a < d) :
    weight n d m (a + 1) * ((a + 1) * ((n : ℝ) - m - d + a + 1)) = weight n d m a * ((m - a) * (d - a)) := by
  unfold weight; rw [ite_eq_left h2.le, ite_eq_left (by omega)]
  have e1 : (m.choose (a + 1) : ℝ) * (a + 1) = m.choose a * (m - a) := by
    have : ((m.choose (a + 1) * (a + 1) : ℕ) : ℝ) = (m.choose a * (m - a) : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq m a
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1.le] at this; push_cast at this; exact this
  have e2 : ((n - m).choose (d - a) : ℝ) * (d - a) = (n - m).choose (d - (a + 1)) * ((n : ℝ) - m - d + a + 1) := by
    obtain ⟨e, he⟩ : ∃ e, d - a = e + 1 := ⟨d - a - 1, by omega⟩
    have he' : d - (a + 1) = e := by omega
    have : (((n - m).choose (e + 1) * (e + 1) : ℕ) : ℝ) = ((n - m).choose e * (n - m - e) : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq (n - m) e
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show e ≤ n - m by omega), Nat.cast_sub (by omega : m ≤ n)] at this
    have h3 : (d : ℝ) - a = e + 1 := by rw [← Nat.cast_sub h2.le, he]; push_cast; ring
    rw [he, he', h3]; push_cast at this; rw [this]; congr 1; linarith
  push_cast
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  calc _ = ((m.choose (a + 1) : ℝ) * (a + 1)) * ((n - m).choose (d - (a + 1)) * ((n : ℝ) - m - d + a + 1)) := by ring
    _ = _ := by rw [e1, ← e2]; ring

theorem abs_log_sub {x : ℝ} (h : |x| ≤ 1 / 2) : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h3 : 0 < 1 + x := by linarith
  rw [abs_le]; constructor
  · have := Real.one_sub_inv_le_log_of_pos h3
    have h4 : (1 + x)⁻¹ ≤ 1 - x + 2 * x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ h3]; nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1 + 2 * x)]
    linarith
  · have := Real.log_le_sub_one_of_pos h3
    nlinarith [sq_nonneg x]

theorem sq_three (a b c : ℝ) : (2 * a + 2 * b + 2 * c) ^ 2 ≤ 12 * a ^ 2 + 12 * b ^ 2 + 12 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

theorem four_logs {l1 l2 l3 l4 y1 y2 y3 y4 E M B Q T S : ℝ} (h1 : |l1 - y1| ≤ E) (h2 : |l2 - y2| ≤ E) (h3 : |l3 - y3| ≤ E)
    (h4 : |l4 - y4| ≤ E) (hy : y1 + y2 - y3 - y4 = M + B - Q) (hB : |B| ≤ 4 * T) (hQ : 0 ≤ Q) (hQ' : Q ≤ 3 * T)
    (hE : E ≤ 48 * T + 24 * S) (_ : 0 ≤ T) (hS : 0 ≤ S) : |l1 + l2 - l3 - l4 - M| ≤ 400 * (T + S) := by
  rw [abs_le] at h1 h2 h3 h4 hB ⊢
  constructor <;> linarith

theorem v_inv (hr : (3 : ℝ) ≤ r) : 1 / v r = r + 1 / (1 - 1 / r) := by
  have h1 : (r : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (1 : ℝ) - 1 / r = (r - 1) / r := by field_simp
  unfold v; rw [h2]; field_simp; ring

theorem v_pos (hr : (3 : ℝ) ≤ r) : 0 < v r := by
  have : 1 / (r : ℝ) ≤ 1 / 3 := by gcongr
  unfold v; have : 0 < 1 - 1 / (r : ℝ) := by linarith
  positivity

theorem v_inv_le (hr : (3 : ℝ) ≤ r) : 1 / v r ≤ 2 * r := by
  have : 1 / (r : ℝ) ≤ 1 / 3 := by gcongr
  have h2 : 1 / (1 - 1 / (r : ℝ)) ≤ 3 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [v_inv hr]; linarith

/-- `λ = (1 + m / N) / v` -/
noncomputable def lam (r n m : ℕ) : ℝ := (1 + m / ((n : ℝ) - m)) / v r

namespace Cut
variable (c : Cut r n t u d m K h η F)
include c

theorem m_big : 10000 * r ^ 2 ≤ (m : ℝ) := by
  have h1 := c.large
  have h2 := c.hη
  have h3 := c.r3
  have h4 := c.hhη
  have h5 := c.hh
  have h6 := c.η0
  have h7 : r * h ≤ 1 / 100 := by nlinarith
  have h8 : (r * η) * (r * h) ≤ 1 / 100 * (1 / 100) := by gcongr
  have h9 : (r : ℝ) ^ 2 ≤ r ^ 2 * (η * (h * m)) := le_mul_of_one_le_right (by positivity) h1
  have : (r : ℝ) ^ 2 * (η * (h * m)) = (r * η) * (r * h) * m := by ring
  have h10 : (r * η) * (r * h) * m ≤ 1 / 100 * (1 / 100) * m := by gcongr
  linarith

theorem lam_pos : 0 < lam r n m := by
  have := c.N0'; have := c.m0'; have := v_pos c.r3
  unfold lam; positivity

theorem lam_le : lam r n m ≤ 6 * r := by
  have h1 := c.N0'; have h2 := c.m0'; have h3 := v_pos c.r3; have h4 := v_inv_le c.r3
  have h5 : (m : ℝ) / (n - m) ≤ 2 := by rw [div_le_iff₀ h1]; have := c.hN; have := c.η1; nlinarith
  unfold lam
  rw [div_eq_mul_one_div]
  calc _ ≤ (1 + 2) * (2 * (r : ℝ)) := by gcongr
    _ = _ := by ring

theorem lam_ge : (r : ℝ) ≤ lam r n m := by
  have h1 := c.N0'; have h2 := c.m0'; have h3 := v_pos c.r3
  have h4 : (r : ℝ) ≤ 1 / v r := by
    rw [v_inv c.r3]
    have : 1 / (r : ℝ) ≤ 1 / 3 := by gcongr; exact c.r3
    have : 0 < 1 - 1 / (r : ℝ) := by linarith
    have : 0 < 1 / (1 - 1 / (r : ℝ)) := by positivity
    linarith
  unfold lam
  rw [div_eq_mul_one_div]
  calc (r : ℝ) = 1 * r := by ring
    _ ≤ _ := by gcongr; linarith [show (0 : ℝ) ≤ m / (n - m) by positivity]

set_option maxHeartbeats 400000 in
theorem log_ratio {a : ℕ} (ha : |(a : ℝ) - K| ≤ m / (16 * r)) : a < m ∧ a < d ∧
    |Real.log (weight n d m (a + 1)) - Real.log (weight n d m a) - (2 * h / v r - lam r n m * ((a : ℝ) - K) / m)| ≤
      400 * r ^ 2 * (η * h + ((a : ℝ) - K) ^ 2 / m ^ 2) := by
  have r3 := c.r3
  have m0 := c.m0'
  have N0 := c.N0'
  have η0 := c.η0
  have h0 := c.hh
  have hbig := c.m_big
  have hη1 := c.η1
  have hNm : (m : ℝ) / 2 ≤ n - m := by have := c.hN; nlinarith only [this, hη1, m0]
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = (a : ℝ) - K := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n : ℝ) - m := ⟨_, rfl⟩
  rw [← hi] at ha ⊢
  have hav : (a : ℝ) = m / r - t / r + i := by rw [hi, c.Kr]; ring
  have hdv : (d : ℝ) = N / r + (t + u) / r + (m / r - t / r) := by rw [hN, ← c.dKr, ← c.Kr]; ring
  rw [← hN] at N0 hNm
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 / r := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have q3 : q ≤ 1 / 3 := by rw [hq]; gcongr
  have q1 : 0 < 1 - q := by linarith
  have hqr : 1 / q = r := by rw [hq]; field_simp
  have hq1 : 1 / (1 - q) ≤ r := by rw [div_le_iff₀ q1]; nlinarith only [r3, q3, q0]
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = t / (r * m) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (t + u) / (r * N) := ⟨_, rfl⟩
  have hα1 : |α - h| ≤ η * h := by
    have := c.tm
    rw [show (t : ℝ) / m - r * h = r * (α - h) by rw [hα]; field_simp, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < r)] at this
    have h5 : (r : ℝ) * |α - h| ≤ r * (η * h) := by linarith
    exact le_of_mul_le_mul_left h5 (by linarith)
  have hβ1 : |β - h| ≤ η * h := by
    have := c.tN
    rw [← hN, show ((t : ℝ) + u) / N - r * h = r * (β - h) by rw [hβ]; field_simp, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < r)] at this
    have h5 : (r : ℝ) * |β - h| ≤ r * (η * h) := by linarith
    exact le_of_mul_le_mul_left h5 (by linarith)
  have ηh : η * h ≤ h := by nlinarith only [h0, hη1]
  have hα2 : |α| ≤ 2 * h := by
    have := abs_add_le (α - h) h; rw [sub_add_cancel, abs_of_pos h0] at this; linarith
  have hβ2 : |β| ≤ 2 * h := by
    have := abs_add_le (β - h) h; rw [sub_add_cancel, abs_of_pos h0] at this; linarith
  have hm1 : 1 / (m : ℝ) ≤ η * h := by rw [div_le_iff₀ m0]; have := c.large; linarith
  have hN2 : 1 / N ≤ 2 / m := by rw [div_le_div_iff₀ N0 m0]; linarith
  -- the four logarithms
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = r * (2 * h + 2 * (|i| / m) + 2 * (1 / m)) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have hX2 : X ≤ 1 / 2 := by
    have h1 : r * (|i| / m) ≤ 1 / 16 := by
      rw [← mul_div_assoc, div_le_iff₀ m0]
      rw [le_div_iff₀ (by positivity)] at ha; linarith
    have h2 : (r : ℝ) * (1 / m) ≤ 1 / 100 := by
      calc (r : ℝ) * (1 / m) ≤ r * (η * h) := by gcongr
        _ ≤ r * (η * 1) := by gcongr; linarith [c.hhη]
        _ ≤ _ := by rw [mul_one]; exact c.hη
    have h3 : r * h ≤ 1 / 100 := (mul_le_mul_of_nonneg_left c.hhη (by linarith only [r3])).trans c.hη
    rw [hX]; linarith
  have hsum : ∀ (γ z ϱ M' e : ℝ), 0 < M' → 1 / M' ≤ 2 / m → 0 ≤ ϱ → ϱ ≤ r → |γ| ≤ 2 * h → |e| ≤ 1 → |z| = |i| →
      |(γ + z / M' + e / M') * ϱ| ≤ X := fun γ z ϱ M' e hM' h1 h2 h3 h4 h5 h6 => by
    rw [abs_mul, abs_of_nonneg h2, mul_comm, hX]
    have h7 : |z / M'| ≤ 2 * (|i| / m) := by
      rw [abs_div, abs_of_pos hM', h6]
      calc |i| / M' = |i| * (1 / M') := by ring
        _ ≤ |i| * (2 / m) := by gcongr
        _ = _ := by ring
    have h8 : |e / M'| ≤ 2 * (1 / m) := by
      rw [abs_div, abs_of_pos hM']
      calc |e| / M' = |e| * (1 / M') := by ring
        _ ≤ 1 * (2 / m) := by gcongr
        _ = _ := by ring
    have h9 := (abs_add_le (γ + z / M') (e / M')).trans (add_le_add_left (abs_add_le _ _) _)
    calc ϱ * |γ + z / M' + e / M'| ≤ r * |γ + z / M' + e / M'| := by gcongr
      _ ≤ _ := by gcongr; linarith
  have hm2 : 1 / (m : ℝ) ≤ 2 / m := by gcongr; norm_num
  have x1 := hsum α (-i) (1 / (1 - q)) m 0 m0 hm2 (by positivity) hq1 hα2 (by simp) (abs_neg i)
  have x2 := hsum β (-i) (1 / q) N 0 N0 hN2 (by positivity) hqr.le hβ2 (by simp) (abs_neg i)
  have x3 := hsum (-α) i (1 / q) m 1 m0 hm2 (by positivity) hqr.le (by rwa [abs_neg]) (by simp) rfl
  have x4 := hsum (-β) i (1 / (1 - q)) N 1 N0 hN2 (by positivity) hq1 (by rwa [abs_neg]) (by simp) rfl
  obtain ⟨y1, hy1⟩ : ∃ y, y = (α + -i / m + 0 / m) * (1 / (1 - q)) := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y, y = (β + -i / N + 0 / N) * (1 / q) := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ y, y = (-α + i / m + 1 / m) * (1 / q) := ⟨_, rfl⟩
  obtain ⟨y4, hy4⟩ : ∃ y, y = (-β + i / N + 1 / N) * (1 / (1 - q)) := ⟨_, rfl⟩
  rw [← hy1] at x1; rw [← hy2] at x2; rw [← hy3] at x3; rw [← hy4] at x4
  have r0 : (r : ℝ) ≠ 0 := by linarith
  have e1 : (m : ℝ) - a = m * (1 - q) * (1 + y1) := by
    have : ∀ z : ℝ, m * (1 - q) * (1 + z * (1 / (1 - q))) = m * (1 - q) + m * z := fun z => by field_simp
    rw [hy1, this, hav, hα, hq]; field_simp; ring
  have e2 : (d : ℝ) - a = N * q * (1 + y2) := by rw [hy2, hav, hdv, hβ, hq]; field_simp; ring
  have e3 : (a : ℝ) + 1 = m * q * (1 + y3) := by rw [hy3, hav, hα, hq]; field_simp; ring
  have e4 : (n : ℝ) - m - d + a + 1 = N * (1 - q) * (1 + y4) := by
    have : ∀ z : ℝ, N * (1 - q) * (1 + z * (1 / (1 - q))) = N * (1 - q) + N * z := fun z => by field_simp
    rw [← hN, hy4, this, hav, hdv, hβ, hq]; field_simp; ring
  have p1 : ∀ {y : ℝ}, |y| ≤ X → 0 < 1 + y := fun {y} hy => by have := (abs_le.mp hy).1; linarith
  have am : a < m := by
    have : 0 < (m : ℝ) - a := by rw [e1]; have := p1 x1; positivity
    exact_mod_cast (by linarith : (a : ℝ) < m)
  have ad : a < d := by
    have : 0 < (d : ℝ) - a := by rw [e2]; have := p1 x2; positivity
    exact_mod_cast (by linarith : (a : ℝ) < d)
  refine ⟨am, ad, ?_⟩
  have w0 := weight_pos c.hdm am.le ad.le
  have w1 := weight_pos c.hdm (a := a + 1) am ad
  have hs := weight_succ c.hdm am ad
  rw [e1, e2, e3, e4] at hs
  have q1' := p1 x1; have q2' := p1 x2; have q3' := p1 x3; have q4' := p1 x4
  have hs2 : weight n d m (a + 1) * ((1 + y3) * (1 + y4)) = weight n d m a * ((1 + y1) * (1 + y2)) := by
    have : m * q * (N * (1 - q)) ≠ 0 := by positivity
    apply mul_left_cancel₀ this; linear_combination hs
  have hlog := congrArg Real.log hs2
  rw [Real.log_mul w1.ne' (by positivity), Real.log_mul w0.ne' (by positivity), Real.log_mul q3'.ne' q4'.ne',
    Real.log_mul q1'.ne' q2'.ne'] at hlog
  have l1 := abs_log_sub (x1.trans hX2)
  have l2 := abs_log_sub (x2.trans hX2)
  have l3 := abs_log_sub (x3.trans hX2)
  have l4 := abs_log_sub (x4.trans hX2)
  have sq' : ∀ {y : ℝ}, |y| ≤ X → 2 * y ^ 2 ≤ 2 * X ^ 2 := fun {y} hy => by
    have := pow_le_pow_left₀ (abs_nonneg y) hy 2; rw [sq_abs] at this; linarith
  have hv := v_inv r3
  rw [← hq, ← hqr] at hv
  have hmain : y1 + y2 - y3 - y4 = (2 * h / v r - lam r n m * i / m) + ((α - h) + (β - h)) * (1 / v r) -
      (1 / m * (1 / q) + 1 / N * (1 / (1 - q))) := by
    have : lam r n m * i / m = (i / m + i / N) * (1 / v r) := by unfold lam; rw [← hN]; field_simp
    rw [this, show 2 * h / v r = 2 * h * (1 / v r) by ring, hv, hy1, hy2, hy3, hy4]; ring
  have hvl := v_inv_le r3
  have hv0 := v_pos r3
  have b1 : |((α - h) + (β - h)) * (1 / v r)| ≤ (η * h + η * h) * (2 * r) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / v r)]
    have := abs_add_le (α - h) (β - h)
    gcongr; linarith
  have b2 : 0 ≤ 1 / m * (1 / q) + 1 / N * (1 / (1 - q)) := by positivity
  have b3 : 1 / m * (1 / q) + 1 / N * (1 / (1 - q)) ≤ 3 * r * (η * h) := by
    rw [hqr]
    have : 1 / N ≤ 2 * (η * h) := hN2.trans (by rw [show (2 : ℝ) / m = 2 * (1 / m) by ring]; linarith)
    calc _ ≤ η * h * r + 2 * (η * h) * r := by gcongr
      _ = _ := by ring
  have hX3 : X ^ 2 ≤ r ^ 2 * (12 * h ^ 2 + 12 * (i ^ 2 / m ^ 2) + 12 * (1 / m) ^ 2) := by
    have : i ^ 2 / (m : ℝ) ^ 2 = (|i| / m) ^ 2 := by rw [div_pow, sq_abs]
    rw [hX, mul_pow, this]; gcongr
    exact sq_three _ _ _
  have b4 : h ^ 2 ≤ η * h := by rw [sq]; have := c.hhη; gcongr
  have b5 : (1 / (m : ℝ)) ^ 2 ≤ η * h := by
    have : 1 / (m : ℝ) ≤ 1 := by
      rw [div_le_one m0]; have : (1 : ℝ) ≤ r ^ 2 := by nlinarith only [r3]
      linarith only [hbig, this]
    rw [sq]; calc _ ≤ 1 / (m : ℝ) * 1 := by gcongr
      _ ≤ _ := by linarith
  have b6 : X ^ 2 ≤ r ^ 2 * (24 * (η * h) + 12 * (i ^ 2 / m ^ 2)) := hX3.trans
    (mul_le_mul_of_nonneg_left (by linarith only [b4, b5]) (by positivity))
  have b7 : (r : ℝ) * (η * h) ≤ r ^ 2 * (η * h) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [r3]) (by positivity)
  have b8 : (0 : ℝ) ≤ r ^ 2 * (i ^ 2 / m ^ 2) := by positivity
  have b9 : (0 : ℝ) ≤ r ^ 2 * (η * h) := by positivity
  have hE : 2 * X ^ 2 ≤ 48 * (r ^ 2 * (η * h)) + 24 * (r ^ 2 * (i ^ 2 / m ^ 2)) := by linarith only [b6]
  have hB : |((α - h) + (β - h)) * (1 / v r)| ≤ 4 * (r ^ 2 * (η * h)) := by linarith only [b1, b7]
  have hQ : 1 / m * (1 / q) + 1 / N * (1 / (1 - q)) ≤ 3 * (r ^ 2 * (η * h)) := by linarith only [b3, b7]
  have := four_logs (l1.trans (sq' x1)) (l2.trans (sq' x2)) (l3.trans (sq' x3)) (l4.trans (sq' x4)) hmain hB b2 hQ hE b9 b8
  have e5 : Real.log (weight n d m (a + 1)) - Real.log (weight n d m a) =
      Real.log (1 + y1) + Real.log (1 + y2) - Real.log (1 + y3) - Real.log (1 + y4) := by linarith only [hlog]
  rw [e5]
  exact this.trans (le_of_eq (by ring))

/-- **(8.1)**, upwards -/
theorem log_up {j : ℕ} (hj : (j : ℝ) ≤ m / (16 * r)) : K + j ≤ m ∧ K + j ≤ d ∧
    |Real.log (weight n d m (K + j)) - Real.log (weight n d m K) - (2 * h * j / v r - lam r n m * j ^ 2 / (2 * m))| ≤
      500 * r ^ 2 * (η * h * j + j ^ 3 / m ^ 2) := by
  have m0 := c.m0'
  have η0 := c.η0
  have h0 := c.hh
  have key : ∀ i ≤ j, K + i ≤ m ∧ K + i ≤ d ∧
      |Real.log (weight n d m (K + i)) - Real.log (weight n d m K) - (2 * h * i / v r - lam r n m * i ^ 2 / (2 * m))| ≤
        500 * r ^ 2 * (η * h + j ^ 2 / m ^ 2) * i := by
    intro i
    induction i with
    | zero => intro _; exact ⟨by have := c.hm; have := c.hr; nlinarith, c.hKd, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨-, -, h3⟩ := ih (by omega)
      have hij : (i : ℝ) ≤ j := by exact_mod_cast (by omega : i ≤ j)
      have e : ((K + i : ℕ) : ℝ) - K = i := by push_cast; ring
      obtain ⟨g1, g2, g3⟩ := c.log_ratio (a := K + i) (by rw [e, abs_of_nonneg (by positivity)]; linarith)
      refine ⟨by omega, by omega, ?_⟩
      rw [e] at g3
      rw [show K + (i + 1) = K + i + 1 by omega]
      have g4 : (i : ℝ) ^ 2 / m ^ 2 ≤ j ^ 2 / m ^ 2 := by gcongr
      have g5 : lam r n m / (2 * m) ≤ 100 * r ^ 2 * (η * h) := by
        have h4 := c.lam_le
        have h5 : 1 / (m : ℝ) ≤ η * h := by rw [div_le_iff₀ m0]; have := c.large; linarith
        have r3 := c.r3
        calc lam r n m / (2 * m) = lam r n m * (1 / m) / 2 := by ring
          _ ≤ 6 * r * (η * h) / 2 := by gcongr
          _ ≤ _ := by have : (r : ℝ) * (η * h) ≤ r ^ 2 * (η * h) := by gcongr; nlinarith
                      nlinarith [show (0 : ℝ) ≤ r ^ 2 * (η * h) by positivity]
      have g6 : 0 < lam r n m / (2 * m) := by have := c.lam_pos; positivity
      have g7 : (0 : ℝ) ≤ r ^ 2 * (j ^ 2 / m ^ 2) := by positivity
      have g8 : 400 * r ^ 2 * (η * h + (i : ℝ) ^ 2 / m ^ 2) ≤ 400 * r ^ 2 * (η * h + (j : ℝ) ^ 2 / m ^ 2) := by gcongr
      have e2 : (2 * h * ((i + 1 : ℕ) : ℝ) / v r - lam r n m * ((i + 1 : ℕ) : ℝ) ^ 2 / (2 * m)) =
        (2 * h * i / v r - lam r n m * i ^ 2 / (2 * m)) + (2 * h / v r - lam r n m * i / m) - lam r n m / (2 * m) := by
        push_cast; field_simp; ring
      rw [e2]
      push_cast
      rw [abs_le] at h3 g3 ⊢
      constructor <;> nlinarith
  obtain ⟨a1, a2, a3⟩ := key j le_rfl
  refine ⟨a1, a2, a3.trans (le_of_eq ?_)⟩
  ring

/-- **(8.1)**, downwards -/
theorem log_down {l : ℕ} (hl : (l : ℝ) ≤ m / (16 * r)) (hlK : l ≤ K) :
    |Real.log (weight n d m (K - l)) - Real.log (weight n d m K) - (-(2 * h * l / v r) - lam r n m * l ^ 2 / (2 * m))| ≤
      500 * r ^ 2 * (η * h * l + l ^ 3 / m ^ 2) := by
  have m0 := c.m0'
  have η0 := c.η0
  have h0 := c.hh
  have key : ∀ i ≤ l,
      |Real.log (weight n d m (K - i)) - Real.log (weight n d m K) - (-(2 * h * i / v r) - lam r n m * i ^ 2 / (2 * m))| ≤
        500 * r ^ 2 * (η * h + l ^ 2 / m ^ 2) * i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h3 := ih (by omega)
      have hij : ((i + 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast hi
      have e : ((K - (i + 1) : ℕ) : ℝ) - K = -((i + 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; ring
      obtain ⟨g1, g2, g3⟩ := c.log_ratio (a := K - (i + 1)) (by rw [e, abs_neg, abs_of_nonneg (by positivity)]; linarith)
      rw [e, show K - (i + 1) + 1 = K - i by omega] at g3
      have g4 : (-((i + 1 : ℕ) : ℝ)) ^ 2 / (m : ℝ) ^ 2 ≤ l ^ 2 / m ^ 2 := by rw [neg_sq]; gcongr
      have g5 : lam r n m / (2 * m) ≤ 100 * r ^ 2 * (η * h) := by
        have h4 := c.lam_le
        have h5 : 1 / (m : ℝ) ≤ η * h := by rw [div_le_iff₀ m0]; have := c.large; linarith
        have r3 := c.r3
        calc lam r n m / (2 * m) = lam r n m * (1 / m) / 2 := by ring
          _ ≤ 6 * r * (η * h) / 2 := by gcongr
          _ ≤ _ := by have : (r : ℝ) * (η * h) ≤ r ^ 2 * (η * h) := by gcongr; nlinarith
                      nlinarith [show (0 : ℝ) ≤ r ^ 2 * (η * h) by positivity]
      have g6 : 0 < lam r n m / (2 * m) := by have := c.lam_pos; positivity
      have g7 : (0 : ℝ) ≤ r ^ 2 * (l ^ 2 / m ^ 2) := by positivity
      have g8 : 400 * r ^ 2 * (η * h + (-((i + 1 : ℕ) : ℝ)) ^ 2 / (m : ℝ) ^ 2) ≤
        400 * r ^ 2 * (η * h + (l : ℝ) ^ 2 / m ^ 2) := by gcongr
      have e2 : (-(2 * h * ((i + 1 : ℕ) : ℝ) / v r) - lam r n m * ((i + 1 : ℕ) : ℝ) ^ 2 / (2 * m)) =
        (-(2 * h * i / v r) - lam r n m * i ^ 2 / (2 * m)) -
          (2 * h / v r - lam r n m * (-((i + 1 : ℕ) : ℝ)) / m) + lam r n m / (2 * m) := by
        push_cast; field_simp; ring
      rw [e2]
      push_cast at g3 g8 ⊢
      rw [abs_le] at h3 g3 ⊢
      constructor <;> nlinarith
  exact (key l le_rfl).trans (le_of_eq (by ring))

end Cut
end Last
