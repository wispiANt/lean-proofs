module

public import FixedProof.Numbers
public import FixedProof.Last.Cut

@[expose] public section

namespace Last

theorem range_two_width {r : ℕ} {x : Data r} {m K : ℕ} {η : ℝ}
    {F : Finset (Finset (Fin x.n))} (c : Cut r x.n x.t x.u x.d m K x.h η F) :
    x.w ≤ 2 * m ∧ (m : ℝ) ≤ 2 * x.w := by
  have rh : 0 < (r : ℝ) * x.h := mul_pos (by linarith [c.r3]) x.h_pos
  constructor
  · refine le_of_mul_le_mul_left ?_ rh
    calc
      (r * x.h) * x.w = x.t := x.t_eq.symm
      _ ≤ (1 + η) * (r * x.h) * m := c.t_le
      _ = (r * x.h) * ((1 + η) * m) := by ring
      _ ≤ (r * x.h) * (2 * m) := by gcongr; linarith [c.η1]
  · refine le_of_mul_le_mul_left ?_ rh
    calc
      (r * x.h) * m ≤ (r * x.h) * ((2 * (1 - η)) * m) := by
        apply mul_le_mul_of_nonneg_left _ rh.le
        have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (1 - η) by linarith [c.η1])
          (Nat.cast_nonneg m)
        simpa only [one_mul] using h
      _ = 2 * ((1 - η) * (r * x.h) * m) := by ring
      _ ≤ 2 * x.t := by gcongr; exact c.t_ge
      _ = (r * x.h) * (2 * x.w) := by rw [x.t_eq]; ring

/-- The precision of an admissible cut relative to the reference width.
This translates the nearby-prefix condition in Theorem 56. -/
theorem relative_width_of_cut {r : ℕ} {x : Data r} {m K : ℕ} {η : ℝ}
    {F : Finset (Finset (Fin x.n))} (c : Cut r x.n x.t x.u x.d m K x.h η F) :
    |(m : ℝ) / x.w - 1| ≤ 2 * η := by
  have rh : 0 < (r : ℝ) * x.h := mul_pos (by linarith [c.r3]) x.h_pos
  have h : |x.w - m| ≤ η * m := by
    refine le_of_mul_le_mul_left ?_ rh
    have t := c.tm
    rw [x.t_eq] at t
    have he : (r * x.h) * x.w / m - r * x.h =
        (r * x.h) * (x.w - m) / m := by field_simp [c.m0'.ne']
    rw [he, abs_div, abs_mul, abs_of_pos c.m0', abs_of_pos rh,
      div_le_iff₀ c.m0'] at t
    nlinarith only [t]
  calc
    |(m : ℝ) / x.w - 1| = |x.w - m| / x.w := by
      rw [show (m : ℝ) / x.w - 1 = ((m : ℝ) - x.w) / x.w by
        field_simp [x.w_pos.ne'], abs_div, abs_of_pos x.w_pos, abs_sub_comm]
    _ ≤ η * m / x.w := div_le_div_of_nonneg_right h x.w_pos.le
    _ ≤ 2 * η := by
      rw [div_le_iff₀ x.w_pos]
      have e := mul_le_mul_of_nonneg_left (range_two_width c).2 c.η0.le
      linarith only [e]

/-- Hole and repeat densities for the finite form of Lemma 58(b).
Replacing t by t-1 costs one reciprocal side size. -/
theorem tilt_densities_of_cut {r n t u d m K : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (c : Cut r n t u d m K h η F) :
    let δ := η * (r * h) + 1 / (m : ℝ) + 1 / (n - m : ℕ)
    |((t - 1 : ℕ) : ℝ) / m - r * h| ≤ δ ∧
      |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - r * h| ≤ δ := by
  have tsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub c.ht, Nat.cast_one]
  have usub : ((u + t - 1 : ℕ) : ℝ) = (t : ℝ) + u - 1 := by
    rw [Nat.cast_sub (by have := c.ht; omega), Nat.cast_add, Nat.cast_one, add_comm (u : ℝ)]
  have m0 := c.m0'.le
  have N0 : (0 : ℝ) ≤ (n - m : ℕ) := Nat.cast_nonneg _
  have hm : 0 ≤ 1 / (m : ℝ) := one_div_nonneg.mpr m0
  have hN : 0 ≤ 1 / ((n - m : ℕ) : ℝ) := one_div_nonneg.mpr N0
  dsimp only
  constructor
  · rw [tsub, sub_div, sub_right_comm]
    have h := abs_sub_le (t / (m : ℝ) - r * h) 0 (1 / (m : ℝ))
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hm] at h
    linarith only [h, c.tm, hN]
  · rw [usub, sub_div, sub_right_comm]
    have h := abs_sub_le (((t : ℝ) + u) / ((n - m : ℕ) : ℝ) - r * h) 0
      (1 / ((n - m : ℕ) : ℝ))
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hN] at h
    rw [c.N_cast] at h ⊢
    linarith only [h, c.tN, hm]

theorem range_two_drift {r : ℕ} (hr : 3 ≤ r) {x : Data r} {X : ℝ}
    (_X1 : 1 ≤ X) (Xt : X ^ 16 = x.t) (hw : X ^ 36 ≤ x.w)
    {m : ℕ} (hm : (m : ℝ) ≤ 2 * x.w) : x.h * √(m : ℝ) * X ^ 2 ≤ 2 := by
  have rw0 : 0 < √x.w := Real.sqrt_pos.mpr x.w_pos
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have sx : X ^ 18 ≤ √x.w := by
    apply Real.le_sqrt_of_sq_le
    rwa [← pow_mul]
  have sm : √(m : ℝ) ≤ 2 * √x.w := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt x.w_pos.le]
    linarith [x.w_pos]
  have hx : x.h * √x.w * X ^ 2 ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ rw0
    calc
      x.h * √x.w * X ^ 2 * √x.w = x.h * (√x.w) ^ 2 * X ^ 2 := by ring
      _ = x.h * x.w * X ^ 2 := by rw [Real.sq_sqrt x.w_pos.le]
      _ ≤ (r * x.h * x.w) * X ^ 2 := by
        have h := mul_le_mul_of_nonneg_right r1 x.h_pos.le
        rw [one_mul] at h
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h x.w_pos.le) (sq_nonneg X)
      _ = X ^ 18 := by rw [← x.t_eq, ← Xt, ← pow_add]
      _ ≤ 1 * √x.w := by simpa using sx
  calc
    x.h * √(m : ℝ) * X ^ 2 ≤ x.h * (2 * √x.w) * X ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sm x.h_pos.le) (sq_nonneg X)
    _ = 2 * (x.h * √x.w * X ^ 2) := by ring
    _ ≤ 2 := by linarith

end Last
