module

public import CancellativeFive.Cauchy

@[expose] public section

/-! Replay of the near-uniform bounds.

`ok` checks, for one integer `m`, rational upward square roots `s` with `X ≤ s²` for
the three radicands of `near_bound` at the row's largest `w` and smallest `p`, and that
the resulting bound is below `t⁵/3125`. `decide +kernel` runs it for every `m` the
variance bounds allow; `row_real` reads a passing check as a real inequality. -/

namespace CancellativeFive.Bounds

/-- Rational upper square root with step `10⁻⁸`. -/
def sqrtUp (x : ℚ) : ℚ := ((Nat.sqrt (x.num.toNat * 10 ^ 16 / x.den) + 1 : ℕ) : ℚ) / 10 ^ 8

/-- Shape of the near-uniform `h`. -/
def hQ (k1 k2 c3 t κ b w : ℚ) : ℚ :=
  ((1/2 - b) / 4) ^ 2 * k1 * w + (1 / κ) * ((b / 6) ^ 2 * k2 * w + b * w ^ 2 / 12
    + c3 * (w / t) ^ 3 / 4)

/-- Data of a support size: `t, κ, b, c_T, B = B₀ − B₁ m, k1, k2, binom(t,3..5)`. -/
structure Data where
  t : ℚ
  κ : ℚ
  b : ℚ
  cT : ℚ
  B0 : ℚ
  B1 : ℚ
  k1 : ℚ
  k2 : ℚ
  c3 : ℚ
  c4 : ℚ
  c5 : ℚ

def X1 (d : Data) (m : ℕ) (w : ℚ) : ℚ := (d.B0 - d.B1 * m) * hQ d.k1 d.k2 d.c3 d.t d.κ d.b w
def X2 (d : Data) (m : ℕ) (w : ℚ) : ℚ := (d.c4 - 5 * m) * (d.c4 * (w / d.t) ^ 4)
def X3 (d : Data) (m : ℕ) (w : ℚ) : ℚ := m * (d.c5 * (w / d.t) ^ 5)

def ok (d : Data) (w p : ℚ) (m : ℕ) : Bool :=
  decide (X1 d m w ≤ sqrtUp (X1 d m w) ^ 2) && decide (X2 d m w ≤ sqrtUp (X2 d m w) ^ 2) &&
  decide (X3 d m w ≤ sqrtUp (X3 d m w) ^ 2) &&
  decide ((m : ℚ) + sqrtUp (X1 d m w) - d.cT * p / 6 + w ^ 2 / 8 + sqrtUp (X2 d m w)
    + 3 / 2 * sqrtUp (X3 d m w) < d.t ^ 5 / 3125)

def d15 : Data := ⟨15, 1, 7/50, 5, 60515, 260, 13, 78, 455, 1365, 3003⟩
def d16 : Data := ⟨16, 2, 1/5, 6, 134400, 420, 14, 91, 560, 1820, 4368⟩

theorem row15a : (List.range 233).all (ok d15 (61/100) (-1/2)) = true := by decide +kernel
theorem row15b : (List.range 233).all (ok d15 (66/100) (-11/100)) = true := by decide +kernel
theorem row15c : (List.range 233).all (ok d15 (69/100) (1/5)) = true := by decide +kernel
theorem row15d : (List.range 233).all (ok d15 (72/100) (2/5)) = true := by decide +kernel
theorem row16 : (List.range 321).all (ok d16 (78/100) (-7/10)) = true := by decide +kernel

/-- The real form of `hQ`. -/
noncomputable def hR (k1 k2 c3 t κ b w : ℝ) : ℝ :=
  ((1/2 - b) / 4) ^ 2 * k1 * w + (1 / κ) * ((b / 6) ^ 2 * k2 * w + b * w ^ 2 / 12
    + c3 * (w / t) ^ 3 / 4)

theorem hR_mono {k1 k2 c3 t κ b w w' : ℝ} (k10 : 0 ≤ k1) (k20 : 0 ≤ k2) (c30 : 0 ≤ c3)
    (ht : 0 < t) (hκ : 0 < κ) (hb : 0 ≤ b) (w0 : 0 ≤ w) (ww : w ≤ w') :
    hR k1 k2 c3 t κ b w ≤ hR k1 k2 c3 t κ b w' := by
  unfold hR
  have a : ((1/2 - b) / 4) ^ 2 * k1 * w ≤ ((1/2 - b) / 4) ^ 2 * k1 * w' :=
    mul_le_mul_of_nonneg_left ww (by positivity)
  have c : (w / t) ^ 3 ≤ (w' / t) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ww ht.le) 3
  have e : w ^ 2 ≤ w' ^ 2 := pow_le_pow_left₀ w0 ww 2
  have k : (b / 6) ^ 2 * k2 * w ≤ (b / 6) ^ 2 * k2 * w' :=
    mul_le_mul_of_nonneg_left ww (by positivity)
  have : (b / 6) ^ 2 * k2 * w + b * w ^ 2 / 12 + c3 * (w / t) ^ 3 / 4
      ≤ (b / 6) ^ 2 * k2 * w' + b * w' ^ 2 / 12 + c3 * (w' / t) ^ 3 / 4 := by
    have := mul_le_mul_of_nonneg_left e hb
    have := mul_le_mul_of_nonneg_left c c30
    linarith
  have := mul_le_mul_of_nonneg_left this (le_of_lt (one_div_pos.mpr hκ))
  linarith

theorem sqrtUp_nonneg (x : ℚ) : 0 ≤ sqrtUp x := by unfold sqrtUp; positivity

theorem sqrt_le_up {X : ℚ} (h : X ≤ sqrtUp X ^ 2) : Real.sqrt (X : ℝ) ≤ (sqrtUp X : ℝ) :=
  Real.sqrt_le_iff.mpr ⟨by exact_mod_cast sqrtUp_nonneg X, by exact_mod_cast h⟩

/-- **Real reading of a passing row.** -/
theorem row_real (d : Data) {w p : ℚ} {M : ℕ} (hok : (List.range (M + 1)).all (ok d w p) = true)
    (ht : 0 < d.t) (hκ : 0 < d.κ) (hb : 0 ≤ d.b) (k10 : 0 ≤ d.k1) (k20 : 0 ≤ d.k2)
    (c30 : 0 ≤ d.c3) (c40 : 0 ≤ d.c4) (c50 : 0 ≤ d.c5) (cT0 : 0 ≤ d.cT)
    {m : ℕ} (hm : m ≤ M) (hB : 0 ≤ (d.B0 : ℝ) - d.B1 * m) (h4 : 0 ≤ (d.c4 : ℝ) - 5 * m)
    {L w' p' : ℝ} (w0 : 0 ≤ w') (ww : w' ≤ w) (pp : (p : ℝ) ≤ p')
    (hL : L ≤ m + Real.sqrt (((d.B0 : ℝ) - d.B1 * m)
          * hR d.k1 d.k2 d.c3 d.t d.κ d.b w') - d.cT * p' / 6 + w' ^ 2 / 8
        + Real.sqrt (((d.c4 : ℝ) - 5 * m) * (d.c4 * (w' / d.t) ^ 4))
        + 3 / 2 * Real.sqrt (m * (d.c5 * (w' / d.t) ^ 5))) :
    L < (d.t : ℝ) ^ 5 / 3125 := by
  have hk := List.all_eq_true.mp hok m (List.mem_range.mpr (by omega))
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
  have r1 := sqrt_le_up k1
  have r2 := sqrt_le_up k2
  have r3 := sqrt_le_up k3
  have k4' := (Rat.cast_lt (K := ℝ)).mpr k4
  push_cast at k4'
  have wq0 : (0 : ℝ) ≤ w := w0.trans ww
  have tR : (0 : ℝ) < d.t := by exact_mod_cast ht
  have e1 : ((X1 d m w : ℚ) : ℝ) = ((d.B0 : ℝ) - d.B1 * m)
      * hR d.k1 d.k2 d.c3 d.t d.κ d.b w := by
    simp only [X1, hQ, hR]; push_cast; ring
  have e2 : ((X2 d m w : ℚ) : ℝ) = ((d.c4 : ℝ) - 5 * m) * (d.c4 * ((w : ℝ) / d.t) ^ 4) := by
    simp only [X2]; push_cast; ring
  have e3 : ((X3 d m w : ℚ) : ℝ) = (m : ℝ) * (d.c5 * ((w : ℝ) / d.t) ^ 5) := by
    simp only [X3]; push_cast; ring
  rw [e1] at r1; rw [e2] at r2; rw [e3] at r3
  have m1 : Real.sqrt (((d.B0 : ℝ) - d.B1 * m) * hR d.k1 d.k2 d.c3 d.t d.κ d.b w')
      ≤ Real.sqrt (((d.B0 : ℝ) - d.B1 * m) * hR d.k1 d.k2 d.c3 d.t d.κ d.b w) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hR_mono (by exact_mod_cast k10)
      (by exact_mod_cast k20) (by exact_mod_cast c30) tR (by exact_mod_cast hκ)
      (by exact_mod_cast hb) w0 ww) hB)
  have q4 : (w' / d.t) ^ 4 ≤ ((w : ℝ) / d.t) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ww tR.le) 4
  have q5 : (w' / d.t) ^ 5 ≤ ((w : ℝ) / d.t) ^ 5 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ww tR.le) 5
  have c4R : (0 : ℝ) ≤ d.c4 := by exact_mod_cast c40
  have c5R : (0 : ℝ) ≤ d.c5 := by exact_mod_cast c50
  have m2 : Real.sqrt (((d.c4 : ℝ) - 5 * m) * (d.c4 * (w' / d.t) ^ 4))
      ≤ Real.sqrt (((d.c4 : ℝ) - 5 * m) * (d.c4 * ((w : ℝ) / d.t) ^ 4)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q4 c4R) h4)
  have m3 : Real.sqrt ((m : ℝ) * (d.c5 * (w' / d.t) ^ 5))
      ≤ Real.sqrt ((m : ℝ) * (d.c5 * ((w : ℝ) / d.t) ^ 5)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q5 c5R)
      (Nat.cast_nonneg _))
  have sq : w' ^ 2 ≤ (w : ℝ) ^ 2 := pow_le_pow_left₀ w0 ww 2
  have cp := mul_le_mul_of_nonneg_left pp (show (0 : ℝ) ≤ d.cT by exact_mod_cast cT0)
  linarith

end CancellativeFive.Bounds
