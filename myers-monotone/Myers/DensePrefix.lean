module

public import Myers.DenseBase

@[expose] public section

namespace Myers.K7
open Finset

private theorem square_add {x y u v c : ℚ} (hu : 0 < u) (hv : 0 < v)
    (hx : x^2 ≤ u^2*c) (hy : y^2 ≤ v^2*c) : (x+y)^2 ≤ (u+v)^2*c := by
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  linarith only [sq_nonneg (v*x-u*y),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ v*(u+v) by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ u*(u+v) by positivity)]

def prefixR (s m : ℕ) (c : ℚ) := ∑ i ∈ range (m+1), min c (B s i)

theorem prefix_square (s m : ℕ) {c : ℚ} (hc : 0 ≤ c) :
    (((s:ℚ)+1)*prefixR s m c)^2 ≤
      (2*((m:ℚ)+s+1))^2*(c*B s m) := by
  have aux (i) : (((s:ℚ)+1)*min c (B s i))^2 ≤ ((s:ℚ)+1)^2*(c*B s i) := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hc (Bpos _ _).le) hc
  induction m with
  | zero =>
    simp only [prefixR,sum_range_one,Nat.cast_zero,zero_add]
    exact (aux 0).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg ((s:ℚ)+1)] : ((s:ℚ)+1)^2 ≤ (2*(s+1:ℚ))^2)
      (mul_nonneg hc (Bpos _ _).le))
  | succ m ih =>
    rw [show prefixR s (m+1) c = prefixR s m c + min c (B s (m+1)) from sum_range_succ _ _,
      mul_add,Nat.cast_succ,show 2*((m:ℚ)+1+s+1) = (2*m+s+3:ℚ)+(s+1:ℚ) by ring]
    apply square_add (by positivity) (by positivity) _ (aux (m+1))
    apply ih.trans
    rw [B_succ,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hk : (2*((m:ℚ)+s+1))^2*(m+1:ℚ) ≤ (2*m+s+3:ℚ)^2*(m+s+1:ℚ) := by
      have h₁ : 4*((m:ℚ)+s+1)*(m+1:ℚ) ≤ (2*m+s+3:ℚ)^2 := by
        nlinarith [sq_nonneg (s:ℚ)]
      linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (m:ℚ)+s+1 by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg hc (Bpos s m).le)]
