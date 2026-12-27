module
public import OneSixteenth.NearAlt.Basic

@[expose] public section


/-! The scalar step for `ent_P1`: for four masses `u_i = y_i⁴`,
`Σ_i u_i^{3/2} + ¼ Σ_{i≠j} (u_i u_j)^{3/4} ≤ 1.048 (Σ u_i)^{3/2}`, by Cauchy–Schwarz and the power
mean (Hölder) bound over pairs, then tangent lines in `s = Σ u_i²`. Stated without fractional
powers: `z·Φ ≤ 1.048 z⁴` whenever `Σ y_i⁴ ≤ z²`. The pair sum runs over all 16 ordered pairs with
the diagonal set to zero, which costs a factor `16^{1/4}`. -/
namespace FangHuang
namespace NA
open Finset

theorem amgm4 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 256 * x^3 * y ≤ (3*x + y)^4 := by
  have e : (3*x + y)^4 - 256 * x^3 * y = (y - x)^2 * (y^2 + 14*x*y + 81*x^2) := by ring
  have : 0 ≤ (y - x)^2 * (y^2 + 14*x*y + 81*x^2) := mul_nonneg (sq_nonneg _) (by positivity)
  linarith

theorem phi_bound {ι : Type*} [DecidableEq ι] (Q : Finset ι) (hQ : Q.card = 4) (y : ι → ℝ)
    (hy : ∀ i, 0 ≤ y i) (z : ℝ) (hz : 0 ≤ z) (hY : ∑ i ∈ Q, y i ^ 4 ≤ z ^ 2) :
    z * (∑ i ∈ Q, ∑ j ∈ Q, (if i = j then y i ^ 6 else y i ^ 3 * y j ^ 3 / 4)) ≤ 131/125 * z^4 := by
  set A := ∑ i ∈ Q, y i ^ 6
  set Y := ∑ i ∈ Q, y i ^ 4
  set s := ∑ i ∈ Q, y i ^ 8
  set w : ι × ι → ℝ := fun p => if p.1 = p.2 then 0 else y p.1 * y p.2
  set T := ∑ p ∈ Q ×ˢ Q, w p ^ 3
  set W2 := ∑ p ∈ Q ×ˢ Q, w p ^ 2
  set W4 := ∑ p ∈ Q ×ˢ Q, w p ^ 4
  have hw0 (p : ι × ι) : 0 ≤ w p := by
    simp only [w]; split
    · rfl
    · exact mul_nonneg (hy _) (hy _)
  have hsplit : ∑ i ∈ Q, ∑ j ∈ Q, (if i = j then y i ^ 6 else y i ^ 3 * y j ^ 3 / 4) = A + T / 4 := by
    have e1 (i j : ι) : (if i = j then y i ^ 6 else y i ^ 3 * y j ^ 3 / 4) =
        (if i = j then y i ^ 6 else 0) + w (i, j) ^ 3 / 4 := by
      simp only [w]; split <;> ring
    simp_rw [e1, sum_add_distrib, sum_ite_eq, ← sum_div]
    rw [sum_congr rfl fun i hi => if_pos hi,
      show T = ∑ i ∈ Q, ∑ j ∈ Q, w (i, j) ^ 3 from sum_product _ _ _]
  rw [hsplit]
  -- Cauchy–Schwarz on the diagonal
  have hA : A ^ 2 ≤ Y * s := by
    have h := sum_mul_sq_le_sq_mul_sq Q (fun i => y i ^ 2) (fun i => y i ^ 4)
    convert h using 2
    · exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  -- the pairs
  have hT0 : 0 ≤ T := sum_nonneg fun p _ => pow_nonneg (hw0 p) 3
  have hW4 : W4 = Y ^ 2 - s := by
    have e (i j : ι) : w (i, j) ^ 4 = y i ^ 4 * y j ^ 4 - (if i = j then y i ^ 8 else 0) := by
      simp only [w]; split
      · next h => subst h; ring
      · ring
    simp only [W4]
    rw [sum_product (s := Q) (t := Q) (f := fun p => w p ^ 4)]
    simp_rw [e, sum_sub_distrib, sum_ite_eq, ← mul_sum, ← sum_mul]
    rw [sum_congr rfl fun i hi => if_pos hi]; simp only [Y, s]; ring
  have hW4' : 0 ≤ W4 := sum_nonneg fun p _ => pow_nonneg (hw0 p) 4
  have c1 : T ^ 2 ≤ W2 * W4 := by
    have h := sum_mul_sq_le_sq_mul_sq (Q ×ˢ Q) w (fun p => w p ^ 2)
    convert h using 2
    · exact sum_congr rfl fun p _ => by ring
    · exact sum_congr rfl fun p _ => by ring
  have c2 : W2 ^ 2 ≤ 16 * W4 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Q ×ˢ Q) (f := fun p => w p ^ 2)
    rw [card_product, hQ] at h
    have e : W4 = ∑ p ∈ Q ×ˢ Q, (w p ^ 2) ^ 2 := sum_congr rfl fun p _ => by ring
    rw [e]; convert h using 2
  have hW2 : 0 ≤ W2 := sum_nonneg fun p _ => sq_nonneg _
  have hT4 : T ^ 4 ≤ 16 * W4 ^ 3 := by
    have : (T^2)^2 ≤ (W2 * W4)^2 := pow_le_pow_left₀ (sq_nonneg _) c1 2
    nlinarith [mul_le_mul_of_nonneg_right c2 (sq_nonneg W4)]
  have hs0 : 0 ≤ s := sum_nonneg fun i _ => by have := hy i; positivity
  have hY0 : 0 ≤ Y := sum_nonneg fun i _ => by have := hy i; positivity
  have hYz : Y ^ 2 ≤ z ^ 4 := by
    have := pow_le_pow_left₀ hY0 hY 2; rw [← pow_mul] at this; exact this
  set t := z ^ 4 - s
  have ht : W4 ≤ t := by rw [hW4]; simp only [t]; linarith
  have ht0 : 0 ≤ t := le_trans hW4' ht
  -- tangent line for the diagonal: `z A ≤ α s + β z⁴`
  have i1 : z * A ≤ 14/25 * s + 9/20 * z^4 := by
    have hA0 : 0 ≤ A := sum_nonneg fun i _ => by have := hy i; positivity
    have : (z * A) ^ 2 ≤ (14/25 * s + 9/20 * z^4) ^ 2 := by
      have k1 : (z * A) ^ 2 ≤ z^2 * (Y * s) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hA (sq_nonneg z)
      have k2 : z^2 * (Y * s) ≤ z^4 * s := by
        have := mul_le_mul_of_nonneg_right hY hs0
        nlinarith [sq_nonneg z]
      nlinarith [sq_nonneg (14/25 * s - 9/20 * z^4), mul_nonneg hs0 (pow_nonneg hz 4)]
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  -- tangent line for the pairs: `z T ≤ 4 (α t + δ z⁴)`
  have i2 : z * T ≤ 4 * (14/25 * t + 19/500 * z^4) := by
    have hR : 0 ≤ 4 * (14/25 * t + 19/500 * z^4) := by positivity
    have hzT : 0 ≤ z * T := mul_nonneg hz hT0
    have key : (z * T) ^ 4 ≤ (4 * (14/25 * t + 19/500 * z^4)) ^ 4 := by
      have k1 : (z * T) ^ 4 ≤ z^4 * (16 * t^3) := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left (hT4.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW4' ht 3) (by norm_num)
      have k2 := amgm4 (14/75 * t) (19/500 * z^4) (by positivity) (by positivity)
      have e : 3 * (14/75 * t) + 19/500 * z^4 = 14/25 * t + 19/500 * z^4 := by ring
      rw [e] at k2
      have : z^4 * (16 * t^3) ≤ 256 * (14/75 * t)^3 * (19/500 * z^4) * 256 := by
        have : 0 ≤ z^4 * t^3 := by positivity
        nlinarith
      nlinarith
    exact (pow_le_pow_iff_left₀ hzT hR (by norm_num)).mp key
  have : z * (A + T/4) = z * A + z * T / 4 := by ring
  rw [this]
  simp only [t] at i2
  linarith

end NA
end FangHuang
