module

public import FranklWangUniform.Certificate
public import Mathlib.Tactic

@[expose] public section

namespace FranklWangUniform

/-- The factor in the model ratio increment decreases as the complementary
rank increases. This proves the comparison by cross multiplication. -/
theorem ratio_factor_antitone {x y a b : ℚ}
    (hx : 0 < x) (hxy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hax : a ≤ x) (hby : b ≤ y) :
    y / ((y + a) * (y + b)) ≤ x / ((x + a) * (x + b)) := by
  have hy := hx.trans_le hxy
  have hdenx : 0 < (x + a) * (x + b) :=
    mul_pos (add_pos_of_pos_of_nonneg hx ha) (add_pos_of_pos_of_nonneg hx hb)
  have hdeny : 0 < (y + a) * (y + b) :=
    mul_pos (add_pos_of_pos_of_nonneg hy ha) (add_pos_of_pos_of_nonneg hy hb)
  have hprod : a * b ≤ x * y := mul_le_mul hax hby hb hx.le
  have hm := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hprod)
  exact (div_le_div_iff₀ hdeny hdenx).mpr (by nlinarith only [hm])


open Finset

/-- Ordinary falling products in the expressions (R_i=B_i/B_0). -/
def falling (a : ℚ) (j : ℕ) : ℚ := ∏ u ∈ range j, (a - u)

theorem scaledFall_eq (a : ℚ) (j : ℕ) : scaledFall (25 * a) j = 25^j * falling a j := by
  unfold scaledFall falling
  rw [← show (∏ _u ∈ range j, (25 : ℚ)) = 25^j by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro _ _
  ring

/-- The 88 checks imply the normalized model ratio inequality at the rational
comparison point (d_0). Positivity of the denominator is explicit. -/
theorem ratio_at_comparison_point {t i L l : ℕ}
    (hr : (t, i, L) ∈ certificateRows) (hl : L ≤ l) (hi : i ≤ l - 1) :
    let d₀ := (32 * (l : ℚ) + 4) / 25
    let rate : ℚ := if t = 2 then 1 / 4 else 9 / 10
    (∑ b ∈ range (i + 1), ((t + 2 * i).choose b : ℚ) * falling (l - 1) (2 * i - b) *
      falling d₀ b) / falling (d₀ + l - 1) (2 * i) < 1 + rate * l / (l + 2) := by
  dsimp only
  have hh : (0 : ℚ) < ((ratioPolynomial t i (l : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast certificate_positive hr hl
  have heval (t i : ℕ) (a : ℤ) :
      ((ratioPolynomial t i a : ℤ) : ℚ) = ratioPolynomial t i (a : ℚ) := by
    unfold ratioPolynomial scaledFall
    split_ifs <;> norm_num
  rw [heval] at hh
  norm_cast at hh
  let d₀ : ℚ := (32 * (l : ℚ) + 4) / 25
  let f : ℚ := if t = 2 then 4 else 10
  let c : ℚ := if t = 2 then 5 else 19
  let N : ℚ := ∑ b ∈ range (i + 1), ((t + 2 * i).choose b : ℚ) * falling (l - 1) (2 * i - b) *
      falling d₀ b
  let D : ℚ := falling (d₀ + l - 1) (2 * i)
  have hden : 0 < D := by
    apply prod_pos
    intro u hu
    have hu' : u + 1 ≤ 2 * i := mem_range.mp hu
    have hul : (u : ℚ) + 1 ≤ 2 * l := by exact_mod_cast (show u + 1 ≤ 2 * l by omega)
    have hl0 : (0 : ℚ) ≤ l := by positivity
    dsimp [d₀]
    linarith
  have hN :
      (∑ b ∈ range (i + 1), ((t + 2 * i).choose b : ℚ) *
        scaledFall (25 * ((l : ℚ) - 1)) (2 * i - b) * scaledFall (32 * (l : ℚ) + 4) b) =
      25^(2 * i) * N := by
    rw [mul_sum]
    apply sum_congr rfl
    intro b hb
    have hbi : b ≤ 2 * i := by have := mem_range.mp hb; omega
    rw [show (32 * (l : ℚ) + 4) = 25 * d₀ by dsimp [d₀]; ring, scaledFall_eq, scaledFall_eq]
    have hpow : (25 : ℚ)^(2 * i - b) * 25^b = 25^(2 * i) := by
      rw [← pow_add, Nat.sub_add_cancel hbi]
    rw [← hpow]
    ring
  have hD :
      scaledFall (32 * (l : ℚ) + 4 + 25 * ((l : ℚ) - 1)) (2 * i) = 25^(2 * i) * D := by
    rw [show 32 * (l : ℚ) + 4 + 25 * ((l : ℚ) - 1) = 25 * (d₀ + l - 1) by dsimp [d₀]; ring,
      scaledFall_eq]
  have hval : ratioPolynomial t i (l : ℚ) =
      25^(2 * i) * ((c * l + 2 * f) * D - f * (l + 2) * N) := by
    unfold ratioPolynomial
    dsimp only
    rw [hN, hD]
    change (c * l + 2 * f) * (25^(2*i) * D) - f * (l + 2) * (25^(2*i) * N) = _
    ring
  rw [hval] at hh
  have hval' : 0 < (c * l + 2 * f) * D - f * (l + 2) * N :=
    pos_of_mul_pos_right hh (by positivity)
  have hf : 0 < f := by dsimp [f]; split_ifs <;> norm_num
  have hfL : 0 < f * ((l : ℚ) + 2) := by positivity
  have h₁ : N < (c * l + 2 * f) / (f * (l + 2)) * D := by
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ hfL).mpr
    nlinarith only [hval']
  change N / D < _
  apply (div_lt_iff₀ hden).mpr
  convert h₁ using 2
  dsimp [c, f]
  split_ifs <;> field_simp <;> ring

end FranklWangUniform
