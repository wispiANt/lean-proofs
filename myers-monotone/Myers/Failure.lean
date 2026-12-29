module

public import Myers.Rounding
public import Myers.Eight

@[expose] public section

namespace Myers.Three
open Sampling Finset

theorem strict_bounds {n m s b p r t : ℚ} (hn : 37 ≤ n)
    (hl : s+11*p = 24*m + 6*r + 6*n)
    (hm : 648*m ≤ n^4-18*n^3+111*n^2-262*n-480)
    (ht : 9*t-9*b/4 ≤ 2*n^3-24*n^2+186*n+160) :
    f (s/n^4-1/27-b/n^4/8) (6*(r/n^3-1/9)+(2/9-t/n^3)/2)
      (7/10+11*(p/n^2-1/3)) (1/n) < 0 ∧
    f (s/n^4-1/27) (6*(r/n^3-1/9)) (11*(p/n^2-1/3)-4/9) (1/n) < 0 := by
  have hn' : 0 < n := by linarith
  have hsq := mul_nonneg (sub_nonneg.mpr hn) hn'.le
  constructor <;> unfold f <;> field_simp <;> linarith

variable {n : ℕ} (π : Equiv.Perm (Fin n))

def P : ℚ := (pairSum (colour π) : ℚ)/n^2
def R : ℚ := (tripleSum (colour π) true : ℚ)/n^3
def T : ℚ := (tripleSum (colour π) false : ℚ)/n^3
def B : ℚ := (quadSum (colour π) false : ℚ)/n^4
def D : ℚ := ((quadSum (colour π) true : ℚ) + quadSum (colour π) false)/n^4-1/27
def L : ℚ := D π - B π/8
def H : ℚ := 6*(R π-1/9)+(2/9-T π)/2
abbrev Certified := Rows (P π) (L π) (H π) (D π) (R π-1/9)

theorem pair_formula : pairSum (colour π) = n + 2 * (tot (Red π) 1 univ : ℤ) := by
  rw [pairSum_eq, red_mass π (by decide)]
  have h0 : tot (Red π) 0 univ = n := by simp [tot, ch]
  simp [sum_range_succ, onto_table.1, onto_table.2.1, h0, mul_comm]

theorem probability_bounds (hn : 37 ≤ n) (hr : n%3 ≠ 0)
    (he : 2 * tot (Red π) 1 univ ≤ n.choose 2)
    (hm : monoCount π 4 < F 3 n) : 1/3 ≤ P π ∧ P π ≤ 13/25 := by
  obtain ⟨h1,h2⟩ := four_moments _ (colour_sym π)
  have h := range_lower hn hr hm (pair_formula π) (loops π) h1 h2
  have hn' : (37:ℚ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℚ) < n := by linarith
  have hb : (n:ℚ)^2 ≤ 3*(pairSum (colour π) : ℚ) := by exact_mod_cast h
  have hu : 4*tot (Red π) 1 univ ≤ n*(n-1) := by
    rw [← Nat.two_mul_choose_two]; omega
  have hu' : 4*(tot (Red π) 1 univ : ℚ) ≤ n*((n:ℚ)-1) := by
    have hcast : (n:ℚ)-1 = ((n-1:ℕ):ℚ) := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast]
    exact_mod_cast hu
  have he' : (pairSum (colour π) : ℚ) = n+2*(tot (Red π) 1 univ : ℚ) := by
    exact_mod_cast pair_formula π
  unfold P
  constructor <;> field_simp <;> nlinarith

theorem exclude_large (hn : 37 ≤ n) (hr : n%3 ≠ 0)
    (he : 2 * tot (Red π) 1 univ ≤ n.choose 2)
    (htri : tot (Blue π) 2 univ ≤ tot (Blue π) 3 univ + triangleCap (n/3) (n%3))
    (rows : Certified π) : F 3 n ≤ monoCount π 4 := by
  by_contra! hm
  obtain ⟨h1,h2⟩ := probability_bounds π hn hr he hm
  have hn' : (37:ℚ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℚ) < n := by linarith
  have hl := congrArg (Int.cast : ℤ → ℚ) (loops π)
  push_cast at hl
  have ht : 9*(tripleSum (colour π) false : ℚ)-9*(quadSum (colour π) false : ℚ)/4 ≤
      2*(n:ℚ)^3 - 24*n^2 + 186*n + 160 := by
    rw [tripleSum_eq, quadSum_eq, blue_mass π (by decide), blue_mass π (by decide),
      onto_table.2.2.2.2.1, onto_table.2.2.2.2.2.2.2.2]
    have h : 54*(tot (Blue π) 2 univ : ℚ)-54*(tot (Blue π) 3 univ : ℚ) ≤
        2*(n:ℚ)^3 - 24*n^2 + 186*n + 160 := by exact_mod_cast triangle_rounding hn hr htri
    norm_num
    linarith
  obtain ⟨hs,hi'⟩ := strict_bounds hn' hl (by exact_mod_cast rounding hn hr hm) ht
  exact rows.exclude h1 h2 (by positivity) (by unfold hi; exact one_div_le_one_div_of_le (by norm_num) hn') hs hi'

end Myers.Three
