module

public import PolygonHulls.Even
public import PolygonHulls.Leading

/-! **The theorems.** Everything is proved, nothing is assumed. Packings, words and scores are defined in `Statement.lean`. -/

@[expose] public section

set_option autoImplicit false
namespace PolygonHulls

/-- **Main theorem.** For every `k ≥ 5` except `k = 6` and every `n ≥ 1`, the largest hull area over all edge-connected
packings of `n` congruent regular `k`-gons exists. It is the largest one over the ordered words of `n - 1` steps without
overlaps. Areas are in units of one cell. -/
theorem maximum (k n : ℕ) (hk : 5 ≤ k) (h6 : k ≠ 6) (hn : 1 ≤ n) :
    ∃ q : ℝ, IsGreatest (wordValues k (n - 1)) q ∧ IsGreatest (values k n) q := by
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨m, rfl⟩ := he.two_dvd
    exact maximum_even (by omega) hn
  · rw [wordValues_odd ho, values_odd]
    exact OddHulls.maximum k n hk ho hn

/-- The maximum over words is a finite one: each `k` and `m` have finitely many values of words. -/
theorem words_finite (k m : ℕ) : (wordValues k m).Finite := wordValues_finite k m

/-- **Even `k = 2 m ≥ 8`.** The maximum is an explicit function of the best step counts. -/
theorem even_maximum (m n : ℕ) (hm : 4 ≤ m) (hn : 1 ≤ n) :
    ∃ q : ℝ, IsGreatest (scores m (n - 1)) q ∧
      IsGreatest (values (2 * m) n) (1 + (halfWidth m * (n - 1 : ℕ) + q) / cellArea (2 * m)) :=
  count_formula hm hn

/-- **Odd `k ≥ 5`.** The maximum is an explicit trigonometric function of the best sorted word with a base. -/
theorem odd_maximum (k n : ℕ) (hk : 5 ≤ k) (ho : Odd k) (hn : 2 ≤ n) :
    ∃ q : ℝ, IsGreatest (pathScores k (n - 1)) q ∧ IsGreatest (values k n) (q / (2 * cellArea k)) :=
  path_formula hk ho hn

/-- **Leading coefficient for odd `k ≥ 5`.** The maximum is `leading k * n ^ 2` with an error of order `n`. -/
theorem odd_leading (k : ℕ) (hk : 5 ≤ k) (ho : Odd k) :
    ∃ B : ℝ, ∀ (n : ℕ) (q : ℝ), 1 ≤ n → IsGreatest (values k n) q → |q - leading k * n ^ 2| ≤ B * n :=
  leading_error hk ho

end PolygonHulls
