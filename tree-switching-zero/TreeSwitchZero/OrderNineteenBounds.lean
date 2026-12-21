module

public import TreeSwitchZero.EnumerationScore

@[expose] public section


/-! Two-sided score estimates via the rooted matching recurrence.
After division by x^n, the linear correction in x⁻² counts edges.
For the quadratic correction use the maximum number of disjoint
edge pairs, attained on the path. -/
namespace TreeSwitchZero.Enumeration.Nineteen
open Shape

def eps : ℚ := 1/1000000
def edges (n : ℕ) : ℚ := n - (1 : ℚ)
def left (n : ℕ) : ℚ := ((n - 2 : ℕ) : ℚ)
def pairs (n : ℕ) : ℚ := left n * (left n - 1) / 2

lemma left_le (n : ℕ) (hn : 0 < n) : left n ≤ edges n := by
  unfold left edges
  rw [← Nat.cast_one (R := ℚ),← Nat.cast_sub hn]
  exact_mod_cast Nat.sub_le_sub_left (by decide : 1 ≤ 2) n

lemma pairs_shift (n : ℕ) (hn : 0 < n) : pairs n + left n = edges n * (edges n - 1) / 2 := by
  unfold pairs left edges
  by_cases h : n = 1
  · norm_num [h]
  rw [Nat.cast_sub (show 2 ≤ n by omega)]
  push_cast
  ring

lemma pairs_nonneg (n : ℕ) : 0 ≤ pairs n := by
  by_cases h : n ≤ 2
  · simp [pairs,left,Nat.sub_eq_zero_of_le h]
  have h1 : 1 ≤ left n := by
    unfold left
    exact_mod_cast (show 1 ≤ n - 2 by omega)
  unfold pairs
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)

lemma shift_fork (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    pairs (a+b) = pairs a + pairs b + edges a * edges b + left a + left b := by
  have h : left (a+b) = edges a + edges b := by
    unfold left edges
    rw [Nat.cast_sub (show 2 ≤ a + b by omega)]
    push_cast
    ring
  rw [show pairs (a+b) = _ from rfl, pairs, h]
  linear_combination -(pairs_shift a ha) - (pairs_shift b hb)

lemma positive_lower (a : ℕ) (h : a ≤ 19) : 0 ≤ 1 - edges a * eps := by
  have h' : (a : ℚ) ≤ 19 := by exact_mod_cast h
  unfold edges eps
  linarith

structure Bounds (n : ℕ) (u v : ℚ) : Prop where
  lo : 1 - edges n * eps ≤ u
  hi : u ≤ 1 - edges n * eps + pairs n * eps ^ 2
  cap : u ≤ 1
  coLo : 1 - left n * eps ≤ v
  coCap : v ≤ 1

lemma mul_lower {u v a b : ℚ} (hu : 1 - a * eps ≤ u) (hv : 1 - b * eps ≤ v)
    (uc : u ≤ 1) (vc : v ≤ 1) : 1 - (a + b) * eps ≤ u * v := by
  linarith [mul_nonneg (sub_nonneg.mpr uc) (sub_nonneg.mpr vc)]

private lemma product_cap {a b : ℚ} (h : a ≤ 1) (k : 0 ≤ b) (j : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right h k).trans (by simpa using j)

lemma combine {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a + b ≤ 19)
    {u v s t : ℚ} (h : Bounds a u v) (k : Bounds b s t) :
    Bounds (a+b) (u*s - eps*(v*t)) (u*t) := by
  have he : 0 < eps := by norm_num [eps]
  have hl := positive_lower a (by omega)
  have hr := positive_lower b (by omega)
  have hu := hl.trans h.lo
  have hs := hr.trans k.lo
  have hv := hl.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_right
    (left_le a ha) he.le) 1).trans h.coLo)
  have ht := hr.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_right
    (left_le b hb) he.le) 1).trans k.coLo)
  have ec : edges (a+b) = edges a + edges b + 1 := by simp [edges]; ring
  have lc : left (a+b) = edges a + edges b := by
    unfold left edges
    rw [Nat.cast_sub (show 2 ≤ a+b by omega)]
    push_cast
    ring
  have ub : 1 - edges a * eps ≤ 1 := h.lo.trans h.cap
  constructor
  · rw [ec]
    have upper := product_cap h.coCap ht k.coCap
    linarith [mul_lower h.lo k.lo h.cap k.cap, mul_le_mul_of_nonneg_left upper he.le]
  · rw [ec, shift_fork a b ha hb]
    have B := mul_le_mul_of_nonneg_left
      (mul_lower h.coLo k.coLo h.coCap k.coCap) he.le
    have U := mul_le_mul_of_nonneg_right h.hi hs
    have S := mul_le_mul_of_nonneg_left k.hi hl
    have P := mul_le_mul_of_nonneg_left k.cap (mul_nonneg (pairs_nonneg a) (sq_nonneg eps))
    have Q := mul_le_mul_of_nonneg_right ub (mul_nonneg (pairs_nonneg b) (sq_nonneg eps))
    linarith only [B,U,S,P,Q]
  · exact (sub_le_self _ (mul_nonneg he.le (mul_nonneg hv ht))).trans
      (product_cap h.cap hs k.cap)
  · rw [lc]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (add_le_add_right (left_le b hb) (edges a)) he.le) 1).trans
      (mul_lower h.lo k.coLo h.cap k.coCap)
  · exact product_cap h.cap ht k.coCap

theorem bounds (t : Shape) (ht : order t ≤ 19) :
    Bounds (order t) ((score (1000 : ℚ) t).1 / 1000 ^ order t)
      (1000 * (score (1000 : ℚ) t).2 / 1000 ^ order t) := by
  induction t with
  | tip => constructor <;> norm_num [score,order,edges,left,pairs]
  | fork a b ia ib =>
    rw [order] at ht
    have h := combine (positive a) (positive b) ht (ia (by omega)) (ib (by omega))
    simp only [order, score, pow_add]
    convert h using 1 <;> (try unfold eps) <;> field_simp; ring

end TreeSwitchZero.Enumeration.Nineteen
