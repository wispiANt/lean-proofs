module

public import Myers.SparseBase

@[expose] public section

namespace Myers.K7.Spr
open Finset Rect
variable {s h m : ℕ} (c : Conditions s h m) (o : Bool)

private theorem coeff_le (s i : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    coeff o s x i ≤ min x (R s i) := by
  cases o
  · change dl s x i ≤ _
    cases i with
    | zero => exact le_rfl
    | succ i => rw [dl]; exact sub_le_self _ (le_min hx (by positivity))
  exact le_rfl

private theorem wings (s h m : ℕ) (hm : m ≤ h) (x : ℚ) :
    (∑ i ∈ range (h+1), if i < m then (R s i : ℚ)*x else 0) = C s m * x := by
  rw [← sum_filter,show (range (h+1)).filter (· < m) = range m by
    ext i; simp; omega,← sum_mul,C,Nat.cast_sum]

include c

private theorem Z_wings (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Z o s h x y ≤ C s m * (x+y) + (if h=2*m then
      min x (W s m)*min y (W s m) else 2*x*y) := by
  let f (i : ℕ) :=
    (if i < m then (R s i : ℚ)*y else 0) + (if h-i < m then (R s (h-i) : ℚ)*x else 0)
  let g (i : ℕ) :=
    (if i = m then (if h=2*m then min x (W s m)*min y (W s m) else x*y) else 0) +
    (if i = m+1 then (if h=2*m then 0 else x*y) else 0)
  have hm := c.hm
  have hlo := c.lo
  have hhi := c.hi
  rw [Z_sum]
  refine le_trans (b := ∑ i ∈ range (h+1), (f i + g i)) (sum_le_sum ?_) ?_
  · intro i hi
    have hi := mem_range.mp hi
    have hw := Wpos s m
    have hmx : 0 ≤ min x (R s i) := le_min hx (by positivity)
    have hmy : 0 ≤ min y (R s (h-i)) := le_min hy (by positivity)
    refine (mul_le_mul_of_nonneg_right (coeff_le o s i x hx) hmy).trans ?_
    by_cases hl : i < m
    · refine le_trans (mul_le_mul (min_le_right _ _) (min_le_left _ _) hmy (by positivity)) ?_
      unfold f g
      rw [ite_eq_left hl]
      exact le_trans (le_add_of_nonneg_right (by split <;> positivity))
        (le_add_of_nonneg_right (by split_ifs <;> positivity))
    by_cases hr : h-i < m
    · rw [mul_comm]
      refine le_trans (mul_le_mul (min_le_right _ _) (min_le_left _ _) hmx (by positivity)) ?_
      unfold f g
      rw [ite_eq_left hr]
      exact le_trans (le_add_of_nonneg_left (by split <;> positivity))
        (le_add_of_nonneg_right (by split_ifs <;> positivity))
    unfold f g
    rw [ite_eq_right hl,ite_eq_right hr,zero_add,zero_add]
    rcases show i=m ∨ i=m+1 by omega with e | e
    · rw [ite_eq_left e,ite_eq_right (by omega : i ≠ m+1),add_zero]
      split
      · rw [e,show h-m=m by omega]; exact le_rfl
      · exact mul_le_mul (min_le_left _ _) (min_le_left _ _) hmy hx
    · rw [ite_eq_right (by omega : i ≠ m),ite_eq_left e,
        ite_eq_right (by omega : h ≠ 2*m),zero_add]
      exact mul_le_mul (min_le_left _ _) (min_le_left _ _) hmy hx
  · unfold f g
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,wings s h m c.sm,
      show (∑ i ∈ range (h+1), if h-i < m then (R s (h-i):ℚ)*x else 0) = C s m*x by
        simpa only [Nat.add_sub_cancel] using
          (sum_range_reflect (fun j => if j < m then (R s j : ℚ)*x else 0) (h+1)).trans
            (wings s h m c.sm x)]
    simp only [sum_ite_eq',mem_range,ite_eq_left (show m < h+1 by omega),
      ite_eq_left (show m+1 < h+1 by omega)]
    split <;> linarith

theorem C_small {i : ℕ} (hi : i ≤ m) : (C s i : ℚ) ≤ B s i / 16 := by
  have h1 : 16*(i:ℚ) ≤ s := by exact_mod_cast (by have := c.big; omega : 16*i ≤ s)
  rw [C_eq]
  have := Bpos s i
  field_simp
  linarith

theorem z_bound {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    z o s h m x y ≤ (if h=2*m then min x 1*min y 1 else 2*x*y) + (x+y)/16 := by
  have hw := Wpos s m
  have hv := Vpos o s m
  let k := if h=2*m then min x 1*min y 1 else 2*x*y
  have hk : 0 ≤ k := by unfold k; split <;> positivity
  have e := Z_wings c o (x * W s m) (y * W s m) (by positivity) (by positivity)
  have em (a : ℚ) : min (a * W s m) (W s m) = min a 1 * W s m := by
    rw [min_mul_of_nonneg _ _ hw.le,one_mul]
  rw [em,em] at e
  rw [z,div_le_iff₀ (area_pos _ _ _)]
  refine le_trans e ?_
  calc
    _ ≤ W s m / 16 * (x*W s m + y*W s m) + k * W s m ^ 2 := by
      apply add_le_add (mul_le_mul_of_nonneg_right (C_small c le_rfl) (by positivity))
      unfold k
      split <;> exact le_of_eq (by ring)
    _ = (k+(x+y)/16)*(W s m*W s m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_V _ _ _) hw.le)
      (add_nonneg hk (by positivity))

end Myers.K7.Spr
