module

public import CrossUniform.Ranks

@[expose] public section

namespace CrossUniform.Orders
open Finset

def early (a x y : ℕ) (W : ℕ → ℚ) :=
  if x = y then a*W x + (min a x:ℕ)*(W (x+1)-W x) else (a:ℚ)*W x

theorem slot_sum (a x y : ℕ) (W : ℕ → ℚ) :
    ∑ p ∈ range a, W (cutoff x y (p+1)) = early a x y W := by
  induction a with
  | zero => simp [early]
  | succ a ih =>
    rw [sum_range_succ,ih]
    unfold early cutoff
    by_cases h : x = y
    · by_cases he : a+1 ≤ x
      · simp only [h,ite_true,true_and] at *
        rw [ite_eq_left he,min_eq_left he,min_eq_left (by omega : a ≤ y)]
        push_cast; ring
      · simp only [ite_eq_left h, and_iff_right h,ite_eq_right he,min_eq_right (by omega : x ≤ a),
          min_eq_right (by omega : x ≤ a+1)]
        push_cast; ring
    · simp [h,add_mul]

theorem slot_total {m x y : ℕ} (hx : x ≤ m) (W : ℕ → ℚ) :
    ∑ p ∈ range m, W (cutoff x y (p+1)) = total m W x y := by
  rw [slot_sum,early,min_eq_right hx,total,child]

theorem sum_mul (s : Finset ℕ) (f : ℕ → ℚ) (c : ℚ) : (∑ p ∈ s, f p)*c = ∑ p ∈ s, f p*c := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h,sum_insert h,add_mul,ih]

theorem slot_test {m a x y : ℕ} (ha : a ≤ m) (hx : x ≤ m) (W : ℕ → ℚ) (f g : ℚ) :
    (∑ p ∈ range m, W (cutoff x y (p+1)) * (if p < a then f else g)) =
    early a x y W * f + (total m W x y - early a x y W)*g := by
  rw [← slot_total hx,← slot_sum]
  clear hx
  induction m,ha using Nat.le_induction with
  | base =>
    rw [sub_self,zero_mul,add_zero]
    simp only [sum_mul]
    exact sum_congr rfl fun p hp => by rw [ite_eq_left (mem_range.mp hp)]
  | succ m h ih =>
    rw [sum_range_succ,sum_range_succ,ite_eq_right h.not_gt]
    rw [ih]; ring

theorem early_bound {m h a x y : ℕ} {W d : ℕ → ℚ} (hw : Weights m h W d)
    (hh : 0 < h) (ha : 0 < a) (ha' : a+h < m) (hx : x ≤ m) :
    early a x y W ≤ ((a+h:ℕ):ℚ)/m * total m W x y ∧
    (early a x y W = ((a+h:ℕ):ℚ)/m * total m W x y →
      gap m h a (W a) (W (a+1)-W a) = 0) := by
  have hm : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hh' : (0:ℚ) < h := by exact_mod_cast hh
  have hp := hw.positive x (by omega)
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,eq_div_iff hm.ne']
  unfold early total child
  by_cases he : x = y
  · rw [ite_eq_left he,ite_eq_left he]
    have hd := hw.inc hx
    have hr : Ratio m h x (W x) (W (x+1)-W x) := by
      by_cases h' : 0 < x ∧ x+h < m
      · exact hw.ratio x h'.1 h'.2
      apply automatic hm hh' hp hd (Nat.cast_nonneg _)
      rcases eq_zero_or_pos x with h0|h0
      · exact Or.inl (by simp [h0])
      · right
        apply sub_le_iff_le_add.mpr
        exact_mod_cast (by omega : m ≤ x+h)
    have hs := slot (a := (a:ℚ)) hm hh' (by exact_mod_cast ha)
      (by exact_mod_cast ha') (by exact_mod_cast hx) hp hd hr
    rw [mul_comm (_ + _) (m:ℚ)]
    push_cast
    refine ⟨hs.1,fun h' => ?_⟩
    have heq := (hs.2 h').1
    have ex : x = a := by exact_mod_cast heq
    clear he
    subst x
    exact sub_eq_zero.mpr (hs.2 h').2.symm
  · rw [ite_eq_right he,ite_eq_right he]
    push_cast
    have hpos := mul_pos (mul_pos hm hh') hp
    constructor
    · linarith
    · intro h'; exfalso; linarith

end CrossUniform.Orders
