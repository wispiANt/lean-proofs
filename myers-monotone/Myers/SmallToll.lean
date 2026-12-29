module

public import Myers.SmallCount

@[expose] public section

/-! The local toll pays both the triangular bound
and a second bound linear in the pair counts. The second bound eliminates
the need to classify orderings in the exceptional singleton cases. -/
open Finset Myers.Retain
namespace Myers.Small
variable {n : ℕ}
variable (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]

theorem previous (v : Fin n) (f : ℕ → ℕ)
    (h : ∀ x y, x < y ↔ r x y ∨ s x y) (hd : ∀ x y, r x y → s x y → False) :
    (∑ x ∈ pred r v, f x.val) + (∑ x ∈ pred s v, f x.val) =
      ∑ i ∈ range v.val, f i := by
  have dis : Disjoint (pred r v) (pred s v) := disjoint_filter.mpr fun x _ => hd x v
  have union : pred r v ∪ pred s v = Iio v := by
    ext x; simp [pred,h]
  have im : (Iio v).image Fin.val = range v.val := by
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Fin.lt_def.mp (mem_Iio.mp hx))
    · intro hi
      have hx := mem_range.mp hi
      exact mem_image.mpr ⟨⟨i,hx.trans v.isLt⟩, mem_Iio.mpr (Fin.lt_def.mpr hx),rfl⟩
  rw [← sum_union dis,union,← im, sum_image Fin.val_injective.injOn]

theorem small_rank (v : Fin n) (m : ℕ)
    (h : ∀ x, num r x ≤ x.val) (hm : m ≤ num r v) :
    (∑ x ∈ pred s v, (m-x.val)) ≤ toll r s v :=
  sum_le_sum fun x _ => by have := h x; omega

theorem large_rank (v : Fin n) :
    num r v * num s v ≤ toll r s v + ∑ x ∈ pred s v, num r x := by
  rw [mul_comm]
  change #(pred s v) * num r v ≤ _
  rw [← smul_eq_mul, ← sum_const,toll, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem toll_bound (v : Fin n)
    (h : ∀ x y, x < y ↔ r x y ∨ s x y) (hd : ∀ x y, r x y → s x y → False)
    (hr : ∀ x, num r x + num s x = x.val) :
    pay (num r v) (num s v) (amt r v) (amt s v) ≤ toll r s v + toll s r v := by
  unfold pay
  apply max_le
  · let m := min (num r v) (num s v)
    have he := previous r s v (fun i => m-i) h hd
    have hm : m ≤ v.val := by unfold m; have := hr v; omega
    have hs : (m+1).choose 2 = ∑ i ∈ range v.val, (m-i) := by
      have a := choose_split v.val (m+1)
      rw [Nat.add_sub_cancel] at a
      have e := Nat.choose_eq_zero_of_lt (show m+1-v.val < 2 by omega)
      omega
    have h1 := small_rank r s v m (fun x => by have := hr x; omega) (min_le_left _ _)
    have h2 := small_rank s r v m (fun x => by have := hr x; omega) (min_le_right _ _)
    change (m+1).choose 2 ≤ _
    omega
  · have he := previous r s v (fun i => i) h hd
    simp only [← hr, sum_add_distrib, Finset.sum_range_id] at he
    rw [Nat.choose_two_right, amt_eq,amt_eq]
    have a := large_rank r s v
    have b := large_rank s r v
    rw [mul_comm] at b
    rw [mul_assoc]
    omega

theorem g_sum (q : ℕ) (hr : ∀ x, num r x + num s x = x.val) :
    ∑ v, g q (num r v + num s v) ≤ (q+1).choose 4 := by
  simp only [hr,g]
  have e := sum_dec q n 3 (by decide)
  rw [← Fin.sum_univ_eq_sum_range] at e
  exact e

theorem half [IsTrans (Fin n) r] [Std.Irrefl r] (q : ℕ)
    (h : ∀ x y, x < y ↔ r x y ∨ s x y) (hd : ∀ x y, r x y → s x y → False)
    (hr : ∀ x, num r x + num s x = x.val) :
    ∑ v, bill r s q v ≤ 2*(q+1).choose 4 := by
  have e := sum_le_sum (s := univ) (fun v _ => one_bill r s q v h hd)
  rw [sum_add_distrib] at e
  have := g_sum r s q hr
  have := combined_index r q
  omega

def expense (q a b A B : ℕ) :=
  g q (a+b) + phi q (A+B) + phi (q-b) A + phi (q-a) B + fee q a b A B

theorem scan (π : Equiv.Perm (Fin n)) (q : ℕ) :
    ∑ v, expense q (a π v) (b π v) (amt (Red π) v) (amt (Blue π) v) ≤ 9*(q+1).choose 4 := by
  have split (x y) : x < y ↔ Red π x y ∨ Blue π x y := by
    have := π.injective
    unfold Red Blue; grind
  have dis : ∀ x y, Red π x y → Blue π x y → False := fun _ _ r b => lt_asymm r.2 b.2
  have pos (v) : num (Red π) v + num (Blue π) v = v.val := (ranks π v).1
  have e1 := half _ _ q split dis pos
  have e2 := half (Blue π) (Red π) q (fun x y => (split x y).trans or_comm)
    (fun x y b r => dis x y r b) (fun x => (add_comm _ _).trans (pos x))
  have e3 := joint π q
  have e4 := g_sum _ _ q pos
  have total := add_le_add (add_le_add e1 e2) (add_le_add e3 e4)
  simp only [← sum_add_distrib] at total
  refine le_trans (sum_le_sum fun v _ => ?_) (total.trans_eq (by ring))
  have le := Nat.mul_le_mul_left (q-(a π v+b π v)) (toll_bound _ _ v split dis pos)
  unfold expense fee bill
  unfold ending
  simp only [a,b,num,amt, add_comm (deg (Blue π) univ v) (deg (Red π) univ v),mul_add] at *
  omega

end Myers.Small
