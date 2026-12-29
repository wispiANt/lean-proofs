module

public import Myers.SmallSplit

@[expose] public section

open Finset Myers.Retain
namespace Myers.Small
variable {n : ℕ}

abbrev pred (r : Fin n → Fin n → Prop) [DecidableRel r] (v : Fin n) : Finset (Fin n) :=
  {x | r x v}
abbrev num (r : Fin n → Fin n → Prop) [DecidableRel r] := deg r univ
abbrev amt (r : Fin n → Fin n → Prop) [DecidableRel r] := ch r 2 univ

variable (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]

def early (v : Fin n) (i : ℕ) := #{x ∈ pred r v | i < num r x}
def cross (v : Fin n) (i : ℕ) := #{x ∈ pred s v | num r x ≤ i}
def toll (v : Fin n) := ∑ x ∈ pred s v, (num r v - num r x)

theorem toll_eq (v : Fin n) :
    toll r s v = ∑ i ∈ range (num r v), cross r s v i := by
  unfold toll cross
  simp only [card_eq_sum_ones]
  conv_rhs => arg 2; ext i; rw [sum_filter]
  rw [sum_comm (s := range (num r v))]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,
    show {i ∈ range (num r v) | num r x ≤ i} = Ico (num r x) (num r v) by ext; simp [and_comm],
    Nat.card_Ico]

theorem amt_eq (v : Fin n) : amt r v = ∑ x ∈ pred r v, num r x := by
  simp only [amt,ch, num,deg, pred,card_eq_sum_ones]

theorem index_eq (v : Fin n) (i : ℕ)
    (h : ∀ x y, x < y ↔ r x y ∨ s x y) (hd : ∀ x y, r x y → s x y → False) :
    early r v i + (num s v - cross r s v i) = #{x ∈ up r univ i | x < v} := by
  have e : num s v - cross r s v i = #{x ∈ pred s v | i < num r x} := by
    have := card_filter_add_card_filter_not (s := pred s v) (fun x => num r x ≤ i)
    simp only [not_le] at this
    unfold cross
    change #(pred s v) - _ = _
    omega
  rw [e,early,← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union,mem_filter,pred,mem_univ,true_and,up,h,num]
    tauto
  · exact disjoint_left.mpr fun x hx hx' =>
      hd x v (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp (mem_filter.mp hx').1).2

variable [IsTrans (Fin n) r] [Std.Irrefl r]

theorem early_eq (v : Fin n) : amt r v = ∑ i ∈ range (num r v), early r v i := by
  rw [amt_eq]
  unfold early
  simp only [card_eq_sum_ones]
  conv_rhs => arg 2; ext i; rw [sum_filter]
  rw [sum_comm (s := range (num r v))]
  refine sum_congr rfl fun x hx => ?_
  have h : num r x < num r v := deg_lt r (mem_univ _) (mem_filter.mp hx).2
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,
      show {i ∈ range (num r v) | i < num r x} = range (num r x) by ext; simp; omega,card_range]

theorem early_bound (v : Fin n) (i : ℕ) (hi : i < num r v) :
    early r v i + i + 1 ≤ num r v := by
  let W := {x ∈ pred r v | i < num r x}
  change #W + _ + _ ≤ #(pred r v)
  by_cases hn : W.Nonempty
  · obtain ⟨x,hx,hmin⟩ := W.exists_min_image (num r) hn
    have hxv := (mem_filter.mp (mem_filter.mp hx).1).2
    have hd : Disjoint W (pred r x) := by
      refine disjoint_left.mpr fun y hy hy' => ?_
      exact (deg_lt r (mem_univ _) (mem_filter.mp hy').2).not_ge (hmin y hy)
    have hs : W ∪ pred r x ⊆ pred r v := by
      refine union_subset (filter_subset _ _) fun y hy => mem_filter.mpr
        ⟨mem_univ _, _root_.trans (mem_filter.mp hy).2 hxv⟩
    have hc := card_le_card hs
    rw [card_union_of_disjoint hd] at hc
    have : i < #(pred r x) := (mem_filter.mp hx).2
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,zero_add]
    exact hi

def bill (q : ℕ) (v : Fin n) :=
  phi (q-num s v) (amt r v) + (q-(num r v+num s v))*toll r s v

theorem one_bill (q : ℕ) (v : Fin n)
    (h : ∀ x y, x < y ↔ r x y ∨ s x y) (hd : ∀ x y, r x y → s x y → False) :
    bill r s q v ≤ g q (num r v + num s v) +
      ∑ i ∈ range (num r v), (q-1-i-#{x ∈ up r univ i | x < v}).choose 2 := by
  unfold bill
  rw [early_eq,toll_eq]
  simpa only [fun i => index_eq r s v i h hd] using
    split_charge q (num r v) (num s v) (early r v) (cross r s v)
      (early_bound r v) (fun _ => card_filter_le _ _)

omit [IsTrans (Fin n) r] [Std.Irrefl r] in
theorem combined_index (q : ℕ) :
    (∑ v, ∑ i ∈ range (num r v), (q-1-i-#{x ∈ up r univ i | x < v}).choose 2) ≤
      (q+1).choose 4 := by
  let f i v := (q-1-i-#{x ∈ up r univ i | x < v}).choose 2
  have expand (v : Fin n) : ∑ i ∈ range (num r v), f i v =
      ∑ i ∈ range n, if v ∈ up r univ i then f i v else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    have le : num r v ≤ n := (deg_le r univ v).trans (by simp)
    ext i
    simp only [mem_range,mem_filter,up,mem_univ,true_and,num] at *
    omega
  change (∑ v, ∑ i ∈ range (num r v), f i v) ≤ _
  simp_rw [expand]
  rw [sum_comm]
  have e (i) : ∑ v, (if v ∈ up r univ i then f i v else 0) ≤ (q-i).choose 3 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    apply (sum_index_le (up r univ i) (fun k => (q-1-i-k).choose 2) #(up r univ i) le_rfl).trans
    by_cases hi : i < q
    · rw [show q-i=q-1-i+1 by omega]
      exact sum_dec _ _ 2 (by decide)
    · simp [show q-1-i=0 by omega]
  exact (sum_le_sum fun i _ => e i).trans (sum_dec q n 3 (by decide))

end Myers.Small
