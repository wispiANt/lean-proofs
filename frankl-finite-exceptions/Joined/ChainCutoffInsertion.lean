module

public import Joined.ChainInsertion

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem cutoff_sum_shift_bound (n : ℕ) (F G : ℕ → ℝ)
    (h : ∀ i < n, F (i+1) ≤ G i)
    (hG₀ : G 0 ≤ 1) (hGn : 0 ≤ G n) :
    (∑ i ∈ range n, F (i+1)) ≤ (∑ i ∈ range n, G (i+1))+1 := by
  have H : (∑ i ∈ range n, F (i+1)) ≤ ∑ i ∈ range n, G i :=
    sum_le_sum (fun i hi => h i (mem_range.mp hi))
  have He (m : ℕ) : (∑ i ∈ range m, G i)+G m = (∑ i ∈ range m, G (i+1))+G 0 := by
    induction m with
    | zero => simp
    | succ m hm =>
      simp only [sum_range_succ]
      linarith only [hm]
  linarith only [H,He n,hG₀,hGn]

private theorem exchange_parts {n : ℕ} (A B : Row n) (x y : Fin n)
    (hxy : x ≠ y) (hxA : x ∉ A) (hxB : x ∉ B) :
    rightShift (insert x A ∪ B) x y = A ∪ insert y B := by
  ext z
  simp only [rightShift,mem_insert,mem_erase,mem_union]
  by_cases hzx : z = x
  · subst z
    simp [hxy,hxA,hxB]
  · simp only [hzx,not_false_eq_true,false_or,true_and]
    tauto

def prefixSplitRow {a m n : ℕ} (I : Fin m ↪ Fin a) (O : Fin n ↪ Fin a)
    (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)) (k l : ℕ) : Row a :=
  (orderedPrefix u k).map I ∪ (orderedPrefix v l).map O

open Classical in
theorem inside_insertion_step {a m n : ℕ}
    (I : Fin (m+1) ↪ Fin a) (O : Fin n ↪ Fin a)
    (hIO : ∀ i j, I i < O j)
    (x p q : Fin (m+1)) (hpq : p ≤ q)
    (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n))
    (k l : ℕ) (hk : 0 < k) (hl : l < n)
    (f g : Test a)
    (hCross : let X := prefixSplitRow I O (insertInOrder x p u) v k l
      ∀ i, I i ∈ X → ∀ o, O o ∉ X → f X ≤ g (rightShift X (I i) (O o)))
    (hNest : f (prefixSplitRow I O (insertInOrder x q u) v k l) ≤
      g (prefixSplitRow I O (insertInOrder x q u) v (k-1) (l+1))) :
    f (prefixSplitRow I O (insertInOrder x p u) v k l) ≤
      g (prefixSplitRow I O (insertInOrder x q u) v (k-1) (l+1)) := by
  classical
  by_cases h : p.val < k ∧ k ≤ q.val
  · let A := ((orderedPrefix u (k-1)).map x.succAboveEmb).map I
    let B := (orderedPrefix v l).map O
    let y := O (v ⟨l,hl⟩)
    have hEarly : prefixSplitRow I O (insertInOrder x p u) v k l = insert (I x) A ∪ B := by
      unfold prefixSplitRow
      rw [orderedPrefix_insert,if_pos h.1,map_insert]
    have hLate : prefixSplitRow I O (insertInOrder x q u) v (k-1) (l+1) = A ∪ insert y B := by
      unfold prefixSplitRow
      rw [orderedPrefix_insert,if_neg (by omega),orderedPrefix_succ v hl,map_insert]
    have hXA : I x ∉ A := by
      intro hx
      obtain ⟨j,hj,hjx⟩ := mem_map.mp hx
      obtain ⟨s,_,hs⟩ := mem_map.mp hj
      exact Fin.succAbove_ne x s (hs.trans (I.injective hjx))
    have hXB : I x ∉ B := by
      intro hx
      obtain ⟨j,_,hj⟩ := mem_map.mp hx
      exact (hIO x j).ne hj.symm
    have hYA : y ∉ A := by
      intro hy
      obtain ⟨j,_,hj⟩ := mem_map.mp hy
      exact (hIO j _).ne hj
    have hYB : y ∉ B := by
      intro hy
      obtain ⟨j,hj,hjy⟩ := mem_map.mp hy
      have he := O.injective hjy
      rw [he,orderedPrefix_mem,Equiv.symm_apply_apply] at hj
      exact (lt_irrefl _ hj)
    have hxy : I x < y := hIO x _
    dsimp only at hCross
    rw [hEarly] at hCross ⊢
    rw [hLate]
    have H := hCross x (mem_union_left _ (mem_insert_self _ _))
      (v ⟨l,hl⟩) (by simp [y,hYA,hYB,hxy.ne.symm])
    rwa [exchange_parts A B (I x) y hxy.ne hXA hXB] at H
  · have he : p.val < k ↔ q.val < k := by
      have h' : p.val ≤ q.val := hpq
      omega
    have hRow : prefixSplitRow I O (insertInOrder x p u) v k l =
        prefixSplitRow I O (insertInOrder x q u) v k l := by
      unfold prefixSplitRow
      simp only [orderedPrefix_insert,he]
    simpa only [hRow] using hNest

open Classical in
theorem outside_insertion_step {a m n : ℕ}
    (I : Fin m ↪ Fin a) (O : Fin (n+1) ↪ Fin a)
    (hIO : ∀ i j, I i < O j)
    (x p q : Fin (n+1)) (hpq : p ≤ q)
    (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n))
    (k l : ℕ) (hk : 0 < k) (hkm : k ≤ m)
    (f g : Test a)
    (hCross : let X := prefixSplitRow I O u (insertInOrder x q v) k l
      ∀ i, I i ∈ X → ∀ o, O o ∉ X → f X ≤ g (rightShift X (I i) (O o)))
    (hNest : f (prefixSplitRow I O u (insertInOrder x q v) k l) ≤
      g (prefixSplitRow I O u (insertInOrder x q v) (k-1) (l+1))) :
    f (prefixSplitRow I O u (insertInOrder x q v) k l) ≤
      g (prefixSplitRow I O u (insertInOrder x p v) (k-1) (l+1)) := by
  classical
  by_cases h : p.val < l+1 ∧ l+1 ≤ q.val
  · have hk₁ : k-1 < m := by omega
    let A := (orderedPrefix u (k-1)).map I
    let B := ((orderedPrefix v l).map x.succAboveEmb).map O
    let y := I (u ⟨k-1,hk₁⟩)
    have hEarly : prefixSplitRow I O u (insertInOrder x q v) k l = insert y A ∪ B := by
      unfold prefixSplitRow
      rw [orderedPrefix_insert,if_neg (by omega),
        show k = (k-1)+1 by omega,orderedPrefix_succ u hk₁,map_insert]
    have hLate : prefixSplitRow I O u (insertInOrder x p v) (k-1) (l+1) = A ∪ insert (O x) B := by
      unfold prefixSplitRow
      rw [orderedPrefix_insert,if_pos h.1,map_insert,Nat.add_sub_cancel]
    have hyA : y ∉ A := by
      intro hy
      obtain ⟨i,hi,hi'⟩ := mem_map.mp hy
      rw [I.injective hi',orderedPrefix_mem,Equiv.symm_apply_apply] at hi
      exact lt_irrefl _ hi
    have hyB : y ∉ B := by
      intro hy
      obtain ⟨i,_,hi⟩ := mem_map.mp hy
      exact (hIO _ i).ne hi.symm
    have hxA : O x ∉ A := by
      intro hx
      obtain ⟨i,_,hi⟩ := mem_map.mp hx
      exact (hIO i x).ne hi
    have hxB : O x ∉ B := by
      intro hx
      obtain ⟨j,hj,hjx⟩ := mem_map.mp hx
      obtain ⟨s,_,hs⟩ := mem_map.mp hj
      exact Fin.succAbove_ne x s (hs.trans (O.injective hjx))
    have hyx : y < O x := hIO _ _
    dsimp only at hCross
    rw [hEarly] at hCross ⊢
    rw [hLate]
    have H := hCross (u ⟨k-1,hk₁⟩)
      (mem_union_left _ (mem_insert_self _ _)) x (by simp [y,hxA,hxB,hyx.ne.symm])
    rwa [exchange_parts A B y (O x) hyx.ne hyA hyB] at H
  · have he : p.val < l+1 ↔ q.val < l+1 := by
      have h' : p.val ≤ q.val := hpq
      omega
    have hRow : prefixSplitRow I O u (insertInOrder x p v) (k-1) (l+1) =
        prefixSplitRow I O u (insertInOrder x q v) (k-1) (l+1) := by
      unfold prefixSplitRow
      simp only [orderedPrefix_insert,he]
    simpa only [hRow] using hNest

end WindowRanks
