module

public import Joined.ChainCutoffInsertion
public import Joined.Window.Basic

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
theorem ordered_prefix_surjective {n k : ℕ} (A : Row n) (hk : A.card = k) :
    ∃ e : Equiv.Perm (Fin n), orderedPrefix e k = A := by
  classical
  have hA : A ∈ slice n k := mem_powersetCard.mpr ⟨subset_univ _,hk⟩
  have hn : k ≤ n := by simpa [← hk] using (card_le_univ A)
  by_contra! H
  have HH := uniform_order_prefix hn (fun B => if B = A then (1 : ℝ) else 0)
  simp only [Finset.expect_eq_sum_div_card, H,ite_false,sum_const_zero,zero_div,sum_ite_eq',hA,ite_true] at HH
  have hs : 0 < ((slice n k).card : ℝ) := by exact_mod_cast (card_pos.mpr ⟨A,hA⟩)
  linarith only [HH,one_div_pos.mpr hs]

open Classical in
theorem ordered_prefix_next {n k : ℕ} (A : Row n) (hk : A.card = k)
    (x : Fin n) (hx : x ∉ A) (hkn : k < n) :
    ∃ e : Equiv.Perm (Fin n), orderedPrefix e k = A ∧ orderedPrefix e (k+1) = insert x A := by
  classical
  obtain ⟨e,hA⟩ := ordered_prefix_surjective A hk
  let p := e.symm x
  let q : Fin n := ⟨k,hkn⟩
  let o := (Equiv.swap p q).trans e
  have hp : k ≤ p.val := by
    have h : x ∉ orderedPrefix e k := by rwa [hA]
    rw [orderedPrefix_mem] at h
    exact Nat.le_of_not_gt h
  have hEq : orderedPrefix o k = A := by
    rw [← hA]
    ext y
    rw [orderedPrefix_mem,orderedPrefix_mem]
    change ((Equiv.swap p q).symm (e.symm y)).val < k ↔ (e.symm y).val < k
    rw [Equiv.symm_swap]
    by_cases h : e.symm y = p
    · simp [h,q,Nat.not_lt_of_ge hp]
    by_cases h' : e.symm y = q
    · simp [h',q,Nat.not_lt_of_ge hp]
    · simp [Equiv.swap_apply_of_ne_of_ne h h']
  have hx' : o ⟨k,hkn⟩ = x := by simp [o,show (⟨k,hkn⟩ : Fin n) = q from rfl,p]
  exact ⟨o,hEq,by rw [orderedPrefix_succ o hkn,hx',hEq]⟩

theorem chain_insert_across_parts {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (M : ℕ) (L : ℤ) (f : ℤ → Test a.n) (hf : RankTests b M L f)
    (j : ℤ) (hj : -(M : ℤ) < j) (hj' : j ≤ M)
    (A : Row b.m) (B : Row b.N)
    (hA : (A.card : ℤ) = (b.K : ℤ)+j) (hB : (B.card : ℤ) = (b.g : ℤ)-j)
    (x : Fin b.m) (y : Fin b.N) (hx : x ∈ A) (hy : y ∉ B) :
    f j (A.map (insideLabel hm) ∪ B.map (outsideLabel hm)) ≤
      f (j-1) ((A.erase x).map (insideLabel hm) ∪ (insert y B).map (outsideLabel hm)) := by
  have hAk : (A.erase x).card+1 = A.card := card_erase_add_one hx
  have hAr : (A.erase x).card < b.m := by
    have H := card_le_univ A
    simp only [Fintype.card_fin] at H
    omega
  have hBr : B.card < b.N := by
    have H := card_le_univ (insert y B)
    simp only [Fintype.card_fin,card_insert_of_notMem hy] at H
    omega
  obtain ⟨u,hU₀,hU₁⟩ := ordered_prefix_next (A.erase x) rfl x (notMem_erase _ _) hAr
  obtain ⟨v,hV₀,hV₁⟩ := ordered_prefix_next B rfl y hy hBr
  rw [hAk,insert_erase hx] at hU₁
  let o : ChainOrders b := (u,v)
  have hR₁ : (chainOfOrders o).row j = A.map (insideLabel hm) ∪ B.map (outsideLabel hm) := by
    rw [chain_row_prefix hm,show ((b.K : ℤ)+j).toNat=A.card by omega,
      show ((b.g : ℤ)-j).toNat=B.card by omega]
    exact congrArg₂ (· ∪ ·) (congrArg (Finset.map (insideLabel hm)) hU₁)
      (congrArg (Finset.map (outsideLabel hm)) hV₀)
  have hR₀ : (chainOfOrders o).row (j-1) =
      (A.erase x).map (insideLabel hm) ∪ (insert y B).map (outsideLabel hm) := by
    rw [chain_row_prefix hm,show ((b.K : ℤ)+(j-1)).toNat=(A.erase x).card by omega,
      show ((b.g : ℤ)-(j-1)).toNat=B.card+1 by omega]
    exact congrArg₂ (· ∪ ·) (congrArg (Finset.map (insideLabel hm)) hU₀)
      (congrArg (Finset.map (outsideLabel hm)) hV₁)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hNest⟩ := hf
  have H := hNest (chainOfOrders o) (j-1) (by omega) (by omega)
  rwa [show j-1+1=j by omega,hR₁,hR₀] at H

open Classical in
theorem chain_rank_step_test {a : Parameters} {b : Split a}
    (M : ℕ) (L : ℤ) (f : ℤ → Test a.n) (hf : RankTests b M L f)
    (j : ℤ) (hj : -(M : ℤ) < j) (hj' : j ≤ M) (o : ChainOrders b)
    (x : Fin b.m) (y : Fin b.N) (hx : insideLabel hf.1 x ∈ (chainOfOrders o).row j)
    (hy : outsideLabel hf.1 y ∉ (chainOfOrders o).row j) :
    f j ((chainOfOrders o).row j) ≤
      f (j-1) (rightShift ((chainOfOrders o).row j) (insideLabel hf.1 x) (outsideLabel hf.1 y)) := by
  classical
  let hm := hf.1
  let I := insideLabel hm
  let O := outsideLabel hm
  let k := ((b.K : ℤ)+j).toNat
  let l := ((b.g : ℤ)-j).toNat
  let A := orderedPrefix o.1 k
  let B := orderedPrefix o.2 l
  have hM₁ := hf.2.2.1
  have hM₂ := hf.2.2.2.1
  have hM₃ := hf.2.2.2.2.1
  have hM₄ := hf.2.2.2.2.2.1
  have hK : k ≤ b.m := by dsimp [k]; omega
  have hG : l ≤ b.N := by dsimp [l]; omega
  have hK₀ : (k : ℤ) = (b.K : ℤ)+j := by dsimp [k]; omega
  have hG₀ : (l : ℤ) = (b.g : ℤ)-j := by dsimp [l]; omega
  have hAc : A.card = k := prefix_permutation_card o.1 hK
  have hBc : B.card = l := prefix_permutation_card o.2 hG
  have hR : (chainOfOrders o).row j = A.map I ∪ B.map O := chain_row_prefix hm o j
  have hIO (i : Fin b.m) (s : Fin b.N) : I i ≠ O s := by
    intro H
    have hv := congrArg Fin.val H
    change i.val = b.m+s.val at hv
    have := i.isLt
    omega
  have hxA : x ∈ A := by
    rw [hR] at hx
    rcases mem_union.mp hx with hi | ho
    · obtain ⟨z,hz,he⟩ := mem_map.mp hi
      exact I.injective he ▸ hz
    · obtain ⟨z,_,hz⟩ := mem_map.mp ho
      exact (hIO x z hz.symm).elim
  have hyB : y ∉ B := fun h => hy (hR.symm ▸ mem_union_right _ (mem_map_of_mem O h))
  have hShift : rightShift (A.map I ∪ B.map O) (I x) (O y) =
      (A.erase x).map I ∪ (insert y B).map O := by
    unfold rightShift
    have hN : I x ∉ B.map O := by
      intro h
      obtain ⟨z,_,hz⟩ := mem_map.mp h
      exact hIO x z hz.symm
    ext z
    simp only [mem_insert,mem_union,mem_erase,map_erase,map_insert]
    by_cases hz : z = I x
    · subst z
      simp [hIO,hN]
    · rw [show (z ≠ I x) = True from propext (iff_true_intro hz)]
      simp only [true_and]
      exact or_left_comm
  rw [hR,hShift]
  exact chain_insert_across_parts hm M L f hf j hj hj' A B (by rw [hAc]; exact hK₀) (by rw [hBc]; exact hG₀) x y hxA hyB

end WindowRanks
