module

public import Joined.ChainInsertionCoordinates

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
theorem score_insertion_gap {a n : ℕ} (I : Fin (n+1) ↪ Fin a) (B : Row a)
    (hB : ∀ i, I i ∉ B) (c : Fin a → ℝ)
    (x p q : Fin (n+1)) (u : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : 0 < k) (hkn : k < n+1) (hp : p.val < k) (hq : k ≤ q.val) :
    score c ((orderedPrefix (insertInOrder x p u) k).map I ∪ B) -
      score c ((orderedPrefix (insertInOrder x q u) k).map I ∪ B) =
      c (I x)-c (I (x.succAbove (u ⟨k-1,by omega⟩))) := by
  classical
  let A := ((orderedPrefix u (k-1)).map x.succAboveEmb).map I
  let y := I (x.succAbove (u ⟨k-1,by omega⟩))
  have hxA : I x ∉ A := by
    intro h
    obtain ⟨j,hj,hjx⟩ := mem_map.mp h
    obtain ⟨z,_,hz⟩ := mem_map.mp hj
    exact Fin.succAbove_ne x z (hz.trans (I.injective hjx))
  have hyA : y ∉ A := by
    intro h
    obtain ⟨j,hj,hjy⟩ := mem_map.mp h
    obtain ⟨z,hz,hzj⟩ := mem_map.mp hj
    have H := x.succAboveEmb.injective (hzj.trans (I.injective hjy))
    rw [H,orderedPrefix_mem,Equiv.symm_apply_apply] at hz
    exact lt_irrefl _ hz
  have hP : (orderedPrefix (insertInOrder x p u) k).map I = insert (I x) A := by
    rw [orderedPrefix_insert,if_pos hp,map_insert]
  have hQ : (orderedPrefix (insertInOrder x q u) k).map I = insert y A := by
    rw [orderedPrefix_insert,if_neg (not_lt.mpr hq)]
    have H := orderedPrefix_succ u (show k-1 < n by omega)
    rw [show k-1+1=k by omega] at H
    rw [H,map_insert,map_insert]
    rfl
  rw [hP,hQ,insert_union,insert_union,score,score,
    sum_insert (by simp [hxA,hB]),sum_insert (by simp [hyA,y,hB])]
  ring

open Classical in
theorem score_insertion_average {a n : ℕ} {Ω : Type*} [Fintype Ω]
    (I : Fin (n+1) ↪ Fin a) (B : Ω → Row a)
    (hB : ∀ i o, I i ∉ B o) (c : Fin a → ℝ)
    (hCenter : ∑ i, c (I i) = 0)
    (x p q : Fin (n+1)) (k : ℕ)
    (hk : 0 < k) (hkn : k < n+1) (hp : p.val < k) (hq : k ≤ q.val) :
    (∑ o : Equiv.Perm (Fin n) × Ω,
      (score c ((orderedPrefix (insertInOrder x p o.1) k).map I ∪ B o.2) -
        score c ((orderedPrefix (insertInOrder x q o.1) k).map I ∪ B o.2))) =
      (Fintype.card (Equiv.Perm (Fin n) × Ω) : ℝ) *
        (((n+1 : ℕ) : ℝ)/(((n+1 : ℕ) : ℝ)-1))*c (I x) := by
  classical
  let u₀ : Fin n := ⟨k-1,by omega⟩
  let g (i : Fin n) := c (I (x.succAbove i))
  have hRest : (∑ i, g i) = -c (I x) := by
    change (∑ i : Fin n, c (I (x.succAboveEmb i))) = -c (I x)
    rw [← sum_map (univ : Finset (Fin n)) x.succAboveEmb (fun i => c (I i))]
    have hMap : (univ : Finset (Fin n)).map x.succAboveEmb = (univ : Finset (Fin (n+1))).erase x := by
      ext i
      simp only [mem_map,mem_univ,true_and,mem_erase,and_true]
      exact Fin.exists_succAbove_eq_iff
    rw [hMap,sum_erase_eq_sub (mem_univ x),hCenter,zero_sub]
  have hC : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have H := sum_order_position u₀ g
  rw [hRest] at H
  rw [sum_congr rfl (fun o _ => score_insertion_gap I (B o.2) (fun i => hB i o.2)
    c x p q o.1 k hk hkn hp hq),Fintype.sum_prod_type]
  change (∑ u : Equiv.Perm (Fin n), ∑ o : Ω, (c (I x)-g (u u₀))) = _
  simp only [sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,card_univ,Fintype.card_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have H' : (∑ u : Equiv.Perm (Fin n), g (u u₀)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)*(-c (I x))/(n : ℝ) :=
    (eq_div_iff hC.ne').mpr (by linarith only [H])
  rw [H']
  field_simp
  ring

end WindowRanks
