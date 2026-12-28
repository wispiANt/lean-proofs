module

public import Joined.ChainGeometry
public import Joined.InsertionOrders
public import Joined.UniformPrefix

@[expose] public section

open Finset Window

namespace WindowRanks

theorem orderedPrefix_mem {n k : ℕ} (o : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ orderedPrefix o k ↔ (o.symm x).val < k := by simp [orderedPrefix]

theorem orderedPrefix_succ {n k : ℕ} (o : Equiv.Perm (Fin n)) (hk : k < n) :
    orderedPrefix o (k+1) = insert (o ⟨k,hk⟩) (orderedPrefix o k) := by
  ext x
  simp only [orderedPrefix_mem,mem_insert]
  have h : x = o ⟨k,hk⟩ ↔ (o.symm x).val = k := by
    constructor
    · rintro rfl
      simp
    · intro he
      apply o.symm.injective
      rw [o.symm_apply_apply]
      exact Fin.ext he
  rw [h]
  omega

theorem orderedPrefix_insert {n k : ℕ} (x p : Fin (n+1)) (o : Equiv.Perm (Fin n)) :
    orderedPrefix (insertInOrder x p o) k =
      if p.val < k then insert x ((orderedPrefix o (k-1)).map x.succAboveEmb)
      else (orderedPrefix o k).map x.succAboveEmb := by
  classical
  have hxp : (insertInOrder x p o).symm x = p := by
    apply (insertInOrder x p o).injective
    simp
  ext y
  by_cases hy : y = x
  · subst y
    rw [orderedPrefix_mem,hxp]
    split_ifs <;> simp [*,mem_map]
  obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hy
  rw [orderedPrefix_mem, insertOrder_other_in_prefix]
  split_ifs
  · simpa [hy,orderedPrefix_mem] using Iff.rfl
  · simp [orderedPrefix_mem]

/-- The two order prefixes of a chain row in the ground-set coordinates. -/
theorem chain_row_prefix {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (o : ChainOrders b) (j : ℤ) :
    (chainOfOrders o).row j =
      ((orderedPrefix o.1 ((b.K : ℤ)+j).toNat).map (insideLabel hm)) ∪
      ((orderedPrefix o.2 ((b.g : ℤ)-j).toNat).map (outsideLabel hm)) := by
  classical
  ext x
  by_cases hi : x.val < b.m
  · have h₁ : x ∈ (orderedPrefix o.1 ((b.K : ℤ)+j).toNat).map (insideLabel hm) ↔
          (o.1.symm ⟨x.val,hi⟩).val < ((b.K : ℤ)+j).toNat := by
      simp only [mem_map, orderedPrefix_mem]
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact hz
      · exact fun hx => ⟨⟨x.val,hi⟩,hx,Fin.ext rfl⟩
    have h₂ : x ∉ (orderedPrefix o.2 ((b.g : ℤ)-j).toNat).map (outsideLabel hm) := by
      rintro hx
      obtain ⟨z,_,rfl⟩ := mem_map.mp hx
      change b.m+z.val < b.m at hi
      omega
    simp [mem_union,h₁,h₂,Chain.row,hi,chainOfOrders,Int.lt_toNat]
  · have hi' : b.m ≤ x.val := by omega
    have ht : x.val-b.m < b.N := by
      have hx := x.isLt
      change x.val-b.m < a.n-b.m
      omega
    have h₁ : x ∈ (orderedPrefix o.2 ((b.g : ℤ)-j).toNat).map (outsideLabel hm) ↔
          (o.2.symm ⟨x.val-b.m,ht⟩).val < ((b.g : ℤ)-j).toNat := by
      simp only [mem_map,orderedPrefix_mem]
      constructor
      · rintro ⟨z,hz,rfl⟩
        have he : (⟨(outsideLabel hm z : Fin a.n).val-b.m,ht⟩ : Fin b.N) = z := by
          apply Fin.ext
          change b.m+z.val-b.m = z.val
          omega
        rwa [he]
      · exact fun hx => ⟨⟨x.val-b.m,ht⟩,hx,Fin.ext (by change b.m+(x.val-b.m)=x.val; omega)⟩
    have h₂ : x ∉ (orderedPrefix o.1 ((b.K : ℤ)+j).toNat).map (insideLabel hm) := by
      rintro hx
      obtain ⟨z,_,rfl⟩ := mem_map.mp hx
      exact hi z.isLt
    simp [mem_union,h₁,h₂,Chain.row,hi,ht,chainOfOrders,Int.lt_toNat]

end WindowRanks
