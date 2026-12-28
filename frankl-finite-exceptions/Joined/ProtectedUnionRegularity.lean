module

public import Joined.RankProtectedCost

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

open Classical in
theorem protected_union_reference {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) {n u v : ℕ} (hN : n+1 = b.N) (y : Fin b.N)
    (h : 0 < v) (p : Bool) :
    let Y := (rankPairOutside b hm y).val
    let Z₀ : RowPair b.m b.N := (∅,∅)
    let A := acceptedRankPairs b hm D u v
    let Q := productSlice b.m n u (if p then v-1 else v)
    let F := complementAccepted b hm Z₀ D u v
    let S := (complementInside b hm Z₀).powersetCard u ×ˢ (complementOutside b hm Z₀).powersetCard v
    density Q (fun X => X ∉ Q.filter (fun X => protectedPairTo hN y p X ∈ A)) =
      density (S.filter (fun X => Y ∈ X.2 ↔ p = true)) (· ∉ F) := by
  classical
  intro Y Z₀ A Q F S
  have hv : (if p then v-1 else v)+p.toNat = v := by cases p <;> simp <;> omega
  have h₁ := protectedPairTo_reference_density hN y p (k := u) (l := if p then v-1 else v) A
  dsimp only at h₁
  rw [hv] at h₁
  have h₂ := complement_tagged_right_density b hm Z₀ D u v y p
  have hEmpty (X : RowPair b.m b.N) : PartDisjoint Z₀ X := by simp [PartDisjoint,Z₀]
  simp only [hEmpty,filter_true] at h₂
  exact h₁.trans h₂.symm

open Classical in
theorem protected_union_complement_regular {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (D : Family a.n) {n k l u v : ℕ} (hN : n+1 = b.N) (y : Fin b.N)
    (hku : k+u ≤ b.m) (hlv : l+v ≤ n) (hv : 0 < v)
    (X : RowPair b.m n) (hX : X ∈ productSlice b.m n k l) (δ₀ δ₁ : ℝ) :
    let Y := (rankPairOutside b hm y).val
    let A := acceptedRankPairs b hm D u v
    let Z := protectedPairTo hN y false X
    let V := complementInside b hm Z
    let U := complementOutside b hm Z
    let E := complementAccepted b hm Z D u v
    let C := V.powersetCard u ×ˢ U.powersetCard v
    let Q₀ := productSlice b.m n u v
    let Q₁ := productSlice b.m n u (v-1)
    density (Q₀.filter (PartDisjoint X))
      (fun Z => Z ∉ Q₀.filter (fun Z => protectedPairTo hN y false Z ∈ A)) < δ₀ →
    density (Q₁.filter (PartDisjoint X))
      (fun Z => Z ∉ Q₁.filter (fun Z => protectedPairTo hN y true Z ∈ A)) < δ₁ →
    Y ∈ U ∧ U.card = n+1-l ∧ v ≤ (U.erase Y).card ∧
    density (C.filter (fun X => Y ∉ X.2)) (· ∉ E) < δ₀ ∧
    1-δ₁ < density (C.filter (fun X => Y ∈ X.2)) (· ∈ E) := by
  classical
  intro Y A Z V U E C Q₀ Q₁ hGood₀ hGood₁
  have hy : Y ∈ U := by
    apply mem_map_of_mem
    exact mem_compl.mpr (by simpa using protectedPairTo_mem_label hN y false X)
  have hZc := protectedPairTo_card hN y false X
  simp only [Bool.toNat_false,Nat.add_zero] at hZc
  have hZ₁ : Z.1.card = k := hZc.1.trans (mem_powersetCard.mp (mem_product.mp hX).1).2
  have hZ₂ : Z.2.card = l := hZc.2.trans (mem_powersetCard.mp (mem_product.mp hX).2).2
  have hUc : U.card = n+1-l := by
    rw [show U = complementOutside b hm Z from rfl,complement_outside_card,hZ₂,← hN]
  have hEr : v ≤ (U.erase Y).card := by rw [card_erase_of_mem hy,hUc]; omega
  have hconvert (p : Bool) :
      let Q := productSlice b.m n u (if p then v-1 else v)
      density (Q.filter (PartDisjoint X))
        (fun Y => Y ∉ Q.filter (fun Z => protectedPairTo hN y p Z ∈ A)) =
      density (C.filter (fun X => Y ∈ X.2 ↔ p = true)) (· ∉ E) := by
    have H := protectedPairTo_complement_density hN y p X (k := u) (l := if p then v-1 else v) A
    have hV' : (if p then v-1 else v)+p.toNat = v := by cases p <;> simp <;> omega
    dsimp only at H
    rw [hV',filter_comm] at H
    exact H.trans (complement_tagged_right_density b hm Z D u v y p).symm
  refine ⟨hy,hUc,hEr,?_,?_⟩
  · have H := hconvert false
    dsimp only at H
    simp only [ite_false,Bool.false_eq_true,iff_false] at H
    exact H ▸ hGood₀
  · have H := hconvert true
    dsimp only at H
    simp only [ite_true,iff_true] at H
    have hMiss : density (C.filter (fun X => Y ∈ X.2)) (· ∉ E) < δ₁ := H ▸ hGood₁
    have hV : u ≤ V.card := by rw [show V = complementInside b hm Z from rfl,complement_inside_card,hZ₁]; omega
    have hne : (C.filter (fun X => Y ∈ X.2)).Nonempty := by
      obtain ⟨P,hP⟩ := powersetCard_nonempty.mpr hV
      obtain ⟨Q,hQ⟩ : ((U.erase Y).powersetCard (v-1)).Nonempty :=
        powersetCard_nonempty.mpr (by omega)
      obtain ⟨hQs,hQc⟩ := mem_powersetCard.mp hQ
      have hyQ : Y ∉ Q := fun h => (notMem_erase _ _) (hQs h)
      exact ⟨(P,insert Y Q),mem_filter.mpr ⟨mem_product.mpr ⟨hP,
        mem_powersetCard.mpr ⟨insert_subset hy (hQs.trans (erase_subset _ _)),by
          rw [card_insert_of_notMem hyQ,hQc]; omega⟩⟩,mem_insert_self _ _⟩⟩
    have hsum := partition_density_complement _ hne (· ∈ E)
    linarith only [hsum,hMiss]

end WindowRanks
