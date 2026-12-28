module

public import Joined.NodeOrder

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_root_exclusion {n a b t : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L J q : ℕ)
    (h₀ ε P : ℝ) (D : Family n) (X Y : Row n)
    (hadm : ∀ T : Fin (a+b) → Row n, (∀ i, T i ∈ D) →
      t ≤ (univ.filter fun x => ∀ i, x ∉ T i).card)
    (hmiss : (univ \ (X ∪ Y)).card + J*(a+b)/q < t)
    (hx : nodeRepair I c K g L h₀ ε P D a (J*a/q) X)
    (hy : nodeRepair I c K g L h₀ ε P D b (J*b/q) Y) : False := by
  obtain ⟨U,V,hU,_,pU,eU⟩ := hx
  obtain ⟨W,Z,hW,_,pW,eW⟩ := hy
  let R : Fin (a+b) → Row n := Fin.addCases U W
  let T : Fin (a+b) → Row n := Fin.addCases V Z
  let lost := univ.biUnion fun i => R i \ T i
  have hT (i : Fin (a+b)) : T i ∈ D := Fin.addCases
    (fun j => by simpa [T] using (pU j).2.1) (fun j => by simpa [T] using (pW j).2.1) i
  have hR (x : Fin n) (hx : x ∈ X ∪ Y) : ∃ i, x ∈ R i := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨j,hj⟩ := (hU x).mp h
      exact ⟨Fin.castAdd b j,by simpa [R] using hj⟩
    · obtain ⟨j,hj⟩ := (hW x).mp h
      exact ⟨Fin.natAdd a j,by simpa [R] using hj⟩
  have hs : (univ.filter fun x => ∀ i, x ∉ T i) ⊆ (univ \ (X∪Y)) ∪ lost := by
    intro x hx
    by_cases h : x ∈ X ∪ Y
    · obtain ⟨i,hi⟩ := hR x h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hi,(mem_filter.mp hx).2 i⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have hl : lost.card ≤ J*(a+b)/q := by
    refine le_trans (card_biUnion_le (s := univ) (t := fun i => R i \ T i)) ?_
    rw [Fin.sum_univ_add,Nat.mul_add]
    apply le_trans _ Nat.div_add_div_le_add_div
    simpa [R,T] using add_le_add eU eW
  exact hmiss.not_ge ((hadm T hT).trans ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left hl _))))

end Window.Pairs
