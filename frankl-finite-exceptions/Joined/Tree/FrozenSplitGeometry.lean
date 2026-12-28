module

public import Joined.Tree.FrozenFrameShuffleScale
public import Joined.Tree.ReservedActualTrial

@[expose] public section

open Finset Window
open scoped Pointwise

namespace WindowTree

/-- Positions of the two tentative rows at one feasible split
of the actual frozen aggregate. -/
def frozenSplitInsidePositions (m K : ℕ) (z : ℤ) (b : Bool) (i : ℤ) : Row m :=
  if b then orderInterval (Function.Embedding.refl (Fin m)) ((K : ℤ)+i).toNat ((K : ℤ)+(z-i)).toNat
  else orderInterval (Function.Embedding.refl (Fin m)) 0 ((K : ℤ)+i).toNat

def frozenSplitOutsidePositions (N g : ℕ) (z : ℤ) (b : Bool) (i : ℤ) : Row N :=
  if b then orderInterval (Function.Embedding.refl (Fin N)) ((g : ℤ)-i).toNat ((g : ℤ)-(z-i)).toNat
  else orderInterval (Function.Embedding.refl (Fin N)) 0 ((g : ℤ)-i).toNat

/-- At every feasible split the positional reads have the
prescribed sizes in their own parts. -/
theorem frozen_split_position_sizes {m N K g M L : ℕ} (z i : ℤ) (b : Bool)
    (hi : i ∈ Icc (max (-(M : ℤ)) (z-L)) (min (L : ℤ) (z+M)))
    (hclip : L ≤ M) (hk : M ≤ K) (hl : M ≤ g)
    (hm : (2*(K : ℤ)+z).toNat ≤ m) (hN : (2*(g : ℤ)-z).toNat ≤ N) :
    let X := frozenSplitInsidePositions m K z b i
    let Y := frozenSplitOutsidePositions N g z b i
    K-M ≤ X.card ∧ X.card ≤ K+M ∧ g-M ≤ Y.card ∧ Y.card ≤ g+M := by
  intro X Y
  obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
  have hil := (le_max_left (-(M : ℤ)) (z-L)).trans hi₀
  have hiu := hi₁.trans (min_le_left (L : ℤ) (z+M))
  have hjl := hi₁.trans (min_le_right (L : ℤ) (z+M))
  have hju := (le_max_right (-(M : ℤ)) (z-L)).trans hi₀
  have hI : ((K : ℤ)+i).toNat+((K : ℤ)+(z-i)).toNat = (2*(K : ℤ)+z).toNat := by omega
  have hO : ((g : ℤ)-i).toNat+((g : ℤ)-(z-i)).toNat = (2*(g : ℤ)-z).toNat := by omega
  cases b
  · simp only [X,Y,frozenSplitInsidePositions,frozenSplitOutsidePositions,Bool.false_eq_true,ite_false]
    rw [orderInterval_card _ (by omega),orderInterval_card _ (by omega)]
    omega
  · simp only [X,Y,frozenSplitInsidePositions,frozenSplitOutsidePositions,ite_true]
    rw [orderInterval_card _ (by omega),orderInterval_card _ (by omega)]
    omega

/-- A prefix frame displaced by d positions is nested with the
central frame, with total set difference equal to d. -/
theorem position_prefix_frame_distance {m : ℕ} (k l : ℕ) (hk : k ≤ m) (hl : l ≤ m) :
    let A := orderInterval (Function.Embedding.refl (Fin m)) 0 k
    let B := orderInterval (Function.Embedding.refl (Fin m)) 0 l
    (A ⊆ B ∨ B ⊆ A) ∧ (A \ B).card+(B \ A).card = (k-l)+(l-k) := by
  intro A B
  have hc₁ : A.card = k := orderInterval_card _ (by omega)
  have hc₂ : B.card = l := orderInterval_card _ (by omega)
  have hsub (a b : ℕ) (h : a ≤ b) :
      orderInterval (Function.Embedding.refl (Fin m)) 0 a ⊆
      orderInterval (Function.Embedding.refl (Fin m)) 0 b := by
    intro x hx
    simp only [orderInterval,map_refl,mem_filter,mem_univ,true_and,zero_le,zero_add] at hx ⊢
    exact hx.trans_le h
  rcases le_total k l with hh | hh
  · have hAB : A ⊆ B := hsub k l hh
    exact ⟨Or.inl hAB,by rw [sdiff_eq_empty_iff_subset.mpr hAB,card_empty,zero_add,
      card_sdiff_of_subset hAB,hc₁,hc₂,Nat.sub_eq_zero_of_le hh,zero_add]⟩
  · have hBA : B ⊆ A := hsub l k hh
    exact ⟨Or.inr hBA,by rw [sdiff_eq_empty_iff_subset.mpr hBA,card_empty,add_zero,
      card_sdiff_of_subset hBA,hc₁,hc₂,Nat.sub_eq_zero_of_le hh,add_zero]⟩

end WindowTree
