module

public import Joined.NodeSlots
public import Joined.Tree.BalancedSlots

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_slots_card {N s : ℕ} (label : Fin s ↪ Fin N) (B A : Finset ℕ)
    (hb : 0 < B.card) (ha : A ⊆ B) :
    ∃ I : Finset ℕ, I.card = A.card ∧ ∀ m : ℕ, m ≤ s →
      let H := (univ.filter fun j : Fin s => j.val < m).map label
      (H ∩ nodeSlots label B A).card = (receivedSlots 0 m B.card I).card ∧
      (H ∩ nodeSlots label B A).card ≤ A.card*(m/B.card+1) := by
  classical
  let f := B.orderEmbOfFin rfl
  let J := univ.filter (fun j : Fin B.card => f j ∈ A)
  let I := J.image Fin.val
  have hJ : J.map f.toEmbedding = A := by
    ext x
    simp only [J,mem_map,mem_filter,mem_univ,true_and,RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨j,hj,rfl⟩;exact hj
    · intro hx
      have hm : x ∈ Set.range f := by rw [show Set.range f = ↑B from range_orderEmbOfFin B rfl];exact ha hx
      obtain ⟨j,rfl⟩ := hm
      exact ⟨j,hx,rfl⟩
  have hi : I.card = A.card := by
    rw [show I = J.image Fin.val from rfl,card_image_of_injective _ Fin.val_injective,← hJ,card_map]
  refine ⟨I,hi,?_⟩
  intro m hm H
  have hmem (j : ℕ) : j%B.card ∈ I ↔ f ⟨j%B.card,Nat.mod_lt _ hb⟩ ∈ A := by
    simp only [I,mem_image,J,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,he⟩
      rwa [show (⟨j%B.card,Nat.mod_lt _ hb⟩ : Fin B.card) = i from Fin.ext he.symm]
    · intro h;exact ⟨_,h,rfl⟩
  suffices h : (H ∩ nodeSlots label B A).card = (receivedSlots 0 m B.card I).card by
    rw [h,← hi]
    exact ⟨rfl,receivedMarkedSlots_card _ _ _⟩
  unfold H nodeSlots
  rw [← map_inter,card_map]
  refine card_bij (fun i _ => i.val) ?_ (fun i _ j _ hij => Fin.ext hij) ?_
  · intro i hi'
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi'
    obtain ⟨_,h₂⟩ := (mem_filter.mp h₂).2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,by simpa using (mem_filter.mp h₁).2⟩,(hmem _).mpr h₂⟩
  · intro j hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    have h : j < m := by simpa using (mem_Ico.mp h₁).2
    refine ⟨⟨j,h.trans_le hm⟩,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,
      mem_filter.mpr ⟨mem_univ _,hb,(hmem j).mp h₂⟩⟩,rfl⟩

end Window.Pairs
