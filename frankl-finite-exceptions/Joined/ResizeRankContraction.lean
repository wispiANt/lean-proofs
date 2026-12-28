module

public import Joined.AvoidingStepOperator

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Uniform deletion from a uniform (k+1)-subset of any population
has the uniform k-subset law of the same population. -/
theorem expect_drop_population {n k : ℕ} (P : Row n) (hk : k < P.card)
    (F : Row n → ℝ) :
    (𝔼 X ∈ P.powersetCard (k+1), dropOneMean F X) =
      𝔼 Y ∈ P.powersetCard k, F Y := by
  classical
  -- Exchange the two ranks using their regular incidence.
  have hRight (X : Row n) (hX : X ∈ P.powersetCard (k+1)) :
      dropOneMean F X = 𝔼 Y ∈ (P.powersetCard k).filter (· ⊆ X), F Y := by
    obtain ⟨hXP,hXK⟩ := mem_powersetCard.mp hX
    unfold dropOneMean Last.Lev.realExpect
    refine expect_nbij (fun x => X.erase x) ?_ (fun _ _ => rfl) ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset _ _ |>.trans hXP,by
        rw [card_erase_of_mem hx,hXK]; omega⟩,erase_subset _ _⟩
    · intro x hx y hy hEq
      by_contra hxy
      have h : x ∈ X.erase y := mem_erase.mpr ⟨hxy,hx⟩
      change X.erase x = X.erase y at hEq
      exact notMem_erase x X (hEq.symm ▸ h)
    · intro Y hY
      obtain ⟨hY,hYX⟩ := mem_filter.mp hY
      have hYK := (mem_powersetCard.mp hY).2
      have hC : (X \ Y).card = 1 := by rw [card_sdiff_of_subset hYX,hXK,hYK]; omega
      obtain ⟨x,hx⟩ := card_eq_one.mp hC
      have hMem : x ∈ X \ Y := by simp [hx]
      have hUnion := union_sdiff_of_subset hYX
      rw [hx,union_comm,singleton_union] at hUnion
      have hN := (mem_sdiff.mp hMem).2
      refine ⟨x,(mem_sdiff.mp hMem).1,?_⟩
      change X.erase x = Y
      rw [← hUnion,erase_insert hN]
  rw [expect_congr rfl hRight]
  have hR (Y : Row n) (hY : Y ∈ P.powersetCard k) :
      ((P.powersetCard (k+1)).filter (Y ⊆ ·)).card = P.card-k := by
    obtain ⟨hYP,hYK⟩ := mem_powersetCard.mp hY
    rw [card_filter_powersetCard_subset Y P (k+1) hYP (hYK.trans_le (Nat.le_succ _)),
      hYK,Nat.add_sub_cancel_left,Nat.choose_one_right]
  have hL (X : Row n) (hX : X ∈ P.powersetCard (k+1)) :
      ((P.powersetCard k).filter (· ⊆ X)).card = k+1 := by
    obtain ⟨hXP,hXK⟩ := mem_powersetCard.mp hX
    have he : (P.powersetCard k).filter (· ⊆ X) = X.powersetCard k := by
      ext Y
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hXP,h.2⟩,h.1⟩⟩
    rw [he,card_powersetCard,hXK,Nat.choose_succ_self_right]
  rw [WindowTree.expect_regular_incidence (P.powersetCard (k+1)) (P.powersetCard k)
    (fun X Y => Y ⊆ X) hL hR (fun _ Y => F Y)]
  apply expect_congr rfl
  intro Y hY
  exact expect_const (card_pos.mp ((hR Y hY).symm ▸ Nat.sub_pos_of_lt hk)) _

end WindowRanks
