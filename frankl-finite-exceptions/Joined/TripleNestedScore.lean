module

public import Joined.TriplePartitionScore

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_nested_score {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A C E : Finset α) (B D F : Finset β) (l h : ℤ) (hclip : l+3*h ≤ 0) (hh : 0 ≤ h)
    (f g k : ℤ → Finset α → Finset β → Bool) (c : α → ℝ) (d : β → ℝ) (P b : ℝ)
    (hf : TripleResidualFloor A B l h f c d P b)
    (hg : TripleResidualFloor C D l h g c d P b)
    (hk : TripleResidualFloor E F l (h+h) k c d P b) :
    let j := triplePartitionTest A C B D l h f g
    let T := triplePartitionTest (A ∪ C) E (B ∪ D) F (l+l) (h+h) j k
    ∀ i : ℤ, 0 < i → ∀ X U, T i X U = true → (i:ℝ)/P ≤ trialPartScore c d P X U + 3*b := by
  classical
  intro j T i hi X U hp
  unfold T triplePartitionTest at hp
  obtain ⟨r,hr,s,hs,rfl,Y,Z,V,W,hd,he,rfl,rfl,hy,hz,hv,hw,ht,hu⟩ := of_decide_eq_true hp
  rw [mem_Icc] at hr hs
  have h₁ := triple_partition_score A C B D l h f g c d P b b hf hg r (by omega) Y V ht
  have h₂ := hk s (mem_Ioc.mpr ⟨by omega,hs.2⟩) Z W hz hw hu
  unfold trialPartScore at *
  rw [Int.cast_add,add_div,sum_union hd,sum_union he]
  refine (add_le_add h₁ h₂).trans_eq ?_
  ring

end Window.Pairs
