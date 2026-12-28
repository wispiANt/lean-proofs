module

public import Joined.TriplePartitionRank
public import Joined.TripleSplitSum

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def TripleResidualFloor {α β : Type*} (A : Finset α) (B : Finset β) (l h : ℤ)
    (f : ℤ → Finset α → Finset β → Bool) (c : α → ℝ) (d : β → ℝ) (P b : ℝ) : Prop :=
  ∀ i ∈ Ioc l h, ∀ (X : Finset α) (U : Finset β),
    (X.card:ℤ) = A.card+i → (U.card:ℤ) = B.card-i → f i X U = true →
    (i:ℝ)/P ≤ trialPartScore c d P X U + b

theorem triple_partition_score {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ)
    (f g : ℤ → Finset α → Finset β → Bool) (c : α → ℝ) (d : β → ℝ) (P b e : ℝ)
    (hf : TripleResidualFloor A B l h f c d P b)
    (hg : TripleResidualFloor C D l h g c d P e)
    (i : ℤ) (hi : l+h < i) (X : Finset α) (U : Finset β)
    (hp : triplePartitionTest A C B D l h f g i X U = true) :
    (i:ℝ)/P ≤ trialPartScore c d P X U + (b+e) := by
  classical
  unfold triplePartitionTest at hp
  obtain ⟨j,hj,k,hk,rfl,Y,Z,V,W,hd,he,rfl,rfl,hy,hz,hv,hw,ht,hu⟩ := of_decide_eq_true hp
  rw [mem_Icc] at hj hk
  have h₁ := hf j (mem_Ioc.mpr ⟨by omega,hj.2⟩) Y V hy hv ht
  have h₂ := hg k (mem_Ioc.mpr ⟨by omega,hk.2⟩) Z W hz hw hu
  unfold trialPartScore at *
  rw [Int.cast_add,add_div,sum_union hd,sum_union he]
  refine (add_le_add h₁ h₂).trans_eq ?_
  ring

end Window.Pairs
