module

public import Joined.NodeTrialMerge
public import Joined.TriplePartitionRestrict

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_trial_triple {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I F G : Row n) (D : Family n) (K g L M : ℕ) (A C : Row m) (B E : Row N)
    (f h : ℤ → Row m → Row N → Bool)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (hf : Disjoint (univ.map σ ∪ univ.map τ) (F∪G))
    (hfg : Disjoint F G) (hs : NodeTrialSound σ τ I F D K g L M 2 A B f)
    (ht : NodeTrialSound σ τ I G D K g L M 1 C E h)
    (ha : 0 ≤ (A.card:ℤ)+(-(M:ℤ)+ -(M:ℤ))) (he : 0 ≤ (E.card:ℤ)-L)
    (h₁ : TrialRankTest (-(M:ℤ)+ -(M:ℤ)) ((L:ℤ)+L) A B f)
    (h₂ : TrialRankTest (-(M:ℤ)) L C E h) :
    NodeTrialSound σ τ I (F∪G) D K g L M 3 (A∪C) (B∪E)
      (triplePartitionTest A C B E (-(M:ℤ)+ -(M:ℤ)) ((L:ℤ)+L) f (tripleExtend (-(M:ℤ)) L h)) := by
  intro z hz R S _ _ hh
  obtain ⟨i,hi,j,hj,_,hu⟩ := (triple_partition_restrict A C B E (-(M:ℤ)) L (by omega) (by omega)
    ha he f h h₁ h₂ z (by have := (mem_Icc.mp hz).1;norm_num at this;omega) R S).mp hh
  refine node_trial_merge σ τ I F G D K g L M A C B E _ _ hd hf hfg hs ht R S ?_
  exact ⟨i,by simp only [mem_Icc] at hi ⊢;norm_num;omega,j,by simpa using hj,hu⟩

end Window.Pairs
