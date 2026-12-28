module

public import Joined.NodeTrialMerge
public import Joined.TriplePartitionRank

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_trial_pair {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I F G : Row n) (D : Family n) (K g L M : ℕ) (A C : Row m) (B E : Row N)
    (f h : ℤ → Row m → Row N → Bool)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (hf : Disjoint (univ.map σ ∪ univ.map τ) (F∪G))
    (hfg : Disjoint F G) (hs : NodeTrialSound σ τ I F D K g L M 1 A B f)
    (ht : NodeTrialSound σ τ I G D K g L M 1 C E h)
    : NodeTrialSound σ τ I (F∪G) D K g L M 2 (A∪C) (B∪E)
      (triplePartitionTest A C B E (-(M:ℤ)) L f h) := by
  intro z _ R S _ _ hz
  simp only [triplePartitionTest,decide_eq_true_eq] at hz
  obtain ⟨i,hi,j,hj,_,h⟩ := hz
  refine node_trial_merge σ τ I F G D K g L M A C B E _ _ hd hf hfg hs ht R S ?_
  exact ⟨i,by simpa using hi,j,by simpa using hj,h⟩

end Window.Pairs
