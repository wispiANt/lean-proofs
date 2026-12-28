module

public import Joined.NodeGroupFork

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_group_assembly {q : ℕ} (hq : 20 ≤ q) (he : q%2 = 0)
    (bs : List ℕ) (h : GroupBisection bs)
    (hb : ∀ b ∈ bs, b = q ∨ b = q+1 ∨ b = q+2) :
    1 ≤ bs.length ∧ bs.length*q ≤ bs.sum ∧ bs.sum ≤ bs.length*(q+2) ∧
      NodeAssembly q bs.sum bs.length (bs.count (q+1)) := by
  induction h with
  | leaf b =>
    have hu := hb b (by simp)
    obtain ⟨xs,hx,hs,hc,ht⟩ := artificial_group_pair_leaves b (by omega)
    have hp := (node_assembly_small hq xs ht hs (by omega)).2
    rw [hx,hc] at hp
    simp only [List.length_singleton,List.sum_singleton,one_mul]
    refine ⟨le_rfl,by omega,by omega,?_⟩
    have hh : [b].count (q+1) = b%2 := by
      simp only [List.count_cons,List.count_nil,beq_iff_eq]
      split <;> omega
    rw [hh];exact hp
  | join X Y _ _ huv hvu hab hba ix iy =>
    obtain ⟨hu,ha,ha',px⟩ := ix (fun b h => hb b (List.mem_append_left _ h))
    obtain ⟨hv,hb,hb',py⟩ := iy (fun b h => hb b (List.mem_append_right _ h))
    rw [List.length_append,List.sum_append,List.count_append,Nat.add_mul,Nat.add_mul]
    exact ⟨by omega,by omega,by omega,NodeAssembly.join px py
      (node_group_fork hq hu huv hvu ha ha' hb hb' hab hba)⟩

end Window.Pairs
