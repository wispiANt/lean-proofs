module

public import BM.Compact

@[expose] public section

namespace BM
open EH26.Trajectory Std Lean.Grind
theorem chain (x : Index) (n : Nat) :
    ∃ xs : List Index, Increasing xs ∧ xs.length = n ∧ ∀ i ∈ xs, x < i := by
  induction n generalizing x with
  | zero => exact ⟨[],by simp [Increasing]⟩
  | succ n ih =>
    obtain ⟨_,y,_,xy,_⟩ := (Deterministic.dense 0).2 x ()
    obtain ⟨ys,inc,l,k⟩ := ih y
    refine ⟨y::ys,List.pairwise_cons.mpr ⟨k,inc⟩,by simp [l],?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|h
    · exact xy
    exact Preorder.lt_trans xy (k _ h)
theorem exteriors (n : Nat) (pos : 0 < n) :
    ∃ l r : List Index, Increasing (l ++ r) ∧ l.length = n ∧ r.length+1 = n := by
  obtain ⟨xs,inc,len,_⟩ := chain ⟨[]⟩ (n+n-1)
  refine ⟨xs.take n,xs.drop n,by rw [List.take_append_drop]; exact inc,?_,?_⟩
  · rw [List.length_take,len]; omega
  rw [List.length_drop,len]; omega
end BM
