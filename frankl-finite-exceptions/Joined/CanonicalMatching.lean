module

public import Mathlib.Data.List.OfFn
public import Joined.MatchingPhaseExperiment

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Pair consecutive labels, leaving one unmatched when the population
is odd. Uniform relabelling of this embedding samples a uniform
maximum-size matching. -/
def consecutiveMatchingEmbedding (n : ℕ) : Fin (n/2) × Bool ↪ Fin n where
  toFun t := ⟨2*t.1.val+(if t.2 then 1 else 0),by
    have ht := t.1.isLt
    split_ifs <;> omega⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hv := congrArg Fin.val h
    apply Prod.ext
    · apply Fin.ext
      cases x <;> cases y <;> simp at hv <;> omega
    · cases x <;> cases y <;> simp_all <;> omega

/-- The list of edges of a relabelled matching, each with distinct
endpoints. -/
def consecutiveMatching (n : ℕ) (π : Equiv.Perm (Fin n)) : List (DistinctLabelPair n) :=
  List.ofFn fun i => ⟨(π (consecutiveMatchingEmbedding n (i,false)),
    π (consecutiveMatchingEmbedding n (i,true))),
    fun h => Bool.noConfusion (congrArg Prod.snd
      ((consecutiveMatchingEmbedding n).injective (π.injective h)))⟩

theorem consecutive_matching_length (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (consecutiveMatching n π).length = n/2 := by
  simp [consecutiveMatching]

/-- After any relabelling, different edges of the maximum-size
matching remain disjoint. -/
theorem consecutive_matching_pairwise (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (consecutiveMatching n π).Pairwise (fun e f =>
      Disjoint ({e.val.1,e.val.2} : Row n) {f.val.1,f.val.2}) := by
  rw [consecutiveMatching,List.pairwise_ofFn]
  intro i j hij
  refine disjoint_left.mpr ?_
  intro x hx hy
  simp only [mem_insert,mem_singleton] at hx hy
  have hne (u v : Bool) :
      π (consecutiveMatchingEmbedding n (i,u)) ≠ π (consecutiveMatchingEmbedding n (j,v)) :=
    fun h => hij.ne (congrArg Prod.fst ((consecutiveMatchingEmbedding n).injective (π.injective h)))
  rcases hx with h|h <;> rcases hy with h'|h'
  · exact hne false false (h.symm.trans h')
  · exact hne false true (h.symm.trans h')
  · exact hne true false (h.symm.trans h')
  · exact hne true true (h.symm.trans h')

end WindowRanks
