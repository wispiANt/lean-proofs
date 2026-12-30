module

public import Spanning.SixSideCross

@[expose] public section
namespace Spanning.SevenSide
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y U V : List (Fin n)} {x y : Fin n}

def Mate (k : Nat) (T : Digraph n) (X Y : List (Fin n)) (x s : Fin n) : Prop :=
  s ∉ X ∧ s ∉ Y ∧ T s x ∧ (∀ i ∈ X, i ≠ x → T i s) ∧ indeg T s ≤ k+1

def Excluded (k : Nat) (T : Digraph n) (X Y : List (Fin n)) (x : Fin n) : Prop :=
  ∃ a b, a ≠ b ∧ Mate k T X Y x a ∧ Mate k T X Y x b

def Improves (k : Nat) (T D : Digraph n) (X Y : List (Fin n)) : Prop :=
  ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ ¬ Bad k V X Y ∧
    ∀ P Q, Bad k V P Q → min P.length Q.length ≤ 7 → Bad k T P Q

structure Stuck (k : Nat) (T D : Digraph n) (X Y : List (Fin n)) : Prop where
  cap : ∀ x ∈ X, ∀ y ∈ Y, D y x → indeg T y ≤ k+6 ∧ entries T Y y ≤ k-7
  low : ∀ x ∈ X, ¬ Excluded k T X Y x → ∀ y ∈ Y, D y x → 4 ≤ entries T Y y → indeg T y = k
  high : ∀ x ∈ X, ¬ Excluded k T X Y x → ∀ y ∈ Y, D y x → 4 ≤ entries T Y y →
    ∀ z ∈ Y, k+7 ≤ indeg T z → ¬ Flex T D y z
  sep : ∀ x ∈ X, ¬ Excluded k T X Y x → ∀ y ∈ Y, D y x → 4 ≤ entries T Y y →
    k-8 ≤ entries T Y y → ∀ s, s ∉ X → s ∉ Y → k + entries T X s < indeg T s →
    7 ≤ entries T Y s → ¬ Flex T D y s

theorem degree (t : Tournament T) (hn : k < n) (f : Floor k 7 T) (i : Fin n) :
    k ≤ indeg T i := by
  apply Nat.le_of_not_gt
  intro low
  let L := (List.finRange n).erase i
  have nd : L.Nodup := (List.nodup_finRange n).erase _
  have len : L.length = n-1 := by
    unfold L
    rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
  obtain ⟨P,Q,np,nq,sum,mp,mq⟩ := split_vertices L (fun j => T j i) nd
  have le : P.length ≤ indeg T i := by
    rw [indeg_eq_filter]
    exact np.length_le_of_subset (fun j hj => List.mem_filter.mpr
      ⟨List.mem_finRange j,decide_eq_true ((mp j).mp hj).2⟩)
  have bad : Bad k T [i] Q := by
    refine ⟨by simp,nq,by simp,by omega,by simp; omega,?_⟩
    intro x hx j hj
    obtain rfl := List.mem_singleton.mp hx
    obtain ⟨jl,e⟩ := (mq j).mp hj
    exact (t.1.2 _ _ (Ne.symm ((List.nodup_finRange n).mem_erase_iff.mp jl).1)).resolve_right e
  have := (f _ _ bad).1
  simp at this

theorem upper (t : Tournament T) (c : Bad k T U V) (small : U.length ≤ 7)
    (i) (hi : i ∈ U) : indeg T i ≤ k+5 := by
  have := six_wins_bound t c.nx c.ny (c.disjoint t) i (c.cross i hi)
  have := c.size
  omega

theorem lower (t : Tournament T) (deg : ∀ i, k ≤ indeg T i) (c : Bad k T U V) :
    3 ≤ U.length := by
  have row (i) (hi : i ∈ U) : entries (rev T) U i + 2 ≤ U.length := by
    have := six_wins_bound t c.nx c.ny (c.disjoint t) i (c.cross i hi)
    have := c.size
    have := deg i
    omega
  have pos := c.lx
  apply Nat.le_of_not_gt
  intro lt
  have := (score_limit (rev_tournament t) c.nx (g := 0) (fun i hi => by
    have := row i hi
    omega)).1
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos pos
  have := row i hi
  omega

end Spanning.SevenSide
