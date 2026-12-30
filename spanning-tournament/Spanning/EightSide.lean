module

public import Spanning.SixSide

@[expose] public section
namespace Spanning.EightSide
open Classical
variable {n : Nat} {T D : Digraph n} {X Y U V : List (Fin n)} {x y : Fin n}

def Exceptional (T : Digraph n) (X Y : List (Fin n)) (x : Fin n) : Prop :=
  ∃ H : List (Fin n), 0 < H.length ∧
    (∀ i ∈ H, i ∉ X ∧ i ∉ Y ∧ T i x ∧ ∀ j, j ∉ X → j ∉ Y → j ∉ H → T i j) ∧
    ∀ j ∈ X, j ≠ x → ∃ i ∈ H, T j i

theorem unique_exception (t : Tournament T) (x) (hx : x ∈ X) (ex : Exceptional T X Y x)
    (y) (hy : y ∈ X) (ey : Exceptional T X Y y) : x = y := by
  obtain ⟨A,_,a,ac⟩ := ex
  obtain ⟨B,_,b,bc⟩ := ey
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,ia,yi⟩ := ac y hy (Ne.symm ne)
  obtain ⟨j,jb,xj⟩ := bc x hx ne
  have ib : i ∉ B := fun e => t.2 _ _ yi (b i e).2.2.1
  have ja : j ∉ A := fun e => t.2 _ _ xj (a j e).2.2.1
  obtain ⟨ix,iy,_,first⟩ := a i ia
  obtain ⟨jx,jy,_,second⟩ := b j jb
  exact t.2 _ _ (first j jx jy ja) (second i ix iy ib)

structure Stuck (T D : Digraph n) (X Y : List (Fin n)) : Prop where
  cap : ∀ x ∈ X, ∀ y ∈ Y, D y x → entries T Y y ≤ 9
  high : ∀ x ∈ X, ¬ Exceptional T X Y x → ∀ y ∈ Y, D y x → 8 ≤ entries T Y y →
    ∀ z ∈ Y, 25 ≤ indeg T z → ¬ Flex T D y z
  low : ∀ x ∈ X, ¬ Exceptional T X Y x → ∀ y ∈ Y, D y x → entries T Y y = 9 → indeg T y = 17
  sep : ∀ x ∈ X, ¬ Exceptional T X Y x → ∀ y ∈ Y, D y x → entries T Y y = 9 →
    ∀ s, s ∉ X → s ∉ Y → 17 + entries T X s < indeg T s → 8 ≤ entries T Y s → ¬ Flex T D y s

def Improves (T D : Digraph n) (X Y : List (Fin n)) : Prop :=
  ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ ¬ Bad 17 V X Y ∧
    ∀ P Q, Bad 17 V P Q → min P.length Q.length ≤ 8 → Bad 17 T P Q

end Spanning.EightSide
