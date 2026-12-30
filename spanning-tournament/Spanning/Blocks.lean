module

public import Spanning.FiveTight

@[expose] public section
namespace Spanning
open Classical
variable {n k a : Nat} {T D : Digraph n} {X Y : List (Fin n)}

structure Bad (k : Nat) (T : Digraph n) (X Y : List (Fin n)) : Prop where
  nx : X.Nodup
  ny : Y.Nodup
  lx : 0 < X.length
  ly : 0 < Y.length
  size : n < X.length + Y.length + k
  cross : ∀ x ∈ X, ∀ y ∈ Y, T x y

def Floor (k a : Nat) (T : Digraph n) : Prop :=
  ∀ X Y, Bad k T X Y → a ≤ X.length ∧ a ≤ Y.length

theorem Bad.dual (b : Bad k T X Y) : Bad k (rev T) Y X :=
  ⟨b.ny,b.nx,b.ly,b.lx,by rw [Nat.add_comm Y.length]; exact b.size,
    fun y hy x hx => b.cross x hx y hy⟩

theorem Floor.dual (f : Floor k a T) : Floor k a (rev T) :=
  fun _ _ b => (f _ _ b.dual).symm

theorem Bad.disjoint (b : Bad k T X Y) (t : Tournament T) (x) (hx : x ∈ X) : x ∉ Y :=
  fun hy => t.1.1 x (b.cross x hx x hy)

theorem Bad.nd (b : Bad k T X Y) (t : Tournament T) : (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨b.nx,b.ny,fun x hx _y hy e => b.disjoint t x hx (e.symm ▸ hy)⟩

end Spanning
