module
public import FourHoles.Sharp.Clear
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {A B R S : Finset Point} {a b c z v : Point}

structure Siblings (A B : Finset Point) : Prop where
  dis : Disjoint A B
  gp : GeneralPosition (A ∪ B)
  ab : Misses A B
  ba : Misses B A

theorem Siblings.symm (h : Siblings A B) : Siblings B A :=
  ⟨h.dis.symm,by rw [Finset.union_comm]; exact h.gp,h.ba,h.ab⟩

theorem pairHole (s : Siblings A B) (eq : R ∪ S = A ∪ B)
    (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ B) (hv : v ∈ B)
    (ab : precedes a b z) (zv : precedes z v a) (u : Clear A z a b) (w : Clear B a z v)
    (mono : ({a,v,z,b} : Finset Point) ⊆ R ∨ ({a,v,z,b} : Finset Point) ⊆ S) :
    HasHole R S := by
  have e := clearEmpty s.gp s.dis s.ba ha hb hz ab u
  have f := (clearEmpty s.symm.gp s.dis.symm s.ab hz hv ha zv w).perm.swap
  rw [Finset.union_comm] at f
  have t := ab.change s.ab ha hb hz hv
  have r := zv.change s.ba hz hv ha hb
  apply diagonal (by rw [eq]; exact s.gp) mono
  · rw [rotate z a v,swapLast,neg_pos]; exact zv
  · rw [swapLast,neg_pos]; exact t
  · rw [swapLast,neg_pos]; exact ab
  · rw [reverseArea,neg_pos]; exact r
  · rwa [eq]
  · rw [eq]; exact e.swap

theorem tripleHole (s : Siblings A B) (eq : R ∪ S = A ∪ B)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hz : z ∈ B)
    (ab : precedes a b z) (bc : precedes b c z) (ac : precedes a c z)
    (cap : area a b c < 0) (u : Clear A z a b) (w : Clear A z b c)
    (mono : ({z,c,b,a} : Finset Point) ⊆ R ∨ ({z,c,b,a} : Finset Point) ⊆ S) :
    HasHole R S := by
  have e := clearEmpty s.gp s.dis s.ba ha hb hz ab u
  have f := clearEmpty s.gp s.dis s.ba hb hc hz bc w
  apply diagonal (by rw [eq]; exact s.gp) mono
  · rw [rotate b z c,swapLast,neg_pos]; exact bc
  · rw [rotate a z c,swapLast,neg_pos]; exact ac
  · rw [rotate a z b,swapLast,neg_pos]; exact ab
  · rw [rotate a c b,swapLast,neg_pos]; exact cap
  · rw [eq]; exact f.perm.swap
  · rw [eq]; exact e.perm.swap
end FourHoles.CornerGeometry
