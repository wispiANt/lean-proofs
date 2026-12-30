module

public import Spanning.EightA
public import Spanning.EightB
public import Spanning.EightC
public import Spanning.EightArithmetic
public import Spanning.SevenCover

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T D : Digraph n} {X Y L : List (Fin n)}

private theorem split_sum (f : Fin n → Nat) (X : List (Fin n)) (P : Fin n → Prop) (nd : X.Nodup) :
    ∃ A B : List (Fin n), A.Nodup ∧ B.Nodup ∧ A.length + B.length = X.length ∧
      (∀ x, x ∈ A ↔ x ∈ X ∧ P x) ∧ (∀ x, x ∈ B ↔ x ∈ X ∧ ¬ P x) ∧
      (A.map f).sum + (B.map f).sum = (X.map f).sum := by
  let p (x) := decide (P x)
  refine ⟨X.filter p,X.filter (fun x => !p x),nd.filter _,nd.filter _,?_,?_,?_,?_⟩
  · simpa only [List.length_append] using (List.filter_append_perm p X).length_eq
  · simp [p]
  · simp [p]
  · clear nd
    induction X with
    | nil => rfl
    | cons i l ih => cases e : p i <;> simp [e] <;> omega

private theorem outside_length {C : List (Fin n)} (t : Tournament T) (b : Bad 8 T X Y)
    (nc : C.Nodup) (out : ∀ z ∈ C, z ∉ X ∧ z ∉ Y) : C.length ≤ 7 := by
  have nd : ((X ++ Y) ++ C).Nodup := by
    refine List.nodup_append.mpr ⟨b.nd t,nc,?_⟩
    intro i hi j hj eq
    subst j
    exact (List.mem_append.mp hi).elim (out i hj).1 (out i hj).2
  have le := nd.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
  simp only [List.length_append,List.length_finRange] at le
  have := b.size
  omega

theorem eight_hit (hn : 28 ≤ n) (d : Semicomplete D) (h : Strong D 15) (m : Minimum T D)
    (b : Bad 8 T X Y) (a : 3 ≤ X.length) (u : X.length ≤ 4) (big : 16 ≤ Y.length)
    (nl : L.Nodup) (sub : L ⊆ X) (ll : 2 ≤ L.length) (tri : X.length = 3 → 3 ≤ L.length)
    (low : ∀ x ∈ L, indeg T x = 8) (one : ∀ x ∈ L, entries T X x = 1) :
    ∃ x ∈ L, ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ indeg T y = 9 := by
  apply Classical.byContradiction
  intro none
  let R := (List.finRange n).filter fun i => decide (∃ x ∈ L, Reach (Flex T D) [] x i)
  have nr : R.Nodup := (List.nodup_finRange n).filter _
  have mr (i) : i ∈ R ↔ ∃ x ∈ L, Reach (Flex T D) [] x i := by simp [R,List.mem_finRange]
  have lr : L ⊆ R := fun x hx => (mr x).mpr ⟨x,hx,.refl (by simp)⟩
  have closed (i) (hi : i ∈ R) (j) (ij : Flex T D i j) : j ∈ R := by
    obtain ⟨x,hx,p⟩ := (mr i).mp hi
    exact (mr j).mpr ⟨x,hx,.step p ij (by simp)⟩
  have bound (i) (hi : i ∈ R) : indeg T i ≤ 9 := by
    obtain ⟨x,hx,p⟩ := (mr i).mp hi
    have := reachable_bound m p
    rw [low x hx] at this
    exact this
  obtain ⟨A,W,na,nw,law,ma,mw,sa⟩ := split_sum (entries T R) R (· ∈ X) nr
  obtain ⟨B,C,nb,nc,lbc,mb',mc,sb⟩ := split_sum (entries T R) W (· ∈ Y) nw
  have mb (i) : i ∈ B ↔ i ∈ R ∧ i ∈ Y := by
    rw [mb',mw]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,fun ix => b.disjoint m.1 i ix e.2⟩,e.2⟩⟩
  have out (i) (hi : i ∈ C) : i ∉ X ∧ i ∉ Y :=
    ⟨((mw i).mp ((mc i).mp hi).1).2,((mc i).mp hi).2⟩
  have cr : C ⊆ R := fun i hi => ((mw i).mp ((mc i).mp hi).1).1
  have la : L.length ≤ A.length :=
    nl.length_le_of_subset (fun x hx => (ma x).mpr ⟨lr hx,sub hx⟩)
  have by' : B ⊆ Y := fun i hi => ((mb i).mp hi).2
  obtain ⟨F,nf,lf,avail⟩ := available m.1 h b nl sub (by omega)
  have fb : F ⊆ B := by
    intro i hi
    obtain ⟨iy,x,xl,e⟩ := avail i hi
    exact (mb i).mpr ⟨closed x (lr xl) i ⟨b.cross x (sub xl) i iy,e⟩,iy⟩
  have strict (i) (hi : i ∈ F) (two : 2 ≤ entries T Y i) : indeg T i ≤ 8 := by
    obtain ⟨iy,x,xl,e⟩ := avail i hi
    have ne : indeg T i ≠ 9 := fun eq => none ⟨x,xl,i,iy,e,two,eq⟩
    have := bound i ((mb i).mp (fb hi)).1
    omega
  obtain ⟨H,nh,hb,hit,cover⟩ := seven_cover h m b nr closed na nb ma mb (by omega) big
  have exactC (i) : i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y := by rw [mc,mw,and_assoc]
  have costA := eight_a m.1 b nr na nl (fun x hx => (ma x).mpr ⟨lr hx,sub hx⟩)
    ma exactC one bound
  obtain ⟨e,score,costB⟩ := eight_b m.1 b nr na nb nf nh ma mb fb hb hit bound strict a u
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < L.length by omega)
  obtain ⟨costC,lower⟩ := eight_c d h m hn nr nc cr closed bound ⟨x,lr hx,Nat.le_of_eq (low x hx)⟩
  have small := outside_length m.1 b nc out
  have ha := na.length_le_of_subset (l₂ := X) (fun i hi => ((ma i).mp hi).2)
  have fu := nf.length_le_of_subset fb
  have ju := nh.length_le_of_subset hb
  have short : B.length < 16 := by
    apply Nat.lt_of_not_ge
    intro ge
    have := Nat.mul_le_mul_right B.length ge
    have := Nat.mul_le_mul_right B.length a
    omega
  have count := internal_count m.1 nr
  exact eight_arithmetic (l := L.length) (c := C.length) (by omega) lower small (by omega)
    la ha fu (by omega) ju (by omega) score (by omega)

end Spanning
