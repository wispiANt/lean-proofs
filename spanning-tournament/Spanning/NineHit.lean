module

public import Spanning.NineA
public import Spanning.NineB
public import Spanning.NineC
public import Spanning.NineArithmetic
public import Spanning.SevenCover

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y L : List (Fin n)}

theorem split_closure_sum (f : Fin n → Nat) (X : List (Fin n)) (P : Fin n → Prop) (nd : X.Nodup) :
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

theorem closure_outside_length {C : List (Fin n)} (t : Tournament T) (b : Bad k T X Y)
    (nc : C.Nodup) (out : ∀ z ∈ C, z ∉ X ∧ z ∉ Y) : C.length < k := by
  have nd : ((X ++ Y) ++ C).Nodup := by
    refine List.nodup_append.mpr ⟨b.nd t,nc,?_⟩
    intro i hi j hj eq
    subst j
    exact (List.mem_append.mp hi).elim (out i hj).1 (out i hj).2
  have le := nd.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
  simp only [List.length_append,List.length_finRange] at le
  have := b.size
  omega

/-- Numerical conditions on the three parts of the flexible closure.
The extra parameter e counts the exceptional heads charged in block B. -/
def ScoreBounds (w k a l h u c r f j e : Nat) : Prop :=
  h + u + c = r ∧ 2*k-2 ≤ r ∧ c < k ∧ l ≤ h ∧ h ≤ a ∧
  k+l ≤ f+a ∧ j ≤ u ∧ k+h ≤ j+a ∧ (a+c ≤ k-w → e = 0) ∧
  u*u + 2*(j+f+(k-w-a)*e + a*u) ≤ (2*k+3)*u ∧
  r*r + 2*((k+1)*h + (a-h)*u + j + f + max ((2*k-r)*c) (c-(r-(2*k-1)))) + h ≤
    (2*k+3)*r + h*h + 2*(c*h) + 2*e

/-- If no edge reaches a vertex of degree k+1 with more than w internal losses,
the closure yields a solution to the numerical constraints. -/
theorem block_witness_at {w : Nat} (hk : 9 ≤ k) (hn : 2*k+4 ≤ n) (d : Semicomplete D)
    (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (a : 3 ≤ X.length) (room : X.length + w ≤ k) (big : 2*k-1 ≤ Y.length)
    (nl : L.Nodup) (sub : L ⊆ X) (ll : 1 ≤ L.length)
    (low : ∀ x ∈ L, indeg T x = k)
    (none : ¬ ∃ x ∈ L, ∃ y ∈ Y, D y x ∧ w+1 ≤ entries T Y y ∧ indeg T y = k+1) :
    ∃ (R A B C F H : List (Fin n)) (e : Nat),
      ScoreBounds w k X.length L.length A.length B.length C.length R.length F.length H.length e ∧
      R.Nodup ∧ A.Nodup ∧ B.Nodup ∧ C.Nodup ∧ F.Nodup ∧ H.Nodup ∧ F ⊆ B ∧ H ⊆ B ∧
      (∀ i, i ∈ A ↔ i ∈ R ∧ i ∈ X) ∧ (∀ i, i ∈ B ↔ i ∈ R ∧ i ∈ Y) ∧
      (∀ i, i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y) ∧
      (∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R) ∧ (∀ i ∈ R, indeg T i ≤ k+1) ∧
      (∀ i ∈ F, w+1 ≤ entries T Y i → indeg T i ≤ k) ∧
      (∀ i ∈ H, ∃ j ∈ Y, j ∉ B ∧ T j i) ∧
      (A.map (entries T R)).sum + (B.map (entries T R)).sum +
        (C.map (entries T R)).sum = (R.map (entries T R)).sum := by
  let R := (List.finRange n).filter fun i => decide (∃ x ∈ L, Reach (Flex T D) [] x i)
  have nr : R.Nodup := (List.nodup_finRange n).filter _
  have mr (i) : i ∈ R ↔ ∃ x ∈ L, Reach (Flex T D) [] x i := by simp [R,List.mem_finRange]
  have lr : L ⊆ R := fun x hx => (mr x).mpr ⟨x,hx,.refl (by simp)⟩
  have closed (i) (hi : i ∈ R) (j) (ij : Flex T D i j) : j ∈ R := by
    obtain ⟨x,hx,p⟩ := (mr i).mp hi
    exact (mr j).mpr ⟨x,hx,.step p ij (by simp)⟩
  have bound (i) (hi : i ∈ R) : indeg T i ≤ k+1 := by
    obtain ⟨x,hx,p⟩ := (mr i).mp hi
    have := reachable_bound m p
    rw [low x hx] at this
    exact this
  obtain ⟨A,W,na,nw,law,ma,mw,sa⟩ := split_closure_sum (entries T R) R (· ∈ X) nr
  obtain ⟨B,C,nb,nc,lbc,mb',mc,sb⟩ := split_closure_sum (entries T R) W (· ∈ Y) nw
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
  have strict (i) (hi : i ∈ F) (many : w+1 ≤ entries T Y i) : indeg T i ≤ k := by
    obtain ⟨iy,x,xl,e⟩ := avail i hi
    have ne : indeg T i ≠ k+1 := fun eq => none ⟨x,xl,i,iy,e,many,eq⟩
    have := bound i ((mb i).mp (fb hi)).1
    omega
  obtain ⟨H,nh,hb,hit,cover⟩ := seven_cover_at h m b nr closed na nb ma mb (by omega) big
  have exactC (i) : i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y := by rw [mc,mw,and_assoc]
  have costA := block_a m.1 b nr na ma exactC
  obtain ⟨e,zero,score,costB⟩ := block_b_at room m.1 b nr na nb nf nh ma mb exactC fb hb hit bound strict
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < L.length by omega)
  obtain ⟨costC,lower⟩ := block_c hk d h m hn nr nc cr closed bound ⟨x,lr hx,Nat.le_of_eq (low x hx)⟩
  have small := closure_outside_length m.1 b nc out
  have ha := na.length_le_of_subset (l₂ := X) (fun i hi => ((ma i).mp hi).2)
  have fu := nf.length_le_of_subset fb
  have ju := nh.length_le_of_subset hb
  have short : B.length < 2*k-1 := by
    apply Nat.lt_of_not_ge
    intro ge
    have sq := Nat.mul_le_mul_right B.length (show 2*k ≤ B.length+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at sq
    have := Nat.mul_le_mul_right B.length a
    rw [Nat.add_mul] at score
    have pos : 0 < B.length := by omega
    omega
  have count := internal_count m.1 nr
  refine ⟨R,A,B,C,F,H,e,?_,nr,na,nb,nc,nf,nh,fb,hb,ma,mb,exactC,closed,bound,
    strict,hit,by omega⟩
  refine ⟨by omega,lower,small,la,ha,by omega,ju,by omega,zero,score,?_⟩
  have partition : (k+1)*R.length = (k+1)*A.length + (k+1)*B.length + (k+1)*C.length := by
    rw [← Nat.mul_add,← Nat.mul_add, Nat.add_assoc, lbc, law]
  rw [Nat.add_mul k 1,Nat.one_mul] at partition
  rw [Nat.add_mul (2*k) 3, Nat.mul_assoc 2 k]
  omega

theorem block_hit_at {w : Nat} (hk : 9 ≤ k) (hn : 2*k+4 ≤ n) (d : Semicomplete D)
    (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (a : 3 ≤ X.length) (room : X.length + w ≤ k) (big : 2*k-1 ≤ Y.length)
    (nl : L.Nodup) (sub : L ⊆ X) (ll : 1 ≤ L.length)
    (low : ∀ x ∈ L, indeg T x = k)
    (impossible : ∀ h u c r f j e, ScoreBounds w k X.length L.length h u c r f j e → False) :
    ∃ x ∈ L, ∃ y ∈ Y, D y x ∧ w+1 ≤ entries T Y y ∧ indeg T y = k+1 := by
  apply Classical.byContradiction
  intro none
  obtain ⟨A,B,C,R,F,H,e,counts,_⟩ := block_witness_at hk hn d h m b a room big nl sub ll low none
  exact impossible _ _ _ _ _ _ _ counts

abbrev ClosureBounds := ScoreBounds 1

theorem block_hit (hk : 9 ≤ k) (hn : 2*k+4 ≤ n) (d : Semicomplete D)
    (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (a : 3 ≤ X.length) (u : X.length ≤ 4) (big : 2*k ≤ Y.length)
    (nl : L.Nodup) (sub : L ⊆ X) (ll : 2 ≤ L.length)
    (low : ∀ x ∈ L, indeg T x = k)
    (impossible : ∀ h u c r f j e, ClosureBounds k X.length L.length h u c r f j e → False) :
    ∃ x ∈ L, ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ indeg T y = k+1 := by
  exact block_hit_at (w := 1) hk hn d h m b a (by omega) (by omega) nl sub (by omega) low impossible

theorem nine_hit (hn : 32 ≤ n) (d : Semicomplete D) (h : Strong D 17) (m : Minimum T D)
    (b : Bad 9 T X Y) (a : 3 ≤ X.length) (u : X.length ≤ 4) (big : 18 ≤ Y.length)
    (nl : L.Nodup) (sub : L ⊆ X) (ll : 2 ≤ L.length) (tri : X.length = 3 → 3 ≤ L.length)
    (low : ∀ x ∈ L, indeg T x = 9) (_one : ∀ x ∈ L, entries T X x = 1) :
    ∃ x ∈ L, ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ indeg T y = 10 := by
  apply block_hit (k := 9) (by decide) (by omega) d h m b a u big nl sub ll low
  intro h' u' c r f j e counts
  obtain ⟨size,lower,small,lh,ha,fl,ju,jl,zero,localBound,total⟩ := counts
  exact nine_arithmetic (l := L.length) (c := c) size lower (by omega) (by omega)
    lh ha fl ju jl zero localBound total

end Spanning
