module

public import Spanning.FourteenFourScore
public import Spanning.FourteenFourCharge

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y L : List (Fin n)}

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

private theorem outside_length {C : List (Fin n)} (t : Tournament T) (b : Bad k T X Y)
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

/-- For a source of order four, either a high head is available or
a triangle can be reversed through a vertex beating the entire source. -/
theorem fourteen_four_move (hk : 13 ≤ k) (hi : k ≤ 17) (hn : 4*k-4 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (eq : X.length = 4) (big : 2*k ≤ Y.length)
    (nl : L.Nodup) (sub : L ⊆ X) (ll : 2 ≤ L.length) (low : ∀ x ∈ L, indeg T x = k) :
    ∃ x ∈ L, ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ (indeg T y = k+1 ∨
      ∃ z, z ∉ X ∧ z ∉ Y ∧ Flex T D y z ∧ D x z ∧ ∀ i ∈ X, T z i) := by
  apply Classical.byContradiction
  intro none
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
  have strict (i) (hi : i ∈ F) (many : 2 ≤ entries T Y i) : indeg T i ≤ k := by
    obtain ⟨iy,x,xl,e⟩ := avail i hi
    have ne : indeg T i ≠ k+1 := fun eq => none ⟨x,xl,i,iy,e,many,.inl eq⟩
    have := bound i ((mb i).mp (fb hi)).1
    omega
  obtain ⟨H,nh,hb,hit,cover⟩ := seven_cover_at h m b nr closed na nb ma mb (by omega) (by omega)
  have exactC (i) : i ∈ C ↔ i ∈ R ∧ i ∉ X ∧ i ∉ Y := by rw [mc,mw,and_assoc]
  have costA := block_a m.1 b nr na ma exactC
  obtain ⟨e,zero,score,costB⟩ := block_b_at (w := 1) (by omega) m.1 b nr na nb nf nh ma mb exactC fb hb hit bound strict
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < L.length by omega)
  obtain ⟨costC,lower⟩ := block_c (by omega) d h m (by omega) nr nc cr closed bound ⟨x,lr hx,Nat.le_of_eq (low x hx)⟩
  have small := outside_length m.1 b nc out
  have ha := na.length_le_of_subset (l₂ := X) (fun i hi => ((ma i).mp hi).2)
  have fu := nf.length_le_of_subset fb
  have ju := nh.length_le_of_subset hb
  have short : B.length < 2*k-1 := by
    apply Nat.lt_of_not_ge
    intro ge
    have sq := Nat.mul_le_mul_right B.length (show 2*k ≤ B.length+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at sq
    have := Nat.mul_le_mul_right B.length (show 3 ≤ X.length by omega)
    rw [Nat.add_mul] at score
    have pos : 0 < B.length := by omega
    omega
  have count := internal_count m.1 nr
  have partition : (k+1)*R.length = (k+1)*A.length + (k+1)*B.length + (k+1)*C.length := by
    rw [← Nat.mul_add,← Nat.mul_add, Nat.add_assoc, lbc, law]
  rw [Nat.add_mul k 1,Nat.one_mul] at partition
  let M := max ((2*k-R.length)*C.length) (C.length-(R.length-(2*k-1)))
  have charge (q : Nat) (extra : (C.map (entries T R)).sum + M + q ≤ (k+1)*C.length) :
      R.length*R.length + 2*((k+1)*A.length + (X.length-A.length)*B.length + H.length +
        (F.length+q) + M) + A.length ≤
        (2*k+3)*R.length + A.length*A.length + 2*(C.length*A.length) + 2*e := by
    rw [Nat.add_mul (2*k) 3, Nat.mul_assoc 2 k]
    omega
  have counts : ScoreBounds 1 k X.length L.length A.length B.length C.length R.length
      F.length H.length e := by
    refine ⟨by omega,lower,small,la,ha,by omega,ju,by omega,zero,score,?_⟩
    exact charge 0 costC
  obtain ⟨rs,le⟩ := fourteen_four_score hk hi eq ll counts (charge 0 costC)
  have high : ∃ y ∈ F, (k-2)/2 ≤ entries T B y := by
    apply Classical.byContradiction
    intro no
    have limit (i) (fi : i ∈ F) : entries T F i ≤ (k-2)/2-1 := by
      have := entries_le T nf fb i
      have lt := Nat.lt_of_not_le (fun ge => no ⟨i,fi,ge⟩)
      omega
    have := (score_limit m.1 nf limit).1
    omega
  obtain ⟨y,fy,q⟩ := high
  obtain ⟨yy,v,vl,e'⟩ := avail y fy
  have qy : 2 ≤ entries T Y y := by have := entries_le T nb by' y; omega
  have many := fourteen_exits hk d h m.1 b nb mb exactC closed y (fb fy) (strict y fy qy) q
  have deg (i) := (minimum_semidegree (by omega) (by omega) d h m i).1
  let excess := (k-2)/2+k-B.length-2
  have extra := fourteen_charge hk d h m.1 m.2.1 b eq nr nc cr out deg closed bound rs
    v (sub vl) (lr vl) y excess (by unfold excess; omega) (by
      intro z zc flex beats back
      exact none ⟨v,vl,y,yy,e',qy,.inr ⟨z,(out z zc).1,(out z zc).2,flex,back,beats⟩⟩)
  have bad := (fourteen_four_score hk hi eq ll counts (charge excess extra)).2
  unfold excess at bad
  omega

end Spanning
