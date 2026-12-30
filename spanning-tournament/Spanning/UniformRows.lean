module

public import Spanning.SelectEdge
public import Spanning.Conflict

@[expose] public section
namespace Spanning
open Classical
variable {n k K : Nat} {D T : Digraph n} {R L F : List (Fin n)}

/-- Count the host predecessors and forced exits together. Every exterior
host predecessor contributes an incoming tournament edge by closure. -/
theorem retained_row (hk : 1 ≤ k) (d : Semicomplete D) (h : Strong D (2*k-1))
    (t : Tournament T) (nr : R.Nodup) (nl : L.Nodup) (sub : L ⊆ R)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R) (i) (hi : i ∈ R) :
    entries T R i + 2*k + entries (rev (Forced D)) L i ≤ indeg T i + R.length ∧
    ((∃ j, j ∉ R ∧ D j i) → entries T R i + 1 ≤ indeg T i) := by
  let A := (List.finRange n).filter fun j => decide (D j i)
  let B := L.filter fun j => decide (Forced D i j)
  let E := A.filter fun j => decide (j ∉ R)
  let I := R.filter fun j => decide (T j i)
  have ma (j) : j ∈ A ↔ D j i := by simp [A]
  have mb (j) : j ∈ B ↔ j ∈ L ∧ Forced D i j := by simp [B]
  have me (j) : j ∈ E ↔ D j i ∧ j ∉ R := by simp [E,ma]
  have na : A.Nodup := (List.nodup_finRange n).filter _
  have both : (i :: (A ++ B)).Nodup := by
    refine List.nodup_cons.mpr ⟨by simp [ma,mb,d.1,Forced],List.nodup_append.mpr
      ⟨na,nl.filter _,?_⟩⟩
    intro a ha b hb eq
    exact ((mb b).mp hb).2.2 ((ma b).mp (eq ▸ ha))
  have incl : i :: (A ++ B) ⊆ R ++ E := by
    intro j hj
    apply List.mem_append.mpr
    rcases List.mem_cons.mp hj with rfl|h'
    · exact .inl hi
    rcases List.mem_append.mp h' with ja|jb
    · exact or_iff_not_imp_left.mpr fun out => (me j).mpr ⟨(ma j).mp ja,out⟩
    exact .inl (sub ((mb j).mp jb).1)
  have count := both.length_le_of_subset incl
  rw [List.length_cons,List.length_append,List.length_append] at count
  have nd : (I ++ E).Nodup := by
    refine List.nodup_append.mpr ⟨nr.filter _,na.filter _,?_⟩
    intro a ha b hb eq
    exact ((me b).mp hb).2 (eq ▸ (List.mem_filter.mp ha).1)
  have enter : I ++ E ⊆ (List.finRange n).filter fun j => decide (T j i) := by
    intro j hj
    refine List.mem_filter.mpr ⟨List.mem_finRange j,?_⟩
    rcases List.mem_append.mp hj with ji|je
    · exact (List.mem_filter.mp ji).2
    obtain ⟨arc,out⟩ := (me j).mp je
    exact decide_eq_true ((t.1.2 j i (fun eq => out (eq.symm ▸ hi))).resolve_right
      fun e => out (closed i hi j ⟨e,arc⟩))
  have total := nd.length_le_of_subset enter
  rw [List.length_append,← indeg_eq_filter] at total
  have pred : 2*k-1 ≤ A.length := by
    have := strong_indeg h d.1 i
    rwa [indeg_eq_filter] at this
  change I.length + 2*k + B.length ≤ indeg T i + R.length ∧ (_ → I.length + 1 ≤ indeg T i)
  refine ⟨by omega,?_⟩
  rintro ⟨j,out,e⟩
  have := List.length_pos_of_mem ((me j).mpr ⟨e,out⟩)
  omega

theorem entries_swap (F : Digraph n) (L R : List (Fin n)) :
    (L.map (entries F R)).sum = (R.map (entries (rev F) L)).sum := by
  have eq (U : Digraph n) (S : List (Fin n)) :
      entries U S = fun i => (S.map fun j => if U j i then 1 else 0).sum := by
    funext i
    induction S with
    | nil => rfl
    | cons j s ih =>
      unfold entries at *
      by_cases e : U j i <;> simp [e,ih,Nat.add_comm]
  rw [eq F R,eq (rev F) L]
  exact swap_sum L R (fun i j => if F j i then 1 else 0)

/-- Sum the retained rows. The lower endpoint uses the host semidegree.
For the upper endpoint, each exterior entry costs a score unit, in
addition to the units saved on the low vertices. -/
theorem uniform_range (hk : 11 ≤ k) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (t : Tournament T)
    (nr : R.Nodup) (nf : F.Nodup) (fr : F ⊆ R)
    (large : k+5 ≤ F.length ∨ K ≤ k+1 ∧ k+3 ≤ F.length)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (cap : ∀ i ∈ R, indeg T i ≤ K) (low : ∀ i ∈ F, indeg T i < K)
    (kk : K ≤ k+2) : 2*k-4 ≤ R.length ∧ R.length ≤ 2*k+1 := by
  let ext (i) := ∃ j, j ∉ R ∧ D j i
  let heads (S : List (Fin n)) := S.filter fun i => decide (ext i)
  let good (S : List (Fin n)) := S.filter fun i => decide (i ∈ F)
  have row := retained_row (by omega) d h t nr nf fr closed
  have score (i) (hi : i ∈ R) : entries T R i ≤ indeg T i := by
    rw [indeg_eq_filter]
    exact entries_le T nr (X := List.finRange n) (fun j _ => List.mem_finRange j) i
  have sums (S : List (Fin n)) (sr : S ⊆ R) :
      (S.map (entries T R)).sum + 2*k*S.length ≤ (S.map (indeg T)).sum + R.length*S.length ∧
      (S.map (entries T R)).sum + (heads S).length ≤ (S.map (indeg T)).sum ∧
      (S.map (indeg T)).sum + (good S).length ≤ K*S.length := by
    induction S with
    | nil => simp [heads,good]
    | cons i s ih =>
      have hi := sr (List.mem_cons_self ..)
      obtain ⟨first,second,last⟩ := ih (fun _ h => sr (List.mem_cons_of_mem _ h))
      obtain ⟨left,right⟩ := row i hi
      have := score i hi
      have := cap i hi
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,
        Nat.mul_succ,Nat.mul_succ,Nat.mul_succ]
      refine ⟨by omega,?_,?_⟩
      · unfold heads at *
        by_cases e : ext i
        · have := right e
          simp [e]
          omega
        simp [e]
        omega
      · unfold good at *
        by_cases e : i ∈ F
        · have := low i e
          simp [e]
          omega
        simp [e]
        omega
  obtain ⟨lower,upper,budget⟩ := sums R (fun _ h => h)
  have saved : F.length ≤ (good R).length := nf.length_le_of_subset
    (fun _ h => List.mem_filter.mpr ⟨fr h,decide_eq_true h⟩)
  have := nf.length_le_of_subset fr
  have total := internal_count t nr
  have mul := Nat.mul_le_mul_right R.length kk
  rw [Nat.add_mul] at mul
  rw [Nat.mul_assoc] at lower
  constructor
  · apply Nat.le_of_not_gt
    intro tiny
    have sq := Nat.mul_le_mul_right R.length (show R.length + 5 ≤ 2*k by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at sq
    omega
  apply Nat.le_of_not_gt
  intro big
  have size := (score_limit t nr (g := K) (fun i hi => Nat.le_trans (score i hi) (cap i hi))).1
  have out : ∃ x, x ∉ R := by
    apply Classical.byContradiction
    intro no
    have incl : List.finRange n ⊆ R := fun i _ => Classical.byContradiction fun e => no ⟨i,e⟩
    have := (List.nodup_finRange n).length_le_of_subset incl
    rw [List.length_finRange] at this
    omega
  have boundary : 2*k-1 ≤ (heads R).length := boundary_heads h nr (by omega) out
  have slack := Nat.mul_le_mul_right (R.length - (2*k+2)) (show 3 ≤ R.length by omega)
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm R.length (2*k+2),Nat.add_mul,Nat.mul_assoc] at slack
  have sq := Nat.mul_le_mul_right R.length (show 2*k+2 ≤ R.length by omega)
  rw [Nat.add_mul,Nat.mul_assoc] at sq
  rcases large with many|⟨smaller,_⟩
  · omega
  have := Nat.mul_le_mul_right R.length smaller
  rw [Nat.add_mul,Nat.one_mul] at this
  omega

end Spanning
