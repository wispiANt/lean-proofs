module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {D F : Digraph n}

def Forced (D : Digraph n) : Digraph n := fun a b => D a b ∧ ¬ D b a

noncomputable def witnesses (F : Digraph n) (x y : Fin n) : Nat :=
  ((List.finRange n).filter fun z => decide (F x z ∧ F y z)).length +
  ((List.finRange n).filter fun z => decide (F z x ∧ F z y)).length

theorem forced_bound {r : Nat} (d : Semicomplete D) (h : Strong D (2*r+1)) (x : Fin n) :
    indeg (Forced D) x ≤ n-(2*r+2) := by
  let A := (List.finRange n).filter fun y => decide (Forced D y x)
  let B := (List.finRange n).filter fun y => decide (D x y)
  have na : A.Nodup := (List.nodup_finRange n).filter _
  have nb : B.Nodup := (List.nodup_finRange n).filter _
  have both : (A ++ B).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨na,nb,?_⟩
    intro y hy z hz eq
    subst z
    have e : Forced D y x := of_decide_eq_true (List.mem_filter.mp hy).2
    exact e.2 (of_decide_eq_true (List.mem_filter.mp hz).2)
  have all : (x :: (A ++ B)).Nodup :=
    List.nodup_cons.mpr ⟨by simp [A,B,Forced,d.1],both⟩
  have big : 2*r+1 ≤ B.length := by
    have := strong_indeg (rev_strong h) d.1 x
    rw [indeg_eq_filter] at this
    exact this
  have sub : x :: (A ++ B) ⊆ List.finRange n := fun y _ => List.mem_finRange y
  have bound := all.length_le_of_subset sub
  rw [List.length_cons,List.length_append,List.length_finRange] at bound
  rw [indeg_eq_filter]
  change A.length ≤ n-(2*r+2)
  omega

private theorem common_bound {k : Nat} (cap : ∀ z, indeg F z ≤ k) (x : Fin n) :
    ((List.finRange n).map fun y =>
      ((List.finRange n).filter fun z => decide (F x z ∧ F y z)).length).sum ≤
      k * indeg (rev F) x := by
  let G : Digraph n := fun z y => F x z ∧ F y z
  have cost (z : Fin n) : indeg (rev G) z ≤ k * (if F x z then 1 else 0) := by
    by_cases e : F x z
    · simpa [indeg,rev,G,e] using cap z
    · simp [indeg_eq_filter,rev,G,e]
  have rows (l : List (Fin n)) :
      (l.map (indeg (rev G))).sum ≤ k * (l.map fun z => if F x z then 1 else 0).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (cost a) ih
  have eq : (fun y => ((List.finRange n).filter fun z => decide (F x z ∧ F y z)).length) =
      indeg G := by
    funext y
    rw [indeg_eq_filter]
    exact congrArg (fun p => ((List.finRange n).filter p).length)
      (funext fun _ => decide_eq_decide.mpr Iff.rfl)
  rw [eq,indeg_sum_rev G]
  exact rows _

theorem witness_total {k : Nat} (cap : ∀ z, indeg F z ≤ k)
    (out : ∀ z, indeg (rev F) z ≤ k) (x : Fin n) :
    ((List.finRange n).map (witnesses F x)).sum ≤ k * (indeg (rev F) x + indeg F x) := by
  unfold witnesses
  rw [sum_add,Nat.mul_add]
  exact Nat.add_le_add (common_bound cap x) (common_bound out x)

theorem witness_diagonal (F : Digraph n) (x : Fin n) :
    witnesses F x x = indeg (rev F) x + indeg F x := by
  simp [witnesses,indeg_eq_filter,rev]
  exact congrArg (fun p => ((List.finRange n).filter p).length)
    (funext fun _ => decide_eq_decide.mpr Iff.rfl)

private theorem lower_row (f : Fin n → Nat) (x : Fin n) (bad : ∀ y, x ≠ y → 1 ≤ f y)
    (l : List (Fin n)) (nd : l.Nodup) :
    l.length + (if x ∈ l then f x else 1) ≤ (l.map f).sum + 1 ∧
    (l.length + (if x ∈ l then f x else 1) = (l.map f).sum + 1 →
      ∀ y ∈ l, x ≠ y → f y = 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨bound,eq⟩ := ih nd
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.mem_cons]
    by_cases xa : x = a
    · subst a
      simp only [fresh,ite_false] at bound eq
      simp only [true_or,ite_true]
      refine ⟨by omega,?_⟩
      rintro h y (rfl|mem) ne
      · contradiction
      · exact eq (by omega) y mem ne
    · have := bad a xa
      simp only [xa,false_or]
      refine ⟨by omega,?_⟩
      rintro h y (rfl|mem) ne
      · omega
      · exact eq (by omega) y mem ne

/-- The diagonal counts all incident forced arcs. Off the diagonal each
such arc can have at most two partners, leaving equality only at order 13. -/
theorem conflict_equality {r : Nat} (hr : 4 ≤ r) (hn : 2*r+3 ≤ n) (hi : n ≤ 2*r+5)
    (d : Semicomplete D) (h : Strong D (2*r+1))
    (bad : ∀ x y, x ≠ y → 1 ≤ witnesses (Forced D) x y) :
    n = 13 ∧ (∀ x, indeg (Forced D) x = 3) ∧
      ∀ x y, x ≠ y → witnesses (Forced D) x y = 1 := by
  have cap := forced_bound (r := r) d h
  have out : ∀ z, indeg (rev (Forced D)) z ≤ n - (2*r+2) :=
    forced_bound (r := r) (D := rev D) ⟨d.1,fun i j ne => (d.2 i j ne).symm⟩ (rev_strong h)
  have row (x : Fin n) : n = 13 ∧ indeg (Forced D) x = 3 ∧
      ∀ y, x ≠ y → witnesses (Forced D) x y = 1 := by
    have ub := witness_total cap out x
    obtain ⟨lb,tight⟩ := lower_row _ x (bad x) _ (List.nodup_finRange n)
    simp only [List.length_finRange,List.mem_finRange,ite_true,witness_diagonal] at lb tight
    have := cap x
    have := out x
    have size : n-(2*r+2) = 1 ∨ n-(2*r+2) = 2 ∨ n-(2*r+2) = 3 := by omega
    rcases size with e|e|e
    · rw [e,Nat.one_mul] at ub
      omega
    · rw [e] at ub
      omega
    · rw [e] at ub
      exact ⟨by omega,by omega,fun y ne => tight (by omega) y trivial ne⟩
  exact ⟨(row ⟨0,by omega⟩).1,fun x => (row x).2.1,fun x => (row x).2.2⟩

end Spanning
