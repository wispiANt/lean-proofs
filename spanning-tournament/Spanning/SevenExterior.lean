module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {D T : Digraph n} {R F C : List (Fin n)}

/-- A vertex of R has at most eight predecessors in total. At least
14 − |R| of them must come from outside R by flexible closure. -/
private theorem seven_row (d : Semicomplete D) (h : Strong D 13) (t : Tournament T)
    (nr : R.Nodup) (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (cap : ∀ i ∈ R, indeg T i ≤ 8) (x) (hx : x ∈ R) :
    entries T R x + (14 - R.length) ≤ 8 := by
  let P := (List.finRange n).filter fun y => decide (D y x)
  let L := P.filter fun y => decide (y ∉ R)
  have np : P.Nodup := (List.nodup_finRange n).filter _
  have nl : L.Nodup := np.filter _
  have deg : 13 ≤ P.length := by
    have := strong_indeg h d.1 x
    rw [indeg_eq_filter] at this
    exact this
  have nd : (x :: P).Nodup := List.nodup_cons.mpr ⟨by simp [P,d.1],np⟩
  have sub : x :: P ⊆ R ++ L := by
    intro y hy
    apply List.mem_append.mpr
    rcases List.mem_cons.mp hy with rfl|p
    · exact .inl hx
    by_cases yr : y ∈ R
    · exact .inl yr
    exact .inr (List.mem_filter.mpr ⟨p,decide_eq_true yr⟩)
  have count := nd.length_le_of_subset sub
  rw [List.length_cons,List.length_append] at count
  have cost : entries T R x + L.length ≤ indeg T x := by
    unfold entries
    rw [indeg_eq_filter,← List.length_append]
    apply List.Nodup.length_le_of_subset
    · refine List.nodup_append.mpr ⟨nr.filter _,nl,?_⟩
      intro i hi j hj eq
      subst j
      have out : i ∉ R := of_decide_eq_true (List.mem_filter.mp hj).2
      exact out (List.mem_filter.mp hi).1
    intro y hy
    refine List.mem_filter.mpr ⟨List.mem_finRange y,?_⟩
    rcases List.mem_append.mp hy with loc|ext
    · exact (List.mem_filter.mp loc).2
    obtain ⟨p,out⟩ := List.mem_filter.mp ext
    have yr : y ∉ R := of_decide_eq_true out
    have e : D y x := of_decide_eq_true (List.mem_filter.mp p).2
    have ne : y ≠ x := fun eq => d.1 x (eq ▸ e)
    exact decide_eq_true ((t.1.2 y x ne).resolve_right fun xy => yr (closed x hx y ⟨xy,e⟩))
  have := cap x hx
  omega

/-- If each vertex of a nonempty set pays for q predecessors outside
it before the internal arcs are counted, then |C| + 2q ≤ 17. -/
private theorem seven_size {q : Nat} (t : Tournament T) (nc : C.Nodup) (pos : 0 < C.length)
    (cost : ∀ x ∈ C, entries T C x + q ≤ 8) :
    C.length + 2*q ≤ 17 := by
  have bound (L : List (Fin n)) (sub : L ⊆ C) :
      (L.map (entries T C)).sum + q*L.length ≤ 8*L.length := by
    induction L with
    | nil => simp
    | cons a l ih =>
      have := cost a (sub (by simp))
      have := ih (fun _ e => sub (List.mem_cons.mpr (.inr e)))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have := bound C (fun _ e => e)
  have := internal_count t nc
  apply Nat.le_of_not_lt
  intro gt
  have upper := Nat.mul_lt_mul_of_pos_right gt pos
  rw [Nat.add_mul,Nat.mul_assoc] at upper
  omega

theorem seven_exterior (d : Semicomplete D) (h : Strong D 13) (m : Minimum T D)
    (nr : R.Nodup) (nf : F.Nodup) (nc : C.Nodup) (sf : F ⊆ R) (sc : C ⊆ R)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R) (cap : ∀ i ∈ R, indeg T i ≤ 8)
    (beat : ∀ y ∈ F, ∀ z ∈ C, T y z)
    (cases : (F.length = 7 ∧ R.length = 10+C.length) ∨
      (F.length = 5 ∧ R.length = 7+C.length ∧ C.length ≤ 6)) : False := by
  have row := seven_row d h m.1 nr closed cap
  have := seven_size m.1 nr (by omega) row
  have pos : 0 < C.length := by omega
  have cost (x) (hx : x ∈ C) : entries T C x + (F.length + (14 - R.length)) ≤ 8 := by
    have add : entries T C x + F.length ≤ entries T R x := by
      unfold entries
      rw [← List.length_append]
      apply List.Nodup.length_le_of_subset
      · refine List.nodup_append.mpr ⟨nc.filter _,nf,?_⟩
        intro a ha b hb eq
        subst b
        exact m.1.1.1 a (beat a hb a (List.mem_filter.mp ha).1)
      intro a ha
      rcases List.mem_append.mp ha with e|e
      · exact List.mem_filter.mpr ⟨sc (List.mem_filter.mp e).1,(List.mem_filter.mp e).2⟩
      · exact List.mem_filter.mpr ⟨sf e,decide_eq_true (beat a e x hx)⟩
    have := row x (sc hx)
    omega
  have := seven_size m.1 nc pos cost
  omega

end Spanning
