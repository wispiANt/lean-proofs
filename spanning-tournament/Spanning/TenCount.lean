module

public import Spanning.SelectEdge

@[expose] public section
namespace Spanning.Ten
open Classical
variable {n : Nat} {D T : Digraph n} {R C : List (Fin n)}

/-- At least 20 − |R| predecessors of each vertex in R
must come from outside R by flexible closure. -/
theorem exterior (d : Semicomplete D) (h : Strong D 19) (t : Tournament T)
    (nr : R.Nodup) (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (x) (hx : x ∈ R) :
    entries T R x + (20 - R.length) ≤ indeg T x ∧
    ((∃ y, y ∉ R ∧ D y x) → entries T R x + 1 ≤ indeg T x) ∧
    (R.length = 19 → entries T R x + 1 = indeg T x →
      ∀ i ∈ R, i ≠ x → D i x) := by
  let P := (List.finRange n).filter fun y => decide (D y x)
  let L := P.filter fun y => decide (y ∉ R)
  have np : P.Nodup := (List.nodup_finRange n).filter _
  have nl : L.Nodup := np.filter _
  have deg : 19 ≤ P.length := by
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
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨y,yr,e⟩
    have yl : y ∈ L := by simp [L,P,List.mem_finRange,yr,e]
    have := List.length_pos_of_mem yl
    omega
  intro size eq i ir ne
  apply Classical.byContradiction
  intro miss
  have fresh : i ∉ x :: P := by simp [P,ne,miss]
  have more : i :: x :: P ⊆ R ++ L := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|v
    · exact List.mem_append.mpr (.inl ir)
    · exact sub v
  have := (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset more
  simp only [List.length_cons,List.length_append] at this
  omega

/-- Thirteen low vertices force the flexible closure to have order 19. -/
theorem reach_size (d : Semicomplete D) (h : Strong D 19) (t : Tournament T)
    (hn : 36 ≤ n) (nr : R.Nodup) (nc : C.Nodup) (sub : C ⊆ R) (many : 13 ≤ C.length)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (cap : ∀ i ∈ R, indeg T i ≤ 11) (low : ∀ i ∈ C, indeg T i = 10) :
    R.length = 19 := by
  let P := fun z => decide (∃ y, y ∉ R ∧ D y z)
  have bound (L : List (Fin n)) (lr : L ⊆ R) :
      (L.map (entries T R)).sum + (L.filter fun i => decide (i ∈ C)).length +
        (20-R.length)*L.length ≤ 11*L.length ∧
      (L.map (entries T R)).sum + (L.filter fun i => decide (i ∈ C)).length +
        (L.filter P).length ≤ 11*L.length := by
    induction L with
    | nil => simp
    | cons i l ih =>
      have ir := lr (by simp : i ∈ i :: l)
      obtain ⟨one,two,_⟩ := exterior d h t nr closed i ir
      obtain ⟨a,b⟩ := ih (fun _ e => lr (List.mem_cons.mpr (.inr e)))
      have extra : indeg T i + (if i ∈ C then 1 else 0) ≤ 11 := by
        split
        · next e => rw [low i e]; decide
        · exact cap i ir
      have hit : entries T R i + (if P i then 1 else 0) ≤ indeg T i := by
        split
        · next e => exact two (of_decide_eq_true e)
        · omega
      by_cases c : i ∈ C <;> by_cases p : P i = true <;>
        simp [c,p,Nat.mul_succ] at extra hit ⊢ <;> omega
  obtain ⟨first,second⟩ := bound R (fun _ e => e)
  have cnt := internal_count t nr
  have weight : C.length ≤ (R.filter fun i => decide (i ∈ C)).length :=
    nc.length_le_of_subset fun _ h => List.mem_filter.mpr ⟨sub h,decide_eq_true h⟩
  have lower : 19 ≤ R.length := by
    apply Nat.le_of_not_lt
    intro lt
    have q := Nat.mul_le_mul_right R.length (show 22 ≤ 2*(20-R.length)+R.length by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at q
    omega
  have upper : R.length ≤ 22 := by
    apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_le_mul_right R.length (show 23 ≤ R.length by omega)
    omega
  have out : ∃ x, x ∉ R := by
    apply Classical.byContradiction
    intro no
    have inc : List.finRange n ⊆ R := fun i _ => Classical.byContradiction fun e => no ⟨i,e⟩
    have := (List.nodup_finRange n).length_le_of_subset inc
    rw [List.length_finRange] at this
    omega
  have heads : 19 ≤ (R.filter P).length := boundary_heads h nr lower out
  by_cases lt : 20 ≤ R.length
  · have small : R.length = 20 ∨ R.length = 21 ∨ R.length = 22 := by omega
    rcases small with e|e|e <;> rw [e] at cnt <;> omega
  omega

end Spanning.Ten
