module

public import Spanning.Cuts
public import Spanning.Degree

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {D : Digraph n} {R : List (Fin n)}

private theorem survivor (nd : R.Nodup) (s : List (Fin n)) (lt : s.length < R.length) :
    ∃ y, y ∈ R ∧ y ∉ s := by
  apply Classical.byContradiction
  intro bad
  have sub : R ⊆ s := by
    intro y hy
    exact Classical.byContradiction fun h => bad ⟨y,hy,h⟩
  exact Nat.not_le_of_lt lt (nd.length_le_of_subset sub)

/-- Deleting the heads of all arcs entering R separates its survivors from the exterior. -/
theorem boundary_heads (h : Strong D k) (nd : R.Nodup) (sz : k ≤ R.length)
    (ext : ∃ x, x ∉ R) :
    k ≤ (R.filter (fun y => decide (∃ x, x ∉ R ∧ D x y))).length := by
  let s := R.filter (fun y => decide (∃ x, x ∉ R ∧ D x y))
  apply Nat.le_of_not_lt
  intro lt
  have ns : s.Nodup := List.Nodup.sublist List.filter_sublist nd
  obtain ⟨x,hx⟩ := ext
  obtain ⟨y,hy,ys⟩ := survivor nd s (Nat.lt_of_lt_of_le lt sz)
  have xs : x ∉ s := fun e => hx (List.mem_filter.mp e).1
  obtain ⟨a,b,_,bs,ha,hb,e⟩ :=
    (strong_iff_cuts.mp h).2 s ns lt (fun t => t ∉ R) x y xs ys hx (fun f => f hy)
  exact bs (List.mem_filter.mpr ⟨Classical.byContradiction hb, decide_eq_true ⟨a,ha,e⟩⟩)

theorem indeg_eq_filter (D : Digraph n) (y : Fin n) :
    indeg D y = ((List.finRange n).filter (fun x => decide (D x y))).length := by
  unfold indeg
  induction List.finRange n with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : D a y <;> simp [ha,ih,Nat.add_comm]

/-- Removing all predecessors of y would leave y unreachable from any other survivor. -/
theorem strong_indeg (h : Strong D k) (loopless : ∀ x, ¬ D x x) (y : Fin n) :
    k ≤ indeg D y := by
  rw [indeg_eq_filter]
  let s := (List.finRange n).filter (fun x => decide (D x y))
  apply Nat.le_of_not_lt
  intro lt
  have ns : s.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have ys : y ∉ s := by simp [s,loopless]
  have short : (y :: s).length < (List.finRange n).length := by
    rw [List.length_cons, List.length_finRange]
    exact Nat.lt_of_le_of_lt lt h.1
  obtain ⟨x,_,hx⟩ := survivor (List.nodup_finRange n) (y :: s) short
  simp only [List.mem_cons,not_or] at hx
  obtain ⟨a,b,as,_,_,hb,e⟩ :=
    (strong_iff_cuts.mp h).2 s ns lt (· ≠ y) x y hx.2 ys hx.1 (fun f => f rfl)
  have eq : b = y := Classical.byContradiction hb
  subst b
  exact as (List.mem_filter.mpr ⟨List.mem_finRange a,decide_eq_true e⟩)

end Spanning
