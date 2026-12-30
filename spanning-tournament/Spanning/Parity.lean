module

public import Spanning.Conflict

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat}

private def total (f : Fin n → Fin n → Fin n → Nat) : Nat :=
  ((List.finRange n).map fun y =>
    ((List.finRange n).map fun x => ((List.finRange n).map (f y x)).sum).sum).sum

private theorem rotate_total (f : Fin n → Fin n → Fin n → Nat) :
    total f = total (fun y x z => f x z y) := by
  let V := List.finRange n
  have inner (a : Fin n) := swap_sum V V (f a)
  calc
    total f = (V.map fun a => (V.map fun c => (V.map fun b => f a b c).sum).sum).sum := by
      exact congrArg List.sum (List.map_congr_left (fun a _ => inner a))
    _ = _ := swap_sum V V (fun a c => (V.map fun b => f a b c).sum)

private theorem indicator (p : Fin n → Prop) [DecidablePred p] (l : List (Fin n)) :
    (l.map fun z => if p z then 1 else 0).sum =
      (l.filter fun z => decide (p z)).length := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases ha : p a <;> simp [ha,ih,Nat.add_comm]

/-- Counting common successors and common predecessors on directed edges
counts each transitive triangle twice. At 13 vertices this would give 39. -/
theorem parity_obstruction (F : Digraph n) (order : n = 13)
    (loopless : ∀ x, ¬ F x x) (deg : ∀ x, indeg F x = 3)
    (unique : ∀ x y, x ≠ y → witnesses F x y = 1) : False := by
  let V := List.finRange n
  let f := fun y x z => if F x y ∧ F x z ∧ F y z then 1 else 0
  let g := fun y x z => f x z y
  have per (y x) : (V.map (f y x)).sum + (V.map (g y x)).sum =
      (if F x y then 1 else 0) := by
    by_cases e : F x y
    · have ne : x ≠ y := by intro eq; subst y; exact loopless x e
      have u := unique x y ne
      simp only [f,g,e,true_and,and_true,ite_true]
      have a := indicator (fun z => F x z ∧ F y z) V
      have b := indicator (fun z => F z x ∧ F z y) V
      exact (congr (congrArg Nat.add a) b).trans u
    · simp [f,g,e]
      induction V with
      | nil => rfl
      | cons a l ih => simp [ih]
  have row (y) : (V.map fun x => (V.map (f y x)).sum).sum +
      (V.map fun x => (V.map (g y x)).sum).sum = 3 := by
    rw [← sum_add]
    simp only [per]
    exact deg y
  have balance : total f + total g = 39 := by
    unfold total
    rw [← sum_add]
    change (V.map fun y => (V.map fun x => (V.map (f y x)).sum).sum +
      (V.map fun x => (V.map (g y x)).sum).sum).sum = 39
    simp only [row]
    subst n
    decide
  have same : total f = total g := rotate_total f
  omega

/-- Select a pair without a common forced predecessor or successor. -/
theorem legal_pair {D : Digraph n} {r : Nat} (hr : 4 ≤ r) (hn : 2*r+3 ≤ n) (hi : n ≤ 2*r+5)
    (d : Semicomplete D) (h : Strong D (2*r+1)) :
    ∃ x y, x ≠ y ∧ D x y ∧ ∀ z, z ≠ x → z ≠ y →
      (D x z ∧ D z y) ∨ (D y z ∧ D z x) := by
  have free : ∃ x y, x ≠ y ∧ witnesses (Forced D) x y = 0 := by
    apply Classical.byContradiction
    intro no
    have bad (x y) (ne : x ≠ y) : 1 ≤ witnesses (Forced D) x y :=
      Nat.pos_of_ne_zero (fun eq => no ⟨x,y,ne,eq⟩)
    obtain ⟨ord,deg,u⟩ := conflict_equality hr hn hi d h bad
    exact parity_obstruction (Forced D) ord (fun x e => d.1 x e.1) deg u
  obtain ⟨x,y,ne,zero⟩ := free
  have legal (z) (zx : z ≠ x) (zy : z ≠ y) :
      (D x z ∧ D z y) ∨ (D y z ∧ D z x) := by
    have p := d.2 z x zx
    have q := d.2 z y zy
    simp [witnesses,List.filter_eq_nil_iff,List.mem_finRange,Forced] at zero
    grind
  rcases d.2 x y ne with e|e
  · exact ⟨x,y,ne,e,legal⟩
  · exact ⟨y,x,Ne.symm ne,e,fun z zy zx => (legal z zx zy).symm⟩

end Spanning
