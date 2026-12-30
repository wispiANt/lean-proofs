module

public import Spanning.Degree

@[expose] public section
namespace Spanning
variable {n : Nat} {T U D : Digraph n} {x y : Fin n}

/-- On a digon select the arc from the smaller endpoint to the larger. -/
theorem exists_orientation (d : Semicomplete D) :
    ∃ T, Tournament T ∧ Subgraph T D := by
  let V : Digraph n := fun i j => D i j ∧ (i < j ∨ ¬ D j i)
  refine ⟨V, ⟨⟨fun i e => d.1 i e.1, ?_⟩, ?_⟩, fun _ _ e => e.1⟩
  · intro i j ne
    have := d.2 i j ne
    unfold V
    grind
  · intro i j
    unfold V
    grind

/-- Minimize an arbitrary natural-valued cost on spanning orientations. -/
theorem minimize_orientation (cost : Digraph n → Nat) (d : Semicomplete D) :
    ∃ T, Tournament T ∧ Subgraph T D ∧
      ∀ U, Tournament U → Subgraph U D → cost T ≤ cost U := by
  obtain ⟨V,t,s⟩ := exists_orientation d
  generalize eq : cost V = k
  induction k using Nat.strongRecOn generalizing V with
  | ind k ih =>
    by_cases lower : ∃ W, Tournament W ∧ Subgraph W D ∧ cost W < k
    · obtain ⟨W,tw,sw,lt⟩ := lower
      exact ih _ lt W tw sw rfl
    · refine ⟨V,t,s,?_⟩
      intro W tw sw
      exact Nat.le_of_not_gt fun lt => lower ⟨W,tw,sw,eq ▸ lt⟩

theorem exists_minimum (d : Semicomplete D) : ∃ T, Minimum T D :=
  minimize_orientation potential d

private theorem succ_square (a : Nat) : (a+1)*(a+1) = a*a + (2*a+1) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- Sum the endpoint changes over a duplicate-free list. The debit for y is
expressed in terms of its final indegree to avoid natural subtraction. -/
private theorem square_balance (h : Transfer T U x y) (l : List (Fin n)) (hl : l.Nodup) :
    (l.map fun v => indeg U v * indeg U v).sum + (if y ∈ l then 2*indeg U y+1 else 0) =
    (l.map fun v => indeg T v * indeg T v).sum + (if x ∈ l then 2*indeg T x+1 else 0) := by
  obtain ⟨ne,hx,hy,away⟩ := h
  induction l with
  | nil => simp
  | cons z l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hl
    have bal := ih nd
    by_cases zx : z = x
    · subst z
      simp only [List.map_cons,List.sum_cons,List.mem_cons,Ne.symm ne, false_or,
        true_or, ite_true, hx, succ_square]
      simp only [fresh,ite_false] at bal
      omega
    by_cases zy : z = y
    · subst z
      simp only [List.map_cons,List.sum_cons,List.mem_cons,ne, false_or,
        true_or, ite_true, ← hy, succ_square]
      simp only [fresh,ite_false] at bal
      omega
    simp only [List.map_cons,List.sum_cons,List.mem_cons,Ne.symm zx,Ne.symm zy,
      false_or,away z zx zy]
    omega

/-- The exact change in squared indegrees, with the loss moved to the left. -/
theorem transfer_potential (h : Transfer T U x y) :
    potential U + 2 * indeg T y = potential T + 2 * (indeg T x + 1) := by
  have b := square_balance h _ (List.nodup_finRange n)
  simp only [List.mem_finRange, ite_true] at b
  have hy := h.2.2.1
  unfold potential
  omega

theorem transfer_bound (m : Minimum T D) (u : Tournament U) (s : Subgraph U D)
    (h : Transfer T U x y) : indeg T y ≤ indeg T x + 1 := by
  have := m.2.2 U u s
  have := transfer_potential h
  omega

end Spanning
