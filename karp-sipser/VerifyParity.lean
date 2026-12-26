module
public import KarpSipserParity

@[expose] public section
open Finset Filter Topology
open scoped Classical

/-- A direct check with one trial per unordered pair, every terminal leaf
deletion sequence, and finite walks restricted to non-isolated vertices.
An empty core has maximum order zero. -/
theorem parityCheck (c : ℝ) (hc : Real.exp 1 < c) (b : ℕ) (hb : b < 2) :
    Tendsto (fun n : ℕ =>
      ∑ s : Finset {a : Fin n × Fin n // a.1 < a.2},
        let E := fun i j => ∃ e ∈ s, e.val = (i,j) ∨ e.val = (j,i)
        if (∀ H k, KSDouble.Peels E H k →
            (∀ i j, H i j → ∃ w, H i w ∧ w ≠ j) →
            (univ.sup fun i => (univ.filter fun j =>
              (∃ w, H j w) ∧ Relation.ReflTransGen H i j).card) % 2 = b)
        then (c/n)^s.card * (1-c/n)^(n.choose 2-s.card)
        else 0) atTop (𝓝 (1/2)) := by
  apply (KarpSipser.largest_parity hc hb).congr
  intro n
  unfold U.probability
  apply sum_congr rfl
  intro s _
  have sym (i j : Fin n) : U.graph s i j → U.graph s j i := by
    rintro ⟨e,h,a⟩
    exact ⟨e,h,a.symm⟩
  have irr (i : Fin n) : ¬ U.graph s i i := by
    rintro ⟨⟨⟨x,y⟩,l⟩,_,h|h⟩ <;> simp at h l <;> omega
  have eq (H k) (p : KSDouble.Peels (U.graph s) H k) (t : KSDouble.Terminal H) :
      Par.big (U.graph s) = univ.sup fun i =>
        (univ.filter fun j => (∃ w, H j w) ∧ Relation.ReflTransGen H i j).card := by
    unfold Par.big
    apply sup_congr rfl
    intro i _
    congr 1
    ext j
    rw [Par.part_path sym irr p t]
    simp [KS.live]
  dsimp only
  split <;> rename_i h
  · refine (ite_eq_left ?_).symm
    intro H k p t
    rw [← eq H k p t]
    exact h
  · refine (ite_eq_right ?_).symm
    intro a
    obtain ⟨H,k,p,t⟩ := KSDouble.terminal_exists sym irr
    apply h
    rw [eq H k p t]
    exact a H k p t

#print axioms parityCheck
#print axioms KarpSipser.giant_parity
#print axioms KarpSipser.giant_typical
#print axioms KSDouble.terminal_exists
#print axioms Par.cycle_waste
#print axioms U.normalized
