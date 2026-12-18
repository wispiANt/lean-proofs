module

public import ThreeWise.Deletion

@[expose] public section

open Finset
namespace ThreeWise

variable {n t : ℕ} {E : Family n}

def UnionForm (t : ℕ) (E : Family n) : Prop :=
  ∃ a ∈ radii n t, value n t a = D n t ∧
    ∃ C : Finset (Fin n), C.card = t+3*a ∧ E = ball C a

private theorem down_union (ht : 1 ≤ t) (hn : t ≤ n) (he : Ready E) (hc : Cross (n-t) E E E) :
    E.card ≤ D n t ∧ (E.card = D n t → UnionForm t E) := by
  refine reduce_three (u := n-t) (fun A _ _ => Cross (n-t) A A A →
    A.card ≤ D n t ∧ (A.card = D n t → UnionForm t A)) ?_ ?_ he he he hc hc
  · intro A _ _ ha _ _ _ h
    obtain ⟨le,eq⟩ := shifted_single ht hn A ha.right ha.down h
    refine ⟨le,fun e => ?_⟩
    obtain ⟨a,hr,hv,hA⟩ := eq e
    have := mem_radii.mp hr
    exact ⟨a,hr,hv,_,initial_card (by omega),hA⟩
  · intro A _ _ ha _ _ _ x y _ ih h
    obtain ⟨le,eq⟩ := ih (compress_cross h x y)
    rw [compress_card] at le eq
    refine ⟨le,fun e => ?_⟩
    obtain ⟨a,hr,hv,C,hC,hA⟩ := eq e
    have := mem_radii.mp hr
    obtain ⟨V,heq,hV,_,_⟩ := unshift h ha.1 ha.1 ha.1 (by omega) (by omega) hA hA hA
    exact ⟨a,hr,hv,V,heq.trans hC,hV⟩

theorem union_theorem (ht : 1 ≤ t) (hn : t ≤ n) (hc : Cross (n-t) E E E) :
    E.card ≤ D n t ∧ (E.card = D n t ↔ UnionForm t E) := by
  refine ⟨?_,?_,?_⟩
  · rcases E.eq_empty_or_nonempty with h|h
    · simp [h]
    exact (card_le_card (sub_closure E)).trans
      (down_union ht hn (ready_closure h) (cross_closure hc)).1
  · intro eq
    have h : E.Nonempty := card_pos.mp (eq.symm ▸ D_pos n t)
    obtain ⟨le,e⟩ := down_union ht hn (ready_closure h) (cross_closure hc)
    have he := eq_of_subset_of_card_le (sub_closure E) (le.trans eq.ge)
    rw [← he] at e
    exact e eq
  · rintro ⟨a,hr,hv,C,hsize,rfl⟩
    exact (value_of_ball hn (mem_radii.mp hr) hsize).trans hv

theorem optimal_iff_dual (E : Family n) : OptimalForm t E ↔ UnionForm t (dual E) := by
  constructor
  · rintro ⟨a,ha,hv,C,hc,rfl⟩
    exact ⟨a,ha,hv,C,hc,dual_omissions _ _⟩
  · rintro ⟨a,ha,hv,C,hc,he⟩
    rw [← dual_omissions] at he
    exact ⟨a,ha,hv,C,hc,by simpa only [dual_dual] using congrArg dual he⟩

/-- The three-wise Erdős–Frankl theorem with all maximizing radii. -/
theorem theorem1 : Theorem1 := by
  intro n t ht hn
  refine ⟨attainment hn,?_⟩
  intro F h
  rw [optimal_iff_dual,← card_dual F]
  exact union_theorem ht hn ((intersection_iff hn F).mp h)

end ThreeWise
