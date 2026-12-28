module

public import Coupling

@[expose] public section

open Finset
noncomputable section
namespace TwoColours.Greedy
variable {V : Type} [DecidableEq V] {root : Finset V → ℝ} {time : V → ℝ}
    {L : List V} {Q : Finset V} {i : V}

lemma refused (anti : Antitone root) (ord : Ordered time L) (hi : i ∈ L)
    (hr : i ∉ run root time Q L) :
    root (insert i (before root time Q (time i) L)) < time i := by
  induction L generalizing Q with
  | nil => simp at hi
  | cons a L ih =>
    obtain ⟨h,ho⟩ := List.pairwise_cons.mp ord
    rw [run] at hr
    rcases List.mem_cons.mp hi with he | he
    · subst a
      have hh : ¬ time i ≤ root (insert i Q) := by
        intro h'
        rw [step,ite_eq_left h'] at hr
        exact hr (run_sub _ _ _ _ (mem_insert_self _ _))
      have sub (l : List V) (P : Finset V) : P ⊆ before root time P (time i) l := by
        induction l generalizing P with
        | nil => exact Subset.rfl
        | cons a l ih =>
          rw [before]
          split
          · exact (step_sub _ _ _ _).trans (ih _)
          · exact Subset.rfl
      exact (anti (insert_subset_insert _ (sub _ _))).trans_lt (not_le.mp hh)
    · rw [before,ite_eq_left (h i he)]
      exact ih ho he hr

/-- Conditional on the order outside U, the event J = accepted ∩ U
is contained in a product of one-coordinate constraints. -/
theorem rectangle (anti : Antitone root) (ord : Ordered time L) (U J : Finset V)
    (cover : ∀ i ∈ U, i ∈ L) (dis : Disjoint U Q)
    (event : run root time Q L ∩ U = J) :
    let l := L.filter (fun a => decide (a ∉ U))
    let P := J ∪ Q
    run root time P l = run root time Q L ∧
    (∀ i ∈ J, time i ≤ root (run root time P l)) ∧
    ∀ i ∈ U \ J, threshold root time i P l ≤ time i := by
  have hj : J ⊆ run root time Q L := event ▸ inter_subset_left
  have hu : J ⊆ U := event ▸ inter_subset_right
  have hd : Disjoint (U \ J) (run root time Q L) := by
    rw [disjoint_left]
    intro i hi h
    exact (mem_sdiff.mp hi).2 (event ▸ mem_inter.mpr ⟨h,(mem_sdiff.mp hi).1⟩)
  have h := force anti ord Q J (U \ J) hj hd
  rw [union_sdiff_of_subset hu] at h
  obtain ⟨hr,hb⟩ := h
  refine ⟨hr,?_,?_⟩
  · intro i hi
    rw [hr]
    exact accepted_time ord (hj hi) (disjoint_left.mp dis (hu hi))
  · intro i hi
    have h' := refused anti ord (cover i (mem_sdiff.mp hi).1) (disjoint_left.mp hd hi)
    rw [crossing anti,hb]
    exact (anti (insert_subset_insert _ subset_union_right)).trans h'.le

end TwoColours.Greedy
