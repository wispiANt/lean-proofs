module

public import Coupling

@[expose] public section

open Finset TwoColours.Greedy
namespace AllColours
variable {V : Type} [DecidableEq V] {root : Finset V → ℝ} {time : V → ℝ}
  {L : List V} {Q : Finset V} {i : V}

/-- Every vertex tested by v is accepted even in the enlarged run
if its clock lies below every possible root. Ties are allowed. -/
lemma prefix_in_forced (pos : ∀ A, 0 < root A) {v : ℝ}
    (gap : ∀ j ∈ L, time j ≤ v → time j ≤ 0) :
    insert i (before root time Q v L) ⊆ run root time (insert i Q) L := by
  induction L generalizing Q with
  | nil => exact Subset.rfl
  | cons j L ih =>
    rw [before,run]
    split
    · rename_i hj
      have ok (A : Finset V) : step root time A j = insert j A :=
        ite_eq_left ((gap j (by simp) hj).trans (pos _).le)
      rw [ok,ok,insert_comm j i]
      exact ih (fun k hk => gap k (List.mem_cons_of_mem _ hk))
    · exact (step_sub _ _ _ _).trans (run_sub _ _ _ _)

/-- Section 3. Once the crossing lies inside the gap, forcing the
tested vertex gives exactly the crossing, even with zero-clock ties. -/
theorem gap_eq (anti : Antitone root) (pos : ∀ A, 0 < root A)
    (ord : Ordered time L) {a : ℝ} (gap : ∀ j ∈ L, time j ≤ 0 ∨ a ≤ time j)
    (h : threshold root time i Q L < a) :
    root (run root time (insert i Q) L) = threshold root time i Q L := by
  apply le_antisymm _ (threshold_le_forced anti ord i Q)
  have sub := prefix_in_forced (i := i) (Q := Q) pos
    (fun j hj ht => (gap j hj).resolve_right (not_le.mpr (ht.trans_lt h)))
  exact (anti sub).trans ((crossing anti i Q L _).mp le_rfl)

/-- A forced prefix may move the crossing earlier. A jump at the old
crossing is retained by the last clock, without a strict-inequality assumption. -/
theorem prefix_max (anti : Antitone root) (ord : Ordered time L)
    (F D : Finset V) (hf : F ⊆ before root time Q (threshold root time i Q L) L)
    (hF : Disjoint F Q) (hd : Disjoint D (run root time Q L))
    {j : V} (hj : j ∈ F) (last : ∀ k ∈ F, time k ≤ time j) :
    threshold root time i Q L =
      max (threshold root time i (F ∪ Q) (L.filter (fun x => decide (x ∉ F ∪ D)))) (time j) := by
  have iff := force_threshold anti ord F D hf hF hd
  apply le_antisymm
  · exact (iff _).mpr ⟨le_max_left _ _,fun k hk => (last k hk).trans (le_max_right _ _)⟩
  · obtain ⟨l,r⟩ := (iff _).mp le_rfl
    exact max_le l (r j hj)

end AllColours
