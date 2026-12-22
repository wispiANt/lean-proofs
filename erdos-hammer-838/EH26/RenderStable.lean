module

public import EH26.RenderDecision

/-! Deleting copies preserves finite feasibility. For a finite menu,
the decisions therefore stabilize simultaneously, without any claimed
computable bound on the last change. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH25.Opt EH26.Tail Erdos838

theorem delete {k : Nat} {xs ys : List Code} (s : xs.Sublist ys)
    (g : feasible k ys) : feasible k xs := by
  obtain ⟨c,A,p,⟨w⟩⟩ := g
  obtain ⟨_,t,b⟩ := List.exists_perm_sublist s p.symm
  obtain ⟨rs,u,rfl⟩ := List.sublist_map_iff.mp b
  refine ⟨rs.length,A ∘ atRank rs,?_,⟨w.restrict (restrictRanks A u)⟩⟩
  rwa [← List.map_map,list_at]

theorem shorter (u : Family) {i j : Nat} (h : i ≤ j) (v : accepts u j = true) :
    accepts u i = true := by
  apply (at_count ..).mpr
  refine delete ?_ ((at_count ..).mp v)
  clear v
  induction h with
  | refl => exact List.Sublist.refl _
  | step _ ih =>
    rw [List.replicate_succ,List.flatten_cons]
    exact ih.trans (List.sublist_append_right _ _)

def bounded (i : Nat) (u : Family) := accepts u (i+1) = true

theorem stabilizes (xs : List Family) :
    Eventually fun i => ∀ u ∈ xs, bounded i u ↔ Marked u := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    have e : Eventually fun i => bounded i x ↔ Marked x := by
      by_cases h : Marked x
      · exact ⟨0,fun _ _ => iff_of_true ((all_counts x).mp h _ (Nat.succ_pos _)) h⟩
      obtain ⟨j,b⟩ := (negative_iff x).mp h
      have f : ¬ bounded j x := by
        change (!accepts x (j+1)) = true at b
        unfold bounded; simp_all only [Bool.not_eq_true',Bool.not_eq_true]
      exact ⟨j,fun _ hi => iff_of_false (fun t => f (shorter _ (Nat.succ_le_succ hi) t)) h⟩
    apply (e.both ih).map
    intro i p u m
    rcases List.mem_cons.mp m with rfl|t
    · exact p.1
    · exact p.2 u t

end EH26.Geo.Words.Game.Render
