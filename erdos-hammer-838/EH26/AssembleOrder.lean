module

public import EH26.AssembleRank
public import EH26.RenderKeys

/-! Sorting finite events uses the strict order laws only on the live
repetitions. An enumerator of the alphabet may contain duplicates. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate
open EH25.SweepOrder EH25.SweepCodes
variable {α : Type} {R : Event α → Event α → Bool} {n : Nat}

private theorem insert_event (h : Linear R n) (x : Event α) (hx : x.1 < n)
    (xs : List (Event α)) (inRange : ∀ a ∈ xs, a.1 < n)
    (sorted : xs.Pairwise (rawRel R)) (fresh : x ∉ xs) :
    ∃ ys : List (Event α), ys.Perm (x::xs) ∧ ys.Pairwise (rawRel R) := by
  induction xs with
  | nil => exact ⟨[x],.rfl,by simp⟩
  | cons y xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have hy := inRange y List.mem_cons_self
    have small : ∀ a ∈ xs, a.1 < n := fun a e => inRange a (List.mem_cons_of_mem y e)
    rcases h.total x y hx hy with eq|lt|gt
    · exact False.elim (fresh (List.mem_cons.mpr (.inl eq)))
    · refine ⟨_,.rfl,List.pairwise_cons.mpr ⟨?_,sorted⟩⟩
      intro a m
      rcases List.mem_cons.mp m with rfl|e
      · exact lt
      · exact h.trans _ _ _ hx hy (small _ e) lt (head _ e)
    · obtain ⟨ys,p,t⟩ := ih small tail (fun e => fresh (List.mem_cons_of_mem y e))
      refine ⟨y::ys,(p.cons y).trans (.swap _ _ _),List.pairwise_cons.mpr ⟨?_,t⟩⟩
      intro a m
      rcases List.mem_cons.mp (p.subset m) with rfl|e
      · exact gt
      · exact head _ e

theorem sort_events (h : Linear R n) (xs : List (Event α)) (nd : xs.Nodup)
    (inRange : ∀ a ∈ xs, a.1 < n) :
    ∃ ys : List (Event α), ys.Perm xs ∧ ys.Pairwise (rawRel R) := by
  induction xs with
  | nil => exact ⟨[],.rfl,.nil⟩
  | cons x xs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    obtain ⟨ys,p,t⟩ := ih unique (fun a m => inRange _ (List.mem_cons_of_mem x m))
    obtain ⟨zs,q,w⟩ := insert_event h x (inRange x List.mem_cons_self) ys
      (fun a m => inRange _ (List.mem_cons_of_mem x (p.subset m))) t (fun m => fresh (p.subset m))
    exact ⟨zs,q.trans (p.cons x),w⟩

theorem listing_of_linear (as : List α) (full : ∀ a, a ∈ as) (h : Linear R n) :
    ∃ xs, Listing R n xs := by
  classical
  let xs := EH25.SweepCodes.product (List.range n) as
  have cover (x : Event α) : x ∈ Render.unique xs ↔ x.1 < n := by
    rw [(Render.distinct xs).2]
    constructor
    · intro m
      obtain ⟨i,b,t⟩ := List.mem_flatMap.mp m
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp t
      exact List.mem_range.mp b
    · intro e
      exact prod_mem (List.mem_range.mpr e) (full x.2)
  obtain ⟨ys,p,t⟩ := sort_events h _ (Render.distinct xs).1 (fun a m => (cover a).mp m)
  exact ⟨ys,t,fun x => p.mem_iff.trans (cover x)⟩

end EH26.Geo.Words.Game.Translate
