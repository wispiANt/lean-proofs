module

public import Alspach.KS34Core
public import Alspach.EvenDefs

@[expose] public section

/-!
# SC1/SC2 shared glue: from `Dec n ⟨{1, …, ⌊n/2⌋}⟩_n L` to a decomposition of `K_n`

`KS34.Dec n T L` removes a set `F` (empty for odd `n`, a perfect matching for even `n`) and
decomposes the rest. For `T = {1, …, ⌊n/2⌋}` this is V's `(L)`-decomposition of `K_n`:

* `leave_two`: if `a :: b :: P` decomposes `E`, then `P` packs `E` with leave `cyc a ∪ cyc b`
  (written with `cycleEdges` so this file needs only `Basic`).
-/

namespace Alspach
namespace SC

open Finset

variable {n : ℕ} [NeZero n]

section Leave

variable {V : Type*} [DecidableEq V]

/-- Removing the first two cycles of a decomposition leaves exactly their edges. -/
theorem leave_two {E : Finset (Sym2 V)} {a b : List V} {P : List (List V)}
    (h : IsDecomp E (a :: b :: P)) :
    IsPacking E P ∧ ∀ e, e ∈ leave E P ↔ e ∈ cycleEdges a ∨ e ∈ cycleEdges b := by
  have hnd := h.nodup
  rw [edgesOf_cons, edgesOf_cons, List.nodup_append, List.nodup_append] at hnd
  obtain ⟨-, ⟨-, hP, hbP⟩, haR⟩ := hnd
  refine ⟨⟨fun c hc => h.isCycle c (by simp [hc]), hP, fun e he => h.subset e ?_⟩, fun e => ?_⟩
  · rw [edgesOf_cons, edgesOf_cons]; simp [he]
  · rw [mem_leave]
    constructor
    · rintro ⟨hE, hnP⟩
      have hc := h.cover e hE
      rw [edgesOf_cons, edgesOf_cons, List.mem_append, List.mem_append] at hc
      rcases hc with hc | hc | hc
      · exact Or.inl hc
      · exact Or.inr hc
      · exact absurd hc hnP
    · rintro (he | he)
      · refine ⟨h.subset e (by rw [edgesOf_cons]; exact List.mem_append_left _ he), fun hp => ?_⟩
        exact haR e he e (List.mem_append_right _ hp) rfl
      · refine ⟨h.subset e (by rw [edgesOf_cons, edgesOf_cons]; simp [he]), fun hp => ?_⟩
        exact hbP e he e hp rfl

end Leave

end SC
end Alspach
