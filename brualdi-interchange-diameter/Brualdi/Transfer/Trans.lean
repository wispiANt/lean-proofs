module

public import Brualdi.Margins

@[expose] public section

namespace BipartiteFeedback

variable {r c : ℕ} {A B : Board r c}

/-- Transposition exchanges the row and column margin conditions. -/
theorem transpose_margins (h : SameMargins A B) :
    SameMargins (fun x i => A i x) (fun x i => B i x) :=
  ⟨h.2, h.1⟩

/-- Transposing each legal interchange gives a path of the same length. -/
theorem transpose_path {n : ℕ} (h : SwitchPath A B n) :
    SwitchPath (fun x i => A i x) (fun x i => B i x) n := by
  induction h with
  | refl => exact .refl _
  | @cons A B n i j x y hij hxy hix hjx hjy hiy _ ih =>
    have ht : flipCells (fun z l => A l z) (rectCells x y i j) =
        fun z l => flipCells A (rectCells i j x y) l z := by
      funext z l
      simp [flipCells, rectCells, and_comm, or_left_comm, or_comm]
    refine .cons x y i j hxy hij hix hiy hjy hjx ?_
    rw [ht]
    exact ih

end BipartiteFeedback
