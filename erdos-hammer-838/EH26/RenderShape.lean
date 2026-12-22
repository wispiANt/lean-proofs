module

public import EH26.RenderStrategy

/-! Every emitted test is existential, with at most two nested matrix
blocks. Their dimensions depend on the finite game. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar EH25.Opt

theorem free_all {α : Type} (xs : List α) (f : α → Form) :
    Field.Free (Form.all xs f).compile ↔ ∀ x ∈ xs, Field.Free (f x).compile := by
  induction xs with
  | nil => simp [Form.all,Form.compile,Field.Free]
  | cons x xs ih =>
    change Field.Free (Form.both (f x) (Form.all xs f)).compile ↔ _
    simp [Form.compile,Field.Free,ih]

theorem free_guard (P : Prop) [Decidable P] (p : Form) :
    Field.Free (Form.guard P p).compile ↔ (P → Field.Free p.compile) := by
  by_cases h : P <;> simp [Form.guard,h,Form.compile,Field.Free]

theorem local_free (stop : Nat) (a : Code) (q : Tree) (y : Nat) (M : Offers) (p z : XY Term) :
    Field.Free (localTest stop a q y M p z).compile := by
  simp only [localTest,roundTest,triples,range,free_all,free_guard,horizontal,inside_free,
    triple,every,slopeTest,left,turn,pos,Form.compile,Field.Free,and_self,implies_true]

end EH26.Geo.Words.Game.Render
