module

public import EH26.End62
public import EH26.Fixed62
public import EH26.Menu62
public import EH26.Support62

/-! Generate the response program and use the coefficient table to
decode a complete answered pass. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Round62
open Std Lean.Grind Trajectory Linear Cert50 Syntax60 Pass62
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {A B I M : Type} [DecidableEq B] (C : Cert A B) (U : Ultra I)
    [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
    {n : Nat} (hn : 0 < n) (a : Nat → A) (d : WordData B M)

def Generated (width : Nat) :=
  Start61.Shape C width (Response62.source C) (Response62.transitions C) ∧ Fill62.Table C

omit [DecidableEq B] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M] in
theorem decode {width : Nat} (table : Fill62.Table C) (checks : Checked C U hn a d) :
    Local C U hn a d width (Response62.source C) (Response62.transitions C) := by
  intro t base p _
  have fam : Family C U M p := by
    obtain ⟨names,lengths,w,stable,check,sub⟩ := checks.1
    exact ⟨names,lengths,w,stable,check,sub⟩
  exact ⟨Response62.response C U M p base width,Fill62.fill C U M p base fam table⟩

variable {G : Type} [IntModule G] [LT G] {cap : I → Nat}

theorem sweep (tall : Tall U cap) (div : Divisible M)
    {R : (Nat → A) → Marks G → Prop} {S : (Nat → B) → Marks M → Prop}
    {width : Nat} (generated : Generated C width)
    (prev : Reach U n C.s (Boundary60.lower C.tests) R)
    (step : ∀ a ms, R a ms → ∃ d : WordData B M,
      Checked C U hn a d ∧ Boundary60.Agree ms (d.marks (seed C n a)) ∧
      ∀ f, Replies C (n:=n) a f →
        S (f ∘ pos C.l.back n) (output C (n:=n) d div f)) :
    Reach U n (.play C.s C.l) C.priorTests S := by
  apply Pass62.extend U C hn tall div generated.1 prev
  intro old ms h
  obtain ⟨data,ok,link,closed⟩ := step old ms h
  exact ⟨data,ok,decode C U hn old data generated.2 ok,link,closed⟩

/-- Construct the program field from the layout. Coefficient identities
remain a separate check on the data of the certificate. -/
def compile (width : Nat) : Cert A B :=
  {C with program := Combined55.combine
             (.both (Start61.joint C width C.recipe.oldCommon) (Response62.source C))
             (Response62.transitions C)}

omit [DecidableEq B] [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M] in
theorem generated (width : Nat) (table : Fill62.Table C) :
    Generated (compile C width) width := by
  refine ⟨rfl,?_⟩
  intro cs
  obtain ⟨rows,h1,h2,h3⟩ := table cs
  refine ⟨rows.map (fun u => ⟨u.term,u.code,u.valid,u.start,u.idx,u.cover,u.choice⟩),?_,?_,?_⟩
  · rw [List.map_map]; exact h1
  · rw [List.map_map]; exact h2
  · rw [List.map_map]; exact h3

end EH26.Frame.Round62
