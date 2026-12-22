module

public import EH26.Cert50Pivot

/-! Two directions of the semantic pivot clause, and composition of
the answered rule with all previously imposed tests. The word part
of the local quantifier elimination is a separate obligation. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert50
open Std Lean.Grind Linear Natural Trajectory Place49
open EH26.Sweep.Scalar.Field.Uni

variable {F C A B Z Y : Type} [Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] {D : Scheme F A C (Group F) Z Y}
  {back : Bool} {T : Tests} {v : Index → Tape F} {a : Entries (Group F)}
  {L : Slots C} {iv : P.IVT F} {word : Report C → Prop}

def Checked (T : Tests) (c : Index → C) (v : Index → Tape F) (a : Entries (Group F))
    (word : Report C → Prop) :=
  ∀ xs, Increasing xs → word (selected T c v a xs).report

theorem pivot_iff (iv : P.IVT F) (h : Addresses D back T v a L) :
    Satisfied iv T (D.color ∘ direction back) v a (.check word (L.check D.prior back)) ↔
      Checked T (D.color ∘ direction back) v a word ∧ D.Pivots (lower D back T v a) := by
  rw [← comparison_iff D back T v a L h]
  constructor
  · intro t
    exact ⟨fun xs x => (t xs xs x x).1,fun xs ys x y =>
      (t _ _ (turn_inc back x) (turn_inc back y)).2⟩
  rintro ⟨checked,pivot⟩ xs ys x y
  refine ⟨checked _ x,?_⟩
  have k := pivot _ _ (turn_inc back x) (turn_inc back y)
  rwa [viewed,viewed,turn_twice,turn_twice] at k

/-- The actual rule is recorded in the returned invariant. Neither its
word requirement nor its pivot comparison is discarded at the step. -/
theorem Complete.answeredStep {s : Schedule B} {«recall» : C → B}
    {w : Index → Tape F} {b : Entries (Group F)} {S : Tests}
    {u : Rules C} {r : Recipe C} {l : Round A A} {t : Schedule A}
    (h : Complete s «recall» iv S (D.color ∘ direction back) w b u)
    (profile : Profile (.play t l) (fun _ _ => False) (D.prior ∘ (D.color ∘ direction back)) v)
    (exactValues : Exact iv (D.color ∘ direction back) w S b a r)
    (addr : Addresses D back T v a L)
    (proof : Answered D (Natural.value F) (lower D back T v a))
    (reduce : Answered D (Natural.value F) (lower D back T v a) →
      Checked T (D.color ∘ direction back) v a word) :
    Complete (.play t l) D.prior iv T (D.color ∘ direction back) v a
      (.both (.check word (L.check D.prior back)) (.prior r u)) :=
  h.step profile exactValues ((pivot_iff iv addr).mpr ⟨reduce proof,proof.pivots⟩)

end EH26.Frame.Cert50
