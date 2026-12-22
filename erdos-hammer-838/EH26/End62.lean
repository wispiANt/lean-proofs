module

public import EH26.Reach62

/-! Close a family from arbitrarily long runs whose last boundary
implies the machine tests. This implication concerns the family, not
the identity of a proposed answer sheet. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Pass62
open Std Lean.Grind Linear Trajectory Cert50 EH25.Opt
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Geo.Words.Game Translate.Script
variable {U : Ultra Trials} {A G : Type} [IntModule G] [LT G]

def Ends (U : Ultra Trials) (s : Schedule A) (T : EndTest A) (n : Nat) :=
  ∃ (ts : Tests) (R : (Nat → A) → Marks G → Prop), Reach U n s ts R ∧
    ∀ a ms, R a ms → ∀ r v, Boundary60.State U s ts (sites n) ix (a ∘ ix) ms r v →
      terminal T (List.range n) r v

theorem real {s : Schedule A} {T : EndTest A} {n : Nat}
    (checks : Checklist T) (ends : Ends (G:=G) U s T n) :
    Wins (F:=R) (List.range n) s (terminal T (List.range n)) := by
  obtain ⟨ts,rel,reach,finish⟩ := ends
  have win : Wins (F:=Scalar U) (List.range n) s (terminal T (List.range n)) := by
    apply Wins.weaken reach
    rintro r v ⟨a,ms,h,k⟩
    exact finish a ms h r v k
  rw [← checks.interpret_eq,← formula_iff] at win ⊢
  exact (R.check_correct _).mp ((P.check_correct (ivt U) _).mpr win)

end EH26.Frame.Pass62
