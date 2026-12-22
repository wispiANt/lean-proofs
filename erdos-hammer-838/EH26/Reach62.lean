module

public import EH26.Pass62

/-! Composition at fixed length. A boundary relation sees colors and marks. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Pass62
open Std Lean.Grind Trajectory Linear Cert50 Syntax60
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {A B G I M : Type} (U : Ultra I) {n : Nat}

def Reach [IntModule G] [LT G] (n : Nat) (s : Schedule A) (T : Tests)
    (R : (Nat → A) → Marks G → Prop) :=
  Wins (F:=Scalar U) (List.range n) s (fun r v =>
    ∃ a ms, R a ms ∧ Boundary60.State U s T (sites n) ix (a ∘ ix) ms r v)

def zeroMarks (n : Nat) (T : Tests) :=
  (parts (sites n)).flatMap (Value55.actual (valuation U) T (fun _ _ _ => 0))

theorem initial (T : Tests) (R : (Nat → Unit) → Marks (Gamma U) → Prop)
    (h : R (fun _ => ()) (zeroMarks U n T)) : Reach U n .start T R := by
  refine ⟨_,_,h,?_,fun _ _ => rfl,fun _ _ _ _ => rfl,rfl,rfl⟩
  exact fun x hx y hy e => (unique hx).symm.trans ((congrArg site e).trans (unique hy))

variable [IntModule G] [LT G] [DecidableEq B] (C : Cert A B) (hn : 0 < n)
  [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
  {cap : I → Nat} (tall : Tall U cap) (div : Divisible M)

include tall hn in
theorem extend
    {R : (Nat → A) → Marks G → Prop} {S : (Nat → B) → Marks M → Prop}
    {width : Nat} {extra : Word53.Source B} {prog : Rank54.Program B}
    (shape : Start61.Shape C width extra prog)
    (prev : Reach U n C.s (Boundary60.lower C.tests) R)
    (step : ∀ a ms, R a ms → ∃ d : WordData B M,
      Checked C U hn a d ∧ Local C U hn a d width extra prog ∧
      Boundary60.Agree ms (d.marks (seed C n a)) ∧
      ∀ f, Replies C (n:=n) a f →
        S (f ∘ pos C.l.back n) (output C (n:=n) d div f)) :
    Reach U n (.play C.s C.l) C.priorTests S := by
  unfold Reach at *
  rw [Wins]
  apply prev.weaken
  rintro r v ⟨a,ms,ha,_,old,typed,signs,eq⟩
  obtain ⟨d,checked,localSteps,link,next⟩ := step a ms ha
  rw [show Value55.actual (valuation U) (Boundary60.lower C.tests) (v ∘ ix) = _ from
    funext (Boundary60.lower_eq U C.tests (v ∘ ix))] at signs eq
  obtain ⟨pol,play⟩ := advance C U hn a d div tall shape checked localSteps r v
    (Trajectory.push (fun _ => 0) ∘ v ∘ ix) old typed (fun _ _ => rfl)
    ⟨signs.trans link.1,eq.trans link.2⟩
  refine ⟨pol,fun ts played => ?_⟩
  obtain ⟨f,allowed,state⟩ := play ts played
  exact ⟨_,_,next f allowed,state⟩

end EH26.Frame.Pass62
