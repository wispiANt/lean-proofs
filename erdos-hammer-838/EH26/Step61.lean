module

public import EH26.Physical61
public import EH26.Start61Bounded

@[expose] public section
set_option maxHeartbeats 2000000
set_option Elab.async false

/-! From two local obligations and initial checks to a physical pass over an arbitrary template group. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Step61
open Std Lean.Grind Trajectory Linear Cert50 Syntax60 Physical61
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni Erdos838.Sweep
variable {A B I M : Type} [DecidableEq B] (C : Cert A B) (U : Ultra I)
    [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
    (p : Input C U M) (base : Fin C.m → Scalar U)
local notation "V" => valuation U
local notation "gm" => game C U base M p
local notation "bd" => board C U base (tapes C U M p)
local notation "dt" => Game.data (gm) (bd) V

def Terminal :=
  ∀ h w y, (dt).Ready h w y → h.length = p.xs.length → Recovered C U p h w

theorem play {cap : I → Nat} (tall : Tall U cap) (div : Divisible M)
    (fam : Family C U M p) (pairs : Direct59.Pairs (gm))
    (f : Nat → B) (allowed : Allowed C U M p f) (sig : (gm).signs f)
    (same : cone (gm).older = cone ((gm).lower f))
    {width : Nat} {extra : Word53.Source B} {prog : Rank54.Program B}
    (shape : Start61.Shape C width extra prog)
    (common : ∀ i : Fin p.xs.length, Start61.Common C U (read [p.tape (p.xs.get i)]) base)
    (resp : Start61.Response C U M p base width extra prog) (last : Terminal C U p base)

    :
    Erdos838.Sweep.Wins (fun i b => C.l.prior b = p.old i)
      (fun h => ∃ word, h.length = p.xs.length ∧ Allowed C U M p word ∧
        Recovered C U p h word) p.xs.length [] := by
  let obj := fun h : C.l.Stack (Scalar U) => ∃ word, h.length = p.xs.length ∧
    Allowed C U M p word ∧ Recovered C U p h word
  let q : Input C U M := {p with goal := obj}
  have readyOld (h w y) (a : ((game C U base M q).data (bd) V).Ready h w y) : (dt).Ready h w y :=
    ⟨a.allowed,a.ordered,a.records,a.valid,a.cell,a.signs,a.matchesType⟩
  apply Game.power_sound U tall (game C U base M q) (bd) div
  refine ⟨rfl,rfl,fun _ _ h => h.1,fun _ _ _ h => ⟨h,rfl⟩,?_,
    Syntax60.lengths C U base M q fam.lengths,?_,?_,?_⟩
  · obtain ⟨k,e⟩ := p.get 0 p.pos
    have ini := common ⟨p.rankPos 0,k⟩
    rw [e] at ini
    exact Start61.initial C U shape M p tall div fam base ini f allowed sig same
  · intro h w y lt a
    exact Start61.bounded C U shape M p tall div fam base common resp h w y lt (readyOld h w y a)
  · exact Direct59.pivotType (gm) (bd) V pairs
      (fun w hw => Eq.trans sig (fam.stable f w allowed hw))
  · intro h w y ready done
    exact ⟨w,done,ready.allowed,last h w y (readyOld h w y ready) done⟩

end EH26.Frame.Step61
