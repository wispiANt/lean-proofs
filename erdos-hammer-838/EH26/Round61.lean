module

public import EH26.Describe61
public import EH26.Finish61
public import EH26.Sampled59
public import EH26.Start61Project
public import EH26.Symbols61

/-! Answered pass over description data. The base table and startup
move come from the checked initial clauses. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
namespace EH26.Frame.Round61
open Std Lean.Grind Trajectory Linear Cert50 Syntax60 Step61
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {A B I M : Type} [DecidableEq B] (C : Cert A B) (U : Ultra I)
    [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
    (p : Input C U M)
local notation "gm" => game C U (fun _ => 0) M p

theorem sweep {cap : I → Nat} (tall : Tall U cap) (div : Divisible M)
    (fam : Family C U M p) (pairs : Direct59.Pairs (gm))
    (f : Nat → B) (allowed : Allowed C U M p f) (sig : (gm).signs f)
    (same : cone (gm).older = cone ((gm).lower f))
    {width : Nat} {extra : Word53.Source B} {prog : Rank54.Program B}
    (shape : Start61.Shape C width extra prog)
    (localSteps : ∀ base,
      (∀ i : Fin p.xs.length, Start61.Common C U (read [p.tape (p.xs.get i)]) base) →
      Start61.Response C U M p base width extra prog ∧ Finish61.Fill C U M p base)
    (ix : Index → Nat) (r : Nat → A) (v : Nat → Tape (Scalar U))
    (inj : ∀ x ∈ p.xs, ∀ y ∈ p.xs, ix x = ix y → x = y)
    (old : ∀ i, i < p.xs.length → p.old i = r (ix (p.loc i)))
    (tape : ∀ x ∈ p.xs, Trajectory.tail (p.tape x) = v (ix x))
    (typed : ∀ x ∈ p.xs, Typed C.s (v (ix x))) :
    C.l.predecessor (p.xs.map ix) (fun records updated =>
      goal C U M p ix records updated ∧
      ∃ g, Allowed C U M p g ∧
        Boundary60.State U (.play C.s C.l) C.priorTests p.xs ix (g ∘ p.rank)
          (Round60.restored C U p div g) records updated) r v := by
  obtain ⟨base,common⟩ := Start61.common C U shape M p tall div fam f sig same
  obtain ⟨resp,fill⟩ := localSteps base common
  have last := Finish61.terminal C U M p tall div fam base (by
    intro x hx
    rw [tapes,(Round60.coverage C U p x hx).2,tape x hx]
    exact typed x hx) fill
  have win := Step61.play C U p base tall div fam pairs f allowed sig same shape common resp last
  obtain ⟨policy,run⟩ := Physical61.predecessor C U p ix r v inj old tape win
  refine ⟨policy,fun ts played => ?_⟩
  have out := run ts played
  exact ⟨out,Round60.boundary C U p ix div inj out⟩

end EH26.Frame.Round61
