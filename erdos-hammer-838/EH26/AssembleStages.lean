module

public import EH26.AssembleVisit
public import EH26.ValuedGame

/-! Forward verification at a fixed length. The only state crossing a
pass boundary is the visible record and field tape. Lifted auxiliary
group entries need not persist across changes of word. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory
open EH25.SweepOnline EH26.Sweep.Scalar EH26.Frame.Linear
open Std Lean.Grind
variable {A B F : Type} {U : Ultra Trials} {ps : List Nat}

namespace Round
variable (l : Round A B) (r : Nat → A)

/-- A deterministic pass is supplied in advance on the older state.
Its entries can depend on the entire older tape. -/
def Fixed [Lean.Grind.Field F] (ps : List Nat) (v : Nat → Tape F) (g : Goal B F) : Prop :=
  ∃ z : Nat → Vec F l.width,
    (∀ i ∈ ps, ∀ b, l.prior b = r i → b = l.extend (r i)) ∧
    let ts : l.Trace F := ps.map fun i => ⟨i,z i,l.extend (r i)⟩
    g (l.records ts) (l.update v ts)

theorem fixed_traverse (is : List Nat) (z : Nat → Vec F l.width)
    (unique : ∀ i ∈ is, ∀ b, l.prior b = r i → b = l.extend (r i))
    (g : l.Trace F → Prop)
    (goal : g (is.map fun i => ⟨i,z i,l.extend (r i)⟩)) :
    l.Traverse r is g := by
  induction is generalizing g with
  | nil => exact goal
  | cons i is ih =>
    refine ⟨z i,fun b h => ?_⟩
    rw [unique i List.mem_cons_self b h]
    exact ih (fun j hj => unique _ (List.mem_cons_of_mem i hj)) _ goal

/-- The mixed case is quantified over a fresh, private frame game.
Its option letters need not be the actual replies. -/
inductive Step (U : Ultra Trials) (ps : List Nat) (v : Nat → Tape (Scalar U))
    (g : Goal B (Scalar U)) : Prop where
  | fixed (d : l.Fixed r (orient l.back ps) v g)
  | mixed {C Y M : Type} [IntModule M] [LE M] [LT M]
      [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
      (model : Divisible M)
      (game : Frame.Game (Vec (Scalar U) l.width) B C Y (Gamma U) M (Row → Prop))
      (atlas : Frame.Atlas (Scalar U) C (Vec (Scalar U) l.width) Y)
      (count : game.n = ps.length)
      (cover : ∀ i : Nat, ∀ a, (orient l.back ps)[i]? = some a →
        ∀ b, l.prior b = r a → game.legal i b)
      (done : ∀ h : l.Stack (Scalar U), h.length = ps.length → game.goal h →
        let ts := l.placed (orient l.back ps) h
        g (l.records ts) (l.update v ts))
      (proof : Valued.Symbolic game atlas (valuation U))
  /-- After lifting full reports, the response is known directly on the
  prescribed joint type. No second compilation of the clauses is needed. -/
  | semantic {C Y M : Type} [IntModule M] [LE M] [LT M]
      [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
      (model : Divisible M)
      (game : Frame.Game (Vec (Scalar U) l.width) B C Y (Gamma U) M (Row → Prop))
      (atlas : Frame.Atlas (Scalar U) C (Vec (Scalar U) l.width) Y)
      (count : game.n = ps.length)
      (cover : ∀ i : Nat, ∀ a, (orient l.back ps)[i]? = some a →
        ∀ b, l.prior b = r a → game.legal i b)
      (done : ∀ h : l.Stack (Scalar U), h.length = ps.length → game.goal h →
        let ts := l.placed (orient l.back ps) h
        g (l.records ts) (l.update v ts))
      (proof : game.Mixed atlas (valuation U))

theorem Step.play {l : Round A B} {r : Nat → A} {v : Nat → Tape (Scalar U)}
    {g : Goal B (Scalar U)} (fine : Fine U) (h : l.Step r U ps v g) :
    l.predecessor ps g r v := by
  cases h with
  | fixed d =>
    obtain ⟨z,unique,k⟩ := d
    exact l.policy r _ _ (l.fixed_traverse r _ z unique _ k)
  | mixed model game atlas count cover done proof =>
    have win := Valued.power_sound U fine.tall game atlas model proof
    rw [count] at win
    exact l.of_visits r ps v g game.legal game.goal cover done win
  | semantic model game atlas count cover done proof =>
    have win := Frame.Game.power_sound U fine.tall game atlas model proof
    rw [count] at win
    exact l.of_visits r ps v g game.legal game.goal cover done win

end Round

theorem Wins.weaken {s : Schedule A} {g f : Goal A F} [Lean.Grind.Field F]
    (h : Wins ps s f) (e : ∀ r v, f r v → g r v) : Wins ps s g := by
  induction s with
  | start => exact e _ _ h
  | play s l ih =>
    rw [Wins] at h ⊢
    refine ih h ?_
    rintro r v ⟨pol,k⟩
    exact ⟨pol,fun ts p => e _ _ (k ts p)⟩

end EH26.Trajectory
