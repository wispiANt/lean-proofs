module

public import EH26.DenseConditional

/-! Direct posterior test for lines. We need only delete histories
where the register together with the same-band cell list has small
conditional probability. All hidden draws disappear. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Registers Registers.Process Laws Laws.Source EH25.Geo
open Geo.Words.Game.Marker
open scoped Classical
variable {X P : Type} {k d N a i : Nat} {s : Laws.Source X k d} {w : s.Sample}

def history (s : Laws.Source X k d) (i : Nat) (x : X) (f : X → Rat) :=
  s.L.mean fun y => if s.hist i y = s.hist i x then f y else 0

theorem visible_pos (i b : Nat) {x : X} (hx : Occurs s.L x) :
    0 < restricted s i b x (fun _ => 1) := by
  obtain ⟨v,h⟩ := hx
  have u := at_atom h (fun y => if visible s i b y = visible s i b x then 1 else 0)
    (by intro; split <;> grind)
  simp only [if_true,Rat.mul_one] at u
  unfold restricted
  have := s.L.positive _ h
  grind

def Frequent (s : Laws.Source X k d) (i : Nat) (x : Grid X) :=
  history s i x.1.1 (fun _ => 1) ≤
    restricted s i x.2 x.1.1 (fun _ => 1)*((d^5:Nat):Rat)

namespace Album
variable (A : Album s N P) (p : Pruning (Grid X))

def strikes (a : Nat) (f : Cutting.Line) (x : X) := flag (decide (Cutting.touches (A.seen a x) f))

def Protected (a i : Nat) :=
  ∀ x, Occurs s.L x → ∀ f, history s i x (A.strikes a f) ≤
    history s i x (fun _ => 1)*Geo.Words.Game.Marker.error d

end Album
end EH26.Dense
