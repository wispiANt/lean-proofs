module

public import EH26.CellsUniform
public import EH26.MarkerExtraction

/-! Install the tower, data and actual register books in the existing
record and change-of-law interfaces. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker

structure Scheme (C : Calendar) (k G : Nat) where
  tower : Tower
  K : Nat
  available : ∀ s, Available C k G tower s K

def scheme (C : Calendar) (k G : Nat) : Scheme C k G :=
  let T := simultaneous C k G
  ⟨T.choose,T.choose_spec.choose,T.choose_spec.choose_spec⟩

variable {C : Calendar} {k G : Nat} {P Ω : Type}

structure Plan (Z : Scheme C k G) (P Ω : Type) where
  law : Nat → P → Dist (Packet C k G)
  bits : Nat → Nat
  enough : ∀ s, Z.K ≤ bits s
  prior : Nat → Ω → P
  start : P
  empty : ∀ w, prior 0 w = start
  terminal : Ω → Terminal G

namespace Plan
variable {Z : Scheme C k G} (J : Plan Z P Ω)

def designs (s : Nat) (p : P) : Design (Packet C k G) (Z.tower.system G) s :=
  (Z.available s (J.bits s) (J.enough s) (J.law s p)).choose

def register : Register P Ω (Z.tower.system G) :=
  Design.register J.designs zero J.prior J.start J.empty
    (fun w => store (J.terminal w).point (J.terminal w).band)

theorem installed : Installed J.register J.terminal := by
  intro w
  exact ⟨point_store _ _,band_store _ _ (fun i _ => (J.terminal w).gap i) (J.terminal w).order⟩

theorem thin : Design.Thin J.designs J.register :=
  Design.thin _ _ _ _ _ _

theorem law_eq (s : Nat) (p : P) : (J.designs s p).law = J.law s p :=
  (Z.available s (J.bits s) (J.enough s) (J.law s p)).choose_spec.1

theorem test_eq {s : Nat} (hs : s < C.slots) (p : P) :
    (J.designs s p).test = test Z.tower s := by
  rw [designs,(Z.available s (J.bits s) (J.enough s) (J.law s p)).choose_spec.2.1]
  funext a d
  exact if_pos hs

theorem error (s : Nat) (p : P) : (J.designs s p).error = precision (J.bits s) :=
  (Z.available s (J.bits s) (J.enough s) (J.law s p)).choose_spec.2.2.1

def size (s : Nat) := 2^((J.bits s+1)*Z.K)

theorem bound (s : Nat) (p : P) : (J.designs s p).size ≤ J.size s :=
  (Z.available s (J.bits s) (J.enough s) (J.law s p)).choose_spec.2.2.2

theorem small {s n : Nat} (hs : s < n) (w : Ω) : J.register.theta n s w < J.size s :=
  Nat.lt_of_lt_of_le (J.thin.bounded n s hs w) (J.bound _ _)

end Plan
end EH26.Cells
