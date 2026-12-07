module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto

@[expose] public section

open Finset BigOperators

namespace RainbowQ5

abbrev Vertex := Fin 32

abbrev bits (v : Vertex) : BitVec 5 := BitVec.ofFin v

/-- Edges are stored once, with their smaller endpoint first. -/
abbrev Edge := Vertex × Vertex

def edge (x y : Vertex) : Edge := (min x y, max x y)

/-- Bitwise XOR is cube translation; the weight counts the set bits. -/
def translate (r x : Vertex) : Vertex := (bits r ^^^ bits x).toFin

def weight (x : Vertex) : ℕ := ((univ : Finset (Fin 5)).filter fun i => x.val.testBit i.val).card

def layer (r x : Vertex) : ℕ := weight (translate r x)

def Adj (x y : Vertex) : Prop := layer x y = 1

instance (x y : Vertex) : Decidable (Adj x y) := inferInstanceAs (Decidable (layer x y = 1))

def IsCubeSubgraph (H : Finset Edge) : Prop :=
  ∀ e ∈ H, e.1 < e.2 ∧ Adj e.1 e.2

/-- Adjacent edges in `H` have distinct colours. The function need not be
    defined on edges outside `H`. -/
def ProperColouring {C : Type*} (H : Finset Edge) (c : ↥H → C) : Prop :=
  ∀ (x y z : Vertex) (hy : edge x y ∈ H) (hz : edge x z ∈ H),
    y ≠ z → c ⟨edge x y, hy⟩ ≠ c ⟨edge x z, hz⟩

/-- Six distinct vertices, with five edges in `H` of five distinct colours. -/
def RainbowFive {C : Type*} (H : Finset Edge) (c : ↥H → C) (v : Fin 6 → Vertex) : Prop :=
  Function.Injective v ∧
    ∃ he : ∀ i : Fin 5, edge (v i.castSucc) (v i.succ) ∈ H,
      Function.Injective (fun i : Fin 5 => c ⟨edge (v i.castSucc) (v i.succ), he i⟩)

/-- Any properly edge-coloured subgraph of the five-cube without a simple
rainbow path of five edges has at most 64 edges. -/
theorem edge_bound {C : Type*} (H : Finset Edge) (c : ↥H → C)
    (hH : IsCubeSubgraph H) (hp : ProperColouring H c) (hn : ¬ ∃ v, RainbowFive H c v) :
    H.card ≤ 64 := by
  sorry

end RainbowQ5
