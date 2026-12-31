module

public import Cut

@[expose] public section

/-! The sparse matrix interface and its use in one walk-erasure step. -/
namespace YK3
open Finset
open scoped Classical
noncomputable section

structure Fiber where
  t : ℕ
  pos : 0 < t
  graph : Digraph (Fin t)
  q : ℚ
  qpos : 0 < q

def Fiber.density (F : Fiber) (z : Fin F.t × Fin F.t) : ℝ :=
  if F.graph.Adj z.1 z.2 then (F.q : ℝ)⁻¹ else 0

def Fiber.Regular (F : Fiber) (ε : ℝ) : Prop :=
  Cut.Bound (fun z => F.density z - 1) ε ∧
    (∀ i, (∑ j, F.density (i,j)) ≤ 2 * (F.t : ℝ)) ∧
    (∀ j, (∑ i, F.density (i,j)) ≤ 2 * (F.t : ℝ))

def Fiber.Avoids (F : Fiber) (k : ℕ) : Prop :=
  ∀ a : Fin k → Fin F.t, (∀ i, F.graph.Adj (a i) (a (finRotate k i))) → False

/-- Only length k is needed in the walk-erasure step. -/
def SparseSupply (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Fiber, F.Regular ε ∧ F.Avoids k

namespace Base
variable {k : ℕ} {B : Base k}

/-- A lift before the girth condition is used. Extra coordinates may equalize costs. -/
structure Lift (S : B.Stage) (w : Fin k → Fin B.size) (F : Fiber) where
  n : ℕ
  pos : 0 < n
  graph : Digraph (Fin n)
  parent : Fin n → Fin S.size
  index : Fin n → Fin F.t
  maps : ∀ i j, graph.Adj i j → S.graph.Adj (parent i) (parent j)
  restrict : ∀ i j, graph.Adj i j →
    (∃ a, (S.proj (parent i), S.proj (parent j)) = edge w a) →
    F.graph.Adj (index i) (index j)

variable {S : B.Stage} {w : Fin k → Fin B.size} {F : Fiber}

def Lift.stage (L : Lift S w F) : B.Stage where
  size := L.n
  pos := L.pos
  graph := L.graph
  oriented := ⟨fun i h => S.oriented.1 _ (L.maps i i h),
    fun i j h h' => S.oriented.2 _ _ (L.maps i j h) (L.maps j i h')⟩
  proj := S.proj ∘ L.parent
  map := fun i j h => S.map _ _ (L.maps i j h)

def Lift.restriction (L : Lift S w F) (h : F.Avoids k) : Restriction S L.stage w where
  t := F.t
  M := F.graph
  noWalk := h
  parent := L.parent
  coord := L.index
  over := fun _ => rfl
  maps := L.maps
  restricted := L.restrict

/-- Fix the old stage and its slack before choosing the tolerance. -/
def Preserves (B : Base k) (C : ℝ) : Prop :=
  ∀ S : B.Stage, S.expensive C → ∀ w, B.bad w →
    (∀ z, B.marked z → ∃ i j, i ≠ j ∧ (∀ b, edge z i ≠ edge w b) ∧
      (∀ b, edge z j ≠ edge w b)) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Fiber, F.Regular ε →
      ∃ L : Lift S w F, L.stage.expensive C

theorem step_of_supply {C : ℝ} (supply : SparseSupply k) (preserves : B.Preserves C) :
    B.Step C := by
  intro S hs w hw free
  obtain ⟨ε,hε,make⟩ := preserves S hs w hw free
  obtain ⟨F,reg,girth⟩ := supply ε hε
  obtain ⟨L,hL⟩ := make F reg
  exact ⟨L.stage,hL,(L.restriction girth).erases⟩

end Base

theorem assemble (initial : ∀ k : ℕ, 3 ≤ k → ∀ C : ℝ, 0 < C → C < threshold k →
      ∃ B : Base k, ∃ S : B.Stage, S.expensive C)
    (supply : ∀ k, 3 ≤ k → SparseSupply k)
    (preserves : ∀ k, 3 ≤ k → ∀ C : ℝ, 0 < C → C < threshold k →
      ∀ B : Base k, B.Preserves C) : Construction := by
  intro k hk C hc hlt
  obtain ⟨B,S,hs⟩ := initial k hk C hc hlt
  exact ⟨B,⟨S,hs⟩,Base.step_of_supply (supply k hk) (preserves k hk C hc hlt B)⟩

end
end YK3
