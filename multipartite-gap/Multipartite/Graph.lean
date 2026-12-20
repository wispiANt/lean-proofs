module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace Gap
structure Graph (k r : ℕ) where
  V : Type
  [finite : Finite V]
  part : V → Fin k
  onto : Function.Surjective part
  color : V → V → Fin r
  symm : ∀ x y, color x y = color y x
attribute [instance] Graph.finite

namespace Graph
variable {k r : ℕ} (G : Graph k r)

def Adj (c : Fin r) (x y : G.V) := G.part x ≠ G.part y ∧ G.color x y = c

def Reach (c : Fin r) := Relation.ReflTransGen (G.Adj c)

def Spanning := ∀ x c, ∃ y, G.Adj c x y

def Covers (S : Finset (Fin r × G.V)) :=
  ∀ y, ∃ p ∈ S, G.Reach p.1 p.2 y

noncomputable def cost : ℕ := sInf {n | ∃ S, G.Covers S ∧ S.card = n}
end Graph

noncomputable def worst (span : Bool) (k r : ℕ) : ℕ :=
  sSup {n | ∃ G : Graph k r, (span = true → G.Spanning) ∧ G.cost = n}
end Gap
