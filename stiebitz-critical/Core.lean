module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Stiebitz

def Paint {V : Type} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ c : V → Fin q, ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y

def PairOf {V : Type} (a b x y : V) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def Cut {V : Type} (G : SimpleGraph V) (q : ℕ) (a b : V) : Prop :=
  ∃ c : V → Fin q, ∀ ⦃x y⦄, G.Adj x y → c x = c y → PairOf a b x y

/-- For k ≥ 2, chromatic number k with both vertex and edge criticality.
A deleted vertex has an unused, arbitrary value in the coloring function. -/
def IsChromaticCritical {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  Paint G k ∧ ¬ Paint G (k - 1) ∧
  (∀ a, ∃ c : V → Fin (k - 1), ∀ ⦃x y⦄, G.Adj x y → c x = c y → x = a ∨ y = a) ∧
  ∀ a b, G.Adj a b → Cut G (k - 1) a b

variable {V : Type} {q : ℕ}

theorem retain {G : SimpleGraph V} {a b : V} (h : Cut G q a b)
    {W : Type} {K : SimpleGraph W} (bad : ¬ Paint K q)
    (f : W → V) (sub : ∀ ⦃x y⦄, K.Adj x y → G.Adj (f x) (f y)) :
    ∃ x y, K.Adj x y ∧ f x = a ∧ f y = b := by
  obtain ⟨c,hc⟩ := h
  by_contra hn
  apply bad
  refine ⟨c ∘ f, fun {x y} he eq => ?_⟩
  rcases hc (sub he) eq with h|h
  · exact hn ⟨x,y,he,h⟩
  · exact hn ⟨y,x,he.symm,h.2,h.1⟩

/-- The two nonzero port colors are distinct. The auxiliary for color d
uses the port whose nonzero entry differs from d. -/
def ports (a b : V) (d : V) [DecidableEq V] := if d = a then b else a

theorem cell [DecidableEq V] (z a b y h d : V)
    (ha : a ≠ z) (hb : b ≠ z) (hab : a ≠ b) (hd : d ≠ z)
    (sel : y = z → h = z) :
    let u := fun t => if y = z then t else z
    let p := fun t => if y = z then z else t
    let v := if h = z then d else z
    (∀ t, t ≠ z → (u t = z ∨ u t = t) ∧ (p t = z ∨ p t = t) ∧
      y ≠ u t ∧ u t ≠ p t) ∧
    (v = z ∨ v = d) ∧ h ≠ v ∧ p (ports a b d) ≠ v := by
  dsimp [ports]
  split_ifs <;> grind

end Stiebitz
