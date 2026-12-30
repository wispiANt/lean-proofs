module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
namespace Shore

variable {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
  [Nonempty A] [Nonempty B]

def Crossing (T : SimpleGraph (A ⊕ B)) : Prop :=
  (∀ a a', ¬ T.Adj (.inl a) (.inl a')) ∧
  (∀ b b', ¬ T.Adj (.inr b) (.inr b'))

def Copies (G : X → Y → Prop) (T : SimpleGraph (A ⊕ B)) : Prop :=
  ∃ (f : A ↪ X) (g : B ↪ Y), ∀ a b, T.Adj (.inl a) (.inr b) → G (f a) (g b)

noncomputable def degree (G : X → Y → Prop) (x : X) := Nat.card {y // G x y}

noncomputable def pairs (G : X → Y → Prop) := Nat.card {p : X × Y // G p.1 p.2}

theorem embed (G : X → Y → Prop) (T : SimpleGraph (A ⊕ B))
    (ht : T.IsTree) (hc : Crossing T)
    (hd : ∀ x, Nat.card B ≤ degree G x)
    (he : (Nat.card A - 1) * Nat.card Y < pairs G) : Copies G T := by
  sorry

theorem liu (G : X → Y → Prop) (T : SimpleGraph (A ⊕ B))
    (ht : T.IsTree) (hc : Crossing T)
    (hb : 2 ≤ Nat.card B)
    (hcdeg : ∀ b : B, 2 ≤ Nat.card {a : A // T.Adj (.inl a) (.inr b)})
    (hd : ∀ x, 2 * Nat.card A - 1 ≤ degree G x)
    (he : (Nat.card A - 1) * Nat.card Y < pairs G) : Copies G T := by
  sorry

theorem sharp (a b : ℕ) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    let G := fun (_ : Fin a) (_ : Fin (b - 1)) => True
    (∀ x, degree G x = b - 1) ∧ (a - 1) * (b - 1) < pairs G ∧
    IsEmpty (Fin b ↪ Fin (b - 1)) := by
  sorry

end Shore
