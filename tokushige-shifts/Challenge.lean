module
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace ShiftExample

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

variable {n : ℕ}

/-- The choices need not be distinct. -/
def Intersects (r t : ℕ) (G : Family n) : Prop :=
  ∀ f : Fin r → G, t ≤ (Finset.univ.filter fun x => ∀ j, x ∈ (f j).val).card

def MaximalFamily (r t : ℕ) (G : Family n) : Prop :=
  Intersects r t G ∧ ∀ X, X ∉ G → ¬ Intersects r t (insert X G)

/-- The collision test always uses the input family. -/
def move (G : Family n) (x y : Fin n) (S : Finset (Fin n)) :=
  if y ∈ S ∧ x ∉ S ∧ insert x (S.erase y) ∉ G then insert x (S.erase y) else S

def shift (G : Family n) (x y : Fin n) : Family n :=
  G.image (move G x y)

def Shifted (H : Family n) : Prop :=
  ∀ x y, x < y → shift H x y = H

def Reachable (G H : Family n) : Prop :=
  ∃ steps : List {p : Fin n × Fin n // p.1 < p.2},
    steps.foldl (fun K p => shift K p.val.1 p.val.2) G = H

/-- Paper label k corresponds to index k−1. -/
def model (n r t i : ℕ) : Family n :=
  (Finset.univ : Finset (Fin n)).powerset.filter fun S =>
    t + (r - 1) * i ≤ (S.filter fun x => x.val < t + r * i).card

def Iso (G H : Family n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), G.image (fun S => S.map e.toEmbedding) = H

def Conjecture3 : Prop :=
  ∀ n r t i : ℕ, 0 < r → 0 < t → t ≤ n → i ≤ (n - t) / r →
    ∀ G H : Family n, MaximalFamily r t G → Shifted H → Reachable G H →
      H ⊆ model n r t i → Iso G (model n r t i)

def Lemma4 : Prop :=
  ∀ n t i : ℕ, 0 < t → t ≤ n → i ≤ (n - t) / 3 → (i = 0 ∨ i = 1) →
    ∀ G H : Family n, MaximalFamily 3 t G → Shifted H → Reachable G H →
      H ⊆ model n 3 t i → Iso G (model n 3 t i)

/-- A strict witness for both statements. -/
theorem six_points :
    ∃ G H : Family 6, MaximalFamily 3 1 G ∧ Shifted H ∧ Reachable G H ∧
      H ⊂ model 6 3 1 1 ∧ G.card = 13 ∧ (model 6 3 1 1).card = 20 ∧
      ¬ Iso G (model 6 3 1 1) := by sorry

theorem not_conjecture3 : ¬ Conjecture3 := by sorry

theorem not_lemma4 : ¬ Lemma4 := by sorry

end ShiftExample
