module

public import Joined.NodeSlotsCard

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeRecipients {N s : ℕ} (label : Fin s ↪ Fin N)
    (A B X : Finset ℕ) : Row N :=
  if X ⊆ A then nodeSlots label A X else nodeSlots label B X

theorem node_recipients {N s : ℕ} (label : Fin s ↪ Fin N)
    (A B : Finset ℕ) (hd : Disjoint A B) (ha : 0 < A.card) (hb : 0 < B.card) :
    let Q := nodeRecipients label A B
    Q A = univ.map label ∧ Q B = univ.map label ∧ (∀ X, Q X ⊆ univ.map label) ∧
    ∀ C, C = A ∨ C = B → ∀ X ⊆ C, Q X = nodeSlots label C X := by
  intro Q
  have he (X) (hx : X ⊆ B) : Q X = nodeSlots label B X := by
    unfold Q nodeRecipients
    split
    next h =>
      have : X = ∅ := disjoint_self.mp (hd.mono h hx)
      subst X
      simp [nodeSlots]
    next => rfl
  refine ⟨?_,(he B Subset.rfl).trans (node_slots label B hb).1,?_,?_⟩
  · simpa [Q,nodeRecipients] using (node_slots label A ha).1
  · intro X
    unfold Q nodeRecipients
    split
    · exact (node_slots label A ha).2.1 _
    · exact (node_slots label B hb).2.1 _
  · rintro C (rfl|rfl) X hx
    · simp [Q,nodeRecipients,hx]
    · exact he X hx

end Window.Pairs
