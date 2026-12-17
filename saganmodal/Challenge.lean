module
public import Mathlib.Data.List.Basic

@[expose] public section
namespace Sagan

def Positive (x : List ℕ) : Prop := ∀ a ∈ x, 0 < a

def Below (x y : List ℕ) : Prop :=
  ∀ i : ℕ, x[i]?.getD 0 ≤ y[i]?.getD 0

def Member (c x : List ℕ) : Prop := Positive x ∧ Below x c

def Covers (c x y : List ℕ) : Prop :=
  Member c x ∧ Member c y ∧ Below x y ∧ x ≠ y ∧
    ∀ z, Member c z → Below x z → Below z y → z = x ∨ z = y

/-- Nonempty fibers of the label map partition the ideal. Within a fiber,
each rank occurs at most once and consecutive steps toward m are covers. -/
def Modal (c : List ℕ) : Prop :=
  ∃ (m : ℕ) (label : List ℕ → List ℕ),
    (∀ x y, Member c x → Member c y → label x = label y → x.sum = y.sum → x = y) ∧
    (∀ x, Member c x → ∃ y, Member c y ∧ label y = label x ∧ y.sum = m) ∧
    (∀ x, Member c x → x.sum < m →
      ∃ y, label y = label x ∧ y.sum = x.sum + 1 ∧ Covers c x y) ∧
    (∀ y, Member c y → m < y.sum →
      ∃ x, label x = label y ∧ y.sum = x.sum + 1 ∧ Covers c x y)

theorem modal (c : List ℕ) (hc : Positive c) : Modal c := by sorry

theorem rectangle (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    Modal (List.replicate k l) := by sorry

end Sagan
