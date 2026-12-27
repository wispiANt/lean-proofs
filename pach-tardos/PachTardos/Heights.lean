module

public import PachTardos.Activity

@[expose] public section

/-! Dual heights on the two faces of the first point beyond the core.
The second row is indexed by complements on the remaining tail J. -/
noncomputable section
namespace PT.Height
open Finset
variable {α : Type*} [DecidableEq α] {J : Finset α} {K L k : ℤ}
abbrev Face (α : Type*) := Finset α → ℤ
variable {f g : Face α}

def Steps (J : Finset α) (f : Face α) :=
  ∀ Z ⊆ J, ∀ x ∈ J, f Z ≤ f (insert x Z) ∧ f (insert x Z) ≤ f Z + 1

structure Good (J : Finset α) (K L : ℤ) (f g : Face α) : Prop where
  low : Steps J f
  high : Steps J g
  edge : ∀ Z ⊆ J, f Z ≤ g Z ∧ g Z ≤ f Z + 1
  bounds : ∀ Z ⊆ J, K-L ≤ f Z ∧ g Z ≤ L

def Shift (J : Finset α) (f g : Face α) :=
  ∀ Z ⊆ J, ∀ x ∈ J, f (insert x Z) ≤ g Z

def flat (f g : Face α) (k : ℤ) (Z : Finset α) := f Z = k ∧ g Z = k
instance (f g : Face α) (k : ℤ) (Z : Finset α) : Decidable (flat f g k Z) := by
  unfold flat
  infer_instance

def raise (f g : Face α) (k : ℤ) : Face α := fun Z =>
  if flat f g k Z then g Z + 1 else g Z
def lower (f g : Face α) (k : ℤ) : Face α := fun Z =>
  if flat f g k Z then f Z - 1 else f Z

theorem raise_good (h : Good J K L f g) (hs : Shift J f g) (hk : k < L) :
    Good J K L f (raise f g k) := by
  refine ⟨h.low,?_,?_,?_⟩
  · intro Z hz x hx
    have := h.low Z hz x hx
    have h1 := h.high Z hz x hx
    have h2 := hs Z hz x hx
    have h3 := h.edge (insert x Z) (insert_subset hx hz)
    unfold raise flat
    split <;> split <;> omega
  · intro Z hz
    have := h.edge Z hz
    unfold raise flat
    split <;> omega
  · intro Z hz
    have := h.bounds Z hz
    unfold raise flat
    split <;> omega

theorem lower_good (h : Good J K L f g) (hs : Shift J f g) (hk : K-L < k) :
    Good J K L (lower f g k) g := by
  refine ⟨?_,h.high,?_,?_⟩
  · intro Z hz x hx
    have := h.low Z hz x hx
    have h1 := h.high Z hz x hx
    have h2 := hs Z hz x hx
    have h3 := h.edge Z hz
    unfold lower flat
    split <;> split <;> omega
  · intro Z hz
    have := h.edge Z hz
    unfold lower flat
    split <;> omega
  · intro Z hz
    have := h.bounds Z hz
    unfold lower flat
    split <;> omega

/-- One height controls the intersection test against its dual. -/
lemma steps_diff (h : Steps J f) {X Y : Finset α} (hx : X ⊆ J) (hy : Y ⊆ J) :
    f X ≤ f Y + ((X \ Y).card : ℤ) := by
  have aux (D : Finset α) (hd : D ⊆ J) (Z : Finset α) (hz : Z ⊆ J) :
      f Z ≤ f (D ∪ Z) ∧ f (D ∪ Z) ≤ f Z + (D.card : ℤ) := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert x D hn ih =>
      have hs : D ⊆ J := fun _ hi => hd (mem_insert_of_mem hi)
      have h1 := ih hs
      have h2 := h _ (union_subset hs hz) x (hd (mem_insert_self _ _))
      rw [insert_union,card_insert_of_notMem hn]
      omega
  have h1 := (aux Y hy X hx).1
  have h2 := (aux (X \ Y) (sdiff_subset.trans hx) Y hy).2
  rw [sdiff_union_self_eq_union,union_comm] at h2
  exact h1.trans h2

lemma dual_test (h : Good J K L f g)
    {X Y : Finset α} (hx : X ⊆ J) (hy : Y ⊆ J) :
    f X + (K - g Y) ≤ K + ((X \ Y).card : ℤ) ∧
    g X + (K - f Y) ≤ K + ((X \ Y).card : ℤ) + 1 := by
  have := steps_diff h.low hx hy
  have h1 := h.edge X hx
  have h2 := h.edge Y hy
  omega
end PT.Height
