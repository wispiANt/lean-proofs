module
/-
Adapted from github.com/jtraverso/counting-steiner-triple-systems,
commit 52fda83, RequestProject/Defs.lean. Apache-2.0; see LICENSE and NOTICE.
Changes: local imports and extraction of the Steiner existence dependency closure.
-/

public import Mathlib

@[expose] public section

open Finset

namespace STS

variable {α : Type*} [DecidableEq α]

/-- `B` is a Steiner triple system on the point type `α`: every block is a 3-subset, and
any two distinct points lie in exactly one block. -/
def IsSTS (B : Finset (Finset α)) : Prop :=
  (∀ A ∈ B, A.card = 3) ∧ ∀ x y : α, x ≠ y → ∃! A, A ∈ B ∧ x ∈ A ∧ y ∈ A

/-- The image of a family of blocks under a map of points. -/
def mapBlocks {β : Type*} [DecidableEq β] (f : α → β) (B : Finset (Finset α)) :
    Finset (Finset β) :=
  B.image (fun A => A.image f)

lemma mapBlocks_id (B : Finset (Finset α)) : mapBlocks id B = B := by
  simp [mapBlocks]

omit [DecidableEq α] in
lemma mapBlocks_comp {β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] (f : α → β) (g : β → γ)
    (B : Finset (Finset α)) : mapBlocks g (mapBlocks f B) = mapBlocks (g ∘ f) B := by
  simp only [mapBlocks, Finset.image_image]
  congr 1
  funext A
  simp [Finset.image_image]

/-- A Latin square of order `n`: a map `l : rows × columns → symbols` (all three sets being
`Fin n`) such that each row and each column contains each symbol exactly once. -/
def IsLatin {n : ℕ} (l : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective (l i)) ∧ ∀ j, Function.Bijective (fun i => l i j)

/-- `L n`: the number of Latin squares of order `n`. -/
noncomputable def L (n : ℕ) : ℕ := Nat.card {l : Fin n → Fin n → Fin n // IsLatin l}

/-- A fixed Steiner triple system of order 7 (the Fano plane) on `Fin 7`. -/
def fano : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

/-- The fixed STS of order 7 placed on the points `0, …, 6` of `Fin v` (empty if `v < 7`). -/
def fanoIn (v : ℕ) : Finset (Finset (Fin v)) :=
  if h : 7 ≤ v then mapBlocks (Fin.castLE h) fano else ∅

/-- `D7 v`: the number of STS's on `Fin v` containing the fixed STS of order 7 on the
7-subset `{0, …, 6}`. -/
noncomputable def D7 (v : ℕ) : ℕ :=
  Nat.card {B : Finset (Finset (Fin v)) // IsSTS B ∧ fanoIn v ⊆ B}

/-- `v` is admissible: `v ≡ 1` or `3 (mod 6)`. -/
def Admissible (v : ℕ) : Prop := v % 6 = 1 ∨ v % 6 = 3

end STS
