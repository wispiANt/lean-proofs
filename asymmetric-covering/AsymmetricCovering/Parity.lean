module
public import AsymmetricCovering.Definitions
public import AsymmetricCovering.Lift

/-! Selected parity coordinates are indexed on the left and the untouched
coordinates on the right. This ordering is local to a fixed outer witness. -/
@[expose] public section
namespace AsymmetricCovering
open Finset Matrix

variable {t R k : ℕ} {K : Type} [CommRing K] [DecidableEq K]

def upLabels (f : Word t → K) (x : Word t) : Finset K :=
  (univ \ x).image fun a => f (insert a x)

def parity {I : Type} (x : I → Word t) : I → ℕ := fun i => (x i).card % 2

def syndrome (f : Word t → K) (v : Fin R ⊕ Fin k → K)
    (x : Fin R ⊕ Fin k → Word t) (j : Fin R) : K :=
  ∑ i, f (x i) * v i ^ j.val

/-- Directed analogue of the count in Claim 3.1. The hypothesis on T asks
that it contain all syndromes reachable at the prescribed parity pattern. -/
theorem parity_lift (f : Word t → K) (v : Fin R ⊕ Fin k → K)
    (hv : ∀ i j : Fin R, i < j → IsUnit (v (.inl j) - v (.inl i)))
    (x : Fin R ⊕ Fin k → Word t)
    (A : Set ((Fin R ⊕ Fin k) → ℕ))
    (ha : Sum.elim (fun i => 1 - parity x (.inl i)) (fun i => parity x (.inr i)) ∈ A)
    (T : Finset (Fin R → K))
    (ht : ∀ y : Fin R ⊕ Fin k → Word t, parity y ∈ A →
      (∀ i, x i ⊆ y i) → (∑ i, (y i \ x i).card) = R → syndrome f v y ∈ T) :
    (∏ i : Fin R, (upLabels f (x (.inl i))).card) ≤ T.card := by
  let U := fun i : Fin R => upLabels f (x (.inl i))
  let w := fun i : Fin R => v (.inl i)
  let b := fun j : Fin R => ∑ i : Fin k, f (x (.inr i)) * v (.inr i) ^ j.val
  rw [← syndrome_count w b U hv]
  apply card_le_card
  intro s hs
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
  have hx : ∀ i : Fin R, ∃ a, a ∉ x (.inl i) ∧ f (insert a (x (.inl i))) = u i := by
    intro i
    obtain ⟨a,ha,he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hu i)
    exact ⟨a,(mem_sdiff.mp ha).2,he⟩
  choose a hne he using hx
  let y : Fin R ⊕ Fin k → Word t :=
    Sum.elim (fun i => insert (a i) (x (.inl i))) (fun i => x (.inr i))
  have hp : parity y ∈ A := by
    have eq : parity y = Sum.elim (fun i => 1 - parity x (.inl i))
        (fun i => parity x (.inr i)) := by
      funext i
      cases i with
      | inr i => rfl
      | inl i =>
        change (insert (a i) (x (.inl i))).card % 2 = 1 - (x (.inl i)).card % 2
        rw [card_insert_of_notMem (hne i)]
        omega
    rwa [eq]
  have hm : ∀ i, x i ⊆ y i := by
    rintro (i | i)
    · exact subset_insert _ _
    · exact Subset.rfl
  have hd : (∑ i, (y i \ x i).card) = R := by
    rw [Fintype.sum_sum_type]
    simp [y, hne]
  have eq : syndrome f v y = b + u ᵥ* vandermonde w := by
    funext j
    rw [syndrome, Fintype.sum_sum_type, add_comm]
    simp [b, y, w, he, vecMul, dotProduct, vandermonde_apply]
  rw [← eq]
  exact ht y hp hm hd

end AsymmetricCovering
